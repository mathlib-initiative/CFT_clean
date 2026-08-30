#!/usr/bin/env python3
"""Per-module build benchmarks for CFT_clean, reported the way Mathlib's bors/speedcenter does.

Every `lake build` prints one line per compiled module — `✔ [n/N] Built CFT.Foo (38s)` — and the
CI `Build` job log keeps them. That is a measurement of every file's build cost on the same
runner class for every landing, at no extra cost. This tool collects those lines (plus, when the
build ran under `lean-timed.py`, CPU time and peak memory per module) into one JSON per commit,
and compares two commits into the familiar table:

    Here are the benchmark results for commit e18bf21 (PR #14).
    There were significant changes against commit aa80f92:

      Benchmark                                    Metric        Change
      ===================================================================
    + ~CFT.Foundations.ChangeOfGroup               wall-clock    -88.3%  (178.0s → 20.8s)
    - ~CFT.Foundations.Tate                        wall-clock    +11.2%  (120.1s → 133.6s)
      build                                        wall-clock     -2.1%  (4013s → 3930s)

Commands:

    bench.py collect --lake-log LOG [--wrapper-log LOG] --sha SHA [-o FILE]   # from a local build
    bench.py fetch-ci SHA [-o FILE]            # the CI Build-job log of that commit, via gh
    bench.py fetch-run RUN_ID --sha SHA [-o]   # a specific Actions run (used inside CI)
    bench.py compare BASE.json HEAD.json [--md] [--threshold PCT] [--min-seconds S]
    bench.py backfill [--branch main] [--limit N]   # fetch-ci for every landing missing a file
    bench.py history [--md]                    # totals per landing, newest first

Files live in dashboard/bench/<sha>.json. They are *measurements*, not derivable state — the CI
logs they come from expire after 90 days — so unlike the counts elsewhere in dashboard/ they are
committed. `backfill` is run by generate.py so a regenerate picks up new landings.

Wall-clock on a shared runner is noisy: `compare` marks a module significant only when its change
clears both a percentage and an absolute floor (defaults from the measured run-to-run noise, see
TechDebt.md Part II §17), and it never compares measurements from different sources (CI vs local).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import socket
import stat
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
DASHBOARD = HERE.parent
REPO = DASHBOARD.parent
BENCH_DIR = DASHBOARD / "bench"
GITHUB_REPO = "mathlib-initiative/CFT_clean"
REPO_URL = f"https://github.com/{GITHUB_REPO}"
WORKFLOW = "CI"
BUILD_JOB = "Build"

BUILT_RE = re.compile(r"^(?:(?P<ts>\S+Z)\s+)?.*?Built (?P<mod>CFT(?:\.[\w']+)*) \((?P<t>[^)]*)\)")
TIME_RE = re.compile(r"^(?:(?P<m>\d+):)?(?P<s>\d+(?:\.\d+)?)(?P<unit>ms|s|m)?$")

# Noise floors, from two builds of the identical tree (TechDebt.md Part II §17):
#   CPU time per module: p10 −1.2%, p90 +5.5%, max 10% (16-core workstation);
#     p10 −4.5%, p90 +5.0%, max 10.1% (GitHub 4-vCPU runner, instrumented runs)
#   wall-clock per module (GitHub 4-vCPU runner): p10 −17%, p90 +25%, max 91%
#   peak RSS per module: max 2.5% local, 0.7% CI
DEFAULT_THRESHOLD = 10.0   # percent, on the primary metric (CPU time when measured)
WALL_THRESHOLD = 25.0      # percent, when only Lake's wall-clock is available
DEFAULT_MIN_SECONDS = 3.0  # absolute floor for a time change to count
MEM_THRESHOLD = 10.0       # percent, for maxrss
MEM_MIN_KB = 300_000       # ~0.3 GB


# --------------------------------------------------------------------------- parsing

def parse_time(s: str) -> float | None:
    m = TIME_RE.match(s.strip())
    if not m:
        return None
    v = float(m.group("s"))
    if m.group("m"):
        return int(m.group("m")) * 60 + v
    unit = m.group("unit") or "s"
    return v / 1000 if unit == "ms" else v * 60 if unit == "m" else v


def parse_lake_log(text: str) -> tuple[dict[str, dict], dict]:
    modules: dict[str, dict] = {}
    first = last = None
    for line in text.splitlines():
        m = BUILT_RE.search(line)
        if not m:
            continue
        t = parse_time(m.group("t"))
        if t is None:
            continue
        modules[m.group("mod")] = {"wall": t}
        ts = m.group("ts")
        if ts:
            first = first or ts
            last = ts
    meta = {}
    if first and last:
        t0 = datetime.fromisoformat(first[:26].rstrip("Z") + "+00:00")
        t1 = datetime.fromisoformat(last[:26].rstrip("Z") + "+00:00")
        meta["elapsed"] = round((t1 - t0).total_seconds(), 1)
    return modules, meta


def module_of_path(path: str) -> str:
    p = Path(path)
    parts = list(p.with_suffix("").parts)
    while parts and parts[0] not in ("CFT",):
        parts.pop(0)
    return ".".join(parts)


def parse_wrapper_log(text: str) -> dict[str, dict]:
    out: dict[str, dict] = {}
    for line in text.splitlines():
        f = line.rstrip("\n").split("\t")
        if len(f) < 6:
            continue
        mod = module_of_path(f[0])
        if not mod:
            continue
        try:
            out[mod] = {"wall": float(f[1]), "cpu": round(float(f[2]) + float(f[3]), 3),
                        "maxrss_kb": int(f[4]), "exit": int(f[5])}
        except ValueError:
            continue
    return out


def totals_of(modules: dict[str, dict]) -> dict:
    walls = [m["wall"] for m in modules.values() if m.get("wall") is not None]
    cpus = [m["cpu"] for m in modules.values() if m.get("cpu") is not None]
    mems = [m["maxrss_kb"] for m in modules.values() if m.get("maxrss_kb") is not None]
    return {
        "modules": len(modules),
        "wall_sum": round(sum(walls), 1),
        "cpu_sum": round(sum(cpus), 1) if cpus else None,
        "maxrss_max_kb": max(mems) if mems else None,
    }


def expected_modules(sha: str) -> int | None:
    """How many modules a full build of that commit compiles: every .lean under CFT/ plus
    the root CFT.lean (Mathlib and the other packages come from the cache)."""
    out = git("ls-tree", "-r", "--name-only", tree_rev(sha), "--", "CFT", "CFT.lean")
    n = sum(1 for line in out.splitlines() if line.endswith(".lean"))
    return n or None


def with_completeness(rec: dict) -> dict:
    exp = expected_modules(rec["sha"])
    rec["expected_modules"] = exp
    rec["full"] = exp is not None and rec["totals"]["modules"] >= exp
    return rec


def make_record(sha: str, modules: dict[str, dict], *, source: str, **meta) -> dict:
    return with_completeness({
        "sha": sha, "short": sha[:7], "source": source,
        "date": git_date(sha),
        **{k: v for k, v in meta.items() if v is not None},
        "totals": totals_of(modules),
        "modules": dict(sorted(modules.items())),
    })


# ------------------------------------------------------------------------------- git/gh

def git(*args: str) -> str:
    return subprocess.run(["git", *args], cwd=REPO, capture_output=True, text=True).stdout


def resolvable(rev: str) -> bool:
    return subprocess.run(["git", "cat-file", "-e", f"{rev}^{{commit}}"], cwd=REPO,
                          capture_output=True).returncode == 0


def tree_rev(rev: str) -> str:
    """`rev` when this clone has it, else HEAD — a shallow PR checkout holds the merge
    commit but not always the head sha the measurement is filed under; HEAD's tree is
    the tree that was built."""
    return rev if resolvable(rev) else "HEAD"


def git_date(sha: str) -> str | None:
    return git("log", "-1", "--format=%aI", tree_rev(sha)).strip() or None


def gh(*args: str, timeout: int = 120) -> str | None:
    try:
        proc = subprocess.run(["gh", *args], cwd=REPO, capture_output=True, text=True, timeout=timeout)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return proc.stdout if proc.returncode == 0 else None


def run_for_sha(sha: str) -> dict | None:
    out = gh("run", "list", "--repo", GITHUB_REPO, "--commit", sha, "--workflow", WORKFLOW,
             "--json", "databaseId,conclusion,status,event,createdAt,headBranch")
    if not out:
        return None
    runs = [r for r in json.loads(out) if r.get("status") == "completed"]
    if not runs:
        return None
    # prefer the push (landing) run, then the newest
    runs.sort(key=lambda r: (r.get("event") == "push", r.get("createdAt")), reverse=True)
    return runs[0]


def build_job_log(run_id: int | str) -> tuple[str | None, dict | None]:
    out = gh("api", f"repos/{GITHUB_REPO}/actions/runs/{run_id}/jobs")
    if not out:
        return None, None
    job = next((j for j in json.loads(out).get("jobs", []) if j.get("name") == BUILD_JOB), None)
    if not job:
        return None, None
    log = gh("api", f"repos/{GITHUB_REPO}/actions/jobs/{job['id']}/logs", timeout=300)
    return log, job


def record_from_artifact(run_id: int | str, sha: str) -> dict | None:
    """The `bench-<sha>.json` the Build job uploaded (wall + CPU + peak RSS per module)."""
    out = gh("api", f"repos/{GITHUB_REPO}/actions/runs/{run_id}/artifacts", "--paginate")
    if not out:
        return None
    names = {a["name"] for page in out.split("\n") if page.strip()
             for a in json.loads(page).get("artifacts", []) if not a.get("expired")}
    name = f"bench-{sha}"
    if name not in names:
        return None
    tmp = Path(tempfile.mkdtemp(prefix="cft-bench-"))
    try:
        if gh("run", "download", str(run_id), "--repo", GITHUB_REPO, "-n", name, "-D", str(tmp),
              timeout=300) is None:
            return None
        files = list(tmp.rglob("*.json"))
        if not files:
            return None
        rec = json.loads(files[0].read_text(encoding="utf-8"))
        rec["sha"], rec["short"] = sha, sha[:7]
        rec.setdefault("run_id", int(run_id))
        rec.setdefault("run_url", f"{REPO_URL}/actions/runs/{run_id}")
        return with_completeness(rec)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def record_from_run(run_id: int | str, sha: str) -> dict | None:
    """Prefer the uploaded artifact (all metrics); fall back to Lake's log lines (wall only)."""
    rec = record_from_artifact(run_id, sha)
    if rec:
        return rec
    log, job = build_job_log(run_id)
    if not log:
        return None
    modules, meta = parse_lake_log(log)
    if not modules:
        return None
    return make_record(sha, modules, source="ci", run_id=int(run_id),
                       run_url=f"{REPO_URL}/actions/runs/{run_id}",
                       runner=job.get("labels", [None])[0] if job else None,
                       conclusion=job.get("conclusion") if job else None,
                       elapsed=meta.get("elapsed"))


# ------------------------------------------------------------------- instrumented build

def make_shadow(dest: Path) -> Path:
    """A sysroot whose `bin/lean` is `lean-timed.py` and everything else the real toolchain.

    Lake resolves the compiler from the sysroot it is *collocated* with, so `bin/lake` is a
    copy (not a symlink) of the real one; run `<dest>/bin/lake build` with BENCH_LOG set."""
    real = Path(subprocess.run(["lake", "env", "lean", "--print-prefix"], cwd=REPO,
                               capture_output=True, text=True, check=True).stdout.strip())
    if dest.exists():
        shutil.rmtree(dest)
    (dest / "bin").mkdir(parents=True)
    for d in ("lib", "include", "share", "src"):
        if (real / d).exists():
            os.symlink(real / d, dest / d)
    for f in (real / "bin").iterdir():
        if f.name == "lean":
            continue
        if f.name == "lake":
            shutil.copy2(f, dest / "bin" / "lake")
        else:
            os.symlink(f, dest / "bin" / f.name)
    wrapper = dest / "bin" / "lean"
    wrapper.write_text(f"#!/bin/sh\nexport LEAN_REAL={real / 'bin' / 'lean'}\n"
                       f"exec {sys.executable} {HERE / 'lean-timed.py'} \"$@\"\n", encoding="utf-8")
    wrapper.chmod(wrapper.stat().st_mode | stat.S_IEXEC)
    return dest


def local_build(sha: str, out: Path | None, clean: bool) -> int:
    """Instrumented clean build of the root package on this machine → bench file."""
    tmp = Path(tempfile.mkdtemp(prefix="cft-bench-"))
    shadow = make_shadow(tmp / "shadow")
    log, wlog = tmp / "lake-build.log", tmp / "bench.tsv"
    if clean:
        shutil.rmtree(REPO / ".lake" / "build", ignore_errors=True)
    env = {**os.environ, "BENCH_LOG": str(wlog)}
    with log.open("w", encoding="utf-8") as fh:
        rc = subprocess.run([str(shadow / "bin" / "lake"), "build"], cwd=REPO, env=env,
                            stdout=fh, stderr=subprocess.STDOUT).returncode
    modules, meta = parse_lake_log(log.read_text(encoding="utf-8", errors="replace"))
    if wlog.exists():
        for mod, m in parse_wrapper_log(wlog.read_text(encoding="utf-8")).items():
            modules.setdefault(mod, {}).update({k: v for k, v in m.items() if k != "exit"})
    rec = make_record(sha, modules, source=f"local:{socket.gethostname()}",
                      elapsed=meta.get("elapsed"), conclusion="success" if rc == 0 else "failure")
    shutil.rmtree(tmp, ignore_errors=True)
    if rc != 0:
        print(f"lake build failed (exit {rc}); benchmark recorded anyway", file=sys.stderr)
    return emit(rec, out if out else BENCH_DIR / f"{sha}.json")


# ---------------------------------------------------------------------- PR comment

COMMENT_MARK = "<!-- cft-bench -->"


def pr_comment(pr: int, cmp: dict, title: str) -> int:
    """Create or update the one benchmark comment on a pull request (bors-style)."""
    return post_pr_comment(pr, render_md(cmp, title, full=True))


def post_pr_comment(pr: int, text: str) -> int:
    body = COMMENT_MARK + "\n" + text
    out = gh("api", f"repos/{GITHUB_REPO}/issues/{pr}/comments", "--paginate")
    existing = None
    for page in (out or "").split("\n"):
        if not page.strip():
            continue
        for c in json.loads(page):
            if (c.get("body") or "").startswith(COMMENT_MARK):
                existing = c["id"]
    tmp = Path(tempfile.mkdtemp(prefix="cft-bench-")) / "body.json"
    tmp.write_text(json.dumps({"body": body}), encoding="utf-8")
    try:
        if existing:
            ok = gh("api", "-X", "PATCH", f"repos/{GITHUB_REPO}/issues/comments/{existing}",
                    "--input", str(tmp))
        else:
            ok = gh("api", "-X", "POST", f"repos/{GITHUB_REPO}/issues/{pr}/comments",
                    "--input", str(tmp))
    finally:
        shutil.rmtree(tmp.parent, ignore_errors=True)
    if ok is None:
        print("could not post the benchmark comment", file=sys.stderr)
        return 2
    print(f"benchmark comment {'updated' if existing else 'posted'} on PR #{pr}", file=sys.stderr)
    return 0


# ------------------------------------------------------------------------------ compare

def pct(b: float, h: float) -> float | None:
    return None if not b else (h - b) / b * 100


def fmt_s(x: float) -> str:
    return f"{x:.1f}s" if x < 100 else f"{x:.0f}s"


def fmt_gb(kb: int) -> str:
    return f"{kb / 1_048_576:.2f} GB"


def compare(base: dict, head: dict, threshold: float | None = None,
            min_seconds: float = DEFAULT_MIN_SECONDS) -> dict:
    """Per-module comparison. The *primary* metric is CPU time when both runs measured it
    (the wrapper ran), else Lake's wall-clock with the wider floor; significance is judged
    on the primary metric and on peak RSS, every metric appears in the full table."""
    bm, hm = base["modules"], head["modules"]
    common = [m for m in bm if m in hm]
    has_cpu = bool(common) and all(bm[m].get("cpu") is not None and hm[m].get("cpu") is not None
                                   for m in common)
    primary = "cpu" if has_cpu else "wall-clock"
    if threshold is None:
        threshold = DEFAULT_THRESHOLD if has_cpu else WALL_THRESHOLD
    rows, all_rows = [], []
    for mod in sorted(set(bm) | set(hm)):
        b, h = bm.get(mod), hm.get(mod)
        if b is None:
            rows.append({"name": mod, "metric": primary, "kind": "added",
                         "head": h["cpu"] if has_cpu else h["wall"]})
            continue
        if h is None:
            rows.append({"name": mod, "metric": primary, "kind": "removed",
                         "base": b["cpu"] if has_cpu else b["wall"]})
            continue
        p = pct(b["wall"], h["wall"])
        row = {"name": mod, "metric": "wall-clock", "base": b["wall"], "head": h["wall"], "pct": p}
        all_rows.append(row)
        if not has_cpu and p is not None and abs(p) >= threshold and abs(h["wall"] - b["wall"]) >= min_seconds:
            rows.append({**row, "kind": "changed"})
        if b.get("cpu") is not None and h.get("cpu") is not None:
            pc = pct(b["cpu"], h["cpu"])
            r = {"name": mod, "metric": "cpu", "base": b["cpu"], "head": h["cpu"], "pct": pc}
            all_rows.append(r)
            if has_cpu and pc is not None and abs(pc) >= threshold and abs(h["cpu"] - b["cpu"]) >= min_seconds:
                rows.append({**r, "kind": "changed"})
        if b.get("maxrss_kb") is not None and h.get("maxrss_kb") is not None:
            pm = pct(b["maxrss_kb"], h["maxrss_kb"])
            r = {"name": mod, "metric": "maxrss", "base": b["maxrss_kb"], "head": h["maxrss_kb"], "pct": pm}
            all_rows.append(r)
            if pm is not None and abs(pm) >= MEM_THRESHOLD and abs(h["maxrss_kb"] - b["maxrss_kb"]) >= MEM_MIN_KB:
                rows.append({**r, "kind": "changed"})
    # totals over the modules BOTH runs compiled: a cached CI build compiles only what
    # changed, so whole-run sums are not comparable while per-module costs are
    bt, ht = totals_of({m: bm[m] for m in common}), totals_of({m: hm[m] for m in common})
    name = f"build ({len(common)} modules)" if len(common) < max(len(bm), len(hm)) else "build"
    totals = []
    if bt.get("cpu_sum") and ht.get("cpu_sum"):
        totals.append({"name": name, "metric": "cpu", "base": bt["cpu_sum"], "head": ht["cpu_sum"],
                       "pct": pct(bt["cpu_sum"], ht["cpu_sum"])})
    totals.append({"name": name, "metric": "wall-clock", "base": bt["wall_sum"], "head": ht["wall_sum"],
                   "pct": pct(bt["wall_sum"], ht["wall_sum"])})
    if bt.get("maxrss_max_kb") and ht.get("maxrss_max_kb"):
        totals.append({"name": name, "metric": "maxrss", "base": bt["maxrss_max_kb"],
                       "head": ht["maxrss_max_kb"], "pct": pct(bt["maxrss_max_kb"], ht["maxrss_max_kb"])})
    full = len(common) == len(bm) == len(hm)
    if full and base.get("elapsed") and head.get("elapsed"):
        totals.append({"name": name, "metric": "elapsed", "base": base["elapsed"], "head": head["elapsed"],
                       "pct": pct(base["elapsed"], head["elapsed"])})
    # a partial (cached) CI build ran with less contention, so even its per-module times are
    # not comparable with a full build's — only full builds from the same source compare
    same_source = base.get("source") == head.get("source")
    both_full = bool(base.get("full")) and bool(head.get("full"))
    reason = None
    if not same_source:
        reason = f"different sources ({base.get('source')} vs {head.get('source')})"
    elif not both_full:
        which = [r["short"] for r in (base, head) if not r.get("full")]
        reason = "partial (cached) build of " + ", ".join(which)
    return {"base": base, "head": head, "significant": rows, "totals": totals, "all": all_rows,
            "common": len(common), "primary": primary, "threshold": threshold,
            "min_seconds": min_seconds, "same_source": same_source,
            "comparable": same_source and both_full, "not_comparable_reason": reason}


def fmt_val(metric: str, v: float) -> str:
    return fmt_gb(int(v)) if metric == "maxrss" else fmt_s(v)


def render_table(cmp: dict, title: str | None = None) -> str:
    """The bors-style block, as a ```diff fence so GitHub colours regressions red."""
    head, base = cmp["head"], cmp["base"]
    lines = []
    lines.append(f"Here are the benchmark results for commit {head['short']}"
                 + (f" ({title})" if title else "") + ".")
    if not cmp["comparable"]:
        lines.append(f"Not comparable with commit {base['short']}: {cmp['not_comparable_reason']}.")
        lines.append("")
        lines.append(f"  (this run: {head['totals']['modules']} modules, "
                     f"Σ {fmt_s(head['totals']['wall_sum'])} wall"
                     + (f", Σ {fmt_s(head['totals']['cpu_sum'])} cpu" if head['totals'].get('cpu_sum') else "")
                     + (f", peak {fmt_gb(head['totals']['maxrss_max_kb'])}" if head['totals'].get('maxrss_max_kb') else "")
                     + ")")
        return "\n".join(lines)
    if cmp["significant"]:
        lines.append(f"There were significant changes against commit {base['short']}:")
    else:
        lines.append(f"There were no significant changes against commit {base['short']}.")
    lines.append("")
    w = max([len(r["name"]) for r in cmp["significant"] + cmp["totals"]] + [9]) + 1
    hdr = f"  {'Benchmark':<{w + 1}} {'Metric':<12} Change"
    lines.append(hdr)
    lines.append("  " + "=" * (len(hdr) + 24))
    def row(r, sign=True):
        if r.get("kind") == "added":
            return f"+ ~{r['name']:<{w}} {r['metric']:<12} new     ({fmt_val(r['metric'], r['head'])})"
        if r.get("kind") == "removed":
            return f"+ ~{r['name']:<{w}} {r['metric']:<12} removed ({fmt_val(r['metric'], r['base'])})"
        p = r["pct"]
        mark = ("-" if p > 0 else "+") if (sign and p is not None and abs(p) >= 1) else " "
        name = r["name"] if r["name"].startswith("build") else f"~{r['name']}"
        return (f"{mark} {name:<{w + 1}} {r['metric']:<12} {p:+6.1f}%  "
                f"({fmt_val(r['metric'], r['base'])} → {fmt_val(r['metric'], r['head'])})")
    for r in sorted(cmp["significant"], key=lambda r: -abs(r.get("pct") or 0)):
        lines.append(row(r))
    for r in cmp["totals"]:
        lines.append(row(r, sign=False))
    return "\n".join(lines)


def render_md(cmp: dict, title: str | None = None, full: bool = True) -> str:
    out = ["```diff", render_table(cmp, title), "```"]
    head, base = cmp["head"], cmp["base"]
    links = []
    for r in (base, head):
        if r.get("run_url"):
            links.append(f"[{r['short']} run]({r['run_url']})")
    src = cmp["head"].get("source", "?")
    what = ("CPU time per module (`lean-timed.py`)" if cmp["primary"] == "cpu"
            else "wall-clock per module from Lake's build log")
    note = (f"{what}, measured on `{src}`; significant = |Δ| ≥ {cmp['threshold']:g}% and "
            f"≥ {cmp['min_seconds']:g}s, or peak RSS ≥ {MEM_THRESHOLD:g}% and ≥ {MEM_MIN_KB / 1_048_576:.1f} GB "
            f"(noise floors: TechDebt.md Part II §17)")
    out.append("")
    out.append("*" + note + (" · " + " · ".join(links) if links else "") + "*")
    if full and cmp["all"] and cmp["comparable"]:
        out.append("")
        out.append("<details><summary>All modules, largest change first</summary>")
        out.append("")
        out.append("| module | metric | base | head | Δ |")
        out.append("|---|---|---:|---:|---:|")
        for r in sorted(cmp["all"], key=lambda r: -abs(r.get("pct") or 0)):
            out.append(f"| `{r['name']}` | {r['metric']} | {fmt_val(r['metric'], r['base'])} | "
                       f"{fmt_val(r['metric'], r['head'])} | {r['pct']:+.1f}% |")
        added = [r for r in cmp["significant"] if r.get("kind") == "added"]
        removed = [r for r in cmp["significant"] if r.get("kind") == "removed"]
        for label, rs in (("new modules", added), ("removed modules", removed)):
            if rs:
                out.append(f"\n{label}: " + ", ".join(f"`{r['name']}`" for r in rs))
        out.append("")
        out.append("</details>")
    return "\n".join(out)


# ------------------------------------------------------------------------------ history

def load(sha: str) -> dict | None:
    full = git("rev-parse", sha).strip() or sha
    p = BENCH_DIR / f"{full}.json"
    if p.exists():
        return json.loads(p.read_text(encoding="utf-8"))
    return None


def save(rec: dict) -> Path:
    BENCH_DIR.mkdir(parents=True, exist_ok=True)
    p = BENCH_DIR / f"{rec['sha']}.json"
    p.write_text(json.dumps(rec, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    return p


def landings(branch: str, limit: int | None) -> list[tuple[str, str, str]]:
    args = ["log", "--first-parent", "--format=%H %P|%s"]
    if limit:
        args.append(f"-n{limit}")
    args.append(branch)
    out = []
    for line in git(*args).splitlines():
        shas, subject = line.split("|", 1)
        parts = shas.split()
        out.append((parts[0], parts[1] if len(parts) > 1 else "", subject))
    return out


def backfill(branch: str, limit: int | None) -> int:
    n = 0
    for sha, _parent, subject in landings(branch, limit):
        if (BENCH_DIR / f"{sha}.json").exists():
            continue
        run = run_for_sha(sha)
        if not run:
            print(f"  {sha[:7]}  no completed CI run — {subject[:60]}", file=sys.stderr)
            continue
        rec = record_from_run(run["databaseId"], sha)
        if not rec:
            print(f"  {sha[:7]}  CI run {run['databaseId']} has no Build log (expired?) — {subject[:60]}",
                  file=sys.stderr)
            continue
        save(rec)
        n += 1
        print(f"  {sha[:7]}  {rec['totals']['modules']} modules, Σ {rec['totals']['wall_sum']:.0f}s "
              f"— {subject[:60]}", file=sys.stderr)
    return n


def history_rows(branch: str, limit: int | None) -> list[dict]:
    rows = []
    for sha, parent, subject in landings(branch, limit):
        rec = load(sha)
        if not rec:
            continue
        base = load(parent) if parent else None
        cmp = compare(base, rec) if base else None
        rows.append({"sha": sha, "short": sha[:7], "subject": subject, "rec": rec, "cmp": cmp})
    return rows


def render_history_md(rows: list[dict]) -> str:
    out = ["# Build benchmarks — every landing on `main`", "",
           f"Generated **{datetime.now(timezone.utc).date().isoformat()}** · per-module wall-clock from the "
           "CI `Build` job's Lake log (`✔ Built CFT.Foo (38s)`), collected into `dashboard/bench/<sha>.json` "
           "by `python3 dashboard/tools/bench.py backfill` (run by `generate.py`) · the same comparison is "
           "posted on every pull request by the `Change radar` job.", "",
           "> Wall-clock on a shared 4-vCPU runner is noisy; a module counts as changed only above the "
           "noise floor (TechDebt.md Part II §17). Σ wall = sum over the modules that run compiled; "
           "*partial* = a cached CI build that recompiled only part of the tree (before the benchmark "
           "job disabled the cache), so its Σ is not comparable — the per-module comparison is, and "
           "`vs parent` is computed over the modules both runs compiled. elapsed = first to last "
           "module on the runner.", "",
           "| landing | date | modules compiled | Σ wall | elapsed | vs parent | significant |",
           "|---|---|---:|---:|---:|---:|---:|"]
    most = max((r["rec"]["totals"]["modules"] for r in rows), default=0)
    for r in rows:
        rec, cmp = r["rec"], r["cmp"]
        ok = bool(cmp and cmp["comparable"])
        vs = f"{cmp['totals'][0]['pct']:+.1f}%" if ok else "—"
        sig = str(len([x for x in cmp["significant"] if x.get("kind") == "changed"])) if ok else "—"
        el = f"{rec['elapsed'] / 60:.0f} min" if rec.get("elapsed") else "—"
        n = rec["totals"]["modules"]
        mods = str(n) if rec.get("full") else f"{n} of {rec.get('expected_modules') or '?'} *(partial)*"
        out.append(f"| [`{r['short']}`]({REPO_URL}/commit/{r['sha']}) {r['subject'][:60]} | "
                   f"{(rec.get('date') or '')[:10]} | {mods} | "
                   f"{rec['totals']['wall_sum'] / 60:.1f} min | {el} | {vs} | {sig} |")
    out.append("")
    if rows:
        newest = rows[0]["rec"]
        top = sorted(newest["modules"].items(), key=lambda kv: -kv[1]["wall"])[:15]
        out.append(f"## Slowest modules at `{newest['short']}`")
        out.append("")
        out.append("| module | wall |")
        out.append("|---|---:|")
        for mod, m in top:
            out.append(f"| `{mod}` | {fmt_s(m['wall'])} |")
        out.append("")
    for r in rows:
        if not r["cmp"] or not r["cmp"]["comparable"]:
            continue
        out.append(f"## {r['subject'][:80]}")
        out.append("")
        out.append(render_md(r["cmp"], title=None, full=False))
        out.append("")
    return "\n".join(out).rstrip() + "\n"


# --------------------------------------------------------------------------------- main

def main() -> int:
    ap = argparse.ArgumentParser(description="per-module build benchmarks, bors-style")
    sub = ap.add_subparsers(dest="cmd", required=True)

    c = sub.add_parser("collect", help="from a local `lake build` log (and optional lean-timed log)")
    c.add_argument("--lake-log", required=True, type=Path)
    c.add_argument("--wrapper-log", type=Path)
    c.add_argument("--sha", required=True)
    c.add_argument("--source", default="local")
    c.add_argument("--run-id")
    c.add_argument("-o", "--out", type=Path)

    f = sub.add_parser("fetch-ci", help="from the CI Build-job log of a commit")
    f.add_argument("sha")
    f.add_argument("-o", "--out", type=Path)

    r = sub.add_parser("fetch-run", help="from a specific Actions run id")
    r.add_argument("run_id")
    r.add_argument("--sha", required=True)
    r.add_argument("-o", "--out", type=Path)

    cp = sub.add_parser("compare")
    cp.add_argument("base")
    cp.add_argument("head")
    cp.add_argument("--md", action="store_true")
    cp.add_argument("--title")
    cp.add_argument("--threshold", type=float, default=None, help="percent; default by metric")
    cp.add_argument("--min-seconds", type=float, default=DEFAULT_MIN_SECONDS)
    cp.add_argument("--no-full", action="store_true")

    b = sub.add_parser("backfill")
    b.add_argument("--branch", default="main")
    b.add_argument("--limit", type=int)

    h = sub.add_parser("history")
    h.add_argument("--branch", default="main")
    h.add_argument("--limit", type=int)
    h.add_argument("--md", action="store_true")
    h.add_argument("-o", "--out", type=Path)

    sh = sub.add_parser("shadow", help="create the instrumented sysroot at DIR (then DIR/bin/lake build)")
    sh.add_argument("dir", type=Path)

    bd = sub.add_parser("build", help="instrumented clean build of this checkout → dashboard/bench/<sha>.json")
    bd.add_argument("--sha", default="HEAD")
    bd.add_argument("--no-clean", action="store_true", help="do not wipe .lake/build first")
    bd.add_argument("-o", "--out", type=Path)

    cm = sub.add_parser("comment", help="post/update the benchmark comment on a pull request")
    cm.add_argument("--pr", type=int, required=True)
    cm.add_argument("base")
    cm.add_argument("head")
    cm.add_argument("--threshold", type=float, default=None)
    cm.add_argument("--min-seconds", type=float, default=DEFAULT_MIN_SECONDS)

    a = ap.parse_args()

    if a.cmd == "shadow":
        d = make_shadow(a.dir.resolve())
        print(f"shadow sysroot at {d}; build with BENCH_LOG=<file> {d}/bin/lake build", file=sys.stderr)
        return 0

    if a.cmd == "build":
        sha = git("rev-parse", a.sha).strip() or a.sha
        return local_build(sha, a.out, clean=not a.no_clean)

    if a.cmd == "comment":
        def read(x):
            p = Path(x)
            return json.loads(p.read_text(encoding="utf-8")) if p.exists() else load(x)
        base, head = read(a.base), read(a.head)
        if not head:
            print("no measurement for the head commit; no comment posted", file=sys.stderr)
            return 0
        if not base:
            t = head["totals"]
            body = (f"Here are the benchmark results for commit {head['short']}.\n"
                    f"No baseline measurement for commit {a.base[:7]} yet (its CI run predates "
                    f"the instrumented build), so there is nothing to compare against.\n\n"
                    f"  this run: {t['modules']} modules, Σ {fmt_s(t['wall_sum'])} wall"
                    + (f", Σ {fmt_s(t['cpu_sum'])} cpu" if t.get("cpu_sum") else "")
                    + (f", peak {fmt_gb(t['maxrss_max_kb'])}" if t.get("maxrss_max_kb") else ""))
            return post_pr_comment(a.pr, "```diff\n" + body + "\n```")
        return pr_comment(a.pr, compare(base, head, a.threshold, a.min_seconds), f"PR #{a.pr}")

    if a.cmd == "collect":
        sha = git("rev-parse", a.sha).strip() or a.sha
        modules, meta = parse_lake_log(a.lake_log.read_text(encoding="utf-8", errors="replace"))
        if a.wrapper_log and a.wrapper_log.exists():
            for mod, m in parse_wrapper_log(a.wrapper_log.read_text(encoding="utf-8")).items():
                modules.setdefault(mod, {}).update({k: v for k, v in m.items() if k != "exit"})
        rec = make_record(sha, modules, source=a.source, elapsed=meta.get("elapsed"),
                          run_id=int(a.run_id) if a.run_id else None,
                          run_url=f"{REPO_URL}/actions/runs/{a.run_id}" if a.run_id else None)
        return emit(rec, a.out)

    if a.cmd in ("fetch-ci", "fetch-run"):
        if a.cmd == "fetch-ci":
            sha = git("rev-parse", a.sha).strip() or a.sha
            run = run_for_sha(sha)
            if not run:
                print(f"no completed CI run for {sha[:7]}", file=sys.stderr)
                return 2
            run_id = run["databaseId"]
        else:
            sha = git("rev-parse", a.sha).strip() or a.sha
            run_id = a.run_id
        rec = record_from_run(run_id, sha)
        if not rec:
            print(f"run {run_id}: no benchmark artifact and no Build log with module times",
                  file=sys.stderr)
            return 2
        return emit(rec, a.out if a.out else BENCH_DIR / f"{sha}.json")

    if a.cmd == "compare":
        def read(x):
            p = Path(x)
            return json.loads(p.read_text(encoding="utf-8")) if p.exists() else load(x)
        base, head = read(a.base), read(a.head)
        if not base or not head:
            print("missing benchmark file(s)", file=sys.stderr)
            return 2
        cmp = compare(base, head, a.threshold, a.min_seconds)
        print(render_md(cmp, a.title, full=not a.no_full) if a.md else render_table(cmp, a.title))
        return 0

    if a.cmd == "backfill":
        n = backfill(a.branch, a.limit)
        print(f"backfill: {n} new benchmark file(s) in {BENCH_DIR.relative_to(REPO)}", file=sys.stderr)
        return 0

    if a.cmd == "history":
        rows = history_rows(a.branch, a.limit)
        text = render_history_md(rows) if a.md else json.dumps(
            [{"sha": r["sha"], "subject": r["subject"], "totals": r["rec"]["totals"],
              "elapsed": r["rec"].get("elapsed")} for r in rows], indent=1)
        if a.out:
            a.out.write_text(text, encoding="utf-8")
        else:
            print(text)
        return 0
    return 1


def emit(rec: dict, out: Path | None) -> int:
    if out:
        out.write_text(json.dumps(rec, indent=1, sort_keys=True) + "\n", encoding="utf-8")
        print(f"wrote {out}: {rec['totals']['modules']} modules, Σ {rec['totals']['wall_sum']:.0f}s",
              file=sys.stderr)
    else:
        json.dump(rec, sys.stdout, indent=1, sort_keys=True)
        print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
