#!/usr/bin/env python3
"""Test every `erw` rewrite for demotion to plain `rw`, one lemma at a time.

`erw [l1, l2]` is two defeq bridges (the dashboard counts it as two), but they are not
equally guilty: often only one lemma needs default-transparency matching and the call
splits into `erw [l1]; rw [l2]` — or demotes to `rw` entirely. This sweep finds out by
compiling, never by guessing:

  for each erw call, greedily try each lemma as `rw` (keeping earlier verdicts), rendering
  the split with the original order and any `at` clause preserved (wrapped to the 100-char
  line budget so the style linter cannot veto a trial); a trial passes when the whole file
  compiles under the build's options with the baseline's warning multiset. Accepted
  demotions are then re-verified per file in combination.

Every trial compiles a scratch copy — the tree is never touched by `run`. Verdicts follow
Part II §14/§F10 discipline: `lake env lean` with the `[leanOptions]` passed as `-D` flags,
whole-file, warnings compared (by text, not position). Sites whose covering declaration is
not a theorem/lemma/example are gated `needs-downstream-check`: their `erw` produces a
*term*, and demoting can change it up to defeq — `apply` skips them without --include-defs.

    python3 dashboard/tools/sweep_erw.py run [--jobs N] [--files SUBSTR] [--lake-root DIR]
    python3 dashboard/tools/sweep_erw.py report [--md]
    python3 dashboard/tools/sweep_erw.py apply [--include-defs]   # rewrites the tree

State: <lake-root>/.lake/erw-sweep/ (one JSON per module, keyed by file hash + tool
version, so `run` is resumable and re-tests only what changed). `--lake-root` is the built
checkout whose oleans the compiles run against (default: this repo); `run` refuses a file
whose text differs between the scanned tree and the lake root.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
DASHBOARD = HERE.parent
REPO = DASHBOARD.parent
sys.path.insert(0, str(DASHBOARD))
import generate  # noqa: E402  (the scanner; erw sites carry lemma/k/n/at/end positions)

# Mirror of `[leanOptions]` in lakefile.toml — `lake env lean` does not apply these (F10).
LAKE_OPTS = ["-Dpp.unicode.fun=true", "-DrelaxedAutoImplicit=false",
             "-Dweak.linter.mathlibStandardSet=true", "-DmaxSynthPendingDepth=3"]
PROOF_KINDS = {"theorem", "lemma", "example"}  # proof-irrelevant bodies; everything else is a term
RESULTS_VERSION = 2   # bump when render/verdict logic changes: cached results are then re-run
LINE_BUDGET = 98      # wrap rendered calls below the 100-char linter limit


# ----------------------------------------------------------------------------- scan

def collect_calls() -> tuple[dict[str, list[dict]], int]:
    """(path -> calls sorted by position, unparseable-site count). A call carries line/col
    (1-/0-based), end_line/end_col, lemmas, at, decl, decl_kind, and the sha of the text
    the scanner read (the sweep refuses to splice into a different text)."""
    _, _, _, erws, _ = generate.scan_files()
    calls: dict[tuple, dict] = {}
    unparseable = 0
    for e in erws:
        if e.get("lemma") is None:
            unparseable += 1
            continue
        key = (e["path"], e["line"], e["col"])
        c = calls.setdefault(key, {
            "path": e["path"], "module": e["module"], "line": e["line"], "col": e["col"],
            "end_line": e["end_line"], "end_col": e["end_col"], "at": e.get("at_clause"),
            "decl": e["decl"], "decl_kind": e.get("decl_kind"), "lemmas": [],
        })
        c["lemmas"].append(e["lemma"])
    by_file: dict[str, list[dict]] = {}
    for c in calls.values():
        by_file.setdefault(c["path"], []).append(c)
    for path, v in by_file.items():
        v.sort(key=lambda c: (c["line"], c["col"]))
        sha = hashlib.sha1((REPO / path).read_bytes()).hexdigest()[:12]
        for c in v:
            c["scanned_sha"] = sha
    return by_file, unparseable


# ---------------------------------------------------------------------------- render

def render(lines: list[str], call: dict, kinds: list[str]) -> list[str]:
    """File lines with this one call re-rendered per `kinds` (erw/rw per lemma, original
    order, consecutive equal kinds merged). Single-line when it fits the line budget;
    otherwise one group per line at the call's column, over-long groups wrapped inside the
    bracket list — so the style linter sees no new long line and a trial cannot be vetoed
    for formatting. Splices raw text; the effective line is a prefix of the raw one, so a
    trailing comment on the last line survives."""
    groups: list[tuple[str, list[str]]] = []
    for kind, lem in zip(kinds, call["lemmas"]):
        if groups and groups[-1][0] == kind:
            groups[-1][1].append(lem)
        else:
            groups.append((kind, [lem]))
    at = f" {call['at']}" if call.get("at") else ""
    r0, c0 = call["line"] - 1, call["col"]
    r1, c1 = call["end_line"] - 1, call["end_col"]
    prefix, suffix = lines[r0][:c0], lines[r1][c1:]

    one = prefix + "; ".join(f"{k} [{', '.join(ls)}]{at}" for k, ls in groups) + suffix
    if len(one) <= LINE_BUDGET:
        return lines[:r0] + [one] + lines[r1 + 1:]

    def group_lines(indent: str, kind: str, ls: list[str]) -> list[str]:
        head = f"{indent}{kind} ["
        out, cur = [], head
        for j, lem in enumerate(ls):
            piece = lem + (", " if j < len(ls) - 1 else "]" + at)
            if cur != head and len(cur) + len(piece) > LINE_BUDGET:
                out.append(cur.rstrip())
                cur = indent + "  " + piece
            else:
                cur += piece
        out.append(cur)
        return out

    indent = " " * c0
    rendered: list[str] = []
    for gi, (k, ls) in enumerate(groups):
        gl = group_lines(indent, k, ls)
        if gi == 0:
            gl[0] = prefix + gl[0][len(indent):]
        rendered.extend(gl)
    rendered[-1] += suffix
    return lines[:r0] + rendered + lines[r1 + 1:]


def span_has_comment(lines: list[str], call: dict) -> bool:
    """A `--` comment inside the call's span would be deleted by a rewrite."""
    r0, r1 = call["line"] - 1, call["end_line"] - 1
    seg = [lines[r0][call["col"]:]] if r0 == r1 else \
        [lines[r0][call["col"]:], *lines[r0 + 1:r1], lines[r1][:call["end_col"]]]
    return any("--" in s for s in seg)


# --------------------------------------------------------------------------- compile

def message_key(m: dict) -> tuple:
    return (m.get("severity"), re.sub(r"\s+", " ", str(m.get("data", ""))).strip())


def compile_text(work: Path, lake_root: Path, module: str, text: str, tag: str,
                 timeout: float) -> tuple[int, Counter, float]:
    p = work / f"{module}.{tag}.lean"
    p.write_text(text, encoding="utf-8")
    t0 = time.time()
    try:
        proc = subprocess.run(["lake", "env", "lean", "--json", *LAKE_OPTS, str(p)],
                              cwd=lake_root, capture_output=True, text=True, timeout=timeout)
        rc = proc.returncode
        out = proc.stdout
    except subprocess.TimeoutExpired:
        return -9, Counter(), time.time() - t0
    warnings: Counter = Counter()
    for line in out.splitlines():
        try:
            m = json.loads(line)
        except ValueError:
            continue
        if m.get("severity") == "warning":
            warnings[message_key(m)] += 1
    return rc, warnings, time.time() - t0


# ------------------------------------------------------------------------------- run

def sweep_file(args: tuple) -> dict:
    path, calls, lake_root, work = args
    lake_root, work = Path(lake_root), Path(work)
    module = calls[0]["module"]
    text = (lake_root / path).read_text(encoding="utf-8")
    lines = text.splitlines()
    sha = hashlib.sha1(text.encode()).hexdigest()[:12]
    out = {"version": RESULTS_VERSION, "path": path, "module": module, "sha": sha,
           "calls": [], "combined_ok": None, "baseline_ok": None, "seconds": 0.0}
    t_start = time.time()
    if sha != calls[0]["scanned_sha"]:
        out["error"] = "scanned tree differs from the --lake-root copy — file skipped"
        return out

    rc, base_warn, base_wall = compile_text(work, lake_root, module, text, "base", 900)
    out["baseline_ok"] = rc == 0
    if rc != 0:
        out["error"] = f"baseline compile failed (rc {rc}) — file skipped"
        out["seconds"] = round(time.time() - t_start, 1)
        return out
    budget = max(180.0, base_wall * 4 + 60)

    accepted: list[tuple[dict, list[str]]] = []
    for call in calls:
        n = len(call["lemmas"])
        kinds = ["erw"] * n
        reasons = []
        for i in range(n):
            trial = kinds.copy()
            trial[i] = "rw"
            t_lines = render(lines, call, trial)
            rc, warn, _ = compile_text(work, lake_root, module,
                                       "\n".join(t_lines) + "\n", f"t{call['line']}_{i}", budget)
            ok = rc == 0 and warn == base_warn
            reasons.append("ok" if ok else "timeout" if rc == -9
                           else "compile-failed" if rc != 0 else "warnings-differ")
            if ok:
                kinds = trial
        rec = {
            "line": call["line"], "col": call["col"], "decl": call["decl"],
            "decl_kind": call["decl_kind"], "lemmas": call["lemmas"], "at": call.get("at"),
            "kinds": kinds, "reasons": reasons, "demoted": kinds.count("rw"),
            "fully_rw": all(k == "rw" for k in kinds),
            "needs_downstream_check": call["decl_kind"] not in PROOF_KINDS,
            "has_comment_in_span": span_has_comment(lines, call),
        }
        out["calls"].append(rec)
        if rec["demoted"]:
            accepted.append((call, kinds))

    if accepted:
        comb = lines
        for call, kinds in sorted(accepted, key=lambda x: (-x[0]["line"], -x[0]["col"])):
            comb = render(comb, call, kinds)
        rc, warn, _ = compile_text(work, lake_root, module, "\n".join(comb) + "\n",
                                   "combined", budget)
        out["combined_ok"] = rc == 0 and warn == base_warn
    out["seconds"] = round(time.time() - t_start, 1)
    return out


def results_dir(lake_root: Path) -> Path:
    d = lake_root / ".lake" / "erw-sweep"
    (d / "results").mkdir(parents=True, exist_ok=True)
    (d / "work").mkdir(parents=True, exist_ok=True)
    return d


def cmd_run(a) -> int:
    lake_root = Path(a.lake_root).resolve()
    d = results_dir(lake_root)
    by_file, unparseable = collect_calls()
    todo, cached = [], 0
    for path, calls in sorted(by_file.items()):
        if a.files and a.files not in path:
            continue
        sha = hashlib.sha1((lake_root / path).read_bytes()).hexdigest()[:12]
        res = d / "results" / (calls[0]["module"] + ".json")
        if res.exists() and not a.force:
            try:
                r = json.loads(res.read_text())
                if r["sha"] == sha and r.get("version") == RESULTS_VERSION:
                    cached += 1
                    continue
            except (ValueError, KeyError):
                pass
        todo.append((path, calls, str(lake_root), str(d / "work")))
    # biggest jobs first, or the pool ends up waiting on one long file
    todo.sort(key=lambda t: -sum(len(c["lemmas"]) for c in t[1]) * (lake_root / t[0]).stat().st_size)
    n_lemmas = sum(len(c["lemmas"]) for _, calls, _, _ in todo for c in calls)
    note = f"; {unparseable} unparseable erw site(s) SKIPPED" if unparseable else ""
    print(f"sweep: {len(todo)} files to test ({sum(len(t[1]) for t in todo)} calls, "
          f"{n_lemmas} rewrites); {cached} files cached{note}", file=sys.stderr)
    done = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as ex:
        futs = {ex.submit(sweep_file, t): t[0] for t in todo}
        for fut in concurrent.futures.as_completed(futs):
            done += 1
            try:
                res = fut.result()
            except Exception as exc:  # noqa: BLE001 — one bad file must not kill the run
                print(f"  [{done}/{len(todo)}] {futs[fut]}: FAILED {exc!r}", file=sys.stderr)
                continue
            (d / "results" / (res["module"] + ".json")).write_text(
                json.dumps(res, indent=1) + "\n", encoding="utf-8")
            dem = sum(c["demoted"] for c in res["calls"])
            tot = sum(len(c["lemmas"]) for c in res["calls"])
            note = f"  ERROR: {res['error']}" if res.get("error") else ""
            comb = "" if res["combined_ok"] in (True, None) else "  COMBINED FAILED"
            print(f"  [{done}/{len(todo)}] {res['module']}: {dem}/{tot} rewrites demotable "
                  f"({res['seconds']}s){note}{comb}", file=sys.stderr)
    return 0


# ---------------------------------------------------------------------------- report

def load_results(lake_root: Path) -> list[dict]:
    d = results_dir(lake_root) / "results"
    return [json.loads(p.read_text()) for p in sorted(d.glob("*.json"))]


def cmd_report(a) -> int:
    rs = load_results(Path(a.lake_root).resolve())
    if not rs:
        print("no results yet — run `sweep_erw.py run` first", file=sys.stderr)
        return 2
    stale = [r["module"] for r in rs if r.get("version") != RESULTS_VERSION]
    problems = [(r["module"], r["error"]) for r in rs if r.get("error")]
    comb_fail = [r["module"] for r in rs if r.get("combined_ok") is False]
    timeouts = sum(1 for r in rs for c in r["calls"] for x in c.get("reasons", []) if x == "timeout")
    tot = dem = calls = fully = 0
    proof_dem = def_dem = 0
    rows = []
    for r in rs:
        for c in r["calls"]:
            calls += 1
            tot += len(c["lemmas"])
            dem += c["demoted"]
            fully += c["fully_rw"]
            if c["demoted"]:
                if c["needs_downstream_check"]:
                    def_dem += c["demoted"]
                else:
                    proof_dem += c["demoted"]
                seq = "; ".join(f"{k} [{l}]" for k, l in zip(c["kinds"], c["lemmas"]))
                rows.append((r["path"], c["line"], c["decl"], c["decl_kind"],
                             c["demoted"], len(c["lemmas"]), c["fully_rw"], seq,
                             r.get("combined_ok"), c.get("has_comment_in_span")))
    hdr = (f"{tot} erw rewrites in {calls} calls tested: {dem} demotable to rw "
           f"({proof_dem} in proofs, {def_dem} in non-proof decls — downstream check needed), "
           f"{tot - dem} genuinely need erw; {fully} calls demote entirely.")
    warn_lines = []
    if problems:
        warn_lines.append("files not tested: " + "; ".join(f"{m} ({e})" for m, e in problems))
    if comb_fail:
        warn_lines.append("combined verification FAILED (apply will skip): " + ", ".join(comb_fail))
    if stale:
        warn_lines.append(f"stale results from an older tool version (re-run): {', '.join(stale)}")
    if timeouts:
        warn_lines.append(f"{timeouts} trial(s) hit the compile timeout (counted as not demotable)")
    if a.md:
        print("### erw → rw demotion sweep\n")
        print(hdr + "\n")
        for w in warn_lines:
            print(f"> ⚠ {w}\n")
        print("| site | decl | kind | demotable | resulting call |")
        print("|---|---|---|---|---|")
        for p, ln, decl, kind, d_, n, f_, seq, comb, hc in rows:
            note = " ⚠ combined-failed" if comb is False else ""
            note += " ⚠ comment-in-span" if hc else ""
            print(f"| {p.split('/')[-1]}:{ln} | `{decl}` | {kind} | {d_}/{n}"
                  f"{' (all)' if f_ else ''}{note} | `{seq[:110]}` |")
    else:
        print(hdr)
        for w in warn_lines:
            print(f"  ⚠ {w}")
        for p, ln, decl, kind, d_, n, f_, seq, comb, hc in rows:
            star = "*" if kind not in PROOF_KINDS else " "
            extra = (" COMBINED-FAILED" if comb is False else "") + (" COMMENT" if hc else "")
            print(f"  {star} {p.split('/')[-1]}:{ln} {decl} [{kind}] {d_}/{n}"
                  f"{' ALL' if f_ else ''}{extra}: {seq[:120]}")
    return 0


# ----------------------------------------------------------------------------- apply

def cmd_apply(a) -> int:
    lake_root = Path(a.lake_root).resolve()
    dirty = subprocess.run(["git", "status", "--porcelain", "--", "CFT"], cwd=lake_root,
                           capture_output=True, text=True).stdout.strip()
    if dirty:
        print("refusing to apply: the CFT tree has uncommitted changes (snapshot rule, "
              "TechDebt.md §3)", file=sys.stderr)
        return 2
    edited = 0
    for r in load_results(lake_root):
        if r.get("version") != RESULTS_VERSION or r.get("error"):
            continue
        demoted = [c for c in r["calls"] if c["demoted"]]
        wanted = [c for c in demoted if not c["has_comment_in_span"]
                  and (a.include_defs or not c["needs_downstream_check"])]
        skipped = [c for c in demoted if c not in wanted]
        if not wanted or r.get("combined_ok") is False:
            continue
        if skipped:
            print(f"  {r['path']}: applying {len(wanted)} of {len(demoted)} demoted calls "
                  f"({len(skipped)} gated) — this subset was verified per call, not in "
                  "combination; the rebuild afterwards is the combined check", file=sys.stderr)
        p = lake_root / r["path"]
        if not p.exists():
            print(f"  {r['path']}: missing since the sweep — skipped", file=sys.stderr)
            continue
        text = p.read_text(encoding="utf-8")
        if hashlib.sha1(text.encode()).hexdigest()[:12] != r["sha"]:
            print(f"  {r['path']}: changed since the sweep — skipped", file=sys.stderr)
            continue
        lines = text.splitlines()
        by_pos = {(c["line"], c["col"]): c for c in wanted}
        # re-scan THE TREE BEING EDITED for spans (results carry line/col only)
        _, _, _, erws, _ = generate.scan_files(lake_root / "CFT")
        spans = {}
        for e in erws:
            if e["path"] == r["path"] and (e["line"], e["col"]) in by_pos:
                spans[(e["line"], e["col"])] = e
        for pos in sorted(by_pos, reverse=True):
            c, e = by_pos[pos], spans.get(pos)
            if e is None:
                continue
            call = {"line": e["line"], "col": e["col"], "end_line": e["end_line"],
                    "end_col": e["end_col"], "at": e.get("at_clause"), "lemmas": c["lemmas"]}
            lines = render(lines, call, c["kinds"])
        p.write_text("\n".join(lines) + "\n", encoding="utf-8")
        edited += 1
        print(f"  applied {sum(c['demoted'] for c in wanted)} demotions in {r['path']}",
              file=sys.stderr)
    print(f"apply: {edited} files edited; rebuild and regenerate the dashboard next",
          file=sys.stderr)
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="erw → rw demotion sweep")
    ap.add_argument("--lake-root", default=str(REPO),
                    help="built checkout whose oleans the compiles use (default: this repo)")
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--jobs", type=int, default=min(8, (os.cpu_count() or 8) - 2))
    r.add_argument("--files", help="only paths containing this substring")
    r.add_argument("--force", action="store_true", help="re-test files with cached results")
    rp = sub.add_parser("report")
    rp.add_argument("--md", action="store_true")
    apl = sub.add_parser("apply")
    apl.add_argument("--include-defs", action="store_true",
                     help="also apply demotions in non-proof decls (term-affecting — verify downstream)")
    a = ap.parse_args()
    return {"run": cmd_run, "report": cmd_report, "apply": cmd_apply}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
