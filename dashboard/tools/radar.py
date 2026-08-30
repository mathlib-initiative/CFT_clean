#!/usr/bin/env python3
"""Change radar for CFT_clean — what landed on `main`, and what it did to the debt.

The model is the leanprover Zulip `#rss` stream: a bot turns Mathlib's commit feed into
one message per landing, and a filtered twin ("Significant commits to mathlib4") keeps
only the ones worth a human's attention.  This is the same idea for this repository,
with one difference: the interesting facts here are not in the commit message but in
what the commit did to the tree, so each entry is *computed* from git:

- debt before → after (set_options, file-level flags, `erw` sites, sorries), by running
  `generate.scan_files` over both trees — the same scanner as the dashboard, nothing stored;
- every `set_option` / `erw` / `sorry` site the landing **added** (a regression is the
  one thing a radar must never miss) and how many it removed;
- Lean declarations added / removed / moved (namespace-aware, comment-aware);
- Mathlib and toolchain moves (from `lake-manifest.json` / `lean-toolchain`), with the
  upstream commit count when a Mathlib checkout is available;
- `CFT/ForMathlib/` files staged or retired;
- the CI verdict and wall-clock of the build for that commit (via `gh`, when available);
- the per-module build benchmark against the parent landing (bors-style table), when both
  commits have a measurement in `dashboard/bench/` (see `bench.py`);
- the tracker milestone label, if `roadmap.json` marks the commit or a commit it merged.

Outputs (all optional, all derived, none hand-edited):

    python3 dashboard/tools/radar.py                 # rewrite dashboard/RADAR.md + radar.atom
    python3 dashboard/tools/radar.py --json          # the entries as JSON on stdout
    python3 dashboard/tools/radar.py --summary       # newest entry as Markdown on stdout
    python3 dashboard/tools/radar.py --zulip         # post entries not yet in the topic
    python3 dashboard/tools/radar.py --preview A B   # one synthetic entry for range A..B (PRs)

`.github/workflows/ci.yml` runs `--summary` (into the job summary) after every build of
`main`, and `--preview` on pull requests.  `--zulip` — reading ZULIP_SITE, ZULIP_BOT_EMAIL,
ZULIP_BOT_API_KEY, ZULIP_STREAM, ZULIP_TOPIC from the environment and never posting a sha
already present in the topic — is a manual opt-in for the day the repository is public; it
is deliberately not wired into CI while the repository is private.

Only the standard library and `git` are required; `gh` enriches (PR titles/authors, CI
timing) and is skipped silently when absent or unauthenticated.
"""

from __future__ import annotations

import argparse
import base64
import html
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
DASHBOARD = HERE.parent
REPO = DASHBOARD.parent
sys.path.insert(0, str(DASHBOARD))
import generate  # noqa: E402  (the dashboard scanner; shares its rules exactly)
import bench     # noqa: E402  (per-module build benchmarks; dashboard/bench/<sha>.json)
import hashlib  # noqa: E402

# Debt scans are cached per commit, but only for the scanner AND the site layout that
# produced them: a changed rule in generate.py or a changed key shape here changes the id,
# so no stale count can survive an edit (stale ids are pruned on load).
SCANNER_ID = hashlib.sha1((DASHBOARD / "generate.py").read_bytes()
                          + Path(__file__).read_bytes()).hexdigest()[:10]

GITHUB_REPO = "mathlib-initiative/CFT_clean"
REPO_URL = f"https://github.com/{GITHUB_REPO}"
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"
EMPTY_TREE = "4b825dc642cb6eb9a060e54bf8d69288fbee4904"
MD_OUT = DASHBOARD / "RADAR.md"
ATOM_OUT = DASHBOARD / "radar.atom"
CACHE = HERE / ".radar-cache.json"  # gh lookups + debt scans, keyed by sha; gitignored
LIST_CAP = 25                      # longest declaration list shown per entry
SITE_CAP = 12                      # longest list of added debt sites shown per entry
MANY_LEAN_FILES = 10               # "touches a lot of the tree" threshold

# ----------------------------------------------------------------------------- git

def git(*args: str, check: bool = True, text: bool = True) -> str | bytes:
    proc = subprocess.run(["git", *args], cwd=REPO, capture_output=True, text=text)
    if check and proc.returncode != 0:
        err = proc.stderr if text else proc.stderr.decode(errors="replace")
        raise RuntimeError(f"git {' '.join(args)}: {err.strip()}")
    return proc.stdout


def git_show(rev: str, path: str) -> str | None:
    proc = subprocess.run(["git", "show", f"{rev}:{path}"], cwd=REPO, capture_output=True)
    if proc.returncode != 0:
        return None
    return proc.stdout.decode("utf-8", errors="replace")


def rev_exists(rev: str) -> bool:
    return subprocess.run(["git", "rev-parse", "--verify", "-q", f"{rev}^{{commit}}"],
                          cwd=REPO, capture_output=True).returncode == 0


MERGE_RE = re.compile(r"^Merge pull request #(\d+) from (\S+)")
SQUASH_RE = re.compile(r"\(#(\d+)\)\s*$")


def landings(branch: str, limit: int | None, since: str | None) -> list[dict]:
    """First-parent walk of `branch`: one record per merge (= PR) or direct push."""
    args = ["log", "--first-parent", "--format=%H%x00%P%x00%an%x00%aI%x00%s%x00%b%x1e"]
    if limit:
        args.append(f"-n{limit}")
    args.append(f"{since}..{branch}" if since else branch)
    out = []
    for rec in git(*args).split("\x1e"):
        rec = rec.strip("\n")
        if not rec.strip():
            continue
        sha, parents, author, date, subject, body = rec.split("\x00", 5)
        parents = parents.split()
        m = MERGE_RE.match(subject) or SQUASH_RE.search(subject)
        out.append({
            "sha": sha, "short": sha[:7],
            "parent": parents[0] if parents else EMPTY_TREE,
            "author": author, "date": date, "subject": subject, "body": body.strip(),
            "pr_number": int(m.group(1)) if m else None,
            "branch": m.group(2) if m and m.re is MERGE_RE else None,
        })
    return out


# ------------------------------------------------------------------------- caching

def load_cache() -> dict:
    try:
        cache = json.loads(CACHE.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    # debt entries from another scanner/layout are unreadable by this one: drop them
    return {k: v for k, v in cache.items()
            if not k.startswith("debt:") or k.startswith(f"debt:{SCANNER_ID}:")}


def save_cache(cache: dict) -> None:
    try:
        CACHE.write_text(json.dumps(cache, indent=0, sort_keys=True), encoding="utf-8")
    except OSError:
        pass


# ------------------------------------------------------------------------------ gh

GH_OK: bool | None = None


def gh(*args: str, timeout: int = 30) -> str | None:
    """Run `gh`; None when it is missing, unauthenticated, rate-limited, or the call fails."""
    global GH_OK
    if GH_OK is False or os.environ.get("RADAR_NO_GH"):
        return None
    if shutil.which("gh") is None:
        GH_OK = False
        return None
    try:
        proc = subprocess.run(["gh", *args], cwd=REPO, capture_output=True, text=True,
                              timeout=timeout)
    except (OSError, subprocess.TimeoutExpired):
        return None
    if proc.returncode != 0:
        err = proc.stderr or ""
        if ("auth login" in err or "GH_TOKEN" in err
                or re.search(r"rate limit|HTTP 40[13]|HTTP 429", err, re.I)):
            GH_OK = False  # latch: every later lookup would fail the same way
            first = err.strip().splitlines()[0] if err.strip() else f"exit {proc.returncode}"
            print(f"radar: gh unavailable ({first}); PR titles/authors and CI timing will be "
                  "missing", file=sys.stderr)
        return None
    GH_OK = True
    return proc.stdout


def pr_info(number: int, cache: dict) -> dict | None:
    key = f"pr:{number}"
    if key in cache:
        return cache[key]
    out = gh("pr", "view", str(number), "--repo", GITHUB_REPO,
             "--json", "number,title,url,author,mergedAt,state")
    if not out:
        return None
    d = json.loads(out)
    info = {"number": d["number"], "title": d["title"], "url": d["url"],
            "author": (d.get("author") or {}).get("login"), "merged_at": d.get("mergedAt")}
    if d.get("state") == "MERGED":  # immutable from here on; open PRs are not cached
        cache[key] = info
    return info


def ci_for(sha: str, cache: dict) -> dict | None:
    """Conclusion and wall-clock minutes of the CI `Build` job for this commit."""
    key = f"ci:{sha}"
    if key in cache:
        return cache[key]
    out = gh("run", "list", "--repo", GITHUB_REPO, "--commit", sha, "--workflow", "CI",
             "--json", "databaseId,conclusion,status")
    if not out:
        return None
    runs = [r for r in json.loads(out) if r.get("status") == "completed"]
    if not runs:
        return None
    run = runs[0]
    info = ci_from_run(run["databaseId"], cache_key=None)
    if info is None:
        info = {"conclusion": run.get("conclusion"), "minutes": None,
                "url": f"{REPO_URL}/actions/runs/{run['databaseId']}"}
    if info.get("conclusion") == "success":  # a failed run may be re-run under the same id
        cache[key] = info
    return info


def ci_from_run(run_id: int | str, cache_key: str | None = None) -> dict | None:
    out = gh("api", f"repos/{GITHUB_REPO}/actions/runs/{run_id}/jobs")
    if not out:
        return None
    jobs = json.loads(out).get("jobs", [])
    build = next((j for j in jobs if j.get("name") == "Build"), None)
    if build is None:
        return None
    minutes = None
    if build.get("started_at") and build.get("completed_at"):
        t0 = datetime.fromisoformat(build["started_at"].replace("Z", "+00:00"))
        t1 = datetime.fromisoformat(build["completed_at"].replace("Z", "+00:00"))
        minutes = round((t1 - t0).total_seconds() / 60, 1)
    return {"conclusion": build.get("conclusion"), "minutes": minutes,
            "url": f"{REPO_URL}/actions/runs/{run_id}"}


# ---------------------------------------------------------------- Lean declarations

DECL_LINE_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?P<mods>(?:private\s+|protected\s+|scoped\s+|local\s+|noncomputable\s+|unsafe\s+|"
    r"partial\s+|nonrec\s+)*)"
    r"(?P<kind>def|theorem|lemma|instance|abbrev|structure|class|inductive|opaque|axiom|alias)"
    r"\b\s*(?P<name>[^\s:({\[⦃«]+|«[^»]*»)?(?P<rest>.*)$"
)
SCOPE_RE = re.compile(r"^(?:noncomputable\s+)?(namespace|section|mutual|end)\b\s*(\S+)?")


def comment_mask(lines: list[str]) -> list[bool]:
    """True for lines inside a block comment (same token rule as the dashboard scanner)."""
    mask, depth = [], 0
    for line in lines:
        was = depth > 0
        for m in re.finditer(r"/-|-/", line):
            if m.group() == "/-":
                if m.start() == 0 or line[m.start() - 1] in " \t([{":
                    depth += 1
            elif depth > 0:
                depth -= 1
        mask.append(was or depth > 0)
    return mask


def lean_decls(text: str) -> dict[str, dict]:
    """Fully qualified name -> {kind, private} for the top-level declarations of a file.

    Namespace-aware (`namespace X … end X`, `_root_.`, `protected`), section-aware,
    comment-aware.  Anonymous instances are keyed by their (whitespace-normalised)
    statement so that a changed instance shows as removed + added."""
    lines = text.splitlines()
    mask = comment_mask(lines)
    stack: list[tuple[str, str | None]] = []  # (kind, name)
    decls: dict[str, dict] = {}
    for i, line in enumerate(lines):
        if mask[i] or not line or line[0] in " \t":
            continue
        code = line.split("--")[0].rstrip()
        sm = SCOPE_RE.match(code)
        if sm:
            kw, name = sm.group(1), sm.group(2)
            if kw == "end":
                if stack:
                    stack.pop()
            else:
                stack.append((kw, name))
            continue
        dm = DECL_LINE_RE.match(code)
        if not dm:
            continue
        kind, name, mods = dm.group("kind"), dm.group("name"), dm.group("mods") or ""
        ns = ".".join(n for k, n in stack if k == "namespace" and n)
        if name and not name.startswith("_root_.") and name[0] in ":(" :
            name = None  # `instance : Foo` — the "name" regex bit into the type
        if name is None:
            if kind == "instance":
                # the statement may continue on indented lines; gather until `:=`/`where`/`by`
                rest = (dm.group("rest") or "")
                j = i + 1
                while (not re.search(r":=| where\b| by\b", rest) and j < len(lines)
                       and lines[j][:1] in " \t" and not mask[j]):
                    rest += " " + lines[j].split("--")[0]
                    j += 1
                rest = re.sub(r"^\s*\(priority\s*:=\s*[^)]*\)\s*", "", rest)
                stmt = re.sub(r"\s+", " ", rest.strip()).strip(": ")
                stmt = stmt.split(":=")[0].split(" where")[0].strip()
                full = f"instance : {stmt[:100]}"
            else:
                continue
        elif name.startswith("_root_."):
            full = name[len("_root_."):]
        else:
            full = f"{ns}.{name}" if ns else name
        decls[full] = {"kind": kind, "private": "private" in mods}
    return decls


def decl_diff(base: str, sha: str, lean_changes: list[tuple[str, str | None, str]]) -> dict:
    """Added / removed / moved declarations across the changed Lean files."""
    before: dict[str, dict] = {}
    after: dict[str, dict] = {}
    for status, old, new in lean_changes:
        if old and status != "A":
            t = git_show(base, old)
            if t is not None:
                for k, v in lean_decls(t).items():
                    before[k] = {**v, "path": old}
        if new and status != "D":
            t = git_show(sha, new)
            if t is not None:
                for k, v in lean_decls(t).items():
                    after[k] = {**v, "path": new}
    removed = {k: v for k, v in before.items() if k not in after}
    added = {k: v for k, v in after.items() if k not in before}
    # a "move" is the same short name leaving one namespace/file and appearing in another
    moved = []
    by_short = {}
    for k in added:
        by_short.setdefault(k.rsplit(".", 1)[-1], []).append(k)
    same_kind = {"lemma": "theorem", "abbrev": "def"}
    for k in list(removed):
        cands = by_short.get(k.rsplit(".", 1)[-1], [])
        if (len(cands) == 1 and cands[0] in added
                and same_kind.get(added[cands[0]]["kind"], added[cands[0]]["kind"])
                == same_kind.get(removed[k]["kind"], removed[k]["kind"])):
            moved.append((k, cands[0]))
            del removed[k]
            del added[cands[0]]
    def split(d):
        pub = sorted(k for k, v in d.items() if not v["private"] and v["kind"] != "instance")
        inst = sorted(k for k, v in d.items() if v["kind"] == "instance" and not v["private"])
        priv = sum(1 for v in d.values() if v["private"])
        return pub, inst, priv
    a_pub, a_inst, a_priv = split(added)
    r_pub, r_inst, r_priv = split(removed)
    return {
        "added": a_pub, "added_instances": a_inst, "added_private": a_priv,
        "removed": r_pub, "removed_instances": r_inst, "removed_private": r_priv,
        "moved": sorted(moved),
        "before_total": len(before), "after_total": len(after),
    }


# ---------------------------------------------------------------------------- debt

ZERO_DEBT = {"set_options": 0, "file_level": 0, "erw": 0, "sorry": 0, "maxHeartbeats_sum": 0,
             "sites": {"set_option": [], "erw": [], "sorry": []}}


def debt_at(rev: str, cache: dict) -> dict | None:
    """Debt counts and site keys at `rev`, via the dashboard scanner on an extracted tree.

    A commit without a `CFT/` directory (the scaffold commits before the port) has zero
    debt; only a genuine archive/scan failure returns None."""
    key = f"debt:{SCANNER_ID}:{rev}"
    if key in cache:
        return cache[key]
    if rev == EMPTY_TREE:
        return json.loads(json.dumps(ZERO_DEBT))
    if subprocess.run(["git", "cat-file", "-e", f"{rev}:CFT"], cwd=REPO,
                      capture_output=True).returncode != 0:
        cache[key] = json.loads(json.dumps(ZERO_DEBT))
        return cache[key]
    tmp = Path(tempfile.mkdtemp(prefix="cft-radar-"))
    try:
        proc = subprocess.run(["git", "archive", rev, "CFT"], cwd=REPO, capture_output=True)
        if proc.returncode != 0:
            return None
        tar = subprocess.run(["tar", "-x", "-C", str(tmp)], input=proc.stdout, capture_output=True)
        if tar.returncode != 0 or not (tmp / "CFT").exists():
            return None
        try:
            _, occ, sorries, erws = generate.scan_files(tmp / "CFT")
        except UnicodeDecodeError as exc:
            print(f"  WARNING: {rev[:7]}: non-UTF-8 .lean file, debt not computed ({exc})",
                  file=sys.stderr)
            return None
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    hb = 0
    for o in occ:
        if o["option"] == "maxHeartbeats":
            try:
                hb += int(o["value"])
            except ValueError:
                pass
    info = {
        "set_options": len(occ),
        "file_level": sum(1 for o in occ if o["scope"] == "file"),
        "erw": len(erws),
        "sorry": len(sorries),
        "maxHeartbeats_sum": hb,
        "sites": {
            "set_option": [[o["path"], o["option"], o["value"], o["decl"] or "", o["scope"]]
                           for o in occ],
            "erw": [[e["path"], e["decl"] or "", e["stmt"]] for e in erws],
            "sorry": [[s["path"], s["decl"] or ""] for s in sorries],
        },
    }
    cache[key] = info
    return info


def site_delta(before: list, after: list, group) -> tuple[list, list]:
    """(sites added, sites removed), counted per *group*.

    `group(site)` drops what may legitimately change in place without being a new site — the
    covered declaration's name for a `set_option`, the statement text of an `erw` — so a
    rename or an edited rewrite is not reported as a regression. A site is listed as added
    only while its group has grown, and as removed only while its group has shrunk."""
    b, a = Counter(tuple(x) for x in before), Counter(tuple(x) for x in after)
    gb, ga = Counter(group(x) for x in b.elements()), Counter(group(x) for x in a.elements())
    grown = Counter({g: ga[g] - gb[g] for g in set(ga) | set(gb) if ga[g] > gb[g]})
    shrunk = Counter({g: gb[g] - ga[g] for g in set(ga) | set(gb) if gb[g] > ga[g]})
    added, removed = [], []
    for s in sorted((a - b).elements()):
        g = group(s)
        if grown[g] > 0:
            added.append(list(s))
            grown[g] -= 1
    for s in sorted((b - a).elements()):
        g = group(s)
        if shrunk[g] > 0:
            removed.append(list(s))
            shrunk[g] -= 1
    return added, removed


GROUP_SET_OPTION = lambda s: (s[0], s[1], s[2], s[4])  # noqa: E731  path, option, value, scope
GROUP_DECL = lambda s: (s[0], s[1])                     # noqa: E731  path, decl


# --------------------------------------------------------------------- toolchain

def mathlib_rev(rev: str) -> str | None:
    text = git_show(rev, "lake-manifest.json")
    if not text:
        return None
    try:
        data = json.loads(text)
        pkgs = data.get("packages") if isinstance(data, dict) else None
        for p in pkgs or []:
            if isinstance(p, dict) and p.get("name") == "mathlib":
                return p.get("rev")
    except (ValueError, TypeError, AttributeError):
        return None
    return None


def toolchain(rev: str) -> str | None:
    text = git_show(rev, "lean-toolchain")
    return text.strip() if text else None


def mathlib_commit_count(old: str, new: str) -> int | None:
    """Upstream commits between two Mathlib revs: the local checkout when there is one
    (a built tree), else the GitHub compare API (the CI runner has no checkout)."""
    ml = REPO / ".lake" / "packages" / "mathlib"
    if (ml / ".git").exists():
        proc = subprocess.run(["git", "-C", str(ml), "rev-list", "--count", f"{old}..{new}"],
                              capture_output=True, text=True)
        if proc.returncode == 0:
            try:
                return int(proc.stdout.strip())
            except ValueError:
                pass
    out = gh("api", f"repos/leanprover-community/mathlib4/compare/{old}...{new}",
             "-q", ".total_commits")
    if out:
        try:
            return int(out.strip())
        except ValueError:
            return None
    return None


def milestones() -> dict[str, str]:
    try:
        data = json.loads((DASHBOARD / "roadmap.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    out = {}
    for m in data.get("milestones", []):
        proc = subprocess.run(["git", "rev-parse", "--verify", "-q", f"{m['commit']}^{{commit}}"],
                              cwd=REPO, capture_output=True, text=True)
        if proc.returncode == 0:
            out[proc.stdout.strip()] = m["label"]
    return out


def is_ancestor(a: str, b: str) -> bool:
    return subprocess.run(["git", "merge-base", "--is-ancestor", a, b], cwd=REPO,
                          capture_output=True).returncode == 0


def landing_milestones(sha: str, base: str, marks: dict[str, str]) -> list[str]:
    """Milestones this landing brought onto the branch: the commit itself, or a commit
    inside the merged branch (reachable from the landing, not from its first parent)."""
    labels = []
    for m, label in marks.items():
        if m == sha:
            labels.append(label)
        elif base != EMPTY_TREE and is_ancestor(m, sha) and not is_ancestor(m, base):
            labels.append(label)
    return labels


# ----------------------------------------------------------------------- assess

def assess(landing: dict, cache: dict, marks: dict[str, str],
           ci_override: dict | None = None) -> dict:
    sha, base = landing["sha"], landing["parent"]
    status_lines = git("-c", "core.quotePath=false", "diff", "--name-status", "-M", base,
                       sha).splitlines()
    changes: list[tuple[str, str | None, str]] = []
    for line in status_lines:
        parts = line.split("\t")
        st = parts[0][0]
        if st == "R":
            changes.append(("R", parts[1], parts[2]))
        elif st == "D":
            changes.append(("D", parts[1], parts[1]))
        elif st == "A":
            changes.append(("A", None, parts[1]))
        else:
            changes.append(("M", parts[1], parts[1]))
    lean = [c for c in changes if c[2].endswith(".lean")]
    lean_add = lean_del = other_add = other_del = 0
    for line in git("-c", "core.quotePath=false", "diff", "--numstat", "-M", base,
                    sha).splitlines():
        a, d, path = line.split("\t", 2)
        if a == "-":
            continue
        if path.endswith(".lean"):
            lean_add, lean_del = lean_add + int(a), lean_del + int(d)
        else:
            other_add, other_del = other_add + int(a), other_del + int(d)

    decls = decl_diff(base, sha, lean) if lean else None

    debt_b, debt_a = debt_at(base, cache), debt_at(sha, cache)
    debt = None
    if debt_b is not None and debt_a is not None:
        # a renamed file keeps its sites: compare them under the new path (copy — debt_b is cached)
        renames = {c[1]: c[2] for c in changes if c[0] == "R"}
        sites_b = {k: [[renames.get(x[0], x[0]), *x[1:]] for x in v] for k, v in debt_b["sites"].items()}
        so_added, so_removed = site_delta(sites_b["set_option"], debt_a["sites"]["set_option"], GROUP_SET_OPTION)
        erw_added, erw_removed = site_delta(sites_b["erw"], debt_a["sites"]["erw"], GROUP_DECL)
        sorry_added, sorry_removed = site_delta(sites_b["sorry"], debt_a["sites"]["sorry"], GROUP_DECL)
        # a file-level flag converted into `set_option … in` sites is narrowed, not added
        gone_file = {(s[0], s[1], s[2]) for s in so_removed if s[4] == "file"}
        narrowed = [s for s in so_added if s[4] == "scoped" and (s[0], s[1], s[2]) in gone_file]
        so_added = [s for s in so_added if s not in narrowed]
        debt = {
            "before": {k: debt_b[k] for k in ("set_options", "file_level", "erw", "sorry", "maxHeartbeats_sum")},
            "after": {k: debt_a[k] for k in ("set_options", "file_level", "erw", "sorry", "maxHeartbeats_sum")},
            "set_option_added": so_added, "set_option_removed": len(so_removed),
            "set_option_narrowed": len(narrowed),
            "erw_added": erw_added, "erw_removed": len(erw_removed),
            "sorry_added": sorry_added, "sorry_removed": len(sorry_removed),
        }
        debt["delta"] = {k: debt["after"][k] - debt["before"][k] for k in debt["after"]}

    ml_b, ml_a = mathlib_rev(base), mathlib_rev(sha)
    tc_b, tc_a = toolchain(base), toolchain(sha)
    mathlib = None
    if ml_a and ml_b != ml_a:
        mathlib = {"before": ml_b, "after": ml_a,
                   "commits": mathlib_commit_count(ml_b, ml_a) if ml_b else None}
    tc = {"before": tc_b, "after": tc_a} if tc_a and tc_b != tc_a else None

    formathlib = {
        "added": sorted(c[2] for c in changes if c[0] == "A" and c[2].startswith("CFT/ForMathlib/")),
        "removed": sorted(c[1] for c in changes if c[0] == "D" and c[1].startswith("CFT/ForMathlib/")),
    }

    pr = pr_info(landing["pr_number"], cache) if landing["pr_number"] else None
    ci = ci_override if ci_override is not None else ci_for(sha, cache)
    labels = landing_milestones(sha, base, marks)

    # per-module build benchmark, when both trees were measured (dashboard/bench/<sha>.json)
    bench_cmp = None
    b_base, b_head = bench.load(base) if base != EMPTY_TREE else None, bench.load(sha)
    if b_base and b_head:
        c = bench.compare(b_base, b_head)
        bench_cmp = c if c["comparable"] else None

    flags: list[str] = []
    if tc:
        old = (tc['before'] or '∅').split(':')[-1]
        flags.append(f"toolchain {old} → {tc['after'].split(':')[-1]}")
    if mathlib:
        n = f" ({mathlib['commits']} commits)" if mathlib.get("commits") is not None else ""
        flags.append(f"Mathlib bump {(mathlib['before'] or '∅')[:8]} → {mathlib['after'][:8]}{n}")
    if debt:
        d = debt["delta"]
        if d["sorry"]:
            flags.append(f"sorry {d['sorry']:+d}")
        if debt["set_option_added"]:
            fl = sum(1 for s in debt["set_option_added"] if s[4] == "file")
            flags.append(f"⚠ {len(debt['set_option_added'])} set_option added"
                         + (f" ({fl} file-level)" if fl else ""))
        if debt["set_option_narrowed"]:
            flags.append(f"{debt['set_option_narrowed']} flags narrowed to declarations")
        if d["set_options"] < 0:
            flags.append(f"set_option {d['set_options']:+d}")
        if debt["erw_added"]:
            flags.append(f"⚠ {len(debt['erw_added'])} erw added")
        if d["erw"] < 0:
            flags.append(f"erw {d['erw']:+d}")
    if decls and decls["removed"]:
        flags.append(f"{len(decls['removed'])} declarations removed")
    if decls and decls["moved"]:
        flags.append(f"{len(decls['moved'])} moved")
    if len(lean) >= MANY_LEAN_FILES:
        flags.append(f"{len(lean)} Lean files")
    if formathlib["added"]:
        flags.append(f"{len(formathlib['added'])} ForMathlib file(s) staged")
    if formathlib["removed"]:
        flags.append(f"{len(formathlib['removed'])} ForMathlib file(s) retired")
    if ci and ci.get("conclusion") not in (None, "success"):
        flags.append(f"CI {ci['conclusion']}")
    if bench_cmp:
        sig = [r for r in bench_cmp["significant"] if r.get("kind") == "changed"]
        slower = sum(1 for r in sig if r["pct"] > 0)
        faster = len(sig) - slower
        tot = bench_cmp["totals"][0]["pct"]
        if sig or (tot is not None and abs(tot) >= bench_cmp["threshold"]):
            flags.append(f"build {tot:+.1f}%" + (f" · {slower} slower" if slower else "")
                         + (f" · {faster} faster" if faster else ""))
    if labels:
        flags.append("milestone: " + ", ".join(labels))

    return {
        **landing,
        "title": (pr["title"] if pr else landing["subject"]).strip(),
        "url": f"{REPO_URL}/commit/{sha}",
        "pr": pr,
        "files": {"lean": len(lean), "total": len(changes),
                  "renamed": [(c[1], c[2]) for c in changes if c[0] == "R"]},
        "lines": {"lean_add": lean_add, "lean_del": lean_del,
                  "other_add": other_add, "other_del": other_del},
        "decls": decls, "debt": debt, "mathlib": mathlib, "toolchain": tc,
        "formathlib": formathlib, "ci": ci, "milestone": ", ".join(labels) or None,
        "bench": bench_cmp,
        "flags": flags, "significant": bool(flags),
    }


# ---------------------------------------------------------------------- render

def fmt_delta(n: int) -> str:
    return f"{n:+d}" if n else "±0"


def gh_blob(path: str, sha: str, line: int | None = None) -> str:
    return f"{REPO_URL}/blob/{sha}/{path}" + (f"#L{line}" if line else "")


ZULIP_MAX = 10_000  # Zulip's MAX_MESSAGE_LENGTH


def entry_lines(e: dict, *, zulip: bool = False) -> list[str]:
    """The body of one entry as Markdown lines (GitHub and Zulip dialects agree here).
    A blank line is a paragraph break; a ``` fence is a code block."""
    site_cap, list_cap = (5, 10) if zulip else (SITE_CAP, LIST_CAP)
    L: list[str] = []
    who = e["author"]
    if e["pr"] and e["pr"].get("author"):
        who = f"[{e['pr']['author']}](https://github.com/{e['pr']['author']})"
    head = f"[`{e['short']}`]({e['url']}) · {e['date'][:10]} · {who}"
    if e["pr"]:
        head += f" · [PR #{e['pr']['number']}]({e['pr']['url']})"
    elif e["pr_number"]:
        head += f" · PR #{e['pr_number']}"
    if e["ci"]:
        c = e["ci"]
        mins = f" in {c['minutes']:g} min" if c.get("minutes") is not None else ""
        head += f" · CI [{c.get('conclusion') or 'unknown'}{mins}]({c['url']})" if c.get("url") \
            else f" · CI {c.get('conclusion') or 'unknown'}{mins}"
    L.append(head)
    if e["flags"]:
        L.append("")
        L.append("**" + " · ".join(e["flags"]) + "**")
    if e.get("bench"):
        L.append("")
        L.append("```diff")
        L.extend(bench.render_table(e["bench"], title=None).splitlines())
        L.append("```")
        L.append("")
    f, ln = e["files"], e["lines"]
    L.append(f"- files: {f['total']} ({f['lean']} Lean) · Lean lines +{ln['lean_add']}/−{ln['lean_del']}"
             f" · other +{ln['other_add']}/−{ln['other_del']}")
    if e["toolchain"]:
        L.append(f"- toolchain: `{e['toolchain']['before'] or '∅'}` → `{e['toolchain']['after']}`")
    if e["mathlib"]:
        m = e["mathlib"]
        cmp = f"{MATHLIB_URL}/compare/{m['before']}...{m['after']}" if m["before"] else \
            f"{MATHLIB_URL}/commit/{m['after']}"
        n = f", {m['commits']} upstream commits" if m.get("commits") is not None else ""
        L.append(f"- Mathlib: `{(m['before'] or '∅')[:10]}` → [`{m['after'][:10]}`]({cmp}){n}")
    d = e["debt"]
    if d:
        b, a, dl = d["before"], d["after"], d["delta"]
        L.append(f"- debt: set_option {b['set_options']} → {a['set_options']} ({fmt_delta(dl['set_options'])})"
                 f", file-level {b['file_level']} → {a['file_level']}"
                 f", erw {b['erw']} → {a['erw']} ({fmt_delta(dl['erw'])})"
                 f", sorry {b['sorry']} → {a['sorry']} ({fmt_delta(dl['sorry'])})"
                 f", Σ maxHeartbeats {b['maxHeartbeats_sum']:,} → {a['maxHeartbeats_sum']:,}")
        for label, key in (("set_option", "set_option_added"), ("erw", "erw_added"),
                           ("sorry", "sorry_added")):
            added = d[key]
            if added:
                L.append(f"- ⚠ {label} sites added ({len(added)}):")
                for s in added[:site_cap]:
                    path, decl = s[0], (s[3] if key == "set_option_added" else s[1])
                    what = f"`{s[1]} {s[2]}`" + (" *(file-level)*" if s[4] == "file" else "") \
                        if key == "set_option_added" else (f"`{s[2]}`" if key == "erw_added" else "")
                    where = f"[{path.removeprefix('CFT/')}]({gh_blob(path, e['sha'])})"
                    L.append(f"  - {where} " + (f"`{decl}` " if decl else "") + what)
                if len(added) > site_cap:
                    L.append(f"  - … and {len(added) - site_cap} more")
        removed = [(k, d[k]) for k in ("set_option_removed", "erw_removed", "sorry_removed") if d[k]]
        if removed:
            L.append("- removed: " + ", ".join(
                f"{n} {k.rsplit('_', 1)[0]} site{'s' if n != 1 else ''}" for k, n in removed))
        if d.get("set_option_narrowed"):
            L.append(f"- narrowed: {d['set_option_narrowed']} file-level flags became `set_option … in` sites")
    dc = e["decls"]
    if dc:
        parts = []
        if dc["added"] or dc["added_instances"] or dc["added_private"]:
            parts.append(f"+{len(dc['added'])} public"
                         + (f", +{len(dc['added_instances'])} instances" if dc["added_instances"] else "")
                         + (f", +{dc['added_private']} private" if dc["added_private"] else ""))
        if dc["removed"] or dc["removed_instances"] or dc["removed_private"]:
            parts.append(f"−{len(dc['removed'])} public"
                         + (f", −{len(dc['removed_instances'])} instances" if dc["removed_instances"] else "")
                         + (f", −{dc['removed_private']} private" if dc["removed_private"] else ""))
        if dc["moved"]:
            parts.append(f"{len(dc['moved'])} moved")
        if parts:
            L.append(f"- declarations: {' · '.join(parts)} (in the {e['files']['lean']} touched files:"
                     f" {dc['before_total']} → {dc['after_total']})")
        for label, names in (("removed", dc["removed"]), ("added", dc["added"])):
            if names:
                shown = ", ".join(f"`{n}`" for n in names[:list_cap])
                more = f", … {len(names) - list_cap} more" if len(names) > list_cap else ""
                L.append(f"  - {label}: {shown}{more}")
        if dc["moved"]:
            shown = ", ".join(f"`{a}` → `{b}`" for a, b in dc["moved"][:list_cap])
            more = f", … {len(dc['moved']) - list_cap} more" if len(dc["moved"]) > list_cap else ""
            L.append(f"  - moved: {shown}{more}")
    if e["files"]["renamed"]:
        shown = ", ".join(f"`{a}` → `{b}`" for a, b in e["files"]["renamed"][:list_cap])
        L.append(f"- files renamed: {shown}")
    fm = e["formathlib"]
    if fm["added"]:
        L.append("- ForMathlib staged: " + ", ".join(f"`{p}`" for p in fm["added"][:list_cap]))
    if fm["removed"]:
        L.append("- ForMathlib retired: " + ", ".join(f"`{p}`" for p in fm["removed"][:list_cap]))
    if e.get("preview"):
        L.append(f"- *preview of `{e['preview']['base'][:7]}..{e['preview']['head'][:7]}`, not a landing*")
    return L


def render_md(entries: list[dict], tip: str, tip_date: str) -> str:
    out = [
        "# Change radar — what landed on `main`",
        "",
        f"History of `main` up to [`{tip}`]({REPO_URL}/commit/{tip}) ({tip_date[:10]}) · one entry per"
        f" landing (merged PR or direct push), newest first · feed: [`radar.atom`](radar.atom) ·"
        f" build benchmarks: [`BENCH.md`](BENCH.md) · regenerate with `python3 dashboard/tools/radar.py`"
        f" (also run by `dashboard/generate.py`).",
        "",
        "> Every number is recomputed from git on each run — nothing here is hand-written."
        " Debt counts use the dashboard scanner; ⚠ marks a landing that *added* debt."
        " The `diff` block is the per-module build benchmark against the parent landing"
        " (`dashboard/tools/bench.py`, TechDebt.md Part II §17), present when both were measured."
        " Bold line = why the landing is significant; entries without one are doc/infra-only.",
        "",
    ]
    sig = sum(1 for e in entries if e["significant"])
    out.append(f"{len(entries)} landings · {sig} significant")
    out.append("")
    for e in entries:
        mark = "" if e["significant"] else " *(quiet)*"
        out.append(f"## {e['title']}{mark}")
        out.append("")
        out.extend(entry_lines(e))
        out.append("")
    return "\n".join(out).rstrip() + "\n"


def md_inline_to_html(s: str) -> str:
    """Inline Markdown subset → HTML. Code spans are tokenised first so nothing inside
    them is interpreted as a link, bold, or italic marker."""
    def prose(t: str) -> str:
        t = html.escape(t, quote=False)
        t = re.sub(r"\[([^\]]+)\]\(([^)]+)\)", r'<a href="\2">\1</a>', t)
        t = re.sub(r"\*\*([^*]+)\*\*", r"<b>\1</b>", t)
        t = re.sub(r"(?<!\*)\*([^*]+)\*(?!\*)", r"<i>\1</i>", t)
        return t
    parts = re.split(r"`([^`]+)`", s)  # odd indices are code-span bodies
    return "".join(f"<code>{html.escape(p, quote=False)}</code>" if i % 2 else prose(p)
                   for i, p in enumerate(parts))


def lines_to_html(lines: list[str]) -> str:
    """Entry lines → HTML: paragraphs, properly nested lists (a child <ul> lives inside its
    parent <li>), blank lines as paragraph breaks, ``` fences as <pre>."""
    out: list[str] = []
    open_li: list[bool] = []  # one flag per open <ul>: is its current <li> still open?
    fence: list[str] | None = None

    def close_to(depth: int) -> None:
        while len(open_li) > depth:
            if open_li[-1]:
                out.append("</li>")
            out.append("</ul>")
            open_li.pop()

    for line in lines:
        if line.startswith("```"):
            if fence is None:
                close_to(0)
                fence = []
            else:
                out.append("<pre>" + html.escape("\n".join(fence), quote=False) + "</pre>")
                fence = None
            continue
        if fence is not None:
            fence.append(line)
            continue
        if not line.strip():
            close_to(0)
            continue
        m = re.match(r"^( *)- (.*)$", line)
        if m:
            depth = len(m.group(1)) // 2 + 1
            close_to(depth)
            while len(open_li) < depth:
                out.append("<ul>")
                open_li.append(False)
            if open_li[-1]:
                out.append("</li>")
            out.append(f"<li>{md_inline_to_html(m.group(2))}")
            open_li[-1] = True
        else:
            close_to(0)
            out.append(f"<p>{md_inline_to_html(line)}</p>")
    if fence is not None:
        out.append("<pre>" + html.escape("\n".join(fence), quote=False) + "</pre>")
    close_to(0)
    return "\n".join(out)


def render_atom(entries: list[dict]) -> str:
    updated = entries[0]["date"] if entries else datetime.now(timezone.utc).isoformat()
    x = html.escape
    out = [
        '<?xml version="1.0" encoding="utf-8"?>',
        '<feed xmlns="http://www.w3.org/2005/Atom">',
        f"  <title>CFT_clean change radar</title>",
        f'  <link href="{REPO_URL}/commits/main" rel="alternate"/>',
        f"  <id>tag:github.com,2026:{GITHUB_REPO}/radar</id>",
        f"  <updated>{x(updated)}</updated>",
        "  <subtitle>Landings on main with their effect on the technical-debt counts</subtitle>",
    ]
    for e in entries:
        title = ("★ " if e["significant"] else "") + e["title"]
        if e["flags"]:
            title += " — " + "; ".join(e["flags"])
        out += [
            "  <entry>",
            f"    <title>{x(title)}</title>",
            f'    <link href="{e["url"]}" rel="alternate"/>',
            f"    <id>tag:github.com,2026:{GITHUB_REPO}/commit/{e['sha']}</id>",
            f"    <updated>{x(e['date'])}</updated>",
            f"    <published>{x(e['date'])}</published>",
            f"    <author><name>{x(e['author'])}</name></author>",
            f'    <category term="{"significant" if e["significant"] else "quiet"}"/>',
            f'    <content type="html">{x(lines_to_html(entry_lines(e)))}</content>',
            "  </entry>",
        ]
    out.append("</feed>")
    return "\n".join(out) + "\n"


def render_zulip(e: dict) -> str:
    star = "★ " if e["significant"] else ""
    lines = entry_lines(e, zulip=True)
    msg = f"**{star}{e['title']}**\n" + "\n".join(lines)
    if len(msg) > ZULIP_MAX - 200:
        tail = f"- … truncated; full entry in [RADAR.md]({REPO_URL}/blob/main/dashboard/RADAR.md)"
        while lines and len(f"**{star}{e['title']}**\n" + "\n".join(lines + [tail])) > ZULIP_MAX - 200:
            lines.pop()
        msg = f"**{star}{e['title']}**\n" + "\n".join(lines + [tail])
    return msg


# ------------------------------------------------------------------------ zulip

def zulip_request(site: str, email: str, key: str, method: str, path: str, data: dict | None):
    url = site.rstrip("/") + path
    body = urllib.parse.urlencode(data).encode() if data is not None else None
    if method == "GET" and data:
        url += "?" + urllib.parse.urlencode(data)
        body = None
    req = urllib.request.Request(url, data=body, method=method)
    token = base64.b64encode(f"{email}:{key}".encode()).decode()
    req.add_header("Authorization", f"Basic {token}")
    with urllib.request.urlopen(req, timeout=30) as resp:
        return json.loads(resp.read().decode())


def zulip_post(entries: list[dict]) -> int:
    site, email, key = (os.environ.get(k) for k in ("ZULIP_SITE", "ZULIP_BOT_EMAIL", "ZULIP_BOT_API_KEY"))
    stream = os.environ.get("ZULIP_STREAM")
    topic = os.environ.get("ZULIP_TOPIC") or "Change radar"  # an empty secret is "unset"
    if not all((site, email, key, stream)):
        print("zulip: ZULIP_SITE / ZULIP_BOT_EMAIL / ZULIP_BOT_API_KEY / ZULIP_STREAM not all set; "
              "nothing posted", file=sys.stderr)
        return 0
    narrow = json.dumps([{"operator": "stream", "operand": stream},
                         {"operator": "topic", "operand": topic}])
    seen = ""
    try:
        got = zulip_request(site, email, key, "GET", "/api/v1/messages",
                            {"anchor": "newest", "num_before": 200, "num_after": 0,
                             "narrow": narrow, "apply_markdown": "false"})
        seen = "\n".join(m.get("content", "") for m in got.get("messages", []))
    except (OSError, ValueError) as exc:  # URLError, timeouts, resets, bad JSON
        print(f"zulip: could not read the topic ({exc}); refusing to post blind", file=sys.stderr)
        return 2
    posted = 0
    for e in reversed(entries):  # oldest first, so the topic reads chronologically
        if e["sha"][:7] in seen:
            continue
        try:
            zulip_request(site, email, key, "POST", "/api/v1/messages",
                          {"type": "stream", "to": stream, "topic": topic, "content": render_zulip(e)})
            posted += 1
        except (OSError, ValueError) as exc:
            print(f"zulip: post failed for {e['short']}: {exc}", file=sys.stderr)
            return 2
    print(f"zulip: posted {posted} entr{'y' if posted == 1 else 'ies'} to #{stream} > {topic}",
          file=sys.stderr)
    return 0


# ------------------------------------------------------------------------- main

def default_branch() -> str:
    for cand in ("main", "origin/main"):
        if rev_exists(cand):
            return cand
    return "HEAD"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--branch", default=None, help="history to walk (default: main, else HEAD)")
    ap.add_argument("--limit", type=int, default=None, help="newest N landings only")
    ap.add_argument("--since", default=None, help="stop at this rev (exclusive)")
    ap.add_argument("--preview", nargs=2, metavar=("BASE", "HEAD"),
                    help="one synthetic entry for BASE..HEAD (e.g. a pull request); implies --no-write")
    ap.add_argument("--pr", type=int, default=None, help="with --preview: the pull request number")
    ap.add_argument("--json", action="store_true", help="print the entries as JSON")
    ap.add_argument("--summary", action="store_true", help="print the newest entry as Markdown")
    ap.add_argument("--zulip", action="store_true", help="post unseen entries to Zulip (env-configured)")
    ap.add_argument("--zulip-preview", action="store_true",
                    help="print the newest entry exactly as it would be posted to Zulip")
    ap.add_argument("--significant-only", action="store_true",
                    help="drop quiet (doc/infra-only) landings from every output")
    ap.add_argument("--no-write", action="store_true", help="do not rewrite RADAR.md / radar.atom")
    ap.add_argument("--no-gh", action="store_true", help="skip gh lookups (PR titles, CI timing)")
    ap.add_argument("--ci-result", default=None, help="CI conclusion for the newest entry (from the workflow)")
    ap.add_argument("--ci-run-id", default=None, help="CI run id to read the Build job timing from")
    ap.add_argument("--md", type=Path, default=MD_OUT)
    ap.add_argument("--atom", type=Path, default=ATOM_OUT)
    args = ap.parse_args()
    if args.no_gh:
        os.environ["RADAR_NO_GH"] = "1"

    cache = load_cache()
    marks = milestones()

    ci_override = None
    if args.ci_run_id:
        ci_override = ci_from_run(args.ci_run_id) or {}
        ci_override.setdefault("url", f"{REPO_URL}/actions/runs/{args.ci_run_id}")
    if args.ci_result:
        ci_override = {**(ci_override or {}), "conclusion": args.ci_result}
        ci_override.setdefault("minutes", None)

    if args.preview:
        base, head = args.preview
        mb = git("merge-base", base, head).strip()
        full = git("rev-parse", head).strip()
        rec = {"sha": full, "short": full[:7], "parent": mb,
               "author": git("log", "-1", "--format=%an", full).strip(),
               "date": git("log", "-1", "--format=%aI", full).strip(),
               "subject": git("log", "-1", "--format=%s", full).strip(), "body": "",
               "pr_number": args.pr, "branch": None}
        e = assess(rec, cache, marks, ci_override=ci_override)
        e["preview"] = {"base": mb, "head": full}
        e["title"] = f"Preview: {e['title']}"
        entries = [e]
        args.no_write = True
    else:
        branch = args.branch or default_branch()
        recs = landings(branch, args.limit, args.since)
        entries = []
        for i, rec in enumerate(recs):
            e = assess(rec, cache, marks, ci_override=ci_override if i == 0 else None)
            entries.append(e)
            print(f"  {e['short']} {'★' if e['significant'] else ' '} {e['title'][:70]}", file=sys.stderr)
    save_cache(cache)

    if args.significant_only:
        entries = [e for e in entries if e["significant"]]

    rc = 0
    if args.json:
        json.dump(entries, sys.stdout, indent=1, ensure_ascii=False)
        print()
    if args.summary:
        for e in entries:  # every landing in the range (a push may move main by several)
            print(f"### {'★ ' if e['significant'] else ''}{e['title']}\n")
            print("\n".join(entry_lines(e)))
            print()
    if not args.no_write:
        if entries:
            tip, tip_date = entries[0]["short"], entries[0]["date"]
        else:
            tip, tip_date = git("rev-parse", "--short", branch).strip(), ""
        md, atom = args.md.resolve(), args.atom.resolve()
        md.write_text(render_md(entries, tip, tip_date), encoding="utf-8")
        atom.write_text(render_atom(entries), encoding="utf-8")
        print(f"wrote {os.path.relpath(md, REPO)} and {os.path.relpath(atom, REPO)}: "
              f"{len(entries)} landings, {sum(1 for e in entries if e['significant'])} significant",
              file=sys.stderr)
    if args.zulip_preview and entries:
        print(render_zulip(entries[0]))
    if args.zulip:
        rc = zulip_post(entries)
    return rc


if __name__ == "__main__":
    sys.exit(main())
