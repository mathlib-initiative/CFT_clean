#!/usr/bin/env python3
"""Sorry census and gate for the Mathlib master bump.

WHY THIS EXISTS. The ratchet in `bump_status.py` scores a module as repaired
the moment it BUILDS, and a module containing `sorry` builds. So the cheapest
way for a worker to clear its entry from `scripts/bump-broken/` is to hole the
proof out -- and `bump-gate.sh`'s own failure message recommends exactly that
as a fallback. Nothing else in the toolchain counts sorries. Without this check
the reward gradient points straight at gutting the library, and the gate would
report it as progress.

POLICY
  bare `sorry`                        never, anywhere
  `axiom` declaration                 never, anywhere
  `sorry -- BUMP: <why> (<task-id>)`  allowed anywhere during the bump, but the
                                      named task must exist under tasks/
  any other tagged sorry              allowed only where the baseline records
                                      one for that declaration

The baseline is keyed by (module, tag), NOT by line number: repairs move lines
around constantly and a line-keyed baseline would false-positive on every
contribution. Two licensed sorries in the same module with the same tag are
recorded as a count.

    sorry_check.py --check     # gate mode, exit 1 on violation
    sorry_check.py --update    # regenerate scripts/sorry-baseline.json
    sorry_check.py --list      # show the current census
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
BASELINE_DEFAULT = ROOT / "scripts" / "sorry-baseline.json"
TASKS_DIR = ROOT / "tasks"

# `sorry` as a token, not as a prefix of `sorryAx` or a suffix of `my_sorry`.
SORRY = re.compile(r"(?<![A-Za-z0-9_'!?.])sorry(?![A-Za-z0-9_'!?])")
AXIOM = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*axiom\s",
                   re.M)
# The tag is whatever the trailing `--` comment says, normalized to its first
# word: `-- cited: Serre LF VII` -> `cited`. `-- BUMP: ... (task-id)` keeps its
# task id separately.
BUMP_TAG = re.compile(r"--\s*BUMP:\s*.*?\(([^)]+)\)")
TAG_WORD = re.compile(r"--\s*([A-Za-z][A-Za-z-]*)")


def strip_comments(text: str) -> str:
    """Blank out Lean comments, preserving line structure and column offsets.

    Lean block comments nest, so a depth counter is required -- a regex for
    `/-.*?-/` would end the outer comment at the first inner `-/` and expose
    commented-out code as live. Characters are replaced with spaces rather than
    deleted so that line numbers and columns survive for error reporting.
    """
    out = list(text)
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0 and text.startswith("/-", i):
            depth = 1
            out[i] = out[i + 1] = " "
            i += 2
        elif depth > 0:
            if text.startswith("/-", i):
                depth += 1
                out[i] = out[i + 1] = " "
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out[i] = out[i + 1] = " "
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif text.startswith("--", i):
            # Line comment: LEFT INTACT on purpose. The tag that licenses a
            # sorry lives here (`sorry -- cited: ...`), so it has to survive.
            # Callers must split each line at `--` and search for the token
            # only in the code part -- CFT's prose discusses "sorry" constantly
            # ("proved sorry-free", "the tagged sorry"), and counting those
            # would report 53 sorries where there are 7.
            while i < n and text[i] != "\n":
                i += 1
        else:
            i += 1
    return "".join(out)


def split_code_comment(line: str) -> tuple[str, str]:
    """`foo := sorry -- cited: X` -> (`foo := sorry `, `-- cited: X`)."""
    idx = line.find("--")
    return (line, "") if idx < 0 else (line[:idx], line[idx:])


def census() -> tuple[dict[str, int], list[dict], list[dict]]:
    """Returns (counts keyed `module\ttag`, every occurrence, axiom violations)."""
    counts: dict[str, int] = {}
    occurrences: list[dict] = []
    axioms: list[dict] = []
    files = sorted((ROOT / "CFT").rglob("*.lean"))
    if (ROOT / "CFT.lean").exists():
        files.append(ROOT / "CFT.lean")
    for f in files:
        rel = f.relative_to(ROOT).as_posix()
        module = rel[:-5].replace("/", ".")
        stripped = strip_comments(f.read_text(encoding="utf-8", errors="replace"))
        for m in AXIOM.finditer(stripped):
            axioms.append({"module": module, "file": rel,
                           "line": stripped.count("\n", 0, m.start()) + 1})
        for line_no, line in enumerate(stripped.splitlines(), start=1):
            code, comment = split_code_comment(line)
            for _ in SORRY.finditer(code):
                bump = BUMP_TAG.search(comment)
                if bump:
                    tag, task = "BUMP", bump.group(1).strip()
                else:
                    tw = TAG_WORD.search(comment)
                    tag, task = (tw.group(1) if tw else ""), None
                occurrences.append({"module": module, "file": rel, "line": line_no,
                                    "tag": tag, "task": task, "text": line.strip()[:160]})
                if tag != "BUMP":
                    counts[f"{module}\t{tag}"] = counts.get(f"{module}\t{tag}", 0) + 1
    return counts, occurrences, axioms


def known_task_ids() -> set[str]:
    if not TASKS_DIR.is_dir():
        return set()
    return {p.stem for p in TASKS_DIR.glob("*.yaml")}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--baseline", default=str(BASELINE_DEFAULT))
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--update", action="store_true")
    ap.add_argument("--list", action="store_true")
    args = ap.parse_args()

    counts, occurrences, axioms = census()
    baseline_path = pathlib.Path(args.baseline)

    if args.list:
        for o in sorted(occurrences, key=lambda o: (o["file"], o["line"])):
            print(f"{o['tag'] or 'BARE':18} {o['file']}:{o['line']}  {o['text']}")
        print(f"total {len(occurrences)} sorries, {len(axioms)} axioms")

    if args.update:
        baseline_path.write_text(json.dumps({"licensed": counts}, indent=2, sort_keys=True) + "\n")
        print(f"sorry baseline updated: {sum(counts.values())} licensed sorries "
              f"in {len({k.split(chr(9))[0] for k in counts})} modules -> {baseline_path}")

    if args.check:
        ok = True
        licensed: dict[str, int] = {}
        if baseline_path.is_file():
            licensed = json.loads(baseline_path.read_text()).get("licensed", {})
        else:
            print(f"SORRY GATE FAIL: no baseline at {baseline_path}")
            return 1

        bare = [o for o in occurrences if not o["tag"]]
        if bare:
            print(f"SORRY GATE FAIL: {len(bare)} bare `sorry` (no tag) -- never permitted:")
            for o in bare[:20]:
                print(f"  {o['file']}:{o['line']}  {o['text']}")
            ok = False

        if axioms:
            print(f"SORRY GATE FAIL: {len(axioms)} `axiom` declaration(s) -- never permitted:")
            for a in axioms[:20]:
                print(f"  {a['file']}:{a['line']}")
            ok = False

        ids = known_task_ids()
        orphan_bumps = [o for o in occurrences
                        if o["tag"] == "BUMP" and (o["task"] or "") not in ids]
        if orphan_bumps:
            print(f"SORRY GATE FAIL: {len(orphan_bumps)} `sorry -- BUMP:` naming a task that does "
                  "not exist under tasks/ -- file the child task in the same contribution:")
            for o in orphan_bumps[:20]:
                print(f"  {o['file']}:{o['line']}  task={o['task']!r}  {o['text']}")
            ok = False

        grown = sorted(k for k, v in counts.items() if v > licensed.get(k, 0))
        if grown:
            print(f"SORRY GATE FAIL: {len(grown)} (module, tag) pair(s) gained sorries over the "
                  "baseline -- only `BUMP:`-tagged holes may be added during the bump:")
            for k in grown[:20]:
                mod, tag = k.split("\t")
                print(f"  {mod}  tag={tag or 'BARE'}  {licensed.get(k, 0)} -> {counts[k]}")
            ok = False

        if ok:
            n_bump = sum(1 for o in occurrences if o["tag"] == "BUMP")
            total_licensed = sum(counts.values())
            print(f"SORRY GATE PASS: {total_licensed} licensed sorries (baseline "
                  f"{sum(licensed.values())}), {n_bump} tagged BUMP holes, 0 bare, 0 axioms")
        return 0 if ok else 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
