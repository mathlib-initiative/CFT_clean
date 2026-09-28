#!/usr/bin/env python3
"""Heartbeat profile of ONE declaration, without touching the file.

    python3 dashboard/tools/hbprof.py CFT/Foundations/ChangeOfGroup.lean infTransCoeffIso [--keep]

Makes a scratch copy of the file truncated right after the declaration, inserts
`set_option trace.profiler true` + `trace.profiler.useHeartbeats true` + `diagnostics` in front of
the declaration's `set_option`/attribute/docstring stack (NOT `#count_heartbeats`, which Edison
found unstable and sometimes misleading — the total is read off the profiler's root node), elaborates it with the lakefile's
`[leanOptions]` (which `lake env lean` does not apply by itself), and aggregates the trace tree:
total heartbeats, cost per tactic step, top instance-synthesis goals, top top-level defeq problems,
top `whnf` targets and the `diagnostics` counters.  Units: 1 = 1000 raw heartbeats = the unit of
`maxHeartbeats` (default budget 200000).  See TechDebt.md Part II §15.
"""
from __future__ import annotations
import os, re, subprocess, sys, tempfile
from collections import defaultdict
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
LAKE_OPTS = ["-Dpp.unicode.fun=true", "-DrelaxedAutoImplicit=false",
             "-Dweak.linter.mathlibStandardSet=true", "-DmaxSynthPendingDepth=3"]
INSTR = ("set_option trace.profiler true in\nset_option trace.profiler.useHeartbeats true in\n"
         "set_option trace.profiler.threshold 20 in\nset_option diagnostics true in\n"
         "set_option diagnostics.threshold 100 in\n")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable |private |protected |nonrec |unsafe |scoped |local )*"
                  r"(?:theorem|lemma|def|abbrev|instance|structure|class|irreducible_def|opaque)\s+([\w'.₀-₉]+)")
CMD = re.compile(r"^(theorem|lemma|def|instance|abbrev|noncomputable|private|protected|structure|class|inductive|"
                 r"example|open|section|end|namespace|variable|attribute|set_option|omit|include|universe|@\[|/--|/-!|"
                 r"--|#|alias|macro|syntax|elab|initialize|mutual|scoped|local|irreducible_def|opaque|axiom)")

def find_decl(lines, name):
    for i, l in enumerate(lines):
        m = DECL.match(l)
        if m and m.group(1) == name: return i
    sys.exit(f"declaration {name!r} not found")

def stack_start(lines, i):
    """walk up over `... in` lines, attributes, docstrings and comments attached to the declaration"""
    s = i
    while s > 0:
        p = lines[s - 1].rstrip()
        # `-/` before `--`: docstrings here end on `-- blueprint.tex … -/` (TechDebt §9 trap 2, §F8)
        if p.endswith("-/"):                        # docstring: walk to its start
            j = s - 1
            while j >= 0 and not lines[j].lstrip().startswith("/--"): j -= 1
            if j >= 0 and lines[j].lstrip().startswith("/--"): s = j; continue
        if re.match(r"^\s*(set_option|open|attribute|omit|include)\b.*\bin$", p) or p.startswith("@[") or p.startswith("--"):
            s -= 1; continue
        break
    return s

def decl_end(lines, i):
    e = i + 1
    while e < len(lines) and not (lines[e] and not lines[e][0].isspace() and CMD.match(lines[e])): e += 1
    return e

def open_sections(lines, upto):
    st = []
    for l in lines[:upto]:
        m = re.match(r"^(section|namespace)\s*([\w.]*)", l)
        if m: st.append((m.group(1), m.group(2)))
        elif re.match(r"^end\b", l) and st: st.pop()
    return st

def run(path, name, keep):
    src = (REPO / path).read_text(encoding="utf-8").split("\n")
    i = find_decl(src, name); s = stack_start(src, i); e = decl_end(src, i)
    body = src[:s] + INSTR.rstrip("\n").split("\n") + src[s:e]
    body += [""] + [f"end {n}".rstrip() for k, n in reversed(open_sections(src, e))] + [""]
    tmp = Path(tempfile.mkdtemp(prefix="hbprof-")) / (Path(path).stem + "_" + name.replace(".", "_") + ".lean")
    tmp.write_text("\n".join(body), encoding="utf-8")
    proc = subprocess.run(["lake", "env", "lean", *LAKE_OPTS, str(tmp)], cwd=REPO, capture_output=True, text=True)
    out = proc.stdout + proc.stderr
    if keep: (tmp.with_suffix(".out")).write_text(out); print(f"scratch: {tmp} (+ .out)")
    errs = [l for l in out.split("\n") if ": error:" in l]
    for l in errs[:5]: print("ERROR", l[:200])
    aggregate(out.split("\n"), name)
    if not keep: tmp.unlink(missing_ok=True)

PAT = re.compile(r"^(\s*)\[([\w.]+)\] \[([0-9.]+)\] (?:✅️|❌️|✅|❌)?\s*(.*)$")
def aggregate(lines, name):
    # the declaration's own node: an `[Elab.command]` line (its first line may be an attribute or a
    # docstring, so look a few lines ahead for the name) that is not one of the wrapper commands
    start = None
    for k, l in enumerate(lines):
        if not (l.startswith("[Elab.command]") and "set_option" not in l): continue
        span = [l]                                   # this node's message: up to the next trace node
        for x in lines[k + 1:k + 40]:
            if PAT.match(x): break
            span.append(x)
        if any(re.search(rf"\b{re.escape(name)}\b", x) for x in span): start = k; break
    if start is None: print("no profiler tree found"); return
    root = PAT.match(lines[start])
    total = float(root.group(3)) / 1000
    # theorem proofs are elaborated asynchronously: their cost sits in separate top-level
    # `[Elab.async] … elaborating proof of <name>` nodes, not under the command's root
    async_hb = sum(float(m.group(1)) / 1000 for m in re.finditer(
        r"^\[Elab\.async\] \[([0-9.]+)\] (?:✅️|❌️)?\s*elaborating proof of \S*" + re.escape(name) + r"\b",
        "\n".join(lines), re.M))
    print(f"\n{name}: {total + async_hb:.0f} heartbeats (units of 1000; command root {total:.0f}"
          f"{f' + async proof {async_hb:.0f}' if async_hb else ''}; default maxHeartbeats 200000)")
    starts = [start] + [k for k, l in enumerate(lines)
                        if re.match(r"^\[Elab\.async\] \[[0-9.]+\] (?:✅️|❌️)?\s*elaborating proof of \S*"
                                    + re.escape(name) + r"\b", l)]
    nodes = []; stack = []
    for k in range(start, len(lines)):
        m = PAT.match(lines[k])
        if not m: continue
        ind = len(m.group(1))
        if k > start and ind == 0 and k not in starts: break
        if k in starts and k != start: stack = []
        while stack and stack[-1][1] >= ind: stack.pop()
        nodes.append((ind, m.group(2), float(m.group(3)) / 1000, re.sub(r"\s+", " ", m.group(4)), stack[-1][0] if stack else None))
        stack.append((len(nodes) - 1, ind))
    def anc(n, cls):
        p = nodes[n][4]
        while p is not None:
            if nodes[p][1] == cls: return True
            p = nodes[p][4]
        return False
    print("\n-- phases (children of the declaration)")
    for ind, cls, hb, msg, p in nodes:
        if p == 0 and hb >= 20: print(f"  {hb:8.0f}  {cls} {msg[:80]}")
    print("\n-- tactic steps >= 50 (indent = nesting)")
    for ind, cls, hb, msg, p in nodes:
        if cls == "Elab.step" and hb >= 50 and not msg.startswith("expected type"): print(f"  {hb:8.0f}  {'  ' * (ind // 4)}{msg[:100]}")
    for title, cls, excl in [("instance-synthesis goals (top level)", "Meta.synthInstance", ["Meta.synthInstance"]),
                             ("defeq problems (top level)", "Meta.isDefEq", ["Meta.synthInstance", "Meta.isDefEq"]),
                             ("whnf targets (top level)", "Meta.whnf", ["Meta.whnf"])]:
        agg = defaultdict(lambda: [0.0, 0])
        for n, (ind, c, hb, msg, p) in enumerate(nodes):
            if c == cls and not any(anc(n, x) for x in excl): agg[msg[:100]][0] += hb; agg[msg[:100]][1] += 1
        print(f"\n-- {title}: total {sum(v[0] for v in agg.values()):.0f}")
        for key, (hb, c) in sorted(agg.items(), key=lambda x: -x[1][0])[:8]: print(f"  {hb:8.0f} x{c:<5} {key}")
    diag = [l for l in lines if re.match(r"^\s+\[(reduction|def_eq|kernel|type_class|simp)\] ", l)]
    if diag: print("\n-- diagnostics counters"); [print("  " + l.strip()[:120]) for l in diag[:30]]

if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    if len(args) != 2: sys.exit(__doc__)
    run(args[0], args[1], "--keep" in sys.argv)
