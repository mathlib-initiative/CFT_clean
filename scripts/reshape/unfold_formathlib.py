#!/usr/bin/env python3
"""Unfold CFT/ForMathlib/ into the repo (retire the ForMathlib staging convention).

The reshaped tree mirrors Mathlib's layout, so a `ForMathlib/` staging directory — a
downstream-only convention Mathlib itself never has — is exactly the kind of marker that
betrays "this is not upstream". Every file under CFT/ForMathlib/ already mirrors its real
Mathlib target path and uses Mathlib namespaces, so unfolding is a path/segment strip:

    CFT/ForMathlib/<rest>  ->  CFT/<rest>

One genuine collision: CFT/ForMathlib/.../ContCohomology/Inflation.lean (Richard Hill's
Mathlib PR #41545 file, whose docstring declares that exact Mathlib target) wants a path
CFT's own derived "Part 7" file already occupies. The PR file has the canonical claim to
`Inflation.lean`; CFT's derived file is renamed `ContinuousInflation.lean`, joining its
existing siblings ContinuousInflation{Delta,Restriction}.lean.

Run from the repo root. Deterministic; aborts on any unexpected collision.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.chdir(ROOT)

FM_DIR = "CFT/ForMathlib"
FM_AGG = "CFT/ForMathlib.lean"
ROOT_AGG = "CFT.lean"

# --- the one collision: rename CFT's derived content file out of the way FIRST ---
CONTENT_OLD = "CFT/RepresentationTheory/Homological/ContCohomology/Inflation.lean"
CONTENT_NEW = "CFT/RepresentationTheory/Homological/ContCohomology/ContinuousInflation.lean"
CONTENT_OLD_MOD = "CFT.RepresentationTheory.Homological.ContCohomology.Inflation"
CONTENT_NEW_MOD = "CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflation"


def all_lean_files():
    out = [ROOT_AGG]
    for dp, _, fns in os.walk("CFT"):
        for fn in fns:
            if fn.endswith(".lean"):
                out.append(os.path.join(dp, fn))
    return out


def rewrite_all(pattern, repl):
    """Regex-rewrite every .lean file in place; return list of touched paths."""
    rx = re.compile(pattern)
    touched = []
    for f in all_lean_files():
        if not os.path.exists(f):
            continue
        with open(f, encoding="utf-8") as fh:
            s = fh.read()
        s2 = rx.sub(repl, s)
        if s2 != s:
            with open(f, "w", encoding="utf-8") as fh:
                fh.write(s2)
            touched.append(f)
    return touched


# ============================ sanity ============================
assert os.path.isdir(FM_DIR), f"no {FM_DIR}"
assert os.path.exists(FM_AGG), f"no {FM_AGG}"
assert os.path.exists(CONTENT_OLD), f"no {CONTENT_OLD}"
assert not os.path.exists(CONTENT_NEW), f"{CONTENT_NEW} already exists"

fm_files = sorted(
    os.path.join(dp, fn)
    for dp, _, fns in os.walk(FM_DIR)
    for fn in fns
    if fn.endswith(".lean")
)
print(f"ForMathlib files to unfold: {len(fm_files)}")

# destination map + collision guard (the ONLY pre-existing dest allowed is CONTENT_OLD,
# which step 1 renames away before step 2 moves files in)
moves = {}
for f in fm_files:
    dest = "CFT/" + f[len(FM_DIR) + 1:]
    moves[f] = dest
    if os.path.exists(dest) and dest != CONTENT_OLD:
        sys.exit(f"ABORT: unexpected collision {f} -> {dest}")

# ===================== step 1: rename content Inflation -> ContinuousInflation =====================
os.rename(CONTENT_OLD, CONTENT_NEW)
# whole-module-token rewrite (not a prefix of ContinuousInflationDelta etc.)
n1 = rewrite_all(re.escape(CONTENT_OLD_MOD) + r"(?![A-Za-z0-9_'])", CONTENT_NEW_MOD)
print(f"step1: renamed content Inflation -> ContinuousInflation; rewrote module ref in {len(n1)} files")

# ===================== step 2: strip ForMathlib/ segment (move the 15 files) =====================
for src, dest in moves.items():
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    os.rename(src, dest)
# rewrite every `CFT.ForMathlib.` module reference (imports + 2 doc refs) to `CFT.`
n2 = rewrite_all(r"CFT\.ForMathlib\.", "CFT.")
print(f"step2: moved {len(moves)} files; rewrote CFT.ForMathlib. -> CFT. in {len(n2)} files")

# ===================== step 2.5: clean stale ForMathlib prose in comments =====================
# Ordered so each rule consumes its form before the catch-all bare-word rule runs.
n25 = set()
# (a) path refs with a subpath: CFT/ForMathlib/<rest> -> CFT/<rest>  (fixes doc pointers)
n25.update(rewrite_all(r"CFT/ForMathlib/", "CFT/"))
# (b) abbreviated dotted module ref using an ellipsis: `CFT.ForMathlib…X` -> `CFT…X`
n25.update(rewrite_all("CFT\\.ForMathlib…", "CFT…"))
# (c) standalone provenance tags -> "upstream" (the retired convention = Mathlib-bound material)
n25.update(rewrite_all(r"`CFT\.ForMathlib`", "upstream"))
n25.update(rewrite_all(r"`CFT/ForMathlib`", "upstream"))
n25.update(rewrite_all(r"CFT/ForMathlib\b", "upstream"))
n25.update(rewrite_all(r"CFT\.ForMathlib\b", "upstream"))
# (d) catch-all: the bare proper noun in prose ("ForMathlib material/candidate/lemma")
n25.update(rewrite_all(r"\bForMathlib\b", "upstream"))
print(f"step2.5: cleaned stale ForMathlib prose in {len(n25)} files")
# (e) one precise "do NOT redefine" reuse pointer: relInvariantsFunctor is now provided by
# the unfolded Inflation.lean (PR #41545 file), not a generic "upstream" tag.
rewrite_all(
    r"\(`upstream`, `ColimitBridge\.lean`, `TopologicalModels\.lean`\)",
    "(`Inflation.lean`, `ColimitBridge.lean`, `TopologicalModels.lean`)",
)

# ===================== step 3: retire the aggregator =====================
os.remove(FM_AGG)
with open(ROOT_AGG, encoding="utf-8") as fh:
    root = fh.read()
root2 = re.sub(r"^import CFT\.ForMathlib\n", "", root, flags=re.M)
assert root2 != root, "did not find `import CFT.ForMathlib` in root aggregator"
with open(ROOT_AGG, "w", encoding="utf-8") as fh:
    fh.write(root2)
print(f"step3: deleted {FM_AGG}; removed `import CFT.ForMathlib` from {ROOT_AGG}")

# ===================== step 4: prune now-empty ForMathlib dirs =====================
pruned = 0
for dp, dns, fns in os.walk(FM_DIR, topdown=False):
    if not os.listdir(dp):
        os.rmdir(dp)
        pruned += 1
print(f"step4: pruned {pruned} empty ForMathlib dirs; {FM_DIR} exists: {os.path.isdir(FM_DIR)}")

# ===================== step 5: audit =====================
residue = []
for f in all_lean_files():
    if not os.path.exists(f):
        continue
    with open(f, encoding="utf-8") as fh:
        if "ForMathlib" in fh.read():
            residue.append(f)
print(f"step5 audit: files still mentioning 'ForMathlib': {len(residue)}")
for r in residue:
    print("   RESIDUE:", r)
print("DONE" if not residue and not os.path.isdir(FM_DIR) else "CHECK RESIDUE")
