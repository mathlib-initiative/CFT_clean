#!/usr/bin/env python3
"""Tagging cover: which CFT definitions to tag `@[implicit_reducible]` (or give API lemmas) so that the
largest number of failing theorems become Mathlib-grade (load-bearing set ⊆ convention set ∪ tagged).

Pure post-processing of seamcheck.py output; exact modulo not-captured declarations.
Usage: seam_cover.py --mathlib ml.json --tree path.json [--exclude-rflapi-repo REPO]
"""
import argparse, json
from collections import Counter

ap = argparse.ArgumentParser()
ap.add_argument("--mathlib", required=True)
ap.add_argument("--tree", required=True)
ap.add_argument("--name", default="tree")
a = ap.parse_args()
ml = json.load(open(a.mathlib)); d = json.load(open(a.tree))
conv = set(c for m in ml["modules"] for f in m["fails"] if f.get("captured") for c in f["needs"])
fails = [(m["module"], f) for m in d["modules"] for f in m["fails"] if f.get("captured")]
hidden = [(m, f) for m, f in fails if not f["declared"]]
def residual(f):  # what remains after accepting Mathlib conventions
    return set(f["needs"]) - conv
def ours_set(f):  # `ours` by declaring module (seamcheck's `needs_ours`); name prefix only for old JSON
    if isinstance(f.get("needs_ours"), list): return set(f["needs_ours"])
    return {c for c in f["needs"] if c.startswith("CFT.") or c.startswith("_private.CFT.")}
cats = Counter()
tagable = []   # residual consists only of CFT defs
for m, f in hidden:
    r = residual(f)
    if not r: cats["convention"] += 1
    elif r <= ours_set(f): cats["ours-only"] += 1; tagable.append((m, f, r))
    elif r & ours_set(f): cats["ours+upstream"] += 1
    else: cats["upstream-only"] += 1
print(f"[{a.name}] hidden captured failures {len(hidden)}: {dict(cats)}")
print(f"  → tagging CFT definitions alone can make {cats['ours-only']} theorems Mathlib-grade; {cats['ours+upstream']} also need an upstream change")
# greedy cover over the ours-only set
remaining = [(m, f, set(r)) for m, f, r in tagable]
tagged = []; curve = []
while remaining:
    cnt = Counter(c for _, _, r in remaining for c in r)
    best, _ = cnt.most_common(1)[0]
    tagged.append(best)
    for x in remaining: x[2].discard(best)
    fixed = [x for x in remaining if not x[2]]
    remaining = [x for x in remaining if x[2]]
    curve.append((len(tagged), len(tagable) - len(remaining), best, len(fixed)))
print(f"  greedy tagging cover (defs tagged → theorems made Mathlib-grade):")
for k, fixed, name, gain in curve[:25]:
    print(f"    {k:3}  {fixed:4}  +{gain:3}  {name}")
if len(curve) > 25: print(f"    … {len(curve)} defs in total for all {len(tagable)}")
# also: ours-only among DECLARED (flag could be removed by tagging)
decl_tag = sum(1 for m, f in fails if f["declared"] and residual(f) and residual(f) <= ours_set(f))
print(f"  declared failures whose residual is ours-only (marker removable by tagging): {decl_tag}")
