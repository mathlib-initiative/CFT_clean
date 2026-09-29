#!/usr/bin/env python3
"""git merge driver for JSON dict files (dashboard/definitions.json, dashboard/annotations.json):
3-way union of top-level keys. usage: json_union_merge.py %O %A %B  (result written to %A).
Additions/changes on either side are kept; a key changed on both sides takes the other side (%B)
and is reported on stderr. Exit 1 (= let git mark a conflict) if any side is not a JSON object."""
import json, sys
def load(p):
    with open(p, encoding="utf-8") as f:
        s = f.read().strip()
    return json.loads(s) if s else {}
try:
    O, A, B = (load(p) for p in sys.argv[1:4])
except Exception as e:
    print(f"json_union_merge: {e}", file=sys.stderr); sys.exit(1)
def dump(res):
    with open(sys.argv[2], "w", encoding="utf-8") as f:
        json.dump(res, f, indent=1, ensure_ascii=False); f.write("\n")
if all(isinstance(x, list) for x in (O, A, B)):
    # list of records (tasks/sources/retirement_map.json): identity = the first key if it is unique in the
    # base, else the whole record. Keep ours, append theirs' additions/changes, drop what they deleted.
    k0 = next(iter(O[0]), None) if O and isinstance(O[0], dict) else None
    ident = (lambda r: json.dumps(r.get(k0), sort_keys=True)) if k0 and len({json.dumps(r.get(k0), sort_keys=True) for r in O}) == len(O) else (lambda r: json.dumps(r, sort_keys=True))
    o, a, b = ({ident(r): r for r in L} for L in (O, A, B))
    res = [r for r in A if not (ident(r) in o and ident(r) not in b and o[ident(r)] == r)]      # deleted on their side
    have = {ident(r) for r in res}
    for r in B:
        i = ident(r)
        if i not in o or o[i] != r:                                                                  # added/changed on their side
            if i in have: res = [r if ident(x) == i else x for x in res]
            else: res.append(r); have.add(i)
    dump(res); sys.exit(0)
if not all(isinstance(x, dict) for x in (O, A, B)): sys.exit(1)
res = dict(A)
for k, v in B.items():
    if k not in O or O[k] != v:                       # added or changed on their side
        if k in A and A[k] != O.get(k) and A[k] != v: print(f"json_union_merge: both sides changed {k!r}; taking theirs", file=sys.stderr)
        res[k] = v
for k in O:
    if k not in B and k in res and res[k] == O[k]: del res[k]   # deleted on their side, untouched on ours
dump(res)
