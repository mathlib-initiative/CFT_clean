#!/usr/bin/env python3
"""git merge driver for the JSON files several port tasks write concurrently.
usage: json_union_merge.py %O %A %B  (3-way; result written to %A; exit 1 = let git mark a conflict)

  * dict files (dashboard/annotations.json, dashboard/seam-baseline.json, legacy definitions.json):
    recursive 3-way union of keys; nested dicts recurse; lists of scalars merge as sets honouring
    deletions on either side (shrink-only files shrink); a scalar changed on both sides takes theirs.
  * list-of-record files (tasks/sources/retirement_map.json): union by identity (first key if unique).
  * verdict files (dashboard/definitions/<name>.json, shape {"definition","verdict",...}), incl. add/add
    with an empty base: one record — the stronger verdict wins (tagged/api-lemma/restructured > deferred >
    difficult), `tried` is the union, `task` lists every contributing task, `reason` of the winner
    (both, joined, when equal), latest `date`.
"""
import json, sys
def load(p):
    with open(p, encoding="utf-8") as f: s = f.read().strip()
    return json.loads(s) if s else None
def dump(res):
    with open(sys.argv[2], "w", encoding="utf-8") as f:
        json.dump(res, f, indent=1, ensure_ascii=False); f.write("\n")
def is_verdict(x): return isinstance(x, dict) and "verdict" in x and "definition" in x
RANK = {"tagged": 3, "api-lemma": 3, "restructured": 3, "deferred": 2, "difficult": 1}
def merge_verdict(A, B):
    ra, rb = RANK.get(A.get("verdict"), 0), RANK.get(B.get("verdict"), 0)
    win, lose = (A, B) if ra >= rb else (B, A)
    res = dict(lose); res.update(win)
    tried = list(A.get("tried") or [])
    for t in (B.get("tried") or []):
        if t not in tried: tried.append(t)
    if tried: res["tried"] = tried
    if ra == rb and A.get("reason") and B.get("reason") and A["reason"] != B["reason"]:
        res["reason"] = A["reason"].rstrip() + " | " + B["reason"].lstrip()
    tasks = []
    for side in (A, B):
        for t in str(side.get("task") or "").replace(";", ",").split(","):
            t = t.strip()
            if t and t not in tasks: tasks.append(t)
    if tasks: res["task"] = ", ".join(tasks)
    if A.get("date") and B.get("date"): res["date"] = max(str(A["date"]), str(B["date"]))
    print(f"json_union_merge: merged two verdict records for {res.get('definition')} -> {res.get('verdict')}", file=sys.stderr)
    return res
def merge3(O, A, B):
    if isinstance(O, dict) and isinstance(A, dict) and isinstance(B, dict):
        res = {}
        for k in list(A) + [k for k in B if k not in A]:
            o, a, b = O.get(k), A.get(k), B.get(k)
            in_a, in_b, in_o = k in A, k in B, k in O
            if in_a and in_b:
                if a == b or (b == o): res[k] = a
                elif a == o: res[k] = b
                else: res[k] = merge3(o if in_o else None, a, b)
            elif in_a:                                  # only ours has it: keep unless theirs deleted it unchanged
                if not (in_o and a == o): res[k] = a
            else:                                       # only theirs has it
                if not (in_o and b == o): res[k] = b
        return res
    if isinstance(O, list) and isinstance(A, list) and isinstance(B, list) and all(not isinstance(x, (dict, list)) for x in O + A + B):
        so, sa, sb = set(O), set(A), set(B)
        keep = (sa | sb) - (so - sa) - (so - sb)
        return [x for x in A if x in keep] + [x for x in B if x in keep and x not in sa]
    if isinstance(A, list) and isinstance(B, list) and (O is None or isinstance(O, list)):
        O = O or []
        k0 = next(iter(O[0]), None) if O and isinstance(O[0], dict) else (next(iter(A[0]), None) if A and isinstance(A[0], dict) else None)
        ident = (lambda r: json.dumps(r.get(k0), sort_keys=True)) if k0 and isinstance((O or A)[0], dict) and len({json.dumps(r.get(k0), sort_keys=True) for r in (O or A)}) == len(O or A) else (lambda r: json.dumps(r, sort_keys=True))
        o, b = ({ident(r): r for r in L} for L in (O, B))
        res = [r for r in A if not (ident(r) in o and ident(r) not in b and o[ident(r)] == r)]
        have = {ident(r) for r in res}
        for r in B:
            i = ident(r)
            if i not in o or o[i] != r:
                if i in have: res = [r if ident(x) == i else x for x in res]
                else: res.append(r); have.add(i)
        return res
    if is_verdict(A) and is_verdict(B): return merge_verdict(A, B)
    print("json_union_merge: scalar changed on both sides; taking theirs", file=sys.stderr); return B
try:
    O, A, B = (load(p) for p in sys.argv[1:4])
    if A is None or B is None: sys.exit(1)
    if is_verdict(A) and is_verdict(B) and (O is None or is_verdict(O)): dump(merge_verdict(A, B) if A != B else A); sys.exit(0)
    if not (type(A) == type(B) and (O is None or type(O) == type(A))): sys.exit(1)
    dump(merge3(O if O is not None else type(A)(), A, B)); sys.exit(0)
except SystemExit: raise
except Exception as e:
    print(f"json_union_merge: {e}", file=sys.stderr); sys.exit(1)
