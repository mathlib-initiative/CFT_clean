#!/usr/bin/env python3
"""Equivalence test for a seam-checker change: compare two seamcheck.py JSON outputs per theorem.

    python3 dashboard/tools/seamcheck_equiv.py OLD.json NEW.json [--rows]

Written for task port-tool-seamcheck-speed (minimisation reshaped around what the gate needs).  Per
theorem present in either output the following must be IDENTICAL: the row status (OK / FAIL / HB-TIMEOUT),
and for FAIL rows `captured`, `declared`, `default` (DEFAULT-FAIL) and `needs ∩ ours` as a set (the only
part of `needs` the gate budgets, `scripts/port_gate_check.py cmd_seams`).  The upstream part of `needs`
may differ only by being a subset of the old one or equal; any other upstream difference is listed as
`upstream-other` (a different minimal set: reported, not a verdict change).  Per module, the completion
flags must agree too.  Exit 1 on any verdict difference.
"""
from __future__ import annotations

import json
import sys
from collections import Counter


def load(path: str) -> dict:
    d = json.load(open(path))
    out = {}
    for m in d["modules"]:
        rows = {}
        for f in m.get("fails", []):
            rows[f["name"]] = f
        out[m["module"]] = (m, rows)
    return out


def ours_set(f: dict) -> set:
    return set(f.get("needs_ours") or [])


def ups_set(f: dict) -> set:
    return set(f.get("needs") or []) - ours_set(f)


def main() -> None:
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    show_rows = "--rows" in sys.argv
    old, new = load(args[0]), load(args[1])
    verdict_diffs, upstream_other = [], []
    table = []
    for mod in sorted(set(old) | set(new)):
        if mod not in old or mod not in new:
            verdict_diffs.append((mod, "*", "module measured by one run only"))
            continue
        (mo, ro), (mn, rn) = old[mod], new[mod]
        c = Counter()
        for k in ("completed", "timed_out", "checked", "ok", "fail", "hb_timeout"):
            if mo.get(k) != mn.get(k):
                verdict_diffs.append((mod, "*", f"{k}: {mo.get(k)} -> {mn.get(k)}"))
        for name in sorted(set(ro) | set(rn)):
            fo, fn = ro.get(name), rn.get(name)
            if fo is None or fn is None:
                verdict_diffs.append((mod, name, "FAIL in one run only"))
                continue
            for k in ("captured", "declared", "default"):
                if fo.get(k) != fn.get(k):
                    verdict_diffs.append((mod, name, f"{k}: {fo.get(k)} -> {fn.get(k)}"))
            if ours_set(fo) != ours_set(fn):
                verdict_diffs.append((mod, name, f"ours: {sorted(ours_set(fo))} -> {sorted(ours_set(fn))}"))
            if ours_set(fn):
                c["ours"] += 1
            uo, un = ups_set(fo), ups_set(fn)
            if not fo.get("captured"):
                c["not-captured"] += 1     # needs = the unminimised superset in both runs
            if un == uo:
                c["upstream-equal"] += 1
            elif un < uo:
                c["upstream-subset"] += 1
            else:
                c["upstream-other"] += 1
                upstream_other.append((mod, name, sorted(uo - un), sorted(un - uo)))
        table.append((mod, mn.get("fail", 0), c, mo.get("check_ms_total"), mn.get("min_ms_total"),
                      mn.get("min_checks_total"), mn.get("slices", 1)))
    print(f"{'module':58} {'FAIL':>4} {'ours':>4} {'up=':>4} {'up⊂':>4} {'up≠':>4} {'n-c':>4} {'min_ms(new)':>11} {'checks':>6} sl")
    for mod, nf, c, _, mms, mch, sl in table:
        print(f"{mod:58} {nf:4} {c['ours']:4} {c['upstream-equal']:4} {c['upstream-subset']:4} {c['upstream-other']:4} "
              f"{c['not-captured']:4} {mms if mms is not None else '-':>11} {mch if mch is not None else '-':>6} {sl}")
    tot = Counter()
    for _, _, c, *_ in table:
        tot.update(c)
    print(f"TOTAL: FAIL rows {sum(t[1] for t in table)}; with ours {tot['ours']}; upstream equal {tot['upstream-equal']}, "
          f"subset {tot['upstream-subset']}, other {tot['upstream-other']}; not captured {tot['not-captured']}")
    if upstream_other and show_rows:
        print("upstream-other rows (old-only names | new-only names):")
        for mod, name, a, b in upstream_other:
            print(f"  {mod}::{name}  -{a}  +{b}")
    if verdict_diffs:
        print(f"VERDICT DIFFERENCES ({len(verdict_diffs)}):")
        for mod, name, why in verdict_diffs:
            print(f"  {mod}::{name}  {why}")
        sys.exit(1)
    print("EQUIVALENT: identical status / captured / declared / default / needs∩ours on every row")


if __name__ == "__main__":
    main()
