#!/usr/bin/env python3
"""Self-test for seamcheck's slice merge and row parser (no Lean, no build).

Run:  python3 dashboard/tools/test_seamcheck_slices.py

Task port-tool-seamcheck-speed split a heavy module across k Lean processes (slice i checks the Prop
declarations with index ≡ i mod k).  A module then counts as `completed` only when EVERY slice wrote its
completion sentinel `SEAMCHECK-DONE\t<n>\t<i>/<k>`: a missing slice is a partial measurement, exactly like
a timeout, and must not read as "0 hidden seams".  Cases:

  * two slices, both sentinels: rows concatenated, completed;
  * two slices, one sentinel missing (a crashed or killed process): completed = False;
  * a sentinel of a run with a different slice count does not complete this one;
  * one timed-out slice makes the whole module timed out;
  * an old-format sentinel (no slice field) completes a single-slice run only;
  * FAIL rows carry the additive minimisation columns (min_ms, min_checks), and rows without them
    (an old script) still parse;
  * a `superset` row (--upstream superset) is captured and keeps its exact `ours` part;
  * the slice count follows the threshold.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import seamcheck as sc  # noqa: E402

FAIL_NEW = ("SEAMCHECK\tCFT.X.b\tthm\tFAIL\t12\t[CFT.X.w, Foo.bar]\tdefault-ok\tmin\tARG ...\t[CFT.X.w]"
            "\t[CFT.X, Mathlib.Foo]\t345\t7")
FAIL_OLD = "SEAMCHECK\tCFT.X.c\tthm\tFAIL\t3\t[Foo.bar]\tdefault-ok\tmin\tARG ...\t[]\t[Mathlib.Foo]"
NOTCAP = "SEAMCHECK\tCFT.X.d\tthm\tFAIL\t3\t[Foo.bar, Foo.baz]\tDEFAULT-FAIL\tNOT-CAPTURED\tARG ...\t[]\t[Mathlib.Foo, Mathlib.Foo]\t99\t1"
OK_A = "SEAMCHECK\tCFT.X.a\tthm\tOK\t2"

failures = []


def expect(cond: bool, what: str) -> None:
    if not cond:
        failures.append(what)


def slice_(rows: list[str], sentinel: str | None, out: str = "", timed_out: bool = False):
    text = "\n".join(rows + ([sentinel] if sentinel else []))
    return (text, out, timed_out)


# two slices, both complete
rows, completed, to, errs, _ = sc.merge_slices(
    [slice_([OK_A, FAIL_NEW], "SEAMCHECK-DONE\t40\t0/2"), slice_([FAIL_OLD], "SEAMCHECK-DONE\t40\t1/2")], 2)
expect(completed and not to and not errs, "two complete slices must merge as completed")
expect([r["name"] for r in rows] == ["CFT.X.a", "CFT.X.b", "CFT.X.c"], f"rows of both slices, in order: {rows}")

# one slice lost its sentinel (killed / crashed without an error line)
_, completed, to, _, _ = sc.merge_slices(
    [slice_([OK_A], "SEAMCHECK-DONE\t40\t0/2"), slice_([FAIL_OLD], None)], 2)
expect(not completed, "a slice without its sentinel must leave the module incomplete")

# a sentinel of a 3-slice run cannot complete a 2-slice run, nor can a duplicate of slice 0
_, completed, _, _, _ = sc.merge_slices(
    [slice_([OK_A], "SEAMCHECK-DONE\t40\t0/2"), slice_([], "SEAMCHECK-DONE\t40\t1/3")], 2)
expect(not completed, "a sentinel with another slice count must not count")
_, completed, _, _, _ = sc.merge_slices(
    [slice_([OK_A], "SEAMCHECK-DONE\t40\t0/2"), slice_([], "SEAMCHECK-DONE\t40\t0/2")], 2)
expect(not completed, "two sentinels of the same slice are one slice")

# a timed-out slice times out the module
_, completed, to, _, _ = sc.merge_slices(
    [slice_([OK_A], "SEAMCHECK-DONE\t40\t0/2"), slice_([FAIL_OLD], None, timed_out=True)], 2)
expect(to and not completed, "a timed-out slice must time out the module")

# script errors of any slice surface
_, _, _, errs, _ = sc.merge_slices(
    [slice_([OK_A], "SEAMCHECK-DONE\t40\t0/2"), slice_([], None, out="x.lean:3:1: error: boom")], 2)
expect(len(errs) == 1 and "boom" in errs[0], f"script error of slice 1 must surface: {errs}")

# old-format sentinel: completes a single-slice run only
_, completed, _, _, _ = sc.merge_slices([slice_([OK_A], "SEAMCHECK-DONE\t40")], 1)
expect(completed, "an old sentinel completes a single-slice run")
_, completed, _, _, _ = sc.merge_slices([slice_([OK_A], "SEAMCHECK-DONE\t40"), slice_([], "SEAMCHECK-DONE\t40")], 2)
expect(not completed, "an old sentinel cannot complete a sliced run")

# a row echoed on stdout as well as in the rows file is counted once
rows, _, _, _, _ = sc.merge_slices([(OK_A + "\nSEAMCHECK-DONE\t1\t0/1", OK_A, False)], 1)
expect(len(rows) == 1, "a row in both the rows file and stdout is one row")

# row parser: additive columns
r = sc.parse_row(FAIL_NEW)
expect(r["min_ms"] == 345 and r["min_checks"] == 7, f"new columns parsed: {r}")
expect(r["needs_ours"] == ["CFT.X.w"] and r["captured"], f"ours/captured unchanged: {r}")
r = sc.parse_row(FAIL_OLD)
expect(r["min_ms"] is None and r["min_checks"] is None and r["needs"] == ["Foo.bar"], f"old row still parses: {r}")
r = sc.parse_row(NOTCAP)
expect(not r["captured"] and r["default"] == "DEFAULT-FAIL", f"NOT-CAPTURED row: {r}")

# `superset` rows (--upstream superset): captured for the gate (it reads only the exact `needs_ours`)
SUPERSET = ("SEAMCHECK\tCFT.X.e\tthm\tFAIL\t3\t[CFT.X.w, Foo.bar, Foo.baz]\tdefault-ok\tsuperset\tARG ...\t[CFT.X.w]"
            "\t[CFT.X, Mathlib.Foo, Mathlib.Foo]\t50\t4\t9")
r = sc.parse_row(SUPERSET)
expect(r["captured"] and r["upstream_superset"] and r["needs_ours"] == ["CFT.X.w"] and r["s0_size"] == 9,
       f"superset row: captured, ours exact: {r}")
expect(not sc.parse_row(FAIL_NEW)["upstream_superset"], "a min row is not a superset row")
expect("SeamCheck.minimise env v s0 nchk false" in sc.render_template("CFT.X", "", upstream="superset"),
       "superset template must skip the upstream minimisation")
expect("SeamCheck.minimise env v s0 nchk true" in sc.render_template("CFT.X", ""),
       "default template minimises the upstream part")

# slice count
expect(sc.n_slices(sc.SLICE_THRESHOLD) == 1, "at the threshold: one slice")
expect(sc.n_slices(sc.SLICE_THRESHOLD + 1) >= 2, "above the threshold: split")
expect(sc.n_slices(10 ** 6) <= sc.MAX_SLICES, "slice count capped")

# the rendered template carries the slice into the driver loop and the sentinel
t = sc.render_template("CFT.X", "", 1, 3)
expect("propIdx % 3 == 1" in t and "\\t1/3\"" in t, "template must filter by slice and tag the sentinel")
t = sc.render_template("CFT.X", "")
expect("propIdx % 1 == 0" in t and "\\t0/1\"" in t, "default template is one slice")

if failures:
    print("seamcheck slice/row self-test FAILED:\n  " + "\n  ".join(failures))
    sys.exit(1)
print("seamcheck slice/row self-test: OK")
