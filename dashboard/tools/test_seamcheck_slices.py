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
  * a `superset` row (--upstream superset: no `ours` constant recorded, not minimised) is captured;
  * HB-TIMEOUT rows are kept by name (`hb_timeout_rows`), `hb-recheck=<units>` rows parse, a re-checked
    FAIL row is an ordinary (hidden `ours`) FAIL in the module JSON, and the budget reaches the template;
  * `blockours=OK|FAIL|HB-TIMEOUT` columns (the ours-blocked `.default` check of an uncaptured row) parse, also
    after `hb-recheck=`, reach the module JSON, and the budget and the source's declared names reach the template;
  * a heartbeat-`DEFAULT-FAIL` row (`default-hb=1`, its recorded trace a prefix) with an EMPTY `needs_ours` is
    selected for the ours-blocked check (task port-slab-13-finalize-1): the column parses before `blockours=`, reaches
    the module JSON, and the template's selector is `ours constant recorded OR .default timed out`;
  * deferred ours-blocked checks (task port-slab-13-finalize-1-1): a slice writes a selected row with
    `blockours=DEFERRED`, the driver runs each such row's check in a check-only process as the row appears, and the
    result columns replace the placeholder (byte-identical to the inline row); a check that never reported leaves the
    module incomplete, a timed-out one times it out; with the check off nothing is deferred;
  * a Lean `error(<kind>):` line is a script error;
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
SUPERSET = ("SEAMCHECK\tCFT.X.e\tthm\tFAIL\t3\t[Foo.bar, Foo.baz]\tdefault-ok\tsuperset\tARG ...\t[]"
            "\t[Mathlib.Foo, Mathlib.Foo]\t50\t1\t2")
r = sc.parse_row(SUPERSET)
expect(r["captured"] and r["upstream_superset"] and r["needs_ours"] == [] and r["s0_size"] == 2,
       f"superset row: captured, no ours: {r}")
expect(not sc.parse_row(FAIL_NEW)["upstream_superset"], "a min row is not a superset row")
expect("SeamCheck.minimise env v s0 nchk false" in sc.render_template("CFT.X", "", upstream="superset"),
       "superset template must skip the upstream minimisation")
expect("SeamCheck.minimise env v s0 nchk true" in sc.render_template("CFT.X", ""),
       "default template minimises the upstream part")

# HB-TIMEOUT rows (task port-slab-11-finalize-1): kept BY NAME, and the --hb-recheck-units outcomes
HB_PLAIN = "SEAMCHECK\tCFT.X.h\tthm\tHB-TIMEOUT\t18734"
HB_AGAIN = "SEAMCHECK\tCFT.X.i\tthm\tHB-TIMEOUT\t900000\thb-recheck=40000000"
OK_RE = "SEAMCHECK\tCFT.X.j\tthm\tOK\t66757\thb-recheck=40000000"
FAIL_RE = ("SEAMCHECK\tCFT.X.k\tthm\tFAIL\t120000\t[CFT.X.w, Foo.bar]\tdefault-ok\thb-superset\tARG ...\t[CFT.X.w]"
           "\t[CFT.X, Mathlib.Foo]\t345\t7\t9\thb-recheck=40000000")
expect(sc.parse_row(HB_PLAIN)["hb_recheck"] == 0 and sc.parse_row(OK_A)["hb_recheck"] == 0
       and sc.parse_row(FAIL_NEW)["hb_recheck"] == 0, "rows without the column: not re-checked")
expect(sc.parse_row(HB_AGAIN)["hb_recheck"] == 40000000 and sc.parse_row(OK_RE)["hb_recheck"] == 40000000,
       "OK / HB-TIMEOUT rows carry the re-check budget at column 5")
r = sc.parse_row(FAIL_RE)
expect(r["hb_recheck"] == 40000000 and r["s0_size"] == 9 and r["needs_ours"] == ["CFT.X.w"] and r["captured"]
       and r["hb_superset"] and not r["upstream_superset"],
       f"a re-checked FAIL row is an ordinary FAIL row plus the column: {r}")
rows = [sc.parse_row(x) for x in (OK_A, HB_PLAIN, HB_AGAIN, OK_RE, FAIL_RE)]
t, rc = sc.hb_rows(rows)
expect([x["name"] for x in t] == ["CFT.X.h", "CFT.X.i"] and t[0]["ms"] == 18734 and t[0]["recheck_units"] == 0
       and t[1]["recheck_units"] == 40000000, f"hb_timeout_rows names every HB-TIMEOUT row: {t}")
expect([(x["name"], x["status"]) for x in rc] == [("CFT.X.i", "HB-TIMEOUT"), ("CFT.X.j", "OK"), ("CFT.X.k", "FAIL")],
       f"hb_rechecked lists every re-checked row with its outcome: {rc}")
m = sc.summarise_module("CFT.X", rows, True, False, [], Path("/nonexistent/CFT/X.lean"), 1500)
expect(m["hb_timeout"] == 2 and [x["name"] for x in m["hb_timeout_rows"]] == ["CFT.X.h", "CFT.X.i"],
       f"module JSON keeps the count AND the names: {m['hb_timeout']} {m['hb_timeout_rows']}")
expect(m["ok"] == 2 and m["fail"] == 1 and m["fail_hidden"] == 1 and m["hidden_needs_ours"] == 1
       and m["fails"][0]["hb_recheck"] == 40000000, f"a re-checked FAIL is a hidden ours seam like any other: {m}")
expect("then 40000000 else 0" in sc.render_template("CFT.X", "", hb_recheck=40000000),
       "the re-check budget reaches the template")
expect("then 0 else 0" in sc.render_template("CFT.X", ""), "re-check off by default")
expect("(units := budget)" in sc.render_template("CFT.X", ""), "the FAIL path runs at the row's budget")
expect("(hb := decide (rc > 0))" in sc.render_template("CFT.X", ""), "a re-checked row skips the leave-one-out")
expect(not sc.parse_row(FAIL_NEW)["hb_superset"], "a min row is not an hb-superset row")
# ours-blocked `.default` check of uncaptured rows (task port-slab-12-finalize-1): trailing `blockours=` columns
BO_FAIL = (NOTCAP + "\t2\tblockours=FAIL\tblockours-ms=2009\tblockours-err=ARG Eq.trans (a = b) ≠ c")
BO_HB = (NOTCAP + "\t2\thb-recheck=40000000\tblockours=HB-TIMEOUT\tblockours-ms=105000")
r = sc.parse_row(BO_FAIL)
expect(not r["captured"] and r["blockours"] == "FAIL" and r["blockours_ms"] == 2009
       and r["blockours_err"] == "ARG Eq.trans (a = b) ≠ c" and r["hb_recheck"] == 0, f"blockours FAIL row: {r}")
r = sc.parse_row(BO_HB)
expect(r["blockours"] == "HB-TIMEOUT" and r["hb_recheck"] == 40000000 and r["blockours_err"] == "",
       f"blockours after hb-recheck: both trailing columns parse: {r}")
expect(sc.parse_row(NOTCAP)["blockours"] is None and sc.parse_row(FAIL_NEW)["blockours"] is None,
       "rows without the column: check not run")
m = sc.summarise_module("CFT.X", [sc.parse_row(x) for x in (OK_A, BO_FAIL, BO_HB, NOTCAP)], True, False, [],
                        Path("/nonexistent/CFT/X.lean"), 1500)
expect(m["blockours"] == {"OK": 0, "FAIL": 1, "HB-TIMEOUT": 1} and [x["name"] for x in m["blockours_rows"]] == ["CFT.X.d", "CFT.X.d"]
       and m["fails"][0]["blockours"] == "FAIL" and "Eq.trans" in m["fails"][0]["blockours_err"] and "blockours_units" in m,
       f"module JSON: blockours counts, rows and per-fail fields: {m.get('blockours')} {m.get('blockours_rows')}")
t = sc.render_template("CFT.X", "", blockours=1000000, markers={"foo": {"marker_core": True}, "Bar.baz": {"marker_core": False}})
expect("let boUnits : Nat := 1000000" in t and '("Bar.baz", false), ("foo", true)' in t
       and "declaredInSource SeamCheck.markers false n" in t and "{boCol}" in t,
       "the ours-blocked budget, the source markers and the column reach the template")
t = sc.render_template("CFT.X", "")
expect("let boUnits : Nat := 0" in t and "SeamCheck.markers : List (String × Bool) := []" in t, "ours-blocked check off by default")
expect("declaredInSource SeamCheck.markers true n" in sc.render_template("CFT.X", "", blockours=1, file_core=True),
       "a file-level marker declares every row")
# heartbeat-DEFAULT-FAIL rows (task port-slab-13-finalize-1): `default-hb=1` and the ours-blocked check on an empty
# `needs_ours` (slab 13's `TateLES.tateProfiniteLES_exact₁`: 87 recorded constants, all Mathlib, an `ours` seam)
HB_EMPTY = NOTCAP + "\t87\tdefault-hb=1\tblockours=FAIL\tblockours-ms=648000\tblockours-err=ARG Eq.trans ≠ f"
r = sc.parse_row(HB_EMPTY)
expect(r["needs_ours"] == [] and r["default_hb"] and r["blockours"] == "FAIL" and r["blockours_ms"] == 648000
       and r["blockours_err"] == "ARG Eq.trans ≠ f", f"a heartbeat-DEFAULT-FAIL row with empty needs_ours is checked: {r}")
expect(not sc.parse_row(NOTCAP)["default_hb"] and not sc.parse_row(FAIL_NEW)["default_hb"], "no column: not a heartbeat row")
r = sc.parse_row(NOTCAP + "\t87\thb-recheck=40000000\tdefault-hb=1")
expect(r["default_hb"] and r["hb_recheck"] == 40000000 and r["blockours"] is None, f"default-hb after hb-recheck: {r}")
m = sc.summarise_module("CFT.X", [sc.parse_row(HB_EMPTY)], True, False, [], Path("/nonexistent/CFT/X.lean"), 1500)
expect(m["fails"][0]["default_hb"] and m["blockours"]["FAIL"] == 1 and m["blockours_rows"][0]["name"] == "CFT.X.d",
       f"module JSON: default_hb and the ours-blocked row: {m['fails'][0]} {m['blockours_rows']}")
t = sc.render_template("CFT.X", "", blockours=1000000)
expect("let dfltHB := (dflt.map isTO).getD false" in t and "min?.isNone && (s0Ours || dfltHB) &&" in t
       and "{rcCol}{hbCol}{boCol}" in t and 'if dfltHB then "\\tdefault-hb=1"' in t,
       "the template selects uncaptured rows naming ours OR whose .default recording timed out, and emits default-hb")
expect(sc.lean_str('a"b\\c') == '"a\\"b\\\\c"', "Lean string escaping of quotes and backslashes")

# deferred ours-blocked checks (task port-slab-13-finalize-1-1)
INLINE = HB_EMPTY                                       # what an inline check writes
DEFER = NOTCAP + "\t87\tdefault-hb=1\tblockours=DEFERRED"  # what a deferring slice writes for the same row
BO_LINE = "SEAMCHECK-BO\tCFT.X.d\tblockours=FAIL\tblockours-ms=648000\tblockours-err=ARG Eq.trans ≠ f"
expect(sc.deferred_name(DEFER) == "CFT.X.d" and sc.deferred_name(INLINE) is None and sc.deferred_name(OK_A) is None
       and sc.deferred_name(BO_LINE) is None, "deferred_name picks exactly the placeholder rows")
fixed, unres = sc.resolve_deferred([slice_([OK_A, DEFER], "SEAMCHECK-DONE\t40\t0/1")],
                                   [(BO_LINE + "\nSEAMCHECK-BO-DONE\tCFT.X.d\n", "", False)])
expect(not unres and fixed[0][0].split("\n")[1] == INLINE, f"the result replaces the placeholder byte-for-byte: {fixed}")
rows, completed, _, _, _ = sc.merge_slices(fixed + [(BO_LINE, "", False)], 1)
expect(completed and [r["name"] for r in rows] == ["CFT.X.a", "CFT.X.d"] and rows[1]["blockours"] == "FAIL",
       f"check-only output adds no row and no sentinel: {rows}")
fixed, unres = sc.resolve_deferred([slice_([DEFER], "SEAMCHECK-DONE\t40\t0/1")], [("", "", True)])
expect(unres == ["CFT.X.d"] and "blockours=DEFERRED" in fixed[0][0], "a check that never reported stays deferred")
t = sc.render_template("CFT.X", "", blockours=1000000)
expect('IO.getEnv "SEAMCHECK_BO_ONLY"' in t and 'IO.getEnv "SEAMCHECK_BO_DEFER"' in t
       and 'if boOn && deferBO then "\\tblockours=DEFERRED"' in t and "SeamCheck.blockOurs env v 1000000" in t
       and 's!"SEAMCHECK-BO\\t{n}{SeamCheck.boCols bo (t3 - t2)}"' in t,
       "the template defers on SEAMCHECK_BO_DEFER and has the check-only mode")

# check_module end to end with a fake Lean: the deferred check is dispatched while the slice runs, merged back
_real = sc.run_slice
_calls = []


def _fake(repo, module, timeout, slice_i, nslices, claims=None, on_line=None, bo_only=None, tag_suffix="",
          fail_bo=False, time_out_bo=False):
    _calls.append((bo_only, on_line is not None))
    if bo_only is not None:
        if fail_bo:
            return ("", "", time_out_bo)
        return (BO_LINE + "\nSEAMCHECK-BO-DONE\tCFT.X.d\n", "", False)
    text = "\n".join([OK_A, DEFER if on_line else INLINE, "SEAMCHECK-DONE\t40\t0/1"]) + "\n"
    if on_line:
        for line in text.split("\n")[:-1]:
            on_line(line)
    return (text, "", False)


try:
    old_bo = sc.BLOCKOURS
    sc.BLOCKOURS = 1000000
    sc.run_slice = _fake
    m = sc.check_module(Path("/nonexistent"), "CFT.X", 100)
    expect(m["completed"] and not m["timed_out"] and m["blockours"]["FAIL"] == 1 and m["checked"] == 2
           and m["blockours_deferred"] == 1
           and sorted(_calls, key=str) == sorted([(None, True), ("CFT.X.d", False)], key=str),
           f"check_module: one slice, one check-only process, the row resolved: {_calls} {m.get('blockours')}")
    _calls.clear()
    sc.run_slice = lambda *a, **k: _fake(*a, **k, fail_bo=True)
    m = sc.check_module(Path("/nonexistent"), "CFT.X", 100)
    expect(not m["completed"] and any("did not finish" in e for e in m["script_errors"]),
           f"a check-only process that wrote nothing leaves the module incomplete: {m['completed']} {m['script_errors']}")
    sc.run_slice = lambda *a, **k: _fake(*a, **k, fail_bo=True, time_out_bo=True)
    m = sc.check_module(Path("/nonexistent"), "CFT.X", 100)
    expect(not m["completed"] and m["timed_out"], "a timed-out check-only process times the module out")
    _calls.clear()
    sc.BLOCKOURS = 0
    sc.run_slice = _fake
    m = sc.check_module(Path("/nonexistent"), "CFT.X", 100)
    expect(m["completed"] and _calls == [(None, False)], f"check off: nothing deferred, no extra process: {_calls}")
finally:
    sc.run_slice = _real
    sc.BLOCKOURS = old_bo

# Lean >= 4.2x writes `error(<kind>):`; such a template failure must surface as a script error
_, _, _, errs, _ = sc.merge_slices([slice_([], None, out="t.lean:239:20: error(lean.synthInstanceFailed): failed")], 1)
expect(len(errs) == 1, f"`error(<kind>):` lines are script errors: {errs}")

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
