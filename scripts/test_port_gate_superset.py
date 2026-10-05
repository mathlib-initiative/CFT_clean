#!/usr/bin/env python3
"""Self-test for the gate's re-measure of `--upstream superset-ours` rows (no Lean, no build).

Run:  python3 scripts/test_port_gate_superset.py

Regression case (task port-slab-14-finalize-1, gap 2, measured by port-slab-14-finalize): with `--cache none`
the gate runs seamcheck in `--upstream superset-ours` mode, where an ours-bearing FAIL row gets ONE
block-all-ours `.default` check instead of the leave-one-out minimisation; when that check fails (a heartbeat
timeout counts) the row's `needs_ours` is EVERY `ours` constant of the unminimised recorded set, and
`port_gate_check.py seams` charged that list (rule 2 hidden, rule 3 missing verdicts) although `min` found
three such slab-14 rows clean. The gate now re-measures, in `min` mode (`scripts/seamprobe.py`'s `probe`), each
such row it would charge, and judges the minimised `needs_ours`. The module JSON is built by seamcheck's own
`parse_row` / `summarise_module`; the probe is replaced by a fake (`port_gate_check.superset_probe`):

  * min re-measure OK, or FAIL with an upstream-only `needs_ours`: the row is cleared, the gate passes;
  * min re-measure FAIL naming one `ours` constant: hidden `ours`, the gate names THAT constant only;
  * re-measure timed out / off (`PORT_GATE_SUPERSET_REMEASURE=0`): the unminimised charge stands, with the reason;
  * an ordinary `min` row naming `ours` is charged without a probe; a `superset` row without `ours` is not probed;
  * JSON written before `needs_ours_superset` existed is recognised from `upstream_superset` + `needs_ours`.
"""
from __future__ import annotations

import contextlib
import io
import json
import os
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "dashboard/tools"))
sys.path.insert(0, str(REPO / "scripts"))
import seamcheck as sc  # noqa: E402
import port_gate_check as g  # noqa: E402

MODULE = "CFT.Foundations.DualStandardComplex"
FILE = MODULE.replace(".", "/") + ".lean"
P = "CFT.Test."   # theorem names that are in no source and no baseline


def row(name: str, marker: str, needs: list[str], ours: list[str], status: str = "FAIL") -> str:
    if status != "FAIL":
        return f"SEAMCHECK\t{P}{name}\tthm\t{status}\t120"
    mods = ["CFT.X" if c in ours else "Mathlib.Foo" for c in needs]
    return (f"SEAMCHECK\t{P}{name}\tthm\tFAIL\t120\t[{', '.join(needs)}]\tDEFAULT-OK\t{marker}\tARG ...\t[{', '.join(ours)}]"
            f"\t[{', '.join(mods)}]\t345\t1\t{len(needs)}")


SUP = row("sup_selftest", "superset", ["CFT.X.v", "CFT.X.w", "Foo.bar"], ["CFT.X.v", "CFT.X.w"])
SUP_UP = row("sup_upstream_selftest", "superset", ["Foo.bar"], [])
MIN = row("min_selftest", "min", ["CFT.X.u"], ["CFT.X.u"])


def module_json(lines, drop_field=False):
    m = sc.summarise_module(MODULE, [sc.parse_row(l) for l in lines], True, False, [], Path("/nonexistent") / FILE, 1500)
    if drop_field:
        for f in m["fails"]:
            f.pop("needs_ours_superset", None)
    return {"summary": {}, "modules": [m]}


def run(payload, probe_rows=None, timed_out=False, env=None):
    """`cmd_seams` in-process with `superset_probe` faked: `(exit code, output, probe calls)`."""
    calls = []

    def fake(module, names, timeout):
        calls.append((module, tuple(names)))
        return [sc.parse_row(l) for l in (probe_rows or [])], "", timed_out

    saved_env = dict(os.environ)
    os.environ.pop("PORT_GATE_BASE", None)
    os.environ.pop("PORT_GATE_SUPERSET_REMEASURE", None)
    os.environ.update(env or {})
    saved_probe, g.superset_probe = g.superset_probe, fake
    (REPO / ".lake").mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, dir=REPO / ".lake") as f:
        json.dump(payload, f)
        path = f.name
    buf, code = io.StringIO(), 0
    try:
        with contextlib.redirect_stdout(buf):
            try:
                g.cmd_seams(path, [FILE])
            except SystemExit as e:
                code = e.code or 0
    finally:
        g.superset_probe = saved_probe
        os.environ.clear(); os.environ.update(saved_env)
        Path(path).unlink(missing_ok=True)
    return code, buf.getvalue(), calls


def main() -> int:
    bad = []
    cwd = os.getcwd(); os.chdir(REPO)
    try:
        code, out, calls = run(module_json([SUP]), [row("sup_selftest", "", [], [], status="OK")])
        if code != 0 or "cleared 1" not in out or calls != [(MODULE, (P + "sup_selftest",))]:
            bad.append(f"min re-measure OK clears the superset row (exit {code}, calls {calls}):\n{out}")

        code, out, _ = run(module_json([SUP]), [row("sup_selftest", "min", ["Foo.bar"], [])])
        if code != 0 or "cleared 1" not in out:
            bad.append(f"min re-measure FAIL with upstream-only needs clears the row (exit {code}):\n{out}")

        code, out, _ = run(module_json([SUP]), [row("sup_selftest", "min", ["CFT.X.w", "Foo.bar"], ["CFT.X.w"])])
        if code == 0 or "sup_selftest" not in out or "CFT.X.w" not in out or "CFT.X.v" in out.split("PORT GATE FAIL")[-1]:
            bad.append(f"min re-measure naming CFT.X.w is hidden `ours` on CFT.X.w only (exit {code}):\n{out}")

        code, out, _ = run(module_json([SUP]), [], timed_out=True)
        if code == 0 or "unminimised" not in out or "timed out" not in out or "undecided 1" not in out:
            bad.append(f"a timed-out re-measure keeps the unminimised charge, with the reason (exit {code}):\n{out}")

        code, out, calls = run(module_json([SUP]), env={"PORT_GATE_SUPERSET_REMEASURE": "0"})
        if code == 0 or "re-measure off" not in out or calls:
            bad.append(f"re-measure off: the unminimised charge stands and nothing is probed (exit {code}, calls {calls}):\n{out}")

        code, out, calls = run(module_json([MIN, SUP_UP]))
        if code == 0 or "min_selftest" not in out or calls:
            bad.append(f"a min row naming `ours` is charged unprobed; an upstream-only superset row is not probed "
                       f"(exit {code}, calls {calls}):\n{out}")

        code, out, calls = run(module_json([SUP], drop_field=True), [row("sup_selftest", "", [], [], status="OK")])
        if code != 0 or len(calls) != 1:
            bad.append(f"old JSON (no needs_ours_superset): the row is still recognised and re-measured (exit {code}):\n{out}")

        if not sc.parse_row(SUP)["needs_ours_superset"] or sc.parse_row(SUP_UP)["needs_ours_superset"] \
                or sc.parse_row(MIN)["needs_ours_superset"]:
            bad.append("parse_row: needs_ours_superset iff a `superset` row names an `ours` constant")
    finally:
        os.chdir(cwd)

    if bad:
        print("FAIL:\n  " + "\n  ".join(bad))
        return 1
    print("OK: 8 superset-ours re-measure cases")
    return 0


if __name__ == "__main__":
    sys.exit(main())
