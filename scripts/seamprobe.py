#!/usr/bin/env python3
"""Focused seam probe: run dashboard/tools/seamcheck.py's oracle on a FEW declarations of one module.

  python3 scripts/seamprobe.py CFT.Foundations.DimensionShift decl1 decl2 ... [--assume A,B]

Same Lean template (proof term re-checked at `.implicit`, load-bearing set minimised), but the
driver loop skips every constant whose short name is not requested, so a single declaration can be
re-measured in the time it takes to import the module instead of the whole module's theorems.
Iteration tool; the gate runs the full seamcheck, and since task port-slab-14-finalize-1 it calls
`probe()` (always `--upstream min`) to re-measure the few `superset-ours` rows it would otherwise
charge on an unminimised `needs_ours` (`port_gate_check.py seams`).
"""
import subprocess, sys, os
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "dashboard/tools"))
import seamcheck  # noqa: E402

ANCHOR = "    if SeamCheck.internalName env n then continue"


def render(module, decls, assume=()):
    """seamcheck's driver for `module` in `min` mode (no hb re-check, no ours-blocked check), restricted
    to the constants whose name ends with one of `decls`."""
    tmpl = seamcheck.render_template(module, ", ".join(f"`{c}" for c in assume))
    want = "[" + ", ".join(seamcheck.lean_str(d) for d in decls) + "]"
    if ANCHOR not in tmpl:   # a silent no-op here would probe the WHOLE module
        raise RuntimeError("seamprobe: driver-loop anchor not found in seamcheck's template; update scripts/seamprobe.py")
    return tmpl.replace(ANCHOR, ANCHOR + "\n"
                        f"    unless ({want} : List String).any (fun s => n.toString.endsWith s) do continue")


def probe(module, decls, assume=(), timeout=None, tag="seamprobe"):
    """Run the restricted driver once: `(rows, output, timed_out)`, `rows` parsed by seamcheck's own
    `parse_row` (the full row: `needs_ours` comes from the module-classified column, not a prefix).
    The script goes to `.lake/<tag>-<module>.lean`, so parallel probes of different modules do not collide."""
    p = Path(".lake") / f"{tag}-{module}.lean"
    p.parent.mkdir(exist_ok=True)
    p.write_text(render(module, decls, assume), encoding="utf-8")
    env = dict(os.environ); env["PATH"] = f"{Path.home()}/.elan/bin:" + env.get("PATH", "")
    env.pop("SEAMCHECK_ROWS", None); env.pop("SEAMCHECK_CLAIMS", None)
    try:
        r = subprocess.run(["lake", "env", "lean", str(p)], capture_output=True, text=True, env=env, timeout=timeout)
        out, timed_out = r.stdout + r.stderr, False
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"").decode(errors="ignore") if isinstance(e.stdout, bytes) else (e.stdout or "")
        timed_out = True
    rows = [seamcheck.parse_row(l) for l in out.split("\n") if l.startswith("SEAMCHECK\t")]
    return rows, out, timed_out


def main():
    args = [a for a in sys.argv[1:]]
    assume = []
    if "--assume" in args:
        i = args.index("--assume"); assume = [c for c in args[i + 1].split(",") if c]; del args[i:i + 2]
    module, decls = args[0], args[1:]
    try:
        _, out, _ = probe(module, decls, assume, tag="seamprobe")
    except RuntimeError as e:
        sys.exit(str(e))
    for line in out.split("\n"):
        if line.startswith("SEAMCHECK\t") or ": error:" in line:
            print(line[:400])

if __name__ == "__main__":
    main()
