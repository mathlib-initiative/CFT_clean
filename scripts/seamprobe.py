#!/usr/bin/env python3
"""Focused seam probe: run dashboard/tools/seamcheck.py's oracle on a FEW declarations of one module.

  python3 scripts/seamprobe.py CFT.Foundations.DimensionShift decl1 decl2 ... [--assume A,B]

Same Lean template (proof term re-checked at `.implicit`, load-bearing set minimised), but the
driver loop skips every constant whose short name is not requested, so a single declaration can be
re-measured in the time it takes to import the module instead of the whole module's theorems.
Iteration tool only; the gate always runs the full seamcheck.
"""
import subprocess, sys, os
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "dashboard/tools"))
import seamcheck  # noqa: E402

def main():
    args = [a for a in sys.argv[1:]]
    assume = []
    if "--assume" in args:
        i = args.index("--assume"); assume = [c for c in args[i + 1].split(",") if c]; del args[i:i + 2]
    module, decls = args[0], args[1:]
    tmpl = seamcheck.render_template(module, ", ".join(f"`{c}" for c in assume))
    want = "[" + ", ".join(f'"{d}"' for d in decls) + "]"
    anchor = "    if SeamCheck.internalName env n then continue"
    if anchor not in tmpl:   # a silent no-op here would probe the WHOLE module
        sys.exit("seamprobe: driver-loop anchor not found in seamcheck's template; update scripts/seamprobe.py")
    tmpl = tmpl.replace(anchor, anchor + "\n"
                        f"    unless ({want} : List String).any (fun s => n.toString.endsWith s) do continue")
    p = Path(".lake/seamprobe.lean"); p.write_text(tmpl, encoding="utf-8")
    env = dict(os.environ); env["PATH"] = f"{Path.home()}/.elan/bin:" + env.get("PATH", "")
    r = subprocess.run(["lake", "env", "lean", str(p)], capture_output=True, text=True, env=env)
    for line in (r.stdout + r.stderr).split("\n"):
        if line.startswith("SEAMCHECK\t") or ": error:" in line:
            print(line[:400])

if __name__ == "__main__":
    main()
