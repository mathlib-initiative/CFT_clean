#!/usr/bin/env python3
"""Measure the load-bearing set of theorems seamcheck cannot capture (DEFAULT-FAIL, `captured=false`).

seamcheck.py finds a failing theorem's load-bearing set by re-checking its proof term at `.default`
while recording what unfolds, then minimising.  When that `.default` re-check times out (a whnf
blow-up, not a real failure) the set is an unminimised prefix and the gate skips the theorem.
This probe skips the `.default` pass: it re-checks the stored proof term at `.implicit` with a
CANDIDATE set allowed to unfold (the partial capture's CFT names plus any suspected Mathlib ones)
and, if that passes, minimises leave-one-out over the candidates.  `MIN [...]` is then the
load-bearing set (a subset of the candidates); `FAIL` means the candidates are not enough.

Usage (module built first; targets are name suffixes; `ALLCFT` adds every CFT-declared `def`,
without minimisation, to test whether Mathlib constants are needed at all):
    python3 dashboard/tools/seam_allow_probe.py CFT.ProfiniteCohomology.Tate \
        tateProfiniteTransition_comp CFT.ProfiniteCohomology.deflationTransportIso,Rep.quotientToInvariantsFunctor
Measured 2026-09-30 (task port-profinitecohomology-l05-2-1): TateDeltaDeflationNegOne's
`tateδ_comp_deflationTateZero_eq` (seamcheck: DEFAULT-FAIL even at 4000000 heartbeats, > 8 min)
-> `MIN [Rep.quotientToInvariantsFunctor]` in 0.9 s.
"""
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import seamcheck as sc  # noqa: E402


def main() -> None:
    if len(sys.argv) < 4:
        sys.exit(__doc__)
    module, targets, allow = sys.argv[1], sys.argv[2].split(","), sys.argv[3]
    units = int(sys.argv[4]) if len(sys.argv) > 4 else 1000000
    t = sc.render_template(module, "").replace("(units : Nat := 400000)", f"(units : Nat := {units})")
    head = t[:t.index("def SeamCheck.assume")]
    tl = ", ".join(f'"{x}"' for x in targets)
    allow_l = ", ".join(f"`{x}" for x in allow.split(",") if x and x != "ALLCFT")
    allcft = "true" if "ALLCFT" in allow.split(",") else "false"
    body = f'''
run_cmd Lean.Elab.Command.liftTermElabM do
  let rows ← SeamCheck.openRows
  let env ← getEnv
  let some idx := env.getModuleIdx? `{module} | throwError "module not found"
  let names := env.header.moduleData[idx]!.constNames
  let mut base : List Name := [{allow_l}]
  if {allcft} then
    for (c, ci) in env.constants.toList do
      if let .defnInfo _ := ci then
        if SeamCheck.oursModule (SeamCheck.declModule env c) then base := c :: base
  let s0 : NameSet := base.foldl (fun s n => s.insert n) {{}}
  for n in names do
    unless [{tl}].any (fun s => (toString n).endsWith s) do continue
    let some ci := env.find? n | continue
    let some v := (match ci with | .thmInfo t => some t.value | .defnInfo d => some d.value | _ => none)
      | continue
    let t0 ← IO.monoMsNow
    let r ← SeamCheck.run v .implicit none s0
    let t1 ← IO.monoMsNow
    let st := if r.isNone then "OK" else "FAIL: " ++ ((r.getD "").take 400)
    SeamCheck.emit rows s!"{{n}}\\tWITH-ALLOW({{s0.toList.length}})\\t{{st}}\\t{{t1 - t0}} ms"
    if r.isNone && !{allcft} then
      let mut s := s0
      for c in s0.toList do
        let s' := s.erase c
        if (← SeamCheck.run v .implicit none s').isNone then s := s'
      SeamCheck.emit rows s!"{{n}}\\tMIN\\t{{s.toList}}"
  SeamCheck.emit rows "DONE"
'''
    d = Path(".lake/seamcheck")
    d.mkdir(parents=True, exist_ok=True)
    script = d / f"{module}.allow.{os.getpid()}.lean"
    rows = d / f"{module}.allow.{os.getpid()}.rows"
    script.write_text(head + body, encoding="utf-8")
    env = dict(os.environ, SEAMCHECK_ROWS=str(rows))
    r = subprocess.run(["lake", "env", "lean", str(script)], capture_output=True, text=True, env=env)
    out = rows.read_text(encoding="utf-8") if rows.exists() else ""
    script.unlink(missing_ok=True)
    rows.unlink(missing_ok=True)
    if r.returncode != 0:
        print(r.stdout[-3000:], r.stderr[-3000:])
    print(out, end="")


if __name__ == "__main__":
    main()
