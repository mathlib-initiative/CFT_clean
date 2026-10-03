#!/usr/bin/env python3
"""Judge seamcheck rows the gate skips (`captured: false`) by ONE strict check with every `ours` constant blocked.

seamcheck's gate rule reads `needs_ours` only for captured rows; an uncaptured row (its `.default` recording or its
minimisation did not converge) passes silently even when it names CFT constants. The two-run stored-term probe
(TechDebt §20: `.implicit` with s0 minus `ours` / with all of s0) cannot decide when both runs fail. This probe re-runs
the kernel application rule (seamcheck's `strict`) on the stored proof term at `.default` transparency, refusing to
unfold any constant declared in a `CFT.*` module unless it already unfolds at `.implicit` (i.e. is
`@[implicit_reducible]`/reducible). `OK` = no `ours` definition is load-bearing (the row is upstream/convention);
`FAIL: ARG …` = an `ours` definition must unfold (a hidden `ours` seam: the error text shows the step); a heartbeat
timeout is undecided (raise BLOCK_UNITS).

Usage (module built first; full declaration names, private ones as `_private.<Module>.0.<name>`):
    BLOCK_UNITS=1000000 python3 dashboard/tools/seam_blockours_probe.py CFT.Cup.FunctorialTate CFT.Cup.tateCup_conj_general
Rows go to .lake/seamcheck/blockours-<Module>-<tag>.rows (PROBE_TAG, default the PID: parallel runs do not clobber).
Measured 2026-10-03 (port-slab-12-finalize): 9 uncaptured hidden rows naming CFT constants, 6–105 s each at 1M units;
2 FAIL (`tateZeroPi_tateCup_zero_zero` needing `invariantsCup`, `tateCup_conj_general` needing `cupCoeff`/`conjCoeffIso`),
both fixed and OK after; 7 OK.
"""
import os, subprocess, sys, pathlib, time
R = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(R / 'dashboard/tools'))
import seamcheck as sc  # noqa: E402

if len(sys.argv) < 3:
    sys.exit(__doc__)
mod, names = sys.argv[1], sys.argv[2:]
units = os.environ.get('BLOCK_UNITS', '1000000')
t = sc.render_template(mod, '', 0, 1, 'min')
lst = ', '.join('"' + n + '"' for n in names)
t = t.replace('    unless mine do continue\n', f'    unless mine do continue\n    unless [{lst}].contains n.toString do continue\n', 1)
start = t.index('        let nchk ← IO.mkRef 0')
endm = 'SeamCheck.emit rows s!"SEAMCHECK\\t{n}\\t{kind}\\tFAIL\\t{t1 - t0}\\t[{needs}]'
end = t.index('\n', t.index(endm)) + 1
repl = f'''        let env ← getEnv
        let r3 ← SeamCheck.withHB {units} (do
          let visited ← IO.mkRef ({{}} : Std.HashSet Expr)
          tryCatchRuntimeEx
            (do
              withoutModifyingState do
                withTransparency .default do
                  withCanUnfoldPred (fun cfg info => do
                    let ok ← canUnfoldDefault cfg info
                    if !ok then return false
                    if SeamCheck.oursModule (SeamCheck.declModule env info.name) then
                      return (← canUnfoldDefault {{ cfg with transparency := .implicit }} info)
                    return true) (SeamCheck.strict visited v)
              pure (none : Option String))
            (fun ex => match ex with
              | .error _ md => do pure (some (← md.toString))
              | .internal id _ => do pure (some s!"INTERNAL:{{(← id.getName)}}")))
        let cut := fun (o : Option String) => match o with | none => "OK" | some e => "FAIL: " ++ (e.replace "\\n" " ").take 4000
        SeamCheck.emit rows s!"BLOCKOURS-DEFAULT\\t{{n}}\\t{{cut r3}}"
'''
t = t[:start] + repl + t[end:]
tag = os.environ.get('PROBE_TAG', str(os.getpid()))
base = R / f'.lake/seamcheck/blockours-{mod}-{tag}'
base.parent.mkdir(parents=True, exist_ok=True)
# not with_suffix: the module name's dots count as suffixes and would cut the name (and the tag) off
script, rows = base.parent / (base.name + '.lean'), base.parent / (base.name + '.rows')
script.write_text(t, encoding='utf-8'); rows.unlink(missing_ok=True)
env = dict(os.environ); env['PATH'] = f"{pathlib.Path.home()}/.elan/bin:" + env.get('PATH', ''); env['SEAMCHECK_ROWS'] = str(rows)
t0 = time.time()
r = subprocess.run(['lake', 'env', 'lean', str(script)], cwd=R, capture_output=True, text=True, timeout=5400, env=env)
if r.returncode != 0:
    print((r.stdout + r.stderr)[-2000:])
print(f'elapsed {time.time() - t0:.0f}s')
print(rows.read_text() if rows.exists() else 'no rows')
