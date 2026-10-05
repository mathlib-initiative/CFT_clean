#!/usr/bin/env python3
"""Seam check (v2 oracle): re-typecheck compiled proof terms at `.implicit` transparency.

Why not the tactic probe (seamcount.py)? `with_implicit t` only constrains the outermost unification:
the elaborator raises transparency for application ARGUMENTS, so `exact ⟨rfl, h⟩`, `exact congrArg f rfl`
or `exact id rfl` pass at `.implicit` while the same `rfl` as the whole term is caught. A seam hidden
inside an argument -- the shape a laundering agent produces -- escapes. Source rewriting is also fragile.

This tool takes each theorem's STORED proof term from the built .olean and runs `Meta.check` on it under
`withTransparency .implicit`. The checker re-verifies every application node -- nested or not, tactic- or
term-mode -- and may unfold only `[reducible]`, `[instance_reducible]`, `[implicit_reducible]` definitions.
A failure means the proof relies on unfolding a plain `def` somewhere (TechDebt Part II §8's notion of a
defeq seam), whatever the surface syntax. A second check at `.default` records which non-implicit
constants were unfolded (then minimised), split into `ours` and `upstream` by the constant's DECLARING
MODULE (`ours` = declared in a module under `CFT`, `CFT.ForMathlib.*` included), not by its name:
`Rep.ofMulActionDualIso` is ours although it lives in Mathlib's namespace. Each FAIL row carries
`needs_ours` (the ours subset) and `needs_modules` (need -> declaring module).

Per declaration the driver looks for the core marker (`set_option backward…/maxHeartbeats… in` on the
declaration -- anywhere in its attached docstring/attribute block -- or inside its body, or file-level)
and classifies FAIL declarations as `declared` or `hidden`.  `erw`/`change` in a proof are recorded in
`weak_markers` but do NOT declare a seam (they say nothing about relying on a `def` unfolding; `erw` has
its own rule).
Only Prop-typed constants are checked (theorems / lemmas; `def` bodies are data). Compiler-generated
names (`_proof_1`, `match_1`, equation lemmas, constructor `injEq`, …) are skipped, judged structurally on
the user name (`INTERNAL_NAME_LEAN`): `private` theorems and names that merely contain `_eq_` ARE checked.

Speed (task port-tool-seamcheck-speed, 2026-10-01). The recorded set is minimised by galloping
leave-one-out (`SeamCheck.gallop`: drops runs of non-load-bearing constants in O(log r) checks, same order
and same result as plain leave-one-out whenever chunk drops imply single drops); with `--upstream superset`
a row whose recorded set holds no `ours` constant is not minimised at all (row marker `superset`, captured
for the gate, which reads only `needs_ours`; such runs are never cached). An `ours`-first split was tried
and rejected: it changed `needs_ours` on two theorems (see `SeamCheck.minimise`). FAIL rows carry the minimisation cost (columns 12-14: ms of the `.default` run +
minimisation, number of strict re-checks, |s0|), summed per module in the summary line. A module with more
than `--slice-threshold` (60) `theorem`/`lemma` declarations is checked by k = ceil(n / `--slice-size`)
Lean processes (capped at --jobs) that claim declarations dynamically (`SeamCheck.claim`); every
`lake env lean` holds one of --jobs slots, and the module is `completed` only when all k slices wrote
their sentinel.

Usage:
    python3 dashboard/tools/seamcheck.py --repo . --jobs 12 --out check.json  CFT.Foundations.Tate …
    python3 dashboard/tools/seamcheck.py --repo . --out ml.json Mathlib.RepresentationTheory.Rep.Basic   # noise floor
Module arguments may be dotted names or paths.

HB-TIMEOUT rows (task port-slab-11-finalize-1, 2026-10-02). A theorem whose strict `.implicit` check exceeds
the 400000-unit budget is an `HB-TIMEOUT` row: neither OK nor FAIL, so neither a pass nor a seam. The module
JSON now keeps their names (`hb_timeout_rows: [{name, ms, recheck_units}]`, next to the `hb_timeout` count),
and `--hb-recheck-units N` (e.g. 40000000; default 0 = off) re-runs each such strict check once at N units in
the same Lean process: a pass is an `OK` row, a failure goes through the ordinary FAIL path (`.default` run
and superset check at budget N; no leave-one-out -- one upstream-only check at N decides whether an `ours`
constant is load-bearing, row marker `hb-superset`; see `SeamCheck.minimise`), so the gate's `hidden ours`
count sees it, and a second timeout stays
`HB-TIMEOUT` (with `recheck_units` = N). Re-checked rows carry `hb-recheck=<N>` as a trailing column and are
listed with their outcome in `hb_rechecked`. Why: slab 11 had 8 such rows; at 40M units 6 passed (24-510 s
each) and 2 were hidden `ours` seams. The default budget is unchanged: every slab was measured at 400000.
The cache key includes N.

Uncaptured rows (task port-slab-12-finalize-1, 2026-10-03). A FAIL row is `NOT-CAPTURED` (`captured: false`) when
the superset check with its whole recorded set fails (the `.default` recording did not converge); its `needs` is then
an unminimised superset and the gate used to skip it -- 2 of slab 12's 9 uncaptured hidden rows naming `ours`
constants were seams. `--uncaptured-ours-check-units N` (e.g. 1000000; default 0 = off; on in the gate) runs, on
every such row whose recorded set holds an `ours` constant and whose theorem the source does not declare (no core
marker: declared rows are judged by their annotation, not by rule 2), ONE ours-blocked strict check
(`SeamCheck.blockOurs`, the check of `seam_blockours_probe.py`): the stored term at `.default`, every `ours` constant
that does not unfold at `.implicit` refused. Trailing row columns `blockours=OK|FAIL|HB-TIMEOUT`, `blockours-ms=`, and
on FAIL `blockours-err=` (the failing step, 600 chars); per module `blockours_units`, `blockours` (counts) and
`blockours_rows`. The gate counts `blockours: FAIL` on a hidden row as hidden `ours` and lists `HB-TIMEOUT` rows by
name. The cache key includes N.

Heartbeat-DEFAULT-FAIL rows (task port-slab-13-finalize-1, 2026-10-03). A row whose `.default` recording itself ran out
of heartbeats (`DEFAULT-FAIL` with a `(deterministic) timeout` error) recorded only a PREFIX of the constants that unfold,
so an empty `ours` part of it proves nothing: slab 13's `TateLES.tateProfiniteLES_exact₁` (`needs_ours []`, 87 recorded
Mathlib constants) hid an `ours` seam (`simp only [tateProfiniteδNeg, …]` delta-unfolding the def). Such rows now carry
the trailing column `default-hb=1` (JSON `default_hb: true`) and, when uncaptured and undeclared, get the ours-blocked
check whatever their recorded set names. A non-timeout `DEFAULT-FAIL` is not selected on that ground (the check runs at
`.default` too, so it would fail regardless).

Deferred ours-blocked checks (task port-slab-13-finalize-1-1, 2026-10-03). Run inline, a slice's selected rows were
checked one after another inside it: TateLES (46 theorems, one slice) went from 536 s to 3023 s on three heavy checks.
The driver now sets `SEAMCHECK_BO_DEFER=1`: the slice writes a selected row at once with the placeholder column
`blockours=DEFERRED`; the driver polls the rows file (every `POLL_S` s) and, for each such row, starts a check-only
Lean process (`SEAMCHECK_BO_ONLY=<name>`: imports the module, runs `SeamCheck.blockOurs` on that one declaration,
writes `SEAMCHECK-BO\t<name><columns>`), which holds one --jobs slot like a slice and has the same `--timeout`. The
result replaces the placeholder before the row is parsed, so rows, JSON and the gate's handling are unchanged; a
check that never reported leaves the module incomplete. A hand-run script (no `SEAMCHECK_BO_DEFER`) checks inline.

Cache (2026-09-30): `--cache DIR|none|auto` (default `auto`). A module's measurement is a pure function of
its built .olean and of everything it imports (an `@[implicit_reducible]` added upstream changes what may
unfold), so the cache key is lake's `depHash` from `.lake/build/lib/lean/<Module>.trace` -- which covers
the source and every transitive import, Mathlib included, AS OF THE MODULE'S LAST BUILD -- plus the trace's
.olean output hash, the sha256 of the .olean NOW ON DISK (lake writes a module's new .olean before it
rewrites the .trace, so a killed build leaves a new .olean under an old trace; the measurement is of the
.olean `lean` loads, so a hit must require the same olean bytes), the sha256 of the LIVE `<Module>.lean`
(the `declared`/`line` classification is read from the working tree at check time, while the trace knows
the source only as of the last successful build), this file's own hash (any checker fix invalidates
everything) and the `--assume` list. The trace cannot see a PARTIAL build: `lake build CFT.D` after an
edit rebuilds D but never its dependents, and `lake env lean` then loads the NEW D.olean under the module's
OLD trace, so the key would stay identical while the measurement changed. The cache is therefore used --
read or written -- only when `lake build --no-build <Module>` exits 0 (lake recomputes the depHash of the
whole closure and writes no artifact), checked before and after the measurement. Only COMPLETE
measurements are stored (sentinel seen, no timeout, no script error), and only when the key, the module's
.olean and the absence of a running `lake build` in the tree are the same before and after the measurement;
otherwise the result is returned with `"cache_skipped"` and not stored. A hit is returned verbatim with
`"cached": true`. The freshness probes cost one no-op lake trace pass per module before and after, and
only when a cache directory is in use (never with `--cache none`, so the gate's cost is unchanged).
`auto` resolves to $SEAMCHECK_CACHE (`none` honoured), else `<tend root>/.seamcache` when the repo is a
tend worktree (`<root>/worktrees/<id>`), else `<repo>/.lake/seamcache`; the tend staging clone
(`<root>/staging`) never reads the shared directory.

TRUST MODEL. Every worker runs as the same user and can write any cache directory, so a record is a
claim, not a measurement: it may be trusted only by the party that made it. The merge gate therefore
passes `--cache none` whenever it is invoked by the orchestrator (scripts/port-gate.sh: no
TEND_WORKTREE_ID in the environment) -- the validation gate in the worker's worktree and the pre-merge
gate in the staging clone always measure. Runs inside a worker session may use the shared cache; a
poisoned or stale record there can mislead that worker's own run and nothing else. The slab finalize's
slab-level report run is cache-free as well (its numbers are what the PR is merged on).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

# Which constants are compiler-generated (skipped) -- judged STRUCTURALLY, never by substring.
# Until 2026-10 this was `n.isInternal || [..., "_eq_", ".eq_", "match_", "_private", ...].any (substring of
# n.toString)`: every user theorem whose name merely CONTAINS `_eq_` (`primaryComponent_eq_bot_of_killedBy`)
# and every `private theorem` (compiled as `_private.<Module>.0.<decl>`, whose `_private` component also
# trips `isInternal`) was never checked -- 75 of 557 theorems in slab 2 (task port-slab-02-finalize-1).
# Now: unwrap the private prefix and judge the USER name; `Name.isInternalDetail` (Lean's own notion:
# some component starts with `_` or is numeric, or the last one is `eq_<n>`/`match_<n>`/`proof_<n>`/
# `omega_<n>` -- covers `_proof_1`, `_sunfold`, `_cstage1`, `_unsafe_rec`, `_auxLemma.3`, `_simp_1`);
# constructor lemmas `C.inj`/`C.injEq`/`C.sizeOf_spec` only when `C` IS a constructor; `noConfusion`
# only when Lean registered it as one; reserved-name lemmas (`f.eq_def`, `f.induct`, `f.congr_simp`, ...)
# only when the parent is a constant. Self-test: dashboard/tools/test_seamcheck_names.py (run by the gate).
INTERNAL_NAME_LEAN = r'''/-- Compiler-generated constants, skipped by the driver (see `INTERNAL_NAME_LEAN` in seamcheck.py). -/
def internalName (env : Environment) (n : Name) : Bool :=
  let u := privateToUserName n
  u.isInternalDetail || isNoConfusion env n ||
    match n with
    | .str p s =>
      (["inj", "injEq", "sizeOf_spec"].contains s && env.isConstructor p) ||
      (["eq_def", "eq_unfold", "induct", "induct_unfolding", "mutual_induct", "fun_cases", "fun_cases_unfolding",
        "congr_simp", "partial_correctness", "fixpoint_induct", "coinduct"].contains s && (env.find? p).isSome)
    | _ => false
'''

LEAN_TEMPLATE = r'''import @@MODULE@@
set_option maxHeartbeats 0
-- Recursion depth of every check (`run`, `blockOurs`; task port-debt-cup-diagonalcomposite-1-1, 2026-10-04): the
-- `run_cmd` below takes its `Core.Context.maxRecDepth` from this option, and Lean's default 512 stopped the `.default`
-- recording and the ours-blocked check of five `CFT.Cup.DiagonalComposite` theorems (`phiPosNeg_`/`φneg_` +
-- `comp_dcomp_negSucc_single` and `comp_dcomp_negInt_single`, `φneg_zero_comp_d_negSucc_single`) with `maximum recursion depth has been reached` -- an undecidable row (uncaptured,
-- `blockours=FAIL` on a recursion error, not on an `ours` unfolding) that rule 2 charged as a hidden seam as soon as the
-- text changed.  At 1024 all five decide (`.default` OK, `blockours=OK`); 2048 leaves headroom (8192 measured safe, no
-- stack overflow).  Sound: a deeper search can only complete a check that the cap aborted -- a pass is still a genuine
-- `.implicit` (or ours-blocked) re-check, and a truncated `.default` recording (a prefix, like `default-hb`) now converges.
set_option maxRecDepth 2048
open Lean Meta Elab Command

namespace SeamCheck

@@INTERNAL_NAME@@

/-- The kernel's application rule, under the AMBIENT transparency (`Meta.check` forces `.all`, which is
why it cannot serve as a strictness oracle): every argument's type must be defeq to the parameter type,
and every function type must expose a `∀` under `whnf`. Shared subterms are visited once. -/
partial def strict (visited : IO.Ref (Std.HashSet Expr)) (e : Expr) : MetaM Unit := do
  if (← visited.get).contains e then return
  visited.modify (·.insert e)
  match e with
  | .app .. =>
    e.withApp fun f args => do
      strict visited f
      let mut fType ← inferType f
      for a in args do
        strict visited a
        let fType' ← whnf fType
        match fType' with
        | .forallE _ d b _ =>
          let aType ← inferType a
          unless ← isDefEq d aType do
            throwError (← (← addMessageContext m!"ARG {a} : {aType} ≠ {d}").toString)
          fType := b.instantiate1 a
        | _ => throwError (← (← addMessageContext m!"NOT-A-PI {fType'}").toString)
  | .lam n d b bi => do strict visited d; withLocalDecl n bi d fun x => strict visited (b.instantiate1 x)
  | .forallE n d b bi => do strict visited d; withLocalDecl n bi d fun x => strict visited (b.instantiate1 x)
  | .letE n t v b _ => do
      strict visited t; strict visited v
      let vT ← inferType v
      unless ← isDefEq t vT do throwError (← (← addMessageContext m!"LET {v} : {vT} ≠ {t}").toString)
      withLetDecl n t v fun x => strict visited (b.instantiate1 x)
  | .mdata _ b => strict visited b
  | .proj _ _ b => strict visited b
  | _ => pure ()

/-- Run `x` with its own heartbeat budget so one pathological `isDefEq` cannot hang the module; the
budget exception surfaces to the caller as `HB-TIMEOUT`. `units` is in `maxHeartbeats`-option units
(the context stores ×1000). -/
def withHB (units : Nat) (x : MetaM α) : MetaM α := do
  let start ← IO.getNumHeartbeats
  withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := units * 1000 }) x

def run (e : Expr) (mode : TransparencyMode) (rec? : Option (IO.Ref NameSet)) (allow : NameSet := {})
    (units : Nat := 400000) : MetaM (Option String) := withHB units do
  let visited ← IO.mkRef ({} : Std.HashSet Expr)
  -- `tryCatchRuntimeEx`, not `try`: CoreM's `tryCatch` deliberately rethrows runtime exceptions
  -- (heartbeats, recursion depth), which is exactly what the per-declaration budget produces.
  tryCatchRuntimeEx
    (do
      withoutModifyingState do
        withTransparency mode do
          withCanUnfoldPred (fun cfg info => do
            let ok ← canUnfoldDefault cfg info
            if ok then
              if let some ref := rec? then
                unless (← canUnfoldDefault { cfg with transparency := .implicit } info) do
                  ref.modify (·.insert info.name)
              return true
            -- measurement semantics: a constant in `allow` may unfold at any transparency Lean asks for
            return allow.contains info.name) (strict visited e)
      pure (none : Option String))
    (fun ex => match ex with
      | .error _ md => do pure (some (← md.toString))
      | .internal id _ => do pure (some s!"INTERNAL:{(← id.getName)}"))

/-- The module that declares `c` (`anonymous` when it is not imported, i.e. declared in this script). -/
def declModule (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => Name.anonymous

/-- Our code: every module under `CFT` (including `CFT.ForMathlib.*`: ours until it lands upstream). -/
def oursModule (m : Name) : Bool := (`CFT).isPrefixOf m

/-- One strict re-check at `.implicit` with `allow` unfoldable, at the minimisation budget (200000 units,
as the leave-one-out loop always used); `n` counts the re-checks for the row's `checks` column. -/
def passes (e : Expr) (n : IO.Ref Nat) (allow : NameSet) (units : Nat := 200000) : MetaM Bool := do
  n.modify (· + 1)
  return (← run e .implicit none allow (units := units)).isNone

/-- Galloping leave-one-out over `cands` (in order), starting from `cur` (which passes): try to drop the
next `c` candidates at once; on success drop them (and double `c` after two successes in a row), on failure
halve `c`; at `c = 1` a failure keeps that candidate (it is load-bearing given the current set) and resets
`c`.  When a failed chunk `[i, bad)` has been shrunk by successful drops to its last candidate, that one is
kept without a check: the check plain leave-one-out would make there (current set minus that candidate) IS
the failed chunk's check.  So, whenever a successful chunk drop implies the single drops (monotonicity),
the result is exactly plain leave-one-out's over the same order -- each kept candidate failed against a
superset of the result, and every accepted drop passed a check, so the result passes -- while a run of r
droppable candidates costs O(log r) checks instead of r.  Simulated mean re-checks (monotone oracle, k
load-bearing among n at random positions, 300 trials; plain leave-one-out = n): n=80,k=2: 28; n=60,k=5: 37;
n=130,k=10: 74; n=60,k=20: 59; n=100,k=45: 104; n=50,k=50: 50.  (QuickXplain, tried first, is better on
sparse sets but costs up to 1.9·n on dense ones -- n=100,k=45: 151; measured on
`CFT.Duality.FreePresentation`: 27 re-checks for |s0| = 16.) -/
def gallop (e : Expr) (n : IO.Ref Nat) (cur : NameSet) (cands : List Name) (units : Nat := 200000) :
    MetaM NameSet := do
  let arr := cands.toArray
  let mut s := cur
  let mut i := 0
  let mut c := 1
  let mut streak := 0
  let mut bad := 0
  while i < arr.size do
    if bad == i + 1 then
      i := i + 1; c := 1; bad := 0; streak := 0
      continue
    -- a chunk covering all of `[i, bad)` is bound to fail: stop one short of `bad`
    let cc := if bad == 0 then c else min c (bad - i - 1)
    let chunk := arr.extract i (i + cc)
    let s' := chunk.foldl (fun t x => t.erase x) s
    if ← passes e n s' units then
      s := s'
      i := i + chunk.size
      streak := streak + 1
      if streak ≥ 2 then
        c := 2 * cc; streak := 0
      else
        c := cc
      if bad ≤ i then bad := 0
    else if cc == 1 then
      i := i + 1; c := 1; bad := 0; streak := 0
    else
      if bad == 0 || i + chunk.size < bad then bad := i + chunk.size
      c := cc / 2; streak := 0
  return s

/-- Minimisation of the recorded set `s0` (task port-tool-seamcheck-speed).

* The superset check first (budget 400000, as before): if `s0` is not enough the row is `NOT-CAPTURED`
  (`none`), and that check's error is returned for the row's `head` (it used to be re-run for that).
* `upstream := false` (`--upstream superset`) and no `ours` constant in `s0` (declaring module under
  `CFT`): nothing the gate budgets can be load-bearing, so `s0` is returned as is, flagged `superset`.
* Otherwise galloping leave-one-out (`gallop`) over `s0` in the order plain leave-one-out used.  The
  order matters: an `ours`-first split (decide `ours` with every upstream constant allowed, leave-one-out
  over the `ours` part only, then minimise upstream), measured on the equivalence sample, reported an
  extra `ours` constant on two `CFT.ProfiniteCohomology.Deflation` theorems
  (`deflation_thirdIso_naturality_zero`, `..._profinite_zero`: `deflationTateZero`): checks with large
  allow-sets hit the 200000-heartbeat budget where smaller ones pass, so the oracle is not monotone, and a
  different trajectory gives a different `needs_ours` -- a gate verdict change.  Same order as before,
  same trajectory whenever chunk drops imply single drops.
* Every returned minimised set passed a check (as before): `gallop` only accepts a drop that passed.
* `units` is the superset check's budget (400000 by default, as always); a row whose strict check needed
  the `--hb-recheck-units` budget gets its superset check at that budget, or it would time out again and the
  row would come out `NOT-CAPTURED` -- which the gate skips.  The leave-one-out checks stay at 200000 for
  every row: a check that fails by running out of budget costs the WHOLE budget (~18 s per 400000 units on
  the slab-11 rows, so ~15 min per failing check at 20M), and a re-checked row's minimisation at the raised
  budget did not finish in 40 min on one theorem (task port-slab-11-finalize-1).  A leave-one-out check that
  times out counts as a failure, i.e. keeps its candidate.
* `hb := true` (a re-checked row): no leave-one-out at all -- measured on the slab-11 seam
  `tateLayerCor_naturality_atoms_zero` (|s0| = 106): 107 strict re-checks, every one out of budget at 200000,
  26 min, result = `s0`.  Instead the stored-term probe's criterion (slab-11 report §4), at the raised budget:
  if `s0` has no `ours` constant, `s0` is returned (an upstream/convention row); otherwise ONE check with only
  the upstream part of `s0` allowed decides -- it passes: no `ours` constant is load-bearing, the upstream part
  is returned (`needs_ours` empty); it fails (or runs out of budget): `s0` is returned, so `needs_ours` is
  every `ours` constant of `s0` (a superset of the load-bearing ones: it over-reports, never hides).
  Returned with the `superset` flag (row marker `hb-superset`). -/
def minimise (env : Environment) (e : Expr) (s0 : NameSet) (n : IO.Ref Nat) (upstream : Bool := true)
    (units : Nat := 400000) (hb : Bool := false) (overOurs : Bool := false) : MetaM (Option (List Name) × Option String × Bool) := do
  n.modify (· + 1)
  let sup ← run e .implicit none s0 (units := units)
  unless sup.isNone do return (none, sup, false)
  let all := s0.toList
  if !upstream && all.all (fun c => !oursModule (declModule env c)) then return (some all, none, true)
  if hb then
    let ours := all.filter (fun c => oursModule (declModule env c))
    if ours.isEmpty then return (some all, none, true)
    let up := ours.foldl (fun t x => t.erase x) s0
    if ← passes e n up units then return (some up.toList, none, true)
    return (some all, none, true)
  -- `--upstream superset-ours` (task gate-probe #2, default OFF): generalise the over-report of the `hb`
  -- branch to EVERY ours-bearing captured row.  ONE block-all-ours check at the minimisation budget (200000,
  -- as `gallop`'s leave-one-out) decides: it passes -> no `ours` is load-bearing (`needs_ours` empty, a
  -- genuine elaboration with every `ours` def opaque was found); it fails or times out -> `s0` is returned,
  -- so `needs_ours` is EVERY `ours` of `s0` (a superset of the load-bearing ones -- over-reports, never hides).
  -- block-all-ours IS the definition of "this proof needs an `ours` def unfolded", so the gate verdict can
  -- only shed `min`'s budget-induced false positives, never a real seam (a timeout counts as a fail).
  if overOurs && !upstream then
    let ours := all.filter (fun c => oursModule (declModule env c))
    if ours.isEmpty then return (some all, none, true)
    let up := ours.foldl (fun t x => t.erase x) s0
    if ← passes e n up then return (some up.toList, none, true)
    return (some all, none, true)
  let s ← gallop e n s0 all
  return (some s.toList, none, false)

/-- Where the result rows go.  NOT `logInfo`, and not `IO.getStdout`: inside a `run_cmd` both the
message log and the standard streams are isolated by the command elaborator and released only when
the whole command has finished (measured 2026-09-30: a `run_cmd` that writes `IO.getStdout` and then
sleeps 12 s shows the line after 12 s; a write to a real file handle shows it at once).  So a
driver-side timeout on a large module threw away every row already computed: on
`CFT.ProfiniteCohomology.Deflation` (6829 lines, ~45 min) the gate's 1500 s run produced ZERO rows,
and the gate then reported `hidden ours 0` -- a timeout was silently a pass.

With `SEAMCHECK_ROWS=<path>` in the environment the rows are written to that file, one per
declaration, flushed, so a timed-out run still yields the prefix it managed to check and
`check_module` reports it as a PARTIAL measurement.  Without the variable the rows go to the
(isolated) stdout as before, which keeps the generated script usable by hand. -/
def openRows : IO IO.FS.Stream := do
  match ← IO.getEnv "SEAMCHECK_ROWS" with
  | some p => return IO.FS.Stream.ofHandle (← IO.FS.Handle.mk p IO.FS.Mode.write)
  | none => IO.getStdout

def emit (rows : IO.FS.Stream) (s : String) : IO Unit := do
  rows.putStrLn s
  rows.flush

/-- Dynamic slicing: with `SEAMCHECK_CLAIMS=<dir>` the k processes of one module all walk its declarations
and each checks the ones it CLAIMS -- by creating `<dir>/<index>` exclusively (`writeNew` fails when the
file exists), so every declaration is measured by exactly one process and an expensive theorem does not
hold up a fixed share of the others (static `mod k` slices left one slice of `Deflation` running alone for
minutes).  A process that dies leaves its claimed declarations unmeasured and its sentinel missing: the
module is then incomplete, never silently short. -/
def claim (dir : String) (i : Nat) : IO Bool := do
  try
    let _ ← IO.FS.Handle.mk (System.FilePath.mk dir / toString i) IO.FS.Mode.writeNew
    return true
  catch _ => return false

/-- The ours-blocked `.default` check (task port-slab-12-finalize-1; the block of
`dashboard/tools/seam_blockours_probe.py`): the kernel application rule (`strict`) on the stored term at `.default`
transparency, refusing to unfold any constant declared in a `CFT` module unless it already unfolds at `.implicit`
(`@[implicit_reducible]`/reducible) or is in `allow` (the `--assume` list).  `none` = no `ours` definition is
load-bearing; `some err` = an `ours` definition must unfold (the error shows the step), or the budget ran out (the
caller tells the two apart by the `(deterministic) timeout` text). -/
def blockOurs (env : Environment) (e : Expr) (units : Nat) (allow : NameSet) : MetaM (Option String) :=
  withHB units do
  let visited ← IO.mkRef ({} : Std.HashSet Expr)
  tryCatchRuntimeEx
    (do
      withoutModifyingState do
        withTransparency .default do
          withCanUnfoldPred (fun cfg info => do
            let ok ← canUnfoldDefault cfg info
            if !ok then return allow.contains info.name
            if oursModule (declModule env info.name) && !allow.contains info.name then
              return (← canUnfoldDefault { cfg with transparency := .implicit } info)
            return true) (strict visited e)
      pure (none : Option String))
    (fun ex => match ex with
      | .error _ md => do pure (some (← md.toString))
      | .internal id _ => do pure (some s!"INTERNAL:{(← id.getName)}"))

/-- Is the declaration `n` DECLARED in the source (a core `set_option … in` marker, or a file-level one)?  The same
lookup as the driver's `lookup`/`summarise_module`: the longest dot-suffix of `n` that is a declaration name of the
file decides.  Used only to skip the ours-blocked check on declared rows (the gate judges it on hidden rows only). -/
def declaredInSource (markers : List (String × Bool)) (fileCore : Bool) (n : Name) : Bool :=
  fileCore ||
    let parts := n.toString.splitOn "."
    ((List.range parts.length).findSome? fun k => markers.lookup (".".intercalate (parts.drop k))).getD false

/-- The trailing row columns of an ours-blocked check outcome (`blockOurs`'s result, `ms` its cost):
`blockours=OK|FAIL|HB-TIMEOUT`, `blockours-ms=<ms>` and, on FAIL, `blockours-err=<error text>`. -/
def boCols (bo : Option String) (ms : Nat) : String :=
  match bo with
  | none => s!"\tblockours=OK\tblockours-ms={ms}"
  | some e =>
    if (e.splitOn "(deterministic) timeout").length > 1 then s!"\tblockours=HB-TIMEOUT\tblockours-ms={ms}"
    else s!"\tblockours=FAIL\tblockours-ms={ms}\tblockours-err={((e.replace "\n" " ").replace "\t" " ").take 600}"

end SeamCheck

def SeamCheck.assume : NameSet := ([@@ASSUME@@] : List Name).foldl (fun s n => s.insert n) {}

/-- The source's declaration names with their `declared` flag, for `SeamCheck.declaredInSource` (filled only when
the ours-blocked check is on). -/
def SeamCheck.markers : List (String × Bool) := [@@MARKERS@@]

run_cmd Lean.Elab.Command.liftTermElabM do
  let rows ← SeamCheck.openRows
  let env ← getEnv
  let some idx := env.getModuleIdx? `@@MODULE@@ | throwError "module not found: @@MODULE@@"
  let names := env.header.moduleData[idx]!.constNames
  -- Check-only mode (task port-slab-13-finalize-1-1): with `SEAMCHECK_BO_ONLY=<name>` (the driver) this process runs
  -- only the ours-blocked `.default` check of the declaration printed as `<name>` -- a row its slice emitted with
  -- `blockours=DEFERRED` -- and writes `SEAMCHECK-BO\t<name><the columns>`, then `SEAMCHECK-BO-DONE\t<name>`.
  if let some target := (← IO.getEnv "SEAMCHECK_BO_ONLY") then
    for n in names do
      unless toString n == target do continue
      let some ci := env.find? n | continue
      let some v := (match ci with | .thmInfo t => some t.value | .defnInfo d => some d.value | _ => none) | continue
      let t2 ← IO.monoMsNow
      let bo ← SeamCheck.blockOurs env v @@BLOCKOURS@@ SeamCheck.assume
      let t3 ← IO.monoMsNow
      SeamCheck.emit rows s!"SEAMCHECK-BO\t{n}{SeamCheck.boCols bo (t3 - t2)}"
    SeamCheck.emit rows s!"SEAMCHECK-BO-DONE\t{target}"
    return
  -- `SEAMCHECK_BO_DEFER` set (the driver): a row selected for the ours-blocked check is emitted at once with the
  -- placeholder column `blockours=DEFERRED`, and the driver runs the check in a check-only process of its own
  -- (several heavy checks used to run serially inside one slice: TateLES 536 s -> 3023 s).
  let deferBO := (← IO.getEnv "SEAMCHECK_BO_DEFER").isSome
  -- Slice @@SLICE@@ of @@NSLICES@@: a heavy module is split across Lean processes by the driver.  With
  -- `SEAMCHECK_CLAIMS` set (the driver) this process checks the Prop-typed declarations it claims (`claim`);
  -- without it (a hand-run script) those whose index among them is ≡ @@SLICE@@ mod @@NSLICES@@.
  let claims? ← IO.getEnv "SEAMCHECK_CLAIMS"
  let mut propIdx := 0
  for n in names do
    if SeamCheck.internalName env n then continue
    let some ci := env.find? n | continue
    let (kind, val?) := match ci with
      | .thmInfo t => ("thm", some t.value)
      | .defnInfo d => ("def", some d.value)
      | _ => ("other", none)
    let some v := val? | continue
    let isPropTy ← try Meta.isProp ci.type catch _ => pure false
    unless isPropTy do continue
    let mine ← match claims? with
      | some d => SeamCheck.claim d propIdx
      | none => pure (propIdx % @@NSLICES@@ == @@SLICE@@)
    propIdx := propIdx + 1
    unless mine do continue
    let t0 ← IO.monoMsNow
    let failMsg0? ← SeamCheck.run v .implicit none SeamCheck.assume
    let isTO := fun (x : String) => decide ((x.splitOn "(deterministic) timeout").length > 1)
    -- HB re-check (`--hb-recheck-units`; @@HB_RECHECK@@ here, 0 = off): a strict check that ran out of the
    -- 400000-unit budget is re-run ONCE at the raised budget, and the row reports that second check -- OK, an
    -- ordinary FAIL (`.default` run and minimisation at the raised budget too), or still HB-TIMEOUT.  `rc` is
    -- the re-check budget (0: not re-checked); such rows carry a trailing `hb-recheck=<rc>` column and their
    -- `ms` covers both strict checks.  With the flag off every row is byte-identical to the old output.
    let rc : Nat := if (failMsg0?.map isTO).getD false then @@HB_RECHECK@@ else 0
    let failMsg? ← if rc > 0 then SeamCheck.run v .implicit none SeamCheck.assume (units := rc) else pure failMsg0?
    let t1 ← IO.monoMsNow
    let rcCol := if rc > 0 then s!"\thb-recheck={rc}" else ""
    let budget : Nat := if rc > 0 then rc else 400000
    let clean := fun (x : String) => ((x.replace "\n" " ").replace "\t" " ")
    match failMsg? with
    | none => SeamCheck.emit rows s!"SEAMCHECK\t{n}\t{kind}\tOK\t{t1 - t0}{rcCol}"
    | some msg =>
      if isTO msg then
        SeamCheck.emit rows s!"SEAMCHECK\t{n}\t{kind}\tHB-TIMEOUT\t{t1 - t0}{rcCol}"
      else
        let ref ← IO.mkRef ({} : NameSet)
        let dflt ← SeamCheck.run v .default (some ref) (units := budget)
        let s0 ← ref.get
        let nchk ← IO.mkRef 0
        let (min?, supErr, superset) ← SeamCheck.minimise env v s0 nchk @@UPSTREAM@@ (units := budget) (hb := decide (rc > 0)) (overOurs := @@OVEROURS@@)
        let t2 ← IO.monoMsNow
        let nChecks ← nchk.get
        -- Ours-blocked `.default` check (`--uncaptured-ours-check-units`; @@BLOCKOURS@@ here, 0 = off; task
        -- port-slab-12-finalize-1): a NOT-CAPTURED row (`minimise` returned `none`) has an unminimised `needs`, and
        -- the gate cannot judge it.  When its recorded set holds an `ours` constant -- or the `.default` recording
        -- itself ran out of heartbeats (`dfltHB`, task port-slab-13-finalize-1: the recorded set is then a PREFIX of
        -- what unfolds, so an empty `ours` part proves nothing; slab 13's `TateLES.tateProfiniteLES_exact₁` hid an
        -- `ours` seam behind exactly such a row) -- and the source does not declare the theorem,
        -- `SeamCheck.blockOurs` decides whether an `ours` definition is load-bearing: trailing columns
        -- `blockours=OK|FAIL|HB-TIMEOUT`, `blockours-ms=<ms>` and, on FAIL, `blockours-err=<error text>`.  A row
        -- whose `.default` recording timed out also carries `default-hb=1` (whether or not the check ran).  A
        -- `.default` failure that is NOT a timeout is not selected on that ground: `blockOurs` runs at `.default`
        -- too and would fail whatever `ours` does, a spurious FAIL.
        let boUnits : Nat := @@BLOCKOURS@@
        let s0Ours := s0.toList.any fun c => SeamCheck.oursModule (SeamCheck.declModule env c)
        let dfltHB := (dflt.map isTO).getD false
        let boOn := boUnits > 0 && min?.isNone && (s0Ours || dfltHB) &&
          !SeamCheck.declaredInSource SeamCheck.markers @@FILECORE@@ n
        let hbCol := if dfltHB then "\tdefault-hb=1" else ""
        let bo? ← if boOn && !deferBO then some <$> SeamCheck.blockOurs env v boUnits SeamCheck.assume else pure none
        let t3 ← IO.monoMsNow
        let boCol := if boOn && deferBO then "\tblockours=DEFERRED" else match bo? with
          | none => ""
          | some bo => SeamCheck.boCols bo (t3 - t2)
        let needsL := match min? with | some l => l | none => s0.toList
        let needs := ", ".intercalate (needsL.map toString)
        -- `ours` is decided by the DECLARING MODULE, not by the `CFT.` name prefix: a `def` we declare
        -- under a Mathlib namespace (`Rep.ofMulActionDualIso`, `HomologicalComplex.reshape`, ...) is
        -- ours, and so is everything under `CFT.ForMathlib` until it lands upstream.
        let mods := needsL.map (SeamCheck.declModule env)
        let oursL := (needsL.zip mods).filterMap fun (c, m) => if SeamCheck.oursModule m then some c else none
        let ours := ", ".intercalate (oursL.map toString)
        let modsS := ", ".intercalate (mods.map toString)
        let cap := if min?.isNone then "NOT-CAPTURED" else if superset then (if rc > 0 then "hb-superset" else "superset")
          else "min"
        -- NOT-CAPTURED: the superset check's own error (`minimise` returns it; it used to be re-run here)
        let head := if min?.isNone then toString ((clean (supErr.getD msg)).take 300)
          else toString ((clean msg).take 200)
        -- columns 12-14 (additive): ms of the `.default` run + minimisation, the number of strict re-checks,
        -- and the size of the recorded set `s0` that was minimised
        SeamCheck.emit rows s!"SEAMCHECK\t{n}\t{kind}\tFAIL\t{t1 - t0}\t[{needs}]\t{if dflt.isNone then "default-ok" else "DEFAULT-FAIL"}\t{cap}\t{head}\t[{ours}]\t[{modsS}]\t{t2 - t1}\t{nChecks}\t{s0.size}{rcCol}{hbCol}{boCol}"
  -- Completion sentinel: the driver reached the end of the module's constant list.  Without it a
  -- module with no Prop-typed declarations (only `def`/`abbrev` data, e.g.
  -- CFT.ProfiniteCohomology.RestrictedBarResolution) is indistinguishable from a run that died or
  -- was killed by the wall-clock timeout, and the gate must reject the latter (rule 2).
  SeamCheck.emit rows s!"SEAMCHECK-DONE\t{names.size}\t@@SLICE@@/@@NSLICES@@"
'''

def lean_str(x: str) -> str:
    """A Lean string literal for `x` (declaration names: no interpolation, so `{` is harmless)."""
    return '"' + x.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'


def render_template(module: str, assume: str, slice_: int = 0, nslices: int = 1, upstream: str = "min",
                    hb_recheck: int = 0, blockours: int = 0, markers: dict | None = None,
                    file_core: bool = False) -> str:
    """The driver script for one module (`assume`: comma-separated raw Name literals), checking slice
    `slice_` of `nslices` of its Prop-typed declarations (the default checks them all); `upstream` is
    `min` (every FAIL row's load-bearing set minimised) or `superset` (a row whose recorded set has no
    `ours` constant is left unminimised); `hb_recheck` is the `--hb-recheck-units` budget (0 = off);
    `blockours` the `--uncaptured-ours-check-units` budget (0 = off), with the source's `markers`
    (`source_markers`) and `file_core` deciding which rows are declared (those are not checked)."""
    mk = ", ".join(f"({lean_str(k)}, {'true' if v.get('marker_core') else 'false'})"
                   for k, v in sorted((markers or {}).items())) if blockours > 0 else ""
    return (LEAN_TEMPLATE.replace("@@INTERNAL_NAME@@", INTERNAL_NAME_LEAN)
            .replace("@@MODULE@@", module).replace("@@ASSUME@@", assume)
            .replace("@@SLICE@@", str(slice_)).replace("@@NSLICES@@", str(nslices))
            .replace("@@UPSTREAM@@", "false" if upstream in ("superset", "superset-ours") else "true")
            .replace("@@OVEROURS@@", "true" if upstream == "superset-ours" else "false")
            .replace("@@HB_RECHECK@@", str(max(0, int(hb_recheck))))
            .replace("@@BLOCKOURS@@", str(max(0, int(blockours))))
            .replace("@@MARKERS@@", mk).replace("@@FILECORE@@", "true" if file_core else "false"))


DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?"
    r"(?:private\s+|protected\s+|scoped\s+|local\s+|noncomputable\s+|unsafe\s+|partial\s+)*"
    r"(theorem|lemma|def|instance|abbrev|structure|class|inductive|opaque|example)\b\s*"
    r"([^\s:({\[⦃]+)?")
# `re.M`: the marker is searched line-by-line inside a multi-line block.  It used to be anchored
# with a bare `^` over a joined 3-line window above the declaration, so it only matched when it
# happened to be the first line of that window -- i.e. exactly three lines above the `theorem`; a
# `set_option backward… in` one or two lines above it (or inside the proof) was silently NOT counted
# as a marker and the declaration was reported as a hidden seam.
CORE_OPT_RE = re.compile(r"^\s*set_option\s+((?:backward|maxHeartbeats|synthInstance|maxRecDepth)[\w.]*)\s+\S+(\s+in\b)?", re.M)
FILE_CORE_RE = re.compile(r"^set_option\s+(?:backward|maxHeartbeats|synthInstance|maxRecDepth)\S*\s+\S+\s*(--.*)?$", re.M)

# Lines that Lean attaches to the declaration below them, and that a marker may be separated from
# the `theorem` line by: `set_option … in` (which must sit ABOVE the docstring), `open … in`,
# attributes, and lone modifiers.  Docstrings/comments are handled separately by `attached_block`
# (their text is deliberately NOT searched for markers: a docstring may quote one in prose).
IN_COMBINATOR_RE = re.compile(
    r"^\s*(?:set_option|open|attribute|variable|omit|include|local|scoped|universe|with_reducible"
    r"|suppress_compilation)\b.*\bin\s*(?:--.*)?$")
ATTR_LINE_RE = re.compile(r"^\s*@\[")
MODIFIER_LINE_RE = re.compile(r"^\s*(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s*$")


def attached_block(lines: list[str], start: int) -> tuple[int, str]:
    """The block Lean attaches to the declaration whose keyword line is `lines[start]`.

    Walks *upwards* from the declaration over its docstring / comments / attributes / `… in`
    combinators and stops at the first line that cannot belong to that block, so a
    `set_option backward.isDefEq.respectTransparency false in` is found wherever Lean accepts it
    (Lean requires it above the docstring; a fixed window missed exactly that, the natural layout).

    Returns `(index of the first attached line, the attached CODE lines joined top-to-bottom)`.
    Comment and docstring lines are part of the block (they extend it upwards) but are not part of
    the returned text: prose that merely mentions `set_option …` must not count as a marker.
    """
    i = start - 1
    code: list[str] = []
    while i >= 0:
        t = lines[i].strip()
        if t == "":                                   # blank lines inside the block are legal
            i -= 1
            continue
        if t.endswith("-/"):                          # docstring / block comment: skip to its opener
            j = i
            while j >= 0 and "/-" not in lines[j]:
                j -= 1
            if j < 0:
                break
            i = j - 1
            continue
        if t.startswith("--"):
            i -= 1
            continue
        dm = DECL_RE.match(lines[i])
        if dm and dm.group(2):
            # `@[simp] lemma foo … := rfl`: an attribute line that is itself a declaration header (a one-line
            # PREVIOUS declaration) ends the block -- walking past it attached that declaration's own
            # `set_option … in` to the one below (found by task port-slab-14-finalize-1's preamble comparison:
            # `TotalComplexQuasiIso.innerTruncFunctor` read `@[simp] lemma embLE_f …` as its preamble)
            break
        if ATTR_LINE_RE.match(lines[i]) or IN_COMBINATOR_RE.match(lines[i]) or MODIFIER_LINE_RE.match(lines[i]):
            code.append(lines[i])
            i -= 1
            continue
        break
    return i + 1, "\n".join(reversed(code))


def source_markers(path: Path) -> tuple[dict, bool, int]:
    """name-suffix -> marker flags for every top-level declaration in the file.

    `marker_core` is the only *declaration* of a transparency seam (rule 2); `marker_erw` /
    `marker_change` are reported but no longer imply `declared` -- a proof that happens to use
    `change` or `erw` says nothing about relying on a `def` unfolding, and treating it as a
    declaration silently accepted unmarked seams (`erw` has its own rule, 5)."""
    if not path.exists():
        return {}, False, 0
    src = path.read_text(encoding="utf-8", errors="ignore")
    lines = src.split("\n")
    decls = []
    for i, l in enumerate(lines):
        m = DECL_RE.match(l)
        if m and not l.startswith((" ", "\t")) and m.group(2):
            pre, above = attached_block(lines, i)
            decls.append({"kind": m.group(1), "name": m.group(2), "start": i, "pre": pre, "above": above})
    out = {}
    for k, d in enumerate(decls):
        # The body stops where the NEXT declaration's attached block starts: its marker/docstring
        # lines belong to that declaration, not to this one.
        end = decls[k + 1]["pre"] if k + 1 < len(decls) else len(lines)
        end = max(end, d["start"] + 1)
        body = "\n".join(lines[d["start"]:end])
        out[d["name"]] = {
            "line": d["start"] + 1, "kind": d["kind"],
            "marker_core": bool(CORE_OPT_RE.search(d["above"]) or CORE_OPT_RE.search(body)),
            "marker_erw": bool(re.search(r"\berw\b", body)),
            "marker_change": bool(re.search(r"^\s*change\b", body, re.M)),
            "lines": end - d["start"],
        }
    return out, bool(FILE_CORE_RE.search(src)), len(lines)


def lookup(markers: dict, fullname: str):
    parts = fullname.split(".")
    for k in range(len(parts)):
        cand = ".".join(parts[k:])
        if cand in markers:
            return markers[cand]
    return None


ASSUME: list[str] = []


def _bracket_list(field: str) -> list[str]:
    return [c.strip() for c in field.strip("[]").split(",") if c.strip()]


def prefix_ours(c: str) -> bool:
    """The OLD name-prefix test, kept only as a fallback for rows/JSON written before the module classifier."""
    return c.startswith("CFT.") or c.startswith("_private.CFT.")


def classify_needs(needs: list[str], f: list[str]) -> tuple[list[str], dict | None]:
    """`ours` = the constants whose DECLARING MODULE is under `CFT` (column 9, computed in Lean from
    `env.getModuleIdxFor?`), with the modules themselves in column 10 (parallel to `needs`).

    The name prefix is wrong both ways: `Rep.ofMulActionDualIso` / `HomologicalComplex.reshape` /
    `ChainComplex.ConnectData.*` are declared in CFT modules under Mathlib namespaces (a hidden seam on
    them passed rule 2 as `upstream`), and `_private.CFT.*` was missed by the old test here.  A row
    without the columns (a hand-run old script) falls back to the prefix test."""
    if len(f) > 9:
        ours = _bracket_list(f[9])
        mods = _bracket_list(f[10]) if len(f) > 10 else []
        return ours, (dict(zip(needs, mods)) if len(mods) == len(needs) else None)
    return [c for c in needs if prefix_ours(c)], None


# Within-module parallelism (task port-tool-seamcheck-speed): a module with more than SLICE_THRESHOLD
# Prop-typed declarations (estimated from the source: `theorem`/`lemma` keywords) is checked by k Lean
# processes, slice i handling the checked declarations with index ≡ i (mod k), k = ceil(n / SLICE_SIZE)
# capped at --jobs.  Each slice pays the import once (20-60 s), so only heavy modules are split.  Every
# `lake env lean` holds one slot of LEAN_SLOTS (size --jobs), so slices and modules share the budget.
SLICE_THRESHOLD = 60
SLICE_SIZE = 20
LEAN_SLOTS = threading.BoundedSemaphore(8)
MAX_SLICES = 8
HB_RECHECK = 0     # --hb-recheck-units: re-check budget for HB-TIMEOUT rows (0 = off; see the module docstring)
BLOCKOURS = 0      # --uncaptured-ours-check-units: ours-blocked `.default` check of uncaptured hidden rows (0 = off)
POLL_S = 5.0      # how often a running slice's rows file is read for deferred ours-blocked checks
UPSTREAM = "min"   # --upstream: `min` (minimise every FAIL row) or `superset` (skip rows with no `ours` constant recorded)


def estimate_props(repo: Path, module: str) -> int:
    markers, _, _ = source_markers(repo / (module.replace(".", "/") + ".lean"))
    return sum(1 for m in markers.values() if m["kind"] in ("theorem", "lemma"))


def n_slices(n_props: int) -> int:
    if n_props <= SLICE_THRESHOLD:
        return 1
    return max(1, min(MAX_SLICES, -(-n_props // SLICE_SIZE)))


def kill_tree(pid: int) -> None:
    """SIGKILL the descendants of `pid` (Linux `/proc/<pid>/task/*/children`; elsewhere a no-op), deepest first."""
    kids: list[int] = []
    for t in Path(f"/proc/{pid}/task").glob("*/children"):
        try:
            kids += [int(x) for x in t.read_text().split()]
        except (OSError, ValueError):
            pass
    for k in kids:
        kill_tree(k)
        try:
            os.kill(k, signal.SIGKILL)
        except OSError:
            pass


def run_slice(repo: Path, module: str, timeout: int, slice_: int, nslices: int,
              claims: Path | None = None, on_line=None, bo_only: str | None = None,
              tag_suffix: str = "") -> tuple[str, str, bool]:
    """One Lean process, slice `slice_` of `nslices`: (rows-file text, stdout+stderr, timed out).  With `claims`
    (a directory shared by the module's slices) the declarations are distributed dynamically (`SeamCheck.claim`).

    `on_line` (task port-slab-13-finalize-1-1): called with every complete line of the rows file as it appears
    (polled while the process runs), and the process gets `SEAMCHECK_BO_DEFER=1`: a row selected for the
    ours-blocked check is written with `blockours=DEFERRED` and the caller runs the check elsewhere.  `bo_only`:
    a check-only process (`SEAMCHECK_BO_ONLY=<name>`, see the template) for one such row."""
    script_dir = repo / ".lake" / "seamcheck"
    script_dir.mkdir(parents=True, exist_ok=True)
    # pid in the name, like the rows file below: two runs in one worktree (a `--assume` what-if next to a
    # plain run) wrote the same script path and each could measure the other's `assume` list.
    tag = f"{module}.{os.getpid()}" + (f".s{slice_}of{nslices}" if nslices > 1 else "") + tag_suffix
    script = script_dir / f"{tag}.lean"
    assume = ", ".join(f"`{c}" for c in ASSUME)   # raw Name literals: the def may live downstream of the checked module
    markers, file_core = ({}, False)
    if BLOCKOURS > 0:
        markers, file_core, _ = source_markers(repo / (module.replace(".", "/") + ".lean"))
    script.write_text(render_template(module, assume, slice_, nslices, UPSTREAM, HB_RECHECK, BLOCKOURS, markers, file_core),
                      encoding="utf-8")
    env = dict(os.environ)
    env["PATH"] = f"{Path.home()}/.elan/bin:" + env.get("PATH", "")
    # The rows go to a real file, flushed per declaration: a `run_cmd`'s stdout and message log are
    # isolated until the command ends, so a timeout used to discard the whole measurement.
    # pid in the name: two seamcheck runs in the same worktree (a worker's background run and the
    # gate, say) must not truncate each other's rows.  One rows file per slice.
    rows_file = script_dir / f"{tag}.rows"
    rows_file.unlink(missing_ok=True)
    env["SEAMCHECK_ROWS"] = str(rows_file)
    if claims is not None:
        env["SEAMCHECK_CLAIMS"] = str(claims)
    if on_line is not None:
        env["SEAMCHECK_BO_DEFER"] = "1"
    if bo_only is not None:
        env["SEAMCHECK_BO_ONLY"] = bo_only
    timed_out = False
    seen = 0   # complete lines of the rows file already passed to `on_line`

    def poll_rows() -> None:
        nonlocal seen
        if on_line is None or not rows_file.exists():
            return
        lines = rows_file.read_text(encoding="utf-8", errors="replace").split("\n")
        for line in lines[seen:len(lines) - 1]:   # the last element is the unterminated tail
            on_line(line)
        seen = max(seen, len(lines) - 1)

    # The output goes to a file, not a pipe: `lake env lean` runs `lean` as a CHILD, so after a kill a pipe stays
    # open until that child exits.  A timeout kills the process tree (`kill_tree`: `lean` included;
    # `subprocess.run(timeout=)` used to kill `lake` only and leave `lean` running).  No new session: a signal to
    # the driver's process group still reaches every Lean process.
    out_file = script_dir / f"{tag}.out"
    with LEAN_SLOTS:
        with open(out_file, "w", encoding="utf-8") as fo:
            p = subprocess.Popen(["lake", "env", "lean", str(script)], cwd=repo, stdout=fo,
                                 stderr=subprocess.STDOUT, text=True, env=env)
            deadline = time.monotonic() + timeout
            while True:
                try:
                    p.wait(timeout=max(0.1, min(POLL_S, deadline - time.monotonic())))
                    break
                except subprocess.TimeoutExpired:
                    poll_rows()
                    if time.monotonic() >= deadline:
                        kill_tree(p.pid)
                        p.kill()
                        p.wait()
                        timed_out = True
                        break
    out = out_file.read_text(encoding="utf-8", errors="replace") if out_file.exists() else ""
    out_file.unlink(missing_ok=True)
    poll_rows()
    row_text = rows_file.read_text(encoding="utf-8", errors="replace") if rows_file.exists() else ""
    if on_line is not None and row_text and not row_text.endswith("\n"):
        on_line(row_text.split("\n")[-1])
    # per-pid files: remove them once read, or every run leaves two files per module behind
    rows_file.unlink(missing_ok=True)
    script.unlink(missing_ok=True)
    return row_text, out, timed_out


DEFERRED_COL = "\tblockours=DEFERRED"


def deferred_name(line: str) -> str | None:
    """The declaration of a row whose ours-blocked check its slice deferred (`blockours=DEFERRED`), else None."""
    if not line.startswith("SEAMCHECK\t"):
        return None
    f = line.split("\t")
    return f[1] if "blockours=DEFERRED" in f[14:] else None


def resolve_deferred(slices: list[tuple[str, str, bool]], checks: list[tuple[str, str, bool]]
                     ) -> tuple[list[tuple[str, str, bool]], list[str]]:
    """Put the check-only processes' results (`SEAMCHECK-BO\t<name><columns>`) in place of the `blockours=DEFERRED`
    placeholder of their rows: (slices with the rows completed, names still deferred).  A completed row is
    byte-identical to the row an inline check would have written (same columns, same order).  A name still
    deferred (its check process died or timed out) makes the module incomplete (`check_module`)."""
    results: dict[str, str] = {}
    for row_text, out, _ in checks:
        for line in (row_text + "\n" + out).split("\n"):
            if line.startswith("SEAMCHECK-BO\t"):
                name, _, cols = line[len("SEAMCHECK-BO\t"):].partition("\t")
                results.setdefault(name, "\t" + cols)
    unresolved: list[str] = []
    fixed = []
    for row_text, out, to in slices:
        def fix(text: str) -> str:
            lines = text.split("\n")
            for i, line in enumerate(lines):
                name = deferred_name(line)
                if name is None:
                    continue
                if name in results:
                    lines[i] = line.replace(DEFERRED_COL, results[name], 1)
                elif name not in unresolved:
                    unresolved.append(name)
            return "\n".join(lines)
        fixed.append((fix(row_text), fix(out), to))
    return fixed, unresolved


def _trailing(f: list[str], i: int) -> dict[str, str]:
    """The trailing `key=value` columns from index `i` on (`hb-recheck=`, `default-hb=`, `blockours=`, `blockours-ms=`,
    `blockours-err=`; the error text is last and may itself contain `=`)."""
    out = {}
    for col in f[i:]:
        k, sep, v = col.partition("=")
        if sep and k in ("hb-recheck", "default-hb", "blockours", "blockours-ms", "blockours-err") and k not in out:
            out[k] = v
    return out


def _hb_recheck_col(f: list[str], i: int) -> int:
    """The `hb-recheck=<units>` column at index `i` or later (0 when absent: the row was not re-checked)."""
    v = _trailing(f, i).get("hb-recheck", "")
    return int(v) if v.isdigit() else 0


def parse_row(line: str) -> dict:
    f = line.split("\t")
    row = {"name": f[1], "kind": f[2], "status": f[3], "ms": int(f[4]) if f[4].isdigit() else -1}
    # --hb-recheck-units: OK / HB-TIMEOUT rows carry the column at index 5, FAIL rows after column 14
    row["hb_recheck"] = _hb_recheck_col(f, 14 if row["status"] == "FAIL" else 5)
    if row["status"] == "FAIL":
        needs = [c.strip() for c in f[5].strip("[]").split(",") if c.strip()] if len(f) > 5 else []
        row["needs"] = needs
        row["default"] = f[6] if len(f) > 6 else ""
        # `superset` (--upstream superset): no `ours` constant was even recorded, so `needs_ours` is exactly
        # empty and `needs` is the unminimised recorded set -- captured for the gate, which reads only `needs_ours`
        row["captured"] = (f[7] in ("min", "superset", "hb-superset")) if len(f) > 7 else False
        row["upstream_superset"] = len(f) > 7 and f[7] == "superset"
        # `hb-superset` (a row re-checked at --hb-recheck-units): not minimised, `needs_ours` decided by one
        # upstream-only check at the raised budget (see `SeamCheck.minimise`)
        row["hb_superset"] = len(f) > 7 and f[7] == "hb-superset"
        row["err"] = f[8] if len(f) > 8 else ""
        row["needs_ours"], row["needs_modules"] = classify_needs(needs, f)
        # `--upstream superset-ours`: a `superset` row that still names `ours` constants is one whose
        # block-all-ours check FAILED (or timed out), so `needs_ours` is EVERY `ours` constant of the recorded
        # set, unminimised (plain `superset` never leaves an `ours` constant in a `superset` row).
        # `port_gate_check.py seams` re-measures such a row in `min` mode before charging it
        # (task port-slab-14-finalize-1, gap 2).
        row["needs_ours_superset"] = row["upstream_superset"] and bool(row["needs_ours"])
        # additive columns 12-13: minimisation cost (ms of the `.default` run + minimisation, re-checks)
        row["min_ms"] = int(f[11]) if len(f) > 11 and f[11].isdigit() else None
        row["min_checks"] = int(f[12]) if len(f) > 12 and f[12].isdigit() else None
        row["s0_size"] = int(f[13]) if len(f) > 13 and f[13].isdigit() else None
        # --uncaptured-ours-check-units: the ours-blocked `.default` check of a NOT-CAPTURED hidden row whose
        # recorded set holds an `ours` constant or whose `.default` recording timed out (`default-hb=1`; task
        # port-slab-13-finalize-1) (None: not run -- captured, declared, neither, or the check off)
        tr = _trailing(f, 14)
        row["default_hb"] = tr.get("default-hb") == "1"
        row["blockours"] = tr.get("blockours")
        row["blockours_ms"] = int(tr["blockours-ms"]) if tr.get("blockours-ms", "").isdigit() else None
        row["blockours_err"] = tr.get("blockours-err", "")
    return row


def merge_slices(slices: list[tuple[str, str, bool]], nslices: int) -> tuple[list[dict], bool, bool, list[str], str]:
    """Merge the slices' outputs: (rows, completed, timed_out, script error lines, combined output).

    `completed` requires the completion sentinel of EVERY slice (`SEAMCHECK-DONE\t<n>\t<i>/<k>`); a missing
    slice is a PARTIAL measurement exactly like a timeout.  The sentinel goes to the rows file (like every
    other row), so look for it in BOTH texts: a `run_cmd`'s stdout is released only when the command ends,
    the rows file is flushed per line.  A sentinel without the slice field (a hand-run old script) counts
    as the whole module, i.e. only when `nslices == 1`."""
    rows, seen_rows, done, outs = [], set(), set(), []
    timed_out = False
    for row_text, out, to in slices:
        timed_out = timed_out or to
        outs.append(out)
        for line in (row_text + "\n" + out).split("\n"):
            if line.startswith("SEAMCHECK-DONE"):
                f = line.split("\t")
                if len(f) > 2 and "/" in f[2]:
                    i, k = f[2].split("/", 1)
                    if k.strip() == str(nslices):
                        done.add(i.strip())
                elif nslices == 1:
                    done.add("0")
                continue
            if not line.startswith("SEAMCHECK\t"):
                continue
            if line in seen_rows:     # the rows file wins; a hand-run script may also echo them on stdout
                continue
            seen_rows.add(line)
            rows.append(parse_row(line))
    completed = done == {str(i) for i in range(nslices)}
    out = "\n".join(outs)
    # `: error:` and, since Lean v4.2x, `: error(<kind>):` (`error(lean.synthInstanceFailed): ...`); only the
    # former was matched, so a template that failed to elaborate read as "incomplete, no script error"
    script_errors = [l[:160] for l in out.split("\n") if re.search(r": error[:(]", l)]
    return rows, completed, timed_out, script_errors, out


def hb_rows(rows: list[dict]) -> tuple[list[dict], list[dict]]:
    """(`hb_timeout_rows`, `hb_rechecked`) for the module JSON.  The first: every row still `HB-TIMEOUT`
    (its strict check exceeded the budget -- the default 400000 units, or the `--hb-recheck-units` budget
    when `recheck_units` > 0), BY NAME: until task port-slab-11-finalize-1 only their count was kept, and 2
    of slab 11's 8 such rows were hidden `ours` seams that nobody could see.  The second: every row that was
    re-checked at the raised budget, with the outcome (OK / FAIL / HB-TIMEOUT); a FAIL row also appears in
    `fails` as an ordinary FAIL, so the gate judges it like any other."""
    timeouts = [{"name": r["name"], "ms": r["ms"], "recheck_units": r.get("hb_recheck", 0)}
                for r in rows if r["status"] == "HB-TIMEOUT"]
    rechecked = [{"name": r["name"], "status": r["status"], "ms": r["ms"], "recheck_units": r["hb_recheck"]}
                 for r in rows if r.get("hb_recheck")]
    return timeouts, rechecked


def blockours_rows(rows: list[dict]) -> list[dict]:
    """Every FAIL row the ours-blocked `.default` check ran on, with its outcome (OK / FAIL / HB-TIMEOUT)."""
    return [{"name": r["name"], "status": r["blockours"], "ms": r.get("blockours_ms"),
             "err": (r.get("blockours_err") or "")[:300]}
            for r in rows if r["status"] == "FAIL" and r.get("blockours")]


def check_module(repo: Path, module: str, timeout: int) -> dict:
    n_props = estimate_props(repo, module)
    nslices = n_slices(n_props)
    # Deferred ours-blocked checks (task port-slab-13-finalize-1-1): with the check on, a slice writes a selected
    # row at once with `blockours=DEFERRED`, and each such row's check runs in a check-only Lean process of its own
    # (one per row, started as soon as the row appears, sharing the --jobs slots), merged back into the row before
    # it is parsed.  Run inline, TateLES's three heavy checks (647 + 632 + 1221 s) ran one after another in its
    # single slice: 536 s of measurement became 3023 s.
    checks: list = []
    lock = threading.Lock()
    pool = ThreadPoolExecutor(max_workers=MAX_SLICES) if BLOCKOURS > 0 else None
    submitted: set[str] = set()

    def on_line(line: str) -> None:
        name = deferred_name(line)
        if name is None:
            return
        with lock:
            if name in submitted:
                return
            submitted.add(name)
            k = len(submitted)
            checks.append(pool.submit(run_slice, repo, module, timeout, 0, nslices, None, None, name, f".bo{k}"))

    cb = on_line if pool is not None else None
    try:
        if nslices == 1:
            slices = [run_slice(repo, module, timeout, 0, 1, None, cb)]
        else:
            claims = repo / ".lake" / "seamcheck" / f"{module}.{os.getpid()}.claims"
            shutil.rmtree(claims, ignore_errors=True)
            claims.mkdir(parents=True)
            try:
                with ThreadPoolExecutor(max_workers=nslices) as ex:
                    slices = list(ex.map(lambda i: run_slice(repo, module, timeout, i, nslices, claims, cb),
                                         range(nslices)))
            finally:
                shutil.rmtree(claims, ignore_errors=True)
        with lock:
            futs = list(checks)
        bo_results = [f.result() for f in futs]
    finally:
        if pool is not None:
            pool.shutdown(wait=True)
    unresolved: list[str] = []
    if pool is not None:
        slices, unresolved = resolve_deferred(slices, bo_results)
    # the check-only processes join the merge for their time-outs and script errors (they write no `SEAMCHECK\t`
    # row and no `SEAMCHECK-DONE` sentinel, so they change neither the rows nor the completion test)
    rows, completed, timed_out, script_errors, out = merge_slices(slices + bo_results, nslices)
    if unresolved:
        completed = False
        script_errors = script_errors + [f"ours-blocked check did not finish: {n}"[:160] for n in unresolved]
    m = summarise_module(module, rows, completed, timed_out, script_errors,
                         repo / (module.replace(".", "/") + ".lean"), timeout, nslices)
    m["blockours_deferred"] = len(bo_results)   # check-only processes run (rows deferred by the slices)
    return m


def summarise_module(module: str, rows: list[dict], completed: bool, timed_out: bool, script_errors: list[str],
                     src_path: Path, timeout: int, nslices: int = 1) -> dict:
    """The module's JSON record from its parsed rows (no Lean: the self-tests feed it synthetic rows); the
    `declared` classification reads the source at `src_path` (none when it does not exist)."""
    timeouts, rechecked = hb_rows(rows)
    markers, file_core, nlines = source_markers(src_path)
    fails = [r for r in rows if r["status"] == "FAIL"]
    for r in fails:
        mk = lookup(markers, r["name"])
        r["src"] = mk
        # A seam is DECLARED by a core `set_option … in` marker (on the declaration or file-level),
        # and by nothing else.  `erw`/`change` are recorded in `weak_markers` for the dashboard and
        # for `dashboard/tools/sweep_erw.py`, but they are not declarations of a transparency seam.
        r["declared"] = bool(file_core or (mk and mk["marker_core"]))
        r["weak_markers"] = sorted(n for n in ("change", "erw") if mk and mk["marker_" + n])
    consts = Counter(c for r in fails for c in r["needs"])
    return {
        "module": module, "lines": nlines, "timed_out": timed_out, "completed": completed,
        "script_errors": script_errors[:3],
        # a timed-out run that still produced rows measured a PREFIX of the module: the rows are
        # trustworthy, the absence of a row is not (consumers must not read "0 hidden" off it).
        "partial": timed_out and bool(rows), "timeout_s": timeout,
        "checked": len(rows), "ok": sum(1 for r in rows if r["status"] == "OK"), "fail": len(fails), "hb_timeout": len(timeouts),
        # the names (the count is kept: the dashboard reads it), and the --hb-recheck-units outcomes
        "hb_timeout_rows": timeouts, "hb_recheck_units": HB_RECHECK, "hb_rechecked": rechecked,
        # the ours-blocked `.default` check of uncaptured hidden rows (--uncaptured-ours-check-units; 0 = off)
        "blockours_units": BLOCKOURS, "blockours_rows": blockours_rows(rows),
        "blockours": {st: sum(1 for x in blockours_rows(rows) if x["status"] == st) for st in ("OK", "FAIL", "HB-TIMEOUT")},
        "fail_declared": sum(1 for r in fails if r["declared"]), "fail_hidden": sum(1 for r in fails if not r["declared"]),
        # hidden seams whose proof merely uses `change`/`erw` — what the old disjunction counted as declared
        "fail_weak_only": sum(1 for r in fails if not r["declared"] and r["weak_markers"]),
        "fail_default_fail": sum(1 for r in fails if r.get("default") == "DEFAULT-FAIL"),
        "hidden_needs_ours": sum(1 for r in fails if not r["declared"] and r["needs_ours"]),
        "hidden_needs_upstream_only": sum(1 for r in fails if not r["declared"] and r["needs"] and not r["needs_ours"]),
        "hidden_needs_none_recorded": sum(1 for r in fails if not r["declared"] and not r["needs"]),
        "check_ms_total": sum(max(r["ms"], 0) for r in rows), "check_ms_max": max([r["ms"] for r in rows], default=0),
        # minimisation cost (`.default` run + minimisation) of the FAIL rows, and the slices the module ran in
        "min_ms_total": sum(r.get("min_ms") or 0 for r in fails), "min_ms_max": max([r.get("min_ms") or 0 for r in fails], default=0),
        "min_checks_total": sum(r.get("min_checks") or 0 for r in fails), "slices": nslices,
        "top_consts": consts.most_common(10),
        "not_captured": sum(1 for r in fails if not r.get("captured")),
        "fails": [{"name": r["name"], "declared": r["declared"], "weak_markers": r["weak_markers"],
                   "line": (r["src"] or {}).get("line"),
                   # The full list, not a prefix: `scripts/port_gate_check.py seams` decides
                   # `ours` vs `upstream` from this field, so truncating it hid every seam whose
                   # load-bearing set had more than 12 constants (found by review of
                   # CFT.ProfiniteCohomology.ContinuousCochain, where `fixedIncl` was 14th).
                   "needs": r["needs"],
                   # module-classified `ours` subset of `needs` (declaring module under `CFT`, ForMathlib
                   # included) and the declaring module of each need; the gate reads `needs_ours`.
                   "needs_ours": r["needs_ours"], "needs_modules": r.get("needs_modules"),
                   "captured": r.get("captured"), "upstream_superset": r.get("upstream_superset", False),
                   "hb_superset": r.get("hb_superset", False),
                   "needs_ours_superset": r.get("needs_ours_superset", False),
                   "default": r.get("default"), "err": r["err"][:160],
                   "min_ms": r.get("min_ms"), "min_checks": r.get("min_checks"), "s0_size": r.get("s0_size"),
                   "hb_recheck": r.get("hb_recheck", 0), "default_hb": r.get("default_hb", False),
                   "blockours": r.get("blockours"),
                   "blockours_ms": r.get("blockours_ms"), "blockours_err": (r.get("blockours_err") or "")[:400]}
                  for r in fails],
    }


CHECKER_HASH = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()[:16]
_STAGING_DIRNAME = "staging"  # tend's merge-validation clone: <root>/staging


def cache_dir(repo: Path, arg: str | None) -> Path | None:
    """Resolve --cache: an explicit directory, `none`, or `auto` (see the module docstring)."""
    if arg == "none":
        return None
    if arg and arg != "auto":
        return Path(arg)
    env = os.environ.get("SEAMCHECK_CACHE")
    if env:
        return None if env == "none" else Path(env)
    if repo.name == _STAGING_DIRNAME:
        # The trusted pre-merge clone: never read what worker sessions wrote; keep a private cache of its own.
        return repo / ".lake" / "seamcache"
    for cand in (repo.parent.parent / ".seamcache",):
        if cand.is_dir():
            return cand
    return repo / ".lake" / "seamcache"


def cache_key(repo: Path, module: str) -> str | None:
    """None when the module has no lake trace (not built): nothing to key on, nothing to cache.

    The trace's depHash covers the source AS OF THE LAST SUCCESSFUL BUILD; the `declared`/`line`
    classification is read from the LIVE source at check time, so the live source's hash is part of
    the key too (an edit without a rebuild must miss, not replay the old classification)."""
    rel = module.replace(".", "/")
    lib = repo / ".lake" / "build" / "lib" / "lean"
    trace = lib / (rel + ".trace")
    try:
        t = json.loads(trace.read_text(encoding="utf-8"))
        dep = t.get("depHash")
        olean = (t.get("outputs") or {}).get("o")
        if not isinstance(dep, str) or not olean:
            return None
        src = hashlib.sha256((repo / (rel + ".lean")).read_bytes()).hexdigest()
        # The trace's `outputs.o` is the olean hash as of the last COMPLETED build; lake writes the new .olean
        # before the new .trace, so a killed build leaves a new .olean under an old trace and lake's
        # up-to-date check (depHash + existence) does not repair it. The measurement is of the .olean that
        # `lake env lean` loads, so its live bytes are in the key (OSError when unbuilt -> None).
        olean_live = hashlib.sha256((lib / (rel + ".olean")).read_bytes()).hexdigest()
        return hashlib.sha256(json.dumps([dep, olean, src, olean_live, CHECKER_HASH, sorted(ASSUME), HB_RECHECK, BLOCKOURS]).encode()).hexdigest()[:24]
    except (ValueError, OSError):
        return None


def _tree_up_to_date(repo: Path, module: str) -> bool:
    """Is the module AND its whole transitive closure up to date? `lake build --no-build <M>` recomputes
    every depHash from the live tree and exits 0 only then (3 when something needs a rebuild; it writes no
    artifact, at most a `.trace.nobuild` note). The module's own trace cannot tell: it records its imports
    as of ITS last build, so after `edit D; lake build CFT.D` the dependents' traces are stale while `lean`
    already loads the new D.olean. Any failure (out of date, unknown target, timeout) makes the module
    uncacheable -- the measurement is still returned, just not read from or written to the cache."""
    env = dict(os.environ)
    env["PATH"] = f"{Path.home()}/.elan/bin:" + env.get("PATH", "")
    try:
        r = subprocess.run(["lake", "build", "--no-build", module], cwd=repo, capture_output=True,
                           timeout=900, env=env)
    except (OSError, subprocess.TimeoutExpired):
        return False
    return r.returncode == 0


def _olean_stamp(repo: Path, module: str):
    p = repo / ".lake" / "build" / "lib" / "lean" / (module.replace(".", "/") + ".olean")
    try:
        st = p.stat()
        return (st.st_ino, st.st_size, st.st_mtime_ns)
    except OSError:
        return None


def _build_in_progress(repo: Path) -> bool:
    """Is a `lake build` (or `lake env lean` compile) running with its cwd inside this repo? Lake writes a
    module's new .olean BEFORE its .trace, so a measurement taken while a build runs may pair a new olean
    with an old key; such results are returned but never stored. Processes we cannot inspect are ignored."""
    root = str(repo.resolve())
    try:
        for pid in os.listdir("/proc"):
            if not pid.isdigit() or int(pid) == os.getpid():
                continue
            try:
                cwd = os.readlink(f"/proc/{pid}/cwd")
                if cwd != root and not cwd.startswith(root + "/"):
                    continue
                with open(f"/proc/{pid}/cmdline", "rb") as fh:
                    argv = fh.read().split(b"\0")
            except OSError:
                continue
            # `lake build --no-build` is our own freshness probe (see `_tree_up_to_date`); it writes no artifact.
            if argv and argv[0].rsplit(b"/", 1)[-1] == b"lake" and b"build" in argv[1:] and b"--no-build" not in argv[1:]:
                return True
    except OSError:
        pass
    return False


def complete(r: dict) -> bool:
    return bool(r.get("completed")) and not r.get("timed_out") and not r.get("script_errors") and not r.get("partial")


def check_module_cached(repo: Path, module: str, timeout: int, cdir: Path | None) -> dict:
    key = cache_key(repo, module) if cdir is not None else None
    cf = cdir / f"{module}.{key}.json" if key else None
    # Freshness precondition: the key describes the tree only if nothing in the module's closure is newer
    # than its trace. A stale tree neither reads (the record would describe other imports) nor writes.
    stale = cf is not None and not _tree_up_to_date(repo, module)
    if cf is not None and not stale and cf.exists():
        try:
            r = json.loads(cf.read_text(encoding="utf-8"))
            if isinstance(r, dict) and r.get("module") == module and complete(r):
                r["cached"] = True
                r["cache_key"] = key
                return r
        except (ValueError, OSError):
            pass
    stamp_before = _olean_stamp(repo, module) if cf is not None else None
    build_before = _build_in_progress(repo) if cf is not None else False
    r = check_module(repo, module, timeout)
    r["cached"] = False
    if cf is not None and complete(r):
        # Store only a measurement whose inputs provably did not move underneath it (TOCTOU guard).
        skip = None
        if stale or not _tree_up_to_date(repo, module):
            skip = "tree not up to date (`lake build --no-build` failed): an import may be newer than the module's trace"
        elif build_before or _build_in_progress(repo):
            skip = "lake build running in this tree during the measurement"
        elif cache_key(repo, module) != key:
            skip = "key changed during the measurement"
        elif _olean_stamp(repo, module) != stamp_before:
            skip = ".olean replaced during the measurement"
        if skip:
            r["cache_skipped"] = skip
        else:
            r["cache_key"] = key
            try:
                cf.parent.mkdir(parents=True, exist_ok=True)
                tmp = cf.with_name(cf.name + f".{os.getpid()}.tmp")
                tmp.write_text(json.dumps(r, indent=1), encoding="utf-8")
                tmp.replace(cf)  # atomic: two runs measuring the same key never see a torn file
            except OSError:
                pass
    return r


def main() -> None:
    global ASSUME, LEAN_SLOTS, MAX_SLICES, SLICE_THRESHOLD, SLICE_SIZE, UPSTREAM, HB_RECHECK, BLOCKOURS
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=1500)
    ap.add_argument("--out")
    ap.add_argument("--assume", default="", help="comma-separated constants to treat as implicit_reducible (what-if)")
    ap.add_argument("--cache", default="auto", help="result cache directory, `none`, or `auto` (see module docstring)")
    ap.add_argument("--slice-threshold", type=int, default=SLICE_THRESHOLD,
                    help="split a module with more Prop declarations than this across Lean processes")
    ap.add_argument("--slice-size", type=int, default=SLICE_SIZE, help="target Prop declarations per slice")
    ap.add_argument("--upstream", choices=("min", "superset", "superset-ours"), default="min",
                    help="minimise every FAIL row's load-bearing set (min, default); or leave a row whose recorded set "
                         "has no `ours` constant unminimised (superset: faster; `needs_ours`, all the gate reads, is the same); "
                         "or also replace per-row minimisation of ours-bearing rows with ONE block-all-ours check "
                         "(superset-ours: fastest; `needs_ours` empty iff the proof elaborates with every `ours` def opaque, "
                         "else every `ours` of the recorded set -- over-reports, never hides; task gate-probe #2, default off)")
    ap.add_argument("--hb-recheck-units", type=int, default=0,
                    help="re-run the strict check of every HB-TIMEOUT row once at this budget (maxHeartbeats units, "
                         "e.g. 40000000); 0 (default) = off. The default 400000-unit budget is unchanged")
    ap.add_argument("--uncaptured-ours-check-units", type=int, default=0,
                    help="for every NOT-CAPTURED FAIL row of an undeclared theorem whose recorded set holds an `ours` "
                         "constant, run the ours-blocked `.default` strict check at this budget (e.g. 1000000); "
                         "0 (default) = off. Row columns blockours=OK|FAIL|HB-TIMEOUT (the gate reads them)")
    ap.add_argument("modules", nargs="+")
    a = ap.parse_args()
    LEAN_SLOTS = threading.BoundedSemaphore(max(1, a.jobs))
    MAX_SLICES = max(1, a.jobs)
    SLICE_THRESHOLD, SLICE_SIZE = a.slice_threshold, max(1, a.slice_size)
    UPSTREAM = a.upstream
    HB_RECHECK = max(0, a.hb_recheck_units)
    BLOCKOURS = max(0, a.uncaptured_ours_check_units)
    ASSUME = [c.strip() for c in a.assume.split(",") if c.strip()]
    repo = Path(a.repo).resolve()
    mods = []
    for m in a.modules:
        if m.endswith(".lean"):
            p = Path(m)
            rel = p.resolve().relative_to(repo) if p.is_absolute() else Path(m)
            mods.append(str(rel)[:-5].replace("/", "."))
        else:
            mods.append(m)
    # The cache key (checker hash, --assume, trace/olean/source) does not see --upstream: a `superset` run is
    # never read from nor written to the cache, so a cached record is always a `min` measurement.
    cdir = cache_dir(repo, a.cache) if UPSTREAM == "min" else None
    if cdir is not None:
        try:
            cdir.mkdir(parents=True, exist_ok=True)
        except OSError:
            cdir = None
    results = []
    # heaviest modules first: their slices then start first and the tail is shortest
    mods.sort(key=lambda m: -estimate_props(repo, m))
    with ThreadPoolExecutor(max_workers=a.jobs) as ex:
        futs = {ex.submit(check_module_cached, repo, m, a.timeout, cdir): m for m in mods}
        for fut in as_completed(futs):
            r = fut.result()
            results.append(r)
            print(f"{r['module']:62} checked={r['checked']:4} FAIL={r['fail']:4} hidden={r['fail_hidden']:4} declared={r['fail_declared']:3} "
                  f"hb={r['hb_timeout']} bo={r.get('blockours', {}).get('FAIL', 0)}/{len(r.get('blockours_rows', []))} ms={r['check_ms_total']:7} min_ms={r.get('min_ms_total', 0):8} checks={r.get('min_checks_total', 0):6} slices={r.get('slices', 1)}{(' TIMEOUT(partial)' if r['partial'] else ' TIMEOUT') if r['timed_out'] else ''}{' SCRIPT-ERR' if r['script_errors'] else ''}{' CACHED' if r.get('cached') else ''}",
                  file=sys.stderr, flush=True)
    results.sort(key=lambda r: r["module"])
    T = lambda k: sum(r[k] for r in results)
    consts = Counter()
    for r in results:
        for c, n in r["top_consts"]:
            consts[c] += n
    lines = T("lines")
    summary = {
        "modules": len(results), "lines": lines, "checked": T("checked"), "ok": T("ok"), "fail": T("fail"), "hb_timeout": T("hb_timeout"),
        "hb_timeout_rows": [f"{r['module']}::{x['name']}" for r in results for x in r.get("hb_timeout_rows", [])],
        "hb_recheck_units": HB_RECHECK,
        "blockours_units": BLOCKOURS,
        "blockours": {st: sum(r.get("blockours", {}).get(st, 0) for r in results) for st in ("OK", "FAIL", "HB-TIMEOUT")},
        "blockours_rows": [f"{r['module']}::{x['name']}: {x['status']}" for r in results for x in r.get("blockours_rows", [])],
        "hb_rechecked": {st: sum(1 for r in results for x in r.get("hb_rechecked", []) if x["status"] == st)
                         for st in ("OK", "FAIL", "HB-TIMEOUT")},
        "fail_declared": T("fail_declared"), "fail_hidden": T("fail_hidden"), "fail_weak_only": T("fail_weak_only"),
        "fail_default_fail": T("fail_default_fail"),
        "hidden_needs_ours": T("hidden_needs_ours"), "hidden_needs_upstream_only": T("hidden_needs_upstream_only"),
        "hidden_needs_none_recorded": T("hidden_needs_none_recorded"),
        "fail_rate": round(T("fail") / max(T("ok") + T("fail"), 1), 4), "not_captured": T("not_captured"),
        "hidden_per_100_lines": round(100 * T("fail_hidden") / max(lines, 1), 3) if lines else None,
        "check_ms_total": T("check_ms_total"),
        "min_ms_total": sum(r.get("min_ms_total") or 0 for r in results),
        "min_checks_total": sum(r.get("min_checks_total") or 0 for r in results),
        "timed_out": sum(r["timed_out"] for r in results),
        "partial": sum(r["partial"] for r in results),   # timed out but measured a prefix
        "unmeasured_modules": sorted(r["module"] for r in results if r["timed_out"] or r["script_errors"]),
        "script_errors": sum(1 for r in results if r["script_errors"]),
        "cached": sum(1 for r in results if r.get("cached")),
        "cache_dir": str(cdir) if cdir is not None else None,
        "top_unfolded_consts": consts.most_common(30),
    }
    print(json.dumps(summary, indent=1))
    if a.out:
        Path(a.out).write_text(json.dumps({"summary": summary, "modules": results}, indent=1))


if __name__ == "__main__":
    main()
