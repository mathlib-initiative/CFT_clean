#!/usr/bin/env bash
# The port gate (PORT_STANDARD.md §3, rules 1-6). Runs in a worktree; exit 1 = not mergeable.
# Changed files = Lean files under CFT/ that differ from the merge-base with the integration branch.
set -uo pipefail
cd "$(dirname "$0")/.."
LOG=.lake/port-gate-build.log
TARGET="${PORT_TARGET_BRANCH:-port/cft}"
BASE="$(git merge-base HEAD "$TARGET" 2>/dev/null || git merge-base HEAD main 2>/dev/null || echo HEAD)"
# Exported for the sigdiff check: a module already present at BASE is not being ported by this PR,
# so a statement that differs from `port-source` *already at BASE* is pre-existing (CFT_clean's own
# modules never came from port-source); only what this PR changes is charged. See port_gate_check.py.
export PORT_GATE_BASE="$BASE"
mapfile -t CHANGED < <(git diff --name-only "$BASE" -- 'CFT/**/*.lean' CFT.lean | grep '\.lean$' | while read -r f; do [[ -f "$f" ]] && echo "$f"; done)
echo "== port gate: ${#CHANGED[@]} changed Lean file(s) vs $(git rev-parse --short "$BASE")"
echo "== task files (schema, priorities, deps, cycles — what tend's post-merge validation checks)"
python3 scripts/port_gate_check.py tasks || exit 1

echo "== checker self-tests (the seam checker decides rules 2-4; a broken checker is a silent pass)"
python3 dashboard/tools/test_seamcheck_markers.py || exit 1
python3 dashboard/tools/test_seamcheck_names.py || exit 1
python3 dashboard/tools/test_seamcheck_slices.py || exit 1
python3 scripts/test_port_gate_unmeasured.py || exit 1
python3 scripts/test_port_gate_inherited.py || exit 1
python3 scripts/test_port_gate_classifier.py || exit 1
python3 scripts/test_port_gate_sigitems.py || exit 1
python3 scripts/test_port_gate_hbtimeout.py || exit 1
python3 scripts/test_port_gate_blockours.py || exit 1
python3 scripts/test_port_gate_superset.py || exit 1

echo "== sorry census"
python3 scripts/sorry_check.py --check || exit 1

echo "== lake build (full)"
lake build >"$LOG" 2>&1
if ! grep -q "Build completed successfully" "$LOG"; then
  echo "GATE FAIL: build not green"; grep -E "^error" "$LOG" | head -20; exit 1
fi
echo "   $(tail -1 "$LOG")"

if [[ ${#CHANGED[@]} -eq 0 ]]; then echo "GATE PASS (no changed Lean files)"; exit 0; fi

echo "== rule 1: file-level options"
python3 scripts/port_gate_check.py global-options "${CHANGED[@]}" || exit 1
echo "== rule 5: linter warnings in changed files"
python3 scripts/port_gate_check.py warnings "$LOG" "${CHANGED[@]}" || exit 1
echo "== rule 5: statements vs port-source"
# statements: files new to this repository are compared with port-source; files that already existed
# here (cleaned Foundations / Part 7 modules) are compared with the merge base — their divergence from cft is intended.
NEWF=(); OLDF=(); for f in "${CHANGED[@]}"; do if git cat-file -e "$BASE:$f" 2>/dev/null; then OLDF+=("$f"); else NEWF+=("$f"); fi; done
[[ ${#NEWF[@]} -gt 0 ]] && { python3 scripts/port_gate_check.py sigdiff port-source "${NEWF[@]}" || exit 1; }
[[ ${#OLDF[@]} -gt 0 ]] && { python3 scripts/port_gate_check.py sigdiff "$BASE" "${OLDF[@]}" || exit 1; }
echo "== rules 2-4: seams (proof terms at .implicit transparency)"
MODS=(); for f in "${CHANGED[@]}"; do m="${f%.lean}"; MODS+=("${m//\//.}"); done
# Per-module budget. 1500 s was not enough for the largest modules (CFT.ProfiniteCohomology.Deflation:
# ~45 min of checking), and a timed-out module used to be reported as 0 seams — a silent pass. The
# budget is per module and modules run in parallel, so raising it costs wall clock only where needed;
# `port_gate_check.py seams` now fails on a module it could not measure.
# Seam cache trust rule (2026-09-30): a cache record is a worker's claim. Gates the ORCHESTRATOR invokes -- this
# script run as tend's validation command in the worker's worktree, or as the pre-merge command in the staging
# clone -- carry no agent environment and must measure for themselves (`--cache none`). Inside a worker session
# (TEND_WORKTREE_ID set) the shared cache may be used: a poisoned record can then mislead only that worker's own
# run. PORT_GATE_SEAM_CACHE overrides (a directory, `none`, or `auto`).
SEAM_CACHE="${PORT_GATE_SEAM_CACHE:-}"; if [[ -z "$SEAM_CACHE" ]]; then if [[ -n "${TEND_WORKTREE_ID:-}" ]]; then SEAM_CACHE=auto; else SEAM_CACHE=none; fi; fi
# Upstream minimisation (task port-tool-seamcheck-speed): the gate reads only `needs_ours`, so a FAIL row whose
# recorded set holds no `ours` constant need not be minimised (`--upstream superset`: same `needs_ours`, same
# `captured`, by construction; measured identical on the 14-module equivalence sample). Superset runs are never
# cached, so a run that may use the cache (worker session) keeps the cacheable full minimisation.
# PORT_GATE_SEAM_UPSTREAM overrides (`min`, `superset`, or `superset-ours`).
# Gate-speed #2 (2026-10-04): the cache=none path (orchestrator / pre-merge / staging — the serialization
# bottleneck) defaults to `superset-ours`, which replaces each ours-bearing row's leave-one-out gallop with one
# block-all-ours-opaque check. Safe by construction: block-all-ours passing IS "no ours def is load-bearing", and
# if `min` finds def D load-bearing then all-ours-opaque (⊇ {D}) also fails — so `superset-ours` FAILs whenever
# `min` FAILs and can never hide a seam `min` catches (worst case: a stricter, loud spurious FAIL). Timeout counts
# as fail. Workers (cache=auto) stay on `min` to keep the cacheable full minimisation. Revert: set this line back
# to `superset`, or pin `PORT_GATE_SEAM_UPSTREAM=superset`.
# Over-report cure (task port-slab-14-finalize-1, gap 2, option (b)): a `superset-ours` row whose block-all-ours check
# failed carries EVERY `ours` constant of its recorded set (seamcheck JSON `needs_ours_superset: true`); three slab-14
# rows were charged that way although `min` finds them clean. `port_gate_check.py seams` now re-measures, in `min` mode
# (`scripts/seamprobe.py` `probe`, one Lean process per module, in parallel), only the rows it would otherwise CHARGE
# (undeclared and not inherited, or declared with an `ours` constant lacking a verdict), and judges the minimised
# `needs_ours`; a re-measure that times out (PORT_GATE_SUPERSET_PROBE_TIMEOUT, default 3600 s) keeps the unminimised
# charge, labelled. `min` mode is untouched. PORT_GATE_SUPERSET_REMEASURE=0 turns the re-measure off.
# Measured 2026-10-05, gate settings (--jobs 6, --cache none, hb 40M, uncaptured 1M), the three slab-14 modules
# (ClassFormations.{TateLESCompositeZero, TateLESBoundaryZeroSnakeFactoredLimitContinuity,
# TateProfiniteZeroSnakeTargetProjection}), the two runs side by side: `superset-ours` 569 s wall, `min` 556 s (same 23
# theorems; `min` -> rules 2-4 OK). On the superset JSON, base 0809f3009: re-measure off -> hidden ours 2 (leg1_continuous,
# tateProfiniteMap_comp_limMap_unSnakeδFactored_zero, as in slab-14-report §3); base port/cft -> rule 3 (snakeTargetπ₂Iso);
# re-measure on -> 3 rows re-measured, all cleared (min needs_ours [], [], [coeffInvariantsMapG]: has a verdict), rules
# 2-4 OK, +140 s wall (three Lean processes in parallel, import-dominated). Paid only on a run that would otherwise fail.
SEAM_UPSTREAM="${PORT_GATE_SEAM_UPSTREAM:-}"; if [[ -z "$SEAM_UPSTREAM" ]]; then if [[ "$SEAM_CACHE" == none ]]; then SEAM_UPSTREAM=superset-ours; else SEAM_UPSTREAM=min; fi; fi
# HB re-check (task port-slab-11-finalize-1): a theorem whose strict check runs out of the 400000-unit budget is an
# `hb-timeout` row -- neither a pass nor a seam; 2 of slab 11's 8 were hidden `ours` seams. The gate re-checks each once at
# 40M units: a pass is OK, a failure is an ordinary FAIL row (judged by rule 2), a second timeout is listed by name. Measured
# on slab 11's five hb-timeout modules (8 rows, all clean now): 171 s -> 798 s wall at --jobs 6, dominated by one 510 s row;
# on the pre-fix TateCorestrictionNaturality (one hidden seam behind an hb row): 680 s, the seam reported as hidden `ours`.
# PORT_GATE_HB_RECHECK overrides the budget (0 = off).
SEAM_HB="${PORT_GATE_HB_RECHECK:-40000000}"
# Uncaptured rows (task port-slab-12-finalize-1): a FAIL row whose `.default` recording did not converge is
# `captured: false`, and the gate skipped it whatever it unfolded -- 2 of slab 12's 9 uncaptured hidden rows naming
# `ours` constants were seams. seamcheck runs the ours-blocked `.default` check (the stored term at `.default`, every
# `ours` constant not unfolding at `.implicit` refused) on each such undeclared row at 1M units: `blockours: FAIL`
# is hidden `ours` (rule 2), `HB-TIMEOUT` is listed by name. Measured 2026-10-03 at the gate's settings (--jobs 6,
# --cache none, --upstream superset): slab 12's three modules with uncaptured `ours` rows (Cup.FunctorialTate,
# ProfiniteCup.LayerCorProjection, ProfiniteCohomology.TateConnecting): 740 s wall with the check and 740 s without
# (run side by side): its 10 rows cost 363 s of Lean time (2-97 s each), absorbed by FunctorialTate's 4 slices; all OK.
# The pre-fix FunctorialTate (2b9f88602^, compiled as CFT.Scratch.X; --slice-threshold 12 --slice-size 12, --jobs 8):
# 394 s wall, 7 rows (255 s), the two slab-12 seams FAIL (tateZeroPi_tateCup_zero_zero, tateCup_conj_general).
# Since task port-slab-13-finalize-1 the check also runs on an uncaptured row whose `.default` recording ran out of
# heartbeats (`default-hb=1`: its trace is a prefix, so an empty `ours` part proves nothing). Measured 2026-10-03, gate
# settings, run side by side: ProfiniteCohomology.TateLES (46 theorems, 1 slice, 3 such rows) 536 s wall with the check
# off, 3023 s with it on (exact₁ OK 647 s, exact₃ OK 632 s, exact₂ HB-TIMEOUT 1221 s, run serially in the one slice --
# within 600 s of the 3600 s module timeout); the pre-fix TateLES (f367ec199^, as CFT.Scratch.TateLESPre): 3016 s, the
# slab-13 seam reported (tateProfiniteLES_exact₁ FAIL 640 s, gate FAIL); ClassFormations.TateLESAMiddleLimitCompact:
# 1290 s, unTateMiddleContα HB-TIMEOUT 1232 s (selected already: its trace names `ours`). Follow-up on the wall cost:
# task port-slab-13-finalize-1-1: seamcheck now defers each selected row's check to a check-only Lean process of its own
# (started as soon as the slice writes the row, sharing the --jobs slots), so the checks run in parallel with the slice and
# with each other. Measured 2026-10-03, gate settings, run side by side: TateLES 2980 s wall before -> 1541 s after (the
# 1185 s exact₂ HB-TIMEOUT check is now the critical path; rows, statuses and JSON identical apart from timings and the
# HB-TIMEOUT error's location text); ProfiniteCup.LayerCorProjection 352 s -> 354 s (1 deferred check, 2 s);
# TateLESAMiddleLimitCompact 18 s -> 18 s (no selected row since port-slab-13-followup-1 decided unTateMiddleContα).
# PORT_GATE_UNCAPTURED_CHECK overrides the budget (0 = off).
SEAM_BO="${PORT_GATE_UNCAPTURED_CHECK:-1000000}"
python3 dashboard/tools/seamcheck.py --repo . --jobs "${PORT_GATE_JOBS:-6}" --timeout "${PORT_GATE_SEAM_TIMEOUT:-3600}" --cache "$SEAM_CACHE" --upstream "$SEAM_UPSTREAM" --hb-recheck-units "$SEAM_HB" --uncaptured-ours-check-units "$SEAM_BO" --out .lake/port-seams.json "${MODS[@]}" >/dev/null 2>.lake/port-seams.log \
  || { echo "GATE FAIL: seamcheck did not run"; tail -5 .lake/port-seams.log; exit 1; }
python3 scripts/port_gate_check.py seams .lake/port-seams.json "${CHANGED[@]}" || exit 1
echo "GATE PASS"
