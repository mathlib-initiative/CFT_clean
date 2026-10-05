# Slab 15 report — 22 modules (levels 36–40)

Task `port-slab-15-finalize` (worktree_000431, base `7a108fcbf`), 2026-10-05. Numbers come from the commands in §8; `.lake/` is
gitignored, so this report is the durable record. **One Lean change** (two modules, one tactic each, §3): the slab-level check found
a declared row whose `upstream` annotation hid an `ours` need. The finalize also adds the probes of §4, one verdict file, the harvest (§7)
and this report; the two undecided rows of §4 go to the non-blocking `port-slab-15-followup-1`.
The task's generated list holds 53 modules; **22 are present** (the title's count). The other 31 (`ClassFormations.{CofinalLayer*,
CofinalHomLayerReductionEquivNat, CofinalResidualQuotConjugation, DeflationCupProjectionGenuine*, DeflationForwardMorphismNTNat,
GenuineCoeffDescentReconcile, NakayamaTateNonpos*, Residual*}`, `FiniteReciprocity.NakayamaPairingGroupIso`, `ProfiniteCup.UNSurjHypProvider`)
import a part aggregator and were re-levelled by the operator to levels 57–59 (`port-*-l57-1`, `-l59-1`; the moves are in the
chunks' notes); `port-classformations-l36-2` and `port-finitereciprocity-l36-1` ended empty.

**PR base.** `main` is at `392e92e5c` (PR #34, slab 14, merged) = `git merge-base main HEAD`. **19 of the 22 modules are already on
`main`** (landed early, measured in slab 14's PR window, report-14 §2), **3 are new** (`ProfiniteCohomology.{ContinuousInfResExact,
ContinuousInfResRecColim, ContinuousInfResRecColimGeneric}`), 1 modified (`ContinuousInfResShiftLayerLeftMatchWholeU`, +13 lines of tags).
The PR diff (`git diff 392e92e5c HEAD -- CFT/`) is **34 Lean files (3 A, 31 M, +5.0k/−0.8k)**: the 4 new/modified slab modules plus
**30 other modified files** (§2) — the idle-slot debt tasks of §F40 (batches 9–11) and `port-slab-14-followup-1`. No later-slab module
landed early in this window. Every check below was run against `port/cft` and `392e92e5c`.

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` | `Build completed successfully (4788 jobs)`; the only warning is the licensed `ResCupCompat` sorry |
| gate | `bash scripts/port-gate.sh` (`.lake/gate.log`) | `GATE PASS (no changed Lean files)`; `SORRY GATE PASS: 1 licensed sorries (baseline 1), 0 tracked` |
| gate after the §3 fix | `bash scripts/port-gate.sh` (`.lake/gate2.log`) and `PORT_GATE_SEAM_CACHE=none bash scripts/port-gate.sh` (orchestrator mode, `.lake/gate3.log`) | both `GATE PASS`: `rule 5 OK: 0 warnings`, `statements preserved in 2 file(s)`, `seams: 30 theorems in 2 module(s); hidden ours 0; declared ours 0` → `rules 2-4 OK` |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rules 2–4, slab | `PORT_GATE_BASE=<base> python3 scripts/port_gate_check.py seams .lake/slab-15-seams.json <22 files>` | both bases: `215 theorems in 22 module(s); hidden ours 0; declared ours 0; mode attempt; hb-recheck OK 5; uncaptured ours-blocked OK 3, HB-TIMEOUT 3` → `rules 2-4 OK`; the 3 undecided rows are in §4 |
| rules 2–4, PR-window extras | same over `.lake/pr-extra-seams.json` (30 files, orchestrator's `--upstream superset-ours` mode) | both bases: `1418 theorems in 30 module(s); hidden ours 0; declared ours 8; mode attempt; hb-recheck OK 13, FAIL 1; uncaptured ours-blocked OK 55, HB-TIMEOUT 5` → `rules 2-4 OK`; against `392e92e5c` the gate re-measured 1 superset row in `min` mode (`TateConnecting.tateProfiniteδNeg_comp_π`: superset 1 ours → min `[]`, cleared, 77 s) |
| statements | `PORT_GATE_BASE=392e92e5c python3 scripts/port_gate_check.py sigdiff port-source <3 added>`; `sigdiff 392e92e5c <31 modified>` | `rule 5 OK` in 3 and 31 files; 3 reshaped modules print 40 statements for the reviewer (§2) |
| slab-level ledger check | every declared row naming an `ours` constant in the 52 measured files against `dashboard/definitions/` and `annotations.json` (`.lake/fin/analyse.py`) | OK — every such row is annotated and every captured row's definitions have non-hollow verdicts; two uncaptured rows name verdict-less definitions in their unminimised sets (§3) |

## 2. What is in the slab

* **22 modules landed**, 11.7 kloc, by 15 non-empty chunk tasks (`port-{classformations,profinitecohomology,profinitecup}-l36..l40-*`).
  New against `main`: the three `ProfiniteCohomology.ContinuousInfRes{Exact,RecColim,RecColimGeneric}` (`port-profinitecohomology-l39-1`,
  `-l40-1`; 3.9 kloc), all three in `tasks/sources/reshaped_modules.json`.
* **PR-window extras** (30 files, measured too, TechDebt §P9 rule (b)): 22 debt tasks (§F40 batches 9–11: `Cup.{DiagonalChain, Functorial,
  FunctorialTate, TateExplicit}`, nine `Foundations` modules, `ProfiniteCohomology.{HomologyRestrictionShapiro*, TateConnecting,
  TateCorestrictionLimit, Deflation}`, `ProfiniteCup.{Basic, Compat, ResCupCompat}`, `ClassFormations.{RestrictedDeflationTransition,
  TateProfiniteZeroPadicBridge}`), `port-slab-14-followup-1` (`ContinuousInfResRecSES`, `-RecSESGeneric`, `-USideColimitConj`,
  `CorLayerCoeffTransportDelta`) and tags from the l39/l40 chunks (`ContinuousInfResDiagram`, `-RightUSide`). Debt reduction in the 31
  modified files: `set_option … in` lines 197 → 138, `erw` 78 → 41, `implicit_reducible` 165 → 179 (`git show 392e92e5c:<f>`, comments
  stripped, `.lake/fin/static.py`); 28 `@[implicit_reducible]` lines added in the window, 0 removed.
* **Retirement map: no row added.** **Reshaped modules: 1 entry added** (`ContinuousInfResRecColimGeneric`, by `-l40-1`), 1 reason
  expanded (`ContinuousInfResRecColim`, `-l39-1`). sigdiff prints 40 reshaped statements in 3 modules (`ContinuousInfResExact` 25,
  `ContinuousInfResRecColim` 14, `ContinuousInfResRecColimGeneric` 1), each against `CONTCOHOM_TOPREP.md` §2: functor-level
  `(continuousCohomology k ↥U i).obj (discreteModel …)` → object-level `continuousCohomology i (discreteModel …)`, `continuousInf X n U` →
  `continuousInf (discreteModel X) n (U : Subgroup G)`. The `+` lines include declarations with no `port-source` counterpart, which the
  reviewer should check as extractions: `continuousInf_contShiftUp_δ_eq`, `layerInfResShiftInfApp_comp_δ`,
  `inflationMap_contLayerIso_inv_continuousInf` (from the 109-line `layerInfResShiftInf_colim_δ_source_core`), `layerInfResRawInfl(Φ)_one_eq_conjH1Change_comp`,
  four `…ColimIso` defs with `_hom` lemmas, and two `_root_.CFT.Foundations.*_hom_toLinearMap` API lemmas stated in a ProfiniteCohomology module.
* **Ledger.** 81 verdict files name a slab-15 chunk: **53 `tagged`, 27 `api-lemma`, 1 `restructured`** (17 of the tagged were counted by
  slab 14 as window extras; 14 tagged and 19 api-lemma were added in this window, by `-l39-1`/`-l40-1`). The window's debt tasks add 10
  tagged and 13 api-lemma, and move **two `difficult` verdicts to `api-lemma`**: `Foundations.corNorm` (`port-debt-cup-functorial-1`)
  and `Foundations.resInv` (`port-debt-cup-functorialtate-1`). No `difficult` or `deferred` verdict was added. Ledger-wide: 2061 verdicts
  (1604 tagged, 410 api-lemma, 24 restructured, 23 difficult, 0 deferred).
* **Gate/tool commits in the window** (`git log 392e92e5c..HEAD -- scripts/ dashboard/tools/ PORT_STANDARD.md`): `5c8aa57bc` (the
  inherited test compares the attached preamble — a marker removed above an unchanged theorem now makes it "changed"; `superset-ours`
  rows the gate would charge are re-measured in `min` mode) and `b64df6d29` (measurements in `port-gate.sh`, superset self-test wired,
  `attached_block` one-liner fix), both `port-slab-14-finalize-1`. The re-measure fired once in this finalize (§1).

## 3. Declared rows and their verdicts (rule 3)

* **Slab, declared rows naming `ours` constants** (5, all uncaptured, so the gate's `declared ours` is 0): all annotated.
  `ErrorLayerColimGeneric.errorLayerModuleIsoObjΦ_naturality` (`finiteGroupCohomologyIso`, `finiteContCochainComplexIso`,
  `homogInhomogCochainIso` → api-lemma), `InflationIntertwine.shiftUpFinite_δ_inflation_comm` and `RecColim.layerInfResShiftInfApp_comp_δ`
  (`groupCohomologyIsoOfCompatiblePair`, `cochainsIsoOfCompatiblePair` → restructured), `RecColimGeneric.errorLayerLeftEpiNatTransΦ_codomain_square`
  (`kerInflationRecShortComplexChange` → api-lemma): `construction`, verdicts present. **`RecColim.errorLayerLeftEpiNatTrans_codomain_square`**
  is annotated `upstream` (`groupCohomology.functor`, with the flag-off compile error quoted) while its prefix set (uncaptured,
  `DEFAULT-FAIL`) names `Foundations.kerInfShiftLeftEpi`/`kerInfShiftLeftEpiNatTrans` (no verdict files). The gate does not judge
  uncaptured rows for rule 3, so the finalize probed it: `PROBE_TAG=s15ecs BLOCK_UNITS=4000000 seam_blockours_probe.py
  CFT.ProfiniteCohomology.ContinuousInfResRecColim CFT.ProfiniteCohomology.errorLayerLeftEpiNatTrans_codomain_square` → **FAIL** (`ARG hnat`:
  the `have`'s type says `kerInfShiftLeftEpi`, its value goes through `(kerInfShiftLeftEpiNatTrans …).app`). Cause: `simp only
  [kerInfShiftLeftEpiNatTrans_app, Functor.comp_map] at hnat` with the rfl `_app` lemma (simp's dsimp step; TechDebt Part II §20 "Iterate
  fast"). **Fix:** `rw [kerInfShiftLeftEpiNatTrans_app, kerInfShiftLeftEpiNatTrans_app, Functor.comp_map] at hnat`, here and at the identical
  step of the generic twin `RecColimGeneric.errorLayerLeftEpiNatTransΦ_codomain_square`; same probe after the fix → **OK** (1710 s). Verdict
  `dashboard/definitions/CFT.Foundations.kerInfShiftLeftEpiNatTrans.json` (`api-lemma`), the annotation's note extended; the theorem stays
  declared for the Mathlib boundary its annotation names. The other 10 declared slab rows have Mathlib-only `needs`.
* **Extras, declared rows naming `ours` constants** (33): all annotated, verdicts present, except the uncaptured
  `CorestrictionResolution.standardNormCohomologyMap_comm_δ` (inherited text; `construction`, whose `reason` records that the row is a
  heartbeat-`DEFAULT-FAIL` superset and the flag only declares it): its set names `acyclicResolutionCohomologyIso`, `standardNormHomologyMap`,
  `standardAug` without verdict files — reviewer item 3.
* **Hidden `ours` rows.** Slab: 3, all uncaptured with ours-blocked `OK` (`TateLESBoundaryZeroSnake.unSnakeδLimit_comp_π`,
  `CompatDeltaBothPosDiscStage2.profiniteCup_delta_both_posDisc_neg_stage2`, `…Stage2NegOne.…_negOne`) — not seams. Extras: the
  `superset-ours` run lists 62 hidden rows with a non-empty `needs_ours`; the gate judges all of them inherited or cleared against both
  bases (one `min` re-measure, §1).

## 4. Uncaptured rows

**13 uncaptured rows in the slab, 110 in the extras.** The in-run ours-blocked check (1M units) cleared 3 + 55 and left 3 + 5 undecided.
Classified with `port_gate_check.inherited_theorem` against `392e92e5c`:

| module | row | inherited? | decision |
|---|---|---|---|
| `ClassFormations.TateLESBoundaryZeroSnake` | `unSnakeSourceTransition_comp_unSnakeQ` | yes (on `main` since slab 14, listed there as inherited) | not this PR's; listed |
| `ProfiniteCohomology.ContinuousInfResRecSES` (extra) | `layerKerInfLeftMap_refl` | yes | OK at 6M in slab 14 (report-14 §4) |
| `ProfiniteCohomology.ContinuousInfResUSideColimitConj` (extra) | `uSideLayerInvariantsToApex_mem_invariants` | yes | OK at 6M in slab 14 |
| `ProfiniteCohomology.ContinuousInfResUSideColimitConj` (extra) | `uSideLayerConjEndo_eq_id_of_mem` | yes | OK at 6M in slab 14 |
| `ProfiniteCohomology.CorLayerCoeffTransportDelta` (extra) | `transportTailPrefix_δ_naturality` | yes | OK at 6M in slab 14 |
| `ProfiniteCup.Basic` (extra) | `profiniteLayerCup_deflation_square_id` | yes | not this PR's; listed for the next debt pass on `Basic` |
| `ProfiniteCohomology.ContinuousInfResExact` (new) | `continuousInf_contShiftUp_δ_eq_deg` | no | **undecided** (> 56 min at 6M, stopped) |
| `ProfiniteCohomology.ContinuousInfResExact` (new) | `continuousInfResShiftStepLeftContDelta_eq` | no | **undecided** (> 56 min at 6M, stopped) |

The two rows that are this PR's were probed at 6M, one process each (`PROBE_TAG=s15<row> BLOCK_UNITS=6000000 setsid nohup python3
dashboard/tools/seam_blockours_probe.py CFT.ProfiniteCohomology.ContinuousInfResExact <row>`). Both ran > 56 min without a result and were stopped for the
rebuild; they go to the non-blocking **`port-slab-15-followup-1`** (precedent `port-slab-14-followup-1`). The gate's own verdict on both is
"listed, not judged".
The declared uncaptured RecColim row of §3 was probed too (4M; FAIL before, OK after the fix), and its twin in `RecColimGeneric`
(4M, after the fix): **OK** (3254 s) — its `construction` annotation (`kerInflationRecShortComplexChange`, api-lemma) now
overstates the row; it stays declared (port-source marker) and the gate is satisfied either way (reviewer item 2).

## 5. Per-module measurements

Slab (`.lake/slab-15-seams.json`, `--upstream min`, measured before the §3 fix). `where`: `new` = new in this PR, `mod` = on `main` and
edited since, `main` = unchanged on `main`. `erw` and `set_option … in` count occurrences outside comments.

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `ClassFormations.FlexibilityEpiFibreSystem` | main | 415 | 12 | 3 | 3 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.FlexibilityNormImage` | main | 338 | 6 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.FlexibilityProjectionNaturality` | main | 150 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.FlexibilityUNCarrierSection` | main | 476 | 8 | 2 | 2 | 0 | 0 | 0 | 2 | 0 | 0 |
| `ClassFormations.TateLES` | main | 77 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ClassFormations.TateLESBoundaryZeroSnake` | main | 2008 | 41 | 12 | 12 | 0 | 2 | 0 | 17 | 0 | 0 |
| `ClassFormations.UNFlexibilityIso` | main | 121 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCohomology.ContinuousInfResErrorLayerColimGeneric` | main | 812 | 21 | 11 | 10 | 1 | 1 | 0 | 11 | 0 | 1 |
| `ProfiniteCohomology.ContinuousInfResExact` | new | 2040 | 46 | 7 | 6 | 1 | 2 | 0 | 4 | 1 | 1 |
| `ProfiniteCohomology.ContinuousInfResInflationIntertwine` | main | 359 | 6 | 4 | 2 | 2 | 1 | 0 | 0 | 0 | 2 |
| `ProfiniteCohomology.ContinuousInfResRecColim` | new | 1334 | 22 | 7 | 3 | 4 | 4 | 0 | 4 | 0 | 4 |
| `ProfiniteCohomology.ContinuousInfResRecColimGeneric` | new | 486 | 8 | 4 | 2 | 2 | 1 | 0 | 3 | 0 | 3 |
| `ProfiniteCohomology.ContinuousInfResShiftLayerLeftComponent` | main | 603 | 8 | 1 | 1 | 0 | 0 | 0 | 3 | 0 | 0 |
| `ProfiniteCohomology.ContinuousInfResShiftLayerLeftMatch` | main | 461 | 6 | 2 | 2 | 0 | 0 | 0 | 3 | 0 | 0 |
| `ProfiniteCohomology.ContinuousInfResShiftLayerLeftMatchWholeU` | mod | 376 | 5 | 1 | 1 | 0 | 0 | 0 | 3 | 0 | 0 |
| `ProfiniteCup.CompatDeltaBothPosDiscSeamStage2aChain` | main | 199 | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `ProfiniteCup.CompatDeltaBothPosDiscSeamStage2aPass` | main | 403 | 9 | 6 | 4 | 2 | 0 | 0 | 1 | 0 | 2 |
| `ProfiniteCup.CompatDeltaBothPosDiscStage2` | main | 276 | 2 | 2 | 2 | 0 | 1 | 0 | 1 | 0 | 0 |
| `ProfiniteCup.CompatDeltaBothPosDiscStage2AhatConn` | main | 152 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `ProfiniteCup.CompatDeltaBothPosDiscStage2NegOne` | main | 288 | 3 | 3 | 3 | 0 | 1 | 0 | 1 | 0 | 0 |
| `ProfiniteCup.CompatDeltaBothPosDiscStage2PosConn` | main | 172 | 3 | 3 | 0 | 3 | 0 | 0 | 0 | 0 | 2 |
| `ProfiniteCup.CompatDeltaBothPosDiscStage2bFactor` | main | 112 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| **total** | | **11658** | **215** | **72** | **57** | **15** | **13** | **0** | **56** | **1** | **15** |

Seam totals (`seam_report.py`): 72 strict failures (33.5 % of 215), declared 15, hidden 57; buckets (hidden only): ours **0**, upstream 15,
convention 35, unknown 6; all failures: ours 0, upstream 18, convention 40, unknown 13; 1 `:= rfl` API lemma excluded. Top non-convention
upstream constants: `Rep.quotientToInvariantsFunctor` ×8, `QuotientGroup.quotientQuotientEquivQuotient` ×3.

PR-window extras (`.lake/pr-extra-seams.json`, `--upstream superset-ours`, aggregated by part):

| part | where | modules | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| ClassFormations | mod | 2 | 4829 | 156 | 36 | 36 | 0 | 2 | 0 | 41 | 1 | 1 |
| Cup | mod | 4 | 28586 | 532 | 295 | 286 | 9 | 66 | 0 | 15 | 1 | 32 |
| Foundations | mod | 9 | 6323 | 179 | 91 | 80 | 11 | 3 | 0 | 28 | 15 | 12 |
| ProfiniteCohomology | mod | 12 | 16439 | 400 | 194 | 158 | 36 | 15 | 0 | 83 | 9 | 47 |
| ProfiniteCup | mod | 3 | 9260 | 151 | 86 | 47 | 39 | 24 | 0 | 9 | 15 | 46 |
| **total** | | **30** | **65437** | **1418** | **702** | **607** | **95** | **110** | **0** | **176** | **41** | **138** |

The `superset-ours` rows are unminimised, so their buckets are not comparable with the slab's: 89 hidden rows carry a non-empty
`needs_ours` (55 uncaptured with ours-blocked OK or inherited, 34 captured superset rows in unchanged theorems of debt-touched modules —
`Deflation` ×19, `CorestrictionResolution` ×5, `Transfer` ×4, 6 more; the one in a changed theorem, `TateConnecting.tateProfiniteδNeg_comp_π`,
is the row the gate re-measured to `min` `[]`); the gate charges none of them against either base.

## 6. Long proofs

Each chunk answered the three questions in its notes. Declaration spans (statement + docstring + proof, `.lake/fin/spans.py`) over the 34
PR files: in the 3 new modules one span exceeds 100 lines — `RecColim.layerInfResShiftInf_colim_δ_source_core` (109; proof ≈ 85 lines with the
comment: three steps extracted, "no construction is wrong … not circular"). Over 200, all in debt-touched extras with the comment:
`Compat.profiniteCup_delta_both_pos_seam` (207) / `_seam_pos` (204), already reported in slab 14, and `DiagonalChain.diagonalφ_minusPlus_interior_faceSum` (206, inherited,
comment present). Three inherited `Deflation` proofs of 138–149 lines (`normToInvariants_layer_*`) carry no comment; the window only added
a lemma beside them (reviewer item 4).

## 7. For the PR reviewer

1. The 40 reshaped statements of §2 against `CONTCOHOM_TOPREP.md` §2, and the `+` declarations without a `port-source` counterpart
   (extractions, `…ColimIso` defs, two `_root_.CFT.Foundations.*_hom_toLinearMap` lemmas in a ProfiniteCohomology module).
2. The §3 fix: two one-tactic edits (`simp only` → `rw` of an rfl `_app` lemma) in `ContinuousInfResRecColim` and `-RecColimGeneric`,
   the verdict file and the extended annotation note; the probe before/after is the evidence.
3. Uncaptured declared rows are not judged for rule 3: `CorestrictionResolution.standardNormCohomologyMap_comm_δ` (inherited) still names
   three verdict-less definitions in its prefix set; its annotation's `reason` explains the superset. Nothing was charged.
4. Long inherited `Deflation` proofs without a three-questions comment (§6).
5. Harvest (TechDebt §P15): 30 tasks marked `harvested: port-slab-15-finalize`; `git diff --stat TechDebt.md` within the 120-line budget.

## 8. Commands

* `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 8 --timeout 3600 --hb-recheck-units 40000000
  --uncaptured-ours-check-units 1000000 --out .lake/slab-15-seams.json <the 22 present modules>` — 2026-10-05 21:44–22:28 CEST
  (`script_errors 0`, `timed_out 0`, `unmeasured_modules []`, `hb_timeout 0`; the tail was `ContinuousInfResExact`).
* `seamcheck.py … --jobs 16 --upstream superset-ours … --out .lake/pr-extra-seams.json <30 PR-window modules>` (in parallel, 21:45–22:23).
* `PORT_GATE_BASE={port/cft,392e92e5c} python3 scripts/port_gate_check.py seams <json> <files>` (sequentially: both bases' superset
  re-measures share the probe tag `gate-superset-probe`).
* `python3 dashboard/tools/seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=.lake/slab-15-seams.json --repo slab=.`
  (`dashboard/convention.json` is rejected as `--mathlib` input).
* `PORT_GATE_BASE=392e92e5c python3 scripts/port_gate_check.py sigdiff port-source <3 added>`; `… sigdiff 392e92e5c <31 modified>`.
* Probes: §3, §4. Classification: `port_gate_check.inherited_theorem` against `392e92e5c`.
* `lake build` → `.lake/worker-build.log`; `bash scripts/port-gate.sh` → `.lake/gate.log`, `.lake/gate2.log`, `.lake/gate3.log` (after the §3 fix; the second with `PORT_GATE_SEAM_CACHE=none`); tables
  `.lake/fin/analyse.py`, `.lake/fin/static.py`, spans `.lake/fin/spans.py`.
