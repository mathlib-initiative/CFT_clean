# Slab 20 report — 21 modules (levels 82–87)

Task `port-slab-20-finalize` (worktree_000722, base `8924ff53d`), 2026-10-09. Numbers come from the commands in §8; `.lake/` is
gitignored, so this report is the durable record. **No Lean change**: the slab-level check passes (§1, §3). The finalize files
one non-blocking follow-up, `port-slab-20-followup-1` (§3, §4). **Status: complete.**

All **21 listed modules are present**. **Windows.** `git merge-base main HEAD` is still `ea7e83f80` (PR #38, slab 18): slab 19's PR
had not merged into `main` when this ran, so a PR cut from `port/cft` → `main` now carries slabs 19 and 20 together. Slab 20's own
window is `5072405bb..HEAD` (`5072405bb` = the merge of `port-slab-19-finalize`): **14 slab modules are new in it** and **7 landed in
slab 19's window** (`port-duality-l82-1`'s six — `GeneralBijectivityOnePrimaryDeltaSquare`, `…PosBoundaryDeltaSquare`,
`…PosPrimaryDeltaSquare`, `…PosPrimaryRows`, `…PosReduction`, `OneFunctorialitySquares` — merged while the slab-19 finalize ran, and
`port-duality-l82-2`'s `SeamZeroPSylowComapRange`, measured as a slab-19 extra). The window also carries **15 extras**: 4 pre-existing
`GeneralBijectivity*` files that slab-20 chunks gave API lemmas/tags, and 11 files touched by §F40 debt batches 65–66 and
`port-slab-19-followup-1`. `git diff --stat 5072405bb HEAD -- CFT/`: 29 files, +4637/−181.

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` (`.lake/worker-build.log`) | `Build completed successfully (5252 jobs).`, 0 warnings |
| gate | `bash scripts/port-gate.sh` (`.lake/gate.log`) | `GATE PASS (no changed Lean files)`; `SORRY GATE PASS: 0 licensed sorries (baseline 0), 0 tracked proof: sorries, 0 bare, 0 axioms` |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rules 2–4, slab (min) | `PORT_GATE_BASE=<base> python3 scripts/port_gate_check.py seams .lake/slab-20-seams.json <21 files>` | bases `port/cft`, `ea7e83f80`, `5072405bb`: `108 theorems in 21 module(s); hidden ours 0; declared ours 8; mode attempt; uncaptured ours-blocked OK 5` → **rules 2-4 OK** |
| rules 2–4, slab (superset-ours) | same over `.lake/slab-20-so.json` | base `port/cft`: same counts → **rules 2-4 OK** (the `ea7e83f80` run re-measures superset rows and did not finish in 280 s; the min run already passes at that base) |
| rules 2–4, window extras | same over `.lake/pr-extra-seams.json` (15 files, superset-ours) | bases `port/cft`, `ea7e83f80`: `128 theorems in 15 module(s); hidden ours 0; declared ours 1; uncaptured ours-blocked OK 4` → **rules 2-4 OK** |
| rule 1 | `PORT_GATE_BASE=5072405bb python3 scripts/port_gate_check.py global-options <29 window files>` | `rule 1 OK: no file-level options added in 29 file(s) (1 inherited line(s) in pre-existing files)` |
| statements | `… sigdiff port-source <14 new>`; `… sigdiff 5072405bb <15 modified>`; `PORT_GATE_BASE=ea7e83f80 … sigdiff port-source <21 slab files>` | `rule 5 OK` in 14, 15 and 21 files; no reshaped statement printed |
| slab-level ledger check | every declared row naming an `ours` constant, and every `construction` annotation's `needs`, against `dashboard/definitions/` | **PASS**: the 8 captured declared `ours` rows name 6 definitions, all with complete verdicts; the 9 `construction` annotations' 10 distinct `needs` all have verdicts (§3) |

## 2. What is in the slab

* **21 modules**, 6.6 kloc, by 8 chunk tasks (`port-duality-l82-1`, `-l82-2`, `-l83-1`, `-l83-2`, `-l84-1`, `-l85-1`, `-l86-1`, `-l87-1`),
  no children. The `GeneralBijectivity*` family: the p-primary five-lemma rows, squares and assemblies for θᵢ in degrees ≤ 0, 1, 2
  and ≥ 3. Largest: `GeneralBijectivityNonposPrimaryRows` (665), `…OnePrimaryDeltaSquare` (632), `…OnePrimaryLowerExactRows` (599).
* **Reshaped statements: 0.** No slab module is in `reshaped_modules.json`; `git diff 5072405bb HEAD -- tasks/sources/retirement_map.json
  tasks/sources/reshaped_modules.json` is empty. **Retirement map: 0 rows.**
* **Ledger.** 29 verdict files name a slab-20 chunk: **12 `tagged`, 10 `api-lemma`, 7 `restructured`, 0 `difficult`**. In the
  window `5072405bb..HEAD`: 23 new verdict files (the slab-20 chunks after l82 plus 4 `tagged` by
  `port-debt-foundations-corestrictionresolutionmap-1`) and 2 modified (`finiteHeartADeflation`, `reverseCoeff`: `difficult` →
  `api-lemma` by `port-slab-19-followup-1`). Ledger-wide: 2624 verdicts (1959 tagged, 594 api-lemma, 46 restructured, 25 difficult,
  0 deferred).
* **Static counts** (comments stripped, `.lake/fin/static.py`): in the slab `set_option … in` 11 (port-source 9), `erw` 0 (port-source
  1), `implicit_reducible` 3. In the 15 extras against `5072405bb`: `set_option … in` 21 → 8, `erw` 2 → 0, `implicit_reducible` 9 → 18.
* **Gate/tool commits in the window** (`git log 5072405bb..HEAD -- scripts/ dashboard/tools/ PORT_STANDARD.md`): none.

## 3. Declared rows and their verdicts (rule 3)

19 annotations on slab modules: 9 `construction` (all on `respectTransparency` markers), 10 `upstream` (2 on `.types` markers in
`…OnePrimaryLowerExactRows`, 8 top-level `::upstream::` keys for flag-free Mathlib-only rows). seamcheck declares 11 rows; **8 name
`ours` constants**, all captured:

| row | definitions (verdict, task) |
|---|---|
| `GeneralBijectivityNonposPrimaryRows.exactU₂NonposPrimary`, `.exactU₃NonposPrimary` | `ladderMapF2` (api-lemma, `port-duality-l75-1`) |
| `GeneralBijectivityNonposPrimaryRows.exactL₂NonposPrimary` | `ladderMapGrhoNonposPrimary` (api-lemma, `-l77-1`) |
| `GeneralBijectivityNonposPrimaryRows.exact_sylowComapUpperRestrict` | `sylowComapUpperRestrict` (api-lemma, `-l77-1`) |
| `GeneralBijectivityPosBoundaryRows.exact_seamZeroPSylowComapCtsMap_at_A` | `seamZeroPSylowComapCtsMap` (api-lemma, `-l81-2`) |
| `GeneralBijectivityPosBoundaryRows.mem_range_seamZeroPSylowComapCtsMap_at_A` | the same + `tateProfiniteδSeam` (api-lemma, `port-profinitecup-l46-1`) |
| `GeneralBijectivityPosPrimaryDeltaSquare.dualRaisedHom_apply`, `.ladderMapGrhoRaised_dualRaisedHom` | `eTgtRaised` (restructured, `-l80-1`) |

The two `upstream` marker rows of `…OnePrimaryLowerExactRows` have `needs_ours []`. The one **uncaptured declared** row,
`GeneralBijectivityOneReduction.thetaOneCts_qStar_compat` (construction; needs `qStar`, `precompHomRep`, `tateProfiniteMap`,
`tateProfinite`), has a superset that also names verdict-less `invG`. The gate never ours-checks marker-declared rows, so the finalize
probed it (`.lake/fin/blockours_assume.py`, `seam_blockours_probe.py` with an `--assume` list, 4M units): every `ours` def blocked →
`FAIL: ARG precompHomRep_eq_pre (quotientMap p hp A) C : … ≠ qStar p hp A C = …` (the seam is real); assuming the annotation's four
needs → **OK**; assuming `qStar` alone → **OK** (15 s). So only `qStar` is load-bearing and `invG` is not; the annotation is
complete. **Finding.** `qStar`'s verdict (`restructured`, `port-duality-l81-1`) records the consumer fix that removed this exact
failure in the sibling `thetaGeTwoCts_qStar_compat`: `rw [qStar, precompHomRep_eq_pre]` in place of `qStar` inside `simp only`. This
proof still has `simp only [TateDisc.equiv_apply, ModuleCat.comp_apply, qStar, precompHomRep_eq_pre]`; l83-1 kept the marker and,
following the "cite and move on" rule, did not apply the cited fix. The slab check passes (the verdict is complete), so no Lean
change here; `port-slab-20-followup-1` item 1 applies it.

**The window's `difficult` verdicts:** none new. `port-slab-19-followup-1` turned both slab-19 `difficult` records
(`finiteHeartADeflation`, `reverseCoeff`) into `api-lemma` by removing their seams, and its 20M ours-blocked probes decided
report-19 §4's two undecided rows (`finiteLayerDualityPairing₂_eq_cofinalHomSidePos`, `cofinalNonposRelativeNTFactor_naturality`)
**OK** (2917 s / 3928 s).

## 4. Hidden and uncaptured rows

* Slab: **hidden ours 0** at all three bases. 6 uncaptured rows: the declared one (§3) and 5 hidden ones, all naming `ours`
  constants, which the in-run ours-blocked check (1M) decided **OK**: `GeneralBijectivityOnePrimaryDeltaSquare.tateδUnbounded_zero_eq_tateProfiniteδ`,
  `ladderThetaOne_ladderMapF2One_apply(_lc)` (all three `DEFAULT-FAIL` — the `.default` re-check times out at 400k — but the
  ours-blocked check ran and passed, unlike §F41's skipped case), `OneFunctorialitySquares.thetaOneFunctorialitySquare_j`, `_iota`.
  No `hb-timeout` rows.
* `seam_report.py` (slab): 75 strict failures of 108 (69.4 %), declared 11, hidden 64; buckets (all) ours 8, upstream 25,
  convention 36, unknown 6; hidden only: ours **0**, upstream 23, convention 36, unknown 5. Top non-convention upstream constants:
  `ProfiniteGrp.ofFiniteGrp` ×17, `ContinuousAddMonoidHom.compLeft` ×6, `Rep.quotientToInvariantsFunctor` ×4, `AddEquiv.ofBijective` ×3.
* Extras: `hidden ours 0; declared ours 1` (`CofinalLayerHomTNPosResidualASideMatch.cofinalHomSidePosLayerResidualASidePrimalMatchPRE`,
  `layerQuotientInvariants*`/`residualCoeffRecon*`, all api-lemma); 7 uncaptured rows: 4 hidden, all ours-blocked **OK**
  (`cofinalNonposASideTransportRecon`, `thetaGeTwoCts_functoriality`, `crossConnectSeam`,
  `tateZeroNormIso_cofinalF2DomainCoeffBridge_reductionFactor_eq_cofinalDomainBridge`), and 3 declared: the two
  `CofinalLayerHomTNPosResidualASideMatch` `construction` rows (`…PrimalMatch`, `…PrimalMatchPOST`; their annotations' `needs` —
  `kerQuotEquiv`, `layerCompatIsoOfTrivial`, `layerQuotientInvariants*`, `residualCoeffRecon*`, `resFixedTrivIso` — all have
  api-lemma verdicts) and `CorestrictionBar.barResolution_π_f_zero_single` (`upstream`, `needs_ours []`).
* **Inherited hidden `ours` rows in two touched Foundations modules (non-blocking).** `.lake/pr-extra-seams.json` has 6 hidden
  *captured* rows naming `ours` constants; the gate passes them as inherited (2 are in `seam-baseline.json`, 4 are text-unchanged
  since the merge base and so `inherited`): `CorestrictionTransfer.corHomNorm_section_indep`, `.corHomNorm_precomp` (`corHomNorm`,
  `corHomNormLin`), `.corTransversalSectionLin_single` (`corTransversalSectionLin`), and
  `CorestrictionResolutionMap.groupCohomologyIso_hom_eq_corBarTauPrecomp` (`corBarComponent`, `linYonedaPrecomp`). The debt task that
  touched both files (`…-corestrictionresolutionmap-1`) worked on its flagged rows only. Four of these definitions have no verdict.
  `port-slab-20-followup-1` item 2 takes them (§F43's pattern: a touched module's inherited hidden `ours` seams).

## 5. Per-module measurements

Slab (`.lake/slab-20-seams.json`, `--upstream min`). `where`: `new` = new in slab 20's window, `early` = landed in slab 19's window.
`erw` and `set_option … in` count occurrences outside comments.

| module | where | lines | thms | fail | hidden | declared | uncaptured | hb-timeout | `implicit_reducible` | `erw` | `set_option … in` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Duality.GeneralBijectivityNonposPrimaryAssembly` | new | 355 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityNonposPrimaryRows` | new | 665 | 18 | 11 | 7 | 4 | 0 | 0 | 0 | 0 | 4 |
| `Duality.GeneralBijectivityOnePrimaryAssembly` | new | 370 | 5 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityOnePrimaryDeltaSquare` | early | 632 | 10 | 8 | 8 | 0 | 3 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityOnePrimaryDeltaSquareLCInstantiable` | new | 124 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityOnePrimaryExactRows` | new | 175 | 4 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityOnePrimaryLowerDiscExactRows` | new | 202 | 4 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityOnePrimaryLowerExactRows` | new | 599 | 9 | 8 | 6 | 2 | 0 | 0 | 0 | 0 | 2 |
| `Duality.GeneralBijectivityOnePrimarySquares` | new | 276 | 6 | 3 | 3 | 0 | 0 | 0 | 1 | 0 | 0 |
| `Duality.GeneralBijectivityOneReduction` | new | 253 | 5 | 2 | 1 | 1 | 1 | 0 | 0 | 0 | 1 |
| `Duality.GeneralBijectivityPos` | new | 330 | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityPosBoundaryAssembly` | new | 249 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityPosBoundaryDeltaSquare` | early | 181 | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityPosBoundaryRows` | new | 563 | 6 | 4 | 2 | 2 | 0 | 0 | 0 | 0 | 2 |
| `Duality.GeneralBijectivityPosBoundarySquares` | new | 147 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityPosPrimaryDeltaSquare` | early | 340 | 6 | 4 | 2 | 2 | 0 | 0 | 2 | 0 | 2 |
| `Duality.GeneralBijectivityPosPrimaryRaisedTransport` | new | 66 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityPosPrimaryRows` | early | 331 | 12 | 9 | 9 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.GeneralBijectivityPosReduction` | early | 274 | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Duality.OneFunctorialitySquares` | early | 256 | 3 | 3 | 3 | 0 | 2 | 0 | 0 | 0 | 0 |
| `Duality.SeamZeroPSylowComapRange` | early | 233 | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| **total** | | **6621** | **108** | **75** | **64** | **11** | **6** | **0** | **3** | **0** | **11** |

Window extras (`.lake/pr-extra-seams.json`, `--upstream superset-ours`; all `mod`):

| module | lines | thms | fail | hidden | declared | uncaptured | change in window |
|---|---:|---:|---:|---:|---:|---:|---|
| `ClassFormations.CofinalLayerHomTNNonposASideTransportRecon` | 305 | 1 | 1 | 1 | 0 | 1 | both perf flags removed (§F40 debt) |
| `ClassFormations.CofinalLayerHomTNNonposStepBDomain` | 212 | 3 | 1 | 1 | 0 | 1 | `reverseCoeff` leg lemmas (followup-1) |
| `ClassFormations.CofinalLayerHomTNPosResidualASideMatch` | 1008 | 17 | 8 | 5 | 3 | 2 | `finiteHeartADeflation`/`reverseCoeff` seams removed (followup-1) |
| `ClassFormations.GeneralDegreeInclusionSquare` | 205 | 2 | 0 | 0 | 0 | 0 | both flags removed (debt) |
| `Duality.GeneralBijectivityNonposPrimary` | 751 | 26 | 5 | 5 | 0 | 0 | API lemmas (l84-1) |
| `Duality.GeneralBijectivityOnePrimary` | 306 | 20 | 0 | 0 | 0 | 0 | API lemma (l83-1) |
| `Duality.GeneralBijectivityOnePrimaryRows` | 260 | 3 | 0 | 0 | 0 | 0 | API lemmas (l83-1) |
| `Duality.GeneralBijectivityPosBoundary` | 248 | 2 | 1 | 1 | 0 | 0 | tag (l83-1) |
| `Duality.PosFunctorialitySquares` | 355 | 5 | 4 | 4 | 0 | 1 | both `erw` removed (debt) |
| `Duality.SeamRangePrimary` | 406 | 9 | 9 | 9 | 0 | 0 | both flags removed, rows relocated `::upstream::` (debt) |
| `Foundations.CompleteStandardHomCrossConnectData` | 255 | 5 | 4 | 4 | 0 | 1 | both flags removed, relocated (debt) |
| `Foundations.CorestrictionBar` | 296 | 7 | 2 | 0 | 2 | 1 | tag `corBarTau` (debt) |
| `Foundations.CorestrictionResolutionMap` | 339 | 6 | 5 | 3 | 2 | 0 | tags, `upstream` annotations (debt) |
| `Foundations.CorestrictionTransfer` | 435 | 15 | 8 | 8 | 0 | 0 | tag `corHomNormComplex` (debt) |
| `Foundations.DualStandardComplexGroupIso` | 203 | 7 | 0 | 0 | 0 | 0 | flags and `change`s removed (debt) |
| **total** | **5584** | **128** | **48** | **41** | **7** | **7** | |

## 6. Long proofs

Each chunk answered the three questions in its notes. Declarations in the 21 slab modules whose proof body exceeds 40 lines
(`.lake/fin/spans.py`: from the statement's `:=` to the next declaration): **13**; over 100: **3**, each with a length comment
(checked by hand); **none over 200**. `GeneralBijectivityNonposPrimaryAssembly.thetaLeZeroPrimaryMap_bijective` (167 incl. comments;
"Necessary: this is the five-lemma assembly", comment inside the proof), `GeneralBijectivityOnePrimaryAssembly.thetaOnePrimaryMap_bijective_of_resolution`
(142) and `GeneralBijectivityPos.thetaGeTwoPrimaryMap_bijective_geThree_of_resolution` (102): both extracted by their chunks from the
parent `_bijective` (the `_of_resolution` split, also `…PosBoundaryAssembly`'s 99-line twin); one `FiveLemmaLadder` literal with
fifteen named fields; splitting further would only move the shared locals into every piece. Only the non-pos assembly kept the
inline presentation; the reviewer may want it split the same way.

## 7. For the PR reviewer

1. **Two slabs in one PR?** `main` does not have slab 19 yet (`merge-base main HEAD` = `ea7e83f80`). If the slab-19 PR is still
   open, cutting this one from `port/cft` carries both windows; the numbers here are for slab 20's window (`5072405bb..`).
2. `thetaOneCts_qStar_compat` (§3): a declared seam whose cited verdict already names the fix; the probe shows `qStar` alone is
   load-bearing. Follow-up item 1.
3. Four inherited hidden `ours` rows in `CorestrictionTransfer`/`CorestrictionResolutionMap` (§4) with verdict-less definitions;
   follow-up item 2. Not charged to this PR.
4. Harvest (TechDebt §P20; Part I §3 rule 10; Part II §8, §13, §15, §20 sharpened): 22 tasks marked
   `harvested: port-slab-20-finalize`; `git diff --stat TechDebt.md` in §P20.

## 8. Commands

* `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 16 --timeout 3600 --hb-recheck-units 40000000
  --uncaptured-ours-check-units 1000000 --out .lake/slab-20-seams.json <the 21 modules>`: 2026-10-09 09:05–09:15 CEST
  (`script_errors 0`, `timed_out 0`, default `--upstream min`).
* `seamcheck.py … --jobs 12 --upstream superset-ours … --out .lake/pr-extra-seams.json <15 window extras>` (09:05–09:21) and the
  same over the 21 slab modules → `.lake/slab-20-so.json` (09:16–09:21).
* `PORT_GATE_BASE={port/cft,ea7e83f80,5072405bb} python3 scripts/port_gate_check.py seams <json> <files>`; `… global-options`, `… sigdiff`.
* `python3 dashboard/tools/seam_report.py --mathlib .lake/fin/conv_shim.json --tree slab=.lake/slab-20-seams.json --repo slab=.`
  (`conv_shim.json` wraps `dashboard/convention.json`'s `constants` list into the `summary`/`modules` shape, as in report-19).
* Probe: `PROBE_ASSUME='<raw Name literals>' PROBE_TAG=<t> BLOCK_UNITS=4000000 python3 .lake/fin/blockours_assume.py
  CFT.Duality.GeneralBijectivityOneReduction CFT.Duality.thetaOneCts_qStar_compat` (a copy of `seam_blockours_probe.py` with
  `render_template(mod, os.environ['PROBE_ASSUME'], …)`); 5–15 s per run.
* `lake build` → `.lake/worker-build.log`; `bash scripts/port-gate.sh` → `.lake/gate.log`; `.lake/fin/static.py`, `.lake/fin/spans.py`.
