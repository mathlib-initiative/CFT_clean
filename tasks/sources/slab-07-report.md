# Slab 7 report — 59 modules (levels 12–13), PR `port/slab-07`

Task `port-slab-07-finalize`, session 1 (worktree_000220, base `689c2cadc`), 2026-10-01. Numbers below come from the
commands in §10; `.lake/` is gitignored, so this report is the durable record. **No Lean file changed.**

## 1. Verdict

| check | command | result |
|---|---|---|
| full build | `lake build` | `Build completed successfully (4483 jobs)` |
| gate (no changed Lean files) | `bash scripts/port-gate.sh` | `GATE PASS`; tasks OK (505 files); sorry census: 0 licensed (baseline 2), 0 tracked `proof:`, 0 bare, 0 axioms |
| tracked sorries | `python3 scripts/sorry_check.py --tracked-json` | `[]` |
| rule 1 (file-level options), PR view | `PORT_GATE_BASE=a42a65732 port_gate_check.py global-options <120 PR files>` | OK — none added (2 inherited lines in pre-existing files) |
| rule 5 (warnings), PR view | the 120 files' lake `.trace` logs (`log` entries of level `warning`/`error`) | **0** (120 traces read, none missing) |
| rule 5 (statements), PR view | `sigdiff port-source <88 new>` + `sigdiff a42a65732 <32 pre-existing>` | OK — preserved; **1 reshaped** module prints 8 statements (§7 item 1); 1 private helper excused (moved public, §7 item 6) |
| rules 2–4, worker view | `PORT_GATE_BASE=port/cft port_gate_check.py seams .lake/slab-07-seams.json <59 files>` | `513 theorems in 59 module(s); hidden ours 0; declared ours 0; mode attempt` → OK |
| rules 2–4, PR view | `PORT_GATE_BASE=a42a65732 port_gate_check.py seams …` | same → OK |
| slab-level ledger check | every `ours` row, captured or not, and every core `set_option … in` line of the 59 files | OK (§4); no fix task |

Seam data: `python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 8 --timeout 5400 --out
.lake/slab-07-seams.json <the 59 modules>` — one run, 2026-10-01 20:03–20:12 UTC (**9 min**), `script_errors 0`,
`timed_out 0`, `hb_timeout 0`. `seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=… --repo slab=.`
(`dashboard/convention.json` is rejected as `--mathlib`: no `summary` key): all failures **ours 0**, upstream 46, convention
132, unknown 6 (+2 `:= rfl` API lemmas); hidden only: ours 0, upstream 37, convention 122, unknown 4.

## 2. What is in the slab, and what is not

* **All 59 listed modules landed** (13 chunks `port-{classformations,cup,profinitecohomology}-l12-*`/`-l13-*`, child
  `port-classformations-l13-2-1`). 21.2 kloc. `modules_measured` = 59.
* **39 of the 59 were already on `main`** before this PR, unmeasured at slab level (4 in PR #25 or earlier, 35 in PR
  #26); 8 of those were edited again in this window: `TateLESBoundaryZeroSnakeMixed` (`-l13-3` tags),
  `DegreeZeroFlexibilityLimit` (a `mem_` lemma), `NegOneFlexibilityLimit` (`-l14-1` tags), `NormImageHomologyCompact`
  (`-l15-2`, `-l13-2-1`), `WholeLayerCompact` (`-l13-2-1`, `-l17-2-1`), `UNFlexibleFamily`, `UNRelFibreSystem`,
  `UNSurjectivityColumnBoundaryFlex` (`-l14-4` tags, `-l16-3`).
  This check is their first slab-level measurement. 20 slab modules are new in the PR.
* **The PR diff (`git diff a42a65732 HEAD -- CFT`) is 120 Lean files** (+33.6k/−1.2k lines): 20 new slab-7 modules,
  **68 new modules of later slabs** that landed early (ClassFormations levels 14–17: `UN*`, `Deflation*`, `NormImage*`,
  `Transport*`, `TateLES*` …; `Cup.{Functorial, TateGroupIso}`; `ProfiniteCup.LayerDualColumnDeltaNaturality`;
  `TateNakayama.{ClassModule, Duality, SplittingModule}`; `ForMathlib/…/TateCohomology/Topology`), and 32 edited
  pre-existing files. All pass rule 1 / rule 5 above; the later-slab modules' seams belong to their own finalizes.
* Open tasks in the slab's tree: none (all 14 chunk/child tasks `complete`). No `sorry` of any kind.
* **Retirement map: 1 row added** (§8). **Reshaped modules: 1 entry added** (§7 item 1).
* **Ledger.** 98 verdict files name a slab-7 task: **68 `tagged`, 29 `api-lemma`, 1 `restructured`**, no `difficult`, no
  `deferred`. Ledger-wide: 1333 verdicts (1089 tagged, 222 api-lemma, 13 restructured, 9 difficult), **0 `deferred`**. Every
  `tagged` slab-7 definition carries the tag in the tree (`getReducibilityStatus` over the 97 public names =
  `implicitReducible`; the private `unSnakeAugKer` by text).

## 3. Slab totals (seams), `.lake/slab-07-seams.json`

* 59 modules, 21 180 lines, theorems checked **513**, strict-check failures **186** (36.3 %): declared 21, hidden 165;
  weak-only 35; `DEFAULT-FAIL` 5; `captured: false` **6**.
* `ours` rows: captured hidden **0**, captured declared **0**; **2 uncaptured declared rows with `ours` constants in the raw
  trace**, both annotated `construction` with complete verdicts (§4.1).
* `checked = 0` in one module, theorem-free (grepped): `ClassFormations.UNSurjectivityColumnBoundaryFlex` (defs only).
* 67 `implicit_reducible` occurrences in the 59 files. Of the 68 `tagged` verdicts, 18 are for definitions in 12
  non-slab landed modules and 4 in three slab modules already on `main` (§7 item 5).
* 7 `erw` in 3 modules (§7 item 4); 127 `omit … in` lines; 44 `set_option … in` lines (19 `.types`, 6
  `respectTransparency`, 4 `maxHeartbeats`, 1 `allowUnsafeReducibility`, 5 `linter.unusedDecidableInType`, 3
  `linter.unusedVariables`, 3 `linter.unusedSectionVars`, 3 `linter.defProp`).

## 4. The slab-level ledger check (rule 3)

### 4.0 Declared rows (21)

All 21 carry an annotation. 18 are captured with Mathlib-only `needs` and annotated `upstream` by their chunks
(`GeneralDegreeInclusionSquare` 2, `IhomDimShiftDeflationDelta` 1, `LayerTateCompact` 1, `DeflationTermCompact` 2,
`TateLESBoundaryZeroSnakeMixedHom` 3, `TateSnakeRepr` 1, `CorLayerCoeffTransportRep` 2,
`HomologyMackeyCoinvariantsBaseChar` 2, `HomologyRestrictionShapiroCoeffAlignmentDegOne` 4), one is a `perf` heartbeat
bound (`…NaturalityPushMid.indIso_hom_eq_midMap_outerMap_carrier`, `maxHeartbeats 800000`, `L` = `Rep.barResolution`,
`Representation.trivial`). The other two are the uncaptured `construction` rows of §4.1.

### 4.1 Uncaptured rows (6)

Probe (Part II §20; §F34's rule): a scratch copy with `set_option allowUnsafeReducibility true` after the imports and
`attribute [local irreducible] <D…>` (module-wide, or directly above the theorem's docstring for module-local
definitions), `lake env lean -DmaxSynthPendingDepth=3 .lake/scratch/irr7/<X>.lean`, 10–25 s per module; the attribute was
confirmed to bite with a `getReducibilityStatus` print (`irreducible`).

| module | row | `ours` in raw trace (verdict) | probe | resolution |
|---|---|---|---|---|
| `ProfiniteCohomology.CorLayerCoeffTransportRep` | `transportTailCoeffR_hom_mk`, declared, `DEFAULT-FAIL` (heartbeats), annotated `construction` | `quotientToCoinvariantsIndCorLayerIso`, `quotientToCoinvariantsIndIso`, `Rep.indComp`, `Rep.indFunctorCompIso` (all `api-lemma`, `port-profinitecohomology-l08-2`) | **clean** (16 s) | none of the four is load-bearing; annotation over-states the cause (§7 item 3) |
| `ProfiniteCohomology.HomologyMackeyCoinvariantsBaseChar` | `restrictNormCoeffComposite_apply`, declared, `DEFAULT-FAIL` (recursion depth), annotated `construction` | the same four (`api-lemma`) | **fails** at the `erw [hom_toModuleCatHom_apply, …]` step (line 351): factor 2 is "not type-correct under the implicit transparency level" once the isos are irreducible | load-bearing at elaboration, as the annotation says; declared + annotated + verdicts → compliant |
| `ClassFormations.RestrictedNormSnakeDeflation` | `restrictedNormSnakeKerLeg_subrepU`, `…CokerLeg_subrepU`, hidden, `DEFAULT-FAIL`, raw trace (47/58 constants, a prefix) Mathlib-only | — (the proof terms use 3 semireducible `ours` defs each: `restrictedNorm{Ker,Coker}Bridge_a`, `restrictedNorm{Ker,Coker}LegTransport`, `restrictedShortExactQ`; the rest are `reducible`/`implicitReducible`/instances) | **clean** (25 s, all three irreducible above each theorem) | no `ours` seam |
| `ProfiniteCohomology.HomologyMackeyCoinvariantsBaseChar` | `coinvTensorTrivialIso_hom_coinvariantsTensorMk`, hidden, default-ok | — (full trace, 63 Mathlib constants) | not needed | no `ours` seam |
| `ProfiniteCohomology.IndIsoBaseDegreeCyclesReadoff` | `indStepComparison`, hidden, default-ok | — (full trace, 72 Mathlib constants) | not needed | no `ours` seam |

### 4.2 Markers without an annotation

`dashboard/generate.py`'s `scan_files` + `occurrence_key` over the 59 files: 44 option lines, 18 without an annotation key.
14 are linter options (5 `unusedDecidableInType`, 3 `unusedVariables`, 3 `unusedSectionVars`, 3 `defProp`; §7 item 7) —
not seam markers. The 4 core ones:

| marker | row | removal test | disposition |
|---|---|---|---|
| `RestrictedNormSnakeDeflation::maxHeartbeats=600000::restrictedNormSnakeδ_naturality_QLegTransport` | OK at `.implicit` | load-bearing (`isDefEq` timeout at 200000) | resource bound, measured by `hygiene-heartbeats-27-1`: no annotation (hygiene policy) |
| `RestrictedNormSnakeDeflation::respectTransparency=false::restrictedNormSnakeδ_naturality_QLegTransport` | OK at `.implicit` | **dead** (module compiles without it, 25 s) | listed (§7 item 8); not deleted here |
| `TateLESBoundaryZeroSnakeMixedHom::maxHeartbeats=400000::unResidualNorm_descZero` | declared (its `.types` marker annotated `upstream`) | not re-tested | resource bound: no annotation |
| `CorLayerCoeffTransportRep::allowUnsafeReducibility=true::transportTailCoeffL_hom_mk` | declared (`.types` marker annotated `upstream`) | — | enables `attribute [local reducible] Rep.quotientToCoinvariantsFunctor in` (a Mathlib def), not a seam marker |

## 5. `difficult` definitions

None from slab 7, and no slab-7 declared row cites one. Two new `difficult` verdicts entered the ledger in this PR window
from the later-slab chunk `port-cup-l22-1` (still `open`): `CFT.Foundations.corNorm` and `CFT.Foundations.resInv` (one
shared reason: the consumer `corNorm_cup00`'s port-source statement applies `corNorm (A ⊗ B)` to an element of
`(res A ⊗ res B)ᴴ`, so it must cross Mathlib's `Rep.res`/tensor seam). Their finalize judges them.

## 6. Per-module measurements

`decl`/`hidden` count failing rows; `uncaptured` rows are in §4.1. `in main` = already on `main` before this PR (§2;
`edited` = changed again in this window). `tags` = `implicit_reducible` occurrences in the file; `erw` outside comments.

| module | in `main` | lines | thms | fail | hidden | declared | uncaptured | uncapt. w/ `ours` | tags | `erw` |
|---|:-:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CFT.ClassFormations.AugLimitJFibreSystem` |  | 446 | 11 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.DeflationTermCompact` |  | 1153 | 36 | 12 | 10 | 2 | 0 | 0 | 2 | 0 |
| `CFT.ClassFormations.DegreeZeroFlexibilityCompareAlg` |  | 311 | 7 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.DegreeZeroFlexibilityFibreSystem` |  | 272 | 9 | 2 | 2 | 0 | 0 | 0 | 3 | 0 |
| `CFT.ClassFormations.DegreeZeroFlexibilityLimit` | edited | 204 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.DegreeZeroFlexibilityResidualCompact` | yes | 271 | 9 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.FlexibilityAugSurj` | yes | 142 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.GeneralDegreeInclusionSquare` | yes | 222 | 2 | 2 | 0 | 2 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.GeneralDegreeNormImageFactor` | yes | 329 | 4 | 3 | 3 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ClassFormations.GeneralDegreeNormKernelThread` |  | 126 | 2 | 1 | 1 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ClassFormations.HomologyFibreSet` |  | 179 | 5 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.IhomDimShiftDeflationDelta` | yes | 273 | 9 | 2 | 1 | 1 | 0 | 0 | 2 | 0 |
| `CFT.ClassFormations.LayerNormTransitionHomologyFunctoriality` | yes | 169 | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.LayerTateCompact` | yes | 218 | 5 | 3 | 2 | 1 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.LayerUniversalNormsIntermediateSurj` | yes | 337 | 11 | 3 | 3 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ClassFormations.LevelCompactMap` | yes | 222 | 7 | 3 | 3 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.NegOneFibreSystem` | yes | 351 | 11 | 3 | 3 | 0 | 0 | 0 | 3 | 0 |
| `CFT.ClassFormations.NegOneFlexibilityLimit` | edited | 341 | 9 | 1 | 1 | 0 | 0 | 0 | 4 | 0 |
| `CFT.ClassFormations.NegOneNormPreimageASubDescentSeam` | yes | 163 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.NegOneQuotResidualCompact` | yes | 251 | 6 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.NegOneSurjective` | yes | 135 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.NormImageHomologyCompact` | edited | 700 | 30 | 8 | 8 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RelBaseVCloser` | yes | 88 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RelBaseVUSlice` |  | 93 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RelBaseVWholeGroup` | yes | 104 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.RestrictedDeflationZero` | yes | 507 | 11 | 3 | 3 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.RestrictedDeflationZeroIdentity` |  | 226 | 5 | 1 | 1 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.RestrictedNormSnakeDeflation` |  | 2621 | 42 | 12 | 12 | 0 | 2 | 0 | 9 | 0 |
| `CFT.ClassFormations.TateLESBoundaryZeroSnakeDescent` |  | 328 | 10 | 5 | 5 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.TateLESBoundaryZeroSnakeMixed` | edited | 401 | 12 | 7 | 7 | 0 | 0 | 0 | 4 | 0 |
| `CFT.ClassFormations.TateLESBoundaryZeroSnakeMixedHom` |  | 471 | 7 | 4 | 1 | 3 | 0 | 0 | 2 | 0 |
| `CFT.ClassFormations.TateLESBoundaryZeroSnakePresentation` | yes | 289 | 7 | 3 | 3 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.TateLESBoundaryZeroSnakePresentationMiddle` | yes | 183 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateLESLimitExactNormSideSurjFibre` |  | 293 | 9 | 4 | 4 | 0 | 0 | 0 | 4 | 0 |
| `CFT.ClassFormations.TateProfiniteZeroLayerProjection` | yes | 137 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateSfTermPullbackContinuity` | yes | 122 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateSgTermSectionContinuity` | yes | 139 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.TateSnakeRepr` | yes | 185 | 1 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNDescentPinnedFibre` | yes | 336 | 9 | 2 | 2 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ClassFormations.UNFlexibleFamily` | edited | 339 | 14 | 0 | 0 | 0 | 0 | 0 | 6 | 0 |
| `CFT.ClassFormations.UNRelFibreSystem` | edited | 272 | 7 | 2 | 2 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ClassFormations.UNRelNegOneFibreSystem` | yes | 321 | 8 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNSurjective` | yes | 119 | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.UNSurjectivityColumnBoundaryFlex` | edited | 92 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.UNSurjectivityColumnLayerIso` | yes | 304 | 7 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.WeakImageDatum` | yes | 111 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.WholeLayerCompact` | edited | 973 | 35 | 14 | 14 | 0 | 0 | 0 | 2 | 0 |
| `CFT.Cup.TateCupGeneralRepr` | yes | 118 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Cup.TateUniqueness` | yes | 885 | 22 | 6 | 6 | 0 | 0 | 0 | 2 | 0 |
| `CFT.Cup.TateUnitor` | yes | 282 | 4 | 2 | 2 | 0 | 0 | 0 | 1 | 0 |
| `CFT.Cup.TransportApi` | yes | 526 | 21 | 2 | 2 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.ContCochainLayerColim` |  | 194 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInfResContShiftMidColim` |  | 197 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.CorLayerCoeffTransportRep` |  | 472 | 5 | 4 | 1 | 3 | 1 | 1 | 4 | 0 |
| `CFT.ProfiniteCohomology.HomologyMackeyCoinvariantsBaseChar` |  | 433 | 10 | 9 | 6 | 3 | 2 | 1 | 2 | 3 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroCoeffAlignmentDegOne` |  | 700 | 17 | 11 | 7 | 4 | 0 | 0 | 0 | 2 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroCoeffAlignmentDegOneNaturalityPushMid` |  | 242 | 4 | 2 | 1 | 1 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.IndIsoBaseDegreeCyclesReadoff` |  | 564 | 18 | 15 | 15 | 0 | 1 | 0 | 1 | 1 |
| `CFT.ProfiniteCohomology.LayerTransportColimHomology` |  | 639 | 16 | 10 | 10 | 0 | 0 | 0 | 0 | 0 |

## 7. What the PR reviewer should look at

1. **Reshaped statements (Edison's TopRep ruling, option b).** Over the PR diff `sigdiff` prints **8 statements for 1
   reshaped module**, slab 7: `ProfiniteCohomology.ContinuousInfResContShiftMidColim` (`contShiftUp{FiniteShift,MidDegree}MidColim{Iso,
   _isZero_iff,_isZero,_isZero_symm}`). The entry was *added* to `tasks/sources/reshaped_modules.json` by
   `port-profinitecohomology-l12-1`: the hypothesis `h1` is `IsZero ((continuousCohomology k ↥(V.obj.unop : Subgroup G) 1).obj
   (discreteModel …))` at port-source, a spelling the `(continuousCohomology k H n).obj` map row does not match; ported as
   `IsZero (continuousCohomology 1 (discreteModel …))`, nothing else changed, no drop. Check against `CONTCOHOM_TOPREP.md` §2.
2. **No Lean change by this finalize.**
3. **Annotation over-states its cause**: `CorLayerCoeffTransportRep::backward.isDefEq.respectTransparency.types=false::transportTailCoeffR_hom_mk`
   (`construction`, needs = four `ours` iso constants) is an uncaptured row whose four constants the irreducible probe shows are not
   load-bearing (§4.1) — the same finding as slab 6's `CorLayerCoeffTransportDelta` row (report 06 §7 item 3). Left as filed;
   the reviewer may downgrade it to `upstream` (`Rep.quotientToCoinvariantsFunctor`, `Rep.hom_comp` across `iso.hom ≫ indMap`).
   Its twin `HomologyMackeyCoinvariantsBaseChar::…::restrictNormCoeffComposite_apply` is honest (probe fails).
4. **`erw` (7 in 3 files)**, each with its `rw` failure at the site: `HomologyMackeyCoinvariantsBaseChar` 4
   (`Rep.res S.subtype (Rep.trivial …)` vs `Rep.trivial` spelling; the `toModuleCatHom` coe of factors 2–3),
   `HomologyRestrictionShapiroCoeffAlignmentDegOne` 2 (`← homologyMap_comp`, motive ill-typed at `instances` over
   `(Rep.barResolution k ↥K).complex`), `IndIsoBaseDegreeCyclesReadoff` 1 (Mathlib's monoidal `curriedTensor` spelling vs
   `ρ.tprod`).
5. **Tags in landed modules.** 18 `tagged` verdicts of slab-7 tasks are for definitions in 12 non-slab modules that existed at
   the slab-6 tip: `ClassFormations.{RestrictedDeflationTransition 3, RestrictedNormSnake 2, UNFibreSystem 2,
   UNFlexibleFamilyResidual, UNSurjectivityColumn, UniversalNormFlexibleFamily}`, `Cup.TateBase`, `Foundations.DimensionShift`,
   `ProfiniteCohomology.{Deflation, HomologyIndIsoBaseCoinvariants, HomologyMackeySides 2, TransportTailNormalForm 2}`; 4 more in
   the slab modules already on `main` (`Cup.TateUniqueness` 2, `TateUnitor`, `TransportApi`); plus 6 `api-lemma` verdicts in landed
   modules (`FlexibilityAugLimit`, `GeneralDegreePresentation`, `UniversalNormLimits`, `Cup.CochainDescent`, `TateUnitor`,
   `Deflation`). The deep ones (`h0CoeffNorm`, `coinflationHomology` in Deflation, ~180–210 dependents) rebuilt in ~3 min. The
   wrapper licence (Part II §8) is the reviewer's call.
6. **A private helper moved public** (`port-classformations-l17-2-1`): nine private copies of
   `moduleCatHomologyIso_hom_homologyMap_mkQ` across ClassFormations/Duality became one public lemma in
   `CFT/ForMathlib/Algebra/Homology/ShortComplex/ModuleCat.lean`; `sigdiff` excuses the removed private name in
   `WholeLayerCompact` (the other landed files keep one-line private wrappers, rule 5 compares names).
7. **Linter suppressions on statements.** 3 `set_option linter.unusedVariables false in` (`AugLimitJFibreSystem.augJFibreSet_nonempty`,
   `DeflationTermCompact.continuous_tateCohomologyZeroIso_hom_wholeLayer`, `UNSurjectivityColumnLayerIso.unSurjColumnResidualLayerRepIso`:
   port-source hypotheses the proofs do not use), 3 `linter.unusedSectionVars false in` in `RestrictedNormSnakeDeflation` (a nested
   section shadows `G`/`V`/`U`, so `omit` cannot name the outer binders — explained at the site), 3 `linter.defProp false in`
   (proof-valued port-source `def`s; `sigdiff` compares the keyword), 5 `linter.unusedDecidableInType false in` for port-source's
   explicit `[DecidableEq _]` binders. Edison's call, as for slabs 3–6.
8. **One dead transparency marker** (§4.2): `set_option backward.isDefEq.respectTransparency false in` on
   `RestrictedNormSnakeDeflation.restrictedNormSnakeδ_naturality_QLegTransport` — the module compiles without it (its
   `maxHeartbeats 600000` is load-bearing). Left in place (the finalize changes Lean only where the ledger check fails). Sweep candidate.
9. **Declarations over 40 lines.** 18 proof bodies exceed 40 code lines (`.lake/plen.py`, non-blank non-comment from `:=`);
   **none exceeds 100**. 9 (41–70 lines) have no three-questions comment the script could find within 60 lines above:
   `TateSnakeRepr.tateδ_scHomologyEquiv_symm_mk` (70), `DeflationTermCompact.tateCohomologyZeroIso_hom_wholeLayerHomologyEquiv_symm_mk`
   (54), `.continuous_wholeLayerZeroLift` (52), `.interLayerInvariantsQuot_t2Space` (45), `.interLevelCompact` (42),
   `AugLimitJFibreSystem.augJFibreSet_nonempty` (48), `IhomDimShiftDeflationDelta.genuineDeflationTransport_tateδ_naturality` (45),
   `HomologyRestrictionShapiroCoeffAlignmentDegOne.indCoind_coeff_alignment_pos_deg_one_inner` (41) (and
   `HomologyMackeyCoinvariantsBaseChar.restrictNormCoeffComposite_apply`, whose comment sits inside the proof). A candidate for the next cleanup.
10. **`omit … in` lines**: 127 in the 59 files (zero-warning rule); `sigdiff` cannot see them (Part II §21: disclose).
11. **A latent instance-name clash (pre-existing, not slab 7).** Six landed modules declare a *non-private*
    `noncomputable local instance CFT.….instFintypeOfFiniteLocal` (`ProfiniteCohomology.{TateShapiroNegDesc, TateShapiroNegDeltaRHS,
    TateNormSnakeMorphism, HomologyRestrictionShapiroDesc, Deflation}`, `Foundations.Tate`); importing
    `HomologyRestrictionShapiroDesc` and `TateNormSnakeMorphism` together fails ("environment already contains
    'CFT.ProfiniteCohomology.instFintypeOfFiniteLocal'"), found while importing the 59 slab modules in one scratch file. No module
    imports both yet, so the build is green; the first one that does breaks (Part II §21 names the rule: module-specific names).
12. **TechDebt harvest.** 30 tasks marked `harvested: port-slab-07-finalize`: those `complete`, with a `Lessons:` block, unharvested,
    and not `complete` at the slab-6 finalize tip `e394fd835` (`git show e394fd835:<task>`): 12 slab-7 chunks/children and 18
    later-slab chunks (§P7 lists them). `port-cup-l12-1` and `port-cup-l13-1` (slab 7) were harvested by slab 6.

## 8. Retirement-map entries added in the PR window

* `Foundations.tateδ` → `TateCohomology.δ` (`port-classformations-l12-1`, §C4): the half-qualified spelling under `open CFT`,
  which neither the bare nor the fully-qualified row matches (sigdiff's `(?<![\w.])` lookbehind); 4 sites in
  `IhomDimShiftDeflationDelta`. Same term (the thin `abbrev`), no statement change.

No other row was added (`git diff e394fd835 HEAD -- tasks/sources/retirement_map.json`).

## 9. Per-chunk summary (detail in each task's `notes:`)

| chunk | verdicts (tagged / api-lemma / other) | notable |
|---|---|---|
| `port-classformations-l12-1` | 3 / 3 | map row `Foundations.tateδ`; Mathlib's Tate API needs `Fintype` above all sections |
| `port-classformations-l12-2` | 2 / 3 | `fixedRep` repoint → unused-binder wave; subtype-membership rewrites need destructuring |
| `port-classformations-l12-3` | 7 / 2 / 1 restructured | 7 tags freed all 7 BUMP markers in one build; `unSurjColumnResidualLayerRepIso` restructured |
| `port-classformations-l12-4` | 2 / 0 | an in-file engine collapsed a 69-line proof to 11 |
| `port-cup-l12-1` | 3 / 1 | (lessons harvested by slab 6) |
| `port-profinitecohomology-l12-1` | 6 / 2 | MidColim reshape entry; `coinflationHomology` tagged in Deflation; 4 of 4 flags dead in `LayerTransportColimHomology` |
| `port-classformations-l13-1` | 0 / 11 | `mem_` lemmas for `AddInvLim` wrappers; marker kept only on the algebraic half of a split proof |
| `port-classformations-l13-2` | 10 / 1 | FlexibleFamily limit wrappers tagged in a landed module (44 s rebuild); 3 dead def markers by value hash |
| `port-classformations-l13-2-1` | 0 / 0 | generic `tateComplex.termTopology` in `CFT/ForMathlib` replaced per-module copies |
| `port-classformations-l13-3` | 24 / 0 | tags freed 6 of 9 markers incl. two `maxHeartbeats`; `h0CoeffNorm` tagged in Deflation (210 dependents) |
| `port-classformations-l13-4` | 2 / 1 | a `liftCycles_i` `.types` marker kept as `upstream` |
| `port-classformations-l13-5` | 0 / 3 | `mem_` `Iff.rfl` lemmas for set-builder defs |
| `port-cup-l13-1` | 3 / 1 | (lessons harvested by slab 6) |
| `port-profinitecohomology-l13-1` | 6 / 1 | batch marker test (11 of 20 dead); port-source `attribute [local reducible]` → tags + `rw (transparency := .implicit)` |

## 10. Reproduction

```bash
lake build                                                   # Build completed successfully (4483 jobs)
bash scripts/port-gate.sh                                    # GATE PASS
python3 scripts/sorry_check.py --tracked-json                # []
B=a42a65732                                                  # git merge-base main HEAD
git diff --name-status $B HEAD -- CFT > .lake/pr-files.txt   # 120 files: 88 A, 32 M
PORT_GATE_BASE=$B python3 scripts/port_gate_check.py global-options <120 files>          # rule 1 OK
PORT_GATE_BASE=$B python3 scripts/port_gate_check.py sigdiff port-source <88 new>        # rule 5 OK, 1 reshaped
PORT_GATE_BASE=$B python3 scripts/port_gate_check.py sigdiff $B <32 modified>            # rule 5 OK
# warnings: read .lake/build/lib/lean/<file>.trace "log" entries of level warning/error   # 0 of 120
setsid nohup python3 dashboard/tools/seamcheck.py --repo . --cache none --jobs 8 --timeout 5400 \
        --out .lake/slab-07-seams.json $(cat .lake/slab07-mods.txt) > .lake/slab-07-seamcheck.log 2>&1 &   # 9 min
F=$(tr ' ' '\n' < .lake/slab07-mods.txt | sed 's#\.#/#g; s#$#.lean#')
PORT_GATE_BASE=port/cft python3 scripts/port_gate_check.py seams .lake/slab-07-seams.json $F   # rules 2-4 OK
PORT_GATE_BASE=$B       python3 scripts/port_gate_check.py seams .lake/slab-07-seams.json $F   # rules 2-4 OK
python3 dashboard/tools/seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=.lake/slab-07-seams.json --repo slab=.
lake env lean -DmaxSynthPendingDepth=3 .lake/scratch/irr7/<X>.lean     # §4.1 probes and §4.2 removal tests, 10-25 s each
python3 .lake/metrics.py; python3 .lake/plen.py                        # §3 counts, §7 item 9
lake env lean .lake/scratch/irr7/tc_<Part>.lean                        # §2 tag presence (getReducibilityStatus)
```
