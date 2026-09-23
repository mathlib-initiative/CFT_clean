# Technical debt — live summary

Generated **2026-09-23** at `87513ba` · interactive dashboard: `dashboard/index.html` in your checkout (self-contained — just open it in a browser) · playbook, ledger & log: [`TechDebt.md`](../TechDebt.md)

> This file is regenerated together with the dashboard (`python3 dashboard/generate.py`); GitHub renders it for everyone with read access.

## Totals

| class | open | files |
|---|---:|---:|
| change *(soft)* | 712 | 81 |
| respectTransparency | 441 | 84 |
| erw | 352 | 46 |
| maxHeartbeats | 18 | 8 |
| linter | 18 | 8 |
| maxRecDepth | 7 | 7 |
| defeqAttrib | 5 | 1 |
| sorry | 2 | 2 |
| synth maxHeartbeats | 1 | 1 |
| **total (strict)** | **844** | **89** |

Severity: 2 critical · 452 medium · 390 low · 712 soft

*soft = recommended cleanup, not strict debt (`change` restates a goal up to defeq); excluded from the strict total.*

## How the debt has moved

Recomputed from each commit's tree on every run, never stored. The raw total is
**not** comparable across the scoping conversion — one file-level flag used to cover a
whole module — so `file-level` is the column that tracks progress.

| milestone | date | set_options | file-level | erw | sorry | change (soft) |
|---|---|---:|---:|---:|---:|---:|
| **pre-bump baseline** — verbatim port, green on Lean v4.31.0 | 2026-08-16 | 231 | 10 | 367 | 2 | 735 |
| **bump green** — v4.34.0-rc1 + Mathlib master; flags added to get the tree compiling | 2026-08-17 | 315 | 94 | 354 | 2 | 733 |
| **all options scoped** — every file-level flag narrowed to the declarations the compiler confirmed | 2026-08-17 | 598 | 0 | 354 | 2 | 733 |
| **Mathlib aliases retired** — 22 duplications deleted, ~1000 call sites repointed | 2026-08-18 | 598 | 0 | 354 | 2 | 733 |
| **resolution lemmas extracted** — ChainComplexConnectHomotopy refactor | 2026-08-19 | 592 | 0 | 354 | 2 | 726 |
| **non-load-bearing flags swept** — 97 of 590 scoped flags removed mechanically; 3 rejected for statement drift | 2026-08-25 | 495 | 0 | 354 | 2 | 726 |
| **Mathlib bb682550 bump** — v4.34.0-rc2 + Mathlib bb682550 (218 commits); zero source edits, counts flat | 2026-08-25 | 495 | 0 | 354 | 2 | 726 |
| **ChangeOfGroup cleaned** — PR #13: ChangeOfGroup.lean to zero set_option/erw (and no `change` in the cleaned sections), the six map_congr re-proofs retired repo-wide, CFT/ForMathlib staging added; Mathlib 2ca39e6298 (picks up #43227) | 2026-08-30 | 492 | 0 | 352 | 2 | 719 |
| **erw counted per rewrite** — PR #15: each `erw [a, b]` now counts per rewrite (352), 221 of them proved demotable to `rw`; `change` tracked as soft debt | 2026-08-31 | 492 | 0 | 352 | 2 | 716 |
| **Mathlib 2ff8073d bump** — v4.34.0-rc2 + Mathlib 2ff8073df352 (picks up #42894); QuotientGroup staging retired since #43221 landed; counts flat | 2026-09-14 | 492 | 0 | 352 | 2 | 716 |
| **δ-ladder staged, LES golfed** — PR #16: les_δ_δ_anticomm loses its respectTransparency flag and `change`; 3×3 anticommutativity restated via `ShortComplex.transpose`; the all-degree δ-representative ladder staged in CFT/ForMathlib; Foundations/LongExactSequence.lean at zero `have`s | 2026-09-18 | 491 | 0 | 352 | 2 | 715 |

## Deliberate sorries

- [CompleteStandardHomIntertwiner.lean:975](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/CompleteStandardHomIntertwiner.lean#L975) `completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda_residual` — One of the repo's two deliberate sorries (the --wfail blockers). The missing content is the pure degree-1 Hom ↔ tensor-coinvariants generator duality (task p15-
- [ExtensionClassification.lean:1655](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/ExtensionClassification.lean#L1655) `nonempty_continuousNormalizedSection_of_finite_kernel` — One of the repo's two deliberate sorries: case (2) of the extension-classification remark needs that a continuous surjection of profinite groups with finite ker

## Quick wins — 9 items worth a plain removal test

| site | option | declaration |
|---|---|---|
| [CorestrictionTransfer.lean:208](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/CorestrictionTransfer.lean#L208) | `unusedSectionVars false` | `include` |
| [Induced.lean:1249](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/Induced.lean#L1249) | `unusedFintypeInType false` | `isInduced_biprod` |
| [DimensionShift.lean:2739](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/DimensionShift.lean#L2739) | `maxRecDepth 4000` | `ihomIndIso_shiftUpHom_compat` |
| [CompleteResolutionTateBridgeGroupIsoRelabel.lean:133](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/CompleteResolutionTateBridgeGroupIsoRelabel.lean#L133) | `unusedDecidableInType false` | `completeStandardHomComplex_d_apply` |
| [ShapiroStdChangeOfGroup.lean:115](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/ShapiroStdChangeOfGroup.lean#L115) | `maxRecDepth 4000` | `stdChangeOfGroupChainMap_lifts_id` |
| [InflationRestrictionGroupChange.lean:1134](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/InflationRestrictionGroupChange.lean#L1134) | `maxHeartbeats 1600000` | `invSESbChangeτ₂_id_hom` |
| [CompleteStandardHomIntertwiner.lean:283](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/CompleteStandardHomIntertwiner.lean#L283) | `useBackward true` | `completeStandardHomComplexIsoGroupHomology_hom_eq_chains` |
| [CompleteStandardHomIntertwiner.lean:284](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/CompleteStandardHomIntertwiner.lean#L284) | `respectTransparency false` | `completeStandardHomComplexIsoGroupHomology_hom_eq_chains` |
| [TateResCorBridge.lean:488](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/TateResCorBridge.lean#L488) | `maxRecDepth 4000` | `tateCoindStd_barShapiro_opcyclesSeam_component` |

## Fix order — set_option debt, bottom-up by dependency level

Level 0 imports no debt-carrying file; fix those first (blast = transitive importers).

| L | module | open | blast | after |
|---:|---|---:|---:|---|
| 0 | `Foundations.StandardResolution` | 7 | 85 | — |
| 0 | `Foundations.Tate` | 57 | 83 | — |
| 0 | `Foundations.IhomShortExact` | 10 | 55 | — |
| 0 | `Foundations.CompleteResolutionComparison` | 15 | 54 | — |
| 0 | `Foundations.DiagonalHomEquivComp` | 6 | 49 | — |
| 0 | `Foundations.ExtResolutionComparison` | 3 | 42 | — |
| 0 | `ProfiniteCohomology.TateCohomologyZero` | 3 | 39 | — |
| 0 | `Foundations.CorestrictionBar` | 6 | 34 | — |
| 0 | `Foundations.CorestrictionTransfer` | 13 | 34 | — |
| 0 | `Foundations.DoubleCoset` | 7 | 32 | — |
| 0 | `Foundations.StandardComplexGroupIso` | 13 | 14 | — |
| 0 | `Foundations.GroupHomologyIsoComparison` | 1 | 9 | — |
| 0 | `Foundations.HomologyGroupIso` | 3 | 4 | — |
| 0 | `Foundations.TotalComplexAssembly` | 54 | 4 | — |
| 0 | `Foundations.ShapiroGlueHomology` | 5 | 3 | — |
| 0 | `ProfiniteCohomology.HomologyColimit` | 4 | 3 | — |
| 0 | `Foundations.ShapiroIndIsoFold` | 1 | 2 | — |
| 0 | `Foundations.InvariantsIhom` | 2 | 1 | — |
| 1 | `Foundations.CompleteResolutionSeam` | 5 | 69 | StandardResolution |
| 1 | `Foundations.Induced` | 32 | 63 | Tate |
| 1 | `Foundations.DualStandardComplexDifferential` | 2 | 54 | StandardResolution, IhomShortExact |
| 1 | `Foundations.TateGroupIso` | 11 | 41 | Tate |
| 1 | `Foundations.TateConnectingReprNeg` | 17 | 5 | Tate |
| 1 | `Foundations.TateGroupHomologyDelta` | 5 | 5 | Tate |
| 1 | `Foundations.TotalComplexQuasiIso` | 51 | 3 | TotalComplexAssembly |

…and 75 more modules (see the dashboard).

## erw defeq bridges — 352 sites in 46 files

Each `erw` marks statements that differ up to defeq; removal recipe in [`TechDebt.md`](../TechDebt.md) §10. Densest files:

| module | erw rewrites |
|---|---:|
| `Foundations.Tate` | 35 |
| `Foundations.Transfer` | 32 |
| `Foundations.Shapiro` | 22 |
| `Foundations.TateCorHomComplexRelabel` | 22 |
| `ProfiniteCohomology.Deflation` | 18 |
| `Foundations.CompleteResolutionTateBridgeGroupIsoRelabel` | 17 |
| `Foundations.AcyclicResolution` | 15 |
| `Foundations.DimensionShift` | 12 |
| `Foundations.ShapiroGlue` | 11 |
| `Foundations.TotalComplexQuasiIso` | 11 |

## Alias retirement queue

Declarations that only rename a Mathlib declaration — no added hypotheses, no bundled
data, nothing proved. Cheapest first. **Counts are recomputed on every run** from the
tree (comments excluded); the judgement of what *is* a pure alias is curated in
`dashboard/roadmap.json`. Method: [`TechDebt.md`](../TechDebt.md) §7 (retiring a thin alias).


**None outstanding** — every declaration previously identified as a pure
Mathlib alias has been retired. New candidates go in `dashboard/roadmap.json`;
the look-alikes below are deliberately kept.

### Look-alikes — do NOT delete these

| declaration | why it stays |
|---|---|
| `res / cor` <br><sub>ChangeOfGroup.lean</sub> | partial applications that fix project-specific arguments (`groupCohomology.map H.subtype (𝟙 _) n`): the choice of homomorphism **is** the definition, so the name carries meaning |
| `tate_exact₂` <br><sub>Tate.lean</sub> | real content, not a re-export |
| `Dual` <br><sub>PNilpotent.lean</sub> | a type alias that is not safely deletable |
| `finite_groupCohomology` <br><sub>CochainComplex.lean</sub> | genuine content Mathlib does not provide (finiteness of Hⁱ(G,M) for finite G and finite M) |
| `tateCohomologyIsoGroupCohomology` <br><sub>Tate.lean</sub> | NOT a duplicate: Mathlib's `TateCohomology.isoGroupCohomology` requires `[Fintype G]` while this binds `[Finite G]` and pins the `Fintype.ofFinite` instance — it is the project's Finite→Fintype adapter |
| `tateCohomologyIsoGroupHomology` <br><sub>Tate.lean</sub> | same Finite→Fintype adapter role as `tateCohomologyIsoGroupCohomology` |
| `tateNegIsoHomology` <br><sub>Homology.lean</sub> | Finite→Fintype adapter with 43 users; deleting it would change instance resolution, not just spelling |
| `tateCohomology_def` <br><sub>Tate.lean</sub> | used as a `rw` lemma at Annihilation.lean; the spelling is load-bearing, so removing it is proof work rather than an alias removal |

## Exempt — tracked but deliberately kept

| what | where | why |
|---|---|---|
| four scoped `maxHeartbeats 400000` | three in `Shapiro.lean`, one in `Deflation.lean` | they carry in-source `-- measured >200000, <400000` comments: measured costs, not guesses. The scanner cannot tell these from arbitrary budgets — do not test-remove without re-measuring. |
| `lakefile.toml` `[leanOptions]` | `maxSynthPendingDepth = 3`, the linter set, `pp.unicode.fun` | project configuration, not debt |

## Open items

| size | item |
|---|---|
| S | **CochainComplex.lean is misnamed** — It now holds only `finite_groupCohomology` and no cochain complex. Renaming costs churn in 8 importers. Those importers also no longer need it — only `InflationRestriction` uses the lemma; the rest rely on it as an implicit route to Mathlib's `GroupCohomology.Basic`, which would be better made explicit. |
| S | **No CI ratchet** — Cleanup wins that are not enforced erode. A step that fails when debt regrows — no file-level `set_option`, warnings ≤ 2, counts ≤ a checked-in baseline — is cheap to build from `generate.py --json`. |
| L | **Two deliberate sorries** — `ExtensionClassification`'s needs continuous sections of profinite surjections with finite kernel (Serre, *Galois Cohomology* I.1.2 Prop. 1) — real, citable mathematics and the long pole to zero sorries. Check whether recent Mathlib has gained anything adjacent before starting. |
| S | **canonicalInf duplicates an in-repo alias, not a Mathlib one** — CFT/ProfiniteCohomology/Inflation.lean's `canonicalInf` is a duplicate of `CFT.Foundations.inf`, which is itself kept (it is a meaningful partial application). Retiring it is an internal-dedup task, out of scope for the Mathlib-duplication sweep. |
