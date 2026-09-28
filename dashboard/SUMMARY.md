# Technical debt — live summary

Generated **2026-09-28** at `05e951c` · interactive dashboard: `dashboard/index.html` in your checkout (self-contained — just open it in a browser) · playbook, ledger & log: [`TechDebt.md`](../TechDebt.md)

> This file is regenerated together with the dashboard (`python3 dashboard/generate.py`); GitHub renders it for everyone with read access.

## Totals

| class | open | files |
|---|---:|---:|
| change *(soft)* | 570 | 76 |
| respectTransparency | 374 | 81 |
| erw | 276 | 41 |
| linter | 18 | 8 |
| maxRecDepth | 6 | 6 |
| maxHeartbeats | 6 | 4 |
| sorry | 2 | 2 |
| **total (strict)** | **682** | **86** |

Severity: 2 critical · 375 medium · 305 low · 570 soft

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
| **dead debt removed cleanly** — PR #19: 56 of 121 dead items removed under the with_implicit standard (17 flags, 29 change/show, 4 erw rewrites, 6 others); Rep.hV2 priority staged | 2026-09-26 | 416 | 0 | 331 | 2 | 652 |
| **Mathlib 8de4fb72 bump** — v4.35.0-rc3 + Mathlib 8de4fb7272 (picks up #44219, #44191); Rep.hV2 staging retired since #44219 landed; counts flat | 2026-09-26 | 416 | 0 | 331 | 2 | 652 |
| **post-bump sweep** — PR #19: whole-tree sweep of flags, erw and change/show; 47 more dead items (2 flags, 24 erw rewrites, 29 change/show), none freed by the bump | 2026-09-26 | 414 | 0 | 307 | 2 | 626 |
| **kernel cost won back** — PR #19: ShapiroGlue, Shapiro and CorestrictionResolutionMap reproved so the kernel stops re-deriving defeq between spellings (Lean rc2 kernel change, Mathlib #40156); cold build 203.7 s → 131.0 s; 8 flags, 2 maxHeartbeats, 6 erw, 5 change removed | 2026-09-28 | 404 | 0 | 276 | 2 | 570 |

## Deliberate sorries

- [CompleteStandardHomIntertwiner.lean:954](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/CompleteStandardHomIntertwiner.lean#L954) `completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda_residual` — One of the repo's two deliberate sorries (the --wfail blockers). The missing content is the pure degree-1 Hom ↔ tensor-coinvariants generator duality (task p15-
- [ExtensionClassification.lean:1654](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/ExtensionClassification.lean#L1654) `nonempty_continuousNormalizedSection_of_finite_kernel` — One of the repo's two deliberate sorries: case (2) of the extension-classification remark needs that a continuous surjection of profinite groups with finite ker

## Quick wins — 6 items worth a plain removal test

| site | option | declaration |
|---|---|---|
| [CorestrictionTransfer.lean:208](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/CorestrictionTransfer.lean#L208) | `unusedSectionVars false` | `include` |
| [Induced.lean:1283](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/Induced.lean#L1283) | `unusedFintypeInType false` | `isInduced_biprod` |
| [CompleteResolutionTateBridgeGroupIsoRelabel.lean:133](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/CompleteResolutionTateBridgeGroupIsoRelabel.lean#L133) | `unusedDecidableInType false` | `completeStandardHomComplex_d_apply` |
| [ShapiroStdChangeOfGroup.lean:115](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/ShapiroStdChangeOfGroup.lean#L115) | `maxRecDepth 4000` | `stdChangeOfGroupChainMap_lifts_id` |
| [CompleteStandardHomIntertwiner.lean:273](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/CompleteStandardHomIntertwiner.lean#L273) | `respectTransparency false` | `completeStandardHomComplexIsoGroupHomology_hom_eq_chains` |
| [TateResCorBridge.lean:488](https://github.com/mathlib-initiative/CFT_clean/blob/main/CFT/Foundations/TateResCorBridge.lean#L488) | `maxRecDepth 4000` | `tateCoindStd_barShapiro_opcyclesSeam_component` |

## Fix order — set_option debt, bottom-up by dependency level

Level 0 imports no debt-carrying file; fix those first (blast = transitive importers).

| L | module | open | blast | after |
|---:|---|---:|---:|---|
| 0 | `Foundations.StandardResolution` | 7 | 85 | — |
| 0 | `Foundations.Tate` | 53 | 83 | — |
| 0 | `Foundations.IhomShortExact` | 10 | 73 | — |
| 0 | `Foundations.CompleteResolutionComparison` | 15 | 54 | — |
| 0 | `Foundations.DiagonalHomEquivComp` | 6 | 49 | — |
| 0 | `Foundations.ExtResolutionComparison` | 3 | 42 | — |
| 0 | `ProfiniteCohomology.TateCohomologyZero` | 2 | 39 | — |
| 0 | `Foundations.CorestrictionBar` | 6 | 34 | — |
| 0 | `Foundations.CorestrictionTransfer` | 12 | 34 | — |
| 0 | `Foundations.DoubleCoset` | 6 | 32 | — |
| 0 | `Foundations.StandardComplexGroupIso` | 13 | 14 | — |
| 0 | `Foundations.GroupHomologyIsoComparison` | 1 | 9 | — |
| 0 | `Foundations.HomologyGroupIso` | 2 | 4 | — |
| 0 | `Foundations.TotalComplexAssembly` | 52 | 4 | — |
| 0 | `Foundations.ShapiroGlueHomology` | 4 | 3 | — |
| 0 | `ProfiniteCohomology.HomologyColimit` | 4 | 3 | — |
| 0 | `Foundations.ShapiroIndIsoFold` | 1 | 2 | — |
| 0 | `Foundations.InvariantsIhom` | 1 | 1 | — |
| 1 | `Foundations.CompleteResolutionSeam` | 5 | 69 | StandardResolution |
| 1 | `Foundations.Induced` | 23 | 63 | Tate |
| 1 | `Foundations.DualStandardComplexDifferential` | 2 | 54 | StandardResolution, IhomShortExact |
| 1 | `Foundations.TateGroupIso` | 11 | 41 | Tate |
| 1 | `Foundations.TateConnectingReprNeg` | 12 | 5 | Tate |
| 1 | `Foundations.TateGroupHomologyDelta` | 5 | 5 | Tate |
| 1 | `Foundations.TotalComplexQuasiIso` | 49 | 3 | TotalComplexAssembly |

…and 73 more modules (see the dashboard).

## erw defeq bridges — 276 sites in 41 files

Each `erw` marks statements that differ up to defeq; removal recipe in [`TechDebt.md`](../TechDebt.md) §10. Densest files:

| module | erw rewrites |
|---|---:|
| `Foundations.Tate` | 33 |
| `Foundations.TateCorHomComplexRelabel` | 22 |
| `Foundations.Transfer` | 22 |
| `ProfiniteCohomology.Deflation` | 18 |
| `Foundations.CompleteResolutionTateBridgeGroupIsoRelabel` | 17 |
| `Foundations.StandardResolution` | 10 |
| `Foundations.AcyclicResolution` | 9 |
| `Foundations.DiagonalHomEquivComp` | 9 |
| `Foundations.Shapiro` | 9 |
| `Foundations.CompleteResolutionComparisonExplicit` | 8 |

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
