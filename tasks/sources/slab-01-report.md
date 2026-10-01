# Slab 1 — PR report (`port/cft`, 63 modules)

Written by task `port-slab-01-finalize` on 2026-10-01 in worktree `worktree_000057`.
Scope: the 16 chunk tasks `port-{classformations,cup,cyclic,duality,finitereciprocity,foundations,
profinitecohomology,profinitecup,triviality}-l01-*` of slab 1 (`tasks/sources/port-slabs.json`),
verified **as a unit** against `PORT_STANDARD.md` §3.

## 1. Verdict

**Slab 1 is mergeable.** Everything below was measured in this worktree, at the slab level, with the
PR base set to `main` (the pre-port state), not to the mid-slab merge bases the individual chunks
saw:

| check | command | result |
|---|---|---|
| build | `lake build` | `Build completed successfully (3558 jobs)` |
| gate (worktree) | `bash scripts/port-gate.sh` | **GATE PASS** |
| sorry census | `python3 scripts/sorry_check.py --check` | 4 licensed sorries (baseline 6), 0 bare, 0 axioms |
| rule 1 (file-level options) | `port_gate_check.py global-options` over the 125 files changed vs `main` | OK — none added |
| rule 5 (warnings) | `port_gate_check.py warnings` over the same 125 files | **0** linter warnings |
| rule 5 (statements) | `sigdiff port-source` (88 new files) + `sigdiff main` (37 pre-existing files) | OK — statements preserved |
| rules 2–4 (seams) | `port_gate_check.py seams .lake/slab-01-seams-final.json <64 modules>` with `PORT_GATE_BASE=main` | `451 theorems in 64 modules; hidden ours 0; declared ours 6; mode attempt` → **rules 2-4 OK** |

Seam data: `python3 dashboard/tools/seamcheck.py --repo . --jobs 8 --out .lake/slab-01-seams.json <65 modules>`
(one uninterrupted run, `timed_out: 0`, `partial: 0`), then re-measured for the two modules this task
touched (`.lake/ihom-seams.json`); the merged file used for the slab-level check is
`.lake/slab-01-seams-final.json`. Bucket report:
`python3 dashboard/tools/seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json --tree slab=… --repo slab=.`
(`dashboard/convention.json` is the *constant list*, not a seamcheck output, so `seam_report.py`
cannot take it as `--mathlib`; the broad 642-module Mathlib run named in it was used instead).

## 2. What is in the slab, and what is not

* **63 modules landed** of the 65 named in the task.
* `CFT/FiniteReciprocity/NakayamaMap.lean` — **not** in slab 1. The task generator mis-levelled it:
  it imports the part aggregators `CFT.TateNakayama` / `CFT.Cup`, real import level 46. Re-levelled to
  `port-finitereciprocity-l46-1`; chunk `port-finitereciprocity-l01-1` is empty (see its notes for the
  full closure analysis and the corrected chunk prerequisites).
* `CFT/Foundations/LowDegree.lean` — **deliberately not re-added**. The module is four aliases
  (`H0Iso`, `H1Iso`, `H1IsoOfIsTrivial`, `H2Iso`), all rows of the retirement map with replacement
  `groupCohomology.*`; `TechDebt.md` §C4 records that this repository deleted the module in commit
  `79319596f`. Applying the map leaves nothing to port. Recorded in `RETIREMENT_MAP.md`'s
  "Retired *modules*" section.
* The continuous-cohomology trio (`ContinuousCohomologyBasic`, `ContinuousCohomologyTransport`,
  `DiscreteContinuousComparison`) was re-scoped out of slab 1 on 2026-09-30:
  `ContinuousCohomologyBasic` **is** Mathlib #41144 (`…Homological.ContCohomology.Basic`) and can
  never land; its two dependents need a rebase onto the upstream `TopRep` API, which changes their
  statements and therefore needs Edison's ruling (`tasks/sources/CONTCOHOM_TOPREP.md`,
  `port-profinitecohomology-l01-2-1`, slab 99).
* The branch also carries **25 new modules from level-2+ chunks that landed early** (`Cup/Properties`,
  `Cup/DiagonalDifferential*`, `Cup/TateExplicitHomog`, `Cup/TateNegOneExt`, `Duality/TorsionTensorPadic`,
  `Duality/PrimeToPTorsionVanish`, `ClassFormations/{Axioms,CompactPSylowLift,FinitePSylowProjector,
  InflationRestrictionDegTwo,ProfinitePSylowMap,RelativeInflationDelta,RelativeTNSyzygy,UniversalNorms}`,
  `Foundations/{FreeDualTranspose,CoindHomDualityLeafAssembly,CoindHomTensorIndDuality,
  DualHomChainsFreeDuality,ResBarComparisonLift,ResBarComparisonTranspose}`,
  `ProfiniteCohomology/{TateNegOneShapiroReadOff,TateNormSnakeMorphism}`). They are *not* slab-1 scope
  and are not analysed below, but they are in the PR diff vs `main` and they passed the slab-wide rule 1 /
  rule 5 runs above. Whoever cuts the PR decides whether to cut it at slab 1 or at the branch tip.

## 3. Slab totals (seams)

`.lake/slab-01-seams-final.json`, 64 modules = the 63 slab modules + `CFT/Foundations/IhomShortExact.lean`
(touched by this task, §6):

* theorems checked **451**, strict-check failures **169** (37.5%) — compare Mathlib's own 30.6% noise floor;
* declared 17, hidden 152;
* buckets over all failures: **ours 6** (all declared), upstream 52, convention 91, unknown 4;
* hidden buckets: **ours 3** (all three are `IhomShortExact`'s pre-existing `ihomShortComplex` seams,
  inherited debt on theorems byte-identical to the merge base — the gate exempts them and does not
  charge this PR), upstream 50, convention 94, unknown 5;
* **hidden `ours` attributable to this slab: 0.** Compare the port standard's measurement of the same
  material before the port: 69 hidden `ours` in the wave-1 sample (15.9 per 100 theorems).
* 112 `implicit_reducible` tags now live in the slab's own files; ~200 further verdict records were
  written for definitions in already-landed modules.
* 12 `erw` survive, in 4 modules, each with a comment at the site saying which `rw` was tried and how it
  failed (§5).
* 4 licensed sorries in the tree (baseline 6): `ClassFormations.PontryaginSeparation` (MAJOR),
  `ClassFormations.ProfiniteSurjectionSection` (cited), `ProfiniteCohomology.CompactBoundedExponent`
  (cited) — all three licensed in `scripts/sorry-baseline.json` before the port — plus the pre-existing
  `Foundations.ExtensionClassification`. No sorry was added.

## 4. Per-module measurements

`hid-ours` is the rule-2 number (0 everywhere except the inherited `IhomShortExact` row);
`decl-ours` is declared + annotated + backed by a ledger verdict.

| module | lines | thms | fail | hidden | declared | hid-ours | decl-ours | hid-upstream | hid-conv | hid-unknown |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `CFT.ClassFormations.AxiomsSubstrate` | 544 | 16 | 7 | 7 | 0 | 0 | 0 | 1 | 6 | 0 |
| `CFT.ClassFormations.DeflationChainsTerm` | 178 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ClassFormations.EquivariantTorsionFreeSES` | 234 | 13 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `CFT.ClassFormations.LevelCompact` | 135 | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.PontryaginSeparation` | 66 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.ProfiniteInverseLimit` | 104 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.ProfinitePSylow` | 666 | 13 | 6 | 6 | 0 | 0 | 0 | 3 | 3 | 0 |
| `CFT.ClassFormations.ProfiniteSurjectionSection` | 98 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ClassFormations.ReciprocityLayerTransport` | 149 | 4 | 3 | 3 | 0 | 0 | 0 | 0 | 3 | 0 |
| `CFT.ClassFormations.RelativeInflation` | 219 | 2 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `CFT.ClassFormations.RelativeTNCoeffId` | 209 | 6 | 4 | 4 | 0 | 0 | 0 | 2 | 2 | 0 |
| `CFT.ClassFormations.RelativeTNCoinduced` | 136 | 4 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `CFT.ClassFormations.SnakeInputDeltaContinuity` | 206 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.Cup.Basic` | 441 | 8 | 3 | 3 | 0 | 0 | 0 | 0 | 1 | 2 |
| `CFT.Cup.DiagonalBasis` | 544 | 15 | 2 | 2 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.Cyclic.Augmentation` | 152 | 5 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.Cyclic.Herbrand` | 198 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.HomRep` | 36 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Duality.PrimaryComponentExtension` | 201 | 7 | 3 | 3 | 0 | 0 | 0 | 2 | 1 | 0 |
| `CFT.Duality.TateNegHomologyIsoSc` | 224 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Foundations.FreeTensorHomDualityNaturality` | 398 | 13 | 5 | 5 | 0 | 0 | 0 | 3 | 2 | 0 |
| `CFT.Foundations.IhomShortExact` | 462 | 17 | 13 | 9 | 4 | 3 | 0 | 1 | 4 | 1 |
| `CFT.ProfiniteCohomology.Abelianization` | 585 | 27 | 9 | 9 | 0 | 0 | 0 | 4 | 5 | 0 |
| `CFT.ProfiniteCohomology.AdditiveColimitDescent` | 148 | 7 | 2 | 2 | 0 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ProfiniteCohomology.BilinearColimitDescent` | 215 | 7 | 1 | 0 | 1 | 0 | 1 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.CharacterDual` | 103 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.ClosedSubgroupCofinal` | 129 | 4 | 2 | 2 | 0 | 0 | 0 | 1 | 1 | 0 |
| `CFT.ProfiniteCohomology.CompactBoundedExponent` | 102 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.ContinuousInfResDiagram` | 781 | 24 | 14 | 14 | 0 | 0 | 0 | 2 | 12 | 0 |
| `CFT.ProfiniteCohomology.DiscreteContinuousMap` | 71 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.DiscreteHomology` | 99 | 5 | 2 | 2 | 0 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ProfiniteCohomology.FilteredColimitExact` | 92 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.FunctorLimit` | 996 | 41 | 6 | 6 | 0 | 0 | 0 | 1 | 5 | 0 |
| `CFT.ProfiniteCohomology.HomologyBarResolutionBridge` | 532 | 14 | 7 | 2 | 5 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ProfiniteCohomology.HomologyDualityTermIso` | 129 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyIndIsoBaseNormalForm` | 96 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyMackeyDeflationBase` | 104 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestriction` | 118 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.HomologyRestrictionShapiroMidSES` | 272 | 7 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.IndAlongEquiv` | 190 | 5 | 2 | 2 | 0 | 0 | 0 | 0 | 1 | 1 |
| `CFT.ProfiniteCohomology.IndComp` | 191 | 6 | 6 | 6 | 0 | 0 | 0 | 1 | 4 | 1 |
| `CFT.ProfiniteCohomology.InvLimPrimaryFiniteSylow` | 170 | 3 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `CFT.ProfiniteCohomology.LiftHomotopyAcyclic` | 128 | 13 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.ModuleColimit` | 221 | 8 | 2 | 2 | 0 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ProfiniteCohomology.NestedInvariants` | 155 | 7 | 3 | 3 | 0 | 0 | 0 | 1 | 2 | 0 |
| `CFT.ProfiniteCohomology.NormSnake` | 315 | 10 | 3 | 2 | 1 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ProfiniteCohomology.PadicKrull` | 104 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.PadicUnitAbsorption` | 68 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.ProfiniteQuotientSection` | 1056 | 22 | 10 | 10 | 0 | 0 | 0 | 7 | 3 | 0 |
| `CFT.ProfiniteCohomology.QuotientCoinvariantsInd` | 152 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.QuotientRelabel` | 181 | 6 | 2 | 2 | 0 | 0 | 0 | 0 | 2 | 0 |
| `CFT.ProfiniteCohomology.RepForgetExact` | 58 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.RestrictedBarResolution` | 55 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.ProfiniteCohomology.TateCohomologyZeroCoind` | 1273 | 15 | 11 | 5 | 6 | 0 | 5 | 4 | 1 | 0 |
| `CFT.ProfiniteCohomology.TateLimitExact` | 136 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.TateNegOneCounit` | 347 | 8 | 4 | 4 | 0 | 0 | 0 | 2 | 2 | 0 |
| `CFT.ProfiniteCohomology.TateNegOneShapiro` | 253 | 7 | 3 | 3 | 0 | 0 | 0 | 2 | 1 | 0 |
| `CFT.ProfiniteCohomology.TateShapiroNegDeltaRHS` | 155 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.TateShapiroNegDesc` | 125 | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.ProfiniteCohomology.UniversalNorms` | 1511 | 26 | 12 | 12 | 0 | 0 | 0 | 6 | 6 | 0 |
| `CFT.ProfiniteCup.ContinuousDelta` | 163 | 1 | 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| `CFT.Triviality.Basic` | 151 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `CFT.Triviality.IhomInvariants` | 67 | 2 | 1 | 1 | 0 | 0 | 0 | 1 | 0 | 0 |
| `CFT.Triviality.SubmoduleFreePID` | 326 | 12 | 3 | 3 | 0 | 0 | 0 | 1 | 2 | 0 |
| **total (64 modules)** | 17723 | 451 | 169 | 152 | 17 | **3** | 6 | 50 | 94 | 5 |

## 5. Per-chunk summary

Full detail is in each chunk task's `notes:`; this is what a reviewer needs to see at a glance.

### `port-classformations-l01-1` — AxiomsSubstrate, DeflationChainsTerm, EquivariantTorsionFreeSES, LevelCompact, PontryaginSeparation, ProfiniteInverseLimit
* Retired: `CFT.ProfiniteCohomology.fixedRep` → `Rep.quotientToInvariants` (map row added);
  `CFT.Foundations.map_hom_congr ?_ _ _ ?_ 2` → `groupCohomology.map_congr ?_ ?_ 2` (map row filled in, §C8 —
  note the binder change: `{φ ψ}` are implicit upstream).
* Rule 1: two dead `attribute [local instance] Fintype.ofFinite`, one dead `Rep.hV2` priority attribute and
  one `linter.style.longLine` removed; two load-bearing ones replaced by declaration-local
  `let : Fintype … := Fintype.ofFinite _` / `Submodule.Quotient.module` (Route-P idiom).
* Tagged (11 wrappers): `layerCohH2, layerResHom, layerRes, layerCor, layerResEquiv, layerCorCoeff, qmod,
  cyclicGen, cyclicTarget, deflationChainsTerm, SFT` → 0 `ours` seams left.
* One `upstream` annotation (`AxiomsSubstrate::change::layerCor_comp_layerRes`). No `erw`, no proof > 40 lines.

### `port-classformations-l01-2` — ProfinitePSylow, ProfiniteSurjectionSection, ReciprocityLayerTransport, RelativeInflation, RelativeTNCoeffId, RelativeTNCoinduced
* Retired: `fixedRep` → `Rep.quotientToInvariants` (3 modules); `Foundations.infResH1` →
  `groupCohomology.H1InfRes`; `Foundations.tateCohomology` → bare `tateCohomology`;
  `AddMonoid.IsTorsion` → `IsAddTorsion` (Mathlib deprecation, forced by the zero-warning rule).
  **Reviewer item:** `RelativeInflation.lean` *declares its own* `fixedRep N M := M.quotientToInvariants N`
  (arguments swapped), so `sigdiff` now skips a map entry for a file when both `port-source` and the ported
  file declare the retired name (`port_gate_check.py`, `declares()`); swept over all 190 modules, this is the
  only qualifying pair.
* Rule 1: `Fintype.ofFinite` / `HasFiniteBiproducts` local-instance attributes replaced by five narrow named
  `noncomputable local instance`s whose *term* is still `Fintype.ofFinite _`, so the Tate statements stay
  syntactically matched.
* Tagged: `abelianProfinitePSylow`, `primaryComponentMap`, `dualCoinvToFixed`. `CFT.Foundations.IsInduced`:
  verdict `api-lemma` (`isInduced_iff_exists_iso_ind := Iff.rfl`), follow-up `port-classformations-l01-2-1`.
* Long proofs: 50- and 44-line Cantor-intersection twins refactored through the new
  `exists_mem_abelianProfinitePSylow_of_isClosed` (→ 14 and 8 lines); `exact_primaryComponentMap` (50) keeps
  its length with the three-questions comment.
* §C18: a `have … = … := rfl` coercion ladder in `isClosed_abelianProfinitePSylow` replaced by Mathlib's
  generated `nsmulAddMonoidHom_apply`.

### `port-classformations-l01-3` — SnakeInputDeltaContinuity
* No retired names. The ~80-line proof carries the three-questions comment and *acted* on question 2: the
  hand-built `Equiv.ofInjective` + `Continuous.homeoOfEquivCompactToT2` block (~35 lines) became 6 lines on
  Mathlib's `IsClosedEmbedding`/`isEmbedding.continuous_iff`, which also removed three non-convention
  `upstream` constants from the load-bearing set. 0 `ours` seams, no annotation needed.

### `port-cup-l01-1` — Cup.Basic, Cup.DiagonalBasis
* No retired names. Rule 1: the file-level `attribute [local instance] Fintype.ofFinite` of DiagonalBasis
  replaced by an `include hfinH in / noncomputable local instance` (every statement of the file mentions
  `completeStandardComplex k H`, so an ambient `Fintype H` is unavoidable without changing statements).
* Tagged 16 wrappers (Basic: `cupPrefix, cupCochainFun, cupCochain, IsHomogeneous, homogD, Phi, Psi, homogCup`;
  DiagonalBasis: `termEntries, termIso, sigmaLast, phiPosNeg_f, phiNegPos_f, phiNonnegBasis, faceDrop, freeHom`)
  → 12 `ours` seams down to 1.
* Declared seam: `DiagonalBasis::…::termIso_conj_d_single` (needs `CFT.Foundations.completeStandardComplex`).
  The tag on that definition was measured to work but was deferred at the time; it has since been landed by
  `port-cup-l01-1-1`/`port-foundations-l03-1` (verdict file now `tagged`).
* Two proofs > 40 lines (`Psi_d` 48, `Phi_homogCup` 45) with three-questions comments (Fin-index bookkeeping;
  the reusable `have`s are ForMathlib candidates with one consumer each).

### `port-cyclic-l01-1` — Cyclic.Augmentation, Cyclic.Herbrand
* Copied verbatim, no retired names, no rc3 idioms, no file-level options, no `erw`, no long proofs.
  One tag: `augmentation` (`MonoidAlgebra.lift ℤ ℤ G 1`). Everything else is convention.
* Tool observation (still open): seamcheck's `internalName` filter skips declarations whose name contains
  `_eq_`; re-run without the filter, the extra failures were convention-only.

### `port-duality-l01-1` — HomRep, PrimaryComponentExtension, TateNegHomologyIsoSc
* Retired: `AddMonoid.IsTorsion` → `IsAddTorsion` (map row added).
* Rule 7 (the slab's biggest extraction): a 130-line and an 89-line proof that shared ~60 verbatim lines
  became ~10 lines each on three new lemmas (`isCompl_primaryComponent_primeToP`, `exists_primaryRetraction`,
  `exists_addEquiv_nsmul`); a later revision replaced two of those bodies with citations of the *existing*
  `CFT/Foundations/SylowTransfer.lean` lemmas (`primaryComponent_smul_bijective`,
  `eq_zero_of_smul_eq_zero_of_mem_primaryComponent`). Longest remaining proof ~35 lines.
* `primeToP`: verdict `api-lemma` (`mem_primeToP := Iff.rfl`). Rule 1: the `Fintype.ofFinite` attribute of
  TateNegHomologyIsoSc replaced by a `[Fintype G]` binder on the `variable` line (statement text unchanged);
  four alternatives were tried and rejected, recorded in the notes.
* Two inherited `respectTransparency` markers annotated `cause: upstream`.

### `port-foundations-l01-1` — FreeTensorHomDualityNaturality (+ LowDegree, retired)
* No retired names (the map's `?` rows for `freeBasis`/`freeDualIso`/`freeTensorHomDuality*` are this module's
  *own* declarations). Deprecated `if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`.
* Tagged: `freeTensorHomDualityEquiv`, `freeTensorHomDualityIso`, `coinvariantsTensorMapEval`.
* 4 `erw` kept (all re-tested as `rw`: "did not find an occurrence" — Mathlib's `Rep.ihom`/`CategoryTheory.ihom`
  must unfold); comments at each site.
* `freeTensorHomDuality_naturality` (73 lines) has the three-questions comment. **This is the one theorem the
  present task had to fix — see §6.**

### `port-profinitecohomology-l01-1` — Abelianization, AdditiveColimitDescent, BilinearColimitDescent, CharacterDual, ClosedSubgroupCofinal, CompactBoundedExponent
* No retired names. Rule 1: `linter.unusedSectionVars` removed from Abelianization → 12 per-declaration
  `omit … in` lines (five cascade rounds).
* Tagged 11 wrappers (`commutatorClosure, mk, lift, abelianizedProjHom, abelianizedProj, abelianizedDiagram,
  abelianizedFiniteQuotientFunctor, toAbelianizedLimit`; `closedSubgroupReindexObj, closedSubgroupReindex,
  closedSubgroupReindexFunctor`) → all 8 `ours` seams of those two modules gone.
* Declared seam: `BilinearColimitDescent::…::bilinDescFun_eq` — the characterisation lemma of a
  `Classical.choice` definition, i.e. the definition's own unfolding point; the `implicit_reducible` tag was
  measured to clear it but rejected as outside the wrapper licence (verdict `api-lemma`, `tried` records the
  measurement).
* `toAbelianizedLimit_injective` (41 lines) → 31 after replacing a 12-line induction with
  `Subgroup.Normal.quotient_commutative_iff_commutator_le`.

### `port-profinitecohomology-l01-2` — ContinuousInfResDiagram, DiscreteContinuousMap, DiscreteHomology (3 of 6; see §2)
* Retired: `fixedRep` → `Rep.quotientToInvariants` (45 sites), `CFT.Foundations.cohomology` →
  `groupCohomology` (commit fefdf4ea5, map row added), `map_hom_congr` → `groupCohomology.map_congr`;
  deprecated `Set.mem_setOf_eq` → `Set.mem_ofPred_eq`, `ContinuousMap.isOpen_setOf_mapsTo` →
  `…isOpen_setOfPred_mapsTo`.
* Rule 1: two scoped `linter.style.longLine` markers removed (they did not even suppress the warning — a style
  linter runs on the enclosing `set_option … in` command); a non-load-bearing
  `respectTransparency false in` on `discreteTopology_shortComplex_homology` deleted.
* Tagged 10 `layerInfRes*` wrappers here, plus — over later sessions — `compatResSymmHom`,
  `compatLinearEquivCohom`, `cochainsMapOfCompatiblePair` (CohomologyGroupIso.lean), `fixedIncl`
  (FiniteLayers.lean) and `conjCoeff` (ChangeOfGroup.lean) **in their landed defining modules**; each tag
  deleted a marker *and* its annotation. `conjCoeff`'s tag also cleared one of ChangeOfGroup's baseline seams.
* One seam left declared: `inf_resToInvariantsHigher_zero` / `resToInvariantsHigher`, verdict `deferred`
  with the measured blocker (InflationRestriction.lean has a dead file-level `Fintype.ofFinite` and **13
  pre-existing declared-but-unannotated** `ours` seams) → `port-profinitecohomology-l01-2-2`.
* Two false blockers were retracted in the record after the reviewer challenged them (sigdiff runs per file;
  `sig_set` strips attribute lines) — an example of the ledger being corrected rather than appended to.

### `port-profinitecohomology-l01-3` — FilteredColimitExact, FunctorLimit, HomologyBarResolutionBridge, HomologyDualityTermIso, HomologyIndIsoBaseNormalForm, HomologyMackeyDeflationBase
* Retired: `fixedRep` → `Rep.quotientToInvariants` (5 sites). Rule 1: two file-level `Fintype.ofFinite`
  attributes removed outright (the `Finite` binders suffice).
* Tagged 10 (`inflatedFunctor, inflatedCocone, IsFunctorLimit, kappaComponent, cochainTrans, cochainSystem,
  kappaCocone, kappa, functorEquivalenceHomologyIso, colimIotaNatTrans`).
* 3 declared seams in FunctorLimit (`exists_kappaComponent_preimage`, `kappa_f_injective`,
  `cochainTrans_comp_kappaComponent`) on the continuous-cochain definitions; three of the five cited
  definitions have since acquired landed `api-lemma` verdicts from other chunks.
* 2 `erw` kept in `diagonalSuccIsoFree_inv_hval` (reason at the site); 1 demoted to `rw`.
* Long proofs 98 / 73 / 66 lines with three-questions comments; the reusable parts are already separate lemmas.

### `port-profinitecohomology-l01-4` — HomologyRestriction, HomologyRestrictionShapiroMidSES, IndAlongEquiv, IndComp, InvLimPrimaryFiniteSylow, LiftHomotopyAcyclic
* No retired names. Rule 1: one file-level `Fintype.ofFinite` removed (not load-bearing).
  Two source `respectTransparency false in` markers were found **not** load-bearing on rc3 and deleted;
  one `.types` marker and one `maxHeartbeats 400000` (perf, measured headroom) kept and annotated.
* Tagged `indEquivRes`, `indEquivResFwd`. §C18: `indEquivRes_hom_mk`'s `change` removed via Mathlib's
  `Rep.mkIso_hom_hom_apply` / `Representation.Equiv.toLinearMap_mk'` — the theorem stopped being a seam at all
  and its annotation was **deleted**; four `have … := rfl` index equations in `exists_stabilising_openNormal`
  replaced by `Subgroup.index_eq_card`.
* 4 `erw` → 1 demoted, 3 kept with the exact `rw` failure at each site.
* Long proofs 47 / 35 lines with three-questions comments.
* Operational finding: seamcheck on `HomologyRestrictionShapiroMidSES` costs ~480 s (leave-one-out over a
  12-element Mathlib load-bearing set); follow-up `port-profinitecohomology-l01-4-1`.

### `port-profinitecohomology-l01-5` — ModuleColimit, NestedInvariants, NormSnake, PadicKrull, PadicUnitAbsorption, ProfiniteQuotientSection
* Retired: `fixedRep` → `Rep.quotientToInvariants`; deprecated `Set.mem_setOf_eq`, `dif_pos`, `dif_neg`.
* Tagged `fixedModuleSystem, normVert, normSnakeInput, cosetDescent` — which let NormSnake drop 3 of its 4
  `respectTransparency` flags and its `maxHeartbeats 800000`.
* `IsDiscrete`: `api-lemma` (`isDiscrete_iff := Iff.rfl`). One declared seam,
  `NormSnake::…::normKerMap_normSESδ`, `cause: upstream`.
* Long proofs: `exists_section_lift_local` (~180!), `exists_section_lift` (99), `exists_limitSection` (91),
  plus two more, all with three-questions comments; the mandated extraction produced
  `isOpenMap_quotientMapOfLE`. **Reviewer item:** the 180-line proof is the longest in the slab — under the
  200-line bar, but it is the one place where "is the construction wrong?" deserves a second opinion.

### `port-profinitecohomology-l01-6` — QuotientCoinvariantsInd, QuotientRelabel, RepForgetExact, RestrictedBarResolution, TateCohomologyZeroCoind, TateLimitExact
* Retired: `fixedRep` → `Rep.quotientToInvariants` (2 sites).
* Tagged 13 + 4 wrappers, several of them **in landed modules** (`TateCohomologyZero.lean`,
  `CompleteResolutionTateBridgeCoind.lean`), which is what the amended rule 2 allows.
* **5 declared `ours` seams**, all in `TateCohomologyZeroCoind` (`coeffInvariantsMap_coindResTrace_eq`,
  `tateCohomologyCoindIso_zero_conj`, `homologyIsoOp_zero_intertwines_homZeroπ`,
  `restrictedTateZeroπ_comp_restrictedTateComplexHomologyIso`, `tateZeroπ_comp_tateCor_zero_aux`) — the slab's
  main block of declared debt. Every load-bearing definition (`corInvariants`, `coindResTrace`,
  `tateCohomologyCoindIso`, `restrictedTateComplex`, `restrictedTateComplexHomologyIso`, `tateCor`,
  `restrictedCor`) has a `deferred` verdict naming `port-profinitecohomology-l01-6-1`
  (`restrictedTateComplex` additionally `port-foundations-tag-pass-2-1`, which also does the rule-1 cleanup
  the tag needs and should be the survivor). None is `difficult`.
* Marker hygiene after the tags: three markers deleted, one `.types` marker **kept** because removing it
  breaks tactic *elaboration* even though the proof term now typechecks at `.implicit` (annotation records
  the two exact errors, `needs: []`).
* 2 `erw` kept, documented; one 64-line proof with the three-questions comment.
* This chunk also made the gate honest twice: `seamcheck` now emits a `SEAMCHECK-DONE` sentinel so a
  data-only module (`RestrictedBarResolution` has no Prop declarations, `checked = 0`) is not confused with a
  killed run.

### `port-profinitecohomology-l01-7` — TateNegOneCounit, TateNegOneShapiro, TateShapiroNegDeltaRHS, TateShapiroNegDesc, UniversalNorms
* Retired: `tateδ` → `TateCohomology.δ`; `CFT.Foundations.tateCohomologyFunctor` → bare
  `tateCohomologyFunctor`; `AddMonoid.IsTorsion` → `IsAddTorsion` (all three map rows added with §C4
  references); rc3 idioms `TensorProduct.induction_on` → `inductionOn`, `dif_*`/`if_*` → `dite_*`/`ite_*`.
* Rule 1: `linter.style.openClassical` + file-level `open scoped Classical` → `open scoped Classical in` per
  declaration; `Fintype.ofFinite` attribute → a named `noncomputable local instance` (named local instances are
  `instanceReducible`, so statements stay defeq-interchangeable).
* Tagged 7 (`qm, padicRange, kerPrimary, kerPrimaryQuotEquiv, tensorPadic_equiv_invLim_padic,
  invLimEquivOfCofinal, rightMulCosetEquiv`), verified load-bearing (removing the six UniversalNorms tags
  brings back 10 seams). `rightTransversalEquiv`, `shapiroCoeff`: `api-lemma`.
* One declared seam: `tateSh_comp_tateNegIsoHomology_delta_square` — the *statement* composes across
  `tateSh` and `tateCohomologyIsoGroupHomology`, so the seam is statement-level; follow-up
  `port-profinitecohomology-l01-7-1`.
* 3 `erw` kept with the `rw` failure recorded at each site. Two rule-7 extractions
  (`exists_primary_multiplier`, `exists_primaryComponent_annihilator`) brought three proofs under/near the
  threshold. **Disclosed statement-adjacent change:** three `omit [Fact (Nat.Prime p)] in` lines added
  (linter-driven, drops genuinely unused instance hypotheses; `port-source` itself uses the device twice in
  the same file). `sigdiff` cannot see these, hence the disclosure.

### `port-profinitecup-l01-1` — ProfiniteCup.ContinuousDelta
* Retired: `CFT.Foundations.les_δ` → `groupCohomology.δ` (map row added; sigdiff needs it).
* The single theorem `cts_delta` was a hidden `ours` seam (`contCochainPost`, `contCochainSubmodule`,
  `IsContinuousCochain`); fixed with two **private** `rfl`-API lemmas in the consumer, because their home
  `ContinuousCochain.lean` had 11 pre-existing hidden seams at that base. Follow-up
  `port-profinitecohomology-contcochain-api` (since largely landed). 58-line proof with the three-questions
  comment; no `erw`, no `change`.

### `port-triviality-l01-1` — Triviality.Basic, IhomInvariants, SubmoduleFreePID
* Retired: cft's functor `(continuousCohomology k H n).obj X` → Mathlib's value-level
  `continuousCohomology n X` (map row added, TechDebt Part I §B/#41144 + §C12);
  `CFT.Foundations.tateCohomology` → bare `tateCohomology`; `push_neg` → `push Not`.
* Tagged 5 (`ihomInvariantsEquiv`, `SubmoduleFreePID.{below,leadGen,leadSupport,leadFamily}`) — here written as
  `@[implicit_reducible]` **on the declaration**, the standard form, after this chunk established that
  `sig_set()` strips leading attributes (earlier chunks used standalone `attribute` lines on the opposite,
  false premise; both forms are in the tree, nothing needs changing, but the reviewer will see both).
* Extraction: `exists_top_index` shared by `leadFamily_linearIndependent` (48) and `leadFamily_span` (96→74).

## 6. The one Lean change made by this finalize task

Running the slab-level seams check with the PR base at `main` (not the chunk merge bases) found **one**
hidden `ours` seam in the slab:

    CFT.Foundations.FreeTensorHomDualityNaturality::freeTensorHomDuality_naturality
      needs ['CFT.Foundations.ihomPrecomp']

It is a *classifier-change* casualty, not a regression: when `port-foundations-l01-1` landed, that theorem
counted as **declared** because its proof contains `change`/`erw`; the 2026-10-01 correction
(`port-profinitecohomology-l01-2-3`) stopped treating `erw`/`change` as declarations, and the chunk's own gate
run never saw it again because the file had stopped being a changed file.

`CFT.Foundations.ihomPrecomp` already had a verdict (`api-lemma`, `port-foundations-l02-1`) whose record said
tagging was the cleaner fix but was blocked by "touching the landed `IhomShortExact.lean` pulls its
pre-existing seams into the gate". That blocker no longer exists (rule 2's inherited-declaration exemption +
`PORT_STANDARD.md` §5: the tag belongs in the defining module even when it already exists here). So:

* `attribute [implicit_reducible] ihomPrecomp` in `CFT/Foundations/IhomShortExact.lean`, with a comment.
  It is a transparent wrapper: `ihomPrecomp i V := (MonoidalClosed.pre i).app V`, one Mathlib term.
* Effect: `freeTensorHomDuality_naturality`'s `needs` no longer contains any `CFT.*` constant
  (it remains an `upstream` failure on `Rep.ihom` / `CategoryTheory.ihom` / `MonoidalClosed.internalHom`);
  slab-level `hidden ours` goes 1 → 0. `IhomShortExact.lean`'s own 3 hidden seams (`ihomShortComplex`) are
  untouched inherited debt on byte-identical theorems.
* Full `lake build` green (3558 jobs); `bash scripts/port-gate.sh` → GATE PASS with the file in the changed
  set (rule 1 OK, 0 warnings, statements preserved, hidden ours 0).
* Ledger: `dashboard/definitions/CFT.Foundations.ihomPrecomp.json` flipped `api-lemma` → `tagged`, keeping the
  earlier `tried` entry and its (now retracted) premise, per rule 3's "the reviewer judges the record".

## 7. Definition ledger (rule 3)

`dashboard/definitions/` holds **330** verdict files (329 before this task's flip; the legacy
`dashboard/definitions.json` dict is frozen at 14 keys and is still read by the gate):

| verdict | count |
|---|---:|
| `tagged` | 302 |
| `deferred` | 16 |
| `api-lemma` | 7 |
| `difficult` | **4** |

Every one of the slab's 6 declared `ours` seams cites a definition with a complete verdict — checked
mechanically (`port_gate_check.py seams … mode attempt` fails otherwise) and by hand:

| declared theorem | definitions | verdict | landing task |
|---|---|---|---|
| `BilinearColimitDescent.bilinDescFun_eq` | `bilinDescFun` | api-lemma | — (Classical.choice definition; tag measured, rejected) |
| `TateCohomologyZeroCoind.coeffInvariantsMap_coindResTrace_eq` | `Foundations.corInvariants`, `Foundations.coindResTrace` | deferred | `port-profinitecohomology-l01-6-1` |
| `TateCohomologyZeroCoind.tateCohomologyCoindIso_zero_conj` | `Foundations.tateCohomologyCoindIso` | deferred | `port-profinitecohomology-l01-6-1` |
| `TateCohomologyZeroCoind.homologyIsoOp_zero_intertwines_homZeroπ` | `Foundations.tateCohomologyCoindIso` | deferred | `port-profinitecohomology-l01-6-1` |
| `TateCohomologyZeroCoind.restrictedTateZeroπ_comp_restrictedTateComplexHomologyIso` | `Foundations.restrictedTateComplex`, `…HomologyIso` | deferred | `port-profinitecohomology-l01-6-1`, `port-foundations-tag-pass-2-1` |
| `TateCohomologyZeroCoind.tateZeroπ_comp_tateCor_zero_aux` | `Foundations.restrictedTateComplex`, `Foundations.tateCor`, `Foundations.restrictedCor` | deferred | `port-profinitecohomology-l01-6-1` |

Both landing tasks exist and are `open` (`port-profinitecohomology-l01-6-1`,
`port-foundations-tag-pass-2-1`); no verdict is hollow and none of the six is `difficult`.

### The 4 `difficult` definitions (the construction-debt roadmap)

None of them is load-bearing for a slab-1 declared seam; all four come from the Foundations payload/tag-pass
work that ran alongside the slab:

1. `CFT.Foundations.barCmpLift` (`port-foundations-p15-payload`) — not a wrapper: a tactic-built
   `ChainComplex.ofHom` over `barCmpFamily` with a downward `liftStepDown` recursion; tagging would expose a
   recursor body.
2. `CFT.Foundations.ihomIndLeftIso` (`port-foundations-tag-pass-1-1`) — a `by classical` hand-built
   `LinearEquiv.ofLinearMap` + `Rep.mkIso`, not a wrapper.
3. `_private.…SubtypeBarComparison.…barCmpDown` (`port-foundations-p15-payload`) — `Nat.rec` with a `.choose`
   step; the only shielding lemma would be the consuming theorem itself.
4. `_private.…SubtypeBarComparison.…barCmpFamily` (`port-foundations-p15-payload`) — `Int.rec` case split at
   the norm seam; neither a tag nor an API lemma applies.

## 8. Retirement-map entries added during slab 1

Each row carries its TechDebt reference; `sigdiff` applies them when comparing to `port-source`.

| removed | replacement | reference |
|---|---|---|
| `fixedRep` | `Rep.quotientToInvariants` | §C4 alias sweep, commit `79319596f` (one row, counts unioned by five chunks) |
| `map_hom_congr` | `groupCohomology.map_congr` | §C8, commit `36717c2c8` (a `?` row, filled in) |
| `Foundations.infResH1` | `groupCohomology.H1InfRes` | §C4 + §7.9 (partially qualified references) |
| `Foundations.tateCohomology` | `tateCohomology` | §C4 (shadowed name; only qualified sites) |
| `CFT.Foundations.tateCohomologyFunctor` | `tateCohomologyFunctor` | §C4 (same) |
| `CFT.Foundations.cohomology` | `groupCohomology` | commit `fefdf4ea5` |
| `les_δ` | `groupCohomology.δ` | §C4 (235 sites) |
| `tateδ` | `TateCohomology.δ` | §C4 |
| `AddMonoid.IsTorsion` | `IsAddTorsion` | Mathlib deprecation (not a CFT retirement; forced by rule 5) |
| `(continuousCohomology k H n).obj` | `continuousCohomology n` | #41144 upstreaming + §C12 (`abbrev`) |

## 9. What the PR reviewer should look at

1. **§6** — the one Lean change made outside the chunks (`ihomPrecomp` tag in a landed Foundations module)
   and the ledger flip that goes with it.
2. **The 5 declared seams in `TateCohomologyZeroCoind`** and their `deferred` verdicts: the fix is known and
   measured, it lands in `port-profinitecohomology-l01-6-1` / `port-foundations-tag-pass-2-1`. Note the two
   tasks both own `restrictedTateComplex`; the second should be the survivor.
3. **`exists_section_lift_local`** (ProfiniteQuotientSection, ~180 lines) — the slab's longest proof.
4. **The 12 surviving `erw`** (FreeTensorHomDualityNaturality 5 sites / 4 proof locations, HomologyBarResolutionBridge 2,
   TateCohomologyZeroCoind 2, UniversalNorms 3): each has a comment with the `rw` failure; all are Mathlib
   presentation mismatches.
5. **Disclosed non-sigdiff-visible statement-adjacent edits:** the `omit … in` lines
   (UniversalNorms ×3, ReciprocityLayerTransport ×4, Abelianization ×12, ProfiniteQuotientSection, Triviality,
   Cup/DiagonalBasis ×2) — each drops an unused (mostly instance) binder that a linter flagged; the port
   standard's zero-warning rule forces them and `port-source` uses the same device.
6. **Tooling changed by the slab** (small, all in the gate's favour): `port_gate_check.py`
   (sorry-warning quoting, `sig_set` attribute stripping, `declares()` exemption for a homonym-declaring
   module, per-definition ledger loading), `seamcheck.py` (marker attachment, `erw`/`change` no longer imply
   declared, `SEAMCHECK-DONE` sentinel), plus the checker self-tests the gate now runs.
7. **Two spellings of the tag** (`@[implicit_reducible]` on the declaration vs a standalone
   `attribute [implicit_reducible] f` line after it) coexist in the tree, an artefact of a false premise about
   `sigdiff` that was corrected mid-slab. Harmless; a future sweep could normalise to the first form.

## 10. Reproduction

```bash
lake build                                     # Build completed successfully (3558 jobs)
bash scripts/port-gate.sh                      # GATE PASS
python3 dashboard/tools/seamcheck.py --repo . --jobs 8 --timeout 3600 \
        --out .lake/slab-01-seams.json $(cat .lake/slab01-modules.txt)
python3 dashboard/tools/seam_report.py --mathlib /tmp/seams/check_mathlib_broad.json \
        --tree slab=.lake/slab-01-seams-final.json --repo slab=.
PORT_GATE_BASE=$(git rev-parse main) python3 scripts/port_gate_check.py seams \
        .lake/slab-01-seams-final.json <the 63 slab files> CFT/Foundations/IhomShortExact.lean
```

(The two modules of §2 that were deliberately not ported appear in a full-list seamcheck run as
`unmeasured` script errors — they have no files. Drop them from the module list, as the gate does, or the
unmeasured check fires.)

## 6. Re-measurement with the corrected checker (2026-09-30, operator)

Edison asked for a re-measurement of slabs 1–2 after `1c3c639f7` fixed the seam checker (private and `_eq_` theorems
were skipped; `ours` is now classified by the declaring module). Slab 2 is measured by its own finalize with the
corrected checker; slab 1 was re-run at `e1db6f439` on the 64 modules of §1 (`--cache none`, 24 jobs, 15 min):
**486 theorems** (451 above: +35 private theorems), **hidden `ours` 3** (0 above) in the slab's own material —
`FunctorLimit::exists_modTrans_eq_zero` (needs `CofilteredSystem.inflTrans`), `UniversalNorms::adicEvalZMod_compat`
and `::padicToQuot_compat` (private; need `adicEvalZMod` / `padicToQuot`) — **declared `ours` 2** (6 above: four
markers' needs are now classified upstream/convention; the markers and their annotations stay). IhomShortExact's 3
inherited hidden ours are unchanged and exempt. Against current `main` the gate charges 0 (inherited baseline), so the
fix is a task: `tasks/port-slab-01-remeasure.yaml`. Data: `tasks/sources/slab-01-remeasure.json`;
`dashboard/slabs/slab-01.json` → `remeasured`.
