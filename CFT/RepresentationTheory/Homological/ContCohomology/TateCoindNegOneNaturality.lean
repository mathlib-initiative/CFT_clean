/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneShapiroConj

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneCounitConj


/-!
# Degree-`(-1)` `mapQ` conjugation of the Tate–Shapiro / coind isomorphism

blueprint.tex `foundations:restr-complete` (Lemma 1.19), `foundations:tate-cor-res`
(Prop. 1.20).

This module assembles the degree-`(-1)` concrete `Submodule.mapQ` description of
the *forward* (`.hom`) direction of the Tate–Shapiro / resolution-independence
isomorphism

  `TateCohomology.tateCohomologyCoindIso B (-1) :`
  `    tateCohomology (Rep.coind H.subtype B) (-1) ≅ tateCohomology B (-1)`

conjugated through the modified-homology presentation
`modifiedHomologyZeroIsoTateNegOne`.

The three degree-`(-1)` factors were pinned by the two prerequisite siblings:

* the two Hom-complex bridge presentations
  (`modifiedHomologyZeroIsoTateNegOne_comp_homologyMap` /
  `…_coind`, in `CompleteResolutionTateBridge{,Coind}NegOne.lean`), which relate the
  abstract `modifiedHomologyZeroIsoTateNegOne` presentations to the concrete
  Hom-complex presentations `modifiedHomologyZeroIsoComplete{Standard,Restricted}HomNegOne`;
* the middle `homologyIsoOp.hom` factor
  (`cosetSumModHomZero_eq_homologyIsoOp_hom_conj`, `TateNegOneCounitConj.lean`),
  which identifies the abstract transport factor conjugated through the two Hom
  presentations with the concrete coset-sum quotient map `cosetSumModHomZero B`.

Since `tateCohomologyCoindIso B (-1)` is *by definition* the threefold `Iso`
composite `C ≪≫ O ≪≫ S.symm` (coind Hom bridge, `homologyIsoOp`, standard Hom
bridge), substituting the three factor identities collapses the conjugated `.hom`
to `ModuleCat.ofHom (cosetSumModHomZero B)`, and `cosetSumModHomZero B` is *by
definition* the `Submodule.mapQ` of the coset-sum norm-kernel map
`cosetSumNormKer B` with the augmentation side condition
`cosetSumNormKer_augmentation_le B`.

## Nodes

* `tateCohomologyCoindIso_negOne_conj` — the parent deliverable: the conjugated
  `.hom` form equals `ModuleCat.ofHom (cosetSumModHomZero B)`, i.e. the
  `Submodule.mapQ` induced by `cosetSumNormKer B`.
-/

@[expose] public section

open CategoryTheory Opposite
open TateCohomology

namespace ContinuousCohomology

universe u

variable {k : Type u} {G : Type u} [CommRing k] [Group G] [Finite G]
variable {H : Subgroup G} [Finite ↥H]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateNegOneShapiroConj.lean`).
noncomputable local instance instFintypeOfFiniteCoindNegOneNat (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

/-- **Generic `Iso`-algebra behind `tateCohomologyCoindIso_negOne_conj`** (the `.hom` twin of
`iso_conj_cancel_aux` in `TateNegOneShapiroConj.lean`): if `tc = cc ≪≫ oo ≪≫ ss⁻¹`,
`m1 ≪≫ ss = e1` and `mc ≪≫ cc = e2`, then `mc ≪≫ tc ≪≫ m1⁻¹ = e2 ≪≫ oo ≪≫ e1⁻¹`.  Stated on
abstract isos so that no `reshape`/`homologyFunctor.obj` seam blocks the `simp` normalisation;
the consumer instantiates it at the concrete isos. -/
private lemma iso_conj_cancel_hom_aux {P Q R T U V : ModuleCat.{u} k}
    (m1 : P ≅ Q) (mc : V ≅ R) (cc : R ≅ T) (oo : T ≅ U) (ss : Q ≅ U)
    (e1 : P ≅ U) (e2 : V ≅ T) (tc : R ≅ Q)
    (htc : tc = cc ≪≫ oo ≪≫ ss.symm) (he1 : m1 ≪≫ ss = e1) (he2 : mc ≪≫ cc = e2) :
    mc ≪≫ tc ≪≫ m1.symm = e2 ≪≫ oo ≪≫ e1.symm := by
  subst htc he1 he2
  simp only [Iso.trans_symm, Iso.trans_assoc]

-- The statement's `cosetSumNormKer` needs `DecidableEq` on `G` and `↥H`; the source opened
-- `Classical` file-wide (with the `openClassical` linter switched off), here it is scoped to the
-- one declaration.
open scoped Classical in
/-- **Degree-`(-1)` Tate–Shapiro/coind bridge lemma (conjugated `.hom` `mapQ` form).**

The Shapiro / resolution-independence isomorphism `tateCohomologyCoindIso B (-1)`,
read in the *forward* (`.hom`) direction and conjugated through the
modified-homology presentation `modifiedHomologyZeroIsoTateNegOne`, is the
`Submodule.mapQ` on the norm-kernel / augmentation quotients induced by the
concrete coset-sum (trace) norm-kernel map `cosetSumNormKer B`
(`= cosetSumModHomZero B`).

Assembled from the three degree-`(-1)` factor identities: the two Hom-complex
bridge presentations (`modifiedHomologyZeroIsoTateNegOne_comp_homologyMap` and
`…_coind`) and the middle-factor identification
`cosetSumModHomZero_eq_homologyIsoOp_hom_conj`.

-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-cor-res (Prop. 1.20) -/
theorem tateCohomologyCoindIso_negOne_conj (B : Rep k ↥H) :
    (modifiedHomologyZeroIsoTateNegOne
          (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom ≫
        (tateCohomologyCoindIso B (-1)).hom ≫
        (modifiedHomologyZeroIsoTateNegOne B).inv =
      ModuleCat.ofHom (Submodule.mapQ
        ((Representation.Coinvariants.ker (Rep.coind H.subtype B).ρ).comap
          (normKer (Rep.coind H.subtype B)).subtype)
        ((Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype)
        (cosetSumNormKer B)
        (cosetSumNormKer_augmentation_le B)) := by
  let : DecidableEq G := Classical.decEq G
  -- Fold in the two chain-bridge homology isos in the `homologyMapIso` shape.
  set S := HomologicalComplex.homologyMapIso (tateComplexStandardHomIso B) (-1) with hS
  set C := HomologicalComplex.homologyMapIso (tateComplexCoindHomIso B) (-1) with hC
  set O := CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
    (completeStandardResolutionRestricted (k := k) H) (completeStandardResolution k ↥H) (-1)
    with hO
  -- The two presentation identities (as `Iso` equalities).
  have hiso1 : modifiedHomologyZeroIsoTateNegOne B ≪≫ S
      = modifiedHomologyZeroIsoCompleteStandardHomNegOne B :=
    Iso.ext (modifiedHomologyZeroIsoTateNegOne_comp_homologyMap B)
  have hiso2 : (modifiedHomologyZeroIsoTateNegOne
        (Rep.coind H.subtype B : Rep.{u, u, u} k G)) ≪≫ C
      = modifiedHomologyZeroIsoCompleteRestrictedHomNegOne B :=
    Iso.ext (modifiedHomologyZeroIsoTateNegOne_comp_homologyMap_coind B)
  -- `tateCohomologyCoindIso B (-1)` is *by definition* `C ≪≫ O ≪≫ S.symm` (the definition is
  -- `@[implicit_reducible]`; the residual defeq is Mathlib's `tateCohomology`/`homologyMapIso`
  -- object frame — `ext1; rw [tateCohomologyCoindIso_hom_factors]; simp [Iso.trans_hom]` stalls
  -- on it, so this is an `upstream` seam, see `dashboard/annotations.json`).
  have htCCI : tateCohomologyCoindIso B (-1) = C ≪≫ O ≪≫ S.symm := by
    rw [hC, hO, hS]; rfl
  -- The middle-factor identification (coset-sum direction, `.hom` of `homologyIsoOp`).
  have hmid := cosetSumModHomZero_eq_homologyIsoOp_hom_conj (H := H) B
  rw [← hO] at hmid
  have hΦ := iso_conj_cancel_hom_aux (modifiedHomologyZeroIsoTateNegOne B)
    (modifiedHomologyZeroIsoTateNegOne (Rep.coind H.subtype B : Rep.{u, u, u} k G)) C O S
    (modifiedHomologyZeroIsoCompleteStandardHomNegOne B)
    (modifiedHomologyZeroIsoCompleteRestrictedHomNegOne B)
    (tateCohomologyCoindIso B (-1)) htCCI hiso1 hiso2
  have heq := congrArg Iso.hom hΦ
  simp only [Iso.trans_hom, Iso.symm_hom] at heq
  rw [heq]
  exact hmid.symm

end ContinuousCohomology
