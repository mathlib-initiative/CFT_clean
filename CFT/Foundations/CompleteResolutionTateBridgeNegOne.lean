/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-1-3): its
-- modifiedHomologyZeroIsoCompleteStandardHomNegOne is consumed with a bound
-- [Fintype] by CompleteResolutionTateBridgeCoindNegOne (-> ProfiniteCohomology);
-- kept [Fintype] per operator STANDING generalization (commit 2343add70).
import CFT.Foundations.CompleteResolutionTateBridge
import CFT.ProfiniteCohomology.ModifiedHomologyZero

/-!
# Foundations: degree-`(-1)` module presentation of the standard Hom bridge

blueprint.tex `foundations:tate-def` (Def. 1.11).

This module supplies the **degree-`(-1)` module presentation** of the standard
Hom-complex bridge `tateComplexStandardHomIso`
(`CFT/Foundations/CompleteResolutionTateBridge.lean`),

  `tateComplex B ≅ Hom_H(Q.complex.op, B)`  where `Q = completeStandardResolution k H`,

against the concrete modified-homology presentation
`Ĥ₀(H, B) = normKer B / (I_H B ∩ normKer B)`
(`CFT/ProfiniteCohomology/ModifiedHomologyZero.lean`).

Concretely, the degree-`(-1)` outer factor

  `(modifiedHomologyZeroIsoTateNegOne B).hom`
  `  ≫ (homologyFunctor (-1)).mapIso (tateComplexStandardHomIso B)).hom`

is identified with the concrete iso
`modifiedHomologyZeroIsoCompleteStandardHomNegOne B` from `Ĥ₀(H, B)` to the
degree-`(-1)` left-homology / `Submodule`-quotient presentation of
`(completeStandardHomComplex B).homology (-1)`.

The four-square homology plumbing mirrors `tateNegOne_coeffMap_conj`
(`CFT/ProfiniteCohomology/TateNegOneCoeffNaturality.lean`), except the "map" here
is the chain **isomorphism** `tateComplexStandardHomIso B` itself rather than a
coefficient map, so the whole degree-`(-1)` short complex of
`completeStandardHomComplex B` is transported onto the Tate side's
`normShortComplex B` and no new short-complex-level content is needed beyond the
reuse of `tateComplexScNegOneIso` and the naturality of `homologyIsoSc'`.

## Nodes

* `completeStandardHomScNegOneIso` — the degree `-2 → -1 → 0` short complex of
  `completeStandardHomComplex B`, transported through `tateComplexStandardHomIso`
  and `tateComplexScNegOneIso`, is isomorphic to `normShortComplex B`.
* `modifiedHomologyZeroIsoCompleteStandardHomNegOne` — the concrete iso
  `Ĥ₀(H, B) ≅ (completeStandardHomComplex B).homology (-1)`.
* `modifiedHomologyZeroIsoTateNegOne_comp_homologyMap` — the degree-`(-1)`
  presentation identity (the deliverable).
  -- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`(-1)` Hom bridge
-/

open CategoryTheory
open CFT.ProfiniteCohomology

namespace CFT.Foundations

universe u

variable {k : Type u} [CommRing k] {H : Type u} [Group H] [Fintype H] [DecidableEq H]

/-- **Degree-`(-1)` short complex of the standard Hom-complex, on the norm slice.**
The degree `-2 → -1 → 0` short complex of `completeStandardHomComplex B`,
transported through the chain isomorphism `tateComplexStandardHomIso B` onto the
Tate side and then through `tateComplexScNegOneIso B`, is isomorphic to the norm
short complex `normShortComplex B` (whose homology is
`Ĥ₀(H, B) = {}_{N_H}B / I_H B`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`(-1)` Hom short complex
noncomputable def completeStandardHomScNegOneIso (B : Rep k H) :
    (completeStandardHomComplex B).sc' (-2) (-1) 0 ≅ normShortComplex B :=
  ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
        (-2) (-1) 0).mapIso (tateComplexStandardHomIso B)).symm ≪≫
    tateComplexScNegOneIso B

/-- **Concrete degree-`(-1)` presentation of the standard Hom-complex homology.**
The modified homology `Ĥ₀(H, B) = normKer B / (I_H B ∩ normKer B)` is isomorphic
to the degree-`(-1)` homology of the standard Hom-complex
`Hom_H(Q.complex.op, B)`, via the same left-homology / `homologyIsoSc'` plumbing
that presents `modifiedHomologyZeroIsoTateNegOne`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`(-1)` Hom presentation
@[implicit_reducible]
noncomputable def modifiedHomologyZeroIsoCompleteStandardHomNegOne (B : Rep k H) :
    modifiedHomologyZero B ≅ (completeStandardHomComplex B).homology (-1) :=
  modifiedHomologyZeroIsoNormShortComplexH B ≪≫
    (normShortComplex B).moduleCatHomologyIso.symm ≪≫
      (ShortComplex.homologyMapIso (completeStandardHomScNegOneIso B)).symm ≪≫
        ((completeStandardHomComplex B).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).symm

/-- **Degree-`(-1)` module presentation of the standard Hom bridge.**  The
degree-`(-1)` outer factor of the standard Hom-complex bridge
`tateComplexStandardHomIso B` — namely
`(modifiedHomologyZeroIsoTateNegOne B).hom` postcomposed with the induced map on
degree-`(-1)` homology — equals the concrete iso
`modifiedHomologyZeroIsoCompleteStandardHomNegOne B` from
`Ĥ₀(H, B) = normKer B / (I_H B ∩ normKer B)` to the degree-`(-1)` homology of
`Hom_H(Q.complex.op, B)`.

The proof mirrors `tateNegOne_coeffMap_conj`: reduce the induced homology map to
the degree `-2 → -1 → 0` short complex via `homologyIsoSc'` naturality, then use
that `ShortComplex.homologyMapIso` is functorial and that
`completeStandardHomScNegOneIso` is built from exactly the transported Tate short
complex. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`(-1)` presentation identity
theorem modifiedHomologyZeroIsoTateNegOne_comp_homologyMap (B : Rep k H) :
    (modifiedHomologyZeroIsoTateNegOne B).hom ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) (-1)).mapIso
            (tateComplexStandardHomIso B)).hom =
      (modifiedHomologyZeroIsoCompleteStandardHomNegOne B).hom := by
  set F := (tateComplexStandardHomIso B).hom with hF
  have hprev : (ComplexShape.up ℤ).prev (-1) = -2 := by simp
  have hnext : (ComplexShape.up ℤ).next (-1) = 0 := by simp
  set Fsc := (HomologicalComplex.shortComplexFunctor' (ModuleCat k)
    (ComplexShape.up ℤ) (-2) (-1) 0).map F with hFsc
  -- The induced homology map, in `homologyMap` form.
  have hmap : ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) (-1)).mapIso
        (tateComplexStandardHomIso B)).hom = HomologicalComplex.homologyMap F (-1) := rfl
  rw [hmap]
  -- Naturality of `homologyIsoSc'` (the `sq1` square of `tateNegOne_coeffMap_conj`).
  have sq1 : HomologicalComplex.homologyMap F (-1) ≫
        ((completeStandardHomComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).hom
      = ((tateComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).hom ≫
        ShortComplex.homologyMap Fsc := by
    exact (HomologicalComplex.homologyFunctorIso' (ModuleCat k) (ComplexShape.up ℤ) (-2) (-1) 0
      hprev hnext).hom.naturality F
  -- Rearranged form: `IsoSc'(tate).inv ≫ homologyMap F = homologyMap Fsc ≫ IsoSc'(homStd).inv`.
  -- Derived from `sq1` purely in term mode (Iso cancellation), so the `rw` motive
  -- never has to re-elaborate the `completeStandardHomComplex` shape defeq.
  have h1 : HomologicalComplex.homologyMap F (-1)
      = (((tateComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).hom ≫
          ShortComplex.homologyMap Fsc) ≫
        ((completeStandardHomComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).inv :=
    (Iso.eq_comp_inv _).2 sq1
  have sq1' : ((tateComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).inv ≫
        HomologicalComplex.homologyMap F (-1)
      = ShortComplex.homologyMap Fsc ≫
        ((completeStandardHomComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).inv :=
    (Iso.inv_comp_eq _).2 (h1.trans (Category.assoc _ _ _))
  -- The short-complex-level identity feeding the presentation.
  have hsc : (ShortComplex.homologyMapIso (tateComplexScNegOneIso B)).inv ≫
        ShortComplex.homologyMap Fsc
      = (ShortComplex.homologyMapIso (completeStandardHomScNegOneIso B)).inv := by
    rw [completeStandardHomScNegOneIso]
    simp only [ShortComplex.homologyMapIso_inv, Iso.trans_inv,
      Iso.symm_inv, Functor.mapIso_hom, ← ShortComplex.homologyMap_comp]
    rfl
  -- The seam identity on the last two factors (term-mode `calc`, so the up/down
  -- shape defeq of `completeStandardHomComplex` is handled without a fragile `rw`
  -- motive).
  have tail_eq :
      (ShortComplex.homologyMapIso (tateComplexScNegOneIso B)).inv ≫
        ((tateComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).inv ≫
          HomologicalComplex.homologyMap F (-1)
      = (ShortComplex.homologyMapIso (completeStandardHomScNegOneIso B)).inv ≫
        ((completeStandardHomComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).inv :=
    calc (ShortComplex.homologyMapIso (tateComplexScNegOneIso B)).inv ≫
            ((tateComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).inv ≫
              HomologicalComplex.homologyMap F (-1)
        = (ShortComplex.homologyMapIso (tateComplexScNegOneIso B)).inv ≫
            ShortComplex.homologyMap Fsc ≫
              ((completeStandardHomComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).inv :=
          congrArg (fun y => (ShortComplex.homologyMapIso (tateComplexScNegOneIso B)).inv ≫ y) sq1'
      _ = ((ShortComplex.homologyMapIso (tateComplexScNegOneIso B)).inv ≫
            ShortComplex.homologyMap Fsc) ≫
              ((completeStandardHomComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).inv :=
          (Category.assoc _ _ _).symm
      _ = (ShortComplex.homologyMapIso (completeStandardHomScNegOneIso B)).inv ≫
              ((completeStandardHomComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).inv :=
          congrArg (fun y => y ≫
            ((completeStandardHomComplex B).homologyIsoSc' (-2) (-1) 0 hprev hnext).inv) hsc
  -- Normalise both presentation isos to right-nested composites, then close by
  -- `congrArg` on the shared prefix (defeq handles the `homologyIsoSc'` proofs).
  simp only [modifiedHomologyZeroIsoTateNegOne, modifiedHomologyZeroIsoCompleteStandardHomNegOne,
    Iso.trans_hom, Iso.symm_hom]
  exact congrArg (fun x => (modifiedHomologyZeroIsoNormShortComplexH B).hom ≫
    (normShortComplex B).moduleCatHomologyIso.inv ≫ x) tail_eq

/-- The `k`-linear singleton evaluation `((Fin 0 → H) →₀ B) ≃ₗ[k] B`.  Since
`Fin 0 → H` is a singleton (`Fin 0` is empty), a finitely-supported function on
it is determined by its unique value.  Assembled from `Finsupp.linearEquivFunOnFinite`
and `LinearEquiv.funUnique`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`(-1)` singleton evaluation
@[implicit_reducible]
noncomputable def finsuppFinZeroEquiv (B : Rep k H) :
    ((Fin 0 → H) →₀ B) ≃ₗ[k] B :=
  Finsupp.linearEquivFunOnFinite k B (Fin 0 → H) ≪≫ₗ LinearEquiv.funUnique (Fin 0 → H) k B

/-- **Degree-`(-1)` evaluation equivalence (linear form).**  The `k`-module of
`H`-equivariant maps out of the degree-`(-1)` object
`X₋₁ = (completeStandardComplex k H).X (-1) = (dualStandardComplex k H).X 0`
into `B` is `k`-linearly equivalent to `B`.  This is the degree-`(-1)` analog of
`standardHomEvalZeroEquiv`, assembled from the degreewise Tate duality
equivalence `dualHomChainsXEquiv B 0` and the singleton evaluation
`finsuppFinZeroEquiv`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`(-1)` evaluation
@[implicit_reducible]
noncomputable def standardHomEvalNegOneEquiv (B : Rep k H) :
    ((completeStandardComplex k H).X (-1) ⟶ B) ≃ₗ[k] B :=
  dualHomChainsXEquiv B 0 ≪≫ₗ finsuppFinZeroEquiv B

/-- The forward evaluation equivalence on a map `φ` is the value at the unique
point of the transposed Hom-chain `dualHomChainsXEquiv B 0 φ`. -/
lemma standardHomEvalNegOneEquiv_apply (B : Rep k H)
    (φ : (completeStandardComplex k H).X (-1) ⟶ B) :
    standardHomEvalNegOneEquiv B φ = dualHomChainsXEquiv B 0 φ default := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse evaluation equivalence on `b : B` is the inverse Tate duality
equivalence applied to the `Finsupp.single` generator at the unique point. -/
lemma standardHomEvalNegOneEquiv_symm_apply (B : Rep k H) (b : B) :
    (standardHomEvalNegOneEquiv B).symm b
      = (dualHomChainsXEquiv B 0).symm (Finsupp.single default b) := by
  simp only [standardHomEvalNegOneEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  congr 1
  apply Finsupp.ext
  intro x
  obtain rfl : x = default := Subsingleton.elim _ _
  simp [finsuppFinZeroEquiv]

/-- **Degree-`(-1)` evaluation isomorphism** `Hom_H(X₋₁, B) ≅ B` as a `ModuleCat k`
isomorphism, where `X₋₁ = (completeStandardComplex k H).X (-1)`.  The degree-`(-1)`
analog of `standardHomEvalZeroIso`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`(-1)` evaluation iso
@[implicit_reducible]
noncomputable def standardHomEvalNegOneIso (B : Rep k H) :
    ((linearYoneda k (Rep k H)).obj B).obj
        (Opposite.op ((completeStandardComplex k H).X (-1))) ≅ ModuleCat.of k B.V :=
  (standardHomEvalNegOneEquiv B).toModuleIso

@[simp] lemma standardHomEvalNegOneIso_hom_apply (B : Rep k H)
    (φ : ((linearYoneda k (Rep k H)).obj B).obj
        (Opposite.op ((completeStandardComplex k H).X (-1)))) :
    (ModuleCat.Hom.hom (standardHomEvalNegOneIso B).hom) φ
      = dualHomChainsXEquiv B 0 φ default := rfl

@[simp] lemma standardHomEvalNegOneIso_inv_apply (B : Rep k H) (b : B) :
    (ModuleCat.Hom.hom (standardHomEvalNegOneIso B).inv) b
      = (dualHomChainsXEquiv B 0).symm (Finsupp.single default b) :=
  standardHomEvalNegOneEquiv_symm_apply B b

end CFT.Foundations
