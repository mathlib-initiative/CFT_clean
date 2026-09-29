/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TateCohomologyZero
import CFT.ProfiniteCohomology.TateCohomologyZeroNat
import CFT.Foundations.TateChangeOfGroup
import CFT.Foundations.Shapiro
import CFT.Foundations.CompleteResolutionTateBridge
import CFT.Foundations.CompleteResolutionTateBridgeCoind
import CFT.Foundations.SubtypeBarComparison

/-!
# Degree-0 Tate–Shapiro conjugation bridge (coinduced norm compatibility)

This module supplies the degree-`0` norm-compatibility helper for the
Tate–Shapiro conjugation bridge of `Foundations.tateCohomologyCoindIso` in the
invariants-quotient presentation `tateCohomologyZeroIso`.

For `k G : Type u`, `[CommRing k] [Group G] [Finite G]`, a subgroup
`H : Subgroup G` `[Finite ↥H]`, and `B : Rep k ↥H`, the evaluation-at-`1` map
`Foundations.shEval1 H B : (Rep.coind H.subtype B).ρ.invariants →ₗ B.ρ.invariants`
carries the coinduced norm submodule `N_G (Ind^H_G B)` into the norm submodule
`N_H B`.  This is the "norm of a coinduced module is the coset norm" fact: the
coinduced norm `N_G f` evaluated at `1` is `∑_{g∈G} f(g)`, which by the coset
decomposition `G = ⊔_q H · corRep q` equals `N_H (∑_q f (corRep q))`.

## Nodes

* `shEval1_norm_le` — `shEval1 H B` carries `normSubmodule (Rep.coind H.subtype B)`
  into `normSubmodule B` (mirrors `compatibleInvariantsMap_norm_le`).
* `tateCohomologyCoindIso_zero_conj` — the degree-`0` conjugation identity for the
  Tate–Shapiro bridge.
* `tateZeroπ_comp_tateCohomologyCoindIso` — the degree-`0` `tateZeroπ`-form of the
  Tate–Shapiro isomorphism (evaluation-at-`1` map `shEval1 H B`).
  -- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:tate-cor-res (Prop. 1.20)
-/

open CategoryTheory Rep Representation
open CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u


/-- `Fintype` from `Finite` for the finite groups of this file.  The statements below are
those of Mathlib's Tate API, which binds `[Fintype _]`, while this file binds `[Finite _]`;
this file-local instance pins `Fintype.ofFinite` as the adapter.  It replaces the blanket
`attribute [local instance] Fintype.ofFinite` this module carried upstream (PORT_STANDARD
rule 1), and follows the pattern of `CFT/Foundations/CompleteResolutionRestrictedLift.lean`
and `CFT/Foundations/FiniteRepZeroModelTate.lean`. -/
noncomputable local instance instFintypeOfFiniteGroupTateZeroCoind
    {X : Type u} [Group X] [Finite X] : Fintype X :=
  Fintype.ofFinite X

/-!
## Degree-0 module presentation of the standard Hom bridge

The degree-`0` analogue of
`CFT.Foundations.modifiedHomologyZeroIsoTateNegOne_comp_homologyMap`
(`CFT/Foundations/CompleteResolutionTateBridgeNegOne.lean`), for the *standard*
Hom-complex bridge `tateComplexStandardHomIso` at degree `0`.  This is sub-step
(b) of the coind grandchild: it pins down the degree-`0` homology map of
`(homologyFunctor 0).mapIso (tateComplexStandardHomIso B)`, conjugated through the
invariants-quotient presentation `tateCohomologyZeroIso B` (`Bᴴ/N_H B`), as the
concrete presentation iso
`tateCohomologyZeroIsoCompleteStandardHom B` from `Bᴴ/N_H B` to the degree-`0`
homology of `Hom_H(completeStandardResolution k H, B)`.  Because
`tateComplexStandardHomIso` is a chain **isomorphism** (same group `H`, same
coefficient `B`, two resolutions), the induced degree-`0` homology map is itself
an iso; the concrete iso is assembled from exactly the same left-homology /
`homologyIsoSc'` plumbing that presents `tateCohomologyZeroIso`, with the Tate
degree-`0` short complex replaced by the transported standard Hom-complex short
complex.
-/

section StandardBridge

variable {k : Type u} [CommRing k] {H : Type u} [Group H] [Finite H] [DecidableEq H]

/-- **Degree-`0` short complex of the standard Hom-complex, on the norm slice.**
The degree `-1 → 0 → 1` short complex of `completeStandardHomComplex B`,
transported through the chain isomorphism `tateComplexStandardHomIso B` onto the
Tate side and then through `tateComplexScZeroIso B`, is isomorphic to the
degree-`0` norm short complex `normShortComplexZero B` (whose homology is
`Ĥ⁰(H, B) = Bᴴ / N_H B`).  Degree-`0` analogue of
`CFT.Foundations.completeStandardHomScNegOneIso`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`0` Hom short complex
noncomputable def completeStandardHomScZeroIso (B : Rep k H) :
    (completeStandardHomComplex B).sc' (-1) 0 1 ≅ normShortComplexZero B :=
  ((HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
        (-1) 0 1).mapIso (tateComplexStandardHomIso B)).symm ≪≫
    tateComplexScZeroIso B

/-- **Concrete degree-`0` presentation of the standard Hom-complex homology.**
The Tate degree-`0` quotient `Bᴴ / N_H B` is isomorphic to the degree-`0`
homology of the standard Hom-complex `Hom_H(completeStandardResolution k H, B)`,
via the same left-homology / `homologyIsoSc'` plumbing that presents
`tateCohomologyZeroIso` (this is exactly `(tateCohomologyZeroIso _).inv` with the
Tate degree-`0` short complex replaced by the transported standard Hom short
complex `completeStandardHomScZeroIso`).  Degree-`0` analogue of
`CFT.Foundations.modifiedHomologyZeroIsoCompleteStandardHomNegOne`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`0` Hom presentation
noncomputable def tateCohomologyZeroIsoCompleteStandardHom (B : Rep k H) :
    ModuleCat.of k (B.ρ.invariants ⧸ normSubmodule B) ≅
      (completeStandardHomComplex B).homology 0 :=
  (Submodule.Quotient.equiv (normSubmodule B)
      (LinearMap.range (normShortComplexZero B).moduleCatToCycles)
      (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ B))
      (normSubmodule_map_ofEq B)).symm.toModuleIso.symm ≪≫
    (normShortComplexZero B).moduleCatHomologyIso.symm ≪≫
      (ShortComplex.homologyMapIso (completeStandardHomScZeroIso B)).symm ≪≫
        ((completeStandardHomComplex B).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).symm
attribute [implicit_reducible] tateCohomologyZeroIsoCompleteStandardHom


/-- **Degree-`0` module presentation of the standard Hom bridge (sub-step (b)).**
The degree-`0` component of the standard Hom-complex bridge
`tateComplexStandardHomIso B`, conjugated through the invariants-quotient
presentation `tateCohomologyZeroIso B` (i.e. precomposed by `(tateCohomologyZeroIso
B).inv : Bᴴ/N_H B → Ĥ⁰(H,B)`), equals the concrete presentation iso
`tateCohomologyZeroIsoCompleteStandardHom B` from `Bᴴ/N_H B` to the degree-`0`
homology of `Hom_H(completeStandardResolution k H, B)`.

Degree-`0` mirror of
`CFT.Foundations.modifiedHomologyZeroIsoTateNegOne_comp_homologyMap`: reduce the
induced homology map to the degree `-1 → 0 → 1` short complex via `homologyIsoSc'`
naturality, then use functoriality of `ShortComplex.homologyMapIso` and that
`completeStandardHomScZeroIso` is built from exactly the transported Tate short
complex. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-`0` presentation identity
-- Length (67 lines, PORT_STANDARD rule 7).  Necessary? Yes in substance: both sides are
-- four-factor presentations (`homologyIsoSc'`, `homologyMapIso`, `moduleCatHomologyIso`,
-- `Submodule.Quotient.equiv`) and the proof is one naturality square per factor, so the line
-- count is the number of factors, not slack.  A general lemma to extract?  Yes — "transport a
-- `homologyMap` through `homologyIsoSc'` and `homologyMapIso`" is the reusable step, and it is
-- duplicated by the degree `-1` mirror
-- `Foundations.modifiedHomologyZeroIsoTateNegOne_comp_homologyMap`;
-- it belongs beside `homologyIsoSc'`/`normShortComplexZero` (landed Foundations/TateCohomologyZero
-- material), so it is filed with tasks/port-profinitecohomology-l01-6-1.yaml rather than duplicated
-- here.  Strategy suboptimal or circular?  Neither: every step is a named naturality/functoriality
-- lemma (no defeq ladder), and nothing here refers to the theorem's own conclusion.
theorem tateCohomologyZeroIso_inv_comp_homologyMap (B : Rep k H) :
    (tateCohomologyZeroIso B).inv ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).mapIso
            (tateComplexStandardHomIso B)).hom =
      (tateCohomologyZeroIsoCompleteStandardHom B).hom := by
  set F := (tateComplexStandardHomIso B).hom with hF
  have hprev : (ComplexShape.up ℤ).prev 0 = -1 := by simp
  have hnext : (ComplexShape.up ℤ).next 0 = 1 := by simp
  set Fsc := (HomologicalComplex.shortComplexFunctor' (ModuleCat k)
    (ComplexShape.up ℤ) (-1) 0 1).map F with hFsc
  have hmap : ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).mapIso
        (tateComplexStandardHomIso B)).hom = HomologicalComplex.homologyMap F 0 := rfl
  rw [hmap]
  -- Naturality of `homologyIsoSc'`.
  have sq1 : HomologicalComplex.homologyMap F 0 ≫
        ((completeStandardHomComplex B).homologyIsoSc' (-1) 0 1 hprev hnext).hom
      = ((tateComplex B).homologyIsoSc' (-1) 0 1 hprev hnext).hom ≫
        ShortComplex.homologyMap Fsc := by
    exact (HomologicalComplex.homologyFunctorIso' (ModuleCat k) (ComplexShape.up ℤ) (-1) 0 1
      hprev hnext).hom.naturality F
  have h1 : HomologicalComplex.homologyMap F 0
      = (((tateComplex B).homologyIsoSc' (-1) 0 1 hprev hnext).hom ≫
          ShortComplex.homologyMap Fsc) ≫
        ((completeStandardHomComplex B).homologyIsoSc' (-1) 0 1 hprev hnext).inv :=
    (Iso.eq_comp_inv _).2 sq1
  have sq1' : ((tateComplex B).homologyIsoSc' (-1) 0 1 hprev hnext).inv ≫
        HomologicalComplex.homologyMap F 0
      = ShortComplex.homologyMap Fsc ≫
        ((completeStandardHomComplex B).homologyIsoSc' (-1) 0 1 hprev hnext).inv :=
    (Iso.inv_comp_eq _).2 (h1.trans (Category.assoc _ _ _))
  have hsc : (ShortComplex.homologyMapIso (tateComplexScZeroIso B)).inv ≫
        ShortComplex.homologyMap Fsc
      = (ShortComplex.homologyMapIso (completeStandardHomScZeroIso B)).inv := by
    rw [completeStandardHomScZeroIso]
    simp only [ShortComplex.homologyMapIso_inv, Iso.trans_inv,
      Iso.symm_inv, Functor.mapIso_hom, ← ShortComplex.homologyMap_comp]
    rfl
  have tail_eq :
      (ShortComplex.homologyMapIso (tateComplexScZeroIso B)).inv ≫
        ((tateComplex B).homologyIsoSc' (-1) 0 1 hprev hnext).inv ≫
          HomologicalComplex.homologyMap F 0
      = (ShortComplex.homologyMapIso (completeStandardHomScZeroIso B)).inv ≫
        ((completeStandardHomComplex B).homologyIsoSc' (-1) 0 1 hprev hnext).inv :=
    calc (ShortComplex.homologyMapIso (tateComplexScZeroIso B)).inv ≫
            ((tateComplex B).homologyIsoSc' (-1) 0 1 hprev hnext).inv ≫
              HomologicalComplex.homologyMap F 0
        = (ShortComplex.homologyMapIso (tateComplexScZeroIso B)).inv ≫
            ShortComplex.homologyMap Fsc ≫
              ((completeStandardHomComplex B).homologyIsoSc' (-1) 0 1 hprev hnext).inv :=
          congrArg (fun y => (ShortComplex.homologyMapIso (tateComplexScZeroIso B)).inv ≫ y) sq1'
      _ = ((ShortComplex.homologyMapIso (tateComplexScZeroIso B)).inv ≫
            ShortComplex.homologyMap Fsc) ≫
              ((completeStandardHomComplex B).homologyIsoSc' (-1) 0 1 hprev hnext).inv :=
          (Category.assoc _ _ _).symm
      _ = (ShortComplex.homologyMapIso (completeStandardHomScZeroIso B)).inv ≫
              ((completeStandardHomComplex B).homologyIsoSc' (-1) 0 1 hprev hnext).inv :=
          congrArg (fun y => y ≫
            ((completeStandardHomComplex B).homologyIsoSc' (-1) 0 1 hprev hnext).inv) hsc
  simp only [tateCohomologyZeroIso, tateCohomologyZeroIsoCompleteStandardHom,
    Iso.trans_hom, Iso.symm_hom]
  exact congrArg (fun x =>
    ((Submodule.Quotient.equiv (normSubmodule B)
        (LinearMap.range (normShortComplexZero B).moduleCatToCycles)
        (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ B))
        (normSubmodule_map_ofEq B)).symm.toModuleIso).inv ≫
      (normShortComplexZero B).moduleCatHomologyIso.inv ≫ x) tail_eq

end StandardBridge

/-!
## Degree-0 module presentation of the coinduced Hom bridge

The coinduced (sub-step (b)) analogue of `tateCohomologyZeroIso_inv_comp_homologyMap`
above: it pins down the degree-`0` homology map of
`(homologyFunctor 0).mapIso (tateComplexCoindHomIso B)`, conjugated through the
invariants-quotient presentation `tateCohomologyZeroIso (coind B)`
(`(coind B)ᴳ/N_G (coind B)`), as a concrete presentation iso onto the degree-`0`
homology of the *restricted* Hom-complex `Hom_H(Res^G_H X_•(G), B)`.  Since
`tateComplexCoindHomIso B` is `tateComplexStandardHomIso (coind B)` composed with
`(NatIso.mapHomologicalComplex (resCoindYonedaIso B) _).symm`, the computation
reuses the standard-bridge degree-`0` result at the module `coind B` and then
transports through the degree-`0` homology of the `Res ⊣ Coind` coefficient iso
`resCoindYonedaIso B`.
-/

section CoindBridge

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
  {H : Subgroup G} [Finite ↥H] (B : Rep k ↥H)

/-- The restricted Hom-complex `Hom_H(Res^G_H X_•(G), B)`, i.e. the codomain of
`tateComplexCoindHomIso B`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — restricted Hom complex
noncomputable def completeStandardHomComplexRestricted : CochainComplex (ModuleCat k) ℤ :=
  (((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex (ComplexShape.down ℤ).symm).obj
    ((completeStandardResolutionRestricted (k := k) H).complex.op)
attribute [implicit_reducible] completeStandardHomComplexRestricted


/-- The chain isomorphism `Hom_G(X_•(G), coind B) ≅ Hom_H(Res^G_H X_•(G), B)`,
given by the `Res ⊣ Coind` coefficient iso `resCoindYonedaIso B` degreewise.
Packaged with the `CochainComplex`-typed codomain `completeStandardHomComplexRestricted B`
to keep the complex-shape (`ComplexShape.up ℤ`) uniform across the bridge. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — Res ⊣ Coind chain iso
noncomputable def resCoindHomIso :
    completeStandardHomComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G) ≅
      (((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex (ComplexShape.down ℤ).symm).obj
        ((completeStandardResolutionRestricted (k := k) H).complex.op) :=
  ((NatIso.mapHomologicalComplex (resCoindYonedaIso B) (ComplexShape.down ℤ).symm).app
    ((completeStandardResolution k G).complex.op)).symm

attribute [implicit_reducible] resCoindHomIso

/-- **Degree-`0` coefficient transport iso (`Res ⊣ Coind`).**  The degree-`0`
homology of the `G`-Hom-complex `Hom_G(X_•(G), coind B)` is identified with the
degree-`0` homology of the restricted `H`-Hom-complex `Hom_H(Res^G_H X_•(G), B)`,
via the degree-`0` homology of the coefficient iso `resCoindYonedaIso B` (the
`Res ⊣ Coind` adjunction `resCoindHomEquiv` degreewise). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — degree-0 Res ⊣ Coind transport
noncomputable def resCoindHomologyZeroIso :
    (completeStandardHomComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G)).homology 0 ≅
      (completeStandardHomComplexRestricted B).homology 0 :=
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).mapIso
    (resCoindHomIso B)

-- transparent wrapper: `homologyFunctor.mapIso` of the known iso `resCoindHomIso`
attribute [implicit_reducible] resCoindHomologyZeroIso

/-- **Concrete degree-`0` presentation of the restricted coinduced Hom-complex.**
The Tate degree-`0` quotient `(coind B)ᴳ / N_G (coind B)` is isomorphic to the
degree-`0` homology of the restricted Hom-complex `Hom_H(Res^G_H X_•(G), B)`,
by chaining the standard-bridge presentation at `coind B` with the `Res ⊣ Coind`
degree-`0` transport `resCoindHomologyZeroIso`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11), foundations:restr-complete (Lemma 1.19)
noncomputable def tateCohomologyZeroIsoCompleteStandardHomRestricted :
    ModuleCat.of k ((Rep.coind H.subtype B : Rep.{u, u, u} k G).ρ.invariants ⧸
        normSubmodule (Rep.coind H.subtype B : Rep.{u, u, u} k G)) ≅
      (completeStandardHomComplexRestricted B).homology 0 :=
  tateCohomologyZeroIsoCompleteStandardHom (Rep.coind H.subtype B : Rep.{u, u, u} k G) ≪≫
    resCoindHomologyZeroIso B
attribute [implicit_reducible] tateCohomologyZeroIsoCompleteStandardHomRestricted


-- Seam-marker placement: the `set_option` below has to sit within the three lines above the
-- declaration for `dashboard/tools/seamcheck.py` to register the seam as *declared*, and the
-- parser forbids `set_option … in` between a docstring and its declaration (TechDebt Part I §9,
-- trap 1).  So the docstring prose is kept verbatim in the block just above and the declaration's
-- own docstring is one line.
/-! **Degree-`0` module presentation of the coinduced Hom bridge (sub-step (b)).**
The degree-`0` component of the coinduced Hom-complex bridge
`tateComplexCoindHomIso B`, conjugated through the invariants-quotient
presentation `tateCohomologyZeroIso (coind B)`, equals the concrete presentation
iso `tateCohomologyZeroIsoCompleteStandardHomRestricted B` from
`(coind B)ᴳ/N_G (coind B)` onto the degree-`0` homology of the restricted
Hom-complex `Hom_H(Res^G_H X_•(G), B)`.

Proof: `tateComplexCoindHomIso B` is `tateComplexStandardHomIso (coind B)`
composed with the coefficient iso, so its degree-`0` homology map splits
(functoriality of `homologyFunctor.mapIso` over `≪≫`) into the standard-bridge
degree-`0` map at `coind B` followed by `resCoindHomologyZeroIso`; apply the
standard-bridge result `tateCohomologyZeroIso_inv_comp_homologyMap` at `coind B`. -/
omit [Finite ↥H] in
set_option backward.isDefEq.respectTransparency false in
/-- **Degree-`0` module presentation of the coinduced Hom bridge (sub-step (b))** — see above. -/
-- blueprint.tex foundations:tate-def (Def. 1.11), foundations:restr-complete (Lemma 1.19)
theorem tateCohomologyZeroIso_inv_comp_homologyMap_coind :
    (tateCohomologyZeroIso (Rep.coind H.subtype B : Rep.{u, u, u} k G)).inv ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).mapIso
            (tateComplexCoindHomIso B)).hom =
      (tateCohomologyZeroIsoCompleteStandardHomRestricted B).hom := by
  -- `tateComplexCoindHomIso B` is `tateComplexStandardHomIso (coind B)` composed with
  -- the coefficient iso `resCoindHomIso B`; split via functoriality of `homologyFunctor.mapIso`.
  have hiso : tateComplexCoindHomIso B =
      tateComplexStandardHomIso (Rep.coind H.subtype B : Rep.{u, u, u} k G) ≪≫
        resCoindHomIso B := rfl
  have hrhs : (tateCohomologyZeroIsoCompleteStandardHomRestricted B).hom
      = (tateCohomologyZeroIsoCompleteStandardHom
          (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom ≫ (resCoindHomologyZeroIso B).hom :=
    rfl
  -- BUMP (A.1): the `≪≫` crosses the `(down ℤ).symm`/`up ℤ` seam, so `rw [Functor.mapIso_trans]`
  -- no longer fires; the split is `Functor.map_comp` as a term.
  have hsplit : ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).mapIso
        (tateComplexCoindHomIso B)).hom
      = ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).mapIso
          (tateComplexStandardHomIso (Rep.coind H.subtype B : Rep.{u, u, u} k G))).hom ≫
        (resCoindHomologyZeroIso B).hom :=
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map_comp _ _
  rw [hsplit, hrhs,
    ← tateCohomologyZeroIso_inv_comp_homologyMap
      (Rep.coind H.subtype B : Rep.{u, u, u} k G)]
  exact (Category.assoc _ _ _).symm

end CoindBridge

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (H : Subgroup G) [Finite ↥H] (B : Rep k ↥H)

/-- Right-coset transversal decomposition of `G` induced by `corRep`: the map
`(h, q) ↦ H.subtype h * corRep H q` is a bijection
`↥H × Quotient (rightRel H) ≃ G`.  This realises the finite-index left-coset
partition `G = ⊔_q H · corRep q` used to turn the coinduced norm into the coset
norm. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — coset decomposition for coind norm
noncomputable def corRepProdEquiv :
    (↥H × Quotient (QuotientGroup.rightRel H)) ≃ G where
  toFun p := (H.subtype p.1) * corRep H p.2
  invFun σ :=
    (⟨σ * (corRep H (Quotient.mk _ σ))⁻¹, by
      have hrel := Quotient.exact (corRep_spec H (Quotient.mk _ σ))
      exact QuotientGroup.rightRel_apply.mp hrel⟩,
      Quotient.mk _ σ)
  left_inv := by
    rintro ⟨h, q⟩
    have hq : (Quotient.mk _ ((H.subtype h) * corRep H q)
        : Quotient (QuotientGroup.rightRel H)) = q := by
      conv_rhs => rw [← corRep_spec H q]
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      have hcalc : corRep H q * ((H.subtype h) * corRep H q)⁻¹ = ((h : G))⁻¹ := by
        rw [Subgroup.coe_subtype]; group
      rw [hcalc]
      exact H.inv_mem h.2
    apply Prod.ext
    · apply Subtype.ext
      simp only
      rw [hq, Subgroup.coe_subtype]
      group
    · simpa using hq
  right_inv := by
    intro σ
    simp only [Subgroup.coe_subtype]
    group

attribute [implicit_reducible] corRepProdEquiv

omit [Finite ↥H] in
/-- **`shEval1` carries the coinduced norm into the coset norm.**  The
evaluation-at-`1` map sends `N_G (Ind^H_G B) ⊆ (Ind^H_G B)^G` into
`N_H B ⊆ B^H`; equivalently the coinduced norm `N_G f` evaluated at `1` is the
coset norm `N_H (∑_q f (corRep q))`. Mirrors
`compatibleInvariantsMap_norm_le` / `compatible_hom_norm`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:tate-cor-res (Prop. 1.20)
lemma shEval1_norm_le :
    normSubmodule (Rep.coind H.subtype B)
      ≤ Submodule.comap (CFT.Foundations.shEval1 H B) (normSubmodule B) := by
  have : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
  intro x hx
  obtain ⟨f, rfl⟩ := hx
  -- Witness: the coset sum `∑_q f (corRep q)`.
  refine ⟨∑ q : Quotient (QuotientGroup.rightRel H), (f.1 : G → B) (corRep H q), ?_⟩
  apply Subtype.ext
  rw [shEval1_coe_apply]
  simp only [tateNormToInvariants, LinearMap.codRestrict_apply, Representation.norm,
    LinearMap.sum_apply, Finset.sum_apply,
    AddSubmonoidClass.coe_finsetSum, map_sum]
  -- Goal: `∑_h ∑_q B.ρ h (f (corRep q)) = ∑_{g∈G} ((coind).ρ g f) 1`.
  -- Each coset-norm term uses the coinduction condition
  -- `B.ρ h (f (corRep q)) = f (H.subtype h * corRep q)`.
  have hstep : ∀ (h : ↥H) (q : Quotient (QuotientGroup.rightRel H)),
      B.ρ h ((f.1 : G → B) (corRep H q))
        = (f.1 : G → B) ((H.subtype h) * corRep H q) := fun h q => (f.2 h (corRep H q)).symm
  -- Each coinduced-norm term at `1` is `f g`.
  have hcoind : ∀ g : G,
      (((Rep.coind H.subtype B).ρ g) f : G → B) 1 = (f.1 : G → B) g := by
    intro g
    simp [Representation.coind, LinearMap.funLeft]
  simp only [hstep, hcoind]
  -- Reindex the target `G`-sum by the coset decomposition, then match term by term.
  conv_rhs => rw [← Equiv.sum_comp (corRepProdEquiv H) (fun g => (f.1 : G → B) g),
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun q _ => ?_))
  rfl

/-- **Degree-0 read-off of `homologyIsoOp` via the explicit bar comparison lift.**
The `.hom` of the abstract complete-resolution homology-transport iso
`CompleteResolution.homologyIsoOp` — the middle factor of
`Foundations.tateCohomologyCoindIso B 0`, applied to the coefficient functor
`Hom_H(-, B) = (linearYoneda k (Rep k ↥H)).obj B`, the restricted complete
resolution `P = completeStandardResolutionRestricted H` and the standard complete
resolution `Q = completeStandardResolution k ↥H` — is computed by the *explicit*
identity-covering comparison lift `Foundations.barCmpLift H : Q.complex ⟶ P.complex`
(induced degreewise by the subgroup inclusion `H.subtype`, with
`Foundations.barCmpLift_covers` its `Q.Covers P (𝟙 _)` proof), removing the opaque
`.choose`n lift baked into `homologyIsoOp`.

This is sub-step (c.2) of the degree-0 read-off
(`profinite-cohom-18-2-4-1-1-1-1-1-1-1-2-2-2`): it pins the `homologyIsoOp` factor
to a *recognisable* degree-0 map (`barCmpLift.f 0 = barCmpComponent H 0`,
`single c r ↦ single (H.subtype ∘ c) r`) so the final four-square assembly
`profinite-cohom-18-2-4-1-1-1-1-1-1-1-2-3` can identify it with the
evaluation-at-`1` map `Foundations.shEval1 H B`.  Direct application of
`CompleteResolution.homologyIsoOp_hom_eq_of_covers` at the explicit lift. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem homologyIsoOp_zero_hom_eq_barCmpLift :
    (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
        (completeStandardResolutionRestricted (k := k) H)
        (completeStandardResolution k ↥H) 0).hom =
      HomologicalComplex.homologyMap
        ((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
          ((HomologicalComplex.opFunctor (Rep k ↥H) (ComplexShape.down ℤ)).map
            (barCmpLift H).op)) 0 :=
  CompleteResolution.homologyIsoOp_hom_eq_of_covers
    ((linearYoneda k (Rep k ↥H)).obj B)
    (completeStandardResolutionRestricted (k := k) H)
    (completeStandardResolution k ↥H) 0 (barCmpLift H) (barCmpLift_covers H)

/-! ### Degree-0 short-complex crux: the transported `barCmpLift` middle map is eval-at-`1`

The single genuinely new fact that the parent assembly
`barCmpLift_transported_zero_eq_shEval1` reduces to: read through the two
degree-`0` evaluation isos, the transported comparison lift `Ξ = resCoindHomIso ≫
barCmpTransported` is evaluation-at-`1`.  Delivered here as the degree-`0`
short-complex `τ₂` identity `ψ.τ₂ = ofHom (shEval1Underlying H B)`. -/

/-- **Evaluation-at-`1` as a plain `k`-linear map on the coinduced module.**
The underlying (non-invariants) version of `CFT.Foundations.shEval1 H B`: it sends
a coinduced function `x ∈ (Ind^H_G B).V = coindV` to its value at `1 : G`.  Its
corestriction to invariants is `shEval1 H B` (see
`shEval1_coe_eq_shEval1Underlying`). -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — degree-0 evaluation-at-1 (underlying)
noncomputable def shEval1Underlying (H : Subgroup G) (B : Rep k ↥H) :
    (Rep.coind H.subtype B).V →ₗ[k] B.V :=
  (LinearMap.proj (1 : G) : (G → B.V) →ₗ[k] B.V) ∘ₗ (B.ρ.coindV H.subtype).subtype

omit [Finite G] [Finite ↥H] in
@[simp] lemma shEval1Underlying_apply (x : (Rep.coind H.subtype B).V) :
    shEval1Underlying H B x = (x : G → B.V) 1 := rfl

omit [Finite G] [Finite ↥H] in
/-- `shEval1 H B` is the corestriction of `shEval1Underlying H B` to invariants. -/
@[simp] lemma shEval1_coe_eq_shEval1Underlying
    (x : (Rep.coind H.subtype B).ρ.invariants) :
    (CFT.Foundations.shEval1 H B x : B) = shEval1Underlying H B x.1 := rfl

section ScZeroTauTwo

variable {H' : Type u} [Group H'] [Finite H'] [DecidableEq H'] (C : Rep k H')

-- BUMP (A.1): the `(down ℤ).symm`/`up ℤ` seam of `resCoindHomIso`/`bt` and the `isoMk` τ₂
-- projection unify only at `default`; Mathlib's knob for statement-level seams.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Middle component of the degree-`0` Hom short-complex iso is the evaluation iso.**
The `τ₂` (middle) component of `completeStandardHomScZeroIso C` is the degree-`0`
evaluation isomorphism `standardHomEvalZeroIso C` (`Hom_H(X₀, C) ≅ C`).  Since
`completeStandardHomScZeroIso` is built from the standard Hom bridge
`tateComplexStandardHomIso` (positive-degree component
`inhomogeneousCochainsStandardHomIso`) and `tateComplexScZeroIso` (whose `τ₂` is
`cochainsIso₀`), this is the degree-`0` reading
`inhomogeneousCochainsStandardHomIso_hom_f_zero_single` packaged as the eval iso. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-0 Hom short complex τ₂ = eval iso
theorem completeStandardHomScZeroIso_hom_τ₂ :
    (completeStandardHomScZeroIso C).hom.τ₂ = (standardHomEvalZeroIso C).hom := by
  -- Unfold the composite short-complex iso to its middle (`τ₂`) factors:
  -- `(tateComplexStandardHomIso C).inv.f 0 ≫ (cochainsIso₀ C).hom`.
  rw [completeStandardHomScZeroIso, Iso.trans_hom, ShortComplex.comp_τ₂,
    Iso.symm_hom, Functor.mapIso_inv, HomologicalComplex.shortComplexFunctor'_map_τ₂]
  have hτ : (tateComplexScZeroIso C).hom.τ₂ = (groupCohomology.cochainsIso₀ C).hom := by
    simp [tateComplexScZeroIso]
  rw [hτ]
  -- The evaluation core: `(hom.f 0) ≫ evalIso = cochainsIso₀`.
  have heval : (tateComplexStandardHomIso C).hom.f 0 ≫ (standardHomEvalZeroIso C).hom
      = (groupCohomology.cochainsIso₀ C).hom := by
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => ?_)
    change (ModuleCat.Hom.hom (standardHomEvalZeroIso C).hom)
        ((ModuleCat.Hom.hom ((tateComplexStandardHomIso C).hom.f 0)) φ)
      = (ModuleCat.Hom.hom (groupCohomology.cochainsIso₀ C).hom) φ
    rw [standardHomEvalZeroIso_hom_apply, CFT.Foundations.diagonalHomEquiv_apply]
    have hval := CFT.Foundations.inhomogeneousCochainsStandardHomIso_hom_f_zero_single C φ
      (Fin.partialProd (default : Fin 0 → H')) 1
    rw [Fin.partialProd_zero, map_one, Module.End.one_apply, one_smul] at hval
    -- `(cochainsIso₀ C).hom φ = φ default`.
    exact hval
  -- Cancel `inv.f 0 ≫ hom.f 0 = 𝟙` via the degree-0 evaluation of the iso.
  rw [← heval]
  exact ((HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) 0).mapIso
    (tateComplexStandardHomIso C)).inv_hom_id_assoc _

/-- Inverse form of `completeStandardHomScZeroIso_hom_τ₂`: the `τ₂` component of
the inverse iso is `(standardHomEvalZeroIso C).inv`.  Derived from the `hom`
version since `standardHomEvalZeroIso` is an isomorphism. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
theorem completeStandardHomScZeroIso_inv_τ₂ :
    (completeStandardHomScZeroIso C).inv.τ₂ = (standardHomEvalZeroIso C).inv := by
  set_option backward.isDefEq.respectTransparency false in
  have key : (completeStandardHomScZeroIso C).hom.τ₂ ≫ (completeStandardHomScZeroIso C).inv.τ₂
      = 𝟙 _ := by
    rw [← ShortComplex.comp_τ₂, Iso.hom_inv_id]; rfl
  rw [completeStandardHomScZeroIso_hom_τ₂] at key
  have h := (Iso.eq_inv_comp (standardHomEvalZeroIso C)).mpr key
  exact h.trans (Category.comp_id _)

end ScZeroTauTwo

omit [Finite ↥H] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Evaluation-at-`1` identity for the transported comparison lift (degree-`0`).**
The transported comparison lift `Ξ = (resCoindHomIso B).hom ≫ barCmpTransported`,
read through the degree-`0` evaluation isos `standardHomEvalZeroIso`, is the
evaluation-at-`1` map `shEval1Underlying H B`.  This is the mathematical crux of
the degree-`0` Tate–Shapiro conjugation identity: the `Res ⊣ Coind` adjunction
component of `resCoindHomIso` (evaluation at `1`) composed with the
identity-covering `barCmpComponent` (`single c r ↦ single (H.subtype ∘ c) r`),
read off at degree `0`, is exactly `f ↦ (f : G → B) 1`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19)
-- Length (64 lines, PORT_STANDARD rule 7).  Necessary? Yes: this is the one element-level
-- computation of the file — the composite is evaluated on a general `b` at the unique degree-`0`
-- bar generator, through the `Res ⊣ Coind` adjunction and the bar comparison, and each rewrite
-- consumes one of those layers.  A general lemma to extract?  No new one: the layers already have
-- their API lemmas (`standardHomEvalZeroIso_inv_apply`, `barCmpComponent_hom_single`,
-- `diagonalHomEquiv_apply`/`_symm_apply`); what remains is the specific evaluation.  Strategy?
-- Direct and non-circular; the two `erw`s are documented at their sites (`rw` cannot see through
-- the `resCoindHomEquiv` instance spelling).
theorem standardHomEval_transported_zero_eq_shEval1Underlying :
    (standardHomEvalZeroIso (Rep.coind H.subtype B : Rep.{u, u, u} k G)).inv
        ≫ (((resCoindHomIso B).hom
              ≫ (((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
                  ((HomologicalComplex.opFunctor (Rep k ↥H) (ComplexShape.down ℤ)).map
                    (barCmpLift H).op)).f 0
            ≫ (standardHomEvalZeroIso B).hom)
      = ModuleCat.ofHom (shEval1Underlying H B) := by
  classical
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  -- Break the composite into element-level application.
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    standardHomEvalZeroIso_inv_apply]
  -- Abbreviate the degree-0 point `φ ∈ Hom_G(X₀^G, coind B)` obtained from `b`.
  set φ : (completeStandardComplex k G).X 0 ⟶ (Rep.coind H.subtype B : Rep.{u, u, u} k G) :=
    (Rep.diagonalHomEquiv k G 0 (Rep.coind H.subtype B : Rep.{u, u, u} k G)).symm
      (fun _ : Fin 0 → G => b) with hφ
  -- The `resCoindHomIso` degree-0 component is the `Res ⊣ Coind` adjunction inverse
  -- (definitional), and the transported degree-0 component is precomposition by
  -- `barCmpComponent H 0` (definitional).  So the middle map applied to `φ` is defeq to the
  -- precomposition below; likewise the target `ofHom (shEval1Underlying H B) b` is defeq to
  -- evaluation-at-`1`.
  -- BUMP (A.1): one `show` of the whole composite now overflows `maxRecDepth`; each factor is
  -- still `rfl`, so the defeq is threaded factor by factor.
  set bt := (((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
      ((HomologicalComplex.opFunctor (Rep k ↥H) (ComplexShape.down ℤ)).map
        (barCmpLift H).op) with hbt
  have h1 : (ModuleCat.Hom.hom ((resCoindHomIso B).hom.f 0)) φ
      = (Rep.resCoindHomEquiv.{u, u, u, u} H.subtype
            ((completeStandardResolution k G).complex.X 0) B).symm φ := rfl
  have h2 : ∀ ψ : (completeStandardResolutionRestricted (k := k) H).complex.X 0 ⟶ B,
      (ModuleCat.Hom.hom (bt.f 0)) ψ = barCmpComponent H 0 ≫ ψ := fun _ => rfl
  have h3 : (ModuleCat.Hom.hom (ModuleCat.ofHom (shEval1Underlying H B))) b
      = (b : G → B.V) 1 := rfl
  have h4 : (ModuleCat.Hom.hom (((resCoindHomIso B).hom ≫ bt).f 0)) φ
      = (ModuleCat.Hom.hom (bt.f 0)) ((ModuleCat.Hom.hom ((resCoindHomIso B).hom.f 0)) φ) := rfl
  refine Eq.trans (congrArg (ModuleCat.Hom.hom (standardHomEvalZeroIso B).hom)
    (h4.trans ((h2 _).trans (congrArg (fun ψ => barCmpComponent H 0 ≫ ψ) h1))))
    (Eq.trans ?_ h3.symm)
  rw [standardHomEvalZeroIso_hom_apply]
  -- Evaluate `diagonalHomEquiv` at the unique degree-0 generator.
  rw [CFT.Foundations.diagonalHomEquiv_apply]
  -- Push through the composite / the bar comparison / the adjunction inverse.
  -- `rw` fails here: `Rep.hom_comp`'s LHS `(f ≫ g).hom` is present only up to the
  -- `resCoindHomEquiv` instance spelling ("did not find an occurrence of `Hom.hom (?f ≫ ?g)`"),
  -- so the rewrite needs `erw`'s defeq matching (TechDebt Part I §10).
  erw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, barCmpComponent_hom_single]
  -- `resCoindHomEquiv.symm` is evaluation-at-`1` of the underlying coinduced hom.
  change (((φ.hom (MonoidAlgebra.single (H.subtype ∘ Fin.partialProd (default : Fin 0 → ↥H)) 1) :
            Rep.coind H.subtype B) : G → B.V) 1) = (b : G → B.V) 1
  -- Compute `φ.hom` at the generator via the diagonal adjunction inverse formula.
  -- `rw` fails here too: the goal shows `φ` (a `resCoindHomEquiv.symm` value) whose
  -- `diagonalHomEquiv.symm` form is only definitional, so the pattern is not found
  -- syntactically; `erw` is required (TechDebt Part I §10).
  erw [CFT.Foundations.diagonalHomEquiv_symm_apply]
  -- The leading group element is `H.subtype (partialProd default 0) = 1`, so `ρ` is the identity.
  have hone : (H.subtype ∘ Fin.partialProd (default : Fin 0 → ↥H)) 0 = (1 : G) := by
    simp [Fin.partialProd_zero]
  rw [Function.comp_apply] at hone ⊢
  rw [hone, map_one]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- **Degree-0 short-complex crux (`τ₂` form).**  The transported comparison lift
`Ξ = (resCoindHomIso B).hom ≫ barCmpTransported`, induced on the degree-`0` norm
short complexes through the two evaluation isos `completeStandardHomScZeroIso`,
has middle component `ψ.τ₂ = ofHom (shEval1Underlying H B)` — evaluation-at-`1`.

This is the single fact the parent proof
`barCmpLift_transported_zero_eq_shEval1` needs for its `hτ₂` step; the rest of
the parent is the mechanical four-square naturality assembly copied from
`tateCohomologyIsoOfCompatiblePair_zero_conj`.  The proof unfolds `ψ.τ₂` into the
three `τ₂` factors (`comp_τ₂`, `shortComplexFunctor'_map_τ₂`), rewrites the two
outer evaluation-iso `τ₂`s to `standardHomEvalZeroIso` via
`completeStandardHomScZeroIso_{inv,hom}_τ₂`, and applies the evaluation identity
`standardHomEval_transported_zero_eq_shEval1Underlying`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19)
theorem barCmpLift_scZero_τ₂_eq_shEval1Underlying [DecidableEq G] [DecidableEq ↥H] :
    ((completeStandardHomScZeroIso (Rep.coind H.subtype B : Rep.{u, u, u} k G)).inv
        ≫ (HomologicalComplex.shortComplexFunctor' (ModuleCat k) (ComplexShape.up ℤ)
              (-1) 0 1).map
            ((resCoindHomIso B).hom
              ≫ (((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
                  ((HomologicalComplex.opFunctor (Rep k ↥H) (ComplexShape.down ℤ)).map
                    (barCmpLift H).op))
        ≫ (completeStandardHomScZeroIso B).hom).τ₂
      = ModuleCat.ofHom (shEval1Underlying H B) := by
  rw [ShortComplex.comp_τ₂, ShortComplex.comp_τ₂,
      HomologicalComplex.shortComplexFunctor'_map_τ₂,
      completeStandardHomScZeroIso_inv_τ₂, completeStandardHomScZeroIso_hom_τ₂]
  exact standardHomEval_transported_zero_eq_shEval1Underlying H B

/-- **Four-`hom`-factor unfolding of the standard-Hom presentation inverse.**
The inverse of `tateCohomologyZeroIsoCompleteStandardHom C` is the composite of
the four `.hom` factors (`homologyIsoSc'`, `homologyMapIso completeStandardHomScZeroIso`,
`moduleCatHomologyIso`, and the invariants/`ker` quotient equiv), matching the
four-factor presentation used in the naturality-square assembly of
`tateCohomologyIsoOfCompatiblePair_zero_conj`. -/
theorem tateCohomologyZeroIsoCompleteStandardHom_inv_eq
    {J : Type u} [Group J] [Finite J] [DecidableEq J] (C : Rep k J) :
    (tateCohomologyZeroIsoCompleteStandardHom C).inv
      = ((completeStandardHomComplex C).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom ≫
        (ShortComplex.homologyMapIso (completeStandardHomScZeroIso C)).hom ≫
        (normShortComplexZero C).moduleCatHomologyIso.hom ≫
        (Submodule.Quotient.equiv (normSubmodule C)
          (LinearMap.range (normShortComplexZero C).moduleCatToCycles)
          (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ C))
          (normSubmodule_map_ofEq C)).symm.toModuleIso.hom := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Invariants-level identification of the barCmpLift-transported degree-0 map.**
The explicit identity-covering comparison lift `barCmpLift H`, transported by
`Hom_H(-, B)` to the restricted/standard Hom-complexes and read off at degree `0`
through the two concrete presentation isos
`tateCohomologyZeroIsoCompleteStandardHomRestricted B` (from `(coind B)ᴳ/N_G`) and
`tateCohomologyZeroIsoCompleteStandardHom B` (to `Bᴴ/N_H`), is the `Submodule.mapQ`
induced by the evaluation-at-`1` invariants map `shEval1 H B`.  This is the
mathematical crux of the degree-`0` Tate–Shapiro conjugation identity: the
degree-`0` action of `barCmpLift` (`single c r ↦ single (H.subtype ∘ c) r`) dualizes,
through the invariants-quotient presentations, to evaluation-at-`1`.

blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19) -/
-- Length (164 lines, PORT_STANDARD rule 7 — the > 100 justification).  Necessary? Yes: computing a
-- homology map in the invariants-quotient presentation *is* building a
-- `ShortComplex.LeftHomologyMapData` (here `γ`, from the kernel/range compatibilities `hker`,
-- `hrange`, `hcommi`) and then commuting it past the four presentation factors (`sq1`–`sq4`); there
-- is no shorter route to a `Submodule.mapQ` conclusion.  Extraction attempted, on paper and in the
-- ledger: the reusable statement is "a `LeftHomologyMapData` for a map of `normShortComplexZero`s
-- whose `τ₂` is `f` induces `Submodule.mapQ … f` on the invariants/norm presentation" — it would
-- kill ~90 of these lines and is shared with the degree `-1` mirror
-- (`Foundations.modifiedHomologyZeroIsoCompleteStandardHomNegOne`), but it has to live next to
-- `normShortComplexZero` in the landed `TateCohomologyZero`, i.e. in the same out-of-scope
-- modules as
-- the seams this file declares; it is filed as step 3 of tasks/port-
-- profinitecohomology-l01-6-1.yaml.
-- Strategy suboptimal or circular?  Not circular — as the docstring of `restrictedTateZeroπ`
-- records,
-- only the honest coinduced presentation is used, never the bridge being characterised; and the
-- squares are closed by naturality lemmas rather than by defeq ladders.
theorem barCmpLift_transported_zero_eq_shEval1 [DecidableEq G] [DecidableEq (↥H)] :
    (tateCohomologyZeroIsoCompleteStandardHomRestricted B).hom ≫
        HomologicalComplex.homologyMap
          ((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
            ((HomologicalComplex.opFunctor (Rep k ↥H) (ComplexShape.down ℤ)).map
              (barCmpLift H).op)) 0 ≫
        (tateCohomologyZeroIsoCompleteStandardHom B).inv =
      ModuleCat.ofHom (Submodule.mapQ
        (normSubmodule (Rep.coind H.subtype B)) (normSubmodule B)
        (CFT.Foundations.shEval1 H B) (shEval1_norm_le H B)) := by
  -- The transported comparison lift and the single merged chain map `F = Ξ`.
  set bt := (((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).map
      ((HomologicalComplex.opFunctor (Rep k ↥H) (ComplexShape.down ℤ)).map
        (barCmpLift H).op) with hbt
  set F : completeStandardHomComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G) ⟶
      completeStandardHomComplex B := (resCoindHomIso B).hom ≫ bt with hF
  set Fsc := (HomologicalComplex.shortComplexFunctor' (ModuleCat k)
    (ComplexShape.up ℤ) (-1) 0 1).map F with hFsc
  set ψ : normShortComplexZero (Rep.coind H.subtype B : Rep.{u, u, u} k G) ⟶
      normShortComplexZero B :=
    (completeStandardHomScZeroIso (Rep.coind H.subtype B : Rep.{u, u, u} k G)).inv ≫
      Fsc ≫ (completeStandardHomScZeroIso B).hom with hψ
  -- The genuinely new fact: `ψ.τ₂` is evaluation-at-`1` (from the prerequisite child).
  have hτ₂ : ψ.τ₂ = ModuleCat.ofHom (shEval1Underlying H B) :=
    barCmpLift_scZero_τ₂_eq_shEval1Underlying H B
  -- `shEval1Underlying` carries invariants (`= ker d₀₁`) to invariants.
  have hker : ∀ x ∈ LinearMap.ker
        (normShortComplexZero (Rep.coind H.subtype B : Rep.{u, u, u} k G)).g.hom,
      shEval1Underlying H B x ∈ LinearMap.ker (normShortComplexZero B).g.hom := by
    intro x hx
    have hxinv : x ∈ (Rep.coind H.subtype B : Rep.{u, u, u} k G).ρ.invariants := by
      rw [invariants_eq_ker_d₀₁ (Rep.coind H.subtype B : Rep.{u, u, u} k G)]; exact hx
    have hmem : shEval1Underlying H B x ∈ B.ρ.invariants :=
      (CFT.Foundations.shEval1 H B ⟨x, hxinv⟩).2
    rw [invariants_eq_ker_d₀₁ B] at hmem; exact hmem
  -- The induced map on cycles `ker(d₀₁)(coind) → ker(d₀₁)(B)`.
  set fKlin : LinearMap.ker
        (normShortComplexZero (Rep.coind H.subtype B : Rep.{u, u, u} k G)).g.hom →ₗ[k]
      LinearMap.ker (normShortComplexZero B).g.hom :=
    LinearMap.codRestrict _ ((shEval1Underlying H B).comp
      (LinearMap.ker
        (normShortComplexZero (Rep.coind H.subtype B : Rep.{u, u, u} k G)).g.hom).subtype)
      (fun x => hker x.1 x.2) with hfKlin
  -- The induced map carries boundaries to boundaries (via `shEval1_norm_le`).
  have hrange : LinearMap.range
        (normShortComplexZero (Rep.coind H.subtype B : Rep.{u, u, u} k G)).moduleCatToCycles ≤
      Submodule.comap fKlin
        (LinearMap.range (normShortComplexZero B).moduleCatToCycles) := by
    rintro c ⟨y, rfl⟩
    have hmem : tateNormToInvariants (Rep.coind H.subtype B : Rep.{u, u, u} k G) y
        ∈ normSubmodule (Rep.coind H.subtype B : Rep.{u, u, u} k G) := ⟨y, rfl⟩
    obtain ⟨w, hw⟩ := shEval1_norm_le H B hmem
    refine ⟨w, ?_⟩
    apply Subtype.ext
    have hwv := congrArg (Subtype.val) hw
    rw [shEval1_coe_eq_shEval1Underlying] at hwv
    simp only [tateNormToInvariants, LinearMap.codRestrict_apply] at hwv
    change B.ρ.norm w
      = shEval1Underlying H B (Representation.norm (Rep.coind H.subtype B : Rep.{u, u, u} k G).ρ y)
    exact hwv
  -- Commutation of `fKlin` with the cycle inclusions.
  have hcommi : ModuleCat.ofHom fKlin ≫ (normShortComplexZero B).moduleCatLeftHomologyData.i
      = (normShortComplexZero
            (Rep.coind H.subtype B : Rep.{u, u, u} k G)).moduleCatLeftHomologyData.i
          ≫ ψ.τ₂ := by
    rw [hτ₂]; apply ModuleCat.hom_ext; ext x; rfl
  -- The left-homology map data for `ψ` on the module presentations.
  set γ : ShortComplex.LeftHomologyMapData ψ
      (normShortComplexZero (Rep.coind H.subtype B : Rep.{u, u, u} k G)).moduleCatLeftHomologyData
      (normShortComplexZero B).moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom fKlin
      φH := ModuleCat.ofHom (Submodule.mapQ _ _ fKlin hrange)
      commi := hcommi
      commf' := by
        apply ModuleCat.hom_ext
        ext y
        apply Subtype.ext
        change shEval1Underlying H B
            ((normShortComplexZero (Rep.coind H.subtype B : Rep.{u, u, u} k G)).f.hom y)
          = (normShortComplexZero B).f.hom (ψ.τ₁ y)
        have h := congr($(ψ.comm₁₂) y)
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h
        rw [h, hτ₂]
        rfl
      commπ := by
        apply ModuleCat.hom_ext
        ext x
        rfl } with hγ
  -- Four naturality squares of the presentation-iso factors.
  have sq1 : HomologicalComplex.homologyMap F 0 ≫
        ((completeStandardHomComplex B).homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom
      = ((completeStandardHomComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G)).homologyIsoSc'
            (-1) 0 1 (by simp) (by simp)).hom ≫ ShortComplex.homologyMap Fsc := by
    simp only [HomologicalComplex.homologyIsoSc', ShortComplex.homologyMapIso_hom,
      HomologicalComplex.homologyMap]
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    exact (HomologicalComplex.natIsoSc' (ModuleCat k) (ComplexShape.up ℤ) (-1) 0 1
      (by simp) (by simp)).hom.naturality F
  have sq2 : ShortComplex.homologyMap Fsc ≫
        (ShortComplex.homologyMapIso (completeStandardHomScZeroIso B)).hom
      = (ShortComplex.homologyMapIso
          (completeStandardHomScZeroIso (Rep.coind H.subtype B : Rep.{u, u, u} k G))).hom ≫
        ShortComplex.homologyMap ψ := by
    simp only [ShortComplex.homologyMapIso_hom]
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    rw [hψ]
    simp
  have sq3 : ShortComplex.homologyMap ψ ≫ (normShortComplexZero B).moduleCatHomologyIso.hom
      = (normShortComplexZero (Rep.coind H.subtype B : Rep.{u, u, u} k G)).moduleCatHomologyIso.hom
          ≫ γ.φH :=
    γ.homologyMap_comm
  have sq4 : γ.φH ≫ (Submodule.Quotient.equiv (normSubmodule B)
        (LinearMap.range (normShortComplexZero B).moduleCatToCycles)
        (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ B))
        (normSubmodule_map_ofEq B)).symm.toModuleIso.hom
      = (Submodule.Quotient.equiv (normSubmodule (Rep.coind H.subtype B : Rep.{u, u, u} k G))
        (LinearMap.range
          (normShortComplexZero (Rep.coind H.subtype B : Rep.{u, u, u} k G)).moduleCatToCycles)
        (LinearEquiv.ofEq _ _
          (invariants_eq_ker_d₀₁ (Rep.coind H.subtype B : Rep.{u, u, u} k G)))
        (normSubmodule_map_ofEq (Rep.coind H.subtype B : Rep.{u, u, u} k G))).symm.toModuleIso.hom
        ≫ ModuleCat.ofHom (Submodule.mapQ
          (normSubmodule (Rep.coind H.subtype B : Rep.{u, u, u} k G)) (normSubmodule B)
          (CFT.Foundations.shEval1 H B) (shEval1_norm_le H B)) := by
    rw [hγ]
    apply ModuleCat.hom_ext
    -- BUMP (A.1): `obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z` now overflows
    -- `maxRecDepth` unifying `↑(moduleCatLeftHomologyData.H)` with the quotient; `linearMap_qext`
    -- reduces to representatives without the unification.
    apply Submodule.linearMap_qext
    rfl
  -- `KEY'`: `homologyMap F 0 ≫ (StandardHom B).inv = (StandardHom coind).inv ≫ mapQ`.
  have KEY' : HomologicalComplex.homologyMap F 0 ≫
        (tateCohomologyZeroIsoCompleteStandardHom B).inv
      = (tateCohomologyZeroIsoCompleteStandardHom
            (Rep.coind H.subtype B : Rep.{u, u, u} k G)).inv ≫
        ModuleCat.ofHom (Submodule.mapQ
          (normSubmodule (Rep.coind H.subtype B : Rep.{u, u, u} k G)) (normSubmodule B)
          (CFT.Foundations.shEval1 H B) (shEval1_norm_le H B)) := by
    rw [tateCohomologyZeroIsoCompleteStandardHom_inv_eq B,
      tateCohomologyZeroIsoCompleteStandardHom_inv_eq
        (Rep.coind H.subtype B : Rep.{u, u, u} k G)]
    rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% sq1, reassoc_of% sq2,
      reassoc_of% sq3, sq4]
  -- Reduce the restricted presentation iso to the standard one merged with `homologyMap F 0`.
  have hres : (tateCohomologyZeroIsoCompleteStandardHomRestricted B).hom
      = (tateCohomologyZeroIsoCompleteStandardHom
          (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom ≫
        HomologicalComplex.homologyMap (resCoindHomIso B).hom 0 := by
    rw [tateCohomologyZeroIsoCompleteStandardHomRestricted, Iso.trans_hom]
    rfl
  have hLHS : (tateCohomologyZeroIsoCompleteStandardHomRestricted B).hom ≫
        HomologicalComplex.homologyMap bt 0 ≫
        (tateCohomologyZeroIsoCompleteStandardHom B).inv
      = (tateCohomologyZeroIsoCompleteStandardHom
            (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom ≫
        HomologicalComplex.homologyMap F 0 ≫
        (tateCohomologyZeroIsoCompleteStandardHom B).inv := by
    rw [hres, hF, HomologicalComplex.homologyMap_comp]
    simp only [Category.assoc]
  rw [hLHS, KEY', ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

-- Length (42 lines, PORT_STANDARD rule 7).  Necessary? Mostly: 12 lines pin the `DecidableEq`
-- instances that `tateCohomologyCoindIso` bakes in with `letI` (a subsingleton substitution, needed
-- so the degree-`0` unfolding matches), and the rest is the three-factor unfolding plus the two
-- component identities proved above.  A general lemma to extract?  The instance pinning is the
-- recurring nuisance, not a lemma: the real fix is at `tateCohomologyCoindIso` (verdict
-- `difficult` in dashboard/definitions/CFT.Foundations.tateCohomologyCoindIso.json, step 2 of
-- tasks/port-profinitecohomology-l01-6-1.yaml).  Strategy?  Direct and non-circular; it consumes
-- `barCmpLift_transported_zero_eq_shEval1` and the presentation identities, nothing downstream.
-- Seam-marker placement: the `set_option` below has to sit within the three lines above the
-- declaration for `dashboard/tools/seamcheck.py` to register the seam as *declared*, and the
-- parser forbids `set_option … in` between a docstring and its declaration (TechDebt Part I §9,
-- trap 1).  So the docstring prose is kept verbatim in the block just above and the declaration's
-- own docstring is one line.
/-! **Main degree-0 conjugation identity for the Tate–Shapiro bridge.**  The
degree-`0` component of the resolution-independence isomorphism
`Foundations.tateCohomologyCoindIso B`, conjugated through the invariants-quotient
presentation isos `tateCohomologyZeroIso`, is the `Submodule.mapQ` induced by the
evaluation-at-`1` invariants map `shEval1 H B` (with `shEval1_norm_le` the
well-definedness witness).  This is the coinduced analogue of
`tateCohomologyIsoOfCompatiblePair_zero_conj`; because `tateCohomologyCoindIso` is
assembled from an abstract `CompleteResolution.homologyIsoOp` rather than a single
tate chain map, the degree-`0` computation goes through an explicit
identity-covering resolution comparison lift
(`CompleteResolution.homologyIsoOp_hom_eq_of_covers`). -/
set_option backward.isDefEq.respectTransparency false in
/-- **Degree-`0` conjugation identity for the Tate–Shapiro bridge** — see above. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:shapiro (Prop. 1.13)
theorem tateCohomologyCoindIso_zero_conj :
    (tateCohomologyZeroIso (Rep.coind H.subtype B)).inv ≫
        (tateCohomologyCoindIso B 0).hom ≫
        (tateCohomologyZeroIso B).hom =
      ModuleCat.ofHom (Submodule.mapQ
        (normSubmodule (Rep.coind H.subtype B)) (normSubmodule B)
        (CFT.Foundations.shEval1 H B) (shEval1_norm_le H B)) := by
  let : DecidableEq G := Classical.decEq G
  -- `tateCohomologyCoindIso` derives its `DecidableEq ↥H` instance from
  -- `DecidableEq G` (via `Subtype.instDecidableEq`); pin the same derived instance
  -- here so the degree-`0` `hunfold` `rfl` records byte-identical instance terms.
  let : DecidableEq (↥H) := Subtype.instDecidableEq
  -- Unfold the three factors of `tateCohomologyCoindIso B 0` and right-associate.
  have hunfold : (tateCohomologyCoindIso B 0).hom
      = ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).mapIso
          (tateComplexCoindHomIso B)).hom
        ≫ (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
            (completeStandardResolutionRestricted (k := k) H)
            (completeStandardResolution k ↥H) 0).hom
        ≫ ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).mapIso
            (tateComplexStandardHomIso B)).symm.hom := by
    simp only [tateCohomologyCoindIso]
    rfl
  -- The tail factor, conjugated through `tateCohomologyZeroIso B`, is the inverse of the
  -- standard-bridge presentation iso (derived from `tateCohomologyZeroIso_inv_comp_homologyMap`).
  have hR : ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).mapIso
        (tateComplexStandardHomIso B)).symm.hom ≫ (tateCohomologyZeroIso B).hom
      = (tateCohomologyZeroIsoCompleteStandardHom B).inv := by
    have h := tateCohomologyZeroIso_inv_comp_homologyMap B
    have hiso : tateCohomologyZeroIsoCompleteStandardHom B
        = (tateCohomologyZeroIso B).symm ≪≫
            (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).mapIso
              (tateComplexStandardHomIso B) :=
      Iso.ext h.symm
    rw [hiso]
    rfl
  rw [hunfold, homologyIsoOp_zero_hom_eq_barCmpLift H,
    ← barCmpLift_transported_zero_eq_shEval1 H B, ← hR,
    ← tateCohomologyZeroIso_inv_comp_homologyMap_coind B]
  rfl

/-- **Degree-0 `tateZeroπ`-form of the Tate–Shapiro isomorphism.**  The canonical
surjection `tateZeroπ` intertwines the degree-`0` component of the
resolution-independence isomorphism `Foundations.tateCohomologyCoindIso` with the
evaluation-at-`1` invariants map `shEval1 H B`.  This is the coinduced analogue of
`tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair`, and is the missing
prerequisite for the degree-`0` subgroup Tate-restriction bridge
`tateZeroπ_comp_tateRes`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:tate-cor-res (Prop. 1.20)
theorem tateZeroπ_comp_tateCohomologyCoindIso :
    tateZeroπ (Rep.coind H.subtype B) ≫ (tateCohomologyCoindIso B 0).hom =
      ModuleCat.ofHom (CFT.Foundations.shEval1 H B) ≫ tateZeroπ B := by
  have hconj := tateCohomologyCoindIso_zero_conj H B
  -- Move `zeroIso B` to the right of the conjugation identity.
  have key : (tateCohomologyZeroIso (Rep.coind H.subtype B)).inv ≫
        (tateCohomologyCoindIso B 0).hom
      = ModuleCat.ofHom (Submodule.mapQ
          (normSubmodule (Rep.coind H.subtype B)) (normSubmodule B)
          (CFT.Foundations.shEval1 H B) (shEval1_norm_le H B))
        ≫ (tateCohomologyZeroIso B).inv := by
    rw [Iso.eq_comp_inv, Category.assoc]; exact hconj
  simp only [tateZeroπ]
  rw [Category.assoc, key, ← Category.assoc, ← Category.assoc]
  rfl

-- Length (57 lines, PORT_STANDARD rule 7).  Necessary? Yes, for the same reason as
-- `tateCohomologyCoindIso_zero_conj`: the ambient `DecidableEq` instances must be replaced by the
-- `Classical.decEq` ones baked into the resolution-independence iso before the two
-- `π`-compatibility
-- rewrites can meet, and the remaining lines are those rewrites.  A general lemma to extract?  The
-- honest fix is again at the definition (`CompleteResolution.homologyIsoOp` /
-- `tateCohomologyCoindIso`
-- API lemmas, tasks/port-profinitecohomology-l01-6-1.yaml); no lemma of this file's own is
-- duplicated.
-- Strategy?  Non-circular (it proves the `π`-form from the already-established degree-`0`
-- presentation
-- identities); the instance substitution is what keeps the `isDefEq` cheap rather than a golf
-- trick.
-- Seam-marker placement: the `set_option` below has to sit within the three lines above the
-- declaration for `dashboard/tools/seamcheck.py` to register the seam as *declared*, and the
-- parser forbids `set_option … in` between a docstring and its declaration (TechDebt Part I §9,
-- trap 1).  So the docstring prose is kept verbatim in the block just above and the declaration's
-- own docstring is one line.
/-! **Degree-`0` reading of the abstract `homologyIsoOp` on `Hom_H(-, B)`.**
The `.hom` of the abstract complete-resolution homology-transport iso
`CompleteResolution.homologyIsoOp` — instantiated at the coefficient functor
`Hom_H(-, B) = (linearYoneda k (Rep k ↥H)).obj B`, the restricted complete
resolution `P = completeStandardResolutionRestricted H` and the standard complete
resolution `Q = completeStandardResolution k ↥H`, the exact occurrence inside
`Foundations.tateCohomologyCoindIso B 0` — intertwines the two degree-`0`
invariants surjections `restrictedHomZeroπ B` (on `Hom_H(P.complex.op, B)`, with
domain `(Ind^{↥H}_G B)ᴳ`) and `standardHomZeroπ B` (on `Hom_H(Q.complex.op, B)`,
with domain `Bᴴ`) via the `Res ⊣ Coind` invariants adjunction iso, i.e. the
evaluation-at-`1` map `Foundations.shEval1 H B : (Ind^{↥H}_G B)ᴳ → Bᴴ`.  In other
words, on the two invariants presentations `homologyIsoOp` at degree `0` is the
canonical (adjunction) identity on `Bᴴ`.

This is the parent deliverable of `profinite-cohom-18-5-2-1-1-2-1-1-1-2`.  The
proof combines the two degree-`0` bridge-compatibility handles
(`tateZeroπ_comp_homologyMap_tateComplexCoindHomIso` for the coinduced side,
`tateZeroπ_comp_homologyMap_tateComplexStandardHomIso` for the standard side)
with the degree-`0` `tateZeroπ`-form of the Tate–Shapiro isomorphism
(`tateZeroπ_comp_tateCohomologyCoindIso`, evaluation-at-`1`): unfolding
`tateCohomologyCoindIso B 0` as `homology(coindHomIso) ≫ homologyIsoOp ≫
homology(standardHomIso)⁻¹` lets the two Hom-complex handles be substituted for
the `tateZeroπ`-composites and the transport pinned to `shEval1`. -/
set_option backward.isDefEq.respectTransparency false in
/-- **Degree-`0` `π`-compatibility of the resolution-independence iso** — see above. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:shapiro (Prop. 1.13)
theorem homologyIsoOp_zero_intertwines_homZeroπ [instG : DecidableEq G]
    [instH : DecidableEq ↥H] :
    restrictedHomZeroπ B ≫
        (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
          (completeStandardResolutionRestricted (k := k) H)
          (completeStandardResolution k ↥H) 0).hom
      = ModuleCat.ofHom (CFT.Foundations.shEval1 H B) ≫ standardHomZeroπ B := by
  -- `DecidableEq` is a subsingleton, so we may replace the ambient instances by
  -- the `Classical.decEq` ones baked into `tateCohomologyCoindIso`; this makes the
  -- degree-`0` unfolding of `tateCohomologyCoindIso` definitionally match the
  -- bridge isos appearing after the compatibility rewrites (avoiding an expensive
  -- cross-instance `isDefEq`).
  obtain rfl : instG = Classical.decEq G := Subsingleton.elim _ _
  -- Re-register `DecidableEq G` (the `obtain rfl` substituted the section binder).
  let iG : DecidableEq G := Classical.decEq G
  -- `tateCohomologyCoindIso` derives its `DecidableEq ↥H` instance from
  -- `DecidableEq G` (via `Subtype.instDecidableEq`), NOT from a standalone
  -- `Classical.decEq ↥H`; pin the same derived instance so the `hdef`/factor
  -- unfoldings below match the def definitionally.
  obtain rfl : instH = (Subtype.instDecidableEq : DecidableEq (↥H)) :=
    Subsingleton.elim _ _
  let iH : DecidableEq (↥H) := Subtype.instDecidableEq
  -- Replace both invariants handles by their degree-`0` bridge composites.
  rw [← CFT.Foundations.tateZeroπ_comp_homologyMap_tateComplexCoindHomIso B,
      ← CFT.Foundations.tateZeroπ_comp_homologyMap_tateComplexStandardHomIso B]
  -- `homology(coindHomIso) ≫ homologyIsoOp = tateCohomologyCoindIso ≫ homology(standardHomIso)`.
  have hfactor :
      (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
            (tateComplexCoindHomIso B).hom ≫
          (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
            (completeStandardResolutionRestricted (k := k) H)
            (completeStandardResolution k ↥H) 0).hom
        = (tateCohomologyCoindIso B 0).hom ≫
          (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
            (tateComplexStandardHomIso B).hom := by
    have hdef : (tateCohomologyCoindIso B 0).hom
        = (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
              (tateComplexCoindHomIso B).hom ≫
            (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
              (completeStandardResolutionRestricted (k := k) H)
              (completeStandardResolution k ↥H) 0).hom ≫
            (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
              (tateComplexStandardHomIso B).inv := rfl
    have hcd :
        (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
              (tateComplexStandardHomIso B).inv ≫
            (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
              (tateComplexStandardHomIso B).hom
          = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id]
    rw [hdef, Category.assoc, Category.assoc, hcd]
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm
  rw [Category.assoc, hfactor, ← Category.assoc,
      tateZeroπ_comp_tateCohomologyCoindIso, Category.assoc]

/-! ## Degree-0 invariants presentation of the restricted Tate complex

The final degree-`0` handle for the resolution-independence / Tate–Shapiro bridge
`CFT.Foundations.restrictedTateComplexHomologyIso A H`
(`= CFT.Foundations.tateCohomologyCoindIso (Rep.res H.subtype A)`).  We deliver an
*honest* invariants presentation `restrictedTateZeroπ A H` of the restricted Tate
complex together with its degree-`0` compatibility with the bridge iso.

Note on placement: the parent task named `CFT/Foundations/TateChangeOfGroup.lean`
as the target file, but the load-bearing prerequisite
`tateZeroπ_comp_tateCohomologyCoindIso` (and the two sibling bridge readings)
live in *this* module, which imports `TateChangeOfGroup`.  Putting these
declarations in `TateChangeOfGroup.lean` would create an import cycle, so they are
assembled here (packaging is at the implementer's discretion). -/

section RestrictedTateZero

omit [Finite G] in
/-- **Degree-`0` Shapiro invariants iso for the restricted coefficient module.**
The evaluation-at-`1` map `shEval1 H (Res A) : (Coind (Res A))ᴳ → (Res A)ᴴ` is an
isomorphism: it is the degree-`0` reading of the Shapiro isomorphism `sh H (Res A) 0`
conjugated by the two `H0Iso` invariants identifications (`CFT.Foundations.sh_zero`),
hence a composite of isomorphisms. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — degree-0 Shapiro iso is eval-at-1
theorem shEval1_res_isIso (A : Rep.{u} k G) (H : Subgroup G) :
    IsIso (ModuleCat.ofHom (CFT.Foundations.shEval1 H (Rep.res H.subtype A))) := by
  rw [← CFT.Foundations.sh_zero H (Rep.res H.subtype A)]
  infer_instance

/-- **Degree-`0` invariants presentation of the restricted Tate complex.**
A canonical surjection `(Res A)ᴴ = (Rep.res H.subtype A).ρ.invariants →
(restrictedTateComplex A H).homology 0`, analogous to
`CFT.ProfiniteCohomology.tateZeroπ`.  Since
`restrictedTateComplex A H = tateComplex (Coind (Res A))` definitionally, its
degree-`0` homology is the Tate degree-`0` group `Ĥ⁰(G, Coind (Res A))`, presented
by `tateZeroπ (Coind (Res A))` on `(Coind (Res A))ᴳ`; we transport that honest
presentation across the Shapiro invariants iso `shEval1 H (Res A)` to obtain a
presentation on `(Res A)ᴴ`.  This is NOT the circular composite
`tateZeroπ (Res A) ≫ (bridge 0).inv`: it references only the honest `tateZeroπ`
of the coinduced Tate complex and the Shapiro degree-`0` invariants iso. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — degree-0 invariants presentation
noncomputable def restrictedTateZeroπ (A : Rep.{u} k G) (H : Subgroup G) [Finite ↥H] :
    ModuleCat.of k (Rep.res H.subtype A).ρ.invariants ⟶
      (CFT.Foundations.restrictedTateComplex A H).homology 0 :=
  haveI := shEval1_res_isIso A H
  CategoryTheory.inv (ModuleCat.ofHom (CFT.Foundations.shEval1 H (Rep.res H.subtype A))) ≫
    tateZeroπ (Rep.coind H.subtype (Rep.res H.subtype A))
attribute [implicit_reducible] restrictedTateZeroπ


-- Seam-marker placement: the `set_option` below has to sit within the three lines above the
-- declaration for `dashboard/tools/seamcheck.py` to register the seam as *declared*, and the
-- parser forbids `set_option … in` between a docstring and its declaration (TechDebt Part I §9,
-- trap 1).  So the docstring prose is kept verbatim in the block just above and the declaration's
-- own docstring is one line.
/-! **Degree-`0` bridge compatibility.**  The honest invariants presentation
`restrictedTateZeroπ A H` of the restricted Tate complex, followed by the
resolution-independence / Tate–Shapiro bridge iso
`restrictedTateComplexHomologyIso A H` at degree `0`, is exactly the standard
invariants presentation `tateZeroπ (Res A)` of `Ĥ⁰(H, Res A)`.

Since `restrictedTateComplexHomologyIso A H 0 = tateCohomologyCoindIso (Res A) 0`
definitionally, this cancels the Shapiro iso `shEval1` used to define
`restrictedTateZeroπ` against the degree-`0` `tateZeroπ`-form of the bridge
(`tateZeroπ_comp_tateCohomologyCoindIso`, evaluation-at-`1` = `shEval1`).  This is
the non-sorry degree-`0` handle requested by
`profinite-cohom-18-5-2-1-1-2-1-1-1`, unblocking the coset-sum reduction of
`tateZeroπ_comp_tateCor_zero`. -/
set_option backward.isDefEq.respectTransparency false in
/-- **Degree-`0` bridge compatibility** — see above. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:shapiro (Prop. 1.13)
theorem restrictedTateZeroπ_comp_restrictedTateComplexHomologyIso
    (A : Rep.{u} k G) (H : Subgroup G) [Finite ↥H] :
    restrictedTateZeroπ A H ≫
        (CFT.Foundations.restrictedTateComplexHomologyIso A H 0).hom
      = tateZeroπ (Rep.res H.subtype A) := by
  have := shEval1_res_isIso A H
  rw [restrictedTateZeroπ,
    show (CFT.Foundations.restrictedTateComplexHomologyIso A H 0)
        = tateCohomologyCoindIso (Rep.res H.subtype A) 0 from rfl,
    Category.assoc, tateZeroπ_comp_tateCohomologyCoindIso H (Rep.res H.subtype A),
    ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

/-- **Degree-`0` coset-sum identity on invariants.**  The invariants map induced by
the finite-index trace `coindResTrace A H : Coind (Res A) ⟶ A` factors through the
degree-`0` Shapiro evaluation-at-`1` iso `shEval1 H (Res A)` and the coset-sum
`corInvariants A H`.  Concretely, a `G`-invariant `x ∈ (Coind (Res A))ᴳ` is a
*constant* function `G → A` (invariance under right translation by all of `G`), so
its trace `Σ_{c ∈ H\G} c̄⁻¹ · x(c̄)` equals `Σ_{c} c̄⁻¹ · x(1) = corInvariants (x 1)`,
and `x 1 = shEval1 x`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-0 shadow of the trace
-- Length (46 lines, PORT_STANDARD rule 7).  Necessary? Yes: it is three element-level computations
-- (`hconst`: a `G`-invariant coinduced element is a constant function; `htrace`: the underlying
-- value
-- of the coset-sum trace; `hcor`: the value of `corInvariants ∘ shEval1`) and then
-- `Finset.sum_congr`.
-- A general lemma to extract?  `hconst` is the only reusable one ("an invariant of `coind` is
-- constant"), and it belongs next to `Rep.coind`/`shEval1` in the landed Foundations modules
-- (tasks/port-profinitecohomology-l01-6-1.yaml, step 2).  Strategy?  Direct; the `change` steps are
-- the visible marker of the declared seam (`coindResTrace`/`corInvariants` are tactic-built maps),
-- not a defeq ladder standing in for a rewrite.
theorem coeffInvariantsMap_coindResTrace_eq (A : Rep.{u} k G) (H : Subgroup G)
    [Finite ↥H] :
    coeffInvariantsMap (CFT.Foundations.coindResTrace A H)
      = CFT.Foundations.corInvariants A H ∘ₗ
          CFT.Foundations.shEval1 H (Rep.res H.subtype A) := by
  set_option backward.isDefEq.respectTransparency false in
  classical
  let : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
  ext x
  -- `x.1 : G → A` is a constant function: `x.1 g = x.1 1`.
  have hconst : ∀ g : G, (x.1.1 : G → A.V) g = (x.1.1 : G → A.V) 1 := by
    intro g
    have hg := (Representation.mem_invariants _ _).1 x.2 g⁻¹
    have h2 := congrArg
      (fun z : ((Rep.res H.subtype A).ρ).coindV H.subtype => z.1 g) hg
    have hact : (((Rep.coind H.subtype (Rep.res H.subtype A)).ρ g⁻¹) x.1).1 g
        = x.1.1 (g * g⁻¹) := rfl
    rw [hact, mul_inv_cancel] at h2
    exact h2.symm
  -- Underlying value of the trace on `x.1` is the coset sum.
  have htrace : (CFT.Foundations.coindResTrace A H).hom.toLinearMap (x.1 : _)
      = ∑ q : Quotient (QuotientGroup.rightRel H),
          A.ρ (q.out)⁻¹ (x.1.1 q.out) := by
    change (∑ q : Quotient (QuotientGroup.rightRel H),
        A.ρ (q.out)⁻¹ ∘ₗ LinearMap.proj (R := k) q.out ∘ₗ
          (((Rep.res H.subtype A).ρ).coindV H.subtype).subtype) (x.1) = _
    rw [LinearMap.sum_apply]
    rfl
  -- Value of `corInvariants` on `shEval1 x`.
  have hcor : (CFT.Foundations.corInvariants A H
        (CFT.Foundations.shEval1 H (Rep.res H.subtype A) x) : A.V)
      = ∑ q : Quotient (QuotientGroup.rightRel H),
          A.ρ (q.out)⁻¹ (x.1.1 1) := by
    change (∑ q : Quotient (QuotientGroup.rightRel H), A.ρ (q.out)⁻¹)
        (CFT.Foundations.shEval1 H (Rep.res H.subtype A) x : A.V) = _
    rw [LinearMap.sum_apply]
    rfl
  -- Assemble.
  rw [coeffInvariantsMap_coe, LinearMap.comp_apply]
  change (CFT.Foundations.coindResTrace A H).hom.toLinearMap (x.1)
      = (CFT.Foundations.corInvariants A H
          (CFT.Foundations.shEval1 H (Rep.res H.subtype A) x) : A.V)
  rw [htrace, hcor]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [hconst q.out]

-- Seam-marker placement: the `set_option` below has to sit within the three lines above the
-- declaration for `dashboard/tools/seamcheck.py` to register the seam as *declared*, and the
-- parser forbids `set_option … in` between a docstring and its declaration (TechDebt Part I §9,
-- trap 1).  So the docstring prose is kept verbatim in the block just above and the declaration's
-- own docstring is one line.
/-! **Degree-`0` invariants form of the Tate corestriction**
(`foundations:tate-cor-res`, Prop. 1.20).  On the invariants presentation the
corestriction `tateCor A H 0` is induced by the coset-sum `corInvariants A H`:

  `tateZeroπ (A↓H) ≫ tateCor A H 0 = corInvariants ≫ tateZeroπ A`.

This is the theorem stated (as a `sorry`) in `CFT/Foundations/TateChangeOfGroup.lean`;
it is assembled here (keeping the name `CFT.Foundations.tateZeroπ_comp_tateCor_zero`)
because its proof consumes the degree-`0` bridge compatibility
`restrictedTateZeroπ_comp_restrictedTateComplexHomologyIso` and the degree-`0`
coefficient naturality `tateZeroπ_comp_tateCohomologyFunctor_map`, which live in
modules importing `TateChangeOfGroup` (see the relocation note there).

Proof: unfold `tateCor A H 0 = (bridge 0).inv ≫ homologyMap (restrictedCor) 0`,
rewrite `tateZeroπ (Res A) = restrictedTateZeroπ ≫ (bridge 0).hom` and cancel the
bridge iso; `homologyMap (restrictedCor) 0 = (tateCohomologyFunctor 0).map
(coindResTrace)` is definitional, so degree-`0` coefficient naturality reduces the
goal to the invariants identity `coeffInvariantsMap_coindResTrace_eq`. -/
-- The proof lives in this locally-named lemma because `dashboard/tools/seamcheck.py` cannot
-- attach a marker to a `_root_.`-prefixed declaration (it looks the declaration up by name
-- suffix, and the source name is `_root_.CFT.Foundations.…`), so the declared seam would be
-- invisible on the exported theorem below; the exported theorem is then a term alias, which
-- needs no defeq step of its own.
set_option backward.isDefEq.respectTransparency false in
/-- Degree-`0` invariants form of `tateCor` — the proof of
`CFT.Foundations.tateZeroπ_comp_tateCor_zero` below. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-0 invariants form of tateCor
theorem tateZeroπ_comp_tateCor_zero_aux
    (A : Rep.{u} k G) (H : Subgroup G) [Finite ↥H] :
    tateZeroπ (Rep.res H.subtype A) ≫ CFT.Foundations.tateCor A H 0 =
      ModuleCat.ofHom (CFT.Foundations.corInvariants A H) ≫ tateZeroπ A := by
  have := shEval1_res_isIso A H
  -- (1) Cancel the bridge iso: `bridge.hom ≫ tateCor A H 0 = homologyMap (restrictedCor) 0`.
  have htateCor : CFT.Foundations.tateCor A H 0 =
      (CFT.Foundations.restrictedTateComplexHomologyIso A H 0).inv ≫
        HomologicalComplex.homologyMap (CFT.Foundations.restrictedCor A H) 0 := rfl
  have hbt : (CFT.Foundations.restrictedTateComplexHomologyIso A H 0).hom ≫
        CFT.Foundations.tateCor A H 0
      = HomologicalComplex.homologyMap (CFT.Foundations.restrictedCor A H) 0 := by
    rw [htateCor, Iso.hom_inv_id_assoc]
  have hrz : restrictedTateZeroπ A H =
      CategoryTheory.inv (ModuleCat.ofHom (CFT.Foundations.shEval1 H (Rep.res H.subtype A)))
        ≫ tateZeroπ (Rep.coind H.subtype (Rep.res H.subtype A)) := rfl
  -- (2) Rewrite `tateZeroπ (Res A)` via the bridge compatibility and cancel.
  rw [← restrictedTateZeroπ_comp_restrictedTateComplexHomologyIso A H, Category.assoc, hbt]
  -- (3) `homologyMap (restrictedCor) 0 = (tateCohomologyFunctor 0).map (coindResTrace)`
  -- (definitional: `restrictedCor = tateComplex.map (coindResTrace)`); normalise the
  -- objects to functor form so the naturality rewrite applies.
  change restrictedTateZeroπ A H ≫
      (_root_.tateCohomologyFunctor 0).map (CFT.Foundations.coindResTrace A H)
    = ModuleCat.ofHom (CFT.Foundations.corInvariants A H) ≫ tateZeroπ A
  -- (4) Degree-0 coefficient naturality + the invariants identity.
  rw [hrz, Category.assoc,
      tateZeroπ_comp_tateCohomologyFunctor_map (CFT.Foundations.coindResTrace A H),
      ← Category.assoc, congrArg ModuleCat.ofHom (coeffInvariantsMap_coindResTrace_eq A H),
      ModuleCat.ofHom_comp, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

/-- **Degree-`0` invariants form of `tateCor`** — see above. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-0 invariants form of tateCor
theorem _root_.CFT.Foundations.tateZeroπ_comp_tateCor_zero
    (A : Rep.{u} k G) (H : Subgroup G) [Finite ↥H] :
    tateZeroπ (Rep.res H.subtype A) ≫ CFT.Foundations.tateCor A H 0 =
      ModuleCat.ofHom (CFT.Foundations.corInvariants A H) ≫ tateZeroπ A :=
  tateZeroπ_comp_tateCor_zero_aux A H

end RestrictedTateZero

end CFT.ProfiniteCohomology
