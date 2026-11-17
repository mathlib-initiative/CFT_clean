/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Tate

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.ChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso


/-!
# Group-relabeling (compatible-pair) naturality of the Tate cup product `tateCup`

`CFT/Cup/Tate.lean` builds the unique Tate cup family `groupCohomology.tateCup` on a
finite group `G`.  `CFT/Foundations/TateGroupIso.lean` builds the
change-of-group isomorphism `tateCohomologyIsoOfCompatiblePair` induced by a
group isomorphism `e : H₁ ≃* H₂` together with a compatible coefficient
isomorphism `φ : Res_e B ≅ A`, and proves it is natural in the coefficient
module (`tateCohomologyIsoOfCompatiblePair_naturality`) and commutes with the
Tate connecting map (`tateCohomologyIsoOfCompatiblePair_δ_naturality`).

This module supplies the **transport-naturality of the Tate cup product** across
such a compatible pair: cupping on `H₂` and then transporting the three factors
along `tateCohomologyIsoOfCompatiblePair` agrees with cupping on `H₁`, with the
coefficient pairings matched through the tensor coefficient morphism
`groupCohomology.cupCoeff`.

This is the reusable core behind the finite-layer transported deflation–cup
square `profiniteLayerCup_deflation_square` (blueprint `cor:profinite-cup-pairing`
/ `prop:profinite-cup-deflation-cup`), where `e = infTransEquiv` is the
third-isomorphism relabeling `(G/W)/(U/W) ≃* G/U` and the coefficient isos are
`infTransCoeffIso`.

## Main result

* `groupCohomology.tateCup_compatiblePair` — for a group iso `e : H₁ ≃* H₂`, reps
  `A B C : Rep k H₂`, reps `A' B' C' : Rep k H₁`, compatible coefficient isos
  `φA : Res_e A ≅ A'`, `φB : Res_e B ≅ B'`, `φC : Res_e C ≅ C'`, and pairings
  `φ : A ⊗ B ⟶ C`, `φ' : A' ⊗ B' ⟶ C'` matched through `cupCoeff`, the Tate cup
  product on `H₁` equals the `H₂` cup conjugated by the three
  `tateCohomologyIsoOfCompatiblePair` isomorphisms.

## Proof strategy (deferred)

`tateCup` is characterised uniquely by `IsTateCup` (blueprint `cup:tate`).  The
family on `H₁` obtained by conjugating the `H₂` family through
`tateCohomologyIsoOfCompatiblePair` again satisfies `IsTateCup` — its
functoriality is `tateCohomologyIsoOfCompatiblePair_naturality`, its degree-`0`
clause is the invariants-pairing compatibility of the relabeling, and its two
`δ`-clauses are `tateCohomologyIsoOfCompatiblePair_δ_naturality` — so by
`isTateCup_unique` it coincides with `tateCup` on `H₁`.  This assembly is
deferred to the proof child.
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct

namespace groupCohomology

universe u

-- Route P (p15-finite-refactor-2): hypothesis binders [Fintype Hᵢ] -> [Finite Hᵢ].
-- Faithful generalization of the [Fintype G] finite-group axis (the diamond source):
-- the upstream Tate stack (`groupCohomology.tateCup`, `TateCohomology.TateGroupIso`) now
-- takes `[Finite _]` and obtains any enumeration internally via `Fintype.ofFinite`.
variable {k : Type u} [CommRing k] {H₁ H₂ : Type u}
  [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]

-- `Fintype` out of `[Finite]`: `port-source` obtained it from the qualified
-- `TateCohomology.tateCohomology(Functor)` abbrevs (whose file carried a file-level
-- `attribute [local instance] Fintype.ofFinite`); those are retired in favour of Mathlib's
-- root `tateCohomology(Functor)`, which take `[Fintype _]`.  A named `local instance` supplies the
-- same `Fintype.ofFinite` datum (idiom of `CFT/Foundations/TateGroupIso.lean`).
noncomputable local instance
    instFintypeOfFiniteLocal_RepresentationTheory_Homological_GroupCohomology_Cup_TateGroupIso
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **The group-relabeling of a coefficient pairing.**  For a group isomorphism
`e : H₁ ≃* H₂` and a pairing `φ : A ⊗ B ⟶ C` of `H₂`-representations, the same
underlying `k`-bilinear map is a pairing
`Res_e A ⊗ Res_e B ⟶ Res_e C` of the restricted `H₁`-representations: the tensor
of restricted actions `(Res_e A ⊗ Res_e B).ρ h` is `(A ⊗ B).ρ (e h)`, for which
`φ` is equivariant. -/
-- blueprint.tex cup:tate transported along foundations:conj (Prop. 1.18)
@[implicit_reducible]
noncomputable def relabelTatePairing (e : H₁ ≃* H₂) {A B C : Rep k H₂}
    (φ : A ⊗ B ⟶ C) :
    (Rep.resFunctor.{u} e.toMonoidHom).obj A ⊗ (Rep.resFunctor.{u} e.toMonoidHom).obj B ⟶
      (Rep.resFunctor.{u} e.toMonoidHom).obj C :=
  Rep.ofHom ⟨φ.hom.toLinearMap, fun h => by
    apply TensorProduct.ext'
    intro a b
    have key := congrArg (fun L : (A ⊗ B : Rep k H₂) →ₗ[k] C => L (a ⊗ₜ[k] b))
      (φ.hom.2 (e h))
    simp only [LinearMap.coe_comp, Function.comp_apply] at key
    have hL : (((Rep.resFunctor.{u} e.toMonoidHom).obj A
            ⊗ (Rep.resFunctor.{u} e.toMonoidHom).obj B).ρ h) (a ⊗ₜ[k] b)
        = ((A ⊗ B : Rep k H₂).ρ (e h)) (a ⊗ₜ[k] b) := by
      rw [Rep.tensor_ρ, Rep.tensor_ρ, Representation.tprod_apply, Representation.tprod_apply,
        TensorProduct.map_tmul, TensorProduct.map_tmul, Rep.res_obj_ρ, Rep.res_obj_ρ]
      rfl
    have hR : (((Rep.resFunctor.{u} e.toMonoidHom).obj C).ρ h) (φ.hom.toLinearMap (a ⊗ₜ[k] b))
        = (C.ρ (e h)) (φ.hom.toLinearMap (a ⊗ₜ[k] b)) := by
      rw [Rep.res_obj_ρ]; rfl
    change φ.hom.toLinearMap
        (((Rep.resFunctor.{u} e.toMonoidHom).obj A ⊗ (Rep.resFunctor.{u} e.toMonoidHom).obj B).ρ h
          (a ⊗ₜ[k] b))
      = ((Rep.resFunctor.{u} e.toMonoidHom).obj C).ρ h (φ.hom.toLinearMap (a ⊗ₜ[k] b))
    rw [hL, hR]
    exact key⟩

omit [Finite H₁] [Finite H₂] in
/-- `relabelTatePairing e φ` has the underlying linear map of `φ`. -/
-- blueprint.tex cup:tate transported along foundations:conj (Prop. 1.18)
@[simp] lemma relabelTatePairing_hom_toLinearMap (e : H₁ ≃* H₂) {A B C : Rep k H₂}
    (φ : A ⊗ B ⟶ C) :
    (relabelTatePairing e φ).hom.toLinearMap = φ.hom.toLinearMap := rfl

omit [Finite H₁] [Finite H₂] in
/-- **Naturality of `relabelTatePairing` in the coefficient morphisms.**  A
commuting square of `H₂`-pairings `tensorHom f₁ f₂ ≫ φ = φ₂ ≫ g` restricts (along
`e`) to a commuting square of the relabeled `H₁`-pairings.  Both sides share the
same underlying `k`-multilinear map, so this is the naturality already witnessed
by `φ` on the nose. -/
-- blueprint.tex cup:tate transported along foundations:conj (Prop. 1.18)
lemma relabelTatePairing_naturality (e : H₁ ≃* H₂) {A A' B B' C C' : Rep k H₂}
    (f1 : A ⟶ A') (f2 : B ⟶ B') (g : C ⟶ C')
    (φ : A' ⊗ B' ⟶ C') (φ2 : A ⊗ B ⟶ C)
    (h : MonoidalCategory.tensorHom f1 f2 ≫ φ = φ2 ≫ g) :
    MonoidalCategory.tensorHom ((Rep.resFunctor.{u} e.toMonoidHom).map f1)
        ((Rep.resFunctor.{u} e.toMonoidHom).map f2) ≫ relabelTatePairing e φ
      = relabelTatePairing e φ2 ≫ (Rep.resFunctor.{u} e.toMonoidHom).map g := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  have key := congr(($h).hom.toLinearMap (a ⊗ₜ[k] b))
  simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, Rep.hom_tensorHom,
    Representation.IntertwiningMap.toLinearMap_tensor,
    relabelTatePairing_hom_toLinearMap, Rep.resMap_hom_toLinearMap] at key ⊢
  exact key

/-- **Degree bookkeeping for the transported Tate cohomology isomorphisms.**  The
canonical (identity-coefficient) compatible-pair isomorphisms
`tateCohomologyIsoOfCompatiblePair e (Iso.refl (Res X))` conjugate an `eqToHom`
degree-reindexing on the restricted cohomology to the corresponding `eqToHom` on
the original cohomology.  This carries the `δ`-degree bookkeeping past the
conjugating isos in `tateCupOfRelabel_isTateCup`. -/
-- blueprint.tex cup:tate transported along foundations:conj (Prop. 1.18)
lemma isoDeg_eqToHom (e : H₁ ≃* H₂) (X : Rep k H₂) {m n : ℤ} (h : m = n) :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj X)) m).hom
        ≫ eqToHom (by rw [h] :
            tateCohomology ((Rep.resFunctor.{u} e.toMonoidHom).obj X) m
              = tateCohomology ((Rep.resFunctor.{u} e.toMonoidHom).obj X) n)
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj X)) n).inv
      = eqToHom (by rw [h] :
          tateCohomology X m = tateCohomology X n) := by
  subst h
  simp

omit [Finite H₁] [Finite H₂] in
/-- `relabelTatePairing_naturality` with the identity in the right slot: a square
`tensorHom f (𝟙 B) ≫ φ = φ₂ ≫ g` restricts to the square of relabeled pairings with
`𝟙 (Res_e B)` in the right slot (`Functor.map_id` already applied). -/
-- blueprint.tex cup:tate transported along foundations:conj (Prop. 1.18)
lemma relabelTatePairing_naturality_left (e : H₁ ≃* H₂) {A A' B C C' : Rep k H₂}
    (f : A ⟶ A') (g : C ⟶ C') (φ : A' ⊗ B ⟶ C') (φ₂ : A ⊗ B ⟶ C)
    (h : MonoidalCategory.tensorHom f (𝟙 B) ≫ φ = φ₂ ≫ g) :
    MonoidalCategory.tensorHom ((Rep.resFunctor.{u} e.toMonoidHom).map f)
        (𝟙 ((Rep.resFunctor.{u} e.toMonoidHom).obj B)) ≫ relabelTatePairing e φ
      = relabelTatePairing e φ₂ ≫ (Rep.resFunctor.{u} e.toMonoidHom).map g := by
  have h' := relabelTatePairing_naturality e f (𝟙 B) g φ φ₂ h
  rwa [CategoryTheory.Functor.map_id] at h'

omit [Finite H₁] [Finite H₂] in
/-- `relabelTatePairing_naturality` with the identity in the left slot (mirror of
`relabelTatePairing_naturality_left`). -/
-- blueprint.tex cup:tate transported along foundations:conj (Prop. 1.18)
lemma relabelTatePairing_naturality_right (e : H₁ ≃* H₂) {A B B' C C' : Rep k H₂}
    (f : B ⟶ B') (g : C ⟶ C') (φ : A ⊗ B' ⟶ C') (φ₂ : A ⊗ B ⟶ C)
    (h : MonoidalCategory.tensorHom (𝟙 A) f ≫ φ = φ₂ ≫ g) :
    MonoidalCategory.tensorHom (𝟙 ((Rep.resFunctor.{u} e.toMonoidHom).obj A))
        ((Rep.resFunctor.{u} e.toMonoidHom).map f) ≫ relabelTatePairing e φ
      = relabelTatePairing e φ₂ ≫ (Rep.resFunctor.{u} e.toMonoidHom).map g := by
  have h' := relabelTatePairing_naturality e (𝟙 A) f g φ φ₂ h
  rwa [CategoryTheory.Functor.map_id] at h'

/-- `tateCohomologyIsoOfCompatiblePair_δ_naturality` for the canonical
(identity-coefficient) compatible pair between a short exact sequence `S` of
`H₂`-representations and its restriction `Res_e S`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
lemma tateCohomologyIsoOfCompatiblePair_refl_δ (e : H₁ ≃* H₂)
    {S : ShortComplex (Rep k H₂)} (hS : S.ShortExact) (n : ℤ) :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj S.X₃)) n).hom
        ≫ TateCohomology.δ ((Rep.shortExact_res (k := k) e.toMonoidHom).2 hS) n
      = TateCohomology.δ hS n
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj S.X₁)) (n + 1)).hom :=
  TateCohomology.tateCohomologyIsoOfCompatiblePair_δ_naturality e
    ((Rep.shortExact_res (k := k) e.toMonoidHom).2 hS) hS
    (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj S.X₁))
    (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj S.X₂))
    (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj S.X₃))
    (by aesop_cat) (by aesop_cat) n

/-- The connecting map of `Res_e S` is the connecting map of `S` conjugated by the
canonical compatible-pair isomorphisms (`tateCohomologyIsoOfCompatiblePair_refl_δ`
solved for the restricted `δ`). -/
-- blueprint.tex foundations:conj (Prop. 1.18)
lemma tateCohomologyIsoOfCompatiblePair_refl_conj_δ (e : H₁ ≃* H₂)
    {S : ShortComplex (Rep k H₂)} (hS : S.ShortExact) (n : ℤ) :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj S.X₃)) n).inv
        ≫ TateCohomology.δ hS n
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj S.X₁)) (n + 1)).hom
      = TateCohomology.δ ((Rep.shortExact_res (k := k) e.toMonoidHom).2 hS) n :=
  (Iso.inv_comp_eq _).2 (tateCohomologyIsoOfCompatiblePair_refl_δ e hS n).symm

/-- The canonical compatible-pair isomorphism followed by a coefficient isomorphism
`φ : Res_e X ≅ Y` is the compatible-pair isomorphism of `φ`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
lemma tateCohomologyIsoOfCompatiblePair_refl_hom_comp_map (e : H₁ ≃* H₂) (X : Rep k H₂)
    {Y : Rep k H₁} (φ : (Rep.resFunctor.{u} e.toMonoidHom).obj X ≅ Y) (n : ℤ) :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj X)) n).hom
        ≫ (tateCohomologyFunctor n).map φ.hom
      = (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ n).hom := by
  have h := TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality e
    (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj X)) φ (𝟙 X) φ.hom (by aesop_cat) n
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h.symm

/-- `tateCohomologyIsoOfCompatiblePair_refl_hom_comp_map` solved for the canonical
isomorphism. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
lemma tateCohomologyIsoOfCompatiblePair_refl_hom_eq (e : H₁ ≃* H₂) (X : Rep k H₂)
    {Y : Rep k H₁} (φ : (Rep.resFunctor.{u} e.toMonoidHom).obj X ≅ Y) (n : ℤ) :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj X)) n).hom
      = (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ n).hom
        ≫ (tateCohomologyFunctor n).map φ.inv := by
  rw [← tateCohomologyIsoOfCompatiblePair_refl_hom_comp_map e X φ n, Category.assoc,
    ← (tateCohomologyFunctor n).map_comp, φ.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- **The transported Tate cup family over `H₂`.**  For a group isomorphism
`e : H₁ ≃* H₂`, the Tate cup product on `H₁` (at the restricted coefficients
`Res_e A, Res_e B, Res_e C` with the relabeled pairing `relabelTatePairing e φ`),
conjugated by the canonical (identity-coefficient) compatible-pair isomorphisms
`tateCohomologyIsoOfCompatiblePair e (Iso.refl (Res_e ·))`, is again a family of
cup products on Tate cohomology over `H₂`.  By uniqueness of `IsTateCup`
(`isTateCup_unique`) it coincides with `tateCup (G := H₂)`; this is the engine of
`tateCup_compatiblePair`. -/
-- blueprint.tex cup:tate (Prop. 2.13) transported along foundations:conj (Prop. 1.18)
@[implicit_reducible]
noncomputable def tateCupOfRelabel (e : H₁ ≃* H₂) : TateCupFamily k H₂ :=
  fun A B C φ p q =>
    MonoidalCategory.tensorHom
        (TateCohomology.tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj A)) p).hom
        (TateCohomology.tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj B)) q).hom ≫
      tateCup (k := k) (G := H₁) ((Rep.resFunctor.{u} e.toMonoidHom).obj A)
          ((Rep.resFunctor.{u} e.toMonoidHom).obj B)
          ((Rep.resFunctor.{u} e.toMonoidHom).obj C) (relabelTatePairing e φ) p q ≫
        (TateCohomology.tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj C)) (p + q)).inv

omit [Finite H₁] [Finite H₂] in
/-- **Underlying-vector compatibility of the invariants relabeling with `H0Iso`.**
For `e : H₁ ≃* H₂` and `X : Rep k H₂`, the invariants representative of
`relabelH0 e X x` (through `H0Iso` for the restricted rep) is, as a vector in the
(shared) underlying module, the invariants representative of `x` (through `H0Iso`
for `X`).  This is the elementwise reading of `groupCohomology.map_H0Iso_hom_f`
for the change-of-group map `groupCohomology.map e.toMonoidHom (𝟙 (Res_e X)) 0`;
since `e` is an isomorphism the `H₂`- and `H₁`-invariants of the same underlying
module coincide. -/
-- blueprint.tex foundations:conj (Prop. 1.18); consumes Mathlib `map_H0Iso_hom_f`
lemma relabelH0_H0Iso_hom_coe (e : H₁ ≃* H₂) (X : Rep k H₂)
    (x : groupCohomology.H0 X) :
    (((groupCohomology.H0Iso ((Rep.resFunctor.{u} e.toMonoidHom).obj X)).hom
        (TateCohomology.relabelH0 e X x)).1 : X.V)
      = (((groupCohomology.H0Iso X).hom x).1 : X.V) := by
  have h := groupCohomology.map_H0Iso_hom_f_apply (f := e.toMonoidHom)
    (φ := 𝟙 ((Rep.resFunctor.{u} e.toMonoidHom).obj X)) x
  simp only [groupCohomology.shortComplexH0_f] at h
  exact h

omit [Finite H₁] [Finite H₂] in
/-- **Degree-`0` invariants naturality under group relabeling.**  For a group
isomorphism `e : H₁ ≃* H₂` and a pairing `φ : A ⊗ B ⟶ C` of `H₂`-modules, the
degree-`0` invariants cup `invariantsCup` for the relabeled pairing on the
restricted coefficients intertwines, through the invariants relabeling
`TateCohomology.relabelH0`, with the invariants cup for `φ`.  This is the
degree-`0` (invariants-level) content of the compatible-pair naturality; it is
the pairing analogue of `TateCohomology.relabelH0`'s functoriality. -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii) transported along foundations:conj (Prop. 1.18)
theorem invariantsCup_relabelH0_naturality (e : H₁ ≃* H₂)
    (A B C : Rep k H₂) (φ : A ⊗ B ⟶ C) :
    MonoidalCategory.tensorHom (TateCohomology.relabelH0 e A) (TateCohomology.relabelH0 e B) ≫
        invariantsCup ((Rep.resFunctor.{u} e.toMonoidHom).obj A)
          ((Rep.resFunctor.{u} e.toMonoidHom).obj B)
          ((Rep.resFunctor.{u} e.toMonoidHom).obj C) (relabelTatePairing e φ)
      = invariantsCup A B C φ ≫ TateCohomology.relabelH0 e C := by
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun x y => ?_
  -- Move the applications to the `⇑`-coercion form and unfold both invariants cups.
  change (MonoidalCategory.tensorHom (TateCohomology.relabelH0 e A)
          (TateCohomology.relabelH0 e B) ≫
        invariantsCup ((Rep.resFunctor.{u} e.toMonoidHom).obj A)
          ((Rep.resFunctor.{u} e.toMonoidHom).obj B)
          ((Rep.resFunctor.{u} e.toMonoidHom).obj C) (relabelTatePairing e φ)) (x ⊗ₜ[k] y)
      = (invariantsCup A B C φ ≫ TateCohomology.relabelH0 e C) (x ⊗ₜ[k] y)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, invariantsCup_apply, invariantsCup_apply]
  -- The two invariants pairings have the same underlying vector: `relabelTatePairing`
  -- shares `φ`'s bilinear map, and the invariants representatives coincide.
  have hw : (groupCohomology.H0Iso ((Rep.resFunctor.{u} e.toMonoidHom).obj C)).hom
        (TateCohomology.relabelH0 e C ((groupCohomology.H0Iso C).inv
          (invariantsBilin A B C φ ((groupCohomology.H0Iso A).hom x)
            ((groupCohomology.H0Iso B).hom y))))
      = invariantsBilin ((Rep.resFunctor.{u} e.toMonoidHom).obj A)
          ((Rep.resFunctor.{u} e.toMonoidHom).obj B)
          ((Rep.resFunctor.{u} e.toMonoidHom).obj C) (relabelTatePairing e φ)
          ((groupCohomology.H0Iso ((Rep.resFunctor.{u} e.toMonoidHom).obj A)).hom
            (TateCohomology.relabelH0 e A x))
          ((groupCohomology.H0Iso ((Rep.resFunctor.{u} e.toMonoidHom).obj B)).hom
            (TateCohomology.relabelH0 e B y)) := by
    apply Subtype.ext
    rw [relabelH0_H0Iso_hom_coe]
    simp only [CategoryTheory.Iso.inv_hom_id_apply]
    rw [invariantsBilin_coe, invariantsBilin_coe,
      relabelH0_H0Iso_hom_coe, relabelH0_H0Iso_hom_coe]
    rfl
  rw [← hw]
  simp only [CategoryTheory.Iso.hom_inv_id_apply]

/-- Clause (i) (`functorial`) of `IsTateCup` for the transported family `tateCupOfRelabel e`:
conjugate `tateCup_isTateCup.functorial` on `H₁` by the coefficient naturality of the
compatible-pair isomorphisms. -/
-- blueprint.tex cup:tate (Prop. 2.13) transported along foundations:conj (Prop. 1.18)
-- Length (~30 lines, under the 40-line threshold since revision 2 of port-cup-l22-1): the
-- pairing square is `relabelTatePairing_naturality`; the three `natX` are one conjugation each.
theorem tateCupOfRelabel_functorial (e : H₁ ≃* H₂) :
    ∀ {A B C A' B' C' : Rep k H₂} (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C')
      (φ : A ⊗ B ⟶ C) (φ' : A' ⊗ B' ⟶ C')
      (_ : MonoidalCategory.tensorHom fA fB ≫ φ' = φ ≫ fC) (p q : ℤ),
      MonoidalCategory.tensorHom ((tateCohomologyFunctor p).map fA)
          ((tateCohomologyFunctor q).map fB) ≫ tateCupOfRelabel (k := k) e A' B' C' φ' p q =
        tateCupOfRelabel (k := k) e A B C φ p q ≫ (tateCohomologyFunctor (p + q)).map fC := by
  intro A B C A' B' C' fA fB fC φ φ' hsquare p q
  -- Coefficient-module naturality of the conjugating isomorphisms, in each slot.
  have natA := TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality e
    (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj A))
    (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj A')) fA
    ((Rep.resFunctor.{u} e.toMonoidHom).map fA) (by simp) p
  have natB := TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality e
    (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj B))
    (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj B')) fB
    ((Rep.resFunctor.{u} e.toMonoidHom).map fB) (by simp) q
  have natC := TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality e
    (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj C))
    (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj C')) fC
    ((Rep.resFunctor.{u} e.toMonoidHom).map fC) (by simp) (p + q)
  have hfun := (tateCup_isTateCup (k := k) (G := H₁)).functorial
    ((Rep.resFunctor.{u} e.toMonoidHom).map fA) ((Rep.resFunctor.{u} e.toMonoidHom).map fB)
    ((Rep.resFunctor.{u} e.toMonoidHom).map fC) (relabelTatePairing e φ)
    (relabelTatePairing e φ') (relabelTatePairing_naturality e fA fB fC φ' φ hsquare) p q
  have natC' : (tateCohomologyFunctor (p + q)).map ((Rep.resFunctor.{u} e.toMonoidHom).map fC)
      ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj C')) (p + q)).inv
      = (TateCohomology.tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor.{u} e.toMonoidHom).obj C)) (p + q)).inv
        ≫ (tateCohomologyFunctor (p + q)).map fC := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, natC]
  unfold tateCupOfRelabel
  slice_lhs 1 2 => rw [MonoidalCategory.tensorHom_comp_tensorHom, natA, natB,
    ← MonoidalCategory.tensorHom_comp_tensorHom]
  slice_lhs 2 3 => rw [hfun]
  slice_lhs 3 4 => rw [natC']
  simp only [Category.assoc]

/-- Clause (ii) (`degree_zero`) of `IsTateCup` for the transported family
`tateCupOfRelabel e`: the degree-`0` relabeling compatibility of the invariants cup. -/
-- blueprint.tex cup:tate (Prop. 2.13) transported along foundations:conj (Prop. 1.18)
theorem tateCupOfRelabel_degree_zero (e : H₁ ≃* H₂) (A B C : Rep k H₂) (φ : A ⊗ B ⟶ C) :
    MonoidalCategory.tensorHom (TateCohomology.tateH0ToTateZero A)
        (TateCohomology.tateH0ToTateZero B) ≫ tateCupOfRelabel (k := k) e A B C φ 0 0 =
      invariantsCup A B C φ ≫ TateCohomology.tateH0ToTateZero C := by
  -- Unfold the transported family.
  simp only [tateCupOfRelabel]
  -- Fuse `(τA ⊗ τB) ≫ (iA ⊗ iB)` into `((τA ≫ iA) ⊗ (τB ≫ iB))`.
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    TateCohomology.tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero e A,
    TateCohomology.tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero e B,
    ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
    reassoc_of% ((tateCup_isTateCup (k := k) (G := H₁)).degree_zero
      ((Rep.resFunctor.{u} e.toMonoidHom).obj A)
      ((Rep.resFunctor.{u} e.toMonoidHom).obj B)
      ((Rep.resFunctor.{u} e.toMonoidHom).obj C) (relabelTatePairing e φ))]
  -- The output degree is spelled `0 + 0` in the trailing `.inv` but `0` in the `.hom` produced
  -- by the bridge lemma, so `Iso.hom_inv_id` cannot match: move the `.inv` across with
  -- `Iso.comp_inv_eq` instead; the closing `rfl` only identifies `0 + 0` with `0` in `ℤ`
  -- (`with_implicit rfl` passes).
  rw [reassoc_of% (invariantsCup_relabelH0_naturality e A B C φ), ← reassoc_of%
    (TateCohomology.tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero e C)]
  simp only [← Category.assoc]
  rw [Iso.comp_inv_eq]
  rfl

/-- Clause (iii) (`delta_left`) of `IsTateCup` for the transported family
`tateCupOfRelabel e`: conjugate `tateCup_isTateCup.delta_left` on `H₁` by the
`δ`-naturality of the compatible-pair isomorphisms. -/
-- blueprint.tex cup:tate (Prop. 2.13) transported along foundations:conj (Prop. 1.18)
-- Length: the blocks shared with `delta_right` (pairing squares, `δ`-conjugations) are
-- extracted as `relabelTatePairing_naturality_left/right` and
-- `tateCohomologyIsoOfCompatiblePair_refl_δ`/`_refl_conj_δ` (revision 2 of port-cup-l22-1).
theorem tateCupOfRelabel_delta_left (e : H₁ ≃* H₂) :
    ∀ {SA SC : ShortComplex (Rep k H₂)} (hSA : SA.ShortExact)
      (hSC : SC.ShortExact) (B : Rep k H₂)
      (φ : SA.X₂ ⊗ B ⟶ SC.X₂)
      (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
      (_hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ = φ' ≫ SC.f)
      (_hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'') (p q : ℤ),
      MonoidalCategory.tensorHom (TateCohomology.δ hSA p) (𝟙 (tateCohomology B q)) ≫
          tateCupOfRelabel (k := k) e SA.X₁ B SC.X₁ φ' (p + 1) q =
        tateCupOfRelabel (k := k) e SA.X₃ B SC.X₃ φ'' p q ≫ TateCohomology.δ hSC (p + q) ≫
          eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]) := by
  intro SA SC hSA hSC B φ φ' φ'' hf' hf'' p q
  -- The `H₁` clause for the restricted data, and the two `δ`-conjugations.
  have hL1 := (tateCup_isTateCup (k := k) (G := H₁)).delta_left
    ((Rep.shortExact_res (k := k) e.toMonoidHom).2 hSA)
    ((Rep.shortExact_res (k := k) e.toMonoidHom).2 hSC)
    ((Rep.resFunctor.{u} e.toMonoidHom).obj B)
    (relabelTatePairing e φ) (relabelTatePairing e φ') (relabelTatePairing e φ'')
    (relabelTatePairing_naturality_left e SA.f SC.f φ φ' hf')
    (relabelTatePairing_naturality_left e SA.g SC.g φ'' φ hf''.symm).symm p q
  have hδA := tateCohomologyIsoOfCompatiblePair_refl_δ e hSA p
  have hδC' := tateCohomologyIsoOfCompatiblePair_refl_conj_δ e hSC (p + q)
  simp only [tateCupOfRelabel]
  simp only [ShortComplex.map, Rep.resFunctor] at hδA hδC' hL1
  rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, ← hδA,
    show (TateCohomology.tateCohomologyIsoOfCompatiblePair e
            (Iso.refl (Rep.of (B.ρ.comp e.toMonoidHom))) q).hom
          = (TateCohomology.tateCohomologyIsoOfCompatiblePair e
            (Iso.refl (Rep.of (B.ρ.comp e.toMonoidHom))) q).hom ≫ 𝟙 _ from
        (Category.comp_id _).symm,
    ← tensorHom_comp_tensorHom_assoc, reassoc_of% hL1, ← hδC']
  have tailEq := isoDeg_eqToHom e SC.X₁ (show ((p + q) + 1 : ℤ) = (p + 1) + q by ring)
  simp only [Rep.resFunctor] at tailEq
  simp only [Category.assoc]
  rw [tailEq]
  simp only [Category.comp_id]

/-- Clause (iv) (`delta_right`) of `IsTateCup` for the transported family
`tateCupOfRelabel e`: as `tateCupOfRelabel_delta_left`, plus the sign `(-1)ᵖ`. -/
-- blueprint.tex cup:tate (Prop. 2.13) transported along foundations:conj (Prop. 1.18)
-- Length: as `delta_left` (shared blocks extracted); the extra lines resolve the `(-1)ᵖ` sign.
theorem tateCupOfRelabel_delta_right (e : H₁ ≃* H₂) :
    ∀ (A : Rep k H₂) {SB SC : ShortComplex (Rep k H₂)} (hSB : SB.ShortExact)
      (hSC : SC.ShortExact)
      (φ : A ⊗ SB.X₂ ⟶ SC.X₂)
      (φ' : A ⊗ SB.X₁ ⟶ SC.X₁) (φ'' : A ⊗ SB.X₃ ⟶ SC.X₃)
      (_hφ' : MonoidalCategory.tensorHom (𝟙 A) SB.f ≫ φ = φ' ≫ SC.f)
      (_hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom (𝟙 A) SB.g ≫ φ'') (p q : ℤ),
      ((-1 : k) ^ p.natAbs) •
          (tateCupOfRelabel (k := k) e A SB.X₃ SC.X₃ φ'' p q ≫ TateCohomology.δ hSC (p + q) ≫
            eqToHom (by rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring])) =
        MonoidalCategory.tensorHom (𝟙 (tateCohomology A p)) (TateCohomology.δ hSB q) ≫
          tateCupOfRelabel (k := k) e A SB.X₁ SC.X₁ φ' p (q + 1) := by
  intro A SB SC hSB hSC φ φ' φ'' hf' hf'' p q
  -- The `H₁` clause for the restricted data, and the two `δ`-conjugations.
  have hL1 := (tateCup_isTateCup (k := k) (G := H₁)).delta_right
    ((Rep.resFunctor.{u} e.toMonoidHom).obj A)
    ((Rep.shortExact_res (k := k) e.toMonoidHom).2 hSB)
    ((Rep.shortExact_res (k := k) e.toMonoidHom).2 hSC)
    (relabelTatePairing e φ) (relabelTatePairing e φ') (relabelTatePairing e φ'')
    (relabelTatePairing_naturality_right e SB.f SC.f φ φ' hf')
    (relabelTatePairing_naturality_right e SB.g SC.g φ'' φ hf''.symm).symm p q
  have hδB := tateCohomologyIsoOfCompatiblePair_refl_δ e hSB q
  have hδC' := tateCohomologyIsoOfCompatiblePair_refl_conj_δ e hSC (p + q)
  simp only [tateCupOfRelabel]
  simp only [ShortComplex.map, Rep.resFunctor] at hδB hδC' hL1
  rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, ← hδB,
    show (TateCohomology.tateCohomologyIsoOfCompatiblePair e
            (Iso.refl (Rep.of (A.ρ.comp e.toMonoidHom))) p).hom
          = (TateCohomology.tateCohomologyIsoOfCompatiblePair e
            (Iso.refl (Rep.of (A.ρ.comp e.toMonoidHom))) p).hom ≫ 𝟙 _ from
        (Category.comp_id _).symm,
    ← tensorHom_comp_tensorHom_assoc]
  slice_rhs 2 3 => rw [hL1.symm]
  rw [← hδC']
  have tailEq := isoDeg_eqToHom e SC.X₁ (show ((p + q) + 1 : ℤ) = p + (q + 1) by ring)
  simp only [Rep.resFunctor] at tailEq
  -- The RHS `(-1)^p.natAbs • _` carries the `ModuleCat.instSMulHom` `SMul` instance from
  -- `hL1`, on which `Linear.smul_comp`/`comp_smul` will not fire; instead resolve the sign
  -- to `±1` (`neg_one_pow_eq_or`), after which the degree bookkeeping closes as in
  -- `delta_left`.
  rcases neg_one_pow_eq_or k p.natAbs with h | h <;> rw [h]
  · rw [one_smul, one_smul]
    simp only [Category.assoc, tailEq, Category.comp_id]
  · rw [neg_one_smul, neg_one_smul]
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, tailEq,
      Category.comp_id]

/-- The transported family `tateCupOfRelabel e` satisfies `IsTateCup`.  The four
clauses follow from the corresponding clauses of `tateCup_isTateCup` on `H₁`
combined with the naturality lemmas of `tateCohomologyIsoOfCompatiblePair` in the
coefficient module (`..._naturality`) and against `δ` (`..._δ_naturality`), plus
a degree-`0` invariants-relabeling compatibility. -/
-- blueprint.tex cup:tate (Prop. 2.13) transported along foundations:conj (Prop. 1.18)
theorem tateCupOfRelabel_isTateCup (e : H₁ ≃* H₂) :
    IsTateCup (tateCupOfRelabel (k := k) e) where
  functorial := tateCupOfRelabel_functorial e
  degree_zero := tateCupOfRelabel_degree_zero e
  delta_left := tateCupOfRelabel_delta_left e
  delta_right := tateCupOfRelabel_delta_right e

/-- **Compatible-pair (group-relabeling) naturality of the Tate cup product.**

For a group isomorphism `e : H₁ ≃* H₂`, coefficient representations
`A B C : Rep k H₂` over the source group and `A' B' C' : Rep k H₁` over the
target group, compatible coefficient isomorphisms
`φA : Res_e A ≅ A'`, `φB : Res_e B ≅ B'`, `φC : Res_e C ≅ C'`, and pairings
`φ : A ⊗ B ⟶ C`, `φ' : A' ⊗ B' ⟶ C'` matched through the tensor coefficient
morphism `cupCoeff` (hypothesis `hφ`), the Tate cup product on `H₁` equals the
Tate cup product on `H₂` conjugated by the three compatible-pair Tate
isomorphisms `tateCohomologyIsoOfCompatiblePair e φ_ ·`.

Faithful to the identity used by `tateProfiniteTransition` and the finite-layer
deflation–cup square: the same isomorphisms `tateCohomologyIsoOfCompatiblePair`
that define the transition are used here, and the coefficient bookkeeping is
carried by `cupCoeff`/`φC` (the identity on underlying vectors in the
`infTransCoeffIso` instance). -/
-- blueprint.tex cup:tate (Prop. 2.13, functoriality) transported along
-- foundations:conj (Prop. 1.18); used by profinite-cup:pairing (cor:profinite-cup-pairing)
-- Length: the `A`/`B`/`C` slot conjugations are the extracted
-- `tateCohomologyIsoOfCompatiblePair_refl_hom_eq`/`_refl_hom_comp_map` (revision 2).
theorem tateCup_compatiblePair (e : H₁ ≃* H₂)
    (A B C : Rep k H₂) (A' B' C' : Rep k H₁)
    (φA : (Rep.resFunctor.{u} e.toMonoidHom).obj A ≅ A')
    (φB : (Rep.resFunctor.{u} e.toMonoidHom).obj B ≅ B')
    (φC : (Rep.resFunctor.{u} e.toMonoidHom).obj C ≅ C')
    (φ : A ⊗ B ⟶ C) (φ' : A' ⊗ B' ⟶ C')
    (hφ : cupCoeff e.toMonoidHom A B A' B' φA.hom φB.hom ≫ φ'
      = (Rep.resFunctor.{u} e.toMonoidHom).map φ ≫ φC.hom)
    (p q : ℤ) :
    tateCup (k := k) (G := H₁) A' B' C' φ' p q =
      MonoidalCategory.tensorHom
          (TateCohomology.tateCohomologyIsoOfCompatiblePair e φA p).inv
          (TateCohomology.tateCohomologyIsoOfCompatiblePair e φB q).inv ≫
        tateCup (k := k) (G := H₂) A B C φ p q ≫
          (TateCohomology.tateCohomologyIsoOfCompatiblePair e φC (p + q)).hom := by
  -- The transported family over `H₂` coincides with `tateCup (G := H₂)` by uniqueness.
  have heq : tateCupOfRelabel (k := k) e = tateCup (k := k) (G := H₂) :=
    isTateCup_unique _ _ (tateCupOfRelabel_isTateCup e) tateCup_isTateCup
  -- The pairing square over `H₁` matching the relabeled pairing to `φ'`, from `hφ`.
  have hsq : MonoidalCategory.tensorHom φA.hom φB.hom ≫ φ'
      = relabelTatePairing e φ ≫ φC.hom := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply TensorProduct.ext'
    intro a b
    have key := congr(($hφ).hom.toLinearMap (a ⊗ₜ[k] b))
    rw [Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
      LinearMap.comp_apply, cupCoeff_hom_tmul, Rep.resMap_hom_toLinearMap] at key
    simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, Rep.hom_tensorHom,
      Representation.IntertwiningMap.toLinearMap_tensor, relabelTatePairing_hom_toLinearMap]
    rw [TensorProduct.map_tmul]
    exact key
  have hfun := (tateCup_isTateCup (k := k) (G := H₁)).functorial
    φA.hom φB.hom φC.hom (relabelTatePairing e φ) φ' hsq p q
  -- Rewrite the RHS: `tateCup (G := H₂) = tateCupOfRelabel e`, unfold, and trade the
  -- canonical isos for the `φ_`-isos in each slot.
  rw [← heq]
  simp only [tateCupOfRelabel]
  rw [tateCohomologyIsoOfCompatiblePair_refl_hom_eq e A φA,
    tateCohomologyIsoOfCompatiblePair_refl_hom_eq e B φB,
    ← tateCohomologyIsoOfCompatiblePair_refl_hom_comp_map e C φC]
  -- Fuse the tensor factors and cancel the isos.
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc]
  simp only [Iso.inv_hom_id_assoc]
  rw [← hfun, tensorHom_comp_tensorHom_assoc, ← Functor.map_comp, ← Functor.map_comp,
    φA.inv_hom_id, φB.inv_hom_id]
  simp only [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

end groupCohomology
