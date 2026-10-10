/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosResidualNTRecon

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNat

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerF2Collapse

public import CFT.RepresentationTheory.Homological.ContCohomology.DeflationCompatiblePair


/-!
# A-side match for the residual clause `-3-3` (`class-formations-…-3-3-2`)

The residual clause of the cofinal Hom-side positive-degree naturality square
applies `nakayamaTatePontryaginEquiv_inflation_naturality` at the reduced quotient
surjection `q̄ = homReducedQuot U K U K hUK hUK : Q_K ↠ Q_U`.  That tool delivers
its A-side leg as
`PontryaginDual.map (finiteHeartADeflationCMH q̄ hq̄ (A^U)^{N_U} i hi)` — the
Pontryagin dual of the honest Tate quotient **deflation** `finiteHeartADeflation`
(the norm/fibre-sum transfer over `ker q̄`) on the residual A-layer.

This module identifies that leg with the honest cofinal reduced A-side transition
`cofinalHomSidePosLayerReducedATransition A i hi f`
(`ClassFieldTheory.CofinalLayerHomTNPos`), transported at the codomain through
the (C) A-side coefficient reconciliation iso `residualCoeffReconIsoA`
(`ClassFieldTheory.CofinalLayerHomTNPosResidualNTRecon`, prerequisite `-3-3-1-2`).

## Main results

* `ClassFieldTheory.module_finite_fixedRep` — reusable: `M^N = Rep.quotientToInvariants M N` is
  a f.g. `ℤ`-module when `M` is (invariants of a Noetherian module).  Applied twice
  it supplies `Module.Finite ℤ ((A^U)^{N_U})`, an instance the deliverable and the
  assembler `-3-3-3` both need.
* `ClassFieldTheory.cofinalHomSidePosLayerResidualASideMatch` — the deliverable:
  `cofinalHomSidePosLayerReducedATransition A i hi f` equals the reduced
  deflation-dual `PontryaginDual.map (finiteHeartADeflationCMH q̄ hq̄ …)` transported
  by the (A-side) coefficient reconciliation at the codomain.

## Content of the match

Both legs are the SAME transfer map.  `cofinalHomSidePosLayerReducedATransition`
is the honest profinite A-layer deflation-dual `(tateProfiniteDiagram A (2-i)).map
f.unop`, transported through the Noether-III factor
`cofinalHomSidePosLayerASideEquiv` (the `(A^U)^{N_U} ≅ A^U` reconciliation) at both
endpoints.  `finiteHeartADeflation q̄ hq̄ (A^U)^{N_U}` is the abstract quotient
deflation (norm over `ker q̄ ⊴ Q_K`).  Since `N_K = ⊥` the two `deflation`s live
over isomorphic data, and the four transport isos (`kerQuotEquiv`/`resFixedTrivIso`
vs `infTransEquiv`/`infTransCoeffIso` vs `ASideEquiv`) compose against the
coefficient reconciliation `residualCoeffReconIsoA`.

CONSTRAINTS.  Cycle-safe (`ClassFormations`-local, no `CFT/Duality/` import).
Carries `[Module.Finite ℤ A]`, `[Module.Free ℤ A]`.  No new axioms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite ContinuousCohomology

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-4): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
/-- Mathlib's `tateCohomology` needs `Fintype`; the binders here are `[Finite _]`. Replaces
port-source's file-level `attribute [local instance] Fintype.ofFinite` (rule 1). -/
noncomputable local instance instFintypeOfFiniteCofinalLayerHomTNPosResidualASideMatch
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **Invariants of a finitely generated `ℤ`-module are finitely generated.**
`M^N = Rep.quotientToInvariants M N` is a submodule of the (Noetherian, when f.g. over `ℤ`)
underlying module of `M`, so it is again a finite `ℤ`-module.  Reusable helper: it
supplies `Module.Finite ℤ ((A^U)^{N_U})` for the double-fixed residual coefficient
module by two applications (the second-fix instance is not automatic). -/
-- blueprint.tex tn:nakayama-tate (dual form) — invariants preserve `ℤ`-finiteness
lemma module_finite_fixedRep {Γ : Type} [Group Γ] (M : Rep ℤ Γ) [Module.Finite ℤ M]
    (N : Subgroup Γ) [N.Normal] :
    Module.Finite ℤ (Rep.quotientToInvariants M N) := by
  have hMnoeth : @IsNoetherian ℤ ↑M _ _ M.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑M using 2
  have hFG := hMnoeth.noetherian
    (@Representation.invariants ℤ _ ↑M _ _ _ M.hV2 (M.ρ.comp (N : Subgroup Γ).subtype))
  convert (@Module.Finite.iff_fg ℤ ↑M _ _ M.hV2
    (@Representation.invariants ℤ _ ↑M _ _ _ M.hV2
      (M.ρ.comp (N : Subgroup Γ).subtype))).mpr hFG using 2
  try (first | rfl | exact Subsingleton.elim _ _)

/-- **Invariants of a finite free `ℤ`-module are free.**  `M^N` is a finitely generated
(`module_finite_fixedRep`) torsion-free (a submodule of the torsion-free `M`, scalar action
computed in `M`) `ℤ`-module, hence free.  Extracted from the instance blocks of the cofinal
layer naturality proofs (`CofinalLayerHomTNPosRelativeNTNatural`,
`CofinalLayerHomTNNonposResidualNTNatural`), which built it inline at both endpoints. -/
-- blueprint.tex tn:nakayama-tate (dual form) — invariants preserve `ℤ`-freeness
lemma module_free_fixedRep {Γ : Type} [Group Γ] (M : Rep ℤ Γ) [Module.Finite ℤ M]
    [Module.Free ℤ M] (N : Subgroup Γ) [N.Normal] :
    Module.Free ℤ (Rep.quotientToInvariants M N) := by
  have := module_finite_fixedRep M N
  -- `isTorsionFree_int_iff_isAddTorsionFree` and `IsAddTorsionFree → IsTorsionFree ℤ` are over
  -- `AddCommGroup.toIntModule`; the hypotheses are over `M.hV2` (the default since Mathlib #44219).
  have hATF : IsAddTorsionFree ↑M :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by convert (inferInstance : Module.IsTorsionFree ℤ M) using 2; exact Subsingleton.elim _ _)
  have hTFM : Module.IsTorsionFree ℤ ↑M :=
    ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
      (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
  have : Module.IsTorsionFree ℤ (Rep.quotientToInvariants M N) :=
    ⟨fun r hr x y h => Subtype.ext (hTFM.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  exact Module.free_of_finite_type_torsion_free'

/-- `rfl`-unfolding of `pontryaginDualLayerCongr` (forward) as a `PontryaginDual.map`. -/
private lemma pdlc_apply {X Y : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)]
    [TopologicalSpace (Multiplicative ↥Y)] [DiscreteTopology (Multiplicative ↥Y)]
    (e : X ≅ Y) (x : PontryaginDual (Multiplicative ↥Y)) :
    pontryaginDualLayerCongr e x = PontryaginDual.map (layerHomToMulCont e.hom) x := rfl

/-- `rfl`-unfolding of `(pontryaginDualLayerCongr _).symm` as a `PontryaginDual.map`. -/
private lemma pdlc_symm_apply {X Y : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)]
    [TopologicalSpace (Multiplicative ↥Y)] [DiscreteTopology (Multiplicative ↥Y)]
    (e : X ≅ Y) (x : PontryaginDual (Multiplicative ↥X)) :
    (pontryaginDualLayerCongr e).symm x = PontryaginDual.map (layerHomToMulCont e.inv) x := rfl

section CPSymm

universe u
variable {k : Type u} [CommRing k] {H₁ H₂ : Type u} [Group H₁] [Group H₂]
  [Finite H₁] [Finite H₂]

/-- **Reverse coefficient iso for the compatible-pair symm identity.**  Given a
group iso `e : H₁ ≃* H₂` and a compatible coefficient iso `φ : res e B ≅ A`, the
coefficient iso for the reversed group iso `e.symm : H₂ ≃* H₁`,
`res e.symm A ≅ B`, whose underlying linear map is `φ.inv` (identity on the
underlying vectors).  Feeds `tateCP_symm_hom_eq`. -/
noncomputable def reverseCoeff (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    Rep.res e.symm.toMonoidHom A ≅ B :=
  Rep.mkIso (Representation.Equiv.mk
    { toFun := fun a => φ.inv.hom a
      invFun := fun b => φ.hom.hom b
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r a => map_smul _ r a
      left_inv := fun a => by
        have h := ConcreteCategory.congr_hom φ.inv_hom_id a
        simpa only [Rep.hom_comp, Rep.hom_id, Representation.IntertwiningMap.comp_apply,
          Representation.IntertwiningMap.id_apply] using h
      right_inv := fun b => by
        have h := ConcreteCategory.congr_hom φ.hom_inv_id b
        simpa only [Rep.hom_comp, Rep.hom_id, Representation.IntertwiningMap.comp_apply,
          Representation.IntertwiningMap.id_apply] using h }
    (fun g => by
      refine LinearMap.ext fun a => ?_
      have hc := Rep.hom_comm_apply φ.inv (e.symm g) a
      calc φ.inv.hom ((Rep.res e.symm.toMonoidHom A).ρ g a)
          = φ.inv.hom (A.ρ (e.symm g) a) := rfl
        _ = (Rep.res e.toMonoidHom B).ρ (e.symm g) (φ.inv.hom a) := hc
        _ = B.ρ (e (e.symm g)) (φ.inv.hom a) := rfl
        _ = B.ρ g (φ.inv.hom a) := by rw [MulEquiv.apply_symm_apply]))

omit [Finite H₁] [Finite H₂] in
/-- **Underlying-vector action of `reverseCoeff`.**  The forward underlying map of
`reverseCoeff e φ` is the inverse underlying map of `φ` (identity on vectors). -/
@[simp] lemma reverseCoeff_hom_hom_apply (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (a : A.V) :
    (reverseCoeff e φ).hom.hom a = φ.inv.hom a := rfl

omit [Finite H₁] [Finite H₂] in
/-- **Underlying linear map of `reverseCoeff`** (the `toLinearMap` form of
`reverseCoeff_hom_hom_apply`, the shape `tateCohomologyIsoOfCompatiblePair_congr_group`
consumes). -/
lemma reverseCoeff_hom_hom_toLinearMap (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) :
    (reverseCoeff e φ).hom.hom.toLinearMap = φ.inv.hom.toLinearMap := rfl

omit [Finite H₁] [Finite H₂] in
/-- **The reversed coefficient leg is the identity on vectors.**  The composite
`res e (reverseCoeff e φ) ≪≫ φ : res e (res e.symm A) ≅ A` acts as the identity on the
underlying vectors; the coefficient leg of `tateCP_symm_hom_eq`, stated well-typed so that the
`reverseCoeff` step is a rewrite with `reverseCoeff_hom_hom_apply`. -/
lemma reverseCoeff_mapIso_trans_hom_hom_apply (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (x : A.V) :
    ((Rep.resFunctor e.toMonoidHom).mapIso (reverseCoeff e φ) ≪≫ φ).hom.hom x = x := by
  rw [Iso.trans_hom, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Functor.mapIso_hom, Rep.resMap_hom_apply, reverseCoeff_hom_hom_apply]
  have h := ConcreteCategory.congr_hom φ.inv_hom_id x
  simpa only [Rep.hom_comp, Rep.hom_id, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.id_apply] using h

/-- **Symm identity for the compatible-pair Tate iso.**  The forward map of the
reversed compatible pair `(e.symm, reverseCoeff e φ)` is the inverse of the
compatible-pair Tate iso `(e, φ)`.  Proven by folding
`CP(e.symm, reverseCoeff) ≪≫ CP(e, φ)` into `CP(e.trans e.symm, χ)` via
`tateCohomologyIsoOfCompatiblePair_trans`, collapsing the group iso to `refl`
(`MulEquiv.self_trans_symm`) with `tateCohomologyIsoOfCompatiblePair_congr_group`,
and identifying it with the identity via `tateCohomologyIsoOfCompatiblePair_refl`. -/
lemma tateCP_symm_hom_eq (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (n : ℤ) :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair e.symm (reverseCoeff e φ) n).hom
      = (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ n).inv := by
  have key : TateCohomology.tateCohomologyIsoOfCompatiblePair e.symm (reverseCoeff e φ) n
        ≪≫ TateCohomology.tateCohomologyIsoOfCompatiblePair e φ n = Iso.refl _ := by
    rw [← TateCohomology.tateCohomologyIsoOfCompatiblePair_trans e e.symm φ (reverseCoeff e φ) n]
    rw [TateCohomology.tateCohomologyIsoOfCompatiblePair_congr_group _ (Iso.refl A) n
      (MulEquiv.self_trans_symm e) (by
        ext x
        exact reverseCoeff_mapIso_trans_hom_hom_apply e φ x)]
    exact TateCohomology.tateCohomologyIsoOfCompatiblePair_refl A n
  have h2 : (TateCohomology.tateCohomologyIsoOfCompatiblePair e.symm (reverseCoeff e φ) n).hom
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ n).hom = 𝟙 _ := by
    have := congrArg Iso.hom key
    simpa only [Iso.trans_hom, Iso.refl_hom] using this
  calc (TateCohomology.tateCohomologyIsoOfCompatiblePair e.symm (reverseCoeff e φ) n).hom
      = (TateCohomology.tateCohomologyIsoOfCompatiblePair e.symm (reverseCoeff e φ) n).hom
          ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ n).hom
          ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ n).inv := by
        rw [Iso.hom_inv_id, Category.comp_id]
    _ = 𝟙 _ ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ n).inv := by
        rw [← Category.assoc, h2]
    _ = (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ n).inv := Category.id_comp _

end CPSymm

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]

/-- **Residual A-side collapse coefficient iso** (`φ` input to the general
deflation transport lemma).  Under the `N_K = N_U = ⊥` cofinal collapse the
domain coefficient `A^K` on `G/K`, pulled back along the residual group iso
`e = cofinalResidualQuotientEquiv K : Q_K ≃* G/K` (`CofinalLayerF2Collapse`), is
identified with the honest reduced A-layer `Rep.res q̄ ((A^U)^{N_U})` on `Q_K`:
first collapse `res e (A^K) ≅ ((A^K)^{N_K})` via
`(cofinalResidualLayerCollapseIso A K).symm`, then reconcile
`((A^K)^{N_K}) ≅ res q̄ ((A^U)^{N_U})` via `(residualCoeffReconIsoA …).symm`.
This is the `φ : Rep.res e A ≅ B` argument for
`deflation_compatiblePair_naturality_general` at
`(Γ, Γ') = (G/K, Q_K)`, `A = A^K`, `B = Rep.res q̄ ((A^U)^{N_U})`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — residual A-side collapse coeff iso
@[implicit_reducible]
noncomputable def residualASideCollapseCoeffIso
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    letI : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (cofinalResidualQuotientEquiv K.unop).toMonoidHom
        (Rep.quotientToInvariants A (K.unop : Subgroup G)) ≅
      Rep.res (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
          ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
  letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
  (cofinalResidualLayerCollapseIso A K.unop).symm ≪≫
    (residualCoeffReconIsoA A U.unop K.unop (leOfHom f.unop) hAU).symm

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The residual reduced-quotient kernel is the pulled-back layer** (`hS`
input to the general deflation transport lemma).  The kernel of the reduced
quotient surjection `q̄ = homReducedQuot U K U K` is exactly the comap of the
layer subgroup `S = quotOfQuot K U ⊴ G/K` along the residual group iso
`e = cofinalResidualQuotientEquiv K : Q_K ≃* G/K`.  This is the
`hS : S' = S.comap e` hypothesis for
`deflation_compatiblePair_naturality_general` at `S' = q̄.ker`.  Element-wise
both sides reduce to `g ∈ U` (using `N_U = U.map(mk' U) = ⊥`,
`QuotientGroup.map_mk'_self`, and `K ≤ U`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — q̄.ker = (quotOfQuot K U).comap e
theorem residualASideKer_eq_comap
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    letI : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop)).ker
      = (TateCohomology.quotOfQuot (K.unop : Subgroup G) (U.unop : Subgroup G)).comap
          (cofinalResidualQuotientEquiv K.unop).toMonoidHom := by
  let : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  let : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
  have hUK : (K.unop : Subgroup G) ≤ (U.unop : Subgroup G) := leOfHom f.unop
  ext z
  induction z using QuotientGroup.induction_on with
  | H w =>
  induction w using QuotientGroup.induction_on with
  | H g =>
  rw [MonoidHom.mem_ker, Subgroup.mem_comap]
  have hLHS : homReducedQuot U.unop K.unop U.unop K.unop hUK hUK
        (QuotientGroup.mk (QuotientGroup.mk g)) = 1
      ↔ g ∈ (U.unop : Subgroup G) := by
    change QuotientGroup.map _ _ (homReducedBase U.unop K.unop hUK) _
        (QuotientGroup.mk (QuotientGroup.mk g)) = 1 ↔ _
    rw [QuotientGroup.map_mk, homReducedBase_mk, QuotientGroup.eq_one_iff,
      QuotientGroup.map_mk'_self, Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  have hRHS : (cofinalResidualQuotientEquiv K.unop).toMonoidHom
        (QuotientGroup.mk (QuotientGroup.mk g))
        ∈ TateCohomology.quotOfQuot (K.unop : Subgroup G) (U.unop : Subgroup G)
      ↔ g ∈ (U.unop : Subgroup G) := by
    have he : (cofinalResidualQuotientEquiv K.unop).toMonoidHom
          (QuotientGroup.mk (QuotientGroup.mk g))
        = QuotientGroup.mk g := by
      rw [MulEquiv.coe_toMonoidHom, cofinalResidualQuotientEquiv_mk]
    rw [he]
    constructor
    · rintro ⟨u, hu, huv⟩
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq] at huv
      have hmem : u⁻¹ * g ∈ (U.unop : Subgroup G) := hUK huv
      simpa using (U.unop : Subgroup G).mul_mem hu hmem
    · intro hg
      exact ⟨g, hg, by rw [QuotientGroup.mk'_apply]⟩
  rw [hLHS, hRHS]

/-- **Residual A-side quotient-relabel iso** (`eQ` input to the general deflation
transport lemma).  The descent of the residual collapse
`e = cofinalResidualQuotientEquiv K : Q_K ≃* G/K` to the layer quotients:
`(Q_K ⧸ q̄.ker) ≃* ((G/K) ⧸ S)` with `S = quotOfQuot K U`, built by
`QuotientGroup.congr` along `e` using `q̄.ker.map e = S`
(from `residualASideKer_eq_comap` and `map_comap_eq_self_of_surjective`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — residual layer quotient relabel
@[implicit_reducible]
noncomputable def residualASideQuotEquiv
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    letI : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    ((G ⧸ (K.unop : Subgroup G)) ⧸
        ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))) ⧸
          (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop)).ker ≃*
      (G ⧸ (K.unop : Subgroup G)) ⧸
        TateCohomology.quotOfQuot (K.unop : Subgroup G) (U.unop : Subgroup G) :=
  letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
  QuotientGroup.congr
    (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop)).ker
    (TateCohomology.quotOfQuot (K.unop : Subgroup G) (U.unop : Subgroup G))
    (cofinalResidualQuotientEquiv K.unop)
    (by
      rw [residualASideKer_eq_comap f]
      exact Subgroup.map_comap_eq_self_of_surjective
        (cofinalResidualQuotientEquiv K.unop).surjective _)

/-- **Generic layer-collapse coefficient iso.**  For a group iso `e : H₁ ≃* H₂`
with a compatible coefficient iso `φ : res e B ≅ A`, and normal subgroups
`S₂ ⊴ H₂`, `S₁ ⊴ H₁` that both act *trivially* on their modules (so the fixed
submodules are full), a descended quotient relabel `eQ : (H₁/S₁) ≃* (H₂/S₂)`
compatible with `e` (`hcompat`) restricts `φ` to the fixed layers:
`res eQ (B^{S₂}) ≅ A^{S₁}`.  Stated generically over the ground ring `k` (so the
underlying `≃ₗ[k]` avoids the `Rep ℤ` `AddCommGroup.toIntModule` module diamond,
cf. `resFixedTrivIso`); the underlying map is `φ.hom` and equivariance descends
from `φ`'s via `hom_comm_apply`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic trivial-layer collapse coeff iso
noncomputable def layerCompatIsoOfTrivial {k : Type} [CommRing k]
    {H₁ H₂ : Type} [Group H₁] [Group H₂] (e : H₁ ≃* H₂)
    {B : Rep k H₂} {D : Rep k H₁} (φ : Rep.res e.toMonoidHom B ≅ D)
    (S₂ : Subgroup H₂) [S₂.Normal] (S₁ : Subgroup H₁) [S₁.Normal]
    (eQ : (H₁ ⧸ S₁) ≃* (H₂ ⧸ S₂))
    (hcompat : ∀ z : H₁, eQ (QuotientGroup.mk z) = QuotientGroup.mk (e z))
    (htriv₂ : ∀ (v : B.V) (s : H₂), s ∈ S₂ → B.ρ s v = v)
    (htriv₁ : ∀ (v : D.V) (s : H₁), s ∈ S₁ → D.ρ s v = v) :
    Rep.res eQ.toMonoidHom (Rep.quotientToInvariants B S₂) ≅ Rep.quotientToInvariants D S₁ :=
  Rep.mkIso (Representation.Equiv.mk
    { toFun := fun x => ⟨φ.hom.hom x.1, fun s => htriv₁ _ (s : H₁) s.2⟩
      invFun := fun y => ⟨φ.inv.hom y.1, fun s => htriv₂ _ (s : H₂) s.2⟩
      map_add' := fun x y => Subtype.ext (map_add φ.hom.hom x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul φ.hom.hom c x.1)
      left_inv := fun x => Subtype.ext (by
        have h := ConcreteCategory.congr_hom φ.hom_inv_id x.1
        simpa only [Rep.hom_comp, Rep.hom_id, Representation.IntertwiningMap.comp_apply,
          Representation.IntertwiningMap.id_apply] using h)
      right_inv := fun y => Subtype.ext (by
        have h := ConcreteCategory.congr_hom φ.inv_hom_id y.1
        simpa only [Rep.hom_comp, Rep.hom_id, Representation.IntertwiningMap.comp_apply,
          Representation.IntertwiningMap.id_apply] using h) }
    (by
      intro g
      refine QuotientGroup.induction_on g fun z => ?_
      refine LinearMap.ext fun x => ?_
      apply Subtype.ext
      have hc := Rep.hom_comm_apply φ.hom z x.1
      change φ.hom.hom ((Rep.quotientToInvariants B S₂).ρ (eQ.toMonoidHom (QuotientGroup.mk z)) x).1
          = D.ρ z (φ.hom.hom x.1)
      rw [show eQ.toMonoidHom (QuotientGroup.mk z) = QuotientGroup.mk (e z) from hcompat z]
      change φ.hom.hom (B.ρ (e z) x.1) = _
      rw [← hc]
      rfl))

/-- **Underlying-vector action of `layerCompatIsoOfTrivial`.**  On underlying
vectors the trivial-layer collapse iso applies `φ`'s underlying map to `x.1`. -/
lemma layerCompatIsoOfTrivial_hom_hom_apply_coe {k : Type} [CommRing k]
    {H₁ H₂ : Type} [Group H₁] [Group H₂] (e : H₁ ≃* H₂)
    {B : Rep k H₂} {D : Rep k H₁} (φ : Rep.res e.toMonoidHom B ≅ D)
    (S₂ : Subgroup H₂) [S₂.Normal] (S₁ : Subgroup H₁) [S₁.Normal]
    (eQ : (H₁ ⧸ S₁) ≃* (H₂ ⧸ S₂))
    (hcompat : ∀ z : H₁, eQ (QuotientGroup.mk z) = QuotientGroup.mk (e z))
    (htriv₂ : ∀ (v : B.V) (s : H₂), s ∈ S₂ → B.ρ s v = v)
    (htriv₁ : ∀ (v : D.V) (s : H₁), s ∈ S₁ → D.ρ s v = v)
    (x : (Rep.quotientToInvariants B S₂).V) :
    ((layerCompatIsoOfTrivial e φ S₂ S₁ eQ hcompat htriv₂ htriv₁).hom.hom x).1
      = φ.hom.hom x.1 := rfl

/-- **Residual A-side layer coefficient iso** (`φQ` input to the general deflation
transport lemma), the `k = ℤ` instantiation of `layerCompatIsoOfTrivial` at the
residual collapse `e = cofinalResidualQuotientEquiv K`, `φ = residualASideCollapseCoeffIso`,
`S₂ = quotOfQuot K U` (trivial on `A^K` since `A` is fixed by `U ⊇ K`),
`S₁ = q̄.ker` (trivial on `res q̄ A_par` since it is a kernel), `eQ = residualASideQuotEquiv`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — residual A-side layer coeff iso
@[implicit_reducible]
noncomputable def residualASideLayerCompatIso
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    letI : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (residualASideQuotEquiv f).toMonoidHom
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (K.unop : Subgroup G))
          (TateCohomology.quotOfQuot (K.unop : Subgroup G) (U.unop : Subgroup G))) ≅
      Rep.quotientToInvariants
        (Rep.res (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
            ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))))
        (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop)).ker :=
  letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
  letI : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
    Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  layerCompatIsoOfTrivial (cofinalResidualQuotientEquiv K.unop)
    (residualASideCollapseCoeffIso A f hAU)
    (TateCohomology.quotOfQuot (K.unop : Subgroup G) (U.unop : Subgroup G))
    (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop)).ker
    (residualASideQuotEquiv f)
    (fun z => rfl)
    (fun v s hs => by
      -- `S₂ = quotOfQuot K U = U/K` acts trivially on `A^K` (A fixed by U ⊇ K)
      obtain ⟨u, hu, hus⟩ := hs
      apply Subtype.ext
      rw [← hus, QuotientGroup.mk'_apply]
      change A.ρ u ((v : (Rep.quotientToInvariants A (K.unop : Subgroup G)).V) : A) = _
      rw [hAU _ u hu])
    (fun v s hs => by
      -- `S₁ = q̄.ker` acts trivially on `res q̄ A_par` (kernel)
      have hs1 : (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop)) s
          = 1 := MonoidHom.mem_ker.mp hs
      change (Rep.res _ _).ρ s v = v
      rw [Rep.res_obj_ρ, MonoidHom.comp_apply, hs1, map_one]
      rfl)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Group-iso equality for the residual A-side POST clause.**  The two composite
group relabels `Q_U ≃* (G/K)/S` — the K/U inflation-transitivity route
`(infTransEquiv U U).trans (infTransEquiv K U hUK).symm` (through `G/U`) and the
reduced-quotient route `(kerQuotEquiv q̄).symm.trans (residualASideQuotEquiv f)`
(through `(Q_K)/q̄.ker`) — agree, both sending `⟦⟦g⟧⟧ ↦ ⟦⟦g⟧⟧` (i.e. `mk_U g` up
to `mk_K g`).  This is the underlying group content of the POST clause, folded out
from the `tateCohomologyIsoOfCompatiblePair_trans` recipe. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — residual A-side POST group-iso equality
-- Long proof (≈50 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: pointwise on `g`, the two routes through `G/U` and
--   `G/K` are each unfolded with `infTransEquiv_comp_mk'_mk'` (`hL1`, `hL2`) and the relabel
--   `cofinalResidualQuotientEquiv`/`reciprocityQuotientEquiv_mk`.
-- * Extract / fix a construction?  `hL1`/`hL2` are instances of `infTransEquiv_comp_mk'_mk'`
--   already; `residualASideQuotEquiv` is now `@[implicit_reducible]`.
-- * Suboptimal or circular?  No.
lemma residualASide_group_iso_eq
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    ((QuotientGroup.quotientQuotientEquivQuotient (U.unop : Subgroup G) (U.unop : Subgroup G)
        (le_refl _)).trans
        (QuotientGroup.quotientQuotientEquivQuotient (K.unop : Subgroup G) (U.unop : Subgroup G)
          (leOfHom f.unop)).symm)
      = (kerQuotEquiv
          (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
          (homReducedQuot_surjective U.unop K.unop U.unop K.unop
            (leOfHom f.unop) (leOfHom f.unop))).symm.trans
          (residualASideQuotEquiv f) := by
  let : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  let : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
  let : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
    Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G))).Normal :=
    Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  classical
  have hUK : (K.unop : Subgroup G) ≤ (U.unop : Subgroup G) := leOfHom f.unop
  let : (homReducedQuot U.unop K.unop U.unop K.unop hUK hUK).ker.Normal := inferInstance
  refine MulEquiv.ext fun z => ?_
  induction z using QuotientGroup.induction_on with
  | H w =>
  induction w using QuotientGroup.induction_on with
  | H g =>
  -- LHS route through `G/U`.
  have hL1 : QuotientGroup.quotientQuotientEquivQuotient (U.unop : Subgroup G)
      (U.unop : Subgroup G) (le_refl _)
        (QuotientGroup.mk (QuotientGroup.mk g)) = QuotientGroup.mk g := by
    simp
  have hL2 : (QuotientGroup.quotientQuotientEquivQuotient (K.unop : Subgroup G)
      (U.unop : Subgroup G) hUK).symm
        (QuotientGroup.mk g) = QuotientGroup.mk (QuotientGroup.mk g) := by
    rw [MulEquiv.symm_apply_eq]
    simp
  -- RHS route through `(Q_K)/q̄.ker`.
  have hR1 : (kerQuotEquiv
        (homReducedQuot U.unop K.unop U.unop K.unop hUK hUK)
        (homReducedQuot_surjective U.unop K.unop U.unop K.unop hUK hUK)).symm
        (QuotientGroup.mk (QuotientGroup.mk g))
      = QuotientGroup.mk (QuotientGroup.mk (QuotientGroup.mk g)) := by
    rw [MulEquiv.symm_apply_eq, kerQuotEquiv_mk]
    change (homReducedQuot U.unop K.unop U.unop K.unop hUK hUK)
        (QuotientGroup.mk (QuotientGroup.mk g)) = QuotientGroup.mk (QuotientGroup.mk g)
    rw [QuotientGroup.map_mk, homReducedBase_mk]
  have hR2 : (residualASideQuotEquiv f)
        (QuotientGroup.mk (QuotientGroup.mk (QuotientGroup.mk g)))
      = QuotientGroup.mk (QuotientGroup.mk g) := by
    change (QuotientGroup.congr _ _ (cofinalResidualQuotientEquiv K.unop) _)
        (QuotientGroup.mk (QuotientGroup.mk (QuotientGroup.mk g)))
      = QuotientGroup.mk (QuotientGroup.mk g)
    rw [QuotientGroup.congr_mk]
    have he : cofinalResidualQuotientEquiv K.unop
        (QuotientGroup.mk (QuotientGroup.mk g)) = QuotientGroup.mk g :=
      cofinalResidualQuotientEquiv_mk K.unop g
    rw [he]
  -- Assemble both sides.
  simp only [MulEquiv.trans_apply]
  rw [hL1, hL2, hR1, hR2]

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] [Module.Free ℤ ↑A] in
set_option backward.isDefEq.respectTransparency false in
/-- **PRE clause** of the STEP-B pure compatible-pair composition identity in
`cofinalHomSidePosLayerResidualASidePrimalMatch` (child
`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-3-2-1-1-1`).  The K-side Noether-III
collapse iso equals the recon iso followed by the residual collapse iso, as
morphisms `Ĥ²⁻ⁱ(Q_K, res q̄ (A^U)^{N_U}) ⟶ Ĥ²⁻ⁱ(G/K, A^K)`:

    CP((infTransEquiv K K).symm, infTransCoeffIso A K K).hom
      = reconA.inv ≫ CP(cofinalResidualQuotientEquiv K, residualASideCollapseCoeffIso).inv .

Since `residualASideCollapseCoeffIso = (cofinalResidualLayerCollapseIso A K).symm ≪≫
(residualCoeffReconIsoA …).symm`, peel the recon factor with
`tateCohomologyIsoOfCompatiblePair_naturality` (coefficient naturality) and match
`CP(cofinalResidualQuotientEquiv K, cofinalResidualLayerCollapseIso.symm)` against
`CP((infTransEquiv K K).symm, infTransCoeffIso A K K)` (both are the `K = K`
third-iso / reciprocity collapse; `cofinalResidualQuotientEquiv K =
reciprocityQuotientEquiv K K (𝟙 K)`), using `residualCoeffReconIso_hom_coe`
(identity on vectors of `A`) and `tateCohomologyIsoOfCompatiblePair_congr_group`.
Deferred to the child task. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP-B PRE clause
-- Long proof (≈74 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Yes: a two-sided rewrite of compatible-pair Tate isos through
--   `tateCP_symm_hom_eq`, `_trans` and `_congr_group`, with ≈15 lines of `letI`/`set` context.
-- * Extract / fix a construction?  The CP-fold step is `tateCP_symm_hom_eq` (already extracted);
--   the residual coefficient equality closes by the layer-collapse wrappers (tagged here).
-- * Suboptimal or circular?  No.
theorem cofinalHomSidePosLayerResidualASidePrimalMatchPRE (i : ℤ)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    (TateCohomology.tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient (K.unop : Subgroup G) (K.unop : Subgroup G)
            (le_refl _)).symm
          (TateCohomology.infTransCoeffIso A (K.unop : Subgroup G) (K.unop : Subgroup G)
            (le_refl _)) (2 - i)).hom
      = ((_root_.tateCohomologyFunctor (2 - i)).mapIso
            (residualCoeffReconIsoA A U.unop K.unop (leOfHom f.unop) hAU)).inv
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (cofinalResidualQuotientEquiv K.unop)
            (residualASideCollapseCoeffIso A f hAU) (2 - i)).inv := by
  let : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  let : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
  -- STEP 1 (coefficient naturality): peel the recon factor off the residual
  -- collapse coeff iso `residualASideCollapseCoeffIso = collapse.symm ≪≫ reconA.symm`.
  -- Compatibility square for `g = 𝟙 (A^K)`, `fₐ = reconA.inv`.
  have hcomp :
      (Rep.resFunctor (cofinalResidualQuotientEquiv K.unop).toMonoidHom).map
            (𝟙 (Rep.quotientToInvariants A (K.unop : Subgroup G)))
          ≫ (residualASideCollapseCoeffIso A f hAU).hom
        = (cofinalResidualLayerCollapseIso A K.unop).symm.hom
            ≫ (residualCoeffReconIsoA A U.unop K.unop (leOfHom f.unop) hAU).inv := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have hnat := TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality
    (cofinalResidualQuotientEquiv K.unop)
    (cofinalResidualLayerCollapseIso A K.unop).symm
    (residualASideCollapseCoeffIso A f hAU)
    (𝟙 (Rep.quotientToInvariants A (K.unop : Subgroup G)))
    (residualCoeffReconIsoA A U.unop K.unop (leOfHom f.unop) hAU).inv
    hcomp (2 - i)
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  -- Recast STEP 1 as an iso equation `CP(e_R, resid) = CP(e_R, collapse.symm) ≪≫ M.symm`.
  have hresid_eq :
      TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv K.unop)
          (residualASideCollapseCoeffIso A f hAU) (2 - i)
        = TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv K.unop)
            (cofinalResidualLayerCollapseIso A K.unop).symm (2 - i)
          ≪≫ ((_root_.tateCohomologyFunctor (2 - i)).mapIso
                (residualCoeffReconIsoA A U.unop K.unop (leOfHom f.unop) hAU)).symm := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
    exact hnat
  rw [hresid_eq]
  simp only [Iso.trans_inv, Iso.symm_inv]
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  -- Remaining goal (STEP 2): the `K = K` third-iso / reciprocity collapse identity
  --   CP((infTransEquiv K K).symm, infTransCoeffIso A K K).hom
  --     = CP(cofinalResidualQuotientEquiv K, collapse.symm).inv.
  have he : (cofinalResidualQuotientEquiv K.unop).trans
        (QuotientGroup.quotientQuotientEquivQuotient (K.unop : Subgroup G) (K.unop : Subgroup G)
          (le_refl _)).symm
      = MulEquiv.refl _ := by
    have he2 : cofinalResidualQuotientEquiv K.unop
        = QuotientGroup.quotientQuotientEquivQuotient (K.unop : Subgroup G) (K.unop : Subgroup G)
            (le_refl _) := rfl
    rw [he2]; exact MulEquiv.self_trans_symm _
  have htrans := TateCohomology.tateCohomologyIsoOfCompatiblePair_trans
    (cofinalResidualQuotientEquiv K.unop)
    (QuotientGroup.quotientQuotientEquivQuotient (K.unop : Subgroup G) (K.unop : Subgroup G)
        (le_refl _)).symm
    (cofinalResidualLayerCollapseIso A K.unop).symm
    (TateCohomology.infTransCoeffIso A (K.unop : Subgroup G) (K.unop : Subgroup G) (le_refl _))
    (2 - i)
  have hcompiso :
      TateCohomology.tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient (K.unop : Subgroup G) (K.unop : Subgroup G)
            (le_refl _)).symm
          (TateCohomology.infTransCoeffIso A (K.unop : Subgroup G) (K.unop : Subgroup G)
            (le_refl _)) (2 - i)
        ≪≫ TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv K.unop)
            (cofinalResidualLayerCollapseIso A K.unop).symm (2 - i)
      = Iso.refl _ := by
    rw [← htrans]
    refine (TateCohomology.tateCohomologyIsoOfCompatiblePair_congr_group _ (Iso.refl _) (2 - i)
      he ?_).trans (TateCohomology.tateCohomologyIsoOfCompatiblePair_refl _ _)
    simp only [Iso.trans_hom, Iso.refl_hom, Rep.hom_id]
    rfl
  have hh := congrArg Iso.hom hcompiso
  simp only [Iso.trans_hom, Iso.refl_hom] at hh
  rw [← Category.id_comp
        (TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv K.unop)
          (cofinalResidualLayerCollapseIso A K.unop).symm (2 - i)).inv,
      ← hh, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [TotallyDisconnectedSpace G] in
omit [Module.Finite ℤ ↑A] [Module.Free ℤ ↑A] in
-- BUMP: A.1 (`respectTransparency.types`): `homReducedQuot`/`tateProfiniteDiagram` carrier seams.
set_option backward.isDefEq.respectTransparency.types false in
/-- **POST clause** of the STEP-B pure compatible-pair composition identity in
`cofinalHomSidePosLayerResidualASidePrimalMatch` (child
`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-3-2-1-1-2`).  The two routes from the
K-side layer quotient to the U-side residual layer agree, as morphisms
`Ĥ²⁻ⁱ((G/K)/S, (A^K)^S) ⟶ Ĥ²⁻ⁱ(Q_U, (A^U)^{N_U})`:

    CP((infTransEquiv K U hUK).symm, infTransCoeffIso A K U hUK).hom
        ≫ CP((infTransEquiv U U).symm, infTransCoeffIso A U U).inv
      = CP(residualASideQuotEquiv, residualASideLayerCompatIso).hom
        ≫ CP(kerQuotEquiv q̄, resFixedTrivIso …).inv .

Assemble via `tateCohomologyIsoOfCompatiblePair_trans` / `_refl` / `_congr_group`
(Foundations/TateGroupIso.lean).  Deferred to the child task. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — STEP-B POST clause
theorem cofinalHomSidePosLayerResidualASidePrimalMatchPOST (i : ℤ)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    letI : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    (TateCohomology.tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient (K.unop : Subgroup G) (U.unop : Subgroup G)
            (leOfHom f.unop)).symm
          (TateCohomology.infTransCoeffIso A (K.unop : Subgroup G) (U.unop : Subgroup G)
            (leOfHom f.unop)) (2 - i)).hom
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (U.unop : Subgroup G) (U.unop : Subgroup G)
              (le_refl _)).symm
            (TateCohomology.infTransCoeffIso A (U.unop : Subgroup G) (U.unop : Subgroup G)
              (le_refl _)) (2 - i)).inv
      = (TateCohomology.tateCohomologyIsoOfCompatiblePair (residualASideQuotEquiv f)
            (residualASideLayerCompatIso A f hAU) (2 - i)).hom
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (kerQuotEquiv
              (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
              (homReducedQuot_surjective U.unop K.unop U.unop K.unop
                (leOfHom f.unop) (leOfHom f.unop)))
            (resFixedTrivIso
              (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
              (kerQuotEquiv
                (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
                (homReducedQuot_surjective U.unop K.unop U.unop K.unop
                  (leOfHom f.unop) (leOfHom f.unop)))
              (fun x => by
                simp only [kerQuotEquiv, QuotientGroup.quotientKerEquivOfSurjective,
                  QuotientGroup.quotientKerEquivOfRightInverse, MulEquiv.coe_mk,
                  Equiv.coe_fn_mk, QuotientGroup.kerLift_mk])
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
                ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))))
            (2 - i)).inv := by
  classical
  let : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  let : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
  let : ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))).Normal :=
    Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  set qbar := homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop)
    with hqbar
  set hqs := homReducedQuot_surjective U.unop K.unop U.unop K.unop
    (leOfHom f.unop) (leOfHom f.unop) with hqs_def
  set Apar := Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
    ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))) with hApar
  -- Turn the two `.inv` legs into `.hom` legs of the reversed compatible pairs.
  rw [← tateCP_symm_hom_eq
        (QuotientGroup.quotientQuotientEquivQuotient (U.unop : Subgroup G) (U.unop : Subgroup G)
            (le_refl _)).symm
        (TateCohomology.infTransCoeffIso A (U.unop : Subgroup G) (U.unop : Subgroup G) (le_refl _))
        (2 - i),
      ← tateCP_symm_hom_eq (kerQuotEquiv qbar hqs)
        (resFixedTrivIso qbar (kerQuotEquiv qbar hqs) (kerQuotEquiv_mk qbar hqs) Apar) (2 - i)]
  -- Fold each two-factor side into a single compatible-pair iso.
  rw [← Iso.trans_hom, ← TateCohomology.tateCohomologyIsoOfCompatiblePair_trans,
      ← Iso.trans_hom, ← TateCohomology.tateCohomologyIsoOfCompatiblePair_trans]
  -- Identify the two folded compatible-pair isos via the group-iso equality and
  -- the (identity-on-vectors) coefficient linear-map equality.
  refine congrArg Iso.hom
    (TateCohomology.tateCohomologyIsoOfCompatiblePair_congr_group _ _ (2 - i) ?_ ?_)
  · rw [MulEquiv.symm_symm]
    exact residualASide_group_iso_eq f
  · simp only [Iso.trans_hom, Iso.refl_hom, Functor.mapIso_hom, Rep.hom_comp_toLinearMap,
      Rep.hom_id]
    rfl

omit [TotallyDisconnectedSpace G] in
-- BUMP: A.1 (`respectTransparency.types`): `homReducedQuot`/`tateProfiniteDiagram` carrier seams.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Primal deflation-matching core** of the residual A-side match (child
`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-3-2-1`).  Stripped of all Pontryagin /
character machinery, the residual A-side identity reduces to this equation of
`ModuleCat ℤ` (Tate-cohomology) morphisms `Ĥ²⁻ⁱ(Q_K, A_K) ⟶ Ĥ²⁻ⁱ(Q_U, A_U)`:
the honest profinite A-layer deflation transition `tateProfiniteTransition`
(`= (tateProfiniteDiagram A (2-i)).map f.unop`), sandwiched by the two Noether-III
`(A^□)^{N_□} ≅ A^□` reconciliation isos
`tateCohomologyIsoOfCompatiblePair (infTransEquiv □ □).symm (infTransCoeffIso A □ □)`,
equals the abstract Tate quotient deflation `finiteHeartADeflation q̄ h q̄`
precomposed by the (A-side) coefficient reconciliation `residualCoeffReconIsoA`.
Both sides are the SAME transfer (norm over the trivially-acting quotient kernel);
the content is that the `deflation ` compatible-pair transport data on the two
sides agree under the `N_K = ⊥` collapse.  Deferred to the child task. -/
-- blueprint.tex tn:nakayama-tate (dual form) + foundations:inf-res (Prop. 1.29)
-- Long proof (≈93 lines incl. comments); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  ≈35 lines are the statement-mirroring `haveI`/`set` context
--   (finite-module instances for the double-fixed layers); the proof is PRE ≫ POST glued by
--   `deflation_compatiblePair_naturality_general`.
-- * Extract / fix a construction?  PRE and POST are already extracted lemmas.
-- * Suboptimal or circular?  No.
theorem cofinalHomSidePosLayerResidualASidePrimalMatch (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    haveI : Module.Finite ℤ (Rep.quotientToInvariants A (U.unop : Subgroup G)) :=
      module_finite_fixedRep _ _
    haveI : Module.Finite ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A
        (U.unop : Subgroup G))
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
      module_finite_fixedRep _ _
    (TateCohomology.tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient (K.unop : Subgroup G) (K.unop : Subgroup G)
            (le_refl _)).symm
          (TateCohomology.infTransCoeffIso A (K.unop : Subgroup G) (K.unop : Subgroup G)
            (le_refl _)) (2 - i)).hom
        ≫ (tateProfiniteDiagram A (2 - i) (by omega)).map f.unop
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient (U.unop : Subgroup G) (U.unop : Subgroup G)
            (le_refl _)).symm
          (TateCohomology.infTransCoeffIso A (U.unop : Subgroup G) (U.unop : Subgroup G)
            (le_refl _)) (2 - i)).inv
      = ((_root_.tateCohomologyFunctor (2 - i)).mapIso
            (residualCoeffReconIsoA A U.unop K.unop (leOfHom f.unop) hAU)).inv
        ≫ finiteHeartADeflation
            (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
            (homReducedQuot_surjective U.unop K.unop U.unop K.unop
              (leOfHom f.unop) (leOfHom f.unop))
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
            i hi := by
  rw [finiteHeartADeflation]
  change (TateCohomology.tateCohomologyIsoOfCompatiblePair _ _ (2 - i)).hom
        ≫ tateProfiniteTransition A _ (2 - i) (by omega)
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair _ _ (2 - i)).inv
      = _
  rw [tateProfiniteTransition_eq]
  set qbar := homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop)
    with hqbardef
  set Apar := Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
    ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))) with hApardef
  -- STEP A (machine-checked): rewrite the RHS honest quotient `deflation` via the
  -- general deflation compatible-pair transport lemma
  -- `deflation_compatiblePair_naturality_general` (profinite-cohom-20), instantiated
  -- at the `N_K = N_U = ⊥` residual collapse:
  --   Γ = G/K, Γ' = Q_K, e = cofinalResidualQuotientEquiv K,
  --   A_gl = A^K, B = res q̄ A_par, S = quotOfQuot K U, S' = q̄.ker,
  --   eQ = residualASideQuotEquiv, φQ = residualASideLayerCompatIso.
  -- This discharges ALL deflation-transport-under-relabel content; what remains is
  -- the pure `tateCohomologyIsoOfCompatiblePair` composition bookkeeping (STEP B).
  have hgen := deflation_compatiblePair_naturality_general
    (cofinalResidualQuotientEquiv K.unop)
    (Rep.quotientToInvariants A (K.unop : Subgroup G))
    (Rep.res qbar Apar)
    (residualASideCollapseCoeffIso A f hAU)
    (TateCohomology.quotOfQuot (K.unop : Subgroup G) (U.unop : Subgroup G))
    qbar.ker
    (residualASideKer_eq_comap f)
    (residualASideQuotEquiv f)
    (residualASideLayerCompatIso A f hAU)
    (by ext g; rfl)
    (fun _ => rfl)
    (2 - i) (by omega)
  rw [show ContinuousCohomology.deflation (Rep.res qbar Apar) qbar.ker (2 - i) (by omega)
        = (TateCohomology.tateCohomologyIsoOfCompatiblePair
              (cofinalResidualQuotientEquiv K.unop)
              (residualASideCollapseCoeffIso A f hAU) (2 - i)).inv
          ≫ ContinuousCohomology.deflation (Rep.quotientToInvariants A (K.unop : Subgroup G))
              (TateCohomology.quotOfQuot (K.unop : Subgroup G) (U.unop : Subgroup G))
              (2 - i) (by omega)
          ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
              (residualASideQuotEquiv f) (residualASideLayerCompatIso A f hAU) (2 - i)).hom
      from by rw [hgen, Iso.inv_hom_id_assoc]]
  simp only [Category.assoc]
  -- STEP B (deferred to child): the pure compatible-pair composition identity.
  -- Both sides are now the SAME shared `deflation A^K (quotOfQuot K U)` pivot,
  -- pre-/post-composed by `tateCohomologyIsoOfCompatiblePair` transports; the
  -- deflation-transport content is fully machine-checked above.  It suffices to
  -- match the two iso sandwiches (deflation-transport-free):
  --   PRE  : CP(infTransEquiv K K).symm.hom
  --            = reconA.inv ≫ CP(cofinalResidualQuotientEquiv K, φ).inv
  --   POST : CP(infTransEquiv K U hUK).symm.hom ≫ CP(infTransEquiv U U).symm.inv
  --            = CP(residualASideQuotEquiv, φQ).hom ≫ CP(kerQuotEquiv q̄, resFixedTriv).inv
  -- via tateCohomologyIsoOfCompatiblePair_trans / _refl / _congr_group / _naturality
  -- (Foundations/TateGroupIso.lean) and residualCoeffReconIso_hom_coe.
  have hpre :
      (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (K.unop : Subgroup G) (K.unop : Subgroup G)
              (le_refl _)).symm
            (TateCohomology.infTransCoeffIso A (K.unop : Subgroup G) (K.unop : Subgroup G)
              (le_refl _)) (2 - i)).hom
        = ((_root_.tateCohomologyFunctor (2 - i)).mapIso
              (residualCoeffReconIsoA A U.unop K.unop (leOfHom f.unop) hAU)).inv
          ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
              (cofinalResidualQuotientEquiv K.unop)
              (residualASideCollapseCoeffIso A f hAU) (2 - i)).inv :=
    cofinalHomSidePosLayerResidualASidePrimalMatchPRE A i f hAU
  have hpost :
      (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (K.unop : Subgroup G) (U.unop : Subgroup G)
              (leOfHom f.unop)).symm
            (TateCohomology.infTransCoeffIso A (K.unop : Subgroup G) (U.unop : Subgroup G)
              (leOfHom f.unop)) (2 - i)).hom
          ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
              (QuotientGroup.quotientQuotientEquivQuotient (U.unop : Subgroup G)
                  (U.unop : Subgroup G)
                (le_refl _)).symm
              (TateCohomology.infTransCoeffIso A (U.unop : Subgroup G) (U.unop : Subgroup G)
                (le_refl _)) (2 - i)).inv
        = (TateCohomology.tateCohomologyIsoOfCompatiblePair (residualASideQuotEquiv f)
              (residualASideLayerCompatIso A f hAU) (2 - i)).hom
          ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
              (kerQuotEquiv qbar (homReducedQuot_surjective U.unop K.unop U.unop K.unop
                (leOfHom f.unop) (leOfHom f.unop)))
              (resFixedTrivIso qbar (kerQuotEquiv qbar (homReducedQuot_surjective U.unop K.unop
                U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))) (fun x => by
                  simp only [kerQuotEquiv, QuotientGroup.quotientKerEquivOfSurjective,
                    QuotientGroup.quotientKerEquivOfRightInverse, MulEquiv.coe_mk,
                    Equiv.coe_fn_mk, QuotientGroup.kerLift_mk]) Apar) (2 - i)).inv :=
    cofinalHomSidePosLayerResidualASidePrimalMatchPOST A i f hAU
  rw [hpre, hpost]
  simp only [Category.assoc]
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- Pointwise `rfl`-evaluation of the left side of `cofinalHomSidePosLayerResidualASideMatch`,
stated with the primal composite of `cofinalHomSidePosLayerResidualASidePrimalMatch` so that
plain `rw` fires there (the whole side at once, not piecewise through the wrappers). -/
private lemma cofinalHomSidePosLayerResidualASideMatch_lhs_apply (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    haveI : Module.Finite ℤ (Rep.quotientToInvariants A (U.unop : Subgroup G)) :=
      module_finite_fixedRep _ _
    haveI : Module.Finite ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A
        (U.unop : Subgroup G))
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
      module_finite_fixedRep _ _
    ∀ (χ : PontryaginDual (Multiplicative ↥((_root_.tateCohomologyFunctor (2 - i)).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))))))
      (y : Multiplicative ↥((_root_.tateCohomologyFunctor (2 - i)).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (K.unop : Subgroup G))
              ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))))),
    cofinalHomSidePosLayerReducedATransition A i hi f χ y
      = χ (Multiplicative.ofAdd (ModuleCat.Hom.hom
          ((TateCohomology.tateCohomologyIsoOfCompatiblePair
              (QuotientGroup.quotientQuotientEquivQuotient (K.unop : Subgroup G)
                (K.unop : Subgroup G) (le_refl _)).symm
              (TateCohomology.infTransCoeffIso A (K.unop : Subgroup G) (K.unop : Subgroup G)
                (le_refl _)) (2 - i)).hom
            ≫ (tateProfiniteDiagram A (2 - i) (by omega)).map f.unop
            ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
              (QuotientGroup.quotientQuotientEquivQuotient (U.unop : Subgroup G)
                (U.unop : Subgroup G) (le_refl _)).symm
              (TateCohomology.infTransCoeffIso A (U.unop : Subgroup G) (U.unop : Subgroup G)
                (le_refl _)) (2 - i)).inv)
          (Multiplicative.toAdd y))) := fun _ _ => rfl

omit [TotallyDisconnectedSpace G] in
/-- Pointwise `rfl`-evaluation of the right side of `cofinalHomSidePosLayerResidualASideMatch`
at the primal composite of `cofinalHomSidePosLayerResidualASidePrimalMatch`. -/
private lemma cofinalHomSidePosLayerResidualASideMatch_rhs_apply (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    haveI : Module.Finite ℤ (Rep.quotientToInvariants A (U.unop : Subgroup G)) :=
      module_finite_fixedRep _ _
    haveI : Module.Finite ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A
        (U.unop : Subgroup G))
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
      module_finite_fixedRep _ _
    ∀ (χ : PontryaginDual (Multiplicative ↥((_root_.tateCohomologyFunctor (2 - i)).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))))))
      (y : Multiplicative ↥((_root_.tateCohomologyFunctor (2 - i)).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (K.unop : Subgroup G))
              ((K.unop : Subgroup G).map (QuotientGroup.mk' (K.unop : Subgroup G)))))),
    (((pontryaginDualLayerCongr
          ((_root_.tateCohomologyFunctor (2 - i)).mapIso
            (residualCoeffReconIsoA A U.unop K.unop (leOfHom f.unop) hAU))).symm.toMonoidHom).comp
        (PontryaginDual.map
          (finiteHeartADeflationCMH
            (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
            (homReducedQuot_surjective U.unop K.unop U.unop K.unop
              (leOfHom f.unop) (leOfHom f.unop))
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
            i hi))) χ y
      = χ (Multiplicative.ofAdd (ModuleCat.Hom.hom
          (((_root_.tateCohomologyFunctor (2 - i)).mapIso
              (residualCoeffReconIsoA A U.unop K.unop (leOfHom f.unop) hAU)).inv
            ≫ finiteHeartADeflation
              (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
              (homReducedQuot_surjective U.unop K.unop U.unop K.unop
                (leOfHom f.unop) (leOfHom f.unop))
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
              i hi)
          (Multiplicative.toAdd y))) := fun _ _ => rfl

omit [TotallyDisconnectedSpace G] in
/-- **A-side match for the residual clause `-3-3`** (deliverable
`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-3-2`).  The honest cofinal reduced
A-side transition `cofinalHomSidePosLayerReducedATransition A i hi f` equals the
A-side leg produced by `nakayamaTatePontryaginEquiv_inflation_naturality` at
`q̄ = homReducedQuot U K U K hUK hUK` — the Pontryagin dual of the abstract
quotient deflation `finiteHeartADeflationCMH q̄ hq̄ (A^U)^{N_U}` — transported at
the codomain through the (A-side) coefficient reconciliation `residualCoeffReconIsoA`
(`-3-3-1-2`).

The mathematical content is that the abstract quotient deflation (norm over
`ker q̄`) and the honest profinite A-layer deflation `(tateProfiniteDiagram A
(2-i)).map f.unop` inside `cofinalHomSidePosLayerReducedATransition` are the SAME
transfer, reconciled by the Noether-III `(A^U)^{N_U} ≅ A^U` identification (via
`cofinalHomSidePosLayerASideEquiv`) at the endpoints and the coefficient recon iso
at the codomain.  This is the deflation-side analogue of the coefficient clause
`-3-2` and chains the residual clause into the honest transition consumed by the
glue `-3-3-3`.  Reduces (machine-checked) to
`cofinalHomSidePosLayerResidualASidePrimalMatch`. -/
-- blueprint.tex tn:nakayama-tate (dual form) + foundations:inf-res (Prop. 1.29)
theorem cofinalHomSidePosLayerResidualASideMatch (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    letI : (K.unop : Subgroup G).Normal := (K.unop).isNormal'
    haveI : Module.Finite ℤ (Rep.quotientToInvariants A (U.unop : Subgroup G)) :=
      module_finite_fixedRep _ _
    haveI : Module.Finite ℤ (Rep.quotientToInvariants (Rep.quotientToInvariants A
        (U.unop : Subgroup G))
        ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
      module_finite_fixedRep _ _
    cofinalHomSidePosLayerReducedATransition A i hi f
      = ((pontryaginDualLayerCongr
          ((_root_.tateCohomologyFunctor (2 - i)).mapIso
            (residualCoeffReconIsoA A U.unop K.unop (leOfHom f.unop) hAU))).symm.toMonoidHom).comp
        (PontryaginDual.map
          (finiteHeartADeflationCMH
            (homReducedQuot U.unop K.unop U.unop K.unop (leOfHom f.unop) (leOfHom f.unop))
            (homReducedQuot_surjective U.unop K.unop U.unop K.unop
              (leOfHom f.unop) (leOfHom f.unop))
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U.unop : Subgroup G))
              ((U.unop : Subgroup G).map (QuotientGroup.mk' (U.unop : Subgroup G))))
            i hi)) := by
  refine MonoidHom.ext (fun χ => ?_)
  refine PontryaginDual.ext (fun y => ?_)
  -- Both sides are evaluated pointwise by the `rfl`-lemmas `…_lhs_apply` / `…_rhs_apply`,
  -- stated at the primal composites; what is left is the primal match.
  rw [cofinalHomSidePosLayerResidualASideMatch_lhs_apply A i hi f,
    cofinalHomSidePosLayerResidualASideMatch_rhs_apply A i hi f hAU,
    cofinalHomSidePosLayerResidualASidePrimalMatch A i hi f hAU]

end ClassFieldTheory
