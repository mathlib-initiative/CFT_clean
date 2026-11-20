/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.Axioms

public import CFT.RepresentationTheory.Homological.ContCohomology.QuotientRelabel

public import CFT.RepresentationTheory.Homological.TateCohomology.CohomologyGroupIso


/-!
# Deflation layer-identification isos: `D^K` over `Γ/K` vs `D` over `Γ`

Prerequisite (deflation layer identification) feeding the quotient
`FormationModule` assembly (route-B' gap g2, task
`foundations-tate-hs-invariants-dimshift-1`).

## Setting

`Γ` a group, `K : Subgroup Γ` normal, `mk' := QuotientGroup.mk' K : Γ →* Γ ⧸ K`
the (surjective) quotient map, and `D : Rep ℤ Γ`.  For subgroups `V ≤ U` of the
quotient `Γ ⧸ K`, write `Ũ := U.comap mk'`, `Ṽ := V.comap mk'` for their
preimages in `Γ` (both `⊇ K = ker mk'`).  The open-subgroup correspondence
`U ↔ Ũ` is the Galois correspondence for the surjection `mk'`.

## Main results (this file)

* `ClassFieldTheory.deflationLayerQuotEquiv` — the finite-quotient group
  isomorphism `↥U ⧸ (V.subgroupOf U) ≃* ↥Ũ ⧸ (Ṽ.subgroupOf Ũ)` identifying the
  two layer index groups `U/V ≅ Ũ/Ṽ`.  Built from the first isomorphism theorem
  applied to the surjection `↥Ũ ↠ ↥U ⧸ (V.subgroupOf U)` whose kernel is exactly
  `Ṽ.subgroupOf Ũ`.
* `ClassFieldTheory.deflationLayerIndex_eq` — the index equality
  `layerIndex (Γ⧸K) U V = layerIndex Γ Ũ Ṽ` (both `= [Ũ:Ṽ] = #(U/V)`), so the
  cyclic targets `cyclicTarget` on the two sides coincide.

The coefficient iso (1), cohomology isos (2), and inflation naturality (4) of
the parent deliverable are split off into child tasks
`foundations-tate-hs-invariants-dimshift-1-1-1` (coeff iso),
`…-1-1-2` (cohomology isos), and `…-1-1-3` (inflation naturality), which build on
the substrate defined here.

Cites blueprint `cf:axioms` / `foundations:conj` (deflation of a class
formation).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Representation
open scoped Pointwise

namespace ClassFieldTheory

universe u

section DeflationGroupIso

variable {Γ : Type u} [Group Γ] (K : Subgroup Γ) [K.Normal]
variable (U V : Subgroup (Γ ⧸ K)) (hVU : V ≤ U)
variable [(V.subgroupOf U).Normal]
variable [((V.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K))).Normal]

/-- The monoid homomorphism `↥(U.comap mk') →* ↥U` induced by the surjection
`mk' : Γ ↠ Γ ⧸ K`: an element `x` of the preimage `Ũ = U.comap mk'` maps to
`mk' x ∈ U`. -/
-- blueprint.tex foundations:conj — restriction of the deflation map to preimage subgroups
@[implicit_reducible]
def deflationPreimageHom :
    (U.comap (QuotientGroup.mk' K)) →* U where
  toFun x := ⟨QuotientGroup.mk' K x.val, Subgroup.mem_comap.mp x.property⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

/-- The surjection `↥Ũ ↠ ↥U ⧸ (V.subgroupOf U)`: deflate into `↥U`, then project
to the finite layer `U/V`. Its kernel is exactly `Ṽ.subgroupOf Ũ`. -/
-- blueprint.tex foundations:conj — the layer-level deflation surjection
@[implicit_reducible]
noncomputable def deflationLayerHom :
    (U.comap (QuotientGroup.mk' K)) →*
      (↥U ⧸ (V.subgroupOf U)) :=
  (QuotientGroup.mk' (V.subgroupOf U)).comp (deflationPreimageHom K U)

omit [((V.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K))).Normal] in
@[simp] theorem deflationLayerHom_apply (x : U.comap (QuotientGroup.mk' K)) :
    deflationLayerHom K U V x = QuotientGroup.mk (deflationPreimageHom K U x) := rfl

omit [((V.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K))).Normal] in
theorem deflationLayerHom_surjective :
    Function.Surjective (deflationLayerHom K U V) := by
  intro y
  induction y using QuotientGroup.induction_on with | H u =>
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective K u.val
  refine ⟨⟨g, ?_⟩, ?_⟩
  · rw [Subgroup.mem_comap, hg]; exact u.property
  · rw [deflationLayerHom_apply]
    congr 1
    ext
    exact hg

@[simp] theorem deflationPreimageHom_coe (x : U.comap (QuotientGroup.mk' K)) :
    ((deflationPreimageHom K U x : U) : Γ ⧸ K) = QuotientGroup.mk' K x.val := rfl

omit [((V.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K))).Normal] in
theorem deflationLayerHom_ker :
    (deflationLayerHom K U V).ker = (V.comap (QuotientGroup.mk' K)).subgroupOf
      (U.comap (QuotientGroup.mk' K)) := by
  ext x
  simp only [MonoidHom.mem_ker, deflationLayerHom, MonoidHom.comp_apply,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
    Subgroup.mem_comap, deflationPreimageHom_coe]

/-- **The finite-quotient layer group isomorphism** `U/V ≅ Ũ/Ṽ`, i.e.
`↥U ⧸ (V.subgroupOf U) ≃* ↥Ũ ⧸ (Ṽ.subgroupOf Ũ)`, identifying the two layer
index groups. First isomorphism theorem for the surjection `deflationLayerHom`
whose kernel is `Ṽ.subgroupOf Ũ`. -/
-- blueprint.tex foundations:conj — layer group iso `U/V ≅ Ũ/Ṽ` for deflation
@[implicit_reducible]
noncomputable def deflationLayerQuotEquiv :
    (↥U ⧸ (V.subgroupOf U)) ≃*
      (↥(U.comap (QuotientGroup.mk' K)) ⧸
        (V.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K))) :=
  ((QuotientGroup.quotientKerEquivOfSurjective (deflationLayerHom K U V)
      (deflationLayerHom_surjective K U V)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (deflationLayerHom_ker K U V)))

end DeflationGroupIso

section DeflationIndex

variable {Γ : Type u} [Group Γ] (K : Subgroup Γ) [K.Normal]
variable (U V : Subgroup (Γ ⧸ K))

/-- **Index equality** `[U:V] = [Ũ:Ṽ]`: the relative index of `V ≤ U` in the
quotient `Γ ⧸ K` equals the relative index of the preimages `Ṽ ≤ Ũ` in `Γ`. Both
equal `#(U/V) = #(Ũ/Ṽ)` (the deflation identifies these layers). Reuse of
`Subgroup.relIndex_comap`. -/
-- blueprint.tex cf:axioms / foundations:conj — layerIndex (Γ⧸K) U V = layerIndex Γ Ũ Ṽ
theorem deflationLayerIndex_eq :
    (V.comap (QuotientGroup.mk' K)).relIndex (U.comap (QuotientGroup.mk' K))
      = V.relIndex U := by
  rw [Subgroup.relIndex_comap,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) U]

end DeflationIndex

section DeflationCoeff

variable {k Γ : Type u} [CommRing k] [Group Γ] (K : Subgroup Γ) [K.Normal]
variable (U V : Subgroup (Γ ⧸ K)) (hVU : V ≤ U)
variable [(V.subgroupOf U).Normal]
variable [((V.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K))).Normal]
variable (D : Rep k Γ)


/-- The kernel `K = ker mk'` is contained in the preimage `W.comap mk'` of any subgroup
`W ≤ Γ ⧸ K` (as `mk' k = 1 ∈ W`). In particular `K ≤ Ũ` and `K ≤ Ṽ`. -/
-- blueprint.tex foundations:conj — `K ⊆ Ṽ ⊆ Ũ` for deflation preimages
theorem le_comap_mk' (W : Subgroup (Γ ⧸ K)) :
    K ≤ W.comap (QuotientGroup.mk' K) := by
  intro k hk
  have hk1 : QuotientGroup.mk' K k = 1 := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hk
  rw [Subgroup.mem_comap, hk1]; exact W.one_mem

/-- Action of `Rep.quotientToInvariants D K` on the `K`-invariants module, evaluated at a
class `↑g`: it is `D.ρ g` on underlying vectors.  This is `ofQuotient_coe_apply` for the
induced quotient representation. -/
-- blueprint.tex foundations:conj — `(D^K).ρ (↑g)` acts as `D.ρ g`
theorem fixedRep_rho_coe_val (g : Γ)
    (x : Representation.invariants (D.ρ.comp K.subtype)) :
    (((Rep.quotientToInvariants D K).ρ (QuotientGroup.mk' K g) x :
        Representation.invariants (D.ρ.comp K.subtype)) : D) = D.ρ g x.val := rfl

/-- `deflationLayerQuotEquiv` sends the class of `deflationLayerHom x` (in `↥U ⧸ V`)
to the class of `x` (in `↥Ũ ⧸ Ṽ`): the inverse identity for the first-iso construction. -/
-- blueprint.tex foundations:conj — behaviour of the layer group iso on generators
theorem deflationLayerQuotEquiv_deflationLayerHom (x : U.comap (QuotientGroup.mk' K)) :
    deflationLayerQuotEquiv K U V (deflationLayerHom K U V x) = QuotientGroup.mk x := by
  have hE2 : (QuotientGroup.quotientMulEquivOfEq
      (deflationLayerHom_ker K U V)).symm (QuotientGroup.mk x)
      = QuotientGroup.mk x := by
    apply (QuotientGroup.quotientMulEquivOfEq (deflationLayerHom_ker K U V)).injective
    rw [MulEquiv.apply_symm_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  have h : (deflationLayerQuotEquiv K U V).symm (QuotientGroup.mk x)
      = deflationLayerHom K U V x := by
    simp only [deflationLayerQuotEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm]
    rw [hE2]
    exact QuotientGroup.kerLift_mk (deflationLayerHom K U V) x
  rw [← h, MulEquiv.apply_symm_apply]

/-- The inverse layer group iso sends the class of `x` to the class of its
deflation `deflationPreimageHom x`. Inverse form of
`deflationLayerQuotEquiv_deflationLayerHom`, the shape consumed by the
inflation-naturality square. -/
-- blueprint.tex foundations:conj -- inverse layer group iso on generators
theorem deflationLayerQuotEquiv_symm_mk (x : U.comap (QuotientGroup.mk' K)) :
    (deflationLayerQuotEquiv K U V).symm (QuotientGroup.mk x)
      = QuotientGroup.mk (deflationPreimageHom K U x) := by
  apply (deflationLayerQuotEquiv K U V).injective
  rw [MulEquiv.apply_symm_apply]
  rw [← deflationLayerHom_apply, deflationLayerQuotEquiv_deflationLayerHom]

omit [(V.subgroupOf U).Normal]
  [((V.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K))).Normal] in
/-- Forward `K`-invariance: a `Ṽ.subgroupOf Ũ`-fixed vector of `D` is `K`-fixed
(since `K ≤ Ṽ`, `K ≤ Ũ`). -/
theorem deflationCoeff_memK
    (y : Representation.invariants
      (((D.ρ.comp (U.comap (QuotientGroup.mk' K)).subtype).comp
        ((V.comap (QuotientGroup.mk' K)).subgroupOf
          (U.comap (QuotientGroup.mk' K))).subtype))) :
    y.val ∈ Representation.invariants (D.ρ.comp K.subtype) := by
  intro k
  have hkU : (k : Γ) ∈ U.comap (QuotientGroup.mk' K) := le_comap_mk' K U k.property
  have hkV : (⟨(k : Γ), hkU⟩ : U.comap (QuotientGroup.mk' K)) ∈
      (V.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K)) := by
    rw [Subgroup.mem_subgroupOf]; exact le_comap_mk' K V k.property
  simpa using y.property ⟨⟨(k : Γ), hkU⟩, hkV⟩

omit [(V.subgroupOf U).Normal]
  [((V.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K))).Normal] in
/-- Membership of the identified `K`-fixed vector in the `(D^K)|_U`-layer invariants. -/
theorem deflationCoeff_memOuter
    (y : Representation.invariants
      (((D.ρ.comp (U.comap (QuotientGroup.mk' K)).subtype).comp
        ((V.comap (QuotientGroup.mk' K)).subgroupOf
          (U.comap (QuotientGroup.mk' K))).subtype))) :
    (⟨y.val, deflationCoeff_memK K U V D y⟩ :
        Representation.invariants (D.ρ.comp K.subtype)) ∈
      Representation.invariants
        (((Rep.quotientToInvariants D K).ρ.comp U.subtype).comp (V.subgroupOf U).subtype) := by
  intro t
  apply Subtype.ext
  obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective K ((t : U) : Γ ⧸ K)
  have hbU : b ∈ U.comap (QuotientGroup.mk' K) := by
    rw [Subgroup.mem_comap, hb]; exact (t : U).property
  have hbV : b ∈ V.comap (QuotientGroup.mk' K) := by
    rw [Subgroup.mem_comap, hb]
    have := t.property; rw [Subgroup.mem_subgroupOf] at this; exact this
  have hbVU : (⟨b, hbU⟩ : U.comap (QuotientGroup.mk' K)) ∈
      (V.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K)) := by
    rw [Subgroup.mem_subgroupOf]; exact hbV
  have hy := y.property ⟨⟨b, hbU⟩, hbVU⟩
  have hcoe : ((t : U) : Γ ⧸ K) = QuotientGroup.mk' K b := hb.symm
  change (((Rep.quotientToInvariants D K).ρ ((t : U) : Γ ⧸ K)) ⟨y.val, _⟩ :
      Representation.invariants (D.ρ.comp K.subtype)).val = y.val
  rw [hcoe, fixedRep_rho_coe_val K D b ⟨y.val, deflationCoeff_memK K U V D y⟩]
  simpa using hy

omit [(V.subgroupOf U).Normal]
  [((V.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K))).Normal] in
/-- Backward invariance: a `V.subgroupOf U`-fixed vector of `(D^K)|_U` is
`Ṽ.subgroupOf Ũ`-fixed as a vector of `D`. -/
theorem deflationCoeff_memRHS
    (z : Representation.invariants
      (((Rep.quotientToInvariants D K).ρ.comp U.subtype).comp (V.subgroupOf U).subtype)) :
    (z.val.val : D) ∈ Representation.invariants
      (((D.ρ.comp (U.comap (QuotientGroup.mk' K)).subtype).comp
        ((V.comap (QuotientGroup.mk' K)).subgroupOf
          (U.comap (QuotientGroup.mk' K))).subtype)) := by
  intro s
  have hsV : ((s : U.comap (QuotientGroup.mk' K)) : Γ) ∈ V.comap (QuotientGroup.mk' K) := by
    have := s.property; rw [Subgroup.mem_subgroupOf] at this; exact this
  have hclsU : (QuotientGroup.mk' K ((s : U.comap (QuotientGroup.mk' K)) : Γ)) ∈ U :=
    (s : U.comap (QuotientGroup.mk' K)).property
  have hclsV : (QuotientGroup.mk' K ((s : U.comap (QuotientGroup.mk' K)) : Γ)) ∈ V := hsV
  have htVU : (⟨QuotientGroup.mk' K ((s : U.comap (QuotientGroup.mk' K)) : Γ), hclsU⟩ : U) ∈
      V.subgroupOf U := by rw [Subgroup.mem_subgroupOf]; exact hclsV
  have hz := z.property ⟨⟨_, hclsU⟩, htVU⟩
  change D.ρ ((s : U.comap (QuotientGroup.mk' K)) : Γ) z.val.val = z.val.val
  rw [← fixedRep_rho_coe_val K D ((s : U.comap (QuotientGroup.mk' K)) : Γ) z.val]
  exact congrArg Subtype.val hz

/-- **Coefficient identification (linear).** The underlying `ℤ`-linear identity-on-`D`
identification of the layer coefficients: the `Ṽ.subgroupOf Ũ`-invariants of `D|_Ũ`
equal the `V.subgroupOf U`-invariants of `(D^K)|_U`, both being `{v ∈ D : v` fixed by
`Ṽ}` (using `K ≤ Ṽ` so `Ṽ`-fixed ⟺ `K`-fixed and `V`-fixed). -/
-- blueprint.tex foundations:conj / cf:axioms — `(D^K)^V = D^Ṽ` on vectors
@[implicit_reducible]
noncomputable def deflationLayerCoeffLinearEquiv :
    Representation.invariants
      (((D.ρ.comp (U.comap (QuotientGroup.mk' K)).subtype).comp
        ((V.comap (QuotientGroup.mk' K)).subgroupOf
          (U.comap (QuotientGroup.mk' K))).subtype))
      ≃ₗ[k] Representation.invariants
        (((Rep.quotientToInvariants D K).ρ.comp U.subtype).comp (V.subgroupOf U).subtype) where
  toFun y := ⟨⟨y.val, deflationCoeff_memK K U V D y⟩, deflationCoeff_memOuter K U V D y⟩
  invFun z := ⟨z.val.val, deflationCoeff_memRHS K U V D z⟩
  map_add' _ _ := by apply Subtype.ext; apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; apply Subtype.ext; rfl
  left_inv _ := by apply Subtype.ext; rfl
  right_inv _ := by apply Subtype.ext; apply Subtype.ext; rfl

omit [(V.subgroupOf U).Normal]
  [((V.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K))).Normal] in
@[simp] theorem deflationLayerCoeffLinearEquiv_coe
    (y : Representation.invariants
      (((D.ρ.comp (U.comap (QuotientGroup.mk' K)).subtype).comp
        ((V.comap (QuotientGroup.mk' K)).subgroupOf
          (U.comap (QuotientGroup.mk' K))).subtype))) :
    (((deflationLayerCoeffLinearEquiv K U V D y).val :
        Representation.invariants (D.ρ.comp K.subtype)).val : D) = y.val := rfl

/-- **The deflation coefficient isomorphism** of the parent deliverable (1):
`Rep.res (deflationLayerQuotEquiv K U V).toMonoidHom (layerCoeff D Ũ Ṽ) ≅
  layerCoeff (D^K) U V`, i.e. `((D^K)|_U)^{V.subgroupOf U} ≅ (D|_Ũ)^{Ṽ.subgroupOf Ũ}`
transported along the layer group iso `U/V ≅ Ũ/Ṽ`.  Identity-on-`D` on vectors. -/
-- blueprint.tex foundations:conj / cf:axioms — deflation coefficient iso
@[implicit_reducible]
noncomputable def deflationLayerCoeffIso :
    Rep.res (deflationLayerQuotEquiv K U V).toMonoidHom
        (Rep.quotientToInvariants (Rep.res (U.comap (QuotientGroup.mk' K)).subtype D)
          ((V.comap (QuotientGroup.mk' K)).subgroupOf
            (U.comap (QuotientGroup.mk' K)))) ≅
      Rep.quotientToInvariants (Rep.res U.subtype (Rep.quotientToInvariants D K))
        (V.subgroupOf U) :=
  Rep.mkIso <| Representation.Equiv.mk (deflationLayerCoeffLinearEquiv K U V D) <| by
    intro g
    obtain ⟨x, rfl⟩ := deflationLayerHom_surjective K U V g
    simp only [Rep.res_obj_ρ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [deflationLayerQuotEquiv_deflationLayerHom K U V x]
    refine LinearMap.ext fun v => ?_
    rfl

/-!
### Cohomology isos (deliverable (2))

Applying the group-cohomology change-of-group transport
`TateCohomology.groupCohomologyIsoOfCompatiblePair` to the compatible pair
`(deflationLayerQuotEquiv K U V, deflationLayerCoeffIso K U V D)` gives, in each
degree `n`, the isomorphism
  `groupCohomology (layerCoeff (D^K) U V) n ≅ groupCohomology (layerCoeff D Ũ Ṽ) n`.
We package degrees `1` and `2`.

**Packaging choice.**  The `AxiomsSubstrate.layerCohH1/H2` are stated over
`OpenSubgroup`; here the layer coefficients are the plain-`Subgroup` `Rep.quotientToInvariants`
expressions (matching `deflationLayerCoeffIso`).  On the route-B' consumer side
`Γ` is finite discrete, so every subgroup is open and
`AxiomsSubstrate.layerCoeff A U V` (for `U V : OpenSubgroup`) unfolds to exactly
these `Rep.quotientToInvariants (Rep.res U.subtype A) (V.subgroupOf U)` objects; hence the
assembly task `-1-2` can read off `layerCohH1/H2` from these by supplying the
`OpenSubgroup` packaging.  We therefore state the isos over the plain-`Subgroup`
coefficients, matching `deflationLayerCoeffIso`. -/

/-- **The deflation degree-1 cohomology iso** of the parent deliverable (2):
`groupCohomology (layerCoeff (D^K) U V) 1 ≅ groupCohomology (layerCoeff D Ũ Ṽ) 1`
(i.e. `Ĥ¹(U/V, (D^K)^V) ≅ Ĥ¹(Ũ/Ṽ, D^Ṽ)` in the ordinary/positive range),
induced by the compatible pair `(deflationLayerQuotEquiv, deflationLayerCoeffIso)`
via `groupCohomology.map` along `deflationLayerQuotEquiv`. -/
-- blueprint.tex foundations:H1 / foundations:conj / cf:axioms — deflation H¹ iso
noncomputable def deflationLayerCohH1Iso :
    groupCohomology (Rep.quotientToInvariants
        (Rep.res U.subtype (Rep.quotientToInvariants D K)) (V.subgroupOf U)) 1
      ≅ groupCohomology
        (Rep.quotientToInvariants (Rep.res (U.comap (QuotientGroup.mk' K)).subtype D)
          ((V.comap (QuotientGroup.mk' K)).subgroupOf
            (U.comap (QuotientGroup.mk' K)))) 1 :=
  TateCohomology.groupCohomologyIsoOfCompatiblePair
    (deflationLayerQuotEquiv K U V) (deflationLayerCoeffIso K U V D) 1

/-- **The deflation degree-2 cohomology iso** of the parent deliverable (2):
`groupCohomology (layerCoeff (D^K) U V) 2 ≅ groupCohomology (layerCoeff D Ũ Ṽ) 2`
(i.e. `Ĥ²(U/V, (D^K)^V) ≅ Ĥ²(Ũ/Ṽ, D^Ṽ)` in the ordinary/positive range),
induced by the compatible pair `(deflationLayerQuotEquiv, deflationLayerCoeffIso)`
via `groupCohomology.map` along `deflationLayerQuotEquiv`. -/
-- blueprint.tex foundations:H2 / foundations:conj / cf:axioms — deflation H² iso
noncomputable def deflationLayerCohH2Iso :
    groupCohomology (Rep.quotientToInvariants
        (Rep.res U.subtype (Rep.quotientToInvariants D K)) (V.subgroupOf U)) 2
      ≅ groupCohomology
        (Rep.quotientToInvariants (Rep.res (U.comap (QuotientGroup.mk' K)).subtype D)
          ((V.comap (QuotientGroup.mk' K)).subgroupOf
            (U.comap (QuotientGroup.mk' K)))) 2 :=
  TateCohomology.groupCohomologyIsoOfCompatiblePair
    (deflationLayerQuotEquiv K U V) (deflationLayerCoeffIso K U V D) 2

end DeflationCoeff

section DeflationInflationNaturality

variable {k Γ : Type u} [CommRing k] [Group Γ] (K : Subgroup Γ) [K.Normal]
variable (U V W : Subgroup (Γ ⧸ K)) (hWV : W ≤ V)
variable [(V.subgroupOf U).Normal] [(W.subgroupOf U).Normal]
variable [((V.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K))).Normal]
variable [((W.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K))).Normal]
variable (D : Rep k Γ)

open ContinuousCohomology (inflationMap)
open TateCohomology (groupCohomologyIsoOfCompatiblePair_hom)

/-- **Inflation naturality of the deflation H² layer iso** (parent deliverable (4)).
For a chain `W ≤ V ≤ U` of subgroups of `Γ ⧸ K` (all normal in `U`, with preimages
`W̃ ≤ Ṽ ≤ Ũ` in `Γ`), the deflation H² layer iso intertwines layer inflation on
the `(D^K)`-over-`Γ/K` side with layer inflation on the `D`-over-`Γ` side:

    coh((D^K),U,V) --inf_{DK}--> coh((D^K),U,W)
         | ≅ iso_V                     | ≅ iso_W
         v                             v
    coh(D,Ũ,Ṽ) ----inf_D------> coh(D,Ũ,W̃)

commutes.  Both inflations are `ContinuousCohomology.inflationMap` (`= layerInf`
on the finite-discrete route-B' consumer side, where every subgroup is open);
the two vertical isos are `deflationLayerCohH2Iso`.  Proof: expand both maps to
`groupCohomology.map`, combine composites with `groupCohomology.map_comp`, and
apply `groupCohomology.map_congr` — the underlying group homs agree
(`deflationLayerQuotEquiv_symm_mk` + `QuotientGroup.map_mk`) and the coefficient
morphisms are both the identity-on-`D`-vectors inclusion. -/
-- blueprint.tex foundations:inf-res / cf:axioms / foundations:conj
-- (deflation H² inflation naturality)
theorem deflationLayerCohH2Iso_naturality_inf :
    inflationMap (A := Rep.res U.subtype (Rep.quotientToInvariants D K))
        (Subgroup.subgroupOf_mono U hWV) 2 ≫ (deflationLayerCohH2Iso K U W D).hom
      = (deflationLayerCohH2Iso K U V D).hom ≫
        inflationMap (A := Rep.res (U.comap (QuotientGroup.mk' K)).subtype D)
          (Subgroup.subgroupOf_mono (U.comap (QuotientGroup.mk' K))
            (Subgroup.comap_mono hWV)) 2 := by
  rw [inflationMap, inflationMap, deflationLayerCohH2Iso, deflationLayerCohH2Iso,
    groupCohomologyIsoOfCompatiblePair_hom, groupCohomologyIsoOfCompatiblePair_hom,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ 2
  · refine MonoidHom.ext fun x => ?_
    induction x using QuotientGroup.induction_on with | H u =>
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, QuotientGroup.map_mk,
      MonoidHom.id_apply, deflationLayerQuotEquiv_symm_mk]
  · refine LinearMap.ext fun v => ?_
    apply Subtype.ext
    rfl

end DeflationInflationNaturality

section PlainRestriction

/-! ### Plain-`Subgroup` layer restriction machinery

The `AxiomsSubstrate.layerRes` / `layerResHom` / `layerResCoeff` are stated over
`OpenSubgroup`.  As with the plain-`Subgroup` `inflationMap` used for the
inflation-square naturality (`deflationLayerCohH2Iso_naturality_inf`), the
deflation restriction square lives over the plain-`Subgroup` `Rep.quotientToInvariants`
coefficient objects that `deflationLayerCohH2Iso` uses on both base groups.  We
therefore mirror `layerResHom`/`layerResCoeff` for plain subgroups here; on the
finite-discrete route-B' consumer side (where every subgroup is open) they
coincide with `layerResHom`/`layerResCoeff` so `-1-2` reads off `layerRes`
naturality by supplying the `OpenSubgroup` packaging. -/

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
variable (U V W : Subgroup G) (hVU : V ≤ U)
variable [(W.subgroupOf U).Normal] [(W.subgroupOf V).Normal]


/-- The group homomorphism `V/W ↪ U/W`, i.e. `↥V ⧸ (W.subgroupOf V) →* ↥U ⧸
(W.subgroupOf U)`, induced by the inclusion `V ↪ U` (for a chain `W ⊆ V ⊆ U`).
Plain-`Subgroup` analogue of `AxiomsSubstrate.layerResHom`. -/
-- blueprint.tex foundations:inf-res (Def. 1.14) — the injection `V/W ↪ U/W`
@[implicit_reducible]
noncomputable def resQuotHom :
    (↥V ⧸ (W.subgroupOf V)) →* (↥U ⧸ (W.subgroupOf U)) :=
  QuotientGroup.map (W.subgroupOf V) (W.subgroupOf U)
    (Subgroup.inclusion hVU)
    (by
      intro x hx
      rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
      rw [Subgroup.mem_subgroupOf] at hx
      simpa using hx)

omit [(W.subgroupOf U).Normal] [(W.subgroupOf V).Normal] in
include hVU in
/-- Membership transfer for the layer coefficients: a vector of `A` fixed by `W`
viewed inside `↥U` is fixed by `W` viewed inside `↥V`, for `W ⊆ V ⊆ U`.
Plain-`Subgroup` analogue of `AxiomsSubstrate.layerCoeff_invariants_le`. -/
-- blueprint.tex foundations:inf-res (Def. 1.14) — coefficient identification `C^W ≅ C^W`
theorem res_invariants_le :
    Representation.invariants
        ((Rep.res U.subtype A).ρ.comp (W.subgroupOf U).subtype) ≤
      Representation.invariants
        ((Rep.res V.subtype A).ρ.comp (W.subgroupOf V).subtype) := by
  intro a ha w
  have hwU : ((w : V) : G) ∈ U := hVU (w : V).property
  exact ha ⟨⟨((w : V) : G), hwU⟩, by
    have := w.property; rw [Subgroup.mem_subgroupOf] at this ⊢; simpa using this⟩

/-- The coefficient morphism `C^W|_{V/W} ⟶ C^W` underlying restriction: the
`V/W`-equivariant identity-on-vectors inclusion.  Plain-`Subgroup` analogue of
`AxiomsSubstrate.layerResCoeff`. -/
-- blueprint.tex foundations:inf-res (Def. 1.14) — coefficient morphism for restriction
@[implicit_reducible]
noncomputable def resCoeffHom :
    Rep.res (resQuotHom U V W hVU)
        (Rep.quotientToInvariants (Rep.res U.subtype A) (W.subgroupOf U)) ⟶
      Rep.quotientToInvariants (Rep.res V.subtype A) (W.subgroupOf V) :=
  Rep.ofHom ⟨Submodule.inclusion (res_invariants_le A U V W hVU),
    fun g => QuotientGroup.induction_on g fun _ => rfl⟩

end PlainRestriction

section DeflationRestrictionNaturality

variable {k Γ : Type u} [CommRing k] [Group Γ] (K : Subgroup Γ) [K.Normal]
variable (U V W : Subgroup (Γ ⧸ K)) (hVU : V ≤ U)
variable [(W.subgroupOf U).Normal] [(W.subgroupOf V).Normal]
variable [((W.comap (QuotientGroup.mk' K)).subgroupOf (U.comap (QuotientGroup.mk' K))).Normal]
variable [((W.comap (QuotientGroup.mk' K)).subgroupOf (V.comap (QuotientGroup.mk' K))).Normal]
variable (D : Rep k Γ)

open TateCohomology (groupCohomologyIsoOfCompatiblePair_hom)

/-- **Restriction naturality of the deflation H² layer iso** (companion of
`deflationLayerCohH2Iso_naturality_inf`).  For a chain `W ≤ V ≤ U` of subgroups
of `Γ ⧸ K` with preimages `W̃ ≤ Ṽ ≤ Ũ` in `Γ`, the deflation H² layer iso
intertwines the change-of-base-group restriction `V/W ↪ U/W` on the
`(D^K)`-over-`Γ/K` side with the restriction `Ṽ/W̃ ↪ Ũ/W̃` on the `D`-over-`Γ`
side:

    coh((D^K),U,W) --res_{DK}--> coh((D^K),V,W)
         | ≅ iso_{U,W}                 | ≅ iso_{V,W}
         v                            v
    coh(D,Ũ,W̃) ----res_D------> coh(D,Ṽ,W̃)

commutes.  Both restrictions are `groupCohomology.map` of `resQuotHom`/
`resCoeffHom` (`= layerRes` on the finite-discrete route-B' consumer side); the
two vertical isos are `deflationLayerCohH2Iso` at the two base groups `U` and
`V`.  Proof mirrors the inflation case: expand both isos to `groupCohomology.map`
along `deflationLayerQuotEquiv .symm`, combine the composites with
`groupCohomology.map_comp`, then close with `groupCohomology.map_congr` — the two composite
group homs `Ṽ/W̃ →* U/W` agree on generators (`deflationLayerQuotEquiv_symm_mk`
+ `QuotientGroup.map_mk`, both sending `mk u` to `mk ⟨mk' u.1, _⟩`) and both
composite coefficient morphisms are the identity-on-`D`-vectors inclusion. -/
-- blueprint.tex foundations:inf-res / cf:axioms / foundations:conj
-- (deflation H² restriction naturality)
theorem deflationLayerCohH2Iso_naturality_res :
    groupCohomology.map (resQuotHom U V W hVU)
        (resCoeffHom (Rep.quotientToInvariants D K) U V W hVU) 2
        ≫ (deflationLayerCohH2Iso K V W D).hom
      = (deflationLayerCohH2Iso K U W D).hom ≫
        groupCohomology.map
          (resQuotHom (U.comap (QuotientGroup.mk' K)) (V.comap (QuotientGroup.mk' K))
            (W.comap (QuotientGroup.mk' K)) (Subgroup.comap_mono hVU))
          (resCoeffHom D (U.comap (QuotientGroup.mk' K)) (V.comap (QuotientGroup.mk' K))
            (W.comap (QuotientGroup.mk' K)) (Subgroup.comap_mono hVU)) 2 := by
  rw [deflationLayerCohH2Iso, deflationLayerCohH2Iso,
    groupCohomologyIsoOfCompatiblePair_hom, groupCohomologyIsoOfCompatiblePair_hom,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ 2
  · refine MonoidHom.ext fun x => ?_
    induction x using QuotientGroup.induction_on with | H u =>
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, resQuotHom,
      QuotientGroup.map_mk, deflationLayerQuotEquiv_symm_mk]
    rfl
  · refine LinearMap.ext fun v => ?_
    rfl

end DeflationRestrictionNaturality

section FormationModuleFixed

/-! ### Quotient formation-module assembly `FormationModule (D^K)` over `Γ/K`

Parent deliverable (A) of `foundations-tate-hs-invariants-dimshift-1-2`.  Given a
`FormationModule D` for the topological group `Γ`, deflate it to a
`FormationModule (Rep.quotientToInvariants D K)` for the quotient topological group `Γ ⧸ K`,
transporting each `cf:axioms` field across the layer-identification isos landed
above: the coefficient iso (`deflationLayerCoeffIso`), the H¹/H² cohomology isos
(`deflationLayerCohH1Iso`/`deflationLayerCohH2Iso`), the index equality
(`deflationLayerIndex_eq`) and the inflation/restriction naturality squares
(`deflationLayerCohH2Iso_naturality_inf`/`_res`).

For `U : OpenSubgroup (Γ ⧸ K)` the preimage `Ũ := U.comap mk'` is an
`OpenSubgroup Γ` (the quotient map `mk'` is continuous), and
`(Ũ : Subgroup Γ) = (U : Subgroup (Γ ⧸ K)).comap mk'` by definition, so the
deflation isos (stated over the plain-`Subgroup` preimages) transport exactly
onto `fm`'s fields at `Ũ, Ṽ`.

Cites blueprint `cf:axioms` (deflation of a class formation). -/

variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ]


omit [IsTopologicalGroup Γ] in
/-- Continuity of the quotient map `mk' : Γ → Γ ⧸ K` (as needed to pull back
open subgroups of `Γ ⧸ K` to open subgroups of `Γ`). -/
theorem continuous_mk'_quotient (K : Subgroup Γ) [K.Normal] :
    Continuous (QuotientGroup.mk' K) := QuotientGroup.continuous_mk

/-- The preimage `Ũ := U.comap mk'` of an open subgroup `U ≤ Γ ⧸ K` as an
`OpenSubgroup Γ`.  Its underlying subgroup is `(U : Subgroup (Γ ⧸ K)).comap mk'`
by definition. -/
-- blueprint.tex foundations:conj — open-subgroup preimage `Ũ` for deflation
--
-- Spelled as a structure literal (rather than `OpenSubgroup.comap mk' _ U`) and tagged
-- `@[implicit_reducible]`: the underlying subgroup `(fixedPreimage K U : Subgroup Γ)` is then
-- *reducibly* `U.comap mk'`, the spelling of the deflation isos, so the formation-module
-- transports below match `fm.res_square` at `fixedPreimage` without a transparency flag.
@[implicit_reducible]
noncomputable def fixedPreimage (K : Subgroup Γ) [K.Normal]
    (U : OpenSubgroup (Γ ⧸ K)) : OpenSubgroup Γ where
  toSubgroup := (U : Subgroup (Γ ⧸ K)).comap (QuotientGroup.mk' K)
  isOpen' := U.isOpen.preimage (continuous_mk'_quotient K)

omit [IsTopologicalGroup Γ] in
@[simp] theorem fixedPreimage_toSubgroup (K : Subgroup Γ) [K.Normal]
    (U : OpenSubgroup (Γ ⧸ K)) :
    (fixedPreimage K U : Subgroup Γ)
      = (U : Subgroup (Γ ⧸ K)).comap (QuotientGroup.mk' K) := rfl

omit [IsTopologicalGroup Γ] in
theorem fixedPreimage_mono (K : Subgroup Γ) [K.Normal]
    {U V : OpenSubgroup (Γ ⧸ K)} (hVU : V ≤ U) :
    fixedPreimage K V ≤ fixedPreimage K U :=
  Subgroup.comap_mono (f := QuotientGroup.mk' K) hVU

/-- The preimage layer `Ṽ.subgroupOf Ũ` is normal in `Ũ` (it is the kernel of
the surjection `deflationLayerHom`).  Registered as an instance so the deflation
isos and `fm.inv/…` at `Ũ, Ṽ` find their normality hypotheses. -/
instance fixedPreimage_subgroupOf_normal (K : Subgroup Γ) [K.Normal]
    (U V : OpenSubgroup (Γ ⧸ K))
    [((V : Subgroup (Γ ⧸ K)).subgroupOf (U : Subgroup (Γ ⧸ K))).Normal] :
    ((fixedPreimage K V : Subgroup Γ).subgroupOf (fixedPreimage K U : Subgroup Γ)).Normal := by
  rw [fixedPreimage_toSubgroup, fixedPreimage_toSubgroup,
    ← deflationLayerHom_ker K (U : Subgroup (Γ ⧸ K)) (V : Subgroup (Γ ⧸ K))]
  infer_instance

/-- The comap-form spelling of `fixedPreimage_subgroupOf_normal`, so that
`deflationLayerCohH2Iso K ↑U ↑V D` (and the layer iso/`layerRes` at the plain
comap subgroups) can synthesize its normality hypothesis by type-class search. -/
instance fixedPreimage_comap_subgroupOf_normal (K : Subgroup Γ) [K.Normal]
    (U V : OpenSubgroup (Γ ⧸ K))
    [((V : Subgroup (Γ ⧸ K)).subgroupOf (U : Subgroup (Γ ⧸ K))).Normal] :
    (((V : Subgroup (Γ ⧸ K)).comap (QuotientGroup.mk' K)).subgroupOf
      ((U : Subgroup (Γ ⧸ K)).comap (QuotientGroup.mk' K))).Normal :=
  fixedPreimage_subgroupOf_normal K U V

omit [IsTopologicalGroup Γ] in
/-- Index equality for the deflation: `[U:V] = [Ũ:Ṽ]` at the `layerIndex` level. -/
-- blueprint.tex cf:axioms — layerIndex (Γ⧸K) U V = layerIndex Γ Ũ Ṽ
theorem fixedLayerIndex_eq (K : Subgroup Γ) [K.Normal] (U V : OpenSubgroup (Γ ⧸ K)) :
    layerIndex (fixedPreimage K U) (fixedPreimage K V) = layerIndex U V :=
  deflationLayerIndex_eq K (U : Subgroup (Γ ⧸ K)) (V : Subgroup (Γ ⧸ K))

/-- Coe-value of the cast-transported cyclic-target equiv: transporting an
`AddEquiv` into `cyclicTarget` along an index equality leaves the underlying
`ℚ/ℤ`-value of its output unchanged. -/
theorem cyclicTarget_addEquiv_cast_apply {A : Type*} [AddCommGroup A] {m n : ℕ}
    (h : m = n) (φ : A ≃+ cyclicTarget m) (x : A) :
    ((h ▸ φ) x : cyclicTarget n) = h ▸ (φ x : cyclicTarget m) := by
  subst h; rfl

/-- **`inv` field** of the quotient formation module: the invariant isomorphism
`Ĥ²(U/V, (D^K)^V) ≃ (1/[U:V])ℤ/ℤ`, transported from `fm.inv Ũ Ṽ` across the
H² deflation iso and the index equality. -/
-- blueprint.tex cf:axioms — deflated invariant isomorphism
noncomputable def formationModuleFixedInv (K : Subgroup Γ) [K.Normal]
    {D : Rep k Γ} (fm : FormationModule D)
    (U V : OpenSubgroup (Γ ⧸ K)) (hVU : V ≤ U)
    [((V : Subgroup (Γ ⧸ K)).subgroupOf (U : Subgroup (Γ ⧸ K))).Normal] :
    layerCohH2 (Rep.quotientToInvariants D K) U V hVU ≃+ cyclicTarget (layerIndex U V) := by
  haveI hn : ((V : Subgroup (Γ ⧸ K)).comap (QuotientGroup.mk' K)).subgroupOf
      ((U : Subgroup (Γ ⧸ K)).comap (QuotientGroup.mk' K)) |>.Normal :=
    fixedPreimage_subgroupOf_normal K U V
  have e := (deflationLayerCohH2Iso K (U : Subgroup (Γ ⧸ K)) (V : Subgroup (Γ ⧸ K)) D).toLinearEquiv
  exact (fixedLayerIndex_eq K U V) ▸
    (e.toAddEquiv.trans (fm.inv (fixedPreimage K U) (fixedPreimage K V) (fixedPreimage_mono K hVU)))

omit [IsTopologicalGroup Γ] in
/-- **`index_ne_zero` field**: each layer `[U:V]` is finite (nonzero), via the
index equality and `fm.index_ne_zero Ũ Ṽ`. -/
theorem formationModuleFixedIndexNeZero (K : Subgroup Γ) [K.Normal]
    {D : Rep k Γ} (fm : FormationModule D)
    (U V : OpenSubgroup (Γ ⧸ K)) (hVU : V ≤ U) :
    layerIndex U V ≠ 0 :=
  (fixedLayerIndex_eq K U V) ▸ fm.index_ne_zero (fixedPreimage K U) (fixedPreimage K V)
    (fixedPreimage_mono K hVU)

omit [IsTopologicalGroup Γ] in
/-- **`h1_trivial` field** (axiom (I)): `Ĥ¹(U/V, (D^K)^V) = 0`, transported from
`fm.h1_trivial Ũ Ṽ` across the H¹ deflation iso. -/
theorem formationModuleFixedH1Trivial (K : Subgroup Γ) [K.Normal]
    {D : Rep k Γ} (fm : FormationModule D)
    (U V : OpenSubgroup (Γ ⧸ K)) (hVU : V ≤ U)
    [((V : Subgroup (Γ ⧸ K)).subgroupOf (U : Subgroup (Γ ⧸ K))).Normal] :
    IsZero (layerCohH1 (Rep.quotientToInvariants D K) U V hVU) := by
  have hn : ((V : Subgroup (Γ ⧸ K)).comap (QuotientGroup.mk' K)).subgroupOf
      ((U : Subgroup (Γ ⧸ K)).comap (QuotientGroup.mk' K)) |>.Normal :=
    fixedPreimage_subgroupOf_normal K U V
  exact (fm.h1_trivial (fixedPreimage K U) (fixedPreimage K V) (fixedPreimage_mono K hVU)).of_iso
    (deflationLayerCohH1Iso K (U : Subgroup (Γ ⧸ K)) (V : Subgroup (Γ ⧸ K)) D)

/-- Cast lemma: applying an index-transported `AddEquiv` equals transporting the
applied value (local copy of `WholeGroupLayers.cyclicTarget_addEquiv_cast`). -/
private theorem cyclicTarget_addEquiv_cast_defl {D : Type*} [AddCommGroup D] {m₁ m₂ : ℕ}
    (hm : m₁ = m₂) (E : D ≃+ cyclicTarget m₁) (y : D) :
    (hm ▸ E) y = hm ▸ E y := by subst hm; rfl

/-- Cast lemma: transporting a cyclic-target element along an index equality does
not change its underlying `ℚ/ℤ`-value. -/
private theorem coe_cyclicTarget_cast_defl {m n : ℕ} (h : m = n) (z : cyclicTarget m) :
    ((h ▸ z : cyclicTarget n) : QModZ) = (z : QModZ) := by subst h; rfl

omit [IsTopologicalGroup Γ] in
/-- Elementwise form of `formationModuleFixedInv`: strip the `fixedLayerIndex_eq`
cast off, exposing `fm.inv Ũ Ṽ` post-composed with the H² deflation iso. -/
theorem formationModuleFixedInv_apply (K : Subgroup Γ) [K.Normal]
    {D : Rep k Γ} (fm : FormationModule D)
    (U V : OpenSubgroup (Γ ⧸ K)) (hVU : V ≤ U)
    [((V : Subgroup (Γ ⧸ K)).subgroupOf (U : Subgroup (Γ ⧸ K))).Normal]
    (x : layerCohH2 (Rep.quotientToInvariants D K) U V hVU) :
    formationModuleFixedInv K fm U V hVU x
      = fixedLayerIndex_eq K U V ▸
          fm.inv (fixedPreimage K U) (fixedPreimage K V) (fixedPreimage_mono K hVU)
            ((deflationLayerCohH2Iso K (U : Subgroup (Γ ⧸ K)) (V : Subgroup (Γ ⧸ K))
              D).toLinearEquiv.toAddEquiv x) := by
  rw [formationModuleFixedInv, cyclicTarget_addEquiv_cast_defl]
  rfl

omit [IsTopologicalGroup Γ] in
/-- **`inf_square` field** (axiom (II), inflation square) of the quotient
formation module.  Diagram-chase transport of `fm.inf_square Ũ Ṽ W̃` across the
deflation H² iso, using its inflation naturality
(`deflationLayerCohH2Iso_naturality_inf`) and the index-equality matching of the
cyclic-inclusion maps. -/
-- blueprint.tex cf:axioms (deflated axiom (II) inflation square)
theorem formationModuleFixedInfSquare (K : Subgroup Γ) [K.Normal]
    {D : Rep k Γ} (fm : FormationModule D)
    (U V W : OpenSubgroup (Γ ⧸ K)) (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup (Γ ⧸ K)).subgroupOf (U : Subgroup (Γ ⧸ K))).Normal]
    [((W : Subgroup (Γ ⧸ K)).subgroupOf (U : Subgroup (Γ ⧸ K))).Normal]
    (x : layerCohH2 (Rep.quotientToInvariants D K) U V hVU) :
    formationModuleFixedInv K fm U W (hWV.trans hVU)
        ((layerInf (Rep.quotientToInvariants D K) U V W hWV hVU).hom x)
      = cyclicIncl (layerIndex_dvd_inf hWV hVU)
          (formationModuleFixedIndexNeZero K fm U W (hWV.trans hVU))
          (formationModuleFixedInv K fm U V hVU x) := by
  have hn : ((V : Subgroup (Γ ⧸ K)).comap (QuotientGroup.mk' K)).subgroupOf
      ((U : Subgroup (Γ ⧸ K)).comap (QuotientGroup.mk' K)) |>.Normal :=
    fixedPreimage_subgroupOf_normal K U V
  have hnW : ((W : Subgroup (Γ ⧸ K)).comap (QuotientGroup.mk' K)).subgroupOf
      ((U : Subgroup (Γ ⧸ K)).comap (QuotientGroup.mk' K)) |>.Normal :=
    fixedPreimage_subgroupOf_normal K U W
  -- Element form of the deflation-inflation naturality square
  -- (`deflationLayerCohH2Iso_naturality_inf`): the H² deflation iso intertwines
  -- `layerInf` downstairs on `Γ/K` with `layerInf` upstairs on `Γ`.
  have nat := deflationLayerCohH2Iso_naturality_inf K (U : Subgroup (Γ ⧸ K))
    (V : Subgroup (Γ ⧸ K)) (W : Subgroup (Γ ⧸ K)) hWV D
  have natx := congrArg (fun m => m x) nat
  simp only [ModuleCat.comp_apply] at natx
  -- `natx` bridges `iso_W ∘ inf_{DK}` and `inf_D ∘ iso_V` at the element `x`.
  have hbridge :
      (deflationLayerCohH2Iso K (U : Subgroup (Γ ⧸ K)) (W : Subgroup (Γ ⧸ K)) D).hom
          ((layerInf (Rep.quotientToInvariants D K) U V W hWV hVU).hom x)
        = (layerInf D (fixedPreimage K U) (fixedPreimage K V) (fixedPreimage K W)
            (fixedPreimage_mono K hWV) (fixedPreimage_mono K hVU)).hom
            ((deflationLayerCohH2Iso K (U : Subgroup (Γ ⧸ K)) (V : Subgroup (Γ ⧸ K)) D).hom x) :=
    natx
  -- The axiom-(II) inflation square upstairs on `Γ` (`fm.inf_square Ũ Ṽ W̃`),
  -- evaluated at `iso_V x`.
  have infsq := fm.inf_square (fixedPreimage K U) (fixedPreimage K V) (fixedPreimage K W)
      (fixedPreimage_mono K hWV) (fixedPreimage_mono K hVU)
      ((deflationLayerCohH2Iso K (U : Subgroup (Γ ⧸ K)) (V : Subgroup (Γ ⧸ K)) D).hom x)
  -- Strip the index casts (`formationModuleFixedInv_apply`) and compare underlying
  -- `ℚ/ℤ`-values (`cyclicIncl` and the casts preserve them).
  simp only [formationModuleFixedInv_apply]
  apply Subtype.ext
  simp only [coe_cyclicTarget_cast_defl, cyclicIncl, AddSubgroup.coe_inclusion,
    LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply, Iso.toLinearEquiv_apply]
  rw [hbridge, infsq]
  simp only [cyclicIncl, AddSubgroup.coe_inclusion]

omit [IsTopologicalGroup Γ] in
/-- **`res_square` field** (axiom (II), restriction square) of the quotient
formation module.  Diagram-chase transport of `fm.res_square Ũ Ṽ W̃` across the
deflation H² iso, using its restriction naturality
(`deflationLayerCohH2Iso_naturality_res`) and the index-equality matching of the
cyclic-multiplication maps. -/
-- blueprint.tex cf:axioms (deflated axiom (II) restriction square)
theorem formationModuleFixedResSquare (K : Subgroup Γ) [K.Normal]
    {D : Rep k Γ} (fm : FormationModule D)
    (U V W : OpenSubgroup (Γ ⧸ K)) (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup (Γ ⧸ K)).subgroupOf (U : Subgroup (Γ ⧸ K))).Normal]
    [((W : Subgroup (Γ ⧸ K)).subgroupOf (U : Subgroup (Γ ⧸ K))).Normal]
    [((W : Subgroup (Γ ⧸ K)).subgroupOf (V : Subgroup (Γ ⧸ K))).Normal]
    (x : layerCohH2 (Rep.quotientToInvariants D K) U W (hWV.trans hVU)) :
    formationModuleFixedInv K fm V W hWV
        ((layerRes (Rep.quotientToInvariants D K) U V W hWV hVU).hom x)
      = cyclicMul (layerIndex U V) (layerIndex V W)
          (formationModuleFixedIndexNeZero K fm U V hVU)
          (formationModuleFixedIndexNeZero K fm V W hWV)
          (layerIndex_mul hWV hVU ▸ formationModuleFixedInv K fm U W (hWV.trans hVU) x) := by
  -- naturality of the H² deflation iso along restriction, evaluated at `x`
  have key : (deflationLayerCohH2Iso K (V : Subgroup (Γ ⧸ K)) (W : Subgroup (Γ ⧸ K))
          D).toLinearEquiv.toAddEquiv
        ((layerRes (Rep.quotientToInvariants D K) U V W hWV hVU).hom x)
      = (layerRes D (fixedPreimage K U) (fixedPreimage K V) (fixedPreimage K W)
            (fixedPreimage_mono K hWV) (fixedPreimage_mono K hVU)).hom
          ((deflationLayerCohH2Iso K (U : Subgroup (Γ ⧸ K)) (W : Subgroup (Γ ⧸ K))
            D).toLinearEquiv.toAddEquiv x) := by
    have hnat := deflationLayerCohH2Iso_naturality_res K (U : Subgroup (Γ ⧸ K))
      (V : Subgroup (Γ ⧸ K)) (W : Subgroup (Γ ⧸ K)) hVU D
    have happ := congrArg (fun f => f x) hnat
    simp only [ModuleCat.comp_apply] at happ
    exact happ
  simp only [formationModuleFixedInv_apply]
  rw [key, fm.res_square (fixedPreimage K U) (fixedPreimage K V) (fixedPreimage K W)
    (fixedPreimage_mono K hWV) (fixedPreimage_mono K hVU)]
  apply Subtype.ext
  simp only [coe_cyclicTarget_cast_defl, coe_cyclicMul]
  rw [fixedLayerIndex_eq K U V]

/-- **The deflated formation module** `FormationModule (D^K)` over `Γ ⧸ K`
(parent deliverable (A)): assemble the five `cf:axioms` fields from the
transports above. -/
-- blueprint.tex cf:axioms — deflation of a formation module to the quotient `Γ/K`
noncomputable def formationModule_fixed (K : Subgroup Γ) [K.Normal]
    {D : Rep k Γ} (fm : FormationModule D) :
    FormationModule (Rep.quotientToInvariants D K) where
  inv := formationModuleFixedInv K fm
  index_ne_zero := formationModuleFixedIndexNeZero K fm
  h1_trivial := formationModuleFixedH1Trivial K fm
  inf_square := formationModuleFixedInfSquare K fm
  res_square := formationModuleFixedResSquare K fm

end FormationModuleFixed

end ClassFieldTheory
