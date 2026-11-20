/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResExact

public import CFT.RepresentationTheory.Homological.ContCohomology.ClosedSubgroupTransport

public import CFT.RepresentationTheory.Homological.ContCohomology.ClosedSubgroupCofinal

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResShiftLayerLeftComponent


/-!
# Part 7: continuous inflation–restriction descent to a finite-layer subgroup

This module packages the continuous form of the inflation–restriction descent
needed by the triviality reduction `cohomologicallyTrivial_fixedRep_of`
(`triviality-2-3-1`, `CFT/Triviality/Sylow.lean`), clause (2) forward direction.

## Main statement

* `ContinuousCohomology.isZero_continuousCohomology_fixedRep_of` — for a
  profinite group `G`, a discrete `G`-module `A`, an open normal subgroup
  `U ⊴ G` (finite quotient `G ⧸ U`), a subgroup `K ⊆ G ⧸ U`, and `n ≥ 1`, if

  - the continuous cohomology of the (closed) preimage `H := K.comap (mk' U)`
    vanishes in degree `n`, `Hⁿ_cont(↥H, res A) = 0` (`htarget`), and
  - the intermediate continuous cohomology of `↥U` vanishes,
    `Hⁱ_cont(↥U, res A) = 0` for `1 ≤ i < n` (`hvanish`),

  then the continuous cohomology of the finite-layer module `A^U = Rep.quotientToInvariants A U`
  restricted to `K` vanishes,
  `Hⁿ_cont(↥K, res_K (A^U)) = 0`.

This is the classical inflation–restriction descent `0 → Hⁿ(H/U, A^U) → Hⁿ(H, A)`
(`foundations:inf-res`), in its *continuous* form, instantiated with the
profinite base group taken to be the open (hence closed) subgroup `H ⊆ G`
preimage of `K`, so that `H ⧸ U ≅ K` and `(res_H A)^U ≅ res_K (A^U)`.  Since
`Hⁿ_cont(H, A) = 0` and continuous inflation is a monomorphism
(`mono_continuousInf`), exactness forces `Hⁿ_cont(H/U, A^U) = 0`, which
transports along `H ⧸ U ≅ K` to the stated conclusion.

## Route for the deferred proof (`triviality-2-3-1-2`)

1. Set `H := K.comap (QuotientGroup.mk' U)`, an open (finite-index) hence closed
   subgroup of `G` with `U ≤ H`, `U ⊴ H`, and `↥H ⧸ (U.subgroupOf H) ≅ ↥K`.
2. Apply `mono_continuousInf` with the profinite base group `↥H`, coefficient
   `Rep.res H.subtype A`, and open normal subgroup `U.subgroupOf H`.  The
   intermediate vanishing `Hⁱ_cont(↥(U.subgroupOf H), res A) = 0` is `hvanish`
   transported across `isZero_continuousCohomology_res_subgroupOf_iff`
   (`(U.subgroupOf H).map H.subtype = U`).  This yields
   `Mono (continuousInf (discreteModel (res H.subtype A)) n (U.subgroupOf H))`.
3. The codomain `Hⁿ_cont(↥H, res A)` is zero by `htarget`; a monomorphism into a
   zero object has a zero domain, so
   `Hⁿ_cont(↥H ⧸ (U.subgroupOf H), (res_H A)^U) = 0`.
4. Transport along the group iso `↥H ⧸ (U.subgroupOf H) ≅ ↥K` and the
   coefficient iso `(res_H A)^U ≅ res_K (A^U)`
   (`continuousCohomologyTransport`), together with the
   identification of the finite layer `(relInvariantsFunctor k Ũ).obj (discreteModel ·)` with
   `discreteModel (Rep.quotientToInvariants · Ũ)` (`ColimitBridge.relInvariantsDiscreteModelIso`),
   to reach the stated conclusion.

-- blueprint.tex foundations:inf-res (inflation injective in degree n, continuous
-- form); triviality:sylow (2) forward direction (finite-layer descent)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TopRep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

open Representation in
/-- **The descent layer group iso** `↥H ⧸ Ũ ≃* ↥K` (`triviality-2-3-1-2-1`).

For `H = K.comap (mk' U)` and `Ũ` with `(Ũ : Subgroup ↥H) = U.subgroupOf H`, the
third isomorphism theorem `layerResMapEquiv` gives
`↥H ⧸ (U.subgroupOf H) ≃* ↥(H.map (mk' U))`, and `H.map (mk' U) = K`
(`Subgroup.map_comap_eq_self_of_surjective` for the surjection `mk' U`, using
`H = K.comap (mk' U)`), so composing with the reindex `Ũ ↝ U.subgroupOf H` and the
subgroup congruence yields `↥H ⧸ (Ũ : Subgroup ↥H) ≃* ↥K`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — third iso `↥H/(U∩H) ≅ K`
noncomputable def descentLayerMulEquiv (U : Subgroup G) [U.Normal] (K : Subgroup (G ⧸ U))
    (H : Subgroup G) (hHeq : H = K.comap (QuotientGroup.mk' U))
    (Ũ : OpenNormalSubgroup ↥H) (hŨ : (Ũ : Subgroup ↥H) = U.subgroupOf H) :
    (↥H ⧸ (Ũ : Subgroup ↥H)) ≃* ↥K :=
  (QuotientGroup.quotientMulEquivOfEq hŨ).trans <|
    (layerResMapEquiv (V := U) (U := H)).trans <|
      MulEquiv.subgroupCongr (by
        rw [hHeq]
        exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective U) K)

/-- **The descent layer group iso as a `ContinuousMulEquiv`.** Both `↥H ⧸ Ũ`
(quotient of `↥H` by the open subgroup `Ũ`) and `↥K` (subgroup of the discrete
group `G ⧸ U`) are discrete, so `descentLayerMulEquiv` is a homeomorphism in both
directions. -/
-- blueprint.tex foundations:inf-res — the group iso is a homeomorphism (both discrete)
noncomputable def descentLayerContinuousMulEquiv (U : Subgroup G) [U.Normal]
    [DiscreteTopology (G ⧸ U)] (K : Subgroup (G ⧸ U)) (H : Subgroup G)
    (hHeq : H = K.comap (QuotientGroup.mk' U)) (Ũ : OpenNormalSubgroup ↥H)
    (hŨ : (Ũ : Subgroup ↥H) = U.subgroupOf H) :
    (↥H ⧸ (Ũ : Subgroup ↥H)) ≃ₜ* ↥K :=
  haveI : DiscreteTopology (↥H ⧸ (Ũ : Subgroup ↥H)) :=
    QuotientGroup.discreteTopology Ũ.isOpen'
  { descentLayerMulEquiv U K H hHeq Ũ hŨ with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

open Representation in
/-- **Underlying linear identification of the descent layer coefficient iso.** The
`(Ũ : Subgroup ↥H)`-invariants of `res_H A` and the `U`-invariants of `A` are the
same submodule of `A`-vectors (using `U ≤ H` and `(Ũ : Subgroup ↥H) = U.subgroupOf
H`); this is the identity on `A`-vectors. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — `(res_H A)^{U∩H} = A^U`
noncomputable def descentFixedLinearEquiv (A : Rep.{u, u, u} k G) (U : Subgroup G) [U.Normal]
    (H : Subgroup G) (hUH : U ≤ H) (Ũ : OpenNormalSubgroup ↥H)
    (hŨ : (Ũ : Subgroup ↥H) = U.subgroupOf H) :
    invariants ((Rep.res H.subtype A).ρ.comp (Ũ : Subgroup ↥H).subtype) ≃ₗ[k]
      invariants (A.ρ.comp U.subtype) where
  toFun x := ⟨x.val, by
    intro u
    have hmem : (⟨(u : G), hUH u.property⟩ : ↥H) ∈ (Ũ : Subgroup ↥H) := by
      rw [hŨ]; exact Subgroup.mem_subgroupOf.mpr u.property
    exact x.property ⟨⟨(u : G), hUH u.property⟩, hmem⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.val, by
    intro s
    have hmemU : (s : ↥H) ∈ U.subgroupOf H := by rw [← hŨ]; exact s.property
    have hmem : ((s : ↥H) : G) ∈ U := Subgroup.mem_subgroupOf.mp hmemU
    exact y.property ⟨((s : ↥H) : G), hmem⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Representation in
/-- **The descent layer coefficient iso, at the `Rep` level.** Along the group iso
`descentLayerContinuousMulEquiv`, the `Ũ`-fixed layer of `res_H A` over `↥H ⧸ Ũ`
is identified with the restriction to `↥K` of the `U`-fixed layer `A^U` of `A`.
The identifying map is `descentFixedLinearEquiv` (identity on `A`-vectors); the
equivariance follows by choosing a representative `s : ↥H` of a coset and tracking
its image `mk' U s : K` through the group iso (third isomorphism theorem). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — `(res_H A)^U ≅ res_K (A^U)` along ↥H⧸Ũ ≅ K
noncomputable def descentLayerRepIso (A : Rep.{u, u, u} k G) (U : Subgroup G) [U.Normal]
    [DiscreteTopology (G ⧸ U)] (K : Subgroup (G ⧸ U)) (H : Subgroup G)
    (hHeq : H = K.comap (QuotientGroup.mk' U)) (Ũ : OpenNormalSubgroup ↥H)
    (hŨ : (Ũ : Subgroup ↥H) = U.subgroupOf H) :
    Rep.quotientToInvariants (Rep.res H.subtype A) (Ũ : Subgroup ↥H) ≅
      Rep.res (descentLayerContinuousMulEquiv U K H hHeq Ũ hŨ).toMulEquiv.toMonoidHom
        (Rep.res K.subtype (Rep.quotientToInvariants A U)) := by
  have hUH : U ≤ H :=
    hHeq ▸ (QuotientGroup.ker_mk' U).symm.trans_le (MonoidHom.ker_le_comap _ K)
  refine Rep.mkIso <| Representation.Equiv.mk (descentFixedLinearEquiv A U H hUH Ũ hŨ) ?_
  intro g
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective g
  -- The equivariance holds on the nose: choosing a representative `s : ↥H` of the coset, the
  -- image `mk' U s` of `s` through the group iso is exactly the coset `mk s` in `G ⧸ U`, so both
  -- actions are `A.ρ s` on the (identity-identified) `U`-invariant vectors.
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.comp_apply, descentFixedLinearEquiv,
    Representation.quotientToInvariants, Rep.res_obj_ρ, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, Representation.ofQuotient_coe_apply,
    Representation.subrepresentation_apply]
  rfl

/-- **The descent layer coefficient iso.** The `U`-fixed vectors of `A` seen as a
module over `↥H ⧸ Ũ` (via `(relInvariantsFunctor k Ũ).obj (discreteModel (res_H A))`) agree,
along the group iso `descentLayerContinuousMulEquiv`, with the `U`-fixed vectors of `A` seen over
`↥K` (via `discreteModel (res_K (Rep.quotientToInvariants A U))`).  This is
`relInvariantsDiscreteModelIso` followed by the `discreteModel` (continuous) image of the
`Rep`-level `descentLayerRepIso`, using the definitional identity
`discreteModel (Rep.res f B) = TopRep.res f (discreteModel B)`.  (Reshaped,
`tasks/sources/CONTCOHOM_TOPREP.md` §2: `port-source` stated the source as
`fixedRepTop (res_H A) Ũ` and the target as `(Action.res (TopModuleCat k) φ).obj …`.) -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — `(res_H A)^U ≅ res_K (A^U)` along ↥H⧸Ũ ≅ K
noncomputable def descentLayerCoeffIso (A : Rep.{u, u, u} k G) (U : Subgroup G) [U.Normal]
    [DiscreteTopology (G ⧸ U)] (K : Subgroup (G ⧸ U)) (H : Subgroup G)
    (hHeq : H = K.comap (QuotientGroup.mk' U)) (Ũ : OpenNormalSubgroup ↥H)
    (hŨ : (Ũ : Subgroup ↥H) = U.subgroupOf H) :
    (relInvariantsFunctor k (Ũ : Subgroup ↥H)).obj (discreteModel (Rep.res H.subtype A)) ≅
      TopRep.res ((contHom (descentLayerContinuousMulEquiv U K H hHeq Ũ hŨ) :
          (↥H ⧸ (Ũ : Subgroup ↥H)) →ₜ* ↥K) : (↥H ⧸ (Ũ : Subgroup ↥H)) →* ↥K)
        (discreteModel (Rep.res K.subtype (Rep.quotientToInvariants A U))) :=
  relInvariantsDiscreteModelIso (Rep.res H.subtype A) (Ũ : Subgroup ↥H) ≪≫
    discreteModelFunctor.mapIso (descentLayerRepIso A U K H hHeq Ũ hŨ)

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Change-of-group + coefficient transport of the descent** (`triviality-2-3-1-2-1`).

Given the profinite base group `↥H` for a subgroup `H = K.comap (mk' U) ⊆ G`
(closed, hence `CompactSpace ↥H`) with its open normal subgroup
`Ũ = U.subgroupOf H`, the vanishing of the quotient-side continuous cohomology
`Hⁿ_cont(↥H ⧸ Ũ, (res_H A)^U)` transports to `Hⁿ_cont(↥K, res_K (A^U)) = 0`
across the group iso `↥H ⧸ Ũ ≅ ↥K` (third isomorphism theorem: `H.map (mk' U) = K`,
kernel `Ũ`) and the coefficient iso `(res_H A)^U ≅ res_K (A^U)`
(both are the `U`-fixed vectors of `A`, since `U ≤ H`), via
`continuousCohomologyTransport` together with the identification
`relInvariantsDiscreteModelIso` of the finite layer with a discrete model.

This is the isolated transport step (4) of the descent, deferred to its own
proof task; its statement is faithful (no added hypotheses beyond the closedness
of `H` recorded as `CompactSpace ↥H` and the definitional bindings `hHeq`, `hŨ`). -/
-- blueprint.tex foundations:inf-res (transport of Hⁿ along ↥H⧸Ũ ≅ ↥K); triviality:sylow (2)
theorem isZero_continuousCohomology_res_fixedRep_of_isZero_quotient
    (A : Rep.{u, u, u} k G) (U : Subgroup G) [U.Normal] [DiscreteTopology (G ⧸ U)]
    (K : Subgroup (G ⧸ U)) (n : ℕ)
    (H : Subgroup G) (hHeq : H = K.comap (QuotientGroup.mk' U)) [CompactSpace ↥H]
    (Ũ : OpenNormalSubgroup ↥H) (hŨ : (Ũ : Subgroup ↥H) = U.subgroupOf H)
    (hdom : IsZero (continuousCohomology n
      ((relInvariantsFunctor k (Ũ : Subgroup ↥H)).obj (discreteModel (Rep.res H.subtype A))))) :
    IsZero (continuousCohomology n
      (discreteModel (Rep.res K.subtype (Rep.quotientToInvariants A U)))) :=
  ((continuousCohomologyTransport (descentLayerContinuousMulEquiv U K H hHeq Ũ hŨ) n
    (descentLayerCoeffIso A U K H hHeq Ũ hŨ)).isZero_iff).mp hdom

omit [T2Space G] in
/-- **Continuous inflation–restriction descent to a finite-layer subgroup**
(`triviality-2-3-1-2`).

For a profinite group `G`, a discrete `G`-module `A`, an open normal subgroup
`U ⊴ G`, a subgroup `K ⊆ G ⧸ U`, and `n ≥ 1`: continuous vanishing of `Hⁿ` of
the (closed) preimage `H := K.comap (mk' U)` together with intermediate
vanishing of `Hⁱ_cont(↥U, res A)` forces `Hⁿ_cont(↥K, res_K (A^U)) = 0`.

See the module docstring for the deferred proof route (`mono_continuousInf`
instantiated with base group `↥H`, transported along `↥H ⧸ U ≅ ↥K`). -/
-- blueprint.tex foundations:inf-res (continuous inflation injective, degree n);
-- triviality:sylow (2) forward direction
theorem isZero_continuousCohomology_fixedRep_of (A : Rep.{u, u, u} k G) (U : Subgroup G)
    [U.Normal] (hU : IsOpen (U : Set G)) (hA : IsDiscrete A) (K : Subgroup (G ⧸ U))
    (n : ℕ) (hn : 0 < n)
    (hvanish : ∀ i : ℕ, 1 ≤ i → i < n →
      IsZero (continuousCohomology i
        (discreteModel (Rep.res U.subtype A))))
    (htarget : IsZero (continuousCohomology n
      (discreteModel (Rep.res (K.comap (QuotientGroup.mk' U)).subtype A)))) :
    IsZero (continuousCohomology n
      (discreteModel (Rep.res K.subtype (Rep.quotientToInvariants A U)))) := by
  -- Step 1.  `H := mk'⁻¹(K)`, the open (hence closed) preimage of `K` in `G`,
  -- packaged so that `↥H` is again a profinite group and `U ≤ H`.
  set H : Subgroup G := K.comap (QuotientGroup.mk' U) with hHdef
  have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology_iff.mpr hU
  have hHclosed : IsClosed (H : Set G) := by
    rw [hHdef, Subgroup.coe_comap, QuotientGroup.coe_mk']
    exact (isClosed_discrete _).preimage QuotientGroup.continuous_mk
  have : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHclosed.isCompact
  have hUH : U ≤ H := (QuotientGroup.ker_mk' U).symm.trans_le (MonoidHom.ker_le_comap _ K)
  -- The open normal subgroup `U` of `G`, and its reindexing `Ũ = U ∩ H = U.subgroupOf H`
  -- as an open normal subgroup of `↥H`.
  set UON : OpenNormalSubgroup G := ⟨⟨U, hU⟩, ‹U.Normal›⟩ with hUON
  set Ũ : OpenNormalSubgroup ↥H := closedSubgroupReindexObj H UON with hŨdef
  have hŨsub : (Ũ : Subgroup ↥H) = U.subgroupOf H := by
    ext x
    rw [Subgroup.mem_subgroupOf]
    exact mem_closedSubgroupReindexObj H x
  -- Step 2.  Continuous inflation over `↥H` is a monomorphism.
  have hmono :
      Mono (continuousInf (discreteModel (Rep.res H.subtype A)) n (Ũ : Subgroup ↥H)) := by
    apply mono_continuousInf (Rep.res H.subtype A) n Ũ hn (isDiscrete_res A H hA)
    intro i hi1 hilt
    -- The intermediate vanishing over `↥Ũ` is `hvanish` transported across
    -- `isZero_continuousCohomology_res_subgroupOf_iff`, using `Ũ.map H.subtype = U`.
    have hmapEq : (U.subgroupOf H).map H.subtype = U := Subgroup.map_subgroupOf_eq_of_le hUH
    rw [hŨsub]
    refine (isZero_continuousCohomology_res_subgroupOf_iff A H (U.subgroupOf H) i).mpr ?_
    rw [hmapEq]
    exact hvanish i hi1 hilt
  -- Step 3.  The codomain `Hⁿ_cont(↥H, res A)` is zero (`htarget`); a monomorphism
  -- into a zero object has a zero domain.
  have hdom : IsZero (continuousCohomology n
      ((relInvariantsFunctor k (Ũ : Subgroup ↥H)).obj (discreteModel (Rep.res H.subtype A)))) :=
    IsZero.of_mono (continuousInf (discreteModel (Rep.res H.subtype A)) n (Ũ : Subgroup ↥H))
      htarget
  -- Step 4.  Transport the quotient-side vanishing along `↥H ⧸ Ũ ≅ ↥K` and the
  -- coefficient iso `(res_H A)^U ≅ res_K (A^U)` to the stated conclusion.
  exact isZero_continuousCohomology_res_fixedRep_of_isZero_quotient A U K n H hHdef Ũ hŨsub hdom

end ContinuousCohomology
