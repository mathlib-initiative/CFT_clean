/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Basic

public import CFT.RepresentationTheory.Homological.TateCohomology.Sylow

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.ContCohomology.ClosedSubgroupColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.DiscreteContinuousComparison

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyTransport

public import CFT.RepresentationTheory.Homological.ContCohomology.ClosedSubgroupTransport

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResFixedRep

public import CFT.RepresentationTheory.Homological.ContCohomology.SylowVanish


/-!
# Triviality: reduction to Sylow subgroups and to finite layers

This module states blueprint `\label{triviality:sylow}` (Prop. 4.x, skeleton
"Part 4"): the two reductions of cohomological triviality of a discrete module
`A` over a profinite group `G`.

* `groupCohomology.cohomologicallyTrivial_iff_sylow` — **clause (1)**: `A` is
  cohomologically trivial over `G` iff, for every prime `p` and every `p`-Sylow
  subgroup `Gₚ` of `G`, the restriction of `A` to `Gₚ` is cohomologically
  trivial.  The `p`-Sylow predicate is reused from
  `TateCohomology.IsProSylow` (`foundations:profinite-sylow`, `CFT/Foundations/Sylow.lean`);
  no local Sylow notion is introduced.

* `groupCohomology.cohomologicallyTrivial_iff_fixedRep` — **clause (2)**: `A` is
  cohomologically trivial over `G` iff, for every open normal subgroup
  `U ⊴ G`, the `G/U`-module `A^U` is cohomologically trivial.  Here `A^U` is
  `Rep.quotientToInvariants A U : Rep k (G ⧸ U)`
  (`profinite-cohom:colim`, `CFT/ProfiniteCohomology/FiniteLayers.lean`); the
  cross-part import of `ProfiniteCohomology` is what the blueprint proof of
  clause (2) needs (it goes through `prop:colim-finite`), and it keeps the module
  import graph acyclic (`ProfiniteCohomology` does not depend on `Triviality`).

Both proofs are deferred: clause (1) to `triviality-2-2`, clause (2) to
`triviality-2-3`.

## Reuse

* `groupCohomology.CohomologicallyTrivial` — the triviality predicate (`triviality:def`,
  `CFT/Triviality/Basic.lean`, `triviality-1`).
* `TateCohomology.IsProSylow` — the profinite `p`-Sylow predicate
  (`foundations:profinite-sylow`, `foundations-13-1`).
* `Rep.quotientToInvariants` — the fixed module `A^U` as a `G/U`-rep
  (`profinite-cohom:colim`, `profinite-cohom-1-1`).
-/

@[expose] public section

open CategoryTheory TateCohomology

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/- **Reduction to Sylow subgroups** (`triviality:sylow`(1)).

For a profinite group `G` and a discrete `G`-module `A`, cohomological
triviality over `G` is equivalent to cohomological triviality over each
`p`-Sylow subgroup `Gₚ`, for every prime `p`.  "`Gₚ` is a `p`-Sylow of `G`" is
`TateCohomology.IsProSylow p Gₚ`; the `Gₚ`-module is the restriction `Rep.res
Gₚ.toSubgroup.subtype A` along the inclusion `Gₚ ↪ G`.  The `iff` is assembled
from the two directions `cohomologicallyTrivial_res` (⇒) and
`cohomologicallyTrivial_of_sylow` (⇐) below.
blueprint.tex triviality:sylow (Prop) (1). -/

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Clause (1), forward/restriction direction** (`triviality:sylow`(1), `⇒`).

If `A` is cohomologically trivial over the profinite group `G`, then for every
closed subgroup `H ⊆ G` the restriction `Rep.res H.subtype A` is cohomologically
trivial over `H`.  The blueprint proof is immediate: a closed subgroup `L ⊆ H`
is closed in `G`, so `Hⁿ(L, A) = 0` for all `n > 0` by hypothesis, and the
continuous cohomology of `L` computed through the composite inclusion
`L ↪ H ↪ G` agrees with the one computed through `L ↪ H`.  Specialised to a
`p`-Sylow `Gₚ` (which is closed) this gives the forward direction of clause (1). -/
-- blueprint.tex triviality:sylow (Prop) (1), forward direction
theorem cohomologicallyTrivial_res (A : Rep.{u, u, u} k G) (h : CohomologicallyTrivial A)
    (H : ClosedSubgroup G) :
    CohomologicallyTrivial (Rep.res H.toSubgroup.subtype A) := by
  rw [cohomologicallyTrivial_iff] at h ⊢
  obtain ⟨hdisc, hzero⟩ := h
  refine ⟨?_, ?_⟩
  · -- Discreteness: the stabiliser in `↥H` is the preimage of the stabiliser in
    -- `G` under the continuous inclusion `↥H ↪ G`, hence open.
    intro a
    exact (hdisc a).preimage continuous_subtype_val
  · -- Vanishing: a closed `L ⊆ ↥H` maps to a closed `L.map H.subtype ⊆ G` (closed embedding
    -- `↥H ↪ G`), and the continuous cohomology of the two copies of `L` agree
    -- (`isZero_continuousCohomology_res_subgroupOf_iff`, transport along `L ≃ₜ* L.map H.subtype`).
    intro L hL n hn
    have hL'closed : IsClosed ((L.map H.toSubgroup.subtype : Subgroup G) : Set G) := by
      rw [Subgroup.coe_map]
      exact H.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _ hL
    exact (ContinuousCohomology.isZero_continuousCohomology_res_subgroupOf_iff A H.toSubgroup L
      n).mpr (hzero _ hL'closed n hn)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Pro-`q` is preserved by the image `↥H → G`.** If `S : Subgroup ↥H` is
pro-`q` (as a subgroup of the topological group `↥H`), then its image
`S.map H.subtype : Subgroup G` is pro-`q` in `G`.

Proof: fix an open normal `U ⊴ G`.  Its preimage `W := U.comap H.subtype` is an
open normal subgroup of `↥H`, and the composite `↥H → G → G/U` factors as
`ι ∘ (mk' W)` where `ι := QuotientGroup.map W U H.subtype`.  Hence the layer
image of `S.map H.subtype` in `G/U` is the `ι`-image of the layer image of `S`
in `↥H/W`, which is a `q`-group by pro-`q`-ness of `S`; `IsPGroup.map` transports
it. -/
-- blueprint.tex foundations:profinite-sylow (a pro-`p` subgroup of `↥H` maps to a pro-`p`
-- subgroup of `G`); used in triviality:sylow (1), backward direction
private theorem isProP_map_subtype {q : ℕ} (H : Subgroup G) (S : Subgroup H)
    (hS : IsProP q S) : IsProP q (S.map H.subtype) := by
  rw [isProP_iff] at hS ⊢
  intro U
  -- The open normal subgroup `W = U ∩ H` of `↥H` (preimage of `U`).
  let W : OpenNormalSubgroup H :=
    { toOpenSubgroup := U.toOpenSubgroup.comap H.subtype continuous_subtype_val
      isNormal' := ((inferInstance : (U : Subgroup G).Normal)).comap H.subtype }
  have hWn : (W : Subgroup H).Normal := W.isNormal'
  have hle : (W : Subgroup H) ≤ (U : Subgroup G).comap H.subtype := le_refl _
  -- The induced map `↥H/W → G/U`.
  let ι : H ⧸ (W : Subgroup H) →* G ⧸ (U : Subgroup G) :=
    QuotientGroup.map (W : Subgroup H) (U : Subgroup G) H.subtype hle
  -- `↥H → G → G/U` factors as `ι ∘ (mk' W)`.
  have hcomp : (QuotientGroup.mk' (U : Subgroup G)).comp H.subtype
      = ι.comp (QuotientGroup.mk' (W : Subgroup H)) := by
    ext x; rfl
  rw [layerImage, Subgroup.map_map, hcomp, ← Subgroup.map_map]
  exact (hS W).map ι

omit [T2Space G] in
/-- **Clause (1), backward/Sylow-reduction direction** (`triviality:sylow`(1),
`⇐`).

If, for every prime `p` and every `p`-Sylow subgroup `Gₚ ⊆ G`, the restriction
`Rep.res Gₚ.subtype A` is cohomologically trivial, then `A` is cohomologically
trivial over `G`.  The blueprint proof: fix a closed `H ⊆ G` and `n > 0`.  For
each prime `p` choose a pro-`p`-Sylow `Hₚ` of `H` (`TateCohomology.exists_isProSylow`);
as `Hₚ` is a pro-`p` closed subgroup of `G` (`TateCohomology.exists_isProSylow_ge`) it sits
inside a genuine `p`-Sylow `K` of `G`, over which triviality holds by hypothesis,
so `Hⁿ(Hₚ, A) = 0`.  The profinite Sylow-vanishing criterion
`ContinuousCohomology.isZero_continuousCohomology_of_sylow_vanish` applied to
the profinite group `H` then gives `Hⁿ(H, A) = 0`. -/
-- blueprint.tex triviality:sylow (Prop) (1), backward direction; foundations:sylow-vanish
-- The standing hypothesis `hA : IsDiscrete A` is Part 4's discrete-module
-- convention (blueprint.tex line 385: "for a profinite group `G` all modules are
-- discrete `G`-modules"), and is *required*, not cosmetic: the per-Sylow
-- hypothesis `h` only supplies `IsDiscrete (Rep.res Gp.subtype A)` for each
-- Sylow, which does **not** reflect to `IsDiscrete A` (counterexample: `G = Ẑ`,
-- an element `a` with `Stab_G(a) = ∏_p p·ℤ_p`, not open in `Ẑ`, yet meeting each
-- `p`-Sylow `ℤ_p` in the open subgroup `p·ℤ_p`). Since `CohomologicallyTrivial A`
-- carries `IsDiscrete A` as a conjunct, discreteness must be supplied. This
-- mirrors the sibling clause-(2) backward direction
-- `cohomologicallyTrivial_of_forall_fixedRep`, which likewise carries `hA`.
-- blueprint.tex triviality:sylow (Prop) (1), backward direction; foundations:sylow-vanish
theorem cohomologicallyTrivial_of_sylow (A : Rep.{u, u, u} k G)
    (hA : ContinuousCohomology.IsDiscrete A)
    (h : ∀ (p : ℕ), p.Prime → ∀ (Gp : ClosedSubgroup G), IsProSylow p Gp →
        CohomologicallyTrivial (Rep.res Gp.toSubgroup.subtype A)) :
    CohomologicallyTrivial A := by
  rw [cohomologicallyTrivial_iff]
  refine ⟨hA, fun H hHc n hn => ?_⟩
  -- `↥H` is profinite: closed in the compact group `G`.
  have : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  -- Apply the profinite Sylow-vanishing criterion to `↥H` and `B := res H.subtype A`.
  refine ContinuousCohomology.isZero_continuousCohomology_of_sylow_vanish
    (Rep.res H.subtype A) (ContinuousCohomology.isDiscrete_res A H hA) hn ?_
  intro q hq Hq hHqSyl
  have : Fact q.Prime := ⟨hq⟩
  -- Transport the `↥H`-side vanishing to the common `G`-level image subgroup.
  rw [ContinuousCohomology.isZero_continuousCohomology_res_subgroupOf_iff A H Hq.toSubgroup n]
  -- The image `Kimg := Hq.map H.subtype` is a closed pro-`q` subgroup of `G`.
  have hKclosed : IsClosed ((Hq.toSubgroup.map H.subtype : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    exact hHc.isClosedEmbedding_subtypeVal.isClosedMap _ Hq.isClosed'
  have himgP : IsProP q (Hq.toSubgroup.map H.subtype) :=
    isProP_map_subtype H Hq.toSubgroup hHqSyl.isProP
  -- It lies in a genuine `q`-Sylow `K` of `G`.
  obtain ⟨K, hKsyl, hKle⟩ :=
    exists_isProSylow_ge (p := q) ⟨Hq.toSubgroup.map H.subtype, hKclosed⟩ himgP
  -- Over `K` triviality holds by hypothesis; read off the closed-subgroup clause for
  -- the copy of `Kimg` inside `↥K`, then transport back to the `G`-level `Kimg`.
  have hct := h q hq K hKsyl
  rw [cohomologicallyTrivial_iff] at hct
  have hLclosed :
      IsClosed (((Hq.toSubgroup.map H.subtype).subgroupOf K.toSubgroup :
        Subgroup K.toSubgroup) : Set K.toSubgroup) := by
    rw [Subgroup.coe_subgroupOf]
    exact hKclosed.preimage continuous_subtype_val
  have hz := hct.2 ((Hq.toSubgroup.map H.subtype).subgroupOf K.toSubgroup) hLclosed n hn
  rw [ContinuousCohomology.isZero_continuousCohomology_res_subgroupOf_iff A K.toSubgroup
    ((Hq.toSubgroup.map H.subtype).subgroupOf K.toSubgroup) n,
    Subgroup.map_subgroupOf_eq_of_le hKle] at hz
  exact hz

omit [T2Space G] in
theorem cohomologicallyTrivial_iff_sylow (A : Rep.{u, u, u} k G)
    (hA : ContinuousCohomology.IsDiscrete A) :
    CohomologicallyTrivial A ↔
      ∀ (p : ℕ), p.Prime → ∀ (Gp : ClosedSubgroup G), IsProSylow p Gp →
        CohomologicallyTrivial (Rep.res Gp.toSubgroup.subtype A) :=
  ⟨fun h _ _ Gp _ => cohomologicallyTrivial_res A h Gp,
    fun h => cohomologicallyTrivial_of_sylow A hA h⟩

/- **Reduction to finite layers** (`triviality:sylow`(2)).

For a profinite group `G` and a discrete `G`-module `A`, cohomological
triviality over `G` is equivalent to cohomological triviality of the
`G/U`-module `A^U` for every open normal subgroup `U ⊴ G`.  "`U` open normal"
is encoded by `[U.Normal]` together with `IsOpen (U : Set G)`; `A^U` is
`Rep.quotientToInvariants A U : Rep k (G ⧸ U)`.
blueprint.tex triviality:sylow (Prop) (2). -/

omit [T2Space G] in
/-- **Clause (2), forward direction** (`triviality:sylow`(2), `⇒`).

If `A` is cohomologically trivial over `G`, then for every open normal subgroup
`U ⊴ G` the `G/U`-module `A^U` is cohomologically trivial.  The blueprint proof
is the higher inflation–restriction exact sequence `foundations:inf-res`
(`foundations-15`), `0 → Hⁿ(H/U, A^U) → Hⁿ(H, A) → Hⁿ(U, A)`, valid since the
intermediate `Hⁱ(U, A) = 0` for `1 ≤ i ≤ n-1`; the vanishing of `Hⁿ(H, A)`
forces `Hⁿ(H/U, A^U) = 0`. -/
theorem cohomologicallyTrivial_fixedRep_of (A : Rep.{u, u, u} k G)
    (h : CohomologicallyTrivial A) (U : Subgroup G) [U.Normal]
    (hU : IsOpen (U : Set G)) :
    CohomologicallyTrivial (Rep.quotientToInvariants A U) := by
  rw [cohomologicallyTrivial_iff] at h ⊢
  obtain ⟨hA, hzero⟩ := h
  -- `U` is an open subgroup of a topological group, hence closed.
  have hUclosed : IsClosed (U : Set G) := (⟨U, hU⟩ : OpenSubgroup G).isClosed
  refine ⟨?_, fun K hK n hn => ?_⟩
  · -- Discreteness of `A^U` is automatic over the discrete finite quotient
    -- (`U` open ⇒ `G ⧸ U` discrete).
    have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology_iff.mpr hU
    exact fun a => isOpen_discrete _
  · -- `H := mk'⁻¹(K)`, the (open, hence closed) preimage of `K` in `G`, with `U ≤ H`.
    set H : Subgroup G := K.comap (QuotientGroup.mk' U) with hHdef
    have hHclosed : IsClosed (H : Set G) := by
      rw [hHdef, Subgroup.coe_comap]
      exact hK.preimage QuotientGroup.continuous_mk
    -- The descent: the target `Hⁿ_cont(↥H, res A)` and intermediate
    -- `Hⁱ_cont(↥U, res A)` vanishings both come from triviality of `A` at the
    -- closed subgroups `H` and `U`.
    exact ContinuousCohomology.isZero_continuousCohomology_fixedRep_of A U hU hA K n hn
      (fun i hi1 _ => hzero U hUclosed i hi1) (hzero H hHclosed n hn)

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- A filtered/arbitrary colimit in `ModuleCat k` of a diagram whose objects are
all zero is itself a zero object.  Its colimit injections all factor through a
zero object, hence are zero; since they are jointly a colimit, `𝟙` of the apex
equals `0`, so the apex is zero. -/
-- blueprint.tex triviality:sylow (2) (a colimit of zero objects vanishes)
private theorem isZero_colimit_pt_of_forall {J : Type u} [SmallCategory J]
    {F : J ⥤ ModuleCat.{u} k} {c : Limits.Cocone F} (hc : Limits.IsColimit c)
    (hz : ∀ j, Limits.IsZero (F.obj j)) : Limits.IsZero c.pt := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine hc.hom_ext (fun j => ?_)
  rw [(hz j).eq_of_src (c.ι.app j) 0, Limits.zero_comp, Limits.zero_comp]

omit [T2Space G] in
/-- **Clause (2), backward direction** (`triviality:sylow`(2), `⇐`).

If, for every open normal subgroup `U ⊴ G`, the `G/U`-module `A^U` is
cohomologically trivial, then `A` is cohomologically trivial over `G`.  The
blueprint proof uses the finite-layer colimit `prop:colim-finite`
(`profinite-cohom:colim`, `profinite-cohom-1-2-1`),
`Hⁿ(H, A) ≅ colim_U Hⁿ(HU/U, A^U)`: all colimit terms vanish, so `Hⁿ(H,A)=0`.

The carried hypothesis `hA : IsDiscrete A` is the Part-4 standing assumption
(blueprint.tex ~line 385: "for a profinite group `G` all modules are discrete
`G`-modules"); it is needed because the RHS quantifies only over the finite
layers `A^U`, which cannot recover discreteness of `A` on their own, yet
`CohomologicallyTrivial A` carries `IsDiscrete A` as a conjunct.  The proof
applies the closed-subgroup finite-layer colimit
`ContinuousCohomology.isColimit_uSideLayerCocone` (`triviality-2-3-2-2-4`),
whose apex is the *continuous* cohomology `Hⁿ_cont(H, res A)` used in the new
`CohomologicallyTrivial` definition and whose degree-`U` term is
`Hⁿ_cont(HU/U, A^U)`; each term vanishes because `HU/U = (layerHom H U).range`
is a closed subgroup of the finite layer `G/U` and `A^U` is cohomologically
trivial by hypothesis, so the colimit apex is zero. -/
theorem cohomologicallyTrivial_of_forall_fixedRep (A : Rep.{u, u, u} k G)
    (hA : ContinuousCohomology.IsDiscrete A)
    (h : ∀ (U : Subgroup G) [U.Normal], IsOpen (U : Set G) →
        CohomologicallyTrivial (Rep.quotientToInvariants A U)) :
    CohomologicallyTrivial A := by
  rw [cohomologicallyTrivial_iff]
  refine ⟨hA, fun H hHc n hn => ?_⟩
  -- Detect the zero object on the underlying `ModuleCat k` object.
  rw [← ContinuousCohomology.isZero_forget₂_iff]
  -- The apex of the closed-subgroup finite-layer colimit *is* the forgotten
  -- continuous cohomology `Hⁿ_cont(H, res A)`.
  obtain ⟨hcolim⟩ := ContinuousCohomology.isColimit_uSideLayerCocone A H hA hHc n
  refine isZero_colimit_pt_of_forall hcolim (fun U => ?_)
  -- Each colimit term `Hⁿ_cont(HU/U, A^U)` vanishes: `HU/U` is a (closed,
  -- finite-layer) subgroup of `G/U` and `A^U` is cohomologically trivial.
  rw [ContinuousCohomology.uSideLayerSystem_obj,
    ContinuousCohomology.isZero_forget₂_iff]
  have hct := h (U.unop : Subgroup G) U.unop.isOpen'
  rw [cohomologicallyTrivial_iff] at hct
  exact hct.2 ((ContinuousCohomology.layerHom H U.unop).range)
    (isClosed_discrete _) n hn

omit [T2Space G] in
theorem cohomologicallyTrivial_iff_fixedRep (A : Rep.{u, u, u} k G)
    (hA : ContinuousCohomology.IsDiscrete A) :
    CohomologicallyTrivial A ↔
      ∀ (U : Subgroup G) [U.Normal], IsOpen (U : Set G) →
        CohomologicallyTrivial (Rep.quotientToInvariants A U) :=
  ⟨fun h U _ hU => cohomologicallyTrivial_fixedRep_of A h U hU,
    fun h => cohomologicallyTrivial_of_forall_fixedRep A hA h⟩

end groupCohomology
