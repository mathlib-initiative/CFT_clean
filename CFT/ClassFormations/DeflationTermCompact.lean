/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.LevelCompact
import CFT.ClassFormations.WholeLayerCompact
import CFT.ClassFormations.InvariantsCompact
import CFT.ProfiniteCohomology.FiniteLayers
import CFT.ProfiniteCohomology.Deflation
import CFT.ClassFormations.LayerTateZeroIso
import CFT.Foundations.ChangeOfGroup

/-!
# Part 9: transferring level-compactness to the finite quotient `G/V`

This module builds, for a level-compact discrete `G`-module `C` (`IsLevelCompact A`)
and an open normal subgroup `V`, the level-compact structure on the coefficient of
the intermediate group `G ⧸ V` used in the intermediate Tate-term topology of the
universal-norm argument (blueprint.tex 7268–7302, `\label{cf:universal-norms-lc}`).

## Setup

For `A : Rep k G`, `V U : OpenNormalSubgroup G` with `V ≤ U`, the intermediate
group is the finite discrete group `G ⧸ V.toSubgroup` (open normal ⇒ discrete
finite quotient, `QuotientGroup`/`OpenSubgroup` instances). The coefficient is
`Rep.quotientToInvariants A V.toSubgroup : Rep k (G ⧸ V.toSubgroup)`, and its distinguished open
normal subgroup is `quotOfQuot V U : Subgroup (G ⧸ V.toSubgroup)`.

## Main definitions

* `CFT.ClassFormations.preimSub V W` — the preimage `π⁻¹ W` (an open subgroup of
  `G` containing `V`) of an open subgroup `W ≤ G ⧸ V.toSubgroup` under the
  projection `π = QuotientGroup.mk' V.toSubgroup`.

* `CFT.ClassFormations.layerEquiv A V W` — the coefficient linear identification
  `(A^V)^W ≃ₗ A^{π⁻¹ W}`, the identity on underlying vectors of `A`.

* `CFT.ClassFormations.interLevelCompact hlc V : IsLevelCompact (Rep.quotientToInvariants A
  V.toSubgroup)`
  — the transferred level-compact structure on the coefficient of `G ⧸ V`
  (Deliverable 1).

* `CFT.ClassFormations.interCoeffTopology hlc V U` and its
  `CompactSpace`/`T2Space`/`IsTopologicalAddGroup` facts — the compact coefficient
  layer `Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V U)`
  (Deliverable 2).

## Reuse

The layer identification `(A^V)^W ≅ A^{π⁻¹ W}` reuses the identity-on-vectors
pattern of `CFT.Foundations.infTransCoeffLinearEquiv` (specialised there to
`W = quotOfQuot V U`); here `W` ranges over all open subgroups of the finite
discrete quotient. Per-layer topologies are transported from `hlc.topology`.
-/

open CategoryTheory Representation CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable (A : Rep k G) (V : OpenNormalSubgroup G)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The projection `π : G → G ⧸ V` is continuous. -/
theorem continuous_quotMk :
    Continuous (QuotientGroup.mk' V.toSubgroup) := by
  rw [QuotientGroup.coe_mk']
  exact QuotientGroup.continuous_mk

/-- The preimage `π⁻¹ W ⊆ G` of an open subgroup `W ≤ G ⧸ V` under
`π = QuotientGroup.mk' V`, an open subgroup of `G` (necessarily containing `V`). -/
-- blueprint.tex cf:universal-norms-lc — the preimage layer `π⁻¹ W`
noncomputable def preimSub (W : OpenSubgroup (G ⧸ V.toSubgroup)) : OpenSubgroup G :=
  W.comap (QuotientGroup.mk' V.toSubgroup) (continuous_quotMk V)

omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp]
theorem mem_preimSub {W : OpenSubgroup (G ⧸ V.toSubgroup)} {g : G} :
    g ∈ preimSub V W ↔ (QuotientGroup.mk' V.toSubgroup) g ∈ W :=
  Iff.rfl

variable {A V}

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Forward inclusion of the layer identification: a vector of `(A^V)^W`, viewed
in `A`, is fixed by all of `π⁻¹ W`, hence lies in `A^{π⁻¹ W}`. -/
-- blueprint.tex cf:universal-norms-lc — `(A^V)^W ⊆ A^{π⁻¹ W}`
theorem layer_memFwd {W : OpenSubgroup (G ⧸ V.toSubgroup)}
    (b : invSub (Rep.quotientToInvariants A V.toSubgroup) W) :
    (b.1.1 : A) ∈ invariants (A.ρ.comp (preimSub V W).toSubgroup.subtype) := by
  intro g
  have hg : (QuotientGroup.mk' V.toSubgroup) g.1 ∈ W := (mem_preimSub V).mp g.2
  have hb := b.2 ⟨(QuotientGroup.mk' V.toSubgroup) g.1, hg⟩
  -- Both sides are the identity on underlying vectors of `A`; `ofQuotient_coe_apply`
  -- and `subrepresentation_apply` are `rfl`, so the `A`-level goal is `hb`'s value.
  exact congrArg (Subtype.val) hb

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- A vector of `A^{π⁻¹ W}` is fixed by `V` (since `V ≤ π⁻¹ W`), hence lies in
`A^V = Rep.quotientToInvariants A V`. -/
theorem layer_memV {W : OpenSubgroup (G ⧸ V.toSubgroup)}
    (a : invSub A (preimSub V W)) :
    (a.1 : A) ∈ invariants (A.ρ.comp V.toSubgroup.subtype) := by
  intro v
  have hv : (v.1 : G) ∈ preimSub V W := by
    rw [mem_preimSub, QuotientGroup.mk'_apply]
    rw [(QuotientGroup.eq_one_iff _).mpr v.2]
    exact one_mem _
  exact a.2 ⟨v.1, hv⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Reverse inclusion of the layer identification: the vector of `A^{π⁻¹ W}`,
viewed in `A^V`, is fixed by all of `W`, hence lies in `(A^V)^W`. -/
-- blueprint.tex cf:universal-norms-lc — `A^{π⁻¹ W} ⊆ (A^V)^W`
theorem layer_memBwd {W : OpenSubgroup (G ⧸ V.toSubgroup)}
    (a : invSub A (preimSub V W)) :
    (⟨a.1, layer_memV a⟩ : (Rep.quotientToInvariants A V.toSubgroup)) ∈
      invariants ((Rep.quotientToInvariants A V.toSubgroup).ρ.comp W.toSubgroup.subtype) := by
  intro w
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective V.toSubgroup w.1
  have hgP : g ∈ preimSub V W := by
    rw [mem_preimSub, hg]; exact w.2
  have ha := a.2 ⟨g, hgP⟩
  apply Subtype.ext
  change ((Rep.quotientToInvariants A V.toSubgroup).ρ (W.toSubgroup.subtype w)
      ⟨a.1, layer_memV a⟩ : (Rep.quotientToInvariants A V.toSubgroup)).1 = a.1
  rw [Subgroup.coe_subtype, ← hg]
  exact ha

variable (A V)

/-- The coefficient linear identification `(A^V)^W ≃ₗ A^{π⁻¹ W}`, given on
underlying vectors of `A` by the identity. -/
-- blueprint.tex cf:universal-norms-lc — layer identification `(A^V)^W ≅ A^{π⁻¹ W}`
noncomputable def layerEquiv (W : OpenSubgroup (G ⧸ V.toSubgroup)) :
    invSub (Rep.quotientToInvariants A V.toSubgroup) W ≃ₗ[k] invSub A (preimSub V W) where
  toFun b := ⟨b.1.1, layer_memFwd b⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨⟨a.1, layer_memV a⟩, layer_memBwd a⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp]
theorem layerEquiv_apply_coe {W : OpenSubgroup (G ⧸ V.toSubgroup)}
    (b : invSub (Rep.quotientToInvariants A V.toSubgroup) W) :
    ((layerEquiv A V W b : invSub A (preimSub V W)) : A) = b.1.1 :=
  rfl

/-- The per-layer topology on `(A^V)^W`, transported from the level-compact
topology `hlc.topology (π⁻¹ W)` across `layerEquiv`. -/
-- blueprint.tex cf:universal-norms-lc — transported compact topology on `(A^V)^W`
@[reducible] noncomputable def interTopology (hlc : IsLevelCompact A)
    (W : OpenSubgroup (G ⧸ V.toSubgroup)) :
    TopologicalSpace (invSub (Rep.quotientToInvariants A V.toSubgroup) W) :=
  TopologicalSpace.induced (layerEquiv A V W) (hlc.topology (preimSub V W))

/-- **Deliverable 1.** The level-compact structure on the coefficient
`Rep.quotientToInvariants A V.toSubgroup` of the intermediate group `G ⧸ V`, transferred from the
level-compact structure on `A`. Each layer `(A^V)^W` carries the topology
transported from `A^{π⁻¹ W}` via `layerEquiv`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
noncomputable def interLevelCompact (hlc : IsLevelCompact A) :
    IsLevelCompact (Rep.quotientToInvariants A V.toSubgroup) where
  -- blueprint.tex cf:level-compact (level-compact modules are discrete)
  -- `G ⧸ V` is a finite discrete quotient (V open normal), so every stabiliser is
  -- open; the transferred coefficient is therefore discrete over `G ⧸ V`.
  discrete := by
    have : DiscreteTopology (G ⧸ V.toSubgroup) :=
      QuotientGroup.discreteTopology V.toOpenSubgroup.isOpen
    intro a
    exact isOpen_discrete _
  topology W := interTopology A V hlc W
  -- The topology on `(A^V)^W` is induced along the bijection `layerEquiv A V W`
  -- from the compact Hausdorff topological-group layer `A^{π⁻¹ W}`, so it is
  -- homeomorphic (and additively so) to that layer and inherits all three fields.
  compactSpace W := by
    let : TopologicalSpace (invSub A (preimSub V W)) := hlc.topology (preimSub V W)
    let : TopologicalSpace (invSub (Rep.quotientToInvariants A V.toSubgroup) W) :=
      interTopology A V hlc W
    have := hlc.compactSpace (preimSub V W)
    exact (Equiv.toHomeomorphOfIsInducing
      (layerEquiv A V W).toEquiv ⟨rfl⟩).symm.compactSpace
  t2Space W := by
    let : TopologicalSpace (invSub A (preimSub V W)) := hlc.topology (preimSub V W)
    let : TopologicalSpace (invSub (Rep.quotientToInvariants A V.toSubgroup) W) :=
      interTopology A V hlc W
    have := hlc.t2Space (preimSub V W)
    exact (Equiv.toHomeomorphOfIsInducing
      (layerEquiv A V W).toEquiv ⟨rfl⟩).isEmbedding.t2Space
  topologicalAddGroup W := by
    let : TopologicalSpace (invSub A (preimSub V W)) := hlc.topology (preimSub V W)
    have := hlc.topologicalAddGroup (preimSub V W)
    exact isTopologicalAddGroup_induced (layerEquiv A V W)
  continuous_sigmaMap U W σ hσ := by
    -- blueprint.tex cf:universal-norms-lc — transport `hlc.continuous_sigmaMap`
    -- through the `layerEquiv` induced-topology identifications.
    -- Pick a lift `σ̃ ∈ G` of `σ ∈ G ⧸ V`.
    obtain ⟨σt, rfl⟩ := QuotientGroup.mk'_surjective V.toSubgroup σ
    -- The conjugation hypothesis transfers to the preimage layers via `π`.
    have hσc : ∀ w : G, w ∈ preimSub V W → σt⁻¹ * w * σt ∈ preimSub V U := by
      intro w hw
      rw [mem_preimSub] at hw ⊢
      rw [map_mul, map_mul, map_inv]
      exact hσ _ hw
    -- Compatibility of the two action maps across `layerEquiv`: across the two
    -- `layerEquiv` identifications both maps are `A.ρ σt` on underlying vectors.
    have key : (⇑(layerEquiv A V W)) ∘
          (⇑(sigmaMap (Rep.quotientToInvariants A V.toSubgroup) (QuotientGroup.mk' V.toSubgroup σt)
              hσ))
        = (⇑(sigmaMap A σt hσc)) ∘ (⇑(layerEquiv A V U)) := by
      funext b
      apply Subtype.ext
      rfl
    rw [continuous_induced_rng, key]
    -- Continuity is transported from `hlc.continuous_sigmaMap (π⁻¹ U) (π⁻¹ W) σt`
    -- through the induced-topology inclusion `layerEquiv A V U`.
    exact @Continuous.comp _ _ _
      (interTopology A V hlc U) (hlc.topology (preimSub V U)) (hlc.topology (preimSub V W))
      _ _ (hlc.continuous_sigmaMap _ _ σt hσc) continuous_induced_dom

variable (U : OpenNormalSubgroup G)


omit [CompactSpace G] in
/-- The layer topologies of `interLevelCompact` are the transported topologies
`interTopology` (the unfolding point of `interLevelCompact`'s `topology` field). -/
theorem interLevelCompact_topology (hlc : IsLevelCompact A)
    (W : OpenSubgroup (G ⧸ V.toSubgroup)) :
    (interLevelCompact A V hlc).topology W = interTopology A V hlc W :=
  rfl
/-- The distinguished open subgroup `quotOfQuot V U = U/V ⊆ G ⧸ V`, packaged as an
`OpenSubgroup` (every subgroup of the finite discrete quotient is open). -/
-- blueprint.tex cf:universal-norms-lc — the layer subgroup `U/V ⊆ G/V`
-- Tagged: an `OpenSubgroup` relabel of `quotOfQuot V U`; consumers (`TransportTermContinuity`)
-- state continuity on `invSub _ (quotOfQuotOpen V U)` and use it at
-- `quotientToInvariants _ (quotOfQuot V U)`, which agree at `.implicit` only if this unfolds.
@[implicit_reducible]
def quotOfQuotOpen : OpenSubgroup (G ⧸ V.toSubgroup) where
  toSubgroup := quotOfQuot V.toSubgroup U.toSubgroup
  isOpen' := isOpen_discrete _

/-- **Deliverable 2.** The compact coefficient layer
`Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V U)`: its topology
is the
`interLevelCompact` topology at `W = quotOfQuot V U`. -/
-- blueprint.tex cf:universal-norms-lc — the compact coefficient layer `(A^V)^{U/V}`
@[reducible] noncomputable def interCoeffTopology (hlc : IsLevelCompact A) :
    TopologicalSpace (invSub (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuotOpen V U)) :=
  (interLevelCompact A V hlc).topology (quotOfQuotOpen V U)

omit [CompactSpace G] in
/-- The compact coefficient layer is compact. -/
theorem interCoeffTopology_compactSpace (hlc : IsLevelCompact A) :
    @CompactSpace _ (interCoeffTopology A V U hlc) :=
  (interLevelCompact A V hlc).compactSpace (quotOfQuotOpen V U)

omit [CompactSpace G] in
/-- The compact coefficient layer is Hausdorff. -/
theorem interCoeffTopology_t2Space (hlc : IsLevelCompact A) :
    @T2Space _ (interCoeffTopology A V U hlc) :=
  (interLevelCompact A V hlc).t2Space (quotOfQuotOpen V U)

omit [CompactSpace G] in
/-- The compact coefficient layer is a topological additive group. -/
theorem interCoeffTopology_isTopologicalAddGroup (hlc : IsLevelCompact A) :
    @IsTopologicalAddGroup _ (interCoeffTopology A V U hlc) _ :=
  (interLevelCompact A V hlc).topologicalAddGroup (quotOfQuotOpen V U)

/-- The distinguished open normal subgroup `quotOfQuot V U = U/V ⊆ G ⧸ V`,
packaged as an `OpenNormalSubgroup` (open since the quotient is finite discrete;
normal as the image of the normal `U` under the surjection `mk' V`). This is the
subgroup of `G ⧸ V` used to build the intermediate Tate complex. -/
-- blueprint.tex cf:universal-norms-lc — the layer subgroup `U/V ◁ G/V`
-- `@[implicit_reducible]`: a packaging of the known subgroup `quotOfQuot V U` (the other fields
-- are Props), so `(quotOfQuotONS V U).toSubgroup` and `quotOfQuot V U` agree at `.implicit`.
@[implicit_reducible]
def quotOfQuotONS : OpenNormalSubgroup (G ⧸ V.toSubgroup) where
  toSubgroup := quotOfQuot V.toSubgroup U.toSubgroup
  isOpen' := isOpen_discrete _
  isNormal' :=
    (inferInstance : U.toSubgroup.Normal).map (QuotientGroup.mk' V.toSubgroup)
      (QuotientGroup.mk'_surjective V.toSubgroup)

omit [CompactSpace G] in
@[simp]
theorem quotOfQuotONS_toSubgroup :
    (quotOfQuotONS V U).toSubgroup = quotOfQuot V.toSubgroup U.toSubgroup :=
  rfl

-- The intermediate finite quotient `(G ⧸ V) ⧸ (U/V)` is finite, hence a `Fintype`.
noncomputable instance instFintypeQuotInter :
    Fintype ((G ⧸ V.toSubgroup) ⧸ (quotOfQuotONS V U).toSubgroup) :=
  Fintype.ofFinite _

/-- **Deliverable 1 (term topology).** The term topology on each term of the
intermediate Tate complex, i.e. the Tate complex of the finite group `G ⧸ V` with
open normal subgroup `U/V` and compact coefficient layer
`Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V U)`.

Reuse-vs-bespoke choice: this is *defined as* `wholeTermTopology` applied to the
transferred level-compact structure `interLevelCompact A V hlc` and the
intermediate open normal subgroup `quotOfQuotONS V U`, so the entire
term/`Pi`/`Finsupp` topology tower of `WholeLayerCompact.lean` is reused verbatim
(mirrors `WholeLayerCompact.lean:122`). No bespoke construction is needed. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
@[reducible] noncomputable def interTermTopology (hlc : IsLevelCompact A) (j : ℤ) :
    TopologicalSpace
      ((tateComplex
          (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuotONS V U).toSubgroup)).X j) :=
  wholeTermTopology (interLevelCompact A V hlc) (quotOfQuotONS V U) j

/-- **Deliverable 2.** Each intermediate Tate term is compact for
`interTermTopology` — literally the whole-layer compactness result at the
transferred level-compact structure. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem interTermTopology_compactSpace (hlc : IsLevelCompact A) (j : ℤ) :
    @CompactSpace _ (interTermTopology A V U hlc j) :=
  wholeTermTopology_compactSpace (interLevelCompact A V hlc) (quotOfQuotONS V U) j

/-- Each intermediate Tate term is Hausdorff for `interTermTopology`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem interTermTopology_t2Space (hlc : IsLevelCompact A) (j : ℤ) :
    @T2Space _ (interTermTopology A V U hlc j) :=
  wholeTermTopology_t2Space (interLevelCompact A V hlc) (quotOfQuotONS V U) j

/-- Each intermediate Tate term is a topological additive group for
`interTermTopology`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem interTermTopology_isTopologicalAddGroup (hlc : IsLevelCompact A) (j : ℤ) :
    @IsTopologicalAddGroup _ (interTermTopology A V U hlc j) _ :=
  wholeTermTopology_isTopologicalAddGroup (interLevelCompact A V hlc) (quotOfQuotONS V U) j

omit [CompactSpace G] in
/-- **Deliverable 3, single-layer action.** The `continuous_layerAction` analogue
for the intermediate coefficient layer: for a coset
`σ : (G ⧸ V.toSubgroup) ⧸ (quotOfQuot V U)`, the single-layer action `ρ σ` on
`Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V U)` is continuous
for the
`interLevelCompact` layer topology.

Reuse-vs-bespoke choice: this is literally
`CFT.ClassFormations.continuous_layerAction (interLevelCompact A V hlc)
(quotOfQuotONS V U) σ` — the finite quotient group `G ⧸ V.toSubgroup` with its
level-compact coefficient `interLevelCompact A V hlc` and open normal subgroup
`quotOfQuotONS V U` is exactly the setting of the whole-layer primitive, so no
bespoke construction is needed. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem interTermTopology_continuous_layerAction (hlc : IsLevelCompact A)
    (σ : (G ⧸ V.toSubgroup) ⧸ (quotOfQuotONS V U).toSubgroup) :
    @Continuous _ _ (flexFactorTopology (interLevelCompact A V hlc) (quotOfQuotONS V U))
      (flexFactorTopology (interLevelCompact A V hlc) (quotOfQuotONS V U))
      (fun x : Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U).toSubgroup =>
        (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuotONS V U).toSubgroup).ρ σ x) :=
  continuous_layerAction (interLevelCompact A V hlc) (quotOfQuotONS V U) σ

/-- **Deliverable 3, cochain coboundary continuity.** The
`wholeTermTopology_continuous_cochain_d` analogue for the intermediate group,
reused verbatim through `interLevelCompact A V hlc` and `quotOfQuotONS V U`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem interTermTopology_continuous_cochain_d (hlc : IsLevelCompact A) (n : ℕ) :
    @Continuous _ _ (interTermTopology A V U hlc (n : ℤ))
      (interTermTopology A V U hlc ((n : ℤ) + 1))
      ⇑((tateComplex
          (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuotONS V U).toSubgroup)).d
          (n : ℤ) ((n : ℤ) + 1)).hom :=
  wholeTermTopology_continuous_cochain_d (interLevelCompact A V hlc) (quotOfQuotONS V U) n

/-- **Deliverable 3, chain boundary continuity.** The
`wholeTermTopology_continuous_chain_d` analogue for the intermediate group,
reused verbatim through `interLevelCompact A V hlc` and `quotOfQuotONS V U`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem interTermTopology_continuous_chain_d (hlc : IsLevelCompact A) (m : ℕ) :
    @Continuous _ _ (interTermTopology A V U hlc (-(m + 2 : ℤ)))
      (interTermTopology A V U hlc (-(m + 1 : ℤ)))
      ⇑((tateComplex
          (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuotONS V U).toSubgroup)).d
          (-(m + 2 : ℤ)) (-(m + 1 : ℤ))).hom :=
  wholeTermTopology_continuous_chain_d (interLevelCompact A V hlc) (quotOfQuotONS V U) m

/-- **Deliverable 3, Tate-norm seam continuity.** The
`wholeTermTopology_continuous_tateNorm` analogue for the intermediate group
(differential `d (-1) 0`), reused verbatim through `interLevelCompact A V hlc`
and `quotOfQuotONS V U`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem interTermTopology_continuous_tateNorm (hlc : IsLevelCompact A) :
    @Continuous _ _ (interTermTopology A V U hlc (-1)) (interTermTopology A V U hlc 0)
      ⇑((tateComplex
          (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuotONS V U).toSubgroup)).d
          (-1) 0).hom :=
  wholeTermTopology_continuous_tateNorm (interLevelCompact A V hlc) (quotOfQuotONS V U)

/-- **Intermediate whole-layer Tate topology.** The topology on the abstract
whole Tate layer `Θⁱ(G/V ⧸ (U/V), (A^V)^{U/V})` of the intermediate finite-group
setting: the finite quotient group `G ⧸ V` acting on the level-compact
coefficient `interLevelCompact A V hlc`, with open normal subgroup
`quotOfQuotONS V U`.

Reuse-vs-bespoke choice: this is *defined as* `wholeLayerTopology` applied to the
transferred level-compact structure `interLevelCompact A V hlc` and the
intermediate open normal subgroup `quotOfQuotONS V U`, so the compact/T2/topgroup
tower of `WholeLayerCompact.lean` is reused verbatim. It is the genuine
whole-layer topology, NOT the induced-from-target topology (which would be a
trivial wrapper); this mirrors how `interTermTopology` is defined as
`wholeTermTopology` of the same intermediate setting. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302); cf:flexibility
@[reducible] noncomputable def interLayerTopology (hlc : IsLevelCompact A) (i : ℤ) :
    TopologicalSpace ((_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U).toSubgroup)) :=
  wholeLayerTopology (interLevelCompact A V hlc) (quotOfQuotONS V U) i

/-- The intermediate whole Tate layer is compact for `interLayerTopology` —
literally the whole-layer compactness result at the transferred level-compact
structure. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers)
theorem interLayerTopology_compactSpace (hlc : IsLevelCompact A) (i : ℤ) :
    @CompactSpace _ (interLayerTopology A V U hlc i) :=
  wholeLayerTopology_compactSpace (interLevelCompact A V hlc) (quotOfQuotONS V U) i

/-- The intermediate whole Tate layer is Hausdorff for `interLayerTopology`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers)
theorem interLayerTopology_t2Space (hlc : IsLevelCompact A) (i : ℤ) :
    @T2Space _ (interLayerTopology A V U hlc i) :=
  wholeLayerTopology_t2Space (interLevelCompact A V hlc) (quotOfQuotONS V U) i

/-- The intermediate whole Tate layer is a topological additive group for
`interLayerTopology`. -/
-- blueprint.tex cf:flexibility (compact topology on the whole Tate layers)
theorem interLayerTopology_isTopologicalAddGroup (hlc : IsLevelCompact A) (i : ℤ) :
    @IsTopologicalAddGroup _ (interLayerTopology A V U hlc i) _ :=
  wholeLayerTopology_isTopologicalAddGroup (interLevelCompact A V hlc) (quotOfQuotONS V U) i

/-- **Carrier identification.** The carrier of `interLayerTopology`,
`(tateCohomologyFunctor i).obj (Rep.quotientToInvariants (Rep.quotientToInvariants A V)
(quotOfQuotONS V U))`, is
*definitionally* the source object `tateCohomology B i` of the third-isomorphism
transport `T = tateCohomologyIsoOfCompatiblePair (infTransEquiv V U hVU).symm
(infTransCoeffIso A V U hVU) i`, whose coefficient is
`B = (A^V)^{U/V} = (A.quotientToInvariants V).quotientToInvariants (quotOfQuot V U)`.
The identification holds by `rfl` because `Rep.quotientToInvariants` is `quotientToInvariants` and
`(quotOfQuotONS V U).toSubgroup` reduces to `quotOfQuot V.toSubgroup U.toSubgroup`
(`quotOfQuotONS_toSubgroup`, itself `rfl`), so no explicit `eqToHom` is needed
when consuming `interLayerTopology` as the topology on the source of `T`. -/
-- blueprint.tex cf:universal-norms-lc (blueprint.tex 7268–7302)
theorem interLayerTopology_carrier_eq (i : ℤ) :
    (_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuotONS V U).toSubgroup)
      = _root_.tateCohomology
          ((A.quotientToInvariants V.toSubgroup).quotientToInvariants
            (quotOfQuot V.toSubgroup U.toSubgroup)) i :=
  rfl

section CoeffInclContinuity

/-!
### Continuity of the degree-`0` coefficient identity `invariantsInclToFixed`

The coefficient-level continuity primitive feeding the degree-`0` deflation
transition (`interLayerTopology_continuous_deflationTateZero`,
`class-formations-6-5-5-5-2-2-2-1-2`). We work over an abstract *finite* group `H`
(the intermediate finite quotient `G ⧸ V` of the application) equipped with a
level-compact coefficient `B`, and an open normal subgroup `P ◁ H`.

The coefficient identity `invariantsInclToFixed B P : B^H → (B^P)^{H/P}` is, on
underlying vectors of `B`, the identity `Subtype.val` inclusion, so its continuity
for the level-compact coefficient topologies is a `continuous_induced_dom`-flavoured
fact mirroring `flexCoeff_continuous_inclusion` (WholeLayerCompact.lean:876). Both
the source topology `invariantsTopology hlcB` on `B^H` and the target topology
`invariantsTopology (interLevelCompact B P hlcB)` on `(B^P)^{H/P}` are induced
topologies pulled back — through the `invariantsEquivTop` / `layerEquiv`
identifications — from the *same* level-compact layer `hlcB.topology ⊤` (up to the
definitional subgroup identity `preimSub P ⊤ = ⊤`, bridged by the action map of
`σ = 1`, i.e. `hlcB.continuous_sigmaMap`). Hence the identity inclusion is
continuous (indeed a homeomorphism onto its image). -/

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [Finite H]

/-- `Fintype H` from `[Finite H]`, local to this section: `normSubmodule` binds `[Fintype _]`.
Replaces `port-source`'s file-level `attribute [local instance] Fintype.ofFinite`
(PORT_STANDARD.md rule 1). -/
private noncomputable local instance instFintypeOfFiniteCoeffIncl : Fintype H :=
  Fintype.ofFinite H

omit [Finite H] [CompactSpace H] in
/-- **Continuity of the coefficient identity `invariantsInclToFixed`** for the
level-compact coefficient topologies (`cf:universal-norms-lc`, degree-`0` column;
profinite-cohom:deflation clause (ii)). For a level-compact `B : Rep k H` over a
finite group `H` and an open normal subgroup `P ◁ H`, the coefficient identity
`invariantsInclToFixed B P : B^H → (B^P)^{H/P}` — the identity on underlying
vectors of `B` — is continuous from the invariants topology of `B`
(`invariantsTopology hlcB`) to the invariants topology of the transferred
level-compact structure on `B^P` (`invariantsTopology (interLevelCompact B P hlcB)`).

Proof: descend both `invariantsTopology` targets to their defining induced
topologies (`continuous_induced_rng`), landing on the top level-compact layer of
`B`; the resulting underlying-vector map is the action map of `1`
(`sigmaMap B 1`) precomposed with the source's defining projection
(`continuous_induced_dom`), continuous by `hlcB.continuous_sigmaMap`. This is the
`continuous_induced_dom` mirror of `flexCoeff_continuous_inclusion`. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (ii) deg 0
theorem continuous_invariantsInclToFixed {B : Rep k H} (hlcB : IsLevelCompact B)
    (P : OpenNormalSubgroup H) :
    @Continuous _ _ (invariantsTopology hlcB)
      (invariantsTopology (interLevelCompact B P hlcB))
      ⇑(invariantsInclToFixed B P.toSubgroup) := by
  -- The conjugating hypothesis for `σ = 1` between the layers `B^⊤` and
  -- `B^{π⁻¹ ⊤}` (both equal `B^⊤`, but as distinct subgroup terms).
  have hcond : ∀ w : H, w ∈ preimSub P (⊤ : OpenSubgroup (H ⧸ P.toSubgroup)) →
      (1 : H)⁻¹ * w * 1 ∈ (⊤ : OpenSubgroup H) := fun w _ => Subgroup.mem_top _
  -- Peel the target `invariantsTopology` down to its defining induced layer.
  refine continuous_induced_rng.mpr ?_
  -- Peel the transferred `interLevelCompact` layer topology at `⊤` down to the
  -- `layerEquiv`-induced topology on `B^{π⁻¹ ⊤} = B^⊤`.
  rw [interLevelCompact_topology]
  refine continuous_induced_rng.mpr ?_
  -- The action map of `1 : H`, continuous by the level-compact structure.
  have hg : @Continuous _ _ (hlcB.topology (⊤ : OpenSubgroup H))
      (hlcB.topology (preimSub P (⊤ : OpenSubgroup (H ⧸ P.toSubgroup))))
      ⇑(sigmaMap B (1 : H) hcond) :=
    hlcB.continuous_sigmaMap (⊤ : OpenSubgroup H)
      (preimSub P (⊤ : OpenSubgroup (H ⧸ P.toSubgroup))) (1 : H) hcond
  -- The source's defining projection `B^H → B^⊤` is continuous.
  have he : @Continuous _ _ (invariantsTopology hlcB)
      (hlcB.topology (⊤ : OpenSubgroup H)) ⇑(invariantsEquivTop B) :=
    continuous_induced_dom
  -- The composed layer map `sigmaMap 1 ∘ invariantsEquivTop` is continuous.
  have hcomp : @Continuous _ _ (invariantsTopology hlcB)
      (hlcB.topology (preimSub P (⊤ : OpenSubgroup (H ⧸ P.toSubgroup))))
      (⇑(sigmaMap B (1 : H) hcond) ∘ ⇑(invariantsEquivTop B)) :=
    @Continuous.comp _ _ _ (invariantsTopology hlcB) (hlcB.topology (⊤ : OpenSubgroup H))
      (hlcB.topology (preimSub P (⊤ : OpenSubgroup (H ⧸ P.toSubgroup)))) _ _ hg he
  -- The composed layer map agrees on the nose with the identity inclusion.
  exact @Continuous.congr _ _ (invariantsTopology hlcB)
    (hlcB.topology (preimSub P (⊤ : OpenSubgroup (H ⧸ P.toSubgroup))))
    _ _ hcomp (fun x => by
      apply Subtype.ext
      -- Both sides reduce to `x` on underlying vectors, up to `B.ρ 1 = id`.
      rw [Function.comp_apply, sigmaMap_apply, Function.comp_apply, layerEquiv_apply_coe]
      change (B.ρ (1 : H)) (x : B) = (x : B)
      rw [map_one, Module.End.one_apply])

/-- **Continuity of the degree-`0` deflation coefficient descent `Submodule.mapQ`**
(`cf:universal-norms-lc`, degree-`0` column; profinite-cohom:deflation (ii)).
For a level-compact `B : Rep k H` over a finite group `H` and an open normal
subgroup `P ◁ H`, the quotient descent
`Submodule.mapQ (N B) (N (B^P)) invariantsInclToFixed _ : B^H/N B → (B^P)^{H/P}/N(B^P)`
of the coefficient identity is continuous for the invariants-quotient topologies
(the quotient topologies coinduced from the `invariantsTopology` of `B` and of the
transferred level-compact `B^P`).

Proof: `continuous_coinduced_dom` reduces the goal to continuity of
`mapQ ∘ mkQ = mkQ ∘ invariantsInclToFixed` out of the source `invariantsTopology`;
that composite is `continuous_coinduced_rng` (`mkQ` into its coinduced quotient)
precomposed with the coefficient-identity continuity
`continuous_invariantsInclToFixed`. This is the norm-quotient descent step of
the degree-`0` deflation transition. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (ii) deg 0
theorem continuous_deflationCoeffMapQ {B : Rep k H} (hlcB : IsLevelCompact B)
    (P : OpenNormalSubgroup H) :
    @Continuous _ _
      (TopologicalSpace.coinduced ⇑(normSubmodule B).mkQ (invariantsTopology hlcB))
      (TopologicalSpace.coinduced ⇑(normSubmodule (Rep.quotientToInvariants B P.toSubgroup)).mkQ
        (invariantsTopology (interLevelCompact B P hlcB)))
      ⇑(Submodule.mapQ (normSubmodule B) (normSubmodule (Rep.quotientToInvariants B P.toSubgroup))
          (invariantsInclToFixed B P.toSubgroup)
          (normSubmodule_le_comap B P.toSubgroup)) := by
  refine continuous_coinduced_dom.mpr ?_
  -- `mapQ ∘ mkQ_B = mkQ_{B^P} ∘ invariantsInclToFixed`, continuous as a composite.
  have hcomp : @Continuous _ _ (invariantsTopology hlcB)
      (TopologicalSpace.coinduced ⇑(normSubmodule (Rep.quotientToInvariants B P.toSubgroup)).mkQ
        (invariantsTopology (interLevelCompact B P hlcB)))
      (⇑(normSubmodule (Rep.quotientToInvariants B P.toSubgroup)).mkQ ∘
        ⇑(invariantsInclToFixed B P.toSubgroup)) :=
    @Continuous.comp _ _ _ (invariantsTopology hlcB)
      (invariantsTopology (interLevelCompact B P hlcB))
      (TopologicalSpace.coinduced ⇑(normSubmodule (Rep.quotientToInvariants B P.toSubgroup)).mkQ
        (invariantsTopology (interLevelCompact B P hlcB)))
      _ _
      (@continuous_coinduced_rng _ _ ⇑(normSubmodule (Rep.quotientToInvariants B P.toSubgroup)).mkQ
        (invariantsTopology (interLevelCompact B P hlcB)))
      (continuous_invariantsInclToFixed hlcB P)
  refine @Continuous.congr _ _ (invariantsTopology hlcB)
    (TopologicalSpace.coinduced ⇑(normSubmodule (Rep.quotientToInvariants B P.toSubgroup)).mkQ
      (invariantsTopology (interLevelCompact B P hlcB)))
    _ _ hcomp (fun x => ?_)
  rfl

end CoeffInclContinuity

-- BUMP: A.1 — flexibility / restricted-deflation `eqToHom` seams need the pre-v4.35 defeq check;
-- Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Cocycle membership** for the degree-`0` source-side lift. The image under
`cochainsIso₀` of a whole-layer degree-`0` cocycle `z ∈ Z⁰ = ker (d 0 1)` lands in
`ker (d₀₁ B) = (A^V)^{G/V}`. This is the genuine cocycle-level content underlying
the lift `ψ` of `cf:universal-norms-lc` (deg `0`): applying `comp_d₀₁_eq` moves the
vanishing of the Tate differential `d 0 1` (which is `(inhomogeneousCochains B).d 0 1`)
across `cochainsIso₀`/`cochainsIso₁`. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (ii) deg 0
theorem wholeLayerZero_cochainsIso₀_mem (z : ↥(wholeLayerCycles A V 0)) :
    (groupCohomology.cochainsIso₀ (Rep.quotientToInvariants A V.toSubgroup)).hom.hom z.val
      ∈ LinearMap.ker (groupCohomology.d₀₁ (Rep.quotientToInvariants A V.toSubgroup)).hom := by
  rw [LinearMap.mem_ker]
  -- The cocycle condition, transported from the whole-layer short complex to the
  -- Tate/inhomogeneous differential `d 0 1`.
  have hz : ((groupCohomology.inhomogeneousCochains
      (Rep.quotientToInvariants A V.toSubgroup)).d 0 1).hom z.val = 0 := by
    have hp := z.property
    simp only [wholeLayerCycles, LinearMap.mem_ker, wholeLayerSc,
      HomologicalComplex.shortComplexFunctor_obj_g] at hp
    -- `hp : ((tateComplex B).d 0 (next 0)).hom z.val = 0`. The target index `1` is
    -- moved to `next 0` via `XIsoOfEq` (`he : 1 = next 0`), avoiding a dependent
    -- rewrite; `tateComplex_d_ofNat` (a `rfl` lemma) then identifies the Tate and
    -- cochain differentials up to `defeq` (`0 + 1 = 1`).
    have he : (1 : ℤ) = (ComplexShape.up ℤ).next 0 := by simp
    change ((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).d 0 1).hom z.val = 0
    rw [← HomologicalComplex.d_comp_XIsoOfEq_inv
        (tateComplex (Rep.quotientToInvariants A V.toSubgroup)) he 0,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [show ((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).d 0
        ((ComplexShape.up ℤ).next 0)).hom z.val = 0 from hp, map_zero]
  -- `comp_d₀₁_eq` moves the vanishing across `cochainsIso₀`/`cochainsIso₁`.
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    groupCohomology.comp_d₀₁_eq (Rep.quotientToInvariants A V.toSubgroup),
    ModuleCat.hom_comp, LinearMap.comp_apply, hz, map_zero]

-- BUMP: A.1 — flexibility / restricted-deflation `eqToHom` seams need the pre-v4.35 defeq check;
-- Mathlib's knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **The concrete `Zⁱ/Bⁱ` description of `ShortComplex.homologyMap`** for a
morphism `γ` of module short complexes.  Local re-derivation of the private helper
`moduleCatHomologyIso_hom_homologyMap_mkQ'` of `WholeLayerCompact.lean`
(private there), mirroring the copies in `DeflationChainsTerm.lean` /
`RestrictedDeflationNeg.lean`. -/
private lemma moduleCatHomologyIso_hom_homologyMap_mkQ''
    {S S' : ShortComplex (ModuleCat k)} [S.HasHomology] [S'.HasHomology]
    (γ : S ⟶ S') (z : LinearMap.ker S.g.hom)
    (hz : γ.τ₂.hom z.val ∈ LinearMap.ker S'.g.hom) :
    S'.moduleCatHomologyIso.hom.hom
        ((ShortComplex.homologyMap γ).hom
          (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
  have hcyceq : (ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)
      = S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
    apply (ModuleCat.mono_iff_injective S'.iCycles).1 inferInstance
    rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
    rfl
  have hBrel : S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)
      = S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  have hnat : (ShortComplex.homologyMap γ).hom
        (S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z))
      = S'.homologyπ.hom ((ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ShortComplex.homologyπ_naturality,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  have hDrel : S'.homologyπ.hom
        (S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom))
      = S'.moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  rw [hBrel, hnat, hcyceq, hDrel, ← ModuleCat.comp_apply, Iso.inv_hom_id,
    ModuleCat.id_apply]

/-- **The source-side cocycle lift `ψ`** of `cf:universal-norms-lc` (deg `0`): sends
a whole-layer degree-`0` cocycle `z` to the invariant `(A^V)^{G/V}` obtained as the
`cochainsIso₀`-image of `z`, viewed inside the invariants via
`invariants_eq_ker_d₀₁`. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (ii) deg 0
noncomputable def wholeLayerZeroLift (z : ↥(wholeLayerCycles A V 0)) :
    (Rep.quotientToInvariants A V.toSubgroup).ρ.invariants :=
  (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ (Rep.quotientToInvariants A V.toSubgroup))).symm
    ⟨(groupCohomology.cochainsIso₀ (Rep.quotientToInvariants A V.toSubgroup)).hom.hom z.val,
      wholeLayerZero_cochainsIso₀_mem A V z⟩

/-- `wholeLayerZeroLift A V z`, viewed in `A^V`, is the `cochainsIso₀`-image of `z` (the
unfolding point of `wholeLayerZeroLift`). -/
theorem wholeLayerZeroLift_coe (z : ↥(wholeLayerCycles A V 0)) :
    ((wholeLayerZeroLift A V z : (Rep.quotientToInvariants A V.toSubgroup).ρ.invariants) :
        Rep.quotientToInvariants A V.toSubgroup)
      = (groupCohomology.cochainsIso₀ (Rep.quotientToInvariants A V.toSubgroup)).hom.hom z.val :=
  rfl

/-- **Continuity of the source-side cocycle lift** `ψ = wholeLayerZeroLift`, from
`wholeCyclesTopology` to the invariants topology of the transferred level-compact
structure: through the two induced topologies it is evaluation at `default` followed by
the closed embedding `A^{π⁻¹⊤} ↪ A^V`. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (ii) deg 0
theorem continuous_wholeLayerZeroLift (hlc : IsLevelCompact A) :
    @Continuous _ _ (wholeCyclesTopology hlc V 0)
      (invariantsTopology (interLevelCompact A V hlc)) (wholeLayerZeroLift A V) := by
  -- Length (~55 lines): necessary as written — the topologies are local `let`s on
  -- non-instance carriers, so each continuity step is stated with `@Continuous`. Two
  -- general pieces could later be shared (`sigmaMap 1` as a closed embedding between
  -- layers, evaluation at `default` on degree-`0` whole-layer cycles); each has a single
  -- consumer in the tree today, so they stay inline. The strategy (peel two induced
  -- topologies, then reduce through the embedding) is direct, not circular.
  -- Continuity of ψ = wholeLayerZeroLift : wholeCyclesTopology → invariantsTopology.
  -- Conjugation hypothesis for the layer inclusion `A^{π⁻¹⊤} → A^V` (σ = 1).
  have hincl_cond : ∀ v : G, v ∈ V.toOpenSubgroup →
      (1 : G)⁻¹ * v * (1 : G) ∈ preimSub V (⊤ : OpenSubgroup (G ⧸ V.toSubgroup)) :=
    fun v _ => by rw [mem_preimSub]; exact Subgroup.mem_top _
  let tT : TopologicalSpace (invSub A (preimSub V (⊤ : OpenSubgroup (G ⧸ V.toSubgroup)))) :=
    hlc.topology (preimSub V ⊤)
  let tV : TopologicalSpace (invSub A V.toOpenSubgroup) := hlc.topology V.toOpenSubgroup
  let tZ : TopologicalSpace ↥(wholeLayerCycles A V 0) := wholeCyclesTopology hlc V 0
  let tX0 : TopologicalSpace ((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).X 0) :=
    wholeTermTopology hlc V 0
  -- The layer inclusion `A^{π⁻¹⊤} ↪ A^V`, the action map of `σ = 1`.
  set incl : invSub A (preimSub V (⊤ : OpenSubgroup (G ⧸ V.toSubgroup))) →ₗ[k]
      invSub A V.toOpenSubgroup := sigmaMap A (1 : G) hincl_cond with hincl_def
  have hincl_cont : @Continuous _ _ tT tV incl :=
    hlc.continuous_sigmaMap _ _ (1 : G) hincl_cond
  have hincl_inj : Function.Injective incl := by
    intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    simpa [hincl_def, sigmaMap_apply] using this
  have := hlc.compactSpace (preimSub V (⊤ : OpenSubgroup (G ⧸ V.toSubgroup)))
  have := hlc.t2Space V.toOpenSubgroup
  have hincl_emb : @Topology.IsEmbedding _ _ tT tV incl :=
    (hincl_cont.isClosedEmbedding hincl_inj).isEmbedding
  -- Evaluation at `default`, continuous into the `A^V` layer topology.
  have heval : @Continuous _ _ (wholeCyclesTopology hlc V 0) tV
      (fun z : ↥(wholeLayerCycles A V 0) =>
        (z.val default : ↥(Rep.quotientToInvariants A V.toSubgroup))) := by
    have h1 : @Continuous _ _ (wholeCyclesTopology hlc V 0) (wholeTermTopology hlc V 0)
        (Subtype.val :
          ↥(wholeLayerCycles A V 0) → (tateComplex
              (Rep.quotientToInvariants A V.toSubgroup)).X 0) :=
      continuous_induced_dom
    have h2 : @Continuous _ _ (wholeTermTopology hlc V 0) tV
        (fun f : (tateComplex (Rep.quotientToInvariants A V.toSubgroup)).X 0 =>
          (f default : ↥(Rep.quotientToInvariants A V.toSubgroup))) :=
      @continuous_apply (Fin 0 → (G ⧸ V.toSubgroup))
        (fun _ => ↥(Rep.quotientToInvariants A V.toSubgroup))
        (fun _ => hlc.topology V.toOpenSubgroup) default
    exact h2.comp h1
  -- Peel the target `invariantsTopology` twice down to `hlc.topology (π⁻¹⊤)`.
  refine continuous_induced_rng.mpr ?_
  rw [interLevelCompact_topology]
  refine continuous_induced_rng.mpr ?_
  -- Reduce continuity into `A^{π⁻¹⊤}` to continuity into `A^V` via the embedding.
  rw [hincl_emb.continuous_iff]
  -- The composite agrees on the nose with `z ↦ z.val default` (up to `A.ρ 1 = id`).
  refine heval.congr (fun z => ?_)
  apply Subtype.ext
  rw [Function.comp_apply, hincl_def, sigmaMap_apply, Function.comp_apply,
    layerEquiv_apply_coe, Function.comp_apply, invariantsEquivTop, LinearEquiv.coe_ofEq_apply,
    wholeLayerZeroLift_coe]
  rw [map_one, Module.End.one_apply]
  -- `cochainsIso₀ = funUnique`, so its value at `z.val` is `z.val default`.
  simp only [groupCohomology.cochainsIso₀, LinearEquiv.toModuleIso_hom,
    ModuleCat.hom_ofHom, LinearEquiv.coe_coe, LinearEquiv.funUnique_apply, Function.eval]
  exact congrArg (fun w => ((z.val w : ↥(Rep.quotientToInvariants A V.toSubgroup)) : A))
    (Subsingleton.elim (α := Fin 0 → G ⧸ V.toSubgroup) _ _)

set_option backward.isDefEq.respectTransparency false in
/-- **Algebraic descent of the source-side cocycle lift**: on the homology quotient
`Z⁰/B⁰ ≅ Ĥ⁰(G⧸V, A^V)`, the presentation iso `tateCohomologyZeroIso` agrees with the
norm-quotient projection of `wholeLayerZeroLift`. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (ii) deg 0
theorem tateCohomologyZeroIso_hom_wholeLayerHomologyEquiv_symm_mk
    (z : ↥(wholeLayerCycles A V 0)) :
    ⇑(tateCohomologyZeroIso (Rep.quotientToInvariants A V.toSubgroup)).hom
        ((wholeLayerHomologyEquiv A V 0).symm (Submodule.Quotient.mk z))
      = (normSubmodule (Rep.quotientToInvariants A V.toSubgroup)).mkQ
          (wholeLayerZeroLift A V z) := by
  -- Length (~65 lines): extracted (with `continuous_wholeLayerZeroLift`) from the
  -- 125-line proof of `exists_continuous_wholeLayerZeroLift`; the `Z/B` step is the
  -- separate lemma `moduleCatHomologyIso_hom_homologyMap_mkQ''` and the morphism-level
  -- unfolding of `tateCohomologyZeroIso` is the API lemma `tateCohomologyZeroIso_hom`
  -- (TateCohomologyZero). What remains is naming the chain map `δ`, its middle
  -- component, and the element-level assembly. The marker stays (re-tested): `hbig`'s
  -- `ModuleCat.comp_apply` only matches once Mathlib's `moduleCatLeftHomologyData` /
  -- `homologyFunctor` objects unfold. Strategy direct, not circular.
  -- Reduce the abstract homology equiv to the concrete `moduleCatHomologyIso.inv`.
  have hx : (wholeLayerHomologyEquiv A V 0).symm (Submodule.Quotient.mk z)
      = (ShortComplex.moduleCatHomologyIso (wholeLayerSc A V 0)).inv.hom
          (Submodule.Quotient.mk z) := rfl
  -- The combined chain map `δ = isoSc'.hom ≫ tateComplexScZeroIso.hom`.
  set δ : (tateComplex (Rep.quotientToInvariants A V.toSubgroup)).sc 0 ⟶
      normShortComplexZero (Rep.quotientToInvariants A V.toSubgroup) :=
    ((tateComplex (Rep.quotientToInvariants A V.toSubgroup)).isoSc' (-1) 0 1 (by simp)
        (by simp)).hom ≫
      (tateComplexScZeroIso (Rep.quotientToInvariants A V.toSubgroup)).hom with hδ
  -- `δ.τ₂` is `cochainsIso₀` (the `isoSc'` middle component is the identity).
  have hδτ₂ : δ.τ₂.hom z.val
      = (groupCohomology.cochainsIso₀
          (Rep.quotientToInvariants A V.toSubgroup)).hom.hom z.val := by
    rw [hδ]
    simp only [ShortComplex.comp_τ₂, tateComplexScZeroIso, ModuleCat.hom_comp,
      LinearMap.comp_apply]
    rfl
  -- Cocycle membership.
  have hz : δ.τ₂.hom z.val
      ∈ LinearMap.ker (normShortComplexZero (Rep.quotientToInvariants A V.toSubgroup)).g.hom := by
    rw [hδτ₂]
    exact wholeLayerZero_cochainsIso₀_mem A V z
  -- Concrete `Z⁰/B⁰` homology-map identity for the combined chain map `δ`.
  have key := moduleCatHomologyIso_hom_homologyMap_mkQ'' δ z hz
  -- Morphism-level unfolding of the presentation iso (`tateCohomologyZeroIso_hom`).
  have hmor : (tateCohomologyZeroIso (Rep.quotientToInvariants A V.toSubgroup)).hom
      = ShortComplex.homologyMap δ ≫
        ((normShortComplexZero
            (Rep.quotientToInvariants A V.toSubgroup)).moduleCatHomologyIso.hom ≫
          (Submodule.Quotient.equiv _ _
            (LinearEquiv.ofEq _ _
              (invariants_eq_ker_d₀₁ (Rep.quotientToInvariants A V.toSubgroup)))
            (normSubmodule_map_ofEq
                (Rep.quotientToInvariants A V.toSubgroup))).symm.toModuleIso.hom) := by
    rw [hδ, tateCohomologyZeroIso_hom]
  -- The invariants-level equality `e.symm ⟨δ.τ₂ z⟩ = ψ z`.
  have hlift : (LinearEquiv.ofEq _ _
        (invariants_eq_ker_d₀₁ (Rep.quotientToInvariants A V.toSubgroup))).symm
          ⟨δ.τ₂.hom z.val, hz⟩
      = wholeLayerZeroLift A V z := by
    apply Subtype.ext
    rw [LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply, wholeLayerZeroLift_coe]
    exact hδτ₂
  -- Assemble: unfold the presentation iso, apply `key`, then the quotient equiv.
  have hbig : ⇑(tateCohomologyZeroIso (Rep.quotientToInvariants A V.toSubgroup)).hom
        ((ShortComplex.moduleCatHomologyIso (wholeLayerSc A V 0)).inv.hom
          (Submodule.Quotient.mk z))
      = ⇑(Submodule.Quotient.equiv _ _
            (LinearEquiv.ofEq _ _
              (invariants_eq_ker_d₀₁ (Rep.quotientToInvariants A V.toSubgroup)))
            (normSubmodule_map_ofEq
                (Rep.quotientToInvariants A V.toSubgroup))).symm.toModuleIso.hom
          (Submodule.Quotient.mk
            (⟨δ.τ₂.hom z.val, hz⟩ :
              LinearMap.ker (normShortComplexZero
                  (Rep.quotientToInvariants A V.toSubgroup)).g.hom)) := by
    rw [hmor, ModuleCat.comp_apply, ModuleCat.comp_apply]
    exact congrArg _ key
  rw [hx, hbig]
  exact congrArg _ hlift

/-- **Cocycle-level lift of the degree-`0` presentation iso** (`cf:universal-norms-lc`,
deg `0`), source side. There is a map `ψ` from the whole-layer cocycles
`Z⁰ = wholeLayerCycles A V 0` (a submodule of the degree-`0` Tate term) to the
invariants `(A^V)^{G/V}`, continuous for `wholeCyclesTopology` → `invariantsTopology`,
whose induced map on the homology quotient `Z⁰/B⁰ ≅ Ĥ⁰(G⧸V, A^V)` agrees, after
the presentation iso `tateCohomologyZeroIso`, with the norm-quotient projection
`mkQ : (A^V)^{G/V} → (A^V)^{G/V} / N`.

This packages the genuine content of the source-side identification (a concrete
continuous cocycle map plus its algebraic descent through the homology model),
separated from the topology-transport plumbing discharged in
`continuous_tateCohomologyZeroIso_hom_wholeLayer`. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (ii) deg 0
theorem exists_continuous_wholeLayerZeroLift (hlc : IsLevelCompact A) :
    ∃ ψ : ↥(wholeLayerCycles A V 0) → (Rep.quotientToInvariants A V.toSubgroup).ρ.invariants,
      (@Continuous _ _ (wholeCyclesTopology hlc V 0)
        (invariantsTopology (interLevelCompact A V hlc)) ψ) ∧
      (∀ z : ↥(wholeLayerCycles A V 0),
        ⇑(tateCohomologyZeroIso (Rep.quotientToInvariants A V.toSubgroup)).hom
            ((wholeLayerHomologyEquiv A V 0).symm (Submodule.Quotient.mk z))
          = (normSubmodule (Rep.quotientToInvariants A V.toSubgroup)).mkQ (ψ z)) :=
  ⟨wholeLayerZeroLift A V, continuous_wholeLayerZeroLift A V hlc,
    tateCohomologyZeroIso_hom_wholeLayerHomologyEquiv_symm_mk A V⟩

-- `U` is part of the `port-source` statement but the proof does not use it (rule 5).
set_option linter.unusedVariables false in
/-- **Degree-`0` presentation continuity, source side** (`cf:universal-norms-lc`,
deg `0`). The `tateCohomologyZeroIso (Rep.quotientToInvariants A V)` presentation iso
`Ĥ⁰(G⧸V, A^V) ≅ A^V-invariants / N` is continuous from the source whole-layer
topology `wholeLayerTopology hlc V 0` to the invariants-quotient topology
(coinduced from `invariantsTopology (interLevelCompact A V hlc)`). This is the
topological identification between the `Z/B` homology model of the whole-layer
topology and the universal-norm quotient presentation at degree `0`. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (ii) deg 0
theorem continuous_tateCohomologyZeroIso_hom_wholeLayer (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (wholeLayerTopology hlc V 0)
      (TopologicalSpace.coinduced
        ⇑(normSubmodule (Rep.quotientToInvariants A V.toSubgroup)).mkQ
        (invariantsTopology (interLevelCompact A V hlc)))
      ⇑(tateCohomologyZeroIso (Rep.quotientToInvariants A V.toSubgroup)).hom := by
  obtain ⟨ψ, hψc, hdesc⟩ := exists_continuous_wholeLayerZeroLift A V hlc
  let tL : TopologicalSpace
      ((_root_.tateCohomologyFunctor 0).obj (Rep.quotientToInvariants A V.toSubgroup)) :=
    wholeLayerTopology hlc V 0
  let tQ : TopologicalSpace (wholeLayerQuot A V 0) := wholeQuotTopology hlc V 0
  let tC : TopologicalSpace ↥(wholeLayerCycles A V 0) := wholeCyclesTopology hlc V 0
  let tI : TopologicalSpace ((Rep.quotientToInvariants A V.toSubgroup).ρ.invariants) :=
    invariantsTopology (interLevelCompact A V hlc)
  let tT : TopologicalSpace
      ((Rep.quotientToInvariants A V.toSubgroup).ρ.invariants ⧸ normSubmodule
          (Rep.quotientToInvariants A V.toSubgroup)) :=
    TopologicalSpace.coinduced ⇑(normSubmodule (Rep.quotientToInvariants A V.toSubgroup)).mkQ
      (invariantsTopology (interLevelCompact A V hlc))
  -- `mkQ` into the coinduced presentation quotient is continuous.
  have hmkI : @Continuous _ _ tI tT ⇑(normSubmodule
      (Rep.quotientToInvariants A V.toSubgroup)).mkQ :=
    continuous_coinduced_rng
  have key : @Continuous _ _ tC tT
      (fun z => (normSubmodule (Rep.quotientToInvariants A V.toSubgroup)).mkQ (ψ z)) :=
    hmkI.comp hψc
  -- Descend across the homology quotient `Z⁰/B⁰` via the quotient universal property.
  have hφq : @Continuous _ _ tQ tT
      (fun q => ⇑(tateCohomologyZeroIso (Rep.quotientToInvariants A V.toSubgroup)).hom
        ((wholeLayerHomologyEquiv A V 0).symm q)) := by
    refine ((wholeLayerBoundaries A V 0).isQuotientMap_mkQ).continuous_iff.mpr
      (key.congr (fun z => ?_))
    simp only [Submodule.mkQ_apply]
    exact (hdesc z).symm
  -- Transport across the homology-model add-equivalence (inducing by `rfl`).
  have heV : @Continuous _ _ tL tQ ⇑(wholeLayerHomologyEquiv A V 0) :=
    (Equiv.toHomeomorphOfIsInducing (wholeLayerHomologyEquiv A V 0).toEquiv ⟨rfl⟩).continuous
  have hcomp : @Continuous _ _ tL tT
      (fun x => (fun q => ⇑(tateCohomologyZeroIso (Rep.quotientToInvariants A V.toSubgroup)).hom
        ((wholeLayerHomologyEquiv A V 0).symm q)) (wholeLayerHomologyEquiv A V 0 x)) :=
    hφq.comp heV
  refine hcomp.congr (fun x => ?_)
  simp only [AddEquiv.symm_apply_apply]

/-- **Degree-`0` presentation continuity, target side, hom direction**
(`cf:universal-norms-lc`, deg `0`). The `tateCohomologyZeroIso B` presentation iso
`Ĥ⁰(G⧸V ⧸ (U/V), (A^V)^{U/V}) ≅ B-invariants / N` for the intermediate finite
group `G ⧸ V` (coefficient `interLevelCompact A V hlc`, open normal subgroup
`quotOfQuotONS V U`,
`B = Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuotONS V U)`) is
continuous from the target intermediate layer topology `interLayerTopology A V U
hlc 0` to the intermediate invariants-quotient topology (coinduced from
`invariantsTopology (interLevelCompact (Rep.quotientToInvariants A V) (quotOfQuotONS V U) ...)`).
This is the intermediate-group analogue of
`continuous_tateCohomologyZeroIso_hom_wholeLayer`; it is the forward direction
feeding the compact→T2 homeomorphism inversion used to obtain the target-side
inverse continuity. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (ii) deg 0
theorem continuous_tateCohomologyZeroIso_hom_interLayer (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _
      (interLayerTopology A V U hlc 0)
      (TopologicalSpace.coinduced
        ⇑(normSubmodule (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U).toSubgroup)).mkQ
        (invariantsTopology (interLevelCompact (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U) (interLevelCompact A V hlc))))
      ⇑(tateCohomologyZeroIso (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U).toSubgroup)).hom :=
  -- `interLayerTopology A V U hlc 0` is *definitionally*
  -- `wholeLayerTopology (interLevelCompact A V hlc) (quotOfQuotONS V U) 0`, and
  -- the intermediate finite group `G ⧸ V` with level-compact coefficient
  -- `interLevelCompact A V hlc` and open normal subgroup `quotOfQuotONS V U` is
  -- exactly the setting of the already-proved top-level lemma. Instantiating it
  -- there yields this statement verbatim (the whole-layer lemma's extra
  -- `OpenNormalSubgroup` argument is unused in that statement).
  continuous_tateCohomologyZeroIso_hom_wholeLayer
    (A := Rep.quotientToInvariants A V.toSubgroup) (V := quotOfQuotONS V U)
    (interLevelCompact A V hlc) (quotOfQuotONS V U)

/-- **Hausdorffness of the intermediate invariants-quotient presentation
topology** (`cf:universal-norms-lc`, deg `0`). The quotient topology on the
universal-norm presentation `B-invariants / N` (coinduced from the
invariants topology by `mkQ`, for the intermediate finite group `G ⧸ V` with
coefficient `interLevelCompact A V hlc` and open normal subgroup
`quotOfQuotONS V U`) is Hausdorff. It is the quotient of the compact-Hausdorff
topological add group `invariantsTopology (interLevelCompact (Rep.quotientToInvariants A V)
(quotOfQuotONS V U) ...)` by the closed subgroup `normSubmodule B`, hence
Hausdorff. Needed as the T2 target for the compact→T2 homeomorphism inversion of
`continuous_tateCohomologyZeroIso_hom_interLayer`. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (ii) deg 0
theorem interLayerInvariantsQuot_t2Space (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @T2Space _
      (TopologicalSpace.coinduced
        ⇑(normSubmodule (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U).toSubgroup)).mkQ
        (invariantsTopology (interLevelCompact (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U) (interLevelCompact A V hlc)))) := by
  -- Length (~65 lines): necessary — compact→T2 inversion of the coefficient identity,
  -- then closedness of `normSubmodule B` as a preimage, then the closed-quotient T2
  -- criterion, each on local non-instance topologies. The preimage identity `hpre` is
  -- the generic Mathlib route (`normSubmodule_map_eq` + `Submodule.comap_coe` +
  -- `Submodule.comap_map_eq_of_injective`); the rest is this module's specific
  -- transport. Strategy direct, not circular.
  -- Abbreviations: `A'` the `G⧸V`-layer coefficient, `P = U/V`, `hlcB` the
  -- transferred level-compact structure on `B = (A')^P`.
  set A' : Rep k (G ⧸ V.toSubgroup) := Rep.quotientToInvariants A V.toSubgroup with hA'
  set hlc' : IsLevelCompact A' := interLevelCompact A V hlc with hhlc'
  set P : OpenNormalSubgroup (G ⧸ V.toSubgroup) := quotOfQuotONS V U with hP
  set hlcB : IsLevelCompact (Rep.quotientToInvariants A' P.toSubgroup) :=
    interLevelCompact A' P hlc'
    with hhlcB
  let tA' : TopologicalSpace (invariants A'.ρ) := invariantsTopology hlc'
  let tB : TopologicalSpace (invariants (Rep.quotientToInvariants A' P.toSubgroup).ρ) :=
    invariantsTopology hlcB
  have hcompA' : @CompactSpace _ tA' := invariants_compactSpace hlc'
  have hT2B : @T2Space _ tB := invariants_t2Space hlcB
  have hAGB : @IsTopologicalAddGroup _ tB _ := invariants_topologicalAddGroup hlcB
  have : P.toSubgroup.Normal := P.isNormal'
  -- Continuity of the coefficient identity `A'^{G/V} → (A'^P)^{(G/V)/P}`.
  have hincl : @Continuous _ _ tA' tB ⇑(invariantsInclToFixed A' P.toSubgroup) :=
    continuous_invariantsInclToFixed hlc' P
  -- The identity inclusion is the underlying equivalence of
  -- `invariantsOfInvariantsEquiv`, so it is a continuous bijection from the
  -- compact `A'^{G/V}` to the Hausdorff `(A'^P)^{(G/V)/P}`, hence a homeomorphism.
  let e : invariants A'.ρ ≃ invariants (Rep.quotientToInvariants A' P.toSubgroup).ρ :=
    (invariantsOfInvariantsEquiv A' P.toSubgroup).symm.toEquiv
  have hfun : ⇑e = ⇑(invariantsInclToFixed A' P.toSubgroup) := by
    funext x
    simp only [e, LinearEquiv.coe_toEquiv]
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [invariantsOfInvariantsEquiv_apply_coe]
    rfl
  have hcont_e : @Continuous _ _ tA' tB ⇑e :=
    hincl.congr (fun x => (congrFun hfun x).symm)
  let homeo : @Homeomorph _ _ tA' tB := hcont_e.homeoOfEquivCompactToT2
  -- The inverse `invariantsOfInvariantsEquiv : B-invariants → A'-invariants` is
  -- therefore continuous.
  have hE : @Continuous _ _ tB tA'
      ⇑(invariantsOfInvariantsEquiv A' P.toSubgroup) := homeo.symm.continuous
  -- The denominator `N_{(G/V)/P}(A')^P ∩ (A')^{G/V}` is closed in `A'^{G/V}`.
  have hRHSclosed : @IsClosed _ tA'
      (SetLike.coe ((normImage A' P).comap (invariants A'.ρ).subtype)) :=
    tateZeroDenom_isClosed hlc' P
  -- `normSubmodule B` is the `E`-preimage of that closed denominator
  -- (`normSubmodule_map_eq`, with `E = invariantsOfInvariantsEquiv` a bijection),
  -- hence closed in `B`-invariants by continuity of `E`.
  have hpre : SetLike.coe (normSubmodule (Rep.quotientToInvariants A' P.toSubgroup))
      = ⇑(invariantsOfInvariantsEquiv A' P.toSubgroup) ⁻¹'
          (SetLike.coe ((normImage A' P).comap (invariants A'.ρ).subtype)) := by
    rw [← normSubmodule_map_eq, ← LinearEquiv.coe_coe, ← Submodule.comap_coe,
      Submodule.comap_map_eq_of_injective (invariantsOfInvariantsEquiv A' P.toSubgroup).injective]
  have hclosed : @IsClosed _ tB
      (SetLike.coe (normSubmodule (Rep.quotientToInvariants A' P.toSubgroup))) := by
    rw [hpre]; exact hRHSclosed.preimage hE
  -- Quotient of the compact-Hausdorff topological add group by the closed
  -- submodule `normSubmodule B` is `T3`, hence `T2`.
  have h3 := @Submodule.t3_quotient_of_isClosed k
      (invariants (Rep.quotientToInvariants A' P.toSubgroup).ρ) _ _ _ tB
      (normSubmodule (Rep.quotientToInvariants A' P.toSubgroup)) _ hclosed
  exact @T25Space.t2Space _ _ (@T3Space.t25Space _ _ h3)

/-- **Degree-`0` presentation continuity, target side** (`cf:universal-norms-lc`,
deg `0`). The inverse presentation iso
`tateCohomologyZeroIso (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuotONS V
U))).inv`
is continuous from the intermediate invariants-quotient topology (coinduced from
`invariantsTopology (interLevelCompact (Rep.quotientToInvariants A V) (quotOfQuotONS V U) ...)`)
to the target intermediate layer topology `interLayerTopology A V U hlc 0`. This
is the target-side topological identification between the universal-norm quotient
presentation and the `Z/B` homology model of the intermediate whole-layer
topology.

Proof (machine-checked reduction, compact→T2 homeomorphism trick): the forward
presentation iso `hom` is a continuous bijection
(`continuous_tateCohomologyZeroIso_hom_interLayer`) from the compact source
`interLayerTopology A V U hlc 0` (`interLayerTopology_compactSpace`) to the
Hausdorff invariants-quotient target (`interLayerInvariantsQuot_t2Space`); by
`Continuous.homeoOfEquivCompactToT2` it is a homeomorphism, whose inverse — the
underlying map of `hom.symm = .inv` — is therefore continuous. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (ii) deg 0
theorem continuous_tateCohomologyZeroIso_inv_interLayer (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _
      (TopologicalSpace.coinduced
        ⇑(normSubmodule (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U).toSubgroup)).mkQ
        (invariantsTopology (interLevelCompact (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U) (interLevelCompact A V hlc))))
      (interLayerTopology A V U hlc 0)
      ⇑(tateCohomologyZeroIso (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U).toSubgroup)).inv := by
  set B := Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
    (quotOfQuotONS V U).toSubgroup with hB
  let tX : TopologicalSpace ((_root_.tateCohomologyFunctor 0).obj B) :=
    interLayerTopology A V U hlc 0
  let tY : TopologicalSpace (B.ρ.invariants ⧸ normSubmodule B) :=
    TopologicalSpace.coinduced ⇑(normSubmodule B).mkQ
      (invariantsTopology (interLevelCompact (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U) (interLevelCompact A V hlc)))
  have hcompact : @CompactSpace _ tX := interLayerTopology_compactSpace A V U hlc 0
  have hT2 : @T2Space _ tY := interLayerInvariantsQuot_t2Space A V hlc U
  have hhom : @Continuous _ _ tX tY ⇑(tateCohomologyZeroIso B).hom :=
    continuous_tateCohomologyZeroIso_hom_interLayer A V hlc U
  -- Underlying function equiv of the presentation iso: `hom` with inverse `inv`.
  let e : ((_root_.tateCohomologyFunctor 0).obj B) ≃ (B.ρ.invariants ⧸ normSubmodule B) :=
    { toFun := ⇑(tateCohomologyZeroIso B).hom
      invFun := ⇑(tateCohomologyZeroIso B).inv
      left_inv := fun x => by
        rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
      right_inv := fun x => by
        rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply] }
  -- Continuous bijection compact → T2 is a homeomorphism; its symm is continuous.
  exact @Continuous.continuous_symm_of_equiv_compact_to_t2 _ _ tX tY hcompact hT2 e hhom

/-- **Degree-`0` deflation transition continuity (layer topologies).**

Continuity of the underlying map of the degree-`0` deflation
`deflationTateZero (Rep.quotientToInvariants A V) (quotOfQuotONS V U)` for the source whole-layer
topology `wholeLayerTopology hlc V 0` on `Ĥ⁰(G ⧸ V, A^V)` and the target
intermediate layer topology `interLayerTopology A V U hlc 0`.

Proof (machine-checked reduction): by `deflationTateZero_eq` the underlying map
factors as `isoV.hom ≫ mapQ(invariantsInclToFixed) ≫ isoU.inv`. Compose the three
continuity ingredients across the invariants-quotient presentation topology:
the source presentation continuity `continuous_tateCohomologyZeroIso_hom_wholeLayer`,
the norm-quotient descent `continuous_deflationCoeffMapQ`, and the target
presentation continuity `continuous_tateCohomologyZeroIso_inv_interLayer`. -/
-- blueprint.tex cf:universal-norms-lc (7268–7302); profinite-cohom:deflation (ii) deg 0
theorem interLayerTopology_continuous_deflationTateZero (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (wholeLayerTopology hlc V 0) (interLayerTopology A V U hlc 0)
      ⇑(deflationTateZero (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuotONS V U)).hom := by
  let tS : TopologicalSpace
      ((_root_.tateCohomologyFunctor 0).obj (Rep.quotientToInvariants A V.toSubgroup)) :=
    wholeLayerTopology hlc V 0
  let tMV : TopologicalSpace
      ((Rep.quotientToInvariants A V.toSubgroup).ρ.invariants ⧸ normSubmodule
          (Rep.quotientToInvariants A V.toSubgroup)) :=
    TopologicalSpace.coinduced ⇑(normSubmodule (Rep.quotientToInvariants A V.toSubgroup)).mkQ
      (invariantsTopology (interLevelCompact A V hlc))
  let tMU : TopologicalSpace
      ((Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U).toSubgroup).ρ.invariants ⧸
        normSubmodule (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuotONS V U).toSubgroup)) :=
    TopologicalSpace.coinduced
      ⇑(normSubmodule (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U).toSubgroup)).mkQ
      (invariantsTopology (interLevelCompact (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuotONS V U) (interLevelCompact A V hlc)))
  let tT : TopologicalSpace ((_root_.tateCohomologyFunctor 0).obj
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuotONS V U).toSubgroup)) :=
    interLayerTopology A V U hlc 0
  have h1 := continuous_tateCohomologyZeroIso_hom_wholeLayer (A := A) (V := V) hlc U
  have h2 := continuous_deflationCoeffMapQ (interLevelCompact A V hlc) (quotOfQuotONS V U)
  have h3 := continuous_tateCohomologyZeroIso_inv_interLayer (A := A) (V := V) hlc U
  refine (h3.comp (h2.comp h1)).congr (fun x => ?_)
  rw [deflationTateZero_eq]
  rfl


section SigmaMapOneEmbedding

variable {A : Rep k G}

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **The layer inclusion `A^P ↪ A^V` is an embedding** for the level-compact layer
topologies: realised as the action map `sigmaMap A 1` (`V ⊆ P`), it is a continuous injection
from the compact layer `A^P` into the Hausdorff layer `A^V`, hence a closed embedding.
Extracted from the degree-`(-1)`/`(≤ -2)` continuity lemmas of `DeflationTermCompactNeg` /
`DeflationTermCompactNegOne`, which reduce continuity into `A^P` along it. -/
theorem IsLevelCompact.isEmbedding_sigmaMap_one (hlc : IsLevelCompact A)
    (P V : OpenSubgroup G) (hVP : ∀ v : G, v ∈ V → (1 : G)⁻¹ * v * (1 : G) ∈ P) :
    @Topology.IsEmbedding _ _ (hlc.topology P) (hlc.topology V) (sigmaMap A (1 : G) hVP) := by
  let tP : TopologicalSpace (invSub A P) := hlc.topology P
  let tV : TopologicalSpace (invSub A V) := hlc.topology V
  have : CompactSpace (invSub A P) := hlc.compactSpace P
  have : T2Space (invSub A V) := hlc.t2Space V
  have hinj : Function.Injective (sigmaMap A (1 : G) hVP) := fun x y hxy => Subtype.ext <| by
    simpa only [sigmaMap_apply, map_one, Module.End.one_apply] using congrArg Subtype.val hxy
  exact ((hlc.continuous_sigmaMap P V (1 : G) hVP).isClosedEmbedding hinj).isEmbedding

end SigmaMapOneEmbedding

end CFT.ClassFormations
