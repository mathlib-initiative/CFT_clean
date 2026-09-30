/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import CFT.ClassFormations.UniversalNorms

/-!
# Part 9: The compact Hausdorff topology on `C^G` and closedness of the norm layers

This module equips the group of `G`-invariants `C^G = invariants A.ρ` of a
level-compact discrete `G`-module with the compact Hausdorff topological
additive-group structure it inherits from the top level-compact layer
`C^⊤`, and records that each finite-layer norm denominator `N_{G/U}C^U`, pulled
back to `C^G`, is a closed subset.  This is the topological infrastructure of the
König/Cantor step of `\label{cf:universal-norms-lc}` (i).

## Main definitions and results

* `CFT.ClassFormations.invariants_eq_invSub_top` — `C^G = C^⊤`.
* `CFT.ClassFormations.invariantsTopology` — the transported compact Hausdorff
  topology on `C^G`, with `invariants_compactSpace`, `invariants_t2Space`,
  `invariants_topologicalAddGroup` exporting the transferred instances.
* `CFT.ClassFormations.tateZeroDenom_isClosed` — the denominator `N_{G/U}C^U`,
  pulled back to `C^G`, is closed.

These are faithful: they only equip the blueprint's `C^G` with the topology the
level-compact hypothesis already provides on each layer, and record closedness of
the denominator, a genuine premise of the blueprint's compactness argument.
-/

open Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The carrier of `C^G` equals the top level-compact layer `C^⊤`: an element is
`G`-invariant iff it is fixed by every element of the top open subgroup. -/
-- blueprint.tex cf:universal-norms-lc (the invariants `C^G = C^⊤`)
theorem invariants_eq_invSub_top (A : Rep k G) :
    invariants A.ρ = invSub A (⊤ : OpenSubgroup G) := by
  ext a
  rw [mem_invariants, mem_invSub]
  exact ⟨fun h u => h u, fun h g => h ⟨g, trivial⟩⟩

/-- The linear equivalence `C^G ≃ₗ C^⊤` induced by `invariants_eq_invSub_top`. -/
@[implicit_reducible]
noncomputable def invariantsEquivTop (A : Rep k G) :
    invariants A.ρ ≃ₗ[k] invSub A (⊤ : OpenSubgroup G) :=
  LinearEquiv.ofEq _ _ (invariants_eq_invSub_top A)

/-- The compact Hausdorff topological additive-group topology on `C^G`,
transported along `invariantsEquivTop` from the top layer `C^⊤`. -/
-- blueprint.tex cf:universal-norms-lc (the compact topology on `C^G`)
@[instance_reducible]
noncomputable def invariantsTopology {A : Rep k G} (hlc : IsLevelCompact A) :
    TopologicalSpace (invariants A.ρ) :=
  TopologicalSpace.induced (invariantsEquivTop A) (hlc.topology ⊤)

/-- `invariantsEquivTop` is a homeomorphism between `C^G` (with `invariantsTopology`)
and `C^⊤` (with its level-compact topology). -/
@[implicit_reducible]
noncomputable def invariantsHomeomorph {A : Rep k G} (hlc : IsLevelCompact A) :
    @Homeomorph (invariants A.ρ) (invSub A (⊤ : OpenSubgroup G))
      (invariantsTopology hlc) (hlc.topology ⊤) := by
  letI := invariantsTopology hlc
  letI := hlc.topology ⊤
  exact (invariantsEquivTop A).toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- `C^G` is compact. -/
theorem invariants_compactSpace {A : Rep k G} (hlc : IsLevelCompact A) :
    @CompactSpace _ (invariantsTopology hlc) := by
  let := invariantsTopology hlc
  let := hlc.topology ⊤
  have := hlc.compactSpace ⊤
  exact (invariantsHomeomorph hlc).symm.compactSpace

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- `C^G` is Hausdorff. -/
theorem invariants_t2Space {A : Rep k G} (hlc : IsLevelCompact A) :
    @T2Space _ (invariantsTopology hlc) := by
  let := invariantsTopology hlc
  let := hlc.topology ⊤
  have := hlc.t2Space ⊤
  exact (invariantsHomeomorph hlc).isEmbedding.t2Space

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- `C^G` is a topological additive group. -/
theorem invariants_topologicalAddGroup {A : Rep k G} (hlc : IsLevelCompact A) :
    @IsTopologicalAddGroup _ (invariantsTopology hlc) _ := by
  let := hlc.topology ⊤
  have := hlc.topologicalAddGroup ⊤
  exact isTopologicalAddGroup_induced (invariantsEquivTop A)

/-- The finite-layer norm packaged as a linear map into the **top layer**
`C^⊤ = C^G`: `a ↦ N_{G/U} a`.  Its value is `G`-invariant
(`Representation.self_norm_apply`), so it lands in `C^⊤`.  This factors the norm
`N_{G/U} : C^U → C^G` through the level-compact top layer, giving access to the
`hlc.topology ⊤` used to transport `invariantsTopology`. -/
-- blueprint.tex cf:universal-norms-lc (the norm `N_{G/U} : C^U → C^⊤`)
@[implicit_reducible]
noncomputable def layerNormToTop {A : Rep k G} (U : OpenNormalSubgroup G) :
    Rep.quotientToInvariants A U.toSubgroup →ₗ[k] invSub A (⊤ : OpenSubgroup G) where
  toFun a := ⟨(layerNorm A U a : A), fun u => by
    have h := congrArg (Subtype.val)
      (Representation.self_norm_apply (Rep.quotientToInvariants A U.toSubgroup).ρ (u : G) a)
    exact h⟩
  map_add' a b := by apply Subtype.ext; simp
  map_smul' m a := by apply Subtype.ext; simp

@[simp]
theorem layerNormToTop_coe {A : Rep k G} (U : OpenNormalSubgroup G)
    (a : Rep.quotientToInvariants A U.toSubgroup) :
    ((layerNormToTop (A := A) U a : invSub A (⊤ : OpenSubgroup G)) : A)
      = ((layerNorm A U a : Rep.quotientToInvariants A U.toSubgroup) : A) :=
  rfl

/-- **Continuity of the norm into the top layer** `N_{G/U} : C^U → C^⊤`, from the
level topology `hlc.topology U` to `hlc.topology ⊤`.  The inclusion
`C^⊤ ↪ C^U` (action of `1`, `sigmaMap`) is a continuous embedding, and its
composite with `layerNormToTop` is the layer norm `N_{G/U} : C^U → C^U`
(`layerNorm_continuous`), so `layerNormToTop` is continuous by
`IsEmbedding.continuous_iff`. -/
-- blueprint.tex cf:universal-norms-lc (continuity of `N_{G/U} : C^U → C^⊤`)
theorem layerNormToTop_continuous {A : Rep k G} (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (hlc.topology U.toOpenSubgroup) (hlc.topology (⊤ : OpenSubgroup G))
      (layerNormToTop (A := A) U) := by
  let tU := hlc.topology U.toOpenSubgroup
  let tT := hlc.topology (⊤ : OpenSubgroup G)
  have := hlc.compactSpace (⊤ : OpenSubgroup G)
  have := hlc.t2Space (⊤ : OpenSubgroup G)
  have := hlc.t2Space U.toOpenSubgroup
  -- the inclusion `C^⊤ → C^U` (action of `1`), a continuous embedding
  have hincl : ∀ v : G, v ∈ U.toOpenSubgroup →
      (1 : G)⁻¹ * v * 1 ∈ (⊤ : OpenSubgroup G) := fun v _ => Subgroup.mem_top _
  set incl : invSub A (⊤ : OpenSubgroup G) →ₗ[k] invSub A U.toOpenSubgroup :=
    sigmaMap A (1 : G) hincl with hincl_def
  have hincl_cont : @Continuous _ _ tT tU incl :=
    hlc.continuous_sigmaMap (⊤ : OpenSubgroup G) U.toOpenSubgroup (1 : G) hincl
  have hincl_inj : Function.Injective incl := by
    intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    rw [hincl_def, sigmaMap_apply, sigmaMap_apply, map_one, Module.End.one_apply,
      Module.End.one_apply] at this
    exact this
  have hincl_emb : @Topology.IsEmbedding _ _ tT tU incl :=
    (hincl_cont.isClosedEmbedding hincl_inj).isEmbedding
  have hcomp : (incl : invSub A (⊤ : OpenSubgroup G) → invSub A U.toOpenSubgroup)
        ∘ (layerNormToTop (A := A) U) = ⇑(layerNorm A U) := by
    funext a
    apply Subtype.ext
    simp [hincl_def, sigmaMap_apply, layerNormToTop]
  rw [hincl_emb.continuous_iff, hcomp]
  exact layerNorm_continuous hlc U

/-- **Closedness of the finite-layer denominator.** Each `N_{G/U}C^U`, pulled back
to `C^G`, is a closed subset for the compact Hausdorff topology on `C^G`.  It is
the continuous image of the compact layer `C^U` under the norm map, hence compact,
hence closed in the Hausdorff space `C^G`. -/
-- blueprint.tex cf:universal-norms-lc (i) (`N_{G/U}C^U` is closed in `C^G`)
theorem tateZeroDenom_isClosed {A : Rep k G} (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (invariantsTopology hlc)
      (SetLike.coe ((normImage A U).comap (invariants A.ρ).subtype)) := by
  let := invariantsTopology hlc
  let tU := hlc.topology U.toOpenSubgroup
  let tT := hlc.topology (⊤ : OpenSubgroup G)
  have := invariants_t2Space hlc
  have := hlc.compactSpace U.toOpenSubgroup
  have := hlc.compactSpace (⊤ : OpenSubgroup G)
  have := hlc.t2Space U.toOpenSubgroup
  -- the inclusion `C^⊤ → C^U` (action of `1`), a continuous embedding
  have hincl : ∀ v : G, v ∈ U.toOpenSubgroup →
      (1 : G)⁻¹ * v * 1 ∈ (⊤ : OpenSubgroup G) := fun v _ => Subgroup.mem_top _
  set incl : invSub A (⊤ : OpenSubgroup G) →ₗ[k] invSub A U.toOpenSubgroup :=
    sigmaMap A (1 : G) hincl with hincl_def
  have hincl_cont : @Continuous _ _ tT tU incl :=
    hlc.continuous_sigmaMap (⊤ : OpenSubgroup G) U.toOpenSubgroup (1 : G) hincl
  have hincl_inj : Function.Injective incl := by
    intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    rw [hincl_def, sigmaMap_apply, sigmaMap_apply, map_one, Module.End.one_apply,
      Module.End.one_apply] at this
    exact this
  have hincl_emb : @Topology.IsEmbedding _ _ tT tU incl :=
    (hincl_cont.isClosedEmbedding hincl_inj).isEmbedding
  -- the norm as a map `C^U → C^⊤`
  have hmem_top : ∀ a : Rep.quotientToInvariants A U.toSubgroup,
      ((layerNorm A U a : A)) ∈ invSub A (⊤ : OpenSubgroup G) := by
    intro a u
    have h := congrArg (Subtype.val)
      (Representation.self_norm_apply (Rep.quotientToInvariants A U.toSubgroup).ρ (u : G) a)
    exact h
  set normToTop : Rep.quotientToInvariants A U.toSubgroup →ₗ[k] invSub A (⊤ : OpenSubgroup G) :=
    { toFun := fun a => ⟨(layerNorm A U a : A), hmem_top a⟩
      map_add' := fun a b => by apply Subtype.ext; simp
      map_smul' := fun m a => by apply Subtype.ext; simp } with hnormToTop_def
  have hcomp : (incl : invSub A (⊤ : OpenSubgroup G) → invSub A U.toOpenSubgroup) ∘ normToTop
      = ⇑(layerNorm A U) := by
    funext a
    apply Subtype.ext
    simp [hincl_def, hnormToTop_def, sigmaMap_apply]
  have hnorm_cont : @Continuous _ _ tU tT normToTop := by
    rw [hincl_emb.continuous_iff, hcomp]
    exact layerNorm_continuous hlc U
  -- transport into `C^G` along the homeomorphism
  set Φ : Rep.quotientToInvariants A U.toSubgroup → invariants A.ρ :=
    fun a => (invariantsEquivTop A).symm (normToTop a) with hΦ_def
  have hΦ_cont : @Continuous _ _ tU (invariantsTopology hlc) Φ := by
    have hsymm := (invariantsHomeomorph hlc).symm.continuous
    exact hsymm.comp hnorm_cont
  have hΦ_val : ∀ a, ((Φ a : invariants A.ρ) : A)
      = ((layerNorm A U a : A)) := by
    intro a
    simp only [hΦ_def, invariantsEquivTop, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
    rfl
  -- `range Φ` is exactly the pulled-back denominator
  have hrange : Set.range Φ =
      SetLike.coe ((normImage A U).comap (invariants A.ρ).subtype) := by
    ext x
    simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_comap,
      Submodule.subtype_apply, normImage, Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨layerNorm A U a, ⟨a, rfl⟩, (hΦ_val a).symm⟩
    · rintro ⟨y, ⟨a, rfl⟩, hy⟩
      refine ⟨a, ?_⟩
      apply Subtype.ext
      rw [hΦ_val a]
      exact hy
  rw [← hrange]
  have hcompact : IsCompact (Set.range Φ) := isCompact_range hΦ_cont
  exact hcompact.isClosed

end CFT.ClassFormations
