/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateDeltaZeroConcrete

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CoeffFiltrationHomologyCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNResidualFixedClosed

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteTopologyLC

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.SeamCompactTie


/-!
# Part 9: the compact rep-layer seam package (`K`, `f : K →+ T`, `ρ : K →+ L`)

This module packages the existing seam machinery of
`CFT/ClassFormations/TateDeltaZeroConcrete.lean` into the two additive maps that
the abstract U₀-free finite-layer `p`-Sylow lift consumes
(`class-formations-6-5-5-4-2-1-3-1-3-2-1-2`), **without** any global trivializing
`U₀`, the layer connecting map `δ_U`, or `Module.Finite`.

Fix a level-compact SES bundle `0 → A' →ⁱ A →ʲ A'' → 0` and an open normal `U`.
Write
* `L = Ĥ¹(G/U, (A')ᵁ) = (tateCohomologyFunctor 1).obj (Rep.quotientToInvariants A' U)`;
* `T = tateProfinite A'' 0` — the profinite degree-`0` object;
* `K = seamCompactLayer j U = { a ∈ A^U : j a ∈ (A'')^G }` — the compact rep-layer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

section CompactLayer

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A' A A'' : Rep k G}

-- `port-source` boosted `Rep.hV2` here with a file-level `attribute [local instance 100000]`
-- (the `Module ℤ` diamond `AddCommGroup.toIntModule` vs `.hV2`); PORT_STANDARD.md rule 1 forbids
-- it, and since Mathlib #44219 `Rep.hV2` already outranks `AddCommGroup.toIntModule`, so the
-- boost is dead here (the module builds without it, as do the three later sections).

/-- **The compact rep-layer `K`** (deliverable 1; blueprint.tex ~7588–7642,
`\label{cf:tate-les-lc}`(iii)).  `K = { a ∈ A^U : j a ∈ (A'')^G }`, realised as the
`comap` under `a ↦ j a` of the `G`-invariants submodule `(A'')^G = invariants A''.ρ`.
As a `comap` of a submodule it is automatically a `ℤ`-submodule of the compact
layer `A^U = Rep.quotientToInvariants A U`. -/
-- blueprint.tex cf:tate-les-lc(iii) (the compact rep-layer `K = {a∈A^U : j a ∈ (A'')^G}`)
noncomputable def seamCompactLayer (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    Submodule ℤ (Rep.quotientToInvariants A (U : Subgroup G)) where
  carrier := {a | ∀ g : G, A''.ρ g (j.hom ((a : A))) = j.hom ((a : A))}
  add_mem' {a b} ha hb := by
    intro g
    rw [Submodule.coe_add, map_add, map_add, ha g, hb g]
  zero_mem' := by
    intro g
    rw [Submodule.coe_zero, map_zero, map_zero]
  smul_mem' c a ha := by
    intro g
    have hcoe :
        (((c • a : Rep.quotientToInvariants A (U : Subgroup G))) : A) = c • ((a : A)) := by
      simp
    rw [hcoe, map_zsmul, map_zsmul, ha g]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem mem_seamCompactLayer {j : A ⟶ A''} {U : OpenNormalSubgroup G}
    {a : Rep.quotientToInvariants A (U : Subgroup G)} :
    a ∈ seamCompactLayer j U ↔ ∀ g : G, A''.ρ g (j.hom (a : A)) = j.hom (a : A) :=
  Iff.rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The conjugation hypothesis `g⁻¹ v g ∈ U` for `v ∈ U`, from normality of `U`.
Feeds the coset-action maps `sigmaMap A'' g` on the fixed layer `A''^U`. -/
private theorem seamConjMem (U : OpenNormalSubgroup G) (g : G) :
    ∀ v : G, v ∈ U.toOpenSubgroup → g⁻¹ * v * g ∈ U.toOpenSubgroup :=
  fun v hv => (inferInstance : (U.toSubgroup).Normal).conj_mem' v hv g

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`K` is closed in the compact layer `A^U`** (deliverable 1; blueprint.tex
~7615–7642, `\label{cf:tate-les-lc}`(iii)).  As a set,
`K = ⋂_g { a : A^U | A''.ρ g (j a) = j a }`.  Each condition is the equalizer of the
two continuous maps `a ↦ g · (j a)` (`sigmaMap A'' g ∘ fixedRepMap j`, continuous by
`hlcA''.continuous_sigmaMap` and `hf`) and `a ↦ j a` (`fixedRepMap j`, continuous by
`hf`), into the Hausdorff layer `A''^U` (`hlcA''.t2Space`), hence closed; an
arbitrary intersection of closed sets is closed. -/
-- blueprint.tex cf:tate-les-lc(iii) (`K` closed in `A^U`)
theorem seamCompactLayer_isClosed {j : A ⟶ A''} (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (hlcA.topology U.toOpenSubgroup)
      (SetLike.coe (seamCompactLayer j U)) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A (U : Subgroup G)) :=
    hlcA.topology U.toOpenSubgroup
  let tU'' : TopologicalSpace (Rep.quotientToInvariants A'' (U : Subgroup G)) :=
    hlcA''.topology U.toOpenSubgroup
  have : @T2Space _ tU'' := hlcA''.t2Space U.toOpenSubgroup
  -- The `G`-fixed subset of the target layer `A''^U`, closed as an intersection of
  -- equalizers of the continuous coset actions `sigmaMap A'' g` with the identity.
  set W'' : Set (Rep.quotientToInvariants A'' (U : Subgroup G)) :=
    ⋂ g : G, {y | sigmaMap A'' g (seamConjMem U g) y = y} with hW''
  have hW''closed : @IsClosed _ tU'' W'' := by
    rw [hW'']
    refine isClosed_iInter (fun g => ?_)
    exact isClosed_eq
      (hlcA''.continuous_sigmaMap U.toOpenSubgroup U.toOpenSubgroup g (seamConjMem U g))
      continuous_id
  -- `K` is the preimage of `W''` under the continuous layer map `fixedRepMap j`.
  have hset : (SetLike.coe (seamCompactLayer j U) :
        Set (Rep.quotientToInvariants A (U : Subgroup G)))
      = (fixedRepMap A A'' j U.toSubgroup).hom ⁻¹' W'' := by
    ext a
    simp only [SetLike.mem_coe, Set.mem_preimage, hW'',
      Set.mem_iInter, Set.mem_ofPred_eq]
    rw [mem_seamCompactLayer]
    refine forall_congr' (fun g => ?_)
    rw [Subtype.ext_iff]
    have h2 : (((fixedRepMap A A'' j U.toSubgroup).hom a
          : Rep.quotientToInvariants A'' U.toSubgroup) : A'') = j.hom (a : A) :=
      fixedRepMap_val A A'' j U a
    have h1 : (sigmaMap A'' g (seamConjMem U g)
          ((fixedRepMap A A'' j U.toSubgroup).hom a) : A'')
        = A''.ρ g (j.hom (a : A)) := by
      rw [sigmaMap_apply, h2]
    rw [h1, h2]
  rw [hset]
  exact hW''closed.preimage (continuous_fixedRepMap hf U)

/-- **The compact Hausdorff topology on `K`** (deliverable 1), the subspace
topology induced from the compact layer `A^U`. -/
-- blueprint.tex cf:tate-les-lc(iii) (compact topology on `K`)
@[reducible] noncomputable def seamCompactLayerTopology {j : A ⟶ A''}
    (hlcA : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    TopologicalSpace ↥(seamCompactLayer j U) :=
  TopologicalSpace.induced
    (Subtype.val : ↥(seamCompactLayer j U) → Rep.quotientToInvariants A (U : Subgroup G))
    (hlcA.topology U.toOpenSubgroup)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `K` is **compact**: a closed subset (`seamCompactLayer_isClosed`) of the
compact layer `A^U` (`hlcA.compactSpace`). -/
-- blueprint.tex cf:tate-les-lc(iii) (`K` compact)
theorem seamCompactLayer_compactSpace {j : A ⟶ A''} (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (U : OpenNormalSubgroup G) :
    @CompactSpace _ (seamCompactLayerTopology (j := j) hlcA U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A (U : Subgroup G)) :=
    hlcA.topology U.toOpenSubgroup
  have : @CompactSpace _ tU := hlcA.compactSpace U.toOpenSubgroup
  exact isCompact_iff_compactSpace.mp (seamCompactLayer_isClosed hlcA hlcA'' hf U).isCompact

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `K` is **Hausdorff**: a subspace of the Hausdorff layer `A^U`
(`hlcA.t2Space`). -/
-- blueprint.tex cf:tate-les-lc(iii) (`K` Hausdorff)
theorem seamCompactLayer_t2Space {j : A ⟶ A''} (hlcA : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @T2Space _ (seamCompactLayerTopology (j := j) hlcA U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A (U : Subgroup G)) :=
    hlcA.topology U.toOpenSubgroup
  have : @T2Space _ tU := hlcA.t2Space U.toOpenSubgroup
  exact @T2Space.of_injective_continuous _ _ (seamCompactLayerTopology (j := j) hlcA U) tU _
    (Subtype.val : ↥(seamCompactLayer j U) → Rep.quotientToInvariants A (U : Subgroup G))
    Subtype.val_injective (@continuous_induced_dom _ _ _ tU)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `K` is a **topological additive group**: an additive subgroup of the
topological additive group layer `A^U` (`hlcA.topologicalAddGroup`,
`Submodule.isTopologicalAddGroup`). -/
-- blueprint.tex cf:tate-les-lc(iii) (`K` topological additive group)
theorem seamCompactLayer_isTopologicalAddGroup {j : A ⟶ A''} (hlcA : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    @IsTopologicalAddGroup _ (seamCompactLayerTopology (j := j) hlcA U) _ := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A (U : Subgroup G)) :=
    hlcA.topology U.toOpenSubgroup
  have : @IsTopologicalAddGroup _ tU _ := hlcA.topologicalAddGroup U.toOpenSubgroup
  exact Submodule.isTopologicalAddGroup (seamCompactLayer j U)

end CompactLayer

section SeamMaps

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A' A A'' : Rep k G}

-- (`port-source` repeated the `Rep.hV2` boost here; dead, see the first section.)

/-- The underlying `A`-value of a compact-layer element `a ∈ K`, i.e. `(a : A^U) : A`. -/
@[reducible] noncomputable def seamCompactVal {j : A ⟶ A''} {U : OpenNormalSubgroup G}
    (a : seamCompactLayer j U) : A :=
  ((a : Rep.quotientToInvariants A (U : Subgroup G)) : A)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `a`'s underlying value lies in `A^U = invariants (A.ρ|_U)` (deliverable inputs
for `seamLayerClass`). -/
theorem seamCompactVal_mem_invariants {j : A ⟶ A''} {U : OpenNormalSubgroup G}
    (a : seamCompactLayer j U) :
    seamCompactVal a ∈ invariants (A.ρ.comp (U : Subgroup G).subtype) :=
  (a : Rep.quotientToInvariants A (U : Subgroup G)).property

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `j a` is `G`-fixed for `a ∈ K` (the defining condition of `K`). -/
theorem seamCompactVal_fix {j : A ⟶ A''} {U : OpenNormalSubgroup G}
    (a : seamCompactLayer j U) :
    ∀ g : G, A''.ρ g (j.hom (seamCompactVal a)) = j.hom (seamCompactVal a) :=
  a.property

omit [TotallyDisconnectedSpace G] in
/-- `seamLayerClass` depends only on the underlying value `m`, not on the chosen
membership/fixing proofs (proof irrelevance). -/
theorem seamLayerClass_congr (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) {m₁ m₂ : A.V} (h : m₁ = m₂)
    (hmU₁ : m₁ ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hmU₂ : m₂ ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix₁ : ∀ g : G, A''.ρ g (j.hom m₁) = j.hom m₁)
    (hfix₂ : ∀ g : G, A''.ρ g (j.hom m₂) = j.hom m₂) :
    seamLayerClass i j hexact hmono U m₁ hmU₁ hfix₁
      = seamLayerClass i j hexact hmono U m₂ hmU₂ hfix₂ := by
  subst h; rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem seamCompactVal_add {j : A ⟶ A''} {U : OpenNormalSubgroup G}
    (a b : seamCompactLayer j U) :
    seamCompactVal (a + b) = seamCompactVal a + seamCompactVal b := by
  simp only [seamCompactVal, Submodule.coe_add]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem seamCompactVal_zero {j : A ⟶ A''} {U : OpenNormalSubgroup G} :
    seamCompactVal (0 : seamCompactLayer j U) = 0 := by
  simp only [seamCompactVal, Submodule.coe_zero]

/-- **The invariant class of `j a`** (`a ∈ K`), the element `j a ∈ (A'')^G`. -/
noncomputable def seamCompactInvariant (j : A ⟶ A'') (U : OpenNormalSubgroup G)
    (a : seamCompactLayer j U) : (A''.ρ).invariants :=
  ⟨j.hom (seamCompactVal a), by
    rw [mem_invariants]; intro g; exact seamCompactVal_fix a g⟩

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem seamCompactInvariant_val {j : A ⟶ A''} {U : OpenNormalSubgroup G}
    (a : seamCompactLayer j U) :
    ((seamCompactInvariant j U a : (A''.ρ).invariants) : A'') = j.hom (seamCompactVal a) :=
  rfl

/-- **The additive seam hom `ρ : K →+ L`** (deliverable 3; blueprint.tex ~7602,
`\label{cf:tate-les-lc}`).  `ρ a = seamLayerClass i j … U a …`, the finite-layer
class of the `1`-cocycle `σ ↦ σ·a − a`.  Additivity is `seamLayerClass_add`,
`map_zero` at `0` (`seamLayerClass_eq_zero_of_isGInvariant`). -/
-- blueprint.tex cf:tate-les-lc (the additive seam hom `ρ : K →+ L`)
noncomputable def seamCompactRho (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) :
    seamCompactLayer j U →+
      (tateCohomologyFunctor (1 : ℤ)).obj
        (Rep.quotientToInvariants A' (U : Subgroup G)) where
  toFun a := seamLayerClass i j hexact hmono U (seamCompactVal a)
    (seamCompactVal_mem_invariants a) (seamCompactVal_fix a)
  map_zero' := by
    refine seamLayerClass_eq_zero_of_isGInvariant i j hexact hmono U
      (seamCompactVal (0 : seamCompactLayer j U)) _ _ (fun g => ?_)
    rw [seamCompactVal_zero, map_zero]
  map_add' a b := by
    rw [seamLayerClass_congr i j hexact hmono U (seamCompactVal_add a b)
      (seamCompactVal_mem_invariants (a + b))
      (Submodule.add_mem _ (seamCompactVal_mem_invariants a) (seamCompactVal_mem_invariants b))
      (seamCompactVal_fix (a + b))
      (fun g => by rw [map_add, map_add, seamCompactVal_fix a g,
        seamCompactVal_fix b g])]
    exact seamLayerClass_add i j hexact hmono U (seamCompactVal a) (seamCompactVal b)
      (seamCompactVal_mem_invariants a) (seamCompactVal_mem_invariants b) _
      (seamCompactVal_fix a) (seamCompactVal_fix b) _

omit [TotallyDisconnectedSpace G] in
theorem seamCompactRho_apply (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (a : seamCompactLayer j U) :
    seamCompactRho i j hexact hmono U a
      = seamLayerClass i j hexact hmono U (seamCompactVal a)
          (seamCompactVal_mem_invariants a) (seamCompactVal_fix a) :=
  rfl

end SeamMaps

section SeamMapsLayerW

-- The layer-`W` continuity of the seam invariant→`Ĥ⁰` tie is coefficient-agnostic:
-- it is built entirely from the general-`k` blocks `seamCompactInvariant`,
-- `layerInvariant`, the closed embedding `sigmaMap`, `continuous_fixedRepMap`, and
-- the general-`k` tie continuity `tateZeroInvariantsTie_continuous`.  It is shared by
-- the ℤ `seamCompactProj_layer_continuous` (below) and the general-`k`
-- `seamCompactProjGen_layer_continuous` (`SeamPSylowAssemblyGen.lean`).
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A' A A'' : Rep k G}


omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Continuity of the invariant map** `a ↦ seamCompactInvariant j U a = ⟨j a, …⟩ : (A'')^G`
for the compact layer topology on `K` and `invariantsTopology hlcA''`.  The value `j a` is
`G`-fixed, so it lands in `A''^⊤`; continuity into that top layer is read off via the closed
embedding `A''^⊤ ↪ A''^U` (`sigmaMap 1`) against the continuous layer coefficient map
`fixedRepMap j U` composed with `a ↦ a.val`.  (Extracted from
`seamCompactProj_layerW_continuous`.) -/
-- blueprint.tex cf:tate-les-lc(iii) (continuity of `a ↦ j a ∈ (A'')^G` on `K`, gen k)
theorem seamCompactInvariant_continuous (j : A ⟶ A'') (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (seamCompactLayerTopology (j := j) hlcA U)
      (invariantsTopology hlcA'') (fun a => seamCompactInvariant j U a) := by
  -- Length (~45 lines): necessary — five explicit layer topologies/modules must be pinned
  -- (non-instance `@`-topologies), then a closed embedding `A''^⊤ ↪ A''^U` is built and
  -- composed with the continuous coefficient map. Already an extraction (out of
  -- `seamCompactProj_layerW_continuous`); a general "invariants embed closedly into a layer"
  -- lemma would belong to `InvariantsCompact`, but this is its only consumer. Direct, not circular.
  -- Pin the `Rep`-carried `Module k` (`.hV2`) on the layer carriers so `fixedRepMap`'s
  -- linear map does not re-synthesize a clashing module instance.
  let mAU : Module k ↑(Rep.quotientToInvariants A (U : Subgroup G)) :=
    (Rep.quotientToInvariants A (U : Subgroup G)).hV2
  let mAppU : Module k ↑(Rep.quotientToInvariants A'' (U : Subgroup G)) :=
    (Rep.quotientToInvariants A'' (U : Subgroup G)).hV2
  let tKU : TopologicalSpace ↥(invSub A U.toOpenSubgroup) := hlcA.topology U.toOpenSubgroup
  let tUU : TopologicalSpace ↥(invSub A'' U.toOpenSubgroup) :=
    hlcA''.topology U.toOpenSubgroup
  let tTop : TopologicalSpace ↥(invSub A'' (⊤ : OpenSubgroup G)) := hlcA''.topology ⊤
  refine continuous_induced_rng.mpr ?_
  -- Embedding datum: `A''^⊤ ↪ A''^U`, the action of `σ = 1`
  -- (`hcond' : ∀ w ∈ U, 1⁻¹ w 1 ∈ ⊤`).
  have hcond' : ∀ w : G, w ∈ U.toOpenSubgroup → (1 : G)⁻¹ * w * 1 ∈ (⊤ : OpenSubgroup G) :=
    fun w _ => Subgroup.mem_top _
  set incl := sigmaMap A'' (1 : G) hcond' with hincl_def
  have hincl_cont : @Continuous _ _ (hlcA''.topology (⊤ : OpenSubgroup G))
      (hlcA''.topology U.toOpenSubgroup) ⇑incl :=
    hlcA''.continuous_sigmaMap (⊤ : OpenSubgroup G) U.toOpenSubgroup (1 : G) hcond'
  have hincl_inj : Function.Injective incl := by
    intro x y hxy
    apply Subtype.ext
    have h := congrArg Subtype.val hxy
    simpa [hincl_def, sigmaMap_apply] using h
  have := hlcA''.compactSpace (⊤ : OpenSubgroup G)
  have := hlcA''.t2Space U.toOpenSubgroup
  have hincl_emb : @Topology.IsEmbedding _ _ (hlcA''.topology (⊤ : OpenSubgroup G))
      (hlcA''.topology U.toOpenSubgroup) incl :=
    (hincl_cont.isClosedEmbedding hincl_inj).isEmbedding
  rw [hincl_emb.continuous_iff]
  have hval : @Continuous _ _ (seamCompactLayerTopology (j := j) hlcA U)
      (hlcA.topology U.toOpenSubgroup)
      (fun a : seamCompactLayer j U => (a : Rep.quotientToInvariants A (U : Subgroup G))) :=
    continuous_induced_dom
  have hfr : @Continuous _ _ (hlcA.topology U.toOpenSubgroup)
      (hlcA''.topology U.toOpenSubgroup)
      ⇑(fixedRepMap A A'' j U.toSubgroup).hom.toLinearMap :=
    continuous_fixedRepMap hf U
  refine (hfr.comp hval).congr (fun a => ?_)
  apply Subtype.ext
  simp only [hincl_def, Function.comp_apply, sigmaMap_apply, map_one, one_apply_eq_self]
  rw [invariantsEquivTop, LinearEquiv.coe_ofEq_apply, seamCompactInvariant_val,
    Representation.IntertwiningMap.toLinearMap_apply, fixedRepMap_val]

omit [TotallyDisconnectedSpace G] in
/-- **Layer-`W` continuity of the seam invariant→`Ĥ⁰` tie** (deliverable 2,
continuity; layer-`W` heart; blueprint.tex ~7615–7642, `\label{cf:tate-les-lc}`(iii)).

For `W ≤ U` open normal, the concrete layer-`W` composite
`a ↦ tateH0ToTateZero (H0Iso.inv (layerInvariant A'' W (seamCompactInvariant j U a)))`
is continuous from the compact layer topology `seamCompactLayerTopology hlcA U`
into the finite-layer topology `wholeLayerTopology hlcA'' W 0`.  This is what the
transition-refinement reduction in `seamCompactProj_layer_continuous` reduces the
per-`U'` goal to (with `W = U ⊓ U'`); it factors as the continuous invariant map
`a ↦ layerInvariant A'' W (seamCompactInvariant j U a)`
(`continuous_induced_dom`/`IsLevelCompact.continuous_sigmaMap`/`continuous_fixedRepMap`)
followed by the degree-`0` tie map `H⁰ ↠ Ĥ⁰` (`tateH0ToTateZero ∘ H0Iso.inv`)
continuity into `wholeLayerTopology`.  General-`k` (the content is coefficient-agnostic). -/
-- blueprint.tex cf:tate-les-lc(iii) (layer-`W` continuity of the seam invariant→Ĥ⁰ tie, gen k)
theorem seamCompactProj_layerW_continuous (j : A ⟶ A'') (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (U W : OpenNormalSubgroup G) (hWU : (W : Subgroup G) ≤ (U : Subgroup G)) :
    @Continuous _ _ (seamCompactLayerTopology (j := j) hlcA U)
      (wholeLayerTopology hlcA'' W 0)
      (fun a => (TateCohomology.tateH0ToTateZero
          (Rep.quotientToInvariants A'' (W : Subgroup G))).hom
        ((groupCohomology.H0Iso (Rep.quotientToInvariants A'' (W : Subgroup G))).inv.hom
          (layerInvariant A'' W (seamCompactInvariant j U a)))) := by
  -- `hWU` is part of `port-source`'s statement but the proof does not need it.
  have _ := hWU
  have : (W : Subgroup G).Normal := W.isNormal'
  -- **Invariant map** `a ↦ seamCompactInvariant j U a`, continuous for the compact layer
  -- topology on `K` into `invariantsTopology hlcA''` (extracted lemma).
  have hstepB := seamCompactInvariant_continuous j hlcA hlcA'' hf U
  -- **Tie map** `m ↦ tateH0ToTateZero (H0Iso.inv (layerInvariant A'' W m))`, continuous
  -- from `invariantsTopology hlcA''` into `wholeLayerTopology hlcA'' W 0`.  This is the
  -- generic-`k` tie continuity `tateZeroInvariantsTie_continuous` (kept boost-free in
  -- `SeamCompactTie.lean` to avoid the `Module ℤ` diamond on the invariants submodules);
  -- its underlying map `(invariantsOfInvariantsEquiv A'' W).symm` is defeq to
  -- `layerInvariant A'' W` (the `invariantsOfInvariantsAddEquiv` shadow).
  let tK : TopologicalSpace ↥(seamCompactLayer j U) :=
    seamCompactLayerTopology (j := j) hlcA U
  let tInv : TopologicalSpace ↥(A''.ρ.invariants) := invariantsTopology hlcA''
  let tWhole : TopologicalSpace ↑((_root_.tateCohomologyFunctor 0).obj
    (Rep.quotientToInvariants A'' (W : Subgroup G))) := wholeLayerTopology hlcA'' W 0
  -- `layerInvariant` is the `AddEquiv` shadow of `(invariantsOfInvariantsEquiv A'' W).symm`.
  have hli : ∀ m : A''.ρ.invariants,
      (invariantsOfInvariantsEquiv A'' (W : Subgroup G)).symm m = layerInvariant A'' W m :=
    fun m => by
      apply Subtype.ext; apply Subtype.ext
      rw [invariantsOfInvariantsEquiv_symm_apply_coe]
      rfl
  refine ((tateZeroInvariantsTie_continuous A'' hlcA'' W).comp hstepB).congr (fun a => ?_)
  rw [Function.comp_apply, hli]

end SeamMapsLayerW

section SeamMapsInt

-- The integer-coefficient projection `f = seamCompactProj` and its descent /
-- base-lift / continuity lemmas: these are genuinely `ℤ`-specific because they are
-- built from the `ℤ`-only compact-invariants surjection `tateZeroFromInvariants`
-- and the `ℤ`-only concrete boundary `tateδ0`.  The general-`k` siblings live in
-- `SeamPSylowAssemblyGen.lean`, built from the coefficient-agnostic building
-- blocks above (`seamCompactLayer`, `seamCompactInvariant`, `seamCompactRho`, the
-- topology/compactness instances).
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A' A A'' : Rep ℤ G}


/-- **The continuous projection `f : K →+ T`** (deliverable 2, the algebraic part;
blueprint.tex ~7615–7642, `\label{cf:tate-les-lc}`(iii)).  `f a = q (j a)` where
`q = tateZeroFromInvariants A''` is the compact-invariants coset map into
`T = tateProfinite A'' 0`.  Additivity is that of `j` and `q`.  Continuity of `f`
(w.r.t. `seamCompactLayerTopology` and `tateProfiniteTopologyLC A'' hlcA'' 0`) is
deferred to `class-formations-6-5-5-4-2-1-3-1-3-2-1-2-1`. -/
-- blueprint.tex cf:tate-les-lc(iii) (the projection `f : K →+ T`, `f a = q(j a)`)
noncomputable def seamCompactProj (j : A ⟶ A'') (U : OpenNormalSubgroup G) :
    seamCompactLayer j U →+ ↥(tateProfinite A'' 0) where
  toFun a := tateZeroFromInvariants A'' (seamCompactInvariant j U a)
  map_zero' := by
    have h0 : seamCompactInvariant j U (0 : seamCompactLayer j U) = 0 := by
      apply Subtype.ext
      rw [seamCompactInvariant_val, seamCompactVal_zero, map_zero]; rfl
    rw [h0, map_zero]
  map_add' a b := by
    have hadd : seamCompactInvariant j U (a + b)
        = seamCompactInvariant j U a + seamCompactInvariant j U b := by
      apply Subtype.ext
      rw [seamCompactInvariant_val, seamCompactVal_add, map_add]
      rfl
    rw [hadd, map_add]

omit [TotallyDisconnectedSpace G] in
theorem seamCompactProj_apply {j : A ⟶ A''} {U : OpenNormalSubgroup G}
    (a : seamCompactLayer j U) :
    seamCompactProj j U a = tateZeroFromInvariants A'' (seamCompactInvariant j U a) :=
  rfl

/-- **The descent identity** (deliverable 4; blueprint.tex ~7588–7642,
`\label{cf:tate-les-lc}`(iii)).  For any `a ∈ K`, the concrete boundary of `f a` is
the inflation of the seam class `ρ a`:
`δ⁰(f a) = layerInfl A' U (ρ a)`.  This is the compact-projection descent of
`seamGlobal` (`tateδ0_tateZeroFromInvariants` → `seamGlobal_apply` →
`seamGlobalVal_eq` with the lift datum `(U, a)`).  In particular any two `a`, `a'`
with `f a = f a'` give the same `δ⁰`, so `δ⁰` is well defined on `T` after
inflation. -/
-- blueprint.tex cf:tate-les-lc(iii) (`δ⁰(f a) = infl_U(ρ a)`)
theorem tateδ0_seamCompactProj (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (U : OpenNormalSubgroup G) (a : seamCompactLayer j U) :
    (tateδ0 i j hij hexact hmono hA hSE hlcA hlcA'' hf hsurj).hom
        (seamCompactProj j U a)
      = layerInfl A' U (seamCompactRho i j hexact hmono U a) := by
  rw [seamCompactProj_apply,
    tateδ0_tateZeroFromInvariants i j hij hexact hmono hA hSE hlcA hlcA'' hf hsurj
      (seamCompactInvariant j U a),
    seamGlobal_apply,
    seamGlobalVal_eq i j hij hexact hmono hA hSE (seamCompactInvariant j U a) U
      (seamCompactVal a) (seamCompactVal_mem_invariants a) (seamCompactVal_fix a)
      (seamCompactInvariant_val a).symm,
    seamCompactRho_apply]

/-- **Every `x ∈ T` is `f`-hit at some layer** (deliverable 2, base-datum bullet;
blueprint.tex ~7615–7642).  For any `x`, there is an open normal `U` and a
compact-layer element `a ∈ K` with `f a = x`; combined with `tateδ0_seamCompactProj`
this realises `δ⁰(x) = layerInfl A' U (ρ a)` for a genuine `a ∈ K` lifting `x`.
Mirrors the lift step of `exists_tateδ0_eq_layerInfl`
(`tateZeroFromInvariants_surjective` + `seamLayerLift`). -/
-- blueprint.tex cf:tate-les-lc(iii) (base lift datum `a ∈ K`, `f a = x`)
theorem exists_seamCompactProj_eq (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA'' : IsLevelCompact A'')
    (x : ↥(tateProfinite A'' 0)) :
    ∃ (U : OpenNormalSubgroup G) (a : seamCompactLayer j U),
      seamCompactProj j U a = x := by
  obtain ⟨m'', hmx⟩ := tateZeroFromInvariants_surjective A'' hlcA'' x
  obtain ⟨U, m, hjm, hmU⟩ := seamLayerLift i j hij hA hSE m''.val
  have hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m := fun g => by rw [hjm]; exact m''.property g
  -- the layer element `⟨m, hmU⟩ ∈ A^U` whose image `j m` is `G`-fixed lies in `K`.
  refine ⟨U, ⟨(⟨m, hmU⟩ : Rep.quotientToInvariants A (U : Subgroup G)),
    mem_seamCompactLayer.mpr hfix⟩, ?_⟩
  rw [seamCompactProj_apply]
  have hinv : seamCompactInvariant j U
      ⟨(⟨m, hmU⟩ : Rep.quotientToInvariants A (U : Subgroup G)),
        mem_seamCompactLayer.mpr hfix⟩ = m'' := by
    apply Subtype.ext
    rw [seamCompactInvariant_val]
    exact hjm
  rw [hinv, hmx]

omit [TotallyDisconnectedSpace G] in
/-- **Per-layer continuity of `f = seamCompactProj`** (deliverable 2, continuity;
layerwise half; blueprint.tex ~7615–7642, `\label{cf:tate-les-lc}`(iii)).

For every open normal `U'`, the degree-`0` layer projection `tateProfiniteπ A'' 0 U'`
of the compact-layer projection `f a = q (j a)` is continuous in `a ∈ K` for the
compact layer topology `seamCompactLayerTopology` into the finite-layer
topology `wholeLayerTopology hlcA'' U' 0`.

This is the per-`U'` layerwise heart isolated by the inverse-limit reduction
`continuous_into_tateProfiniteLC` in `seamCompactProj_continuous`.  It refines to
`W = U ⊓ U'`: the layer-`U'` projection factors through the continuous deflation
transition `Ĥ⁰(G/W,·) → Ĥ⁰(G/U',·)` (`tateProfiniteπ_comp_transition`,
`tateProfiniteTransition_continuous`) composed with the concrete layer-`W` tie
`seamCompactProj_layerW_continuous`, matched back to `π_{U'} ∘ f` via
`layerProjZero_tateZeroFromInvariants`. -/
-- blueprint.tex cf:tate-les-lc(iii) (per-`U'` layerwise continuity of `f = seamCompactProj`)
theorem seamCompactProj_layer_continuous (j : A ⟶ A'') (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (U U' : OpenNormalSubgroup G) :
    @Continuous _ _ (seamCompactLayerTopology (j := j) hlcA U)
      (wholeLayerTopology hlcA'' U' 0)
      (fun a => (tateProfiniteπ A'' 0 le_rfl U') (seamCompactProj j U a)) := by
  -- Length (~45 lines): necessary — refinement to `W = U ⊓ U'`, the layer-`W` continuity,
  -- the transition continuity and the cone identity each carry explicit `@`-topologies.
  -- The layer-`W` half is already extracted (`seamCompactProj_layerW_continuous`); what
  -- remains is the cone bookkeeping, with no further general lemma. Direct, not circular.
  -- Refine to `W = U ⊓ U'` (`W ≤ U`, `W ≤ U'`): the layer-`U'` projection of `f`
  -- factors through the continuous transition `Ĥ⁰(G/W,·) → Ĥ⁰(G/U',·)` composed
  -- with the concrete layer-`W` tie `seamCompactProj_layerW_continuous`.
  let tK : TopologicalSpace ↥(seamCompactLayer j U) :=
    seamCompactLayerTopology (j := j) hlcA U
  set W : OpenNormalSubgroup G := U ⊓ U' with hWdef
  have hWU : (W : Subgroup G) ≤ (U : Subgroup G) := by
    have h : (W : OpenNormalSubgroup G) ≤ U := inf_le_left
    intro x hx; exact h hx
  have hWU' : (W : Subgroup G) ≤ (U' : Subgroup G) := by
    have h : (W : OpenNormalSubgroup G) ≤ U' := inf_le_right
    intro x hx; exact h hx
  -- The continuous layer-`W` tie composite (great-grand-child).
  have hlayerW : @Continuous _ _ tK (wholeLayerTopology hlcA'' W 0)
      (fun a => (TateCohomology.tateH0ToTateZero
          (Rep.quotientToInvariants A'' (W : Subgroup G))).hom
        ((groupCohomology.H0Iso (Rep.quotientToInvariants A'' (W : Subgroup G))).inv.hom
          (layerInvariant A'' W (seamCompactInvariant j U a)))) :=
    seamCompactProj_layerW_continuous j hlcA hlcA'' hf U W hWU
  -- Continuity of the deflation transition `Ĥ⁰(G/W,·) → Ĥ⁰(G/U',·)`.
  have htrans : @Continuous _ _ (wholeLayerTopology hlcA'' W 0)
      (wholeLayerTopology hlcA'' U' 0)
      ⇑(ContinuousCohomology.tateProfiniteTransition A'' hWU' 0 le_rfl).hom :=
    tateProfiniteTransition_continuous A'' W U' hWU' hlcA'' 0 le_rfl
  -- Compose, then rewrite the composite back to `π_{U'} ∘ f` via the cone identity
  -- and the concrete layer-`W` computation `layerProjZero_tateZeroFromInvariants`.
  refine @Continuous.congr _ _ tK (wholeLayerTopology hlcA'' U' 0) _ _
    (@Continuous.comp _ _ _ tK (wholeLayerTopology hlcA'' W 0)
      (wholeLayerTopology hlcA'' U' 0) _ _ htrans hlayerW) (fun a => ?_)
  -- `π_W (f a) = tie a` (the concrete layer-`W` computation).
  have hpi : (tateProfiniteπ A'' 0 le_rfl W).hom (seamCompactProj j U a)
      = (TateCohomology.tateH0ToTateZero (Rep.quotientToInvariants A'' (W : Subgroup G))).hom
          ((groupCohomology.H0Iso (Rep.quotientToInvariants A'' (W : Subgroup G))).inv.hom
            (layerInvariant A'' W (seamCompactInvariant j U a))) := by
    -- Fold the LHS into `layerProjZero A'' W (tateZeroFromInvariants …)` through the two
    -- `rfl` API lemmas, then apply the concrete layer computation.
    rw [← layerProjZero_apply, seamCompactProj_apply]
    exact layerProjZero_tateZeroFromInvariants A'' W (seamCompactInvariant j U a)
  -- Cone identity `π_W ≫ transition = π_{U'}`, applied at `f a`.
  have hcone := tateProfiniteπ_comp_transition A'' 0 le_rfl hWU'
  have happ := congrArg (fun m => m.hom (seamCompactProj j U a)) hcone
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- `happ : transition (π_W (f a)) = π_{U'} (f a)`.
  simp only [Function.comp_apply]
  rw [← hpi]
  exact happ

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the compact-layer projection `f = seamCompactProj : K →+ T`**
(deliverable 2, continuity; blueprint.tex ~7615–7642, `\label{cf:tate-les-lc}`(iii)).
With the compact-Hausdorff layer topology `seamCompactLayerTopology` on `K` and the
transported profinite topology `tateProfiniteTopologyLC A'' hlcA'' 0` on
`T = tateProfinite A'' 0`, the additive projection `f a = q (j a)` is continuous.

The target's transported topology is the cofiltered `ProfiniteGrp`-limit (initial)
topology; its universal property `continuous_into_tateProfiniteLC`
(`TateProfiniteTopologyLC.lean`) discharges the inverse-limit-assembly half of the
argument, reducing continuity of `f` to per-`U'` layerwise continuity
(`seamCompactProj_layer_continuous`). -/
-- blueprint.tex cf:tate-les-lc(iii) (continuity of the projection `f : K → T`)
theorem seamCompactProj_continuous (j : A ⟶ A'') (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (seamCompactLayerTopology (j := j) hlcA U)
      (tateProfiniteTopologyLC A'' hlcA'' 0 le_rfl) (seamCompactProj j U) := by
  let := seamCompactLayerTopology (j := j) hlcA U
  refine continuous_into_tateProfiniteLC A'' hlcA'' 0 le_rfl
    (seamCompactProj j U) (fun U' => ?_)
  exact seamCompactProj_layer_continuous j hlcA hlcA'' hf U U'

end SeamMapsInt

end ClassFieldTheory
