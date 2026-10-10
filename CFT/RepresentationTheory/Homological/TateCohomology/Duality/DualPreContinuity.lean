/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairing

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormColumns

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationTermCompact

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftRight

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DualPreValue


/-!
# Continuity of the contravariant `Hom(-,C)` maps `(pre h).app C` on fixed points

Blueprint `\label{dual:abstract}` (i), Step 2 (five lemma on `Hom(-,C)` of a free
resolution) / `\label{dual:topological-pairing}` (a).  This module supplies the
one missing instantiation input of the `dual-4-4` five-lemma assembly: the
**continuity on fixed points** (`IsContinuousFixedMap`) of the precomposition maps
`(MonoidalClosed.pre h).app C : Hom(Y,C) ⟶ Hom(X,C)` of a f.g. `ℤ`-free
presentation, for the *canonical* evaluation-induced layer topology
`homRepLayerTopology` (the actual level-compact structure of `Hom(-,C)`).

The value formula for `(pre h).app C` (precomposition with `h`) is the reused
`TateCohomology.pre_app_homApply` (in `CFT/Duality/DualPreValue.lean`), which carries
the module-instance discipline needed to state internal-hom `FunLike` application;
this module merely *applies* it (diamond-free, since `homApply`/`homRepApply` bake
`Rep.hV2` into their `homLM`/`homRepLM` carriers).

## Main results

* `TateCohomology.homRepLevelCompact` — the canonical (term-level) level-compact
  structure on `Hom(A,C)` with `topology := homRepLayerTopology`.
* `TateCohomology.isContinuousFixedMap_pre` — `IsContinuousFixedMap` for `(pre h).app C`.
* `TateCohomology.isContinuousFixedMap_dualSC_f` / `_dualSC_g` — the two contravariant
  `Hom(-,C)` maps of `groupCohomology.dualSC SA C` are continuous fixed maps.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The canonical level-compact structure on `Hom(A,C)`** (`dual:topological-pairing`(a)),
term-level (not `Nonempty`), so its `topology` field is definitionally the
evaluation-induced `homRepLayerTopology`.  This is exactly the structure assembled
by `homRep_isLevelCompact`, but named as a `def` so downstream
`IsContinuousFixedMap` statements unfold to concrete `homRepLayerTopology`
continuity. -/
-- blueprint.tex dual:topological-pairing (a) (`Hom(A,C)` level-compact; canonical topology)
@[implicit_reducible]
noncomputable def homRepLevelCompact (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (hC : IsLevelCompact C) : IsLevelCompact (homRep A C) where
  discrete := isDiscrete_homRep A C hA hC.isDiscrete
  topology := homRepLayerTopology A C hA hC
  compactSpace := homRep_layer_compactSpace A C hA hC
  t2Space := homRep_layer_t2Space A C hA hC
  topologicalAddGroup := homRep_layer_topologicalAddGroup A C hA hC
  continuous_sigmaMap := homRep_continuous_sigmaMap A C hA hC

-- BUMP: A.1 (`respectTransparency.types`), per-declaration knob.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Continuity on fixed points of `(pre h).app C`**
(`dual:topological-pairing`(a); `dual:abstract`(i), Step 2).  For the canonical
evaluation-induced level-compact structures `homRepLevelCompact` on `Hom(Y,C)` and
`Hom(X,C)`, the precomposition map `(pre h).app C : Hom(Y,C) ⟶ Hom(X,C)` is a
continuous fixed map.

Proof (per open normal `U`).  The target layer topology is induced along the
evaluation embedding `homRepEv X`, so it suffices to show each coordinate `j`
(evaluate the precomposite at the generator `bⱼ` of `X`) is continuous into the
compact layer `C^{W_X}`.  Its value is `g ↦ g(h bⱼ) = ∑ᵢ cⱼᵢ · g(aᵢ)`, a fixed
`ℤ`-combination of the evaluations `g(aᵢ)` at the generators `aᵢ` of `Y` (via
`homRepGen_repr Y` and the precomposition value formula `pre_app_homApply`).  These
evaluations are continuous into `C^{W_Y}` (`continuous_homRepEv_coord`).  To land in
the *target* layer `C^{W_X}` we route through the common refinement
`W'' = W_X ⊓ W_Y`: the inclusion `ι = sigmaMap C 1 : C^{W_X} → C^{W''}` is a
continuous injection from a compact to a Hausdorff space, hence an inducing (closed)
embedding, so continuity into `C^{W_X}` reduces to continuity of `ι ∘ (coord j)`,
which equals the continuous `ℤ`-combination of `sigmaMap C 1 : C^{W_Y} → C^{W''}`
applied to the `C^{W_Y}` evaluations. -/
-- blueprint.tex dual:topological-pairing (a) (precomposition by a fixed map is continuous)
-- Length (~75 lines): necessary — per layer it installs five topologies, routes through the
-- common refinement `W''` and proves a pointwise `ℤ`-combination identity. Extracted: the
-- compact-to-Hausdorff layer embedding is `IsLevelCompact.isEmbedding_sigmaMap_one` (was ten
-- inline lines here). The value identity uses the local `η`/`c` and has no other consumer. The
-- strategy (induced target topology → coordinates → finite `ℤ`-combination) is direct, not
-- circular; the remaining bulk is topology bookkeeping that `homRepLevelCompact` forces.
theorem isContinuousFixedMap_pre {X Y : Rep ℤ G} (C : Rep ℤ G)
    [Module.Finite ℤ X] [Module.Finite ℤ Y]
    (hX : IsDiscrete X) (hY : IsDiscrete Y) (hC : IsLevelCompact C) (h : X ⟶ Y) :
    IsContinuousFixedMap (homRepLevelCompact Y C hY hC) (homRepLevelCompact X C hX hC)
      ((MonoidalClosed.pre h).app C) := by
  classical
  intro U
  -- Unfold the canonical layer topologies (definitionally `homRepLayerTopology`);
  -- the map itself is left implicit to avoid restating `.hom.toLinearMap` (which
  -- would fire the `Module ℤ` diamond on `↑(fixedRep (homRep Y C) _)`).
  change @Continuous _ _
      (homRepLayerTopology Y C hY hC U.toOpenSubgroup)
      (homRepLayerTopology X C hX hC U.toOpenSubgroup) _
  set V := U.toOpenSubgroup with hV
  -- The relevant `C`-layers: `W_X`, `W_Y`, and the common refinement `W'' = W_X ⊓ W_Y`.
  set WX := homRepW X hX V with hWX
  set WY := homRepW Y hY V with hWY
  set W'' := WX ⊓ WY with hW''
  -- The `σ = 1` layer inclusions into the common refinement.
  have hσX : ∀ v : G, v ∈ W'' → (1 : G)⁻¹ * v * 1 ∈ WX := by
    intro v hv; simpa using (OpenSubgroup.mem_inf.mp hv).1
  have hσY : ∀ v : G, v ∈ W'' → (1 : G)⁻¹ * v * 1 ∈ WY := by
    intro v hv; simpa using (OpenSubgroup.mem_inf.mp hv).2
  -- Install the per-layer topologies as instances.
  let tWX : TopologicalSpace (invSub C WX) := hC.topology WX
  let tWY : TopologicalSpace (invSub C WY) := hC.topology WY
  let tW'' : TopologicalSpace (invSub C W'') := hC.topology W''
  have gW'' : @IsTopologicalAddGroup _ tW'' _ := hC.topologicalAddGroup W''
  let tDomY : TopologicalSpace (invSub (homRep Y C) V) := homRepLayerTopology Y C hY hC V
  let tDomX : TopologicalSpace (invSub (homRep X C) V) := homRepLayerTopology X C hX hC V
  -- `ι : C^{W_X} → C^{W''}`, a continuous injection compact → Hausdorff, hence
  -- an inducing embedding.
  set ι := sigmaMap C (1 : G) hσX with hι
  have hιind : Topology.IsInducing ι := (hC.isEmbedding_sigmaMap_one WX W'' hσX).isInducing
  -- `η i : Hom(Y,C)^U → C^{W''}`, `f ↦ ι' (f aᵢ)`, continuous.
  set η := fun (i : Fin (homRepRank Y)) (f : invSub (homRep Y C) V) =>
      sigmaMap C (1 : G) hσY (homRepEv Y C hY V f i) with hη
  have hηcont : ∀ i, Continuous (η i) := by
    intro i
    exact (hC.continuous_sigmaMap WY W'' (1 : G) hσY).comp
      (continuous_homRepEv_coord Y C hY hC V i)
  -- Reduce continuity into the induced target to the coordinatewise statement.
  refine continuous_induced_rng.mpr (continuous_pi (fun j => ?_))
  -- Choose the `Y`-generator expansion of `h bⱼ`.
  obtain ⟨c, hc⟩ := homRepGen_repr Y (h.hom (homRepGen X j))
  -- Continuity into `C^{W_X}` reduces, via the inducing `ι`, to continuity of
  -- `ι ∘ (coord j)`.  We show this composite equals the continuous `ℤ`-combination
  -- `∑ᵢ cᵢ · η i` pointwise, so `Continuous.congr` transfers continuity (and we
  -- never restate the `(fixedRepMap …).hom.toLinearMap` map textually).
  rw [hιind.continuous_iff]
  refine (continuous_finsetSum Finset.univ
    (fun i _ => (continuous_zsmul (c i)).comp (hηcont i))).congr (fun f => ?_)
  -- Pointwise value identity: `(∑ᵢ cᵢ · η i) f = ι (coord j f)`.
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  change (∑ i, (c i • η i f).1 : C) = (ι (homRepEv X C hX V _ j) : C)
  rw [hι]
  simp only [sigmaMap_apply, map_one, Module.End.one_apply]
  -- The precomposition value formula (defeq through `fixedRepMap_val`); its LHS
  -- `homApply X C (((pre h).app C).hom f.1) bⱼ` is defeq to the goal RHS
  -- `homRepApply X C ((fixedRepMap …).val) bⱼ`, so we never restate the map.
  have hstep := pre_app_homApply C h f.1 (homRepGen X j)
  -- Transform the LHS `ℤ`-combination into `homApply Y C f (h bⱼ)` (= `hstep`'s RHS).
  rw [show (∑ i, (c i • η i f).1 : C)
      = ContinuousCohomology.homApply Y C f.1 (h.hom (homRepGen X j)) from by
    rw [← hc,
      show ContinuousCohomology.homApply Y C f.1 (∑ i, c i • homRepGen Y i)
          = ∑ i, c i • ContinuousCohomology.homApply Y C f.1 (homRepGen Y i) from by
        simp only [ContinuousCohomology.homApply, map_sum, map_zsmul]]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show ((c i • η i f).1 : C) = c i • ((η i f).1 : C) from
      map_zsmul (invSub C W'').subtype (c i) (η i f)]
    rw [hη]
    simp only [sigmaMap_apply, map_one, Module.End.one_apply]
    rw [homRepEv_apply_coe]
    rfl]
  -- The goal RHS still holds the compiled map; unfold `homRepEv` there (no restatement)
  -- and close by `hstep.symm` up to definitional equality.
  rw [homRepEv_apply_coe]
  exact hstep.symm

/-- **The first contravariant map `(dualSC SA C).f = (pre SA.g).app C` is a
continuous fixed map** (`dual:abstract`(i), Step 2 / `dual:topological-pairing`(a)).
This is the continuity input for the `dual-4-4` five-lemma assembly on the upper
row `Hom(A″,C) → Hom(A,C) → Hom(A′,C)` of `groupCohomology.dualSC SA C`, stated for the
canonical level-compact structures `homRepLevelCompact`. -/
-- blueprint.tex dual:abstract (i) Step 2 (continuity of `Hom(-,C)` of the resolution)
theorem isContinuousFixedMap_dualSC_f (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    [Module.Finite ℤ SA.X₂] [Module.Finite ℤ SA.X₃]
    (hX₂ : IsDiscrete SA.X₂) (hX₃ : IsDiscrete SA.X₃) (hC : IsLevelCompact C) :
    IsContinuousFixedMap (homRepLevelCompact SA.X₃ C hX₃ hC)
      (homRepLevelCompact SA.X₂ C hX₂ hC) (groupCohomology.dualSC SA C).f :=
  isContinuousFixedMap_pre C hX₂ hX₃ hC SA.g

/-- **The second contravariant map `(dualSC SA C).g = (pre SA.f).app C` is a
continuous fixed map** (`dual:abstract`(i), Step 2 / `dual:topological-pairing`(a)).
Companion to `isContinuousFixedMap_dualSC_f`. -/
-- blueprint.tex dual:abstract (i) Step 2 (continuity of `Hom(-,C)` of the resolution)
theorem isContinuousFixedMap_dualSC_g (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    [Module.Finite ℤ SA.X₁] [Module.Finite ℤ SA.X₂]
    (hX₁ : IsDiscrete SA.X₁) (hX₂ : IsDiscrete SA.X₂) (hC : IsLevelCompact C) :
    IsContinuousFixedMap (homRepLevelCompact SA.X₂ C hX₂ hC)
      (homRepLevelCompact SA.X₁ C hX₁ hC) (groupCohomology.dualSC SA C).g :=
  isContinuousFixedMap_pre C hX₁ hX₂ hC SA.f

end TateCohomology
