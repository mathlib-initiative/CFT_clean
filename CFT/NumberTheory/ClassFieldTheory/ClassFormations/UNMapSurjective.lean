/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.SurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjective

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNRelFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn


/-!
# Part 9: group-level surjectivity of the universal-norm map for `cf:tate-les-lc`(i)

For a left-exact sequence `0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules over a
profinite group `G`, the coherent-lift / surjectivity step of
`\label{cf:tate-les-lc}`(i) (blueprint.tex ~7324–7331, whose proof reuses the
`cf:universal-norms` argument at ~7294–7311) is the statement that, under the
*level-compact surjectivity hypothesis* `LevelCompactSurjHyp A A'' j`
(`\label{cf:tate-les-lc-surj}`), the induced map on the **group-level** universal
norms

  `N_G(j) : N_G A = universalNorms A → N_G A'' = universalNorms A''`

(the restriction of the coefficient map `j.hom`, which carries `N_{G/U}C^U` into
`N_{G/U}(C'')^U` by `fhom_mem_normImage`) is **surjective**.  This is the
right-exactness at the `Θ⁰` end of the negative-range Tate long exact sequence.

## The blueprint's actual argument (NOT a profinite section)

The blueprint does **not** obtain this from a continuous set-section of a
profinite term map (which would require total disconnectedness of the whole-layer
terms — a hypothesis `IsLevelCompact` does not, and faithfully must not, encode;
see the extensive negative result recorded on task
`class-formations-6-5-5-5-3-4-3-1-1-2-1-1`).  Instead it uses the Lean-facing
note `cf:universal-norms-lean` (blueprint.tex ~7303–7311): *a cofiltered inverse
limit of nonempty compact Hausdorff spaces is nonempty*.  In Mathlib this is
`nonempty_sections_of_finite_cofiltered_system` / the `CompactSpace` version
(`ContinuousCohomology.nonempty_sections_of_compact_t2_cofiltered_system`).

Concretely one builds, exactly as in `UNSurjective.lean` for the single-module
case, a **relative fibre inverse system** valued in nonempty compact Hausdorff
subsets of the compact layers `C^V`: the fibre at `V` is

  `{ z : C^V | N_{G/V}(z) ∈ N_{G/V}(C''^V) has N_V(j)-image the given `y`-thread }`,

nonempty by the level-compact surjectivity hypothesis (extended from the cofinal
system to all `V`), compact/closed inside the compact `C^V` from `IsLevelCompact`
compact + T2, with continuous norm transitions.  A section of that system
reindexes to a preimage of `y` in `universalNorms A`.

Only the compact + Hausdorff structure recorded by `IsLevelCompact` is used; no
profinite / totally-disconnected structure and no continuous set-section.

## Status

This module states the group-level surjectivity faithfully; the fibre-system
construction and the König gluing are deferred to the covering children of
`class-formations-6-5-5-5-3-4-3-1-1-2-1-1`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {A A'' : Rep.{u} k G}

omit [TotallyDisconnectedSpace G] in
/-- **`cf:tate-les-lc`(i), coherent-lift / surjectivity step.** For level-compact
`A`, `A''` and a map `j : A ⟶ A''`, the level-compact surjectivity hypothesis
`LevelCompactSurjHyp A A'' j` (`cf:tate-les-lc-surj`) makes the induced map on the
group-level universal norms `N_G(j) : universalNorms A → universalNorms A''`
(restriction of `j.hom`, well defined by `fhom_mem_normImage`) surjective.  The
continuity datum `IsContinuousFixedMap hlcA hlcA'' j` is the blueprint's "with
continuous maps" input (needed for fibre compactness; see `UNRelFibreSystem.lean`).

The proof is the cofiltered-nonempty-limit argument of `cf:universal-norms-lean`
(blueprint.tex ~7294–7311), applied to the relative norm-coherent fibre system
over the compact layers `C^V` — *not* a profinite continuous section: a section of
`relFibreFunctor` gives a norm-coherent thread whose common ambient value
`x = N_{G/V}(s_V)` lies in every `normImage A V` (so in `universalNorms A`) and
satisfies `j.hom x = y`. -/
-- blueprint.tex cf:tate-les-lc (i) (surjectivity of `N_G(j)` on the universal norms)
theorem universalNorms_map_surjective (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (j : A ⟶ A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j) (y : A'') (hy : y ∈ universalNorms A'') :
    ∃ x, x ∈ universalNorms A ∧ j.hom x = y := by
  -- The relative fibre inverse system as a `Type u`-valued cofiltered system.
  set F := relFibreFunctor hlcA j y ⋙ forget TopCat with hF
  -- Nonempty set of sections by the compact cofiltered-limit lemma
  -- (`cf:universal-norms-lean`), fed the per-object König facts of
  -- `UNRelFibreSystem.lean`.
  have hsec : F.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system F
      (fun V => (relFibreFunctor hlcA j y).obj V |>.str)
      (fun V => relFibreFunctor_obj_compactSpace hlcA hlcA'' j hf hy V)
      (fun V => relFibreFunctor_obj_t2Space hlcA j y V)
      (fun V => relFibreFunctor_obj_nonempty hlcA j hsurj hy V)
      (fun {V W} f => ((relFibreFunctor hlcA j y).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  -- The single ambient element: the layer norm of the top-layer thread.
  set x : A := ((layerNorm A topOpenNormal (s topOpenNormal).val :
      Rep.quotientToInvariants A (topOpenNormal : OpenNormalSubgroup G).toSubgroup) : A) with hx
  -- Every layer's norm value coincides with `x`: for `V ≤ ⊤` the section
  -- coherence gives `N_{⊤/V}(s_V) = s_⊤`, and `N_{G/⊤}(N_{⊤/V}·) = N_{G/V}·`
  -- (`layerNorm_comp_normTransition`) collapses both to `x`.
  have hVtop : ∀ V : OpenNormalSubgroup G, V ≤ topOpenNormal := fun V _ _ => trivial
  have hxV : ∀ V : OpenNormalSubgroup G,
      ((layerNorm A V (s V).val : Rep.quotientToInvariants A V.toSubgroup) : A) = x := by
    intro V
    have hcoh := hs (homOfLE (hVtop V))
    have hval : layerNormTransition (A := A) (hVtop V) (s V).val
        = (s topOpenNormal).val :=
      congrArg (Subtype.val (p := fun z => z ∈ relFibreSet j y topOpenNormal)) hcoh
    rw [hx, ← hval, layerNorm_comp_normTransition]
  refine ⟨x, ?_, ?_⟩
  · -- `x ∈ universalNorms A`: a norm from every layer, since `x = N_{G/V}(s_V)`.
    rw [mem_universalNorms]
    intro V
    rw [← hxV V]
    exact Submodule.mem_map.mpr ⟨layerNorm A V (s V).val, LinearMap.mem_range_self _ _, rfl⟩
  · -- `j.hom x = y`: the defining fibre condition of the top-layer thread.
    have htop := (s topOpenNormal).property
    rw [mem_relFibreSet] at htop
    rw [hx]
    exact htop

/-! ## The `\UN`-based (honest) universal-norm surjectivity

The existing `universalNorms_map_surjective` is stated under the *flagged-incorrect*
`LevelCompactSurjHyp` (phrased on the whole-group `range (layerNorm)`).  The
two-sided negative-range Tate LES uses instead the faithful hypothesis
`UNSurjHyp A A'' j` (`UNSurjectivityColumn.lean`), phrased over the per-layer
universal norms `\UN_U`.  We prove the `UNSurjHyp`-based analogue by reusing the
same compact cofiltered-limit / König gluing on `relFibreFunctor`, replacing only
the per-layer fibre-nonemptiness input: instead of `LevelCompactSurjHyp` we feed
the `\UN`-level surjectivity `UNNormImageSurjAt A A'' j W` extracted from
`UNSurjHyp` on a cofinal system. -/

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of `j` w.r.t. the finite-layer norm `N_{G/U}`.**  On underlying
values, `j.hom (N_{G/U} z) = N_{G/U}(fixedRepMap j z)`, because `fixedRepMap j` is a
morphism of `G/U`-representations and `N_{G/U} = Representation.norm` commutes with
representation morphisms (`hom_norm_apply`). -/
-- blueprint.tex cf:tate-les-lc (i) (`j` natural w.r.t. `N_{G/U}`)
theorem jhom_layerNorm (A A'' : Rep k G) (j : A ⟶ A'') (U : OpenNormalSubgroup G)
    (z : Rep.quotientToInvariants A U.toSubgroup) :
    j.hom ((layerNorm A U z : Rep.quotientToInvariants A U.toSubgroup) : A)
      = ((layerNorm A'' U ((fixedRepMap A A'' j U.toSubgroup).hom z) :
          Rep.quotientToInvariants A'' U.toSubgroup) : A'') := by
  rw [← fixedRepMap_val A A'' j U (layerNorm A U z)]
  congr 1
  exact hom_norm_apply (fixedRepMap A A'' j U.toSubgroup) z

-- The König gluing below rests only on `universalNorms_limit_surjective`
-- (`[CompactSpace G]`); total disconnectedness of `G` is not needed, so we omit
-- the auto-included `[TotallyDisconnectedSpace G]` to keep this consumable in the
-- residual `Θ⁰` assembly's hypothesis environment
-- (`dual-abstract-htate-flexibility-reroute-1-1-2-1`), which has no such instance.
omit [TotallyDisconnectedSpace G] in
/-- **Every element of the whole-group universal norms `N_G A''` is covered by a
`\UN_W`-element.**  For `y ∈ N_G A''` and any open normal `W`, there is
`yW ∈ \UN_W(A'') = layerUniversalNorms A'' W` with `N_{G/W}(yW) = y`.  Proof: by
`universalNorms_limit_surjective` the natural map `varprojlim_U (A'')^U → N_G A''`
is onto, so `y` lifts to a coherent norm-thread `Y`; its `W`-component `yW`
satisfies `N_{W/V}(Y_V) = yW` for every `V ⊆ W` (hence `yW ∈ \UN_W(A'')`) and
`N_{G/W}(yW) = N_{⊤/W}(yW) = Y_⊤ = y`. -/
-- blueprint.tex cf:tate-les-lc (i) (`N_G A''` covered layerwise by `\UN_W`)
theorem exists_layerUniversalNorms_layerNorm_eq (hlcA'' : IsLevelCompact A'')
    {y : A''} (hy : y ∈ universalNorms A'') (W : OpenNormalSubgroup G) :
    ∃ yW : Rep.quotientToInvariants A'' W.toSubgroup, yW ∈ layerUniversalNorms A'' W ∧
      ((layerNorm A'' W yW : Rep.quotientToInvariants A'' W.toSubgroup) : A'') = y := by
  obtain ⟨Y, hY⟩ := universalNorms_limit_surjective hlcA'' ⟨y, hy⟩
  set yW : Rep.quotientToInvariants A'' W.toSubgroup := Y.val (OrderDual.toDual W) with hyW
  refine ⟨yW, ?_, ?_⟩
  · -- `yW ∈ \UN_W(A'')`: an `N_{W/V}`-norm for every `V ⊆ W`, by thread coherence.
    rw [mem_layerUniversalNorms]
    rintro ⟨V, hVW⟩
    have hcoh := ((mem_layerNormLimit A'').mp Y.property)
      (i := OrderDual.toDual W) (j := OrderDual.toDual V)
      (OrderDual.toDual_le_toDual.mpr hVW)
    exact ⟨Y.val (OrderDual.toDual V), hcoh⟩
  · -- value: `N_{G/W}(yW) = N_{⊤/W}(yW) = Y_⊤ = y`.
    have htop : ((Y.val (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G)) :
        Rep.quotientToInvariants A'' (OrderDual.ofDual (OrderDual.toDual
          (topOpenNormal : OpenNormalSubgroup G))).toSubgroup) : A'') = y :=
      (layerNormLimitToUniversal_coe A'' Y).symm.trans (congrArg Subtype.val hY)
    have hle : W ≤ (topOpenNormal : OpenNormalSubgroup G) := fun g _ => Subgroup.mem_top g
    have hcoh := ((mem_layerNormLimit A'').mp Y.property)
      (i := OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))
      (j := OrderDual.toDual W) (OrderDual.toDual_le_toDual.mpr hle)
    have hval : ((layerNormTransition (A := A'') hle yW :
        Rep.quotientToInvariants A'' (topOpenNormal : OpenNormalSubgroup G).toSubgroup) : A'')
        = ((Y.val (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G)) :
            Rep.quotientToInvariants A'' (OrderDual.ofDual (OrderDual.toDual
              (topOpenNormal : OpenNormalSubgroup G))).toSubgroup) : A'') :=
      congrArg Subtype.val hcoh
    rw [layerNormTransition_top_coe A'' W hle yW] at hval
    rw [hval]; exact htop

omit [TotallyDisconnectedSpace G] in
/-- **Per-layer relative-fibre nonemptiness from `UNSurjHyp`.**  This is the
honest replacement for `relFibreFunctor_obj_nonempty`/`relFibreSet_nonempty`
(which consume `LevelCompactSurjHyp`).  Given `V`, pick a cofinal `W ≤ V` with
`\UN`-surjectivity `UNNormImageSurjAt A A'' j W`; cover `y` by
`yW ∈ \UN_W(A'')` (`exists_layerUniversalNorms_layerNorm_eq`), lift it through
`unNormImageMap` to `xW ∈ \UN_W(A)`, and check `xW ∈ relFibreSet j y W` via
`jhom_layerNorm`.  Push forward along `relFibreMap_mem` (`W ≤ V`). -/
-- blueprint.tex cf:tate-les-lc (i) (fibre nonempty from the `\UN` surjectivity hypothesis)
theorem relFibreSet_nonempty_unSurjHyp (hlcA'' : IsLevelCompact A'') (j : A ⟶ A'')
    (h : UNSurjHyp A A'' j) {y : A''} (hy : y ∈ universalNorms A'')
    (V : OpenNormalSubgroup G) :
    (relFibreSet j y V).Nonempty := by
  obtain ⟨S, hcof, hSsurj⟩ := exists_cofinal_unNormImageSurj A A'' j h
  obtain ⟨W, hWS, hWV⟩ := hcof V
  obtain ⟨yW, hyWmem, hyWval⟩ := exists_layerUniversalNorms_layerNorm_eq hlcA'' hy W
  -- `\UN`-surjectivity at `W`: lift `yW ∈ \UN_W(A'')` to `xW ∈ \UN_W(A)`.
  have hsurjW := hSsurj W hWS
  rw [UNNormImageSurjAt] at hsurjW
  obtain ⟨xW, hxW⟩ := hsurjW ⟨yW, hyWmem⟩
  set z : A.quotientToInvariants W.toSubgroup := (xW : A.quotientToInvariants W.toSubgroup) with hz
  have hfz : (fixedRepMap A A'' j W.toSubgroup).hom z = yW := by
    have h1 := congrArg
      (fun t : layerUniversalNorms A'' W => (t : Rep.quotientToInvariants A'' W.toSubgroup)) hxW
    rw [unNormImageMap_coe] at h1
    exact h1
  have hwW : z ∈ relFibreSet j y W := by
    rw [mem_relFibreSet, jhom_layerNorm A A'' j W z, hfz, hyWval]
  exact ⟨layerNormTransition (A := A) hWV z, relFibreMap_mem hWV hwW⟩

omit [TotallyDisconnectedSpace G] in
/-- **`cf:tate-les-lc`(i), honest surjectivity step over `\UN`.**  For
level-compact `A`, `A''` and `j : A ⟶ A''`, the *faithful* level-compact
surjectivity hypothesis `UNSurjHyp A A'' j` (`cf:tate-les-lc`(i), phrased over the
per-layer universal norms `\UN`) makes the induced map on the group-level
universal norms `N_G(j) : N_G A → N_G A''` surjective.  Same König gluing on
`relFibreFunctor` as `universalNorms_map_surjective`, but with the fibre
nonemptiness supplied by `relFibreSet_nonempty_unSurjHyp` (the `\UN` surjectivity)
instead of `LevelCompactSurjHyp`. -/
-- blueprint.tex cf:tate-les-lc (i) (N_G(j) surjective on universal norms,
--   from the \UN surjectivity hypothesis)
theorem universalNorms_map_surjective_unSurjHyp (hlcA : IsLevelCompact A)
    (hlcA'' : IsLevelCompact A'') (j : A ⟶ A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (h : UNSurjHyp A A'' j) (y : A'') (hy : y ∈ universalNorms A'') :
    ∃ x, x ∈ universalNorms A ∧ j.hom x = y := by
  set F := relFibreFunctor hlcA j y ⋙ forget TopCat with hF
  have hsec : F.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system F
      (fun V => (relFibreFunctor hlcA j y).obj V |>.str)
      (fun V => relFibreFunctor_obj_compactSpace hlcA hlcA'' j hf hy V)
      (fun V => relFibreFunctor_obj_t2Space hlcA j y V)
      (fun V => (relFibreSet_nonempty_unSurjHyp hlcA'' j h hy V).to_subtype)
      (fun {V W} f => ((relFibreFunctor hlcA j y).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  set x : A := ((layerNorm A topOpenNormal (s topOpenNormal).val :
      Rep.quotientToInvariants A (topOpenNormal : OpenNormalSubgroup G).toSubgroup) : A) with hx
  have hVtop : ∀ V : OpenNormalSubgroup G, V ≤ topOpenNormal := fun V _ _ => trivial
  have hxV : ∀ V : OpenNormalSubgroup G,
      ((layerNorm A V (s V).val : Rep.quotientToInvariants A V.toSubgroup) : A) = x := by
    intro V
    have hcoh := hs (homOfLE (hVtop V))
    have hval : layerNormTransition (A := A) (hVtop V) (s V).val
        = (s topOpenNormal).val :=
      congrArg (Subtype.val (p := fun z => z ∈ relFibreSet j y topOpenNormal)) hcoh
    rw [hx, ← hval, layerNorm_comp_normTransition]
  refine ⟨x, ?_, ?_⟩
  · rw [mem_universalNorms]
    intro V
    rw [← hxV V]
    exact Submodule.mem_map.mpr ⟨layerNorm A V (s V).val, LinearMap.mem_range_self _ _, rfl⟩
  · have htop := (s topOpenNormal).property
    rw [mem_relFibreSet] at htop
    rw [hx]
    exact htop

end ClassFieldTheory
