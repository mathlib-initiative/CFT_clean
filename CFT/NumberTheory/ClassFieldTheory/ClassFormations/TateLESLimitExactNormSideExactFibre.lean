/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactNormSideSurjFibre

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# NORM-SIDE middle-exactness fibre system: `ker(j-induced) = range(i-induced)`

This firewall-clean helper supplies the hard (`⇒`) half of the norm-side
middle-exactness consumed by `layerNormLimitMap_exact`
(`CFT/ClassFormations/TateLESLimitExactNormSideExact.lean`).  For a left-exact
sequence of level-compact `G`-modules `0 → A' →ⁱ A →ʲ A''` with continuity data,
a complex hypothesis `i ≫ j = 0`, and levelwise middle-exactness of the
universal-norm maps
`hmid : ∀ U, Function.Exact (unNormImageMap A' A i U) (unNormImageMap A A'' j U)`,
every coherent norm family `x ∈ layerNormLimit A` that is killed levelwise by the
`j`-induced layer map is the `i`-image of a coherent norm family
`y ∈ layerNormLimit A'`.

The proof reuses the *general* compact-fibre König machinery already built for the
surjectivity child (`normSurjFibreSet`, `normSurjFibreFunctor`,
`normSurjFibreSet_isClosed`, and the compact/`T2` object lemmas in
`TateLESLimitExactNormSideSurjFibre.lean`): those declarations are polymorphic in
the map and target family, so they specialise verbatim to `(A' A i x)` — the fibre
`normSurjFibreSet A' A i x U = { w ∈ A'^U | N_U(i)(w) = x_U }`.  The only new input
is `normImageFibre_nonempty`: at every level `U`, `x_U` is a per-layer universal
norm (`layerNormLimit_val_mem_universalNorms`) lying in `ker(N_U j)`, so levelwise
middle-exactness (`hmid`) produces an `N_U(i)`-preimage.

## Firewall (LOAD-BEARING)

Transitively clean of `TateLESThreadSourceVanish`, `UNRelNegOneFibreCofinal`,
`NegOneNormImageProductDescent`, `NegOneUniversalNormDescentML`,
`NegOneNormPreimageASubStep2`, `NegOneNormKernelMLCore`,
`NegOneFibreNonemptyBelowBarrier` (verified by transitive-import grep; the imports
are the same firewall-clean set consumed by the surjectivity fibre helper).

-- blueprint.tex cf:tate-les-lc-surj (level SES `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`)
-- blueprint.tex cf:flexibility (varprojlim exactness / `R¹lim = 0` on compact groups)
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  -- Widened to profinite `G` (piece (B.P0), task ...-2-1-1-2-1): threads
  -- `[TotallyDisconnectedSpace G]` down the substrate chain so the snake-δ
  -- route to `unDescent_universalNorms_of_substrate` is consumable.  Every
  -- concrete instance is a profinite Galois group, so this narrows nothing.
  [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **The `i`-image fibre is nonempty at every level.**  Fix `U`.  The
`U`-component `x_U = normLimitForward A x U` of a coherent norm family
`x ∈ layerNormLimit A` is killed levelwise by the plain fixed-point map
`N_U(j) = fixedRepMap A A'' j U` (`hx0`).  Plain **fixed-point-tower**
middle-exactness `hmid U`
(`ker(fixedRepMap j) = range(fixedRepMap i)` on `A^U`) then yields directly a
plain `U`-fixed vector `w : A'^U` with `fixedRepMap i (w) = x_U`, which IS the
defining fibre condition of `normSurjFibreSet A' A i x U`.

**Route-B re-architecture (task ...-deltavanish-routeB-fixedpointmid).**  This
lemma previously consumed the `\UN`-layer exactness
`Function.Exact (unNormImageMap A' A i U) (unNormImageMap A A'' j U)`, which is a
genuine per-layer divisibility/Mittag–Leffler statement needing middle-`A`
`hdiv` (and is refuted by the `C₂/𝔽₂` char-2 counter-model).  The fibre set
`normSurjFibreSet A' A i x U = { w ∈ A'^U | fixedRepMap i (w) = x_U }` lives over
the PLAIN fixed points `A'^U`, so only PLAIN fixed-point-tower exactness is
needed — which is `hdiv`-FREE (it is left-exactness of the invariants functor
applied to `0 → A' → A → A''`).  The `hdiv` content is thereby isolated entirely
in the norm-kernel lift `exists_normKerLimit_lift_of_substrate`. -/
-- blueprint.tex cf:flexibility (plain fixed-point levelwise middle-exactness:
--   ker(fixedRepMap j) = range(fixedRepMap i) on `A^U`)
theorem normImageFibre_nonempty (A' A A'' : Rep.{u} k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hmid : ∀ U : OpenNormalSubgroup G,
      Function.Exact (fixedRepMap A' A i U.toSubgroup).hom
        (fixedRepMap A A'' j U.toSubgroup).hom)
    (x : layerNormLimit A)
    (hx0 : ∀ U : OpenNormalSubgroup G,
      (fixedRepMap A A'' j U.toSubgroup).hom (normLimitForward A x U) = 0)
    (U : OpenNormalSubgroup G) :
    (normSurjFibreSet A' A i x U).Nonempty := by
  -- Plain fixed-point-tower middle-exactness at `U`: the `j`-killed `U`-fixed
  -- vector `x_U` is the `fixedRepMap i`-image of a plain `U`-fixed vector `w`.
  obtain ⟨w, hw⟩ := ((hmid U) (normLimitForward A x U)).mp (hx0 U)
  -- `hw : fixedRepMap i (w) = x_U` is exactly membership in the fibre.
  exact ⟨w, hw⟩

omit [TotallyDisconnectedSpace G] in
/-- **Existence half of the norm-side middle-exactness.**  If every fibre
`normSurjFibreSet A' A i x U` is nonempty, then the coherent norm family
`x ∈ layerNormLimit A` is the `i`-image (componentwise `fixedRepMap i`) of a
coherent norm family `y ∈ layerNormLimit A'`.  This is the direct compact-fibre
König argument on `normSurjFibreFunctor A' A i hA' x` (identical in shape to
`exists_layerNormLimit_j_preimage`, with the fibre nonemptiness supplied as an
explicit hypothesis rather than via `UNSurjHyp`). -/
-- blueprint.tex cf:flexibility (varprojlim exactness `range(i-induced) = ker(j-induced)`)
theorem exists_layerNormLimit_i_preimage_of_fibre_nonempty (A' A : Rep.{u} k G)
    (i : A' ⟶ A) {hA' : IsLevelCompact A'} {hA : IsLevelCompact A}
    (hi : IsContinuousFixedMap hA' hA i) (x : layerNormLimit A)
    (hne : ∀ U : OpenNormalSubgroup G, (normSurjFibreSet A' A i x U).Nonempty) :
    ∃ y : layerNormLimit A', ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      (fixedRepMap A' A i (OrderDual.ofDual U).toSubgroup).hom (y.val U)
        = x.val U := by
  set F := normSurjFibreFunctor A' A i hA' x ⋙ forget TopCat with hF
  have hsec : F.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system F
      (fun V => (normSurjFibreFunctor A' A i hA' x).obj V |>.str)
      (fun V => normSurjFibreFunctor_obj_compactSpace A' A i hi x V)
      (fun V => normSurjFibreFunctor_obj_t2Space A' A i hA' x V)
      (fun V => (hne V).to_subtype)
      (fun {V W} f => ((normSurjFibreFunctor A' A i hA' x).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  set y : ∀ iU : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A' (OrderDual.ofDual iU).toSubgroup :=
    fun iU => (s (OrderDual.ofDual iU)).val with hy
  have hmem : y ∈ layerNormLimit A' := by
    rw [layerNormLimit, mem_AddInvLim]
    intro iU jU h
    have hVU : (OrderDual.ofDual jU : OpenNormalSubgroup G) ≤ OrderDual.ofDual iU :=
      OrderDual.ofDual_le_ofDual.mpr h
    have hcoh := hs (homOfLE hVU)
    exact congrArg
      (Subtype.val (p := fun w => w ∈ normSurjFibreSet A' A i x (OrderDual.ofDual iU)))
      hcoh
  refine ⟨⟨y, hmem⟩, ?_⟩
  intro iU
  have hfib := (s (OrderDual.ofDual iU)).property
  simp only [normSurjFibreSet, Set.mem_ofPred_eq] at hfib
  simpa only [hy, normLimitForward, OrderDual.toDual_ofDual] using hfib

end ClassFieldTheory
