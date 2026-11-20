/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNormLimits

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibleFamilyResidual

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProduct

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# NORM-SIDE surjectivity fibre system: `layerNormLimit A ↠ layerNormLimit A''`

This firewall-clean helper supplies the *existence* half of the norm-side
compact-varprojlim surjectivity consumed by
`layerNormLimitMap_surjective`
(`CFT/ClassFormations/TateLESLimitExactNormSideExact.lean`).  For a left-exact
sequence of level-compact `G`-modules `0 → A' →ⁱ A →ʲ A''` with continuity data
and the faithful level surjectivity hypothesis `UNSurjHyp A A'' j`, every coherent
norm family `z ∈ layerNormLimit A''` is the `j`-image of a coherent norm family
`x ∈ layerNormLimit A`.

The proof is the direct compact-fibre König argument (mirroring
`universalNorms_limit_surjective`, `UNSurjective.lean`), avoiding the categorical
`limit ↔ AddInvLim` transport:

* the fibre `normSurjFibreSet z U = { y ∈ A^U | N_U(j)(y) = z_U }` is a *closed*
  (`normSurjFibreSet_isClosed`) — hence compact — Hausdorff subspace of the
  level-compact layer `A^U`;
* it is *nonempty* at **every** `U` (`normSurjFibre_nonempty`): the faithful
  cofinal level surjectivity `UNSurjHyp` produces a preimage at some cofinal
  `V ≤ U` (each `z_V` is a universal norm by coherence of `z`), and the norm
  transition `N_{U/V}` pushes it into the fibre over `U` by `j`-naturality
  (`fixedRepMap_layerNormTransition`) and coherence of `z`;
* the norm transitions carry fibres into fibres (`normSurjFibreMap_mem`), so the
  fibres assemble into a `TopCat`-valued cofiltered inverse system
  `normSurjFibreFunctor` whose section — obtained from
  `nonempty_sections_of_compact_t2_cofiltered_system` — reindexes to the sought
  coherent family `x`.

## Firewall (LOAD-BEARING)

Transitively clean of `TateLESThreadSourceVanish`, `UNRelNegOneFibreCofinal`,
`NegOneNormImageProductDescent`, `NegOneUniversalNormDescentML`,
`NegOneNormPreimageASubStep2`, `NegOneNormKernelMLCore`,
`NegOneFibreNonemptyBelowBarrier` (verified by transitive-import grep).

-- blueprint.tex cf:tate-les-lc-surj (level SES `0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0`)
-- blueprint.tex cf:flexibility (varprojlim surjectivity / `R¹lim = 0` on compact groups)
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-! ## The forward-indexed target family -/

/-- The coherent family `z ∈ layerNormLimit A''` reindexed to the *forward*
(non-dual) index: `normLimitForward z U : A''^U` is the `U`-component of `z`.
Working with this reindexed family keeps the layer types syntactically equal to
`fixedRep A'' U.toSubgroup` (rather than `fixedRep A'' (ofDual (toDual U))…`),
which the `ofDual`/`toDual` round-trip would otherwise obscure. -/
-- blueprint.tex cf:universal-norms (`varprojlim_U` component projection)
def normLimitForward (A'' : Rep.{u} k G) (z : layerNormLimit A'')
    (U : OpenNormalSubgroup G) : Rep.quotientToInvariants A'' U.toSubgroup :=
  z.val (OrderDual.toDual U)

attribute [implicit_reducible] normLimitForward

/-- **Coherence of the forward family**: for `V ≤ U` the norm transition
`N_{U/V}` sends the `V`-component to the `U`-component. -/
-- blueprint.tex cf:universal-norms (coherence `N_{U/V}(z_V) = z_U`)
theorem normLimitForward_transition (A'' : Rep.{u} k G) (z : layerNormLimit A'')
    {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    layerNormTransition (A := A'') h (normLimitForward A'' z V)
      = normLimitForward A'' z U := by
  have hh : (OrderDual.toDual U : (OpenNormalSubgroup G)ᵒᵈ) ≤ OrderDual.toDual V :=
    OrderDual.toDual_le_toDual.mpr h
  obtain ⟨x, hx⟩ := z
  rw [layerNormLimit, mem_AddInvLim] at hx
  exact hx hh

/-! ## The `j`-preimage fibre set -/

/-- The fibre set inside the layer `A^U`: the elements `y` whose `j`-image
`N_U(j)(y) = (fixedRepMap j)(y)` equals the `U`-component `z_U` of the target
coherent family `z ∈ layerNormLimit A''`. -/
-- blueprint.tex cf:tate-les-lc-surj (fibre `N_U(j)⁻¹({z_U})` in the layer A^U)
def normSurjFibreSet (A A'' : Rep.{u} k G) (j : A ⟶ A'') (z : layerNormLimit A'')
    (U : OpenNormalSubgroup G) : Set (Rep.quotientToInvariants A U.toSubgroup) :=
  {y | (fixedRepMap A A'' j U.toSubgroup).hom y = normLimitForward A'' z U}

attribute [implicit_reducible] normSurjFibreSet

/-- Each `U`-component `z_U` of a coherent norm family `z ∈ layerNormLimit A''` is
a per-layer universal norm: by coherence, `z_U = N_{U/W}(z_W)` for every `W ≤ U`. -/
-- blueprint.tex cf:universal-norms (coherent families land in the universal norms)
theorem layerNormLimit_val_mem_universalNorms (A'' : Rep.{u} k G) (z : layerNormLimit A'')
    (U : OpenNormalSubgroup G) :
    normLimitForward A'' z U ∈ layerUniversalNorms A'' U := by
  rw [mem_layerUniversalNorms]
  rintro ⟨W, hWU⟩
  exact ⟨normLimitForward A'' z W, normLimitForward_transition A'' z hWU⟩

/-- **The fibre is nonempty at every `U`.**  Using the faithful cofinal level
surjectivity `UNSurjHyp A A'' j`, pick `V ∈ S` with `V ≤ U`.  Then `z_V` is a
universal norm (`layerNormLimit_val_mem_universalNorms`), so surjectivity of
`N_V(j)` at `V` yields `w ∈ \UN_V(A)` with `N_V(j)(w) = z_V`; the norm transition
`y := N_{U/V}(w)` lies in the fibre over `U`, because
`N_U(j)(N_{U/V}(w)) = N_{U/V}(N_V(j)(w)) = N_{U/V}(z_V) = z_U` by
`j`-naturality (`fixedRepMap_layerNormTransition`) and coherence of `z`. -/
-- blueprint.tex cf:tate-les-lc-surj (fibre nonempty at every level)
theorem normSurjFibre_nonempty (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    (hUN : UNSurjHyp A A'' j) (z : layerNormLimit A'') (U : OpenNormalSubgroup G) :
    (normSurjFibreSet A A'' j z U).Nonempty := by
  obtain ⟨S, hcof, hsurj⟩ := exists_cofinal_unNormImageSurj A A'' j hUN
  obtain ⟨V, hVS, hVU⟩ := hcof U
  have hmem : normLimitForward A'' z V ∈ layerUniversalNorms A'' V :=
    layerNormLimit_val_mem_universalNorms A'' z V
  have hsurjV := hsurj V hVS
  rw [UNNormImageSurjAt] at hsurjV
  obtain ⟨w, hw⟩ := hsurjV ⟨normLimitForward A'' z V, hmem⟩
  -- `N_V(j)(w) = z_V` on underlying values
  have hwval : (fixedRepMap A A'' j V.toSubgroup).hom (w : layerUniversalNorms A V)
      = normLimitForward A'' z V := by
    have h1 : ((unNormImageMap A A'' j V w : layerUniversalNorms A'' V) :
        Rep.quotientToInvariants A'' V.toSubgroup)
        = (fixedRepMap A A'' j V.toSubgroup).hom (w : layerUniversalNorms A V) :=
      unNormImageMap_coe A A'' j V w
    apply Subtype.ext
    rw [← h1, hw]
  -- push `w` forward along `N_{U/V}`
  refine ⟨layerNormTransition (A := A) hVU (w : layerUniversalNorms A V), ?_⟩
  simp only [normSurjFibreSet, Set.mem_ofPred_eq]
  apply Subtype.ext
  rw [fixedRepMap_layerNormTransition A A'' j hVU (w : layerUniversalNorms A V), hwval]
  exact congrArg Subtype.val (normLimitForward_transition A'' z hVU)

/-- The norm transition `N_{U/V}` carries the fibre over `V` into the fibre over
`U`, by `j`-naturality (`fixedRepMap_layerNormTransition`) and coherence of `z`. -/
-- blueprint.tex cf:tate-les-lc-surj (transition well defined into the fibre)
theorem normSurjFibreMap_mem (A A'' : Rep.{u} k G) (j : A ⟶ A'') {z : layerNormLimit A''}
    {V U : OpenNormalSubgroup G} (h : V ≤ U) {y : Rep.quotientToInvariants A V.toSubgroup}
    (hy : y ∈ normSurjFibreSet A A'' j z V) :
    layerNormTransition (A := A) h y ∈ normSurjFibreSet A A'' j z U := by
  simp only [normSurjFibreSet, Set.mem_ofPred_eq] at hy ⊢
  apply Subtype.ext
  rw [fixedRepMap_layerNormTransition A A'' j h y, hy]
  exact congrArg Subtype.val (normLimitForward_transition A'' z h)

/-! ## Compact topology on the fibres -/

/-- The fibre is **closed** (hence compact) in the layer: it is the preimage
`N_U(j)⁻¹({z_U})` of a point under the continuous layer map `N_U(j)` (continuous
by `hj`) into the Hausdorff layer `A''^U` (`hA''.t2Space`). -/
-- blueprint.tex cf:tate-les-lc-surj (fibre closed)
theorem normSurjFibreSet_isClosed (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    {hA : IsLevelCompact A} {hA'' : IsLevelCompact A''}
    (hj : IsContinuousFixedMap hA hA'' j) (z : layerNormLimit A'')
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (flexFactorTopology hA U) (normSurjFibreSet A A'' j z U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hA U
  let tU'' : TopologicalSpace (Rep.quotientToInvariants A'' U.toSubgroup) :=
    flexFactorTopology hA'' U
  have : T2Space (Rep.quotientToInvariants A'' U.toSubgroup) := hA''.t2Space U.toOpenSubgroup
  have hcont : @Continuous _ _ (flexFactorTopology hA U) (flexFactorTopology hA'' U)
      (fun y => (fixedRepMap A A'' j U.toSubgroup).hom y) := isContinuousFixedMap_iff.mp hj U
  rw [normSurjFibreSet]
  exact isClosed_eq hcont continuous_const

/-! ## The fibre inverse system -/

/-- The fibre object as a bundled topological space: the subspace
`↥(normSurjFibreSet z U)` of the layer `A^U`, with the level-compact layer
topology. -/
-- blueprint.tex cf:tate-les-lc-surj (fibre object N_U(j)⁻¹(z_U))
noncomputable def normSurjFibreObj (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    (hA : IsLevelCompact A) (z : layerNormLimit A'') (U : OpenNormalSubgroup G) :
    TopCat.{u} :=
  letI : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hA U
  TopCat.of ↥(normSurjFibreSet A A'' j z U)

attribute [implicit_reducible] normSurjFibreObj

/-- The **fibre functor** `F : OpenNormalSubgroup G ⥤ TopCat`, sending
`U ↦ ↥(normSurjFibreSet z U)` (with the layer subspace topology) and a morphism
`V ⟶ U` (`V ≤ U`) to the norm transition `N_{U/V}` restricted to the fibres —
well defined by `normSurjFibreMap_mem`, continuous by
`continuous_layerNormTransition`, functorial by `layerNormTransition_self` /
`layerNormTransition_comp`.  Sections are coherent norm families in the fibres. -/
-- blueprint.tex cf:tate-les-lc-surj (fibre inverse system)
noncomputable def normSurjFibreFunctor (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    (hA : IsLevelCompact A) (z : layerNormLimit A'') :
    OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj U := normSurjFibreObj A A'' j hA z U
  map {V U} f :=
    letI tV : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) := flexFactorTopology hA V
    letI tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hA U
    TopCat.ofHom
      { toFun := fun y =>
          ⟨layerNormTransition (A := A) (leOfHom f) y.val,
            normSurjFibreMap_mem A A'' j (leOfHom f) y.property⟩
        continuous_toFun :=
          ((continuous_layerNormTransition hA (leOfHom f)).comp
            continuous_subtypeVal).subtype_mk _ }
  map_id U := by
    apply TopCat.ext
    intro y
    exact Subtype.ext (layerNormTransition_self (A := A) y.val)
  map_comp {V₁ V₂ V₃} f g := by
    apply TopCat.ext
    intro y
    exact Subtype.ext (layerNormTransition_comp (leOfHom f) (leOfHom g) y.val).symm

attribute [implicit_reducible] normSurjFibreFunctor

/-! ## Per-object König inputs -/

theorem normSurjFibreFunctor_obj_nonempty (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    (hA : IsLevelCompact A) (hUN : UNSurjHyp A A'' j)
    (z : layerNormLimit A'') (U : OpenNormalSubgroup G) :
    Nonempty ((normSurjFibreFunctor A A'' j hA z).obj U) :=
  (normSurjFibre_nonempty A A'' j hUN z U).to_subtype

theorem normSurjFibreFunctor_obj_compactSpace (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    {hA : IsLevelCompact A} {hA'' : IsLevelCompact A''}
    (hj : IsContinuousFixedMap hA hA'' j)
    (z : layerNormLimit A'') (U : OpenNormalSubgroup G) :
    CompactSpace ((normSurjFibreFunctor A A'' j hA z).obj U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hA U
  have : CompactSpace (Rep.quotientToInvariants A U.toSubgroup) := hA.compactSpace U.toOpenSubgroup
  have hcompact : IsCompact (normSurjFibreSet A A'' j z U) :=
    (normSurjFibreSet_isClosed A A'' j hj z U).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

theorem normSurjFibreFunctor_obj_t2Space (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    (hA : IsLevelCompact A) (z : layerNormLimit A'') (U : OpenNormalSubgroup G) :
    T2Space ((normSurjFibreFunctor A A'' j hA z).obj U) := by
  let tU : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) := flexFactorTopology hA U
  have : T2Space (Rep.quotientToInvariants A U.toSubgroup) := hA.t2Space U.toOpenSubgroup
  exact inferInstanceAs (T2Space ↥(normSurjFibreSet A A'' j z U))

/-! ## The surjectivity existence statement -/

/-- **Existence half of the norm-side surjectivity.**  Every coherent norm family
`z ∈ layerNormLimit A''` is the `j`-image (componentwise `fixedRepMap j`) of a
coherent norm family `x ∈ layerNormLimit A`.  This is the direct compact-fibre
König argument on `normSurjFibreFunctor`. -/
-- blueprint.tex cf:tate-les-lc-surj (varprojlim surjectivity `\UN A ↠ \UN A''`)
theorem exists_layerNormLimit_j_preimage (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    {hA : IsLevelCompact A} {hA'' : IsLevelCompact A''}
    (hj : IsContinuousFixedMap hA hA'' j)
    (hUN : UNSurjHyp A A'' j) (z : layerNormLimit A'') :
    ∃ x : layerNormLimit A, ∀ U : (OpenNormalSubgroup G)ᵒᵈ,
      (fixedRepMap A A'' j (OrderDual.ofDual U).toSubgroup).hom (x.val U)
        = z.val U := by
  set F := normSurjFibreFunctor A A'' j hA z ⋙ forget TopCat with hF
  have hsec : F.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system F
      (fun V => (normSurjFibreFunctor A A'' j hA z).obj V |>.str)
      (fun V => normSurjFibreFunctor_obj_compactSpace A A'' j hj z V)
      (fun V => normSurjFibreFunctor_obj_t2Space A A'' j hA z V)
      (fun V => normSurjFibreFunctor_obj_nonempty A A'' j hA hUN z V)
      (fun {V W} f => ((normSurjFibreFunctor A A'' j hA z).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  set x : ∀ i : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual i).toSubgroup :=
    fun i => (s (OrderDual.ofDual i)).val with hx
  have hmem : x ∈ layerNormLimit A := by
    rw [layerNormLimit, mem_AddInvLim]
    intro i j' h
    have hVU : (OrderDual.ofDual j' : OpenNormalSubgroup G) ≤ OrderDual.ofDual i :=
      OrderDual.ofDual_le_ofDual.mpr h
    have hcoh := hs (homOfLE hVU)
    exact congrArg
      (Subtype.val (p := fun y => y ∈ normSurjFibreSet A A'' j z (OrderDual.ofDual i)))
      hcoh
  refine ⟨⟨x, hmem⟩, ?_⟩
  intro i
  have hfib := (s (OrderDual.ofDual i)).property
  simp only [normSurjFibreSet, Set.mem_ofPred_eq] at hfib
  simpa only [hx, normLimitForward, OrderDual.toDual_ofDual] using hfib

end ClassFieldTheory
