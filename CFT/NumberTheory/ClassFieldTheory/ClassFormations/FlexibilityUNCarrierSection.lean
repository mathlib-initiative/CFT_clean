/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNCarrierHomologyCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualUNInclusionLayerCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityUNCarrierDescent


/-!
# König / compact cofiltered-limit core on the UN carrier

This leaf module hosts the genuine inverse-limit content of the
presentation-transport bridge, relocated out of
`CFT/ClassFormations/FlexibilityUNCarrierBridge.lean` so that its proof may use
the compact-Hausdorff UN homology-carrier topology `unHomologyCarrierTopology`
and the transition/inclusion continuity lemmas
(`layerUniversalNormsTransitionHomology_continuous`,
`unLayer_continuous_inclusionHomologyMap`), all of which live in
`CFT/ClassFormations/UNCarrierHomologyCompact.lean` — a module that **imports**
the bridge.  Stating these theorems in the bridge would create an import cycle
(bridge → UNCarrierHomologyCompact → bridge); relocating them to this leaf
module (new → UNCarrierHomologyCompact → bridge) resolves it.

## What this provides

* `flexibilityLimit_UNcarrier_coherent_section` (proof deferred) — the König /
  Mittag-Leffler compact-limit core: a cofiltered system of nonempty compact
  Hausdorff fibres over `OpenNormalSubgroupᵒᵈ` admits a coherent section.
* `flexibilityLimit_UNcarrier_coherent_lift` — reduces the coherent lift of a
  killed flexibility thread to the compact-limit section.
* `flexibilityLimit_UNcarrier_bridge` — the coherent UN-carrier family attached
  to a killed flexibility thread, the input to
  `layerUniversalNormsTransitionHomology_ker_descent`.

## Mathematical content (blueprint `cf:flexibility`, `i ≤ -2`)

See `FlexibilityUNCarrierBridge.lean` for the full narrative; the compact-limit
input is compactness of the degree-`n` UN homology carriers
(`IsLevelCompact A` / `unHomologyCarrierTopology`).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

section UNCarrierSection

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **Identity (functoriality) of `layerUniversalNormsTransitionHomology`**
(`\label{cf:flexibility}`, UN-side general-degree König fibre system, `i ≤ -2`).
Over the trivial layer `V = V` the UN homology-carrier norm transition is the
identity on `Hₙ(G/V, UN_V(A))`.  UN analogue of `layerNormTransitionHomology_self`
(`LayerNormTransitionHomologyFunctoriality.lean`); reduces to the trivial-layer
identity of the restricted deflation `restrictedDeflationHomologyLE_self_transport`
together with the trivial third-isomorphism transport `infTransEquiv V V`. -/
-- blueprint.tex cf:flexibility (UN-side transition self, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem layerUniversalNormsTransitionHomology_self {V : OpenNormalSubgroup G}
    (n : ℕ) [NeZero n] :
    layerUniversalNormsTransitionHomology (A := A) (le_refl (V : Subgroup G)) n
      = 𝟙 (groupHomology (layerUniversalNormsRep A V) n) := by
  unfold layerUniversalNormsTransitionHomology
  exact restrictedDeflationHomologyLE_self_transport (layerUniversalNorms A V)
    (layerUniversalNorms_le_comap A V) (layerUniversalNorms_transition_le (le_refl V)) n

/-- **Composition (functoriality) of `layerUniversalNormsTransitionHomology`**,
applied form (`\label{cf:flexibility}`, `i ≤ -2`).  For a nested chain
`W ≤ V ≤ U` the two UN homology-carrier norm transitions compose on elements.  UN
analogue of `layerNormTransitionHomology_comp_apply` (`HomologyFibreSet.lean`);
reduces to the composition law of the restricted deflation transition together
with third-isomorphism transport functoriality. -/
-- blueprint.tex cf:flexibility (UN-side transition comp, applied form, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem layerUniversalNormsTransitionHomology_comp {W V U : OpenNormalSubgroup G}
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (n : ℕ) [NeZero n] :
    layerUniversalNormsTransitionHomology (A := A) hWV n
        ≫ layerUniversalNormsTransitionHomology (A := A) hVU n
      = layerUniversalNormsTransitionHomology (A := A) (hWV.trans hVU) n := by
  unfold layerUniversalNormsTransitionHomology
  simp only [Category.assoc]
  exact restrictedDeflationHomologyLE_comp_layer hWV hVU
    (layerUniversalNorms A W) (layerUniversalNorms A V) (layerUniversalNorms A U)
    (layerUniversalNorms_le_comap A W) (layerUniversalNorms_le_comap A V)
    (layerUniversalNorms_le_comap A U) (layerUniversalNorms_transition_le hWV)
    (layerUniversalNorms_transition_le hVU) (layerUniversalNorms_transition_le (hWV.trans hVU)) n

theorem layerUniversalNormsTransitionHomology_comp_apply {W V U : OpenNormalSubgroup G}
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (n : ℕ) [NeZero n]
    (y : groupHomology (layerUniversalNormsRep A W) n) :
    (layerUniversalNormsTransitionHomology (A := A) hVU n).hom
        ((layerUniversalNormsTransitionHomology (A := A) hWV n).hom y)
      = (layerUniversalNormsTransitionHomology (A := A) (hWV.trans hVU) n).hom y := by
  have h := layerUniversalNormsTransitionHomology_comp (A := A) hWV hVU n
  have := congrArg (fun m => (ModuleCat.Hom.hom m) y) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this

/-- **The UN-carrier König fibre object** at `U`: the subspace
`{y : Hₙ(G/U, UN_U(A)) | (map 𝟙 (unInclusion F U) n) y = z U}` of the
compact-Hausdorff UN homology carrier `unHomologyCarrierTopology hlc U n`, bundled
as a `TopCat`.  UN analogue of `homologyFibreObj` (`GeneralDegreeHomologyThread.lean`),
but pinned by the target cone `z` through the residual inclusion `unInclusion F U`
rather than the meet-based norm-image fibre. -/
-- blueprint.tex cf:flexibility (UN-carrier König fibre object, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
@[implicit_reducible]
noncomputable def unSectionFibreObj (F : FlexibleFamily A) (hlc : IsLevelCompact A)
    {n : ℕ} [NeZero n]
    (z : ∀ U : OpenNormalSubgroup G,
        groupHomology (F.residualRep U) n)
    (U : OpenNormalSubgroup G) : TopCat.{u} :=
  letI : TopologicalSpace
      (groupHomology (layerUniversalNormsRep A U) n) :=
    unHomologyCarrierTopology hlc U n
  TopCat.of {y : groupHomology (layerUniversalNormsRep A U) n //
      (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (unInclusion F U) n).hom y = z U}

/-- **Compactness of the UN-carrier König fibre object** (`\label{cf:flexibility}`,
`i ≤ -2`).  The fibre `{y | (map 𝟙 (unInclusion F U) n) y = z U}` is compact in
the compact-Hausdorff UN homology carrier (`unHomologyCarrierTopology_compactSpace`).
The continuous handle is the composite `map 𝟙 (layerUniversalNormsSubtype A U) n =
(map 𝟙 (unInclusion F U) n) ≫ (map 𝟙 (F.inclusion U) n)` into the Hausdorff whole
carrier `homologyCarrierTopology` (`unLayer_continuous_inclusionHomologyMap`,
`unInclusion_comp_inclusion`), which makes the fibre a closed subset of the compact
UN carrier once its image is pinned; the genuinely analytic ingredient (identifying
the `unInclusion`-fibre with the closed preimage) is deferred. -/
-- blueprint.tex cf:flexibility (UN-carrier König fibre closed, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem unSectionFibreObj_isClosed (F : FlexibleFamily A) (hlc : IsLevelCompact A)
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W)))
    {n : ℕ} [NeZero n]
    (z : ∀ U : OpenNormalSubgroup G,
        groupHomology (F.residualRep U) n)
    (U : OpenNormalSubgroup G) :
    @IsClosed _ (unHomologyCarrierTopology hlc U n)
      {y : groupHomology (layerUniversalNormsRep A U) n |
        (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (unInclusion F U) n).hom y = z U} := by
  -- Route (b): `S_U` is the preimage of the point `z U` in the residual homology
  -- carrier `residualHomologyCarrierTopology hlc F U n`, which is T2 (uses `hcl`),
  -- under the continuous map `map 𝟙 (unInclusion F U) n`; preimage of a closed
  -- singleton under a continuous map is closed.
  let tCV : TopologicalSpace
      (groupHomology (layerUniversalNormsRep A U) n) :=
    unHomologyCarrierTopology hlc U n
  let tCU : TopologicalSpace
      (groupHomology (F.residualRep U) n) :=
    residualHomologyCarrierTopology hlc F U n
  have ht2 : @T2Space _ (residualHomologyCarrierTopology hlc F U n) :=
    residualHomologyCarrierTopology_t2Space hlc F U n hcl
  have hsing : @IsClosed _ (residualHomologyCarrierTopology hlc F U n) {z U} :=
    isClosed_singleton
  exact hsing.preimage (unInclusion_continuous_residualHomologyMap hlc F U n)

/-- **Compactness of the UN-carrier König fibre object** (`\label{cf:flexibility}`,
`i ≤ -2`).  Machine-checked reduction: the fibre is a *closed* subset
(`unSectionFibreObj_isClosed`) of the *compact* UN homology carrier
(`unHomologyCarrierTopology_compactSpace`), hence compact
(`IsClosed.isCompact`), hence carries `CompactSpace` on the subtype topology
(`isCompact_iff_compactSpace`).  The genuinely analytic residue — closedness of
the `unInclusion`-fibre — is discharged by `unSectionFibreObj_isClosed`.

Note route (a) of the parent plan (injectivity of `map 𝟙 (F.inclusion U) n` on
homology, which would give `S_U = T_U`) is *false* in general: the kernel of
`(tateCohomologyFunctor i).map (F.inclusion U)` is characterized in
`RestrictedDeflationTransition.lean` as the classes of A(U)-cocycles that become
A^U-coboundaries, generally nonzero.  Hence closedness is established directly
(route (b)), not via `S_U = T_U`. -/
-- blueprint.tex cf:flexibility (UN-carrier König fibre compact, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem unSectionFibreObj_compactSpace (F : FlexibleFamily A) (hlc : IsLevelCompact A)
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W)))
    {n : ℕ} [NeZero n]
    (z : ∀ U : OpenNormalSubgroup G,
        groupHomology (F.residualRep U) n)
    (U : OpenNormalSubgroup G) :
    CompactSpace (unSectionFibreObj F hlc z U) := by
  let tU : TopologicalSpace
      (groupHomology (layerUniversalNormsRep A U) n) :=
    unHomologyCarrierTopology hlc U n
  have : @CompactSpace _ tU := unHomologyCarrierTopology_compactSpace hlc U n
  have hcompact : @IsCompact _ tU
      {y : groupHomology (layerUniversalNormsRep A U) n |
        (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (unInclusion F U) n).hom y = z U} :=
    (unSectionFibreObj_isClosed F hlc hcl z U).isCompact
  exact isCompact_iff_compactSpace.mp hcompact

/-- **The UN-carrier König fibre inverse system** over `OpenNormalSubgroupᵒᵈ`:
`V ↦ unSectionFibreObj F hlc z V`, with a morphism `W ⟶ V` (`W ≤ V`) acting by the
UN-side transition `layerUniversalNormsTransitionHomology hWV n` restricted to the
fibres — well defined into the fibre by `hpres`, continuous by
`layerUniversalNormsTransitionHomology_continuous`.  Functoriality uses
`layerUniversalNormsTransitionHomology_self` / `_comp_apply`.  UN analogue of
`homologyFibreFunctor`. -/
-- blueprint.tex cf:flexibility (UN-carrier König fibre inverse system, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
@[implicit_reducible]
noncomputable def unSectionFibreFunctor (F : FlexibleFamily A) (hlc : IsLevelCompact A)
    {n : ℕ} [NeZero n]
    (z : ∀ U : OpenNormalSubgroup G,
        groupHomology (F.residualRep U) n)
    (hpres : ∀ {W V : OpenNormalSubgroup G}
        (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
        (y : groupHomology (layerUniversalNormsRep A W) n),
        (groupHomology.map (MonoidHom.id (G ⧸ W.toSubgroup)) (unInclusion F W) n).hom y = z W →
        (groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) (unInclusion F V) n).hom
            ((layerUniversalNormsTransitionHomology (A := A) hWV n).hom y) = z V) :
    OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj V := unSectionFibreObj F hlc z V
  map {W V} f :=
    letI tW : TopologicalSpace
        (groupHomology (layerUniversalNormsRep A W) n) :=
      unHomologyCarrierTopology hlc W n
    letI tV : TopologicalSpace
        (groupHomology (layerUniversalNormsRep A V) n) :=
      unHomologyCarrierTopology hlc V n
    TopCat.ofHom
      { toFun := fun y =>
          ⟨(layerUniversalNormsTransitionHomology (A := A) (leOfHom f) n).hom y.val,
            hpres (leOfHom f) y.val y.property⟩
        continuous_toFun :=
          Continuous.subtype_mk
            (f := fun y : (unSectionFibreObj F hlc z W) =>
              (layerUniversalNormsTransitionHomology (A := A) (leOfHom f) n).hom y.val)
            ((layerUniversalNormsTransitionHomology_continuous hlc (leOfHom f) n).comp
              continuous_subtypeVal)
            (fun y => hpres (leOfHom f) y.val y.property) }
  map_id V := by
    apply TopCat.ext
    intro z0
    have hid : layerUniversalNormsTransitionHomology (A := A) (leOfHom (𝟙 V)) n
        = 𝟙 (groupHomology (layerUniversalNormsRep A V) n) :=
      layerUniversalNormsTransitionHomology_self n
    have h2 := congrArg (fun m => (ModuleCat.Hom.hom m) z0.val) hid
    refine Subtype.ext ?_
    simp only [ModuleCat.id_apply] at h2
    exact h2
  map_comp {W V₂ V₃} f g := by
    apply TopCat.ext
    intro z0
    exact Subtype.ext
      (layerUniversalNormsTransitionHomology_comp_apply (leOfHom f) (leOfHom g) n z0.val).symm

/-- **Compact cofiltered-limit section on the UN carrier**
(`\label{cf:flexibility}`, varprojlim exactness on compact groups, `i ≤ -2`;
`\label{cf:universal-norms-lc}`).

The König / Mittag-Leffler compact-limit core, abstracted away from the
presentation machinery.  Given a target cone `z U : Hₙ(G⧸U, F.residualRep U)`,
if every fibre `{y : map 𝟙 (unInclusion F U) n · y = z U}` is nonempty
(`hnonempty`) and the UN-side transition preserves the fibre relation
(`hpres`), then the inverse system of fibres over `OpenNormalSubgroupᵒᵈ` is a
cofiltered system of nonempty compact Hausdorff sets (compactness of the
degree-`n` UN homology carriers is the level-compactness input `hlc`), so
`nonempty_sections_of_compact_t2_cofiltered_system` yields a coherent section
`x` that is transition-coherent and lands in each fibre, i.e. recovers `z`.

This is the genuine inverse-limit content; the presentation-iso/thread pieces
enter only through the hypotheses `hnonempty` (from
`flexibilityLimit_UNcarrier_local_lift`) and `hpres` (from
`flexibilityLimit_UNcarrier_recovery_transition`).  Proof deferred to
`class-formations-5-2-2-2-1-1-1-2-1-3-2-1-1`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem flexibilityLimit_UNcarrier_coherent_section (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W)))
    (n : ℕ) [NeZero n]
    (z : ∀ U : OpenNormalSubgroup G,
        groupHomology (F.residualRep U) n)
    (hnonempty : ∀ U : OpenNormalSubgroup G,
        ∃ y : groupHomology (layerUniversalNormsRep A U) n,
          (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (unInclusion F U) n :
              groupHomology (layerUniversalNormsRep A U) n ⟶
                groupHomology (F.residualRep U) n).hom y = z U)
    (hpres : ∀ {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
        (y : groupHomology (layerUniversalNormsRep A W) n),
        (groupHomology.map (MonoidHom.id (G ⧸ W.toSubgroup)) (unInclusion F W) n :
            groupHomology (layerUniversalNormsRep A W) n ⟶
              groupHomology (F.residualRep W) n).hom y = z W →
        (groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) (unInclusion F V) n :
            groupHomology (layerUniversalNormsRep A V) n ⟶
              groupHomology (F.residualRep V) n).hom
            ((layerUniversalNormsTransitionHomology (A := A) hWV n).hom y) = z V) :
    ∃ x : ∀ U : OpenNormalSubgroup G,
        groupHomology (layerUniversalNormsRep A U) n,
      (∀ {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G)),
          (layerUniversalNormsTransitionHomology (A := A) hWV n).hom (x W) = x V)
    ∧ (∀ U : OpenNormalSubgroup G,
          (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (unInclusion F U) n :
              groupHomology (layerUniversalNormsRep A U) n ⟶
                groupHomology (F.residualRep U) n).hom (x U) = z U) := by
  -- The König / Mittag-Leffler compact cofiltered-limit descent on the UN carrier,
  -- mirroring `exists_layerNormTransitionHomology_thread` (whole-layer carrier).
  set FF := unSectionFibreFunctor F hlc z hpres ⋙ forget TopCat with hFF
  have hsec : FF.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system FF
      (fun V => (unSectionFibreFunctor F hlc z hpres).obj V |>.str)
      (fun V => unSectionFibreObj_compactSpace F hlc hcl z V)
      (fun V => by
        let tV : TopologicalSpace
            (groupHomology (layerUniversalNormsRep A V) n) :=
          unHomologyCarrierTopology hlc V n
        have : @T2Space _ tV := unHomologyCarrierTopology_t2Space hlc V n
        exact inferInstanceAs (T2Space
          {y : groupHomology (layerUniversalNormsRep A V) n //
            (groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) (unInclusion F V) n).hom y
              = z V}))
      (fun V => ⟨⟨(hnonempty V).choose, (hnonempty V).choose_spec⟩⟩)
      (fun {V W} f => ((unSectionFibreFunctor F hlc z hpres).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  refine ⟨fun U => (s U).val, ?_, ?_⟩
  · -- Transition coherence from section compatibility on `W ⟶ V`.
    intro W V hWV
    have hcoh := hs (homOfLE hWV : W ⟶ V)
    exact congrArg Subtype.val hcoh
  · -- Recovery: each section component lies in its fibre by construction.
    intro U
    exact (s U).property

/-- **Coherent choice of per-`U` UN-lifts** (`\label{cf:flexibility}`, varprojlim
exactness on compact groups, `i ≤ -2`; `\label{cf:universal-norms-lc}`).

This is the genuine inverse-limit content of the bridge.  The per-`U` lifts of
`flexibilityLimit_UNcarrier_local_lift` are, a priori, only lifts *component by
component* and need not be compatible under the UN-side transition
`layerUniversalNormsTransitionHomology`.  Selecting a single family that is at once
coherent under the transition **and** still lifts each thread component through
the presentation iso is exactly the varprojlim (Mittag-Leffler / compact
cofiltered-limit) exactness statement on the homology inverse system.

Concretely: there is a family `x : ∀ U, Hₙ(G⧸U, layerUniversalNormsRep A U)` with
* (coherence) `layerUniversalNormsTransitionHomology hWV n · (x W) = x V` for
  `W ≤ V`; and
* (recovery)  `groupHomology.map 𝟙 (unInclusion F U) n · (x U)` equals the
  presentation-transported thread component
  `tateNegIsoHomology (F.residualRep U) i n hmn · ((flexibilityLimitπ i hi U) t)`.

The coherent-choice machinery is `universalNorms_limit_surjective` /
`UniversalNormLimits` (`layerNormLimit`, `layerNormLimitToUniversal`) transported to
homology, with the UN inclusion-compatibility square
`layerUniversalNormsSubtype_transition_square` and the thread cone law
`flexibilityLimitπ_comp_transition` pinning the recovery clause.  Proof deferred to
`class-formations-5-2-2-2-1-1-1-2-1-3-2-1`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem flexibilityLimit_UNcarrier_coherent_lift (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(U) closed submodule, i ≤ -2)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2)
    (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n]
    (t : F.flexibilityLimit i hi)
    (h : ∀ U : OpenNormalSubgroup G,
      ((tateCohomologyFunctor i).map (F.inclusion U)).hom
          ((F.flexibilityLimitπ i hi U).hom t) = 0) :
    ∃ x : ∀ U : OpenNormalSubgroup G,
        groupHomology (layerUniversalNormsRep A U) n,
      (∀ {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G)),
          (layerUniversalNormsTransitionHomology (A := A) hWV n).hom (x W) = x V)
    ∧ (∀ U : OpenNormalSubgroup G,
          (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (unInclusion F U) n :
              groupHomology (layerUniversalNormsRep A U) n ⟶
                groupHomology (F.residualRep U) n).hom (x U)
            = (tateNegIsoHomology (F.residualRep U) i n hmn).hom.hom
                ((F.flexibilityLimitπ i hi U).hom t)) := by
  -- Real reduction to the compact-limit section: the target cone is the family
  -- of presentation-transported thread components; the fibres are nonempty by
  -- the per-`U` local lift, and the UN-side transition preserves the recovery
  -- relation by `flexibilityLimit_UNcarrier_recovery_transition`.
  refine flexibilityLimit_UNcarrier_coherent_section F hlc hcl n
    (fun U => (tateNegIsoHomology (F.residualRep U) i n hmn).hom.hom
        ((F.flexibilityLimitπ i hi U).hom t))
    (fun U => flexibilityLimit_UNcarrier_local_lift F hlc hcl hi hi2 n hmn t h U)
    (fun hWV y hy =>
      flexibilityLimit_UNcarrier_recovery_transition F hlc hi hi2 n hmn t hWV y hy)

/-- **The coherent UN-carrier family attached to a killed flexibility thread**
(`\label{cf:flexibility}`, varprojlim exactness on compact groups, `i ≤ -2`;
`\label{cf:universal-norms-lc}`).

Fix a thread `t : F.flexibilityLimit i hi` all of whose components die after the
layer inclusion (`h`).  Then there is a single coherent family
`x : ∀ U, Hₙ(G⧸U, layerUniversalNormsRep A U)` with

* (i)   coherence under the UN-side transition
        `layerUniversalNormsTransitionHomology`;
* (ii)  vanishing after the UN inclusion into `A^U`; and
* (iii) component recovery: transported through the presentation iso for
        `F.residualRep U`, the image of `x U` under `unInclusion F U` recovers the
        component `(flexibilityLimitπ i hi U).hom t`.

This is exactly the input the UN-side kernel-descent MONO lemma
`layerUniversalNormsTransitionHomology_ker_descent` needs: (i) + (ii) force
`x U = 0`, and (iii) then forces `(flexibilityLimitπ i hi U).hom t = 0` — closing
`flexibilityLimitπ_hom_eq_zero_of_inclusion`.

Assembled from the per-`U` lift `flexibilityLimit_UNcarrier_local` together with
the coherent-choice / inverse-limit surjectivity machinery
(`universalNorms_limit_surjective`, `UniversalNormLimits`) that makes the lifts
compatible under the UN-side transition.  Proof deferred to
`class-formations-5-2-2-2-1-1-1-2-1-3-2`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem flexibilityLimit_UNcarrier_bridge (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(U) closed submodule, i ≤ -2)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2)
    (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n]
    (t : F.flexibilityLimit i hi)
    (h : ∀ U : OpenNormalSubgroup G,
      ((tateCohomologyFunctor i).map (F.inclusion U)).hom
          ((F.flexibilityLimitπ i hi U).hom t) = 0) :
    ∃ x : ∀ U : OpenNormalSubgroup G,
        groupHomology (layerUniversalNormsRep A U) n,
      (∀ {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G)),
          (layerUniversalNormsTransitionHomology (A := A) hWV n).hom (x W) = x V)
    ∧ (∀ U : OpenNormalSubgroup G,
          ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (layerUniversalNormsSubtype A U) n :
            groupHomology (layerUniversalNormsRep A U) n ⟶
              groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)).hom (x U)
            = 0)
    ∧ (∀ U : OpenNormalSubgroup G,
          (tateNegIsoHomology (F.residualRep U) i n hmn).inv.hom
              ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (unInclusion F U) n :
                  groupHomology (layerUniversalNormsRep A U) n ⟶
                    groupHomology (F.residualRep U) n).hom (x U))
            = (F.flexibilityLimitπ i hi U).hom t) := by
  -- The genuine inverse-limit content — a transition-coherent family whose
  -- `unInclusion`-image recovers the (presentation-transported) thread
  -- components — is `flexibilityLimit_UNcarrier_coherent_lift`.  Coherence (i) is
  -- then immediate; vanishing (ii) and the inv-collapsed recovery (iii) are the
  -- same formal derivations as in `flexibilityLimit_UNcarrier_local`.
  obtain ⟨x, hcoh, hrec⟩ :=
    flexibilityLimit_UNcarrier_coherent_lift F hlc hcl hi hi2 n hmn t h
  refine ⟨x, hcoh, ?_, ?_⟩
  · -- Vanishing after the UN inclusion into `A^U`.
    intro U
    rw [unInclusion_comp_inclusion F U, groupHomology.map_id_comp]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hrec U]
    have hconj := tateNegLayerPresentation_inclusion_conj F U i n hmn
    simp only [tateNegLayerPresentation_hom] at hconj
    have hap := congrArg
      (fun m : (tateCohomologyFunctor i).obj (F.residualRep U) ⟶
          groupHomology (Rep.quotientToInvariants A U.toSubgroup) n =>
        m.hom ((F.flexibilityLimitπ i hi U).hom t)) hconj
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hap
    rw [← hap, h U, map_zero]
  · -- Recovery through the presentation iso: `inv.hom (map unInclusion (x U))`
    -- `= inv.hom (hom.hom c) = c`.
    intro U
    rw [hrec U]
    have hii := (tateNegIsoHomology (F.residualRep U) i n hmn).hom_inv_id
    have := congrArg
      (fun m : (tateCohomologyFunctor i).obj (F.residualRep U) ⟶
          (tateCohomologyFunctor i).obj (F.residualRep U) =>
        m.hom ((F.flexibilityLimitπ i hi U).hom t)) hii
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.id_apply] using this
end UNCarrierSection

end ClassFieldTheory
