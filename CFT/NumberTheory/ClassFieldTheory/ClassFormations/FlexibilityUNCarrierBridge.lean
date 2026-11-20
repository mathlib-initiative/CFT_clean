/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GeneralDegreeNormKernelDescent

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibility

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityResidualTransition

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualHomologyCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualHomologyFibreSet

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityResidualTransitionFunctoriality

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Category.TopCat.Limits.Konig
public import CFT.RepresentationTheory.Homological.ContCohomology.CompactTateLimitExact


/-!
# Presentation-transport bridge: A(U)-kernel components factor through the UN carrier

This module supplies the **presentation-transport bridge** that lets the UN-side
kernel-descent MONO lemma `layerUniversalNormsTransitionHomology_ker_descent`
(`GeneralDegreeNormKernelDescent.lean`) attack the flexibility MONO goal
`flexibilityLimitπ_hom_eq_zero_of_inclusion` (`FlexibilityNormImage.lean`).

## Why the bridge is needed

`layerUniversalNormsTransitionHomology_ker_descent` is stated on the **UN carrier**
`Hₙ(G⧸U, layerUniversalNormsRep A U)` with the UN inclusion
`layerUniversalNormsSubtype A U : UN_U ↪ A^U`.  But the parent goal is about the
components `(flexibilityLimitπ i hi U).hom t : Θⁱ(G⧸U, A(U))` with
`A(U) = F.residualRep U`, and `layerUniversalNorms A U ≤ F.sub U`
(`FlexibleFamily.layerUniversalNorms_le`) is generally a *strict* containment.  So
ker_descent does not apply directly; the A(U)-kernel components must first be
shown to factor through the UN carrier.

## What this provides

* `unInclusion` — the submodule inclusion `UN_U(A) ↪ A(U) = F.residualRep U` of
  `G⧸U`-representations (the same `incl'` used in
  `FlexibilityNormImage.lean:100`); it factors the UN inclusion:
  `layerUniversalNormsSubtype A U = unInclusion F U ≫ F.inclusion U`.

* `flexibilityLimit_UNcarrier_local` (proof deferred) — the *per-`U`* UN-lift of a
  killed A(U)-component: for each `U`, the component
  `(flexibilityLimitπ i hi U).hom t` (which dies after the layer inclusion, by the
  hypothesis `h`) lifts to a class `y` on the UN carrier that both vanishes after
  the UN inclusion into `A^U` and, transported through the presentation iso for
  `F.residualRep U`, recovers the component.

* `flexibilityLimit_UNcarrier_bridge` (proof deferred) — the coherent-family
  strengthening: a single family `x : ∀ U, Hₙ(G⧸U, layerUniversalNormsRep A U)`
  that is (i) coherent under the UN-side transition, (ii) killed by the UN
  inclusion, and (iii) recovers each component through the presentation iso.  This
  is exactly the input `layerUniversalNormsTransitionHomology_ker_descent` needs:
  ker_descent forces `x U = 0`, and (iii) then forces
  `(flexibilityLimitπ i hi U).hom t = 0`.

## Mathematical content (blueprint `cf:flexibility`, ~7360–7378, `i ≤ -2`)

Represent the `U`-component via `exists_tateNegClass`; push `h U` through
`inclusion_tateNegClass_map_eq_zero_iff` to see the `A^U`-image is a coboundary;
the thread cone law (`flexibilityLimitπ_comp_transition`) makes the offending
`A^U`-coboundary a simultaneous norm-image from every `V ⊆ U`, hence its class
lands in `⋂_V Norm_{U/V} A^V = universalNorms ⊆ A(U)` (`mem_universalNorms`), i.e.
lifts to the UN carrier.  Coherence (i) is the cone law transported through the
UN-side transition; vanishing (ii) is `h U` transported; recovery (iii) is
`unInclusion` compatibility.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

section UNCarrierBridge

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep k G}

/-- The finite residual layer `G ⧸ U.toSubgroup` for an open normal subgroup of a
compact, totally disconnected group. -/
noncomputable instance instFintypeQuotToSubgroup (U : OpenNormalSubgroup G) :
    Fintype (G ⧸ U.toSubgroup) :=
  Fintype.ofFinite _

/-- **The submodule inclusion `UN_U(A) ↪ A(U) = F.residualRep U`** of
`G⧸U`-representations (`\label{cf:flexibility}`, `\label{cf:universal-norms-lc}`,
`i ≤ -2`).  This is the `incl'` of `FlexibilityNormImage.lean:100`, built from
`F.layerUniversalNorms_le U : layerUniversalNorms A U ≤ F.sub U`.  It factors the
full UN inclusion `layerUniversalNormsSubtype A U : UN_U ↪ A^U` through the
residual rep (`unInclusion_comp_inclusion`). -/
-- blueprint.tex cf:flexibility (UN_U ↪ A(U), i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
-- `@[implicit_reducible]`: a transparent wrapper — `Rep.ofHom` of the literal
-- `Submodule.inclusion` (same shape as `layerNormImageTowerIncl`, tagged).
@[implicit_reducible]
noncomputable def unInclusion (F : FlexibleFamily A) (U : OpenNormalSubgroup G) :
    layerUniversalNormsRep A U ⟶ F.residualRep U :=
  Rep.ofHom ⟨Submodule.inclusion (F.layerUniversalNorms_le U), fun _ => rfl⟩

-- blueprint.tex cf:flexibility (UN_U ↪ A(U) ↪ A^U, i ≤ -2)
omit [TotallyDisconnectedSpace G] in
/-- The UN inclusion `UN_U ↪ A^U` factors as `UN_U ↪ A(U) ↪ A^U`. -/
theorem unInclusion_comp_inclusion (F : FlexibleFamily A) (U : OpenNormalSubgroup G) :
    layerUniversalNormsSubtype A U = unInclusion F U ≫ F.inclusion U := by
  apply Rep.hom_ext
  ext x
  rfl

/- **Cocycle-level UN-lift of a killed A(U)-component, at the class level**
(documentation for `flexibilityLimit_UNcarrier_cocycle_lift`, stated below after the
class-level range helper `flexibilityLimit_UNcarrier_range`).
(`\label{cf:flexibility}`, varprojlim exactness on compact groups, `i ≤ -2`;
`\label{cf:universal-norms-lc}`).

For a thread `t` all of whose components die after the layer inclusion (`h`), the
killed `U`-component `c := (flexibilityLimitπ (Int.negSucc n) hi U).hom t` is the
`unInclusion F U`-image of the Tate class of SOME `UN_U`-valued complete-resolution
cocycle `x'`.

**Design note (soundness).**  This statement recovers the *class* `c`, not any
fixed cochain representative.  An earlier formulation demanded a norm-valued lift
`x'` with `mapValueFun (unInclusion F U) x' = x` for an arbitrary given
representative `x` of `c`; that is over-strong / false, because Tate degree
`Int.negSucc n = -(n+1) ≤ -2` cohomology is `cocycles / coboundaries`: replacing
`x` by `x + δb` preserves both the cocycle condition and the class but shifts the
values by generic elements of `A(U)`, which need not lie in the strictly smaller
`layerUniversalNorms A U ⊊ F.sub U`.  The genuine `cf:flexibility` norm-image
content lives at *class* level (`iInf_transition_range_le_inclusion`,
`iInf_layerNormTransitionHomology_range_le_universalNorms`,
`tateProfiniteπ_range_le_iInf_transition`): it exhibits SOME UN-carrier class
mapping to `c`, which is exactly what the ker_descent consumer needs — hence the
weakened existential shape here.

Mathematical content (blueprint `cf:flexibility` ~7360–7378, `i ≤ -2`,
`cf:universal-norms-lc`): `c` is a simultaneous norm-image from every `V ⊆ U`, so
its class lands in `⋂_V Norm_{U/V} A^V = universalNorms ⊆ A(U)`, i.e. `c` is in
the range of the UN inclusion `unInclusion F U` on Tate cohomology; picking a
cocycle representative of a preimage class gives `x'`.  Proof deferred to
`class-formations-5-2-2-2-1-1-1-2-1-3-1-1-1-1-3-1`. -/

/-- **The `subrepUD`-level residual inclusion** `subrepUD(UN_V) ↪ subrepUD(A(V))`
(`\label{cf:flexibility}`, `i ≤ -2`).  Both `subrepUD`s cut out the pulled-back
coefficient submodules `SUdown hWV (layerUniversalNorms A V)` and
`SUdown hWV (F.sub V)` of the layer `(A^W)^{V/W}`; since
`layerUniversalNorms A V ≤ F.sub V` and `SUdown = ·.comap L` is monotone, the
former submodule sits inside the latter, and the inclusion is the literal
`Submodule.inclusion`, identity on underlying vectors.  This is the
`subrepUD`-analogue of the residual embedding `unInclusion F ·`. -/
-- blueprint.tex cf:flexibility
-- (residual subrepUD inclusion `subrepUD(UN) ↪ subrepUD(A(·))`, i ≤ -2)
-- `@[implicit_reducible]`: a transparent wrapper — `Rep.ofHom` of the literal
-- `Submodule.inclusion` (same shape as `layerNormImageTowerIncl`, tagged).
@[implicit_reducible]
noncomputable def residualUNsubrepUDIncl (F : FlexibleFamily A)
    {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) :
    subrepUD hWV (layerUniversalNorms A V) (layerUniversalNorms_le_comap A V) ⟶
      subrepUD hWV (F.sub V) (F.sub_le_comap V) :=
  Rep.ofHom
    ⟨Submodule.inclusion (Submodule.comap_mono (f := _) (F.layerUniversalNorms_le V)),
      fun _ => rfl⟩

omit [TotallyDisconnectedSpace G] in
/-- **Deflation-half of the residual inclusion square** (`\label{cf:flexibility}`,
`i ≤ -2`).  The residual embedding `unInclusion F W : UN_W ↪ A(W)` intertwines the
UN-side restricted deflation on homology with the residual-rep restricted deflation,
up to the `subrepUD`-level inclusion `residualUNsubrepUDIncl` on the target.  Both
restricted deflations fold (`restrictedDeflationHomologyLE_as_map`,
`groupHomology.map_comp`) into a single `groupHomology.map` along `mk' Q`; the
coefficient morphisms agree on underlying `A`-vectors, both equal to
`normEndo` (`restrictedCoeffNormLE_coe`) since `unInclusion` and
`residualUNsubrepUDIncl` are literal submodule inclusions. -/
-- blueprint.tex cf:flexibility (residual UN deflation naturality on homology, i ≤ -2)
private theorem residual_un_inclusion_deflationHomology_naturality (F : FlexibleFamily A)
    {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (n : ℕ) :
    groupHomology.map (MonoidHom.id (G ⧸ W.toSubgroup)) (unInclusion F W) n
        ≫ restrictedDeflationHomologyLE hWV (F.sub W) (F.sub V)
            (F.sub_le_comap W) (F.sub_le_comap V) (F.transition_le hWV) n
      = restrictedDeflationHomologyLE hWV (layerUniversalNorms A W) (layerUniversalNorms A V)
            (layerUniversalNorms_le_comap A W) (layerUniversalNorms_le_comap A V)
            (layerUniversalNorms_transition_le hWV) n
        ≫ groupHomology.map
            (MonoidHom.id ((G ⧸ W.toSubgroup) ⧸ quotOfQuot W.toSubgroup V.toSubgroup))
            (residualUNsubrepUDIncl F hWV) n := by
  rw [restrictedDeflationHomologyLE_as_map hWV (F.sub W) (F.sub V)
        (F.sub_le_comap W) (F.sub_le_comap V) (F.transition_le hWV),
      restrictedDeflationHomologyLE_as_map hWV (layerUniversalNorms A W)
        (layerUniversalNorms A V) (layerUniversalNorms_le_comap A W)
        (layerUniversalNorms_le_comap A V) (layerUniversalNorms_transition_le hWV)]
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ n
  · simp only [MonoidHom.id_comp, MonoidHom.comp_id]
  · -- Both composites send `x` to `normEndo (A.quotientToInvariants W) Q` of its underlying
    -- `A^W`-vector (`restrictedCoeffNormLE_coe`); the residual inclusions
    -- `unInclusion`/`residualUNsubrepUDIncl` are literal on vectors.
    refine LinearMap.ext fun x => Subtype.ext (Subtype.ext ?_)
    exact (restrictedCoeffNormLE_coe hWV (F.sub W) (F.sub V) (F.sub_le_comap W)
        (F.sub_le_comap V) (F.transition_le hWV) _).trans
      (restrictedCoeffNormLE_coe hWV (layerUniversalNorms A W) (layerUniversalNorms A V)
        (layerUniversalNorms_le_comap A W) (layerUniversalNorms_le_comap A V)
        (layerUniversalNorms_transition_le hWV) x).symm

omit [TotallyDisconnectedSpace G] in
/-- **Transport-half of the residual inclusion square** (`\label{cf:flexibility}`,
`i ≤ -2`).  The third-isomorphism transport commutes with the `subrepUD`-level
inclusion `residualUNsubrepUDIncl` on the source and the residual embedding
`unInclusion F V` on the target.  Both composites fold into a single
`groupHomology.map` along `QuotientGroup.quotientQuotientEquivQuotient`, and the coefficient
morphisms agree on underlying `A`-vectors because both restricted third-iso coefficient isos are the
identity on `A`-vectors and the inclusions are literal. -/
-- blueprint.tex cf:flexibility (residual UN transport naturality, i ≤ -2)
private theorem residual_un_inclusion_transport_naturality (F : FlexibleFamily A)
    {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (n : ℕ)
    [NeZero n] :
    groupHomology.map
        (MonoidHom.id ((G ⧸ W.toSubgroup) ⧸ quotOfQuot W.toSubgroup V.toSubgroup))
        (residualUNsubrepUDIncl F hWV) n
        ≫ groupHomology.map
            (QuotientGroup.quotientQuotientEquivQuotient
               W.toSubgroup V.toSubgroup hWV).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient
                              W.toSubgroup V.toSubgroup hWV).symm
                (subrepUD hWV (F.sub V) (F.sub_le_comap V))
              ≫ (Rep.resFunctor
                  (QuotientGroup.quotientQuotientEquivQuotient
                     W.toSubgroup V.toSubgroup hWV).symm.symm.toMonoidHom).map
                  (restrictedInfTransCoeffIso hWV (F.sub V) (F.sub_le_comap V)).hom) n
      = groupHomology.map
            (QuotientGroup.quotientQuotientEquivQuotient
               W.toSubgroup V.toSubgroup hWV).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient
                              W.toSubgroup V.toSubgroup hWV).symm
                (subrepUD hWV (layerUniversalNorms A V) (layerUniversalNorms_le_comap A V))
              ≫ (Rep.resFunctor
                  (QuotientGroup.quotientQuotientEquivQuotient
                     W.toSubgroup V.toSubgroup hWV).symm.symm.toMonoidHom).map
                  (restrictedInfTransCoeffIso hWV (layerUniversalNorms A V)
                    (layerUniversalNorms_le_comap A V)).hom) n
        ≫ groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) (unInclusion F V) n := by
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ n
  · simp only [MonoidHom.id_comp, MonoidHom.comp_id]
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

omit [TotallyDisconnectedSpace G] in
/-- **Residual inclusion-compatibility square** for the UN carrier
(`\label{cf:flexibility}`, `\label{cf:universal-norms-lc}`, `i ≤ -2`).  For
`W ≤ V` open normal and `n ≥ 1`, the submodule inclusions
`unInclusion F · : UN ↪ A(·) = F.residualRep ·` intertwine the UN-side transition
`layerUniversalNormsTransitionHomology hWV n` with the residual-rep transition
`flexibilityResidualTransitionHomology F hWV n`:

  `groupHomology.map 𝟙 (unInclusion F W) n ≫ flexibilityResidualTransitionHomology F hWV n`
  `  = layerUniversalNormsTransitionHomology hWV n`
  `      ≫ groupHomology.map 𝟙 (unInclusion F V) n`.

This is the honest functorial naturality of the restricted deflation with respect
to the residual embedding `UN ↪ A(·)`; it is the `UN ↪ A(·)` analogue of the
whole-layer inclusion square `layerUniversalNormsSubtype_transition_square` and is
proved by the same deflation-half / transport-half argument
(`residual_un_inclusion_deflationHomology_naturality` /
`residual_un_inclusion_transport_naturality`), now corestricted to the residual
submodules `F.sub ·`. -/
-- blueprint.tex cf:flexibility (residual UN inclusion-compatibility square, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem flexibilityResidualTransitionHomology_unInclusion_square (F : FlexibleFamily A)
    {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (n : ℕ) [NeZero n] :
    groupHomology.map (MonoidHom.id (G ⧸ W.toSubgroup)) (unInclusion F W) n
        ≫ flexibilityResidualTransitionHomology F hWV n
      = layerUniversalNormsTransitionHomology (A := A) hWV n
        ≫ groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) (unInclusion F V) n := by
  have hdef := residual_un_inclusion_deflationHomology_naturality F hWV n
  have htra := residual_un_inclusion_transport_naturality F hWV n
  -- Unfold the transitions to `deflation ≫ transport`, and unfold `residualRep` in the
  -- two naturality halves so composition objects match the goal's `Rep.subrepresentation`
  -- form.  After `rw [← Category.assoc, hdef]` the goal is `(dU ≫ jm) ≫ tF = (dU ≫ tU) ≫ jV`,
  -- discharged by a term-mode `assoc / congrArg _ htra / assoc.symm` chain.  Staying in
  -- `rw`/`exact` (reducible matching + a single unification) avoids the post-merge
  -- heartbeat-heavy whnf on `groupHomology` that a `set`/`change`/`calc` defeq across the
  -- folded `residualRep` boundary triggers under the `groupHomology.map (… ⟶ res f B)` API.
  unfold flexibilityResidualTransitionHomology layerUniversalNormsTransitionHomology
  simp only [FlexibleFamily.residualRep] at hdef htra ⊢
  rw [← Category.assoc, hdef]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) htra).trans (Category.assoc _ _ _).symm)

/-! ## The residual homology-carrier fibre inverse system

The residual-rep analogue of `homologyFibreObj` / `homologyFibreFunctor`
(`GeneralDegreeHomologyThread.lean`), built from the meet-based fibre set
`residualHomologyFibreSet` (`ResidualHomologyFibreSet.lean`) and the
compact-Hausdorff carrier topology `residualHomologyCarrierTopology`
(`ResidualHomologyCompact.lean`). -/

/-- The residual fibre object as a bundled topological space: the subspace
`↥(residualHomologyFibreSet F x V)` of the residual homology carrier
`Hₙ(G⧸V, A(V))`, with the compact-Hausdorff carrier topology
`residualHomologyCarrierTopology hlc F V n`.  Residual analogue of
`homologyFibreObj`. -/
-- blueprint.tex cf:flexibility (residual homology-carrier fibre object, degree-n)
-- `@[implicit_reducible]`: a transparent wrapper — `TopCat.of` of the fibre subspace with the
-- carrier topology (residual analogue of `homologyFibreObj`, tagged).
@[implicit_reducible]
noncomputable def residualHomologyFibreObj (F : FlexibleFamily A) (hlc : IsLevelCompact A)
    {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    (x : groupHomology (F.residualRep U) n)
    (V : OpenNormalSubgroup G) : TopCat.{u} :=
  letI : TopologicalSpace (groupHomology (F.residualRep V) n) :=
    residualHomologyCarrierTopology hlc F V n
  TopCat.of ↥(residualHomologyFibreSet F x V)

/-- The **residual fibre inverse system** `OpenNormalSubgroup G ⥤ TopCat`, sending
`V ↦ ↥(residualHomologyFibreSet F x V)` (carrier subspace topology) and a morphism
`W ⟶ V` (`W ≤ V`) to `flexibilityResidualTransitionHomology F hWV n` restricted to
the fibres — well defined by `residualHomologyFibreMap_mem`, continuous by
`flexibilityResidualTransitionHomology_continuous`.  Functoriality via
`flexibilityResidualTransitionHomology_self` / `_comp_apply`.  Residual analogue
of `homologyFibreFunctor`. -/
-- blueprint.tex cf:flexibility (residual homology-carrier fibre inverse system, degree-n)
-- `@[implicit_reducible]`: structure-literal functor of known maps; sections of `· ⋙ forget`
-- are read as fibre elements (residual analogue of `homologyFibreFunctor`, tagged).
@[implicit_reducible]
noncomputable def residualHomologyFibreFunctor (F : FlexibleFamily A) (hlc : IsLevelCompact A)
    {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    (x : groupHomology (F.residualRep U) n) :
    OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj V := residualHomologyFibreObj F hlc x V
  map {W V} f :=
    letI tW : TopologicalSpace (groupHomology (F.residualRep W) n) :=
      residualHomologyCarrierTopology hlc F W n
    letI tV : TopologicalSpace (groupHomology (F.residualRep V) n) :=
      residualHomologyCarrierTopology hlc F V n
    TopCat.ofHom
      { toFun := fun z =>
          ⟨(flexibilityResidualTransitionHomology F (leOfHom f) n).hom z.val,
            residualHomologyFibreMap_mem F (leOfHom f) z.property⟩
        continuous_toFun :=
          Continuous.subtype_mk
            (f := fun z : ↥(residualHomologyFibreSet F x W) =>
              (flexibilityResidualTransitionHomology F (leOfHom f) n).hom z.val)
            ((flexibilityResidualTransitionHomology_continuous hlc F (leOfHom f) n).comp
              continuous_subtypeVal)
            (fun z : ↥(residualHomologyFibreSet F x W) =>
              residualHomologyFibreMap_mem F (leOfHom f) z.property) }
  map_id V := by
    apply TopCat.ext
    intro z
    have hid : flexibilityResidualTransitionHomology F (leOfHom (𝟙 V)) n
        = 𝟙 (groupHomology (F.residualRep V) n) :=
      flexibilityResidualTransitionHomology_self F V n
    have h2 := congrArg (fun m => (ModuleCat.Hom.hom m) z.val) hid
    refine Subtype.ext ?_
    simp only [ModuleCat.id_apply] at h2
    exact h2
  map_comp {W V₂ V₃} f g := by
    apply TopCat.ext
    intro z
    exact Subtype.ext
      (flexibilityResidualTransitionHomology_comp_apply F (leOfHom f) (leOfHom g) n z.val).symm

omit [TotallyDisconnectedSpace G] in
/-- Each residual fibre object is **nonempty** (`residualHomologyFibreSet_nonempty`). -/
-- blueprint.tex cf:flexibility (residual homology fibre nonempty)
theorem residualHomologyFibreFunctor_obj_nonempty (F : FlexibleFamily A) (hlc : IsLevelCompact A)
    {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    {x : groupHomology (F.residualRep U) n}
    (hx : x ∈ ⨅ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        LinearMap.range (flexibilityResidualTransitionHomology F hVU n).hom)
    (V : OpenNormalSubgroup G) :
    Nonempty ((residualHomologyFibreFunctor F hlc x).obj V) :=
  (residualHomologyFibreSet_nonempty F x hx V).to_subtype

omit [TotallyDisconnectedSpace G] in
/-- Each residual fibre object is a **compact space**: the fibre set is the
continuous image under `N_{V/(V⊓U)}` of the closed preimage `N_{U/(V⊓U)}⁻¹({x})`
inside the compact carrier at `V ⊓ U`, hence compact.  Uses `hcl`. -/
-- blueprint.tex cf:flexibility (residual homology fibre compact)
theorem residualHomologyFibreFunctor_obj_compactSpace (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    (x : groupHomology (F.residualRep U) n)
    (V : OpenNormalSubgroup G) :
    CompactSpace ((residualHomologyFibreFunctor F hlc x).obj V) := by
  -- Length (~45 lines): necessary as written — the content is one line (`IsCompact.image` of a
  -- closed hence compact fibre), the rest is naming the three carrier topologies and the fibre
  -- set so the `@`-instances line up.  No general lemma to extract (Mathlib's
  -- `IsCompact.image`/`IsClosed.isCompact` already are), no construction at fault, not circular.
  let tVU : TopologicalSpace
      (groupHomology (F.residualRep (V ⊓ U)) n) :=
    residualHomologyCarrierTopology hlc F (V ⊓ U) n
  let tV : TopologicalSpace
      (groupHomology (F.residualRep V) n) :=
    residualHomologyCarrierTopology hlc F V n
  let tU : TopologicalSpace
      (groupHomology (F.residualRep U) n) :=
    residualHomologyCarrierTopology hlc F U n
  have : @CompactSpace _ tVU := residualHomologyCarrierTopology_compactSpace hlc F (V ⊓ U) n hcl
  have : @T2Space _ tU := residualHomologyCarrierTopology_t2Space hlc F U n hcl
  have hcont_right : @Continuous _ _ tVU tU
      ⇑(flexibilityResidualTransitionHomology F
        (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom :=
    flexibilityResidualTransitionHomology_continuous hlc F
      (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n
  have hSclosed : @IsClosed _ tVU
      { w | (flexibilityResidualTransitionHomology F
          (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom w = x } := by
    have : { w | (flexibilityResidualTransitionHomology F
          (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom w = x }
        = (⇑(flexibilityResidualTransitionHomology F
          (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom) ⁻¹' {x} := rfl
    rw [this]
    exact (@isClosed_singleton _ tU _ x).preimage hcont_right
  have hScompact : @IsCompact _ tVU
      { w | (flexibilityResidualTransitionHomology F
          (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom w = x } :=
    hSclosed.isCompact
  have hcont_left : @Continuous _ _ tVU tV
      ⇑(flexibilityResidualTransitionHomology F
        (inf_le_left : (V ⊓ U : OpenNormalSubgroup G) ≤ V) n).hom :=
    flexibilityResidualTransitionHomology_continuous hlc F
      (inf_le_left : (V ⊓ U : OpenNormalSubgroup G) ≤ V) n
  have hfib : residualHomologyFibreSet F x V =
      ⇑(flexibilityResidualTransitionHomology F
        (inf_le_left : (V ⊓ U : OpenNormalSubgroup G) ≤ V) n).hom ''
        { w | (flexibilityResidualTransitionHomology F
          (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) n).hom w = x } := by
    ext z
    rw [mem_residualHomologyFibreSet, Set.mem_image]
    simp only [Set.mem_ofPred_eq]
  have hcompact : @IsCompact _ tV (residualHomologyFibreSet F x V) := by
    rw [hfib]
    exact hScompact.image hcont_left
  exact @isCompact_iff_compactSpace _ tV _ |>.mp hcompact

omit [TotallyDisconnectedSpace G] in
/-- Each residual fibre object is **Hausdorff** — a subspace of the Hausdorff
residual homology carrier (`residualHomologyCarrierTopology_t2Space`).  Uses `hcl`. -/
-- blueprint.tex cf:flexibility (residual homology fibre Hausdorff)
theorem residualHomologyFibreFunctor_obj_t2Space (F : FlexibleFamily A) (hlc : IsLevelCompact A)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {U : OpenNormalSubgroup G} {n : ℕ} [NeZero n]
    (x : groupHomology (F.residualRep U) n)
    (V : OpenNormalSubgroup G) :
    T2Space ((residualHomologyFibreFunctor F hlc x).obj V) := by
  let tV : TopologicalSpace
      (groupHomology (F.residualRep V) n) :=
    residualHomologyCarrierTopology hlc F V n
  have : @T2Space _ tV := residualHomologyCarrierTopology_t2Space hlc F V n hcl
  exact inferInstanceAs (T2Space ↥(residualHomologyFibreSet F x V))

omit [TotallyDisconnectedSpace G] in
/-- **König thread existence on the residual carrier** (`\label{cf:flexibility}`,
varprojlim exactness on compact groups, `i ≤ -2`; `\label{cf:universal-norms-lc}`).

The residual-rep analogue of `exists_layerNormTransitionHomology_thread`
(`GeneralDegreeHomologyThread.lean`): a class `x` in the categorical intersection
over all open normal `V ⊆ U` of the ranges of the residual-rep transitions
`flexibilityResidualTransitionHomology F hVU n` extends to a *coherent thread*
`(y_V)_V` of residual-carrier classes `y_V ∈ Hₙ(G⧸V, F.residualRep V)` with top
compatibility `y_U = x` and transition coherence
`flexibilityResidualTransitionHomology F hWV n (y_W) = y_V` for `W ≤ V`.

The proof is the König compact-fibre / inverse-limit descent transported to the
residual-rep group-homology carrier via a residual fibre functor and
`nonempty_sections_of_compact_t2_cofiltered_system` (as in
`exists_layerNormTransitionHomology_thread`).  Proof deferred to
`class-formations-5-2-2-2-1-1-1-2-1-3-1-1-1-1-3-1-1-1-1-1-5`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem exists_flexibilityResidualTransitionHomology_thread
    (F : FlexibleFamily A) (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(U) closed submodule, i ≤ -2)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (x : groupHomology (F.residualRep U) n)
    (hx : x ∈ ⨅ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        LinearMap.range (flexibilityResidualTransitionHomology F hVU n).hom) :
    ∃ y : ∀ V : OpenNormalSubgroup G,
        groupHomology (F.residualRep V) n,
      y U = x ∧
      ∀ (V W : OpenNormalSubgroup G) (hWV : (W : Subgroup G) ≤ (V : Subgroup G)),
        (flexibilityResidualTransitionHomology F hWV n).hom (y W) = y V := by
  -- The residual fibre system as a `Type u`-valued cofiltered inverse system.
  set Fib := residualHomologyFibreFunctor F hlc x ⋙ forget TopCat with hFib
  -- Apply the compact cofiltered-limit König lemma to obtain a section.
  have hsec : Fib.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system Fib
      (fun V => (residualHomologyFibreFunctor F hlc x).obj V |>.str)
      (fun V => residualHomologyFibreFunctor_obj_compactSpace F hlc hcl x V)
      (fun V => residualHomologyFibreFunctor_obj_t2Space F hlc hcl x V)
      (fun V => residualHomologyFibreFunctor_obj_nonempty F hlc hx V)
      (fun {V W} f => ((residualHomologyFibreFunctor F hlc x).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  refine ⟨fun V => (s V).val, ?_, ?_⟩
  · -- Top compatibility `y U = x`: at `V = U`, `V ⊓ U = U`, so `(s U).2` says
    -- `N_{U/U}((s U).1) = x`, and `N_{U/U}` is the identity.
    have hpre := residualHomologyFibreSet_eq_preimage F x (le_refl (U : Subgroup G))
    have h := (Set.ext_iff.mp hpre ((s U).val)).mp (s U).property
    simp only [Set.mem_ofPred_eq] at h
    have hid : flexibilityResidualTransitionHomology F (le_refl (U : Subgroup G)) n
        = 𝟙 (groupHomology (F.residualRep U) n) :=
      flexibilityResidualTransitionHomology_self F U n
    rw [hid] at h
    simpa using h
  · -- Norm-transition coherence from section compatibility on `W ⟶ V`.
    intro V W hWV
    have hcoh := hs (homOfLE hWV : W ⟶ V)
    exact congrArg Subtype.val hcoh

omit [TotallyDisconnectedSpace G] in
/-- **`G/U`-invariance of the residual norm image `N_{U/V} A(V)`.**  For `V ≤ U`
the submodule `LinearMap.range (F.residualNormTransitionMap hVU) ⊆ A(U)` is stable
under the residual `G/U`-action: this is the `≤ comap` witness needed to exhibit
it as a subrepresentation of `A(U) = F.residualRep U`.  Residual analogue of
`layerNormImage_le_comap`, using the equivariance
`FlexibleFamily.residualNormTransitionMap_ρ`. -/
-- blueprint.tex cf:flexibility (homology-carrier norm-image core, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem residualNormImage_le_comap (F : FlexibleFamily A)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (g : G ⧸ U.toSubgroup) :
    LinearMap.range (F.residualNormTransitionMap hVU) ≤
      (LinearMap.range (F.residualNormTransitionMap hVU)).comap
        ((F.residualRep U).ρ g) := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective g
  exact ⟨(F.residualRep V).ρ (QuotientGroup.mk g') a,
    F.residualNormTransitionMap_ρ hVU g' a⟩

/-- The **residual norm image** `N_{U/V} A(V) = LinearMap.range
(F.residualNormTransitionMap hVU)` packaged as a `G ⧸ U`-representation,
restricting the residual `G/U`-action on `A(U) = F.residualRep U`.  Residual
analogue of `layerNormImageRep`. -/
-- blueprint.tex cf:flexibility (homology-carrier norm-image core, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
-- `@[implicit_reducible]`: a transparent wrapper — one `Rep.subrepresentation` application
-- (residual analogue of `layerNormImageRep`, tagged).
@[implicit_reducible]
noncomputable def residualNormImageRep (F : FlexibleFamily A)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    Rep k (G ⧸ U.toSubgroup) :=
  Rep.subrepresentation (F.residualRep U)
    (LinearMap.range (F.residualNormTransitionMap hVU))
    (residualNormImage_le_comap F hVU)

/-- The **subrepresentation inclusion** `incl_V : N_{U/V} A(V) ↪ A(U)` as a
morphism of `G ⧸ U`-representations.  Residual analogue of
`layerNormImageSubtype`. -/
-- blueprint.tex cf:flexibility (homology-carrier norm-image core, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
-- `@[implicit_reducible]`: a transparent wrapper — one `Rep.subtype` application
-- (residual analogue of `layerNormImageSubtype`, tagged).
@[implicit_reducible]
noncomputable def residualNormImageSubtype (F : FlexibleFamily A)
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    residualNormImageRep F hVU ⟶ F.residualRep U :=
  Rep.subtype (F.residualRep U)
    (LinearMap.range (F.residualNormTransitionMap hVU))
    (residualNormImage_le_comap F hVU)

omit [TotallyDisconnectedSpace G] in
/-- **Coefficient-level factorisation of the residual norm-transport through the
residual norm-image inclusion** (`\label{cf:flexibility}`, coefficient core,
`\label{cf:universal-norms-lc}`).  Residual analogue of
`exists_normImage_coeff_factor` (`GeneralDegreeNormImageFactor.lean`): the
composite coefficient morphism appearing in
`flexibilityResidualTransitionHomology` — the restricted layer coefficient norm
`restrictedCoeffNormLE` followed by the restricted third-isomorphism transport —
has image inside the residual norm submodule
`LinearMap.range (F.residualNormTransitionMap hVU)`, so it factors through the
subrepresentation inclusion `residualNormImageSubtype F hVU` via some coefficient
morphism `Φ`.  Its underlying value on a class `[x]` is `N_{U/V} x`
(`residualNormTransitionMap_coe`), identified via `restrictedCoeffNormLE_coe`,
`restrictedInfTransCoeffLinearEquiv_coe` and `normEndo_quotOfQuot_coe`.

Strictly smaller than the homology range containment: an equality of underlying
linear maps of `Rep`-morphisms with **no** group homology; the homology
functoriality glue in
`range_flexibilityResidualTransitionHomology_le_residualNormImage` consumes it via
`groupHomology.map_comp` + `groupHomology.map_congr`. -/
-- blueprint.tex cf:flexibility (residual coefficient-level norm-image factorisation, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem exists_residualNormImage_coeff_factor (F : FlexibleFamily A)
    {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    ∃ Φ : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) (F.sub V)
              (F.sub_le_comap V)).quotientToCoinvariants
              (quotOfQuot V.toSubgroup U.toSubgroup) ⟶
            Rep.res (QuotientGroup.quotientQuotientEquivQuotient
                       V.toSubgroup U.toSubgroup hVU).symm.symm.toMonoidHom
              (residualNormImageRep F hVU),
      (restrictedCoeffNormLE hVU (F.sub V) (F.sub U)
            (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le hVU)
          ≫ (Rep.resFunctor
                (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))).map
              (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient
                                V.toSubgroup U.toSubgroup hVU).symm
                  (subrepUD hVU (F.sub U) (F.sub_le_comap U))
                ≫ (Rep.resFunctor
                      (QuotientGroup.quotientQuotientEquivQuotient
                         V.toSubgroup U.toSubgroup hVU).symm.symm.toMonoidHom).map
                    (restrictedInfTransCoeffIso hVU (F.sub U)
                      (F.sub_le_comap U)).hom)).hom.toLinearMap
        = (Φ ≫ (Rep.resFunctor
              (QuotientGroup.quotientQuotientEquivQuotient
                 V.toSubgroup U.toSubgroup hVU).symm.symm.toMonoidHom).map
              (residualNormImageSubtype F hVU)).hom.toLinearMap := by
  -- Length (~50 lines): necessary — it builds the witness `Φ` (a corestriction, its
  -- intertwining proof, and the value computation `hval` via the `_coe` API of
  -- `restrictedCoeffNormLE` / `restrictedInfTransCoeffIso`).  The only reusable piece would be a
  -- generic "corestrict a `Rep` morphism to a subrepresentation containing its range", which
  -- Mathlib lacks for `Rep`; with one consumer here it is not extracted.  Strategy direct.
  classical
  -- Expose the norm-image subrepresentation as the plain range submodule so the
  -- module instances of the corestriction below match up definitionally.
  unfold residualNormImageRep residualNormImageSubtype
  -- Abbreviate the composite `Rep`-morphism whose underlying linear map is the LHS.
  set M := restrictedCoeffNormLE hVU (F.sub V) (F.sub U)
        (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le hVU)
      ≫ (Rep.resFunctor
            (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))).map
          (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient
                            V.toSubgroup U.toSubgroup hVU).symm
              (subrepUD hVU (F.sub U) (F.sub_le_comap U))
            ≫ (Rep.resFunctor
                  (QuotientGroup.quotientQuotientEquivQuotient
                     V.toSubgroup U.toSubgroup hVU).symm.symm.toMonoidHom).map
                (restrictedInfTransCoeffIso hVU (F.sub U) (F.sub_le_comap U)).hom) with hMdef
  -- Value of the composite on a coinvariant class `[x]`: it is `N_{U/V} x`.
  have hval : ∀ x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) (F.sub V)
        (F.sub_le_comap V)).V,
      M.hom.toLinearMap (Coinvariants.mk _ x) = F.residualNormTransitionMap hVU x := by
    intro x
    rw [hMdef, Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, Rep.hom_comp_toLinearMap,
      Rep.resMap_hom_toLinearMap, resSymmResHom_hom_toLinearMap]
    -- The restricted coefficient iso is `restrictedInfTransCoeffLinearEquiv` on
    -- `A`-vectors, and `restrictedInfTransCoeffLinearEquiv (restrictedCoeffNormLE [x])`
    -- is the restricted norm transition of `x`, i.e. `N_{U/V} x` on `A^U`-vectors.
    apply Subtype.ext
    rw [F.residualNormTransitionMap_coe, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.id_apply, Representation.IntertwiningMap.toLinearMap_apply,
      restrictedInfTransCoeffIso_hom_hom_apply, Representation.IntertwiningMap.toLinearMap_apply,
      restrictedInfTransCoeffLinearEquiv_restrictedCoeffNormLE, restrictedNormTransition_coe]
  -- The composite lands inside the residual norm image `N_{U/V} A(V)`.
  have hmem : ∀ z, M.hom.toLinearMap z ∈
      LinearMap.range (F.residualNormTransitionMap hVU) := by
    intro z
    refine Coinvariants.induction_on z (fun x => ?_)
    exact ⟨x, (hval x).symm⟩
  -- The witness `Φ`: corestrict `M` to the residual norm-image subrepresentation.
  refine ⟨Rep.ofHom ⟨LinearMap.codRestrict _ M.hom.toLinearMap hmem, fun g => ?_⟩, ?_⟩
  · -- Intertwining: follows from `M` and the inclusion `incl_V` both being morphisms.
    refine LinearMap.ext fun z => Subtype.ext ?_
    refine (Rep.hom_comm_apply M g z).trans ?_
    exact (Rep.hom_comm_apply
      (Rep.subtype (F.residualRep U)
        (LinearMap.range (F.residualNormTransitionMap hVU))
        (residualNormImage_le_comap F hVU))
      ((QuotientGroup.quotientQuotientEquivQuotient
          V.toSubgroup U.toSubgroup hVU).symm.symm.toMonoidHom g)
      (⟨M.hom.toLinearMap z, hmem z⟩ :
        LinearMap.range (F.residualNormTransitionMap hVU))).symm
  · -- `incl_V ∘ (corestriction of M) = M` (definitional).
    rfl

omit [TotallyDisconnectedSpace G] in
/-- **Per-`V` factorisation of `flexibilityResidualTransitionHomology` through the
residual norm-image coefficient submodule** (`\label{cf:flexibility}`
homology-carrier norm-image core, `i ≤ -2`, `\label{cf:universal-norms-lc}`).

For `V ≤ U` open normal and `n ≥ 1`, the range of the residual-carrier
homology-transition map `flexibilityResidualTransitionHomology F hVU n` on
`Hₙ(G/V, A(V))` is contained in the range of the group-homology functoriality
`groupHomology.map (𝟙 (G ⧸ U)) incl_V n` induced by the inclusion
`incl_V : N_{U/V} A(V) ↪ A(U)` of the residual norm-image subrepresentation.

Mirrors `range_layerNormTransitionHomology_le_normImage`
(`GeneralDegreeNormImageFactor.lean`): unfold
`flexibilityResidualTransitionHomology` to `restrictedDeflationHomologyLE ≫
transport`, fold with `groupHomology.map_comp`, route the residual coefficient
factorisation so the tail re-expresses as `… ≫ map (𝟙) residualNormImageSubtype n`,
then drop leading factors via `LinearMap.range_comp_le_range`. -/
-- blueprint.tex cf:flexibility (homology-carrier norm-image core, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem range_flexibilityResidualTransitionHomology_le_residualNormImage
    (F : FlexibleFamily A) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    LinearMap.range (flexibilityResidualTransitionHomology F hVU n).hom ≤
      LinearMap.range
        ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (residualNormImageSubtype F hVU) n :
            groupHomology (residualNormImageRep F hVU) n ⟶
            groupHomology (F.residualRep U) n)).hom := by
  -- Length (~55 lines): mostly the restated composite types of `tail_eq`/`key`; the logic is
  -- `map_comp`/`map_congr` + one `range_comp_le_range`.  The `h1` restatement of the source was
  -- folded into `key` (unfold + `rw` chain).  No construction at fault: the composite is the
  -- tagged `flexibilityResidualTransitionHomology`.  Strategy direct, not circular.
  obtain ⟨Φ, hΦ⟩ := exists_residualNormImage_coeff_factor F hVU
  -- Fold the tail `map id restrictedCoeffNormLE ≫ map φ transport` and re-route it
  -- through the residual norm-image inclusion `residualNormImageSubtype`.
  have tail_eq :
      groupHomology.map
            (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
            (restrictedCoeffNormLE hVU (F.sub V) (F.sub U)
              (F.sub_le_comap V) (F.sub_le_comap U) (F.transition_le hVU)) n
          ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient
                                 V.toSubgroup U.toSubgroup hVU).symm.symm.toMonoidHom
              (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient
                                V.toSubgroup U.toSubgroup hVU).symm
                  (subrepUD hVU (F.sub U) (F.sub_le_comap U))
                ≫ (Rep.resFunctor
                      (QuotientGroup.quotientQuotientEquivQuotient
                         V.toSubgroup U.toSubgroup hVU).symm.symm.toMonoidHom).map
                    (restrictedInfTransCoeffIso hVU (F.sub U) (F.sub_le_comap U)).hom) n
        = groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient
                               V.toSubgroup U.toSubgroup hVU).symm.symm.toMonoidHom Φ n
          ≫ groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (residualNormImageSubtype F hVU) n := by
    rw [← groupHomology.map_comp, ← groupHomology.map_comp]
    have hf : (QuotientGroup.quotientQuotientEquivQuotient
                 V.toSubgroup U.toSubgroup hVU).symm.symm.toMonoidHom.comp
            (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
          = (MonoidHom.id (G ⧸ U.toSubgroup)).comp
              (QuotientGroup.quotientQuotientEquivQuotient
                 V.toSubgroup U.toSubgroup hVU).symm.symm.toMonoidHom := by
      rw [MonoidHom.comp_id, MonoidHom.id_comp]
    exact groupHomology.map_congr hf hΦ n
  -- Assemble the factorisation of the whole transition map.
  have key : flexibilityResidualTransitionHomology F hVU n
      = (ContinuousCohomology.coinflationHomology
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) (F.sub V)
              (F.sub_le_comap V))
            (quotOfQuot V.toSubgroup U.toSubgroup) n
          ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient
                                 V.toSubgroup U.toSubgroup hVU).symm.symm.toMonoidHom
              Φ n)
        ≫ groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (residualNormImageSubtype F hVU) n := by
    -- `restrictedDeflationHomologyLE = coinflation ≫ map id restrictedCoeffNormLE`.
    unfold flexibilityResidualTransitionHomology restrictedDeflationHomologyLE
    rw [groupHomology.functor_map, Category.assoc, tail_eq, ← Category.assoc]
  -- Package the factorisation as `flex = β ≫ (map 𝟙 incl_V)` with `β` at the
  -- residual-rep morphism type.  Binding `β` through an existential keeps the
  -- subrep-based coinflation domain behind an abstract variable, so the composite
  -- `.hom` below stays at the honest `homology (F.residualRep V)`-based type and
  -- the range-drop `LinearMap.range_comp_le_range` applies cleanly.
  obtain ⟨β, hβ⟩ :
      ∃ β : groupHomology (F.residualRep V) n ⟶
          groupHomology (residualNormImageRep F hVU) n,
        flexibilityResidualTransitionHomology F hVU n
          = β ≫ groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (residualNormImageSubtype F hVU) n :=
    ⟨_, key⟩
  rw [hβ, ModuleCat.hom_comp]
  exact LinearMap.range_comp_le_range _ _

/-!
## Residual homology-carrier descent (moved downstream)

The residual-rep homology-coefficient descent glue
(`iInf_range_residualNormImage_le_range_unInclusion`,
`flexibilityResidualTransitionHomology_thread_descends`,
`iInf_flexibilityResidualTransitionHomology_range_le_unInclusion`) and the
`UN`-carrier cascade (`flexibilityLimit_UNcarrier_*`) formerly stated here now
live, fully proved, in `ClassFieldTheory.FlexibilityUNCarrierDescent`.  Their
coefficient-level descent proof consumes the residual categorical-limit lift and
the residual limit-comparison surjectivity, which sit in modules that
transitively import this one, so they cannot live here without an import cycle
(mirroring the layer split `GeneralDegreeHomologyDescent` /
`GeneralDegreeUniversalNormCarrier`).
-/

end UNCarrierBridge

end ClassFieldTheory
