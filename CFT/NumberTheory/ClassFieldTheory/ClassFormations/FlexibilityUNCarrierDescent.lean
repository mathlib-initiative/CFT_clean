/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityUNCarrierBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityResidualLimitLiftClass

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityResidualLimitComparison

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualGeneralDegreeHomologyDescent


/-!
# Residual homology-carrier descent through the `UN` carrier (proved)

This module hosts the residual-rep homology-coefficient descent glue and the
`UN`-carrier cascade that were originally *stated* (with the coefficient-level
descent `sorry`d) in `FlexibilityUNCarrierBridge.lean`.

The genuine proof of the coefficient-level descent
`iInf_range_residualNormImage_le_range_unInclusion` consumes the residual
categorical-limit lift (`exists_residual_limit_lift_over_class`,
`FlexibilityResidualLimitLiftClass.lean`) and the residual limit-comparison
surjectivity (`residualUniversalNormsToLimit_surjective`,
`ResidualGeneralDegreeHomologyDescent.lean`).  Both of those modules
*transitively import* `FlexibilityUNCarrierBridge.lean` (they refer to
`residualNormImageRep`/`residualNormImageSubtype`/`unInclusion` and the residual
norm-image homology diagram defined there), so the descent glue cannot live in
the bridge without an import cycle.  This exactly mirrors the layer organisation:
`iInf_range_layerNormImage_le_range_universalNorms` and the `UN`-carrier cascade
live *downstream* of the layer engine (`GeneralDegreeHomologyDescent.lean` /
`GeneralDegreeUniversalNormCarrier.lean`), not beside the carrier definitions.

The whole descent block therefore lives here, downstream of both residual
children.  Nothing else imports these declarations except
`FlexibilityUNCarrierSection.lean`, which now imports this module.

-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

section UNCarrierBridge

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-- **Residual-rep homology-coefficient descent** (`\label{cf:flexibility}`
varprojlim exactness on compact groups, `i ≤ -2`; `\label{cf:universal-norms-lc}`).

Residual analogue of `iInf_range_layerNormImage_le_range_universalNorms`.  A class
`x ∈ Hₙ(G/U, A(U))` that lies, for every `V ≤ U`, in the range of the
group-homology functoriality induced by the residual norm-image inclusion
`residualNormImageSubtype F hVU : N_{U/V} A(V) ↪ A(U)`, descends to a single
class in the range of the `UN_U`-carrier inclusion
`unInclusion F U : UN_U ↪ A(U) = F.residualRep U`.

This is the genuine König compact-fibre / exact-inverse-limit descent on the
decreasing residual coefficient filtration `V ↦ N_{U/V} A(V)` (limit
`layerUniversalNorms A U` inside `A(U)`).

Proved here (mirroring `iInf_range_layerNormImage_le_range_universalNorms`) via
the residual König fibre lift and the residual limit-comparison surjectivity. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem iInf_range_residualNormImage_le_range_unInclusion (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(V) closed submodule, i ≤ -2): the genuine
    -- flexible-family closedness premise required by the residual compact
    -- inverse-limit machinery (the residual carrier sits inside `A(V) = F.sub V`,
    -- whose compactness needs `hcl`; unlike the layer case no proxy is available).
    -- It is a faithful blueprint hypothesis of the flexibility setting, threaded
    -- from the caller `flexibilityResidualTransitionHomology_thread_descends`.
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (x : groupHomology (F.residualRep U) n)
    (hx : ∀ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        x ∈ LinearMap.range
          ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (residualNormImageSubtype F hVU) n :
              groupHomology (residualNormImageRep F hVU) n ⟶
              groupHomology (F.residualRep U) n)).hom) :
    x ∈ LinearMap.range
        ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (unInclusion F U) n :
            groupHomology (layerUniversalNormsRep A U) n ⟶
            groupHomology (F.residualRep U) n)).hom := by
  -- Machine-checked glue mirroring `iInf_range_layerNormImage_le_range_universalNorms`
  -- (`GeneralDegreeHomologyDescent.lean`): combine the residual König fibre-limit
  -- lift over `x` (`exists_residual_limit_lift_over_class`, child -1) with the
  -- residual limit-comparison surjectivity (`residualUniversalNormsToLimit_surjective`,
  -- child -2), doing the reindexing/composition bookkeeping at the top index `V = U`.
  obtain ⟨ℓ, hℓ⟩ := exists_residual_limit_lift_over_class F hlc hcl U n x hx
  obtain ⟨w, hw⟩ := residualUniversalNormsToLimit_surjective F hlc U n hcl ℓ
  refine ⟨w, ?_⟩
  -- Work at the top index `V = U` of the cofiltered poset `{V ≤ U}`.
  set V : normImageHomIndex U := ⟨U, le_refl U⟩ with hV
  -- `unInclusion F U : UN_U ↪ A(U)` factors as
  -- `UN_U ↪ N_{U/U} A(U) ↪ A(U)`, so on homology
  -- `map id (unInclusion) = map id (residualUniversalNormsToNormImage_V) ≫ map id (incl_V)`.
  have hcomp :
      residualUniversalNormsToNormImage F hlc V.property ≫ residualNormImageSubtype F V.property
        = unInclusion F U :=
    residualUniversalNormsToNormImage_comp_subtype F hlc V.property
  have hb :
      (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (residualUniversalNormsToNormImage F hlc V.property) n)
        ≫ (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (residualNormImageSubtype F V.property) n)
        = (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (unInclusion F U) n :
            groupHomology (layerUniversalNormsRep A U) n ⟶
            groupHomology (F.residualRep U) n) := by
    rw [← groupHomology.map_id_comp, hcomp]
  -- The residual comparison map's `V`-leg is `map (residualUniversalNormsToNormImage_V)`.
  have ha :
      residualUniversalNormsToLimit F hlc U n
          ≫ Limits.limit.π (residualNormImageHomologyDiagram F U n) V
        = groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (residualUniversalNormsToNormImage F hlc V.property) n :=
    residualUniversalNormsToLimit_π F hlc U n V
  -- Reduce the goal along `hb`, `ha`, `hw`, then close with the `V`-leg fact `hℓ`.
  rw [← hb, ModuleCat.hom_comp, LinearMap.comp_apply, ← ha, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [hw]
  exact hℓ V

/-- **Residual thread descent through the UN carrier** (`\label{cf:flexibility}`,
varprojlim exactness on compact groups, `i ≤ -2`; `\label{cf:universal-norms-lc}`).

The residual-rep analogue of `layerNormTransitionHomology_thread_descends`
(`GeneralDegreeHomologyDescent.lean`): a coherent thread `(y_V)_V` of
residual-carrier classes with `y_U = x` and transition coherence
`flexibilityResidualTransitionHomology F hWV n (y_W) = y_V` descends to a single
class, i.e. `x` lies in the range of the group-homology functoriality
`groupHomology.map 𝟙 (unInclusion F U) n : Hₙ(G⧸U, UN_U) → Hₙ(G⧸U, A(U))`
induced by the residual embedding `unInclusion F U : UN_U ↪ A(U) = F.residualRep U`.

This is the Mittag-Leffler / exact-inverse-limit descent on the decreasing
residual coefficient filtration, corestricted to `A(U)` via `unInclusion`, using
the residual inclusion-compatibility square
`flexibilityResidualTransitionHomology_unInclusion_square`.  Proof deferred to
`class-formations-5-2-2-2-1-1-1-2-1-3-1-1-1-1-3-1-1-1-1-2`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem flexibilityResidualTransitionHomology_thread_descends
    (F : FlexibleFamily A) (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(U) closed submodule, i ≤ -2)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (x : groupHomology (F.residualRep U) n)
    (y : ∀ V : OpenNormalSubgroup G,
        groupHomology (F.residualRep V) n)
    (hyU : y U = x)
    (hcoh : ∀ (V W : OpenNormalSubgroup G) (hWV : (W : Subgroup G) ≤ (V : Subgroup G)),
        (flexibilityResidualTransitionHomology F hWV n).hom (y W) = y V) :
    x ∈ LinearMap.range
        ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (unInclusion F U) n :
            groupHomology (layerUniversalNormsRep A U) n ⟶
            groupHomology (F.residualRep U) n)).hom := by
  -- Machine-checked glue mirroring `layerNormTransitionHomology_thread_descends`:
  -- the coherent residual König thread lands, for every `V ≤ U`, in the range of
  -- the residual norm-image inclusion; the residual fibre-limit descent
  -- (`iInf_range_residualNormImage_le_range_unInclusion`) then places `x` in the
  -- range of the `UN_U`-carrier inclusion `unInclusion F U`.
  refine iInf_range_residualNormImage_le_range_unInclusion F hlc hcl U n x ?_
  intro V hVU
  have hxeq : (flexibilityResidualTransitionHomology F hVU n).hom (y V) = x := by
    rw [hcoh U V hVU, hyU]
  refine range_flexibilityResidualTransitionHomology_le_residualNormImage F hVU n ?_
  rw [← hxeq]; exact LinearMap.mem_range_self _ _

/-- **Residual-carrier norm-image descent** (`\label{cf:flexibility}`, varprojlim
exactness on compact groups, `i ≤ -2`; `\label{cf:universal-norms-lc}`).

The residual-rep analogue of
`iInf_layerNormTransitionHomology_range_le_universalNorms`: for `n ≥ 1`, the
categorical intersection over all open normal `V ⊆ U` of the ranges of the
residual-rep transitions `flexibilityResidualTransitionHomology F hVU n` lies in
the range of the group-homology functoriality
`groupHomology.map 𝟙 (unInclusion F U) n : Hₙ(G⧸U, UN_U) → Hₙ(G⧸U, A(U))`
induced by the residual embedding `unInclusion F U : UN_U ↪ A(U) = F.residualRep U`.

This is the König compact-fibre / inverse-limit descent argument
(`nonempty_sections_of_compact_t2_cofiltered_system`, as in
`universalNorms_limit_surjective`) transported to the residual-rep homology
carriers: a class in the transition intersection yields a coherent thread of
residual norm-preimages that descends to a single `UN_U`-carrier class.  It is the
corestriction to `A(U)` (via `unInclusion`) of the whole-layer descent, using the
residual inclusion-compatibility square
`flexibilityResidualTransitionHomology_unInclusion_square`.  Proof deferred to
`class-formations-5-2-2-2-1-1-1-2-1-3-1-1-1-1-3-1-1-1-1`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem iInf_flexibilityResidualTransitionHomology_range_le_unInclusion
    (F : FlexibleFamily A) (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(U) closed submodule, i ≤ -2)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    (⨅ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        LinearMap.range (flexibilityResidualTransitionHomology F hVU n).hom)
      ≤ LinearMap.range
          ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (unInclusion F U) n :
              groupHomology (layerUniversalNormsRep A U) n ⟶
              groupHomology (F.residualRep U) n)).hom := by
  -- Machine-checked reduction mirroring the UN-side
  -- `iInf_layerNormTransitionHomology_range_le_universalNorms`: a class in the
  -- residual transition intersection yields a coherent König thread of residual
  -- norm-preimages (`exists_flexibilityResidualTransitionHomology_thread`), which
  -- descends to a single `UN_U`-carrier class through `unInclusion F U`
  -- (`flexibilityResidualTransitionHomology_thread_descends`).
  intro x hx
  obtain ⟨y, hyU, hcoh⟩ :=
    exists_flexibilityResidualTransitionHomology_thread F hlc hcl U n x hx
  exact flexibilityResidualTransitionHomology_thread_descends F hlc hcl U n x y hyU hcoh

/-- **Homology-carrier UN-range containment of a killed A(U)-component**
(`\label{cf:flexibility}`, varprojlim exactness on compact groups, `i ≤ -2`;
`\label{cf:universal-norms-lc}`).

The honest norm-image content of `flexibilityLimit_UNcarrier_range`, stated on the
group-homology carrier `Hₙ(G⧸U, ·)` (no presentation-iso transport).  Transported
through the presentation iso `tateNegIsoHomology (F.residualRep U)`, the killed
`U`-component `c := (flexibilityLimitπ (Int.negSucc n) hi U).hom t` lies in the
range of the homology functoriality `groupHomology.map 𝟙 (unInclusion F U) n :
Hₙ(G⧸U, UN_U) → Hₙ(G⧸U, A(U))`.

This is the residual-rep analogue of
`iInf_layerNormTransitionHomology_range_le_universalNorms` (which lands the
transition intersection in the range of `groupHomology.map 𝟙
(layerUniversalNormsSubtype A U) n`, i.e. into `A^U`): here the lift is corestricted
to `A(U) = F.residualRep U` via the residual embedding `unInclusion`, using the
residual-side transition machinery (`flexibilityResidualTransitionHomology`, the
inclusion-compatibility square `flexibilityResidualTransitionHomology_unInclusion_square`,
and the presentation-naturality `flexibilityResidualTransitionHomology_presentation_conj`)
together with the thread cone law `flexibilityLimitπ_comp_transition`.  Proof
deferred to `class-formations-5-2-2-2-1-1-1-2-1-3-1-1-1-1-3-1-1-1`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem flexibilityLimit_UNcarrier_range_homology (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(U) closed submodule, i ≤ -2)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {n : ℕ} [NeZero n]
    (hi : (Int.negSucc n : ℤ) ≤ -1) (hi2 : (Int.negSucc n : ℤ) ≤ -2)
    (hmn : (Int.negSucc n : ℤ) = -((n : ℤ) + 1))
    (t : F.flexibilityLimit (Int.negSucc n) hi)
    (h : ∀ V : OpenNormalSubgroup G,
      ((tateCohomologyFunctor (Int.negSucc n)).map (F.inclusion V)).hom
          ((F.flexibilityLimitπ (Int.negSucc n) hi V).hom t) = 0)
    (U : OpenNormalSubgroup G) :
    ∃ e : groupHomology (layerUniversalNormsRep A U) n,
      (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (unInclusion F U) n :
          groupHomology (layerUniversalNormsRep A U) n ⟶
            groupHomology (F.residualRep U) n).hom e
        = (tateNegIsoHomology (F.residualRep U) (Int.negSucc n) n hmn).hom.hom
            ((F.flexibilityLimitπ (Int.negSucc n) hi U).hom t) := by
  have _ := hi2
  have _ := h
  -- Machine-checked reduction to the residual-carrier norm-image descent
  -- `iInf_flexibilityResidualTransitionHomology_range_le_unInclusion`.
  -- The genuine flexibility content discharged *here* is that the
  -- presentation-transport `z_U := tateNegIso_U.hom c` of the killed component
  -- `c := (flexibilityLimitπ … U).hom t` is a simultaneous residual norm-image
  -- from every `V ⊆ U`, hence lands in the transition intersection.  The
  -- remaining König descent (intersection into the range of `unInclusion F U`)
  -- is the residual analogue of
  -- `iInf_layerNormTransitionHomology_range_le_universalNorms`.
  refine iInf_flexibilityResidualTransitionHomology_range_le_unInclusion F hlc hcl U n ?_
  -- `z_U` lies in the range of every residual transition `hVU`, witnessed by
  -- `z_V := tateNegIso_V.hom ((flexibilityLimitπ … V).hom t)`.
  simp only [Submodule.mem_iInf, LinearMap.mem_range]
  intro V hVU
  refine ⟨(tateNegIsoHomology (F.residualRep V) (Int.negSucc n) n hmn).hom.hom
      ((F.flexibilityLimitπ (Int.negSucc n) hi V).hom t), ?_⟩
  -- Presentation naturality of the residual transition
  -- (`flexibilityResidualTransitionHomology_presentation_conj`) turns the
  -- residual transition of `z_V` into the presentation-transport of
  -- `F.transition hVU c_V`; the thread cone law rewrites that as `c_U`.
  have hpc := congrArg
    (fun m : (tateCohomologyFunctor (Int.negSucc n)).obj (F.residualRep V) ⟶
        groupHomology (F.residualRep U) n =>
      m.hom ((F.flexibilityLimitπ (Int.negSucc n) hi V).hom t))
    (flexibilityResidualTransitionHomology_presentation_conj F hi n hmn hVU)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hpc
  have hcone : (F.transition (show V ≤ U from hVU) (Int.negSucc n) hi).hom
        ((F.flexibilityLimitπ (Int.negSucc n) hi V).hom t)
      = (F.flexibilityLimitπ (Int.negSucc n) hi U).hom t := by
    have hw := congrArg
      (fun m : F.flexibilityLimit (Int.negSucc n) hi ⟶
          (tateCohomologyFunctor (Int.negSucc n)).obj (F.residualRep U) =>
        m.hom t)
      (F.flexibilityLimitπ_comp_transition (Int.negSucc n) hi (show V ≤ U from hVU))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using hw
  rw [hpc, hcone]

/-- **Class-level UN-range containment of a killed A(U)-component**
(`cf:flexibility`, varprojlim exactness on compact groups, `i ≤ -2`;
`cf:universal-norms-lc`).  The killed `U`-component
`c := (flexibilityLimitπ (Int.negSucc n) hi U).hom t` lies in the range of the
map `Θⁱ(G⧸U, UN_U) → Θⁱ(G⧸U, A(U))` induced by `unInclusion F U`.  This is the
class-level (representative-free) norm-image content underlying
`flexibilityLimit_UNcarrier_cocycle_lift`; the presentation-iso transport is
discharged here by reduction to the homology-carrier form
`flexibilityLimit_UNcarrier_range_homology`. -/
theorem flexibilityLimit_UNcarrier_range (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(U) closed submodule, i ≤ -2)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {n : ℕ} [NeZero n]
    (hi : (Int.negSucc n : ℤ) ≤ -1) (hi2 : (Int.negSucc n : ℤ) ≤ -2)
    (t : F.flexibilityLimit (Int.negSucc n) hi)
    (h : ∀ V : OpenNormalSubgroup G,
      ((tateCohomologyFunctor (Int.negSucc n)).map (F.inclusion V)).hom
          ((F.flexibilityLimitπ (Int.negSucc n) hi V).hom t) = 0)
    (U : OpenNormalSubgroup G) :
    ∃ d : (tateCohomologyFunctor (Int.negSucc n)).obj
        (layerUniversalNormsRep A U),
      ((tateCohomologyFunctor (Int.negSucc n)).map (unInclusion F U)).hom d
        = (F.flexibilityLimitπ (Int.negSucc n) hi U).hom t := by
  -- Machine-checked reduction of the *Tate-level* range containment to the
  -- honest *homology-carrier*-level range containment, discharging the
  -- presentation-iso transport.  Degree bookkeeping: `Int.negSucc n = -(n+1)`.
  have hmn : (Int.negSucc n : ℤ) = -((n : ℤ) + 1) := by
    rw [Int.negSucc_eq]
  -- The homology-carrier range containment (residual analogue of
  -- `iInf_layerNormTransitionHomology_range_le_universalNorms`) yields a
  -- UN-carrier homology class `e` mapping, through `unInclusion F U` on `Hₙ`, to
  -- the presentation-transport of the killed component.
  obtain ⟨e, he⟩ := flexibilityLimit_UNcarrier_range_homology F hlc hcl hi hi2 hmn t h U
  -- Transport `e` back to a Tate class on the UN carrier through the presentation
  -- iso; the presentation-naturality (`tateNegIsoHomology_inv_naturality`) turns
  -- the homology recovery into the Tate recovery, cancelling the hom–inv pair.
  refine ⟨(tateNegIsoHomology (layerUniversalNormsRep A U) (Int.negSucc n) n hmn).inv.hom e, ?_⟩
  have hnat := tateNegIsoHomology_inv_naturality (unInclusion F U) (Int.negSucc n) n hmn
  have happ := congrArg
    (fun m : groupHomology (layerUniversalNormsRep A U) n ⟶
        (tateCohomologyFunctor (Int.negSucc n)).obj (F.residualRep U) =>
      m.hom e) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [happ, he]
  have hii := congrArg
    (fun m : (tateCohomologyFunctor (Int.negSucc n)).obj (F.residualRep U) ⟶
        (tateCohomologyFunctor (Int.negSucc n)).obj (F.residualRep U) =>
      m.hom ((F.flexibilityLimitπ (Int.negSucc n) hi U).hom t))
    (tateNegIsoHomology (F.residualRep U) (Int.negSucc n) n hmn).hom_inv_id
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.id_apply] using hii

-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem flexibilityLimit_UNcarrier_cocycle_lift (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(U) closed submodule, i ≤ -2)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {n : ℕ} [NeZero n]
    (hi : (Int.negSucc n : ℤ) ≤ -1) (hi2 : (Int.negSucc n : ℤ) ≤ -2)
    (t : F.flexibilityLimit (Int.negSucc n) hi)
    (h : ∀ V : OpenNormalSubgroup G,
      ((tateCohomologyFunctor (Int.negSucc n)).map (F.inclusion V)).hom
          ((F.flexibilityLimitπ (Int.negSucc n) hi V).hom t) = 0)
    (U : OpenNormalSubgroup G) [DecidableEq (G ⧸ U.toSubgroup)] :
    ∃ (x' : Rep.EquivariantValueFun (layerUniversalNormsRep A U)
          (Fin (n + 1) → (G ⧸ U.toSubgroup)))
      (hx' : TateCohomology.IsCompleteResolutionCocycle (layerUniversalNormsRep A U) n x'),
      ((tateCohomologyFunctor (Int.negSucc n)).map (unInclusion F U)).hom
          (TateCohomology.tateNegClass (layerUniversalNormsRep A U) n x' hx')
        = (F.flexibilityLimitπ (Int.negSucc n) hi U).hom t := by
  -- Machine-checked reduction: the class-level range containment
  -- `flexibilityLimit_UNcarrier_range` yields SOME `d : Θⁱ(G⧸U, UN_U)` with
  -- `map (unInclusion F U) d = c`.  Extracting a complete-resolution cocycle
  -- representative of `d` via `exists_tateNegClass` (the genuine passage from an
  -- abstract Tate class to an equivariant value-function cocycle, discharged
  -- here) gives the required `x'`, `hx'`, with `tateNegClass … = d`.
  obtain ⟨d, hd⟩ := flexibilityLimit_UNcarrier_range F hlc hcl hi hi2 t h U
  obtain ⟨x', hx', hz⟩ :=
    ContinuousCohomology.exists_tateNegClass (layerUniversalNormsRep A U) n d
  refine ⟨x', hx', ?_⟩
  -- `groupCohomology.tateNegClass = TateCohomology.tateNegClass` definitionally.
  rw [show TateCohomology.tateNegClass (layerUniversalNormsRep A U) n x' hx' = d from hz.symm]
  exact hd

/-- **Tate-level UN-lift of a killed A(U)-component** (`\label{cf:flexibility}`,
varprojlim exactness on compact groups, `i ≤ -2`; `\label{cf:universal-norms-lc}`).

The genuine flexibility content, stated at the Tate-cohomology level (no homology
presentation transport): the component `c := (flexibilityLimitπ i hi U).hom t`
lies in the image of the map `Θⁱ(G⧸U, UN_U) → Θⁱ(G⧸U, A(U))` induced by the UN
inclusion `unInclusion F U`.

Mathematical content: the class-level UN-lift
`flexibilityLimit_UNcarrier_cocycle_lift` produces SOME `UN_U`-valued
complete-resolution cocycle `x'` whose Tate class `d := tateNegClass
(layerUniversalNormsRep A U) n x' hx'` satisfies `(tateCohomologyFunctor i).map
(unInclusion F U) d = c` — recovering the class `c`, not any fixed representative.
This theorem is a formal consequence of that lemma. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem flexibilityLimit_UNcarrier_tate_lift (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(U) closed submodule, i ≤ -2)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2)
    (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n]
    (t : F.flexibilityLimit i hi)
    (h : ∀ U : OpenNormalSubgroup G,
      ((tateCohomologyFunctor i).map (F.inclusion U)).hom
          ((F.flexibilityLimitπ i hi U).hom t) = 0)
    (U : OpenNormalSubgroup G) :
    ∃ d : (tateCohomologyFunctor i).obj (layerUniversalNormsRep A U),
      ((tateCohomologyFunctor i).map (unInclusion F U)).hom d
        = (F.flexibilityLimitπ i hi U).hom t := by
  classical
  -- Degree normalization: `i = -(n+1) = Int.negSucc n`, so every layer is described
  -- by the complete-resolution value-function model of `foundations:tate-def`.
  have hi_eq : i = Int.negSucc n := by rw [hmn, Int.negSucc_eq]
  subst hi_eq
  -- The genuine flexibility norm-image content, at *class* level: the component
  -- `c` is the `unInclusion F U`-image of the Tate class of SOME `UN_U`-valued
  -- complete-resolution cocycle `x'` (no claim about a fixed representative).
  obtain ⟨x', hx', hclass⟩ :=
    flexibilityLimit_UNcarrier_cocycle_lift F hlc hcl hi hi2 t h U
  -- The lifted UN class is the required `d`.
  exact ⟨TateCohomology.tateNegClass (layerUniversalNormsRep A U) n x' hx', hclass⟩

/-- **Per-`U` UN-lift of a killed A(U)-component** (`\label{cf:flexibility}`,
varprojlim exactness on compact groups, `i ≤ -2`; `\label{cf:universal-norms-lc}`).

Fix a thread `t : F.flexibilityLimit i hi` all of whose components die after the
layer inclusion (`h`).  Then for each `U` the `U`-component
`(flexibilityLimitπ i hi U).hom t : Θⁱ(G⧸U, A(U))` lifts through the UN carrier:
there is a class `y : Hₙ(G⧸U, layerUniversalNormsRep A U)` such that

* (vanishing) `y` dies after the UN inclusion into `A^U`
  (`groupHomology.map 𝟙 (layerUniversalNormsSubtype A U) n · y = 0`); and
* (recovery)  transported through the presentation iso for `F.residualRep U`, the
  image of `y` under `unInclusion F U` recovers the component
  `(flexibilityLimitπ i hi U).hom t`.

Mathematical content: represent the component via `exists_tateNegClass`; `h U`
plus `inclusion_tateNegClass_map_eq_zero_iff` shows the `A^U`-image is a
coboundary, so the underlying cocycle values are simultaneous norm-images and the
class lands in `universalNorms ⊆ A(U)` (`mem_universalNorms`), i.e. lifts to the
UN carrier.  Proof deferred to `class-formations-5-2-2-2-1-1-1-2-1-3-1`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem flexibilityLimit_UNcarrier_local_lift (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(U) closed submodule, i ≤ -2)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2)
    (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n]
    (t : F.flexibilityLimit i hi)
    (h : ∀ U : OpenNormalSubgroup G,
      ((tateCohomologyFunctor i).map (F.inclusion U)).hom
          ((F.flexibilityLimitπ i hi U).hom t) = 0)
    (U : OpenNormalSubgroup G) :
    ∃ y : groupHomology (layerUniversalNormsRep A U) n,
      (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (unInclusion F U) n :
          groupHomology (layerUniversalNormsRep A U) n ⟶
            groupHomology (F.residualRep U) n).hom y
        = (tateNegIsoHomology (F.residualRep U) i n hmn).hom.hom
            ((F.flexibilityLimitπ i hi U).hom t) := by
  -- Machine-checked reduction to the Tate-level lift of `c` through `unInclusion`.
  obtain ⟨d, hd⟩ :=
    flexibilityLimit_UNcarrier_tate_lift F hlc hcl hi hi2 n hmn t h U
  refine ⟨(tateNegIsoHomology (layerUniversalNormsRep A U) i n hmn).hom.hom d, ?_⟩
  -- Coefficient-naturality of the presentation iso at `unInclusion F U`.
  have hnat := tateNegIsoHomology_hom_naturality (unInclusion F U) i n hmn
  have hap := congrArg
    (fun m : (tateCohomologyFunctor i).obj (layerUniversalNormsRep A U) ⟶
        groupHomology (F.residualRep U) n =>
      m.hom d) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hap
  rw [hd] at hap
  exact hap.symm

-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem flexibilityLimit_UNcarrier_local (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    -- blueprint.tex cf:flexibility (A(U) closed submodule, i ≤ -2)
    (hcl : ∀ V : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology V.toOpenSubgroup) (SetLike.coe (F.sub V)))
    {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2)
    (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n]
    (t : F.flexibilityLimit i hi)
    (h : ∀ U : OpenNormalSubgroup G,
      ((tateCohomologyFunctor i).map (F.inclusion U)).hom
          ((F.flexibilityLimitπ i hi U).hom t) = 0)
    (U : OpenNormalSubgroup G) :
    ∃ y : groupHomology (layerUniversalNormsRep A U) n,
      ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerUniversalNormsSubtype A U) n :
          groupHomology (layerUniversalNormsRep A U) n ⟶
            groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)).hom y = 0
    ∧ (tateNegIsoHomology (F.residualRep U) i n hmn).inv.hom
          ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup)) (unInclusion F U) n :
              groupHomology (layerUniversalNormsRep A U) n ⟶
                groupHomology (F.residualRep U) n).hom y)
        = (F.flexibilityLimitπ i hi U).hom t := by
  -- The genuine flexibility content: the presentation-transported component
  -- `z = (tateNegIsoHomology (F.residualRep U) …).hom.hom c` lifts through the UN
  -- inclusion `unInclusion F U`.  Everything else is formal.
  obtain ⟨y, hy⟩ :=
    flexibilityLimit_UNcarrier_local_lift F hlc hcl hi hi2 n hmn t h U
  refine ⟨y, ?_, ?_⟩
  · -- Vanishing after the UN inclusion into `A^U`.
    -- `layerUniversalNormsSubtype = unInclusion ≫ F.inclusion`, so the UN-image is
    -- the `F.inclusion`-image of the lifted class, i.e. of `z`; naturality of the
    -- presentation iso turns it into the `Θⁱ`-image of the component, which dies
    -- by hypothesis `h U`.
    rw [unInclusion_comp_inclusion F U, groupHomology.map_id_comp]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hy]
    have hconj := tateNegLayerPresentation_inclusion_conj F U i n hmn
    simp only [tateNegLayerPresentation_hom] at hconj
    have hap := congrArg
      (fun m : (tateCohomologyFunctor i).obj (F.residualRep U) ⟶
          groupHomology (Rep.quotientToInvariants A U.toSubgroup) n =>
        m.hom ((F.flexibilityLimitπ i hi U).hom t)) hconj
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hap
    rw [← hap, h U, map_zero]
  · -- Recovery through the presentation iso: `inv.hom (map unInclusion y)`
    -- `= inv.hom (hom.hom c) = c`.
    rw [hy]
    have hii := (tateNegIsoHomology (F.residualRep U) i n hmn).hom_inv_id
    have := congrArg
      (fun m : (tateCohomologyFunctor i).obj (F.residualRep U) ⟶
          (tateCohomologyFunctor i).obj (F.residualRep U) =>
        m.hom ((F.flexibilityLimitπ i hi U).hom t)) hii
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.id_apply] using this


/-- **Residual-side transition intertwining of the UN-carrier recovery relation**
(`\label{cf:flexibility}`, varprojlim exactness on compact groups, `i ≤ -2`;
`\label{cf:universal-norms-lc}`).

This is the residual-side naturality core of the fibre-preservation step, stated
without the flexibility thread: for `W ≤ V` open normal and `n ≥ 1`, if a
UN-carrier class `y` on `W` maps, through the UN inclusion `unInclusion F W`, to
the presentation transport `tateNegIsoHomology (F.residualRep W) … · w` of an
arbitrary residual Tate class `w : Θⁱ(G⧸W, A(W))`, then its UN-side transition
`layerUniversalNormsTransitionHomology hWV n · y` maps, through `unInclusion F V`,
to the presentation transport of the modified-deflation image
`F.transition hWV i hi · w`.

Equivalently: the UN-side transition, the residual-side modified-deflation
transition `F.transition`, and the UN inclusions `unInclusion` fit into a single
naturality square, transported through the presentation iso `tateNegIsoHomology`.
This is the genuine residual naturality content (the analogue for the residual
embedding `UN ↪ A(·)` of the whole-layer inclusion square
`layerUniversalNormsSubtype_transition_square` combined with the presentation
naturality `tateNegLayerPresentation_transition_conj`); it carries no flexibility
thread and no cofiltered-limit content.  Proof deferred to
`class-formations-5-2-2-2-1-1-1-2-1-3-2-1-2-1`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem flexibilityLimit_UNcarrier_residual_transition (F : FlexibleFamily A)
    {i : ℤ} (hi : i ≤ -1)
    (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n]
    {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (w : (tateCohomologyFunctor i).obj (F.residualRep W))
    (y : groupHomology (layerUniversalNormsRep A W) n)
    (hy : (groupHomology.map (MonoidHom.id (G ⧸ W.toSubgroup)) (unInclusion F W) n :
            groupHomology (layerUniversalNormsRep A W) n ⟶
              groupHomology (F.residualRep W) n).hom y
          = (tateNegIsoHomology (F.residualRep W) i n hmn).hom.hom w) :
    (groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) (unInclusion F V) n :
        groupHomology (layerUniversalNormsRep A V) n ⟶
          groupHomology (F.residualRep V) n).hom
        ((layerUniversalNormsTransitionHomology (A := A) hWV n).hom y)
      = (tateNegIsoHomology (F.residualRep V) i n hmn).hom.hom
          ((F.transition (show W ≤ V from hWV) i hi).hom w) := by
  -- Machine-checked reduction: transport `y` across the residual inclusion square,
  -- apply the recovery hypothesis `hy`, then rewrite through the presentation
  -- naturality square.  The two squares are the residual analogues of
  -- `layerUniversalNormsSubtype_transition_square` and
  -- `tateNegLayerPresentation_transition_conj`.
  have eqA := congrArg
    (fun m : groupHomology (layerUniversalNormsRep A W) n ⟶
        groupHomology (F.residualRep V) n => m.hom y)
    (flexibilityResidualTransitionHomology_unInclusion_square F hWV n)
  have eqB := congrArg
    (fun m : (tateCohomologyFunctor i).obj (F.residualRep W) ⟶
        groupHomology (F.residualRep V) n => m.hom w)
    (flexibilityResidualTransitionHomology_presentation_conj F hi n hmn hWV)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at eqA eqB
  rw [← eqA, hy, eqB]

/-- **Recovery-relation preservation under the UN-side transition**
(`\label{cf:flexibility}`, varprojlim exactness on compact groups, `i ≤ -2`;
`\label{cf:universal-norms-lc}`).

For `W ≤ V` open normal and `n ≥ 1`, the UN-side transition
`layerUniversalNormsTransitionHomology hWV n` carries a UN-carrier class `y` that
recovers the `W`-thread component (through the presentation iso for
`F.residualRep W`) onto a class that recovers the `V`-thread component.  This is
the fibre-preservation step of the varprojlim inverse system: it turns the
component-by-component lifts of `flexibilityLimit_UNcarrier_local_lift` into a
cofiltered *system of fibres* on which the compact-limit section is taken.

Proved by combining the UN inclusion-compatibility square
`layerUniversalNormsSubtype_transition_square` (which intertwines the UN-side and
`A^V`-side transitions through the inclusions `UN ↪ A`), the layerwise inclusion
`unInclusion`/`F.inclusion` factorisation, the presentation-iso naturality, and
the thread cone law `flexibilityLimitπ_comp_transition`.  Proof deferred to
`class-formations-5-2-2-2-1-1-1-2-1-3-2-1-2`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem flexibilityLimit_UNcarrier_recovery_transition (F : FlexibleFamily A)
    (hlc : IsLevelCompact A) {i : ℤ} (hi : i ≤ -1) (hi2 : i ≤ -2)
    (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n]
    (t : F.flexibilityLimit i hi)
    {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (y : groupHomology (layerUniversalNormsRep A W) n)
    (hy : (groupHomology.map (MonoidHom.id (G ⧸ W.toSubgroup)) (unInclusion F W) n :
            groupHomology (layerUniversalNormsRep A W) n ⟶
              groupHomology (F.residualRep W) n).hom y
          = (tateNegIsoHomology (F.residualRep W) i n hmn).hom.hom
              ((F.flexibilityLimitπ i hi W).hom t)) :
    (groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) (unInclusion F V) n :
        groupHomology (layerUniversalNormsRep A V) n ⟶
          groupHomology (F.residualRep V) n).hom
        ((layerUniversalNormsTransitionHomology (A := A) hWV n).hom y)
      = (tateNegIsoHomology (F.residualRep V) i n hmn).hom.hom
          ((F.flexibilityLimitπ i hi V).hom t) := by
  have _ := hlc
  have _ := hi2
  -- Machine-checked reduction (cone-law step discharged here; residual naturality
  -- deferred).  The residual-side intertwining gives the transported
  -- `F.transition`-image of the `W`-component; the thread cone law
  -- `flexibilityLimitπ_comp_transition` then rewrites that image as the
  -- `V`-component.
  have hcone : (F.transition (show W ≤ V from hWV) i hi).hom
        ((F.flexibilityLimitπ i hi W).hom t)
      = (F.flexibilityLimitπ i hi V).hom t := by
    have hw := congrArg
      (fun m : F.flexibilityLimit i hi ⟶
          (tateCohomologyFunctor i).obj (F.residualRep V) => m.hom t)
      (F.flexibilityLimitπ_comp_transition i hi (show W ≤ V from hWV))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using hw
  rw [flexibilityLimit_UNcarrier_residual_transition F hi n hmn hWV
        ((F.flexibilityLimitπ i hi W).hom t) y hy, hcone]

end UNCarrierBridge

end ClassFieldTheory
