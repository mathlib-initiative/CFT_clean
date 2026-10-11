/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.SnakeInputDeltaContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakePresentationMiddle

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeSourceTopology

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeTargetTopology

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSnakeTermMapContinuity

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeDescent

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroSnakeTargetProjection

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnTermContinuitySurj


/-!
# Final assembly of `unSnakeδ_U_continuous`

Task `class-formations-6-5-5-5-3-4-3-2-3-2-1-2-3`, blueprint `\label{cf:tate-les-lc}`(i)
(blueprint.tex ~7455–7470): continuity of the terminal deg-0 snake connecting map
`δ_U : X(A'',U) → (A')^G/N_{G/U}A'(U)` from the honest-source topology into the
snake-target layer topology.

The proof **instantiates** the reusable engine
`moduleCat_snakeInput_δ_continuous` (`SnakeInputDeltaContinuity.lean`) at
`D := normSnakeInputUN …`.  The engine needs term topologies typed as
`TopologicalSpace D.Lₙ.Xₘ`; supplying the natural named topologies directly triggers a
`isDefEq` timeout on the heavy `normSnakeInputUN` literal (see
`TateLESBoundaryZeroSnakePresentationMiddle.lean`).  The workaround is to attach the
six engine topologies via `TopologicalSpace.induced ⇑iso.hom.hom concreteTop`, where the
iso's `.hom` has domain the literal `D.Lₙ.Xₘ` projection: the two categorical
presentation isos `unSnakeL₀X₃Iso` / `unSnakeL₃X₁Iso` on the source/target and the four
cheap middle-object presentation isos `normSnakeInputUN_L₁X₂Iso` …
`normSnakeInputUN_L₂X₂Iso`.  Each engine object's compactness/Hausdorffness is transported
from the concrete side across the presentation iso (built here as a `Homeomorph`), and
each engine map's continuity is transported through the presentation isos from the concrete
term-map continuity helpers.

## Main result

* `unSnakeδ_U_continuous` — `Continuous ⇑(unSnakeδ_U …).hom` from
  `unSnakeSourceTopology` into `unSnakeTargetLayerTopology`.  This discharges the
  `sorry -- proof: class-formations-6-5-5-5-3-4-3-2-3-2-1-2-3` inside
  `unSnakeδFactored_U_continuous` (`TateLESBoundaryZeroSnakeFactoredLimitContinuity.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology
  TateCohomology Topology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Generic presentation-iso homeomorphism and topology transport -/

/-- For a `ModuleCat` iso `e : X ≅ Y` and a topology `t` on `Y`, the topology
`induced ⇑e.hom.hom t` on `X` makes `e.hom.hom` a homeomorphism onto `(Y, t)`.  Used to
transport compactness/Hausdorffness and to conjugate the engine maps across the six
presentation isos of `normSnakeInputUN`. -/
noncomputable def isoInducedHomeomorph {X Y : ModuleCat.{u} k} (e : X ≅ Y)
    (t : TopologicalSpace Y) :
    @Homeomorph X Y (TopologicalSpace.induced ⇑e.hom.hom t) t :=
  letI := t
  letI : TopologicalSpace X := TopologicalSpace.induced ⇑e.hom.hom t
  { toFun := e.hom.hom
    invFun := e.inv.hom
    left_inv := fun x => ModuleCat.inv_hom_apply e x
    right_inv := fun y => ModuleCat.hom_inv_apply e y
    continuous_toFun := continuous_induced_dom
    continuous_invFun := by
      apply continuous_induced_rng.2
      exact continuous_id.congr (fun y => (ModuleCat.hom_inv_apply e y).symm) }

/-- Transport of `CompactSpace` from the concrete side of a presentation iso to the
`induced` engine topology. -/
theorem isoInduced_compactSpace {X Y : ModuleCat.{u} k} (e : X ≅ Y)
    (t : TopologicalSpace Y) (h : @CompactSpace _ t) :
    @CompactSpace _ (TopologicalSpace.induced ⇑e.hom.hom t) := by
  let := t
  let : TopologicalSpace X := TopologicalSpace.induced ⇑e.hom.hom t
  have := h
  exact Homeomorph.compactSpace (isoInducedHomeomorph e t).symm

/-- Transport of `T2Space` from the concrete side of a presentation iso to the
`induced` engine topology. -/
theorem isoInduced_t2Space {X Y : ModuleCat.{u} k} (e : X ≅ Y)
    (t : TopologicalSpace Y) (h : @T2Space _ t) :
    @T2Space _ (TopologicalSpace.induced ⇑e.hom.hom t) := by
  let := t
  let : TopologicalSpace X := TopologicalSpace.induced ⇑e.hom.hom t
  have := h
  exact Homeomorph.t2Space (isoInducedHomeomorph e t).symm

/-- **Morphism-square transport of continuity across presentation isos.**  If a concrete
morphism `r : Yd ⟶ Yc` is continuous for topologies `td`, `tc` and the square
`f ≫ e_cod.hom = e_dom.hom ≫ r` commutes, then `f` is continuous for the induced engine
topologies.  Instance-clean: it only uses `continuous_induced_rng`/`continuous_induced_dom`
and `ModuleCat.hom_comp`, never a `Homeomorph` coercion on the induced side. -/
theorem induced_map_continuous {Xd Yd Xc Yc : ModuleCat.{u} k}
    (e_dom : Xd ≅ Yd) (e_cod : Xc ≅ Yc)
    (td : TopologicalSpace Yd) (tc : TopologicalSpace Yc)
    (f : Xd ⟶ Xc) (r : Yd ⟶ Yc)
    (hr : @Continuous _ _ td tc ⇑r.hom)
    (hsq : f ≫ e_cod.hom = e_dom.hom ≫ r) :
    @Continuous _ _ (TopologicalSpace.induced ⇑e_dom.hom.hom td)
      (TopologicalSpace.induced ⇑e_cod.hom.hom tc) ⇑f.hom := by
  let := td; let := tc
  let : TopologicalSpace Xd := TopologicalSpace.induced ⇑e_dom.hom.hom td
  let : TopologicalSpace Xc := TopologicalSpace.induced ⇑e_cod.hom.hom tc
  apply continuous_induced_rng.2
  have hfun : ⇑e_cod.hom.hom ∘ ⇑f.hom = ⇑r.hom ∘ ⇑e_dom.hom.hom := by
    have hc := congrArg (fun m : Xd ⟶ Yc => ⇑m.hom) hsq
    simpa only [ModuleCat.hom_comp, LinearMap.coe_comp] using hc
  rw [hfun]
  exact hr.comp continuous_induced_dom

/-! ## The honest kernel inclusion is continuous into the coefficient topology -/

omit [TotallyDisconnectedSpace G] in
/-- The categorical kernel inclusion `kernel.ι (ofHom (unLayerNorm A'' U))`, i.e. the
honest inclusion `X(A'',U) ↪ \UN_U(A'')`, is continuous from the honest-source topology
`unSnakeSourceTopology` into the `\UN`-coefficient topology
`layerUniversalNormsCoeffTopology`.  Both are subspace topologies of the compact layer
`(A'')^U`; the honest-source topology is by definition induced by
`unSnakeSourceToFixed = Subtype.val ∘ kernel.ι` (`kernelIsoKer_hom_ker_subtype`). -/
-- blueprint.tex cf:tate-les-lc(i) (honest kernel inclusion continuous, engine `v₀₁.τ₃`)
theorem kernelι_continuous_coeff (A'' : Rep k G) (hA'' : IsLevelCompact A'')
    (U : OpenNormalSubgroup G) :
    @Continuous _ _ (unSnakeSourceTopology A'' hA'' U)
      (layerUniversalNormsCoeffTopology hA'' U)
      ⇑(kernel.ι (ModuleCat.ofHom (unLayerNorm A'' U))).hom := by
  let : TopologicalSpace ↥(unSnakeSource A'' U) := unSnakeSourceTopology A'' hA'' U
  let : TopologicalSpace ↥(layerUniversalNormsRep A'' U) :=
    layerUniversalNormsCoeffTopology hA'' U
  let : TopologicalSpace ↥(Rep.quotientToInvariants A'' U.toOpenSubgroup) :=
    hA''.topology U.toOpenSubgroup
  refine continuous_induced_rng.2 ?_
  refine (@continuous_induced_dom _ _ (unSnakeSourceToFixed A'' U)
    (hA''.topology U.toOpenSubgroup)).congr ?_
  intro z
  rw [unSnakeSourceToFixed_apply, Function.comp_apply, unSnakeSourceIsoKer_hom_apply_coe]

/-! ## Final assembly -/

-- The instantiation forces the (expensive but bounded) defeq between the six
-- `normSnakeInputUN` projections and their concrete presentation carriers only through
-- the presentation-iso `.hom` domains; no `set`/`let` of `D`/isos (which triggers the
-- pathological whnf), all plain terms; this keeps it within the default heartbeat budget.
omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the terminal deg-0 snake connecting map `δ_U`.**  From the
honest-source topology `unSnakeSourceTopology` on `X(A'',U)` into the snake-target layer
topology `unSnakeTargetLayerTopology` on `(A')^G/N_{G/U}A'(U)`, the underlying function of
`unSnakeδ_U` is continuous.  Proved by instantiating `moduleCat_snakeInput_δ_continuous`
at `D := normSnakeInputUN …`, transporting the six term topologies through the presentation
isos and composing the engine output with the source/target presentation homeomorphisms. -/
-- blueprint.tex cf:tate-les-lc(i) (terminal deg-0 snake δ_U continuous, ~7455–7470)
-- Long proof (≈125 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Necessary?  Yes: it instantiates the 13-hypothesis engine
--   `moduleCat_snakeInput_δ_continuous` (6 compact/T2 facts, 5 continuity squares, one
--   surjectivity, one injectivity), after installing the six induced engine topologies and
--   ten concrete-side topology `let`s that `Continuous.comp` must find by instance search.
-- * Lemma to extract?  The transport steps are already extracted (`isoInducedHomeomorph`,
--   `isoInduced_compactSpace`, `isoInduced_t2Space`, `induced_map_continuous`); each bullet
--   is one call of them.  Bundling the six topologies into a structure would only rename them.
-- * Suboptimal or circular?  No; the length is the engine's hypothesis count.
theorem unSnakeδ_U_continuous (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (U : OpenNormalSubgroup G) (hsurj : UNNormImageSurjAt A A'' j U) :
    @Continuous _ _ (unSnakeSourceTopology A'' hA'' U)
      (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U)
      ⇑(unSnakeδ_U A' A A'' i j hij hexact hmono U hsurj).hom := by
  classical
  -- Install the six induced engine topologies as instances so `Continuous.comp`,
  -- `Continuous.congr` and `continuous_induced_dom` synthesize them.
  let t₀₃ : TopologicalSpace (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₀.X₃ :=
    TopologicalSpace.induced ⇑(unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono U hsurj).hom.hom
      (unSnakeSourceTopology A'' hA'' U)
  let t₁₂ : TopologicalSpace (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₁.X₂ :=
    TopologicalSpace.induced
      ⇑(normSnakeInputUN_L₁X₂Iso A' A A'' i j hij hexact hmono U hsurj).hom.hom
      (layerUniversalNormsCoeffTopology hA U)
  let t₁₃ : TopologicalSpace (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₁.X₃ :=
    TopologicalSpace.induced
      ⇑(normSnakeInputUN_L₁X₃Iso A' A A'' i j hij hexact hmono U hsurj).hom.hom
      (layerUniversalNormsCoeffTopology hA'' U)
  let t₂₁ : TopologicalSpace (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₂.X₁ :=
    TopologicalSpace.induced
      ⇑(normSnakeInputUN_L₂X₁Iso A' A A'' i j hij hexact hmono U hsurj).hom.hom
      (invariantsTopology hA')
  let t₂₂ : TopologicalSpace (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₂.X₂ :=
    TopologicalSpace.induced
      ⇑(normSnakeInputUN_L₂X₂Iso A' A A'' i j hij hexact hmono U hsurj).hom.hom
      (invariantsTopology hA)
  let t₃₁ : TopologicalSpace (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₃.X₁ :=
    TopologicalSpace.induced ⇑(unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono U hsurj).hom.hom
      (unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U)
  -- Install the concrete-side topologies as instances too (for `Continuous.comp`).
  let : TopologicalSpace ↥(unSnakeSource A'' U) := unSnakeSourceTopology A'' hA'' U
  let : TopologicalSpace
      ↑((forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k)).obj (unLayerRep A U)) :=
    layerUniversalNormsCoeffTopology hA U
  let : TopologicalSpace
      ↑((forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat.{u} k)).obj (unLayerRep A'' U)) :=
    layerUniversalNormsCoeffTopology hA'' U
  let : TopologicalSpace ↑((Rep.invariantsFunctor k G).obj A') := invariantsTopology hA'
  let : TopologicalSpace ↑((Rep.invariantsFunctor k G).obj A) := invariantsTopology hA
  let : TopologicalSpace ↥(invariants A'.ρ) := invariantsTopology hA'
  let : TopologicalSpace ↥(invariants A.ρ) := invariantsTopology hA
  let : TopologicalSpace ↥(layerUniversalNormsRep A U) := layerUniversalNormsCoeffTopology hA U
  let : TopologicalSpace ↥(layerUniversalNormsRep A'' U) := layerUniversalNormsCoeffTopology hA'' U
  let : TopologicalSpace ↥(unSnakeTarget A' A A'' i j hij hexact hmono U) :=
    unSnakeTargetLayerTopology A' A A'' i j hij hexact hmono hA' U
  -- The engine output: continuity of `D.δ` for the six induced topologies.
  have hδeng : @Continuous _ _ t₀₃ t₃₁
        ⇑(normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).δ.hom := by
    refine moduleCat_snakeInput_δ_continuous
      (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj)
      t₀₃ t₁₂ t₁₃ t₂₁ t₂₂ t₃₁
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- source compact
      exact isoInduced_compactSpace _ _ (unSnakeSourceTopology_compactSpace A'' hA'' U)
    · -- source T2
      exact isoInduced_t2Space _ _ (unSnakeSourceTopology_t2Space A'' hA'' U)
    · -- L₁.X₃ T2
      exact isoInduced_t2Space _ _ (layerUniversalNormsCoeffTopology_t2Space hA'' U)
    · -- L₁.X₂ compact
      exact isoInduced_compactSpace _ _ (layerUniversalNormsCoeffTopology_compactSpace hA U)
    · -- L₂.X₂ T2
      exact isoInduced_t2Space _ _ (invariants_t2Space hA)
    · -- L₂.X₁ compact
      exact isoInduced_compactSpace _ _ (invariants_compactSpace hA')
    · -- v₀₁.τ₃ continuous: `r = kernel.ι ≫ isoL₁X₃.hom`, square from `unSnakeL₀X₃Iso_hom_ι`.
      refine induced_map_continuous _ _ _ _ _
        (kernel.ι (ModuleCat.ofHom (unLayerNorm A'' U))
          ≫ (normSnakeInputUN_L₁X₃Iso A' A A'' i j hij hexact hmono U hsurj).hom)
        ((kernelι_continuous_coeff A'' hA'' U).congr (fun _ => rfl)) ?_
      rw [← Category.assoc]
      congr 1
      exact (unSnakeL₀X₃Iso_hom_ι A' A A'' i j hij hexact hmono U hsurj).symm
    · -- L₁.g continuous: `r = isoL₁X₂.inv ≫ D.L₁.g ≫ isoL₁X₃.hom`.
      refine induced_map_continuous _ _ _ _ _
        ((normSnakeInputUN_L₁X₂Iso A' A A'' i j hij hexact hmono U hsurj).inv
          ≫ (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₁.g
          ≫ (normSnakeInputUN_L₁X₃Iso A' A A'' i j hij hexact hmono U hsurj).hom)
        (((unNormImageRepHom_continuous_coeff hA hA'' hj U)).congr
          (fun _ => by rw [normSnakeInputUN_L₁_g, unNormImageRepHom_hom_apply]; rfl)) ?_
      simp only [Iso.hom_inv_id_assoc]
    · -- L₁.g surjective
      rw [normSnakeInputUN_L₁_g, ModuleCat.hom_ofHom]
      rw [UNNormImageSurjAt] at hsurj
      exact hsurj
    · -- v₁₂.τ₂ continuous: `r = isoL₁X₂.inv ≫ D.v₁₂.τ₂ ≫ isoL₂X₂.hom`.
      refine induced_map_continuous _ _ _ _ _
        ((normSnakeInputUN_L₁X₂Iso A' A A'' i j hij hexact hmono U hsurj).inv
          ≫ (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).v₁₂.τ₂
          ≫ (normSnakeInputUN_L₂X₂Iso A' A A'' i j hij hexact hmono U hsurj).hom)
        (((unLayerNorm_continuous hA U)).congr (fun _ => by rw [normSnakeInputUN_v₁₂_τ₂]; rfl)) ?_
      simp only [Iso.hom_inv_id_assoc]
    · -- L₂.f continuous: `r = isoL₂X₁.inv ≫ D.L₂.f ≫ isoL₂X₂.hom`.
      refine induced_map_continuous _ _ _ _ _
        ((normSnakeInputUN_L₂X₁Iso A' A A'' i j hij hexact hmono U hsurj).inv
          ≫ (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).L₂.f
          ≫ (normSnakeInputUN_L₂X₂Iso A' A A'' i j hij hexact hmono U hsurj).hom)
        (((invariantsFunctor_map_continuous hA' hA hi)).congr
          (fun _ => by rw [normSnakeInputUN_L₂_f]; rfl)) ?_
      simp only [Iso.hom_inv_id_assoc]
    · -- L₂.f injective
      rw [normSnakeInputUN_L₂_f]
      exact (ModuleCat.mono_iff_injective _).1
        (normSnakeInputUN A' A A'' i j hij hexact hmono U hsurj).mono_L₂_f
    · -- v₂₃.τ₁ continuous: `r = isoL₂X₁.inv ≫ cokernel.π`, square from the projection lemma.
      refine induced_map_continuous _ _ _ _ _
        ((normSnakeInputUN_L₂X₁Iso A' A A'' i j hij hexact hmono U hsurj).inv
          ≫ cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U)))
        (((unSnakeTargetLayer_π_continuous A' A A'' i j hij hexact hmono hA' U)).congr
          (fun _ => rfl)) ?_
      rw [cokernelπ_τ₁_comp_unSnakeL₃X₁Iso_hom, ← Category.assoc, Iso.hom_inv_id,
        Category.id_comp]
  -- Assemble: `unSnakeδ_U = isoL₀.inv ≫ D.δ ≫ isoL₃.hom`, so its underlying map is
  -- `isoL₃.hom.hom ∘ D.δ.hom ∘ isoL₀.inv.hom`.  Compose `continuous_induced_dom` (engine
  -- target into the honest target layer), the engine output, and the source homeomorph
  -- inverse.
  -- Continuity of the source presentation-iso inverse `isoL₀.inv` into `t₀₃` (written as a
  -- bare `Continuous` of `⇑isoL₀.inv.hom`, avoiding an opaque `Homeomorph.symm` coercion).
  have hinv : @Continuous _ _ (unSnakeSourceTopology A'' hA'' U) t₀₃
      ⇑(unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono U hsurj).inv.hom := by
    apply continuous_induced_rng.2
    exact continuous_id.congr
      (fun y => (ModuleCat.hom_inv_apply
        (unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono U hsurj) y).symm)
  refine (continuous_induced_dom.comp (hδeng.comp hinv)).congr ?_
  intro x
  -- `unSnakeδ_U … = isoL₀.inv ≫ unSnakeδRaw … ≫ isoL₃.hom` and `unSnakeδRaw … = D.δ`.
  simp only [Function.comp_apply, unSnakeδ_U, unSnakeδRaw,
    ModuleCat.hom_comp, LinearMap.comp_apply]

end ClassFieldTheory
