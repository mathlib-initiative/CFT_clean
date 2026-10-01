/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.ContinuousDimensionShiftLES
import CFT.ProfiniteCohomology.ContinuousDimensionShift
import CFT.ProfiniteCohomology.Inflation
import CFT.ProfiniteCohomology.ContinuousInvariantsShortExact
import CFT.Foundations.ChangeCompat

/-!
# Cross-group morphism of forgotten cochain SES's for continuous inflation

For `U : OpenNormalSubgroup G` (with `G` compact, so `Q := G ⧸ U` is finite and
discrete) and `A : Rep k G`, this module assembles the cochain-level
**morphism of short exact sequences** feeding the continuous cross-group
`δ`-naturality lemma
`triviality-2-3-1-1-1-3-1-1-1-3-1-1-2-1-5-4-2`.

Concretely, with
* `S_G := contShiftUpShortComplex A` (`0 → A → contInd A → contShiftUp A → 0`),
  over `G`; and
* `S_Q := (contShiftUpShortComplex A).map (Rep.quotientToInvariantsFunctor k U)`,
  over `Q`,

we build a morphism
`crossHomGen :
  (S_Q.map (forgottenContCochainComplex (H := Q))) ⟶
    (S_G.map (forgottenContCochainComplex (H := G)))`
(stated generically in the source short complex `S`, then instantiated at
`S := contShiftUpShortComplex A`)
in `ShortComplex (CochainComplex (ModuleCat k) ℕ)`, whose three components are
the forgotten change-of-group cochain maps underlying `continuousInf`.

The real content is the two commuting squares, which reduce (via
`continuousGroupPullbackCochains_naturality` and `homogeneousCochains`
functoriality) to the **coefficient-inclusion naturality square** `coeffInf_naturality`
(the continuous analog of the finite `quotientToInvariants_lift_naturality`,
`CFT/Foundations/InflationRestriction.lean`).

## Note on placement

`coeffInf_naturality` conceptually belongs beside `coeffInf` in
`Inflation.lean`, but its statement mentions `discreteModelFunctor`
(`FiniteGroupCohomology.lean`), which transitively imports `Inflation.lean`.
Placing it here avoids that import cycle.

-- blueprint.tex foundations:les / foundations:inf-res (Prop. 1.29)
-/

open CategoryTheory Functor ContinuousCohomology Limits ShortComplex

namespace CFT.ProfiniteCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]

/-- **Definitional unfolding of `forgottenContCochainComplex.map`.** Since the
functor is `discreteModelFunctor ⋙ homogeneousCochains k H ⋙ forgetCochainComplex k`,
its action on a morphism is the forgotten homogeneous-cochain map of the
discrete-model image. -/
theorem forgottenContCochainComplex_map {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] {M N : Rep k H} (φ : M ⟶ N) :
    (forgottenContCochainComplex (k := k) (H := H)).map φ =
      (forgetCochainComplex k).map
        ((homogeneousCochains k H).map (discreteModelFunctor.map φ)) := rfl

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep k G) (U : OpenNormalSubgroup G)

/-- **Naturality of the continuous coefficient inclusion `coeffInf`.** For a
`G`-morphism `ψ : X ⟶ Y`, the coefficient inclusion `X^U ↪ X`
(`coeffInf X U`) commutes with `ψ` and its `Q = G ⧸ U`-invariants image `ψ^U`
(pushed through `discreteModelFunctor`). Both underlying maps are the fixed
submodule inclusion followed by `ψ`. This is the continuous analog of the finite
`quotientToInvariants_lift_naturality`, and is the load-bearing square behind the
cross-group morphism of forgotten cochain SES's below. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient inclusion is natural
lemma coeffInf_naturality {X Y : Rep k G} (ψ : X ⟶ Y) :
    (Action.res (TopModuleCat k) (QuotientGroup.mk' (U : Subgroup G))).map
          (discreteModelFunctor.map
            ((Rep.quotientToInvariantsFunctor k (U : Subgroup G)).map ψ))
        ≫ coeffInf Y U
      = coeffInf X U ≫ discreteModelFunctor.map ψ := by
  apply Action.hom_ext
  apply ConcreteCategory.ext
  apply ContinuousLinearMap.ext
  intro x
  rfl

/-- The change-of-group cochain map (over `TopModuleCat k`) underlying
`continuousInf X · U`: the group-pullback along `G ↠ Q := G ⧸ U` followed by the
coefficient inclusion `X^U ↪ X`. This is exactly the cochain map whose homology
is `continuousInf`. -/
-- blueprint.tex foundations:inf / profinite-cohom:colim (cochain map of `continuousInf`)
noncomputable def contInfCochainMap (X : Rep k G) :
    (homogeneousCochains k (G ⧸ (U : Subgroup G))).obj (fixedRepTop X U) ⟶
      (homogeneousCochains k G).obj (discreteModel X) :=
  continuousGroupPullbackCochains (QuotientGroup.mk' (U : Subgroup G))
      ((QuotientGroup.coe_mk' (U : Subgroup G)).symm ▸ QuotientGroup.continuous_mk :
        Continuous ⇑(QuotientGroup.mk' (U : Subgroup G))) (fixedRepTop X U) ≫
    (homogeneousCochains k G).map (coeffInf X U)

-- The `discreteModel`/`discreteModelFunctor.obj` identification (a `rfl` seam) is
-- exposed in the goal here; relax transparency so `rw` matching sees through it.
-- ELABORATION.md technique 10.
set_option backward.isDefEq.respectTransparency false in
/-- **Naturality of the change-of-group cochain map in the coefficient.**
Reduces to `continuousGroupPullbackCochains_naturality` (moving the group-pullback
past the coefficient map) and `coeffInf_naturality`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma contInfCochainMap_naturality {X Y : Rep k G} (ψ : X ⟶ Y) :
    contInfCochainMap U X ≫
        (homogeneousCochains k G).map (discreteModelFunctor.map ψ) =
      (homogeneousCochains k (G ⧸ (U : Subgroup G))).map
          (discreteModelFunctor.map
            ((Rep.quotientToInvariantsFunctor k (U : Subgroup G)).map ψ)) ≫
        contInfCochainMap U Y := by
  -- Move the coefficient map past the group-pullback (`coeffInf_naturality`) and
  -- the group-pullback past the coefficient (`continuousGroupPullbackCochains_naturality`).
  simp only [contInfCochainMap]
  rw [Category.assoc, ← Functor.map_comp, ← coeffInf_naturality, Functor.map_comp,
    ← Category.assoc, continuousGroupPullbackCochains_naturality, Category.assoc]
  -- Residual: the two sides differ only by `fixedRepTop Y U` vs the definitionally
  -- equal `discreteModelFunctor.obj ((quotientToInvariantsFunctor U).obj Y)`.
  rfl

/-- The forgotten change-of-group cochain map underlying `continuousInf X · U`:
`contInfCochainMap` forgotten to `ModuleCat k`. Its domain is
`(forgottenContCochainComplex (H := Q)).obj ((quotientToInvariantsFunctor U).obj X)`
and its codomain is `(forgottenContCochainComplex (H := G)).obj X`; the domain
identification is definitional (`discreteModel ((quotientToInvariantsFunctor U).obj X)
= fixedRepTop X U`). -/
-- blueprint.tex foundations:inf / profinite-cohom:colim (forgotten cochain map of `continuousInf`)
noncomputable def contInfForgottenCochainMap (X : Rep k G) :
    (forgottenContCochainComplex (k := k) (H := G ⧸ (U : Subgroup G))).obj
        ((Rep.quotientToInvariantsFunctor k (U : Subgroup G)).obj X) ⟶
      (forgottenContCochainComplex (k := k) (H := G)).obj X :=
  (forgetCochainComplex k).map (contInfCochainMap U X)

-- Same `discreteModel`/`discreteModelFunctor.obj` `rfl` seam as above; relax
-- transparency so `← Functor.map_comp` matches. ELABORATION.md technique 10.
set_option backward.isDefEq.respectTransparency false in
/-- **Naturality of the forgotten change-of-group cochain map in the
coefficient.** For a `G`-morphism `ψ : X ⟶ Y`, the cochain maps `contInf…` for
`X` and `Y` commute with `forgottenContCochainComplex.map ψ` (over `G`) and
`forgottenContCochainComplex.map ((quotientToInvariantsFunctor U).map ψ)` (over
`Q`). Follows from `contInfCochainMap_naturality` by applying
`forgetCochainComplex k` functorially. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma contInfForgottenCochainMap_naturality {X Y : Rep k G} (ψ : X ⟶ Y) :
    contInfForgottenCochainMap U X ≫
        (forgottenContCochainComplex (k := k) (H := G)).map ψ =
      (forgottenContCochainComplex (k := k) (H := G ⧸ (U : Subgroup G))).map
          ((Rep.quotientToInvariantsFunctor k (U : Subgroup G)).map ψ) ≫
        contInfForgottenCochainMap U Y := by
  show (forgetCochainComplex k).map (contInfCochainMap U X)
        ≫ (forgottenContCochainComplex (k := k) (H := G)).map ψ
      = (forgottenContCochainComplex (k := k) (H := G ⧸ (U : Subgroup G))).map
          ((Rep.quotientToInvariantsFunctor k (U : Subgroup G)).map ψ)
        ≫ (forgetCochainComplex k).map (contInfCochainMap U Y)
  rw [forgottenContCochainComplex_map, forgottenContCochainComplex_map,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (forgetCochainComplex k).map (contInfCochainMap_naturality U ψ)

/-- **Homology reconciliation: the `ModuleCat`-homology map of the forgotten
cochain map underlying `continuousInf` is `(forgetTopModuleCat k).map
(continuousInf X n U)` conjugated by the forgotten-cohomology identifications.**

The forgetful functor `forgetTopModuleCat k` preserves homology
(`forgetHomologyNatIso`), and `continuousInf X n U` is definitionally
`homologyFunctor (TopModuleCat k) n` applied to the cochain map
`contInfCochainMap U X` (the domains agree by proof irrelevance of the
continuity witness on `mk' U`). Hence forgetting the `TopModuleCat`-homology map
of `continuousInf`'s cochain map equals the `ModuleCat`-homology map of the
forgotten cochain map. Passing through `forgottenContCohomologyObjIso` at the
source `(quotientToInvariantsFunctor U).obj X` (over `Q = G ⧸ U`,
`discreteModel = fixedRepTop X U`) and the target `X` (over `G`) yields the
conjugation identity below. This is a pure naturality-of-`forgetHomologyNatIso`
argument on the morphism `contInfCochainMap U X` — the same iso used to build
`forgottenContCohomologyNatIso`. It feeds the continuous cross-group
`δ`-naturality lemma `triviality-2-3-1-1-1-3-1-1-1-3-1-1-2-1-5-4-2`. -/
-- blueprint.tex foundations:les / profinite-cohom:colim (forget₂ commutes with homology)
lemma contInfForgottenCochainMap_homologyMap (X : Rep k G) (n : ℕ) :
    HomologicalComplex.homologyMap (contInfForgottenCochainMap U X) n =
      (forgottenContCohomologyObjIso n
          ((Rep.quotientToInvariantsFunctor k (U : Subgroup G)).obj X)).hom ≫
        (forgetTopModuleCat k).map (continuousInf X n U) ≫
        (forgottenContCohomologyObjIso n X).inv := by
  -- Naturality of `forgetHomologyNatIso` on the cochain map `contInfCochainMap U X`.
  -- Its LHS/RHS defeq to the object-iso / `continuousInf` vocabulary of the goal:
  --   * `(forgetCochainComplex k ⋙ homologyFunctor …).map (contInfCochainMap U X)`
  --       = `homologyMap (contInfForgottenCochainMap U X) n`,
  --   * `(forgetHomologyNatIso n).hom.app ((homogeneousCochains k …).obj (discreteModel ·))`
  --       = `(forgottenContCohomologyObjIso n ·).hom`, and
  --   * `(homologyFunctor (TopModuleCat k) n ⋙ forgetTopModuleCat k).map (contInfCochainMap U X)`
  --       = `(forgetTopModuleCat k).map (continuousInf X n U)` (proof-irrelevant
  --         continuity witness on `mk' U`).
  have key : HomologicalComplex.homologyMap (contInfForgottenCochainMap U X) n ≫
        (forgottenContCohomologyObjIso n X).hom =
      (forgottenContCohomologyObjIso n
          ((Rep.quotientToInvariantsFunctor k (U : Subgroup G)).obj X)).hom ≫
        (forgetTopModuleCat k).map (continuousInf X n U) :=
    (forgetHomologyNatIso (k := k) n).hom.naturality (contInfCochainMap U X)
  rw [← Category.assoc]
  exact (Iso.eq_comp_inv _).mpr key

/-- The short complex `S_G := contShiftUpShortComplex A` over `G`. -/
noncomputable abbrev crossInfSourceG (A : Rep k G) : ShortComplex (Rep k G) :=
  contShiftUpShortComplex A

/-- The short complex `S_Q := S_G.map (quotientToInvariantsFunctor U)` over
`Q := G ⧸ U`. -/
noncomputable abbrev crossInfSourceQ (A : Rep k G) (U : OpenNormalSubgroup G) :
    ShortComplex (Rep k (G ⧸ (U : Subgroup G))) :=
  (contShiftUpShortComplex A).map (Rep.quotientToInvariantsFunctor k (U : Subgroup G))

-- The A-specific cross-group morphism `crossInfShortComplexHom` was folded into the generic
-- `crossHomGen` (opaque-carrier form, below); see the `### Generic ...` section.

/-- **The `U`-invariants middle term over `Q := G ⧸ U` is discrete.** Since `U`
is open, `Q` carries the discrete topology (`QuotientGroup.discreteTopology_iff`),
so *every* `Q`-representation is discrete (every stabiliser is open). This is the
`IsDiscrete X.X₂` argument feeding the continuous connecting map `δ` over `Q` for
the invariants SES `S_Q := crossInfSourceQ A U`. -/
-- blueprint.tex foundations:les (discreteness of the middle term over the finite quotient)
lemma crossInfSourceQ_isDiscrete_X₂ : IsDiscrete (crossInfSourceQ A U).X₂ := by
  haveI : DiscreteTopology (G ⧸ (U : Subgroup G)) :=
    QuotientGroup.discreteTopology_iff.mpr U.toOpenSubgroup.isOpen'
  exact fun a => isOpen_discrete _

/-!
### Generic (opaque-carrier) cross-group `δ`-naturality

The `δ`-naturality square is proved once for a **generic short complex**
`S : ShortComplex (Rep k G)`, then instantiated at `S := contShiftUpShortComplex A`.
Keeping `S` a variable is the load-bearing elaboration move (ELABORATION.md
techniques 6/12): the seam that reconciles the `δ`-leg coefficient
`(S.map qtiF).Xᵢ` with the reconciliation-lemma coefficient `qtiF.obj S.Xᵢ`
collapses through `ShortComplex.map` **with `S.Xᵢ` atomic**, so `whnf` never has to
compute the underlying module of `(contShiftUpShortComplex A).Xᵢ` and the
`fixedRepTop = discreteModelFunctor ∘ quotientToInvariants` loop is avoided. The
final instantiation is pure substitution, so it too stays off the seam.
-/

/-- **Cross-group morphism of forgotten cochain short complexes, generic in `S`.**
Components are the forgotten change-of-group cochain maps `contInfForgottenCochainMap`;
the two commuting squares are `contInfForgottenCochainMap_naturality`. This is the
cross-group morphism of forgotten cochain SES's underlying `continuousInf`. -/
-- blueprint.tex foundations:les / foundations:inf-res (Prop. 1.29)
noncomputable def crossHomGen (S : ShortComplex (Rep k G)) :
    ((S.map (Rep.quotientToInvariantsFunctor k (U : Subgroup G))).map
        (forgottenContCochainComplex (k := k) (H := G ⧸ (U : Subgroup G)))) ⟶
      (S.map (forgottenContCochainComplex (k := k) (H := G))) :=
  ShortComplex.homMk
    (contInfForgottenCochainMap U S.X₁)
    (contInfForgottenCochainMap U S.X₂)
    (contInfForgottenCochainMap U S.X₃)
    (contInfForgottenCochainMap_naturality U S.f)
    (contInfForgottenCochainMap_naturality U S.g)

/-- First component of `crossHomGen` (projection of `homMk`; `S` generic so no seam). -/
lemma crossHomGen_τ₁ (S : ShortComplex (Rep k G)) :
    (crossHomGen U S).τ₁ = contInfForgottenCochainMap U S.X₁ := rfl

/-- Third component of `crossHomGen`. -/
lemma crossHomGen_τ₃ (S : ShortComplex (Rep k G)) :
    (crossHomGen U S).τ₃ = contInfForgottenCochainMap U S.X₃ := rfl

-- The `δ`-leg reconciliation, packaged so the `homologyMap`'s implicit cochain complex
-- stays in `crossHomGen`-`τ₁` (`(S.map qtiF)`-projected) form — matching `hnat` — while the
-- right-hand `objIso` coefficient is `(S.map qtiF).X₁` — matching the goal. With `S`
-- generic the two forms are reconciled by the fast `ShortComplex.map` `rfl`.
set_option maxHeartbeats 400000 in
/-- **Reconciliation of `homologyMap (crossHomGen …).τ₁` with `continuousInf`, degree `m+1`.** -/
-- blueprint.tex foundations:les / profinite-cohom:colim
lemma homologyMap_crossHomGen_τ₁ (S : ShortComplex (Rep k G)) (m : ℕ) :
    HomologicalComplex.homologyMap (crossHomGen U S).τ₁ (m + 1) =
      (forgottenContCohomologyObjIso (m + 1)
          (S.map (Rep.quotientToInvariantsFunctor k (U : Subgroup G))).X₁).hom ≫
        (forgetTopModuleCat k).map (continuousInf S.X₁ (m + 1) U) ≫
        (forgottenContCohomologyObjIso (m + 1) S.X₁).inv := by
  rw [crossHomGen_τ₁]
  exact contInfForgottenCochainMap_homologyMap U S.X₁ (m + 1)

set_option maxHeartbeats 400000 in
/-- **Reconciliation of `homologyMap (crossHomGen …).τ₃` with `continuousInf`, degree `m`.** -/
-- blueprint.tex foundations:les / profinite-cohom:colim
lemma homologyMap_crossHomGen_τ₃ (S : ShortComplex (Rep k G)) (m : ℕ) :
    HomologicalComplex.homologyMap (crossHomGen U S).τ₃ m =
      (forgottenContCohomologyObjIso m
          (S.map (Rep.quotientToInvariantsFunctor k (U : Subgroup G))).X₃).hom ≫
        (forgetTopModuleCat k).map (continuousInf S.X₃ m U) ≫
        (forgottenContCohomologyObjIso m S.X₃).inv := by
  rw [crossHomGen_τ₃]
  exact contInfForgottenCochainMap_homologyMap U S.X₃ m

set_option maxHeartbeats 400000 in
/-- **Continuous cross-group `δ`-naturality, generic in `S`.** Native
`HomologicalComplex.HomologySequence.δ_naturality` on the forgotten cochain SES's
(morphism `crossHomGen`), with the two `homologyMap` terms reconciled to
`continuousInf` via `homologyMap_crossHomGen_τ₁`/`_τ₃`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) - generic continuous cross-group δ-naturality
theorem continuousInf_comm_δ_gen (S : ShortComplex (Rep k G))
    (hSQ : (S.map (Rep.quotientToInvariantsFunctor k (U : Subgroup G))).ShortExact)
    (hQ2 : IsDiscrete (S.map (Rep.quotientToInvariantsFunctor k (U : Subgroup G))).X₂)
    (hS : S.ShortExact) (hS2 : IsDiscrete S.X₂) (m : ℕ) :
    δ hSQ hQ2 m (m + 1) rfl
      ≫ (forgottenContCohomologyObjIso (m + 1)
          (S.map (Rep.quotientToInvariantsFunctor k (U : Subgroup G))).X₁).hom
      ≫ (forgetTopModuleCat k).map (continuousInf S.X₁ (m + 1) U)
      ≫ (forgottenContCohomologyObjIso (m + 1) S.X₁).inv
    = (forgottenContCohomologyObjIso m
          (S.map (Rep.quotientToInvariantsFunctor k (U : Subgroup G))).X₃).hom
      ≫ (forgetTopModuleCat k).map (continuousInf S.X₃ m U)
      ≫ (forgottenContCohomologyObjIso m S.X₃).inv
      ≫ δ hS hS2 m (m + 1) rfl := by
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (crossHomGen U S)
    (map_forgottenContCochainComplex_shortExact hSQ hQ2)
    (map_forgottenContCochainComplex_shortExact hS hS2)
    m (m + 1) rfl
  rw [homologyMap_crossHomGen_τ₁, homologyMap_crossHomGen_τ₃] at hnat
  exact hnat

-- The instantiation `S := contShiftUpShortComplex A` matches the goal by pure substitution, but
-- comparing the folded goal against the substituted generic conclusion still needs a modest
-- budget for the `ShortComplex.map` `.Xᵢ` projections; the `fixedRepTop` seam is not entered.
set_option maxHeartbeats 400000 in
/-- **Continuous inflation is `δ`-natural across `G ↠ Q := G ⧸ U`.**

The continuous inflation `continuousInf` commutes with the continuous LES
connecting map `δ` (`ContinuousDimensionShiftLES.lean`) across the change of
group `G ↠ Q`, comparing:
* the whole-`G` SES `S_G := contShiftUpShortComplex A`
  (`0 → A → contInd A → contShiftUp A → 0`), and
* the `U`-invariants SES over `Q`,
  `S_Q := crossInfSourceQ A U = S_G.map (quotientToInvariantsFunctor U)`
  (short exact by `contShiftUpInvariants_shortExact`, which is exactly what
  `hvanish1` provides via `contShiftUpInvariants_epi_g`).

The square is stated on forgotten continuous cohomology in degrees `m` and
`m+1`, with the `forgottenContCohomologyObjIso` bridges reconciling the
`forgottenContCohomologyFunctor` terms of `S_Q`, `S_G` (the domains of the two
`δ`'s) with `continuousInf`'s `Hⁿ_cont(Q, fixedRepTop · U)` /
`Hⁿ_cont(G, discreteModel ·)` domains/codomains.

This is the continuous analog of the finite `inf_shiftUpInvariants_δ`
(`CFT/Foundations/InflationRestriction.lean`), which is a direct instance of the
cross-group `CFT.Foundations.map_comm_δ`. The proof is the native cross-group
`δ`-naturality on the forgotten cochain SES's:
`HomologicalComplex.HomologySequence.δ_naturality` applied to the cross-group
morphism `crossHomGen`, with the two `homologyMap` terms reconciled
to `continuousInf` via `contInfForgottenCochainMap_homologyMap`. Faithfulness:
carries `hvanish1` exactly; no new hypotheses on `A`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) - continuous analog of inf_shiftUpInvariants_delta
theorem continuousInf_comm_δ (hA : IsDiscrete A)
    (hvanish1 : IsZero ((continuousCohomology k ↥(U : Subgroup G) 1).obj
      (discreteModel (Rep.res (U : Subgroup G).subtype A)))) (m : ℕ) :
    δ (contShiftUpInvariants_shortExact A (U : Subgroup G)
          (U.toOpenSubgroup.isClosed) hA hvanish1)
        (crossInfSourceQ_isDiscrete_X₂ A U) m (m + 1) rfl
      ≫ (forgottenContCohomologyObjIso (m + 1) (crossInfSourceQ A U).X₁).hom
      ≫ (forgetTopModuleCat k).map (continuousInf (contShiftUpShortComplex A).X₁ (m + 1) U)
      ≫ (forgottenContCohomologyObjIso (m + 1) (contShiftUpShortComplex A).X₁).inv
    = (forgottenContCohomologyObjIso m (crossInfSourceQ A U).X₃).hom
      ≫ (forgetTopModuleCat k).map (continuousInf (contShiftUpShortComplex A).X₃ m U)
      ≫ (forgottenContCohomologyObjIso m (contShiftUpShortComplex A).X₃).inv
      ≫ δ (contShiftUpShortComplex_shortExact A) (isDiscrete_contInd hA) m (m + 1) rfl :=
  -- Instantiate the generic (opaque-carrier) `δ`-naturality at `S := contShiftUpShortComplex A`.
  -- Pure substitution: `(crossInfSourceQ A U).Xᵢ` is definitionally
  -- `((contShiftUpShortComplex A).map qtiF).Xᵢ`, so this matches the goal without crossing the
  -- `fixedRepTop` seam (which was already discharged generically with `S.Xᵢ` atomic).
  continuousInf_comm_δ_gen U (contShiftUpShortComplex A)
    (contShiftUpInvariants_shortExact A (U : Subgroup G)
      (U.toOpenSubgroup.isClosed) hA hvanish1)
    (crossInfSourceQ_isDiscrete_X₂ A U)
    (contShiftUpShortComplex_shortExact A) (isDiscrete_contInd hA) m

end CFT.ProfiniteCohomology
