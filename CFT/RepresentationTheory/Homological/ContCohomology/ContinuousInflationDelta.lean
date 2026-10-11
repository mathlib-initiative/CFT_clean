/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShiftLES

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShift

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflation

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInvariantsShortExact

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat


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
Mathlib's `cochainsMap_comp` / `cochainsMap_congr` and the naturality of
`relInvariantsDiscreteModelIso`) to the **coefficient-inclusion naturality square**
`coeffInf_naturality` (the continuous analog of the finite `quotientToInvariants_lift_naturality`,
`CFT/Foundations/InflationRestriction.lean`).

## Note on placement

`coeffInf_naturality` conceptually belongs beside `coeffInf` in
`Inflation.lean`, but its statement mentions `discreteModelFunctor`
(`FiniteGroupCohomology.lean`), which transitively imports `Inflation.lean`.
Placing it here avoids that import cycle.

-- blueprint.tex foundations:les / foundations:inf-res (Prop. 1.29)
-/

@[expose] public section

open CategoryTheory Functor ContinuousCohomology Limits ShortComplex TopRep

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]

/-- **Definitional unfolding of `forgottenContCochainComplex.map`.** Since the
functor is `discreteModelFunctor ⋙ homogeneousCochainsFunctor k H ⋙ forgetCochainComplex k`,
its action on a morphism is the forgotten homogeneous-cochain map of the
discrete-model image. -/
theorem forgottenContCochainComplex_map {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] {M N : Rep k H} (φ : M ⟶ N) :
    (forgottenContCochainComplex (k := k) (H := H)).map φ =
      (forgetCochainComplex k).map
        ((homogeneousCochainsFunctor k H).map (discreteModelFunctor.map φ)) := rfl

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep k G) (U : OpenNormalSubgroup G)

omit [DiscreteTopology k] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- On underlying vectors, `(relInvariantsFunctor k S).map f` is `f`: the API at the intended
unfolding point of `ContRepresentation.relInvariantsIntertwining'` (consumers read the map on
`N`-invariants without unfolding it). -/
theorem relInvariantsFunctor_map_hom_apply_val {S : Subgroup G} [S.Normal] {X Y : TopRep.{u} k G}
    (f : X ⟶ Y) (x : (relInvariantsFunctor k S).obj X) :
    (((relInvariantsFunctor k S).map f).hom x).val = f.hom x.val :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Naturality of the continuous coefficient inclusion `coeffInf`.** For a
`G`-morphism `ψ : X ⟶ Y`, the coefficient inclusion `X^U ↪ X`
(`coeffInf (discreteModel X) U`) commutes with `ψ` and its `Q = G ⧸ U`-invariants image `ψ^U`
(the relative-invariants functor applied to the discrete-model image of `ψ`). Both underlying
maps are the fixed submodule inclusion followed by `ψ`. This is the continuous analog of the
finite `quotientToInvariants_lift_naturality`, and is the load-bearing square behind the
cross-group morphism of forgotten cochain SES's below. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient inclusion is natural
lemma coeffInf_naturality {X Y : Rep k G} (ψ : X ⟶ Y) :
    (resFunctor (QuotientTopGroup.mk (U : Subgroup G) : G →* G ⧸ (U : Subgroup G))).map
          ((relInvariantsFunctor k (U : Subgroup G)).map (discreteModelFunctor.map ψ))
        ≫ coeffInf (discreteModel Y) (U : Subgroup G)
      = coeffInf (discreteModel X) (U : Subgroup G) ≫ discreteModelFunctor.map ψ :=
  (inflι (R := k) (N := (U : Subgroup G))).naturality (discreteModelFunctor.map ψ)

/-- The change-of-group cochain map (over `TopModuleCat k`) underlying
`continuousInf (discreteModel X) · U`: the group-pullback along `G ↠ Q := G ⧸ U` together with
the coefficient inclusion `X^U ↪ X`, i.e. Mathlib's `cochainsMap`. This is exactly the cochain
map whose homology is `continuousInf`.

`@[implicit_reducible]`: a transparent wrapper — `cochainsMap` of the two known maps. -/
-- blueprint.tex foundations:inf / profinite-cohom:colim (cochain map of `continuousInf`)
@[implicit_reducible]
noncomputable def contInfCochainMap (X : Rep k G) :
    homogeneousCochains ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel X)) ⟶
      homogeneousCochains (discreteModel X) :=
  cochainsMap (QuotientTopGroup.mk (U : Subgroup G)) (coeffInf (discreteModel X) (U : Subgroup G))

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Naturality of the change-of-group cochain map in the coefficient.**
Both sides are one `cochainsMap` by `cochainsMap_comp`; the group homomorphisms agree and the
coefficient maps agree by `coeffInf_naturality`, so `cochainsMap_congr` closes. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma contInfCochainMap_naturality {X Y : Rep k G} (ψ : X ⟶ Y) :
    contInfCochainMap U X ≫
        (homogeneousCochainsFunctor k G).map (discreteModelFunctor.map ψ) =
      (homogeneousCochainsFunctor k (G ⧸ (U : Subgroup G))).map
          ((relInvariantsFunctor k (U : Subgroup G)).map (discreteModelFunctor.map ψ)) ≫
        contInfCochainMap U Y := by
  refine (cochainsMap_comp _ (ContinuousMonoidHom.id G) _ _).symm.trans
    (Eq.trans ?_ (cochainsMap_comp (ContinuousMonoidHom.id _) _ _ _))
  exact cochainsMap_congr (ContinuousMonoidHom.ext fun _ => rfl)
    congr(($(coeffInf_naturality U ψ)).hom.toContinuousLinearMap).symm

/-- The forgotten change-of-group cochain map underlying `continuousInf X · U`:
`contInfCochainMap` forgotten to `ModuleCat k`, precomposed with the identification
`relInvariantsDiscreteModelIso X U` of the discrete model of `X^U` with the finite layer.  Its
domain is `(forgottenContCochainComplex (H := Q)).obj ((quotientToInvariantsFunctor U).obj X)`
and its codomain is `(forgottenContCochainComplex (H := G)).obj X`.

`@[implicit_reducible]`: a transparent wrapper — `forgetCochainComplex k` applied to a composite
of two known cochain maps. -/
-- blueprint.tex foundations:inf / profinite-cohom:colim (forgotten cochain map of `continuousInf`)
@[implicit_reducible]
noncomputable def contInfForgottenCochainMap (X : Rep k G) :
    (forgottenContCochainComplex (k := k) (H := G ⧸ (U : Subgroup G))).obj
        ((Rep.quotientToInvariantsFunctor k (U : Subgroup G)).obj X) ⟶
      (forgottenContCochainComplex (k := k) (H := G)).obj X :=
  (forgetCochainComplex k).map
    ((homogeneousCochainsFunctor k (G ⧸ (U : Subgroup G))).map
        (relInvariantsDiscreteModelIso X (U : Subgroup G)).inv ≫
      contInfCochainMap U X)

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the forgotten change-of-group cochain map in the
coefficient.** For a `G`-morphism `ψ : X ⟶ Y`, the cochain maps `contInf…` for
`X` and `Y` commute with `forgottenContCochainComplex.map ψ` (over `G`) and
`forgottenContCochainComplex.map ((quotientToInvariantsFunctor U).map ψ)` (over
`Q`). Follows from `contInfCochainMap_naturality` and the naturality of
`relInvariantsDiscreteModelIso` by applying `forgetCochainComplex k` functorially. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29)
lemma contInfForgottenCochainMap_naturality {X Y : Rep k G} (ψ : X ⟶ Y) :
    contInfForgottenCochainMap U X ≫
        (forgottenContCochainComplex (k := k) (H := G)).map ψ =
      (forgottenContCochainComplex (k := k) (H := G ⧸ (U : Subgroup G))).map
          ((Rep.quotientToInvariantsFunctor k (U : Subgroup G)).map ψ) ≫
        contInfForgottenCochainMap U Y := by
  have hiso : discreteModelFunctor.map ((Rep.quotientToInvariantsFunctor k (U : Subgroup G)).map ψ)
        ≫ (relInvariantsDiscreteModelIso Y (U : Subgroup G)).inv =
      (relInvariantsDiscreteModelIso X (U : Subgroup G)).inv ≫
        (relInvariantsFunctor k (U : Subgroup G)).map (discreteModelFunctor.map ψ) := by
    ext x
    exact (relInvariantsFunctor_map_hom_apply_val (discreteModelFunctor.map ψ)
      ((relInvariantsDiscreteModelIso X (U : Subgroup G)).inv.hom x)).symm
  have h2 := ((Functor.map_comp _ _ _).symm.trans
    (congrArg (homogeneousCochainsFunctor k (G ⧸ (U : Subgroup G))).map hiso)).trans
      (Functor.map_comp _ _ _)
  rw [contInfForgottenCochainMap, contInfForgottenCochainMap, forgottenContCochainComplex_map,
    forgottenContCochainComplex_map, ← Functor.map_comp, ← Functor.map_comp, Category.assoc,
    contInfCochainMap_naturality, ← Category.assoc, ← h2, Category.assoc]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Homology reconciliation: the `ModuleCat`-homology map of the forgotten
cochain map underlying `continuousInf` is `(forgetTopModuleCat k).map
(continuousInf (discreteModel X) n U)` conjugated by the forgotten-cohomology identifications
and the finite-layer identification `relInvariantsDiscreteModelIso X U`.**

The forgetful functor `forgetTopModuleCat k` preserves homology
(`forgetHomologyNatIso`), and `continuousInf (discreteModel X) n U` is `homologyMap` of the
cochain map `contInfCochainMap U X`. Hence forgetting the `TopModuleCat`-homology map of the
composite cochain map equals the `ModuleCat`-homology map of the forgotten cochain map. This is a
pure naturality-of-`forgetHomologyNatIso` argument — the same iso used to build
`forgottenContCohomologyNatIso`. It feeds the continuous cross-group `δ`-naturality lemma
`triviality-2-3-1-1-1-3-1-1-1-3-1-1-2-1-5-4-2`. -/
-- blueprint.tex foundations:les / profinite-cohom:colim (forget₂ commutes with homology)
lemma contInfForgottenCochainMap_homologyMap (X : Rep k G) (n : ℕ) :
    HomologicalComplex.homologyMap (contInfForgottenCochainMap U X) n =
      (forgottenContCohomologyObjIso n
          ((Rep.quotientToInvariantsFunctor k (U : Subgroup G)).obj X)).hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ n).map
          (relInvariantsDiscreteModelIso X (U : Subgroup G)).inv) ≫
        (forgetTopModuleCat k).map (continuousInf (discreteModel X) n (U : Subgroup G)) ≫
        (forgottenContCohomologyObjIso n X).inv := by
  have key := (forgetHomologyNatIso (k := k) n).hom.naturality
    ((homogeneousCochainsFunctor k (G ⧸ (U : Subgroup G))).map
        (relInvariantsDiscreteModelIso X (U : Subgroup G)).inv ≫
      contInfCochainMap U X)
  rw [Functor.comp_map, Functor.comp_map,
    (HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) n).map_comp,
    (forgetTopModuleCat k).map_comp] at key
  rw [← Category.assoc] at key
  simp only [← Category.assoc]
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

omit [TopologicalSpace k] [DiscreteTopology k] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The `U`-invariants middle term over `Q := G ⧸ U` is discrete.** Since `U`
is open, `Q` carries the discrete topology (`QuotientGroup.discreteTopology_iff`),
so *every* `Q`-representation is discrete (every stabiliser is open). This is the
`IsDiscrete X.X₂` argument feeding the continuous connecting map `δ` over `Q` for
the invariants SES `S_Q := crossInfSourceQ A U`. -/
-- blueprint.tex foundations:les (discreteness of the middle term over the finite quotient)
lemma crossInfSourceQ_isDiscrete_X₂ : IsDiscrete (crossInfSourceQ A U).X₂ := by
  have : DiscreteTopology (G ⧸ (U : Subgroup G)) :=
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
compute the underlying module of `(contShiftUpShortComplex A).Xᵢ`. The
final instantiation is pure substitution.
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

omit [TotallyDisconnectedSpace G] in
/-- First component of `crossHomGen` (projection of `homMk`; `S` generic so no seam). -/
lemma crossHomGen_τ₁ (S : ShortComplex (Rep k G)) :
    (crossHomGen U S).τ₁ = contInfForgottenCochainMap U S.X₁ := rfl

omit [TotallyDisconnectedSpace G] in
/-- Third component of `crossHomGen`. -/
lemma crossHomGen_τ₃ (S : ShortComplex (Rep k G)) :
    (crossHomGen U S).τ₃ = contInfForgottenCochainMap U S.X₃ := rfl

-- The `δ`-leg reconciliation, packaged so the `homologyMap`'s implicit cochain complex
-- stays in `crossHomGen`-`τ₁` (`(S.map qtiF)`-projected) form — matching `hnat` — while the
-- right-hand `objIso` coefficient is `(S.map qtiF).X₁` — matching the goal. With `S`
-- generic the two forms are reconciled by the fast `ShortComplex.map` `rfl`.
omit [TotallyDisconnectedSpace G] in
/-- **Reconciliation of `homologyMap (crossHomGen …).τ₁` with `continuousInf`, degree `m+1`.** -/
-- blueprint.tex foundations:les / profinite-cohom:colim
lemma homologyMap_crossHomGen_τ₁ (S : ShortComplex (Rep k G)) (m : ℕ) :
    HomologicalComplex.homologyMap (crossHomGen U S).τ₁ (m + 1) =
      (forgottenContCohomologyObjIso (m + 1)
          (S.map (Rep.quotientToInvariantsFunctor k (U : Subgroup G))).X₁).hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ (m + 1)).map
          (relInvariantsDiscreteModelIso S.X₁ (U : Subgroup G)).inv) ≫
        (forgetTopModuleCat k).map
          (continuousInf (discreteModel S.X₁) (m + 1) (U : Subgroup G)) ≫
        (forgottenContCohomologyObjIso (m + 1) S.X₁).inv := by
  rw [crossHomGen_τ₁]
  exact contInfForgottenCochainMap_homologyMap U S.X₁ (m + 1)

omit [TotallyDisconnectedSpace G] in
/-- **Reconciliation of `homologyMap (crossHomGen …).τ₃` with `continuousInf`, degree `m`.** -/
-- blueprint.tex foundations:les / profinite-cohom:colim
lemma homologyMap_crossHomGen_τ₃ (S : ShortComplex (Rep k G)) (m : ℕ) :
    HomologicalComplex.homologyMap (crossHomGen U S).τ₃ m =
      (forgottenContCohomologyObjIso m
          (S.map (Rep.quotientToInvariantsFunctor k (U : Subgroup G))).X₃).hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ m).map
          (relInvariantsDiscreteModelIso S.X₃ (U : Subgroup G)).inv) ≫
        (forgetTopModuleCat k).map (continuousInf (discreteModel S.X₃) m (U : Subgroup G)) ≫
        (forgottenContCohomologyObjIso m S.X₃).inv := by
  rw [crossHomGen_τ₃]
  exact contInfForgottenCochainMap_homologyMap U S.X₃ m

omit [TotallyDisconnectedSpace G] in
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
      ≫ (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ (m + 1)).map
          (relInvariantsDiscreteModelIso S.X₁ (U : Subgroup G)).inv)
      ≫ (forgetTopModuleCat k).map
          (continuousInf (discreteModel S.X₁) (m + 1) (U : Subgroup G))
      ≫ (forgottenContCohomologyObjIso (m + 1) S.X₁).inv
    = (forgottenContCohomologyObjIso m
          (S.map (Rep.quotientToInvariantsFunctor k (U : Subgroup G))).X₃).hom
      ≫ (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ m).map
          (relInvariantsDiscreteModelIso S.X₃ (U : Subgroup G)).inv)
      ≫ (forgetTopModuleCat k).map (continuousInf (discreteModel S.X₃) m (U : Subgroup G))
      ≫ (forgottenContCohomologyObjIso m S.X₃).inv
      ≫ δ hS hS2 m (m + 1) rfl := by
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (crossHomGen U S)
    (map_forgottenContCochainComplex_shortExact hSQ hQ2)
    (map_forgottenContCochainComplex_shortExact hS hS2)
    m (m + 1) rfl
  rw [homologyMap_crossHomGen_τ₁, homologyMap_crossHomGen_τ₃] at hnat
  exact hnat

set_option maxHeartbeats 800000 in
-- As at `port-source` (400000 there): the statement at the concrete
-- `contShiftUpShortComplex A` (its `.X₃` is a cokernel) and its comparison with the generic
-- conclusion need a modest budget beyond the default; measured: fails at 400000, and the whole
-- module elaborates in about 30 s with this budget.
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
`δ`'s) with `continuousInf`'s `Hⁿ_cont(Q, (discreteModel ·)^U)` /
`Hⁿ_cont(G, discreteModel ·)` domains/codomains, the finite layer being identified with the
relative invariants of the discrete model by `relInvariantsDiscreteModelIso` (Mathlib #41144
reshape: `port-source` had the definitional `fixedRepTop · U = discreteModel (fixedRep · U)`).
The first coefficient is written `A` (it is `(contShiftUpShortComplex A).X₁` definitionally):
with that spelling the statement elaborates within the budget below, while the
`(contShiftUpShortComplex A).X₁` spelling made the elaborator unfold the reducible
`continuousInf` around `.X₁` (≈ 45 s at 3.2M heartbeats, measured).

This is the continuous analog of the finite `inf_shiftUpInvariants_δ`
(`CFT/Foundations/InflationRestriction.lean`), which is a direct instance of the
cross-group `TateCohomology.map_comm_δ`. The proof is the native cross-group
`δ`-naturality on the forgotten cochain SES's:
`HomologicalComplex.HomologySequence.δ_naturality` applied to the cross-group
morphism `crossHomGen`, with the two `homologyMap` terms reconciled
to `continuousInf` via `contInfForgottenCochainMap_homologyMap`. Faithfulness:
carries `hvanish1` exactly; no new hypotheses on `A`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) - continuous analog of inf_shiftUpInvariants_delta
theorem continuousInf_comm_δ (hA : IsDiscrete A)
    (hvanish1 : IsZero (continuousCohomology 1
      (discreteModel (Rep.res (U : Subgroup G).subtype A)))) (m : ℕ) :
    δ (contShiftUpInvariants_shortExact A (U : Subgroup G)
          (U.toOpenSubgroup.isClosed) hA hvanish1)
        (crossInfSourceQ_isDiscrete_X₂ A U) m (m + 1) rfl
      ≫ (forgottenContCohomologyObjIso (m + 1) (crossInfSourceQ A U).X₁).hom
      ≫ (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ (m + 1)).map
          (relInvariantsDiscreteModelIso A (U : Subgroup G)).inv)
      ≫ (forgetTopModuleCat k).map
          (continuousInf (discreteModel A) (m + 1) (U : Subgroup G))
      ≫ (forgottenContCohomologyObjIso (m + 1) A).inv
    = (forgottenContCohomologyObjIso m (crossInfSourceQ A U).X₃).hom
      ≫ (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ m).map
          (relInvariantsDiscreteModelIso (contShiftUpShortComplex A).X₃ (U : Subgroup G)).inv)
      ≫ (forgetTopModuleCat k).map
          (continuousInf (discreteModel (contShiftUpShortComplex A).X₃) m (U : Subgroup G))
      ≫ (forgottenContCohomologyObjIso m (contShiftUpShortComplex A).X₃).inv
      ≫ δ (contShiftUpShortComplex_shortExact A) (isDiscrete_contInd hA) m (m + 1) rfl :=
  -- Instantiate the generic `δ`-naturality at `S := contShiftUpShortComplex A`.
  continuousInf_comm_δ_gen U (contShiftUpShortComplex A)
    (contShiftUpInvariants_shortExact A (U : Subgroup G)
      (U.toOpenSubgroup.isClosed) hA hvanish1)
    (crossInfSourceQ_isDiscrete_X₂ A U)
    (contShiftUpShortComplex_shortExact A) (isDiscrete_contInd hA) m

end ContinuousCohomology
