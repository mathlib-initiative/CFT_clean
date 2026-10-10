/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCochainShortExact

public import CFT.RepresentationTheory.Homological.ContCohomology.DiscreteContinuousComparison

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Continuous-cohomology long exact sequence and connecting map δ

For a **compact** topological group `H` (every closed subgroup of a profinite
group is such) and a short exact sequence `X : ShortComplex (Rep k H)` of
`k`-linear `H`-representations, this module builds the long exact sequence in
continuous cohomology of the associated discrete `H`-modules, together with the
connecting homomorphism `δ`.

## Native route (blueprint `foundations:les`)

The route "transport the ordinary `groupCohomology` LES across
`continuousCohomologyDiscreteModelIso`" is **not** available here: that
comparison iso is stated only for `[DiscreteTopology H]` (the finite discrete
bridge), whereas the `H` of interest is a closed subgroup of a profinite group —
compact and totally disconnected, but *not* discrete. The correct, native
argument (the one behind the blueprint proof of `foundations:les`) is: the
continuous-cochain functor is *exact* on discrete modules over a compact group,
so `X` gives a degreewise short exact sequence of forgotten continuous
homogeneous cochain complexes (`forgottenContCochain_shortExact`, task `-4-1-1`);
the homology (snake) sequence of that short exact sequence of complexes then
yields the LES with connecting `δ` and exactness at each spot.

The forgetful functor `forget₂ (TopModuleCat k) (ModuleCat k)` preserves homology
(it is simultaneously a left and a right adjoint), so the homology of the
forgotten cochain complex is the forgotten continuous cohomology of the discrete
model: `forgottenContCohomologyNatIso` identifies
`forgottenContCohomologyFunctor i` with
`discreteModelFunctor ⋙ ContinuousCohomology.functor k H i ⋙ forgetTopModuleCat k`, so
the LES below is genuinely the LES of `forget₂ (continuousCohomology i (discreteModel ·))`.

## Main definitions / results

* `forgottenContCochainComplex` — the functor
  `Rep k H ⥤ CochainComplex (ModuleCat k) ℕ` sending a representation to the
  forgotten continuous homogeneous cochain complex of its discrete model.
* `forgottenContCohomologyFunctor i` — its degree-`i` homology functor
  `Rep k H ⥤ ModuleCat k`.
* `forgottenContCohomologyNatIso i` — the identification with
  `forget₂ (continuousCohomology i (discreteModel ·))`.
* `map_forgottenContCochainComplex_shortExact` — `X.ShortExact` together with
  `IsDiscrete X.X₂` gives a `ShortExact` of `CochainComplex (ModuleCat k) ℕ`.
  The discreteness (smoothness) hypothesis on the middle term is mathematically
  required: it is exactly what makes the degreewise cochain map epi
  (`forgottenContCochain_epi`; see the counterexample in
  `ContinuousCochainShortExact.lean`). It is threaded through every declaration
  of the LES below.
* `δ`, `mapShortComplex₁/₂/₃_exact` — the connecting map and exactness at the
  three spots of the long exact sequence.
* `isIso_δ_of_isZero` (and `epi_δ_of_isZero`, `mono_δ_of_isZero`) — the
  `δ`-iso corollary consumed by the δ-iso task `-4-3`.

## Reshape (`tasks/sources/CONTCOHOM_TOPREP.md` §2)

At `port-source` the statements used the functor-level `homogeneousCochains k H` and
`continuousCohomology k H i : Action (TopModuleCat k) H ⥤ TopModuleCat k`. Mathlib #41144 made
both object-level; the functors are now `homogeneousCochainsFunctor k H`
(`ContinuousCochainShortExact`) and `ContinuousCohomology.functor k H i`
(`CFT/.../ContCohomology/Functoriality.lean`), and
`(continuousCohomology k H i).obj X` is `continuousCohomology i X`.

-- blueprint.tex foundations:les (long exact continuous-cohomology sequence)
-/

@[expose] public section

open CategoryTheory ContinuousCohomology ShortComplex Limits

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]

/-- The **forgotten continuous homogeneous cochain complex functor**
`Rep k H ⥤ CochainComplex (ModuleCat k) ℕ`: view a representation as a discrete
`H`-module, form its continuous homogeneous cochain complex, and forget the
topology degreewise. Its degree-`n` evaluation is
`forgottenContCochainFunctor n`.

`@[implicit_reducible]`: a transparent wrapper — a composite of three functors. -/
-- blueprint.tex foundations:les (the complex `C^•_cont(H, -)` on discrete modules)
@[implicit_reducible]
noncomputable def forgottenContCochainComplex :
    Rep.{u} k H ⥤ CochainComplex (ModuleCat k) ℕ :=
  discreteModelFunctor ⋙ homogeneousCochainsFunctor k H ⋙ forgetCochainComplex k

instance forgottenContCochainComplex_preservesZeroMorphisms :
    (forgottenContCochainComplex (k := k) (H := H)).PreservesZeroMorphisms := by
  unfold forgottenContCochainComplex
  infer_instance

omit [CompactSpace H] in
/-- The degree-`n` evaluation of `forgottenContCochainComplex` is exactly
`forgottenContCochainFunctor n`. Definitional; recorded for readability. -/
theorem forgottenContCochainComplex_comp_eval (n : ℕ) :
    forgottenContCochainComplex (k := k) (H := H) ⋙
        HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) n =
      forgottenContCochainFunctor n :=
  rfl

/-- The **degree-`i` forgotten continuous cohomology functor**
`Rep k H ⥤ ModuleCat k`. By `forgottenContCohomologyNatIso` this is
`forget₂ (continuousCohomology i (discreteModel ·))`.

`@[implicit_reducible]`: a transparent wrapper — a composite of two functors. -/
-- blueprint.tex foundations:les (`Hⁱ_cont(H, -)` on discrete modules, forgotten)
@[implicit_reducible]
noncomputable def forgottenContCohomologyFunctor (i : ℕ) : Rep.{u} k H ⥤ ModuleCat k :=
  forgottenContCochainComplex ⋙
    HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) i

instance forgottenContCohomologyFunctor_preservesZeroMorphisms (i : ℕ) :
    (forgottenContCohomologyFunctor (k := k) (H := H) i).PreservesZeroMorphisms := by
  unfold forgottenContCohomologyFunctor
  infer_instance

/-- **Identification with continuous cohomology.** The forgetful functor
`forget₂ (TopModuleCat k) (ModuleCat k)` preserves homology, so taking homology
after forgetting the topology (`forgottenContCohomologyFunctor i`) agrees,
naturally, with taking continuous cohomology in `TopModuleCat k` and then
forgetting: `forgottenContCohomologyFunctor i ≅ discreteModelFunctor ⋙
ContinuousCohomology.functor k H i ⋙ forgetTopModuleCat k`. Assembled from the
homology-preservation natural iso `forgetHomologyNatIso` (ColimitBridge).

`@[implicit_reducible]`: a transparent wrapper — `Functor.isoWhiskerLeft` of
`forgetHomologyNatIso`. -/
-- blueprint.tex foundations:les / profinite-cohom:colim (forget₂ commutes with homology)
@[implicit_reducible]
noncomputable def forgottenContCohomologyNatIso (i : ℕ) :
    forgottenContCohomologyFunctor (k := k) (H := H) i ≅
      discreteModelFunctor ⋙ ContinuousCohomology.functor k H i ⋙ forgetTopModuleCat k :=
  Functor.isoWhiskerLeft (discreteModelFunctor ⋙ homogeneousCochainsFunctor k H)
    (forgetHomologyNatIso (k := k) i)

/-- The forgotten continuous cohomology at degree `i` of a representation `A` is
isomorphic to the forgotten continuous cohomology (in `TopModuleCat k`, then
forgotten) of its discrete model `discreteModel A`.

`@[implicit_reducible]`: an iso relabel — the component of `forgottenContCohomologyNatIso`
at `A`. -/
-- blueprint.tex foundations:les
@[implicit_reducible]
noncomputable def forgottenContCohomologyObjIso (i : ℕ) (A : Rep.{u} k H) :
    (forgottenContCohomologyFunctor i).obj A ≅
      (forgetTopModuleCat k).obj (continuousCohomology i (discreteModel A)) :=
  (forgottenContCohomologyNatIso i).app A

omit [CompactSpace H] in
/-- The forward map of `forgottenContCohomologyObjIso` is the component of the
homology-preservation iso `forgetHomologyNatIso` at the homogeneous cochains of the discrete
model. The API lemma through which consumers read `forgottenContCohomologyObjIso`, instead of
unfolding it and the whiskered `forgottenContCohomologyNatIso`. -/
theorem forgottenContCohomologyObjIso_hom (i : ℕ) (A : Rep.{u} k H) :
    (forgottenContCohomologyObjIso i A).hom =
      (forgetHomologyNatIso (k := k) i).hom.app (TopRep.homogeneousCochains (discreteModel A)) :=
  rfl

omit [CompactSpace H] in
/-- Vanishing of the forgotten continuous cohomology is detected by vanishing of
the continuous cohomology of the discrete model (`isZero_forget₂_iff` +
`forgottenContCohomologyObjIso`). Used to state the `δ`-iso corollary in terms of
the continuous cohomology.

-- blueprint.tex foundations:les -/
lemma isZero_forgottenContCohomology_iff (i : ℕ) (A : Rep.{u} k H) :
    IsZero ((forgottenContCohomologyFunctor i).obj A) ↔
      IsZero (continuousCohomology i (discreteModel A)) := by
  rw [← isZero_forget₂_iff]
  exact ⟨fun h => h.of_iso (forgottenContCohomologyObjIso i A).symm,
    fun h => h.of_iso (forgottenContCohomologyObjIso i A)⟩

section LES

variable {X : ShortComplex (Rep.{u} k H)} (hX : X.ShortExact)

include hX

/-- **The forgotten continuous cochain complexes form a short exact sequence.**
Assembled from the degreewise short-exactness `forgottenContCochain_shortExact`
(task `-4-1-1`) via `HomologicalComplex.shortExact_of_degreewise_shortExact`. -/
-- blueprint.tex foundations:les
theorem map_forgottenContCochainComplex_shortExact (hX₂ : IsDiscrete X.X₂) :
    (X.map (forgottenContCochainComplex (k := k) (H := H))).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    forgottenContCochain_shortExact X hX hX₂ n

open HomologicalComplex.HomologySequence

/-- The **connecting homomorphism** `Hⁱ_cont(H, discreteModel X.X₃) ⟶
Hʲ_cont(H, discreteModel X.X₁)` (with `j = i + 1`) of the long exact sequence
associated to the short exact sequence `X : ShortComplex (Rep k H)`. In the
blueprint notation with `0 → A → B → C → 0` (so `A = X.X₁`, `C = X.X₃`) this is
`δ : Hⁱ_cont(H, C) → Hⁱ⁺¹_cont(H, A)`.

`@[implicit_reducible]`: a transparent wrapper — the `ShortExact.δ` of
`map_forgottenContCochainComplex_shortExact`. -/
-- blueprint.tex foundations:les (connecting map δ)
@[implicit_reducible]
noncomputable def δ (hX₂ : IsDiscrete X.X₂) (i j : ℕ) (hij : i + 1 = j) :
    (forgottenContCohomologyFunctor i).obj X.X₃ ⟶
      (forgottenContCohomologyFunctor j).obj X.X₁ :=
  (map_forgottenContCochainComplex_shortExact hX hX₂).δ i j hij

/-- The short complex `Hⁱ(C) ⟶ Hʲ(A) ⟶ Hʲ(B)` of the long exact sequence. -/
noncomputable abbrev mapShortComplex₁ (hX₂ : IsDiscrete X.X₂) {i j : ℕ}
    (hij : i + 1 = j) :=
  (snakeInput (map_forgottenContCochainComplex_shortExact hX hX₂) _ _ hij).L₂'

variable (X) in
/-- The short complex `Hⁱ(A) ⟶ Hⁱ(B) ⟶ Hⁱ(C)` of the long exact sequence. -/
noncomputable abbrev mapShortComplex₂ (i : ℕ) := X.map (forgottenContCohomologyFunctor i)

/-- The short complex `Hⁱ(B) ⟶ Hⁱ(C) ⟶ Hʲ(A)` of the long exact sequence. -/
noncomputable abbrev mapShortComplex₃ (hX₂ : IsDiscrete X.X₂) {i j : ℕ}
    (hij : i + 1 = j) :=
  (snakeInput (map_forgottenContCochainComplex_shortExact hX hX₂) _ _ hij).L₁'

/-- **Exactness** of `Hⁱ(C) ⟶ Hʲ(A) ⟶ Hʲ(B)`. -/
-- blueprint.tex foundations:les
lemma mapShortComplex₁_exact (hX₂ : IsDiscrete X.X₂) {i j : ℕ} (hij : i + 1 = j) :
    (mapShortComplex₁ hX hX₂ hij).Exact :=
  (map_forgottenContCochainComplex_shortExact hX hX₂).homology_exact₁ i j hij

/-- **Exactness** of `Hⁱ(A) ⟶ Hⁱ(B) ⟶ Hⁱ(C)`. -/
-- blueprint.tex foundations:les
lemma mapShortComplex₂_exact (hX₂ : IsDiscrete X.X₂) (i : ℕ) :
    (mapShortComplex₂ X i).Exact :=
  (map_forgottenContCochainComplex_shortExact hX hX₂).homology_exact₂ i

/-- **Exactness** of `Hⁱ(B) ⟶ Hⁱ(C) ⟶ Hʲ(A)`. -/
-- blueprint.tex foundations:les
lemma mapShortComplex₃_exact (hX₂ : IsDiscrete X.X₂) {i j : ℕ} (hij : i + 1 = j) :
    (mapShortComplex₃ hX hX₂ hij).Exact :=
  (map_forgottenContCochainComplex_shortExact hX hX₂).homology_exact₃ i j hij

/-- If `Hⁱ⁺¹_cont(H, discreteModel X.X₂)` vanishes then `δ` at degree `i` is
epi. -/
-- blueprint.tex foundations:les
theorem epi_δ_of_isZero (hX₂ : IsDiscrete X.X₂) (n : ℕ)
    (h : IsZero ((forgottenContCohomologyFunctor (n + 1)).obj X.X₂)) :
    Epi (δ hX hX₂ n (n + 1) rfl) :=
  ShortComplex.ShortExact.epi_δ _ _ _ _ h

/-- If `Hⁿ_cont(H, discreteModel X.X₂)` vanishes then `δ` at degree `n` is
mono. -/
-- blueprint.tex foundations:les
theorem mono_δ_of_isZero (hX₂ : IsDiscrete X.X₂) (n : ℕ)
    (h : IsZero ((forgottenContCohomologyFunctor n).obj X.X₂)) :
    Mono (δ hX hX₂ n (n + 1) rfl) :=
  ShortComplex.ShortExact.mono_δ _ _ _ _ h

/-- **The `δ`-iso corollary consumed by task `-4-3`.** When the two neighbouring
continuous cohomology groups of the middle term vanish, the connecting map
`δ : Hⁿ_cont(H, C) → Hⁿ⁺¹_cont(H, A)` is an isomorphism. -/
-- blueprint.tex foundations:les (dimension-shift δ isomorphism)
theorem isIso_δ_of_isZero (hX₂ : IsDiscrete X.X₂) (n : ℕ)
    (h : IsZero ((forgottenContCohomologyFunctor n).obj X.X₂))
    (hs : IsZero ((forgottenContCohomologyFunctor (n + 1)).obj X.X₂)) :
    IsIso (δ hX hX₂ n (n + 1) rfl) :=
  ShortComplex.ShortExact.isIso_δ _ _ _ _ h hs

/-- Variant of `isIso_δ_of_isZero` phrased directly through the continuous
cohomology of the discrete models (via `isZero_forgottenContCohomology_iff`),
matching how the δ-iso task `-4-3` states its vanishing hypotheses. -/
-- blueprint.tex foundations:les
theorem isIso_δ_of_isZero_continuousCohomology (hX₂ : IsDiscrete X.X₂) (n : ℕ)
    (h : IsZero (continuousCohomology n (discreteModel X.X₂)))
    (hs : IsZero (continuousCohomology (n + 1) (discreteModel X.X₂))) :
    IsIso (δ hX hX₂ n (n + 1) rfl) :=
  isIso_δ_of_isZero hX hX₂ n
    ((isZero_forgottenContCohomology_iff n X.X₂).2 h)
    ((isZero_forgottenContCohomology_iff (n + 1) X.X₂).2 hs)

end LES

/-- **Naturality of the connecting homomorphism `δ`.** A morphism of short exact
sequences `F : X1 ⟶ X2` in `Rep k H` induces a commuting square with the
connecting maps. -/
-- blueprint.tex foundations:les (naturality of δ)
theorem δ_naturality {X1 X2 : ShortComplex (Rep.{u} k H)} (hX1 : X1.ShortExact)
    (hX2 : X2.ShortExact) (hX1₂ : IsDiscrete X1.X₂) (hX2₂ : IsDiscrete X2.X₂)
    (F : X1 ⟶ X2) (i j : ℕ) (hij : i + 1 = j) :
    δ hX1 hX1₂ i j hij ≫ (forgottenContCohomologyFunctor j).map F.τ₁ =
      (forgottenContCohomologyFunctor i).map F.τ₃ ≫ δ hX2 hX2₂ i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    (forgottenContCochainComplex.mapShortComplex.map F)
    (map_forgottenContCochainComplex_shortExact hX1 hX1₂)
    (map_forgottenContCochainComplex_shortExact hX2 hX2₂) i j hij

end ContinuousCohomology
