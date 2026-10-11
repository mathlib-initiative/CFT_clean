/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShiftLES

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.ColimitBridge


/-!
# Continuous change-of-group compatibility of the connecting map `δ`

This module is the continuous analogue of `TateCohomology.res_comm_δ`
(`CFT/Foundations/ChangeCompat.lean`): **restriction to a closed subgroup
commutes with the connecting homomorphism `δ`** of the forgotten continuous
cohomology long exact sequence.

For a short exact sequence `X : ShortComplex (Rep k G)` with discrete middle
term and a subgroup `H ⊆ G`, restriction is exhibited as a morphism of the two
short exact sequences of forgotten continuous cochain complexes — the one over
`G` and the one over `↥H` obtained by `Rep.res H.subtype` — whose vertical maps
are the forgotten group-pullback chain maps underlying `continuousRes`.  The
snake-lemma naturality of `δ` (`HomologicalComplex.HomologySequence.δ_naturality`)
then gives the change-of-group square, exactly as the finite `res_comm_δ` is
obtained from `groupCohomology`'s `δ_naturality`.

`Mathlib`'s (and the project's) `δ_naturality` only covers *same-group* morphisms
of short exact sequences; the change of group `G → ↥H` is the essential extra
step, handled here by `cochainsMap_comp` + `cochainsMap_congr`
(`cochainsMap_comp_cochainsMap_congr`).

## Reshape (`tasks/sources/CONTCOHOM_TOPREP.md` §2)

At `port-source` the restriction chain map was `continuousGroupPullbackCochains H.subtype _
(discreteModel B) ≫ (homogeneousCochains k ↥H).map (continuousCoeffRes B H)`; on Mathlib's
`TopRep` API (#41144) it is the single upstream cochain map
`ContinuousCohomology.cochainsMap (contSubtype H) (continuousCoeffRes B H)`, whose `homologyMap`
is `continuousRes B H n` by definition.

## Main results

* `resForgottenCochainMap` — the forgotten group-pullback chain map underlying
  `continuousRes`, as a morphism of forgotten continuous cochain complexes
  `C^•_cont(G, B) ⟶ C^•_cont(↥H, res B)`.
* `resForgottenCochainMap_naturality` — it is natural in the coefficient `Rep`.
* `resForgottenCochainsMapShortComplexHom` — the morphism of short complexes of
  cochain complexes induced by restriction.
* `homologyMap_resForgottenCochainMap` — the coherence identifying its
  homology-level image with `forget.map (continuousRes …)` conjugated by the
  bridge iso `forgottenContCohomologyObjIso`.
* `continuousForgottenRes_comm_δ` — restriction commutes with `δ`.

-- blueprint.tex foundations:change-compat (Prop. 1.20) — continuous res ∘ δ = δ ∘ res
-/

@[expose] public section

open CategoryTheory ContinuousCohomology ShortComplex Limits Rep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (H : Subgroup G) [CompactSpace ↥H]

omit [DiscreteTopology k] in
/-- Two composites of continuous cochain pullback maps agree when the composite group
homomorphisms agree and the composite coefficient morphisms have the same underlying
continuous linear map: `ContinuousCohomology.cochainsMap_comp` on both sides, then
`ContinuousCohomology.cochainsMap_congr`. The cochain-level twin of `map_comp_map_congr`
(`ContinuousRestriction.lean`), stated for arbitrary coefficients for the same reason: at the
concrete coefficients of this file the dependent matching of `cochainsMap_congr`'s coefficient
argument against a composite `(resFunctor ψ).map f ≫ g` unfolds the discrete models and times
out, while on variables it is immediate. -/
theorem cochainsMap_comp_cochainsMap_congr {G₁ G₂ G₃ G₄ : Type u} [Group G₁]
    [TopologicalSpace G₁] [IsTopologicalGroup G₁] [Group G₂] [TopologicalSpace G₂]
    [IsTopologicalGroup G₂] [Group G₃] [TopologicalSpace G₃] [IsTopologicalGroup G₃]
    [Group G₄] [TopologicalSpace G₄] [IsTopologicalGroup G₄]
    {X : TopRep.{u} k G₁} {Y₁ : TopRep.{u} k G₂} {Y₂ : TopRep.{u} k G₃} {Z : TopRep.{u} k G₄}
    {φ₁ : G₂ →ₜ* G₁} {ψ₁ : G₄ →ₜ* G₂} {φ₂ : G₃ →ₜ* G₁} {ψ₂ : G₄ →ₜ* G₃}
    {f₁ : TopRep.res φ₁ X ⟶ Y₁} {g₁ : TopRep.res ψ₁ Y₁ ⟶ Z} {f₂ : TopRep.res φ₂ X ⟶ Y₂}
    {g₂ : TopRep.res ψ₂ Y₂ ⟶ Z} (h : φ₁.comp ψ₁ = φ₂.comp ψ₂)
    (hfg : ((TopRep.resFunctor (ψ₁ : G₄ →* G₂)).map f₁ ≫ g₁).hom.toContinuousLinearMap =
      ((TopRep.resFunctor (ψ₂ : G₄ →* G₃)).map f₂ ≫ g₂).hom.toContinuousLinearMap) :
    cochainsMap φ₁ f₁ ≫ cochainsMap ψ₁ g₁ = cochainsMap φ₂ f₂ ≫ cochainsMap ψ₂ g₂ := by
  rw [← cochainsMap_comp, ← cochainsMap_comp]
  exact cochainsMap_congr h hfg

/-- **The forgotten restriction chain map underlying `continuousRes`.** For a
`G`-representation `B` and a subgroup `H ⊆ G`, this is the forgetful image of the
group-pullback-plus-coefficient chain map
`ContinuousCohomology.cochainsMap (contSubtype H) (continuousCoeffRes B H)` — the very chain map
whose `homologyMap` is `continuousRes B H n`. As a morphism of forgotten
continuous cochain complexes it goes `C^•_cont(G, B) ⟶ C^•_cont(↥H, res B)`.

`@[implicit_reducible]`: a transparent wrapper — `forgetCochainComplex k` applied to one upstream
`cochainsMap`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20) — restriction chain map
@[implicit_reducible]
noncomputable def resForgottenCochainMap (B : Rep.{u} k G) :
    (forgottenContCochainComplex (k := k) (H := G)).obj B ⟶
      (forgottenContCochainComplex (k := k) (H := ↥H)).obj (Rep.res H.subtype B) :=
  (forgetCochainComplex k).map (cochainsMap (contSubtype H) (continuousCoeffRes B H))

omit [CompactSpace G] [CompactSpace ↥H] in
/-- **Naturality of `resForgottenCochainMap` in the coefficient.** A morphism
`f : B ⟶ C` of `G`-representations commutes with the forgotten restriction chain
maps. Reduces (via functoriality of `forgetCochainComplex`) to `cochainsMap_comp` on both
sides and `cochainsMap_congr`: the two composite group homomorphisms are `contSubtype H`, and
the two composite coefficient maps are both `x ↦ f.hom x` (`continuousCoeffRes` is the
identity). -/
-- blueprint.tex foundations:change-compat (Prop. 1.20) — naturality of the restriction chain map
theorem resForgottenCochainMap_naturality {B C : Rep.{u} k G} (f : B ⟶ C) :
    (forgottenContCochainComplex (k := k) (H := G)).map f ≫ resForgottenCochainMap H C =
      resForgottenCochainMap H B ≫
        (forgottenContCochainComplex (k := k) (H := ↥H)).map
          ((Rep.resFunctor.{u} H.subtype).map f) := by
  have key :
      cochainsMap (ContinuousMonoidHom.id G) (discreteModelFunctor.map f) ≫
          cochainsMap (contSubtype H) (continuousCoeffRes C H) =
        cochainsMap (contSubtype H) (continuousCoeffRes B H) ≫
          cochainsMap (ContinuousMonoidHom.id ↥H)
            (discreteModelFunctor.map ((Rep.resFunctor.{u} H.subtype).map f)) := by
    exact cochainsMap_comp_cochainsMap_congr rfl rfl
  exact ((forgetCochainComplex k).map_comp _ _).symm.trans
    ((congrArg (forgetCochainComplex k).map key).trans ((forgetCochainComplex k).map_comp _ _))

/-- **Restriction as a morphism of short exact sequences of cochain complexes.**
For `X : ShortComplex (Rep k G)`, the forgotten group-pullback chain maps
`resForgottenCochainMap` assemble into a morphism from the forgotten cochain SES
over `G` to the one over `↥H` (the `Rep.res H.subtype`-restriction of `X`). The
two commuting squares are `resForgottenCochainMap_naturality` at `X.f`, `X.g`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20) — morphism of cochain SESs
noncomputable def resForgottenCochainsMapShortComplexHom (X : ShortComplex (Rep.{u} k G)) :
    X.map (forgottenContCochainComplex (k := k) (H := G)) ⟶
      (X.map (Rep.resFunctor.{u} H.subtype)).map
        (forgottenContCochainComplex (k := k) (H := ↥H)) where
  τ₁ := resForgottenCochainMap H X.X₁
  τ₂ := resForgottenCochainMap H X.X₂
  τ₃ := resForgottenCochainMap H X.X₃
  comm₁₂ := (resForgottenCochainMap_naturality H X.f).symm
  comm₂₃ := (resForgottenCochainMap_naturality H X.g).symm

omit [CompactSpace G] [CompactSpace ↥H] in
/-- **Coherence: homology of `resForgottenCochainMap` is the forgotten
`continuousRes`.** Via the homology-preservation natural iso
`forgetHomologyNatIso` (packaged as `forgottenContCohomologyObjIso`), the
homology-level image of the restriction chain map agrees with
`forget.map (continuousRes B H n)` conjugated by the bridge isos. -/
-- blueprint.tex foundations:change-compat / profinite-cohom:colim — homology coherence
theorem homologyMap_resForgottenCochainMap (B : Rep.{u} k G) (n : ℕ) :
    HomologicalComplex.homologyMap (resForgottenCochainMap H B) n ≫
        (forgottenContCohomologyObjIso n (Rep.res H.subtype B)).hom =
      (forgottenContCohomologyObjIso n B).hom ≫
        (forgetTopModuleCat k).map (continuousRes B H n) := by
  -- `forgottenContCohomologyObjIso n · = (forgetHomologyNatIso n).app (homogeneousCochains ·)`.
  -- Naturality of `forgetHomologyNatIso` at the underlying `TopModuleCat` chain map
  -- `cochainsMap (contSubtype H) (continuousCoeffRes B H)`, whose `homologyMap` is
  -- `continuousRes B H n`.
  have hnat := (forgetHomologyNatIso (k := k) n).hom.naturality
    (cochainsMap (contSubtype H) (continuousCoeffRes B H))
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at hnat
  rw [forgottenContCohomologyObjIso_hom, forgottenContCohomologyObjIso_hom]
  exact hnat

omit [CompactSpace G] [CompactSpace ↥H] in
/-- **Solved form of the coherence**: the forgotten continuous restriction is the
homology-level restriction chain map conjugated by the forgotten↔continuous bridge
isos.  Term-mode (via `Iso.eq_inv_comp`) so downstream `rw`s replace a clean
`forget.map (continuousRes …)` subterm without abstracting the
`forgottenContCohomologyFunctor.obj ↔ homology` defeq seam into a `rw` motive. -/
-- blueprint.tex foundations:change-compat / profinite-cohom:colim (solved coherence)
theorem forget_continuousRes_eq (B : Rep.{u} k G) (n : ℕ) :
    (forgetTopModuleCat k).map (continuousRes B H n) =
      (forgottenContCohomologyObjIso n B).inv ≫
        HomologicalComplex.homologyMap (resForgottenCochainMap H B) n ≫
        (forgottenContCohomologyObjIso n (Rep.res H.subtype B)).hom :=
  (Iso.eq_inv_comp (forgottenContCohomologyObjIso n B)).mpr
    (homologyMap_resForgottenCochainMap H B n).symm

/-- **Restriction commutes with the connecting map `δ`.** For a short exact
sequence `X : ShortComplex (Rep k G)` with discrete middle term and a subgroup
`H ⊆ G`, the forgotten-cohomology restriction (`homologyMap resForgottenCochainMap`)
commutes with the connecting homomorphism `δ`, the target `δ` being that of the
`Rep.res H.subtype`-restricted short exact sequence. Continuous analogue of
`TateCohomology.res_comm_δ`; the change of group `G → ↥H` is handled by the
morphism of cochain SESs `resForgottenCochainsMapShortComplexHom` and the
snake-lemma naturality of `δ`. -/
-- blueprint.tex foundations:change-compat (Prop. 1.20), clause (1) — continuous res ∘ δ = δ ∘ res
@[reassoc]
theorem continuousForgottenRes_comm_δ {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
    (hX₂ : IsDiscrete X.X₂) (i j : ℕ) (hij : i + 1 = j) :
    δ hX hX₂ i j hij ≫ HomologicalComplex.homologyMap (resForgottenCochainMap H X.X₁) j =
      HomologicalComplex.homologyMap (resForgottenCochainMap H X.X₃) i ≫
        δ (hX.map_of_exact (Rep.resFunctor.{u} H.subtype)) (isDiscrete_res X.X₂ H hX₂) i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    (resForgottenCochainsMapShortComplexHom H X)
    (map_forgottenContCochainComplex_shortExact hX hX₂)
    (map_forgottenContCochainComplex_shortExact (hX.map_of_exact (Rep.resFunctor.{u} H.subtype))
      (isDiscrete_res X.X₂ H hX₂)) i j hij

end ContinuousCohomology
