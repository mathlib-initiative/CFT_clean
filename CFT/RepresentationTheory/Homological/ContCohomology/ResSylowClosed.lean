/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ResSylow

public import CFT.RepresentationTheory.Homological.ContCohomology.MixedTargetColimitReflect


/-!
# `foundations:res-sylow`, profinite non-open Sylow case — the closed-case descent

This module contains the two `foundations:res-sylow` results whose proofs run
through the **mixed (`A^V`) finite-layer colimit infrastructure**
(`MixedLayerRes.lean`, `MixedTargetCocone.lean`, `MixedTargetColimitReflect.lean`).
That infrastructure *imports* `ResSylow.lean` (it builds on the mixed leg
`mixedLayerRes` and the apex square `mixedLayerRes_apex_square` defined there), so
the theorems that *consume* it cannot live in `ResSylow.lean` itself — doing so
would create an import cycle. They therefore live here, downstream of both
`ResSylow.lean` (for the base definitions and the finite-layer conclusion
`layer_conclusion`) and `MixedTargetColimitReflect.lean` (for the colimit witness
`isColimit_mixedTargetCocone`).

* `exists_layer_res_zero_mixed` — the blueprint's literal non-open-case descent
  (`blueprint.tex foundations:res-sylow`, ~lines 1278–1320): from
  `continuousRes x = 0` and a layer representative `ξ₀` at `U₀`, produce a deeper
  open normal `V ≤ U₀` at which the `A^V`-level finite-layer restriction of the
  inflated layer class already vanishes.  The proof runs the filtered-colimit
  equalisation (Steps 1–4) against the MIXED target system
  `{Hⁿ_cont(GₚV/V, A^V)}_V` whose colimit is `Hⁿ_cont(Gₚ, A)`.
* `continuousRes_injOn_primaryComponent_of_isProSylow` — the master theorem: for a
  closed `p`-Sylow `Gₚ`, continuous restriction is injective on the `p`-primary
  component of `Hⁿ_cont(G, A)`.

The `A^{H∩V}`-coefficient `continuousLayerRes`/`coeffChange` descent
(`exists_layer_res_zero`, `ResSylow.lean`) is UNUSABLE in the closed case
(`coeffChange A^V ↪ A^{H∩V}` is non-injective; counterexample in child
`foundations-13-3-4-2-1-3-1-2-3-3`); it remains in `ResSylow.lean` as the
open-case bridge but is deliberately not reused here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TopRep
open ContinuousCohomology TateCohomology

namespace ContinuousCohomology

universe u

section ResSylowClosed

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep.{u} k G) (p : ℕ) [Fact p.Prime]
-- Re-architected replacement of `exists_layer_res_zero` for the closed pro-p Sylow
-- case: yields the blueprint's A^V-coefficient finite-layer vanishing
-- (Hⁿ(G/V,A^V) → Hⁿ(GₚV/V,A^V)) directly, consumable by
-- `res_injOn_primaryComponent_layerImage`. Bypasses the A^{H∩V}-coefficient
-- `continuousLayerRes`, whose coefficient change A^V ↪ A^{H∩V} is non-injective in
-- the closed case (counterexample in foundations-13-3-4-2-1-3-1-2-3-3). Proof deferred.
theorem exists_layer_res_zero_mixed
    (hA : ContinuousCohomology.IsDiscrete A)
    (Gₚ : ClosedSubgroup G) (n : ℕ)
    {x : continuousCohomology n (discreteModel A)}
    {U₀ : OpenNormalSubgroup G}
    {ξ₀ : continuousCohomology n ((relInvariantsFunctor k (U₀ : Subgroup G)).obj (discreteModel A))}
    (hξ : (continuousInf (discreteModel A) n (U₀ : Subgroup G)) ξ₀ = x)
    (hres : (continuousRes A Gₚ.toSubgroup n) x = 0) :
    ∃ (V : OpenNormalSubgroup G) (hV : (V : Subgroup G) ≤ (U₀ : Subgroup G)),
      (TateCohomology.res (Rep.quotientToInvariants A (V : Subgroup G))
          (layerImage Gₚ.toSubgroup V) n).hom
        ((finiteLayerContApexIso A V n).hom
          ((continuousInflationMap (discreteModel A) n hV) ξ₀)) = 0 := by
  -- Length review (PORT_STANDARD rule 7, ~50 lines). Necessary: the blueprint's Steps 1–4
  -- (cocone square, colimit of the mixed system, filtered-colimit equalisation, naturality of the
  -- mixed restriction) each take a few lines, plus the transport of the abstract `TopModuleCat`
  -- colimit to the concrete `ModuleCat` one. A general lemma? The equalisation step is
  -- `Concrete.colimit_rep_eq_zero`, the squares are already lemmas
  -- (`mixedLayerRes_comp_mixedTargetLeg`, `mixedInflationMap_comp_mixedLayerRes`,
  -- `mixedLayerRes_apex_square`); what remains is glue. Strategy is the blueprint's, not circular.
  classical
  -- Step 2: the MIXED (A^V) target inflation cocone is a (filtered) colimit, with
  -- apex `Hⁿ_cont(Gₚ, A)` (child `-2`: `isColimit_mixedTargetCocone`).
  obtain ⟨hcolGₚ⟩ := isColimit_mixedTargetCocone A Gₚ n hA
  set F := mixedLayerTargetSystem A Gₚ n with hF
  set FM := F ⋙ forgetTopModuleCat k with hFM
  set c := mixedTargetCocone A Gₚ n with hc
  -- The mixed layer class `y₀ := mixedLayerRes^{U₀}(ξ₀)` at layer `op U₀` of `F`.
  set y₀ : F.obj (Opposite.op U₀) := (mixedLayerRes A Gₚ U₀ n) ξ₀ with hy₀
  -- Step 1 (cocone-morphism square): `y₀` maps to `res^G_{Gₚ}(x) = 0` in
  -- `Hⁿ_cont(Gₚ, A)` (child `-3`'s per-layer square `mixedLayerRes_comp_mixedTargetLeg`).
  have hz : c.ι.app (Opposite.op U₀) y₀ = 0 := by
    rw [hc, mixedTargetCocone_ι_app, hy₀, ← CategoryTheory.comp_apply,
      mixedLayerRes_comp_mixedTargetLeg, CategoryTheory.comp_apply, hξ, hres]
  have : IsFiltered (OpenNormalSubgroup G)ᵒᵖ := inferInstance
  have : PreservesColimitsOfShape (OpenNormalSubgroup G)ᵒᵖ (forget (ModuleCat.{u} k)) :=
    inferInstance
  -- Transport the abstract `TopModuleCat` colimit to the concrete `ModuleCat` colimit.
  have hModColim : IsColimit (colimit.cocone FM) := colimit.isColimit FM
  have hTop : IsColimit (TopModuleCat.ofCocone (colimit.cocone FM)) :=
    TopModuleCat.isColimit hModColim
  let e := hcolGₚ.coconePointUniqueUpToIso hTop
  have happ := ConcreteCategory.congr_hom
    (hcolGₚ.comp_coconePointUniqueUpToIso_hom hTop (Opposite.op U₀)) y₀
  rw [CategoryTheory.comp_apply, hz, map_zero] at happ
  -- Hence `y₀` maps to `0` in the concrete colimit.
  have hcolzero : colimit.ι FM (Opposite.op U₀) y₀ = 0 := happ.symm
  -- Step 3 (filteredness): a class mapping to `0` in the colimit is killed by a
  -- transition map at some later layer `V ≤ U₀`.
  obtain ⟨W, i, hi⟩ := Concrete.colimit_rep_eq_zero (R := k) FM (Opposite.op U₀) y₀ hcolzero
  refine ⟨W.unop, leOfHom i.unop, ?_⟩
  -- Step 4 (naturality of the mixed restriction): the mixed leg of the inflated
  -- class equals the transition map applied to `y₀`, which is `0` by `hi`.
  have hkey : (mixedLayerRes A Gₚ W.unop n)
      ((continuousInflationMap (discreteModel A) n (leOfHom i.unop)) ξ₀) = 0 := by
    have hnat := ConcreteCategory.congr_hom
      (mixedInflationMap_comp_mixedLayerRes A Gₚ n (leOfHom i.unop)) ξ₀
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hnat
    rw [hnat, ← hy₀]
    exact hi
  -- Transport the mixed vanishing through the apex square `mixedLayerRes_apex_square`
  -- into the `A^V`-level `TateCohomology.res` shape of the goal.
  have hsq := ConcreteCategory.congr_hom (mixedLayerRes_apex_square A Gₚ W.unop n)
    ((continuousInflationMap (discreteModel A) n (leOfHom i.unop)) ξ₀)
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hsq
  rw [← hsq]
  -- The forgetful `TopModuleCat → ModuleCat` map underlies the same function, so the
  -- mixed vanishing `hkey` transports through it definitionally.
  have hfor : (forgetTopModuleCat k).map (mixedLayerRes A Gₚ W.unop n)
      ((continuousInflationMap (discreteModel A) n (leOfHom i.unop)) ξ₀) = 0 := hkey
  rw [hfor, map_zero]
/-- **`foundations:res-sylow`, profinite non-open case — restriction is injective
on the `p`-part.** For a profinite group `G`, a discrete `G`-module `A`, a prime
`p`, a degree `n ≥ 1`, and a *closed* (not necessarily open) `p`-Sylow subgroup
`Gₚ` of `G` (`IsProSylow p Gₚ`), the continuous restriction
`res : Hⁿ_cont(G, A) → Hⁿ_cont(Gₚ, A)` is injective on the `p`-primary component
`Hⁿ_cont(G, A)(p)`.

The apex is continuous cohomology `continuousCohomology n
(discreteModel A)` (see the module docstring for why the abstract
`groupCohomology` apex would state a false proposition here), and the map is the
continuous restriction `continuousRes`. The proof (colimit reduction to a finite
layer plus the open/finite case) is deferred to `foundations-13-3-4-2`. -/
-- blueprint.tex foundations:res-sylow (Prop)
theorem continuousRes_injOn_primaryComponent_of_isProSylow
    (hA : ContinuousCohomology.IsDiscrete A)
    (Gₚ : ClosedSubgroup G) (hGp : TateCohomology.IsProSylow p Gₚ) (n : ℕ) (hn : 1 ≤ n) :
    ∀ x ∈ AddCommGroup.primaryComponent
        (continuousCohomology n (discreteModel A)) p,
      (continuousRes A Gₚ.toSubgroup n) x = 0 → x = 0 := by
  intro x hx hres
  -- (A) represent `x` by a `p`-primary class `ξ₀` at a finite layer `U₀`.
  obtain ⟨U₀, ξ₀, hξ₀, hξ⟩ := exists_layer_repr_of_primaryComponent A p hA n hx
  -- (B) descend the vanishing of `res x` to a finite layer `V ≤ U₀`.
  obtain ⟨V, hV, hlayer⟩ := exists_layer_res_zero_mixed A hA Gₚ n hξ hres
  -- (C) the finite/open Sylow case forces the layer class — hence `x` — to vanish.
  have hzero := layer_conclusion A p hA Gₚ hGp n hn hξ₀ hV hlayer
  rw [hξ] at hzero
  exact hzero

end ResSylowClosed

end ContinuousCohomology
