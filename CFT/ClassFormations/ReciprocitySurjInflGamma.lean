/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.ReciprocityInflGamma
import CFT.ClassFormations.FiniteNakayamaTatePontryaginNat

/-!
# fm-canonical degree-2 inflation compatibility for `tateSurjInflation` (shape A)

Task `class-formations-8-…-3-3-3-2-1-1` (re-scoped): the honest fm-canonical
transport of the already-proved `reciprocityLayer_inflGammaRel` /
`inflationMap_fundamentalClassLayer` (`cf:inv-map`(ii)) from the `tateInf2` /
`Foundations.inf` presentation to the `tateSurjInflation` presentation.

## Why the "A^U-target composite form"

For the natural surjection `π : G/U ↠ G/K` (`QuotientGroup.map U K id`),
`tateSurjInflation π (Rep.quotientToInvariants A K) 2` is **pure change-of-group inflation**: by
its type it lands in `Ĥ²(G/U, Rep.res π (Rep.quotientToInvariants A K))`, i.e. `A^K` viewed over
`G/U` with the *identity* coefficient inclusion (confirmed by
`tateSurjInflation_eq_infFactor`, whose middle object is
`Foundations.inf (Rep.res π (Rep.quotientToInvariants A K)) π.ker`).  This is a **different**
`Foundations.inf` instance from the one `reciprocityLayer_inflGammaRel` handles
(that one is `Foundations.inf (Rep.quotientToInvariants A U) Δ`, coefficient `A^U` over `G/U`),
so the literal target of the original task (a `#ker`-divisibility statement of
`inf(γ_K)` inside `Ĥ²(G/U, A^K)`) is **not** a transport of the reciprocity
layer identity and, moreover, is not even canonical (`Rep.res π (Rep.quotientToInvariants A K)`
is not a class module for `G/U`, so it carries no fundamental class).

The honest, faithful, and genuinely-transportable content is obtained by
**post-composing with the coefficient inclusion** `fixedIncl : A^K ↪ A^U`
(`CFT.ProfiniteCohomology.fixedIncl`), whose source `Rep.res π (Rep.quotientToInvariants A K)`
matches the output of `tateSurjInflation`.  Then
`incl_* ∘ (pure inflation of A^K)` is exactly the genuine class-formation
inflation `Ĥ²(G/K, A^K) → Ĥ²(G/U, A^U)` carrying the `#Δ = [K:U]` factor via
axiom II, which `reciprocityLayer_inflGammaRel` / `inflationMap_fundamentalClassLayer`
already prove.

## Deliverable

* `tateSurjInflation_fixedIncl_inflGammaRel` — for `fm : FormationModule A`
  (profinite `G`), open normal `U ≤ K`, with `π = QuotientGroup.map U K id`,
    `incl_* ((tateSurjInflation π (Rep.quotientToInvariants A K) 2).hom γ_K) = (#ker π) • γ_U`,
  where `incl_* = (tateCohomologyFunctor 2).map (fixedIncl (U ≤ K))`,
  `γ_K = tateClassOfCocycle (Rep.quotientToInvariants A K) (fundamentalCocycleLayer fm K)`, and
  `γ_U = tateClassOfCocycle (Rep.quotientToInvariants A U) (fundamentalCocycleLayer fm U)`.
-/

open CategoryTheory Rep groupCohomology
open CFT.ProfiniteCohomology (fixedIncl)
open CFT.TateNakayama (tateClassOfCocycle)
open CFT.Foundations

namespace CFT.ClassFormations

-- Route P (p15-finite-refactor-8-2): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
private noncomputable local instance instFintypeOfFiniteRSIG (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A : Rep ℤ G}

/-- The natural surjection `π : G/U ↠ G/K` for `U ≤ K` (`hUK : U ⟶ K`), namely
`QuotientGroup.map U K id`.  This is the same underlying map as
`reciprocityQuotientEquiv U K hUK ∘ mk' (reciprocityDelta U K)`
(`reciprocityQuotientEquiv_comp_mk'`) and, at the finite level, the surjection
presented by `tateSurjInflation`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — the surjection G/U ↠ G/K
noncomputable abbrev reciprocitySurj (U K : OpenNormalSubgroup G) (hUK : U ⟶ K) :
    (G ⧸ U.toSubgroup) →* (G ⧸ K.toSubgroup) :=
  QuotientGroup.map U.toSubgroup K.toSubgroup (MonoidHom.id G)
    (reciprocity_le_toSubgroup U K hUK)

omit [TotallyDisconnectedSpace G] in
-- BUMP: A.1 (`respectTransparency.types`): `(functor ℤ (G ⧸ U) 2).map (fixedIncl …)` carrier
-- seam under `implicit` transparency.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Map-level inflation transport bridge.**  The pure change-of-group inflation
`tateSurjInflation π (A^K) 2` (for `π = QuotientGroup.map U K id`), post-composed
with the coefficient inclusion `incl_* = (tateCohomologyFunctor 2).map (fixedIncl h)`,
equals — under the positive-range comparison isos `tateCohomologyIsoGroupCohomology`
on both ends — the genuine finite-layer inflation
`CFT.ProfiniteCohomology.inflationMap h 2 : H²(G/K, A^K) → H²(G/U, A^U)`.

Both sides are, on ordinary group cohomology, the single map
`groupCohomology.map π (fixedIncl h) 2`.  `tateSurjInflation` factors (by its
definition) as `isoGC(A^K).hom ≫ map π (𝟙 (res π A^K)) 2 ≫ isoGC(res π A^K).inv`;
`incl_*` intertwines with `(groupCohomology.functor _ 2).map (fixedIncl h)`
through the comparison iso (naturality
`tateCohomologyFunctor_map_comp_isoGroupCohomology`); and
`map π (𝟙) 2 ≫ (functor).map (fixedIncl h) = map π (fixedIncl h) 2 = inflationMap h 2`
(`map_comp` / `functor_map`). -/
-- blueprint.tex profinite-cohom:colim / foundations:inf-res — tateSurjInflation ↔ inflationMap
theorem tateSurjInflation_fixedIncl_map
    (U K : OpenNormalSubgroup G) (hUK : U ⟶ K)
    [Finite (G ⧸ U.toSubgroup)] [Finite (G ⧸ K.toSubgroup)] :
    tateSurjInflation (reciprocitySurj U K hUK) (Rep.quotientToInvariants A K.toSubgroup) 2
        (by norm_num) ≫
        (tateCohomologyFunctor 2).map
          (fixedIncl (reciprocity_le_toSubgroup U K hUK))
      = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A K.toSubgroup) 2).hom ≫
          CFT.ProfiniteCohomology.inflationMap (reciprocity_le_toSubgroup U K hUK) 2 ≫
          (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A U.toSubgroup) 2).inv := by
  have hN := tateCohomologyFunctor_map_comp_isoGroupCohomology
    (A := Rep.res (reciprocitySurj U K hUK) (Rep.quotientToInvariants A K.toSubgroup))
    (B := Rep.quotientToInvariants A U.toSubgroup)
    (fixedIncl (reciprocity_le_toSubgroup U K hUK)) 2
  have hdef :
      tateSurjInflation (reciprocitySurj U K hUK) (Rep.quotientToInvariants A K.toSubgroup) 2
        (by norm_num)
      = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A K.toSubgroup) 2).hom
          ≫ groupCohomology.map (reciprocitySurj U K hUK)
              (𝟙 (Rep.res (reciprocitySurj U K hUK) (Rep.quotientToInvariants A K.toSubgroup))) 2
          ≫ (tateCohomologyIsoGroupCohomology
              (Rep.res (reciprocitySurj U K hUK)
                (Rep.quotientToInvariants A K.toSubgroup)) 2).inv := by
    rw [tateSurjInflation]
    simp only [Int.reduceToNat, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hF : groupCohomology.map (reciprocitySurj U K hUK)
              (𝟙 (Rep.res (reciprocitySurj U K hUK) (Rep.quotientToInvariants A K.toSubgroup))) 2
          ≫ (groupCohomology.functor ℤ (G ⧸ U.toSubgroup) 2).map
              (fixedIncl (reciprocity_le_toSubgroup U K hUK))
        = CFT.ProfiniteCohomology.inflationMap
            (reciprocity_le_toSubgroup U K hUK) 2 := by
    change groupCohomology.map (reciprocitySurj U K hUK)
            (𝟙 (Rep.res (reciprocitySurj U K hUK) (Rep.quotientToInvariants A K.toSubgroup))) 2
          ≫ groupCohomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (fixedIncl (reciprocity_le_toSubgroup U K hUK)) 2
        = CFT.ProfiniteCohomology.inflationMap (reciprocity_le_toSubgroup U K hUK) 2
    rw [← groupCohomology.map_comp, CFT.ProfiniteCohomology.inflationMap]
    exact groupCohomology.map_congr (by ext x; rfl) (by rfl) 2
  have hincl : (tateCohomologyFunctor 2).map
        (fixedIncl (reciprocity_le_toSubgroup U K hUK))
      = ((tateCohomologyIsoGroupCohomology
            (Rep.res (reciprocitySurj U K hUK) (Rep.quotientToInvariants A K.toSubgroup)) 2).hom
          ≫ (groupCohomology.functor ℤ (G ⧸ U.toSubgroup) 2).map
              (fixedIncl (reciprocity_le_toSubgroup U K hUK)))
          ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A U.toSubgroup) 2).inv :=
    (Iso.eq_comp_inv _).2 hN
  rw [hdef, Category.assoc, Category.assoc, hincl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hF]
  rfl

omit [TotallyDisconnectedSpace G] in
-- BUMP: A.1 (`respectTransparency.types`): `reciprocityDelta U K ≡ (QuotientGroup.map …).ker` seam.
set_option backward.isDefEq.respectTransparency.types false in
/-- **fm-canonical degree-2 inflation compatibility for `tateSurjInflation`**
(shape A: `A^U`-target composite form).  Post-composed with the coefficient
inclusion `fixedIncl : A^K ↪ A^U`, the pure change-of-group inflation
`tateSurjInflation π (Rep.quotientToInvariants A K) 2` (for `π = QuotientGroup.map U K id`)
carries
the canonical `fundamentalCocycleLayer`-normalized fundamental class of `A^K` over
`G/K` to `(#ker π) • ` the canonical fundamental class of `A^U` over `G/U`.

This is the honest transport of `reciprocityLayer_inflGammaRel` /
`inflationMap_fundamentalClassLayer` (`cf:inv-map`(ii), `inf(γ_K) = [K:U]·γ_U`,
`#ker π = [K:U]`) into the `tateSurjInflation` presentation, via
`tateSurjInflation_fixedIncl_map`. -/
-- blueprint.tex eq:finrec-infl-gamma / cf:inv-map(ii) — tateSurjInflation form
theorem tateSurjInflation_fixedIncl_inflGammaRel (fm : FormationModule A)
    (U K : OpenNormalSubgroup G) (hUK : U ⟶ K)
    [Finite (G ⧸ U.toSubgroup)] [Finite (G ⧸ K.toSubgroup)] :
    ((tateCohomologyFunctor 2).map
          (fixedIncl (reciprocity_le_toSubgroup U K hUK))).hom
        ((tateSurjInflation (reciprocitySurj U K hUK) (Rep.quotientToInvariants A K.toSubgroup) 2
              (by norm_num)).hom
          (tateClassOfCocycle (Rep.quotientToInvariants A K.toSubgroup)
            (fundamentalCocycleLayer fm K.toOpenSubgroup)))
      = (Nat.card ↥(reciprocitySurj U K hUK).ker)
          • tateClassOfCocycle (Rep.quotientToInvariants A U.toSubgroup)
              (fundamentalCocycleLayer fm U.toOpenSubgroup) := by
  classical
  have : Fintype ((G ⧸ U.toSubgroup) ⧸ reciprocityDelta U K) := Fintype.ofFinite _
  set γcK := tateClassOfCocycle (Rep.quotientToInvariants A K.toSubgroup)
    (fundamentalCocycleLayer fm K.toOpenSubgroup) with hγcK
  have hker : (reciprocitySurj U K hUK).ker = reciprocityDelta U K := by
    rw [reciprocitySurj, QuotientGroup.ker_map]
    simp only [Subgroup.comap_id, reciprocityDelta]
  have hcard : Nat.card ↥(reciprocitySurj U K hUK).ker
      = Nat.card ↥(reciprocityDelta U K) := by rw [hker]
  have happ := congrArg
    (fun m : tateCohomology (Rep.quotientToInvariants A K.toSubgroup) 2 ⟶
          tateCohomology (Rep.quotientToInvariants A U.toSubgroup) 2 => m.hom γcK)
    (tateSurjInflation_fixedIncl_map (A := A) U K hUK)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  have hγhom :
      (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A K.toSubgroup) 2).hom.hom γcK
        = fundamentalClassLayer fm K.toOpenSubgroup := by
    rw [hγcK, tateClassOfCocycle, fundamentalCocycleLayer_H2π fm K.toOpenSubgroup]
    simp
  rw [hγhom] at happ
  have hgamma := reciprocityLayer_inflGammaRel fm U K hUK
  rw [CFT.FiniteReciprocity.InflGammaRel,
    reciprocityLayer_tateInf2_eq_inflation fm U K hUK] at hgamma
  rw [happ, hgamma, hcard]

end CFT.ClassFormations
