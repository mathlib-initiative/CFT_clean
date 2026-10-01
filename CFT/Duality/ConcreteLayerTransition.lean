/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.DeflationLayerPreservation

/-!
# Duality — the concrete layer deflation transition on `Zⁱ/Bⁱ` (`i ≤ 0`)

This module assembles the final deliverable of `dual-3-2-2-2-1-2`: the concrete
deflation transition

`concreteLayerTransition A C hVU i (hi : i ≤ 0) :
  finiteLayerQuot A C V i → finiteLayerQuot A C U i`

on the concrete finite-layer subquotient model `finiteLayerQuot = Zⁱ/Bⁱ`
(`CFT/Duality/FiniteLayerCompact.lean`), defined per-degree:

* **`i ≤ -1`** (`i = -(n+1)`): the `Submodule.mapQ` induced by the corestricted
  cocycle map `deflNegCyclesMap A C hVU n : Zⁱ_V → Zⁱ_U`
  (`(deflNegTermMap A C hVU n).hom` restricted along `deflNegTermMap_mapsTo_cycles`),
  well defined on the quotient by the coboundary preservation
  `deflNegTermMap_mapsTo_boundaries` (both `dual-3-2-2-2-1-2-1`, in
  `CFT/Duality/DeflationLayerPreservation.lean`).  Since `finiteLayerQuot`
  unfolds to `↥(finiteLayerCycles) ⧸ finiteLayerBoundaries`
  (`ShortComplex.moduleCatLeftHomologyData.H`), `Submodule.mapQ` acts on exactly
  that quotient.
* **`i = 0`**: `deflationTateZeroConcrete A C hVU` (`dual-3-2-2-2-1-2-2`), the
  identity-on-`Hom^G` invariants map descended to `Z⁰/B⁰`.

This is the *genuine* `mapQ` / identity-on-`A^G` deflation, NOT a conjugate of
the abstract `tateProfiniteTransition`, so `dual-3-2-2-2-2` can prove continuity
via `QuotientAddGroup.continuous_map` + `hlc.continuous_sigmaMap`.

Faithful to blueprint `profinite-cohom:deflation`.
-/

open CategoryTheory CFT.ProfiniteCohomology

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  {V U : OpenNormalSubgroup G}
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

-- blueprint.tex profinite-cohom:deflation (concrete layer deflation transition on Zⁱ/Bⁱ, i ≤ 0)
/-- **The concrete layer deflation transition on `Zⁱ/Bⁱ`** (`dual-3-2-2-2-1-2`,
blueprint.tex `profinite-cohom:deflation`).  For `i ≤ 0` it is:

* `i = -(n+1) ≤ -1`: `Submodule.mapQ` of the corestricted cocycle map
  `deflNegCyclesMap A C hVU n`, well defined by `deflNegTermMap_mapsTo_boundaries`;
* `i = 0`: `deflationTateZeroConcrete A C hVU`.

The genuine per-degree `mapQ`/identity-on-`A^G` deflation, consumed by
`dual-3-2-2-2-2` for the continuity proof. -/
noncomputable def concreteLayerTransition (i : ℤ) (hi : i ≤ 0) :
    finiteLayerQuot A C V i → finiteLayerQuot A C U i :=
  match i, hi with
  | Int.ofNat 0, _ => deflationTateZeroConcrete A C hVU
  | Int.ofNat (n + 1), hi => by simp only [Int.ofNat_eq_natCast] at hi; omega
  | Int.negSucc n, _ => by
      rw [Int.negSucc_eq]
      letI : Module ℤ ↑(finiteLayerCycles A C V (-(n + 1 : ℤ))) :=
        (finiteLayerCycles A C V (-(n + 1 : ℤ))).module
      letI : Module ℤ ↑(finiteLayerCycles A C U (-(n + 1 : ℤ))) :=
        (finiteLayerCycles A C U (-(n + 1 : ℤ))).module
      exact ⇑(Submodule.mapQ (finiteLayerBoundaries A C V (-(n + 1 : ℤ)))
        (finiteLayerBoundaries A C U (-(n + 1 : ℤ))) (deflNegCyclesMap A C hVU n)
        (fun y hy => deflNegTermMap_mapsTo_boundaries A C hVU n y hy))

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- The degree-`0` branch of `concreteLayerTransition`: at `i = 0` it is
`deflationTateZeroConcrete` (the API consumers rewrite with instead of unfolding the
`match`). -/
theorem concreteLayerTransition_zero (hi : (0 : ℤ) ≤ 0) :
    concreteLayerTransition A C hVU 0 hi = deflationTateZeroConcrete A C hVU :=
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- The `Int.negSucc` branch of `concreteLayerTransition`: at `i = -(n+1)` it is
`Submodule.mapQ deflNegCyclesMap` (the API consumers rewrite with instead of unfolding the
`match`). -/
theorem concreteLayerTransition_neg_succ (n : ℕ) (hi : (-(n + 1 : ℤ)) ≤ 0) :
    letI : Module ℤ ↑(finiteLayerCycles A C V (-(n + 1 : ℤ))) :=
      (finiteLayerCycles A C V (-(n + 1 : ℤ))).module
    letI : Module ℤ ↑(finiteLayerCycles A C U (-(n + 1 : ℤ))) :=
      (finiteLayerCycles A C U (-(n + 1 : ℤ))).module
    concreteLayerTransition A C hVU (-(n + 1 : ℤ)) hi
      = ⇑(Submodule.mapQ (finiteLayerBoundaries A C V (-(n + 1 : ℤ)))
          (finiteLayerBoundaries A C U (-(n + 1 : ℤ))) (deflNegCyclesMap A C hVU n)
          (fun y hy => deflNegTermMap_mapsTo_boundaries A C hVU n y hy)) :=
  rfl

section HomologyMap

open ShortComplex

set_option backward.isDefEq.respectTransparency false in
/-- **The concrete `Zⁱ/Bⁱ` description of `ShortComplex.homologyMap`** for a
morphism `γ` of module short complexes.  Local copy of the helper
`moduleCatHomologyIso_hom_homologyMap_mkQ'`
(`CFT/ClassFormations/RestrictedDeflationNeg.lean`), re-derived here because that
file is not imported by the duality tower.  It states that transporting a cocycle
class `mk z` back through `moduleCatHomologyIso.inv`, applying `homologyMap γ`, and
re-identifying via `moduleCatHomologyIso.hom` yields the class of `γ.τ₂` on
cocycles. -/
-- blueprint.tex profinite-cohom:deflation (i) (concrete Zⁱ/Bⁱ description of homologyMap)
private lemma moduleCatHomologyIso_hom_homologyMap_mkQ'
    {S S' : ShortComplex (ModuleCat ℤ)} [S.HasHomology] [S'.HasHomology]
    (γ : S ⟶ S') (z : LinearMap.ker S.g.hom)
    (hz : γ.τ₂.hom z.val ∈ LinearMap.ker S'.g.hom) :
    S'.moduleCatHomologyIso.hom.hom
        ((ShortComplex.homologyMap γ).hom
          (S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom z)))
      = S'.moduleCatLeftHomologyData.π.hom
          (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
  have hcyceq : (ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)
      = S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
    apply (ModuleCat.mono_iff_injective S'.iCycles).1 inferInstance
    rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
    rfl
  have hBrel : S.moduleCatHomologyIso.inv.hom (S.moduleCatLeftHomologyData.π.hom z)
      = S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z) := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_π]
  have hnat : (ShortComplex.homologyMap γ).hom
        (S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z))
      = S'.homologyπ.hom ((ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ShortComplex.homologyπ_naturality,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  have hDrel : S'.homologyπ.hom
        (S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom))
      = S'.moduleCatHomologyIso.inv.hom
          (S'.moduleCatLeftHomologyData.π.hom
            (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom)) := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_π]
  rw [hBrel, hnat, hcyceq, hDrel, ← ModuleCat.comp_apply, Iso.inv_hom_id,
    ModuleCat.id_apply]

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
set_option backward.isDefEq.respectTransparency false in
/-- **Homology map of `deflNegSc` transported by `moduleCatHomologyIso`**
(`dual-3-2-2-2-1-3-3-1-2`).  For `i = -(n+1)`, `NeZero n`, the homology map induced
by `deflNegSc A C hVU n`, transported by `finiteLayerHomologyEquiv`
(`= ShortComplex.moduleCatHomologyIso.hom`), is exactly the `Int.negSucc` branch of
`concreteLayerTransition A C hVU i hi` (`= Submodule.mapQ deflNegCyclesMap`).  This
is the generic `moduleCatHomologyIso` naturality fact: every homology class is
`moduleCatHomologyIso.inv (mk z)` for a cocycle `z`, on which
`moduleCatHomologyIso_hom_homologyMap_mkQ'` computes `homologyMap` as the class of
`deflNegSc.τ₂ = deflNegTermMap n` on cocycles, i.e. `mapQ deflNegCyclesMap`. -/
-- blueprint.tex profinite-cohom:deflation (homology map of deflNegSc, i ≤ -2)
theorem finiteLayerHomologyEquiv_homologyMap_deflNegSc (n : ℕ) [NeZero n]
    (hi : (-(n + 1 : ℤ)) ≤ 0) :
    (fun x => finiteLayerHomologyEquiv A C U (-(n + 1 : ℤ))
        (ShortComplex.homologyMap (deflNegSc A C hVU n) x))
      = (fun x => concreteLayerTransition A C hVU (-(n + 1 : ℤ)) hi
          (finiteLayerHomologyEquiv A C V (-(n + 1 : ℤ)) x)) := by
  funext x
  -- `finiteLayerHomologyEquiv _ = moduleCatHomologyIso _ .hom` (as functions).
  rw [finiteLayerHomologyEquiv_apply, finiteLayerHomologyEquiv_apply]
  -- Write the image class `moduleCatHomologyIso.hom x` as `π z = mkQ z` for a cocycle `z`
  -- (naming the boundary submodule explicitly keeps the `ℤ`-module instance `.module`).
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective
      (finiteLayerSc A C V (-(n + 1 : ℤ))).moduleCatLeftHomologyData.π).1 inferInstance
    ((ShortComplex.moduleCatHomologyIso (finiteLayerSc A C V (-(n + 1 : ℤ)))).hom.hom x)
  -- Recover `x = moduleCatHomologyIso.inv (π z)`.
  have hxinv : x = (ShortComplex.moduleCatHomologyIso
      (finiteLayerSc A C V (-(n + 1 : ℤ)))).inv.hom
      ((finiteLayerSc A C V (-(n + 1 : ℤ))).moduleCatLeftHomologyData.π.hom z) := by
    rw [hz, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  have hτ₂ : (deflNegSc A C hVU n).τ₂.hom z.val
      ∈ LinearMap.ker (finiteLayerSc A C U (-(n + 1 : ℤ))).g.hom := by
    rw [deflNegSc_τ₂]
    exact Submodule.mem_comap.mp (deflNegTermMap_mapsTo_cycles A C hVU n z.property)
  rw [← hz, hxinv,
    moduleCatHomologyIso_hom_homologyMap_mkQ' (deflNegSc A C hVU n) z hτ₂]
  -- The `Int.negSucc` branch of `concreteLayerTransition` is `mapQ deflNegCyclesMap`
  -- (defeq, since `-(↑n+1) ≡ Int.negSucc n`), so on `π z = mk z` it is
  -- `π (deflNegCyclesMap z)`; identify with `π ⟨deflNegSc.τ₂ z.val, _⟩`.
  rw [concreteLayerTransition_neg_succ]
  change (finiteLayerSc A C U (-(n + 1 : ℤ))).moduleCatLeftHomologyData.π.hom
        (⟨(deflNegSc A C hVU n).τ₂.hom z.val, hτ₂⟩ :
          LinearMap.ker (finiteLayerSc A C U (-(n + 1 : ℤ))).g.hom)
      = (finiteLayerSc A C U (-(n + 1 : ℤ))).moduleCatLeftHomologyData.π.hom
          (deflNegCyclesMap A C hVU n z)
  -- `deflNegSc.τ₂ = deflNegTermMap n` (`deflNegSc_τ₂`), so `⟨deflNegSc.τ₂ z.val, _⟩`
  -- and `deflNegCyclesMap n z = ⟨deflNegTermMap n z.val, _⟩` are the same cocycle.
  have hval : (⟨(deflNegSc A C hVU n).τ₂.hom z.val, hτ₂⟩ :
        LinearMap.ker (finiteLayerSc A C U (-(n + 1 : ℤ))).g.hom)
      = deflNegCyclesMap A C hVU n z := by
    apply Subtype.ext
    rw [deflNegCyclesMap_apply_coe, ← deflNegSc_τ₂]
    rfl
  rw [hval]

end HomologyMap

end CFT.Duality
