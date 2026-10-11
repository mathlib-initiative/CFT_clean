/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.Axioms

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.PrimeToOrderVanishing


/-!
# Cofinal continuous `H¹(W, res C) = 0` for a formation module `C`

`\label{cf:tate-les-lc-surj}` — the pure **coefficient-module** cofinal
continuous `H¹`-vanishing that underlies the dual `hH1` datum of the
class-formation Tate LES surjectivity.

For a discrete formation module `C` over a profinite group `G`, the *continuous*
degree-1 cohomology of the restricted module `Rep.res W.subtype C` vanishes at
**every** open normal `W` (so the cofinal `∃ W ≤ W₀` is trivially witnessed by
`W = W₀`):

  `IsZero (continuousCohomology 1`
  `  (discreteModel (Rep.res (W : Subgroup G).subtype C)))`.

## Why this is the right (provable) spelling

The prerequisite `dual-5-3-1-1-6-1-1-2-contepi` re-spelled the `hH1` datum from
**abstract** `groupCohomology (Rep.res W.subtype C) 1` (which, for infinite open
`W`, is strictly stronger and generally false — no abstract↔continuous bridge
exists for the infinite profinite `↥W`) to the **continuous** cohomology used
here.  The continuous apex is the filtered colimit of the *finite* layers
`Ĥ¹(↥W/V, (res C)^V)` (`isColimit_finiteLayerCocone_res`,
`profinite-cohom:colim`), each of which vanishes by formation axiom (I)
(`FormationModule.h1_trivial`).  This is the intended Hilbert-90 content of
`cf:tate-les-lc-surj`.

## Proof route

* `↥(W : Subgroup G)` is a closed (open) subgroup of the profinite `G`, hence
  profinite; `isDiscrete_res` gives `res C` discrete.
* `isColimit_finiteLayerCocone_res` exhibits the continuous apex as the filtered
  colimit over `V : OpenNormalSubgroup ↥W` of the finite layers
  `H¹_cont(↥W/V, (res C)^V)`.
* `isZero_of_isColimit` (`PrimeToOrderVanishing.lean`): each finite layer reduces
  — via the finite-layer agreement `layerContAgreementIso`, since `↥W/V`
  is finite discrete — to
  `groupCohomology (Rep.quotientToInvariants (res C) (V : Subgroup ↥W)) 1`, which
  equals `layerCohH1 C W V'` for the image open subgroup
  `V' := (V : Subgroup ↥W).map W.subtype ≤ W`, vanishing by `fmC.h1_trivial`.

-- blueprint.tex cf:axioms (I) / cf:tate-les-lc-surj (cofinal continuous H¹(W, res C) = 0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation
open ContinuousCohomology

namespace ClassFieldTheory

universe u

/-- **Transport of `H¹`-vanishing along a subgroup equality.** For a fixed module
`M : Rep ℤ H` and two propositionally-equal normal subgroups `V₁ = V₂`, the fixed
representations `Rep.quotientToInvariants M V₁` and `Rep.quotientToInvariants M V₂` have
identical (proof-irrelevant) data, so `H¹`-vanishing transfers.  Used to match a colimit
finite-layer group `H¹(↥W/V)` to the class-formation layer group `layerCohH1 C W V'`. -/
theorem isZero_groupCohomology_fixedRep_congr {H : Type} [Group H]
    (M : Rep ℤ H) {V₁ V₂ : Subgroup H} [V₁.Normal] [V₂.Normal]
    (h : V₁ = V₂) (n : ℕ) :
    IsZero (groupCohomology (Rep.quotientToInvariants M V₁) n) →
      IsZero (groupCohomology (Rep.quotientToInvariants M V₂) n) := by
  subst h; exact fun hz => hz

variable {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Finite-layer vanishing from formation axiom (I).** For a discrete formation
module `C`, an open normal `W ◁ G`, and any open normal `V ◁ ↥W`, the finite-layer
group cohomology `H¹(↥W/V, (res C)^V) = groupCohomology (Rep.quotientToInvariants (res C) V) 1`
vanishes.  This matches the class-formation layer group `layerCohH1 C W V'` for the
image open subgroup `V' := (V : Subgroup ↥W).map W.subtype ≤ W`, which vanishes by
`FormationModule.h1_trivial` (axiom (I)). -/
-- blueprint.tex cf:axioms (I) (Ĥ¹(U/V, C^V) = 0 for the image layer V' of V ◁ ↥W)
theorem isZero_groupCohomology_fixedRep_res_of_h1trivial
    (C : Rep ℤ G) (fmC : FormationModule C)
    (W : OpenNormalSubgroup G) (V : OpenNormalSubgroup ↥(W : Subgroup G)) :
    IsZero (groupCohomology (Rep.quotientToInvariants (Rep.res (W : Subgroup G).subtype C)
      (V : Subgroup ↥(W : Subgroup G))) 1) := by
  -- The image of `V ◁ ↥W` under the (open) inclusion `↥W ↪ G`, as an open subgroup of `G`.
  have hWopen : IsOpen ((W : Subgroup G) : Set G) := W.toOpenSubgroup.isOpen'
  have hVopen : IsOpen ((V : Subgroup ↥(W : Subgroup G)) : Set ↥(W : Subgroup G)) :=
    V.toOpenSubgroup.isOpen'
  have hV''open : IsOpen (((V : Subgroup ↥(W : Subgroup G)).map (W : Subgroup G).subtype :
      Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    exact hWopen.isOpenMap_subtype_val _ hVopen
  let V'' : OpenSubgroup G :=
    ⟨(V : Subgroup ↥(W : Subgroup G)).map (W : Subgroup G).subtype, hV''open⟩
  -- `subgroupOf` round-trip: `(V.map W.subtype).comap W.subtype = V` (subtype injective).
  have hsub : ((V'' : Subgroup G)).subgroupOf (W : Subgroup G)
      = (V : Subgroup ↥(W : Subgroup G)) :=
    Subgroup.comap_map_eq_self_of_injective (W : Subgroup G).subtype_injective _
  have hVU : (V'' : Subgroup G) ≤ (W.toOpenSubgroup : Subgroup G) :=
    Subgroup.map_subtype_le _
  -- The layer index `V''/W`-normality, transported from `V ◁ ↥W` along `hsub`.
  have hVnorm : (((V'' : Subgroup G)).subgroupOf (W : Subgroup G)).Normal :=
    hsub ▸ V.isNormal'
  -- Formation axiom (I) at the image layer `V'' ◁ W`, read as `H¹(↥W/(V''∩↥W), (res C)^…)`.
  have key : IsZero (groupCohomology (Rep.quotientToInvariants (Rep.res (W : Subgroup G).subtype C)
      (((V'' : Subgroup G)).subgroupOf (W : Subgroup G))) 1) :=
    fmC.h1_trivial W.toOpenSubgroup V'' hVU
  exact isZero_groupCohomology_fixedRep_congr (Rep.res (W : Subgroup G).subtype C) hsub 1 key

-- blueprint.tex cf:axioms (I) / cf:tate-les-lc-surj (continuous H¹(W, res C) = 0 at each W)
/-- **Continuous `H¹(W, res C) = 0` at a single open normal `W`.**  The direct
(non-existential) form of `cofinalH1Zero_res_ofFormation`: the continuous
degree-1 cohomology of `Rep.res W.subtype C` vanishes at *every* open normal `W`.
Extracted so the free-summand assembly (`dual-5-3-1-1-6-1-1-2-3-2-3`) can consume
vanishing at a *specific* `W` (each copy of a biproduct), not merely an
existential witness. -/
theorem isZero_continuousCohomology_res_ofFormation
    (C : Rep ℤ G) (fmC : FormationModule C)
    (hCd : ContinuousCohomology.IsDiscrete C)
    (W : OpenNormalSubgroup G) :
    IsZero (continuousCohomology 1
      (discreteModel (Rep.res (W : Subgroup G).subtype C))) := by
  -- The continuous apex is the filtered colimit of the finite layers.
  obtain ⟨hc⟩ := isColimit_finiteLayerCocone_res (A := C) (H := (W : Subgroup G))
    W.toOpenSubgroup.isClosed hCd 1
  refine isZero_of_isColimit hc (fun V => ?_)
  -- `V : (OpenNormalSubgroup ↥W)ᵒᵖ`; the layer object is the continuous cohomology of the
  -- finite discrete quotient `↥W ⧸ V`, which agrees with the ordinary group cohomology of the
  -- invariants (`layerContAgreementIso`).
  have : CompactSpace ↥(W : Subgroup G) :=
    isCompact_iff_compactSpace.mp W.toOpenSubgroup.isClosed.isCompact
  rw [← isZero_forget₂_iff]
  exact (isZero_groupCohomology_fixedRep_res_of_h1trivial C fmC W V.unop).of_iso
    (layerContAgreementIso (Rep.res (W : Subgroup G).subtype C) V.unop 1)

/-- **Cofinal continuous `H¹(W, res C) = 0` for a formation module** (`cf:axioms`
axiom (I) / `cf:tate-les-lc-surj`).  For a discrete formation module `C` over a
profinite group `G`, the continuous degree-1 cohomology of the restricted module
`Rep.res W.subtype C` vanishes at every open normal `W`; in particular the cofinal
`∃ W ≤ W₀` is witnessed by `W = W₀`.

This is the pure coefficient-module content underlying the dual `hH1` datum of
`exists_dualLayerShortExact` (via the structural transport child
`dual-5-3-1-1-6-1-1-2-3-2`).  It reconciles `FormationModule.h1_trivial`
(finite-layer `Ĥ¹` spelling) with the continuous apex through the finite-layer
colimit `isColimit_finiteLayerCocone_res` — the honest, provable Hilbert-90
content, **not** the abstract `groupCohomology (Rep.res W.subtype C) 1` over the
infinite `↥W`. -/
-- blueprint.tex cf:axioms (I) / cf:tate-les-lc-surj (cofinal continuous H¹(W, res C) = 0)
theorem cofinalH1Zero_res_ofFormation
    (C : Rep ℤ G) (fmC : FormationModule C)
    (hCd : ContinuousCohomology.IsDiscrete C)
    (W₀ : OpenNormalSubgroup G) :
    ∃ W : OpenNormalSubgroup G, (W : Subgroup G) ≤ (W₀ : Subgroup G) ∧
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res (W : Subgroup G).subtype C))) :=
  ⟨W₀, le_refl _, isZero_continuousCohomology_res_ofFormation C fmC hCd W₀⟩

end ClassFieldTheory
