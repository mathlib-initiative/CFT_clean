/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.CoordinateAgreementNonpos


/-!
# ℤ-free branch, `i ≤ 0`: bijectivity of `θᵢ` (`dual:abstract` (i))

Blueprint `\label{cf:nakayama-tate-profinite}` (case `i ≤ 0`), feeding
`\label{dual:abstract}` part (i), `ℤ`-free branch.  This module states the
**bijectivity** of the continuous adjoint pairing map `thetaLeZeroCts` for a
finitely generated `ℤ`-free discrete `A`, in every degree `i ≤ 0`, so the
`dual-4-2` packaging lemmas and the `dual-4-5` final assembly can consume it.

## The statement

For `A : Rep ℤ G` with `[Module.Finite ℤ A] [Module.Free ℤ A]` (discrete,
`IsDiscrete A`) and `C` a level-compact `FormationModule` (`IsDiscrete C`), the
continuous adjoint pairing map
```
  θᵢ = thetaLeZeroCts : Ĥⁱ(G,Hom(A,C)) → (Ĥ²⁻ⁱ(G,A) →ₜ+ ℚ/ℤ)
```
is a **bijection** for every `i ≤ 0`.  (In this regime the `A`-side
`Ĥ²⁻ⁱ(G,A)` (`2-i ≥ 2`) is discrete torsion, so its algebraic `ℚ/ℤ`-dual
coincides with the continuous/Pontryagin dual; `thetaLeZeroCts` already lands in
the topological dual `→ₜ+ QModZd`, so `Function.Bijective (thetaLeZeroCts …)` is
the faithful, clean phrasing here.)

## Proof route (no `N_U C` divisibility hypothesis)

Reuse the assembled `nakayamaTateProfiniteNonpos A hA fm i hi`
(`CFT/ClassFormations/Reciprocity.lean`, a `ContinuousAddEquiv`, blueprint
`cf:nakayama-tate-profinite`, `i ≤ 0`) — do **not** redefine it.  Identify the
cup-adjoint `thetaLeZeroCts` with that equiv (up to the algebraic-`ℚ/ℤ`-dual ↔
Pontryagin-dual identification on the discrete-torsion `A`-side, and the
incarnation transports `eSrc` / `TateDisc.equiv`), then read off `Bijective` from
`ContinuousAddEquiv.bijective`.

The identification is a **finite-layer coordinate agreement**: both sides are
pinned at each open normal `U` — `thetaLeZeroCts` (via `thetaLeZero`) by
`dualityPairing_reflection` (`⟨x, inf y_U⟩ = inv_{G/U}(def_U x ∪ y_U)`), and
`nakayamaTateProfiniteNonpos` by
`aLayerPontryaginDualLeg_nakayamaTateProfiniteNonpos` (STEP A, whose general
`i ≤ 0` extension is `dual-4-3-1-2`).  Both reduce to the same finite-layer
Tate–Nakayama pairing `inv_{G/U} ∘ tateCup`, so they agree layerwise and the
agreement passes to the (co)limit.

The proof is decomposed into the grandchildren `dual-4-3-1-1` (codomain
`ℚ/ℤ`-dual ↔ Pontryagin-dual bridge), `dual-4-3-1-2` (general `i ≤ 0` NT-side
layer-coordinate lemma), `dual-4-3-1-3` (theta-side layer-coordinate agreement),
and `dual-4-3-1-4` (assembly, which discharges the `sorry` below).
-/

@[expose] public section

open ClassFieldTheory ContinuousCohomology
open CategoryTheory CategoryTheory.Limits Opposite

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Cofinal-trivializing joint surjectivity of the `A`-side inflation-colimit
legs** (`profinite-cohom:colim`; helper for `dual-4-3-1-4`).  Every discrete
`A`-side class `a : ↥(tateProfinite A j)` (`j ≥ 1`, here `j = 2 - i ≥ 2`) is the
`tateProfiniteι`-image of a finite-layer class at some `U` in the cofinal
trivializing subcategory `(trivializingProperty A).FullSubcategory` (`A^U = A`).

Lands the finite-layer representative at a *trivializing* `V` so that the per-`U`
layer-character agreement `codomainDualBridge_thetaLeZeroCts_apply_layer` (which
requires `A^U = A`) applies to it.  Mirrors the pos-degree source-side
`exists_trivializing_layer_rep`. -/
-- blueprint.tex profinite-cohom:colim (cofinal-trivializing joint surjectivity of A-side legs)
theorem exists_trivializing_layer_rep_aSide
    (A : Rep ℤ G) [Module.Finite ℤ A] (hA : IsDiscrete A) (j : ℤ) (hj : ¬ j ≤ 0)
    (a : ↥(tateProfinite A j)) :
    ∃ (V : (trivializingProperty A).FullSubcategory)
      (yU : ↥((finiteLayerSystem A j.toNat).obj (op ((trivializingProperty A).ι.obj V)))),
      ModuleCat.Hom.hom
          (ContinuousCohomology.tateProfiniteι A j hj
              ((trivializingProperty A).ι.obj V)) yU = a := by
  classical
  -- Ordinary joint surjectivity supplies *some* layer `U` with a finite-layer representative.
  obtain ⟨U, y, hy⟩ := tateProfiniteι_jointly_surjective A j hj a
  -- A trivializing `W₀` (`A^{W₀} = A`) exists; the meet `V := U ⊓ W₀ ≤ U` is again
  -- trivializing (`IsFixedBy.mono`), landing in the cofinal trivializing subcategory.
  obtain ⟨W₀, hW₀⟩ := exists_openNormal_isFixedBy A hA
    (by convert (inferInstance : Module.Finite ℤ A) using 2; exact Subsingleton.elim _ _)
  set V : OpenNormalSubgroup G := U ⊓ W₀ with hVdef
  have hVfix : IsFixedBy A (V : Subgroup G) := hW₀.mono inf_le_right
  have hVle : V ≤ U := inf_le_left
  -- Push `y` from `U` down to `V` along `op U ⟶ op V`; `colimit.w` keeps the class fixed.
  refine ⟨⟨V, hVfix⟩, (finiteLayerSystem A j.toNat).map (homOfLE hVle).op y, ?_⟩
  rw [← hy]
  have hw := colimit.w (finiteLayerSystem A j.toNat) (homOfLE hVle).op
  have key := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hw) y
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at key
  simp only [ContinuousCohomology.tateProfiniteι, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply]
  exact congrArg
    (ModuleCat.Hom.hom (eqToHom (tateProfinite_of_pos A j hj).symm)) key

/-- **Bijectivity of `θᵢ` for `i ≤ 0`, `A` `ℤ`-free** (`dual:abstract`(i),
`ℤ`-free branch; blueprint `cf:nakayama-tate-profinite`, `i ≤ 0`).  The continuous
adjoint pairing map `thetaLeZeroCts` is a bijection for every `i ≤ 0`, furnished
by the profinite Tate–Nakayama isomorphism `nakayamaTateProfiniteNonpos` — with
**no** `N_U C` divisibility hypothesis.  Consumed by the `dual-4-2` packaging and
the `dual-4-5` final assembly (which turn this bijection, plus additivity and
forward continuity, into the `ContinuousAddEquiv` of `dual:abstract`(i)).

`eSrc` is the canonical projection-compatible profinite incarnation equivalence
of the source (`dual-1-3-2`); `hSrcπ` records its cone-leg law, needed for the
finite-layer coordinate identification with `nakayamaTateProfiniteNonpos`. -/
-- blueprint.tex cf:nakayama-tate-profinite (θᵢ bijective, i ≤ 0, A ℤ-free); dual:abstract (i)
theorem thetaLeZeroCts_bijective_free (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (i : ℤ) (hi : i ≤ 0) (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hSrcπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlc i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eSrc (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlc i hi) U a) :
    Function.Bijective (thetaLeZeroCts A C fmC hCd i hi hlc eSrc) := by
  -- `hSrcπ` is part of the `port-source` statement but unused by this proof (binder names are
  -- signature text, so it cannot become `_hSrcπ`; TechDebt.md Part I §3).
  have _ := hSrcπ
  let := homTateTopologyAll A hA fmC i
  let := aSideTopology A (2 - i)
  -- Identify `θᵢ` with the composite of three bijections: `eSrc`, the profinite
  -- Nakayama–Tate iso `nakayamaTateProfiniteNonpos`, and the inverse codomain bridge.
  have hfun : (thetaLeZeroCts A C fmC hCd i hi hlc eSrc)
      = fun x => (codomainDualBridge A hA i hi).symm
          (nakayamaTateProfiniteNonpos A hA fmC i hi (eSrc x)) := by
    funext x
    -- Apply the injective codomain bridge; reduces to equality of the two Pontryagin
    -- characters `codomainDualBridge (θᵢ x) = nakayamaTateProfiniteNonpos (eSrc x)`.
    apply (codomainDualBridge A hA i hi).injective
    rw [AddEquiv.apply_symm_apply]
    -- Two Pontryagin characters of the discrete `A`-side are equal iff they agree on
    -- every element; every element is inflated from a trivializing finite layer.
    apply Additive.toMul.injective
    apply ContinuousMonoidHom.ext
    intro z
    obtain ⟨V, yU, hrep⟩ :=
      exists_trivializing_layer_rep_aSide A hA (2 - i) (by omega) (Multiplicative.toAdd z)
    have hz : Multiplicative.ofAdd (ModuleCat.Hom.hom
        (ContinuousCohomology.tateProfiniteι A (2 - i) (by omega)
          ((trivializingProperty A).ι.obj V)) yU) = z := by
      rw [hrep]; rfl
    rw [← hz]
    -- Per-`U` layer-character agreement (`dual-4-3-1-3-2`).
    exact codomainDualBridge_thetaLeZeroCts_apply_layer A C hA fmC hCd i hi hlc eSrc V x yU
  rw [hfun]
  -- Composite of three bijections.
  exact (codomainDualBridge A hA i hi).symm.bijective.comp
    ((nakayamaTateProfiniteNonpos A hA fmC i hi).bijective.comp eSrc.bijective)

end TateCohomology
