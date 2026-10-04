/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.ContinuousInfResRecSES

/-!
# Part 7: coefficient-generic layer recursive inflation-kernel SES

This module builds a **coefficient-generic** version of the layer recursive
inflation-kernel short exact sequence over the finite-layer index category
`LayerInfResIndexCat U`, for `n = m + 2` (task
`triviality-2-3-1-1-1-3-1-1-1-3-2-2-2-2-2-1-1`).

The existing assembly in `ContinuousInfResRecSES.lean`
(`layerKerInfMid`/`layerKerInfLeft`/`layerKerInfRight`,
`layerKerInfRecShortComplex`) is hard-wired to the single ambient coefficient
`A` via `fixedRep A V` at each layer `V ≤ U`.  The genuine recursion step
(`isZero_colimit_layerKerInfRight_succ`, `ContinuousInfResRecColim.lean`) must
iterate this SES at the per-layer *shifted* coefficient `shiftUp (A^V)`, which is
**not** of the ambient form `B^V` for any `B` — so the whole layer assembly is
needed generic in the per-layer coefficient.

## The coefficient system

* `CFT.ProfiniteCohomology.LayerKerInfCoeffSystem U` — a **per-layer coefficient
  system**: a coefficient `Φ V : Rep k (G ⧸ V)` at each layer `V ≤ U` together
  with, for `V' ≤ V`, a change morphism `ι h : Rep.res (G⧸V' ↠ G⧸V) (Φ V) ⟶ Φ V'`
  (playing the role of `fixedIncl`), subject to the identity/composition
  compatibility laws `ι_id`/`ι_comp` (on underlying linear maps).  The
  `A`-instance is `fixedRepCoeffSystem A U` (`Φ V := fixedRep A V`,
  `ι h := fixedIncl h`).

## Main definitions

* `layerKerInfRecSCFunctorΦ sys m` — the layer diagram, as a functor
  `LayerInfResIndexCat U ⥤ ShortComplex (ModuleCat k)`, obtained by transporting
  the abstract coefficient-generic engine `kerInflationRecShortComplexFunctor
  (U⧸V) m` (Foundations) to the layer diagram at coefficient `Φ V`.  The
  transition maps are the abstract change-of-group SES morphism
  `kerInflationRecShortComplexChange` post-composed with the coefficient-change
  functoriality on `ι`.
* `layerKerInfRecShortComplexΦ sys m : ShortComplex (LayerInfResIndexCat U ⥤ ModuleCat k)`
  — the assembled short complex of functors, via `ShortComplex.functorEquivalence`.
* `layerKerInfLeftΦ`/`layerKerInfMidΦ`/`layerKerInfRightΦ` — the three term
  functors (`.X₁`/`.X₂`/`.X₃` of `layerKerInfRecShortComplexΦ`), each
  per layer the abstract engine's term at coefficient `Φ V`.
* `layerKerInfRecShortComplexΦ_eval_exact` — objectwise (per layer `V`) exactness,
  transported from the abstract objectwise exactness of
  `kerInflationRecShortComplexFunctor` at `Φ V`.

## Faithfulness

The construction reuses the abstract engine and change maps from `CFT.Foundations`
(`kerInflationRecShortComplexFunctor`, `kerInflationRecShortComplexChange`); it
does not reintroduce inflation-kernel notions locally.  The MIDDLE term here is
the abstract inflation kernel `(kerInflationFunctor (U⧸V) (m+2)).obj (Φ V)`
directly (rather than the functor-category kernel `kernel (layerInfResInf …)` used
in the `A`-hard-wired assembly, which required a per-layer identification iso);
this is the same object up to the identification `layerKerInfMidObjIso`, and is
the form the abstract change-of-group SES morphism `kerInflationRecShortComplexChange`
lands on.
-/

open CategoryTheory CategoryTheory.Limits

namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-! ## The per-layer coefficient system -/

/-- **A per-layer coefficient system** over `LayerInfResIndexCat U`: a coefficient
`Φ V : Rep k (G ⧸ V)` at each layer `V ≤ U`, together with, for `V' ≤ V`, a
change morphism `ι h : Rep.res (G⧸V' ↠ G⧸V) (Φ V) ⟶ Φ V'` playing the role of
`fixedIncl`, subject to the identity (`ι_id`) and composition (`ι_comp`)
compatibility laws (stated on the underlying linear maps, as needed to run the
`kerInflation…Change_hom_congr` bookkeeping).  The `A`-instance
`fixedRepCoeffSystem A U` takes `Φ V := fixedRep A V`, `ι h := fixedIncl h`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — per-layer coefficient system
structure LayerKerInfCoeffSystem (U : OpenNormalSubgroup G) where
  /-- The per-layer coefficient `Φ V : Rep k (G ⧸ V)`. -/
  Φ : ∀ (V : LayerInfResIndexCat U), Rep.{u, u, u} k (G ⧸ (V.obj.unop : Subgroup G))
  /-- The per-layer change morphism `Rep.res (G⧸V' ↠ G⧸V) (Φ V) ⟶ Φ V'` for `V' ≤ V`. -/
  ι : ∀ {V' V : LayerInfResIndexCat U}
        (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)),
        haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
        haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
        Rep.res (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
            (MonoidHom.id G) (by simpa using h)) (Φ V) ⟶ Φ V'
  /-- Identity law: the change morphism at `V' = V` is the identity. -/
  ι_id : ∀ (V : LayerInfResIndexCat U),
      (ι (le_refl (V.obj.unop : Subgroup G))).hom.toLinearMap = LinearMap.id
  /-- Composition law: for `W ≤ V' ≤ V`, restricting `ι h₁` along `G⧸W ↠ G⧸V'`
  and composing with `ι h₂` recovers the direct change morphism `ι (h₂.trans h₁)`. -/
  ι_comp : ∀ {W V' V : LayerInfResIndexCat U}
        (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
        (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)),
        haveI : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
        haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
        ((Rep.resFunctor (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h₂))).map (ι h₁) ≫ ι h₂).hom.toLinearMap
          = (ι (h₂.trans h₁)).hom.toLinearMap

variable (U : OpenNormalSubgroup G)

/-! ## The `A`-instance -/

/-- **The `A`-instance of the per-layer coefficient system**: the ambient
coefficient `A` gives `Φ V := fixedRep A V` and change morphisms
`ι h := fixedIncl h`.  Faithfulness: this recovers the existing
`A`-hard-wired assembly `layerKerInfMid/Left/Right A m U`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — A-instance of the coefficient system
noncomputable def fixedRepCoeffSystem (A : Rep.{u, u, u} k G) :
    LayerKerInfCoeffSystem (k := k) U where
  Φ V :=
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    Rep.quotientToInvariants A (V.obj.unop : Subgroup G)
  ι {V' V} h :=
    haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
    haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
    fixedIncl (A := A) h
  ι_id V := by ext x; rfl
  ι_comp {W V' V} h₁ h₂ := by ext x; rfl

/-! ## The layer diagram as a functor to `ShortComplex (ModuleCat k)` -/

/-- **The per-layer short complex object** at a layer `V ≤ U`: the abstract
recursion SES `kerInflationRecShortComplexFunctor (U⧸V) m` evaluated at the
coefficient `Φ V`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — layer SC object at coefficient Φ V
noncomputable def layerKerInfSCObjΦ (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ)
    (V : LayerInfResIndexCat U) :
    ShortComplex (ModuleCat.{u} k) :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  (CFT.Foundations.kerInflationRecShortComplexFunctor
      (layerImgQuot U (V.obj.unop : Subgroup G)) m).map
    ((CategoryTheory.evaluation (Rep k (G ⧸ (V.obj.unop : Subgroup G)))
      (ModuleCat.{u} k)).obj (sys.Φ V))

/-- **The transition short-complex morphism** for `V' ≤ V`: the abstract
change-of-group SES morphism `kerInflationRecShortComplexChange` along
`q = G⧸V' ↠ G⧸V` at coefficient `Φ V`, post-composed with the coefficient-change
functoriality of `kerInflationRecShortComplexFunctor (U⧸V') m` on `ι h`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — layer SC transition at coefficient Φ
noncomputable def layerKerInfSCMapΦ (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ)
    {V' V : LayerInfResIndexCat U}
    (h : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G)) :
    layerKerInfSCObjΦ U sys m V ⟶ layerKerInfSCObjΦ U sys m V' :=
  haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  haveI : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  CFT.Foundations.kerInflationRecShortComplexChange
      (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
        (MonoidHom.id G) (by simpa using h))
      (layerImgQuot U (V'.obj.unop : Subgroup G)) (layerImgQuot U (V.obj.unop : Subgroup G))
      (layerImgQuot_le_comap U h) (sys.Φ V) m
    ≫ ((CategoryTheory.ShortComplex.functorEquivalence
          (Rep k (G ⧸ (V'.obj.unop : Subgroup G))) (ModuleCat.{u} k)).functor.obj
        (CFT.Foundations.kerInflationRecShortComplexFunctor
          (layerImgQuot U (V'.obj.unop : Subgroup G)) m)).map (sys.ι h)

set_option backward.isDefEq.respectTransparency.types false in
/-- Identity law of the layer SC transition map: at `V' = V` the change map is
`𝟙` and the coefficient change `ι (le_refl)` is the identity.  Mirrors the
`A`-instance `layerKerInfLeftMap_refl`/`layerKerInfRightMap_refl`, lifted to the
assembled `ShortComplex`-morphism level.

**Route.**  Generalize the identity quotient projection `q = QuotientGroup.map V V id`
to an arbitrary group hom equal to `MonoidHom.id`, so that after `subst` the literal
`MonoidHom.id` change-map identity laws
(`kerInfShiftKerPcatFunctorChange_change_id`, `kerInflationFunctorChange_change_id`,
`kerInflationShiftFunctorChange_change_id`, packaged componentwise in
`kerInflationRecShortComplexChange`) apply.  The coefficient change `ψ = sys.ι (le_refl)`
has underlying identity linear map (`sys.ι_id`), so `ψ = 𝟙` (via `Rep.hom_ext`) and its
short-complex functoriality image is `𝟙` (`Functor.map_id`).  The remaining change
morphism at `𝟙` is discharged componentwise via `ShortComplex.hom_ext`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — layer SC transition identity law
theorem layerKerInfSCMapΦ_id (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ)
    (V : LayerInfResIndexCat U) :
    layerKerInfSCMapΦ U sys m (le_refl (V.obj.unop : Subgroup G)) = 𝟙 _ := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  -- Generalize `q = QuotientGroup.map V V id` so that the literal-`MonoidHom.id`
  -- change-map identity laws apply after `subst`; mirrors the term-level
  -- `layerKerInfLeftMap_refl`/`layerKerInfRightMap_refl` at the SC-morphism level.
  have key : ∀ (q : G ⧸ (V.obj.unop : Subgroup G) →* G ⧸ (V.obj.unop : Subgroup G))
      (_ : q = MonoidHom.id (G ⧸ (V.obj.unop : Subgroup G)))
      (hc : layerImgQuot U (V.obj.unop : Subgroup G)
              ≤ (layerImgQuot U (V.obj.unop : Subgroup G)).comap q)
      (ψ : Rep.res q (sys.Φ V) ⟶ sys.Φ V)
      (_ : ψ.hom.toLinearMap = LinearMap.id),
      CFT.Foundations.kerInflationRecShortComplexChange q
            (layerImgQuot U (V.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G)) hc (sys.Φ V) m
          ≫ ((CategoryTheory.ShortComplex.functorEquivalence
                (Rep k (G ⧸ (V.obj.unop : Subgroup G))) (ModuleCat.{u} k)).functor.obj
              (CFT.Foundations.kerInflationRecShortComplexFunctor
                (layerImgQuot U (V.obj.unop : Subgroup G)) m)).map ψ
        = 𝟙 _ := by
    intro q hq hc ψ hψ
    subst hq
    -- First collapse the change morphism at `𝟙` to the identity, componentwise via the
    -- term-level id laws.  Doing this *before* touching ψ keeps the composite's middle
    -- object well-typed (`Rep.res 𝟙 (Φ V)` is only defeq to `Φ V`).
    have hchange :
        CFT.Foundations.kerInflationRecShortComplexChange
              (MonoidHom.id (G ⧸ (V.obj.unop : Subgroup G)))
              (layerImgQuot U (V.obj.unop : Subgroup G))
              (layerImgQuot U (V.obj.unop : Subgroup G)) hc (sys.Φ V) m
          = 𝟙 _ := by
      apply CategoryTheory.ShortComplex.hom_ext
      · exact CFT.Foundations.kerInfShiftKerPcatFunctorChange_change_id _ hc _ m
      · exact CFT.Foundations.kerInflationFunctorChange_change_id _ hc _ (m + 2)
      · exact CFT.Foundations.kerInflationShiftFunctorChange_change_id _ hc _ m
    rw [hchange, Category.id_comp]
    -- The coefficient change is the identity (underlying linear map `id`).
    have hψid : ψ = 𝟙 (sys.Φ V) :=
      Rep.hom_ext (Representation.IntertwiningMap.ext (by rw [hψ]; rfl))
    rw [hψid]
    exact CategoryTheory.Functor.map_id _ _
  rw [layerKerInfSCMapΦ]
  refine key _ ?_ _ _ ?_
  · ext g; rfl
  · exact sys.ι_id V

/-- **`congr`-in-`q` bookkeeping for the MIDDLE-leg (`kerInflationFunctor`)
inflation-kernel change map post-composed with a coefficient morphism.**  The
MIDDLE analog of `kerInfShiftKerPcatFunctorChange_hom_congr` /
`kerInflationShiftFunctorChange_hom_congr` (`ContinuousInfResRecSES.lean`): if two
quotient maps `q = q'` agree and two coefficient morphisms `ψ`, `ψ'` (out of
`Res q B`, `Res q' B` into a common `N`) have equal underlying linear maps, then
the change map at `q` followed by `(kerInflationFunctor H₂ n).map ψ` equals the
change map at `q'` followed by `(kerInflationFunctor H₂ n).map ψ'`.  Discharged by
`subst` on the group-hom identity and `Rep.hom_ext` on the coefficient identity;
used for the MIDDLE term of `layerKerInfSCMapΦ_comp`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — congr-in-q for MIDDLE ker(inf) change
theorem kerInflationFunctorChange_hom_congr {G₂ G₁ : Type u} [Group G₂] [Group G₁]
    {q q' : G₂ →* G₁} (hq : q = q') (H₂ : Subgroup G₂) (H₁ : Subgroup G₁)
    [H₂.Normal] [H₁.Normal] (h : H₂ ≤ H₁.comap q) (h' : H₂ ≤ H₁.comap q')
    (B : Rep.{u, u, u} k G₁) (n : ℕ) {N : Rep.{u, u, u} k G₂}
    (ψ : Rep.res q B ⟶ N) (ψ' : Rep.res q' B ⟶ N)
    (hψ : ψ.hom.toLinearMap = ψ'.hom.toLinearMap) :
    CFT.Foundations.kerInflationFunctorChange q H₂ H₁ h B n
        ≫ (CFT.Foundations.kerInflationFunctor (k := k) H₂ n).map ψ
      = CFT.Foundations.kerInflationFunctorChange q' H₂ H₁ h' B n
        ≫ (CFT.Foundations.kerInflationFunctor (k := k) H₂ n).map ψ' := by
  subst hq
  obtain rfl : ψ = ψ' := Rep.hom_ext (Representation.IntertwiningMap.ext hψ)
  rfl

/-- Composition law of the layer SC transition map (transitivity for
`W ≤ V' ≤ V`): the change maps compose group-functorially and the coefficient
changes compose (`ι_comp`), interleaved by the change map's coefficient
naturality; mirrors the `A`-instance
`layerKerInfRightMap_comp`/`layerKerInfLeftMap_comp` at the assembled
`ShortComplex`-morphism level via `ShortComplex.hom_ext`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — layer SC transition composition law
theorem layerKerInfSCMapΦ_comp (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ)
    {W V' V : LayerInfResIndexCat U}
    (h₁ : (V'.obj.unop : Subgroup G) ≤ (V.obj.unop : Subgroup G))
    (h₂ : (W.obj.unop : Subgroup G) ≤ (V'.obj.unop : Subgroup G)) :
    layerKerInfSCMapΦ U sys m h₁ ≫ layerKerInfSCMapΦ U sys m h₂
      = layerKerInfSCMapΦ U sys m (h₂.trans h₁) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
  have : (W.obj.unop : Subgroup G).Normal := W.obj.unop.isNormal'
  refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
  · -- LEFT term (τ₁): mirror `layerKerInfLeftMap_comp`
    have e1 : (layerKerInfSCMapΦ U sys m h₁).τ₁
        = CFT.Foundations.kerInfShiftKerPcatFunctorChange
            (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h₁))
            (layerImgQuot U (V'.obj.unop : Subgroup G)) (layerImgQuot U (V.obj.unop : Subgroup G))
            (layerImgQuot_le_comap U h₁) (sys.Φ V) m
          ≫ (CFT.Foundations.kerInfShiftKerPcatFunctor
              (layerImgQuot U (V'.obj.unop : Subgroup G)) m).map (sys.ι h₁) := rfl
    have e2 : (layerKerInfSCMapΦ U sys m h₂).τ₁
        = CFT.Foundations.kerInfShiftKerPcatFunctorChange
            (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h₂))
            (layerImgQuot U (W.obj.unop : Subgroup G)) (layerImgQuot U (V'.obj.unop : Subgroup G))
            (layerImgQuot_le_comap U h₂) (sys.Φ V') m
          ≫ (CFT.Foundations.kerInfShiftKerPcatFunctor
              (layerImgQuot U (W.obj.unop : Subgroup G)) m).map (sys.ι h₂) := rfl
    have e3 : (layerKerInfSCMapΦ U sys m (h₂.trans h₁)).τ₁
        = CFT.Foundations.kerInfShiftKerPcatFunctorChange
            (QuotientGroup.map (W.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h₂.trans h₁))
            (layerImgQuot U (W.obj.unop : Subgroup G)) (layerImgQuot U (V.obj.unop : Subgroup G))
            (layerImgQuot_le_comap U (h₂.trans h₁)) (sys.Φ V) m
          ≫ (CFT.Foundations.kerInfShiftKerPcatFunctor
              (layerImgQuot U (W.obj.unop : Subgroup G)) m).map (sys.ι (h₂.trans h₁)) := rfl
    have key :
        (CFT.Foundations.kerInfShiftKerPcatFunctorChange
              (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
                (MonoidHom.id G) (by simpa using h₁))
              (layerImgQuot U (V'.obj.unop : Subgroup G))
              (layerImgQuot U (V.obj.unop : Subgroup G))
              (layerImgQuot_le_comap U h₁) (sys.Φ V) m
            ≫ (CFT.Foundations.kerInfShiftKerPcatFunctor
                (layerImgQuot U (V'.obj.unop : Subgroup G)) m).map (sys.ι h₁))
          ≫ (CFT.Foundations.kerInfShiftKerPcatFunctorChange
              (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
                (MonoidHom.id G) (by simpa using h₂))
              (layerImgQuot U (W.obj.unop : Subgroup G))
              (layerImgQuot U (V'.obj.unop : Subgroup G))
              (layerImgQuot_le_comap U h₂) (sys.Φ V') m
            ≫ (CFT.Foundations.kerInfShiftKerPcatFunctor
                (layerImgQuot U (W.obj.unop : Subgroup G)) m).map (sys.ι h₂))
        = CFT.Foundations.kerInfShiftKerPcatFunctorChange
            (QuotientGroup.map (W.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h₂.trans h₁))
            (layerImgQuot U (W.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))
            (layerImgQuot_le_comap U (h₂.trans h₁)) (sys.Φ V) m
          ≫ (CFT.Foundations.kerInfShiftKerPcatFunctor
              (layerImgQuot U (W.obj.unop : Subgroup G)) m).map (sys.ι (h₂.trans h₁)) := by
      slice_lhs 2 3 =>
        rw [kerInfShiftKerPcatFunctorChange_naturality
          (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
            (MonoidHom.id G) (by simpa using h₂))
          (layerImgQuot U (W.obj.unop : Subgroup G)) (layerImgQuot U (V'.obj.unop : Subgroup G))
          (layerImgQuot_le_comap U h₂) (sys.ι h₁) m]
      simp only [Category.assoc]
      have hcc := CFT.Foundations.kerInfShiftKerPcatFunctorChange_change_comp
          (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
            (MonoidHom.id G) (by simpa using h₁))
          (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
            (MonoidHom.id G) (by simpa using h₂))
          (layerImgQuot U (W.obj.unop : Subgroup G)) (layerImgQuot U (V'.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G))
          (layerImgQuot_le_comap U h₁) (layerImgQuot_le_comap U h₂)
          (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩) (sys.Φ V) m
      slice_lhs 1 2 => rw [← hcc]
      slice_lhs 2 3 => rw [← Functor.map_comp]
      refine kerInfShiftKerPcatFunctorChange_hom_congr ?_ _ _ _
        (layerImgQuot_le_comap U (h₂.trans h₁)) (sys.Φ V) m _ _ ?_
      · ext g; rfl
      · exact sys.ι_comp h₁ h₂
    rw [ShortComplex.comp_τ₁, e1, e2, e3]
    exact key
  · -- MIDDLE term (τ₂): degree `m + 2`, coefficient inclusion via `kerInflationFunctor`
    have e1 : (layerKerInfSCMapΦ U sys m h₁).τ₂
        = CFT.Foundations.kerInflationFunctorChange
            (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h₁))
            (layerImgQuot U (V'.obj.unop : Subgroup G)) (layerImgQuot U (V.obj.unop : Subgroup G))
            (layerImgQuot_le_comap U h₁) (sys.Φ V) (m + 2)
          ≫ (CFT.Foundations.kerInflationFunctor
              (layerImgQuot U (V'.obj.unop : Subgroup G)) (m + 2)).map (sys.ι h₁) := rfl
    have e2 : (layerKerInfSCMapΦ U sys m h₂).τ₂
        = CFT.Foundations.kerInflationFunctorChange
            (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h₂))
            (layerImgQuot U (W.obj.unop : Subgroup G)) (layerImgQuot U (V'.obj.unop : Subgroup G))
            (layerImgQuot_le_comap U h₂) (sys.Φ V') (m + 2)
          ≫ (CFT.Foundations.kerInflationFunctor
              (layerImgQuot U (W.obj.unop : Subgroup G)) (m + 2)).map (sys.ι h₂) := rfl
    have e3 : (layerKerInfSCMapΦ U sys m (h₂.trans h₁)).τ₂
        = CFT.Foundations.kerInflationFunctorChange
            (QuotientGroup.map (W.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h₂.trans h₁))
            (layerImgQuot U (W.obj.unop : Subgroup G)) (layerImgQuot U (V.obj.unop : Subgroup G))
            (layerImgQuot_le_comap U (h₂.trans h₁)) (sys.Φ V) (m + 2)
          ≫ (CFT.Foundations.kerInflationFunctor
              (layerImgQuot U (W.obj.unop : Subgroup G)) (m + 2)).map (sys.ι (h₂.trans h₁)) := rfl
    have key :
        (CFT.Foundations.kerInflationFunctorChange
              (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
                (MonoidHom.id G) (by simpa using h₁))
              (layerImgQuot U (V'.obj.unop : Subgroup G))
              (layerImgQuot U (V.obj.unop : Subgroup G))
              (layerImgQuot_le_comap U h₁) (sys.Φ V) (m + 2)
            ≫ (CFT.Foundations.kerInflationFunctor
                (layerImgQuot U (V'.obj.unop : Subgroup G)) (m + 2)).map (sys.ι h₁))
          ≫ (CFT.Foundations.kerInflationFunctorChange
              (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
                (MonoidHom.id G) (by simpa using h₂))
              (layerImgQuot U (W.obj.unop : Subgroup G))
              (layerImgQuot U (V'.obj.unop : Subgroup G))
              (layerImgQuot_le_comap U h₂) (sys.Φ V') (m + 2)
            ≫ (CFT.Foundations.kerInflationFunctor
                (layerImgQuot U (W.obj.unop : Subgroup G)) (m + 2)).map (sys.ι h₂))
        = CFT.Foundations.kerInflationFunctorChange
            (QuotientGroup.map (W.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h₂.trans h₁))
            (layerImgQuot U (W.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))
            (layerImgQuot_le_comap U (h₂.trans h₁)) (sys.Φ V) (m + 2)
          ≫ (CFT.Foundations.kerInflationFunctor
              (layerImgQuot U (W.obj.unop : Subgroup G)) (m + 2)).map (sys.ι (h₂.trans h₁)) := by
      slice_lhs 2 3 =>
        rw [CFT.Foundations.kerInflationFunctorChange_naturality
          (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
            (MonoidHom.id G) (by simpa using h₂))
          (layerImgQuot U (W.obj.unop : Subgroup G)) (layerImgQuot U (V'.obj.unop : Subgroup G))
          (layerImgQuot_le_comap U h₂) (sys.ι h₁) (m + 2)]
      simp only [Category.assoc]
      have hcc := CFT.Foundations.kerInflationFunctorChange_change_comp
          (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
            (MonoidHom.id G) (by simpa using h₁))
          (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
            (MonoidHom.id G) (by simpa using h₂))
          (layerImgQuot U (W.obj.unop : Subgroup G)) (layerImgQuot U (V'.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G))
          (layerImgQuot_le_comap U h₁) (layerImgQuot_le_comap U h₂)
          (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩) (sys.Φ V) (m + 2)
      slice_lhs 1 2 => rw [← hcc]
      slice_lhs 2 3 => rw [← Functor.map_comp]
      refine kerInflationFunctorChange_hom_congr ?_ _ _ _
        (layerImgQuot_le_comap U (h₂.trans h₁)) (sys.Φ V) (m + 2) _ _ ?_
      · ext g; rfl
      · exact sys.ι_comp h₁ h₂
    rw [ShortComplex.comp_τ₂, e1, e2, e3]
    exact key
  · -- RIGHT term (τ₃): mirror `layerKerInfRightMap_comp`
    have e1 : (layerKerInfSCMapΦ U sys m h₁).τ₃
        = CFT.Foundations.kerInflationShiftFunctorChange
            (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h₁))
            (layerImgQuot U (V'.obj.unop : Subgroup G)) (layerImgQuot U (V.obj.unop : Subgroup G))
            (layerImgQuot_le_comap U h₁) (sys.Φ V) m
          ≫ (CFT.Foundations.shiftUpFunctor ⋙ CFT.Foundations.kerInflationFunctor
              (layerImgQuot U (V'.obj.unop : Subgroup G)) (m + 1)).map (sys.ι h₁) := rfl
    have e2 : (layerKerInfSCMapΦ U sys m h₂).τ₃
        = CFT.Foundations.kerInflationShiftFunctorChange
            (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h₂))
            (layerImgQuot U (W.obj.unop : Subgroup G)) (layerImgQuot U (V'.obj.unop : Subgroup G))
            (layerImgQuot_le_comap U h₂) (sys.Φ V') m
          ≫ (CFT.Foundations.shiftUpFunctor ⋙ CFT.Foundations.kerInflationFunctor
              (layerImgQuot U (W.obj.unop : Subgroup G)) (m + 1)).map (sys.ι h₂) := rfl
    have e3 : (layerKerInfSCMapΦ U sys m (h₂.trans h₁)).τ₃
        = CFT.Foundations.kerInflationShiftFunctorChange
            (QuotientGroup.map (W.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h₂.trans h₁))
            (layerImgQuot U (W.obj.unop : Subgroup G)) (layerImgQuot U (V.obj.unop : Subgroup G))
            (layerImgQuot_le_comap U (h₂.trans h₁)) (sys.Φ V) m
          ≫ (CFT.Foundations.shiftUpFunctor ⋙ CFT.Foundations.kerInflationFunctor
              (layerImgQuot U (W.obj.unop : Subgroup G)) (m + 1)).map (sys.ι (h₂.trans h₁)) := rfl
    have key :
        (CFT.Foundations.kerInflationShiftFunctorChange
              (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
                (MonoidHom.id G) (by simpa using h₁))
              (layerImgQuot U (V'.obj.unop : Subgroup G))
              (layerImgQuot U (V.obj.unop : Subgroup G))
              (layerImgQuot_le_comap U h₁) (sys.Φ V) m
            ≫ (CFT.Foundations.shiftUpFunctor ⋙ CFT.Foundations.kerInflationFunctor
                (layerImgQuot U (V'.obj.unop : Subgroup G)) (m + 1)).map (sys.ι h₁))
          ≫ (CFT.Foundations.kerInflationShiftFunctorChange
              (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
                (MonoidHom.id G) (by simpa using h₂))
              (layerImgQuot U (W.obj.unop : Subgroup G))
              (layerImgQuot U (V'.obj.unop : Subgroup G))
              (layerImgQuot_le_comap U h₂) (sys.Φ V') m
            ≫ (CFT.Foundations.shiftUpFunctor ⋙ CFT.Foundations.kerInflationFunctor
                (layerImgQuot U (W.obj.unop : Subgroup G)) (m + 1)).map (sys.ι h₂))
        = CFT.Foundations.kerInflationShiftFunctorChange
            (QuotientGroup.map (W.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
              (MonoidHom.id G) (by simpa using h₂.trans h₁))
            (layerImgQuot U (W.obj.unop : Subgroup G))
            (layerImgQuot U (V.obj.unop : Subgroup G))
            (layerImgQuot_le_comap U (h₂.trans h₁)) (sys.Φ V) m
          ≫ (CFT.Foundations.shiftUpFunctor ⋙ CFT.Foundations.kerInflationFunctor
              (layerImgQuot U (W.obj.unop : Subgroup G)) (m + 1)).map (sys.ι (h₂.trans h₁)) := by
      slice_lhs 2 3 =>
        rw [kerInflationShiftFunctorChange_naturality
          (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
            (MonoidHom.id G) (by simpa using h₂))
          (layerImgQuot U (W.obj.unop : Subgroup G)) (layerImgQuot U (V'.obj.unop : Subgroup G))
          (layerImgQuot_le_comap U h₂) (sys.ι h₁) m]
      simp only [Category.assoc]
      have hcc := CFT.Foundations.kerInflationShiftFunctorChange_change_comp
          (QuotientGroup.map (V'.obj.unop : Subgroup G) (V.obj.unop : Subgroup G)
            (MonoidHom.id G) (by simpa using h₁))
          (QuotientGroup.map (W.obj.unop : Subgroup G) (V'.obj.unop : Subgroup G)
            (MonoidHom.id G) (by simpa using h₂))
          (layerImgQuot U (W.obj.unop : Subgroup G)) (layerImgQuot U (V'.obj.unop : Subgroup G))
          (layerImgQuot U (V.obj.unop : Subgroup G))
          (layerImgQuot_le_comap U h₁) (layerImgQuot_le_comap U h₂)
          (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩) (sys.Φ V) m
      slice_lhs 1 2 => rw [← hcc]
      slice_lhs 2 3 => rw [← Functor.map_comp]
      refine kerInflationShiftFunctorChange_hom_congr ?_ _ _ _
        (layerImgQuot_le_comap U (h₂.trans h₁)) (sys.Φ V) m _ _ ?_
      · ext g; rfl
      · exact sys.ι_comp h₁ h₂
    rw [ShortComplex.comp_τ₃, e1, e2, e3]
    exact key

/-- **The layer diagram as a functor to `ShortComplex (ModuleCat k)`**, at the
per-layer coefficient system `Φ`: `V ↦ kerInflationRecShortComplexFunctor (U⧸V) m`
evaluated at `Φ V`, with the change-of-group + coefficient-change transition
maps.  The coefficient-generic engine underlying the whole assembly. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — layer diagram to ShortComplex, generic in Φ
noncomputable def layerKerInfRecSCFunctorΦ (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ) :
    LayerInfResIndexCat U ⥤ ShortComplex (ModuleCat.{u} k) where
  obj V := layerKerInfSCObjΦ U sys m V
  map {V V'} f := layerKerInfSCMapΦ U sys m
    (show (V'.obj.unop : Subgroup G) ≤ V.obj.unop from
      fun _ hx => (leOfHom ((layerInfResIndex U).ι.map f).unop) hx)
  map_id V := layerKerInfSCMapΦ_id U sys m V
  map_comp {_ _ _} _ _ := (layerKerInfSCMapΦ_comp U sys m _ _).symm

/-! ## The assembled short complex of functors and the three term functors -/

/-- **The coefficient-generic layer recursive inflation-kernel short complex** over
`LayerInfResIndexCat U`, `ShortComplex (LayerInfResIndexCat U ⥤ ModuleCat k)`,
assembled from `layerKerInfRecSCFunctorΦ` via `ShortComplex.functorEquivalence`.
The `Φ := fixedRep A ·` instance is the generalisation of `layerKerInfRecShortComplex A m U`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — coefficient-generic layer recursion SES
noncomputable def layerKerInfRecShortComplexΦ (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ) :
    ShortComplex (LayerInfResIndexCat U ⥤ ModuleCat.{u} k) :=
  (CategoryTheory.ShortComplex.functorEquivalence
      (LayerInfResIndexCat U) (ModuleCat.{u} k)).inverse.obj
    (layerKerInfRecSCFunctorΦ U sys m)

/-- **The LEFT term functor** (per-layer `V ↦ (kerInfShiftKerPcatFunctor (U⧸V) m).obj (Φ V)`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LEFT term functor, generic in Φ
noncomputable def layerKerInfLeftΦ (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ) :
    LayerInfResIndexCat U ⥤ ModuleCat.{u} k :=
  (layerKerInfRecShortComplexΦ U sys m).X₁

/-- **The MIDDLE term functor** (per-layer `V ↦ (kerInflationFunctor (U⧸V) (m+2)).obj (Φ V)`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — MIDDLE term functor, generic in Φ
noncomputable def layerKerInfMidΦ (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ) :
    LayerInfResIndexCat U ⥤ ModuleCat.{u} k :=
  (layerKerInfRecShortComplexΦ U sys m).X₂

/-- **The RIGHT term functor**
(per-layer `V ↦ (kerInflationFunctor (U⧸V) (m+1)).obj (shiftUp (Φ V))`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT term functor, generic in Φ
noncomputable def layerKerInfRightΦ (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ) :
    LayerInfResIndexCat U ⥤ ModuleCat.{u} k :=
  (layerKerInfRecShortComplexΦ U sys m).X₃

/-! ## Per-layer identification lemmas -/

/-- **Per-layer identification of the LEFT term.** -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — LEFT term per-layer value
theorem layerKerInfLeftΦ_obj (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ)
    (V : LayerInfResIndexCat U) :
    (layerKerInfLeftΦ U sys m).obj V =
      haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
      (CFT.Foundations.kerInfShiftKerPcatFunctor (layerImgQuot U (V.obj.unop : Subgroup G)) m).obj
        (sys.Φ V) :=
  rfl

/-- **Per-layer identification of the MIDDLE term.** -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — MIDDLE term per-layer value
theorem layerKerInfMidΦ_obj (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ)
    (V : LayerInfResIndexCat U) :
    (layerKerInfMidΦ U sys m).obj V =
      haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
      (CFT.Foundations.kerInflationFunctor (layerImgQuot U (V.obj.unop : Subgroup G)) (m + 2)).obj
        (sys.Φ V) :=
  rfl

/-- **Per-layer identification of the RIGHT term** (spec deliverable): the
per-layer shifted degree-`(m+1)` inflation kernel
`(kerInflationFunctor (U⧸V) (m+1)).obj (shiftUp (Φ V))`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — RIGHT term per-layer identification
theorem layerKerInfRightΦ_obj (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ)
    (V : LayerInfResIndexCat U) :
    (layerKerInfRightΦ U sys m).obj V =
      haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
      (CFT.Foundations.kerInflationFunctor (layerImgQuot U (V.obj.unop : Subgroup G)) (m + 1)).obj
        (CFT.Foundations.shiftUp (sys.Φ V)) := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  change (CFT.Foundations.kerInfShiftKerQFunctor
      (layerImgQuot U (V.obj.unop : Subgroup G)) m).obj (sys.Φ V) = _
  rw [CFT.Foundations.kerInfShiftKerQFunctor_eq]
  rfl

/-! ## Objectwise exactness -/

/-- **Objectwise (per layer `V`) exactness** of the coefficient-generic layer
recursive inflation-kernel short complex.  Transported per layer, across the
`ShortComplex.functorEquivalence` counit iso, from the abstract objectwise
exactness `kerInflationRecShortComplexFunctor_eval_exact (U⧸V) m (Φ V)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — objectwise exactness, generic in Φ
lemma layerKerInfRecShortComplexΦ_eval_exact (sys : LayerKerInfCoeffSystem (k := k) U) (m : ℕ)
    (V : LayerInfResIndexCat U) :
    ((layerKerInfRecShortComplexΦ U sys m).map
        ((CategoryTheory.evaluation (LayerInfResIndexCat U)
          (ModuleCat.{u} k)).obj V)).Exact := by
  have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
  refine (ShortComplex.exact_iff_of_iso
    (S₂ := layerKerInfSCObjΦ U sys m V)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_)).2
    (CFT.Foundations.kerInflationRecShortComplexFunctor_eval_exact
      (layerImgQuot U (V.obj.unop : Subgroup G)) m (sys.Φ V))
  · simp
  · simp

/-! ## Identification with the `A`-hard-wired assembly

At the `A`-instance `Φ V := fixedRep A V` (`fixedRepCoeffSystem`) the three
coefficient-generic term functors recover the existing `A`-hard-wired term
functors `layerKerInfLeft/Mid/Right A m U` (`ContinuousInfResRecSES.lean`).  The
LEFT and RIGHT terms agree objectwise on the nose (`layerKerInfLeftΦ_obj`,
`layerKerInfRightΦ_obj` reduce to the `A`-instance object values); the MIDDLE
term agrees up to the per-layer identification `layerKerInfMidObjIso` (the
`A`-hard-wired middle term is the functor-category kernel `kernel (layerInfResInf
A (m+2) U)`, whereas the generic middle is the abstract inflation kernel
`(kerInflationFunctor (U⧸V) (m+2)).obj (Φ V)`).  The functor isos are deferred to
a follow-up child. -/

/-- **A-instance identification, LEFT term.**  With `Φ V := fixedRep A V` and
`ι h := fixedIncl h`, the generic LEFT term functor `layerKerInfLeftΦ` agrees
objectwise on the nose with the `A`-hard-wired `layerKerInfLeft`, and the generic
transition `(layerKerInfSCMapΦ …).τ₁` equals `layerKerInfLeftMap A m U` at
`fixedIncl` (definitionally); build the iso from identity components. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — A-instance identification (LEFT)
noncomputable def layerKerInfLeftΦ_fixedRep_iso (A : Rep.{u, u, u} k G) :
    layerKerInfLeftΦ U (fixedRepCoeffSystem U A) m ≅ layerKerInfLeft A m U :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro V V' f
    simp only [Iso.refl_hom]
    rfl)

set_option backward.isDefEq.respectTransparency.types false in
/-- **A-instance identification, MIDDLE term** (up to `layerKerInfMidObjIso`).
The generic middle is the abstract inflation kernel
`(kerInflationFunctor (U⧸V) (m+2)).obj (Φ V)` whereas the `A`-hard-wired middle is
the functor-category kernel `kernel (layerInfResInf A (m+2) U)`; the per-layer
identification `layerKerInfMidObjIso` bridges the two, and its naturality
`layerKerInfMidObjIso_naturality` discharges the squares. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — A-instance identification (MIDDLE)
noncomputable def layerKerInfMidΦ_fixedRep_iso (A : Rep.{u, u, u} k G) :
    layerKerInfMidΦ U (fixedRepCoeffSystem U A) m ≅ layerKerInfMid A m U :=
  NatIso.ofComponents
    (fun V =>
      haveI : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
      (layerKerInfMidObjIso A m U V).symm)
    (by
      intro V V' f
      have : (U : Subgroup G).Normal := U.isNormal'
      have : (V.obj.unop : Subgroup G).Normal := V.obj.unop.isNormal'
      have : (V'.obj.unop : Subgroup G).Normal := V'.obj.unop.isNormal'
      -- The generic MIDDLE transition `(layerKerInfMidΦ …).map f` is definitionally
      -- the abstract MIDDLE change map at coefficient `A^V` (= `.τ₂` of `layerKerInfSCMapΦ`);
      -- rearrange the middle-iso naturality bridge `layerKerInfMidObjIso_naturality`.
      have bridge := layerKerInfMidObjIso_naturality A m U f
      dsimp only [Iso.symm_hom]
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact bridge.symm)

/-- **A-instance identification, RIGHT term.**  With `Φ V := fixedRep A V` and
`ι h := fixedIncl h`, the generic RIGHT term functor `layerKerInfRightΦ` agrees
objectwise on the nose with the `A`-hard-wired `layerKerInfRight` (via
`kerInfShiftKerQFunctor_eq`, which is `rfl`), and the generic transition
`(layerKerInfSCMapΦ …).τ₃` equals `layerKerInfRightMap A m U` at `fixedIncl`
(definitionally); build the iso from identity components. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — A-instance identification (RIGHT)
noncomputable def layerKerInfRightΦ_fixedRep_iso (A : Rep.{u, u, u} k G) :
    layerKerInfRightΦ U (fixedRepCoeffSystem U A) m ≅ layerKerInfRight A m U :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro V V' f
    simp only [Iso.refl_hom]
    rfl)

end CFT.ProfiniteCohomology
