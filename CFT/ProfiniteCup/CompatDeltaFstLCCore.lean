/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.Compat
import CFT.ProfiniteCup.UNLayerFunctorialBridge
import CFT.ClassFormations.UNSurjectivityColumnFiniteLayerBridge

/-!
# Per-cofinal-`V` universal-norm-column first-variable δ-Leibniz core

This module supplies the single-level (cofinal-`V`) finite-group core consumed by
the level-compact first-variable δ-Leibniz descent `profinite-cup-8-6-1-1-2`.  It
is the **level-compact analogue** of the private
`CFT.ProfiniteCup.profiniteLayerCup_delta_fst` (`Compat.lean`), but stated over the
genuinely-exact **universal-norm layer column**
`unSurjColumn A A'' g V` (`cf:tate-les-lc`(i)) on the *source* side, because in the
level-compact setting there is no trivializing level for the source sequence
`0 → A' →ᶠ A →ᵍ A''`.

The **target** `SC` still carries a trivializing level `UC` (`hC₁/hC₂/hC₃ :
IsFixedBy SC.Xᵢ UC`), so its finite-layer connecting map is the ordinary
fixed-point `finiteLayerConnectingNatTrans SC … V` at `V ≤ UC` — exactly as in
`profiniteLayerCup_delta_fst`; there is *no* universal-norm column of `SC`.  The
`.delta_left` pairing legs are therefore **mixed**:
`unLayerRep A_i V ⊗ Rep.quotientToInvariants B V ⟶ Rep.quotientToInvariants SC.X_i V`, the
fixed-layer legs of
`profiniteLayerCup_delta_fst` precomposed with the source universal-norm inclusion
`layerUniversalNormsSubtype A_i V` (source side only; the target is full fixed
points, so no universal-norm preservation of `φ` is needed).

The two landed bridges fold the source coefficients:
* `-2-1` `unSurjColumnδFlex'_comp_inclusion_eq_tateδ'` supplies the source
  negative connecting leg `TateCohomology.δ (unSurjColumn_shortExact …) (i-1)` post-composed
  with the residual coefficient inclusion into `Rep.quotientToInvariants A' V`, so the `A'` source
  cup stays `profiniteLayerCup A'` on `Rep.quotientToInvariants` directly;
* `-2-2` `profiniteLayerCup_unLayer_source_inclusion` reconciles the `A''` source
  cup from `\UN_V(A'')` cohomology into the fixed-point cup.

This module contains:
* `unNormImageRepHom_comp_layerUniversalNormsSubtype` — naturality of the
  universal-norm inclusion with respect to the column norm map `N_V(g)`
  (the elementary square underlying the mixed coefficient squares);
* `unLayerTensorPairing_sq_right` — the mixed (source-`\UN`) right pairing square
  fed to `.delta_left` (the `\UN`-column analogue of `fixedTensorPairing_sq_right`);
* `profiniteLayerCup_delta_fst_lc_core` — the pinned per-cofinal-`V` core
  (statement authoritative per the `profinite-cup-8-6-1-1-2-3` corrected design;
  proof deferred to `profinite-cup-8-6-1-1-2-3-1`).

The source is parametrised by abstract reps `A' A A''` and maps `f g` (rather than
a bundled `ShortComplex`) so the residual coefficient bridge's `Function.Exact
f.hom.toLinearMap g.hom.toLinearMap` data elaborates with the same module instances
as the `ClassFormations` machinery it feeds; a bundled-projection form
(`SA.f.hom.toLinearMap`) triggers a `ℤ`-module instance mismatch at the iso
application.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CFT.Foundations CFT.Cup CFT.ProfiniteCohomology
open CFT.ClassFormations

namespace CFT.ProfiniteCup

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the universal-norm inclusion under the column norm map.**  The
column map `N_V(g) = unNormImageRepHom A A'' g V : \UN_V(A) ⟶ \UN_V(A'')`,
followed by the universal-norm inclusion `\UN_V(A'') ↪ (A'')^V`, equals the
universal-norm inclusion `\UN_V(A) ↪ A^V` followed by the fixed-point layer map
`fixedRepMap A A'' g V`.  Immediate from `unNormImageMap_coe` (`N_V(g)` is the
restriction of `fixedRepMap A A'' g V`). -/
-- blueprint.tex cf:tate-les-lc(i) (`N_V(g)` is the restriction of the fixed-layer map)
theorem unNormImageRepHom_comp_layerUniversalNormsSubtype (A A'' : Rep ℤ G)
    (g : A ⟶ A'') (V : OpenNormalSubgroup G) :
    unNormImageRepHom A A'' g V ≫ layerUniversalNormsSubtype A'' V
      = layerUniversalNormsSubtype A V ≫ fixedRepMap A A'' g (V : Subgroup G) := rfl

omit [TotallyDisconnectedSpace G] in
/-- **Mixed source-`\UN` right pairing square** (`.delta_left` right datum,
`\UN`-column analogue of `fixedTensorPairing_sq_right`).  The middle mixed pairing
`(jA ⊗ 𝟙) ≫ fixedTensorPairing φ_mid` postcomposed with the target fixed-layer map
`fixedRepMap SC.g` equals the column norm map `N_V(g) ⊗ 𝟙` followed by the `A''`
mixed pairing `(jA'' ⊗ 𝟙) ≫ fixedTensorPairing φ''`.  Combines
`fixedTensorPairing_sq_right` (fixed-layer square) with
`unNormImageRepHom_comp_layerUniversalNormsSubtype` (source-inclusion naturality).

Here `jA_i = layerUniversalNormsSubtype A_i V` is the source universal-norm
inclusion and `N_V(g) = unNormImageRepHom A A'' g V = (unSurjColumn A A'' g V).g`
is the column map. -/
-- blueprint.tex prop:profinite-cup-compat (iv) (source-`\UN` right SES pairing square)
theorem unLayerTensorPairing_sq_right (B : Rep ℤ G) {SC : ShortComplex (Rep ℤ G)}
    (A A'' : Rep ℤ G) (g : A ⟶ A'')
    (φ_mid : A ⊗ B ⟶ SC.X₂) (φ'' : A'' ⊗ B ⟶ SC.X₃)
    (hφ'' : φ_mid ≫ SC.g = MonoidalCategory.tensorHom g (𝟙 B) ≫ φ'')
    (V : OpenNormalSubgroup G) :
    (MonoidalCategory.tensorHom (layerUniversalNormsSubtype A V)
          (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫
        fixedTensorPairing A B SC.X₂ φ_mid (V : Subgroup G)) ≫
        fixedRepMap SC.X₂ SC.X₃ SC.g (V : Subgroup G)
      = MonoidalCategory.tensorHom (unNormImageRepHom A A'' g V)
            (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫
          (MonoidalCategory.tensorHom (layerUniversalNormsSubtype A'' V)
              (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫
            fixedTensorPairing A'' B SC.X₃ φ'' (V : Subgroup G)) := by
  have : (V : Subgroup G).Normal := V.isNormal'
  have hsq := fixedTensorPairing_sq_right
    (SA := ShortComplex.mk (0 : A ⟶ A) g (by simp)) (SC := SC) B φ_mid φ'' hφ''
    (V : Subgroup G)
  have hnat := unNormImageRepHom_comp_layerUniversalNormsSubtype A A'' g V
  dsimp only at hsq
  rw [Category.assoc, hsq, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    ← hnat]
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc]
omit [TotallyDisconnectedSpace G] in
/-- **Residual-inclusion naturality for the `\UN`-column left leg** (companion of
`unNormImageRepHom_comp_layerUniversalNormsSubtype`).  The column inclusion
`(unSurjColumn A A'' j V).f : A'(V) ↪ \UN_V(A)` followed by the universal-norm
inclusion `\UN_V(A) ↪ A^V` equals the residual coefficient inclusion
`resIncl = (unSurjColumnResidualLayerRepIso …).inv ≫ (flexibleFamilyResidual …).inclusion V`
into `(A')^V` followed by the fixed-point layer map `fixedRepMap A' A i V`.  This is
the underlying-value identity of the faithful layer iso; it feeds the LEFT pairing
square `hφ'L` of the `.delta_left` over the `\UN` column. -/
-- blueprint.tex cf:tate-les-lc(i) (residual layer inclusion natural under the column norm map)
theorem unSurjColumn_f_comp_layerUniversalNormsSubtype {k : Type} [CommRing k]
    (A' A A'' : Rep k G)
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (V : OpenNormalSubgroup G) :
    (unSurjColumn A A'' j V).f ≫ layerUniversalNormsSubtype A V
      = ((unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono V).inv ≫
          (flexibleFamilyResidual A' A A'' i j hij hexact hmono).inclusion V) ≫
        fixedRepMap A' A i (V : Subgroup G) := by
  rw [Category.assoc, Iso.eq_inv_comp]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro w
  -- the underlying-value API of the layer iso (verdict `restructured`), not its unfolding
  exact unSurjColumnResidualLayerRepIso_hom_coe A' A A'' i j hij hexact hmono V w

omit [TotallyDisconnectedSpace G] in
/-- **Mixed source-`\UN` left pairing square** (`.delta_left` left datum, companion of
`unLayerTensorPairing_sq_right`).  The column inclusion `(unSurjColumn A A'' g V).f`
followed by the middle mixed pairing equals the residual coefficient inclusion
`resIncl = (unSurjColumnResidualLayerRepIso …).inv ≫ (flexibleFamilyResidual …).inclusion V`
followed by the `A'` mixed pairing and the target fixed-layer map `fixedRepMap SC.f`.
Combines `fixedTensorPairing_sq_left` with
`unSurjColumn_f_comp_layerUniversalNormsSubtype`. -/
-- blueprint.tex prop:profinite-cup-compat (iv) (source-`\UN` left SES pairing square)
theorem unLayerTensorPairing_sq_left (B : Rep ℤ G) {SA SC : ShortComplex (Rep ℤ G)}
    (hSA : SA.ShortExact) (φ_mid : SA.X₂ ⊗ B ⟶ SC.X₂) (φ' : SA.X₁ ⊗ B ⟶ SC.X₁)
    (hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ_mid = φ' ≫ SC.f)
    (V : OpenNormalSubgroup G) :
    MonoidalCategory.tensorHom (unSurjColumn SA.X₂ SA.X₃ SA.g V).f
          (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫
        (MonoidalCategory.tensorHom (layerUniversalNormsSubtype SA.X₂ V)
            (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫
          (tensorCoeff SA.X₂ B (V : Subgroup G) ≫
            fixedRepMap (SA.X₂ ⊗ B) SC.X₂ φ_mid (V : Subgroup G)))
      = (MonoidalCategory.tensorHom
            ((unSurjColumnResidualLayerRepIso SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
                (CFT.Foundations.shortExact_function_exact hSA)
                ((Rep.mono_iff_injective _).1 hSA.mono_f) V).inv ≫
              (flexibleFamilyResidual SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
                (CFT.Foundations.shortExact_function_exact hSA)
                ((Rep.mono_iff_injective _).1 hSA.mono_f)).inclusion V)
            (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫
          (tensorCoeff SA.X₁ B (V : Subgroup G) ≫
            fixedRepMap (SA.X₁ ⊗ B) SC.X₁ φ' (V : Subgroup G))) ≫
        fixedRepMap SC.X₁ SC.X₂ SC.f (V : Subgroup G) := by
  have : (V : Subgroup G).Normal := V.isNormal'
  set resIncl :=
    (unSurjColumnResidualLayerRepIso SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
        (CFT.Foundations.shortExact_function_exact hSA)
        ((Rep.mono_iff_injective _).1 hSA.mono_f) V).inv ≫
      (flexibleFamilyResidual SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
        (CFT.Foundations.shortExact_function_exact hSA)
        ((Rep.mono_iff_injective _).1 hSA.mono_f)).inclusion V with hresIncl
  have hcomp := unSurjColumn_f_comp_layerUniversalNormsSubtype SA.X₁ SA.X₂ SA.X₃
    SA.f SA.g SA.zero (CFT.Foundations.shortExact_function_exact hSA)
    ((Rep.mono_iff_injective _).1 hSA.mono_f) V
  rw [← hresIncl] at hcomp
  have hsqL := fixedTensorPairing_sq_left (SA := SA) (SC := SC) B φ_mid φ' hφ'
    (V : Subgroup G)
  simp only [fixedTensorPairing] at hsqL
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id, hcomp,
    show MonoidalCategory.tensorHom
          (resIncl ≫ fixedRepMap SA.X₁ SA.X₂ SA.f (V : Subgroup G))
          (𝟙 (Rep.quotientToInvariants B (V : Subgroup G)))
        = MonoidalCategory.tensorHom resIncl (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫
          MonoidalCategory.tensorHom (fixedRepMap SA.X₁ SA.X₂ SA.f (V : Subgroup G))
            (𝟙 (Rep.quotientToInvariants B (V : Subgroup G)))
      from by rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id],
    Category.assoc, hsqL, ← Category.assoc]

-- `respectTransparency false`: like `profiniteLayerCup_delta_fst`, the
-- assembly composes the `profiniteLayerCup` unfolds, the `-2-2` source-`\UN` bridge, the
-- finite-layer-connecting↔`TateCohomology.δ` bridge and the finite `.delta_left`/functoriality of
-- `tateCup` across the `unLayerRep`/`layerUniversalNormsRep` and `S.map
-- QTI`/`Rep.quotientToInvariants`
-- defeq boundaries; no transport-API route covers the layer-defeq straddle (as in
-- `_delta_fst`/`_snd`).
set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] in
/-- **Per-cofinal-`V` universal-norm-column first-variable δ-Leibniz core**
(`prop:profinite-cup-compat` (iv), level-compact branch; `cf:tate-les-lc`(i)).

The level-compact analogue of `profiniteLayerCup_delta_fst`: the first-variable
δ-Leibniz square at a single cofinal level `V` where the source norm map `N_V(g)`
is surjective (`hV`), so the source universal-norm column `unSurjColumn A A'' g V`
is genuinely short exact; the target `SC` still uses its fixed-point layer
connecting map at `V ≤ UC`.

The source cup on `A''` is read on the universal-norm layer `\UN_V(A'')` (domain of
the finite-layer `TateCohomology.δ` of the column), reconciled into the fixed-point
`profiniteLayerCup A''` by precomposition with
`(tateCohomologyFunctor (i-1)).map (layerUniversalNormsSubtype A'' V)` (bridge
`-2-2`).  The source negative leg is the finite-layer
`TateCohomology.δ (unSurjColumn_shortExact …) (i-1)` post-composed with the residual
coefficient inclusion `(unSurjColumnResidualLayerRepIso …).inv ≫
(flexibleFamilyResidual …).inclusion V` into `Rep.quotientToInvariants A' V` (bridge `-2-1`), so
the `A'` source cup stays `profiniteLayerCup A'` on `Rep.quotientToInvariants`.

`hij/hexact/hmono` are the left-exactness data of the ambient sequence
`0 → A' →ᶠ A →ᵍ A''`; they select the residual coefficient bridge and must be the
*same* proofs the caller's `-2-1` peel emits (Prop-valued, so proof-irrelevant).

Proof deferred to `profinite-cup-8-6-1-1-2-3-1` (assembly): mirror
`profiniteLayerCup_delta_fst`'s proof with `hSA` swapped to
`unSurjColumn_shortExact A A'' g V hV`, the mixed pairing legs
(`unLayerTensorPairing_sq_right` and its left/residual companion) fed to
`(tateCup_isTateCup).delta_left`, and the `-2-1`/`-2-2` folds spliced at the
source-δ and `A''`-cup steps. -/
-- blueprint.tex prop:profinite-cup-compat (iv) / cf:tate-les-lc(i)
--   (per-cofinal-V universal-norm-column first-variable δ-Leibniz core)
-- Length (~170 lines): mirror of `profiniteLayerCup_delta_fst` over the `\UN` column.
-- Extracted here: the left pairing square `unLayerTensorPairing_sq_left` (the right one already
-- was); the `profiniteLayerCup` restatement became `rw [profiniteLayerCup]`. What remains is
-- the `.delta_left` application and its degree-cast bookkeeping (`hδ`, `hcast`), whose cost
-- is `profiniteLayerCup`'s `toNat`-cast type (construction; same diagnosis as `Compat.lean`;
-- filed as task `port-profinitecup-l47-1-2`, a degree-cast API for `profiniteLayerCup`).
-- Not circular.
lemma profiniteLayerCup_delta_fst_lc_core
    (B : Rep ℤ G) {SA SC : ShortComplex (Rep ℤ G)}
    (hSA : SA.ShortExact) (hSC : SC.ShortExact)
    (φ_mid : SA.X₂ ⊗ B ⟶ SC.X₂) (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ_mid = φ' ≫ SC.f)
    (hφ'' : φ_mid ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'')
    (UC : OpenNormalSubgroup G)
    (hC₁ : IsFixedBy SC.X₁ (UC : Subgroup G)) (hC₂ : IsFixedBy SC.X₂ (UC : Subgroup G))
    (hC₃ : IsFixedBy SC.X₃ (UC : Subgroup G))
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ (i - 1) + m)
    (V : OpenNormalSubgroup G) (hVC : V ≤ UC)
    (hV : UNNormImageSurjAt SA.X₂ SA.X₃ SA.g V) :
    MonoidalCategory.tensorHom
        ((tateCohomologyFunctor (i - 1)).map
          (layerUniversalNormsSubtype SA.X₃ V))
        (𝟙 (groupCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m.toNat)) ≫
      profiniteLayerCup SA.X₃ B SC.X₃ φ'' (i - 1) m hm hq V ≫
        (finiteLayerConnectingNatTrans SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq).app
            (Opposite.op ⟨V, hVC⟩) ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants SC.X₁ (V : Subgroup G)) d.toNat)
            (show ((i - 1) + m) + 1 = i + m by ring)) =
      MonoidalCategory.tensorHom
          (TateCohomology.δ (unSurjColumn_shortExact SA.X₂ SA.X₃ SA.g V hV) (i - 1)
            ≫ (tateCohomologyFunctor ((i - 1) + 1)).map
                ((unSurjColumnResidualLayerRepIso SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
                    (CFT.Foundations.shortExact_function_exact hSA)
                    ((Rep.mono_iff_injective _).1 hSA.mono_f) V).inv ≫
                  (flexibleFamilyResidual SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
                    (CFT.Foundations.shortExact_function_exact hSA)
                    ((Rep.mono_iff_injective _).1 hSA.mono_f)).inclusion V)
            ≫ eqToHom (show
                tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) ((i - 1) + 1)
                  = tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) i by
                rw [show (i - 1) + 1 = i from by ring]))
          (𝟙 (groupCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m.toNat)) ≫
        profiniteLayerCup SA.X₁ B SC.X₁ φ' i m hm (by omega) V := by
  -- `hi` is part of the `port-source` statement but unused by this proof (TechDebt Part II
  -- §21: an unused hypothesis is silenced by a use, not renamed).
  have _ := hi
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero ((i - 1) + m).toNat := ⟨by omega⟩
  have : NeZero (i + m).toNat := ⟨by omega⟩
  have : NeZero (((i - 1) + m) + 1).toNat := ⟨by omega⟩
  have : (V : Subgroup G).Normal := V.isNormal'
  -- The residual coefficient inclusion `A'(V) ⊆ (A')^V` (bridge `-2-1`).
  set resIncl :=
    (unSurjColumnResidualLayerRepIso SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
        (CFT.Foundations.shortExact_function_exact hSA)
        ((Rep.mono_iff_injective _).1 hSA.mono_f) V).inv ≫
      (flexibleFamilyResidual SA.X₁ SA.X₂ SA.X₃ SA.f SA.g SA.zero
        (CFT.Foundations.shortExact_function_exact hSA)
        ((Rep.mono_iff_injective _).1 hSA.mono_f)).inclusion V with hresIncl
  -- Source SES: the genuinely-exact universal-norm column; target SES: the finite layer.
  have hSAWe := unSurjColumn_shortExact SA.X₂ SA.X₃ SA.g V hV
  have hSCWe := layerShortExact SC hSC UC hC₁ hC₂ hC₃ V hVC
  -- LEFT pairing square for `.delta_left` over the `\UN` column (mixed source legs).
  have hφ'L := unLayerTensorPairing_sq_left B hSA φ_mid φ' hφ' V
  -- RIGHT pairing square for `.delta_left`: the landed mixed source-`\UN` right square.
  have hφ''L := unLayerTensorPairing_sq_right B SA.X₂ SA.X₃ SA.g φ_mid φ'' hφ'' V
  -- Finite-group first-variable Tate δ-Leibniz over the `\UN` column at `G/V`.
  have key := (tateCup_isTateCup (k := ℤ) (G := G ⧸ (V : Subgroup G))).delta_left
    hSAWe hSCWe (Rep.quotientToInvariants B (V : Subgroup G))
    (MonoidalCategory.tensorHom (layerUniversalNormsSubtype SA.X₂ V)
        (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫
      (tensorCoeff SA.X₂ B (V : Subgroup G) ≫
        fixedRepMap (SA.X₂ ⊗ B) SC.X₂ φ_mid (V : Subgroup G)))
    (MonoidalCategory.tensorHom resIncl (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫
      (tensorCoeff SA.X₁ B (V : Subgroup G) ≫
        fixedRepMap (SA.X₁ ⊗ B) SC.X₁ φ' (V : Subgroup G)))
    (MonoidalCategory.tensorHom (layerUniversalNormsSubtype SA.X₃ V)
        (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫
      (tensorCoeff SA.X₃ B (V : Subgroup G) ≫
        fixedRepMap (SA.X₃ ⊗ B) SC.X₃ φ'' (V : Subgroup G)))
    hφ'L hφ''L (i - 1) m
  -- Source-cup reconciliation `-2-1` companion at the level of `tateCup`: fold `resIncl`
  -- into the pairing via `tateCup` source functoriality (`cup:tate`(i)).
  have hfunc :
      MonoidalCategory.tensorHom
          ((tateCohomologyFunctor ((i - 1) + 1)).map resIncl)
          (𝟙 (tateCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m)) ≫
        tateCup (Rep.quotientToInvariants SA.X₁ (V : Subgroup G))
            (Rep.quotientToInvariants B (V : Subgroup G))
            (Rep.quotientToInvariants SC.X₁ (V : Subgroup G))
            (tensorCoeff SA.X₁ B (V : Subgroup G) ≫
              fixedRepMap (SA.X₁ ⊗ B) SC.X₁ φ' (V : Subgroup G)) ((i - 1) + 1) m
      = tateCup ((unSurjColumn SA.X₂ SA.X₃ SA.g V).X₁) (Rep.quotientToInvariants B (V : Subgroup G))
            (Rep.quotientToInvariants SC.X₁ (V : Subgroup G))
            (MonoidalCategory.tensorHom resIncl (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫
              (tensorCoeff SA.X₁ B (V : Subgroup G) ≫
                fixedRepMap (SA.X₁ ⊗ B) SC.X₁ φ' (V : Subgroup G))) ((i - 1) + 1) m := by
    have h := tateCup_map_comp ((unSurjColumn SA.X₂ SA.X₃ SA.g V).X₁)
      (Rep.quotientToInvariants SA.X₁ (V : Subgroup G))
          (Rep.quotientToInvariants B (V : Subgroup G))
      (Rep.quotientToInvariants B (V : Subgroup G))
          (Rep.quotientToInvariants SC.X₁ (V : Subgroup G)) resIncl
      (𝟙 (Rep.quotientToInvariants B (V : Subgroup G)))
      (tensorCoeff SA.X₁ B (V : Subgroup G) ≫
        fixedRepMap (SA.X₁ ⊗ B) SC.X₁ φ' (V : Subgroup G)) ((i - 1) + 1) m
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  -- Fold `hfunc` and `key` into the `Rep.quotientToInvariants`-object first-variable δ-Leibniz
  -- `keyF'`.
  have keyF' :
      MonoidalCategory.tensorHom
          (TateCohomology.δ hSAWe (i - 1) ≫
            (tateCohomologyFunctor ((i - 1) + 1)).map resIncl)
          (𝟙 (tateCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m)) ≫
        tateCup (Rep.quotientToInvariants SA.X₁ (V : Subgroup G))
            (Rep.quotientToInvariants B (V : Subgroup G))
            (Rep.quotientToInvariants SC.X₁ (V : Subgroup G))
            (tensorCoeff SA.X₁ B (V : Subgroup G) ≫
              fixedRepMap (SA.X₁ ⊗ B) SC.X₁ φ' (V : Subgroup G)) ((i - 1) + 1) m
      = tateCup (layerUniversalNormsRep SA.X₃ V) (Rep.quotientToInvariants B (V : Subgroup G))
            (Rep.quotientToInvariants SC.X₃ (V : Subgroup G))
            (MonoidalCategory.tensorHom (layerUniversalNormsSubtype SA.X₃ V)
                (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))) ≫
              (tensorCoeff SA.X₃ B (V : Subgroup G) ≫
                fixedRepMap (SA.X₃ ⊗ B) SC.X₃ φ'' (V : Subgroup G))) (i - 1) m ≫
          TateCohomology.δ hSCWe ((i - 1) + m) ≫
            eqToHom (show
                tateCohomology (Rep.quotientToInvariants SC.X₁ (V : Subgroup G))
                    (((i - 1) + m) + 1)
                  = tateCohomology (Rep.quotientToInvariants SC.X₁ (V : Subgroup G))
                      (((i - 1) + 1) + m) by
              rw [show ((i - 1) + m) + 1 = ((i - 1) + 1) + m from by ring]) := by
    rw [show MonoidalCategory.tensorHom
            (TateCohomology.δ hSAWe (i - 1) ≫
              (tateCohomologyFunctor ((i - 1) + 1)).map resIncl)
            (𝟙 (tateCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m))
          = MonoidalCategory.tensorHom (TateCohomology.δ hSAWe (i - 1))
              (𝟙 (tateCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m)) ≫
            MonoidalCategory.tensorHom
              ((tateCohomologyFunctor ((i - 1) + 1)).map resIncl)
              (𝟙 (tateCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m))
        from by rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id],
      Category.assoc, hfunc]
    exact key
  -- Connecting-map ↔ Tate-δ bridge on the target (`SC`) factor.
  have brC := finiteLayerConnecting_isoGroupCohomology SC hSC UC hC₁ hC₂ hC₃
    ((i - 1) + m) hq V hVC
  -- Rewrite the LHS source-`A₃` cup via the `-2-2` bridge and unfold the RHS cup.
  rw [reassoc_of%
      (profiniteLayerCup_unLayer_source_inclusion SA.X₃ B SC.X₃ φ'' (i - 1) m hm hq V),
    profiniteLayerCup]
  rw [reassoc_of% brC]
  rw [isoGroupCohomology_hom_eqToHom_congr (Rep.quotientToInvariants SC.X₁ (V : Subgroup G))
      (show ((((i - 1) + m) + 1).toNat) = (i + m).toNat by omega)]
  rw [reassoc_of% MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.comp_id, Category.id_comp, eqToHom_trans_assoc]
  -- Expose the `B`-bridge whiskered prefix and the first-variable degree cast.
  have hδ :
      MonoidalCategory.tensorHom
          (TateCohomology.δ hSAWe (i - 1) ≫
            (tateCohomologyFunctor ((i - 1) + 1)).map resIncl ≫
            eqToHom (show
                tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) ((i - 1) + 1)
                  = tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) i by
                rw [show (i - 1) + 1 = i from by ring]))
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B (V : Subgroup G))
              m.toNat).inv ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)]))
      = MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (layerUniversalNormsRep SA.X₃ V) (i - 1)))
            ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B (V : Subgroup G))
                m.toNat).inv ≫
              eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
          MonoidalCategory.tensorHom
            (TateCohomology.δ hSAWe (i - 1) ≫
              (tateCohomologyFunctor ((i - 1) + 1)).map resIncl ≫
              eqToHom (show
                  tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) ((i - 1) + 1)
                    = tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) i by
                  rw [show (i - 1) + 1 = i from by ring]))
            (𝟙 (tateCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [hδ]
  simp only [Category.assoc]
  have hcast :
      MonoidalCategory.tensorHom
          (TateCohomology.δ hSAWe (i - 1) ≫
            (tateCohomologyFunctor ((i - 1) + 1)).map resIncl ≫
            eqToHom (show
                tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) ((i - 1) + 1)
                  = tateCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) i by
                rw [show (i - 1) + 1 = i from by ring]))
          (𝟙 (tateCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m))
      = MonoidalCategory.tensorHom
            (TateCohomology.δ hSAWe (i - 1) ≫
              (tateCohomologyFunctor ((i - 1) + 1)).map resIncl)
            (𝟙 (tateCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m)) ≫
          MonoidalCategory.tensorHom
            (tateDegCast (Rep.quotientToInvariants SA.X₁ (V : Subgroup G))
              (show (i - 1) + 1 = i from by ring))
            (𝟙 (tateCohomology (Rep.quotientToInvariants B (V : Subgroup G)) m)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, tateDegCast,
      Category.assoc]
  rw [hcast]
  simp only [Category.assoc]
  rw [reassoc_of% (tateCup_degCast_left (Rep.quotientToInvariants SA.X₁ (V : Subgroup G))
      (Rep.quotientToInvariants B (V : Subgroup G))
          (Rep.quotientToInvariants SC.X₁ (V : Subgroup G))
      (tensorCoeff SA.X₁ B (V : Subgroup G) ≫
        fixedRepMap (SA.X₁ ⊗ B) SC.X₁ φ' (V : Subgroup G))
      (show (i - 1) + 1 = i from by ring) m)]
  rw [reassoc_of% keyF']
  simp only [tateDegCast, eqToHom_trans_assoc]

end CFT.ProfiniteCup
