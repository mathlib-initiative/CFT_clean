/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.LayerHomTNPosPerU
import CFT.ClassFormations.HomLayerCoeffReductionInfNat

/-!
# Per-transition naturality of the Hom-side reduction factor (`i ≥ 2`)

This module discharges `class-formations-8-3-1-1-1-1-4-1-2`, the second half of the
Hom-side reduction-factor naturality (`class-formations-8-3-1-1-1-1-4-1`): the
`Ĥⁱ ↔ Hⁱ` comparison square under inflation, and the final assembly of the full
per-transition naturality lemma for
`CFT.ClassFormations.homSidePosLayerReductionEquiv`.

Recall that `homSidePosLayerReductionEquiv A hA i hi U`
(`CFT/ClassFormations/LayerHomTNPosPerU.lean`) is the `Multiplicative`/additive
packaging of the composite iso
```
hom1  : Hⁱ(G/U, Hom(A,C)^U) ≅ Ĥⁱ(G/U, Hom(A,C)^U)   (tateCohomologyIsoGroupCohomology, i ≥ 1)
homcast : degree relabel (i.toNat : ℤ) = i          (INERT eqToIso)
homred : Ĥⁱ(G/U, Hom(A,C)^U) ≅ Ĥⁱ(Γ/N, Hom(A^W,C^W)^N)  (homLayerCoeffReductionCohomologyIso)
```
with `W = posLayerRedW A hA U`.  We expose this composite as the top-level iso
`homSidePosLayerReductionIso` (definitionally equal to the packaged equiv, via
`homSidePosLayerReductionEquiv_eq`), state and prove:

* `homLayerHatComparison_naturality_inf` — **deliverable 1**, the `Ĥⁱ ↔ Hⁱ`
  comparison square: the `hom1 ≫ homcast` comparison factor intertwines the
  ordinary finite-layer inflation `CFT.ProfiniteCohomology.inflationMap` (source,
  `finiteLayerSystem` transition) with the source Tate inflation
  `homLayerSourceInflation` (target, `Ĥⁱ` level).  Since `homLayerSourceInflation`
  is *defined* as the `Ĥⁱ`-conjugate of `inflationMap`, this reduces to
  `eqToHom`/iso cancellation (`homLayerSourceInflation_eq`).

* `homSidePosLayerReductionIso_hom_naturality` — the assembled morphism-level
  square: `finiteLayerSystem` inflation on the source, reduced-target inflation
  `homLayerReducedInflation` (`class-formations-8-3-1-1-1-1-4-1-1`) on the target.
  Proved by composing deliverable 1 with the landed coefficient-reduction square
  `homLayerCoeffReductionCohomologyIso_naturality_inf`.

* `homSidePosLayerReductionEquiv_naturality` — **deliverable 2**, the assembled
  per-transition naturality of `homSidePosLayerReductionEquiv` in the
  `Multiplicative` function-application form consumed by
  `class-formations-8-3-1-1-2` (and by `-4-2` as the shared source-side reduced
  Hom-layer transition).  The reduction group varies (`W_U` vs `W_K`), threaded by
  `posLayerRedW_le_of_unop_le`.
-/

open CategoryTheory Rep Opposite CFT.ProfiniteCohomology
open CFT.ProfiniteCohomology (IsDiscrete IsFixedBy inflationMap)
open CFT.Foundations (tateCohomologyIsoGroupCohomology)

namespace CFT.ClassFormations

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
set_option backward.isDefEq.respectTransparency false in
/-- **Deliverable 1: the `Ĥⁱ ↔ Hⁱ` comparison square under inflation** (`i ≥ 2`).

For `K ≤ U`, the comparison factor `hom1 ≫ homcast` of
`homSidePosLayerReductionEquiv` — the ordinary↔Tate comparison
`tateCohomologyIsoGroupCohomology` (`i ≥ 1`) followed by the inert degree relabel
`(i.toNat : ℤ) = i` — intertwines the **ordinary** finite-layer inflation
`CFT.ProfiniteCohomology.inflationMap` (the `finiteLayerSystem` transition at
degree `i.toNat`, source) with the **source Tate inflation**
`homLayerSourceInflation` (target).

Since `homLayerSourceInflation` is *defined* (`homLayerSourceInflation_eq`) as the
`Ĥⁱ`-conjugate of `inflationMap` via `tateCohomologyIsoGroupCohomology` at both
ends plus the degree cast, the square is pure `eqToHom`/iso cancellation. -/
-- blueprint.tex profinite-cohom:colim / tn:nakayama-tate (Hom form) — Ĥⁱ↔Hⁱ comparison square
theorem homLayerHatComparison_naturality_inf (C : Rep ℤ G) (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G)) (i : ℤ) (hi : 2 ≤ i) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    haveI : NeZero i.toNat := ⟨by omega⟩
    inflationMap (A := (Rep.ihom A).obj C) hUK i.toNat
        ≫ ((tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants ((Rep.ihom A).obj C) (K : Subgroup G)) i.toNat).symm.hom
            ≫ eqToHom (show tateCohomology
                  (Rep.quotientToInvariants ((Rep.ihom A).obj C) (K : Subgroup G)) (i.toNat : ℤ)
                = (_root_.tateCohomologyFunctor i).obj
                    (Rep.quotientToInvariants ((Rep.ihom A).obj C) (K : Subgroup G)) by
                rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ i)]))
      = ((tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) i.toNat).symm.hom
            ≫ eqToHom (show tateCohomology
                  (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) (i.toNat : ℤ)
                = (_root_.tateCohomologyFunctor i).obj
                    (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G)) by
                rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ i)]))
        ≫ homLayerSourceInflation A C U K hUK i hi := by
  let : (U : Subgroup G).Normal := U.isNormal'
  let : (K : Subgroup G).Normal := K.isNormal'
  have : NeZero i.toNat := ⟨by omega⟩
  rw [homLayerSourceInflation_eq]
  simp only [Iso.symm_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.inv_hom_id_assoc]

/-- **The Hom-side reduction factor as a top-level iso.**  Definitionally the
composite iso underlying `homSidePosLayerReductionEquiv A hA i hi U`
(comparison `hom1`, degree relabel `homcast`, coefficient reduction `homred`);
`homSidePosLayerReductionEquiv_eq` records that identification.  Exposed so its
inflation naturality can be stated and proved at the morphism level. -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side reduction factor as iso, i ≥ 2)
noncomputable def homSidePosLayerReductionIso (C : Rep ℤ G) (hA : IsDiscrete A) (i : ℤ)
    (hi : 2 ≤ i)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj U ≅
      (_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants
              ((Rep.ihom (Rep.quotientToInvariants A (posLayerRedW A hA U : Subgroup G))).obj
                (Rep.quotientToInvariants C (posLayerRedW A hA U : Subgroup G)))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G)))) :=
  letI : (posLayerRedW A hA U : Subgroup G).Normal := (posLayerRedW A hA U).isNormal'
  letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  haveI : NeZero i.toNat := ⟨by omega⟩
  (tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G)) i.toNat).symm ≪≫
    eqToIso (by rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ i)]) ≪≫
    homLayerCoeffReductionCohomologyIso A C U.unop (posLayerRedW A hA U)
      (posLayerRedW_isFixedBy A hA U) (posLayerRedW_le A hA U) i

omit [Module.Free ℤ A] in
/-- `homSidePosLayerReductionEquiv` is the additive/`Multiplicative` packaging of
the composite iso `homSidePosLayerReductionIso`.  Definitional (`rfl`). -/
theorem homSidePosLayerReductionEquiv_eq (C : Rep ℤ G) (hA : IsDiscrete A) (i : ℤ)
    (hi : 2 ≤ i)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    homSidePosLayerReductionEquiv A hA i hi U
      = AddEquiv.toMultiplicative
          (homSidePosLayerReductionIso A C hA i hi U).toLinearEquiv.toAddEquiv := by
  rfl

omit [Module.Free ℤ A] in
-- BUMP: A.1 (`respectTransparency.types`): `(finiteLayerSystem …).obj U ≡
-- groupCohomology (Rep.quotientToInvariants …) n` seam.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Unfolding of `homSidePosLayerReductionIso.hom`** into its two grouped
factors: the comparison `hom1 ≫ homcast` (`= (tateCohomologyIsoGroupCohomology
…).symm.hom ≫ eqToHom …`) followed by the coefficient-reduction
`homLayerCoeffReductionCohomologyIso.hom`.  The grouping matches
`homLayerHatComparison_naturality_inf` and
`homLayerCoeffReductionCohomologyIso_naturality_inf` for the assembly. -/
theorem homSidePosLayerReductionIso_hom_eq (C : Rep ℤ G) (hA : IsDiscrete A) (i : ℤ)
    (hi : 2 ≤ i)
    (U : (OpenNormalSubgroup G)ᵒᵖ) :
    letI : (posLayerRedW A hA U : Subgroup G).Normal := (posLayerRedW A hA U).isNormal'
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    haveI : NeZero i.toNat := ⟨by omega⟩
    (homSidePosLayerReductionIso A C hA i hi U).hom
      = ((tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G))
                i.toNat).symm.hom
            ≫ eqToHom (show tateCohomology
                  (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G))
                    (i.toNat : ℤ)
                = (_root_.tateCohomologyFunctor i).obj
                    (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G)) by
                rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ i)]))
        ≫ (homLayerCoeffReductionCohomologyIso A C U.unop (posLayerRedW A hA U)
            (posLayerRedW_isFixedBy A hA U) (posLayerRedW_le A hA U) i).hom := by
  rw [homSidePosLayerReductionIso, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, ← Category.assoc]

/-- **Assembled morphism-level naturality square of the Hom-side reduction
factor** (`i ≥ 2`).  For a transition `f : U ⟶ K` (`K.unop ≤ U.unop`), the reduction
iso intertwines the ordinary `finiteLayerSystem ((Rep.ihom A).obj C) i.toNat`
inflation transition on the source and the reduced-target inflation transition
`homLayerReducedInflation` (`class-formations-8-3-1-1-1-1-4-1-1`) on the target,
across the varying reduction groups `W_U = posLayerRedW A hA U` and
`W_K = posLayerRedW A hA K` (`W_K ≤ W_U` via `posLayerRedW_le_of_unop_le`).

Proof: unfold `homSidePosLayerReductionIso.hom` into `comparison ≫ homred.hom`
(`homSidePosLayerReductionIso_hom_eq`), then compose deliverable 1
(`homLayerHatComparison_naturality_inf`) with the landed coefficient-reduction
square (`homLayerCoeffReductionCohomologyIso_naturality_inf`). -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side reduction factor naturality, morphism form)
theorem homSidePosLayerReductionIso_hom_naturality (C : Rep ℤ G) (hA : IsDiscrete A)
    (i : ℤ) (hi : 2 ≤ i) {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) :
    (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).map f
        ≫ (homSidePosLayerReductionIso A C hA i hi K).hom
      = (homSidePosLayerReductionIso A C hA i hi U).hom
        ≫ homLayerReducedInflation A C U.unop K.unop (posLayerRedW A hA U) (posLayerRedW A hA K)
            (leOfHom f.unop) (posLayerRedW_le_of_unop_le A hA (leOfHom f.unop))
            (posLayerRedW_isFixedBy A hA U) i hi := by
  have h1 := homLayerHatComparison_naturality_inf A C U.unop K.unop (leOfHom f.unop) i hi
  have h2 := homLayerCoeffReductionCohomologyIso_naturality_inf A C U.unop K.unop
    (posLayerRedW A hA U) (posLayerRedW A hA K) (leOfHom f.unop)
    (posLayerRedW_le_of_unop_le A hA (leOfHom f.unop))
    (posLayerRedW_le A hA U) (posLayerRedW_le A hA K) (posLayerRedW_isFixedBy A hA U) i hi
  rw [homSidePosLayerReductionIso_hom_eq, homSidePosLayerReductionIso_hom_eq]
  change inflationMap (A := (Rep.ihom A).obj C) (leOfHom f.unop) i.toNat ≫ _ = _
  rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]

/-- **Deliverable 2: assembled per-transition naturality of
`homSidePosLayerReductionEquiv`** (`i ≥ 2`), in `Multiplicative`
function-application form.

For a transition `f : U ⟶ K` in `(OpenNormalSubgroup G)ᵒᵖ` (so `K.unop ≤ U.unop`),
the reduction equiv intertwines
  * on the **source**, the `finiteLayerSystem ((Rep.ihom A).obj C) i.toNat`
    inflation transition `((finiteLayerSystem …).map f).hom.toAddMonoidHom.toMultiplicative`
    (the `Ĥⁱ = Hⁱ` ordinary-cohomology inflation, matching
    `homSidePosFiniteLayerFunctor.map`), and
  * on the **target**, the reduced-target inflation transition
    `homLayerReducedInflation` (`class-formations-8-3-1-1-1-1-4-1-1`), across the
    varying reduction groups `W_U` vs `W_K`.

This is the "reduction factor" input consumed by `class-formations-8-3-1-1-2` for
the overall `layerNakayamaTatePosNatIso` naturality (and by `-4-2` as the shared
source-side reduced Hom-layer transition).  Reduces to the morphism-level square
`homSidePosLayerReductionIso_hom_naturality` via the `_eq` bridge and
`AddEquiv.toMultiplicative`/`ofAdd`/`toAdd` bookkeeping. -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side reduction factor naturality, i ≥ 2)
theorem homSidePosLayerReductionEquiv_naturality (C : Rep ℤ G) (hA : IsDiscrete A)
    (i : ℤ) (hi : 2 ≤ i) {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (x : Multiplicative ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj U)) :
    homSidePosLayerReductionEquiv A hA i hi K
        (((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).map f).hom.toAddMonoidHom
          |>.toMultiplicative x)
      = (homLayerReducedInflation A C U.unop K.unop (posLayerRedW A hA U) (posLayerRedW A hA K)
            (leOfHom f.unop) (posLayerRedW_le_of_unop_le A hA (leOfHom f.unop))
            (posLayerRedW_isFixedBy A hA U) i hi).hom.toAddMonoidHom.toMultiplicative
          (homSidePosLayerReductionEquiv A hA i hi U x) := by
  have hnat := homSidePosLayerReductionIso_hom_naturality A C hA i hi f
  have key := congrArg (fun m => (ModuleCat.Hom.hom m) (Multiplicative.toAdd x)) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at key
  rw [homSidePosLayerReductionEquiv_eq A C, homSidePosLayerReductionEquiv_eq A C]
  simp only [AddEquiv.toMultiplicative_apply_apply, AddMonoidHom.coe_toMultiplicative,
    LinearEquiv.coe_toAddEquiv, Function.comp_apply, toAdd_ofAdd]
  exact congrArg Multiplicative.ofAdd key

end CFT.ClassFormations
