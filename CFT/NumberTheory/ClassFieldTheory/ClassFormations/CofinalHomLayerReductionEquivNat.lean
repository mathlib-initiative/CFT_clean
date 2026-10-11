/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomLayerReductionEquivNat


/-!
# Per-transition naturality of the **cofinal** Hom-side reduction factor (`i ≥ 2`)

This module discharges `class-formations-8-1-1-1-2-1-3-1-2-1-1-1-2`: the
per-transition naturality of the reduction/degree-relabel factor
`ClassFieldTheory.cofinalHomSidePosLayerReductionEquiv`
(`CFT/ClassFormations/CofinalLayerHomTNPos.lean`, factor `f1` of the cofinal
positive-degree layer duality `cofinalHomSidePosLayerPontryaginEquiv`), mirroring
the all-`U` lemma `homSidePosLayerReductionEquiv_naturality`
(`CFT/ClassFormations/HomLayerReductionEquivNat.lean`).

On the **cofinal trivializing subsystem** (both endpoints `U.unop`, `K.unop`
trivialize `A`, i.e. `A^U = A`, `A^K = A`) the reduction group is `U.unop` itself
(rather than the all-`U` `posLayerRedW A hA U`), so the induced normal subgroup
`N = U.unop.map (mk' U.unop)` acts trivially and the coefficient/degree reduction
`homLayerCoeffReductionCohomologyIso` is applied at `W = U.unop` (Noether-III
collapse).  Consequently the reduction iso `cofinalHomSidePosLayerReductionEquiv`
is *structurally identical* to the all-`U` `homSidePosLayerReductionIso` but with
the reduction group specialised to `U.unop`, and the whole per-transition square
reuses the same two building blocks:

* `homLayerHatComparison_naturality_inf` — the `Ĥⁱ ↔ Hⁱ` comparison square under
  inflation (from `HomLayerCoeffReductionInfNat` via `HomLayerReductionEquivNat`),
  and
* `homLayerCoeffReductionCohomologyIso_naturality_inf` — the coefficient-reduction
  inflation square, specialised at `W_U = U.unop`, `W_K = K.unop`.

## Main results

* `cofinalHomSidePosLayerReductionIso` — the cofinal reduction factor as a
  top-level iso (definitionally the composite underlying
  `cofinalHomSidePosLayerReductionEquiv`).
* `cofinalHomSidePosLayerReductionEquiv_eq` — the `rfl` bridge to the equiv.
* `cofinalHomSidePosLayerReductionIso_hom_eq` — unfolding of `.hom` into the two
  grouped factors.
* `cofinalHomSidePosLayerReductionIso_hom_naturality` — the assembled
  morphism-level square.
* `cofinalHomSidePosLayerReductionEquiv_naturality` — **the deliverable**, the
  per-transition naturality in `Multiplicative` function-application form,
  intertwining the `finiteLayerSystem` inflation transition on the source with the
  reduced Hom-side transition `cofinalHomSidePosLayerReducedHomTransition` on the
  target.
-/

@[expose] public section

open CategoryTheory Rep Opposite ContinuousCohomology
open ContinuousCohomology (IsDiscrete IsFixedBy inflationMap)
open TateCohomology (tateCohomologyIsoGroupCohomology)

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]

/-- **The cofinal Hom-side reduction factor as a top-level iso** (`i ≥ 2`).
Definitionally the composite iso underlying
`cofinalHomSidePosLayerReductionEquiv A i hi U hAU`
(`CFT/ClassFormations/CofinalLayerHomTNPos.lean`): the ordinary↔Tate comparison
`tateCohomologyIsoGroupCohomology` (`i ≥ 1`), the inert degree relabel
`(i.toNat : ℤ) = i`, and the coefficient reduction
`homLayerCoeffReductionCohomologyIso` applied at reduction group `W = U.unop`
(Noether-III collapse on the cofinal trivializing subsystem).  Mirrors the all-`U`
`homSidePosLayerReductionIso` with `posLayerRedW A hA U` replaced by `U.unop`. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal Hom-side reduction factor as iso, i ≥ 2)
noncomputable def cofinalHomSidePosLayerReductionIso (C : Rep ℤ G) (i : ℤ)
    (hi : 2 ≤ i)
    (U : (OpenNormalSubgroup G)ᵒᵖ) (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj U ≅
      (_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants
            ((Rep.ihom (Rep.quotientToInvariants A (U.unop : Subgroup G))).obj
              (Rep.quotientToInvariants C (U.unop : Subgroup G)))
              ((U.unop : Subgroup G).map
                (QuotientGroup.mk' (U.unop : Subgroup G)))) :=
  letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
  haveI : NeZero i.toNat := ⟨by omega⟩
  (tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G)) i.toNat).symm ≪≫
    eqToIso (by rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ i)]) ≪≫
    homLayerCoeffReductionCohomologyIso A C U.unop U.unop hAU (le_refl _) i

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- `cofinalHomSidePosLayerReductionEquiv` is the additive/`Multiplicative`
packaging of the composite iso `cofinalHomSidePosLayerReductionIso`.  Definitional
(`rfl`). -/
theorem cofinalHomSidePosLayerReductionEquiv_eq (C : Rep ℤ G) (i : ℤ) (hi : 2 ≤ i)
    (U : (OpenNormalSubgroup G)ᵒᵖ) (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    cofinalHomSidePosLayerReductionEquiv (C := C) A i hi U hAU
      = AddEquiv.toMultiplicative
          (cofinalHomSidePosLayerReductionIso A C i hi U hAU).toLinearEquiv.toAddEquiv := by
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Unfolding of `cofinalHomSidePosLayerReductionIso.hom`** into its two grouped
factors: the comparison `(tateCohomologyIsoGroupCohomology …).symm.hom ≫ eqToHom …`
followed by the coefficient-reduction `homLayerCoeffReductionCohomologyIso.hom` at
`W = U.unop`.  The grouping matches `homLayerHatComparison_naturality_inf` and
`homLayerCoeffReductionCohomologyIso_naturality_inf` for the assembly. -/
theorem cofinalHomSidePosLayerReductionIso_hom_eq (C : Rep ℤ G) (i : ℤ) (hi : 2 ≤ i)
    (U : (OpenNormalSubgroup G)ᵒᵖ) (hAU : IsFixedBy A (U.unop : Subgroup G)) :
    letI : (U.unop : Subgroup G).Normal := (U.unop).isNormal'
    haveI : NeZero i.toNat := ⟨by omega⟩
    (cofinalHomSidePosLayerReductionIso A C i hi U hAU).hom
      = ((tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants ((Rep.ihom A).obj C)
                (U.unop : Subgroup G)) i.toNat).symm.hom
            ≫ eqToHom (show tateCohomology
                  (Rep.quotientToInvariants ((Rep.ihom A).obj C)
                    (U.unop : Subgroup G)) (i.toNat : ℤ)
                = (_root_.tateCohomologyFunctor i).obj
                    (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U.unop : Subgroup G)) by
                rw [Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ i)]))
        ≫ (homLayerCoeffReductionCohomologyIso A C U.unop U.unop hAU (le_refl _) i).hom := by
  rw [cofinalHomSidePosLayerReductionIso, Iso.trans_hom, Iso.trans_hom, eqToIso.hom,
    ← Category.assoc]

omit [TotallyDisconnectedSpace G] in
/-- **Assembled morphism-level naturality square of the cofinal Hom-side reduction
factor** (`i ≥ 2`).  For a transition `f : U ⟶ K` of
`((trivializingProperty A).FullSubcategory)ᵒᵖ`-shape (`K.unop ≤ U.unop`, both
trivializing `A`), the reduction iso intertwines the ordinary
`finiteLayerSystem ((Rep.ihom A).obj C) i.toNat` inflation transition on the source
and the reduced-target inflation transition `homLayerReducedInflation` on the
target, at the cofinal reduction groups `W_U = U.unop`, `W_K = K.unop`.

Proof: unfold `.hom` into `comparison ≫ homred.hom`
(`cofinalHomSidePosLayerReductionIso_hom_eq`), then compose
`homLayerHatComparison_naturality_inf` with the coefficient-reduction square
`homLayerCoeffReductionCohomologyIso_naturality_inf` specialised at `U.unop`,
`K.unop`. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal Hom-side reduction naturality, morphism form)
theorem cofinalHomSidePosLayerReductionIso_hom_naturality (C : Rep ℤ G)
    (i : ℤ) (hi : 2 ≤ i) {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) (hAK : IsFixedBy A (K.unop : Subgroup G)) :
    (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).map f
        ≫ (cofinalHomSidePosLayerReductionIso A C i hi K hAK).hom
      = (cofinalHomSidePosLayerReductionIso A C i hi U hAU).hom
        ≫ homLayerReducedInflation A C U.unop K.unop U.unop K.unop
            (leOfHom f.unop) (leOfHom f.unop) hAU i hi := by
  have h1 := homLayerHatComparison_naturality_inf A C U.unop K.unop (leOfHom f.unop) i hi
  have h2 := homLayerCoeffReductionCohomologyIso_naturality_inf A C U.unop K.unop
    U.unop K.unop (leOfHom f.unop) (leOfHom f.unop) (le_refl _) (le_refl _) hAU i hi
  rw [cofinalHomSidePosLayerReductionIso_hom_eq, cofinalHomSidePosLayerReductionIso_hom_eq]
  change inflationMap (A := (Rep.ihom A).obj C) (leOfHom f.unop) i.toNat ≫ _ = _
  rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]

omit [TotallyDisconnectedSpace G] in
/-- **The deliverable: assembled per-transition naturality of
`cofinalHomSidePosLayerReductionEquiv`** (`i ≥ 2`), in `Multiplicative`
function-application form.

For a transition `f : U ⟶ K` in `(OpenNormalSubgroup G)ᵒᵖ` (`K.unop ≤ U.unop`) on
the cofinal trivializing subsystem (`hAU : A^U = A`, `hAK : A^K = A`), the reduction
equiv intertwines
  * on the **source**, the `finiteLayerSystem ((Rep.ihom A).obj C) i.toNat`
    inflation transition (the `Ĥⁱ = Hⁱ` ordinary-cohomology inflation), and
  * on the **target**, the reduced Hom-side transition
    `cofinalHomSidePosLayerReducedHomTransition`
    (`CFT/ClassFormations/CofinalLayerHomTNPos.lean`), whose content is the honest
    reduced-target inflation `homLayerReducedInflation` at `W_U = U.unop`,
    `W_K = K.unop`.

Mirrors the all-`U` `homSidePosLayerReductionEquiv_naturality`.  Reduces to the
morphism-level square `cofinalHomSidePosLayerReductionIso_hom_naturality` via the
`_eq` bridge and `AddEquiv.toMultiplicative`/`ofAdd`/`toAdd` bookkeeping. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal Hom-side reduction naturality, i ≥ 2)
theorem cofinalHomSidePosLayerReductionEquiv_naturality (C : Rep ℤ G)
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hAU : IsFixedBy A (U.unop : Subgroup G)) (hAK : IsFixedBy A (K.unop : Subgroup G))
    (x : Multiplicative ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj U)) :
    cofinalHomSidePosLayerReductionEquiv (C := C) A i hi K hAK
        (((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).map f).hom.toAddMonoidHom
          |>.toMultiplicative x)
      = cofinalHomSidePosLayerReducedHomTransition A fm i hi f hAU
          (cofinalHomSidePosLayerReductionEquiv (C := C) A i hi U hAU x) := by
  have hnat := cofinalHomSidePosLayerReductionIso_hom_naturality A C i hi f hAU hAK
  have key := congrArg (fun m => (ModuleCat.Hom.hom m) (Multiplicative.toAdd x)) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at key
  rw [cofinalHomSidePosLayerReducedHomTransition_apply,
    cofinalHomSidePosLayerReductionEquiv_eq A C, cofinalHomSidePosLayerReductionEquiv_eq A C]
  simp only [AddEquiv.toMultiplicative_apply_apply, AddMonoidHom.coe_toMultiplicative,
    LinearEquiv.coe_toAddEquiv, Function.comp_apply, toAdd_ofAdd]
  exact congrArg Multiplicative.ofAdd key

end ClassFieldTheory
