/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.FunctorialTate

public import CFT.RepresentationTheory.Homological.TateCohomology.TateResCorBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCorestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.Basic


/-!
# Finite-layer Tate cup corestriction projection formula (layer bridge)

This module bridges the finite-group **Tate** cup corestriction projection
formula (`groupCohomology.tateCup_cor_proj`, blueprint `cup:res-cor-inf`(iv), Tate form,
proved for all integer bidegrees) to the **finite-layer** form consumed by the
profinite assembly `profiniteCup_compat_cor`
(`CFT/ProfiniteCup/Compat.lean`, `sorry -- proof: profinite-cup-8-3`), where the
first factor is Tate degree `i ≤ 0`, the moved second factor is positive
(`m ≥ 1`, read through `Ĥᵐ ≅ Hᵐ`) and the output is positive (`i + m ≥ 1`).

## Main results

* `tateCupCorProj_morphism` — the **morphism-level** pure-Tate projection formula
  at a finite group `Q` and finite-index subgroup `K ⊆ Q`, over all integer
  bidegrees.  This is the morphism-level packaging of the element-level
  `groupCohomology.tateCup_cor_proj`.

* `layerTateCupCorProjPos` — the **positive-factor** projection formula: the same
  square with the moved second factor and the output read through the comparison
  isomorphism `tateCohomologyIsoGroupCohomology` (`Ĥ ≅ H` in positive degrees),
  matching the shape of `ContinuousCohomology.profiniteLayerCup`.  It is obtained
  from `tateCupCorProj_morphism` by conjugating the positive factors with the
  Tate↔ordinary agreement squares `tateRes_comp_iso_hom` / `tateCor_comp_iso_hom`
  (`CFT/Foundations/TateResCorBridge.lean`).

* `tateCor_corLayerSubgroup_eq` — the **first-factor corestriction atom bridge**:
  the raw finite Tate corestriction on `K = corLayerSubgroup H U` (as produced by
  `layerTateCupCorProjPos`) rewritten in the `tateLayerCor` shape (the layer
  atom consumed by the profinite assembly), via `tateLayerCor_eq`.

* `layerRes_corLayerSubgroup_eq` — the **second-factor restriction atom bridge**:
  the finite-layer restriction `layerRes` written as the raw finite-group
  restriction `TateCohomology.res` onto `K = corLayerSubgroup H U` followed by
  the `corLayerEquiv` group-relabel map with coefficient inclusion
  `fixedInclRes`.  This is `ContinuousCohomology.layerRes_eq_res_layerImage`
  repackaged into the `corLayerSubgroup` / `corLayerEquiv` names (definitionally
  the layer image and layer relabel of that upstream lemma).

With all three per-atom bridges now in hand — first-factor Tate corestriction
(`tateCor_corLayerSubgroup_eq`), second-factor restriction
(`layerRes_corLayerSubgroup_eq`), and the output corestriction (which is
`ContinuousCohomology.layerCor` **by definition**:
`layerCor = groupCohomology.map corLayerEquiv.symm corLayerCoeff ≫ cor _ K`) —
the remaining work for `profiniteLayerCup_cor_proj` is the **assembly glue**
alone: relabel the H-side cup via `tateCup_compatiblePair`, thread the shared
`corLayerEquiv` / coeff isos so the three atom-bridge transports cancel, and fold
the `isoGC`/`eqToHom` bookkeeping of `profiniteLayerCup`'s definition (mirroring
`profiniteLayerCup_coeff_naturality` in `CFT/ProfiniteCup/Compat.lean`).

* `resLayerPairing` / `resLayerCup` -- the **H-side finite-layer cup** on
  `H/(U cap H)` (the `xi cup res y` of the projection formula), the H-restricted
  analogue of `profiniteLayerCup`.

* `profiniteLayerCup_cor_proj` -- the **finite-layer projection formula** itself,
  now fully proved (axiom-clean): from `layerTateCupCorProjPos` (the finite Tate
  projection engine), the cup-relabel square `resLayerCup_eq_relabel`
  (`profinite-cup-8-3-1-1`), the two atom bridges `layerRes_corLayerSubgroup_eq` /
  `tateLayerCor_eq`, the definitional `layerCor`, and the relabel-transport
  cancellation `corLayerRelabel_cancel`.

Note that the second-factor **restriction** and output **corestriction** layer
atoms consumed by the assembly are the *ordinary* (positive-degree) `layerRes`
(`groupCohomology.map (restrictionQuotientMap H U) fixedInclRes`) and `layerCor`
(`CorestrictionLimit.lean`), which use `restrictionQuotientMap H U` directly
rather than the `K = corLayerSubgroup H U` subtype form; the bridge from the
raw-`K` maps of `layerTateCupCorProjPos` to those atoms goes through
`subtype_comp_corLayerEquiv`
(`(corLayerSubgroup H U).subtype ∘ corLayerEquiv = restrictionQuotientMap`).

Source anchors: `blueprint.tex cup:res-cor-inf`(iv) (Tate form),
`profinite-cohom:functor-limit`(c), `prop:profinite-cup-compat`(iii).
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct
open TateCohomology

namespace ContinuousCohomology

attribute [local instance] Fintype.ofFinite

universe u

variable {k Q : Type u} [CommRing k] [Group Q] [Finite Q]

/-- **Morphism-level pure-Tate cup corestriction projection formula.**  For a
finite group `Q`, a finite subgroup `K ⊆ Q`, a pairing `φ : A ⊗ B ⟶ C` and any
integer bidegree `(i, m)`, the projection-formula square commutes at the level of
`ModuleCat k` morphisms

  `Ĥⁱ(K, Res A) ⊗ Ĥᵐ(Q, B) ⟶ Ĥⁱ⁺ᵐ(Q, C)`.

This is the morphism-level packaging of the element-level
`groupCohomology.tateCup_cor_proj` (blueprint `cup:res-cor-inf`(iv), Tate form). -/
-- blueprint.tex cup:res-cor-inf (iv) (Tate range, morphism form)
theorem tateCupCorProj_morphism (A B C : Rep k Q) (φ : A ⊗ B ⟶ C) (K : Subgroup Q)
    [Finite ↥K] (i m : ℤ) :
    MonoidalCategory.tensorHom (𝟙 (tateCohomology (Rep.res K.subtype A) i))
          (TateCohomology.tateRes B K m) ≫
        groupCohomology.tateCup (Rep.res K.subtype A) (Rep.res K.subtype B) (Rep.res K.subtype C)
            ((Rep.resFunctor K.subtype).map φ) i m ≫
          TateCohomology.tateCor C K (i + m) =
      MonoidalCategory.tensorHom (TateCohomology.tateCor A K i)
          (𝟙 (tateCohomology B m)) ≫
        groupCohomology.tateCup A B C φ i m := by
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun α β => ?_
  exact groupCohomology.tateCup_cor_proj A B C φ K i m α β

/-- **Positive-factor finite-layer Tate cup corestriction projection formula.**

The projection-formula square at a finite group `Q` and finite-index subgroup
`K ⊆ Q`, with the moved second factor and the output read through the
comparison isomorphism `tateCohomologyIsoGroupCohomology` (`Ĥ ≅ H` in positive
degrees) — matching the shape of `ContinuousCohomology.profiniteLayerCup`.

Here `i ≤ 0` is the Tate first-factor degree, `n ≥ 1` the positive second-factor
degree, and `j ≥ 1` the positive output degree with `(j : ℤ) = i + n`.  The
`cupShape` wrapping `tateCup` is exactly the `profiniteLayerCup` composite (the
second factor coming in through `(tateCohomologyIsoGroupCohomology _ n).inv` and
the output going out through `(tateCohomologyIsoGroupCohomology _ j).hom`), the
second-factor restriction is the ordinary `TateCohomology.res`, and both
corestrictions are the Tate `tateCor` (first factor, degree `i`) and the
ordinary `TateCohomology.cor` (output, degree `j`).

Obtained from `tateCupCorProj_morphism` by conjugating the positive factors with
the Tate↔ordinary agreement squares `tateRes_comp_iso_hom` /
`tateCor_comp_iso_hom` (`CFT/Foundations/TateResCorBridge.lean`). -/
-- blueprint.tex cup:res-cor-inf (iv) (Tate form, positive-factor / layer shape);
-- blueprint.tex profinite-cohom:functor-limit (c)
-- Length (~42 lines): necessary. Four named bridges (`hres`, `hcor` from the Tate/ordinary
-- comparison, `hmorph` the pure-Tate engine, `heq` the degree cast) and a rewrite chain through
-- the two interchange laws; each `have` is a single lemma instance used once. Not circular.
theorem layerTateCupCorProjPos (A B C : Rep k Q) (φ : A ⊗ B ⟶ C) (K : Subgroup Q)
    [Finite ↥K] [Finite (Q ⧸ K)] (i : ℤ) (n j : ℕ) [NeZero n] [NeZero j]
    (hj : (j : ℤ) = i + n) :
    MonoidalCategory.tensorHom (𝟙 (tateCohomology (Rep.res K.subtype A) i))
          (TateCohomology.res B K n) ≫
        (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.res K.subtype A) i))
              (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.res K.subtype B) n).inv ≫
            groupCohomology.tateCup (Rep.res K.subtype A) (Rep.res K.subtype B)
                (Rep.res K.subtype C)
                ((Rep.resFunctor K.subtype).map φ) i (n : ℤ) ≫
              eqToHom (by rw [hj] :
                  tateCohomology (Rep.res K.subtype C) (i + (n : ℤ))
                    = tateCohomology (Rep.res K.subtype C) (j : ℤ)) ≫
                (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.res K.subtype C) j).hom) ≫
          TateCohomology.cor C K j =
      MonoidalCategory.tensorHom (TateCohomology.tateCor A K i)
          (𝟙 (groupCohomology B n)) ≫
        MonoidalCategory.tensorHom (𝟙 (tateCohomology A i))
              (TateCohomology.tateCohomologyIsoGroupCohomology B n).inv ≫
          groupCohomology.tateCup A B C φ i (n : ℤ) ≫
            eqToHom (by rw [hj] :
                tateCohomology C (i + (n : ℤ))
                  = tateCohomology C (j : ℤ)) ≫
              (TateCohomology.tateCohomologyIsoGroupCohomology C j).hom := by
  -- Turn the second-factor ordinary restriction into the Tate restriction:
  -- `res B K n = (isoGC B n).inv ≫ tateRes B K n ≫ (isoGC (res B) n).hom`.
  have hres : TateCohomology.res B K n =
      (TateCohomology.tateCohomologyIsoGroupCohomology B n).inv ≫
        TateCohomology.tateRes B K (n : ℤ) ≫
          (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.res K.subtype B) n).hom := by
    rw [Iso.eq_inv_comp]; exact (tateRes_comp_iso_hom B K n).symm
  -- Turn the output ordinary corestriction into the Tate corestriction:
  -- `(isoGC (res C) j).hom ≫ cor C K j = tateCor C K j ≫ (isoGC C j).hom`.
  have hcor : (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.res K.subtype C) j).hom ≫
        TateCohomology.cor C K j =
      TateCohomology.tateCor C K (j : ℤ) ≫
        (TateCohomology.tateCohomologyIsoGroupCohomology C j).hom := by
    exact (tateCor_comp_iso_hom C K j).symm
  -- The pure-Tate morphism identity at bidegree `(i, n)`.
  have hmorph := tateCupCorProj_morphism A B C φ K i (n : ℤ)
  -- Commute the output `eqToHom` past `tateCor C K`.
  have heq : eqToHom (by rw [hj] :
            tateCohomology (Rep.res K.subtype C) (i + (n : ℤ))
              = tateCohomology (Rep.res K.subtype C) (j : ℤ)) ≫
        TateCohomology.tateCor C K (j : ℤ) =
      TateCohomology.tateCor C K (i + (n : ℤ)) ≫
        eqToHom (by rw [hj] :
          tateCohomology C (i + (n : ℤ))
            = tateCohomology C (j : ℤ)) := by
    generalize hJ : (j : ℤ) = J at hj ⊢
    subst hj
    simp
  rw [hres]
  simp only [Category.assoc]
  rw [hcor]
  -- Merge the two second-factor left-whiskerings and cancel the `isoGC (res B)` pair.
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  simp only [Iso.hom_inv_id, Category.comp_id, Category.assoc]
  -- Split `𝟙 ⊗ (iso.inv ≫ tateRes)` and commute the output cast past `tateCor` (`heq`).
  rw [MonoidalCategory.id_tensor_comp]
  rw [reassoc_of% heq]
  simp only [Category.assoc]
  rw [reassoc_of% hmorph]
  -- Both sides now reduce, via the two interchange laws, to the common composite.
  rw [MonoidalCategory.id_tensor_comp_tensor_id_assoc,
    MonoidalCategory.tensor_id_comp_id_tensor_assoc]

section LayerAtomBridge

open ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- **First-factor corestriction atom bridge.**  The finite-group Tate
corestriction on the layer subgroup `K = corLayerSubgroup H U ⊆ G/U` factors as
the compatible-pair group-relabel isomorphism (transporting along
`corLayerEquiv H U : H/(U∩H) ≃* K`) followed by the per-layer Tate corestriction
`tateLayerCor`.  This is just `tateLayerCor_eq` rearranged; it exhibits the
raw-`K` corestriction produced by `layerTateCupCorProjPos` in the
`tateLayerCor` shape consumed by the profinite assembly. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (first-factor cor atom relabel)
theorem tateCor_corLayerSubgroup_eq (A : Rep k G) (H U : Subgroup G) [U.Normal]
    [Finite (G ⧸ U)] [Finite (H ⧸ U.subgroupOf H)] [Finite ↥(corLayerSubgroup H U)]
    (hUH : U ≤ H) (i : ℤ) :
    TateCohomology.tateCor (Rep.quotientToInvariants A U) (corLayerSubgroup H U) i =
      (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
          (corLayerCoeffIso (A := A) (H := H) hUH) i).inv ≫
        tateLayerCor A H U hUH i := by
  rw [tateLayerCor_eq, Iso.inv_hom_id_assoc]

/-- **Second-factor restriction atom bridge.**  The finite-layer restriction
`layerRes A H U n` factors as the raw finite-group restriction
`TateCohomology.res` onto the layer subgroup `K = corLayerSubgroup H U ⊆ G/U`
(as produced by `layerTateCupCorProjPos`) followed by the compatible-pair
group-relabel map along `corLayerEquiv H U : H/(U∩H) ≃* K` carrying the
coefficient inclusion `fixedInclRes` (`A^U ↪ A^{U∩H}`).

This is `ContinuousCohomology.layerRes_eq_res_layerImage` repackaged into the
`corLayerSubgroup` / `corLayerEquiv` names used by the profinite assembly: they
are *definitionally* the layer image `H.map (mk' U)` and the layer relabel
`restrictionLayerEquiv` of that upstream lemma, so no new transport is needed —
the raw-`K` restriction of `layerTateCupCorProjPos` already appears in the
`layerRes` shape consumed by the assembly. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (second-factor res atom relabel)
theorem layerRes_corLayerSubgroup_eq (A : Rep k G) (H U : Subgroup G) [U.Normal]
    (n : ℕ) :
    layerRes A H U n =
      TateCohomology.res (Rep.quotientToInvariants A U) (corLayerSubgroup H U) n ≫
        groupCohomology.map (corLayerEquiv H U).toMonoidHom fixedInclRes n :=
  layerRes_eq_res_layerImage (A := A) (H := H) (U := U) n

/-- The **restricted-coefficient finite-layer pairing** on the layer group
`H / (U.subgroupOf H)`: the `H`-restricted analogue of the coefficient map
`tensorCoeff >> fixedRepMap phi` used by `profiniteLayerCup`, with the pairing
`phi` restricted to `H` (identity on underlying vectors, as in `resCupPairing`).
This is the coefficient input of the H-side finite-layer cup `resLayerCup`. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (restricted-coefficient layer pairing)
noncomputable def resLayerPairing (A B C : Rep k G) (phi : A ⊗ B ⟶ C)
    (H U : Subgroup G) [U.Normal] :
    Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H) ⊗
        Rep.quotientToInvariants (Rep.res H.subtype B) (U.subgroupOf H) ⟶
      Rep.quotientToInvariants (Rep.res H.subtype C) (U.subgroupOf H) := by
  have : (U.subgroupOf H).Normal := Subgroup.normal_subgroupOf
  exact tensorCoeff (Rep.res H.subtype A) (Rep.res H.subtype B) (U.subgroupOf H) ≫
    fixedRepMap (Rep.res H.subtype A ⊗ Rep.res H.subtype B) (Rep.res H.subtype C)
      (Rep.ofHom ⟨phi.hom.toLinearMap, fun h => phi.hom.isIntertwining' (H.subtype h)⟩)
          (U.subgroupOf H)

/-- Carrier API of `resLayerPairing`: on invariant pure tensors it is `phi` on the
underlying vectors (`tensorCoeff` then the restricted `fixedRepMap`).  Consumers rewrite
with this instead of unfolding the definition. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (restricted-coefficient layer pairing)
theorem resLayerPairing_hom_apply_tmul (A B C : Rep k G) (phi : A ⊗ B ⟶ C)
    (H U : Subgroup G) [U.Normal]
    (a : (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H)).V)
    (b : (Rep.quotientToInvariants (Rep.res H.subtype B) (U.subgroupOf H)).V) :
    ((resLayerPairing A B C phi H U).hom (a ⊗ₜ[k] b) : C.V)
      = phi.hom ((a : A.V) ⊗ₜ[k] (b : B.V)) :=
  rfl

/-- The **H-side finite-layer Tate cup** on the layer group `H / (U.subgroupOf H)`
for a pairing `phi : A ⊗ B ⟶ C` (`i ≤ 0`, `m ≥ 1`, `i + m ≥ 1`): the exact
`H`-restricted analogue of `ContinuousCohomology.profiniteLayerCup`, the finite-layer
Tate cup `tateCup` on the finite group `H/(U∩H)` through the restricted-coefficient
pairing `resLayerPairing`, with the positive factor and output read through the
comparison isomorphism `H-hat = H` (`tateCohomologyIsoGroupCohomology`).  This is
the cup `xi ∪ res y` on the H-side appearing in the projection formula
`prop:profinite-cup-compat` (iii). -/
-- blueprint.tex prop:profinite-cup-compat (iii) (H-side finite-layer cup)
-- `@[implicit_reducible]`: a transparent wrapper — the composite of known maps
-- (comparison isos, degree casts, `tateCup`), exactly as `profiniteLayerCup`.
@[implicit_reducible]
noncomputable def resLayerCup (A B C : Rep k G) (phi : A ⊗ B ⟶ C)
    (H U : Subgroup G) [U.Normal] [Finite (H ⧸ U.subgroupOf H)]
    (i m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ i + m) :
    tateCohomology (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H)) i ⊗
        groupCohomology (Rep.quotientToInvariants (Rep.res H.subtype B) (U.subgroupOf H)) m.toNat ⟶
      groupCohomology (Rep.quotientToInvariants (Rep.res H.subtype C) (U.subgroupOf H))
          (i + m).toNat := by
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero (i + m).toNat := ⟨by omega⟩
  have : (U.subgroupOf H).Normal := Subgroup.normal_subgroupOf
  exact
    MonoidalCategory.tensorHom
        (𝟙 (tateCohomology
          (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H)) i))
        ((tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (Rep.res H.subtype B) (U.subgroupOf H)) m.toNat).inv ≫
          eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
      groupCohomology.tateCup (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H))
          (Rep.quotientToInvariants (Rep.res H.subtype B) (U.subgroupOf H))
          (Rep.quotientToInvariants (Rep.res H.subtype C) (U.subgroupOf H))
          (resLayerPairing A B C phi H U) i m ≫
        eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i + m)]) ≫
          (tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants (Rep.res H.subtype C) (U.subgroupOf H)) (i + m).toNat).hom

/-- **Pairing-compatibility square** for the H-side relabel: the `cupCoeff` of the
two coefficient isos `corLayerCoeffIso` matched with the raw-`K` restricted `G/U`
pairing equals the relabeled `resLayerPairing` matched with `corLayerCoeffIso` on
the target.  Both sides are the identity on underlying vectors (each coefficient
iso is a fixed-point inclusion `A^{U∩H} = A^U`), so this is a pure
`TensorProduct.ext'` bookkeeping identity.  This is the hypothesis `hφ` fed to
`groupCohomology.tateCup_compatiblePair`. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (relabel pairing compatibility)
theorem resLayerPairing_cupCoeff_square (A B C : Rep k G) (phi : A ⊗ B ⟶ C)
    (H U : Subgroup G) [U.Normal] (hUH : U ≤ H) :
    haveI : (U.subgroupOf H).Normal := Subgroup.normal_subgroupOf
    groupCohomology.cupCoeff (corLayerEquiv H U).symm.toMonoidHom
          (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H))
          (Rep.quotientToInvariants (Rep.res H.subtype B) (U.subgroupOf H))
          (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U))
          (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants B U))
          (corLayerCoeffIso (A := A) (H := H) hUH).hom
          (corLayerCoeffIso (A := B) (H := H) hUH).hom ≫
        (Rep.resFunctor (corLayerSubgroup H U).subtype).map
          (tensorCoeff A B U ≫ fixedRepMap (A ⊗ B) C phi U)
      = (Rep.resFunctor (corLayerEquiv H U).symm.toMonoidHom).map
            (resLayerPairing A B C phi H U) ≫
          (corLayerCoeffIso (A := C) (H := H) hUH).hom := by
  have : (U.subgroupOf H).Normal := Subgroup.normal_subgroupOf
  have hmap (y : (Rep.quotientToInvariants (A ⊗ B) U).V) :
      ((fixedRepMap (A ⊗ B) C phi U).hom y : C.V) = phi.hom (y : (A ⊗ B).V) := rfl
  have hcoe {X : Rep k G}
      (y : (Rep.res (corLayerEquiv H U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res H.subtype X) (U.subgroupOf H))).V) :
      ((corLayerCoeff (A := X) hUH).hom y : X.V) = (y : X.V) := rfl
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  -- Value level: both sides send `a ⊗ₜ b` to `phi (a ⊗ₜ b)`, through the carrier APIs
  -- (`cupCoeff_hom_tmul`, `tensorCoeff_hom_apply_tmul`, `resLayerPairing_hom_apply_tmul`,
  -- `corLayerCoeffIso_hom`) and the values of the tagged `fixedRepMap` / `corLayerCoeff`.
  -- The two values are computed separately because the left composite passes through
  -- `res K A^U ⊗ res K B^U` while `res K` of `tensorCoeff ≫ fixedRepMap` starts at
  -- `res K (A^U ⊗ B^U)` (only default-defeq: Mathlib's `Rep.of_tensor`/`Representation.tprod`),
  -- so the closing `exact` identifies them.
  have hL : (((Rep.resFunctor (corLayerSubgroup H U).subtype).map
      (tensorCoeff A B U ≫ fixedRepMap (A ⊗ B) C phi U)).hom
        ((groupCohomology.cupCoeff (corLayerEquiv H U).symm.toMonoidHom
          (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H))
          (Rep.quotientToInvariants (Rep.res H.subtype B) (U.subgroupOf H))
          (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U))
          (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants B U))
          (corLayerCoeffIso (A := A) (H := H) hUH).hom
          (corLayerCoeffIso (A := B) (H := H) hUH).hom).hom.toLinearMap (a ⊗ₜ[k] b)) : C.V)
        = phi.hom ((a : A.V) ⊗ₜ[k] (b : B.V)) := by
    rw [groupCohomology.cupCoeff_hom_tmul, Rep.resMap_hom_apply, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply, hmap, corLayerCoeffIso_hom, corLayerCoeffIso_hom,
      Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.toLinearMap_apply, tensorCoeff_hom_apply_tmul, hcoe, hcoe]
  have hR : ((corLayerCoeffIso (A := C) (H := H) hUH).hom.hom
      (((Rep.resFunctor (corLayerEquiv H U).symm.toMonoidHom).map
        (resLayerPairing A B C phi H U)).hom (a ⊗ₜ[k] b)) : C.V)
        = phi.hom ((a : A.V) ⊗ₜ[k] (b : B.V)) := by
    rw [corLayerCoeffIso_hom, hcoe, Rep.resMap_hom_apply, resLayerPairing_hom_apply_tmul]
  exact Subtype.ext (hL.trans hR.symm)

/-- **Pure-cup relabel square (Tate degrees).**  The H-side finite-layer Tate cup
through `resLayerPairing` on `H/(U∩H)` equals the raw layer-subgroup Tate cup on
`K = corLayerSubgroup H U ⊆ G/U` through the restricted `G/U` pairing, conjugated
by the three compatible-pair group-relabel isomorphisms
`tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm (corLayerCoeffIso ·)`.

This is one application of `groupCohomology.tateCup_compatiblePair` with
`e = (corLayerEquiv H U).symm`, coefficient isos `corLayerCoeffIso`, and the
pairing-compatibility hypothesis `resLayerPairing_cupCoeff_square`.  It is the
cup-relabel square before the positive-factor `Ĥ ≅ H` threading. -/
-- blueprint.tex prop:profinite-cup-compat (iii); cup:tate (Prop. 2.13, functoriality)
theorem resLayerTateCup_relabel (A B C : Rep k G) (phi : A ⊗ B ⟶ C)
    (H U : Subgroup G) [U.Normal] [Finite (H ⧸ U.subgroupOf H)]
    [Finite ↥(corLayerSubgroup H U)] (hUH : U ≤ H) (p q : ℤ) :
    haveI : (U.subgroupOf H).Normal := Subgroup.normal_subgroupOf
    groupCohomology.tateCup
        (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H))
        (Rep.quotientToInvariants (Rep.res H.subtype B) (U.subgroupOf H))
        (Rep.quotientToInvariants (Rep.res H.subtype C) (U.subgroupOf H))
        (resLayerPairing A B C phi H U) p q
      = MonoidalCategory.tensorHom
          (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
            (corLayerCoeffIso (A := A) (H := H) hUH) p).hom
          (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
            (corLayerCoeffIso (A := B) (H := H) hUH) q).hom ≫
        groupCohomology.tateCup
            (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U))
            (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants B U))
            (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants C U))
            ((Rep.resFunctor (corLayerSubgroup H U).subtype).map
              (tensorCoeff A B U ≫ fixedRepMap (A ⊗ B) C phi U)) p q ≫
          (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
            (corLayerCoeffIso (A := C) (H := H) hUH) (p + q)).inv := by
  have : (U.subgroupOf H).Normal := Subgroup.normal_subgroupOf
  have h := groupCohomology.tateCup_compatiblePair (corLayerEquiv H U).symm
    (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H))
    (Rep.quotientToInvariants (Rep.res H.subtype B) (U.subgroupOf H))
    (Rep.quotientToInvariants (Rep.res H.subtype C) (U.subgroupOf H))
    (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U))
    (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants B U))
    (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants C U))
    (corLayerCoeffIso (A := A) (H := H) hUH) (corLayerCoeffIso (A := B) (H := H) hUH)
    (corLayerCoeffIso (A := C) (H := H) hUH)
    (resLayerPairing A B C phi H U)
    ((Rep.resFunctor (corLayerSubgroup H U).subtype).map
      (tensorCoeff A B U ≫ fixedRepMap (A ⊗ B) C phi U))
    (resLayerPairing_cupCoeff_square A B C phi H U hUH) p q
  rw [h]
  simp only [Category.assoc]
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  simp only [Iso.hom_inv_id, MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Category.comp_id]

/-- Degree-transport (`eqToHom`) naturality of the compatible-pair Tate iso `.hom`. -/
private lemma tateCompatIso_hom_eqToHom {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    [Finite H₁] [Finite H₂] {X : Rep k H₁} {Y : Rep k H₂}
    (e : H₁ ≃* H₂) (φ : Rep.res e.toMonoidHom Y ≅ X) {d d' : ℤ} (h : d = d') :
    eqToHom (congrArg (tateCohomology Y) h) ≫
        (tateCohomologyIsoOfCompatiblePair e φ d').hom
      = (tateCohomologyIsoOfCompatiblePair e φ d).hom ≫
        eqToHom (congrArg (tateCohomology X) h) := by
  subst h; simp

/-- Degree-transport (`eqToHom`) naturality of the compatible-pair Tate iso `.inv`. -/
private lemma tateCompatIso_inv_eqToHom {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    [Finite H₁] [Finite H₂] {X : Rep k H₁} {Y : Rep k H₂}
    (e : H₁ ≃* H₂) (φ : Rep.res e.toMonoidHom Y ≅ X) {d d' : ℤ} (h : d = d') :
    (tateCohomologyIsoOfCompatiblePair e φ d).inv ≫
        eqToHom (congrArg (tateCohomology Y) h)
      = eqToHom (congrArg (tateCohomology X) h) ≫
        (tateCohomologyIsoOfCompatiblePair e φ d').inv := by
  subst h; simp

/-- **Reverse relabel cancellation** (extracted from `resLayerCup_eq_relabel`).  The reverse
`corLayerEquiv` relabel carrying `corLayerCoeff` (`A^{U∩H} ↪ A^U`), followed by the forward
relabel carrying `fixedInclRes`, is the identity; the mirror of `corLayerRelabel_cancel`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (relabel transport cancellation)
private lemma corLayerRelabel_cancel_symm (X : Rep k G) (H U : Subgroup G) [U.Normal]
    (hUH : U ≤ H) (n : ℕ) :
    groupCohomology.map (corLayerEquiv H U).symm.toMonoidHom
          (corLayerCoeffIso (A := X) (H := H) hUH).hom n ≫
        groupCohomology.map (corLayerEquiv H U).toMonoidHom fixedInclRes n
      = 𝟙 _ := by
  have hgid : (corLayerEquiv H U).symm.toMonoidHom.comp (corLayerEquiv H U).toMonoidHom
      = MonoidHom.id (H ⧸ U.subgroupOf H) :=
    MonoidHom.ext (fun x => (corLayerEquiv H U).symm_apply_apply x)
  calc groupCohomology.map (corLayerEquiv H U).symm.toMonoidHom
          (corLayerCoeffIso (A := X) (H := H) hUH).hom n ≫
        groupCohomology.map (corLayerEquiv H U).toMonoidHom fixedInclRes n
      = groupCohomology.map
          ((corLayerEquiv H U).symm.toMonoidHom.comp (corLayerEquiv H U).toMonoidHom) _ n :=
        (groupCohomology.map_comp _ _ _ _ _).symm
    _ = groupCohomology.map (MonoidHom.id (H ⧸ U.subgroupOf H))
          (𝟙 (Rep.quotientToInvariants (Rep.res H.subtype X) (U.subgroupOf H))) n :=
        groupCohomology.map_congr hgid (by rw [corLayerCoeffIso_hom]; ext x; rfl) n
    _ = 𝟙 _ := groupCohomology.map_id n

/-- **H-side layer cup relabel square** (`profinite-cup-8-3-1-1`).  The H-side
finite-layer cup `resLayerCup` on `H/(U∩H)` equals the raw layer-subgroup
`cupShape` on `K = corLayerSubgroup H U ⊆ G/U` (through the restricted `G/U`
pairing), conjugated by the compatible-pair group-relabel isomorphisms
`tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm (corLayerCoeffIso ·)`:
the Tate iso on the first factor, and — after threading the `Ĥ ≅ H` comparison
`tateCohomologyIsoGroupCohomology` — the ordinary change-of-group map
`groupCohomology.map` on the positive second factor and output.

This is `resLayerTateCup_relabel` (the pure-cup relabel in Tate degrees) with the
positive factors read through `Ĥ ≅ H`, via
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`.  Contains no
corestriction/restriction projection content (that is `profinite-cup-8-3-1-2`). -/
-- blueprint.tex prop:profinite-cup-compat (iii) (H-side layer cup relabel square)
-- Length (~97 lines after extracting `corLayerRelabel_cancel_symm`, was 114): necessary. The
-- statement threads three relabel isos through `Ĥ ≅ H` comparisons on two factors and the
-- output; `hbrB` / `hbrC` are the second-factor and output instances of
-- `tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology` plus a degree cast (one in the
-- `hom`, one in the `inv` direction, so a common lemma would need both orientations), and
-- `hlead` is the interchange law. The strategy (reduce to `resLayerTateCup_relabel`) is direct;
-- not circular.
theorem resLayerCup_eq_relabel (A B C : Rep k G) (phi : A ⊗ B ⟶ C)
    (H U : Subgroup G) [U.Normal] [Finite (H ⧸ U.subgroupOf H)]
    [Finite ↥(corLayerSubgroup H U)] (hUH : U ≤ H)
    (i m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ i + m) :
    haveI : NeZero m.toNat := ⟨by omega⟩
    haveI : NeZero (i + m).toNat := ⟨by omega⟩
    resLayerCup A B C phi H U i m hm hq =
      MonoidalCategory.tensorHom
          (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
            (corLayerCoeffIso (A := A) (H := H) hUH) i).hom
          (groupCohomology.map (corLayerEquiv H U).symm.toMonoidHom
            (corLayerCoeffIso (A := B) (H := H) hUH).hom m.toNat) ≫
        (MonoidalCategory.tensorHom
            (𝟙 (tateCohomology
              (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U)) i))
            ((tateCohomologyIsoGroupCohomology
                  (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants B U))
                      m.toNat).inv ≫
              eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
          groupCohomology.tateCup
              (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U))
              (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants B U))
              (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants C U))
              ((Rep.resFunctor (corLayerSubgroup H U).subtype).map
                (tensorCoeff A B U ≫ fixedRepMap (A ⊗ B) C phi U)) i m ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i + m)]) ≫
              (tateCohomologyIsoGroupCohomology
                (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants C U))
                    (i + m).toNat).hom) ≫
        groupCohomology.map (corLayerEquiv H U).toMonoidHom fixedInclRes (i + m).toNat := by
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero (i + m).toNat := ⟨by omega⟩
  have : (U.subgroupOf H).Normal := Subgroup.normal_subgroupOf
  have hm' : ((m.toNat : ℤ)) = m := Int.toNat_of_nonneg (by omega)
  have hq' : (((i + m).toNat : ℤ)) = i + m := Int.toNat_of_nonneg (by omega)
  -- Positive second-factor bridge: `Ĥ ≅ H` threaded past the compatible-pair iso.
  have hbrB :
      (tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants (Rep.res H.subtype B) (U.subgroupOf H)) m.toNat).inv ≫
          eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)]) ≫
          (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
            (corLayerCoeffIso (A := B) (H := H) hUH) m).hom
        = groupCohomology.map (corLayerEquiv H U).symm.toMonoidHom
              (corLayerCoeffIso (A := B) (H := H) hUH).hom m.toNat ≫
            (tateCohomologyIsoGroupCohomology
              (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants B U)) m.toNat).inv ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)]) := by
    have brB0 := tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
      (corLayerEquiv H U).symm (corLayerCoeffIso (A := B) (H := H) hUH) m.toNat
    have degB := tateCompatIso_hom_eqToHom (corLayerEquiv H U).symm
      (corLayerCoeffIso (A := B) (H := H) hUH) hm'
    rw [degB]
    have brB0' : (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
          (corLayerCoeffIso (A := B) (H := H) hUH) (m.toNat : ℤ)).hom
        = (tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants (Rep.res H.subtype B) (U.subgroupOf H)) m.toNat).hom ≫
          groupCohomology.map (corLayerEquiv H U).symm.toMonoidHom
            (corLayerCoeffIso (A := B) (H := H) hUH).hom m.toNat ≫
          (tateCohomologyIsoGroupCohomology
            (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants B U))
                m.toNat).inv := by
      rw [← Category.assoc, ← brB0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [brB0']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- Output bridge: `Ĥ ≅ H` threaded past the compatible-pair iso and the reverse relabel.
  have hcancelC := corLayerRelabel_cancel_symm C H U hUH (i + m).toNat
  have hbrC :
      (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
            (corLayerCoeffIso (A := C) (H := H) hUH) (i + m)).inv ≫
          eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i + m)]) ≫
          (tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants (Rep.res H.subtype C) (U.subgroupOf H)) (i + m).toNat).hom
        = eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i + m)]) ≫
          (tateCohomologyIsoGroupCohomology
              (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants C U))
                  (i + m).toNat).hom ≫
          groupCohomology.map (corLayerEquiv H U).toMonoidHom fixedInclRes (i + m).toNat := by
    have brC0 := tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
      (corLayerEquiv H U).symm (corLayerCoeffIso (A := C) (H := H) hUH) (i + m).toNat
    have degC := tateCompatIso_inv_eqToHom (corLayerEquiv H U).symm
      (corLayerCoeffIso (A := C) (H := H) hUH) (show (i + m) = ((i + m).toNat : ℤ) from hq'.symm)
    rw [reassoc_of% degC]
    -- reduce the remaining `(iso ↑jj).inv ≫ isoGC_H.hom` via `brC0` and `hcancelC`.
    have key : (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
          (corLayerCoeffIso (A := C) (H := H) hUH) ((i + m).toNat : ℤ)).inv ≫
          (tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants (Rep.res H.subtype C) (U.subgroupOf H)) (i + m).toNat).hom
        = (tateCohomologyIsoGroupCohomology
              (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants C U))
                  (i + m).toNat).hom ≫
          groupCohomology.map (corLayerEquiv H U).toMonoidHom fixedInclRes (i + m).toNat := by
      rw [Iso.inv_comp_eq, ← Category.assoc, brC0, Category.assoc, hcancelC, Category.comp_id]
    rw [key]
  -- Leading-factor interchange: combine the level prefix with the tensor of Tate isos.
  have hlead :
      MonoidalCategory.tensorHom
          (𝟙 (tateCohomology
            (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H)) i))
          ((tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants (Rep.res H.subtype B) (U.subgroupOf H)) m.toNat).inv ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
        MonoidalCategory.tensorHom
          (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
            (corLayerCoeffIso (A := A) (H := H) hUH) i).hom
          (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
            (corLayerCoeffIso (A := B) (H := H) hUH) m).hom
      = MonoidalCategory.tensorHom
          (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
            (corLayerCoeffIso (A := A) (H := H) hUH) i).hom
          (groupCohomology.map (corLayerEquiv H U).symm.toMonoidHom
            (corLayerCoeffIso (A := B) (H := H) hUH).hom m.toNat) ≫
        MonoidalCategory.tensorHom
          (𝟙 (tateCohomology
            (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U)) i))
          ((tateCohomologyIsoGroupCohomology
                (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants B U))
                    m.toNat).inv ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    simp only [Category.assoc]
    rw [hbrB]
  -- Assemble.
  -- v4.37.0-rc1: unfold `resLayerCup` with `simp only` (not `rw`) so the def body's
  -- `have`-lets (the `NeZero`/`Normal` instances) are zeta-reduced and inline to their
  -- concrete witnesses; `rw` leaves them as local fvars, so the `resLayerTateCup_relabel`
  -- pattern (whose instances are the inlined constants) would not match.
  simp only [resLayerCup]
  rw [resLayerTateCup_relabel A B C phi H U hUH i m]
  simp only [Category.assoc]
  rw [reassoc_of% hlead, hbrC]

end LayerAtomBridge

section Assembly

open ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G]

set_option backward.isDefEq.respectTransparency false in
/-- **Forward relabel cancellation.**  The `corLayerEquiv` group-relabel map on
cohomology carrying the coefficient inclusion `fixedInclRes` (`A^U ↪ A^{U∩H}`),
followed by the reverse relabel carrying `corLayerCoeff` (`A^{U∩H} ↪ A^U`), is the
identity on `Hⁿ(K, A^U)` (`K = corLayerSubgroup H U`).  Both group homs compose to
the identity of `K` and both coefficient inclusions compose to the identity of
`A^U` (since `U ⊆ H` forces `A^{U∩H} = A^U`).

This is the `e`-then-`e.symm` cancellation collapsing the relabel transports the
`layerRes`/`layerCor` atom bridges produce against those in
`resLayerCup_eq_relabel`; it is the input/output analogue of the `hcancelC`
cancellation inside `resLayerCup_eq_relabel`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (relabel transport cancellation)
theorem corLayerRelabel_cancel (X : Rep k G) (H U : Subgroup G) [U.Normal]
    [Finite ↥(corLayerSubgroup H U)] (hUH : U ≤ H) (n : ℕ) :
    groupCohomology.map (corLayerEquiv H U).toMonoidHom fixedInclRes n ≫
        groupCohomology.map (corLayerEquiv H U).symm.toMonoidHom
          (corLayerCoeffIso (A := X) (H := H) hUH).hom n
      = 𝟙 (groupCohomology (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants X U))
          n) := by
  have hgid : (corLayerEquiv H U).toMonoidHom.comp (corLayerEquiv H U).symm.toMonoidHom
      = MonoidHom.id (corLayerSubgroup H U) :=
    MonoidHom.ext (fun x => (corLayerEquiv H U).apply_symm_apply x)
  rw [← groupCohomology.map_comp,
    ← groupCohomology.map_id (n := n)
      (B := Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants X U))]
  refine groupCohomology.map_congr hgid ?_ n
  rw [corLayerCoeffIso_hom]
  ext x
  rfl

private lemma tateCup_degree_cast {Q : Type u} [Group Q] [Finite Q]
    (X Y Z : Rep k Q) (P : X ⊗ Y ⟶ Z) (i d d' : ℤ) (h : d = d') :
    MonoidalCategory.tensorHom (𝟙 (tateCohomology X i))
          (eqToHom (by rw [h] : tateCohomology Y d
            = tateCohomology Y d')) ≫
        groupCohomology.tateCup X Y Z P i d'
      = groupCohomology.tateCup X Y Z P i d ≫
          eqToHom (by rw [h] : tateCohomology Z (i + d)
            = tateCohomology Z (i + d')) := by
  subst h
  simp

/-- **Cup-shape form bridge.**  The `profiniteLayerCup`/`resLayerCup` shape (the
`tateCup` read at the integer degree `m` with `eqToHom` bridges from `m.toNat`)
equals the `layerTateCupCorProjPos` shape (the `tateCup` read directly at the
natural degree `(m.toNat : ℤ)`).  Pure degree bookkeeping via `tateCup_degree_cast`. -/
private lemma cupShape_form_bridge {Q : Type u} [Group Q] [Finite Q]
    (X Y Z : Rep k Q) (P : X ⊗ Y ⟶ Z) (i m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    [NeZero m.toNat] [NeZero (i + m).toNat] :
    MonoidalCategory.tensorHom (𝟙 (tateCohomology X i))
          ((tateCohomologyIsoGroupCohomology Y m.toNat).inv ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
        groupCohomology.tateCup X Y Z P i m ≫
          eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i + m)]) ≫
            (tateCohomologyIsoGroupCohomology Z (i + m).toNat).hom
      = MonoidalCategory.tensorHom (𝟙 (tateCohomology X i))
            (tateCohomologyIsoGroupCohomology Y m.toNat).inv ≫
          groupCohomology.tateCup X Y Z P i (m.toNat : ℤ) ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m),
                Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i + m)] :
              tateCohomology Z (i + (m.toNat : ℤ))
                = tateCohomology Z ((i + m).toNat : ℤ)) ≫
              (tateCohomologyIsoGroupCohomology Z (i + m).toNat).hom := by
  have hm' : ((m.toNat : ℤ)) = m := Int.toNat_of_nonneg (by omega)
  have hcast := tateCup_degree_cast X Y Z P i (m.toNat : ℤ) m hm'
  rw [MonoidalCategory.id_tensor_comp, Category.assoc, reassoc_of% hcast]
  simp

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer Tate cup corestriction projection formula** (per-layer content
of `profinite-cup-8-3`, `prop:profinite-cup-compat` (iii)).  For an open normal
`U` of `G` with `U` contained in `H` and the mixed degree range `i <= 0`,
`m >= 1`, `i + m >= 1`, the projection-formula square
`cor(xi cup res y) = (cor xi) cup y` holds, where the H-side cup is `resLayerCup`,
the G-side cup is `profiniteLayerCup`, `res` on the second factor is `layerRes`,
and the corestrictions are the first-factor Tate `tateLayerCor` and the output
`layerCor`.

Proof: instantiate `layerTateCupCorProjPos` (the finite Tate projection engine)
at `Q = G/U`, `K = corLayerSubgroup H U`, coeffs `Rep.quotientToInvariants A/B/C U`, pairing
`tensorCoeff ≫ fixedRepMap phi`, `n = m.toNat`, `j = (i+m).toNat`; relabel the
H-side cup `resLayerCup` to that raw-`K` cupShape via `resLayerCup_eq_relabel`;
rewrite the second factor via `layerRes_corLayerSubgroup_eq`, the first-factor
corestriction via `tateLayerCor_eq`, and unfold the definitional `layerCor`; the
shared `corLayerEquiv`/coeff-iso transports then cancel (`corLayerRelabel_cancel`)
and the `isoGC`/`eqToHom` degree bookkeeping folds via `cupShape_form_bridge`. -/
-- blueprint.tex prop:profinite-cup-compat (iii); cup:res-cor-inf (iv) (Tate form, layer bridge)
-- Length (~51 lines): necessary. Instantiate the finite engine `layerTateCupCorProjPos`, rewrite
-- the three layer atoms to their raw-`K` forms (`layerRes_corLayerSubgroup_eq`,
-- `resLayerCup_eq_relabel`, `tateLayerCor_eq`), normalise both cup shapes with
-- `cupShape_form_bridge`, then cancel the relabel transports; the length is the 12-line
-- `cupShape_form_bridge` instantiation. Not circular.
theorem profiniteLayerCup_cor_proj (A B C : Rep k G) (phi : A ⊗ B ⟶ C)
    (H : Subgroup G) (U : OpenNormalSubgroup G)
    [Finite (H ⧸ (U : Subgroup G).subgroupOf H)]
    [Finite ↥(corLayerSubgroup H (U : Subgroup G))]
    [Finite ((G ⧸ (U : Subgroup G)) ⧸ corLayerSubgroup H (U : Subgroup G))]
    (hUH : (U : Subgroup G) ≤ H) (i m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ i + m) :
    MonoidalCategory.tensorHom
        (𝟙 (tateCohomology
          (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)) i))
        (layerRes B H (U : Subgroup G) m.toNat) ≫
      resLayerCup A B C phi H (U : Subgroup G) i m hm hq ≫
        layerCor C H (U : Subgroup G) hUH (i + m).toNat
    = MonoidalCategory.tensorHom
        (tateLayerCor A H (U : Subgroup G) hUH i)
        (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat)) ≫
      profiniteLayerCup A B C phi i m hm hq U := by
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero (i + m).toNat := ⟨by omega⟩
  have hUnorm : (U : Subgroup G).Normal := U.isNormal'
  have hj : ((i + m).toNat : ℤ) = i + (m.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ i + m by omega),
        Int.toNat_of_nonneg (show (0 : ℤ) ≤ m by omega)]
  -- The finite Tate projection engine at `Q = G/U`, `K = corLayerSubgroup H U`.
  have engine := layerTateCupCorProjPos
    (Q := G ⧸ (U : Subgroup G))
    (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants B (U : Subgroup G))
        (Rep.quotientToInvariants C (U : Subgroup G))
    (tensorCoeff A B (U : Subgroup G) ≫ fixedRepMap (A ⊗ B) C phi (U : Subgroup G))
    (corLayerSubgroup H (U : Subgroup G)) i m.toNat (i + m).toNat hj
  -- The two relabel-transport cancellations (input second factor / output).
  have hcancelB := corLayerRelabel_cancel B H (U : Subgroup G) hUH m.toNat
  have hcancelC := corLayerRelabel_cancel C H (U : Subgroup G) hUH (i + m).toNat
  rw [corLayerCoeffIso_hom] at hcancelC
  -- Unfold the layer atoms into their raw-`K` form.
  rw [layerRes_corLayerSubgroup_eq B H (U : Subgroup G) m.toNat,
      resLayerCup_eq_relabel A B C phi H (U : Subgroup G) hUH i m hm hq,
      tateLayerCor_eq A H (U : Subgroup G) hUH i]
  simp only [layerCor, profiniteLayerCup]
  -- Put both cup shapes into the engine's natural-degree form.
  rw [cupShape_form_bridge
        (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (Rep.quotientToInvariants A (U : Subgroup G)))
        (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (Rep.quotientToInvariants B (U : Subgroup G)))
        (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (Rep.quotientToInvariants C (U : Subgroup G)))
        ((Rep.resFunctor (corLayerSubgroup H (U : Subgroup G)).subtype).map
          (tensorCoeff A B (U : Subgroup G) ≫ fixedRepMap (A ⊗ B) C phi (U : Subgroup G)))
        i m hm hq,
      cupShape_form_bridge (Rep.quotientToInvariants A (U : Subgroup G))
          (Rep.quotientToInvariants B (U : Subgroup G))
        (Rep.quotientToInvariants C (U : Subgroup G))
        (tensorCoeff A B (U : Subgroup G) ≫ fixedRepMap (A ⊗ B) C phi (U : Subgroup G)) i m hm hq]
  simp only [Category.assoc] at engine ⊢
  -- Collapse the input second-factor relabel cancellation.
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc,
      hcancelB, Category.comp_id]
  -- Collapse the output relabel cancellation.
  rw [reassoc_of% hcancelC]
  -- Peel the first-factor group-relabel iso, apply the engine, and refold.
  rw [← MonoidalCategory.tensor_id_comp_id_tensor
        (TateCohomology.res (Rep.quotientToInvariants B (U : Subgroup G))
          (corLayerSubgroup H (U : Subgroup G)) m.toNat)
        (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G)).symm
          (corLayerCoeffIso (A := A) (H := H) hUH) i).hom,
      Category.assoc, engine, ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

end Assembly

end ContinuousCohomology
