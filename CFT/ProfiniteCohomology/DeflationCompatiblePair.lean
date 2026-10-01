/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.Deflation
import CFT.ProfiniteCohomology.QuotientRelabel
import CFT.ProfiniteCohomology.DeflationHomologyRelabel
import CFT.ProfiniteCohomology.TateDeflationRestrictionFinite

/-!
# Deflation naturality under compatible-pair group relabeling (scaffold)

This module *states* the deflation/relabel naturality square: for a compatible
pair `(e, φ)` on the whole finite groups, the Tate `deflation` intertwines with
the group-relabeling isomorphism `tateCohomologyIsoOfCompatiblePair`, at both the
source (`e`) and the quotient (`ē = quotRelabelEquiv e U₂`).  It mirrors
`DeflationNaturalitySquare` + `deflation_naturality` (Deflation.lean, the
*coefficient*-naturality version) but relabels the *group* instead.

## Setting

Finite groups `G₁ G₂`, `e : G₁ ≃* G₂`, `U₂ ⊴ G₂`, the pulled-back normal
subgroup `U₁ := U₂.comap e.toMonoidHom` (`= e⁻¹(U₂)`), coefficients
`A : Rep k G₁`, `B : Rep k G₂`, and a compatible coefficient isomorphism
`φ : Rep.res e.toMonoidHom B ≅ A`.  The infrastructure `quotRelabelEquiv` (`ē`)
and `fixedRepCompatIso` (`φU`) comes from `QuotientRelabel`.

## Arrow directions (faithfulness note)

The commuting square is the genuine one built from the two relabel isomorphisms
and the two deflations, and it is stated with `.hom` on both relabel isos:

    (tateCohomologyIsoOfCompatiblePair e φ i).hom ≫ deflation A U₁ i hi
      = deflation B U₂ i hi ≫ (tateCohomologyIsoOfCompatiblePair ē φU i).hom

Both legs run `Ĥⁱ(G₂, B) ⟶ Ĥⁱ(G₁/U₁, A^{U₁})`, since:

* `(tateCohomologyIsoOfCompatiblePair e φ i).hom : Ĥⁱ(G₂, B) ⟶ Ĥⁱ(G₁, A)`
  (`φ : res e B ≅ A`, so the induced iso runs `B`-side → `A`-side), and then
  `deflation A U₁ i hi : Ĥⁱ(G₁, A) ⟶ Ĥⁱ(G₁/U₁, A^{U₁})`;
* `deflation B U₂ i hi : Ĥⁱ(G₂, B) ⟶ Ĥⁱ(G₂/U₂, B^{U₂})` and then
  `(tateCohomologyIsoOfCompatiblePair ē φU i).hom :
     Ĥⁱ(G₂/U₂, B^{U₂}) ⟶ Ĥⁱ(G₁/U₁, A^{U₁})`.

This is the type-correct form of the square requested in the task
(`profinite-cohom-18-5-2-1-2-1-2`); the naive reading
`deflation A U₁ ≫ (iso ē φU).hom = (iso e φ).hom ≫ deflation B U₂` does **not**
type-check (the two relabel isos both run `G₂`-side → `G₁`-side, so the
composites are impossible), and since the relabel maps are isomorphisms the
equation above is equivalent to any reoriented reading.

## Main statements (proofs deferred)

* `DeflationCompatiblePairSquare e φ i hi` — the degree-generic `Prop`.
* `deflation_compatiblePair_naturality_zero`   (proof: profinite-cohom-18-5-2-1-2-1-3)
* `deflation_compatiblePair_naturality_negOne` (proof: profinite-cohom-18-5-2-1-2-1-4)
* `deflation_compatiblePair_naturality_neg`    (proof: profinite-cohom-18-5-2-1-2-1-5)
* `deflation_compatiblePair_naturality` — assembled by case split on `i ≤ 0`.
-/

open CategoryTheory Rep Representation
open CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

section TateNegIsoHomologyCompatiblePair

variable {k : Type u} [CommRing k]
variable {H₁ H₂ : Type u} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]

noncomputable local instance instFintypeH1_dcp : Fintype H₁ := Fintype.ofFinite _
noncomputable local instance instFintypeH2_dcp : Fintype H₂ := Fintype.ofFinite _

/-- **Group-relabel naturality of the homology-duality iso `tateNegIsoHomology`.**
For a group isomorphism `e : H₁ ≃* H₂`, coefficients `A : Rep k H₁`,
`B : Rep k H₂`, a compatible coefficient isomorphism
`φ : Rep.res e.toMonoidHom B ≅ A`, and degree `m = -(n+1) ≤ -2` (`NeZero n`), the
compatible-pair Tate isomorphism `tateCohomologyIsoOfCompatiblePair e φ m`
intertwines the homology-duality isomorphisms
`tateNegIsoHomology _ m n hmn : Θ^{-(n+1)}(·) ≅ Hₙ(·)`
(`TateCohomology.isoGroupHomology`) with the ordinary group-**homology**
change-of-group functoriality map along `(e.symm, ψ)`, where
`ψ = resSymmResHom e B ≫ (resFunctor e.symm.toMonoidHom).map φ.hom : B ⟶ Res_{e⁻¹} A`.

This is the *group-relabel* analogue (public, over the two finite groups
`H₁`, `H₂` directly) of the *coefficient* naturality used inside
`deflationTateNeg_naturality` (`Deflation.lean`); it is the first of the two
infrastructure lemmas needed to discharge the `i ≤ -2` clause of
`deflation_compatiblePair_naturality_neg`.  Both `tateNegIsoHomology _ m n hmn`
and `Foundations.tateCohomologyIsoGroupHomology _ m n hmn` are the component
`(TateCohomology.isoGroupHomology m n hmn).app _`, so the statement is exactly
`Foundations.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology` read
through the `tateNegIsoHomology` abbreviation. -/
-- blueprint.tex profinite-cohom:homology-duality (Θ^{-n-1} ≅ Hₙ)
-- blueprint.tex foundations:conj (Prop. 1.18); foundations:tate-cor-res (Prop. 1.20)
theorem tateNegIsoHomology_compatiblePair_naturality (e : H₁ ≃* H₂)
    {A : Rep k H₁} {B : Rep k H₂} (φ : Rep.res e.toMonoidHom B ≅ A)
    (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    (tateCohomologyIsoOfCompatiblePair e φ m).hom
        ≫ (tateNegIsoHomology A m n hmn).hom
      = (tateNegIsoHomology B m n hmn).hom
        ≫ groupHomology.map e.symm.toMonoidHom
            (resSymmResHom e B ≫ (Rep.resFunctor e.symm.toMonoidHom).map φ.hom) n :=
  tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology e φ m n hmn

end TateNegIsoHomologyCompatiblePair

section DeflationCompatiblePair

variable {k : Type u} [CommRing k]
variable {G₁ G₂ : Type u} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
variable (e : G₁ ≃* G₂) (U₂ : Subgroup G₂) [U₂.Normal]
variable {A : Rep k G₁} {B : Rep k G₂} (φ : Rep.res e.toMonoidHom B ≅ A)

-- Canonical instances for the pulled-back subgroup `U₁ = U₂.comap e` and all the
-- finite quotients in sight, so `deflation`/`tateCohomologyIsoOfCompatiblePair`
-- resolve.
local instance instU1Normal : (U₂.comap e.toMonoidHom).Normal :=
  (‹U₂.Normal›).comap e.toMonoidHom
noncomputable local instance instFintypeG1_dcp : Fintype G₁ := Fintype.ofFinite _
noncomputable local instance instFintypeG2_dcp : Fintype G₂ := Fintype.ofFinite _
noncomputable local instance instFintypeU2_dcp : Fintype U₂ := Fintype.ofFinite _
noncomputable local instance instFintypeComapU2_dcp : Fintype ↥(U₂.comap e.toMonoidHom) :=
  Fintype.ofFinite _
noncomputable local instance instFintypeQuotComapU2_dcp :
    Fintype (G₁ ⧸ U₂.comap e.toMonoidHom) :=
  Fintype.ofFinite _
noncomputable local instance instFintypeQuotU2_dcp : Fintype (G₂ ⧸ U₂) := Fintype.ofFinite _

/-- **Deflation vs. compatible-pair group-relabel square** (degree-generic in
`i ≤ 0`).  The shared LHS = RHS equation asserting that the Tate `deflation`
intertwines with the group-relabeling isomorphism
`tateCohomologyIsoOfCompatiblePair`, on the source via `e` and on the quotient
via `ē = quotRelabelEquiv e U₂` (with `φU = fixedRepCompatIso φ`, `U₁ = e⁻¹(U₂)`):

    (tateCohomologyIsoOfCompatiblePair e φ i).hom ≫ deflation A U₁ i hi
      = deflation B U₂ i hi ≫ (tateCohomologyIsoOfCompatiblePair ē φU i).hom.

Both legs run `Ĥⁱ(G₂, B) ⟶ Ĥⁱ(G₁/U₁, A^{U₁})`; see the module docstring for the
arrow-direction discussion (the task's naive orientation does not type-check). -/
-- blueprint.tex profinite-cohom:deflation (deflation natural under compatible-pair relabel)
-- `@[implicit_reducible]`: a transparent `Prop` wrapper (the bare square equation), so the
-- clause proofs and `.symm` consumers see the equation at `.implicit` transparency.
@[implicit_reducible]
def DeflationCompatiblePairSquare (i : ℤ) (hi : i ≤ 0) : Prop :=
    (tateCohomologyIsoOfCompatiblePair e φ i).hom
        ≫ deflation A (U₂.comap e.toMonoidHom) i hi
      = deflation B U₂ i hi
          ≫ (tateCohomologyIsoOfCompatiblePair (quotRelabelEquiv e U₂)
              (fixedRepCompatIso e U₂ φ) i).hom

set_option backward.isDefEq.respectTransparency false in
/-- **Degree `0` clause** of the deflation/compatible-pair-relabel square
(`i = 0`; deflation is `deflationTateZero`, the identity on invariants). -/
-- blueprint.tex profinite-cohom:deflation (deflation vs relabel, degree 0 clause)
theorem deflation_compatiblePair_naturality_zero (i : ℤ) (hi : i ≤ 0) (h0 : i = 0) :
    DeflationCompatiblePairSquare e U₂ φ i hi := by
  subst h0
  unfold DeflationCompatiblePairSquare
  -- Reduce each deflation at degree `0` to `deflationTateZero`.
  simp only [deflation_apply_zero]
  -- It suffices to check after precomposing with the epimorphism `tateZeroπ B`.
  have : Epi (tateZeroπ B) :=
    (ModuleCat.epi_iff_surjective _).2 (tateZeroπ_surjective _)
  rw [← cancel_epi (tateZeroπ B)]
  -- Push `tateZeroπ` through the relabel isos (degree-0 bridge) and the
  -- degree-0 deflations, using the degree-0 naturality lemmas.
  rw [reassoc_of% (tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair e φ),
    tateZeroπ_comp_deflationTateZero A (U₂.comap e.toMonoidHom),
    reassoc_of% (tateZeroπ_comp_deflationTateZero B U₂),
    tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair (quotRelabelEquiv e U₂)
      (fixedRepCompatIso e U₂ φ)]
  -- Both sides are now `ofHom (composite invariants map) ≫ tateZeroπ (A^{U₁})`;
  -- the two composite invariants maps agree, both acting as `φ.hom` on the
  -- underlying `B`-vectors (`fixedRepCompatIso`/`compatibleInvariantsMap`
  -- carrier lemmas together with the identity inclusion `A^{G₁} ⊆ A^{U₁}`).
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- **Degree `-1` clause** of the deflation/compatible-pair-relabel square
(`i = -1`; deflation is `deflationTateNegOne`, the coefficient norm `N_U`). -/
-- blueprint.tex profinite-cohom:deflation (deflation vs relabel, degree -1 clause)
theorem deflation_compatiblePair_naturality_negOne (i : ℤ) (hi : i ≤ 0) (h1 : i = -1) :
    DeflationCompatiblePairSquare e U₂ φ i hi := by
  subst h1
  unfold DeflationCompatiblePairSquare
  set U₁ := U₂.comap e.toMonoidHom with hU1
  set ē := quotRelabelEquiv e U₂ with hē
  set φU := fixedRepCompatIso e U₂ φ with hφU
  -- Both deflations at degree `-1` are `deflationTateNegOne`.
  rw [deflation_apply_negOne, deflation_apply_negOne]
  -- Presentation-iso abbreviations.
  -- **Key coefficient identity** `N_{U₁} ∘ φ = φU ∘ N_{U₂}` on norm kernels:
  -- the coefficient norm intertwines with the compatible-pair relabel, because
  -- `e` maps the pulled-back subgroup `U₁ = e⁻¹(U₂)` bijectively onto `U₂` and
  -- `φ` is `e`-equivariant.
  have hkey : ∀ x : normKer B,
      coeffNormNormKer A U₁ (compatibleNormKerMap e φ x)
        = compatibleNormKerMap ē φU (coeffNormNormKer B U₂ x) := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    -- The relabel bijection `U₁ ≃ U₂`, `τ ↦ e τ`.
    have hmem : ∀ τ : U₁, e (τ : G₁) ∈ U₂ := fun τ => Subgroup.mem_comap.mp τ.2
    let ι : U₁ → U₂ := fun τ => ⟨e (τ : G₁), hmem τ⟩
    have hbij : Function.Bijective ι := by
      constructor
      · intro a b hab
        exact Subtype.ext (e.injective (Subtype.ext_iff.1 hab))
      · intro σ
        refine ⟨⟨e.symm (σ : G₂), ?_⟩, ?_⟩
        · exact Subgroup.mem_comap.mpr (by
            simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] using σ.2)
        · exact Subtype.ext (e.apply_symm_apply _)
    change (normEndo A U₁) (φ.hom.hom (x : B.V)) = φ.hom.hom ((normEndo B U₂) (x : B.V))
    rw [normEndo_apply, normEndo_apply, map_sum]
    refine Fintype.sum_bijective ι hbij _ _ (fun τ => ?_)
    have hc := Rep.hom_comm_apply φ.hom (τ : G₁) (x : B.V)
    rw [Rep.coe_res_obj_ρ'] at hc
    rw [← hc]
    rfl
  -- Assemble the four presentation-iso conjugations into the reduced `mapQ` square.
  have cE := tateCohomologyIsoOfCompatiblePair_negOne_conj e φ
  have cEb := tateCohomologyIsoOfCompatiblePair_negOne_conj ē φU
  have dA := deflationTateNegOne_conj (A := A) (U := U₁)
  have dB := deflationTateNegOne_conj (A := B) (U := U₂)
  -- Telescoping identities inserting `M(A).inv ≫ M(A).hom` (resp. `M(B^{U₂})`).
  have eqL :
      (modifiedHomologyZeroIsoTateNegOne B).hom
          ≫ (tateCohomologyIsoOfCompatiblePair e φ (-1)).hom
          ≫ deflationTateNegOne A U₁
          ≫ (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U₁)).inv
      = ((modifiedHomologyZeroIsoTateNegOne B).hom
            ≫ (tateCohomologyIsoOfCompatiblePair e φ (-1)).hom
            ≫ (modifiedHomologyZeroIsoTateNegOne A).inv)
          ≫ ((modifiedHomologyZeroIsoTateNegOne A).hom
            ≫ deflationTateNegOne A U₁
            ≫ (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U₁)).inv) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have eqR :
      (modifiedHomologyZeroIsoTateNegOne B).hom
          ≫ deflationTateNegOne B U₂
          ≫ (tateCohomologyIsoOfCompatiblePair ē φU (-1)).hom
          ≫ (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U₁)).inv
      = ((modifiedHomologyZeroIsoTateNegOne B).hom
            ≫ deflationTateNegOne B U₂
            ≫ (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants B U₂)).inv)
          ≫ ((modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants B U₂)).hom
            ≫ (tateCohomologyIsoOfCompatiblePair ē φU (-1)).hom
            ≫ (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U₁)).inv) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- Conjugate the whole square by `M(B).hom` (epi) and `M(A^{U₁}).inv` (mono).
  refine (cancel_epi (modifiedHomologyZeroIsoTateNegOne B).hom).mp ?_
  refine (cancel_mono
    (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U₁)).inv).mp ?_
  simp only [Category.assoc]
  rw [eqL, eqR, cE, dA, cEb, dB]
  -- Reduced to the `mapQ` square, closed by the key coefficient identity.
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  exact congrArg Submodule.Quotient.mk (hkey w)

/-- **Degree `≤ -2` clause** of the deflation/compatible-pair-relabel square
(`i ≤ -2`; deflation is `deflationTateNeg`, homology duality + coinflation +
norm). -/
-- blueprint.tex profinite-cohom:deflation (deflation vs relabel, degree ≤ -2 clause)
theorem deflation_compatiblePair_naturality_neg (i : ℤ) (hi : i ≤ 0) (h2 : i ≤ -2) :
    DeflationCompatiblePairSquare e U₂ φ i hi := by
  -- Degree data `i = -(n+1)`, `n ≥ 1`.
  obtain ⟨n, hmn⟩ : ∃ n : ℕ, i = -((n : ℤ) + 1) :=
    ⟨(-i - 1).toNat, by
      have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
      push_cast [hcast]; omega⟩
  have : NeZero n := ⟨by omega⟩
  unfold DeflationCompatiblePairSquare
  set U₁ := U₂.comap e.toMonoidHom with hU1
  set ē := quotRelabelEquiv e U₂ with hē
  set φU := fixedRepCompatIso e U₂ φ with hφU
  -- Reduce both deflations at `i ≤ -2` to `deflationTateNeg` and expand each to
  -- `tateNegIsoHomology.hom ≫ deflationHomology ≫ tateNegIsoHomology.inv`.
  rw [deflation_apply_neg A U₁ i hi n hmn, deflationTateNeg_eq A U₁ i n hmn,
    deflation_apply_neg B U₂ i hi n hmn, deflationTateNeg_eq B U₂ i n hmn]
  -- The two `tateNegIsoHomology` relabel squares (from -5-1), read as the `.inv`
  -- of the compatible-pair homology iso via `groupHomologyIsoOfCompatiblePair_inv_eq_map`.
  have hS : (tateCohomologyIsoOfCompatiblePair e φ i).hom
        ≫ (tateNegIsoHomology A i n hmn).hom
      = (tateNegIsoHomology B i n hmn).hom
        ≫ (groupHomologyIsoOfCompatiblePair e φ n).inv := by
    rw [tateNegIsoHomology_compatiblePair_naturality e φ i n hmn,
      groupHomologyIsoOfCompatiblePair_inv_eq_map]
  have hQ : (tateCohomologyIsoOfCompatiblePair ē φU i).hom
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants A U₁) i n hmn).hom
      = (tateNegIsoHomology (Rep.quotientToInvariants B U₂) i n hmn).hom
        ≫ (groupHomologyIsoOfCompatiblePair ē φU n).inv := by
    rw [tateNegIsoHomology_compatiblePair_naturality ē φU i n hmn,
      groupHomologyIsoOfCompatiblePair_inv_eq_map]
  -- The central `deflationHomology` relabel square (from -5-2), `.inv` orientation.
  have hDHinv := deflationHomology_compatiblePair_naturality_inv e U₂ φ n
  -- Post-compose with the mono `tateNegIsoHomology (Rep.quotientToInvariants A U₁)).hom` so the
  -- trailing duality inverses cancel and both sides become pure homology maps.
  rw [← cancel_mono (tateNegIsoHomology (Rep.quotientToInvariants A U₁) i n hmn).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hS, hQ]
  simp only [Iso.inv_hom_id_assoc]
  -- Cancel the common leading `tateNegIsoHomology B).hom` and close with the
  -- homology-level deflation/relabel square.
  rw [Iso.cancel_iso_hom_left]
  exact hDHinv

/-- **The Tate deflation intertwines with the compatible-pair group-relabel
isomorphism** (degree-generic over `i ≤ 0`), assembled from the three degree
clauses by case split on `i ≤ 0` (mirroring `deflation_naturality`). -/
-- blueprint.tex profinite-cohom:deflation (deflation natural under compatible-pair relabel)
theorem deflation_compatiblePair_naturality (i : ℤ) (hi : i ≤ 0) :
    DeflationCompatiblePairSquare e U₂ φ i hi := by
  by_cases h0 : i = 0
  · exact deflation_compatiblePair_naturality_zero e U₂ φ i hi h0
  · by_cases h1 : i = -1
    · exact deflation_compatiblePair_naturality_negOne e U₂ φ i hi h1
    · exact deflation_compatiblePair_naturality_neg e U₂ φ i hi (by omega)

end DeflationCompatiblePair

section DeflationCompatiblePairGeneral

/-!
## General deflation transport under an *arbitrary* compatible quotient relabel

`deflation_compatiblePair_naturality` (above) states the deflation/relabel square
for the *canonical* quotient relabel `ē = quotRelabelEquiv e U₂` and its induced
coefficient iso `φU = fixedRepCompatIso`.  Consumers (e.g.
`class-formations-8-1-1-1-2-1-3-1-2-1-1-1-3-3-2-1`) arrive with an *arbitrary*
compatible pair `(eQ, φQ)` on the quotients — the relabel iso produced by their
own `infTransEquiv` / `kerQuotEquiv` bookkeeping — rather than the literal
`quotRelabelEquiv` term.  This lemma is the reusable generalization: any
quotient relabel `eQ` satisfying the group-descent condition
`eQ ∘ mk'(S') = mk'(S) ∘ e` necessarily *equals* `quotRelabelEquiv e S`
(a quotient map is pinned by its action on representatives), and any coefficient
iso `φQ` agreeing with `φ` on underlying vectors *equals* `fixedRepCompatIso`.
The general square therefore reduces, by rewriting `eQ`, `φQ` to their canonical
forms, to `deflation_compatiblePair_naturality`.

The orientation here matches the consumer's (`e : Γ' ≃* Γ`,
`φ : Rep.res e A ≅ B`); it is the canonical lemma read with the roles of the two
groups/coefficients swapped, so the reduction is `.symm` of the canonical square.
-/

variable {k : Type u} [CommRing k]
variable {Γ Γ' : Type u} [Group Γ] [Finite Γ] [Group Γ'] [Finite Γ']
variable (e : Γ' ≃* Γ) (A : Rep k Γ) (B : Rep k Γ')
variable (φ : Rep.res e.toMonoidHom A ≅ B)
variable (S : Subgroup Γ) [S.Normal] (S' : Subgroup Γ') [S'.Normal]

noncomputable local instance instFintypeΓ_dcpg : Fintype Γ := Fintype.ofFinite _
noncomputable local instance instFintypeΓ'_dcpg : Fintype Γ' := Fintype.ofFinite _
noncomputable local instance instFintypeS_dcpg : Fintype ↥S := Fintype.ofFinite _
noncomputable local instance instFintypeS'_dcpg : Fintype ↥S' := Fintype.ofFinite _
noncomputable local instance instFintypeQuotS_dcpg : Fintype (Γ ⧸ S) := Fintype.ofFinite _
noncomputable local instance instFintypeQuotS'_dcpg : Fintype (Γ' ⧸ S') := Fintype.ofFinite _

/-- **General deflation compatible-pair transport naturality** (group-side
analogue of `deflation_naturality` / `deflation_thirdIso_naturality`, for an
*arbitrary* compatible quotient relabel).  Given finite groups `Γ`, `Γ'`, a group
isomorphism `e : Γ' ≃* Γ` with a compatible coefficient iso
`φ : Rep.res e A ≅ B`, normal subgroups `S ⊴ Γ`, `S' ⊴ Γ'` with
`S' = S.comap e`, and an induced compatible pair `(eQ, φQ)` on the quotients
subject to the group-descent condition `hcompatG` (`eQ ∘ mk'(S') = mk'(S) ∘ e`)
and the coefficient-descent condition `hcompatφ` (`φQ` agrees with `φ` on
underlying vectors), the Tate `deflation` family commutes with the two
compatible-pair transports for every `j ≤ 0`:

    deflation A S j hj ≫ (tateCohomologyIsoOfCompatiblePair eQ φQ j).hom
      = (tateCohomologyIsoOfCompatiblePair e φ j).hom ≫ deflation B S' j hj.

Proven by pinning `eQ = quotRelabelEquiv e S` (from `hcompatG`, since the
quotient map is an epi) and `φQ = fixedRepCompatIso e S φ` (from `hcompatφ`),
then invoking the canonical `deflation_compatiblePair_naturality`. -/
-- blueprint.tex profinite-cohom:deflation (deflation transport under an arbitrary compatible pair)
theorem deflation_compatiblePair_naturality_general
    (hS : S' = S.comap e.toMonoidHom)
    (eQ : (Γ' ⧸ S') ≃* (Γ ⧸ S))
    (φQ : Rep.res eQ.toMonoidHom (Rep.quotientToInvariants A S)
      ≅ Rep.quotientToInvariants B S')
    (hcompatG : eQ.toMonoidHom.comp (QuotientGroup.mk' S')
        = (QuotientGroup.mk' S).comp e.toMonoidHom)
    (hcompatφ : ∀ x : (Rep.quotientToInvariants A S).V,
        ((φQ.hom.hom x : (Rep.quotientToInvariants B S').V) : B.V) = φ.hom.hom (x : A.V))
    (j : ℤ) (hj : j ≤ 0) :
    deflation A S j hj ≫ (tateCohomologyIsoOfCompatiblePair eQ φQ j).hom
      = (tateCohomologyIsoOfCompatiblePair e φ j).hom ≫ deflation B S' j hj := by
  subst hS
  have : Fintype ↥(S.comap e.toMonoidHom) := Fintype.ofFinite _
  have : Fintype (Γ' ⧸ S.comap e.toMonoidHom) := Fintype.ofFinite _
  -- The group-descent condition pins `eQ` to the canonical quotient relabel.
  have heQ : eQ = quotRelabelEquiv e S := by
    apply MulEquiv.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      have hg := DFunLike.congr_fun hcompatG g
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.mk'_apply] at hg
      rw [quotRelabelEquiv_mk]
      exact hg
  subst heQ
  -- The coefficient-descent condition pins `φQ` to the canonical relabel iso.
  have hφQ : φQ = fixedRepCompatIso e S φ := by
    apply Iso.ext
    apply Rep.hom_ext
    ext x
    exact (hcompatφ x).trans (fixedRepCompatIso_hom_apply_coe e S φ x).symm
  subst hφQ
  -- Now both sides are the canonical square, read in the opposite orientation.
  exact (deflation_compatiblePair_naturality e S φ j hj).symm

end DeflationCompatiblePairGeneral

end CFT.ProfiniteCohomology
