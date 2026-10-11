/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.ContCohomology.QuotientRelabel

public import CFT.RepresentationTheory.Homological.TateCohomology.HomologyGroupIso


/-!
# Group-relabel naturality of `deflationHomology`

For a group isomorphism `e : G₁ ≃* G₂`, a normal subgroup `U₂ ⊴ G₂` with
pulled-back subgroup `U₁ = U₂.comap e`, coefficients `A : Rep k G₁`,
`B : Rep k G₂`, and a compatible coefficient isomorphism
`φ : Rep.res e.toMonoidHom B ≅ A`, this file establishes that the deflation on
homology `deflationHomology` (coinflation followed by the coefficient norm) is
natural with respect to the compatible-pair group-relabel homology isomorphism
`groupHomologyIsoOfCompatiblePair` on the source `(e, φ)` and on the quotient
`(ē, φᵁ)` with `ē = quotRelabelEquiv e U₂`, `φᵁ = fixedRepCompatIso e U₂ φ`.

This is the *group-relabel* analogue of the *coefficient* naturality
`deflation_naturality`/`deflationHomology` compatibility used inside
`deflationTateNeg_naturality` (`Deflation.lean`), and one of the two infra
lemmas (with the `tateNegIsoHomology` relabel naturality) that discharge
`deflation_compatiblePair_naturality_neg`
(task `profinite-cohom-18-5-2-1-2-1-5`).

## Main results

* `normEndo_compat` — the norm endomorphism commutes with the relabel:
  `N_{U₂}(φ.inv x) = φ.inv (N_{U₁} x)`, the reindexing of the norm sum by `e`
  over the bijection `U₁ ≃ U₂`.
* `deflationHomology_compatiblePair_naturality` — the `.hom`-oriented square.
* `deflationHomology_compatiblePair_naturality_inv` — the `.inv`-oriented square,
  matching the arrow directions of `DeflationCompatiblePairSquare`.
-/

@[expose] public section

open CategoryTheory Rep Representation groupHomology
open TateCohomology

namespace ContinuousCohomology

universe u

section DeflationHomologyRelabel

-- Route P (p15-finite-refactor-6-2): hypothesis binders [Fintype _] -> [Finite _];
-- the source's file-level `attribute [local instance] Fintype.ofFinite` is not needed here
-- (removed, port standard rule 1).
variable {k : Type u} [CommRing k]
variable {G₁ G₂ : Type u} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
variable (e : G₁ ≃* G₂) (U₂ : Subgroup G₂) [U₂.Normal]
variable {A : Rep k G₁} {B : Rep k G₂} (φ : Rep.res e.toMonoidHom B ≅ A)

local instance instU1Normal_dhr : (U₂.comap e.toMonoidHom).Normal :=
  (‹U₂.Normal›).comap e.toMonoidHom
noncomputable local instance instFintypeU2_dhr : Fintype U₂ := Fintype.ofFinite _
noncomputable local instance instFintypeComapU2_dhr :
    Fintype ↥(U₂.comap e.toMonoidHom) := Fintype.ofFinite _
noncomputable local instance instFintypeQuotComapU2_dhr :
    Fintype (G₁ ⧸ U₂.comap e.toMonoidHom) := Fintype.ofFinite _
noncomputable local instance instFintypeQuotU2_dhr : Fintype (G₂ ⧸ U₂) := Fintype.ofFinite _

omit [U₂.Normal] in
/-- **The norm endomorphism commutes with the group relabel.**  For a compatible
pair `(e, φ)` and `U₁ = e⁻¹(U₂)`, the `U₂`-norm of `φ.inv x` equals `φ.inv` of
the `U₁`-norm of `x`.  Proof: `φ.inv` intertwines `A.ρ τ` with `B.ρ (e τ)`, so
the norm sum over `U₁` reindexes by the bijection `τ ↦ e τ : U₁ ≃ U₂`. -/
-- blueprint.tex profinite-cohom:deflation (coefficient norm relabel-naturality)
lemma normEndo_compat (x : A.V) :
    normEndo B U₂ (φ.inv.hom x)
      = φ.inv.hom (normEndo A (U₂.comap e.toMonoidHom) x) := by
  classical
  rw [normEndo_apply, normEndo_apply, map_sum]
  refine (Fintype.sum_bijective
      (fun τ : U₂.comap e.toMonoidHom =>
        (⟨e τ.1, (Subgroup.mem_comap.1 τ.2)⟩ : U₂))
      ?_ _ _ (fun τ => ?_)).symm
  · constructor
    · intro σ τ h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    · rintro ⟨g, hg⟩
      refine ⟨⟨e.symm g, ?_⟩, ?_⟩
      · rw [Subgroup.mem_comap]; simpa using hg
      · exact Subtype.ext (by simp)
  · have h := Rep.hom_comm_apply φ.inv τ.1 x
    simpa using h

/-- `deflationHomology` folded into a single `groupHomology.map` (local copy of the
private `deflationHomology_as_map`, needed here across module boundaries). -/
private lemma deflationHomology_as_map' {G : Type u} [Group G] (C : Rep k G)
    (U : Subgroup G) [U.Normal] [Finite U] (m : ℕ) :
    deflationHomology C U m
      = groupHomology.map ((MonoidHom.id (G ⧸ U)).comp (QuotientGroup.mk' U))
          (Rep.toCoinvariantsMkQ C U
            ≫ (Rep.resFunctor (QuotientGroup.mk' U)).map (coeffNorm C U)) m := by
  rw [deflationHomology_eq, coinflationHomology_eq, groupHomology.functor_map]
  exact (@groupHomology.map_comp k _ G (G ⧸ U) (G ⧸ U) _ _ _
    C (C.quotientToCoinvariants U) (Rep.quotientToInvariants C U) (QuotientGroup.mk' U)
    (MonoidHom.id (G ⧸ U)) (Rep.toCoinvariantsMkQ C U) (coeffNorm C U) m).symm

/-- Carrier lemma for the coefficient composite `C → C_U → C^U` of `deflationHomology` as a
single `groupHomology.map` (`deflationHomology_as_map'`): the coinvariant projection followed by
`coeffNorm` restricted along `G ↠ G/U` is the norm `normEndo C U` on underlying vectors.
Consumers should rewrite with this instead of unfolding the composite: its middle object is
`Rep.toCoinvariants C U`, met as `Rep.res (mk' U) (quotientToCoinvariants C U)`, so `Rep.hom_comp`
does not split it. -/
-- blueprint.tex profinite-cohom:deflation (clause (i): coefficient of deflation on vectors)
lemma toCoinvariantsMkQ_resMap_coeffNorm_apply {G : Type u} [Group G] (C : Rep k G)
    (U : Subgroup G) [U.Normal] [Finite U] (x : C.V) :
    (((Rep.toCoinvariantsMkQ C U ≫ Rep.resMap (QuotientGroup.mk' U) (coeffNorm C U)).hom.toLinearMap
        x : (Rep.quotientToInvariants C U).V) : C.V) = normEndo C U x :=
  rfl

/-- **Group-relabel naturality of `deflationHomology` (`.hom` orientation).**
The deflation on homology intertwines with the compatible-pair group-relabel
homology isos on the source `(e, φ)` and the quotient `(ē, φᵁ)`. -/
-- blueprint.tex profinite-cohom:deflation (deflationHomology natural under compatible-pair relabel)
theorem deflationHomology_compatiblePair_naturality (n : ℕ) :
    deflationHomology A (U₂.comap e.toMonoidHom) n
        ≫ (groupHomologyIsoOfCompatiblePair (quotRelabelEquiv e U₂)
            (fixedRepCompatIso e U₂ φ) n).hom
      = (groupHomologyIsoOfCompatiblePair e φ n).hom ≫ deflationHomology B U₂ n := by
  rw [groupHomologyIsoOfCompatiblePair_hom, groupHomologyIsoOfCompatiblePair_hom,
    deflationHomology_as_map', deflationHomology_as_map',
    ← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ n
  · -- group hom equality: `ē ∘ mk' U₁ = mk' U₂ ∘ e`
    ext g
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, QuotientGroup.mk'_apply,
      quotRelabelEquiv_toMonoidHom_apply]
    rfl
  · -- coefficient linear map equality, checked on underlying vectors
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    -- LHS coe = φ.inv (N_{U₁} x); RHS coe = N_{U₂} (φ.inv x)
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
      LinearMap.coe_comp, Representation.IntertwiningMap.coe_toLinearMap, Function.comp_apply,
      Rep.resMap_hom_toLinearMap]
    -- read `fixedRepCompatIso`'s inverse through its carrier lemma, not by unfolding it
    rw [fixedRepCompatIso_inv_apply_coe]
    change (φ.inv.hom (normEndo A (U₂.comap e.toMonoidHom) x) : B.V)
      = normEndo B U₂ (φ.inv.hom x)
    rw [normEndo_compat]

/-- **Group-relabel naturality of `deflationHomology` (`.inv` orientation).**
The arrow directions match `DeflationCompatiblePairSquare`:
`α.inv ≫ deflationHomology A U₁ = deflationHomology B U₂ ≫ β.inv`
where `α`, `β` are the compatible-pair homology isos on `(e, φ)`, `(ē, φᵁ)`. -/
-- blueprint.tex profinite-cohom:deflation (deflationHomology natural under compatible-pair relabel)
theorem deflationHomology_compatiblePair_naturality_inv (n : ℕ) :
    (groupHomologyIsoOfCompatiblePair e φ n).inv
        ≫ deflationHomology A (U₂.comap e.toMonoidHom) n
      = deflationHomology B U₂ n
          ≫ (groupHomologyIsoOfCompatiblePair (quotRelabelEquiv e U₂)
              (fixedRepCompatIso e U₂ φ) n).inv := by
  have h := deflationHomology_compatiblePair_naturality e U₂ φ n
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact h

/-- **Generalized group-relabel naturality of `deflationHomology` (`.hom`).**

Unlike `deflationHomology_compatiblePair_naturality`, whose quotient-side iso is
fixed to the literal shape `groupHomologyIsoOfCompatiblePair (quotRelabelEquiv e U₂)
(fixedRepCompatIso e U₂ φ)`, this fires on *any* quotient compatible pair
`(ē, ψ)` over the same quotient types whose group iso is `mk'`-compatible with the
source `e` (`hē : ∀ g, ē (mk g) = mk (e g)`) and whose coefficient iso agrees on
carriers with the canonical `fixedRepCompatIso` (`hψ`).  The `mk'`-compatibility
forces `ē = quotRelabelEquiv e U₂`, so the square reduces to the concrete lemma
via `groupHomologyIsoOfCompatiblePair_congr_group`.  This is the reusable hook that
lets `deflationHomology`-naturality be applied to relabels not syntactically in
the `quotRelabelEquiv`/`comap` form (`layerBridgeEquiv.symm`, `corLayerEquiv`,
`infTransEquiv.symm`, once transported to the `comap` quotient types). -/
-- blueprint.tex profinite-cohom:deflation (deflationHomology natural under
-- any mk'-compatible relabel)
theorem deflationHomology_compatiblePair_naturality_gen
    (ē : (G₁ ⧸ U₂.comap e.toMonoidHom) ≃* (G₂ ⧸ U₂))
    (ψ : Rep.res ē.toMonoidHom (Rep.quotientToInvariants B U₂) ≅
      Rep.quotientToInvariants A (U₂.comap e.toMonoidHom))
    (hē : ∀ g : G₁, ē (QuotientGroup.mk g) = QuotientGroup.mk (e g))
    (hψ : ψ.hom.hom.toLinearMap = (fixedRepCompatIso e U₂ φ).hom.hom.toLinearMap)
    (n : ℕ) :
    deflationHomology A (U₂.comap e.toMonoidHom) n
        ≫ (groupHomologyIsoOfCompatiblePair ē ψ n).hom
      = (groupHomologyIsoOfCompatiblePair e φ n).hom ≫ deflationHomology B U₂ n := by
  have hēeq : ē = quotRelabelEquiv e U₂ := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H g => rw [hē g, quotRelabelEquiv_mk]
  rw [groupHomologyIsoOfCompatiblePair_congr_group ψ (fixedRepCompatIso e U₂ φ) n
      hēeq hψ]
  exact deflationHomology_compatiblePair_naturality e U₂ φ n

/-- **Generalized group-relabel naturality of `deflationHomology` (`.inv`).**
The `.inv`-oriented form matching `DeflationCompatiblePairSquare`, for any
`mk'`-compatible quotient pair `(ē, ψ)` — the reusable hook consumed by the
transition/restriction bridge squares. -/
-- blueprint.tex profinite-cohom:deflation (deflationHomology natural under
-- any mk'-compatible relabel)
theorem deflationHomology_compatiblePair_naturality_gen_inv
    (ē : (G₁ ⧸ U₂.comap e.toMonoidHom) ≃* (G₂ ⧸ U₂))
    (ψ : Rep.res ē.toMonoidHom (Rep.quotientToInvariants B U₂) ≅
      Rep.quotientToInvariants A (U₂.comap e.toMonoidHom))
    (hē : ∀ g : G₁, ē (QuotientGroup.mk g) = QuotientGroup.mk (e g))
    (hψ : ψ.hom.hom.toLinearMap = (fixedRepCompatIso e U₂ φ).hom.hom.toLinearMap)
    (n : ℕ) :
    (groupHomologyIsoOfCompatiblePair e φ n).inv
        ≫ deflationHomology A (U₂.comap e.toMonoidHom) n
      = deflationHomology B U₂ n
          ≫ (groupHomologyIsoOfCompatiblePair ē ψ n).inv := by
  have h := deflationHomology_compatiblePair_naturality_gen e U₂ φ ē ψ hē hψ n
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact h

/-- **Subgroup-equality / quotient-relabel transport of `deflationHomology`
naturality (`.inv`).**

The generalized lemma `deflationHomology_compatiblePair_naturality_gen_inv` fires
only when the quotient-side relabel `ē` lives over the *literal* pulled-back
quotient type `G₁ ⧸ (U₂.comap e)`.  In the transition/restriction bridge squares,
the relabel `ē` (e.g. `(layerBridgeEquiv …).symm`) instead lives over a
*different* quotient group `Q₀` — the double-quotient identification differs from
`G₁ ⧸ (U₂.comap e)` by Noether's third isomorphism and a propositional subgroup
equality (`corLayerEquiv_map_layer`), so `_gen_inv` cannot even typecheck against
the goal (confirmed obstruction, task -3-1-3 run 4).

This lemma absorbs *all* such propositional/type discrepancies into a single
bridging equiv `t : Q₀ ≃* (G₁ ⧸ U₂.comap e)` with coefficient iso `χ`.  Whenever
the goal's `ē` factors as `ē = t.trans (quotRelabelEquiv e U₂)` (checked
pointwise on classes by `ht`) and the goal's `ψ` agrees on carriers with the
induced composite coefficient iso (`hψ`), it rewrites
`deflationHomology B U₂ n ≫ (iso ē ψ).inv` into
`(iso e φ).inv ≫ deflationHomology A (comap) n ≫ (iso t χ).inv`, i.e. it pulls the
full-group relabel `(iso e φ).inv` out to the front (so it can cancel against the
sibling factor on the other side of the bridge square) leaving only the pure
quotient-relabel transport `(iso t χ).inv`.

The proof uses no new `deflationHomology` naturality: it factors the
compatible-pair iso via `groupHomologyIsoOfCompatiblePair_trans` and closes with
the already-proved concrete `deflationHomology_compatiblePair_naturality_inv`.
This is the reusable hook consumed by both the transition bridge
(`layerBridgeEquiv`/`corLayerEquiv` and `infTransEquiv` factors) and the sibling
restriction square. -/
-- blueprint.tex profinite-cohom:deflation (deflationHomology naturality transported
-- across a quotient-relabel / subgroup equality)
theorem deflationHomology_compatiblePair_naturality_transport_inv
    {Q₀ : Type u} [Group Q₀]
    (t : Q₀ ≃* (G₁ ⧸ U₂.comap e.toMonoidHom))
    {A₀ : Rep k Q₀}
    (χ : Rep.res t.toMonoidHom (Rep.quotientToInvariants A (U₂.comap e.toMonoidHom)) ≅ A₀)
    (ē : Q₀ ≃* (G₂ ⧸ U₂))
    (ψ : Rep.res ē.toMonoidHom (Rep.quotientToInvariants B U₂) ≅ A₀)
    (ht : ∀ q : Q₀, ē q = quotRelabelEquiv e U₂ (t q))
    (hψ : ψ.hom.hom.toLinearMap
        = ((Iso.refl (Rep.res (t.trans (quotRelabelEquiv e U₂)).toMonoidHom
                (Rep.quotientToInvariants B U₂))) ≪≫
              (Rep.resFunctor t.toMonoidHom).mapIso (fixedRepCompatIso e U₂ φ) ≪≫
                χ).hom.hom.toLinearMap)
    (n : ℕ) :
    (groupHomologyIsoOfCompatiblePair e φ n).inv
        ≫ deflationHomology A (U₂.comap e.toMonoidHom) n
        ≫ (groupHomologyIsoOfCompatiblePair t χ n).inv
      = deflationHomology B U₂ n
          ≫ (groupHomologyIsoOfCompatiblePair ē ψ n).inv := by
  have hetrans : ē = t.trans (quotRelabelEquiv e U₂) := by
    ext q; exact ht q
  rw [groupHomologyIsoOfCompatiblePair_congr_group ψ
        ((Iso.refl (Rep.res (t.trans (quotRelabelEquiv e U₂)).toMonoidHom
            (Rep.quotientToInvariants B U₂))) ≪≫
          (Rep.resFunctor t.toMonoidHom).mapIso (fixedRepCompatIso e U₂ φ) ≪≫ χ)
        n hetrans hψ,
      groupHomologyIsoOfCompatiblePair_trans t (quotRelabelEquiv e U₂) χ
        (fixedRepCompatIso e U₂ φ) n,
      Iso.trans_inv,
      ← reassoc_of% deflationHomology_compatiblePair_naturality_inv e U₂ φ n]

end DeflationHomologyRelabel

end ContinuousCohomology
