/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerCompact

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup


/-!
# Duality — the folded negative-degree deflation coefficient morphism

This module provides the coefficient-level `Rep ℤ (G ⧸ V)`-morphism underlying
the *chains-side* deflation term maps of the concrete finite-layer deflation
cochain map (parent task `dual-3-2-2-2-1-1-1`).

For `A C : Rep ℤ G` and normal subgroups `V ≤ U` we build

  `deflCoeffNeg A C hVU :
     Rep.quotientToInvariants (homRep A C) V ⟶
       Rep.res π (Rep.quotientToInvariants (homRep A C) U)`

where `π := QuotientGroup.map V U (MonoidHom.id G) hVU : (G ⧸ V) →* (G ⧸ U)` is
the natural projection.  This is the *folded* single coefficient morphism
obtained (at the level of coefficients) from the honest three-step chains route
of `deflationHomology (Rep.quotientToInvariants (homRep A C) V) (quotOfQuot V U)` followed by the
third-isomorphism-theorem coefficient transport:

1. **coinflation coinvariants** — `Rep.toCoinvariantsMkQ` for the quotient
   subgroup `quotOfQuot V U ≤ G ⧸ V`;
2. **coefficient norm** — `ContinuousCohomology.coeffNorm`;
3. **third-iso transport** — `TateCohomology.infTransCoeffIso`, re-oriented from
   `res e.symm (nested) ≅ coeffM U` into `nested ⟶ res e (coeffM U)`.

The three underlying group homomorphisms compose to `π`
(`TateCohomology.infTransEquiv_comp_mk'_mk'` folded over `G ⧸ V`), which is what
makes this the single coefficient morphism the downstream chains map consumes.
-/

@[expose] public section

open CategoryTheory Rep Representation ContinuousCohomology TateCohomology

namespace TateCohomology

universe u

variable {G : Type} [Group G]

/-- On underlying vectors, the coinvariant projection followed by the restriction along
`G ↠ G ⧸ S` of a morphism `p` out of the `S`-coinvariants is `p` applied to the coinvariant
class. The composite only typechecks because Mathlib's `Rep.toCoinvariants A S` and
`Rep.res (mk' S) (Rep.quotientToCoinvariants A S)` agree by unfolding the plain def
`Representation.ofQuotient` (Mathlib's own convention, cf. `Rep.resOfQuotientIso := Iso.refl _`);
stating that once here lets consumers rewrite with plain `rw` instead of `erw`. -/
theorem toCoinvariantsMkQ_comp_resFunctor_map_hom_apply {k H : Type*} [CommRing k] [Group H]
    (B : Rep k H) (S : Subgroup H) [S.Normal] {N : Rep k (H ⧸ S)}
    (p : B.quotientToCoinvariants S ⟶ N) (x : B.V) :
    ((B.toCoinvariantsMkQ S ≫ (Rep.resFunctor (QuotientGroup.mk' S)).map p).hom.toLinearMap x :
        N.V)
      = p.hom.toLinearMap (Coinvariants.mk (B.ρ.comp S.subtype) x) :=
  rfl

section DeflCoeffNeg

variable (A C : Rep ℤ G) {V U : Subgroup G} [V.Normal] [U.Normal]

/-- The natural projection `(G ⧸ V) →* (G ⧸ U)` for `V ≤ U`, `[u] ↦ [u]`. -/
-- blueprint.tex profinite-cohom:deflation — projection `G/V ↠ G/U`
abbrev deflProj (hVU : V ≤ U) : (G ⧸ V) →* (G ⧸ U) :=
  QuotientGroup.map V U (MonoidHom.id G) (by simpa using hVU)

/-- Compatibility of the folded three-step quotient maps with `deflProj`:
`e ∘ mk'(V/… i.e. quotOfQuot V U) = deflProj` as maps `(G ⧸ V) →* (G ⧸ U)`,
where `e = QuotientGroup.quotientQuotientEquivQuotient V U hVU`.  This is
`infTransEquiv_comp_mk'_mk'` folded
over `G ⧸ V` (the case where the outer group is already `G ⧸ V`). -/
-- blueprint.tex foundations:inf (Def. 1.15) — folded quotient-map compatibility
theorem infTransEquiv_comp_mk'_eq_deflProj (hVU : V ≤ U) :
    (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom.comp
        (QuotientGroup.mk' (quotOfQuot V U)) = deflProj hVU := by
  refine MonoidHom.ext fun x => ?_
  refine QuotientGroup.induction_on x fun a => ?_
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, deflProj]
  exact QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk V U hVU a

/-- The third-isomorphism coefficient morphism re-oriented for the *chains* side:
`(coeffM V)^{U/V} ⟶ res e (coeffM U)`, where
`e = QuotientGroup.quotientQuotientEquivQuotient V U hVU`.

Its underlying linear map is the identity-on-underlying-vectors linear equivalence
`infTransCoeffLinearEquiv`, i.e. the same underlying map as
`(infTransCoeffIso …).hom`; only the equivariance group is transported from
`G ⧸ U` (over `res e.symm`) to `(G ⧸ V) ⧸ (quotOfQuot V U)` (over `res e`) using
`e.symm (e g') = g'`. -/
-- blueprint.tex foundations:inf (Def. 1.15) — re-oriented coefficient morphism
noncomputable def deflCoeffThird (hVU : V ≤ U) :
    (Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U) ⟶
      Rep.res (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
        (Rep.quotientToInvariants (homRep A C) U) :=
  eqToHom (by
      have hid : (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.toMonoidHom.comp
          (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom = MonoidHom.id _ := by
        ext x; simp
      -- `res e (res e.symm nested)` is defeq `res (e.symm.comp e) nested`; then `hid`
      -- reduces the group hom to the identity, and `res id` is defeq the object.
      refine Eq.trans ?_ (congrArg
        (fun m => (Rep.resFunctor m).obj
          ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)))
        hid.symm)
      rfl) ≫
    (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom).map
      (infTransCoeffIso (homRep A C) V U hVU).hom

/-- **Folded negative-degree deflation coefficient morphism**
(`dual-3-2-2-2-1-1-1-1`).  The coefficient-level `Rep ℤ (G ⧸ V)`-morphism
`coeffM V ⟶ res π (coeffM U)` underlying the chains-side deflation term maps,
`π = deflProj hVU`.  It is the composite of the coinvariant projection, the
coefficient norm, and the re-oriented third-iso transport `deflCoeffThird`,
transported along `infTransEquiv_comp_mk'_eq_deflProj`. -/
-- blueprint.tex profinite-cohom:deflation — folded deflation coefficient morphism
noncomputable def deflCoeffNeg [Finite (G ⧸ V)] (hVU : V ≤ U) :
    Rep.quotientToInvariants (homRep A C) V ⟶
      Rep.res (deflProj hVU) (Rep.quotientToInvariants (homRep A C) U) :=
  haveI : Fintype (quotOfQuot V U) := Fintype.ofFinite _
  (Rep.toCoinvariantsMkQ (Rep.quotientToInvariants (homRep A C) V) (quotOfQuot V U) ≫
    (Rep.resFunctor (QuotientGroup.mk' (quotOfQuot V U))).map
      (coeffNorm (Rep.quotientToInvariants (homRep A C) V) (quotOfQuot V U) ≫
        deflCoeffThird A C hVU)) ≫
    eqToHom (congrArg (fun m => (Rep.resFunctor m).obj (Rep.quotientToInvariants (homRep A C) U))
      (infTransEquiv_comp_mk'_eq_deflProj hVU))

/-- **Negative-degree deflation term maps** (`dual-3-2-2-2-1-1-1-2`).  For each
`n : ℕ`, the ℤ-linear degree-`-(n+1)` term map of the chains-side deflation
cochain map, `(tateComplex (coeffM V)).X (-(n+1)) ⟶ (tateComplex (coeffM U)).X (-(n+1))`,
obtained by wrapping the folded coefficient morphism `deflCoeffNeg` into
`groupHomology.chainsMap` along the projection `π = deflProj hVU`.

The target is stated with the `(tateComplex _).X (-(↑n+1))` signature (so the
assembly child can plug it in directly); it is defeq to `(inhomogeneousChains _).X n`
via `(tateComplex M).X (Int.negSucc n) = (inhomogeneousChains M).X n`
(cf. `tateComplex.evalNeg`), and `-(↑n+1) = Int.negSucc n`. -/
-- blueprint.tex profinite-cohom:deflation — negative-degree deflation term maps
@[implicit_reducible]
noncomputable def deflNegTermMap [Finite (G ⧸ V)] [Finite (G ⧸ U)]
    (hVU : V ≤ U) (n : ℕ) :
    (tateComplex (Rep.quotientToInvariants (homRep A C) V)).X (-(n + 1 : ℤ)) ⟶
      (tateComplex (Rep.quotientToInvariants (homRep A C) U)).X (-(n + 1 : ℤ)) :=
  (groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)).f n

/-- On underlying `homRep A C`-vectors the folded deflation coefficient morphism is the norm
endomorphism `N_{U/V} = ∑_{τ ∈ U/V} ρ(τ)`: the coinvariant projection, the coefficient norm and
the third-isomorphism transport `deflCoeffThird` leave the vectors unchanged. -/
-- Long proof (≈49 tactic lines), PORT_STANDARD rule 7.
-- * Necessary? It peels the three factors of `deflCoeffNeg` (`eqToHom` relabel, coinvariant
--   projection, `coeffNorm ≫ deflCoeffThird`) on vectors. The four `Module ℤ … := hV2` lets are
--   the rc3 idiom (BUMP.md A.1). The coinvariant-projection step goes through
--   `toCoinvariantsMkQ_comp_resFunctor_map_hom_apply` (Mathlib `ofQuotient` seam stated once).
-- * General lemma / construction? It *is* the extraction: before this port the body appeared
--   twice (`deflCoeffNeg_norm_mapsTo_ker` and `coeffTopology_continuous_deflCoeffNeg`).
--   Coercion lemmas for `deflCoeffThird`/`coeffNorm` at their definitions would shorten it.
-- * Strategy? Direct.
-- blueprint.tex profinite-cohom:deflation — the folded coefficient morphism on vectors
theorem deflCoeffNeg_hom_coe [Finite (G ⧸ V)] (hVU : V ≤ U)
    (y : (Rep.quotientToInvariants (homRep A C) V).V) :
    (((deflCoeffNeg A C hVU).hom y :
        (Rep.res (deflProj hVU) (Rep.quotientToInvariants (homRep A C) U)).V) : homRep A C)
      = ((normEndo (Rep.quotientToInvariants (homRep A C) V) (quotOfQuot V U) y :
          (Rep.quotientToInvariants (homRep A C) V).V) : homRep A C) := by
  have : Fintype (quotOfQuot V U) := Fintype.ofFinite _
  let : Module ℤ (↑(Rep.quotientToInvariants (homRep A C) V)) :=
    (Rep.quotientToInvariants (homRep A C) V).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants (homRep A C) U)) :=
    (Rep.quotientToInvariants (homRep A C) U).hV2
  let : Module ℤ
      (↑((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))) :=
    ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)).hV2
  let : Module ℤ
      (↑((Rep.quotientToInvariants (homRep A C) V).quotientToCoinvariants (quotOfQuot V U))) :=
    ((Rep.quotientToInvariants (homRep A C) V).quotientToCoinvariants (quotOfQuot V U)).hV2
  -- `deflCoeffThird` is the identity on underlying `M`-vectors (third-iso transport).
  have hT : ∀
      (z : ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)).V),
      (((deflCoeffThird A C hVU).hom.toLinearMap z :
          (Rep.res (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
              (Rep.quotientToInvariants (homRep A C) U)).V) : homRep A C)
        = ((z.1 : (Rep.quotientToInvariants (homRep A C) V).V) : homRep A C) := by
    have hEqid : ∀ {W : Rep ℤ ((G ⧸ V) ⧸ quotOfQuot V U)}
        (h : (Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U) = W)
        (z' : ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)).V),
        HEq ((Hom.hom (eqToHom h)) z') z' := by
      rintro W rfl z'; rfl
    intro z
    rw [deflCoeffThird, Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
      resMap_hom_toLinearMap]
    simp only [infTransCoeffIso, Rep.mkIso_hom_hom_toLinearMap,
      Representation.IntertwiningMap.coe_toLinearMap]
    exact congrArg (fun w => ((infTransCoeffLinearEquiv (homRep A C) V U hVU w :
        (Rep.quotientToInvariants (homRep A C) U).V) : homRep A C)) (eq_of_heq (hEqid _ z))
  -- kill the outer `eqToHom` relabel (it is the identity on underlying `M`-vectors)
  have hE : ∀ {φ : (G ⧸ V) →* G ⧸ U}
      (hh : (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom.comp
          (QuotientGroup.mk' (quotOfQuot V U)) = φ)
      (z : (Rep.res ((QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom.comp
          (QuotientGroup.mk' (quotOfQuot V U))) (Rep.quotientToInvariants (homRep A C) U)).V),
      ((((eqToHom (congrArg
            (fun m => (Rep.resFunctor m).obj (Rep.quotientToInvariants (homRep A C) U))
                hh)).hom.toLinearMap z :
          (Rep.res φ (Rep.quotientToInvariants (homRep A C) U)).V)) : homRep A C)
        = ((z : (Rep.quotientToInvariants (homRep A C) U).V) : homRep A C) := by
    rintro φ rfl z; rfl
  rw [show ((deflCoeffNeg A C hVU).hom y :
        (Rep.res (deflProj hVU) (Rep.quotientToInvariants (homRep A C) U)).V)
      = (deflCoeffNeg A C hVU).hom.toLinearMap y from rfl, deflCoeffNeg]
  rw [Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
    hE (infTransEquiv_comp_mk'_eq_deflProj hVU)]
  rw [toCoinvariantsMkQ_comp_resFunctor_map_hom_apply, Rep.hom_comp_toLinearMap,
    LinearMap.comp_apply, hT, coeffNorm_hom_apply_mk]

end DeflCoeffNeg

end TateCohomology
