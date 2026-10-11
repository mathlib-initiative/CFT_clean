/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyDualityChainIso

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRep

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.ThirdIsoReconcile


/-!
# Change-of-group relabelling of the truncated Hom-complex

This module supplies the missing bridge at the `truncHomComplex` layer: given a
group **isomorphism** `e : H ≃* K` (finite groups) together with a coefficient
isomorphism `φ : Rep.res e.symm.toMonoidHom B ≅ A` (`B : Rep k H`, `A : Rep k K`),
we build the induced **relabelling chain map**

  `relabelHomComplex e φ : truncHomComplex B ⟶ truncHomComplex A`.

This is the cross-group analogue of `deflCochain`
(`CFT/ProfiniteCohomology/Deflation.lean`), which is the same-group deflation
chain map `truncHomComplex A ⟶ truncHomComplex (Rep.quotientToInvariants A U)`.  Whereas
`deflCochain` uses the fibre-sum relabelling `alphaNeg` of `G ↠ G/U` on the
standard resolution and the coefficient norm on `A`, here the group map is an
*isomorphism* `e`, so the relabelling of the negative standard complex is the
honest coordinatewise application of `e.symm`, and the coefficient passage is the
supplied isomorphism `φ`.

The intended instance is the inflation-transitivity change of group
`(QuotientGroup.quotientQuotientEquivQuotient V U hVU,
  infTransCoeffIso (homRep A C) V U hVU)` (`CFT/Foundations/ChangeOfGroup.lean`), relabelling
`(G/V)/(U/V)` to `G/U`.

Faithful to blueprint `foundations:inf` (Def. 1.15),
`profinite-cohom:homology-duality`, `profinite-cohom:deflation-chain`.
-/

@[expose] public section

universe u

open CategoryTheory Rep Representation

namespace ContinuousCohomology

/-- `Fintype` from `Finite`, module-local: the statements of `negD` and `truncHomD` take
`[Fintype _]`, while this module binds `[Finite _]` (`port-source`'s signatures). -/
noncomputable local instance instFintypeOfFiniteTruncHomRelabel (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

section Relabel

variable {k : Type u} [CommRing k]
variable {H K : Type u} [Group H] [Finite H] [Group K] [Finite K]
variable (e : H ≃* K)

/-- Coordinatewise relabelling of a tuple `σ : Fin i → K` to `Fin i → H` by the
inverse group isomorphism `e.symm`. -/
-- blueprint.tex profinite-cohom:deflation-chain (relabelling of the fibre variables)
def relabelFun (i : ℕ) (σ : Fin i → K) : Fin i → H := fun j => e.symm (σ j)

-- Transparent wrapper (coordinatewise `e.symm ∘ σ`).
attribute [implicit_reducible] relabelFun

/-- The `k`-linear relabelling of the negative-degree term `k[Kⁱ] → k[Hⁱ]`,
`MonoidAlgebra.mapDomainLinearMap` of the coordinatewise `e.symm` (`relabelFun`).  This is the
degreewise relabelling of the negative standard complex along the group
isomorphism `e`. -/
-- blueprint.tex foundations:tate-def / profinite-cohom:deflation-chain (relabel of X_{-i})
-- BUMP (B.1): `k[Kⁱ]` is now a one-field structure over `Finsupp`; `Finsupp.lmapDomain k k f`
-- on the group layer becomes `MonoidAlgebra.mapDomainLinearMap k k f`.
noncomputable def relabelLin (i : ℕ) :
    MonoidAlgebra k (Fin i → K) →ₗ[k] MonoidAlgebra k (Fin i → H) :=
  MonoidAlgebra.mapDomainLinearMap k k (relabelFun e i)

omit [Finite H] [Finite K] in
@[simp]
lemma relabelLin_single (i : ℕ) (σ : Fin i → K) (r : k) :
    relabelLin (k := k) e i (MonoidAlgebra.single σ r)
      = MonoidAlgebra.single (relabelFun e i σ) r := by
  rw [relabelLin, MonoidAlgebra.mapDomainLinearMap_single]

omit [Finite H] [Finite K] in
/-- Coordinatewise `e.symm` commutes with the diagonal left-translation action:
`e.symm ∘ (κ • σ) = (e.symm κ) • (e.symm ∘ σ)`. -/
lemma relabelFun_smul (i : ℕ) (κ : K) (σ : Fin i → K) :
    relabelFun e i (κ • σ) = (e.symm κ) • relabelFun e i σ := by
  funext j
  simp only [relabelFun, Pi.smul_apply, smul_eq_mul, map_mul]

omit [Finite H] [Finite K] in
/-- The relabelling `relabelLin` intertwines the `ofMulAction` diagonal actions
through the group isomorphism: relabelling after acting by `κ ∈ K` equals acting
by `e.symm κ ∈ H` after relabelling. -/
-- blueprint.tex profinite-cohom:deflation-chain (relabel is a change-of-group map)
lemma relabelLin_ofMulAction (i : ℕ) (κ : K) (x : MonoidAlgebra k (Fin i → K)) :
    relabelLin (k := k) e i ((Representation.ofMulAction k K (Fin i → K)) κ x)
      = (Representation.ofMulAction k H (Fin i → H)) (e.symm κ) (relabelLin (k := k) e i x) := by
  refine MonoidAlgebra.induction_linear x ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂; simp only [map_add, h₁, h₂]
  · intro σ r
    rw [ofMulAction_single, relabelLin_single, relabelLin_single, ofMulAction_single,
      relabelFun_smul]

/-- The relabelling `relabelLin` is a **chain map** for the negative differential:
`∂_{-i}^{(H)} ∘ relabel_i = relabel_{i+1} ∘ ∂_{-i}^{(K)}`.  On a basis tuple the
insertion of a new coordinate commutes with the coordinatewise `e.symm`
(`comp_insertNth`), and the inner sum over the group is reindexed by the
bijection `e.symm : K ≃ H`. -/
-- blueprint.tex profinite-cohom:deflation-chain (relabel commutes with ∂₋ᵢ)
lemma relabelLin_negD (i : ℕ) :
    (negD (k := k) (G := H) i).comp (relabelLin (k := k) e i)
      = (relabelLin (k := k) e (i + 1)).comp (negD (k := k) (G := K) i) := by
  apply LinearMap.ext
  intro x
  refine MonoidAlgebra.induction_linear x ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂
    simp only [LinearMap.comp_apply, map_add] at *
    rw [h₁, h₂]
  · intro σ r
    simp only [LinearMap.comp_apply, relabelLin_single, negD_single, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine (Fintype.sum_bijective (fun x : K => e.symm x) e.symm.bijective _ _
      fun x => ?_).symm
    congr 1
    rw [eq_comm, Fin.insertNth_eq_iff]
    refine ⟨?_, ?_⟩
    · simp [relabelFun]
    · funext m; simp [relabelFun, Fin.removeNth]

end Relabel

section RelabelHom

variable {k : Type u} [CommRing k]
variable {H K : Type u} [Group H] [Finite H] [Group K] [Finite K]
variable (e : H ≃* K) {B : Rep k H} {A : Rep k K}
  (φ : Rep.res e.symm.toMonoidHom B ≅ A)

/-- The relabelled value `φ(f(relabel x))` lands in `A` and is `K`-equivariant;
this is its underlying `k`-linear map `k[Kⁱ] → A.V`. -/
noncomputable def relabelHomLin (i : ℕ) (f : negTerm k H i ⟶ B) :
    MonoidAlgebra k (Fin i → K) →ₗ[k] A.V :=
  φ.hom.hom.toLinearMap ∘ₗ f.hom.toLinearMap ∘ₗ relabelLin (k := k) e i

-- Transparent wrapper (the composite `φ.hom ∘ₗ f.hom ∘ₗ relabelLin e i` of known linear maps).
attribute [implicit_reducible] relabelHomLin

/-- The degree-`i` component of the relabelling map on a single Hom term: given a
`H`-morphism `f : X_{-i}^{(H)} ⟶ B`, produce the `K`-morphism
`X_{-i}^{(K)} ⟶ A`, `x ↦ φ (f (relabel x))`.  `K`-equivariance combines
`relabelLin_ofMulAction`, the `H`-equivariance of `f`, and the intertwining
property of the coefficient isomorphism `φ`. -/
-- blueprint.tex profinite-cohom:deflation-chain (relabel of a Hom term, degree -i)
noncomputable def relabelHomMor (i : ℕ) (f : negTerm k H i ⟶ B) :
    negTerm k K i ⟶ A :=
  Rep.ofHom
    { toLinearMap := relabelHomLin e φ i f
      isIntertwining' := fun q => by
        apply LinearMap.ext
        intro x
        change φ.hom.hom.toLinearMap (f.hom.toLinearMap (relabelLin e i
            ((Representation.ofMulAction k K (Fin i → K)) q x)))
          = A.ρ q (φ.hom.hom.toLinearMap (f.hom.toLinearMap (relabelLin e i x)))
        rw [relabelLin_ofMulAction]
        have hf : f.hom.toLinearMap ((Representation.ofMulAction k H (Fin i → H)) (e.symm q)
              (relabelLin e i x))
            = B.ρ (e.symm q) (f.hom.toLinearMap (relabelLin e i x)) :=
          hom_comm_apply f (e.symm q) (relabelLin e i x)
        rw [hf]
        exact hom_comm_apply φ.hom q (f.hom.toLinearMap (relabelLin e i x)) }

-- Transparent wrapper (`Rep.ofHom` of the intertwining map whose underlying linear map is
-- `relabelHomLin e φ i f`).
attribute [implicit_reducible] relabelHomMor

omit [Finite H] [Finite K] in
@[simp]
lemma relabelHomMor_hom_apply (i : ℕ) (f : negTerm k H i ⟶ B) (x : MonoidAlgebra k (Fin i → K)) :
    (relabelHomMor e φ i f).hom.toLinearMap x
      = φ.hom.hom.toLinearMap (f.hom.toLinearMap (relabelLin e i x)) := rfl

/-- The degree-`i` relabelling as a `k`-linear map on the Hom-modules
`Hom_H(X_{-i}^{(H)}, B) →ₗ[k] Hom_K(X_{-i}^{(K)}, A)`. -/
-- blueprint.tex profinite-cohom:deflation-chain (relabelling on Hom, degree -i)
noncomputable def relabelHomDeg (i : ℕ) :
    (negTerm k H i ⟶ B) →ₗ[k] (negTerm k K i ⟶ A) where
  toFun f := relabelHomMor e φ i f
  map_add' f g := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change φ.hom.hom.toLinearMap ((f + g).hom.toLinearMap (relabelLin e i x))
      = φ.hom.hom.toLinearMap (f.hom.toLinearMap (relabelLin e i x))
        + φ.hom.hom.toLinearMap (g.hom.toLinearMap (relabelLin e i x))
    rw [add_hom, Representation.IntertwiningMap.add_toLinearMap, LinearMap.add_apply, map_add]
  map_smul' r f := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change φ.hom.hom.toLinearMap ((r • f).hom.toLinearMap (relabelLin e i x))
      = r • φ.hom.hom.toLinearMap (f.hom.toLinearMap (relabelLin e i x))
    rw [smul_hom, Representation.IntertwiningMap.toLinearMap_smul, LinearMap.smul_apply, map_smul]

omit [Finite H] [Finite K] in
lemma relabelHomDeg_apply (i : ℕ) (f : negTerm k H i ⟶ B) :
    relabelHomDeg e φ i f = relabelHomMor e φ i f := rfl

/-- **Cochain-map property** of the relabelling map: the degreewise maps
`relabelHomDeg` commute with the truncated differentials `truncHomD`.  This
reduces to the chain-map identity `∂^{(H)} ∘ relabel = relabel ∘ ∂^{(K)}`
(`relabelLin_negD`). -/
-- blueprint.tex profinite-cohom:deflation-chain (relabel is a cochain map on τ_{≤-2})
theorem relabelHom_comm (i : ℕ) :
    ModuleCat.ofHom (relabelHomDeg e φ (i + 1 + 2)) ≫ truncHomD A i
      = truncHomD B i ≫ ModuleCat.ofHom (relabelHomDeg e φ (i + 2)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change (truncHomD A i).hom (relabelHomDeg e φ (i + 1 + 2) f)
      = relabelHomDeg e φ (i + 2) ((truncHomD B i).hom f)
  rw [truncHomD_hom_apply, truncHomD_hom_apply, relabelHomDeg_apply, relabelHomDeg_apply]
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change φ.hom.hom.toLinearMap (f.hom.toLinearMap (relabelLin e (i + 1 + 2)
      (negD (k := k) (G := K) (i + 2) x)))
    = φ.hom.hom.toLinearMap (f.hom.toLinearMap (negD (k := k) (G := H) (i + 2)
        (relabelLin e (i + 2) x)))
  have h := LinearMap.congr_fun (relabelLin_negD e (i + 2)) x
  simp only [LinearMap.comp_apply] at h
  rw [h]

/-- The **relabelling chain map** `truncHomComplex B ⟶ truncHomComplex A` induced
by a group isomorphism `e : H ≃* K` and the coefficient isomorphism
`φ : Rep.res e.symm.toMonoidHom B ≅ A`.  In each honest degree it is
`relabelHomDeg`; the cochain-map property is `relabelHom_comm`.  This is the
cross-group analogue of `deflCochain`. -/
-- blueprint.tex profinite-cohom:deflation-chain / foundations:inf (relabelling chain map)
noncomputable def relabelHomComplex :
    truncHomComplex B ⟶ truncHomComplex A :=
  ChainComplex.ofHom (X := truncHomComplex B) (Y := truncHomComplex A)
    (fun i => ModuleCat.ofHom (relabelHomDeg e φ (i + 2)))
    (fun i => by
      rw [truncHomComplex_d, truncHomComplex_d]
      exact relabelHom_comm e φ i)

end RelabelHom

section InfTrans

/-!
## The inflation-transitivity instance

Specialisation of `relabelHomComplex` to the inflation-transitivity change of
group `(QuotientGroup.quotientQuotientEquivQuotient V U hVU,
infTransCoeffIso (homRep A C) V U hVU)`,
relabelling the double-quotient layer `(G/V)/(U/V)` to `G/U`.
-/

open TateCohomology TateCohomology

variable {G : Type} [Group G] [Finite G] (A C : Rep ℤ G)
  (V U : Subgroup G) [V.Normal] [U.Normal] (hVU : V ≤ U)

/-- The **inflation-transitivity relabelling chain map** on the truncated
Hom-complex: the induced map
`truncHomComplex ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))`
`⟶ truncHomComplex (Rep.quotientToInvariants (homRep A C) U)` for the change-of-group data
`(QuotientGroup.quotientQuotientEquivQuotient V U hVU, infTransCoeffIso (homRep A C) V U hVU)`.
This is the `truncHomComplex`-layer bridge across `QuotientGroup.quotientQuotientEquivQuotient`
(deliverable 1 of the third-iso presentation-compatibility task); the compatibility with
`groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient …) (deflCoeffThird …)` under
`truncHomHomologyToHomology` is the companion deliverable. -/
-- blueprint.tex foundations:inf (Def. 1.15) / profinite-cohom:homology-duality
noncomputable def infTransTruncHomComplex :
    truncHomComplex
        ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))
      ⟶ truncHomComplex (Rep.quotientToInvariants (homRep A C) U) :=
  relabelHomComplex (QuotientGroup.quotientQuotientEquivQuotient V U hVU)
    (infTransCoeffIso (homRep A C) V U hVU)

end InfTrans

section InfTransCompat

open TateCohomology TateCohomology

variable {G : Type} [Group G] [Finite G] (A C : Rep ℤ G)
  (V U : Subgroup G) [V.Normal] [U.Normal] (hVU : V ≤ U)

/-- Transported inflation-transitivity relabelling on the shifted inhomogeneous
chain complexes. Cross-group analogue of `deflShifted`. -/
-- blueprint.tex foundations:inf (Def. 1.15) / profinite-cohom:homology-duality
noncomputable def infTransShifted :
    shiftedInhomogeneousChains
        ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))
      ⟶ shiftedInhomogeneousChains (Rep.quotientToInvariants (homRep A C) U) :=
  (truncHomComplexIso _).inv ≫ infTransTruncHomComplex A C V U hVU
    ≫ (truncHomComplexIso _).hom

-- Transparent wrapper (the conjugate
-- `(truncHomComplexIso _).inv ≫ infTransTruncHomComplex ≫ (truncHomComplexIso _).hom`).
attribute [implicit_reducible] infTransShifted

-- The `rfl` unfolds the `QuotientGroup.quotientQuotientEquivQuotient` layer of the carriers
-- (measured: fails at the default `maxRecDepth`); this API lemma is the one place that pays it.
set_option maxRecDepth 8000 in
/-- Degreewise value of `infTransShifted`: the `truncHomTermLEquiv`-conjugate of the
relabelling `relabelHomDeg`. -/
theorem infTransShifted_f_apply (m : ℕ)
    (x : (Fin (m + 1) → (G ⧸ V) ⧸ quotOfQuot V U) →₀
      ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U))) :
    (infTransShifted A C V U hVU).f m x
      = truncHomTermLEquiv (Rep.quotientToInvariants (homRep A C) U) m
          (relabelHomDeg (QuotientGroup.quotientQuotientEquivQuotient V U hVU)
            (infTransCoeffIso (homRep A C) V U hVU) (m + 2)
            ((truncHomTermLEquiv _ m).symm x)) :=
  rfl

omit [Finite G] in
/-- `deflCoeffThird` is the inflation-transitivity coefficient iso on underlying vectors: its
outer `eqToHom` transport is the identity on carriers. -/
theorem deflCoeffThird_hom_apply
    (a : ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)).V) :
    (deflCoeffThird A C hVU).hom a = (infTransCoeffIso (homRep A C) V U hVU).hom.hom a := by
  rw [deflCoeffThird, Rep.comp_apply]
  exact congrArg (infTransCoeffIso (homRep A C) V U hVU).hom.hom
    (eq_of_heq (TateCohomology.hom_eqToHom_apply _ a))

-- Long proof (≈60 tactic lines), PORT_STANDARD rule 6.
-- * Is the length necessary? Mostly: it is a generator-level computation (single `x a`,
--   coordinate `z`) through three presentations (`truncHomTermLEquiv`, `diagonalHomEquiv`,
--   `relabelHomMor`), the same shape as its same-group sibling `deflShifted_f_eq`. The port cut
--   it from ≈75 lines: the `rfl` value of `infTransShifted.f m` became the API lemma
--   `infTransShifted_f_apply` (which also retired this theorem's `maxRecDepth 8000` and
--   `respectTransparency.types false`), `hiff` is `Equiv.eq_symm_comp`, and a `show … from rfl`
--   coercion step is `IntertwiningMap.coe_toLinearMap`.
-- * A general lemma to extract, or a construction to fix? `hcoeff` is the one reusable fact
--   (`deflCoeffThird` is `φ` on vectors); it stays local because its statement needs the
--   `hV2` module instances this proof aligns (`BUMP.md` §A.1). The constructions are right.
-- * Suboptimal or circular strategy? No: one pass, generator by generator.
/-- **Degreewise agreement of `infTransShifted` with the change-of-group chains
map** (chain-level core of the third-iso presentation-compatibility square).  In
degree `m`, the transported inflation-transitivity relabelling on shifted
inhomogeneous chains agrees with the `groupHomology.chainsMap` for the group
isomorphism `QuotientGroup.quotientQuotientEquivQuotient V U hVU` and the coefficient morphism
`deflCoeffThird A C hVU`, evaluated in degree `m+1`.  Cross-group analogue of
`deflShifted_f_eq`: the fibre relabelling `e.symm` collapses (via
`Fin.partialProd_right_inv`) to the single condition `x = e.symm ∘ z`, matching
the change-of-group condition `e ∘ x = z`, and the coefficient passages agree by
the identity-on-underlying-vectors reconciliation of `deflCoeffThird` with
`infTransCoeffIso`. -/
-- blueprint.tex foundations:inf (Def. 1.15) / profinite-cohom:homology-duality
theorem infTransShifted_f_eq (m : ℕ) :
    (infTransShifted A C V U hVU).f m
      = (groupHomology.chainsMap
          (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
          (deflCoeffThird A C hVU)).f (m + 1) := by
  classical
  set B := (Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U) with hB
  set Au := Rep.quotientToInvariants (homRep A C) U with hAu
  set e := QuotientGroup.quotientQuotientEquivQuotient V U hVU with he
  set φ := infTransCoeffIso (homRep A C) V U hVU with hφ
  -- Align the `Rep`-carried `ℤ`-module structures (`.hV2`) with instance search,
  -- so the `.toLinearMap` domains match the subtype carriers of the fixed points.
  let _ : Module ℤ (↑B) := B.hV2
  let _ : Module ℤ (↑Au) := Au.hV2
  let _ : Module ℤ (↑(Rep.res e.symm.toMonoidHom B)) := (Rep.res e.symm.toMonoidHom B).hV2
  let _ : Module ℤ (↑(Rep.res e.toMonoidHom Au)) := (Rep.res e.toMonoidHom Au).hV2
  -- Coefficient reconciliation: `deflCoeffThird` and `infTransCoeffIso` have the
  -- same underlying linear map (identity on underlying vectors); the outer
  -- `eqToHom` transport of `deflCoeffThird` is the identity on carriers.
  have hcoeff : ∀ a : B.V,
      (deflCoeffThird A C hVU).hom.toLinearMap a = φ.hom.hom.toLinearMap a :=
    deflCoeffThird_hom_apply A C V U hVU
  apply ModuleCat.hom_ext
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun a => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [groupHomology.chainsMap_f_single]
  -- LHS is the conjugated relabelling.
  rw [infTransShifted_f_apply]
  apply Finsupp.ext
  intro z
  -- Reduce the LHS coordinate to the inner generator value.
  rw [truncHomTermLEquiv_apply, Finsupp.linearEquivFunOnFinite_symm_apply,
    diagonalHomEquiv_apply, relabelHomDeg_apply]
  rw [← Representation.IntertwiningMap.coe_toLinearMap, relabelHomMor_hom_apply,
    relabelLin_single]
  -- The relabelled tuple `w = e.symm ∘ partialProd z`.
  set w := relabelFun e (m + 2) (Fin.partialProd z) with hwdef
  have hw0 : w 0 = 1 := by
    simp only [hwdef, relabelFun, Fin.partialProd_zero, map_one]
  have hΔ : (fun i => (w i.castSucc)⁻¹ * w i.succ) = fun j => e.symm (z j) := by
    funext i
    simp only [hwdef, relabelFun, ← map_inv, ← map_mul, Fin.partialProd_right_inv]
  -- Evaluate the inner generator through `diagonalHomEquiv_symm_apply`.
  set g' := (truncHomTermLEquiv B m).symm (Finsupp.single x a) with hg'def
  have hinner : g'.hom.toLinearMap (MonoidAlgebra.single w (1 : ℤ))
      = (if x = fun j => e.symm (z j) then a else 0) := by
    rw [hg'def, truncHomTermLEquiv_symm_apply,
      Representation.IntertwiningMap.coe_toLinearMap, diagonalHomEquiv_symm_apply, hw0]
    simp only [map_one, Module.End.one_apply]
    rw [hΔ, Finsupp.linearEquivFunOnFinite_apply, Finsupp.single_apply]
  rw [hinner]
  -- Distribute the coefficient iso over the `if`.
  rw [apply_ite φ.hom.hom.toLinearMap, map_zero, Finsupp.single_apply]
  -- The two side conditions agree: `x = e.symm ∘ z ↔ e ∘ x = z`.
  have hiff : (x = fun j => e.symm (z j)) ↔ (e.toMonoidHom ∘ x = z) :=
    e.toEquiv.eq_symm_comp x z
  by_cases hc : x = fun j => e.symm (z j)
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
    exact (hcoeff a).symm
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]

open HomologicalComplex (homologyMap_comp_homologyIsoSc'_hom
  homologyMap_comp_homologyIsoSc'_hom_assoc homologyIsoSc'_inv_comp_homologyMap)

/-- Local restatement of the (private) `shortComplex_homologyMap_eq_of_τ₂` from
`HomologyDualityChainIso.lean`: the homology map of a short-complex morphism
depends only on its middle component `τ₂`. -/
private lemma infTrans_shortComplex_homologyMap_eq_of_τ₂
    {𝒞 : Type*} [Category 𝒞] [Limits.HasZeroMorphisms 𝒞]
    {S T : ShortComplex 𝒞} [S.HasHomology] [T.HasHomology] {φ ψ : S ⟶ T}
    (h : φ.τ₂ = ψ.τ₂) :
    ShortComplex.homologyMap φ = ShortComplex.homologyMap ψ := by
  have hc : ShortComplex.cyclesMap φ = ShortComplex.cyclesMap ψ := by
    rw [← cancel_mono T.iCycles, ShortComplex.cyclesMap_i, ShortComplex.cyclesMap_i, h]
  rw [← cancel_epi S.homologyπ, ShortComplex.homologyπ_naturality,
    ShortComplex.homologyπ_naturality, hc]

/-- **Middle-component agreement** for the shifted-vs-inhomogeneous short-complex
inflation-transitivity relabelling maps (cross-group analogue of
`deflShifted_chain_sc'_τ₂`).  After conjugating by `shiftedSc'Iso` (identity on
underlying objects), the middle component of the shifted relabelling short-complex
map is the middle component of the change-of-group chains map; this is exactly
the degreewise identification `infTransShifted_f_eq`. -/
-- blueprint.tex foundations:inf (Def. 1.15) / profinite-cohom:homology-duality
private lemma infTransShifted_chain_sc'_τ₂ (m : ℕ) :
    ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} ℤ) (ComplexShape.down ℕ)
        (m + 2) (m + 1) m).map (infTransShifted A C V U hVU)
          ≫ (shiftedSc'Iso (Rep.quotientToInvariants (homRep A C) U) m).hom).τ₂
      = ((shiftedSc'Iso
            ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)) m).hom
          ≫ (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} ℤ) (ComplexShape.down ℕ)
              (m + 3) (m + 2) (m + 1)).map
              (groupHomology.chainsMap
                (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
                (deflCoeffThird A C hVU))).τ₂ := by
  simp only [ShortComplex.comp_τ₂, HomologicalComplex.shortComplexFunctor'_map_τ₂]
  unfold shiftedSc'Iso
  simp only [ShortComplex.isoMk_hom_τ₂]
  exact infTransShifted_f_eq A C V U hVU (m + 1)

/-- **Homology core, shifted form** (cross-group analogue of
`deflShifted_shiftedHomology_eq`): the map induced on the homology of the shifted
inhomogeneous chain complex by `infTransShifted A C V U hVU`, transported across
the exact degree shift `shiftedHomologyIso` (`homology (m+1) ≅ groupHomology
(m+2)`), is the change-of-group map
`groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU) (deflCoeffThird A C hVU)
(m+2)`. -/
-- blueprint.tex foundations:inf (Def. 1.15) / profinite-cohom:homology-duality
private lemma infTransShifted_shiftedHomology_eq (m : ℕ) :
    (shiftedHomologyIso
        ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)) m).inv ≫
        HomologicalComplex.homologyMap (infTransShifted A C V U hVU) (m + 1) ≫
        (shiftedHomologyIso (Rep.quotientToInvariants (homRep A C) U) m).hom
      = groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
          (deflCoeffThird A C hVU) (m + 2) := by
  have key :
      HomologicalComplex.homologyMap (infTransShifted A C V U hVU) (m + 1)
        ≫ (((shiftedInhomogeneousChains (Rep.quotientToInvariants (homRep A C) U)).homologyIsoSc'
              (m + 2) (m + 1) m
              (ChainComplex.prev ℕ (m + 1)) (ChainComplex.next_nat_succ m)).hom
            ≫ ShortComplex.homologyMap
                (shiftedSc'Iso (Rep.quotientToInvariants (homRep A C) U) m).hom
            ≫ ((groupHomology.inhomogeneousChains
                (Rep.quotientToInvariants (homRep A C) U)).homologyIsoSc' (m + 3) (m + 2) (m + 1)
                (ChainComplex.prev ℕ (m + 2)) (ChainComplex.next_nat_succ (m + 1))).inv)
      = (((shiftedInhomogeneousChains
              ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants
                (quotOfQuot V U))).homologyIsoSc' (m + 2) (m + 1) m
              (ChainComplex.prev ℕ (m + 1)) (ChainComplex.next_nat_succ m)).hom
            ≫ ShortComplex.homologyMap (shiftedSc'Iso
                ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants
                  (quotOfQuot V U)) m).hom
            ≫ ((groupHomology.inhomogeneousChains
                ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants
                  (quotOfQuot V U))).homologyIsoSc' (m + 3) (m + 2) (m + 1)
                (ChainComplex.prev ℕ (m + 2)) (ChainComplex.next_nat_succ (m + 1))).inv)
        ≫ HomologicalComplex.homologyMap
            (groupHomology.chainsMap
              (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
              (deflCoeffThird A C hVU)) (m + 2) := by
    simp only [Category.assoc]
    rw [homologyMap_comp_homologyIsoSc'_hom_assoc, homologyIsoSc'_inv_comp_homologyMap]
    slice_lhs 2 3 => rw [← ShortComplex.homologyMap_comp]
    slice_rhs 2 3 => rw [← ShortComplex.homologyMap_comp]
    rw [infTrans_shortComplex_homologyMap_eq_of_τ₂
      (infTransShifted_chain_sc'_τ₂ A C V U hVU m)]
  rw [Iso.inv_comp_eq]
  exact key

/-- **Homology-level compatibility square** (conclusion of the third-iso
presentation-compatibility bridge): the map induced on homology by the
`truncHomComplex`-layer inflation-transitivity relabelling
`infTransTruncHomComplex`, read through the homology–duality bridge
`truncHomHomologyToHomology` on source and target, agrees with the
change-of-group map
`groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU) (deflCoeffThird A C hVU)
(m+2)`.  Cross-group analogue of
`truncHomToHomology_deflCochain_eq_deflationHomology`. -/
-- blueprint.tex foundations:inf (Def. 1.15) / profinite-cohom:homology-duality
theorem infTrans_truncHomHomology_square (m : ℕ) :
    HomologicalComplex.homologyMap (infTransTruncHomComplex A C V U hVU) (m + 1)
        ≫ (truncHomHomologyToHomology (Rep.quotientToInvariants (homRep A C) U) m).hom
      = (truncHomHomologyToHomology
          ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)) m).hom
        ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
            (deflCoeffThird A C hVU) (m + 2) := by
  -- Inv-form of the square (analogue of
  -- `truncHomToHomology_deflCochain_eq_deflationHomology`), obtained by
  -- transporting `infTransShifted_shiftedHomology_eq` across `truncHomComplexIso`
  -- (`infTransShifted = (iso).inv ≫ infTransTruncHomComplex ≫ (iso).hom` by def,
  -- `truncHomHomologyToHomology = mapIso (iso) ≫ shiftedHomologyIso`).
  have hinv :
      (truncHomHomologyToHomology
          ((Rep.quotientToInvariants (homRep A C) V).quotientToInvariants (quotOfQuot V U)) m).inv ≫
        HomologicalComplex.homologyMap (infTransTruncHomComplex A C V U hVU) (m + 1) ≫
        (truncHomHomologyToHomology (Rep.quotientToInvariants (homRep A C) U) m).hom
      = groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
          (deflCoeffThird A C hVU) (m + 2) := by
    rw [← infTransShifted_shiftedHomology_eq A C V U hVU m]
    simp only [truncHomHomologyToHomology, infTransShifted,
      HomologicalComplex.homologyMap_comp, Category.assoc]
    rfl
  rw [← hinv, Iso.hom_inv_id_assoc]

end InfTransCompat

end ContinuousCohomology
