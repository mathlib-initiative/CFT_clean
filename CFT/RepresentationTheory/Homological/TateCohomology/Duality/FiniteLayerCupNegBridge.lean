/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerCompact

public import CFT.RepresentationTheory.Homological.TateCohomology.TateNegModel


/-!
# Input bridge for the finite-layer cup cochain (branch `i ≤ -2`)

This module builds the **input bridge** of the `i ≤ -2` branch of the finite-layer
cup cochain `z ↦ z ∪ yV` (blueprint.tex `dual:topological-pairing`, Hom-side cup
leg): a continuous ℤ-linear identification of the strictly-negative Tate-complex
term (the Finsupp/inhomogeneous-chains model that houses `finiteLayerCycles`) with
the complete-resolution value-function input consumed by
`groupCohomology.tateNegCupCochain`.

Fix `i = Int.negSucc n`, so `j = -i = n + 1`.  The Tate term is
`(tateComplex M).X (Int.negSucc n) = (inhomogeneousChains M).X n = (Fin n → G/V) →₀ M`
(`M := Rep.quotientToInvariants (homRep A C) V`), whereas `tateNegCupCochain` consumes an element of
`Rep.EquivariantValueFun M (Fin (n+1) → G/V)`.  The bridge is the inverse of the
`k`-linear duality reduction `TateCohomology.reduce`, which is a bijection
(`reduce_injective` / `reduce_surjective`); we realise its inverse by the explicit
"section-value expansion" formula `expand`, which is manifestly continuous.

## Main definitions

* `TateCohomology.expand A n` — the explicit `k`-linear section-value expansion
  `((Fin n → H) →₀ A) →ₗ[k] Rep.EquivariantValueFun A (Fin (n+1) → H)`, the inverse of
  `TateCohomology.reduce A n`.
* `TateCohomology.valueChainEquiv A n` — the bundled `k`-linear equivalence
  `((Fin n → H) →₀ A) ≃ₗ[k] Rep.EquivariantValueFun A (Fin (n+1) → H)` (forward map
  `expand`, inverse `reduce`).
* `TateCohomology.valueFunTopology` — the product topology on the equivariant value
  functions `Rep.EquivariantValueFun M (Fin (n+1) → G/V)`, i.e. the subspace
  topology induced from the product of copies of the compact coefficient module.
* `TateCohomology.continuous_expand` — continuity of the bridge `expand` from
  `termTopology` on the Tate term to `valueFunTopology`.

blueprint.tex `dual:topological-pairing` (a); `foundations:tate-def` (Def. 1.11).
-/

@[expose] public section

open CategoryTheory TateCohomology ContinuousCohomology ClassFieldTheory
open scoped Finsupp

namespace TateCohomology

/-- Module-local `Fintype` from `Finite` (replaces the blanket
`attribute [local instance] Fintype.ofFinite`; `TechDebt.md` rule-1 recipe). -/
noncomputable local instance instFintypeOfFiniteFiniteLayerCupNegBridge (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

section Algebra

variable {k : Type u} [CommRing k] {H : Type u} [Group H] [Finite H] [DecidableEq H]

/-- **Section-value expansion** (blueprint.tex `foundations:tate-def`, Def. 1.11).
The explicit inverse of the duality reduction `TateCohomology.reduce A n`: an
inhomogeneous chain `w : (Fin n → H) →₀ A` is expanded to the equivariant value
function on `(n+1)`-tuples
`τ ↦ A.ρ (τ 0) (w (i ↦ (τ iᶜ)⁻¹ * τ iˢ))`
(the section-difference tuple `i ↦ (τ i.castSucc)⁻¹ * τ i.succ`).  This is the
value-function witness used in the surjectivity proof of `reduce`
(`TateCohomology.reduce_surjective`), packaged here as a `k`-linear map. -/
noncomputable def expand (A : Rep k H) (n : ℕ) :
    ((Fin n → H) →₀ A) →ₗ[k] Rep.EquivariantValueFun A (Fin (n + 1) → H) where
  toFun w :=
    ⟨fun τ => A.ρ (τ 0) (w (fun i => (τ i.castSucc)⁻¹ * τ i.succ)), by
      intro g τ
      have hpt : ∀ j, (g • τ) j = g * τ j := fun _ => rfl
      simp only [hpt]
      have hdiff : (fun i : Fin n => (g * τ i.castSucc)⁻¹ * (g * τ i.succ))
          = fun i : Fin n => (τ i.castSucc)⁻¹ * τ i.succ := by
        funext i; group
      rw [hdiff, map_mul, mul_apply_eq_comp]⟩
  map_add' w₁ w₂ := by
    refine Subtype.ext (funext fun τ => ?_)
    simp only [Submodule.coe_add, Pi.add_apply, Finsupp.add_apply, map_add]
  map_smul' c w := by
    refine Subtype.ext (funext fun τ => ?_)
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, Finsupp.coe_smul,
      map_smul]

omit [Finite H] [DecidableEq H] in
@[simp]
lemma expand_coe_apply (A : Rep k H) (n : ℕ) (w : (Fin n → H) →₀ A)
    (τ : Fin (n + 1) → H) :
    (expand A n w : (Fin (n + 1) → H) → A) τ
      = A.ρ (τ 0) (w (fun i => (τ i.castSucc)⁻¹ * τ i.succ)) :=
  rfl

omit [DecidableEq H] in
open scoped Classical in
/-- **`reduce` is a left inverse of `expand`.**  Reducing the section-value
expansion of a chain `w` recovers `w`: on the orbit section `τ = Fin.partialProd z`
the value is `A.ρ 1 (w z) = w z`, so `reduce_apply_single_sum` collapses to
`∑_z single z (w z) = w`.

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma reduce_expand (A : Rep k H) (n : ℕ) (w : (Fin n → H) →₀ A) :
    TateCohomology.reduce A n (expand A n w) = w := by
  rw [TateCohomology.reduce_apply_single_sum]
  have hval : ∀ z : Fin n → H,
      (expand A n w : (Fin (n + 1) → H) → A) (Fin.partialProd z) = w z := by
    intro z
    rw [expand_coe_apply]
    have h0 : (Fin.partialProd z) 0 = 1 := Fin.partialProd_zero z
    have hd : (fun i : Fin n => ((Fin.partialProd z) i.castSucc)⁻¹ * (Fin.partialProd z) i.succ)
        = z := funext fun i => Fin.partialProd_right_inv z i
    rw [h0, hd, map_one]
    rfl
  simp_rw [hval]
  exact Finsupp.univ_sum_single w

omit [DecidableEq H] in
open scoped Classical in
/-- **`expand` is a left inverse of `reduce`.**  Follows from `reduce_expand` and
the injectivity of `reduce` (`TateCohomology.reduce_injective`).

blueprint.tex `foundations:tate-def` (Def. 1.11). -/
lemma expand_reduce (A : Rep k H) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → H)) :
    expand A n (TateCohomology.reduce A n x) = x :=
  TateCohomology.reduce_injective A n (reduce_expand A n (TateCohomology.reduce A n x))

/-- **Bridge equivalence** (blueprint.tex `foundations:tate-def`, Def. 1.11).  The
bundled `k`-linear equivalence between the inhomogeneous-chains term
`(Fin n → H) →₀ A` (the Tate term in degree `Int.negSucc n`) and the
complete-resolution value functions `Rep.EquivariantValueFun A (Fin (n+1) → H)`.
The forward map is the explicit `expand`; the inverse is `TateCohomology.reduce`. -/
noncomputable def valueChainEquiv (A : Rep k H) (n : ℕ) :
    ((Fin n → H) →₀ A) ≃ₗ[k] Rep.EquivariantValueFun A (Fin (n + 1) → H) :=
  LinearEquiv.ofLinearMap (expand A n) (TateCohomology.reduce A n)
    (LinearMap.ext (expand_reduce A n)) (LinearMap.ext (reduce_expand A n))

omit [DecidableEq H] in
@[simp]
lemma valueChainEquiv_apply (A : Rep k H) (n : ℕ) (w : (Fin n → H) →₀ A) :
    valueChainEquiv A n w = expand A n w := rfl

omit [DecidableEq H] in
@[simp]
lemma valueChainEquiv_symm_apply (A : Rep k H) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → H)) :
    (valueChainEquiv A n).symm x = TateCohomology.reduce A n x := rfl

end Algebra

section Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hlc : IsLevelCompact (homRep A C)) (V : OpenNormalSubgroup G)
  [Finite (G ⧸ (V : Subgroup G))]

/-- **Product topology on the equivariant value functions**
(blueprint.tex `dual:topological-pairing` (a)).  The value functions
`Rep.EquivariantValueFun M (Fin (n+1) → G/V)` carry the subspace topology induced
from the product of copies of the compact coefficient module `M` (topology
`coeffTopology`) over `Fin (n+1) → G/V`.  This is the target topology of the input
bridge `expand`. -/
@[reducible] noncomputable def valueFunTopology (n : ℕ) :
    TopologicalSpace
      (Rep.EquivariantValueFun (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
        (Fin (n + 1) → (G ⧸ (V : Subgroup G)))) :=
  TopologicalSpace.induced Subtype.val
    (@Pi.topologicalSpace (Fin (n + 1) → (G ⧸ (V : Subgroup G)))
      (fun _ => ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G)))
      (fun _ => coeffTopology A C hlc V))

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Continuity of the input bridge** (blueprint.tex `dual:topological-pairing`
(a)).  With `M := Rep.quotientToInvariants (homRep A C) V` the compact coefficient module,
the section-value expansion `expand M n` is continuous from `termTopology` on the
strictly-negative Tate term `(tateComplex M).X (Int.negSucc n) = (Fin n → G/V) →₀ M`
to the product topology `valueFunTopology` on the value functions.

Each output coordinate `τ` of `expand M n w` is `M.ρ (τ 0) (w s)` (`s` the
section-difference tuple): the finsupp evaluation `w ↦ w s` is continuous for the
`termTopology` (the induced product topology transported through
`Finsupp.addEquivFunOnFinite`), and post-composition with the continuous coefficient
action `M.ρ (τ 0)` (`coeffTopology_continuous_rho`) keeps it continuous. -/
theorem continuous_expand (n : ℕ) :
    @Continuous _ _ (termTopology A C hlc V (Int.negSucc n)) (valueFunTopology A C hlc V n)
      (expand (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) n) := by
  classical
  let τM : TopologicalSpace ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) :=
    coeffTopology A C hlc V
  -- Name the domain topology explicitly on the finsupp type (defeq to the
  -- tate-term topology at Int.negSucc n).
  let tDom : TopologicalSpace
      ((Fin n → (G ⧸ (V : Subgroup G))) →₀
        ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) :=
    termTopology A C hlc V (Int.negSucc n)
  -- The transporting AddEquiv and the (definitional) induced-topology description.
  set eD : ((Fin n → (G ⧸ (V : Subgroup G))) →₀
        ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) ≃+
      ((Fin n → (G ⧸ (V : Subgroup G))) →
        ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) :=
    Finsupp.addEquivFunOnFinite with hEDdef
  have hDomEq : tDom = TopologicalSpace.induced eD Pi.topologicalSpace := rfl
  -- Evaluation at a fixed index `s` is continuous for the domain topology.
  have hDomEval : ∀ s : Fin n → (G ⧸ (V : Subgroup G)),
      @Continuous _ _ tDom τM
        (fun w : (Fin n → (G ⧸ (V : Subgroup G))) →₀
            ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) => w s) := by
    intro s
    have he : @Continuous _ _ tDom Pi.topologicalSpace (⇑eD) := by
      rw [hDomEq]; exact continuous_induced_dom
    exact (continuous_apply s).comp he
  -- Pin the domain to the finsupp type carrying `tDom` (defeq to the tate-term
  -- topology in the theorem statement).
  change @Continuous
      ((Fin n → (G ⧸ (V : Subgroup G))) →₀
        ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) _
      tDom (valueFunTopology A C hlc V n)
      (expand (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) n)
  -- Continuity into the induced subtype topology reduces to continuity of the
  -- underlying map into the product topology.
  refine continuous_induced_rng.mpr (continuous_pi (fun τ => ?_))
  -- The `τ`-coordinate of `expand M n w` is `M.ρ (τ 0) (w s)` (`expand_coe_apply`);
  -- both factors are continuous.
  exact ((coeffTopology_continuous_rho A C hlc V (τ 0)).comp
    (hDomEval (fun i => (τ i.castSucc)⁻¹ * τ i.succ))).congr
      fun w => (expand_coe_apply _ n w τ).symm

end Topology

end TateCohomology
