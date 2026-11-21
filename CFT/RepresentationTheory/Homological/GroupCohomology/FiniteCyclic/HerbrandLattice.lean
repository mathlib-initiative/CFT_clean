/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.HerbrandG
public import CFT.RepresentationTheory.Homological.TateCohomology.Annihilation
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Cyclic: Herbrand quotients of lattices in a real representation

For a finite cyclic group `G` acting `ℝ`-linearly on a finite-dimensional real vector space `V`,
any two `G`-stable full `ℤ`-lattices in `V` have the same Herbrand quotient, and both Herbrand
quotients are defined. This is the lattice lemma behind the Herbrand quotient of the `S`-units of
a cyclic extension of global fields, hence behind the first inequality of global class field
theory (Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed., proof of (8.1.1);
the statement itself is not in NSW).

## Main declarations

* `groupCohomology.herbrandG_eq_of_isZLattice` — for two `G`-modules `A`, `B` embedded
  `G`-equivariantly in `V` as full `ℤ`-lattices, `h(G, A)` and `h(G, B)` are defined and equal.

## Proof

`A` and `B` are free of rank `d = dim V`. In `ℤ`-bases of `A` and `B` whose images are `ℝ`-bases
of `V`, the two actions are given by integral matrices `R_A(g)`, `R_B(g)`, and the change-of-basis
matrix `P` is invertible with `P R_A(g) = R_B(g) P`. The integral polynomial
`p(X) = det (∑_{g ∈ G} R_B(g) X R_A(g⁻¹))` in the entries of `X` takes the value
`#G ^ d * det P ≠ 0` at `X = P`, so `p ≠ 0`, so `p(Z) ≠ 0` for some integral matrix `Z` (`ℤ` is
infinite). Then `Y = ∑_g R_B(g) Z R_A(g⁻¹)` is integral, `det Y ≠ 0` and `Y R_A(g) = R_B(g) Y`:
it defines an injective `G`-map `f : A → B` whose cokernel is killed by `det Y` (adjugate), hence
is finite. Multiplicativity of `h` on `0 → A → B → B ⧸ f(A) → 0` (`herbrandG_mul`) and `h = 1`
for finite modules (`herbrandG_eq_one_of_finite`) give `h(G, B) = h(G, A)`; both are defined since
the Tate groups of a finitely generated module are finite
(`TateCohomology.finite_tateCohomology`).

This is the classical argument "`ℚ ⊗ A ≅ ℚ ⊗ B` as `ℚ[G]`-modules because they become isomorphic
over `ℝ` and the determinant is a nonzero polynomial", carried out on integral matrices, so that
no extension of scalars is needed.
-/

@[expose] public section

open CategoryTheory

namespace groupCohomology

section Lattice

open Module

/-- A full `ℤ`-lattice embedded in `V`: a `ℤ`-basis `a` of the source, indexed by
`Fin (finrank ℝ V)`, whose image is an `ℝ`-basis `e` of `V`, with the same coordinates. -/
private theorem exists_basis_of_isZLattice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Type*} [AddCommGroup M] [Module ℤ M] (i : M →ₗ[ℤ] V)
    (hi : Function.Injective i) [DiscreteTopology (LinearMap.range i)]
    [IsZLattice ℝ (LinearMap.range i)] :
    ∃ (a : Basis (Fin (finrank ℝ V)) ℤ M) (e : Basis (Fin (finrank ℝ V)) ℝ V),
      (∀ k, e k = i (a k)) ∧ ∀ x k, e.repr (i x) k = a.repr x k := by
  let bL : Basis (Fin (finrank ℝ V)) ℤ (LinearMap.range i) :=
    Module.finBasisOfFinrankEq ℤ _ (ZLattice.rank ℝ (LinearMap.range i))
  refine ⟨bL.map (LinearEquiv.ofInjective i hi).symm, bL.ofZLatticeBasis ℝ _, fun k => ?_,
    fun x k => ?_⟩
  · rw [Basis.ofZLatticeBasis_apply, Basis.map_apply, LinearEquiv.ofInjective_symm_apply]
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    ← Basis.ofZLatticeBasis_repr_apply ℝ (LinearMap.range i) bL, LinearEquiv.ofInjective_apply]

/-- Evaluating the determinant of the average `∑_g R_B(g) M R_A(g⁻¹)` of the generic matrix
`M = (X_{kl})` at a matrix `X` over a commutative ring gives the determinant of the average of
`X`. -/
private theorem eval₂_det_sum_generic {G : Type*} [Group G] [Fintype G] {n : Type*} [Fintype n]
    [DecidableEq n] (RA RB : G →* Matrix n n ℤ) (R : Type*) [CommRing R] (X : Matrix n n R) :
    MvPolynomial.eval₂ (Int.castRingHom R) (fun kl => X kl.1 kl.2)
        (∑ g, (RB g).map MvPolynomial.C * Matrix.of (fun k l => MvPolynomial.X (k, l)) *
          (RA g⁻¹).map MvPolynomial.C).det =
      (∑ g, (RB g).map (Int.castRingHom R) * X * (RA g⁻¹).map (Int.castRingHom R)).det := by
  rw [← MvPolynomial.coe_eval₂Hom, RingHom.map_det, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [map_mul, RingHom.mapMatrix_apply, Matrix.map_map]
  congr 2 <;> ext <;>
    simp only [Function.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      Matrix.map_apply, Matrix.of_apply, MvPolynomial.eval₂_X]

/-- Integral representations of a finite group that are conjugate over `ℝ` are related by an
integral intertwining matrix of nonzero determinant: if `P` is a real matrix with `det P ≠ 0` and
`P R_A(g) = R_B(g) P` for all `g`, there is an integral `Y` with `det Y ≠ 0` and
`Y R_A(g) = R_B(g) Y` for all `g`. The determinant of the average `∑_g R_B(g) X R_A(g⁻¹)` of a
generic matrix `X` is a nonzero integral polynomial (its value at `P` is `#G ^ d * det P`), so it
does not vanish at some integral point `Z`; take `Y = ∑_g R_B(g) Z R_A(g⁻¹)`. -/
private theorem exists_int_intertwiner {G : Type*} [Group G] [Finite G] {n : Type*} [Fintype n]
    [DecidableEq n] (RA RB : G →* Matrix n n ℤ) (P : Matrix n n ℝ) (hP : P.det ≠ 0)
    (hPR : ∀ g, P * (RA g).map (Int.castRingHom ℝ) = (RB g).map (Int.castRingHom ℝ) * P) :
    ∃ Y : Matrix n n ℤ, Y.det ≠ 0 ∧ ∀ g, Y * RA g = RB g * Y := by
  have := Fintype.ofFinite G
  -- the determinant `p` of the average of the generic matrix, an integral polynomial
  let p : MvPolynomial (n × n) ℤ := (∑ g, (RB g).map MvPolynomial.C *
    Matrix.of (fun k l => MvPolynomial.X (k, l)) * (RA g⁻¹).map MvPolynomial.C).det
  -- `p ≠ 0`: its value at the real point `P` is `#G ^ card n * det P ≠ 0`
  have hp : p ≠ 0 := by
    intro hp0
    have h : MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun kl => P kl.1 kl.2) p = _ :=
      eval₂_det_sum_generic RA RB ℝ P
    rw [hp0, MvPolynomial.eval₂_zero] at h
    have hsum : (∑ g, (RB g).map (Int.castRingHom ℝ) * P * (RA g⁻¹).map (Int.castRingHom ℝ)) =
        ∑ _g : G, P := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← hPR, mul_assoc, ← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one,
        Matrix.map_one _ (map_zero _) (map_one _), mul_one]
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, Matrix.det_smul] at h
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) hP h.symm
  -- hence `p` does not vanish at some integral point `Z`
  obtain ⟨z, hz⟩ : ∃ z : n × n → ℤ, MvPolynomial.eval z p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun x => by rw [h x, map_zero])
  let Z : Matrix n n ℤ := Matrix.of fun k l => z (k, l)
  have hzZ : (fun kl : n × n => Z kl.1 kl.2) = z := funext fun kl => by
    simp only [Z, Matrix.of_apply, Prod.mk.eta]
  refine ⟨∑ g, RB g * Z * RA g⁻¹, ?_, fun h => ?_⟩
  · have h : MvPolynomial.eval₂ (Int.castRingHom ℤ) (fun kl => Z kl.1 kl.2) p = _ :=
      eval₂_det_sum_generic RA RB ℤ Z
    rw [Int.castRingHom_int, RingHom.coe_id, hzZ, MvPolynomial.eval₂_id] at h
    simp only [Matrix.map_id] at h
    rwa [h] at hz
  · -- the average intertwines `RA` and `RB`
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    simp only [Equiv.coe_mulLeft, _root_.mul_inv_rev, inv_inv, map_mul, ← mul_assoc]
    rw [← map_mul RB h h⁻¹, mul_inv_cancel, map_one, one_mul]

/-- The endomorphism of matrix `c • 1` in a basis is multiplication by `c`. -/
private theorem toLin_smul_one_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : Type*} [Fintype n] [DecidableEq n] (b : Basis n R M) (c : R) (y : M) :
    Matrix.toLin b b (c • 1) y = c • y := by
  rw [LinearEquiv.map_smul, LinearMap.smul_apply, Matrix.toLin_one, LinearMap.id_apply]

/-- An integral matrix `Y` of nonzero determinant intertwining the matrices of the actions on `A`
and on `B` (in `ℤ`-bases `a` and `b`) defines an injective `G`-map `f : A → B` whose image
contains `det Y • B`: the matrix of `adjugate Y` defines `f' : B → A` with `f ∘ f' = det Y`. -/
private theorem exists_intertwiningMap_of_matrix {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] (A B : Rep ℤ G) (a : Basis n ℤ A) (b : Basis n ℤ B) (Y : Matrix n n ℤ)
    (hY : Y.det ≠ 0)
    (hYR : ∀ g, Y * LinearMap.toMatrix a a (A.ρ g) = LinearMap.toMatrix b b (B.ρ g) * Y) :
    ∃ f : A.ρ.IntertwiningMap B.ρ, Function.Injective f ∧ ∀ y : B, ∃ x, f x = Y.det • y := by
  let F : A →ₗ[ℤ] B := Matrix.toLin a b Y
  have hF : ∀ g x, F (A.ρ g x) = B.ρ g (F x) := by
    intro g x
    have : F ∘ₗ A.ρ g = B.ρ g ∘ₗ F := by
      apply (LinearMap.toMatrix a b).injective
      rw [LinearMap.toMatrix_comp a a b, LinearMap.toMatrix_comp a b b, LinearMap.toMatrix_toLin]
      exact hYR g
    exact LinearMap.congr_fun this x
  refine ⟨F.intertwiningMap_of_isIntertwiningMap A.ρ B.ρ hF, fun x y hxy => ?_,
    fun y => ⟨Matrix.toLin b a Y.adjugate y, ?_⟩⟩
  · -- `F` is injective since `det Y ≠ 0`
    rw [← sub_eq_zero]
    have h0 : F (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    by_contra hne
    have hv : (a.repr (x - y) : n → ℤ) ≠ 0 := fun h =>
      hne (a.repr.injective (Finsupp.coe_eq_zero.1 h ▸ (map_zero a.repr).symm))
    refine hY (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hv, ?_⟩)
    rw [← LinearMap.toMatrix_toLin a b Y, LinearMap.toMatrix_mulVec_repr, h0, map_zero,
      Finsupp.coe_zero]
  · -- `F ∘ F'` is multiplication by `det Y`
    rw [LinearMap.toIntertwiningMap, ← Matrix.toLin_mul_apply b a b, Matrix.mul_adjugate,
      toLin_smul_one_apply]
    exact int_smul_eq_zsmul _ _ _

/-- Two `G`-modules embedded `G`-equivariantly in a real representation as full lattices are
isogenous: there are an injective `G`-map `f : A → B` and a nonzero integer `m` with
`m • B ⊆ f(A)`. -/
private theorem exists_intertwiningMap_of_isZLattice {G : Type} [Group G] [Finite G] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (A B : Rep ℤ G) (i : A →ₗ[ℤ] V) (j : B →ₗ[ℤ] V) (hi : Function.Injective i)
    (hj : Function.Injective j) (hiρ : ∀ g a, i (A.ρ g a) = ρ g (i a))
    (hjρ : ∀ g b, j (B.ρ g b) = ρ g (j b)) [DiscreteTopology (LinearMap.range i)]
    [DiscreteTopology (LinearMap.range j)] [IsZLattice ℝ (LinearMap.range i)]
    [IsZLattice ℝ (LinearMap.range j)] :
    ∃ (f : A.ρ.IntertwiningMap B.ρ) (m : ℤ), m ≠ 0 ∧ Function.Injective f ∧
      ∀ y : B, ∃ x, f x = m • y := by
  obtain ⟨a, eA, heA, hA⟩ := exists_basis_of_isZLattice i hi
  obtain ⟨b, eB, heB, hB⟩ := exists_basis_of_isZLattice j hj
  -- the integral matrices of the two actions; over `ℝ` they are the matrices of `ρ` in the
  -- bases `eA` and `eB`
  let RA : G →* Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℤ :=
    { toFun g := LinearMap.toMatrix a a (A.ρ g)
      map_one' := by rw [map_one, LinearMap.toMatrix_one]
      map_mul' g h := by rw [map_mul, LinearMap.toMatrix_mul] }
  let RB : G →* Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℤ :=
    { toFun g := LinearMap.toMatrix b b (B.ρ g)
      map_one' := by rw [map_one, LinearMap.toMatrix_one]
      map_mul' g h := by rw [map_mul, LinearMap.toMatrix_mul] }
  have hRA : ∀ g, (RA g).map (Int.castRingHom ℝ) = LinearMap.toMatrix eA eA (ρ g) := fun g => by
    ext k l
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, heA, ← hiρ, hA, eq_intCast]
    simp only [RA, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.toMatrix_apply]
  have hRB : ∀ g, (RB g).map (Int.castRingHom ℝ) = LinearMap.toMatrix eB eB (ρ g) := fun g => by
    ext k l
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, heB, ← hjρ, hB, eq_intCast]
    simp only [RB, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.toMatrix_apply]
  -- the change-of-basis matrix is invertible and intertwines them over `ℝ`
  have hP : (LinearMap.toMatrix eA eB LinearMap.id).det ≠ 0 := fun h0 => by
    have h1 := congrArg Matrix.det (Basis.toMatrix_mul_toMatrix_flip eB eA)
    rw [Matrix.det_mul, ← LinearMap.toMatrix_id_eq_basis_toMatrix, h0, zero_mul,
      Matrix.det_one] at h1
    exact zero_ne_one h1
  obtain ⟨Y, hY, hYR⟩ := exists_int_intertwiner RA RB _ hP fun g => by
    rw [hRA, hRB, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.id_comp,
      LinearMap.comp_id]
  obtain ⟨f, hf, hfY⟩ := exists_intertwiningMap_of_matrix A B a b Y hY hYR
  exact ⟨f, Y.det, hY, hf, hfY⟩

end Lattice

/-- An injective `G`-map `f : A → B` of finitely generated `G`-modules whose image contains
`m • B` for some `m ≠ 0` has finite cokernel, so `h(G, A) = h(G, B)` (`herbrandG_mul`,
`herbrandG_eq_one_of_finite`). -/
private theorem herbrandG_eq_of_injective {G : Type} [CommGroup G] [Finite G] [IsCyclic G]
    (A B : Rep ℤ G) [Module.Finite ℤ A] [Module.Finite ℤ B] (f : A.ρ.IntertwiningMap B.ρ)
    (hf : Function.Injective f) (m : ℤ) (hm : m ≠ 0) (hfm : ∀ y : B, ∃ x, f x = m • y) :
    herbrandG A = herbrandG B := by
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := G)
  let W : Submodule ℤ B := LinearMap.range f.toLinearMap
  have hW : ∀ g, W ≤ W.comap (B.ρ g) := by
    rintro g _ ⟨x, rfl⟩
    rw [Submodule.mem_comap]
    exact ⟨A.ρ g x, Representation.IntertwiningMap.isIntertwining _ _ f g x⟩
  -- the cokernel `B ⧸ f(A)` is finite: finitely generated and killed by `m`
  have : Finite (B ⧸ W) := by
    have : AddGroup.FG B := by
      rw [← Module.Finite.iff_addGroup_fg]
      convert ‹Module.Finite ℤ B›
      exact Subsingleton.elim _ _
    have : AddGroup.FG (B ⧸ W) :=
      AddGroup.fg_of_surjective (f := W.mkQ.toAddMonoidHom) W.mkQ_surjective
    refine AddCommGroup.finite_of_fg_isAddTorsion _ fun q => ?_
    obtain ⟨y, rfl⟩ := W.mkQ_surjective q
    obtain ⟨x, hx⟩ := hfm y
    refine isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨m, hm, ?_⟩
    rw [← map_zsmul, ← hx, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self f.toLinearMap x
  -- the short exact sequence `0 → A → B → B ⧸ f(A) → 0`; the quotient carries the quotient
  -- `ℤ`-module structure, which `AddCommGroup.toIntModule` would otherwise shadow
  let : Module ℤ (B ⧸ W) := Submodule.Quotient.module W
  let π : B.ρ.IntertwiningMap (B.ρ.quotient W hW) :=
    W.mkQ.intertwiningMap_of_isIntertwiningMap B.ρ (B.ρ.quotient W hW) fun g y => by
      rw [Representation.quotient_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.mapQ_apply]
  let S : ShortComplex (Rep ℤ G) := ShortComplex.mk (Rep.ofHom f) (Rep.ofHom π) (by
    ext x
    exact (Submodule.Quotient.mk_eq_zero W).2 (LinearMap.mem_range_self f.toLinearMap x))
  have hS : S.ShortExact :=
    { exact := (forget₂ (Rep ℤ G) (ModuleCat ℤ)).reflects_exact_of_faithful _ <|
        (ShortComplex.moduleCat_exact_iff _).2 fun y hy => (Submodule.Quotient.mk_eq_zero W).1 hy
      mono_f := (Rep.mono_iff_injective _).2 hf
      epi_g := (Rep.epi_iff_surjective _).2 W.mkQ_surjective }
  have h := herbrandG_mul (chi0 σ hσ) σ hσ (span_chi0 σ hσ) hS (Or.inl
    ⟨⟨TateCohomology.finite_tateCohomology A 0, TateCohomology.finite_tateCohomology A (-1)⟩,
      ⟨TateCohomology.finite_tateCohomology B 0, TateCohomology.finite_tateCohomology B (-1)⟩⟩)
  rw [h.2.2.2, herbrandG_eq_one_of_finite S.X₃ σ hσ, mul_one]

/-- **Herbrand quotients of lattices.** Let `G` be a finite cyclic group acting `ℝ`-linearly on a
finite-dimensional real vector space `V` (by `ρ`), and let `A`, `B` be `G`-modules embedded
`G`-equivariantly in `V` by `i`, `j` with images full `ℤ`-lattices. Then both Herbrand quotients
are defined and `h(G, A) = h(G, B)`.

`A` and `B` are finitely generated, so their Tate groups are finite; there is an injective `G`-map
`A → B` with finite cokernel (see the module docstring), so `h(G, A) = h(G, B)` by
`herbrandG_mul` and `herbrandG_eq_one_of_finite`. (Neukirch–Schmidt–Wingberg, proof of (8.1.1);
the lemma is not stated in NSW.) -/
theorem herbrandG_eq_of_isZLattice {G : Type} [CommGroup G] [Finite G] [IsCyclic G] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ρ : Representation ℝ G V)
    (A B : Rep ℤ G) (i : A →ₗ[ℤ] V) (j : B →ₗ[ℤ] V) (hi : Function.Injective i)
    (hj : Function.Injective j) (hiρ : ∀ g a, i (A.ρ g a) = ρ g (i a))
    (hjρ : ∀ g b, j (B.ρ g b) = ρ g (j b)) [DiscreteTopology (LinearMap.range i)]
    [DiscreteTopology (LinearMap.range j)] [IsZLattice ℝ (LinearMap.range i)]
    [IsZLattice ℝ (LinearMap.range j)] :
    HerbrandGDefined A ∧ HerbrandGDefined B ∧ herbrandG A = herbrandG B := by
  have : Module.Finite ℤ A := Module.Finite.equiv (LinearEquiv.ofInjective i hi).symm
  have : Module.Finite ℤ B := Module.Finite.equiv (LinearEquiv.ofInjective j hj).symm
  obtain ⟨f, m, hm, hf, hfm⟩ := exists_intertwiningMap_of_isZLattice ρ A B i j hi hj hiρ hjρ
  exact ⟨⟨TateCohomology.finite_tateCohomology A 0, TateCohomology.finite_tateCohomology A (-1)⟩,
    ⟨TateCohomology.finite_tateCohomology B 0, TateCohomology.finite_tateCohomology B (-1)⟩,
    herbrandG_eq_of_injective A B f hf m hm hfm⟩

end groupCohomology
