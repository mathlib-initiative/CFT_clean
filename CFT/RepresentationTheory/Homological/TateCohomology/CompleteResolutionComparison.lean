/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolution

public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Foundations: the comparison theorem for complete `k[H]`-resolutions

This module states the **comparison theorem** for the abstract complete
`k[H]`-resolutions of the trivial module `k` introduced in
`TateCohomology.CompleteResolution` (blueprint `foundations:tate-def` /
`foundations:restr-complete`, Lemma 1.19).  It is the two-sided analogue of
Mathlib's projective-resolution comparison theorem (`ProjectiveResolution.lift`
/ `ProjectiveResolution.liftHomotopy`), extended from bounded-below projective
resolutions to the two-sided *complete* resolutions underlying `tateComplex`
(glued chain+cochain complexes with the norm seam):

* **Existence of a lift** (`CompleteResolution.lift`): given two complete
  `k[H]`-resolutions `P`, `Q` of `k` and a `k[H]`-map `φ : k ⟶ k` of the
  augmentations, there is a chain map `P.complex ⟶ Q.complex` covering `φ`.
* **Uniqueness up to homotopy** (`CompleteResolution.liftHomotopy`): any two
  chain maps `P.complex ⟶ Q.complex` covering the same `φ` are `k[H]`-linearly
  chain-homotopic.

Both facts feed the assembly step `foundations-10-1-3-1-1-1-3`, which combines
two lifts (in both directions) into a `HomotopyEquiv` and transports it to a
degreewise `Hom_H(-, B)`-homology isomorphism.

## Implementation notes

A chain map `f : P.complex ⟶ Q.complex` **covers** `φ` when it is compatible
with the norm-seam data on both sides: the augmentation square
`f₀ ≫ ε_Q = ε_P ≫ φ` and the coaugmentation square `μ_P ≫ f₋₁ = φ ≫ μ_Q`
commute.  In the positive degrees this is the ordinary lifting problem solved by
freeness of `P_n` and acyclicity of `Q`; the negative degrees are handled by
extending across the norm seam using the `k`-split contracting homotopy of `Q`.

The two theorems are stated here and their proofs are deferred to dedicated
grandchildren (`foundations-10-1-3-1-1-1-2-1` and `-2-2`); this is the hard
homological-algebra core and each direction is worker-sized on its own.
-/

@[expose] public section

open CategoryTheory

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k] {H : Type u} [Group H]

/-- A chain map `f : P.complex ⟶ Q.complex` **covers** the augmentation map
`φ : k ⟶ k` when it is compatible with the norm-seam data on both ends: the
augmentation square `f₀ ≫ ε_Q = ε_P ≫ φ` and the coaugmentation square
`μ_P ≫ f₋₁ = φ ≫ μ_Q` commute.

This is the complete-resolution analogue of the compatibility condition on
`ProjectiveResolution.lift` (which covers a map of the resolved objects), here
carried at both the augmentation `X₀ → k` and the coaugmentation `k → X₋₁` so
that the lift respects the norm seam `∂₀ = μ ∘ ε`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
def CompleteResolution.Covers (P Q : CompleteResolution k H)
    (φ : Rep.trivial k H k ⟶ Rep.trivial k H k) (f : P.complex ⟶ Q.complex) : Prop :=
  f.f 0 ≫ Q.augmentation = P.augmentation ≫ φ ∧
    P.coaugmentation ≫ f.f (-1) = φ ≫ Q.coaugmentation

-- Transparent wrapper: a `Prop` abbreviation naming the two displayed squares.
attribute [implicit_reducible] CompleteResolution.Covers

-- omit [Finite H] in
/-- **Fundamental lemma / degreewise-lifting engine.**  Given a representation
`F` whose underlying `k[H]`-module is free, and a `k[H]`-linear cycle-valued map
`g : F ⟶ Q_{n-1}` (i.e. `g ≫ ∂ = 0`) into a complete resolution `Q`, the map
`g` lifts through the differential: there is a `k[H]`-linear
`h : F ⟶ Q_n` with `h ≫ ∂ = g`.

This is the Cartan–Eilenberg / Brown "fundamental lemma" step (Brown,
*Cohomology of Groups*, I.7.4), specialised to a `CompleteResolution`.  The lift
is *explicit*: because `F` is `k[H]`-free, a `k[H]`-map out of `F` is determined
by its values on a basis, and we set `h(v) := s (g v)` on basis vectors, where
`s` is the `k`-linear contracting homotopy extracted from `Q.contractible`.  The
`H`-equivariance is automatic from freeness — this is the whole point of the
engine and is what the plain `k`-split contracting homotopy of `Q` does not
provide directly. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.liftStep (Q : CompleteResolution k H) (F : Rep k H)
    (hF : Module.Free (MonoidAlgebra k H) F.ρ.asModule) (n : ℤ)
    (g : F ⟶ Q.complex.X (n - 1)) (hg : g ≫ Q.complex.d (n - 1) (n - 2) = 0) :
    ∃ h : F ⟶ Q.complex.X n, h ≫ Q.complex.d n (n - 1) = g := by
  classical
  have := hF
  obtain ⟨s⟩ := Q.contractible
  set C := ((forget₂ (Rep k H) (ModuleCat k)).mapHomologicalComplex (ComplexShape.down ℤ)).obj
    Q.complex with hCdef
  -- The differential of `C` is the forgetful image of the differential of `Q`.
  have hdC : ∀ i j : ℤ, (C.d i j).hom = (Q.complex.d i j).hom.toLinearMap := fun _ _ => rfl
  -- Core homological identity: `∂ ∘ s = id` on cycles, via the contracting homotopy.
  have key : ∀ y : C.X (n - 1),
      Q.complex.d (n - 1) (n - 2) y = 0 →
        Q.complex.d n (n - 1) ((s.hom (n - 1) n) y) = y := by
    intro y hy
    have comm := s.comm (n - 1)
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (n - 1) (n - 2) by
        simp only [ComplexShape.down_Rel]; omega),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel n (n - 1) by
        simp only [ComplexShape.down_Rel]; omega)] at comm
    have hcomm := congrArg ModuleCat.Hom.hom comm
    simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, ModuleCat.hom_id,
      ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_zero] at hcomm
    have hy0C : (C.d (n - 1) (n - 2)).hom y = 0 := by rw [hdC]; exact hy
    have happ := LinearMap.congr_fun hcomm y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.zero_apply] at happ
    rw [hy0C, map_zero, zero_add, add_zero] at happ
    exact happ.symm
  -- Build the lift on a `k[H]`-basis of `F`.
  set R := MonoidAlgebra k H with hR
  let b := Module.Free.chooseBasis R F.ρ.asModule
  let L : F.ρ.asModule →ₗ[R] (Q.complex.X n).ρ.asModule :=
    b.constr ℕ (fun i => (s.hom (n - 1) n) (g (b i)))
  -- Package the `k[H]`-linear `L` as a `Rep` morphism through Mathlib's
  -- `IntertwiningMap ≃ₗ (asModule →ₗ[k[H]] asModule)`, and compare on the basis.
  refine ⟨Rep.ofHom ((Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm L), ?_⟩
  apply Rep.hom_ext
  apply (Representation.IntertwiningMap.equivLinearMapAsModule _ _).injective
  refine b.ext (fun i => ?_)
  -- Cycle condition on the basis vector `g (b i)`.
  have hcyc : Q.complex.d (n - 1) (n - 2) (g (b i)) = 0 := by
    have h : (g ≫ Q.complex.d (n - 1) (n - 2)) (b i) = 0 := by rw [hg]; rfl
    exact (Rep.comp_apply _ _ _).symm.trans h
  have hL : L (b i) = (s.hom (n - 1) n) (g (b i)) := b.constr_basis ℕ _ i
  exact (congrArg (fun x => Q.complex.d n (n - 1) x) hL).trans (key (g (b i)) hcyc)

/- **Base construction of the comparison lift.**  Given complete
`k[H]`-resolutions `P`, `Q` of the trivial module `k` and a `k[H]`-map
`φ : k ⟶ k`, there is a compatible pair of `k[H]`-maps at the seam degrees `0`
and `-1` realising the two `Covers` squares: `f₀ ≫ ε_Q = ε_P ≫ φ` (an
equivariant lift of `ε_P ≫ φ` through the augmentation `ε_Q`, using freeness of
`P₀` and surjectivity of `ε_Q`) and `μ_P ≫ f₋₁ = φ ≫ μ_Q` (the dual seam end,
using freeness of `P₋₁`).

This fixes the two anchor degrees from which the two-sided degreewise recursion
of `CompleteResolution.lift` propagates the chain map into all positive and
negative degrees.  Faithful to the seam data of `foundations:tate-def`.

The two ends are proved separately: the augmentation end `liftBaseAug` (the
`f0` square) is discharged here via the freeness/surjectivity basis trick; the
coaugmentation end `liftBaseCoaug` (the `fm1` square) is the dual extension
problem along the mono `μ_P`, deferred to `foundations-10-1-3-1-1-1-2-1-3-2`. -/

-- omit [Finite H] in
/-- **Augmentation end of the base construction.**  There is an equivariant
lift `f0 : P₀ ⟶ Q₀` of `ε_P ≫ φ` through the augmentation `ε_Q`, i.e.
`f0 ≫ ε_Q = ε_P ≫ φ`.  Since `P₀` is `k[H]`-free and `ε_Q` is an epimorphism
(`Q.augmentation_epi`, hence surjective on underlying `k`-modules), we may pick,
for each basis vector `b i` of `P₀`, a `Q₀`-preimage under `ε_Q` of its image
`(ε_P ≫ φ)(b i) ∈ k`; the resulting `k[H]`-map is equivariant by the basis
trick (exactly as in `liftStep`). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.liftBaseAug (P Q : CompleteResolution k H)
    (φ : Rep.trivial k H k ⟶ Rep.trivial k H k) :
    ∃ f0 : P.complex.X 0 ⟶ Q.complex.X 0,
      f0 ≫ Q.augmentation = P.augmentation ≫ φ := by
  classical
  have := (P.free 0).1
  have hsurj : Function.Surjective Q.augmentation.hom :=
    (Rep.epi_iff_surjective _).mp Q.augmentation_epi
  set R := MonoidAlgebra k H with hR
  let b := Module.Free.chooseBasis R (P.complex.X 0).ρ.asModule
  let L : (P.complex.X 0).ρ.asModule →ₗ[R] (Q.complex.X 0).ρ.asModule :=
    b.constr ℕ (fun i => Function.surjInv hsurj ((P.augmentation ≫ φ).hom (b i)))
  -- Package `L` as a `Rep` morphism exactly as in `liftStep`, and compare on the basis.
  refine ⟨Rep.ofHom ((Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm L), ?_⟩
  apply Rep.hom_ext
  apply (Representation.IntertwiningMap.equivLinearMapAsModule _ _).injective
  refine b.ext (fun i => ?_)
  have hL : L (b i) = Function.surjInv hsurj ((P.augmentation ≫ φ).hom (b i)) :=
    b.constr_basis ℕ _ i
  exact (congrArg (fun x => Q.augmentation x) hL).trans (Function.surjInv_eq hsurj _)

-- omit [Finite H] in
/-- **`k`-split of the coaugmentation.**  The underlying `k`-linear map of the
coaugmentation `μ_P : k → P₋₁` admits a `k`-linear retraction `r : P₋₁ → k`,
i.e. `r (μ_P 1) = 1` (equivalently `r ∘ μ_P = id`).

This is the seam-exactness input the dual base construction needs: `μ_P` is a
*`k`-split* mono even though it need not be an equivariant split mono.  The
retraction is `r = ε_P ∘ s₋₁`, where `s` is the `k`-linear contracting homotopy
of `P.contractible`.  The proof mirrors the `key` identity `∂ ∘ s = id` on
cycles inside `liftStep`, applied to the cycle `μ_P 1` (a cycle because
`d₋₁ ∘ μ_P = 0`, from `d₋₁ ∘ d₀ = 0`, `d₀ = μ_P ≫ ε_P` and `ε_P` epi), then
using `d₀ = μ_P ≫ ε_P` and injectivity of the mono `μ_P` to read off
`ε_P (s₋₁ (μ_P 1)) = 1`. -/
-- blueprint.tex foundations:acyclic-resolution / foundations:tate-def
theorem CompleteResolution.coaugSplit (P : CompleteResolution k H) :
    ∃ r : ((forget₂ (Rep k H) (ModuleCat k)).obj (P.complex.X (-1))) ⟶
        ((forget₂ (Rep k H) (ModuleCat k)).obj (Rep.trivial k H k)),
      r.hom (P.coaugmentation.hom (1 : k)) = 1 := by
  classical
  obtain ⟨s⟩ := P.contractible
  set C := ((forget₂ (Rep k H) (ModuleCat k)).mapHomologicalComplex
    (ComplexShape.down ℤ)).obj P.complex with hCdef
  have hdC : ∀ i j : ℤ, (C.d i j).hom = (P.complex.d i j).hom.toLinearMap :=
    fun _ _ => rfl
  -- `∂₀ ∘ s₋₁ = id` on cycles (the `key` identity of `liftStep`, at degree `0`).
  have key : ∀ y : C.X (-1),
      P.complex.d (-1) (-2) y = 0 →
        P.complex.d 0 (-1) ((s.hom (-1) 0) y) = y := by
    intro y hy
    have comm := s.comm (-1 : ℤ)
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (-1) (-2) by
        simp only [ComplexShape.down_Rel]; omega),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by
        simp only [ComplexShape.down_Rel]; omega)] at comm
    have hcomm := congrArg ModuleCat.Hom.hom comm
    simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, ModuleCat.hom_id,
      ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_zero] at hcomm
    have hy0C : (C.d (-1) (-2)).hom y = 0 := by rw [hdC]; exact hy
    have happ := LinearMap.congr_fun hcomm y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.zero_apply] at happ
    rw [hy0C, map_zero, zero_add, add_zero] at happ
    exact happ.symm
  -- `ε_P` is surjective; pick a preimage of `1`.
  have hsurj : Function.Surjective P.augmentation.hom :=
    (Rep.epi_iff_surjective _).mp P.augmentation_epi
  -- `μ_P 1` is a cycle: `d₋₁ (μ_P 1) = 0`.
  set w : (P.complex.X (-1)).ρ.asModule := P.coaugmentation.hom (1 : k) with hw
  have hcyc : P.complex.d (-1) (-2) w = 0 := by
    obtain ⟨x, hx⟩ := hsurj (1 : k)
    have hdd : P.complex.d 0 (-1) ≫ P.complex.d (-1) (-2) = 0 :=
      P.complex.d_comp_d 0 (-1) (-2)
    -- `d₀ = μ_P ≫ ε_P`, so `d₀ x = μ_P (ε_P x) = μ_P 1 = w`.
    have hseam : P.complex.d 0 (-1) x = w := by
      have := congrArg (fun m => m.hom x) P.seam
      simp only [Rep.comp_apply] at this
      rw [hw]
      rw [this, hx]
    have hzero : (P.complex.d 0 (-1) ≫ P.complex.d (-1) (-2)) x = 0 := by
      rw [hdd]; rfl
    rw [Rep.comp_apply, hseam] at hzero
    exact hzero
  -- Apply `key` to the cycle `w`.
  have hval := key w hcyc
  -- `d₀ (s₋₁ w) = μ_P (ε_P (s₋₁ w))` via the seam.
  have hseam2 : P.complex.d 0 (-1) ((s.hom (-1) 0) w)
      = P.coaugmentation.hom (P.augmentation.hom ((s.hom (-1) 0) w)) := by
    have := congrArg (fun m => m.hom ((s.hom (-1) 0) w)) P.seam
    simpa only [Rep.comp_apply] using this
  -- `μ_P (ε_P (s₋₁ w)) = μ_P 1`, and `μ_P` injective, so `ε_P (s₋₁ w) = 1`.
  have hinj : Function.Injective P.coaugmentation.hom :=
    (Rep.mono_iff_injective _).mp P.coaugmentation_mono
  have hone : P.augmentation.hom ((s.hom (-1) 0) w) = 1 := by
    apply hinj
    rw [← hseam2, hval, hw]
  refine ⟨s.hom (-1) 0 ≫ (forget₂ (Rep k H) (ModuleCat k)).map P.augmentation, ?_⟩
  rw [hw] at hone
  exact hone

/- **Comparison theorem, existence of a lift** (`CompleteResolution.lift`).
The statement and its proof are assembled at the end of this file, after the two
degreewise-lifting engines `liftStep` (upward) and `liftStepDown` (downward) and
the seam anchors `liftBase` are all available. -/

/- **Null-homotopy of a chain map covering the zero augmentation.**  The main
statement of this file's homological core is `nullHomotopyOfCoversZero` below; it
is assembled from the two `private` halves `nullHomotopyPos` / `nullHomotopyNeg`
introduced next, glued across the norm seam. -/

-- omit [Finite H] in
/-- **Non-negative half of the null-homotopy.**  Given a chain map `h` covering
the zero augmentation together with the seam value `sm1 : P₋₁ ⟶ Q₀` produced by
the negative construction, there is a full degreewise family
`hom : ∀ i j, Pᵢ ⟶ Qⱼ` supported on the homotopy diagonal (`hom i j = 0` unless
`j = i + 1`), agreeing with `sm1` at the seam (`hom (-1) 0 = sm1`), and
satisfying the null-homotopy relation `h.f n = dNext n hom + prevD n hom` in
every non-negative degree `n ≥ 0`.

This is the ordinary projective-lift recursion (freeness of `Pₙ` + acyclicity of
`Q`, mirroring `ProjectiveResolution.liftHomotopy`) restricted to `ℤ≥0`, seeded
at the norm seam by the given value `sm1`.  The recursion engine per degree is
`CompleteResolution.liftStep`. -/
private theorem CompleteResolution.nullHomotopyPos (P Q : CompleteResolution k H)
    (h : P.complex ⟶ Q.complex)
    (_hh : P.Covers Q (0 : Rep.trivial k H k ⟶ Rep.trivial k H k) h)
    (sm1 : P.complex.X (-1) ⟶ Q.complex.X 0)
    -- The seam value must be a `Q`-cycle after the seam differential: this is
    -- exactly the datum the negative half supplies (it holds for
    -- `sm1 = homN (-1) 0`).  Without it the `n = 0` case of the null-homotopy
    -- relation cannot be solved via `liftStep`, so the statement would be false.
    (_hsm1 : P.complex.d 0 (-1) ≫ sm1 ≫ Q.complex.d 0 (-1) = 0) :
    ∃ hom : ∀ i j : ℤ, P.complex.X i ⟶ Q.complex.X j,
      (∀ i j : ℤ, ¬ (ComplexShape.down ℤ).Rel j i → hom i j = 0) ∧
        hom (-1) 0 = sm1 ∧
          ∀ n : ℤ, 0 ≤ n → h.f n = dNext n hom + prevD n hom := by
  classical
  -- Degreewise lifting wrapper: reindex `liftStep` from its `n - 1` shape to the
  -- `N + 1` shape used by the recursion below.
  have liftIt : ∀ (N : ℤ) (F : Rep k H)
      (hF : Module.Free (MonoidAlgebra k H) F.ρ.asModule)
      (g : F ⟶ Q.complex.X N), g ≫ Q.complex.d N (N - 1) = 0 →
      { s : F ⟶ Q.complex.X (N + 1) // s ≫ Q.complex.d (N + 1) N = g } := by
    intro N F hF g hg
    have hX : Q.complex.X N = Q.complex.X (N + 1 - 1) := by
      rw [show N + 1 - 1 = N from by ring]
    have rN2 : (ComplexShape.down ℤ).Rel N (N + 1 - 2) := by
      simp only [ComplexShape.down_Rel]; ring
    have rN12 : (ComplexShape.down ℤ).Rel (N + 1 - 1) (N + 1 - 2) := by
      simp only [ComplexShape.down_Rel]; ring
    have hcompd : eqToHom hX ≫ Q.complex.d (N + 1 - 1) (N + 1 - 2)
        = Q.complex.d N (N + 1 - 2) :=
      HomologicalComplex.eqToHom_comp_d Q.complex rN2 rN12
    have hg' : (g ≫ eqToHom hX) ≫ Q.complex.d (N + 1 - 1) (N + 1 - 2) = 0 := by
      rw [Category.assoc, hcompd, show N + 1 - 2 = N - 1 from by ring]; exact hg
    have rN1 : (ComplexShape.down ℤ).Rel (N + 1) N := by simp only [ComplexShape.down_Rel]
    have rN11 : (ComplexShape.down ℤ).Rel (N + 1) (N + 1 - 1) := by
      simp only [ComplexShape.down_Rel]; ring
    have key2 : Q.complex.d (N + 1) (N + 1 - 1) ≫ eqToHom hX.symm
        = Q.complex.d (N + 1) N :=
      HomologicalComplex.d_comp_eqToHom Q.complex rN1 rN11
    refine ⟨(Q.liftStep F hF (N + 1) (g ≫ eqToHom hX) hg').choose, ?_⟩
    have ht := (Q.liftStep F hF (N + 1) (g ≫ eqToHom hX) hg').choose_spec
    rw [← key2, ← Category.assoc, ht, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  -- The coherent recursion.  For each `m : ℕ` it produces the homotopy value
  -- `s_m = p.2 : P_m ⟶ Q_{m+1}` together with the seam-adjacent value
  -- `prev_m = p.1 : P_{m-1} ⟶ Q_m` (with `prev_0 = sm1`) and the null-homotopy
  -- relation at degree `m`.
  let S : ∀ m : ℕ,
      { p : (P.complex.X ((m : ℤ) - 1) ⟶ Q.complex.X (m : ℤ)) ×
            (P.complex.X (m : ℤ) ⟶ Q.complex.X ((m : ℤ) + 1)) //
          p.2 ≫ Q.complex.d ((m : ℤ) + 1) (m : ℤ)
            = h.f (m : ℤ) - P.complex.d (m : ℤ) ((m : ℤ) - 1) ≫ p.1 } := by
    intro m
    induction m with
    | zero =>
        -- Base cycle: `h.f 0 - ∂₁₀ ≫ sm1` is a `Q`-cycle after the seam `∂₀`.
        have baseCycle :
            (h.f 0 - P.complex.d 0 (-1) ≫ sm1) ≫ Q.complex.d 0 (-1) = 0 := by
          have t1 : h.f 0 ≫ Q.complex.d 0 (-1) = 0 := by
            rw [Q.seam, ← Category.assoc, _hh.1]; simp
          have t2 : (P.complex.d 0 (-1) ≫ sm1) ≫ Q.complex.d 0 (-1) = 0 := by
            rw [Category.assoc]; exact _hsm1
          rw [Preadditive.sub_comp, t1, t2, sub_zero]
        obtain ⟨s0, hs0⟩ :=
          liftIt 0 (P.complex.X 0) (P.free 0).1
            (h.f 0 - P.complex.d 0 (-1) ≫ sm1) baseCycle
        exact ⟨(sm1, s0), hs0⟩
    | succ m ih =>
        obtain ⟨⟨prev, s⟩, rel⟩ := ih
        -- Rephrase the goal in the `↑m + 1` shape (defeq to the `↑(m+1)` shape).
        change { p : (P.complex.X ((m : ℤ) + 1 - 1) ⟶ Q.complex.X ((m : ℤ) + 1)) ×
              (P.complex.X ((m : ℤ) + 1) ⟶ Q.complex.X ((m : ℤ) + 1 + 1)) //
            p.2 ≫ Q.complex.d ((m : ℤ) + 1 + 1) ((m : ℤ) + 1)
              = h.f ((m : ℤ) + 1)
                - P.complex.d ((m : ℤ) + 1) ((m : ℤ) + 1 - 1) ≫ p.1 }
        have hcast : P.complex.X ((m : ℤ) + 1 - 1) = P.complex.X (m : ℤ) := by
          rw [show (m : ℤ) + 1 - 1 = (m : ℤ) from by ring]
        -- Step cycle: `h.f (m+1) - ∂ ≫ s_m` is a `Q`-cycle.
        have stepCycle :
            (h.f ((m : ℤ) + 1) - P.complex.d ((m : ℤ) + 1) (m : ℤ) ≫ s)
              ≫ Q.complex.d ((m : ℤ) + 1) (m : ℤ) = 0 := by
          have hdd : P.complex.d ((m : ℤ) + 1) (m : ℤ)
              ≫ P.complex.d (m : ℤ) ((m : ℤ) - 1) = 0 := P.complex.d_comp_d _ _ _
          rw [Preadditive.sub_comp, h.comm ((m : ℤ) + 1) (m : ℤ), Category.assoc,
            rel, Preadditive.comp_sub, ← Category.assoc, hdd, Limits.zero_comp]
          abel
        obtain ⟨s', hs'⟩ :=
          liftIt ((m : ℤ) + 1) (P.complex.X ((m : ℤ) + 1)) (P.free ((m : ℤ) + 1)).1
            (h.f ((m : ℤ) + 1) - P.complex.d ((m : ℤ) + 1) (m : ℤ) ≫ s)
            (by rw [show (m : ℤ) + 1 - 1 = (m : ℤ) from by ring]; exact stepCycle)
        -- `prev'` reindexes `s` from `P_m` to `P_{(m+1)-1}` (only the source
        -- object needs an `eqToHom`; the target `Q_{m+1}` is defeq).
        refine ⟨(eqToHom hcast ≫ s, s'), ?_⟩
        -- The relation: rewrite `∂ ≫ eqToHom` back to the plain differential.
        have key : P.complex.d ((m : ℤ) + 1) ((m : ℤ) + 1 - 1) ≫ eqToHom hcast
            = P.complex.d ((m : ℤ) + 1) (m : ℤ) :=
          HomologicalComplex.d_comp_eqToHom P.complex
            (show (ComplexShape.down ℤ).Rel ((m : ℤ) + 1) (m : ℤ) by
              simp only [ComplexShape.down_Rel])
            (show (ComplexShape.down ℤ).Rel ((m : ℤ) + 1) ((m : ℤ) + 1 - 1) by
              simp only [ComplexShape.down_Rel]; ring)
        rw [← Category.assoc, key]
        exact hs'
  -- Assemble the degreewise family on the homotopy diagonal.
  let hom : ∀ i j : ℤ, P.complex.X i ⟶ Q.complex.X j := fun i j =>
    if hj : j = i + 1 then
      if hi : 0 ≤ i then
        eqToHom (by rw [Int.toNat_of_nonneg hi]) ≫ (S i.toNat).val.2 ≫
          eqToHom (by rw [hj, Int.toNat_of_nonneg hi])
      else if hi2 : i = -1 then
        eqToHom (by rw [hi2]) ≫ sm1 ≫
          eqToHom (by rw [hj, hi2, show (-1 : ℤ) + 1 = 0 from by ring])
      else 0
    else 0
  -- Off-diagonal vanishing.
  have hzero : ∀ i j : ℤ, ¬ (ComplexShape.down ℤ).Rel j i → hom i j = 0 := by
    intro i j hij
    rw [ComplexShape.down_Rel] at hij
    dsimp only [hom]
    rw [dite_eq_right (Ne.symm hij)]
  -- Seam value.
  have hseam : hom (-1) 0 = sm1 := by
    dsimp only [hom]
    rw [dite_eq_left (show (0 : ℤ) = -1 + 1 from by ring),
      dite_eq_right (show ¬ (0 : ℤ) ≤ -1 from by norm_num),
      dite_eq_left (show (-1 : ℤ) = -1 from rfl)]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  -- `prevD` slot value `hom m (m+1) = s_m`.
  have hd : ∀ m : ℕ, hom (m : ℤ) ((m : ℤ) + 1) = (S m).val.2 := by
    intro m
    dsimp only [hom]
    rw [dite_eq_left rfl, dite_eq_left (Int.natCast_nonneg m)]
    simp only [Int.toNat_natCast, eqToHom_refl, Category.id_comp, Category.comp_id]
  -- `dNext` slot value `hom (m-1) m = prev_m`.
  have hp : ∀ m : ℕ, hom ((m : ℤ) - 1) (m : ℤ) = (S m).val.1 := by
    intro m
    cases m with
    | zero => exact hseam
    | succ k =>
        have hik : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) - 1 := by push_cast; omega
        have hj : ((k + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) - 1 + 1 := by ring
        have htn : (((k + 1 : ℕ) : ℤ) - 1).toNat = k := by omega
        dsimp only [hom]
        rw [dite_eq_left hj, dite_eq_left hik]
        -- The `succ` branch of `S` builds `prev' = eqToHom _ ≫ s_k`; drop the
        -- reindexing `eqToHom`s (heterogeneously) and identify the recursion
        -- index `(↑(k+1) - 1).toNat` with `k`.
        apply eq_of_heq
        refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
        rw [htn]
        exact (eqToHom_comp_heq _ _).symm
  refine ⟨hom, hzero, hseam, ?_⟩
  -- The null-homotopy relation on the non-negative range.
  intro n hn
  have r1 : (ComplexShape.down ℤ).Rel n (n - 1) := by
    simp only [ComplexShape.down_Rel]; ring
  have r2 : (ComplexShape.down ℤ).Rel (n + 1) n := by simp only [ComplexShape.down_Rel]
  rw [dNext_eq hom r1, prevD_eq hom r2]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg hn⟩
  rw [hd m, hp m, (S m).property]
  abel

-- attribute [local instance] Fintype.ofFinite

/-- The **group norm element** `N = ∑_{h : H} h` of the group algebra `k[H]`,
i.e. the sum of all the group elements (each with coefficient `1`).  This is the
generator of the invariants `(k[H])^H = k · N` of the regular representation and
underlies the coaugmentation-end base construction `liftBaseCoaug`. -/
-- blueprint.tex foundations:tate-def (Lemma 1.19) — norm element of the group algebra
noncomputable def groupNorm (k H : Type u) [CommRing k] [Group H] [Fintype H] :
    MonoidAlgebra k H :=
  ∑ h : H, MonoidAlgebra.single h (1 : k)

/-- **Invariants of the regular representation.**  If `a : k[H]` is fixed by all
left translations (`single h 1 * a = a` for every `h`), then every coefficient
`a g` equals `a 1`, hence `a` is the `k`-multiple `(a 1) • N` of the group norm
`N = ∑_h h`.  This is the Mathlib-absent algebra fact `(k[H])^H = k · N`. -/
-- blueprint.tex foundations:tate-def (Lemma 1.19) — `(k[H])^H = k·N`
theorem MonoidAlgebra.invariant_eq_smul_groupNorm [Fintype H] (a : MonoidAlgebra k H)
    (hinv : ∀ h : H, MonoidAlgebra.single h (1 : k) * a = a) :
    a = (a.coeff (1 : H)) • groupNorm k H := by
  classical
  -- Left-translation invariance forces all coefficients to agree with `a 1`.
  have hcoeff : ∀ g : H, a.coeff g = a.coeff 1 := by
    intro g
    have h1 := congrArg (fun f : MonoidAlgebra k H => f.coeff g) (hinv g)
    simp only [MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_mul_cancel] at h1
    exact h1.symm
  -- Reconstruction of a finitely-supported function over the finite group `H`.
  have recon : ∑ h : H, MonoidAlgebra.single h (a.coeff h) = a := by
    apply MonoidAlgebra.coeff_injective
    conv_rhs => rw [← Finsupp.sum_single a.coeff]
    rw [Finsupp.sum, MonoidAlgebra.coeff_sum]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro h _ hns
    rw [Finsupp.notMem_support_iff.mp hns]
    simp
  calc
    a = ∑ h : H, MonoidAlgebra.single h (a.coeff h) := recon.symm
    _ = ∑ h : H, (a.coeff 1) • MonoidAlgebra.single h (1 : k) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [hcoeff h, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    _ = (a.coeff 1) • groupNorm k H := by
          rw [groupNorm, Finset.smul_sum]

/-- **Norm-coordinate lemma for a free `k[H]`-module.**  Let `F` be a
representation whose underlying `k[H]`-module is free, with choose-basis `b`,
and let `x : F` be `H`-invariant (`ρ_F(h) x = x` for all `h`).  Then in every
free coordinate the basis component `b.repr x i` is a `k`-multiple of the group
norm `N`: there is `c : ι → k` with `b.repr x i = (c i) • N` for all `i`.

This is the free-module packaging of `MonoidAlgebra.invariant_eq_smul_groupNorm`:
the `Rep`-action `ρ_F(h)` is left multiplication by `single h 1` on `ρ.asModule`
(`Representation.single_smul`), so `H`-invariance of `x` becomes
`single h 1 • x = x`; applying the `k[H]`-linear `b.repr` and reading off the
`i`-th coordinate turns this into left-translation invariance of `b.repr x i`.
The equivalent sum form `x = ∑ i, ((c i) • N) • b i` follows from
`Basis.linearCombination_repr`. -/
-- blueprint.tex foundations:tate-def (Lemma 1.19) — norm coordinates of free invariants
theorem invariant_repr_eq_smul_groupNorm [Fintype H] {F : Rep k H}
    (hF : Module.Free (MonoidAlgebra k H) F.ρ.asModule)
    (x : F.ρ.asModule) (hx : ∀ h : H, F.ρ h x = x) :
    ∃ c : Module.Free.ChooseBasisIndex (MonoidAlgebra k H) F.ρ.asModule → k,
      ∀ i, (Module.Free.chooseBasis (MonoidAlgebra k H) F.ρ.asModule).repr x i
            = (c i) • groupNorm k H := by
  classical
  have := hF
  set b := Module.Free.chooseBasis (MonoidAlgebra k H) F.ρ.asModule with hb
  -- `F.ρ h` is multiplication by `single h 1` on the `k[H]`-module `asModule`.
  have hρ : ∀ (h : H) (v : F.ρ.asModule),
      F.ρ h v = MonoidAlgebra.single h (1 : k) • v := by
    intro h v
    rw [Representation.single_smul, one_smul]
    rfl
  refine ⟨fun i => (b.repr x i).coeff (1 : H), fun i => ?_⟩
  apply MonoidAlgebra.invariant_eq_smul_groupNorm
  intro h
  -- `H`-invariance of `x`, rewritten as `single h 1 • x = x`.
  have hinvx : MonoidAlgebra.single h (1 : k) • x = x := by rw [← hρ h x, hx h]
  -- Apply the `k[H]`-linear `b.repr` and evaluate at the coordinate `i`.
  have hlin : b.repr (MonoidAlgebra.single h (1 : k) • x)
      = MonoidAlgebra.single h (1 : k) • b.repr x := map_smul b.repr _ _
  rw [hinvx] at hlin
  have hi := congrArg (fun f => f i) hlin
  simp only [Finsupp.smul_apply, smul_eq_mul] at hi
  exact hi.symm

/-- **Averaging projection of a free `k[H]`-module.**  For a representation `F`
whose underlying `k[H]`-module is free there is a `k`-linear endomorphism `P` of
`F` (the "identity-coefficient projection" in each free coordinate) satisfying
the reconstruction identity
`∑_{h ∈ H} ρ_F(h) (P (ρ_F(h⁻¹) y)) = y` for every `y`.

This is the freeness input to the relative-injective coextension engine
`CompleteResolution.freeCoextend`.  For `F = k[H]` itself `P` is `x ↦ (x 1) • 1`
(project onto the identity component), and the identity is the elementary group
re-summation `∑_h (h⁻¹ x)₁ · h = x`; for a general free `F` it is applied in each
choose-basis coordinate.  This is *not* the `1/|H|`-averaging idempotent (which
is unavailable over a general base such as `k = ℤ`): the sum `∑_h ρ_F(h) ∘ P ∘
ρ_F(h⁻¹)` reconstructs the identity exactly, encoding that a free `k[H]`-module
is coinduced (`k[H] ≅ coind₁^H k` for finite `H`). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — relative-injectivity route
theorem CompleteResolution.freeAvgProjection [Fintype H] {F : Rep k H}
    (hF : Module.Free (MonoidAlgebra k H) F.ρ.asModule) :
    ∃ P : F.ρ.asModule →ₗ[k] F.ρ.asModule,
      ∀ y : F.ρ.asModule, ∑ h : H, F.ρ h (P (F.ρ h⁻¹ y)) = y := by
  classical
  have := hF
  -- A choose-basis of `F` as a free `k[H]`-module.
  set b := Module.Free.chooseBasis (MonoidAlgebra k H) F.ρ.asModule with hb
  -- The `k`-linear "identity-coefficient projection": in each free coordinate keep
  -- only the coefficient of `1 ∈ H` (a scalar in `k`) times the basis vector.
  let P : F.ρ.asModule →ₗ[k] F.ρ.asModule :=
    (Finsupp.lsum k fun i =>
        (LinearMap.toSpanSingleton k F.ρ.asModule (b i)).comp
          ((Finsupp.lapply (1 : H)).comp
            (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)).comp
      (b.repr.restrictScalars k).toLinearMap
  have P_apply : ∀ x : F.ρ.asModule,
      P x = (b.repr x).sum fun i s => (s.coeff (1 : H)) • b i := by
    intro x
    rfl
  refine ⟨P, fun y => ?_⟩
  -- `F.ρ h` is exactly multiplication by `single h 1` on the `k[H]`-module `asModule`.
  have hρ : ∀ (h : H) (v : F.ρ.asModule),
      F.ρ h v = MonoidAlgebra.single h (1 : k) • v := by
    intro h v
    rw [Representation.single_smul, one_smul]
    rfl
  -- Reconstruction of a finitely-supported function over the (finite) group `H`.
  have recon : ∀ f : MonoidAlgebra k H,
      ∑ h : H, MonoidAlgebra.single h (f.coeff h) = f := by
    intro f
    apply MonoidAlgebra.coeff_injective
    conv_rhs => rw [← Finsupp.sum_single f.coeff]
    rw [Finsupp.sum, MonoidAlgebra.coeff_sum]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro h _ hns
    rw [Finsupp.notMem_support_iff.mp hns]
    simp
  set c := b.repr y with hc
  -- Coordinate expansion of a single summand.
  have key : ∀ h : H,
      F.ρ h (P (F.ρ h⁻¹ y))
        = ∑ i ∈ c.support, ((c i).coeff h) • (MonoidAlgebra.single h (1 : k) • b i) := by
    intro h
    rw [hρ h, hρ h⁻¹, P_apply, map_smul, ← hc,
      Finsupp.sum_of_support_subset _ Finsupp.support_smul _
        (fun i _ => by
          rw [show ((0 : MonoidAlgebra k H).coeff (1 : H)) = 0 from rfl, zero_smul]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
    congr 1
    rw [Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single_mul_apply]
    simp
  calc
    (∑ h : H, F.ρ h (P (F.ρ h⁻¹ y)) : F.ρ.asModule)
        = ∑ h : H, ∑ i ∈ c.support,
            ((c i).coeff h) • (MonoidAlgebra.single h (1 : k) • b i) :=
          Finset.sum_congr rfl (fun h _ => key h)
    _ = ∑ i ∈ c.support, ∑ h : H,
            ((c i).coeff h) • (MonoidAlgebra.single h (1 : k) • b i) := Finset.sum_comm
    _ = ∑ i ∈ c.support, c i • b i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have step : ∀ h : H,
              ((c i).coeff h) • (MonoidAlgebra.single h (1 : k) • b i)
                = MonoidAlgebra.single h ((c i).coeff h) • b i := by
            intro h
            rw [← smul_assoc]
            congr 1
            rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [Finset.sum_congr rfl (fun h _ => step h), ← Finset.sum_smul, recon (c i)]
    _ = y := by
          have hrepr := b.linearCombination_repr y
          rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
          rw [hc]; exact hrepr

/-- **Relative-injective coextension along a `k`-split mono.**  A free
`k[H]`-module `F` is relatively injective with respect to `k`-split
monomorphisms: given a `k[H]`-mono `i : M ⟶ N` that admits a `k`-linear
splitting `r` (`r ∘ i = id` as `k`-linear maps) and any `k[H]`-map
`φ0 : M ⟶ F`, there is a `k[H]`-map `Φ : N ⟶ F` extending `φ0`, i.e.
`i ≫ Φ = φ0`.

This is the genuine dual of `CompleteResolution.liftStep` and the engine behind
`CompleteResolution.liftStepDown` for the negative tail of the comparison chain
map.  Unlike `liftStep`, which lifts a map *out of* a free source by relative
*projectivity*, here we extend a map *into* a free target by relative
*injectivity*: this is the classical fact (Brown VI / Cartan–Eilenberg) that a
free `k[H]`-module is coinduced, hence relatively injective for `k`-split monos,
for finite `H` over any `CommRing k` (no `1/|H|`).

The explicit extension is
`Φ(n) = ∑_{h ∈ H} ρ_F(h) (P (φ0 (r (ρ_N(h⁻¹) n))))`
with `P` the averaging projection of `CompleteResolution.freeAvgProjection`.
Equivariance follows by re-indexing the sum by `h ↦ g·h`, and `i ≫ Φ = φ0`
follows from `r ∘ i = id`, the `k[H]`-linearity of `i` and `φ0`, and the
reconstruction identity for `P`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — relative-injectivity route
theorem CompleteResolution.freeCoextend [Finite H] {M N F : Rep k H}
    (hF : Module.Free (MonoidAlgebra k H) F.ρ.asModule)
    (i : M ⟶ N) (_ : Function.Injective i.hom)
    (r : N.ρ.asModule →ₗ[k] M.ρ.asModule)
    (hr : r ∘ₗ i.hom.toLinearMap = LinearMap.id)
    (φ0 : M ⟶ F) :
    ∃ Φ : N ⟶ F, i ≫ Φ = φ0 := by
  classical
  have := Fintype.ofFinite H
  obtain ⟨P, hP⟩ := CompleteResolution.freeAvgProjection hF
  -- The underlying `k`-linear extension `Φlin`.
  let Φlin : N →ₗ[k] F :=
    ∑ h : H, (F.ρ h) ∘ₗ P ∘ₗ φ0.hom.toLinearMap ∘ₗ r ∘ₗ (N.ρ h⁻¹)
  have Φlin_apply : ∀ n : N,
      Φlin n = ∑ h : H, F.ρ h (P (φ0.hom (r (N.ρ h⁻¹ n)))) := by
    intro n
    simp only [Φlin, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
    rfl
  -- Equivariance of `Φlin` by re-indexing the sum via `h ↦ g * h`.  We state it
  -- with `n` at the carrier type of `N` so `N.ρ g n` type-checks directly.
  have equiv : ∀ (g : H) (n : N), Φlin (N.ρ g n) = F.ρ g (Φlin n) := by
    intro g n
    rw [Φlin_apply, Φlin_apply, map_sum,
      ← Equiv.sum_comp (Equiv.mulLeft g)
        (fun h : H => F.ρ h (P (φ0.hom (r (N.ρ h⁻¹ (N.ρ g n))))))]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    simp only [Equiv.coe_mulLeft]
    -- `N.ρ (g*h)⁻¹ ∘ N.ρ g = N.ρ h⁻¹` and `F.ρ (g*h) = F.ρ g ∘ F.ρ h`, proved at
    -- the level of linear maps (no element/`asModule` transparency issues).
    have hNcomp : (N.ρ (g * h)⁻¹) ∘ₗ (N.ρ g) = N.ρ h⁻¹ := by
      rw [← Module.End.mul_eq_comp, ← map_mul, show (g * h)⁻¹ * g = h⁻¹ from by group]
    have hn : N.ρ (g * h)⁻¹ (N.ρ g n) = N.ρ h⁻¹ n := by
      have := LinearMap.congr_fun hNcomp n; rwa [LinearMap.comp_apply] at this
    have hFcomp : F.ρ (g * h) = F.ρ g ∘ₗ F.ρ h := by
      rw [map_mul, Module.End.mul_eq_comp]
    rw [hn, hFcomp]
    exact LinearMap.comp_apply _ _ _
  -- Package `Φlin` as a `Rep` morphism.
  let Φhom : N.ρ.IntertwiningMap F.ρ :=
    { toLinearMap := Φlin
      isIntertwining' := fun g => LinearMap.ext fun n => equiv g n }
  refine ⟨Rep.ofHom Φhom, ?_⟩
  -- Verify `i ≫ Φ = φ0` on underlying elements.
  have key : ∀ m : M, Φlin (i.hom m) = φ0.hom m := by
    intro m
    rw [Φlin_apply]
    have step : ∀ h : H,
        F.ρ h (P (φ0.hom (r (N.ρ h⁻¹ (i.hom m)))))
          = F.ρ h (P (F.ρ h⁻¹ (φ0.hom m))) := by
      intro h
      rw [show N.ρ h⁻¹ (i.hom m) = i.hom (M.ρ h⁻¹ m) from (Rep.hom_comm_apply i h⁻¹ m).symm,
        show r (i.hom (M.ρ h⁻¹ m)) = M.ρ h⁻¹ m from LinearMap.congr_fun hr (M.ρ h⁻¹ m),
        show φ0.hom (M.ρ h⁻¹ m) = F.ρ h⁻¹ (φ0.hom m) from Rep.hom_comm_apply φ0 h⁻¹ m]
    rw [Finset.sum_congr rfl (fun h _ => step h)]
    exact hP (φ0.hom m)
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  ext m
  exact key m

/-- **Coaugmentation end of the base construction.**  There is an equivariant
map `fm1 : P₋₁ ⟶ Q₋₁` with `μ_P ≫ fm1 = φ ≫ μ_Q`, the dual seam end.  This is
an extension problem for the mono `μ_P` (`P.coaugmentation_mono`): `μ_P` is a
`k`-split mono (`coaugSplit`) into the `k[H]`-free target `Q₋₁`, so the
relative-injective coextension engine `CompleteResolution.freeCoextend` extends
`φ ≫ μ_Q : k ⟶ Q₋₁` along it. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.liftBaseCoaug [Finite H] (P Q : CompleteResolution k H)
    (φ : Rep.trivial k H k ⟶ Rep.trivial k H k) :
    ∃ fm1 : P.complex.X (-1) ⟶ Q.complex.X (-1),
      P.coaugmentation ≫ fm1 = φ ≫ Q.coaugmentation := by
  classical
  -- `k`-linear retraction of the coaugmentation mono `μ_P` (from `coaugSplit`).
  obtain ⟨r, hr1⟩ := P.coaugSplit
  -- Package it as a `k`-linear map between the underlying `asModule`s.
  let rlin : (P.complex.X (-1)).ρ.asModule →ₗ[k] (Rep.trivial k H k).ρ.asModule :=
    r.hom
  -- `μ_P` is injective (it is a mono in `Rep k H`).
  have hi_mono : Function.Injective P.coaugmentation.hom :=
    (Rep.mono_iff_injective _).mp P.coaugmentation_mono
  -- `rlin` splits `μ_P` as a `k`-linear map: `rlin ∘ μ_P = id` on the trivial
  -- module `k`.  On a carrier element `x : k` this is `hr1` extended by
  -- `k`-linearity (`x = x • 1`).
  have hcarrier : ∀ x : k, r.hom (P.coaugmentation.hom x) = x := by
    intro x
    have hx : P.coaugmentation.hom x = x • P.coaugmentation.hom (1 : k) := by
      rw [← map_smul]; congr 1; rw [smul_eq_mul, mul_one]
    rw [hx, map_smul, hr1, smul_eq_mul, mul_one]
  have := Fintype.ofFinite H
  -- The map to extend: `φ ≫ μ_Q : k ⟶ Q₋₁`, into the `k[H]`-free `Q₋₁`.
  obtain ⟨Φ, hΦ⟩ := CompleteResolution.freeCoextend (Q.free (-1)).1
    P.coaugmentation hi_mono rlin
    (by
      apply LinearMap.ext
      intro m
      exact hcarrier m)
    (φ ≫ Q.coaugmentation)
  exact ⟨Φ, hΦ⟩

theorem CompleteResolution.liftBase [Finite H] (P Q : CompleteResolution k H)
    (φ : Rep.trivial k H k ⟶ Rep.trivial k H k) :
    ∃ (f0 : P.complex.X 0 ⟶ Q.complex.X 0)
      (fm1 : P.complex.X (-1) ⟶ Q.complex.X (-1)),
      f0 ≫ Q.augmentation = P.augmentation ≫ φ ∧
        P.coaugmentation ≫ fm1 = φ ≫ Q.coaugmentation :=
  ⟨(P.liftBaseAug Q φ).choose, (P.liftBaseCoaug Q φ).choose,
    (P.liftBaseAug Q φ).choose_spec, (P.liftBaseCoaug Q φ).choose_spec⟩

/-- **Source-side structural factorization of the differential `dP_{n,n-1}`.**
Bundles the three pieces of data — derived from the `k`-linear contracting
homotopy `s^P` of `P` and the freeness of `P` — that make the assembly of
`CompleteResolution.liftStepDown` possible:

* an **image factorization** `e ≫ i = dP_{n,n-1}` with `i` a `k[H]`-mono
  (injective on `.hom`) and `e` an epi, so `im i = im dP`;
* a **`k`-linear splitting** `r` of the mono `i`
  (`r ∘ₗ i.hom.toLinearMap = id`), built from `s^P` via `e ∘ s^P` and the fact
  that `dP ∘ s^P` is the identity on `im dP` (from `dP s^P + s^P dP = 1` and
  `dP dP = 0`);
* **exactness at degree `n`**: any `z : P_n` killed by `dP_{n,n-1}` lies in
  `im dP_{n+1,n}` (again from `dP s^P + s^P dP = 1` at degree `n`). -/
structure CompleteResolution.SourceFactor (P : CompleteResolution k H) (n : ℤ) where
  /-- The image object of `dP_{n,n-1}`. -/
  M : Rep k H
  /-- The mono part of the image factorization, `im dP ↪ P_{n-1}`. -/
  i : M ⟶ P.complex.X (n - 1)
  /-- The mono `i` is injective on underlying `k[H]`-modules. -/
  hi : Function.Injective i.hom.toLinearMap
  /-- The epi part of the image factorization, `P_n ↠ im dP`. -/
  e : P.complex.X n ⟶ M
  /-- Image factorization: `e ≫ i = dP_{n,n-1}`. -/
  fac : e ≫ i = P.complex.d n (n - 1)
  /-- The epi part `e` is surjective on underlying `k[H]`-modules. -/
  esurj : Function.Surjective e.hom.toLinearMap
  /-- A `k`-linear splitting of the mono `i`. -/
  r : (P.complex.X (n - 1)).ρ.asModule →ₗ[k] M.ρ.asModule
  /-- `r` splits `i`: `r ∘ₗ i = id`. -/
  hr : r ∘ₗ i.hom.toLinearMap = LinearMap.id
  /-- Exactness at degree `n`: `ker dP_{n,n-1} ⊆ im dP_{n+1,n}`. -/
  exact : ∀ z : P.complex.X n, P.complex.d n (n - 1) z = 0 →
    ∃ w : P.complex.X (n + 1), P.complex.d (n + 1) n w = z

/-- **Construction of the source-side factorization.**  Fully proved (no
`sorry`): the image factorization is the abelian-category image of `dP`, its
`k`-linear splitting is `e ∘ s^P` (`s^P` the contracting homotopy of `P`), and
exactness is read off the homotopy identity `dP s^P + s^P dP = 1`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — relative-injectivity route
theorem CompleteResolution.sourceFactor (P : CompleteResolution k H) (n : ℤ) :
    Nonempty (P.SourceFactor n) := by
  classical
  obtain ⟨s⟩ := P.contractible
  set C := ((forget₂ (Rep k H) (ModuleCat k)).mapHomologicalComplex (ComplexShape.down ℤ)).obj
    P.complex with hCdef
  have hdC : ∀ i j : ℤ, (C.d i j).hom = (P.complex.d i j).hom.toLinearMap := fun _ _ => rfl
  have hap : ∀ {A B : Rep k H} (f : A ⟶ B) (x : A), f.hom.toLinearMap x = f x := fun _ _ => rfl
  -- General homotopy identity: `dP ∘ s = id` on cycles at every degree.
  have key : ∀ (m : ℤ) (y : C.X m), P.complex.d m (m - 1) y = 0 →
      P.complex.d (m + 1) m ((s.hom m (m + 1)) y) = y := by
    intro m y hy
    have comm := s.comm m
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel m (m - 1) by
        simp only [ComplexShape.down_Rel]; omega),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (m + 1) m by
        simp only [ComplexShape.down_Rel])] at comm
    have hcomm := congrArg ModuleCat.Hom.hom comm
    simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, ModuleCat.hom_id,
      ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_zero] at hcomm
    have hy0C : (C.d m (m - 1)).hom y = 0 := by rw [hdC]; exact hy
    have happ := LinearMap.congr_fun hcomm y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.zero_apply] at happ
    rw [hy0C, map_zero, zero_add, add_zero] at happ
    exact happ.symm
  -- The image factorization of `dP_{n,n-1}`.
  set D := P.complex.d n (n - 1) with hD
  let M := Limits.image D
  let i : M ⟶ P.complex.X (n - 1) := Limits.image.ι D
  let e : P.complex.X n ⟶ M := Limits.factorThruImage D
  have hfac : e ≫ i = D := Limits.image.fac D
  have hi : Function.Injective i.hom.toLinearMap := (Rep.mono_iff_injective i).1 inferInstance
  have esurj : Function.Surjective e.hom.toLinearMap :=
    (Rep.epi_iff_surjective e).1 inferInstance
  -- The `k`-linear splitting `r = e ∘ s`.
  let sL := (s.hom (n - 1) n).hom
  let r : (P.complex.X (n - 1)).ρ.asModule →ₗ[k] M.ρ.asModule := e.hom.toLinearMap ∘ₗ sL
  -- `dP.toLinearMap = i.toLinearMap ∘ e.toLinearMap` from the factorization.
  have hDfac : D.hom.toLinearMap = i.hom.toLinearMap ∘ₗ e.hom.toLinearMap := by
    rw [← Rep.hom_comp_toLinearMap, hfac]
  -- `i ∘ r = D ∘ s` as `k`-linear maps.
  have hir : ∀ x, i.hom.toLinearMap (r x) = D.hom.toLinearMap (sL x) := fun x => by
    change i.hom.toLinearMap (e.hom.toLinearMap (sL x)) = D.hom.toLinearMap (sL x)
    rw [hDfac, LinearMap.comp_apply]
  refine ⟨{
    M := M, i := i, hi := hi, e := e, fac := hfac, esurj := esurj, r := r
    hr := ?_
    exact := ?_ }⟩
  · -- `r ∘ i = id`.
    refine LinearMap.ext fun m => hi ?_
    -- `i m` lies in `im dP`, hence is killed by the next differential.
    have hcyc : P.complex.d (n - 1) (n - 1 - 1) (i.hom.toLinearMap m) = 0 := by
      obtain ⟨y, hy⟩ := esurj m
      have h1 : i.hom.toLinearMap m = D y := by
        rw [← hy, ← LinearMap.comp_apply, ← hDfac, hap]
      rw [h1, hD, ← Rep.comp_apply, HomologicalComplex.d_comp_d]
      simp
    have hk := key (n - 1) (i.hom.toLinearMap m) hcyc
    rw [show n - 1 + 1 = n from by ring] at hk
    -- Goal: `i (r (i m)) = i m`.
    exact (hir _).trans ((hap _ _).trans hk)
  · -- Exactness at degree `n`.
    intro z hz
    exact ⟨(s.hom n (n + 1)) z, key n z hz⟩

/-- **Dual degreewise-lifting engine (downward recursion into the negative
tail).**  This is the genuine dual of `CompleteResolution.liftStep`: it
propagates the comparison chain map *downward*, building the map one rung below
from the maps at the current and next-higher rungs.

Given two complete `k[H]`-resolutions `P`, `Q`, a degree `n`, and a *partial
chain map* at the rung `(n+1, n)` — i.e. `k[H]`-maps `fn : P_n ⟶ Q_n` and
`fn1 : P_{n+1} ⟶ Q_{n+1}` making the square
`d^P_{n+1,n} ≫ fn = fn1 ≫ d^Q_{n+1,n}` commute — there is a `k[H]`-map
`f' : P_{n-1} ⟶ Q_{n-1}` extending the chain-map property one rung lower:
`d^P_{n,n-1} ≫ f' = fn ≫ d^Q_{n,n-1}`.

Whereas `liftStep` lifts a map *out of* a free **source** `P_n` (relative
*projectivity* of the free source + acyclicity of the target), `liftStepDown`
extends a map *into* a free **target** `Q_{n-1}` (relative *injectivity* of the
free target).  The square forces `f'` on the `k`-split submodule
`im d^P_{n,n-1} ⊆ P_{n-1}` to equal the well-defined `k[H]`-map
`φ0 : im d^P → Q_{n-1}`, `d^P z ↦ (fn ≫ d^Q) z` — well-defined precisely by the
partial-chain-map square one rung above (which kills `im d^P_{n+1,n} = ker d^P`)
— and this `φ0` is extended along the `k`-split mono `im d^P ↪ P_{n-1}` by the
relative-injective coextension engine `CompleteResolution.freeCoextend` (freeness
of `Q_{n-1}` from `Q.free`).  This is the Cartan–Eilenberg / Brown fundamental
lemma run in the *decreasing* direction; the naive `s^P`-section basis formula
of `liftStep` provably fails here (see the task notes).

Together with `liftStep` (rungs `n ≥ 1`) and `liftBase` (the seam anchors
`f 0`, `f (-1)`), this discharges the commuting square for every rung `(n, n-1)`
with `n ≤ -1` in the assembly of `CompleteResolution.lift`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — relative-injectivity route
theorem CompleteResolution.liftStepDown [Finite H] (P Q : CompleteResolution k H) (n : ℤ)
    (fn : P.complex.X n ⟶ Q.complex.X n)
    (fn1 : P.complex.X (n + 1) ⟶ Q.complex.X (n + 1))
    (hsq : P.complex.d (n + 1) n ≫ fn = fn1 ≫ Q.complex.d (n + 1) n) :
    ∃ f' : P.complex.X (n - 1) ⟶ Q.complex.X (n - 1),
      P.complex.d n (n - 1) ≫ f' = fn ≫ Q.complex.d n (n - 1) := by
  classical
  -- Source-side image factorization `dP_{n,n-1} = e ≫ i` with `i` a `k`-split
  -- `k[H]`-mono, plus exactness `ker dP_{n,n-1} ⊆ im dP_{n+1,n}`.
  obtain ⟨sf⟩ := P.sourceFactor n
  have : Epi sf.e := (Rep.epi_iff_surjective sf.e).2 sf.esurj
  -- Step 2: `fn ≫ dQ` kills `ker sf.e = ker dP_{n,n-1}`, so it factors through
  -- the epi `sf.e` to give `φ0 : M ⟶ Q_(n-1)` with `sf.e ≫ φ0 = fn ≫ dQ`.
  have hg : Limits.kernel.ι sf.e ≫ (fn ≫ Q.complex.d n (n - 1)) = 0 := by
    ext a
    -- `z := (kernel.ι) a` lies in `ker sf.e`, hence in `ker dP_{n,n-1}`.
    set z := (Limits.kernel.ι sf.e) a with hz
    have hez : sf.e z = 0 := by
      have := Rep.comp_apply (Limits.kernel.ι sf.e) sf.e a
      rw [Limits.kernel.condition sf.e] at this
      simp [hz]
    have hDz : P.complex.d n (n - 1) z = 0 := by
      have := Rep.comp_apply sf.e sf.i z
      rw [sf.fac] at this
      rw [this, hez, map_zero]
    -- Exactness: `z = dP_{n+1,n} w`.
    obtain ⟨w, hw⟩ := sf.exact z hDz
    -- `fn z = dQ_{n+1,n} (fn1 w)` by the square one rung above.
    have hsqw : (P.complex.d (n + 1) n ≫ fn) w = (fn1 ≫ Q.complex.d (n + 1) n) w :=
      congr($hsq w)
    rw [Rep.comp_apply, Rep.comp_apply, hw] at hsqw
    -- Compute `(fn ≫ dQ) z = dQ_{n,n-1} (fn z) = 0` via `dQ ≫ dQ = 0`.
    have hdd := Rep.comp_apply (Q.complex.d (n + 1) n) (Q.complex.d n (n - 1)) (fn1 w)
    rw [HomologicalComplex.d_comp_d Q.complex (n + 1) n (n - 1)] at hdd
    change Q.complex.d n (n - 1) (fn z) = 0
    rw [hsqw, ← hdd]
    simp
  let φ0 : sf.M ⟶ Q.complex.X (n - 1) :=
    Abelian.epiDesc sf.e (fn ≫ Q.complex.d n (n - 1)) hg
  have hφ0 : sf.e ≫ φ0 = fn ≫ Q.complex.d n (n - 1) :=
    Abelian.comp_epiDesc sf.e (fn ≫ Q.complex.d n (n - 1)) hg
  -- Step 3: coextend `φ0` along the `k`-split mono `sf.i` into the free target
  -- `Q_(n-1)` via the relative-injectivity engine.
  obtain ⟨Φ, hΦ⟩ := CompleteResolution.freeCoextend (Q.free (n - 1)).1 sf.i sf.hi sf.r sf.hr φ0
  -- Step 4: `f' := Φ` works: `dP ≫ Φ = e ≫ i ≫ Φ = e ≫ φ0 = fn ≫ dQ`.
  refine ⟨Φ, ?_⟩
  rw [← sf.fac, Category.assoc, hΦ, hφ0]

/-- **Dual per-degree lifting engine** (co-resolution / left-composition
direction).  Given a complete `k[H]`-resolution `P`, a target representation `T`
whose underlying `k[H]`-module is **free**, and a `k[H]`-linear cocycle-valued
map `g : Pₙ ⟶ T` (i.e. `∂ ≫ g = 0` on the incoming differential), the map `g`
extends along the outgoing `P`-differential: there is a `k[H]`-linear
`s : P_{n-1} ⟶ T` with `∂ ≫ s = g`.

This is the mirror of `CompleteResolution.liftStep`, solving the
*left*-composition problem `P.d n (n-1) ≫ s = g` that the descending
negative-range null-homotopy recursion (`nullHomotopyNeg`) needs.  It is the
assertion that the `Hom`-complex `Hom_{k[H]}(P•, T)` is exact at degree `n`.

**The freeness hypothesis `hT` on `T` is load-bearing and cannot be dropped.**
For an *arbitrary* target `T`, exactness of `Hom_{k[H]}(P•, T)` for every `T`
would force `P•` to be `k[H]`-split (contractible over `k[H]`), which a complete
resolution is *not* — it is only `k`-split.  Concretely, taking `T = k` trivial
recovers Tate cohomology `Ĥⁿ(H, k)`, which is nonzero in general (e.g.
`Ĥ⁰(ℤ/2, ℤ) = ℤ/2`), so the naive `liftStepDual` with unrestricted `T` is
**false**.  The correct hypothesis is that `T` be `k[H]`-free (as in the
application, where `T = Q.complex.X m` is a term of another complete
resolution).

**Proof (Frobenius / relative-injectivity substrate).**  The needed
self-injectivity substrate for the finite group algebra `k[H]` is already
available in this file as `CompleteResolution.freeCoextend`: a `k[H]`-free
module is relatively injective for `k`-split monomorphisms (the classical fact
that a free `k[H]`-module is coinduced for finite `H`, `k[H] ≅ Hom_k(k[H], k)`
as bimodules — no `1/|H|`), together with the source-side image factorization
`CompleteResolution.sourceFactor`.  Concretely: factor `dP_{n,n-1} = e ≫ i`
with `i` a `k`-split `k[H]`-mono and `e` an epi (`sourceFactor`); the cocycle
`g` kills `ker e = ker dP_{n,n-1} = im dP_{n+1,n}` (exactness from `sourceFactor`
together with `hg`), so it factors as `g = e ≫ φ0` through the epi; finally
coextend `φ0` along the `k`-split mono `i` into the free target `T` via
`freeCoextend`, giving `s` with `dP ≫ s = e ≫ i ≫ s = e ≫ φ0 = g`.  This is
the same Cartan–Eilenberg / Brown machinery used by `liftStepDown`, run with the
general free target `T` in place of `Q_{n-1}`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.liftStepDual [Finite H] (P : CompleteResolution k H) (T : Rep k H)
    (hT : Module.Free (MonoidAlgebra k H) T.ρ.asModule) (n : ℤ)
    (g : P.complex.X n ⟶ T) (hg : P.complex.d (n + 1) n ≫ g = 0) :
    ∃ s : P.complex.X (n - 1) ⟶ T, P.complex.d n (n - 1) ≫ s = g := by
  classical
  -- Source-side image factorization `dP_{n,n-1} = e ≫ i` with `i` a `k`-split
  -- `k[H]`-mono, plus exactness `ker dP_{n,n-1} ⊆ im dP_{n+1,n}`.
  obtain ⟨sf⟩ := P.sourceFactor n
  have : Epi sf.e := (Rep.epi_iff_surjective sf.e).2 sf.esurj
  -- The cocycle `g` kills `ker sf.e = ker dP_{n,n-1}`, so it factors through the
  -- epi `sf.e` to give `φ0 : M ⟶ T` with `sf.e ≫ φ0 = g`.
  have hk : Limits.kernel.ι sf.e ≫ g = 0 := by
    ext a
    set z := (Limits.kernel.ι sf.e) a with hz
    have hez : sf.e z = 0 := by
      have := Rep.comp_apply (Limits.kernel.ι sf.e) sf.e a
      rw [Limits.kernel.condition sf.e] at this
      simp [hz]
    have hDz : P.complex.d n (n - 1) z = 0 := by
      have := Rep.comp_apply sf.e sf.i z
      rw [sf.fac] at this
      rw [this, hez, map_zero]
    obtain ⟨w, hw⟩ := sf.exact z hDz
    have hcomp := Rep.comp_apply (P.complex.d (n + 1) n) g w
    rw [hg] at hcomp
    -- `g z = g (dP_{n+1,n} w) = (dP_{n+1,n} ≫ g) w = 0`.
    change g z = 0
    rw [← hw, ← hcomp]
    simp
  let φ0 : sf.M ⟶ T := Abelian.epiDesc sf.e g hk
  have hφ0 : sf.e ≫ φ0 = g := Abelian.comp_epiDesc sf.e g hk
  -- Coextend `φ0` along the `k`-split mono `sf.i` into the free target `T`.
  obtain ⟨s, hs⟩ := CompleteResolution.freeCoextend hT sf.i sf.hi sf.r sf.hr φ0
  refine ⟨s, ?_⟩
  rw [← sf.fac, Category.assoc, hs, hφ0]

/-- **Negative half of the null-homotopy.**  Given a chain map `h` covering the
zero augmentation, there is a full degreewise family `hom : ∀ i j, Pᵢ ⟶ Qⱼ`
supported on the homotopy diagonal (`hom i j = 0` unless `j = i + 1`) satisfying
the null-homotopy relation `h.f n = dNext n hom + prevD n hom` in every negative
degree `n ≤ -1`.

This is the dual (co-resolution) recursion, built downward from the norm seam
`Q.d 0 (-1) = augmentation ≫ coaugmentation` using the `k`-split contracting
homotopy of `Q`.  Its seam value `hom (-1) 0` is the one fed to
`nullHomotopyPos` when the two halves are glued. -/
private theorem CompleteResolution.nullHomotopyNeg [Finite H] (P Q : CompleteResolution k H)
    (h : P.complex ⟶ Q.complex)
    (_hh : P.Covers Q (0 : Rep.trivial k H k ⟶ Rep.trivial k H k) h) :
    ∃ hom : ∀ i j : ℤ, P.complex.X i ⟶ Q.complex.X j,
      (∀ i j : ℤ, ¬ (ComplexShape.down ℤ).Rel j i → hom i j = 0) ∧
        ∀ n : ℤ, n ≤ -1 → h.f n = dNext n hom + prevD n hom := by
  classical
  -- Descending co-resolution recursion from the norm seam, indexed by
  -- `Int.negSucc m = -(m+1)` so that `negSucc (m+1) + 1 = negSucc m` and
  -- `negSucc (m+1) = negSucc m - 1` hold *definitionally* (no `eqToHom` casts in
  -- the recursion, as for `liftDown`).  `S m` carries the diagonal slot values
  -- `up_m : P_{negSucc m} ⟶ Q_{negSucc m + 1}` (the seam-side value, known from
  -- the previous step) and `low_m : P_{negSucc m - 1} ⟶ Q_{negSucc m}` (the new
  -- frontier value, produced by `liftStepDual`), together with the null-homotopy
  -- relation at degree `negSucc m`.
  -- Base seam datum (frontier `-1`): seam value `up_0 = 0`, and the base cycle
  -- `h.f (-1)` is a cocycle after `∂` by the coaugmentation square.
  have hcoc0 : P.complex.d (Int.negSucc 0 + 1) (Int.negSucc 0) ≫
      (h.f (Int.negSucc 0)
        - (0 : P.complex.X (Int.negSucc 0) ⟶ Q.complex.X (Int.negSucc 0 + 1))
          ≫ Q.complex.d (Int.negSucc 0 + 1) (Int.negSucc 0)) = 0 := by
    change P.complex.d 0 (-1) ≫
        (h.f (-1) - (0 : P.complex.X (-1) ⟶ Q.complex.X 0) ≫ Q.complex.d 0 (-1)) = 0
    rw [Limits.zero_comp, sub_zero, ← h.comm 0 (-1), Q.seam, ← Category.assoc, _hh.1]
    simp
  have base0 := P.liftStepDual (Q.complex.X (Int.negSucc 0)) (Q.free (Int.negSucc 0)).1
    (Int.negSucc 0)
    (h.f (Int.negSucc 0)
      - (0 : P.complex.X (Int.negSucc 0) ⟶ Q.complex.X (Int.negSucc 0 + 1))
        ≫ Q.complex.d (Int.negSucc 0 + 1) (Int.negSucc 0)) hcoc0
  let S : ∀ m : ℕ,
      { p : (P.complex.X (Int.negSucc m) ⟶ Q.complex.X (Int.negSucc m + 1)) ×
            (P.complex.X (Int.negSucc m - 1) ⟶ Q.complex.X (Int.negSucc m)) //
          P.complex.d (Int.negSucc m) (Int.negSucc m - 1) ≫ p.2
            = h.f (Int.negSucc m)
              - p.1 ≫ Q.complex.d (Int.negSucc m + 1) (Int.negSucc m) } := fun m =>
    Nat.rec
      (motive := fun m =>
        { p : (P.complex.X (Int.negSucc m) ⟶ Q.complex.X (Int.negSucc m + 1)) ×
              (P.complex.X (Int.negSucc m - 1) ⟶ Q.complex.X (Int.negSucc m)) //
            P.complex.d (Int.negSucc m) (Int.negSucc m - 1) ≫ p.2
              = h.f (Int.negSucc m)
                - p.1 ≫ Q.complex.d (Int.negSucc m + 1) (Int.negSucc m) })
      ⟨(0, base0.choose), base0.choose_spec⟩
      (fun m prev =>
        -- Step `m → m+1`.  New seam value `up_{m+1} = low_m = prev.1.2`; new
        -- frontier value from `liftStepDual` at `negSucc (m+1)` (free target
        -- `Q_{negSucc (m+1)}`).  The cocycle hypothesis is the invariant carried
        -- by `prev.2` (the previous step's null-homotopy relation).
        let up_new : P.complex.X (Int.negSucc (m + 1))
            ⟶ Q.complex.X (Int.negSucc (m + 1) + 1) := prev.val.2
        let ls := P.liftStepDual (Q.complex.X (Int.negSucc (m + 1)))
            (Q.free (Int.negSucc (m + 1))).1 (Int.negSucc (m + 1))
            (h.f (Int.negSucc (m + 1))
              - up_new ≫ Q.complex.d (Int.negSucc (m + 1) + 1) (Int.negSucc (m + 1)))
            (by
              change P.complex.d (Int.negSucc m) (Int.negSucc m - 1) ≫
                  (h.f (Int.negSucc m - 1)
                    - prev.val.2 ≫ Q.complex.d (Int.negSucc m) (Int.negSucc m - 1)) = 0
              rw [Preadditive.comp_sub, ← h.comm (Int.negSucc m) (Int.negSucc m - 1),
                ← Category.assoc, prev.property, Preadditive.sub_comp, Category.assoc,
                Q.complex.d_comp_d, Limits.comp_zero, sub_zero, sub_self])
        ⟨(up_new, ls.choose), ls.choose_spec⟩)
      m
  -- Assemble the degreewise family on the homotopy diagonal `j = i + 1`, for
  -- `i ≤ -1`; everything else is `0`.
  let hom : ∀ i j : ℤ, P.complex.X i ⟶ Q.complex.X j := fun i j =>
    if hj : j = i + 1 then
      if hi : i ≤ -1 then
        eqToHom (congrArg P.complex.X (show i = Int.negSucc ((-1 - i).toNat) from by
            rw [Int.negSucc_eq, Int.toNat_of_nonneg (sub_nonneg.mpr hi)]; ring)) ≫
          (S (-1 - i).toNat).val.1 ≫
          eqToHom (congrArg Q.complex.X (show Int.negSucc ((-1 - i).toNat) + 1 = j from by
            rw [hj, Int.negSucc_eq, Int.toNat_of_nonneg (sub_nonneg.mpr hi)]; ring))
      else 0
    else 0
  -- Off-diagonal vanishing.
  have hzero : ∀ i j : ℤ, ¬ (ComplexShape.down ℤ).Rel j i → hom i j = 0 := by
    intro i j hij
    rw [ComplexShape.down_Rel] at hij
    dsimp only [hom]
    rw [dite_eq_right (fun hj => hij hj.symm)]
  -- `prevD` slot: the seam-side value `up_m`.
  have hd : ∀ m : ℕ, hom (Int.negSucc m) (Int.negSucc m + 1) = (S m).val.1 := by
    intro m
    have hm : ((-1 : ℤ) - Int.negSucc m).toNat = m := by
      rw [show (-1 : ℤ) - Int.negSucc m = (m : ℤ) from by rw [Int.negSucc_eq]; ring]
      exact Int.toNat_natCast m
    dsimp only [hom]
    rw [dite_eq_left rfl, dite_eq_left (show Int.negSucc m ≤ -1 from by omega)]
    apply eq_of_heq
    refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
    rw [hm]
  -- `dNext` slot: the new frontier value `low_m`, identified across the recursion
  -- step with `up_{m+1} = (S (m+1)).1.1` (definitional, no `heq` needed).
  have hp : ∀ m : ℕ, hom (Int.negSucc m - 1) (Int.negSucc m) = (S m).val.2 := by
    intro m
    have hm' : ((-1 : ℤ) - (Int.negSucc m - 1)).toNat = m + 1 := by
      rw [show (-1 : ℤ) - (Int.negSucc m - 1) = ((m + 1 : ℕ) : ℤ) from by
        rw [Int.negSucc_eq]; push_cast; ring]
      exact Int.toNat_natCast (m + 1)
    dsimp only [hom]
    rw [dite_eq_left (show Int.negSucc m = Int.negSucc m - 1 + 1 from by ring),
      dite_eq_left (show Int.negSucc m - 1 ≤ -1 from by omega)]
    apply eq_of_heq
    refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
    rw [hm']
  -- The null-homotopy relation on the negative range.
  refine ⟨hom, hzero, ?_⟩
  intro n _hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, Int.negSucc m = n :=
    ⟨(-1 - n).toNat, by rw [Int.negSucc_eq, Int.toNat_of_nonneg (by omega)]; ring⟩
  have r1 : (ComplexShape.down ℤ).Rel (Int.negSucc m) (Int.negSucc m - 1) := by
    simp only [ComplexShape.down_Rel]; ring
  have r2 : (ComplexShape.down ℤ).Rel (Int.negSucc m + 1) (Int.negSucc m) := by
    simp only [ComplexShape.down_Rel]
  rw [dNext_eq hom r1, prevD_eq hom r2, hp m, hd m, (S m).property]
  abel

/-- **Null-homotopy of a chain map covering the zero augmentation.**  A chain
map `h : P.complex ⟶ Q.complex` between complete `k[H]`-resolutions that covers
the *zero* augmentation map `0 : k ⟶ k` is `k[H]`-linearly null-homotopic.
Assembled from `nullHomotopyPos` (degrees `≥ 0`) and `nullHomotopyNeg`
(degrees `≤ -1`), glued across the norm seam. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.nullHomotopyOfCoversZero [Finite H] (P Q : CompleteResolution k H)
    (h : P.complex ⟶ Q.complex)
    (hh : P.Covers Q (0 : Rep.trivial k H k ⟶ Rep.trivial k H k) h) :
    Nonempty (Homotopy h 0) := by
  -- Build the two halves and glue them across the norm seam.  The negative half
  -- fixes the seam value `homN (-1) 0`, which seeds the non-negative half so the
  -- two families agree at the boundary `n = 0`.
  obtain ⟨homN, hzN, hcommN⟩ := P.nullHomotopyNeg Q h hh
  -- The seam value `homN (-1) 0` is a `Q`-cycle after the seam differential: this
  -- is forced by the negative homotopy relation at `n = -1`, together with
  -- `d ∘ d = 0`, chain-map naturality of `h`, and the covering/seam data.
  have hsm1cyc :
      P.complex.d 0 (-1) ≫ homN (-1) 0 ≫ Q.complex.d 0 (-1) = 0 := by
    have r1' : (ComplexShape.down ℤ).Rel (-1) (-2) := by
      simp only [ComplexShape.down_Rel]; omega
    have r2' : (ComplexShape.down ℤ).Rel 0 (-1) := by
      simp only [ComplexShape.down_Rel]; omega
    have hN := hcommN (-1) (by omega)
    rw [dNext_eq homN r1', prevD_eq homN r2'] at hN
    have heq : homN (-1) 0 ≫ Q.complex.d 0 (-1)
        = h.f (-1) - P.complex.d (-1) (-2) ≫ homN (-2) (-1) := by
      rw [hN]; abel
    have t1 : h.f 0 ≫ Q.complex.d 0 (-1) = 0 := by
      rw [Q.seam, ← Category.assoc, hh.1]; simp
    have t2 : P.complex.d 0 (-1)
        ≫ (P.complex.d (-1) (-2) ≫ homN (-2) (-1)) = 0 := by
      rw [← Category.assoc, HomologicalComplex.d_comp_d]; simp
    rw [heq, Preadditive.comp_sub, (h.comm 0 (-1)).symm, t1, t2, sub_zero]
  obtain ⟨homP, hzP, hsm1, hcommP⟩ :=
    P.nullHomotopyPos Q h hh (homN (-1) 0) hsm1cyc
  -- Glue: use the non-negative family in degrees `i ≥ 0` and the negative family
  -- in degrees `i < 0`.
  let Hom : ∀ i j : ℤ, P.complex.X i ⟶ Q.complex.X j :=
    fun i j => if 0 ≤ i then homP i j else homN i j
  -- Rewriting lemmas for the two seam-adjacent slots used by `dNext`/`prevD`.
  have hHomP : ∀ i j : ℤ, 0 ≤ i → Hom i j = homP i j := by
    intro i j hi; simp only [Hom, ite_eq_left hi]
  have hHomN : ∀ i j : ℤ, ¬ 0 ≤ i → Hom i j = homN i j := by
    intro i j hi; simp only [Hom, ite_eq_right hi]
  refine ⟨{ hom := Hom, zero := ?_, comm := ?_ }⟩
  · -- Off-diagonal vanishing, inherited from each half.
    intro i j hij
    by_cases hi : 0 ≤ i
    · rw [hHomP i j hi]; exact hzP i j hij
    · rw [hHomN i j hi]; exact hzN i j hij
  · -- The homotopy relation, by cases on the degree relative to the seam.
    intro n
    have r1 : (ComplexShape.down ℤ).Rel n (n - 1) := by
      simp only [ComplexShape.down_Rel]; omega
    have r2 : (ComplexShape.down ℤ).Rel (n + 1) n := by
      simp only [ComplexShape.down_Rel]
    simp only [HomologicalComplex.zero_f, add_zero]
    rw [dNext_eq Hom r1, prevD_eq Hom r2]
    by_cases hn : 0 ≤ n
    · -- Non-negative range: both seam slots come from the positive family (the
      -- `n = 0` case uses the seam agreement `homP (-1) 0 = homN (-1) 0`).
      have hseam : Hom (n - 1) n = homP (n - 1) n := by
        by_cases hn1 : 0 ≤ n - 1
        · exact hHomP _ _ hn1
        · have hn0 : n = 0 := by omega
          subst hn0
          rw [hHomN _ _ hn1]; exact hsm1.symm
      have htop : Hom n (n + 1) = homP n (n + 1) := hHomP _ _ hn
      have eP := hcommP n hn
      rw [dNext_eq homP r1, prevD_eq homP r2] at eP
      rw [hseam, htop]; exact eP
    · -- Negative range: both seam slots come from the negative family.
      have hn1 : ¬ 0 ≤ n - 1 := by omega
      have hN := hcommN n (by omega)
      rw [dNext_eq homN r1, prevD_eq homN r2] at hN
      rw [hHomN _ _ hn1, hHomN _ _ hn]; exact hN

/-- **Comparison theorem, uniqueness up to homotopy.**  Any two chain maps
`f, g : P.complex ⟶ Q.complex` covering the same augmentation map `φ` are
`k[H]`-linearly chain-homotopic.

Two-sided analogue of `ProjectiveResolution.liftHomotopy`.  The reduction is
standard: the difference `f - g` covers the zero augmentation map, so it is
null-homotopic (`CompleteResolution.nullHomotopyOfCoversZero`), and
`Homotopy.equivSubZero` transports `Homotopy (f - g) 0` to `Homotopy f g`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.liftHomotopy [Finite H] (P Q : CompleteResolution k H)
    (φ : Rep.trivial k H k ⟶ Rep.trivial k H k) (f g : P.complex ⟶ Q.complex)
    (hf : P.Covers Q φ f) (hg : P.Covers Q φ g) :
    Nonempty (Homotopy f g) := by
  -- `f - g` covers the zero augmentation map, degreewise by subtracting the
  -- two augmentation/coaugmentation squares.
  have hz : P.Covers Q (0 : Rep.trivial k H k ⟶ Rep.trivial k H k) (f - g) := by
    refine ⟨?_, ?_⟩
    · rw [HomologicalComplex.sub_f_apply, Preadditive.sub_comp, hf.1, hg.1]
      simp
    · rw [HomologicalComplex.sub_f_apply, Preadditive.comp_sub, hf.2, hg.2]
      simp
  obtain ⟨H0⟩ := P.nullHomotopyOfCoversZero Q (f - g) hz
  exact ⟨Homotopy.equivSubZero.symm H0⟩

/-- **Upward degreewise-lifting engine, chain-map form.**  Given a degreewise
comparison map `a : P_i ⟶ Q_i` and the map `b : P_{i-1} ⟶ Q_{i-1}` one rung
below together with the commuting square `a ≫ ∂^Q = ∂^P ≫ b`, there is a map
`c : P_{i+1} ⟶ Q_{i+1}` one rung above with `c ≫ ∂^Q = ∂^P ≫ a`.

This is the `(i+1, i)`-form repackaging of `CompleteResolution.liftStep`: it
feeds `g := ∂^P_{i+1,i} ≫ a` (a `Q`-cycle by the square plus `∂∂ = 0`) into
`liftStep` at `n = i+1`, using freeness of `P_{i+1}` and acyclicity of `Q`.  It
is the propagation step used by the non-negative half of the assembly of
`CompleteResolution.lift`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.liftStepUp (P Q : CompleteResolution k H) (i : ℤ)
    (a : P.complex.X i ⟶ Q.complex.X i) (b : P.complex.X (i - 1) ⟶ Q.complex.X (i - 1))
    (sq : a ≫ Q.complex.d i (i - 1) = P.complex.d i (i - 1) ≫ b) :
    ∃ c : P.complex.X (i + 1) ⟶ Q.complex.X (i + 1),
      c ≫ Q.complex.d (i + 1) i = P.complex.d (i + 1) i ≫ a := by
  have e1 : (i + 1) - 1 = i := by ring
  have e3 : i - 1 = (i + 1) - 2 := by ring
  -- The cycle to be lifted, bridged into degree `(i+1)-1`.
  set g : P.complex.X (i + 1) ⟶ Q.complex.X ((i + 1) - 1) :=
    P.complex.d (i + 1) i ≫ a ≫ (Q.complex.XIsoOfEq e1).inv with hg_def
  have hg : g ≫ Q.complex.d ((i + 1) - 1) ((i + 1) - 2) = 0 := by
    rw [hg_def]
    simp only [Category.assoc, Q.complex.XIsoOfEq_inv_comp_d e1]
    rw [← Q.complex.d_comp_XIsoOfEq_hom e3, ← Category.assoc a, sq]
    rw [Category.assoc, ← Category.assoc (P.complex.d (i + 1) i), P.complex.d_comp_d]
    simp
  obtain ⟨h, hh⟩ := Q.liftStep (P.complex.X (i + 1)) (P.free (i + 1)).1 (i + 1) g hg
  refine ⟨h, ?_⟩
  calc h ≫ Q.complex.d (i + 1) i
      = h ≫ Q.complex.d (i + 1) ((i + 1) - 1) ≫ (Q.complex.XIsoOfEq e1).hom := by
        rw [Q.complex.d_comp_XIsoOfEq_hom e1]
    _ = g ≫ (Q.complex.XIsoOfEq e1).hom := by rw [← Category.assoc, hh]
    _ = P.complex.d (i + 1) i ≫ a := by
        rw [hg_def, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Non-negative half of the comparison chain-map family, together with the
commuting square with the rung below, built upward from the seam anchors by
`liftStepUp`. -/
private noncomputable def CompleteResolution.liftUp (P Q : CompleteResolution k H)
    (f0 : P.complex.X 0 ⟶ Q.complex.X 0) (fm1 : P.complex.X (-1) ⟶ Q.complex.X (-1))
    (hseam0 : f0 ≫ Q.complex.d 0 (-1) = P.complex.d 0 (-1) ≫ fm1) :
    ∀ m : ℕ, Σ' (a : P.complex.X (Int.ofNat m) ⟶ Q.complex.X (Int.ofNat m))
                (_b : P.complex.X (Int.ofNat m - 1) ⟶ Q.complex.X (Int.ofNat m - 1)),
      a ≫ Q.complex.d (Int.ofNat m) (Int.ofNat m - 1)
        = P.complex.d (Int.ofNat m) (Int.ofNat m - 1) ≫ _b :=
  fun m => Nat.rec ⟨f0, fm1, hseam0⟩
    (fun m prev =>
      ⟨(P.liftStepUp Q (Int.ofNat m) prev.1 prev.2.1 prev.2.2).choose,
        (P.complex.XIsoOfEq (show Int.ofNat m + 1 - 1 = Int.ofNat m by ring)).hom ≫
          prev.1 ≫
          (Q.complex.XIsoOfEq (show Int.ofNat m + 1 - 1 = Int.ofNat m by ring)).inv,
        by
          have e : Int.ofNat m + 1 - 1 = Int.ofNat m := by ring
          have hcs' :
              (P.liftStepUp Q (Int.ofNat m) prev.1 prev.2.1 prev.2.2).choose ≫
                  Q.complex.d (Int.ofNat m + 1) (Int.ofNat m) =
                P.complex.d (Int.ofNat m + 1) (Int.ofNat m) ≫ prev.1 :=
            (P.liftStepUp Q (Int.ofNat m) prev.1 prev.2.1 prev.2.2).choose_spec
          calc (P.liftStepUp Q (Int.ofNat m) prev.1 prev.2.1 prev.2.2).choose ≫
                Q.complex.d (Int.ofNat m + 1) (Int.ofNat m + 1 - 1)
              = ((P.liftStepUp Q (Int.ofNat m) prev.1 prev.2.1 prev.2.2).choose ≫
                  Q.complex.d (Int.ofNat m + 1) (Int.ofNat m)) ≫
                    (Q.complex.XIsoOfEq e).inv := by
                rw [Category.assoc, Q.complex.d_comp_XIsoOfEq_inv e]
            _ = (P.complex.d (Int.ofNat m + 1) (Int.ofNat m) ≫ prev.1) ≫
                  (Q.complex.XIsoOfEq e).inv := by rw [hcs']
            _ = P.complex.d (Int.ofNat m + 1) (Int.ofNat m + 1 - 1) ≫
                  (P.complex.XIsoOfEq e).hom ≫ prev.1 ≫ (Q.complex.XIsoOfEq e).inv := by
                rw [P.complex.d_comp_XIsoOfEq_hom_assoc e, ← Category.assoc]⟩)
    m

/-- Negative half of the comparison chain-map family, together with the
commuting square with the rung above, built downward from the seam anchors by
`liftStepDown`. -/
private noncomputable def CompleteResolution.liftDown [Finite H] (P Q : CompleteResolution k H)
    (f0 : P.complex.X 0 ⟶ Q.complex.X 0) (fm1 : P.complex.X (-1) ⟶ Q.complex.X (-1))
    (hseam0 : f0 ≫ Q.complex.d 0 (-1) = P.complex.d 0 (-1) ≫ fm1) :
    ∀ m : ℕ, Σ' (a : P.complex.X (Int.negSucc m) ⟶ Q.complex.X (Int.negSucc m))
                (_u : P.complex.X (Int.negSucc m + 1) ⟶ Q.complex.X (Int.negSucc m + 1)),
      P.complex.d (Int.negSucc m + 1) (Int.negSucc m) ≫ a
        = _u ≫ Q.complex.d (Int.negSucc m + 1) (Int.negSucc m) :=
  fun m => Nat.rec ⟨fm1, f0, hseam0.symm⟩
    (fun m prev =>
      ⟨(P.liftStepDown Q (Int.negSucc m) prev.1 prev.2.1 prev.2.2).choose, prev.1,
        (P.liftStepDown Q (Int.negSucc m) prev.1 prev.2.1 prev.2.2).choose_spec⟩)
    m

/-- `liftUp` at degree `0` is the seam anchor `f0`. -/
private theorem CompleteResolution.liftUp_zero_fst (P Q : CompleteResolution k H)
    (f0 : P.complex.X 0 ⟶ Q.complex.X 0) (fm1 : P.complex.X (-1) ⟶ Q.complex.X (-1))
    (hseam0 : f0 ≫ Q.complex.d 0 (-1) = P.complex.d 0 (-1) ≫ fm1) :
    (P.liftUp Q f0 fm1 hseam0 0).1 = f0 := by
  rw [CompleteResolution.liftUp]
  rfl

/-- `liftUp` one rung up is the `liftStepUp` choice on the rung below. -/
private theorem CompleteResolution.liftUp_succ_fst (P Q : CompleteResolution k H)
    (f0 : P.complex.X 0 ⟶ Q.complex.X 0) (fm1 : P.complex.X (-1) ⟶ Q.complex.X (-1))
    (hseam0 : f0 ≫ Q.complex.d 0 (-1) = P.complex.d 0 (-1) ≫ fm1) (m : ℕ) :
    (P.liftUp Q f0 fm1 hseam0 (m + 1)).1 =
      (P.liftStepUp Q (Int.ofNat m) (P.liftUp Q f0 fm1 hseam0 m).1
        (P.liftUp Q f0 fm1 hseam0 m).2.1 (P.liftUp Q f0 fm1 hseam0 m).2.2).choose := by
  -- the equation lemma rewrites one application at a time: once per side
  rw [CompleteResolution.liftUp, CompleteResolution.liftUp]

/-- `liftDown` at its base is the seam pair `(fm1, f0)`. -/
private theorem CompleteResolution.liftDown_zero [Finite H] (P Q : CompleteResolution k H)
    (f0 : P.complex.X 0 ⟶ Q.complex.X 0) (fm1 : P.complex.X (-1) ⟶ Q.complex.X (-1))
    (hseam0 : f0 ≫ Q.complex.d 0 (-1) = P.complex.d 0 (-1) ≫ fm1) :
    P.liftDown Q f0 fm1 hseam0 0 = ⟨fm1, f0, hseam0.symm⟩ := by
  rw [CompleteResolution.liftDown]
  rfl

/-- `liftDown` one rung down stores the previous rung's map as its upper map. -/
private theorem CompleteResolution.liftDown_succ_snd_fst [Finite H]
    (P Q : CompleteResolution k H)
    (f0 : P.complex.X 0 ⟶ Q.complex.X 0) (fm1 : P.complex.X (-1) ⟶ Q.complex.X (-1))
    (hseam0 : f0 ≫ Q.complex.d 0 (-1) = P.complex.d 0 (-1) ≫ fm1) (m : ℕ) :
    (P.liftDown Q f0 fm1 hseam0 (m + 1)).2.1 = (P.liftDown Q f0 fm1 hseam0 m).1 := by
  -- the equation lemma rewrites one application at a time: once per side
  rw [CompleteResolution.liftDown, CompleteResolution.liftDown]

/-- **Comparison theorem, existence of a lift.**  Given two complete
`k[H]`-resolutions `P`, `Q` of the trivial module `k` and a `k[H]`-map
`φ : k ⟶ k` of the augmentations, there is a chain map `P.complex ⟶ Q.complex`
covering `φ`.

The lift is built degreewise as a two-sided `ℤ`-recursion: the seam anchors
`f 0`, `f (-1)` come from `liftBase`, the non-negative rungs are propagated
upward by `liftStepUp`/`liftStep`, and the negative rungs downward by
`liftStepDown`.  The degreewise family is packaged as a `ChainComplex.Hom` via
`ChainComplex.ofHom` (there is no ℕ-only `mkHom` shortcut for a two-sided
`ℤ`-indexed complex), and the `Covers` data is read off the two `liftBase`
squares.  Two-sided analogue of `ProjectiveResolution.lift`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.lift [Finite H] (P Q : CompleteResolution k H)
    (φ : Rep.trivial k H k ⟶ Rep.trivial k H k) :
    ∃ f : P.complex ⟶ Q.complex, P.Covers Q φ f := by
  classical
  obtain ⟨f0, fm1, ha, hc⟩ := P.liftBase Q φ
  -- The seam square, derived from the two `liftBase` conclusions and the seams.
  have hseam0 : f0 ≫ Q.complex.d 0 (-1) = P.complex.d 0 (-1) ≫ fm1 := by
    calc f0 ≫ Q.complex.d 0 (-1)
        = (f0 ≫ Q.augmentation) ≫ Q.coaugmentation := by rw [Q.seam, Category.assoc]
      _ = (P.augmentation ≫ φ) ≫ Q.coaugmentation := by rw [ha]
      _ = P.augmentation ≫ (φ ≫ Q.coaugmentation) := by rw [Category.assoc]
      _ = P.augmentation ≫ (P.coaugmentation ≫ fm1) := by rw [hc]
      _ = P.complex.d 0 (-1) ≫ fm1 := by rw [P.seam, Category.assoc]
  set up := P.liftUp Q f0 fm1 hseam0 with hupdef
  set dn := P.liftDown Q f0 fm1 hseam0 with hdndef
  -- The degreewise family.
  set f : ∀ n : ℤ, P.complex.X n ⟶ Q.complex.X n :=
    fun n => Int.rec (fun m => (up m).1) (fun m => (dn m).1) n with hfdef
  have hf0 : f 0 = f0 := P.liftUp_zero_fst Q f0 fm1 hseam0
  have hfm1 : f (-1) = fm1 := congrArg PSigma.fst (P.liftDown_zero Q f0 fm1 hseam0)
  -- The map one rung above a negative degree coincides with the stored `u`.
  have hu : ∀ m : ℕ, f (Int.negSucc m + 1) = (dn m).2.1 := by
    intro m
    cases m with
    | zero => rw [hdndef, P.liftDown_zero]; exact hf0
    | succ m => rw [hdndef, P.liftDown_succ_snd_fst]; rfl
  -- The commuting square between every pair of consecutive degrees.
  have comm : ∀ i : ℤ,
      f (i + 1) ≫ Q.complex.d (i + 1) i = P.complex.d (i + 1) i ≫ f i := by
    intro i
    cases i with
    | ofNat m =>
      have hup : f (Int.ofNat m + 1) =
          (P.liftStepUp Q (Int.ofNat m) (up m).1 (up m).2.1 (up m).2.2).choose :=
        P.liftUp_succ_fst Q f0 fm1 hseam0 m
      rw [hup]
      exact (P.liftStepUp Q (Int.ofNat m) (up m).1 (up m).2.1 (up m).2.2).choose_spec
    | negSucc m => rw [hu m]; exact (dn m).2.2.symm
  refine ⟨ChainComplex.ofHom (X := P.complex) (Y := Q.complex) f comm, ?_, ?_⟩
  · change f 0 ≫ Q.augmentation = P.augmentation ≫ φ
    rw [hf0]; exact ha
  · change P.coaugmentation ≫ f (-1) = φ ≫ Q.coaugmentation
    rw [hfm1]; exact hc

end TateCohomology
