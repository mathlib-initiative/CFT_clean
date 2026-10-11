/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.RestrictedFree

public import CFT.RepresentationTheory.Homological.TateCohomology.Corestriction

public import Mathlib.RepresentationTheory.Homological.Resolution
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.Algebra.Homology.Additive

/-!
# Foundations: the section-dependent coset comparison chain map `corBarTau` on bar resolutions

Ingredient (a) proper of the corrected route-B substrate for the transversal-independence
homotopy (blueprint.tex `foundations:cor`, remark: independence of the choice of coset
representatives).

For a subgroup `H ⊆ G` and a right-coset section `rep : Quotient (rightRel H) → G` (with
`hrep : ∀ q, Quotient.mk _ (rep q) = q`) this file builds the explicit **section-dependent
coset comparison chain map**

  `corBarTau rep hrep : Rep.res H.subtype (barComplex k G) ⟶ barComplex k H`

of `H`-projective resolutions of `Rep.trivial k H k`.  The degree-`n` component

  `Rep.res H.subtype (Rep.free k G (Fin n → G)) ⟶ Rep.free k H (Fin n → H)`

is built with the restricted-free `k[H]` presentation tool `resFreeLift` of
`CFT/Foundations/RestrictedFree.lean` (needed because `Rep.freeLift` does not apply to the
restricted `G`-free module), and sends the `k[H]`-basis element `single σ (single (rep q) 1)`
to the `H`-bar generator `single (corArgs' rep hrep n q σ) (single 1 1)` of the running-coset
`H`-tuple `corArgs'` (`Corestriction.lean`).  This is the *explicit coset* lift, not the
abstract `ProjectiveResolution.lift`, and it is the substrate the assembly task
`foundations-9-1-4-3-1-2-1-1-3` needs for the degree-by-degree `linearYoneda` identification.

-- blueprint.tex foundations:cor (remark: independence of the choice of coset representatives)

## Reuse

* `Rep.barComplex`, `Rep.barResolution`, `Rep.barComplex.d`, `Rep.barComplex.d_single`
  (Mathlib `RepresentationTheory/Homological/Resolution.lean`).
* `Rep.res`, `Rep.resFunctor`, `Functor.mapHomologicalComplex` (Mathlib).
* `TateCohomology.resFreeLift` / `resFreeLift_hom_single` / `res_free_ext`
  (`RestrictedFree.lean`) — the restricted-free `k[H]` presentation tool.
* `TateCohomology.corArgs'` / `corArgs'_succ` / `corArgs'_contractNth`
  (`Corestriction.lean`) — the running-coset `H`-tuple for a general section.
-/

@[expose] public section

open CategoryTheory Finsupp Rep QuotientGroup

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

section

variable (H : Subgroup G)
  (rep : Quotient (QuotientGroup.rightRel H) → G)
  (hrep : ∀ q, Quotient.mk _ (rep q) = q)

/-- The degree-`n` component of the coset comparison chain map:
`Rep.res H.subtype (Rep.free k G (Fin n → G)) ⟶ Rep.free k H (Fin n → H)`, built with the
restricted-free `k[H]` presentation `resFreeLift`.  On the `k[H]`-basis element
`single σ (single (rep q) 1)` it returns the `H`-bar generator
`single (corArgs' rep hrep n q σ) (single 1 1)` of the running-coset tuple.

-- blueprint.tex foundations:cor (remark: the degree-wise coset comparison) -/
noncomputable def corBarComponent (n : ℕ) :
    Rep.res H.subtype (Rep.free k G (Fin n → G)) ⟶ Rep.free k H (Fin n → H) :=
  resFreeLift k H rep hrep (Fin n → G)
    (fun p => single (corArgs' rep hrep n p.2 p.1) (MonoidAlgebra.single (1 : H) (1 : k)))

/-- The defining degree-wise formula on bar generators (the running-coset rewrite matching
`corArgs'`): the degree-`n` component sends the `k[H]`-basis element `single σ (single (rep q) 1)`
to `single (corArgs' rep hrep n q σ) (single 1 1)`. -/
@[simp] lemma corBarComponent_hom_single (n : ℕ) (σ : Fin n → G)
    (q : Quotient (QuotientGroup.rightRel H)) :
    (corBarComponent H rep hrep n).hom (single σ (MonoidAlgebra.single (rep q) 1))
      = single (corArgs' rep hrep n q σ) (MonoidAlgebra.single (1 : H) (1 : k)) := by
  rw [corBarComponent, resFreeLift_hom_single]

/-- The value of the degree-`n` component on a *general* free generator
`single τ (single g r)` (not only the coset-basis elements `single _ (single (rep q) 1)`).
Obtained from the `resFreeLift` presentation: `single τ (single g r)` decomposes on the
`k[H]`-basis with coset `⟦g⟧` and `H`-part `⟨g·(rep ⟦g⟧)⁻¹⟩`. -/
lemma corBarComponent_hom_single' (n : ℕ) (τ : Fin n → G) (g : G) (r : k) :
    (corBarComponent H rep hrep n).hom (single τ (MonoidAlgebra.single g r))
      = single (corArgs' rep hrep n (Quotient.mk _ g) τ)
          (MonoidAlgebra.single
            (⟨g * (rep (Quotient.mk _ g))⁻¹, resFree_mem H rep hrep g⟩ : H) r) := by
  rw [corBarComponent, resFreeLift, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    resFreeIso, Rep.mkIso_hom_hom_apply, Representation.Equiv.toLinearMap_mk',
    LinearEquiv.coe_coe, resFreeLinearEquiv_single_single, Rep.hom_ofHom,
    Representation.freeLift_single_single, Representation.free_single_single]
  simp

/-- The **section-dependent coset comparison chain map**
`Rep.res H.subtype (barComplex k G) ⟶ barComplex k H` of `H`-projective resolutions of the
trivial module `Rep.trivial k H k`, assembled from the degree components `corBarComponent`.

The domain is spelled `((Rep.resFunctor H.subtype).mapHomologicalComplex _).obj (barComplex k G)`,
which is `Rep.res H.subtype (barComplex k G)` applied termwise (defeq on each degree to
`Rep.res H.subtype (Rep.free k G (Fin n → G))`).  The chain-map square (`comm'`) against the
bar differentials `barComplex.d` is proved by reducing to the coset basis via `res_free_ext`,
rewriting `barComplex.d` via `d_single`, and matching the running-coset combinatorics with
`corArgs'_contractNth` and the coset head/tail decomposition `corArgs'_succ`.

-- blueprint.tex foundations:cor (remark: independence of the choice of coset representatives) -/
@[implicit_reducible]
noncomputable def corBarTau :
    ((Rep.resFunctor H.subtype).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (Rep.barComplex k G)
      ⟶ Rep.barComplex k H where
  f n := corBarComponent H rep hrep n
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine res_free_ext (k := k) (H := H) (rep := rep) (hrep := hrep)
      (α := Fin (j + 1) → G) (fun σ q => ?_)
    -- Expose both composites as nested `.hom` applications (defeq for the restricted
    -- differential via `res_map_hom_toLinearMap`).
    change ((Rep.barComplex k H).d (j + 1) j).hom
          ((corBarComponent H rep hrep (j + 1)).hom
            (single σ (MonoidAlgebra.single (rep q) (1 : k))))
        = (corBarComponent H rep hrep j).hom
            (((Rep.barComplex k G).d (j + 1) j).hom
              (single σ (MonoidAlgebra.single (rep q) (1 : k))))
    -- RHS: differential of the `H`-bar generator `corArgs' rep hrep (j+1) q σ`
    rw [corBarComponent_hom_single]
    rw [show (Rep.barComplex k H).d (j + 1) j = Rep.barComplex.d k H j from
      Rep.barComplex.d_def (k := k) (G := H) (n := j)]
    rw [Rep.barComplex.d_single (n := j) (corArgs' rep hrep (j + 1) q σ)]
    -- LHS: use equivariance to move the `rep q` prefactor across `d`.
    rw [show (single σ (MonoidAlgebra.single (rep q) (1 : k)) :
          (Fin (j + 1) → G) →₀ MonoidAlgebra k G)
        = (Rep.free k G (Fin (j + 1) → G)).ρ (rep q)
            (single σ (MonoidAlgebra.single (1 : G) (1 : k))) from by
      rw [Representation.free_single_single]; simp]
    rw [show (Rep.barComplex k G).d (j + 1) j = Rep.barComplex.d k G j from
      Rep.barComplex.d_def (k := k) (G := G) (n := j)]
    rw [Rep.hom_comm_apply, Rep.barComplex.d_single (n := j) σ]
    rw [map_add, map_sum, map_add, map_sum]
    -- match the two sums term-by-term
    refine congr_arg₂ (· + ·) ?_ ?_
    · -- leading (head/tail) term
      rw [Representation.free_single_single, corBarComponent_hom_single', corArgs'_succ rep hrep]
      refine congr_arg₂ single ?_ ?_
      · funext l
        rw [Fin.cons_succ]
      · rw [Fin.cons_zero]
    · -- coboundary sum
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Representation.free_single_single, corBarComponent_hom_single',
        corArgs'_contractNth rep hrep]
      have hq1 : Quotient.mk (QuotientGroup.rightRel H) (rep q * (1 : G)) = q := by
        rw [mul_one]; exact hrep q
      refine congr_arg₂ single ?_ ?_
      · rw [hq1]
      · refine congr_arg (MonoidAlgebra.single · ((-1 : k) ^ ((p : ℕ) + 1))) ?_
        apply Subtype.ext
        simp only [Subgroup.coe_one]
        rw [mul_one, hrep q, mul_inv_cancel]

/-- The degree-`n` component of `corBarTau` is `corBarComponent`. -/
@[simp] lemma corBarTau_f (n : ℕ) :
    (corBarTau (k := k) H rep hrep).f n = corBarComponent H rep hrep n := rfl

end

section Augmentation

-- Mathlib scopes the same option to `Rep.barComplex.d_comp_diagonalSuccIsoFree_inv_eq`, whose
-- `have H` block the `hgen` step below ports at `m = 0`.
set_option backward.isDefEq.respectTransparency false in
/-- **Degree-0 augmentation on the bar resolution (general coefficient).** The augmentation
`(barResolution k G').π.f 0` sends the bar generator `single x (single g r)` to `r : k`
(the counit `∑ nᵢgᵢ ↦ ∑ nᵢ`, here a single term with coefficient `r`).  Both the running
coset representative `g` and the coefficient `r` are arbitrary.

-- blueprint.tex foundations:cor (remark: the coset comparison lifts `id` on the trivial module) -/
theorem barResolution_π_f_zero_single {G : Type u} [Group G]
    (x : Fin 0 → G) (g : G) (r : k) :
    ((Rep.barResolution k G).π.f 0).hom (single x (MonoidAlgebra.single g r)) = r := by
  have h0 : (Rep.barResolution k G).π.f 0
      = (Rep.barComplex.isoStandardComplex k G).hom.f 0
          ≫ (Rep.standardComplex.εToSingle₀ k G).f 0 := rfl
  have h1 : (Rep.standardComplex.εToSingle₀ k G).f 0 = Rep.standardComplex.ε k G := by
    apply ChainComplex.toSingle₀Equiv_symm_apply_f_zero
  rw [h0, h1]
  change (Rep.standardComplex.ε k G).hom
      ((Rep.diagonalSuccIsoFree k G 0).inv.hom (single x (MonoidAlgebra.single g r))) = r
  have inv_gen : (Rep.diagonalSuccIsoFree k G 0).inv.hom (single x (MonoidAlgebra.single g r))
      = MonoidAlgebra.single (fun _ : Fin 1 => g) r := by
    -- the general shape of this computation is Mathlib's in-context `have H` inside
    -- `Rep.barComplex.d_comp_diagonalSuccIsoFree_inv_eq`; reproduce it for `n = 0`.
    have hgen : (Rep.diagonalSuccIsoFree k G 0).inv.hom (single x (MonoidAlgebra.single g r))
        = MonoidAlgebra.single (g • Fin.partialProd x) r := by
      simp only [Rep.diagonalSuccIsoFree, Rep.diagonalSuccIsoTensorTrivial, Iso.trans_inv,
        Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
      have step1 : (Rep.leftRegularTensorTrivialIsoFree k G (Fin 0 → G)).inv.hom
          (single x (MonoidAlgebra.single g r))
            = MonoidAlgebra.single g 1 ⊗ₜ[k] MonoidAlgebra.single x r :=
        Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single x g r
      rw [step1]
      simp only [mkIso_inv, Representation.linearizeOfMulActionIso, Representation.Equiv.mk_symm,
        LinearEquiv.refl_symm, ConcreteCategory.hom_ofHom, Action.tensorObj_V,
        Functor.mapIso_inv, tensor_V, tensor_ρ, Iso.symm_inv, Functor.Monoidal.μIso_hom, μ_hom,
        MonoidalCategory.tensorIso_inv, Representation.linearizeTrivialIso, hom_tensorHom,
        Representation.IntertwiningMap.tensor_apply, Representation.Equiv.coe_toIntertwiningMap,
        Representation.Equiv.mk_apply, LinearEquiv.refl_apply]
      have key₁ := Representation.linearizeMap_single (k := k)
        (Action.diagonalSuccIsoTensorTrivial G 0).inv (g, x) ((1 : k) * r)
      have key₂ := Representation.LinearizeMonoidal.μ_apply_single_single (k := k)
        (X := Action.leftRegular G) (Y := Action.trivial G (Fin 0 → G)) g x 1 r
      have hinv := Action.diagonalSuccIsoTensorTrivial_inv_hom_apply (G := G) (n := 0) g x
      exact ((congrArg (fun z => (Representation.linearizeMap
        (Action.diagonalSuccIsoTensorTrivial G 0).inv) z) key₂).trans key₁).trans (by simp [hinv])
    rw [hgen]
    congr 1
    funext i
    fin_cases i
    simp [Fin.partialProd]
  rw [inv_gen]
  simp [Rep.standardComplex.ε]

/-- `barResolution_π_f_zero_single` read off at the free-module spelling
`Rep.free k G (Fin 0 → G)` of the degree-`0` bar object (the codomain spelling of
`corBarComponent`), so it rewrites the left side of `corBarComponent_zero_comp_π` by plain `rw`. -/
theorem barResolution_π_f_zero_free_single {G : Type u} [Group G]
    (x : Fin 0 → G) (g : G) (r : k) :
    (Rep.Hom.hom (A := Rep.free k G (Fin 0 → G)) ((Rep.barResolution k G).π.f 0))
      (single x (MonoidAlgebra.single g r)) = r :=
  barResolution_π_f_zero_single x g r

/-- `barResolution_π_f_zero_single` read off through the restriction functor: the restricted
augmentation `(resFunctor H.subtype).map ((barResolution k G).π.f 0)` acts on the bar generator
`single x (single g r)` exactly as the unrestricted one (`Rep.resMap_hom_apply`), so it is `r`.
The `A`/`B` ascriptions are the spelling the right-hand side of `corBarComponent_zero_comp_π`
carries after `res_free_ext` (domain `res (free k G _)`, codomain the `H`-augmentation target), so
the lemma rewrites it by plain `rw`. -/
theorem barResolution_π_f_zero_res_single (H : Subgroup G) (x : Fin 0 → G) (g : G) (r : k) :
    (Rep.Hom.hom (A := Rep.res H.subtype (Rep.free k G (Fin 0 → G)))
        (B := ((ChainComplex.single₀ (Rep k H)).obj (Rep.trivial k H k)).X 0)
        ((Rep.resFunctor H.subtype).map ((Rep.barResolution k G).π.f 0)))
      (single x (MonoidAlgebra.single g r)) = r :=
  barResolution_π_f_zero_single x g r

section

variable (H : Subgroup G)
  (rep : Quotient (QuotientGroup.rightRel H) → G)
  (hrep : ∀ q, Quotient.mk _ (rep q) = q)

-- The statement itself typechecks only by unfolding Mathlib's plain `Rep.barResolution`
-- (`(barResolution k H).complex.X 0` is `free k H (Fin 0 → H)`) and `HomologicalComplex.single`
-- (`res` of the `G`-augmentation target is the `H`-augmentation target), so every rewrite on the
-- goal needs the scoped option; the proof itself is plain `rw` with the two read-offs above.
set_option backward.isDefEq.respectTransparency false in
/-- **Augmentation compatibility of `corBarTau`: it lifts `id` on the trivial module `k`.**

`corBarTau rep hrep` is a comparison map of `H`-projective resolutions of `Rep.trivial k H k`;
this is the remaining resolution axiom, namely that its degree-`0` component is compatible with
the bar-resolution augmentations `π`.  Concretely, the composite of the degree-`0` component with
the `H`-augmentation `(barResolution k H).π.f 0` equals the restricted `G`-augmentation
`((resFunctor H.subtype).mapProjectiveResolution (barResolution k G)).π.f 0` (the `res` of
`(barResolution k G).π`, whose target `res (trivial k G k)` is defeq to `trivial k H k`).
Since the target `res (trivial k G k)` of `(barResolution k G).π.f 0` is definitionally the
trivial `H`-module `trivial k H k` (`res` of the trivial module is the trivial module), the
identification is definitional here; this is exactly the `φ.f 0 ≫ Q.π.f 0 = P.π.f 0` condition
(`ExtResolutionComparison.lean`) saying `corBarTau` lifts `id_k`.

On the `k[H]`-basis element `single σ (single (rep q) 1)` both sides collapse to the counit
value `1`: the left side via `corArgs' rep hrep 0 q σ = Fin.elim0` and the `H`-counit
`single Fin.elim0 (single 1 1) ↦ 1`; the right side via the restricted `G`-counit
`single σ (single (rep q) 1) ↦ 1` (coset representative `rep q`, coefficient `1`).

-- blueprint.tex foundations:cor (remark: independence of the choice of coset representatives) -/
theorem corBarComponent_zero_comp_π :
    corBarComponent H rep hrep 0 ≫ (Rep.barResolution k H).π.f 0
      = (Rep.resFunctor H.subtype).map ((Rep.barResolution k G).π.f 0) := by
  apply res_free_ext k H rep hrep
  intro a q
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, corBarComponent_hom_single,
    barResolution_π_f_zero_free_single,
    -- right-hand side: restricted `G`-augmentation on the coset basis element
    -- `single a (single (rep q) 1)`
    barResolution_π_f_zero_res_single]

end

end Augmentation

end TateCohomology
