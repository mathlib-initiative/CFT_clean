/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import CFT.RepresentationTheory.Homological.TateCohomology.LongExactSequence

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift

public import CFT.RepresentationTheory.Homological.TateCohomology.Annihilation

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants

/-!
# Foundations: `Ĥ⁻²(G, ℤ) ≅ Gᵃᵇ` and the duality `H²(G, ℤ)* ≅ Gᵃᵇ`

This module scaffolds the blueprint proposition `foundations:H-2-ab`:

* For finite `G`, `Ĥ⁻²(G, ℤ) ≅ Gᵃᵇ = G/[G,G]`
  (`TateCohomology.tateHNegTwoIsoAbelianization`).
* For finite `G`, the Pontryagin dual `(H²(G, ℤ))* ≅ Gᵃᵇ`, obtained from the
  identification `H²(G, ℤ) ≅ H¹(G, ℚ/ℤ) = Hom(G, ℚ/ℤ) = (Gᵃᵇ)*`
  (`TateCohomology.hTwoZIsoHOneQModZ` and downstream duals).
* For profinite `G`, the version `H²(G, ℤ)^∨ ≅ Gᵃᵇ` (with `Gᵃᵇ = G/‾[G,G]‾` the
  closure of the commutator subgroup). This needs the profinite cohomology
  machinery of Part 7 and is filed as a child task; see the comment below — no
  placeholder is introduced here.

## Blueprint proof route (`foundations:H-2-ab`)

* `Ĥ⁻²(G, ℤ) ≅ H₁(G, ℤ)` by `foundations:tate-def`
  (`TateCohomology.tateCohomologyIsoGroupHomology`, `m = -2`, `n = 1`); and
  group homology gives `H₁(G, ℤ) ≅ G/[G,G] = Gᵃᵇ`
  (Mathlib `groupHomology.H1AddEquivOfIsTrivial` for the trivial module `ℤ`,
  followed by `A ⊗[ℤ] ℤ ≅ A`).
* Dual: `ℚ` is uniquely divisible so `Hⁿ(G, ℚ) = 0` for `n ≥ 1`
  (`foundations:prime-to-order-vanish`); the long exact sequence of
  `0 → ℤ → ℚ → ℚ/ℤ → 0` gives `δ : H¹(G, ℚ/ℤ) ≅ H²(G, ℤ)`, and
  `H¹(G, ℚ/ℤ) = Hom(G, ℚ/ℤ) = (Gᵃᵇ)*` by `foundations:H1`. Pontryagin duality on
  the finite abelian group `Gᵃᵇ` then gives `(H²(G, ℤ))* ≅ Gᵃᵇ`.

## Reuse

`build` node. We reuse `tateCohomologyIsoGroupHomology`
(`foundations-5`), Mathlib's `groupCohomology.δ` / `mapShortComplex*_exact`
(`foundations-3`), the low-degree `groupCohomology.H1IsoOfIsTrivial`
(`foundations:H1`), the foundations-local
`ℚ/ℤ` trivial module `TateCohomology.QZMod` (`DimensionShift.lean`), and
Mathlib's `groupHomology.H1AddEquivOfIsTrivial` / `Group.Abelianization`. We do **not**
redefine `Gᵃᵇ`, group homology, or `ℚ/ℤ` here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace TateCohomology

universe u

-- Route P (p15-finite-refactor-1): hypothesis-binder [Fintype G]->[Finite G];
-- the enumeration required by the Tate/cohomology APIs is supplied locally via
-- Fintype.ofFinite (proof-irrelevance defeq).

variable (G : Type) [Group G] [Finite G]

/-!
## The short exact sequence `0 → ℤ → ℚ → ℚ/ℤ → 0` and vanishing `Hⁿ(G, ℚ) = 0`

The dual clause of `foundations:H-2-ab` runs the long exact sequence of the short
exact sequence of trivial `G`-modules `0 → ℤ → ℚ → ℚ/ℤ → 0` together with the
vanishing of `Hⁿ(G, ℚ)` for `n ≥ 1` (ℚ is uniquely divisible). We build both here
as reusable declarations. -/

/-- The underlying short complex `0 → ℤ → ℚ → ℚ/ℤ → 0` of `ℤ`-modules, with
`ℤ ↪ ℚ` the canonical inclusion (`Algebra.linearMap ℤ ℚ`) and `ℚ → ℚ/ℤ` the
quotient map by `ℤ·1 = Submodule.span ℤ {(1 : ℚ)}`.
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), dual clause SES -/
@[implicit_reducible]
noncomputable def qSESModule : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (Algebra.linearMap ℤ ℚ))
    (ModuleCat.ofHom (Submodule.mkQ (Submodule.span ℤ {(1 : ℚ)})))
    (by
      refine ModuleCat.hom_ext (LinearMap.ext fun n => ?_)
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
        ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.zero_apply]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton.2 ⟨n, by simp [Algebra.linearMap_apply, zsmul_eq_mul]⟩)

/-- The `ℤ`-module sequence `0 → ℤ → ℚ → ℚ/ℤ → 0` is short exact: `ℤ ↪ ℚ` is
injective, `ℚ ↠ ℚ/ℤ` is surjective, and `ker(ℚ → ℚ/ℤ) = ℤ·1 = range(ℤ → ℚ)`.
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), dual clause SES -/
lemma qSESModule_shortExact : qSESModule.ShortExact where
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    change Function.Injective (Algebra.linearMap ℤ ℚ)
    intro a b h
    exact Int.cast_injective (α := ℚ) (by simpa [Algebra.linearMap_apply] using h)
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    exact Submodule.mkQ_surjective _
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (by
    change Function.Exact (Algebra.linearMap ℤ ℚ) (Submodule.mkQ (Submodule.span ℤ {(1 : ℚ)}))
    intro y
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton,
      Set.mem_range]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a, by simpa [Algebra.linearMap_apply, zsmul_eq_mul] using ha⟩
    · rintro ⟨a, ha⟩; exact ⟨a, by simpa [Algebra.linearMap_apply, zsmul_eq_mul] using ha⟩)

-- `Rep.trivialFunctor ℤ G` is a left adjoint (`invariantsAdjunction`) and a right
-- adjoint (`coinvariantsAdjunction`), hence preserves finite (co)limits, hence is
-- exact; this transports the module SES above into `Rep ℤ G`.
noncomputable instance : PreservesFiniteLimits (Rep.trivialFunctor ℤ G) :=
  (Rep.coinvariantsAdjunction ℤ G).rightAdjoint_preservesLimits.preservesFiniteLimits.{0,0} _
noncomputable instance : PreservesFiniteColimits (Rep.trivialFunctor ℤ G) :=
  (Rep.invariantsAdjunction ℤ G).leftAdjoint_preservesColimits.preservesFiniteColimits.{0,0} _

/-- The short complex `0 → ℤ → ℚ → ℚ/ℤ → 0` of *trivial* `G`-modules in
`Rep ℤ G`, obtained by applying `Rep.trivialFunctor` to `qSESModule`. Its terms
are defeq to `Rep.trivial ℤ G ℤ`, `Rep.trivial ℤ G ℚ`, and `QZMod`.
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), dual clause SES -/
@[implicit_reducible]
noncomputable def qSES : ShortComplex (Rep ℤ G) :=
  (Rep.trivialFunctor ℤ G).mapShortComplex.obj qSESModule

omit [Finite G] in
@[simp] lemma qSES_X₁ : (qSES G).X₁ = Rep.trivial ℤ G ℤ := rfl
omit [Finite G] in
@[simp] lemma qSES_X₂ : (qSES G).X₂ = Rep.trivial ℤ G ℚ := rfl
omit [Finite G] in
@[simp] lemma qSES_X₃ : (qSES G).X₃ = QZMod (G := G) := rfl

omit [Finite G] in
/-- The sequence `0 → ℤ → ℚ → ℚ/ℤ → 0` of trivial `G`-modules is short exact in
`Rep ℤ G` (`Rep.trivialFunctor` is exact).
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), dual clause SES -/
lemma qSES_shortExact : (qSES G).ShortExact :=
  qSESModule_shortExact.map_of_exact (Rep.trivialFunctor ℤ G)

attribute [local instance] Fintype.ofFinite in
/-- **Vanishing `Hⁿ(G, ℚ) = 0` for `n ≥ 1`** (finite `G`). Since `ℚ` is uniquely
divisible, multiplication by any prime `p` is bijective on the trivial module
`ℚ`, so `Ĥⁱ(G, ℚ) = 0` for all `i` (`foundations:prime-to-order-vanish`);
transported along `Ĥⁿ ≅ Hⁿ` (`n ≥ 1`) this gives `Hⁿ(G, ℚ) = 0`.
-- blueprint.tex foundations:prime-to-order-vanish (Prop. 1.16) -/
theorem isZero_groupCohomology_trivial_rat (n : ℕ) [NeZero n] :
    IsZero (groupCohomology (Rep.trivial ℤ G ℚ) n) := by
  have hz : IsZero (tateCohomology (Rep.trivial ℤ G ℚ) (n : ℤ)) := by
    refine isZero_tateCohomology_of_primeToOrder_bijective (Rep.trivial ℤ G ℚ)
      (fun p hp _ => ?_) _
    have hp0 : p ≠ 0 := hp.ne_zero
    constructor
    · intro a b h
      exact nsmul_right_injective hp0 h
    · intro r
      exact ⟨(p : ℚ)⁻¹ * r, by
        change p • ((p : ℚ)⁻¹ * r) = r
        rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hp0), one_mul]⟩
  exact hz.of_iso (tateCohomologyIsoGroupCohomology (Rep.trivial ℤ G ℚ) n).symm

/-- `H¹(G, ℚ) = 0` (finite `G`), the `n = 1` instance of
`isZero_groupCohomology_trivial_rat`. -/
-- blueprint.tex foundations:prime-to-order-vanish (Prop. 1.16)
theorem isZero_groupCohomology_trivial_rat_one :
    IsZero (groupCohomology (Rep.trivial ℤ G ℚ) 1) :=
  isZero_groupCohomology_trivial_rat G 1

/-- `H²(G, ℚ) = 0` (finite `G`), the `n = 2` instance of
`isZero_groupCohomology_trivial_rat`. -/
-- blueprint.tex foundations:prime-to-order-vanish (Prop. 1.16)
theorem isZero_groupCohomology_trivial_rat_two :
    IsZero (groupCohomology (Rep.trivial ℤ G ℚ) 2) :=
  isZero_groupCohomology_trivial_rat G 2

attribute [local instance] Fintype.ofFinite in
/-- **`foundations:H-2-ab`, first clause (finite `G`).** `Ĥ⁻²(G, ℤ) ≅ Gᵃᵇ`.

The target `Gᵃᵇ = G/[G,G]` is `Additive (Group.Abelianization G)` viewed as a
`ℤ`-module. Proof route: `Ĥ⁻²(G, ℤ) ≅ H₁(G, ℤ) ≅ Gᵃᵇ ⊗[ℤ] ℤ ≅ Gᵃᵇ`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20)
noncomputable def tateHNegTwoIsoAbelianization :
    tateCohomology (Rep.trivial ℤ G ℤ) (-2) ≅
      ModuleCat.of ℤ (Additive (Group.Abelianization G)) :=
  -- `Ĥ⁻²(G,ℤ) ≅ H₁(G,ℤ)` (Tate/homology comparison), then the trivial-module
  -- description `H₁(G,ℤ) ≅ Gᵃᵇ ⊗[ℤ] ℤ` (Mathlib), then the right-unitor.
  tateCohomologyIsoGroupHomology (Rep.trivial ℤ G ℤ) (-2) 1 (by norm_num) ≪≫
    (((groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).toIntLinearEquiv.trans
        (TensorProduct.rid ℤ (Additive (Group.Abelianization G)))).toModuleIso)

/-- **`foundations:H-2-ab`, dual clause step 1 (finite `G`).**
`H²(G, ℤ) ≅ H¹(G, ℚ/ℤ)` via the connecting map `δ` of the short exact sequence
`0 → ℤ → ℚ → ℚ/ℤ → 0`, using `Hⁿ(G, ℚ) = 0` for `n ≥ 1`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20)
noncomputable def hTwoZIsoHOneQModZ :
    groupCohomology (Rep.trivial ℤ G ℤ) 2 ≅ groupCohomology (QZMod (G := G)) 1 :=
  -- The 4-term exact stretch `0 = H¹(G,ℚ) → H¹(G,ℚ/ℤ) →[δ] H²(G,ℤ) → H²(G,ℚ) = 0`
  -- makes the connecting map `δ : H¹(G,ℚ/ℤ) → H²(G,ℤ)` mono and epi, hence an iso
  -- (`groupCohomology.isIso_δ_of_isZero`, using `Hⁿ(G,ℚ)=0` for `n ≥ 1`). The stated
  -- direction `H²(G,ℤ) ≅ H¹(G,ℚ/ℤ)` is `δ.symm` (note `(qSES G).X₁ = ℤ`, `.X₃ = ℚ/ℤ`).
  have h1 : IsZero (groupCohomology (qSES G).X₂ 1) := by
    rw [qSES_X₂]; exact isZero_groupCohomology_trivial_rat_one G
  have h2 : IsZero (groupCohomology (qSES G).X₂ 2) := by
    rw [qSES_X₂]; exact isZero_groupCohomology_trivial_rat_two G
  have : IsIso (groupCohomology.δ (qSES_shortExact G) 1 2 rfl) :=
    groupCohomology.isIso_δ_of_isZero (qSES_shortExact G) 1 h1 h2
  (asIso (groupCohomology.δ (qSES_shortExact G) 1 2 rfl)).symm

/-- The inverse of `hTwoZIsoHOneQModZ` is the connecting map `δ : H¹(G, ℚ/ℤ) → H²(G, ℤ)`
of `0 → ℤ → ℚ → ℚ/ℤ → 0` (the defining equation, for consumers that must not unfold it). -/
theorem hTwoZIsoHOneQModZ_inv :
    (hTwoZIsoHOneQModZ G).inv = groupCohomology.δ (qSES_shortExact G) 1 2 rfl := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Additive homs from `G` into an abelian group `M` factor uniquely through the
abelianization: `(Additive G →+ M) ≃+ (Additive (Group.Abelianization G) →+ M)`.
The backward map is precomposition with `Group.Abelianization.of`; bijectivity is the
universal property of abelianization (`Group.Abelianization.lift`), transported across
the multiplicative/additive type-tag equivalences. -/
noncomputable def homAbelianizationAddEquiv (M : Type) [AddCommGroup M] :
    (Additive G →+ M) ≃+ (Additive (Group.Abelianization G) →+ M) :=
  let precomp : (Additive (Group.Abelianization G) →+ M) →+ (Additive G →+ M) :=
    { toFun := fun g => g.comp (Group.Abelianization.of (G := G)).toAdditive
      map_zero' := by ext; simp
      map_add' := fun g₁ g₂ => by ext; simp }
  let E : (Additive G →+ M) ≃ (Additive (Group.Abelianization G) →+ M) :=
    (MonoidHom.toAdditiveLeft (α := G) (β := M)).symm.trans
      ((Group.Abelianization.lift (A := Multiplicative M)).trans
        (MonoidHom.toAdditiveLeft (α := Group.Abelianization G) (β := M)))
  (AddEquiv.ofBijective precomp (by
    have hcoe : (precomp : (Additive (Group.Abelianization G) →+ M) → (Additive G →+ M))
        = E.symm := by
      funext g; ext x
      simp [precomp, E, Group.Abelianization.lift]
    rw [hcoe]; exact E.symm.bijective)).symm

/-- **`foundations:H-2-ab`, dual clause step 2 (finite `G`).**
`H¹(G, ℚ/ℤ) ≅ Hom(G, ℚ/ℤ)`, the continuous (here plain) characters of `G`, by
`foundations:H1` for the trivial module `ℚ/ℤ`. Composed with step 1 this presents
`H²(G, ℤ) ≅ (Gᵃᵇ)*`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20)
noncomputable def hOneQModZIsoHom :
    groupCohomology (QZMod (G := G)) 1 ≅
      ModuleCat.of ℤ (Additive (Group.Abelianization G) →ₗ[ℤ] (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) :=
  -- `H¹(G, ℚ/ℤ) ≅ (Additive G →+ ℚ/ℤ)` by `groupCohomology.H1IsoOfIsTrivial`, then every additive
  -- hom into the abelian group `ℚ/ℤ` factors uniquely through the abelianization
  -- (`homAbelianizationAddEquiv`), then `M →+ N = M →ₗ[ℤ] N` for `ℤ`-modules
  -- (`addMonoidHomLequivInt`).
  groupCohomology.H1IsoOfIsTrivial (QZMod (G := G)) ≪≫
    ((homAbelianizationAddEquiv G (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})).toIntLinearEquiv.trans
      (addMonoidHomLequivInt ℤ)).toModuleIso

/-- The two foundations-local presentations of `ℚ/ℤ` agree as `ℤ`-modules:
`ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}` (the module quotient used by `QZMod`) is
`ℤ`-linearly isomorphic to `AddCircle (1 : ℚ) = ℚ ⧸ zmultiples (1 : ℚ)` (the
quotient used by Mathlib's `CharacterModule`). Both quotient the copy of `ℤ`
inside `ℚ`; the underlying additive subgroups `span ℤ {1}` and `zmultiples 1`
coincide. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), ℚ/ℤ coefficient bookkeeping
noncomputable def qModAddCircleEquiv :
    (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) ≃ₗ[ℤ] AddCircle (1 : ℚ) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap
      (by
        rw [Submodule.span_le]
        rintro _ (rfl : _ = (1 : ℚ))
        simp only [SetLike.mem_coe, LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap,
          QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact AddSubgroup.mem_zmultiples _))
    ((QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
        (Submodule.mkQ (Submodule.span ℤ {(1 : ℚ)})).toAddMonoidHom
        (by
          rintro _ ⟨n, rfl⟩
          change (Submodule.mkQ (Submodule.span ℤ {(1 : ℚ)})) (n • (1 : ℚ)) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem _ n (Submodule.mem_span_singleton_self _))).toIntLinearMap)
    (by
      ext x
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
      rfl)
    (by ext x; rfl)

/- **Character-module cardinality for finite abelian groups.** For a finite
abelian group `A`, the character module `CharacterModule A = A →+ ℚ/ℤ` has the
same cardinality as `A`. This is the crux of Pontryagin reflexivity; it is proved
by the structure theorem `AddCommGroup.equiv_directSum_zmod_of_finite'` reducing
to `A ≃+ ⨁ i, ZMod (n i)`, the coproduct property
`CharacterModule (⨁ i, Mᵢ) ≃+ Π i, CharacterModule Mᵢ`,
and `Nat.card (CharacterModule (ZMod n)) = n`. -/

open scoped DirectSum

/-- Equivalence between the character module of a finite direct sum and the product of the
character modules of the summands (the coproduct/`Hom`-out-of-direct-sum property). -/
private def charModuleDirectSumEquiv {ι : Type*} [DecidableEq ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] :
    CharacterModule (⨁ i, M i) ≃ (∀ i, CharacterModule (M i)) where
  toFun c i := (c.comp (DirectSum.of M i) : CharacterModule (M i))
  invFun φ := DirectSum.toAddMonoid φ
  left_inv c := by
    apply CharacterModule.ext
    intro x
    exact (DirectSum.toAddMonoid.unique c x).symm
  right_inv φ := by
    funext i
    apply CharacterModule.ext
    intro x
    exact DirectSum.toAddMonoid_of φ i x

/-- The `n`-torsion of `ℚ/ℤ = AddCircle (1 : ℚ)` is cyclic of order `n`: its cardinality is `n`.
This follows from `∑_{d ∣ n} φ(d) = n` together with the count of points of exact order `d`. -/
private theorem card_torsion_addCircle (n : ℕ) (hn : 0 < n) :
    Nat.card {x : AddCircle (1 : ℚ) // n • x = 0} = n := by
  classical
  have : ∀ d : n.divisors, Finite {x : AddCircle (1 : ℚ) // addOrderOf x = (d : ℕ)} := by
    intro d
    have hd : 0 < (d : ℕ) := Nat.pos_of_mem_divisors d.property
    exact (AddCircle.finite_setOfPred_addOrderOf_eq _ hd).to_subtype
  -- Partition the torsion by exact additive order (which ranges over the divisors of `n`).
  let e : {x : AddCircle (1 : ℚ) // n • x = 0} ≃
      Σ d : n.divisors, {x : AddCircle (1 : ℚ) // addOrderOf x = (d : ℕ)} :=
    { toFun := fun x =>
        ⟨⟨addOrderOf x.val, by
            rw [Nat.mem_divisors]
            exact ⟨addOrderOf_dvd_iff_nsmul_eq_zero.mpr x.property, hn.ne'⟩⟩, ⟨x.val, rfl⟩⟩
      invFun := fun p =>
        ⟨p.2.val, by
          have hdvd : addOrderOf p.2.val ∣ n := by
            rw [p.2.property]; exact (Nat.mem_divisors.mp p.1.property).1
          exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd⟩
      left_inv := fun x => rfl
      right_inv := fun p => by
        obtain ⟨⟨d, hd⟩, ⟨x, hx⟩⟩ := p
        have hxd : addOrderOf x = d := hx
        subst hxd
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  have : ∀ d : n.divisors,
      Nat.card {x : AddCircle (1 : ℚ) // addOrderOf x = (d : ℕ)} = (d : ℕ).totient := fun d =>
    AddCircle.card_addOrderOf_eq_totient _
  simp_rw [this]
  rw [Finset.sum_coe_sort n.divisors Nat.totient]
  exact Nat.sum_totient n

/-- **Character-module cardinality for a finite cyclic group.**
`Nat.card (CharacterModule (ZMod n)) = n` for `0 < n`: a character of `ZMod n` is determined by
the image of `1`, which ranges over the `n`-torsion of `ℚ/ℤ`. -/
private theorem card_characterModule_zmod (n : ℕ) (hn : 0 < n) :
    Nat.card (CharacterModule (ZMod n)) = n := by
  have e : CharacterModule (ZMod n) ≃ {x : AddCircle (1 : ℚ) // n • x = 0} :=
    (ZMod.lift n).symm.trans <|
      Equiv.subtypeEquiv (zmultiplesHom (AddCircle (1 : ℚ))).symm (fun f => by
        rw [zmultiplesHom_symm_apply, ← map_nsmul, nsmul_one])
  rw [Nat.card_congr e, card_torsion_addCircle n hn]

/-- **Character-module cardinality for finite abelian groups.** -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), Pontryagin reflexivity
theorem card_characterModule (A : Type) [AddCommGroup A] [Finite A] :
    Nat.card (CharacterModule A) = Nat.card A := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  have := hι
  -- Transport the character module along `e : A ≃+ ⨁ i, ZMod (n i)`.
  rw [Nat.card_congr (CharacterModule.congr e.toIntLinearEquiv).toEquiv]
  rw [Nat.card_congr (charModuleDirectSumEquiv (fun i => ZMod (n i)))]
  rw [Nat.card_pi]
  -- The right-hand side.
  rw [Nat.card_congr e.toEquiv,
    Nat.card_congr (DirectSum.addEquivProd (fun i => ZMod (n i))).toEquiv, Nat.card_pi]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [card_characterModule_zmod (n i) (zero_lt_one.trans (hn i)), Nat.card_zmod]

/-- **Pontryagin reflexivity for finite abelian groups.** For a finite abelian
group `A`, the evaluation map into the double character module
`A → CharacterModule (CharacterModule A)`, `a ↦ (c ↦ c a)`, is a `ℤ`-linear
isomorphism. (Characters are additive homs into `ℚ/ℤ = AddCircle (1 : ℚ)`; over
a finite abelian group these separate points and the double dual has the same
cardinality, so evaluation is bijective.) -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), Pontryagin reflexivity
noncomputable def characterModuleReflexive (A : Type) [AddCommGroup A] [Finite A] :
    @LinearEquiv ℤ ℤ Int.instSemiring Int.instSemiring (RingHom.id ℤ) _ _ _ A
      (CharacterModule (CharacterModule A)) _ _ _
      (CharacterModule.instModule ℤ (CharacterModule A)) := by
  -- `Finite` of the (double) dual, from the cardinality identity.
  haveI : Nonempty A := ⟨0⟩
  haveI hcardA : Nat.card A ≠ 0 := Nat.card_pos.ne'
  haveI hfinDual : Finite (CharacterModule A) :=
    Nat.finite_of_card_ne_zero (by rw [card_characterModule]; exact hcardA)
  haveI hfinDD : Finite (CharacterModule (CharacterModule A)) :=
    Nat.finite_of_card_ne_zero (by
      rw [card_characterModule, card_characterModule]; exact hcardA)
  -- The evaluation additive map `a ↦ (c ↦ c a)` into the double character module.
  let e : A →+ CharacterModule (CharacterModule A) :=
    (AddMonoidHom.eval : A →+ (A →+ AddCircle (1 : ℚ)) →+ AddCircle (1 : ℚ))
  -- `e` is injective: characters separate points.
  have hinj : Function.Injective e := by
    intro a b hab
    rw [← sub_eq_zero]
    refine CharacterModule.eq_zero_of_character_apply (fun c => ?_)
    have h : e a c = e b c := DFunLike.congr_fun hab c
    rw [map_sub, sub_eq_zero]
    exact h
  -- `e` is bijective, being injective between finite sets of equal cardinality.
  have hbij : Function.Bijective e :=
    (Nat.bijective_iff_injective_and_card e).2
      ⟨hinj, by rw [card_characterModule, card_characterModule]⟩
  -- Promote to a `ℤ`-linear equivalence (`toIntModule` structure), then transport
  -- to the `CharacterModule`-specific `ℤ`-module structure on the codomain (the
  -- two `Module ℤ` instances agree by `Subsingleton`).
  have hmod : (AddCommGroup.toIntModule (CharacterModule (CharacterModule A))) =
      CharacterModule.instModule ℤ (CharacterModule A) := Subsingleton.elim _ _
  exact hmod ▸ LinearEquiv.ofBijective e.toIntLinearMap hbij

/-- Casting a `ℤ`-linear equivalence across an equality of the codomain's
`Module ℤ` instance leaves the underlying function unchanged. -/
private theorem coe_cast_module_linearEquiv {A M : Type*} [AddCommGroup A]
    [AddCommGroup M] [Module ℤ A] {m1 m2 : Module ℤ M} (h : m1 = m2)
    (L : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ A M _ _ _ m1)
    (hT : (@LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ A M _ _ _ m1)
        = (@LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ A M _ _ _ m2))
    (a : A) : (cast hT L) a = L a := by subst h; rfl

@[simp] lemma characterModuleReflexive_apply (A : Type) [AddCommGroup A] [Finite A]
    (a : A) (c : CharacterModule A) :
    characterModuleReflexive A a c = c a := by
  unfold characterModuleReflexive
  simp only [eqRec_eq_cast]
  rw [coe_cast_module_linearEquiv (Subsingleton.elim _ _)]
  rfl

/-- **`foundations:H-2-ab`, dual clause conclusion (finite `G`).**
The Pontryagin dual `(H²(G, ℤ))* ≅ Gᵃᵇ`, where `(-)* = CharacterModule -` is the
dual into `ℚ/ℤ`. Route: `H²(G, ℤ) ≅ H¹(G, ℚ/ℤ) ≅ Hom(Gᵃᵇ, ℚ/ℤ) = (Gᵃᵇ)*`
(`hTwoZIsoHOneQModZ`, `hOneQModZIsoHom`), and Pontryagin duality is reflexive on
the finite abelian group `Gᵃᵇ`, so `(Gᵃᵇ)** ≅ Gᵃᵇ`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20)
noncomputable def hTwoZDualIsoAbelianization :
    ModuleCat.of ℤ (CharacterModule (groupCohomology (Rep.trivial ℤ G ℤ) 2)) ≅
      ModuleCat.of ℤ (Additive (Group.Abelianization G)) :=
  -- `H²(G,ℤ) ≃ₗ (Gᵃᵇ →ₗ[ℤ] ℚ/ℤ)` from the chain of the two prior steps.
  let chain : (groupCohomology (Rep.trivial ℤ G ℤ) 2 : Type) ≃ₗ[ℤ]
      (Additive (Group.Abelianization G) →ₗ[ℤ] (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) :=
    (hTwoZIsoHOneQModZ G ≪≫ hOneQModZIsoHom G).toLinearEquiv
  -- `(Gᵃᵇ →ₗ[ℤ] ℚ/ℤ) ≃ₗ CharacterModule Gᵃᵇ`, transporting `ℚ/ℤ` to `AddCircle`
  -- and identifying `→ₗ[ℤ]` with `→+`.
  let toChar : (Additive (Group.Abelianization G) →ₗ[ℤ] (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) ≃ₗ[ℤ]
      CharacterModule (Additive (Group.Abelianization G)) :=
    (LinearEquiv.congrRight qModAddCircleEquiv).trans (addMonoidHomLequivInt ℤ).symm
  haveI : Finite (Group.Abelianization G) := Quotient.finite _
  haveI : Finite (Additive (Group.Abelianization G)) := ‹Finite (Group.Abelianization G)›
  -- Compose `CharacterModule.congr (…) : CharacterModule (H²) ≃ₗ (Gᵃᵇ)**` with the
  -- inverse reflexivity iso `(Gᵃᵇ)** ≃ₗ Gᵃᵇ` (`characterModuleReflexive`).
  -- The statement's `ModuleCat.of` uses the canonical `ℤ`-module structure on
  -- `CharacterModule (H²)`, whereas `CharacterModule.congr` produces the
  -- `CharacterModule`-specific one; they agree (`Subsingleton (Module ℤ _)`), so an
  -- `eqToIso` mediates.
  eqToIso (show ModuleCat.of ℤ (CharacterModule (groupCohomology (Rep.trivial ℤ G ℤ) 2)) =
      @ModuleCat.of ℤ _ (CharacterModule (groupCohomology (Rep.trivial ℤ G ℤ) 2)) _
        (CharacterModule.instModule ℤ (groupCohomology (Rep.trivial ℤ G ℤ) 2)) from by
    congr 1; exact Subsingleton.elim _ _) ≪≫
  ((CharacterModule.congr (chain.trans toChar)).trans
    (characterModuleReflexive (Additive (Group.Abelianization G))).symm).toModuleIso

/-!
## Profinite version (`foundations:H-2-ab`, third clause) — deferred

For profinite `G`, the blueprint asserts `H²(G, ℤ)^∨ ≅ Gᵃᵇ` where
`Gᵃᵇ = G/‾[G,G]‾` uses the *closure* of the commutator subgroup and `(-)^∨` is
the Pontryagin dual, and `Hⁿ` is *continuous* profinite group cohomology. Stating
this faithfully requires the profinite cohomology functor and the profinite
Pontryagin dual from Part 7 (`ProfiniteCohomology`), which the foundations part
must not reintroduce locally. This clause is filed as child task
`foundations-14-3`; no placeholder is introduced here.
-/

end TateCohomology
