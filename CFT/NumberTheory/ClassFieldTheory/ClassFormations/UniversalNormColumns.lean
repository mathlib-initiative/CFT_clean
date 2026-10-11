/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Coinvariants
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UniversalNorms

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor


/-!
# Part 9: Universal-norm column short exact sequences

For an open normal subgroup `U ⊴ G` of a profinite group `G` and a discrete
`G`-module `C : Rep k G`, the finite group `G/U` acts on the layer
`C^U = Rep.quotientToInvariants C U`.  Applying the finite-group Tate short exact sequences of
`\label{foundations:tate-def}` to this action gives the universal-norm columns
(`\label{cf:universal-norms-limit}` / `\label{cf:universal-norms}`,
blueprint.tex ~7250–7295).

## Degree-0 column

  `0 → N_{G/U}C^U → (C^U)^{G/U} → Θ⁰(G/U, C^U) → 0`,

the defining quotient sequence of the finite-group degree-0 Tate group
`Ĥ⁰(G/U, C^U) = (C^U)^{G/U} / N_{G/U}C^U`.  The middle term `(C^U)^{G/U}` is
*canonically* the `G`-invariants `C^G = invariants C.ρ`; all three modules carry
the trivial `G/U`-action, packaged via `Rep.trivialFunctor`.

## Degree-`(-1)` column

  `0 → I_{G/U}C^U → ₙC^U → Ĥ⁻¹(G/U, C^U) → 0`,

where `ₙC^U = normKer` is the norm kernel `{}_{N_{G/U}}C^U ⊆ C^U`,
`I_{G/U}C^U = augSub` is the augmentation submodule (with
`augSub ≤ normKer` via `augSub_le_normKer`), and the quotient is the
finite-group degree-`(-1)` Tate object
`Ĥ⁻¹(G/U, C^U) = ₙC^U / I_{G/U}C^U = layerTateNegOne`.  These carry the residual
`G/U`-action on subrepresentations / quotients of `C^U`.

## Main definitions

* `ClassFieldTheory.subQuotSESModule S` — the tautological module short exact
  sequence `0 → S → M → M ⧸ S → 0` with its `ShortComplex.ShortExact` proof.
* `ClassFieldTheory.normColumnZero A U : ShortComplex (Rep k (G ⧸ U))` — the
  degree-0 universal-norm column as trivial `G/U`-representations, together with
  `normColumnZero_shortExact`.
  -- blueprint.tex cf:universal-norms-limit (degree-0 column)
* `ClassFieldTheory.normKerRep A U` — the norm kernel `ₙC^U` as a
  subrepresentation of `C^U = Rep.quotientToInvariants A U`.
  -- blueprint.tex cf:universal-norms (`ₙC^U` as a `G/U`-module)
* `ClassFieldTheory.negOneColumn A U : ShortComplex (Rep k (G ⧸ U))` — the
  degree-`(-1)` column `0 → I_{G/U}C^U → ₙC^U → Ĥ⁻¹(G/U, C^U) → 0`, together with
  `negOneColumn_shortExact`.
  -- blueprint.tex cf:universal-norms-limit (degree `-1` column SES)

## Reuse

`skeleton.md` tags `cf:universal-norms` as `build`. We reuse `layerNorm`,
`normImage`, `layerTateZero`, `normKer`, `augSub`, `augSub_le_normKer`,
`layerTateNegOne` from `CFT/ClassFormations/UniversalNorms.lean`, the
tautological module exactness `LinearMap.exact_subtype_mkQ`, `Rep.trivialFunctor`
(exact, being both a left and a right adjoint) for the degree-0 column, and the
subrepresentation / quotient representation API
`Rep.subrepresentation` / `Rep.subtype` / `Rep.quotient` / `Rep.mkQ` reflected
through the (exact, faithful) forgetful functor
`forget₂ (Rep k (G ⧸ U)) (ModuleCat k)` for the degree-`(-1)` column.
-/

@[expose] public section

open CategoryTheory Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k : Type u} [CommRing k]

/-- The tautological module short complex `0 → S → M → M ⧸ S → 0` for a submodule
`S ⊆ M`, with `Submodule.subtype` and `Submodule.mkQ`. -/
@[implicit_reducible]
noncomputable def subQuotSESModule {M : Type u} [AddCommGroup M] [Module k M]
    (S : Submodule k M) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (ModuleCat.ofHom S.subtype) (ModuleCat.ofHom S.mkQ)
    (by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
        ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero S).2 x.2)

/-- The tautological module sequence `0 → S → M → M ⧸ S → 0` is short exact:
`S.subtype` is injective, `S.mkQ` is surjective, and they are exact in the middle
(`LinearMap.exact_subtype_mkQ`). -/
lemma subQuotSESModule_shortExact {M : Type u} [AddCommGroup M] [Module k M]
    (S : Submodule k M) : (subQuotSESModule S).ShortExact where
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    exact Subtype.val_injective
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    exact Submodule.mkQ_surjective _
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    (LinearMap.exact_subtype_mkQ S)

/-- **Functoriality of `subQuotSESModule`.** A linear map `ψ : MA → MB` carrying a
submodule `SA` into `SB` (`SA ≤ SB.comap ψ`) induces a morphism of the
tautological short complexes `subQuotSESModule SA ⟶ subQuotSESModule SB`: `ψ`
restricted to the submodules, `ψ` itself on the middle, and the induced quotient
map `Submodule.mapQ`.  Both squares commute definitionally. -/
noncomputable def subQuotSESModuleMap {MA MB : Type u} [AddCommGroup MA] [Module k MA]
    [AddCommGroup MB] [Module k MB] (SA : Submodule k MA) (SB : Submodule k MB)
    (ψ : MA →ₗ[k] MB) (h : SA ≤ SB.comap ψ) :
    subQuotSESModule SA ⟶ subQuotSESModule SB where
  τ₁ := ModuleCat.ofHom (ψ.restrict (fun _ hx => h hx))
  τ₂ := ModuleCat.ofHom ψ
  τ₃ := ModuleCat.ofHom (Submodule.mapQ SA SB ψ h)
  comm₁₂ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rfl
  comm₂₃ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rfl

section

variable {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

-- `Rep.trivialFunctor k H` is a left adjoint (`invariantsAdjunction`) and a right
-- adjoint (`coinvariantsAdjunction`), hence preserves finite (co)limits, hence is
-- exact; this transports a module SES into `Rep k H`.
noncomputable instance trivialFunctorPreservesFiniteLimits (H : Type u) [Group H] :
    PreservesFiniteLimits (Rep.trivialFunctor k H) :=
  (Rep.coinvariantsAdjunction k H).rightAdjoint_preservesLimits.preservesFiniteLimits.{u,u} _

noncomputable instance trivialFunctorPreservesFiniteColimits (H : Type u) [Group H] :
    PreservesFiniteColimits (Rep.trivialFunctor k H) :=
  (Rep.invariantsAdjunction k H).leftAdjoint_preservesColimits.preservesFiniteColimits.{u,u} _

/-- The degree-0 universal-norm column at the *module* level:
`0 → N_{G/U}C^U → C^G → Θ⁰(G/U, C^U) → 0`, where the left term is the norm image
inside `C^G = invariants A.ρ` (its comap along `(invariants A.ρ).subtype`), the
middle is `C^G = (C^U)^{G/U}`, and the quotient is `layerTateZero A U`.
-- blueprint.tex cf:universal-norms-limit (degree-0 column, module level) -/
noncomputable def normColumnZeroModule (A : Rep k G) (U : OpenNormalSubgroup G) :
    ShortComplex (ModuleCat.{u} k) :=
  subQuotSESModule ((normImage A U).comap (invariants A.ρ).subtype)

/-- The **degree-0 universal-norm column** as a short complex of *trivial*
`G/U`-representations:

  `0 → N_{G/U}C^U → (C^U)^{G/U} → Θ⁰(G/U, C^U) → 0`.

The middle term is the `G`-invariants `C^G = invariants A.ρ`, canonically the
`G/U`-invariants `(C^U)^{G/U}`; the left term is the norm image
`N_{G/U}C^U = normImage A U` viewed inside `C^G`; the quotient is the
finite-group degree-0 Tate group `Ĥ⁰(G/U, C^U) = layerTateZero A U`.  All three
carry the trivial `G/U`-action, so this is `Rep.trivialFunctor` applied to
`normColumnZeroModule`.
-- blueprint.tex cf:universal-norms-limit (degree-0 column) -/
noncomputable def normColumnZero (A : Rep k G) (U : OpenNormalSubgroup G) :
    ShortComplex (Rep k (G ⧸ U.toSubgroup)) :=
  (Rep.trivialFunctor k (G ⧸ U.toSubgroup)).mapShortComplex.obj (normColumnZeroModule A U)

/-- The degree-0 universal-norm column is short exact in `Rep k (G/U)`: it is the
image under the exact functor `Rep.trivialFunctor` of the tautological module
short exact sequence `subQuotSESModule` of `foundations:tate-def` in degree 0.
-- blueprint.tex cf:universal-norms-limit (degree-0 column, `.ShortExact`) -/
lemma normColumnZero_shortExact (A : Rep k G) (U : OpenNormalSubgroup G) :
    (normColumnZero A U).ShortExact :=
  (subQuotSESModule_shortExact _).map_of_exact (Rep.trivialFunctor k (G ⧸ U.toSubgroup))

/-- The middle term of the degree-0 column is the trivial `G/U`-representation on
`C^G = (C^U)^{G/U} = invariants A.ρ`. -/
@[simp] lemma normColumnZero_X₂ (A : Rep k G) (U : OpenNormalSubgroup G) :
    (normColumnZero A U).X₂
      = Rep.trivial k (G ⧸ U.toSubgroup) (invariants A.ρ) := rfl

/-- The quotient term of the degree-0 column is the trivial `G/U`-representation on
the finite-group degree-0 Tate group `layerTateZero A U`. -/
@[simp] lemma normColumnZero_X₃ (A : Rep k G) (U : OpenNormalSubgroup G) :
    (normColumnZero A U).X₃
      = Rep.trivial k (G ⧸ U.toSubgroup) (layerTateZero A U) := rfl

/-- The norm kernel `ₙC^U = {}_{N_{G/U}}C^U = ker N_{G/U}` is invariant under the
`G/U`-action on `C^U`: `N_{G/U}(σ·x) = N_{G/U}(x)` (`Representation.norm_self_apply`),
so `N_{G/U}(σ·x) = 0` whenever `N_{G/U}(x) = 0`. -/
-- blueprint.tex cf:universal-norms (`ₙC^U` is a `G/U`-submodule)
theorem normKer_le_comap (A : Rep k G) (U : OpenNormalSubgroup G)
    (g : G ⧸ U.toSubgroup) :
    normKer A U ≤ (normKer A U).comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g) := by
  intro x hx
  rw [normKer, LinearMap.mem_ker] at hx
  rw [Submodule.mem_comap, normKer, LinearMap.mem_ker, layerNorm,
    Representation.norm_self_apply]
  exact hx

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The augmentation submodule `I_{G/U}C^U = augSub` is invariant under the
`G/U`-action on `C^U`: `σ·(τ·x - x) = (στ·x - x) - (σ·x - x)`, a difference of
generators of `augSub`. -/
-- blueprint.tex cf:universal-norms (`I_{G/U}C^U` is a `G/U`-submodule)
theorem augSub_le_comap (A : Rep k G) (U : OpenNormalSubgroup G)
    (g : G ⧸ U.toSubgroup) :
    augSub A U ≤ (augSub A U).comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g) := by
  rw [augSub, Representation.Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨h, x⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  have hmul : (Rep.quotientToInvariants A U.toSubgroup).ρ g
      ((Rep.quotientToInvariants A U.toSubgroup).ρ h x)
      = (Rep.quotientToInvariants A U.toSubgroup).ρ (g * h) x := by
    rw [map_mul]; rfl
  have e : (Rep.quotientToInvariants A U.toSubgroup).ρ g
      ((Rep.quotientToInvariants A U.toSubgroup).ρ h x - x)
      = ((Rep.quotientToInvariants A U.toSubgroup).ρ (g * h) x - x)
        - ((Rep.quotientToInvariants A U.toSubgroup).ρ g x - x) := by
    rw [map_sub, hmul]; abel
  rw [e]
  exact sub_mem
    (Representation.Coinvariants.sub_mem_ker
      (ρ := (Rep.quotientToInvariants A U.toSubgroup).ρ) (g * h) x)
    (Representation.Coinvariants.sub_mem_ker
      (ρ := (Rep.quotientToInvariants A U.toSubgroup).ρ) g x)

/-- The norm kernel `ₙC^U` as a subrepresentation of `C^U = Rep.quotientToInvariants A U`. -/
-- blueprint.tex cf:universal-norms (`ₙC^U` as a `G/U`-module)
@[implicit_reducible]
noncomputable def normKerRep (A : Rep k G) (U : OpenNormalSubgroup G) :
    Rep k (G ⧸ U.toSubgroup) :=
  Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) (normKer A U)
    (normKer_le_comap A U)

/-- The augmentation submodule `I_{G/U}C^U`, viewed inside the norm kernel `ₙC^U`
(via `augSub ≤ normKer`, `augSub_le_normKer`), as a submodule of `normKerRep`.
This is the submodule whose quotient is `layerTateNegOne = Ĥ⁻¹(G/U, C^U)`. -/
@[implicit_reducible]
noncomputable def augInNormKer (A : Rep k G) (U : OpenNormalSubgroup G) :
    Submodule k (normKerRep A U) :=
  (augSub A U).comap (normKer A U).subtype

/-- The residual `G/U`-action on `ₙC^U` preserves `I_{G/U}C^U` (as a submodule of
`ₙC^U`), because it preserves `I_{G/U}C^U` inside `C^U` (`augSub_le_comap`). -/
theorem augInNormKer_le_comap (A : Rep k G) (U : OpenNormalSubgroup G)
    (g : G ⧸ U.toSubgroup) :
    augInNormKer A U ≤ (augInNormKer A U).comap ((normKerRep A U).ρ g) := by
  intro x hx
  have hx1 : (x.1 : Rep.quotientToInvariants A U.toSubgroup) ∈ augSub A U := hx
  change ((normKerRep A U).ρ g x).1 ∈ augSub A U
  -- `((normKerRep A U).ρ g x).1 = (Rep.quotientToInvariants A U.toSubgroup).ρ g x.1`
  -- definitionally
  have e : ((normKerRep A U).ρ g x).1
      = (Rep.quotientToInvariants A U.toSubgroup).ρ g x.1 := rfl
  rw [e]
  exact augSub_le_comap A U g hx1

/-- The degree-`(-1)` **universal-norm column** as a short complex of
`G/U`-representations:

  `0 → I_{G/U}C^U → ₙC^U → Ĥ⁻¹(G/U, C^U) → 0`,

with `f = ` inclusion of the augmentation submodule into the norm kernel and
`g = ` quotient map onto `layerTateNegOne = ₙC^U / I_{G/U}C^U`. The middle term
is `normKerRep = ₙC^U`; the outer terms are the subrepresentation
`I_{G/U}C^U ⊆ ₙC^U` and the induced quotient representation `Ĥ⁻¹(G/U, C^U)`
(whose carrier is definitionally `layerTateNegOne A U`). -/
-- blueprint.tex cf:universal-norms-limit (degree `-1` column SES; foundations:tate-def deg -1)
@[implicit_reducible]
noncomputable def negOneColumn (A : Rep k G) (U : OpenNormalSubgroup G) :
    ShortComplex (Rep k (G ⧸ U.toSubgroup)) :=
  ShortComplex.mk
    (Rep.subtype (normKerRep A U) (augInNormKer A U) (augInNormKer_le_comap A U))
    (Rep.mkQ (normKerRep A U) (augInNormKer A U) (augInNormKer_le_comap A U))
    (by
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).2 x.2)

/-- The middle term of the degree-`(-1)` column is the norm kernel `ₙC^U`. -/
@[simp]
theorem negOneColumn_X₂ (A : Rep k G) (U : OpenNormalSubgroup G) :
    (negOneColumn A U).X₂ = normKerRep A U :=
  rfl

/-- The right term of the degree-`(-1)` column has carrier `layerTateNegOne`, the
finite-group degree-`(-1)` Tate object `Ĥ⁻¹(G/U, C^U) = ₙC^U / I_{G/U}C^U`. -/
theorem negOneColumn_X₃_V (A : Rep k G) (U : OpenNormalSubgroup G) :
    (negOneColumn A U).X₃.V = ModuleCat.of k (layerTateNegOne A U) :=
  rfl

/-- **The degree-`(-1)` universal-norm column is short exact.** This is the
defining quotient short exact sequence of `layerTateNegOne = Ĥ⁻¹(G/U, C^U)`
(`\label{foundations:tate-def}` in degree `-1`): the inclusion
`I_{G/U}C^U ↪ ₙC^U` is injective, the quotient map `ₙC^U ↠ Ĥ⁻¹(G/U, C^U)` is
surjective, and `range (incl) = ker (proj)`. Exactness is reflected through the
exact faithful forgetful functor to modules, where the sequence is the standard
`LinearMap.exact_subtype_mkQ`. -/
-- blueprint.tex cf:universal-norms-limit / foundations:tate-def (deg -1 defining SES)
theorem negOneColumn_shortExact (A : Rep k G) (U : OpenNormalSubgroup G) :
    (negOneColumn A U).ShortExact := by
  have hmono : Mono (negOneColumn A U).f := by
    rw [Rep.mono_iff_injective]
    exact Submodule.injective_subtype _
  have hepi : Epi (negOneColumn A U).g := by
    rw [Rep.epi_iff_surjective]
    exact Submodule.mkQ_surjective _
  have hexact : (negOneColumn A U).Exact := by
    apply Functor.reflects_exact_of_faithful (forget₂ (Rep k (G ⧸ U.toSubgroup)) (ModuleCat k))
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact LinearMap.exact_subtype_mkQ (augInNormKer A U)
  exact { mono_f := hmono, epi_g := hepi, exact := hexact }

/-! ### Coefficient functoriality of the universal-norm columns

A morphism of `G`-modules `f : A ⟶ B` induces morphisms of the finite-layer
universal-norm columns as `ShortComplex (Rep k (G⧸U))`
(`\label{cf:universal-norms-limit}`, blueprint.tex ~7250–7295): the columns are
functorial in the coefficient module.  The layer functoriality is the layer
coefficient map `fixedRepMap` from the profinite-cohomology layer
(`profinite-cohom:tate-profinite`); the norm/augmentation components commute with
it because `fixedRepMap` is a `Rep` morphism, hence commutes with the finite-layer
norm `N_{G/U}` and with the augmentation generators `σ·a - a`. -/

section NormNaturality

-- `Fintype` out of `[Finite]` for the norm: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance`, scoped to this one statement, is `instanceReducible`, so it unfolds
-- at `.implicit` transparency and the statement stays defeq-interchangeable with the
-- `Fintype.ofFinite _` / `fintypeQuotient` instances consumers supply.
noncomputable local instance instFintypeOfFiniteUniversalNormColumns (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

/-- **Norm naturality.** A morphism of representations of a *finite* group
commutes with the norm `N = ∑_g ρ g`, since it commutes with each `ρ g`. -/
-- blueprint.tex cf:universal-norms (functoriality of `N_{G/U}` in the coefficients)
theorem hom_norm_apply {H : Type u} [Group H] [Finite H] {X Y : Rep k H}
    (φ : X ⟶ Y) (x : X) :
    φ.hom (Representation.norm X.ρ x) = Representation.norm Y.ρ (φ.hom x) := by
  simp only [Representation.norm, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun g _ => Rep.hom_comm_apply φ g x

end NormNaturality

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The layer coefficient map `fixedRepMap` is, on underlying elements, just
`f.hom` restricted to the `U`-fixed points. -/
theorem fixedRepMap_val (A B : Rep k G) (f : A ⟶ B) (U : OpenNormalSubgroup G)
    (y : Rep.quotientToInvariants A U.toSubgroup) :
    (((fixedRepMap A B f U.toSubgroup).hom y : Rep.quotientToInvariants B U.toSubgroup) : B)
      = f.hom (y : A) := rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **Levelwise middle-exactness of the invariants (fixed-point) functor.**
For a complex `A →ⁱ B →ʲ C` of `G`-representations that is exact in the middle at
the module level (`hexact`) with `i` a monomorphism (`hmono`), the induced
coefficient maps on the `U`-fixed layers are exact in the middle:
`ker(fixedRepMap j) = range(fixedRepMap i)` on `B^U`.  This is left-exactness of
the invariants functor applied to the exact module sequence `0 → A → B → C`; it
is derived purely from `hexact`/`hmono`/`hij` with NO divisibility,
`\UN`-surjectivity, or compactness input, so it is firewall-clean and
`hdiv`-free.  (Extracted from the inline `hmid` of `NegOneUNColumnLimitExact`
so the firewall-clean `cf:tate-les-lc`(i) crux can cite it directly; task
`…-steering-3-1-2-1`, Session 9.) -/
-- blueprint.tex cf:tate-les-lc(i) (levelwise fixed-point middle-exactness)
theorem fixedRepMap_exact (A B C : Rep k G) (i : A ⟶ B) (j : B ⟶ C)
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) :
    Function.Exact (fixedRepMap A B i U.toSubgroup).hom
      (fixedRepMap B C j U.toSubgroup).hom := by
  intro z
  constructor
  · -- `ker ⊆ range`: the `j`-killed `U`-fixed vector `z` pulls back through `i`
    -- (module exactness `hexact`) to a `U`-invariant `a'` (uniqueness `hmono`).
    intro hz
    have hjz : j.hom ((z : Rep.quotientToInvariants B U.toSubgroup) : B) = 0 := by
      have h := congrArg (fun t : Rep.quotientToInvariants C U.toSubgroup => (t : C)) hz
      rw [fixedRepMap_val, ZeroMemClass.coe_zero] at h
      simpa using h
    obtain ⟨a', ha'⟩ := (hexact ((z : Rep.quotientToInvariants B U.toSubgroup) : B)).mp hjz
    have hinv : a' ∈ Representation.invariants (A.ρ.comp U.toSubgroup.subtype) := by
      rw [Representation.mem_invariants]
      intro g
      apply hmono
      change i.hom (A.ρ (g : G) a') = i.hom a'
      rw [Rep.hom_comm_apply i (g : G) a']
      exact ha' ▸ (z : Rep.quotientToInvariants B U.toSubgroup).2 g
    refine ⟨⟨a', hinv⟩, ?_⟩
    apply Subtype.ext
    rw [fixedRepMap_val]
    exact ha'
  · -- `range ⊆ ker`: immediate from the complex hypothesis `i ≫ j = 0`.
    rintro ⟨w, rfl⟩
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, fixedRepMap_val, fixedRepMap_val]
    have hcomp := congrArg
      (fun m : A ⟶ C => m.hom ((w : Rep.quotientToInvariants A U.toSubgroup) : A)) hij
    simpa using hcomp

/-- **The norm image is functorial**: `f.hom` maps `N_{G/U}C^U` into `N_{G/U}D^U`,
since `f.hom (N_{G/U} y) = N_{G/U} (fixedRepMap f y)` (`hom_norm_apply`). -/
-- blueprint.tex cf:universal-norms-limit (functoriality of the norm image)
theorem fhom_mem_normImage (A B : Rep k G) (f : A ⟶ B) (U : OpenNormalSubgroup G)
    {c : A} (hc : c ∈ normImage A U) : f.hom c ∈ normImage B U := by
  rw [normImage, Submodule.mem_map] at hc
  obtain ⟨z, hz, rfl⟩ := hc
  rw [LinearMap.mem_range] at hz
  obtain ⟨y, rfl⟩ := hz
  rw [normImage, Submodule.mem_map]
  refine ⟨layerNorm B U ((fixedRepMap A B f U.toSubgroup).hom y),
    LinearMap.mem_range_self _ _, ?_⟩
  have hnat : layerNorm B U ((fixedRepMap A B f U.toSubgroup).hom y)
      = (fixedRepMap A B f U.toSubgroup).hom (layerNorm A U y) :=
    (hom_norm_apply (fixedRepMap A B f U.toSubgroup) y).symm
  rw [hnat]
  exact fixedRepMap_val A B f U (layerNorm A U y)

/-- **The degree-0 universal-norm column is functorial in the coefficient module.**
For `f : A ⟶ B`, `f.hom` on `C^G = (C^U)^{G/U}` (the middle term) carries the norm
image `N_{G/U}C^U` into `N_{G/U}D^U` (`fhom_mem_normImage`), hence induces a
morphism of the module-level columns; applying the trivial-representation functor
gives the induced morphism of `ShortComplex (Rep k (G⧸U))`.
-- blueprint.tex cf:universal-norms-limit (degree-0 column functoriality) -/
noncomputable def normColumnZeroMap (A B : Rep k G) (f : A ⟶ B)
    (U : OpenNormalSubgroup G) : normColumnZero A U ⟶ normColumnZero B U :=
  (Rep.trivialFunctor k (G ⧸ U.toSubgroup)).mapShortComplex.map
    (subQuotSESModuleMap
      ((normImage A U).comap (invariants A.ρ).subtype)
      ((normImage B U).comap (invariants B.ρ).subtype)
      (((Rep.invariantsFunctor k G).map f).hom)
      (by
        intro x hx
        simp only [Submodule.mem_comap, Submodule.subtype_apply] at hx ⊢
        exact fhom_mem_normImage A B f U hx))

section

variable [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **The norm kernel is functorial**: `fixedRepMap f` maps `ₙC^U` into `ₙD^U`.
If `N_{G/U} x = 0` then `N_{G/U} (fixedRepMap f x) = fixedRepMap f (N_{G/U} x) = 0`. -/
theorem fixedRepMap_mem_normKer (A B : Rep k G) (f : A ⟶ B) (U : OpenNormalSubgroup G)
    {x : Rep.quotientToInvariants A U.toSubgroup} (hx : x ∈ normKer A U) :
    (fixedRepMap A B f U.toSubgroup).hom x ∈ normKer B U := by
  rw [normKer, LinearMap.mem_ker, layerNorm] at hx ⊢
  rw [← hom_norm_apply, hx, map_zero]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The augmentation submodule is functorial**: `fixedRepMap f` maps `I_{G/U}C^U`
into `I_{G/U}D^U`, carrying each generator `σ·a - a` to `σ·(f a) - f a`. -/
theorem fixedRepMap_mem_augSub (A B : Rep k G) (f : A ⟶ B) (U : OpenNormalSubgroup G)
    {x : Rep.quotientToInvariants A U.toSubgroup} (hx : x ∈ augSub A U) :
    (fixedRepMap A B f U.toSubgroup).hom x ∈ augSub B U := by
  have hle : augSub A U ≤ (augSub B U).comap
      (fixedRepMap A B f U.toSubgroup).hom.toLinearMap := by
    rw [augSub, Representation.Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨h, a⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have e : (fixedRepMap A B f U.toSubgroup).hom.toLinearMap
          ((Rep.quotientToInvariants A U.toSubgroup).ρ h a - a)
        = (Rep.quotientToInvariants B U.toSubgroup).ρ h ((fixedRepMap A B f U.toSubgroup).hom a)
          - (fixedRepMap A B f U.toSubgroup).hom a := by
      rw [map_sub]
      exact congrArg (· - (fixedRepMap A B f U.toSubgroup).hom a)
        (Rep.hom_comm_apply (fixedRepMap A B f U.toSubgroup) h a)
    rw [e]
    exact Representation.Coinvariants.sub_mem_ker
      (ρ := (Rep.quotientToInvariants B U.toSubgroup).ρ) h
      ((fixedRepMap A B f U.toSubgroup).hom a)
  exact hle hx

/-- The induced coefficient map on the norm kernels `ₙC^U ⟶ ₙD^U`, as a morphism of
`G/U`-representations (`normKerRep`). -/
-- blueprint.tex cf:universal-norms-limit (coefficient map on `ₙC^U`)
@[implicit_reducible]
noncomputable def normKerRepMap (A B : Rep k G) (f : A ⟶ B) (U : OpenNormalSubgroup G) :
    normKerRep A U ⟶ normKerRep B U :=
  Rep.ofHom
    { toLinearMap := LinearMap.restrict (fixedRepMap A B f U.toSubgroup).hom.toLinearMap
        (fun _ hx => fixedRepMap_mem_normKer A B f U hx)
      isIntertwining' := fun g => LinearMap.ext fun v =>
        Subtype.ext (Rep.hom_comm_apply (fixedRepMap A B f U.toSubgroup) g v.1) }

omit [TotallyDisconnectedSpace G] in
/-- `normKerRepMap` carries `I_{G/U}C^U` (inside `ₙC^U`) into `I_{G/U}D^U`. -/
theorem normKerRepMap_mem_augInNormKer (A B : Rep k G) (f : A ⟶ B)
    (U : OpenNormalSubgroup G) {x : normKerRep A U} (hx : x ∈ augInNormKer A U) :
    (normKerRepMap A B f U).hom x ∈ augInNormKer B U := by
  have hx1 : (x.1 : Rep.quotientToInvariants A U.toSubgroup) ∈ augSub A U := hx
  change (((normKerRepMap A B f U).hom x).1 : Rep.quotientToInvariants B U.toSubgroup) ∈
    augSub B U
  exact fixedRepMap_mem_augSub A B f U hx1

/-- **The degree-`(-1)` universal-norm column is functorial in the coefficient
module.** `f : A ⟶ B` induces `normKerRepMap` on the norm kernel `ₙC^U` (the middle
term), which preserves the augmentation submodule `I_{G/U}C^U` and hence induces
maps on the sub- and quotient-representation ends; the two squares commute because
both are computed from `normKerRepMap`.
-- blueprint.tex cf:universal-norms-limit (degree `-1` column functoriality) -/
noncomputable def negOneColumnMap (A B : Rep k G) (f : A ⟶ B)
    (U : OpenNormalSubgroup G) : negOneColumn A U ⟶ negOneColumn B U where
  τ₁ := Rep.ofHom
    { toLinearMap := LinearMap.restrict (normKerRepMap A B f U).hom.toLinearMap
        (fun _ hx => normKerRepMap_mem_augInNormKer A B f U hx)
      isIntertwining' := fun g => LinearMap.ext fun v =>
        Subtype.ext (Rep.hom_comm_apply (normKerRepMap A B f U) g v.1) }
  τ₂ := normKerRepMap A B f U
  τ₃ := Rep.ofHom
    { toLinearMap := Submodule.mapQ (augInNormKer A U) (augInNormKer B U)
        (normKerRepMap A B f U).hom.toLinearMap
        (fun _ hx => normKerRepMap_mem_augInNormKer A B f U hx)
      isIntertwining' := fun g => LinearMap.ext fun v =>
        Submodule.Quotient.induction_on _ v fun x =>
          congrArg Submodule.Quotient.mk
            (Rep.hom_comm_apply (normKerRepMap A B f U) g x) }
  comm₁₂ := by
    ext x
    rfl
  comm₂₃ := by
    ext x
    rfl

end

end

end ClassFieldTheory
