/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.TateChangeOfGroup
import Mathlib.GroupTheory.FiniteAbelian.Basic

attribute [local instance] Fintype.ofFinite

/-!
# Foundations: annihilation by the index and prime-to-order vanishing

This module formalises the two annihilation/vanishing results of the Foundations
part of the blueprint (`sec:foundations`):

* `foundations:annihilation` — for a finite group `G` the order `#G` annihilates
  every Tate cohomology group `Ĥⁿ(G, A)` (`n ∈ ℤ`); more generally, if
  `Ĥⁿ(U, A) = 0` for a subgroup `U ⊆ G` then `[G:U]` annihilates `Ĥⁿ(G, A)`.
  Consequently the higher ordinary cohomology `Hⁿ(G, A)` (`n ≥ 1`) is torsion,
  and when `A` is finitely generated over `ℤ` every `Ĥⁿ(G, A)` is finite.
* `foundations:prime-to-order-vanish` — for a finite group `G`, if multiplication
  by `p` is an automorphism of `A` for every prime `p ∣ #G`, then
  `Ĥⁱ(G, A) = 0` for all `i ∈ ℤ`.

## Scope and status

Only the **finite-group** statements are stated here, over Mathlib's
finite-group Tate cohomology `tateCohomology` (built on `tateComplex`). The
**profinite** claims of these two blueprint nodes — that `Hⁿ(G, A)` (`n ≥ 1`) is
torsion for profinite `G`, and prime-to-order vanishing for profinite `G` in
degrees `i ≥ 1` — are proved in the blueprint by passing to the colimit over
finite layers (`prop:colim-finite`), which belongs to the ProfiniteCohomology
part; they are deferred to a follow-up (`foundations-12-3`) so as not to
reintroduce profinite cohomology locally.

The proofs rest on the corestriction/restriction index identity
`cor ∘ res = [G:U]` in the ordinary range (`foundations:cor-res`) and its Tate
extension to all `n ∈ ℤ` (`foundations:tate-cor-res`); both are still open, so
every proof here is deferred by `sorry -- proof: <child>`.
-/

open CategoryTheory CategoryTheory.Limits groupCohomology

namespace CFT.Foundations

universe u

section Subsingleton

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [Subsingleton G]
variable (A : Rep k G)

/-- For a trivial (subsingleton) acting group the norm `N_G = ∑_{g∈G} ρ g` is the
identity, since `G = {1}` and `ρ 1 = id`. -/
-- blueprint.tex foundations:annihilation (Prop. 1.15): "take U = 1", `N = 𝟙`.
private lemma norm_apply_self (A : Rep k G) (x : A) : A.ρ.norm x = x := by
  have : Unique G := uniqueOfSubsingleton (1 : G)
  change (∑ g : G, A.ρ g) x = x
  rw [LinearMap.sum_apply, Fintype.sum_unique]
  simp [show (default : G) = 1 from Subsingleton.elim _ _]

/-- For a subsingleton group the concrete norm `A_G → Aᴳ` is surjective: every
invariant `y` is hit by the coinvariant class of `y` (`N_G y = y`). -/
private instance : Epi (normCoinvariantsToInvariants A) := by
  rw [ModuleCat.epi_iff_surjective]
  intro y
  refine ⟨Representation.Coinvariants.mk A.ρ (y : A), ?_⟩
  apply Subtype.ext
  change A.ρ.norm (y : A) = (y : A)
  exact norm_apply_self A y

/-- For a subsingleton group the concrete norm `A_G → Aᴳ` is injective: on
coinvariant classes it acts as `N_G = id`, so `[x] ↦ 0` forces `x = 0`. -/
private instance : Mono (normCoinvariantsToInvariants A) := by
  rw [ModuleCat.mono_iff_injective]
  intro a b hab
  induction a using Representation.Coinvariants.induction_on with
  | h u =>
    induction b using Representation.Coinvariants.induction_on with
    | h v =>
      have hu : ((normCoinvariantsToInvariants A) (Representation.Coinvariants.mk A.ρ u) : A)
          = A.ρ.norm u := rfl
      have hv : ((normCoinvariantsToInvariants A) (Representation.Coinvariants.mk A.ρ v) : A)
          = A.ρ.norm v := rfl
      have : A.ρ.norm u = A.ρ.norm v := by
        have := congrArg (Subtype.val) hab
        rw [hu, hv] at this; exact this
      rw [norm_apply_self, norm_apply_self] at this
      exact congrArg (Representation.Coinvariants.mk A.ρ) this

instance : Epi (tateH0Norm A) := by unfold tateH0Norm; infer_instance

instance : Mono (tateH0Norm A) := by unfold tateH0Norm; infer_instance

/-- **Vanishing of Tate cohomology for the trivial group.** If the acting group
`G` is trivial (subsingleton) then `Ĥⁿ(G, A) = 0` for every `n ∈ ℤ`.

Blueprint proof (`foundations:annihilation`, "take U = 1"): the norm map is the
identity, so `Ĥ⁰ = coker N = 0` and `Ĥ⁻¹ = ker N = 0`; ordinary group
(co)homology vanishes in every nonzero degree for the trivial group. -/
-- blueprint.tex foundations:annihilation (Prop. 1.15)
theorem isZero_tateCohomology_of_subsingleton (A : Rep k G) (n : ℤ) :
    IsZero (tateCohomology A n) := by
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · -- `n < 0`: either `n = -1` (`Ĥ⁻¹ = ker N`) or `n ≤ -2` (group homology).
    rcases eq_or_lt_of_le (show n ≤ -1 by omega) with hm1 | hlt
    · subst hm1
      exact (isZero_kernel_of_mono (tateH0Norm A)).of_iso (tateCohomologyNegOneIso A)
    · -- `n ≤ -2`: write `n = -(k+1+1)` and use `Ĥⁿ ≅ H_{k+1}`.
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = -n - 2 := ⟨(-n - 2).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hmn : n = -((k + 1 : ℕ) + 1) := by push_cast; omega
      exact (isZero_groupHomology_succ_of_subsingleton (A := A) k).of_iso
        (tateCohomologyIsoGroupHomology A n (k + 1) hmn)
  · -- `n = 0`: `Ĥ⁰ = coker N = 0`.
    exact (isZero_cokernel_of_epi (tateH0Norm A)).of_iso (tateCohomologyIsoNormQuotient A)
  · -- `n > 0`: write `n = k+1` and use `Ĥⁿ ≅ Hⁿ`.
    lift n to ℕ using hpos.le with m
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by exact_mod_cast hpos.ne')
    exact (isZero_groupCohomology_succ_of_subsingleton A k).of_iso
      (tateCohomologyIsoGroupCohomology A (k + 1))

end Subsingleton

section Finite

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- **Annihilation by the index** (finite `G`). If a subgroup `U ⊆ G` has
`Ĥⁿ(U, A) = 0`, then multiplication by the index `[G:U]` is zero on `Ĥⁿ(G, A)`.

Blueprint proof: `cor^U_G ∘ res^G_U = [G:U]` on the full Tate range
(`foundations:tate-cor-res`); if `Ĥⁿ(U, A) = 0` then `res^G_U = 0`, so `[G:U]`
acts as `0`. -/
-- blueprint.tex foundations:annihilation (Prop. 1.15)
theorem index_smul_tateCohomology (A : Rep k G) {U : Subgroup G} [Finite U] (n : ℤ)
    (hU : IsZero (tateCohomology (Rep.res U.subtype A) n)) (x : tateCohomology A n) :
    U.index • x = 0 := by
  -- `res^G_U` lands in a zero object, hence is the zero morphism.
  have hres : tateRes A U n = 0 := hU.eq_of_tgt _ _
  -- `cor ∘ res = [G:U]` on the full Tate range (`foundations:tate-cor-res`).
  have hcomp := tateCor_comp_tateRes A U n
  rw [hres, Limits.zero_comp] at hcomp
  -- `hcomp : 0 = U.index • 𝟙 (Ĥⁿ(G,A))`; evaluate the endomorphism at `x`.
  have hx := congrArg (fun f : tateCohomology A n ⟶ tateCohomology A n => f.hom x) hcomp
  simpa using hx.symm

section
-- `Fintype.ofFinite` needs priority here: the `⊥` subgroup argument has a competing
-- global `Fintype` instance, and Mathlib's Tate API binds `[Fintype G]` where this
-- file binds `[Finite G]`. Same precedent as `TateChangeOfGroup.lean:569`.
attribute [local instance 10000] Fintype.ofFinite

/-- **`#G` annihilates Tate cohomology** (finite `G`): the order of `G`
annihilates `Ĥⁿ(G, A)` for every `n ∈ ℤ`. This is the special case `U = ⊥` of
`index_smul_tateCohomology`, since `[G : ⊥] = #G` and `Ĥⁿ(1, A) = 0`. -/
-- blueprint.tex foundations:annihilation (Prop. 1.15)
theorem card_smul_tateCohomology (A : Rep k G) (n : ℤ) (x : tateCohomology A n) :
    Fintype.card G • x = 0 := by
  -- `U = ⊥`: `Ĥⁿ(⊥, A) = 0` (trivial group) and `[G : ⊥] = #G`.
  have hbot : IsZero (tateCohomology (Rep.res (⊥ : Subgroup G).subtype A) n) :=
    isZero_tateCohomology_of_subsingleton _ n
  have h := index_smul_tateCohomology A (U := (⊥ : Subgroup G)) n hbot x
  rwa [Subgroup.index_bot, Nat.card_eq_fintype_card] at h

end

set_option linter.unusedFintypeInType false in
/-- **Higher cohomology is torsion** (finite `G`): every element of the ordinary
group cohomology `Hⁿ(G, A)` in degree `n ≥ 1` is annihilated by a positive
integer (namely `#G`). The `[Finite G]` hypothesis (finite `G`) is carried for
faithfulness even though the statement's type only mentions ordinary group
cohomology. -/
-- blueprint.tex foundations:annihilation (Prop. 1.15)
theorem exists_pos_smul_eq_zero_groupCohomology (A : Rep k G) {n : ℕ} (hn : 0 < n)
    (x : groupCohomology A n) : ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  -- transport the `#G`-annihilation of Tate cohomology along `Ĥⁿ ≅ Hⁿ` (`n ≥ 1`).
  refine ⟨Fintype.card G, Fintype.card_pos, ?_⟩
  set iso := tateCohomologyIsoGroupCohomology A n with hiso
  -- `#G` annihilates `iso.inv x` in `Ĥⁿ(G, A)`.
  have hz := card_smul_tateCohomology A (n : ℤ) (iso.inv.hom x)
  -- push through the linear iso `iso.hom` and use `iso.inv ≫ iso.hom = 𝟙`.
  have := congrArg (fun y => iso.hom.hom y) hz
  simp only [map_nsmul, map_zero] at this
  have hinv : iso.hom.hom (iso.inv.hom x) = x := by
    have := iso.inv_hom_id
    exact congrArg (fun f : groupCohomology A n ⟶ groupCohomology A n => f.hom x) this
  rwa [hinv] at this

end Finite

section Vanishing

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

omit [Finite G] in
/-- Auxiliary: if multiplication by every prime factor of `n` is bijective on `A`,
then multiplication by `n` itself is bijective (for `n ≠ 0`). Proof by strong
induction on `n`, splitting off a prime factor `n = p * q`. -/
private theorem bijective_nsmul_of_prime_factors (A : Rep k G) :
    ∀ n : ℕ, n ≠ 0 →
      (∀ p : ℕ, p.Prime → p ∣ n → Function.Bijective (fun a : A => p • a)) →
      Function.Bijective (fun a : A => n • a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn h
    rcases eq_or_ne n 1 with h1 | h1
    · subst h1
      have h1 : (fun a : A => (1 : ℕ) • a) = id := by funext a; simp
      rw [h1]; exact Function.bijective_id
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨q, rfl⟩ := hpd
      have hbp : Function.Bijective (fun a : A => p • a) := h p hp (dvd_mul_right p q)
      have hq0 : q ≠ 0 := by rintro rfl; simp at hn
      have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
      have hqlt : q < p * q := (Nat.lt_mul_iff_one_lt_left hqpos).mpr hp.one_lt
      have hbq : Function.Bijective (fun a : A => q • a) := by
        refine ih q hqlt hq0 (fun p' hp' hp'd => h p' hp' (hp'd.mul_left p))
      have hcomp : (fun a : A => (p * q) • a)
          = (fun a : A => p • a) ∘ (fun a : A => q • a) := by
        funext a; simp [mul_smul]
      rw [hcomp]
      exact hbp.comp hbq

/-- **Vanishing for prime-to-order coefficients** (finite `G`). If multiplication
by `p` is an automorphism of `A` for every prime `p ∣ #G`, then `Ĥⁱ(G, A) = 0`
for all `i ∈ ℤ`.

Blueprint proof: with `m = #G`, multiplication by `m` is an automorphism of `A`
(product of the prime-power automorphisms), hence an isomorphism of `Ĥⁱ(G, A)`;
but `m` annihilates `Ĥⁱ(G, A)` by `foundations:annihilation`, so the group is
zero. -/
-- blueprint.tex foundations:prime-to-order-vanish (Prop. 1.16)
theorem isZero_tateCohomology_of_primeToOrder_bijective (A : Rep k G)
    (h : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → Function.Bijective (fun a : A => p • a))
    (i : ℤ) : IsZero (tateCohomology A i) := by
  -- `m = #G`; multiplication by every prime factor of `m` is bijective on `A`.
  set m := Fintype.card G with hm
  have hm0 : m ≠ 0 := Fintype.card_ne_zero
  -- Hence multiplication by `m` is bijective on `A` (product of prime factors).
  have hbij : Function.Bijective (fun a : A => m • a) :=
    bijective_nsmul_of_prime_factors A m hm0 (by simpa [hm] using h)
  -- The endomorphism `m • 𝟙 A` of `A` in `Rep k G` is therefore an isomorphism.
  have : IsIso (m • 𝟙 A : A ⟶ A) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    have hfun : (⇑(m • 𝟙 A : A ⟶ A) : A → A) = fun a => m • a := by
      funext a
      change (m • 𝟙 A : A ⟶ A).hom a = m • a
      rw [Rep.nsmul_hom, Rep.hom_id, Representation.IntertwiningMap.coe_nsmul,
        Pi.smul_apply]
      simp
    rw [hfun]; exact hbij
  -- Apply the (additive) `n`-th Tate cohomology functor.
  have : (tateCohomologyFunctor (R := k) (G := G) i).Additive := by
    unfold _root_.tateCohomologyFunctor
    infer_instance
  have : IsIso ((tateCohomologyFunctor i).map (m • 𝟙 A : A ⟶ A)) := inferInstance
  have hmap : (tateCohomologyFunctor i).map (m • 𝟙 A : A ⟶ A)
      = m • 𝟙 (tateCohomology A i) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rw [hmap, ConcreteCategory.isIso_iff_bijective] at this
  -- The induced map is `x ↦ m • x`, which is injective; but `m` annihilates
  -- `Ĥⁱ(G, A)` (`card_smul_tateCohomology`), so the module is a singleton.
  have hinj := this.injective
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : tateCohomology A i, z = 0 := by
    intro z
    have hz : m • z = 0 := by rw [hm]; exact card_smul_tateCohomology A i z
    apply hinj
    simp [hz]
  rw [key x, key y]

end Vanishing

section Finiteness

variable {G : Type} [Group G] [Finite G]

/-- Each term of the Tate complex is finitely generated over `ℤ` when the
coefficients `A` are: the nonnegative terms are `((Fin m → G) → A)` (a finite
product of copies of `A`, `G` being finite) and the negative terms are
`((Fin m → G) →₀ A)` (finitely supported on a finite type). -/
private lemma finite_tateComplex_X (A : Rep ℤ G) [Module.Finite ℤ A] :
    ∀ n : ℤ, Module.Finite ℤ ((tateComplex A).X n)
  | (m : ℕ) => by
      have h : (tateComplex A).X (m : ℤ) = (inhomogeneousCochains A).X m := rfl
      rw [h]
      -- `ℤ`-module structure is unique (`Subsingleton (Module ℤ _)`), so the
      -- diamond between the `Rep`'s module and `AddCommGroup.toIntModule` is
      -- irrelevant; discharge the residual instance equalities by subsingleton.
      convert (Module.Finite.pi : Module.Finite ℤ ((Fin m → G) → ↑A)) using 2 <;>
        first | rfl | exact Subsingleton.elim _ _
  | .negSucc m => by
      have h : (tateComplex A).X (Int.negSucc m) = (groupHomology.inhomogeneousChains A).X m :=
        rfl
      rw [h]
      convert (Module.Finite.finsupp : Module.Finite ℤ ((Fin m → G) →₀ ↑A)) using 2 <;>
        first | rfl | exact Subsingleton.elim _ _

/-- A finitely generated `ℤ`-module annihilated by a fixed positive integer `c`
is finite. This is the abstract shell of the finiteness argument, stated over a
generic module so that its (compiled) proof does not force expensive unfolding of
the `ModuleCat` carrier at the application site. -/
private theorem finite_of_fg_of_nsmul_eq_zero {M : Type*} [AddCommGroup M] [AddGroup.FG M]
    {c : ℕ} (hc : 0 < c) (h : ∀ x : M, c • x = 0) : Finite M :=
  AddCommGroup.finite_of_fg_isAddTorsion M fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c, hc, h x⟩

/-- **Finiteness of Tate cohomology** (finite `G`, finitely generated
coefficients). If `A` is finitely generated over `ℤ`, then `Ĥⁿ(G, A)` is finite
for every `n ∈ ℤ`.

Blueprint proof: compute Tate cohomology from the complete standard resolution
`X_• = X_•(G, ℤ)`, whose terms are finitely generated free `ℤ[G]`-modules;
each cochain group `Hom_G(Xₙ, A)` is then finitely generated over `ℤ`, so the
subquotient `Ĥⁿ(G, A)` is finitely generated; being also `#G`-torsion
(`card_smul_tateCohomology`), it is finite. -/
-- blueprint.tex foundations:annihilation (Prop. 1.15)
theorem finite_tateCohomology (A : Rep ℤ G) [Module.Finite ℤ A] (n : ℤ) :
    Finite (tateCohomology A n) := by
  have : ∀ m : ℤ, Module.Finite ℤ ((tateComplex A).X m) := finite_tateComplex_X A
  -- The `n`-cycles form a submodule (via the mono `iCycles`) of the f.g. term
  -- `(tateComplex A).X n`; over the Noetherian ring `ℤ` they are again f.g.
  have hcyc : Module.Finite ℤ ((tateComplex A).cycles n) :=
    Module.Finite.of_injective ((tateComplex A).iCycles n).hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
  -- Tate cohomology `Ĥⁿ(G, A) = homology n` is a quotient (via the epi
  -- `homologyπ`) of those cycles, hence finitely generated over `ℤ`.
  have hfin : Module.Finite ℤ (tateCohomology A n) := by
    rw [tateCohomology_def]
    exact Module.Finite.of_surjective ((tateComplex A).homologyπ n).hom
      ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  -- Pass to the module-free statement `AddGroup.FG` (the `ℤ`-module structure is
  -- unique, so the diamond is harmless), then combine with `#G`-torsion.
  have hfg : AddGroup.FG (tateCohomology A n) :=
    Module.Finite.iff_addGroup_fg.mp
      (by convert hfin using 2; first | rfl | exact Subsingleton.elim _ _)
  -- It is `#G`-torsion by `card_smul_tateCohomology`, and a finitely generated
  -- torsion `ℤ`-module is finite.
  exact finite_of_fg_of_nsmul_eq_zero (Fintype.card_pos (α := G))
    (card_smul_tateCohomology A n)

end Finiteness

end CFT.Foundations
