/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerShortExact

public import CFT.RepresentationTheory.Homological.ContCohomology.RepForgetExact

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreePresentation

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Part 10: the prime-to-`p` torsion reduction — definitional layer

This module introduces the definitional infrastructure for the `A ⧸ T_{p'}`
reduction of Step 3 of the abstract duality theorem
(blueprint.tex `\label{dual:abstract}` (ii) Step 3, lines ~8522–8541).

For a finitely generated **discrete** `G`-module `A : Rep ℤ G` over a profinite
group and a prime `p`, we introduce:

* `TateCohomology.primeToPTorsion p hp A` — the **prime-to-`p` torsion submodule**
  `T_{p'} ⊆ A`, the `ℤ`-submodule of elements killed by some positive integer
  coprime to `p`. It is `G`-stable (`primeToPTorsion_le_comap`).
* `TateCohomology.primeToPTorsionSubrep p hp A : Rep ℤ G` — `T_{p'}` as a
  sub-`G`-representation of `A` (thin wrapper over `Rep.subrepresentation`).
* `TateCohomology.quotientByPrimeToPTorsion p hp A : Rep ℤ G` — the quotient rep
  `A ⧸ T_{p'}` (thin wrapper over `Rep.quotient`).
* `TateCohomology.primeToPTorsionIncl` / `quotientMap` — the inclusion
  `T_{p'} ⟶ A` and the projection `q : A ⟶ A ⧸ T_{p'}` in `Rep ℤ G`.
* `TateCohomology.primeToPTorsionSES` / `primeToPTorsionSES_shortExact` — the short
  exact sequence `0 → T_{p'} → A → A ⧸ T_{p'} → 0` of `G`-representations,
  packaged as a `ShortComplex (Rep ℤ G)` that is `ShortExact`, exactly the datum
  the profinite Tate LES consumer (`profinite-cohom:tate-les`, see
  `CFT/ProfiniteCohomology/TateLES.lean`) expects.

## Main facts

* `primeToPTorsion_finite` — `T_{p'}` is finite (it is a f.g. torsion
  `ℤ`-module).
* `primeToPTorsion_exists_killedBy` — `T_{p'}` is killed by some positive integer
  `n` with `¬ p ∣ n` (namely its own cardinality, whose prime divisors are all
  `≠ p` by Cauchy's theorem).
* `isDiscrete_primeToPTorsionSubrep` / `isDiscrete_quotientByPrimeToPTorsion` —
  both `T_{p'}` and `A ⧸ T_{p'}` are discrete (they are trivialized by any open
  normal subgroup trivializing `A`).
* `Module.Finite ℤ` for both corners.

## Reuse

The sub- and quotient-representation constructions are Mathlib's
`Rep.subrepresentation`, `Rep.quotient`, `Rep.subtype`, `Rep.mkQ`
(`Mathlib/RepresentationTheory/Rep/Basic.lean`). Discreteness reuses
`TateCohomology.isDiscrete_of_isFixedBy` and
`ContinuousCohomology.exists_openNormal_isFixedBy`. Short-exactness is
reflected from the underlying `ℤ`-modules via `Rep.mono_iff_injective`,
`Rep.epi_iff_surjective`, and `Functor.reflects_exact_of_faithful` for
`forget₂ (Rep ℤ G) (ModuleCat ℤ)`. Finiteness of the torsion uses
`Module.finite_of_fg_torsion`; the prime-to-`p` cardinality uses
`exists_prime_addOrderOf_dvd_card`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Representation
open ContinuousCohomology

namespace TateCohomology

universe u

-- (The source boosted `Rep.hV2` with a file-level `attribute [local instance 100000]`;
-- PORT_STANDARD.md rule 1 forbids file-level attributes. Since Mathlib #44219 `Rep.hV2`
-- already outranks `AddCommGroup.toIntModule` (TechDebt.md §C17, "the `Rep ℤ` diamond").)

/-- Bridge across the `ℤ`-module diamond: from *any* `ℤ`-module structure `i` on
an additive group `M` under which `M` is `Module.Finite`, conclude `AddGroup.FG M`
(a module-instance-free statement). Used to move finiteness proved with the
submodule/quotient `Module ℤ` instance across to the canonical
`AddCommGroup.toIntModule` instance that the group-theoretic finiteness API
(`Module.Finite.iff_addGroup_fg`) expects. All `Module ℤ M` structures are equal
(`AddCommMonoid.subsingletonIntModule`). -/
theorem addGroupFG_of_moduleFinite {M : Type*} [AddCommGroup M] {i : Module ℤ M}
    (h : @Module.Finite ℤ M _ _ i) : AddGroup.FG M := by
  have : @Module.Finite ℤ M _ _ (AddCommGroup.toIntModule M) := by
    rwa [Subsingleton.elim (AddCommGroup.toIntModule M) i]
  exact Module.Finite.iff_addGroup_fg.mp this

/-- Converse bridge across the `ℤ`-module diamond: `AddGroup.FG M` gives
`Module.Finite` for *any* chosen `ℤ`-module structure `i` on `M`. -/
theorem moduleFinite_of_addGroupFG {M : Type*} [AddCommGroup M] (i : Module ℤ M)
    (h : AddGroup.FG M) : @Module.Finite ℤ M _ _ i := by
  have hfin : @Module.Finite ℤ M _ _ (AddCommGroup.toIntModule M) :=
    Module.Finite.iff_addGroup_fg.mpr h
  rwa [Subsingleton.elim (AddCommGroup.toIntModule M) i] at hfin

section Defs

variable {G : Type} [Group G]

/-- **The prime-to-`p` torsion submodule `T_{p'} ⊆ A`.** The `ℤ`-submodule of
elements of `A` killed by some positive integer coprime to `p` — i.e. the torsion
elements whose additive order is prime to `p`. For a finitely generated `A` this
is the prime-to-`p` part of the (finite) torsion subgroup. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`T_{p'} ⊆ A`, the prime-to-`p` torsion subgroup)
def primeToPTorsion (p : ℕ) (hp : p.Prime) (A : Rep ℤ G) : Submodule ℤ A.V where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ n • x = 0}
  zero_mem' := ⟨1, one_pos, fun h => hp.ne_one (Nat.dvd_one.mp h), by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn0, hnp, hnx⟩ ⟨m, hm0, hmp, hmy⟩
    refine ⟨n * m, Nat.mul_pos hn0 hm0, fun h => (hp.dvd_mul.mp h).elim hnp hmp, ?_⟩
    have hx0 : (n * m) • x = 0 := by rw [mul_comm, mul_smul, hnx, smul_zero]
    have hy0 : (n * m) • y = 0 := by rw [mul_smul, hmy, smul_zero]
    rw [smul_add, hx0, hy0, add_zero]
  smul_mem' := by
    rintro c x ⟨n, hn0, hnp, hnx⟩
    exact ⟨n, hn0, hnp, by rw [smul_comm, hnx, smul_zero]⟩

theorem mem_primeToPTorsion {p : ℕ} {hp : p.Prime} {A : Rep ℤ G} {x : A.V} :
    x ∈ primeToPTorsion p hp A ↔ ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ n • x = 0 :=
  Iff.rfl

/-- The prime-to-`p` torsion submodule is `G`-stable: if `n • x = 0` with `n`
prime to `p`, then `n • (ρ g x) = ρ g (n • x) = 0` too. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`T_{p'}` is a sub-`G`-module)
theorem primeToPTorsion_le_comap (p : ℕ) (hp : p.Prime) (A : Rep ℤ G) (g : G) :
    primeToPTorsion p hp A ≤ (primeToPTorsion p hp A).comap (A.ρ g) := by
  intro x hx
  obtain ⟨n, hn0, hnp, hnx⟩ := mem_primeToPTorsion.mp hx
  refine Submodule.mem_comap.mpr (mem_primeToPTorsion.mpr ⟨n, hn0, hnp, ?_⟩)
  rw [← map_nsmul, hnx, map_zero]

/-- **`T_{p'}` as a sub-`G`-representation of `A`.** -/
-- blueprint.tex dual:abstract (ii) Step 3 (the sub-`G`-module `T_{p'}`)
noncomputable abbrev primeToPTorsionSubrep (p : ℕ) (hp : p.Prime) (A : Rep ℤ G) : Rep ℤ G :=
  Rep.subrepresentation A (primeToPTorsion p hp A) (primeToPTorsion_le_comap p hp A)

/-- **The quotient representation `A ⧸ T_{p'}`.** -/
-- blueprint.tex dual:abstract (ii) Step 3 (the quotient `A ⧸ T_{p'}`)
noncomputable abbrev quotientByPrimeToPTorsion (p : ℕ) (hp : p.Prime) (A : Rep ℤ G) : Rep ℤ G :=
  Rep.quotient A (primeToPTorsion p hp A) (primeToPTorsion_le_comap p hp A)

/-- **The inclusion `T_{p'} ⟶ A`** in `Rep ℤ G`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (inclusion of `T_{p'}`)
noncomputable abbrev primeToPTorsionIncl (p : ℕ) (hp : p.Prime) (A : Rep ℤ G) :
    primeToPTorsionSubrep p hp A ⟶ A :=
  Rep.subtype A (primeToPTorsion p hp A) (primeToPTorsion_le_comap p hp A)

/-- **The quotient morphism `q : A ⟶ A ⧸ T_{p'}`** in `Rep ℤ G`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (the quotient map `q`)
noncomputable abbrev quotientMap (p : ℕ) (hp : p.Prime) (A : Rep ℤ G) :
    A ⟶ quotientByPrimeToPTorsion p hp A :=
  Rep.mkQ A (primeToPTorsion p hp A) (primeToPTorsion_le_comap p hp A)

/-- **`A ⧸ T_{p'}` has no prime-to-`p` torsion** (`dual:ii-content` Step 3 opening
move).  After quotienting `A` by its full prime-to-`p` torsion submodule `T_{p'}`,
the quotient `A ⧸ T_{p'}` has trivial prime-to-`p` torsion: if `n • ⟦x⟧ = 0` for
some `n` coprime to `p`, then `n • x ∈ T_{p'}` is killed by some `m` coprime to
`p`, so `(m·n) • x = 0` with `m·n` coprime to `p`, i.e. `x ∈ T_{p'}` and `⟦x⟧ = 0`.
This is exactly the `primeToPTorsion … = ⊥` hypothesis consumed by the global
dual short-exactness provider `dualSC_shortExact_of_pDivisible` (`dual-5-2-2-4-4`),
which needs the cokernel of `Hom(-,C)` applied to `T_{p'} ↪ A` to be `p`-power
torsion (so `Ext¹` vanishes for `p`-divisible `C`). -/
-- blueprint.tex dual:ii-content Step 3 (A/T_{p'} is p-power torsion: no prime-to-p torsion)
theorem primeToPTorsion_quotientByPrimeToPTorsion_eq_bot (p : ℕ) (hp : p.Prime) (A : Rep ℤ G) :
    primeToPTorsion p hp (quotientByPrimeToPTorsion p hp A) = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  induction y using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨n, hn0, hnp, hny⟩ := mem_primeToPTorsion.mp hy
    -- `hny : n • ⟦x⟧ = 0`, so `⟦n • x⟧ = 0`, i.e. `n • x ∈ T_{p'}`.
    have hnx : n • x ∈ primeToPTorsion p hp A := by
      have h0 : (primeToPTorsion p hp A).mkQ (n • x) = 0 := by
        rw [map_nsmul, Submodule.mkQ_apply]; exact hny
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨m, hm0, hmp, hmx⟩ := mem_primeToPTorsion.mp hnx
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact mem_primeToPTorsion.mpr ⟨m * n, Nat.mul_pos hm0 hn0,
      fun h => (hp.dvd_mul.mp h).elim hmp hnp, by rw [mul_smul]; exact hmx⟩

end Defs

section Finite

variable {G : Type} [Group G]

/-- `T_{p'}` is an additive torsion group: every element has finite additive
order. This is the module-instance-free (`nsmul`) form of torsion, which
sidesteps the two competing `Module ℤ` structures on the carrier. -/
theorem primeToPTorsion_isAddTorsion (p : ℕ) (hp : p.Prime) (A : Rep ℤ G) :
    IsAddTorsion (primeToPTorsion p hp A) := by
  intro x
  obtain ⟨n, hn0, _, hnx⟩ := mem_primeToPTorsion.mp x.property
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn0, ?_⟩
  apply Subtype.ext
  simpa using hnx

/-- `T_{p'}` is finitely generated as an additive group (a submodule of the
finitely generated `A`). -/
instance primeToPTorsion_addGroupFG (p : ℕ) (hp : p.Prime) (A : Rep ℤ G)
    [Module.Finite ℤ A.V] : AddGroup.FG (primeToPTorsion p hp A) :=
  addGroupFG_of_moduleFinite (i := Submodule.module _)
    (Module.Finite.iff_fg.2 (IsNoetherian.noetherian _))

/-- **`T_{p'}` is finite.** It is a finitely generated additive torsion group. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`T_{p'}` is a finite `G`-module)
instance primeToPTorsion_finite (p : ℕ) (hp : p.Prime) (A : Rep ℤ G)
    [Module.Finite ℤ A.V] : Finite (primeToPTorsion p hp A) :=
  AddCommGroup.finite_of_fg_isAddTorsion _ (primeToPTorsion_isAddTorsion p hp A)

/-- **`T_{p'}` is killed by some positive integer coprime to `p`.** We take `n` to
be the cardinality of `T_{p'}`: it kills every element by Lagrange, and no prime
element of order `p` can lie in `T_{p'}`, so by Cauchy's theorem `p ∤ #T_{p'}`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`T_{p'}` killed by some `n`, `gcd(n,p)=1`)
theorem primeToPTorsion_exists_killedBy (p : ℕ) (hp : p.Prime) (A : Rep ℤ G)
    [Module.Finite ℤ A.V] :
    ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ∀ x : primeToPTorsion p hp A, n • x = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype (primeToPTorsion p hp A) := Fintype.ofFinite _
  refine ⟨Nat.card (primeToPTorsion p hp A), Nat.card_pos, ?_, ?_⟩
  · -- No prime-to-`p` torsion element has order `p`, so `p ∤ #T_{p'}`.
    intro hdvd
    rw [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card (G := primeToPTorsion p hp A) p hdvd
    obtain ⟨m, _, hmp, hma⟩ := mem_primeToPTorsion.mp a.property
    apply hmp
    have hdvd' : addOrderOf a ∣ m := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      exact Subtype.ext (by simpa using hma)
    rw [ha] at hdvd'
    exact hdvd'
  · -- By Lagrange every element is killed by `#T_{p'}`.
    intro x
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp (addOrderOf_dvd_natCard x)

end Finite

section ShortExact

/-- **The subrepresentation/quotient short exact sequence is short exact.** For a
`G`-stable submodule `W ≤ A`, the sequence `0 → W → A → A ⧸ W → 0` (inclusion and
quotient projection) is short exact in `Rep k G`. Stated at a general commutative
base ring `k` so `forget₂ (Rep k ·) (ModuleCat k)`'s `FunLike` synthesis
elaborates (it fails at a concrete base ring; cf. `resFunctor_shortExact`). -/
theorem subrep_incl_comp_mkQ_eq_zero {k : Type u} [CommRing k] {G : Type} [Group G]
    (A : Rep k G) (W : Submodule k A.V) (hle : ∀ g, W ≤ W.comap (A.ρ g)) :
    Rep.subtype A W hle ≫ Rep.mkQ A W hle = 0 := by
  apply Rep.hom_ext
  ext x
  exact (Submodule.Quotient.mk_eq_zero _).mpr x.property

theorem subrep_quotient_shortExact {k : Type u} [CommRing k] {G : Type} [Group G]
    (A : Rep k G) (W : Submodule k A.V) (hle : ∀ g, W ≤ W.comap (A.ρ g)) :
    (ShortComplex.mk (Rep.subtype A W hle) (Rep.mkQ A W hle)
      (subrep_incl_comp_mkQ_eq_zero A W hle)).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply Functor.reflects_exact_of_faithful (forget₂ (Rep k G) (ModuleCat k))
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact LinearMap.exact_subtype_mkQ W
  · rw [Rep.mono_iff_injective]
    exact Subtype.val_injective
  · rw [Rep.epi_iff_surjective]
    exact W.mkQ_surjective

variable {G : Type} [Group G]

/-- The composite `T_{p'} ⟶ A ⟶ A ⧸ T_{p'}` is zero. -/
theorem primeToPTorsionIncl_comp_quotientMap (p : ℕ) (hp : p.Prime) (A : Rep ℤ G) :
    primeToPTorsionIncl p hp A ≫ quotientMap p hp A = 0 :=
  subrep_incl_comp_mkQ_eq_zero A (primeToPTorsion p hp A) (primeToPTorsion_le_comap p hp A)

/-- **The short exact sequence `0 → T_{p'} → A → A ⧸ T_{p'} → 0`** as a
`ShortComplex (Rep ℤ G)`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (SES `0 → T_{p'} → A → A/T_{p'} → 0`)
@[implicit_reducible]
noncomputable def primeToPTorsionSES (p : ℕ) (hp : p.Prime) (A : Rep ℤ G) :
    ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (primeToPTorsionIncl p hp A) (quotientMap p hp A)
    (primeToPTorsionIncl_comp_quotientMap p hp A)

/-- **The sequence `0 → T_{p'} → A → A ⧸ T_{p'} → 0` is short exact.** This is
exactly the exactness datum the profinite Tate long exact sequence
(`profinite-cohom:tate-les`) consumes. -/
-- blueprint.tex dual:abstract (ii) Step 3 (short exactness of the SES)
theorem primeToPTorsionSES_shortExact (p : ℕ) (hp : p.Prime) (A : Rep ℤ G) :
    (primeToPTorsionSES p hp A).ShortExact :=
  subrep_quotient_shortExact A (primeToPTorsion p hp A) (primeToPTorsion_le_comap p hp A)

end ShortExact

section Discrete

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The action of `A ⧸ T_{p'}` on a coset `mkQ x` is the coset of the action on
`x`. -/
theorem quotientByPrimeToPTorsion_rho_mkQ (p : ℕ) (hp : p.Prime) (A : Rep ℤ G)
    (g : G) (x : A.V) :
    (quotientByPrimeToPTorsion p hp A).ρ g ((primeToPTorsion p hp A).mkQ x)
      = (primeToPTorsion p hp A).mkQ (A.ρ g x) :=
  rfl

-- blueprint.tex dual:abstract (ii) Step 3 (`T_{p'}` discrete, inherited from `A`)
omit [IsTopologicalGroup G] in
/-- **`T_{p'}` is discrete.** For `a ∈ T_{p'}` the stabiliser
`{g | ρ g a = a}` equals the stabiliser `{g | A.ρ g a = a}` of the underlying
element, which is open since `A` is discrete. -/
theorem isDiscrete_primeToPTorsionSubrep (p : ℕ) (hp : p.Prime) (A : Rep ℤ G)
    (hA : IsDiscrete A) :
    IsDiscrete (primeToPTorsionSubrep p hp A) := by
  intro a
  have hset : {g : G | (primeToPTorsionSubrep p hp A).ρ g a = a}
      = {g : G | A.ρ g a.val = a.val} := by
    ext g
    simp only [Set.mem_ofPred_eq, Subtype.ext_iff]
    rfl
  rw [hset]
  exact hA a.val

/-- **`A ⧸ T_{p'}` is finitely generated over `ℤ`.** -/
instance quotientByPrimeToPTorsion_finiteModule (p : ℕ) (hp : p.Prime) (A : Rep ℤ G)
    [Module.Finite ℤ A.V] : Module.Finite ℤ (quotientByPrimeToPTorsion p hp A).V := by
  have : AddGroup.FG A.V := addGroupFG_of_moduleFinite (i := A.hV2) ‹Module.Finite ℤ A.V›
  have h : AddGroup.FG (A.V ⧸ primeToPTorsion p hp A) :=
    AddGroup.fg_of_surjective (f := (primeToPTorsion p hp A).mkQ.toAddMonoidHom)
      (primeToPTorsion p hp A).mkQ_surjective
  exact moduleFinite_of_addGroupFG _ h

/-- **`A ⧸ T_{p'}` is discrete.** For a coset `mkQ x`, the set
`{g | ρ g (mkQ x) = mkQ x}` contains, and is a union of left cosets of, the open
stabiliser `{h | A.ρ h x = x}`, hence is a neighbourhood of each of its points. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`A ⧸ T_{p'}` discrete)
theorem isDiscrete_quotientByPrimeToPTorsion (p : ℕ) (hp : p.Prime) (A : Rep ℤ G)
    (hA : IsDiscrete A) :
    IsDiscrete (quotientByPrimeToPTorsion p hp A) := by
  intro a
  obtain ⟨x, rfl⟩ := (primeToPTorsion p hp A).mkQ_surjective a
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have hsub : (fun g => s * g) '' {h : G | A.ρ h x = x}
      ⊆ {g : G | (quotientByPrimeToPTorsion p hp A).ρ g
          ((primeToPTorsion p hp A).mkQ x) = (primeToPTorsion p hp A).mkQ x} := by
    rintro _ ⟨h, hh, rfl⟩
    simp only [Set.mem_ofPred_eq] at hh ⊢
    rw [quotientByPrimeToPTorsion_rho_mkQ, map_mul, mul_apply_eq_comp, hh]
    rw [← quotientByPrimeToPTorsion_rho_mkQ]
    simpa only [Set.mem_ofPred_eq] using hs
  refine Filter.mem_of_superset ?_ hsub
  refine IsOpen.mem_nhds ?_ ⟨1, by simp, by simp⟩
  exact (Homeomorph.mulLeft s).isOpen_image.2 (hA x)

end Discrete

end TateCohomology
