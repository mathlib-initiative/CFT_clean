/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology

public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.Periodicity


/-!
# Part 5: class modules and fundamental classes

For a **finite** group `G` and a `G`-module `C` (here a `ℤ`-linear representation
`Rep ℤ G`), this file introduces the notion of a *class module* and a
*fundamental class*, and states the two structural remarks of the blueprint's
"Class modules" subsection.

* `TateCohomology.IsClassModule` — `C` is a class module iff for **every**
  subgroup `H ⊆ G` one has `Ĥ¹(H, C) = 0` and `Ĥ²(H, C)` cyclic of order `#H`.
  -- blueprint.tex tn:class-module (Def.)

* `TateCohomology.IsFundamentalClass` — a *fundamental class* is a generator
  `γ ∈ Ĥ²(G, C)`.
  -- blueprint.tex tn:class-module (Def.)

* `TateCohomology.isClassModule_restrict` and
  `TateCohomology.tateRes_isFundamentalClass` — the restriction remark: a class
  module for `G` is a class module for every subgroup `H`, and `γ_H := res^G_H γ`
  is a fundamental class for `H`.
  -- blueprint.tex tn:class-module-restriction (Remark)

* `TateCohomology.isClassModule_trivial_int_of_cyclic` — the basic example: if
  `G` is cyclic then `ℤ` with trivial action is a class module.
  -- blueprint.tex tn:class-module-cyclic-Z (Remark)

## Reuse

The Tate cohomology `Ĥⁿ` is Mathlib's root `tateCohomology` (Part 1,
`foundations:tate-def`); the Tate restriction `res^G_H` on `Ĥⁿ` is
`TateCohomology.tateRes` (`foundations:tate-cor-res`, `foundations-10-2`). The
Tate cohomology of a subgroup `H ⊆ G` is that of the restricted representation
`Rep.res H.subtype C`. We do **not** re-derive res/cor here (chapter
responsibility: Part 1).

Proofs of the two remarks are deferred to `tate-nakayama-6-1` (restriction as a
class module), `tate-nakayama-6-2` (restricted fundamental class), and
`tate-nakayama-6-3` (cyclic-ℤ example).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TateCohomology groupCohomology
open MonoidalCategory

namespace TateCohomology

universe u

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance (Route-P idiom). The source carried a file-level `attribute [local instance]
-- Fintype.ofFinite`, which the port standard (rule 1) forbids; a named `local instance` is
-- `instanceReducible`, so the statements below stay defeq-interchangeable with the
-- `Fintype.ofFinite _` spelling (TechDebt.md §21; idiom of `CFT/Triviality/FreeResolution.lean`).
noncomputable local instance instFintypeOfFiniteClassModule (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {G : Type} [Group G] [Finite G]

/-- **Class module** (`tn:class-module`).  A `ℤ`-linear `G`-representation `C`
(for `G` finite) is a *class module* if for every subgroup `H ⊆ G`:

* (i) `Ĥ¹(H, C) = 0`, and
* (ii) `Ĥ²(H, C)` is cyclic of order `#H`.

Here `Ĥⁿ(H, C)` is the Tate cohomology `tateCohomology` (Mathlib's root declaration) of the
restricted representation `Rep.res H.subtype C` (each subgroup `H` of a finite
group is finite, so `letI : Fintype ↥H := Fintype.ofFinite _`).  Condition (ii)
is encoded by exhibiting an additive isomorphism onto `ZMod (#H)`, which is
precisely a cyclic group of order `#H`. -/
-- blueprint.tex tn:class-module (Def.)
def IsClassModule (C : Rep ℤ G) : Prop :=
  ∀ H : Subgroup G,
    letI : Fintype ↥H := Fintype.ofFinite _
    Limits.IsZero (tateCohomology (Rep.res H.subtype C) 1) ∧
      Nonempty (↥(tateCohomology (Rep.res H.subtype C) 2) ≃+ ZMod (Nat.card ↥H))

/-- **Fundamental class** (`tn:class-module`).  A *fundamental class* for a class
module `C` is a generator `γ ∈ Ĥ²(G, C)`, i.e. an element whose `ℤ`-multiples
exhaust the whole group. -/
-- blueprint.tex tn:class-module (Def.)
def IsFundamentalClass (C : Rep ℤ G) (γ : ↥(tateCohomology C 2)) : Prop :=
  AddSubgroup.zmultiples γ = ⊤

/-- Unfolding lemma for `IsClassModule` (the API consumers use instead of unfolding). -/
theorem isClassModule_iff (C : Rep ℤ G) :
    IsClassModule C ↔ ∀ H : Subgroup G,
      letI : Fintype ↥H := Fintype.ofFinite _
      Limits.IsZero (tateCohomology (Rep.res H.subtype C) 1) ∧
        Nonempty (↥(tateCohomology (Rep.res H.subtype C) 2) ≃+ ZMod (Nat.card ↥H)) :=
  Iff.rfl

/-- Unfolding lemma for `IsFundamentalClass`. -/
theorem isFundamentalClass_iff (C : Rep ℤ G) (γ : ↥(tateCohomology C 2)) :
    IsFundamentalClass C γ ↔ AddSubgroup.zmultiples γ = ⊤ :=
  Iff.rfl

/-- **Restriction of a class module** (`tn:class-module-restriction`).  If `C` is
a class module for `G`, then `C` (restricted along `H ↪ G`) is a class module for
every subgroup `H ⊆ G`.  Immediate from the definition, whose axioms quantify
over all subgroups; stated separately as it reindexes the subgroup quantifier
along `H`. -/
-- blueprint.tex tn:class-module-restriction (Remark)
theorem isClassModule_restrict (C : Rep ℤ G) (hC : IsClassModule C) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    IsClassModule (Rep.res H.subtype C) := by
  -- `IsClassModule (Rep.res H.subtype C)` quantifies over all subgroups `K ⊆ ↥H`;
  -- for each `K` we read off conditions (i)/(ii) from `hC` at the image subgroup
  -- `K.map H.subtype ⊆ G`, transported along the subgroup-of-subgroup Tate
  -- cohomology iso (`foundations-10-2-7`).
  rw [isClassModule_iff] at hC ⊢
  intro K
  obtain ⟨hz, ⟨eB⟩⟩ := hC (K.map H.subtype)
  -- `H.subtype` is injective, so `K ≃* K.map H.subtype` and the cards agree.
  have hcard : Nat.card ↥K = Nat.card ↥(K.map H.subtype) :=
    Nat.card_congr
      (Subgroup.equivMapOfInjective K H.subtype H.subtype_injective).toEquiv
  refine ⟨?_, ?_⟩
  · -- (i) `Ĥ¹(K, Res C) = 0`, transported from `Ĥ¹(K.map H.subtype, C) = 0`.
    exact hz.of_iso (TateCohomology.tateCohomologySubgroupOfSubgroupIso C H K 1)
  · -- (ii) `Ĥ²(K, Res C)` cyclic of order `#K = #(K.map H.subtype)`.
    refine ⟨?_⟩
    rw [hcard]
    exact
      ((TateCohomology.tateCohomologySubgroupOfSubgroupIso C H K 2).toLinearEquiv.toAddEquiv).trans
        eB

/-- `#Ĥ²(G, C) = #G` for a class module `C`.  This is `IsClassModule` condition
(ii) specialised to `H = ⊤` (via the top-restriction isomorphism); it supplies
the full-group cardinality that `IsClassModule` only states for restricted
subgroup representations. -/
-- blueprint.tex tn:class-module (Def., condition (ii) specialised to H = ⊤)
theorem natCard_tateCohomology_two (C : Rep ℤ G) (hC : IsClassModule C) :
    Nat.card ↥(tateCohomology C 2) = Nat.card G := by
  classical
  -- Axiom (ii) of `IsClassModule` at `H = ⊤`: `Ĥ²(⊤, Res^G_⊤ C) ≃+ ZMod (#⊤)`.
  rw [isClassModule_iff] at hC
  obtain ⟨_, ⟨e⟩⟩ := hC ⊤
  calc
    Nat.card ↥(tateCohomology C 2)
        = Nat.card ↥(tateCohomology (Rep.res (⊤ : Subgroup G).subtype C) 2) :=
          Nat.card_congr
            (TateCohomology.tateCohomologyResTopIso C 2).symm.toLinearEquiv.toEquiv
    _ = Nat.card (ZMod (Nat.card ↥(⊤ : Subgroup G))) := Nat.card_congr e.toEquiv
    _ = Nat.card ↥(⊤ : Subgroup G) := Nat.card_zmod _
    _ = Nat.card G := Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv

/-- **The restricted fundamental class** (`tn:class-module-restriction`), proved.
Order argument: `cor^H_G γ_H = [G:H] • γ` has order `#G / gcd(#G,[G:H]) = #H`
(`γ` generates `Ĥ²(G,C)` of order `#G`), so `#H ∣ ord γ_H ∣ #Ĥ²(H,C) = #H`. -/
-- blueprint.tex tn:class-module-restriction (Remark)
theorem tateRes_isFundamentalClass (C : Rep ℤ G) (hC : IsClassModule C)
    (γ : ↥(tateCohomology C 2)) (hγ : IsFundamentalClass C γ) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    IsFundamentalClass (Rep.res H.subtype C) ((tateRes C H 2).hom γ) := by
  -- Length (rule 6): necessary? yes — cardinality argument (res ∘ cor = multiplication by the
  -- index) on a finite cyclic group; uses `isFundamentalClass_iff`/`isClassModule_iff`, direct.
  classical
  rw [isFundamentalClass_iff] at hγ ⊢
  set γH : ↥(tateCohomology (Rep.res H.subtype C) 2) :=
    (tateRes C H 2).hom γ with hγH
  have hcardA : Nat.card ↥(tateCohomology C 2) = Nat.card G :=
    natCard_tateCohomology_two C hC
  have : NeZero (Nat.card ↥H) := ⟨Nat.card_pos.ne'⟩
  rw [isClassModule_iff] at hC
  obtain ⟨eB⟩ := (hC H).2
  have : Finite ↥(tateCohomology (Rep.res H.subtype C) 2) :=
    Finite.of_equiv _ eB.toEquiv.symm
  have hcardB :
      Nat.card ↥(tateCohomology (Rep.res H.subtype C) 2) = Nat.card ↥H := by
    rw [Nat.card_congr eB.toEquiv, Nat.card_zmod]
  have : Finite ↥(tateCohomology C 2) :=
    Nat.finite_of_card_ne_zero (by rw [hcardA]; exact Nat.card_pos.ne')
  have hordγ : addOrderOf γ = Nat.card ↥(tateCohomology C 2) := by
    rw [← Nat.card_zmultiples γ, hγ, AddSubgroup.card_top]
  have hF1 : (tateCor C H 2).hom γH = H.index • γ := by
    have hcr := tateCor_comp_tateRes C H (2 : ℤ)
    have hev :=
      congrArg (fun m : tateCohomology C 2 ⟶ tateCohomology C 2 =>
        m.hom γ) hcr
    simpa [ModuleCat.hom_comp, ModuleCat.hom_id, hγH] using hev
  have hidx : Nat.card ↥H * H.index = Nat.card G := Subgroup.card_mul_index H
  have hidxpos : 0 < H.index := by
    have hpos : 0 < Nat.card ↥H * H.index := hidx ▸ Nat.card_pos
    exact Nat.pos_of_mul_pos_left hpos
  have hordCor : addOrderOf ((tateCor C H 2).hom γH) = Nat.card ↥H := by
    rw [hF1, addOrderOf_nsmul, hordγ, hcardA, ← hidx,
      Nat.gcd_eq_right (dvd_mul_left H.index (Nat.card ↥H)),
      Nat.mul_div_cancel _ hidxpos]
  have hdvd1 : Nat.card ↥H ∣ addOrderOf γH := by
    have hmap := addOrderOf_map_dvd (tateCor C H 2).hom.toAddMonoidHom γH
    simp only [LinearMap.toAddMonoidHom_coe] at hmap
    rwa [hordCor] at hmap
  have hdvd2 : addOrderOf γH ∣ Nat.card ↥H := by
    have hd := addOrderOf_dvd_natCard γH
    rwa [hcardB] at hd
  have hord : addOrderOf γH = Nat.card ↥H := Nat.dvd_antisymm hdvd2 hdvd1
  apply AddSubgroup.eq_top_of_card_eq
  rw [Nat.card_zmultiples, hord, hcardB]

/-- **The basic example** (`tn:class-module-cyclic-Z`).  If `G` is cyclic, then
`ℤ` with trivial `G`-action is a class module: for every (cyclic) subgroup `H`,
`Ĥ¹(H, ℤ) ≅ Ĥ⁻¹(H, ℤ) = 0` and `Ĥ²(H, ℤ) ≅ Ĥ⁰(H, ℤ) = ℤ/#H·ℤ`
(`cyclic:periodicity`, `cyclic:low-degree`). -/
-- blueprint.tex tn:class-module-cyclic-Z (Remark)
theorem isClassModule_trivial_int_of_cyclic [IsCyclic G] :
    IsClassModule (Rep.trivial ℤ G ℤ) := by
  -- Length (rule 6): necessary? yes — periodicity computation of Ĥ¹, Ĥ² of ℤ for cyclic
  -- subgroups; two distinct computations, each already through Foundations lemmas.
  rw [isClassModule_iff]
  intro H
  -- A subgroup of a cyclic group is cyclic, hence a (finite) commutative group.
  have : IsCyclic ↥H := inferInstance
  let : CommGroup ↥H := IsCyclic.commGroup
  obtain ⟨σH, hσH⟩ := IsCyclic.exists_generator (α := ↥H)
  -- `Rep.res H.subtype (Rep.trivial ℤ G ℤ)` is (definitionally) the trivial
  -- `↥H`-module `ℤ`, so all cyclic results for `Rep.trivial ℤ ↥H ℤ` apply.
  set n : ℕ := Nat.card ↥H with hn
  -- The norm `N_H : ℤ_H → ℤ^H` on the trivial module is multiplication by `#H`,
  -- hence injective; this is the input for `Ĥ⁻¹ = ker N_H = 0` and (via
  -- periodicity) `Ĥ¹ = 0`.  (blueprint.tex cyclic:low-degree)
  have hmono : Mono (tateH0Norm (Rep.trivial ℤ ↥H ℤ)) := by
    have hmono0 : Mono (normCoinvariantsToInvariants (Rep.trivial ℤ ↥H ℤ)) := by
      rw [ModuleCat.mono_iff_injective]
      intro a b hab
      induction a using Representation.Coinvariants.induction_on with
      | h u =>
        induction b using Representation.Coinvariants.induction_on with
        | h v =>
          have hu : ((normCoinvariantsToInvariants (Rep.trivial ℤ ↥H ℤ))
              (Representation.Coinvariants.mk _ u) : ℤ)
              = (Representation.trivial ℤ ↥H ℤ).norm u := rfl
          have hv : ((normCoinvariantsToInvariants (Rep.trivial ℤ ↥H ℤ))
              (Representation.Coinvariants.mk _ v) : ℤ)
              = (Representation.trivial ℤ ↥H ℤ).norm v := rfl
          have hnorm : (Representation.trivial ℤ ↥H ℤ).norm u
              = (Representation.trivial ℤ ↥H ℤ).norm v := by
            have := congrArg Subtype.val hab; rw [hu, hv] at this; exact this
          have hcard : ∀ x : ℤ,
              (Representation.trivial ℤ ↥H ℤ).norm x = (Fintype.card ↥H) • x := by
            intro x; simp [Representation.norm, Finset.sum_const, Finset.card_univ]
          rw [hcard, hcard, nsmul_eq_mul, nsmul_eq_mul] at hnorm
          have hne : (Fintype.card ↥H : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
          exact congrArg (Representation.Coinvariants.mk _) (mul_left_cancel₀ hne hnorm)
    unfold tateH0Norm; infer_instance
  -- Part (ii): `Ĥ²(H, ℤ) ≅ ℤ/#H` from `cyclic:H2Z`, packaged as an `≃+`.
  have h2 := cyclic_H2Z_isCyclic (G := ↥H) σH hσH
  obtain ⟨e⟩ := h2
  refine ⟨?_, ⟨(e.toLinearEquiv).toAddEquiv⟩⟩
  -- Part (i): `Ĥ¹(H, ℤ) = 0`.  A generator `χ ∈ Ĥ²(H, ℤ)` gives the period-`2`
  -- isomorphism `Ĥ¹ ≅ Ĥ⁻¹ = ker N_H = 0` (blueprint.tex cyclic:periodicity).
  set le := e.toLinearEquiv with hle
  set χ : tateCohomology (𝟙_ (Rep ℤ ↥H)) 2 := le.symm 1 with hχdef
  have hχ : Submodule.span ℤ ({χ} : Set _) = ⊤ := by
    have hspan1 : Submodule.span ℤ ({(1 : ZMod n)} : Set (ZMod n)) = ⊤ := by
      rw [eq_top_iff]; intro x _
      rw [Submodule.mem_span_singleton]
      obtain ⟨a, ha⟩ := ZMod.intCast_surjective (n := n) x
      exact ⟨a, by rw [zsmul_one]; exact ha⟩
    have himg : ({χ} : Set _) = (le.symm : ZMod n →ₗ[ℤ] _) '' {1} := by
      rw [hχdef]; simp
    rw [himg, ← Submodule.map_span, hspan1, Submodule.map_top]
    exact le.symm.range
  -- `Ĥ¹ = Ĥ^{2·1-1} ≅ ker N_H`, and `ker N_H = 0` since `N_H` is mono.
  obtain ⟨iso⟩ := cyclic_periodicity_odd (G := ↥H) χ σH hσH hχ (Rep.trivial ℤ ↥H ℤ) 1
  have hker : IsZero (kernel (tateH0Norm (Rep.trivial ℤ ↥H ℤ))) :=
    isZero_kernel_of_mono _
  have hzero : IsZero (tateCohomology (Rep.trivial ℤ ↥H ℤ) (2 * 1 - 1)) :=
    hker.of_iso iso
  have h11 : (1 : ℤ) = 2 * 1 - 1 := by norm_num
  rw [h11]; exact hzero

end TateCohomology
