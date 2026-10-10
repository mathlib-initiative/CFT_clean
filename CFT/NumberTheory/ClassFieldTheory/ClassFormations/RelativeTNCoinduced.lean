/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Induced

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers


/-!
# Relative Tate-triviality of the coinduced Hom middle term over `Γ/N`

This module supplies the **coinduced middle-term input** of the route-1 relative
dimension shift used by the faithful-action base case
`ClassFieldTheory.finite_relativeHomFixedLayer_faithful_ne_bot`
(`CFT/ClassFormations/RelativeTNFaithful.lean`).

## Deliverable

For a finite group `Γ`, a normal subgroup `N ⊴ Γ`, an **induced** `Γ`-module `P`
(in particular a finitely generated free `ℤ[Γ]`-module `P ≅ ℤ[Γ]^n`, which is
induced by `isInduced_leftRegular_biprod`) and *any* `Γ`-module `D`, the `N`-fixed
Hom layer

  `Θⁱ(Γ/N, Hom_ℤ(P,D)^N)`

is **finite** in every degree `i`.

## Mathematics (`foundations:ind-acyclic`, Prop. 1.10)

When `P` is induced, `Hom_ℤ(P,D)` is again **induced** over `Γ`
(`TateCohomology.isInduced_ihom_ind_left`, the Hom clause of Prop. 1.10; here
transported along `P ≅ Ind_Γ(A)`).  An induced module is stable under passing to
the `N`-invariants over the quotient `Γ/N`
(`TateCohomology.isInduced_quotientToInvariants_ind`, the quotient clause of
Prop. 1.10): `Hom_ℤ(P,D)^N` is induced over `Γ/N`.  An induced module is
Tate-acyclic (`TateCohomology.isZero_tateCohomology_of_isInduced`), so
`Θⁱ(Γ/N, Hom_ℤ(P,D)^N)` vanishes — a fortiori it is finite (a subsingleton).

This is strictly smaller than the parent faithful base case
(`foundations-tate-hs-invariants-dimshift-3-1`): there the coefficient `A` is a
f.g. `ℤ`-free module with *nontrivial residual `N`-action*, and `Hom(A,D)` is
**not** induced; here `P` is *free over `ℤ[Γ]`*, so its Hom module is genuinely
coinduced/induced and the whole obstruction disappears.
-/

@[expose] public section

open CategoryTheory Rep TateCohomology
-- `ContinuousCohomology.fixedRep` was retired in favour of Mathlib's
-- `Rep.quotientToInvariants` (TechDebt.md §C4; the `fixedRep` row of
-- tasks/sources/retirement_map.json).  Each `fixedRep X U` of the ported source
-- is therefore spelled `Rep.quotientToInvariants X U` below: the same term.

namespace ClassFieldTheory

universe u

variable {Γ : Type} [Group Γ] [Finite Γ]

-- Route P: Mathlib's Tate API binds `[Fintype G]`, the statements below bind `[Finite _]`;
-- the enumeration is supplied from `Fintype.ofFinite` (proof-irrelevance defeq).  Declared
-- as narrow named instances rather than a file-level `attribute [local instance]`
-- (PORT_STANDARD.md rule 1); the instance term is the same `Fintype.ofFinite _` that
-- `CFT/Foundations/Tate.lean` pins into the consumed statements.
noncomputable local instance instFintypeGammaTNCoind : Fintype Γ := Fintype.ofFinite _

noncomputable local instance instFintypeQuotTNCoind (N : Subgroup Γ) [N.Normal]
    [Finite (Γ ⧸ N)] : Fintype (Γ ⧸ N) := Fintype.ofFinite _

-- `Hom(P, D)` out of an induced module `P` is induced
-- (`TateCohomology.isInduced_ihom_of_isInduced_left`, the single source of truth
-- in `CFT/Foundations/Induced.lean` alongside `isInduced_ihom_ind_left`); reused
-- below rather than re-derived locally.

/-- The definitional characterisation of `TateCohomology.IsInduced`
(`∃ A, Nonempty (M ≅ ind A)`), stated as an `Iff.rfl` API lemma: it is the intended
unfolding point of the definition, so consumers destructure an `IsInduced` hypothesis
through it instead of unfolding the definition inside their own proofs
(PORT_STANDARD.md rule 2, `dashboard/definitions.json` entry for
`TateCohomology.IsInduced`).  It belongs next to the definition in
`CFT/Foundations/Induced.lean`; see the ledger entry for why it is stated here. -/
theorem isInduced_iff_exists_iso_ind {k G : Type*} [Ring k] [Group G] {M : Rep k G} :
    IsInduced M ↔ ∃ A : Rep k G, Nonempty (M ≅ ind A) :=
  Iff.rfl

/-- **Relative Tate-triviality of the coinduced Hom middle term.** For finite
`Γ`, a normal subgroup `N ⊴ Γ`, an induced `Γ`-module `P` and any `Γ`-module `D`,
the `N`-fixed Hom layer `Θⁱ(Γ/N, Hom_ℤ(P,D)^N)` is finite in every degree `i`.

`Hom_ℤ(P,D)` is induced over `Γ` (`isInduced_ihom_of_isInduced`); its
`N`-invariants are induced over `Γ/N`
(`TateCohomology.isInduced_quotientToInvariants_ind`), hence Tate-acyclic
(`TateCohomology.isZero_tateCohomology_of_isInduced`) and a fortiori finite. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); tn:nakayama-tate
-- (relative `N`-fixed layer, coinduced middle-term input of route 1).
theorem finite_tateCohomology_fixedRep_ihom_of_isInduced
    (N : Subgroup Γ) [N.Normal] [Finite (Γ ⧸ N)]
    {P : Rep.{0} ℤ Γ} (hP : IsInduced P) (D : Rep.{0} ℤ Γ)
    (i : ℤ) :
    Finite ((_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants ((Rep.ihom P).obj D) N)) := by
  -- `Hom(P,D)` is induced over `Γ`.
  have hHom : IsInduced ((Rep.ihom P).obj D) :=
    isInduced_ihom_of_isInduced_left P D hP
  obtain ⟨B, ⟨eB⟩⟩ := isInduced_iff_exists_iso_ind.mp hHom
  -- `Hom(P,D)^N ≅ (ind B)^N` over `Γ/N`, and the latter is induced over `Γ/N`.
  have hInd : IsInduced (Rep.quotientToInvariants ((Rep.ihom P).obj D) N) :=
    (isInduced_quotientToInvariants_ind B N).of_iso
      ((Rep.quotientToInvariantsFunctor (k := ℤ) N).mapIso eB)
  -- Induced over `Γ/N` ⇒ Tate-acyclic ⇒ subsingleton ⇒ finite.
  have hz := isZero_tateCohomology_of_isInduced hInd i
  have : Subsingleton ((_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants ((Rep.ihom P).obj D) N)) :=
    ModuleCat.subsingleton_of_isZero hz
  exact Finite.of_subsingleton

-- `Rep ℤ Γ` has finite products, hence finite biproducts; Mathlib does not register the
-- derivation as an instance, so the `⨁` in the statement below needs it locally (declared
-- narrowly instead of a file-level `attribute [local instance]`, PORT_STANDARD.md rule 1).
local instance instHasFiniteBiproductsRepTNCoind :
    Limits.HasFiniteBiproducts (Rep ℤ Γ) :=
  Limits.HasFiniteBiproducts.of_hasFiniteProducts

/-- **`ℤ[Γ]^n` is induced.** A finitely generated free `ℤ[Γ]`-module, realised as
the finite biproduct `⨁ (Fin n) ↦ Rep.leftRegular ℤ Γ` of copies of the group
ring, is an induced `Γ`-module (`ℤ[Γ] ≅ Ind_Γ(ℤ)` by `indTrivialIso`, and
`IsInduced` is stable under finite biproducts by `isInduced_biprod`).  This is the
concrete witness that the free syzygy term `P` of the route-1 dimension shift
satisfies the `IsInduced` hypothesis of the lemmas above. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); cyclic:H2Z (`ℤ[Γ]` induced).
theorem isInduced_leftRegular_biprod (n : ℕ) :
    IsInduced (⨁ fun _ : Fin n => Rep.leftRegular ℤ Γ) :=
  isInduced_biprod fun _ =>
    (isInduced_ind (Rep.trivial ℤ Γ ℤ)).of_iso indTrivialIso.symm

end ClassFieldTheory
