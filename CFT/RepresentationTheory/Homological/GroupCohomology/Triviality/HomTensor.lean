/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Tate

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Basic

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Step1

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.HomVanish

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Criterion

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.SubmoduleFree

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.FreeResolution

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.HomTensorTor

public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.Sylow
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Category.Grp.Injective

/-!
# Triviality: cohomological triviality of `Hom` and `⊗`

This module states blueprint `\label{triviality:hom-tensor}` (skeleton
"Part 4"), the corollary of the two-consecutive-degrees criterion:

> **Corollary (Triviality of `Hom` and `⊗`).**
> Let `G` be a finite group and `A, B` be `G`-modules.
> 1. If `A` is cohomologically trivial and `B` is divisible, then `Hom(A, B)`
>    is cohomologically trivial.
> 2. If `B` is cohomologically trivial and `A` is `ℤ`-free, then `Hom(A, B)`
>    is cohomologically trivial.
> 3. If `A` is cohomologically trivial and `B` is `p`-torsion-free for every
>    prime `p ∣ #G`, then `A ⊗ B` is cohomologically trivial.

## Statement conventions

* `G` is a finite group carrying the discrete topology (every subgroup is
  closed), so that `groupCohomology.CohomologicallyTrivial` is the blueprint notion, and it
  agrees with `groupCohomology.TateTrivial` (`cohomologicallyTrivial_iff_tateTrivial`).
* `A, B : Rep ℤ G` are the `G`-modules.
* `Hom(A, B)` is the internal hom `(Rep.ihom A).obj B : Rep ℤ G` with its
  conjugation `G`-action (Mathlib's `Rep.ihom`), matching the blueprint's
  `Hom(A, B)`.
* `A ⊗ B` is the monoidal tensor product in `Rep ℤ G` (diagonal `G`-action),
  matching the blueprint's `A ⊗ B`.
* **`B` divisible** is `DivisibleBy B.V ℤ`: every element of `B.V` is divisible
  by every nonzero integer. Over the PID `ℤ` a divisible abelian group is an
  injective `ℤ`-module, which is what makes `Hom(-, B)` exact in (1).
* **`A` `ℤ`-free** is `Module.Free ℤ A.V`.
* **`B` `p`-torsion-free for every `p ∣ #G`** is: for every prime `p` dividing
  `Nat.card G`, multiplication by `p` is injective on `B.V`. This is exactly the
  load-bearing hypothesis of clause (3) — do **not** weaken it to full
  `ℤ`-freeness or torsion-freeness.

## Load-bearing hypotheses (carried exactly, per `SOURCE.md`)

The blueprint flags these as load-bearing on purpose:

* `ℤ`-freeness of `A` for the exactness of `Hom(A, -)` in (2);
* divisibility (hence `ℤ`-injectivity) of `B` for the exactness of `Hom(-, B)`
  in (1);
* `p`-torsion-freeness of `B` for every `p ∣ #G` in (3), so that over each
  Sylow `G_p` the error term `Tor₁^ℤ(A, B)` is `p`-torsion-free yet torsion,
  hence has `p` invertible and is cohomologically trivial over the `p`-group.

None of these is weakened here.

## Reuse (see `skeleton.md`)

The proofs (deferred to the `triviality-6-*` children) reuse:

* the two-consecutive-degrees criterion and its converse
  (`groupCohomology.isDirectSummandOfFreeZG_of_twoConsecutiveDegrees`,
  `groupCohomology.tateTrivial_of_cohomologicallyTrivial`; `triviality:two-degree`,
  `triviality-5`);
* the Sylow reduction (`triviality:sylow`, `triviality-2`);
* `ℤ`-freeness of a submodule of a free `ℤ`-module (`triviality:submodule-free`,
  `triviality-4`);
* acyclicity/`Hom`-`⊗`-stability of induced modules
  (`TateCohomology.IsInduced`, `isInduced_ihom_ind_left`,
  `isInduced_ind_tensor`, `isZero_tateCohomology_ind`; `foundations:ind-acyclic`,
  `foundations-4`);
* the Tate long exact sequence (`foundations:tate-les`) and prime-to-order
  vanishing (`foundations:prime-to-order-vanish`, `foundations-12`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits

-- p15-finite-refactor-4: enumerations obtained from `[Finite _]` via the
-- proof-irrelevant `Fintype.ofFinite` local instance (Route-P idiom).
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/Triviality/Criterion.lean`).
noncomputable local instance instFintypeOfFiniteHomTensor (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

namespace groupCohomology

variable {G : Type} [Group G] [Finite G]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]

section TwoOutOfThree
open TateCohomology

/-!
### Tate-trivial 2-out-of-3 along a short exact sequence

For a short exact sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0` of `Rep ℤ G`,
restriction to any subgroup `H` is exact (`shortExact_map_resFunctor`,
`foundations:change-compat`), so it restricts to a short exact sequence of
`Rep ℤ ↥H`; the Tate long exact sequence over `H` (`foundations:tate-les`) then
sandwiches the three Tate cohomology groups in every degree. Vanishing of two of
the three terms in the relevant degrees therefore forces the third — the
reusable "2-out-of-3" input to all three clauses of `triviality:hom-tensor`.
-/

variable {S : ShortComplex (Rep ℤ G)}

omit [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] in
/-- **Tate-trivial 2-out-of-3 (kernel/cokernel case)**: for a short exact
sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0`, if `S.X₁` and `S.X₂` are Tate-trivial then
so is `S.X₃`.

Restricting to a subgroup `H` and running the Tate long exact sequence over `H`,
the term `Ĥⁿ(H, S.X₃)` sits between `Ĥⁿ(H, S.X₂) = 0` and `Ĥⁿ⁺¹(H, S.X₁) = 0`
(exactness at `Ĥⁿ(H, S.X₃)`, `tate_exact₃`), hence vanishes. -/
-- blueprint.tex foundations:tate-les
-- blueprint.tex triviality:hom-tensor (LES sandwich)
theorem tateTrivial_of_shortExact_left_right (hS : S.ShortExact)
    (h₁ : TateTrivial S.X₁) (h₂ : TateTrivial S.X₂) : TateTrivial S.X₃ := by
  intro H n
  -- Restrict the short exact sequence to `H`.
  have hSH : (S.map (Rep.resFunctor H.subtype)).ShortExact :=
    (Rep.shortExact_res H.subtype).2 hS
  -- Exactness at `Ĥⁿ(H, S.X₃)`: `Ĥⁿ(H, S.X₂) → Ĥⁿ(H, S.X₃) →δ Ĥⁿ⁺¹(H, S.X₁)`.
  have hex := TateCohomology.exact₃ hSH n
  refine hex.isZero_X₂ ?_ ?_
  · exact (h₂ H n).eq_zero_of_src _
  · exact (h₁ H (n + 1)).eq_zero_of_tgt _

omit [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] in
/-- **Tate-trivial 2-out-of-3 (sub-object case)**: for a short exact sequence
`0 → S.X₁ → S.X₂ → S.X₃ → 0`, if `S.X₂` and `S.X₃` are Tate-trivial then so is
`S.X₁`.

This is the kernel case used to prove the `ℤ`-free kernel `R` of a free
presentation cohomologically trivial. Over each subgroup `H`, `Ĥⁿ(H, S.X₁)` sits
between `Ĥⁿ⁻¹(H, S.X₃) = 0` and `Ĥⁿ(H, S.X₂) = 0` (exactness at `Ĥⁿ(H, S.X₁)`,
`tate_exact₁` in degree `n - 1`), hence vanishes. -/
-- blueprint.tex foundations:tate-les
-- blueprint.tex triviality:hom-tensor (LES sandwich)
theorem tateTrivial_of_shortExact_mid_right (hS : S.ShortExact)
    (h₂ : TateTrivial S.X₂) (h₃ : TateTrivial S.X₃) : TateTrivial S.X₁ := by
  intro H n
  have hSH : (S.map (Rep.resFunctor H.subtype)).ShortExact :=
    (Rep.shortExact_res H.subtype).2 hS
  -- Write `n = m + 1` so the middle term of `tate_exact₁ hSH m` is `Ĥⁿ(H, S.X₁)`.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  -- Exactness at `Ĥᵐ⁺¹(H, S.X₁)`: `Ĥᵐ(H, S.X₃) →δ Ĥᵐ⁺¹(H, S.X₁) → Ĥᵐ⁺¹(H, S.X₂)`.
  have hex := TateCohomology.exact₁ hSH m
  refine hex.isZero_X₂ ?_ ?_
  · exact (h₃ H m).eq_zero_of_src _
  · exact (h₂ H (m + 1)).eq_zero_of_tgt _

end TwoOutOfThree

/-- **Shared helper** (`triviality:hom-tensor`, remark: the extracted unit):
a cohomologically trivial *and* `ℤ`-free `G`-module is a direct summand of a
free `ℤ[G]`-module.

This is the reusable "cohomologically trivial + `ℤ`-free ⇒ summand of free
`ℤ[G]`" lemma the blueprint asks to extract from `triviality:two-degree`; all
three clauses of `triviality:hom-tensor` apply it to the `ℤ`-free kernel `R` of a
free presentation of the cohomologically trivial factor. -/
-- blueprint.tex triviality:hom-tensor (shared helper; triviality:two-degree)
theorem isDirectSummandOfFreeZG_of_cohomologicallyTrivial_free
    -- `Rep.{0}`: the module carrier lives in universe 0, matching the universe-0
    -- criterion lemmas (`tateTrivial_of_cohomologicallyTrivial`,
    -- `cohomologicallyTrivial_iff_tateTrivial`).  Pinning the universe up front
    -- avoids a `whnf` heartbeat blowup: with a polymorphic module universe the
    -- elaborator must reduce the heavy `CohomologicallyTrivial` type
    -- (continuous cohomology; triviality-2-3-2-1-2) while unifying universes.
    (A : Rep.{0} ℤ G) (hCT : CohomologicallyTrivial A) (hfree : Module.Free ℤ A.V) :
    IsDirectSummandOfFreeZG A := by
  -- The converse of the criterion turns cohomological triviality into all-degree
  -- Tate vanishing over every subgroup (`triviality:two-degree`, Step 4).
  have hTate : TateTrivial A := tateTrivial_of_cohomologicallyTrivial A hCT
  -- In particular the two-consecutive-degrees hypothesis holds (take `n = 0` over
  -- every Sylow subgroup), so the `ℤ`-free direct-summand implication applies.
  refine isDirectSummandOfFreeZG_of_twoConsecutiveDegrees A hfree ?_
  rw [TwoConsecutiveDegreesHypothesis]
  intro p _hp P
  exact ⟨0, hTate (P : Subgroup G) 0, hTate (P : Subgroup G) 1⟩

section InducedTateTrivial

universe u

variable {k H : Type u} [CommRing k] [Group H] [Finite H]

/-- **Induced modules are Tate-trivial** (reusable helper for the three clauses
of `triviality:hom-tensor`).

If `M` is induced (`M ≅ ind A`) then `Ĥⁿ(K, M) = 0` for every subgroup `K` and
every degree `n`: the Tate acyclicity `isZero_tateCohomology_ind` holds for
`ind A` restricted to *every* subgroup, and this transports across the iso. -/
-- blueprint.tex foundations:ind-acyclic
-- blueprint.tex triviality:hom-tensor (induced ⇒ trivial)
theorem tateTrivial_of_isInduced {M : Rep k H} (hM : TateCohomology.IsInduced M) :
    TateTrivial M := by
  obtain ⟨A, ⟨e⟩⟩ := hM
  intro K n
  refine (TateCohomology.isZero_tateCohomology_ind A K n).of_iso ?_
  exact (tateCohomologyFunctor n).mapIso
    ((Rep.resFunctor K.subtype).mapIso e)

/-- **A direct summand of an induced module is Tate-trivial** (reusable helper
for the three clauses of `triviality:hom-tensor`).

If there are `H`-maps `s : M ⟶ P`, `r : P ⟶ M` with `s ≫ r = 𝟙 M` and `P` is
induced, then `M` is Tate-trivial. Over every subgroup `K` and in every degree
`n`, applying the (additive) functor `tateCohomology (Rep.res K.subtype ·) n`
sends the split mono `s` to a split mono into the zero object `Ĥⁿ(K, P) = 0`,
forcing `Ĥⁿ(K, M) = 0`. -/
-- blueprint.tex foundations:ind-acyclic
-- blueprint.tex triviality:hom-tensor (summand ⇒ trivial)
theorem tateTrivial_of_isDirectSummand_isInduced {M P : Rep k H}
    (s : M ⟶ P) (r : P ⟶ M) (hsr : s ≫ r = 𝟙 M)
    (hP : TateCohomology.IsInduced P) : TateTrivial M := by
  intro K n
  -- The composite functor `Res_K` then `Ĥⁿ`.
  let F : Rep k H ⥤ ModuleCat k :=
    Rep.resFunctor K.subtype ⋙ tateCohomologyFunctor n
  -- `Ĥⁿ(K, P) = 0` since `P` is induced.
  have hPzero : IsZero (F.obj P) := tateTrivial_of_isInduced hP K n
  -- `𝟙 (F.obj M) = F.map s ≫ F.map r`, and `F.map s = 0` (target is zero).
  have key : IsZero (F.obj M) := by
    rw [IsZero.iff_id_eq_zero]
    have hid : 𝟙 (F.obj M) = F.map s ≫ F.map r := by
      rw [← F.map_comp, hsr, F.map_id]
    rw [hid, hPzero.eq_of_tgt (F.map s) 0, zero_comp]
  exact key

end InducedTateTrivial

/-! ### Free presentation of a `G`-module

A reusable *free presentation* `0 → R → F → A → 0` of an arbitrary `A : Rep ℤ G`
(`G` finite), with `F = Ind_G N` free `ℤ[G]` (`N` `ℤ`-free) surjecting onto `A`,
and kernel `R` `ℤ`-free. This is the input all three clauses of
`triviality:hom-tensor` feed to `Hom(A, -)` / `-⊗B`.  It is assembled entirely
from the canonical free resolution built in `CFT/Triviality/FreeResolution.lean`
(`triviality:two-degree`, sequence `(∗)`):

* `F = TateCohomology.ind (freeBase A)` (induced, `isInduced_ind`);
* `N = freeBase A = k^{(A)}` with trivial action (`ℤ`-free: `A →₀ ℤ`);
* `R = freeResKernel A = ker π` (`ℤ`-free by `freeResKernel_free`,
  ultimately `groupCohomology.free_submodule_of_free`, `triviality:submodule-free`);
* the SES `freeResShortComplex A` (`freeResShortComplex_shortExact`). -/

/-- **Free presentation** `0 → R → F → A → 0` of `A : Rep ℤ G`: `F = Ind_G N`
is free `ℤ[G]` (with `N` `ℤ`-free) and surjects onto `A`, with kernel `R` which
is `ℤ`-free.  The `ses.X₁ = R`, `ses.X₂ = F`, `ses.X₃ = A` fields tie the packaged
short exact sequence to the named terms. -/
-- blueprint.tex triviality:two-degree (sequence ∗); helper for triviality:hom-tensor
structure FreePresentation (A : Rep ℤ G) where
  /-- The free `ℤ[G]`-module `F = Ind_G N` surjecting onto `A`. -/
  F : Rep ℤ G
  /-- The `ℤ`-free base `N` of `F = Ind_G N`. -/
  N : Rep ℤ G
  /-- `N` is `ℤ`-free. -/
  hNfree : Module.Free ℤ N.V
  /-- `F` is induced (`F ≅ Ind_G N`). -/
  hFind : TateCohomology.IsInduced F
  /-- The kernel `R` of the surjection `F ⟶ A`. -/
  R : Rep ℤ G
  /-- `R` is `ℤ`-free. -/
  hRfree : Module.Free ℤ R.V
  /-- The packaged short exact sequence `0 → R → F → A → 0`. -/
  ses : ShortComplex (Rep ℤ G)
  /-- The sequence is short exact. -/
  hses : ses.ShortExact
  /-- `ses.X₁ = R`. -/
  hX₁ : ses.X₁ = R
  /-- `ses.X₂ = F`. -/
  hX₂ : ses.X₂ = F
  /-- `ses.X₃ = A`. -/
  hX₃ : ses.X₃ = A

omit [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] in
/-- **Every `A : Rep ℤ G` admits a free presentation** (for finite `G`).

Assembled from the canonical free resolution `(∗)` of
`CFT/Triviality/FreeResolution.lean`: `F = Ind_G(ℤ^{(A)})` with the canonical
surjection `π` onto `A`, `N = ℤ^{(A)}` (trivial action), `R = ker π`. -/
-- blueprint.tex triviality:two-degree (sequence ∗); helper for triviality:hom-tensor
theorem exists_freePresentation (A : Rep ℤ G) : Nonempty (FreePresentation A) :=
  ⟨{ F := TateCohomology.ind (groupCohomology.freeBase A)
     N := groupCohomology.freeBase A
     hNfree := inferInstanceAs (Module.Free ℤ (A →₀ ℤ))
     hFind := TateCohomology.isInduced_ind _
     R := groupCohomology.freeResKernel A
     hRfree := groupCohomology.freeResKernel_free A
     ses := groupCohomology.freeResShortComplex A
     hses := groupCohomology.freeResShortComplex_shortExact A
     hX₁ := rfl
     hX₂ := rfl
     hX₃ := rfl }⟩

/- **`triviality:hom-tensor`(1)** — `Hom(A, B)` is cohomologically trivial when
`A` is cohomologically trivial and `B` is divisible.  Stated and proved as
`cohomologicallyTrivial_ihom_of_divisible` at the end of this file, after the
contravariant `Hom(-, B)`-exactness input `ihom_shortExact_of_divisible` and the
induced-transport helper `isInduced_ihom_of_isInduced_left` it depends on. -/

/- **`triviality:hom-tensor`(2)** — `Hom(A, B)` is cohomologically trivial when
`B` is cohomologically trivial and `A` is `ℤ`-free.  The theorem
`cohomologicallyTrivial_ihom_of_free` is stated and proved below, after the
`Hom(A, -)` functorial inputs it depends on. -/

/-- **Assembly core of `triviality:hom-tensor`(3)** — `A ⊗ B` is cohomologically
trivial whenever `A` is cohomologically trivial **and** the error term
`Tor₁^ℤ(A, B) = presTor B A` of the four-term tensor sequence is Tate-trivial.

This factors out the entire four-term `Tor` assembly (the two Tate long exact
sequences of the split four-term sequence `0 → R → F → A → 0` tensored with `B`)
from the *derivation* of Tate-triviality of the error term.  The parts that only
use `A` coh-trivial and the `A`-side free presentation — `F ⊗ B` induced, `R ⊗ B`
a summand of an induced module (`R` coh-trivial + `ℤ`-free) — hold for **any**
coefficient `B` (in particular a torsion `B` such as `ℤ/d`, where `- ⊗ B` is not
exact).  The only `B`-specific input is the hypothesis `hTt`.

Used by `cohomologicallyTrivial_tensor_of_primeTorsionFree` (where `hTt` comes
from `B` being `p`-torsion-free) and by the mod-`d` Tate–Nakayama engine (where
`hTt` is the genuinely-new content: `Tor₁^ℤ(C(γ), ℤ/d) = C(γ)[d]` Tate-trivial
for a coh-trivial but non-`ℤ`-free class module `C(γ)`). -/
-- blueprint.tex triviality:hom-tensor (clause 3, assembly core)
-- Length (~40 lines incl. comments): necessary — a linear assembly of six facts along the two
-- split short exact sequences, each a one-line call. No general lemma left to extract: the
-- shared summand step is `isDirectSummandOfFreeZG_of_cohomologicallyTrivial_free`, the object
-- identifications are the `rfl` API lemmas `presShortComplex_X₁`… of `HomTensorTor` (they
-- replaced `have e : _ = _ := rfl` ladders). Not circular; the strategy is the blueprint's.
-- Applying the 2-out-of-3 lemmas without the `rw [presXX_Xᵢ]` steps times out in `whnf`
-- (measured: deterministic heartbeat timeout at 200000), so those steps stay.
theorem cohomologicallyTrivial_tensor_of_tateTrivial_presTor
    -- `Rep.{0}` pins the module universe
    -- (see `isDirectSummandOfFreeZG_of_cohomologicallyTrivial_free`).
    (A B : Rep.{0} ℤ G) (hA : CohomologicallyTrivial A)
    (hTt : TateTrivial (groupCohomology.presTor B A)) :
    CohomologicallyTrivial (A ⊗ B) := by
  rw [cohomologicallyTrivial_iff_tateTrivial]
  -- `F ⊗ B` is induced, hence Tate-trivial.
  have hFB : TateTrivial (groupCohomology.presF A ⊗ B) :=
    tateTrivial_of_isInduced (groupCohomology.isInduced_presF_tensor B A)
  -- `F` itself is induced; `A` is Tate-trivial.
  have hFt : TateTrivial (groupCohomology.presF A) :=
    tateTrivial_of_isInduced (groupCohomology.isInduced_presF A)
  have hAt : TateTrivial A := (cohomologicallyTrivial_iff_tateTrivial A).1 hA
  -- `R = ker(F → A)` is Tate-trivial by 2-out-of-3 on `0 → R → F → A → 0`.
  have hRt : TateTrivial (groupCohomology.presR A) := by
    have key := tateTrivial_of_shortExact_mid_right (groupCohomology.presShortComplex_shortExact A)
      (by rw [groupCohomology.presShortComplex_X₂]; exact hFt)
      (by rw [groupCohomology.presShortComplex_X₃]; exact hAt)
    rwa [groupCohomology.presShortComplex_X₁] at key
  -- `R` cohomologically trivial + `ℤ`-free ⇒ direct summand of a free `ℤ[G]`-module.
  have hRct : CohomologicallyTrivial (groupCohomology.presR A) :=
    (cohomologicallyTrivial_iff_tateTrivial _).2 hRt
  have hds :=
    isDirectSummandOfFreeZG_of_cohomologicallyTrivial_free _ hRct (groupCohomology.free_presR A)
  rw [IsDirectSummandOfFreeZG] at hds
  obtain ⟨N, _hN, s, r, hsr⟩ := hds
  -- `R ⊗ B` is a direct summand of the induced `(ind N) ⊗ B`, hence Tate-trivial.
  have hRBt : TateTrivial (groupCohomology.presR A ⊗ B) := by
    refine tateTrivial_of_isDirectSummand_isInduced (s ▷ B) (r ▷ B) ?_
      (TateCohomology.isInduced_ind_tensor N B)
    rw [← comp_whiskerRight, hsr, id_whiskerRight]
  -- The error term `T(A,B) = Tor₁^ℤ(A,B)` is supplied Tate-trivial as `hTt`.
  -- Split four-term sequence: `K` trivial from the left SES, `A ⊗ B` from the right.
  -- The `.X₁/.X₂/.X₃` of the two kernel sequences are the named objects (`rfl` API lemmas);
  -- we rewrite along them to keep unification syntactic (a direct application forces an
  -- expensive `whnf` through the monoidal `⊗`: deterministic timeout, measured).
  have hKt : TateTrivial (groupCohomology.presK B A) := by
    have key := tateTrivial_of_shortExact_left_right
      (groupCohomology.presLeftShortComplex_shortExact B A)
      (by rw [groupCohomology.presLeftShortComplex_X₁]; exact hTt)
      (by rw [groupCohomology.presLeftShortComplex_X₂]; exact hRBt)
    rwa [groupCohomology.presLeftShortComplex_X₃] at key
  have key := tateTrivial_of_shortExact_left_right
    (groupCohomology.presRightShortComplex_shortExact B A)
    (by rw [groupCohomology.presRightShortComplex_X₁]; exact hKt)
    (by rw [groupCohomology.presRightShortComplex_X₂]; exact hFB)
  rwa [groupCohomology.presRightShortComplex_X₃] at key

/-- **`triviality:hom-tensor`(3)** — `A ⊗ B` is cohomologically trivial when `A`
is cohomologically trivial and `B` is `p`-torsion-free for every prime `p ∣ #G`.

Since `-⊗B` need not be exact, the proof carries the four-term `Tor` sequence of
`0 → R → F → A → 0`; the error term `Tor₁^ℤ(A, B)` is `p`-torsion-free (as `B`
is) yet torsion, so it has `p` invertible for every prime `p ∣ #H` over every
subgroup `H` and is cohomologically trivial (`foundations:prime-to-order-vanish`).
The rest of the assembly is the shared
`cohomologicallyTrivial_tensor_of_tateTrivial_presTor`. -/
-- blueprint.tex triviality:hom-tensor (clause 3)
theorem cohomologicallyTrivial_tensor_of_primeTorsionFree
    (A B : Rep.{0} ℤ G) (hA : CohomologicallyTrivial A)
    (hB : groupCohomology.PrimeTorsionFreeDvdOrder B) :
    CohomologicallyTrivial (A ⊗ B) := by
  refine cohomologicallyTrivial_tensor_of_tateTrivial_presTor A B hA ?_
  -- The error term `T(A,B)` is torsion and `p`-torsion-free for every `p ∣ #G`,
  -- so `· p` is bijective on it for every prime `p ∣ #H` over every subgroup `H`;
  -- `foundations:prime-to-order-vanish` then gives all-degree Tate-triviality.
  intro H n
  refine TateCohomology.isZero_tateCohomology_of_primeToOrder_bijective _ ?_ n
  intro q hq hqH
  have hqG : q ∣ Nat.card G := by
    have hHG : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
    have hqH' : q ∣ Nat.card H := by
      rwa [Nat.card_eq_fintype_card]
    exact hqH'.trans hHG
  exact groupCohomology.bijective_nsmul_of_injective_zsmul_of_isTorsion hq
    (groupCohomology.injective_smul_presTor B A hB q hq hqG)
    (groupCohomology.isTorsion_presTor B A)

/-- **The free-resolution kernel of a cohomologically trivial module is a summand of a free
`ℤ[G]`-module** (the shared first half of clauses (1) and (2) of `triviality:hom-tensor`).

For the canonical free resolution `0 → R → F → A → 0` (`F = Ind_G(ℤ^{(A)})` induced, `R`
`ℤ`-free): `A` cohomologically trivial and `F` induced make `R` Tate-trivial (kernel case of
the LES sandwich), hence cohomologically trivial, hence a direct summand of a free
`ℤ[G]`-module (`isDirectSummandOfFreeZG_of_cohomologicallyTrivial_free`). -/
-- blueprint.tex triviality:hom-tensor (clauses 1-2: R is a summand of free ℤ[G])
theorem isDirectSummandOfFreeZG_freeResKernel (A : Rep.{0} ℤ G)
    (hA : CohomologicallyTrivial A) :
    IsDirectSummandOfFreeZG (groupCohomology.freeResShortComplex A).X₁ := by
  set S : ShortComplex (Rep ℤ G) := groupCohomology.freeResShortComplex A
  have hS : S.ShortExact := groupCohomology.freeResShortComplex_shortExact A
  -- `A` cohomologically trivial ⇒ Tate-trivial.
  have hAtate : TateTrivial A := (cohomologicallyTrivial_iff_tateTrivial A).1 hA
  -- `F = S.X₂ = Ind_G(ℤ^{(A)})` is induced, hence Tate-trivial.
  have hFtate : TateTrivial S.X₂ :=
    tateTrivial_of_isInduced (TateCohomology.isInduced_ind (groupCohomology.freeBase A))
  -- Kernel `R = S.X₁` is Tate-trivial (sandwich, kernel case), hence coh. trivial.
  have hRCT : CohomologicallyTrivial S.X₁ :=
    (cohomologicallyTrivial_iff_tateTrivial S.X₁).2
      (tateTrivial_of_shortExact_mid_right hS hFtate hAtate)
  -- `R` `ℤ`-free + coh. trivial ⇒ direct summand of a free `ℤ[G]`-module `Ind_G(N)`.
  exact isDirectSummandOfFreeZG_of_cohomologicallyTrivial_free S.X₁ hRCT
    (groupCohomology.freeResKernel_free A)

/-! ## Functorial inputs for clause (2): `Hom(A, -)` with `A` `ℤ`-free

The assembly of `triviality:hom-tensor`(2) (`triviality-6-3-4`) applies the exact
functor `Hom(A, -)` to a free presentation `0 → R → F → B → 0`. The three lemmas
below package the functorial facts it needs: (1) `Hom(A, -)` sends a short exact
sequence to a short exact sequence when `A` is `ℤ`-free; (2) `Hom(A, -)` sends an
induced module to an induced module; (3) `Hom(A, -)` transports a split pair
(direct-summand data) to a split pair, so a summand of an induced module maps to
a summand of an induced module. -/


omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] in
/-- **`triviality:hom-tensor`(2), summand-transport input** — `Hom(A, -)` sends a
split pair to a split pair.

From `s : M ⟶ P`, `r : P ⟶ M` with `s ≫ r = 𝟙 M`, functoriality of
`Rep.ihom A` gives `(Rep.ihom A).map s ≫ (Rep.ihom A).map r = 𝟙`. Hence a direct
summand `M` of an induced module `P` maps to a direct summand `(Rep.ihom A).obj M`
of the induced module `(Rep.ihom A).obj P` (`isInduced_ihom_of_isInduced_right`).

-- blueprint.tex triviality:hom-tensor (clause 2, Hom(A,-) exact) -/
theorem isDirectSummand_ihom_of_isDirectSummand
    (A M P : Rep.{0} ℤ G) (s : M ⟶ P) (r : P ⟶ M) (h : s ≫ r = 𝟙 M) :
    (Rep.ihom A).map s ≫ (Rep.ihom A).map r = 𝟙 ((Rep.ihom A).obj M) := by
  rw [← (Rep.ihom A).map_comp, h, (Rep.ihom A).map_id]

/-- **`triviality:hom-tensor`(2)** — `Hom(A, B)` is cohomologically trivial when
`B` is cohomologically trivial and `A` is `ℤ`-free.

Assembly of clause (2) following the blueprint. Take the canonical free
presentation `0 → R → F → B → 0` of `B` (`F = Ind_G(ℤ^{(B)})`, `ℤ`-free, so
induced; `R` `ℤ`-free). `B` cohomologically trivial ⇒ `TateTrivial B`
(`cohomologicallyTrivial_iff_tateTrivial`); `F` induced ⇒ `TateTrivial F`; the
kernel case of the LES sandwich gives `TateTrivial R`, hence `R` cohomologically
trivial. `R` `ℤ`-free + cohomologically trivial ⇒ direct summand of a free
`ℤ[G]`-module `Ind_G(N)`. Since `A` is `ℤ`-free, `Hom(A, -)` is exact, so
`0 → Hom(A,R) → Hom(A,F) → Hom(A,B) → 0` is short exact. `Hom(A,F)` is induced
(`Hom(A,-)` of an induced module), hence `TateTrivial`; `Hom(A,R)` is a direct
summand of the induced `Hom(A, Ind_G(N))`, hence `TateTrivial`. The LES sandwich
then gives `TateTrivial (Hom(A,B))`, i.e. `Hom(A,B)` cohomologically trivial. -/
-- blueprint.tex triviality:hom-tensor (clause 2)
theorem cohomologicallyTrivial_ihom_of_free
    -- `Rep.{0}` pins the module universe
    -- (see `isDirectSummandOfFreeZG_of_cohomologicallyTrivial_free`).
    (A B : Rep.{0} ℤ G) (hB : CohomologicallyTrivial B) (hfreeA : Module.Free ℤ A.V) :
    CohomologicallyTrivial ((Rep.ihom A).obj B) := by
  -- The free presentation `S : 0 → R → F → B → 0` of `B`.
  set S : ShortComplex (Rep ℤ G) := groupCohomology.freeResShortComplex B with hSdef
  have hS : S.ShortExact := groupCohomology.freeResShortComplex_shortExact B
  -- `F = S.X₂ = Ind_G(ℤ^{(B)})` is induced.
  have hFind : TateCohomology.IsInduced S.X₂ :=
    TateCohomology.isInduced_ind (groupCohomology.freeBase B)
  -- `R = S.X₁` is a direct summand of a free `ℤ[G]`-module `Ind_G(N)`.
  have hds := isDirectSummandOfFreeZG_freeResKernel B hB
  rw [IsDirectSummandOfFreeZG] at hds
  obtain ⟨N, _hNfree, s, r, hsr⟩ := hds
  -- `A` `ℤ`-free ⇒ `Hom(A,-)` sends `S` to a short exact sequence.
  have hSA : ((Rep.ihom A).mapShortComplex.obj S).ShortExact :=
    groupCohomology.shortExact_ihom_of_free A hfreeA hS
  -- `Hom(A,F)` is induced ⇒ Tate-trivial.
  have hFAind : TateCohomology.IsInduced ((Rep.ihom A).obj S.X₂) :=
    isInduced_ihom_of_isInduced_right A S.X₂ hFind
  have hFAtate : TateTrivial ((Rep.ihom A).mapShortComplex.obj S).X₂ :=
    tateTrivial_of_isInduced hFAind
  -- `Hom(A,R)` is a direct summand of the induced `Hom(A, Ind_G(N))` ⇒ Tate-trivial.
  have hINDind : TateCohomology.IsInduced ((Rep.ihom A).obj (TateCohomology.ind N)) :=
    isInduced_ihom_of_isInduced_right A (TateCohomology.ind N)
      (TateCohomology.isInduced_ind N)
  have hsplit :
      (Rep.ihom A).map s ≫ (Rep.ihom A).map r = 𝟙 ((Rep.ihom A).obj S.X₁) :=
    isDirectSummand_ihom_of_isDirectSummand A S.X₁ (TateCohomology.ind N) s r hsr
  have hRAtate : TateTrivial ((Rep.ihom A).mapShortComplex.obj S).X₁ :=
    tateTrivial_of_isDirectSummand_isInduced
      ((Rep.ihom A).map s) ((Rep.ihom A).map r) hsplit hINDind
  -- Sandwich: `Hom(A,B) = (…).X₃` is Tate-trivial, hence cohomologically trivial.
  have hBAtate : TateTrivial ((Rep.ihom A).mapShortComplex.obj S).X₃ :=
    tateTrivial_of_shortExact_left_right hSA hRAtate hFAtate
  exact (cohomologicallyTrivial_iff_tateTrivial ((Rep.ihom A).obj S.X₃)).2 hBAtate

/-! ## Functorial inputs for clause (1): `Hom(-, B)` with `B` divisible/injective

The assembly of `triviality:hom-tensor`(1) (`triviality-6-2-3`) applies the exact
contravariant functor `Hom(-, B)` to a free presentation `0 → R → F → A → 0`
(with `B` divisible, hence a `ℤ`-injective module). The lemmas below package the
underlying-module description of the precomposition natural transformation
`MonoidalClosed.pre` and prove that the contravariant internal-hom short complex
`groupCohomology.dualSC S B` (`0 → Hom(S.X₃,B) → Hom(S.X₂,B) → Hom(S.X₁,B) → 0`) is short
exact when `B.V` is a `ℤ`-injective module — the exactness input feeding
`triviality-6-2-3`. -/

section HomContravariantExact

open MonoidalClosed groupCohomology

variable {k H : Type} [CommRing k] [Group H]

/-- **Precomposition morphism** `Hom(Y, B) ⟶ Hom(X, B)` for `f : X ⟶ Y`, the
underlying-module description of `MonoidalClosed.pre f` evaluated at `B`.  On the
underlying modules it is `φ ↦ φ ∘ₗ f.hom` (`LinearMap.lcomp`), equivariant for
the conjugation `G`-actions because `f` is a morphism of representations. -/
-- blueprint.tex triviality:hom-tensor (clause 1, Hom(-,B) exact): precomposition map
noncomputable def precompIH {X Y : Rep k H} (f : X ⟶ Y) (B : Rep k H) :
    (Rep.ihom Y).obj B ⟶ (Rep.ihom X).obj B :=
  Rep.ofHom ⟨LinearMap.lcomp k _ f.hom.toLinearMap, fun g ↦ by
    ext φ x
    simp [Representation.linHom_apply, ← Rep.hom_comm_apply]⟩

@[simp] theorem precompIH_hom_apply {X Y : Rep k H} (f : X ⟶ Y) (B : Rep k H)
    (φ : Y.V →ₗ[k] B.V) :
    (precompIH f B).hom.toLinearMap φ = φ ∘ₗ f.hom.toLinearMap := rfl

/-- The precomposition natural transformation `MonoidalClosed.pre f` evaluated at
`B` is precomposition by `f` (`precompIH`): the adjoint transposes agree on the
evaluation pairing. This makes the contravariant internal-hom maps concrete. -/
-- blueprint.tex triviality:hom-tensor (clause 1): `pre f` is precomposition
theorem pre_app_eq_precompIH {X Y : Rep k H} (f : X ⟶ Y) (B : Rep k H) :
    (MonoidalClosed.pre f).app B = precompIH f B := by
  -- `precompIH` is reached only through its API lemma `precompIH_hom_apply`; the closing `rfl`
  -- unfolds Mathlib's `MonoidalClosed.pre` / `ihom` alone. The statement itself is typed only up
  -- to Mathlib's `Rep.ihom` vs `ihom` carrier spelling (the upstream seam).
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine LinearMap.ext fun φ => Eq.trans ?_ (precompIH_hom_apply f B φ).symm
  rfl

theorem dualSC_f (S : ShortComplex (Rep k H)) (B : Rep k H) :
    (groupCohomology.dualSC S B).f = (MonoidalClosed.pre S.g).app B := rfl

theorem dualSC_g (S : ShortComplex (Rep k H)) (B : Rep k H) :
    (groupCohomology.dualSC S B).g = (MonoidalClosed.pre S.f).app B := rfl

/-- **`triviality:hom-tensor`(1), exactness input (module-injective form)** — for
`B.V` an injective `k`-module the contravariant functor `Hom(-, B)` sends a short
exact sequence to a short exact sequence: `0 → Hom(S.X₃,B) → Hom(S.X₂,B) →
Hom(S.X₁,B) → 0` (`groupCohomology.dualSC S B`) is short exact.

Mono comes from surjectivity of `S.g` (precomposition by an epi is injective),
exactness at the middle from exactness of `S` (a map killed on `im S.f = ker S.g`
factors through `S.g`), and epi from injectivity of `B.V` (`Module.Injective`: a
map out of `S.X₁` extends along the mono `S.f`). The `G`-action is functorial, so
these module-level facts give short exactness in `Rep k G`. -/
-- blueprint.tex triviality:hom-tensor (clause 1): Hom(-,B) exact for B injective
-- Length (~38 lines): three independent module-level facts (middle exactness, mono, epi).
-- Mathlib's `LinearMap.exact_lcomp_of_exact_of_surjective` / `lcomp_injective_of_surjective`
-- would replace the first two bullets, but the goals are stated on `Rep.ihom` carriers while
-- the coercion of `(precompIH f B).hom` is not syntactically an `lcomp`: rewriting with an
-- `rfl` bridge `(precompIH f B).hom.toLinearMap = LinearMap.lcomp …` fails (motive not
-- found; the `Rep.ihom`/`ihom` mismatch is the upstream seam annotated for this theorem; the
-- proof therefore applies `precompIH_hom_apply` as a term, never `rw`). Not circular; kept as is.
theorem ihom_shortExact_of_injective {S : ShortComplex (Rep k H)}
    (hS : S.ShortExact) (B : Rep k H) [Module.Injective k B.V] :
    (groupCohomology.dualSC S B).ShortExact := by
  have hsurj : Function.Surjective S.g.hom.toLinearMap :=
    (Rep.epi_iff_surjective S.g).1 hS.epi_g
  have hfinj : Function.Injective S.f.hom.toLinearMap :=
    (Rep.mono_iff_injective S.f).1 hS.mono_f
  have hex : Function.Exact S.f.hom.toLinearMap S.g.hom.toLinearMap :=
    TateCohomology.shortExact_function_exact hS
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · -- exactness at the middle
    rw [← (groupCohomology.dualSC S B).exact_map_iff_of_faithful (forget₂ (Rep k H) (ModuleCat k))]
    rw [ShortComplex.moduleCat_exact_iff]
    intro x₂ hx₂
    rw [ShortComplex.map_g, dualSC_g, pre_app_eq_precompIH] at hx₂
    have hx2' : x₂ ∘ₗ S.f.hom.toLinearMap = 0 := (precompIH_hom_apply S.f B x₂).symm.trans hx₂
    have hKle : LinearMap.ker S.g.hom.toLinearMap ≤ LinearMap.ker x₂ := by
      intro v hv
      obtain ⟨w, rfl⟩ := (hex v).1 (LinearMap.mem_ker.1 hv)
      exact LinearMap.mem_ker.2 ((LinearMap.congr_fun hx2' w).trans (LinearMap.zero_apply w))
    refine ⟨(LinearMap.ker S.g.hom.toLinearMap).liftQ x₂ hKle ∘ₗ
      (S.g.hom.toLinearMap.quotKerEquivOfSurjective hsurj).symm.toLinearMap, ?_⟩
    rw [ShortComplex.map_f, dualSC_f, pre_app_eq_precompIH]
    refine (precompIH_hom_apply S.g B _).trans (LinearMap.ext fun y => ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivOfSurjective_symm_apply]
    exact Submodule.liftQ_apply _ _ _
  · -- mono: precomposition by the epi `S.g` is injective
    rw [dualSC_f, pre_app_eq_precompIH]
    refine (Rep.mono_iff_injective _).2 fun φ ψ h => ?_
    have h' : φ ∘ₗ S.g.hom.toLinearMap = ψ ∘ₗ S.g.hom.toLinearMap :=
      (precompIH_hom_apply S.g B φ).symm.trans (h.trans (precompIH_hom_apply S.g B ψ))
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hsurj y
    exact LinearMap.congr_fun h' x
  · -- epi: injectivity of `B.V` extends maps along the mono `S.f`
    rw [dualSC_g, pre_app_eq_precompIH]
    refine (Rep.epi_iff_surjective _).2 fun ψ => ?_
    obtain ⟨φ, hφ⟩ := Module.Injective.out (R := k) (Q := B.V) S.f.hom.toLinearMap hfinj ψ
    exact ⟨φ, (precompIH_hom_apply S.f B φ).trans (LinearMap.ext fun x => hφ x)⟩

end HomContravariantExact

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] in
/-- **`triviality:hom-tensor`(1), exactness input** — for `B` divisible the
contravariant functor `Hom(-, B)` sends a short exact sequence in `Rep ℤ G` to a
short exact sequence: `0 → Hom(S.X₃,B) → Hom(S.X₂,B) → Hom(S.X₁,B) → 0`
(`groupCohomology.dualSC S B`) is short exact.

Over the PID `ℤ` a divisible abelian group is an injective `ℤ`-module (Baer's
criterion, `Module.Baer.of_divisible`), so this is `ihom_shortExact_of_injective`
with the derived `Module.Injective ℤ B.V` instance. The divisibility hypothesis is
carried exactly, with divisible ⇒ injective proved here rather than assumed. -/
-- blueprint.tex triviality:hom-tensor (clause 1): Hom(-,B) exact for B divisible
theorem ihom_shortExact_of_divisible {S : ShortComplex (Rep ℤ G)}
    (hS : S.ShortExact) (B : Rep ℤ G) [DivisibleBy B.V ℤ] :
    (groupCohomology.dualSC S B).ShortExact := by
  have hinj : @Module.Injective ℤ Int.instCommRing.toRing (↑B) B.hV1 B.hV2 := by
    -- `Module.Baer.of_divisible` is over `AddCommGroup.toIntModule`; `.injective` would otherwise
    -- synthesize `B.hV2` (the default since Mathlib #44219) for its `Module.Injective` conclusion.
    have h := @Module.Baer.injective ℤ _ B.V _ (AddCommGroup.toIntModule _)
      (Module.Baer.of_divisible B.V)
    convert h using 2
    exact Subsingleton.elim _ _
  exact @ihom_shortExact_of_injective ℤ G _ _ S hS B hinj

/-! ## Assembly of clause (1): `Hom(A, B)` for `A` cohomologically trivial, `B`
divisible

The final assembly (`triviality-6-2-3`) applies the exact contravariant functor
`Hom(-, B)` to the canonical free presentation `0 → R → F → A → 0` of `A` and runs
the Tate long exact sequence, exactly as clause (2) does with the covariant
`Hom(A, -)`. The one new functorial input is the *left* induced-transport lemma
`TateCohomology.isInduced_ihom_of_isInduced_left` (`Hom(-, B)` of an induced
module is induced), living in `CFT/Foundations/Induced.lean` alongside
`isInduced_ihom_ind_left`. -/

-- `Hom(-, B)` sends an induced module to an induced module (for finite `G`):
-- reused from the single source of truth
-- `TateCohomology.isInduced_ihom_of_isInduced_left` (see `CFT/Foundations/Induced.lean`,
-- alongside `isInduced_ihom_ind_left`), no longer re-proved locally.

/-- **`triviality:hom-tensor`(1)** — `Hom(A, B)` is cohomologically trivial when
`A` is cohomologically trivial and `B` is divisible.

Assembly of clause (1) following the blueprint, dual to clause (2). Take the
canonical free presentation `0 → R → F → A → 0` of `A` (`F = Ind_G(ℤ^{(A)})`,
induced; `R` `ℤ`-free). `A` cohomologically trivial ⇒ `TateTrivial A`; `F` induced
⇒ `TateTrivial F`; the kernel case of the LES sandwich gives `TateTrivial R`,
hence `R` cohomologically trivial. `R` `ℤ`-free + cohomologically trivial ⇒ direct
summand of a free `ℤ[G]`-module `Ind_G(N)`. Divisibility of `B` makes `B.V` an
injective `ℤ`-module, so `Hom(-, B)` is exact, giving the short exact sequence
`0 → Hom(A,B) → Hom(F,B) → Hom(R,B) → 0` (`ihom_shortExact_of_divisible`,
`dualSC`). `Hom(F,B)` is induced (`Hom(-, B)` of an induced module,
`isInduced_ihom_of_isInduced_left`), hence `TateTrivial`; `Hom(R,B)` is a direct
summand of the induced `Hom(Ind_G(N), B)` (via `MonoidalClosed.pre`), hence
`TateTrivial`. The kernel case of the LES sandwich then gives
`TateTrivial (Hom(A,B))`, i.e. `Hom(A,B)` cohomologically trivial. -/
-- blueprint.tex triviality:hom-tensor (clause 1)
theorem cohomologicallyTrivial_ihom_of_divisible
    -- `Rep.{0}` pins the module universe
    -- (see `isDirectSummandOfFreeZG_of_cohomologicallyTrivial_free`).
    (A B : Rep.{0} ℤ G) (hA : CohomologicallyTrivial A) [DivisibleBy B.V ℤ] :
    CohomologicallyTrivial ((Rep.ihom A).obj B) := by
  -- The free presentation `S : 0 → R → F → A → 0` of `A`.
  set S : ShortComplex (Rep ℤ G) := groupCohomology.freeResShortComplex A with hSdef
  have hS : S.ShortExact := groupCohomology.freeResShortComplex_shortExact A
  -- `F = S.X₂ = Ind_G(ℤ^{(A)})` is induced.
  have hFind : TateCohomology.IsInduced S.X₂ :=
    TateCohomology.isInduced_ind (groupCohomology.freeBase A)
  -- `R = S.X₁` is a direct summand of a free `ℤ[G]`-module `Ind_G(N)`.
  have hds := isDirectSummandOfFreeZG_freeResKernel A hA
  rw [IsDirectSummandOfFreeZG] at hds
  obtain ⟨N, _hNfree, s, r, hsr⟩ := hds
  -- Divisibility of `B` ⇒ `Hom(-, B)` sends `S` to a short exact sequence
  -- `0 → Hom(A,B) → Hom(F,B) → Hom(R,B) → 0` (`dualSC S B`).
  have hSB : (groupCohomology.dualSC S B).ShortExact := ihom_shortExact_of_divisible hS B
  -- `Hom(F, B) = (dualSC S B).X₂` is induced ⇒ Tate-trivial.
  have hFBind : TateCohomology.IsInduced ((Rep.ihom S.X₂).obj B) :=
    TateCohomology.isInduced_ihom_of_isInduced_left S.X₂ B hFind
  have hFBtate : TateTrivial (groupCohomology.dualSC S B).X₂ :=
    tateTrivial_of_isInduced hFBind
  -- `Hom(Ind_G(N), B)` is induced.
  have hINDind : TateCohomology.IsInduced
      ((Rep.ihom (TateCohomology.ind N)).obj B) :=
    TateCohomology.isInduced_ihom_ind_left N B
  -- `Hom(R, B) = (dualSC S B).X₃` is a direct summand of the induced
  -- `Hom(Ind_G(N), B)` via the precomposition maps `pre s`, `pre r`, which
  -- reverse composition (`pre_map`); hence it is Tate-trivial.
  have hsplit :
      (MonoidalClosed.pre r).app B ≫ (MonoidalClosed.pre s).app B
        = 𝟙 ((Rep.ihom S.X₁).obj B) := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hsr,
      MonoidalClosed.pre_id, NatTrans.id_app]
    rfl
  have hRBtate : TateTrivial (groupCohomology.dualSC S B).X₃ :=
    tateTrivial_of_isDirectSummand_isInduced
      ((MonoidalClosed.pre r).app B) ((MonoidalClosed.pre s).app B) hsplit hINDind
  -- Sandwich (kernel case): `Hom(A,B) = (dualSC S B).X₁` is Tate-trivial.
  have hABtate : TateTrivial (groupCohomology.dualSC S B).X₁ :=
    tateTrivial_of_shortExact_mid_right hSB hFBtate hRBtate
  -- `(dualSC S B).X₁ = Hom(A, B)`; conclude cohomological triviality.
  exact (cohomologicallyTrivial_iff_tateTrivial ((Rep.ihom A).obj B)).2 hABtate

end groupCohomology

