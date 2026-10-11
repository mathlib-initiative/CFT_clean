/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Basic

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.FreeResolution

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.SubmoduleFree

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Step1

public import Mathlib.GroupTheory.Sylow
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Triviality: the `H¹(G, Hom(A,R)) = 0` vanishing (Step 2 of `triviality:two-degree`)

This module isolates the `Hom(A,-)`-functorial facts and the first-cohomology
vanishing that Step 2 of the two-consecutive-degrees criterion needs, built on
Step 1 (`groupCohomology.Step1`):

* `groupCohomology.ihom_additive`, `groupCohomology.isInduced_ihom_of_isInduced_right`,
  `groupCohomology.isInduced_res_ihom_of_isInduced_res`: `Hom(A,-)` is additive and sends
  induced modules (over `G` or over a subgroup) to induced modules;
* `groupCohomology.isZero_tateCohomology_ihom_freeResKernel_one`: for `ℤ`-free `A` satisfying
  the two-consecutive-degrees hypothesis, `Ĥ¹(G, Hom(A, R)) = 0` where `R` is the
  free-resolution kernel.

These are split out of `groupCohomology.HomTensor` — which uses the *later*
`Criterion` results (`cohomologicallyTrivial_iff_tateTrivial`, etc.) — so that
`groupCohomology.Criterion` can import this vanishing to close the Step 2 lifting
`freeResPi_postcomp_surjective` without an import cycle.  `HomTensor` re-imports
this file and reuses these declarations.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits

namespace groupCohomology

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/Triviality/PElementary.lean`).
noncomputable local instance instFintypeOfFiniteHomVanish (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {G : Type} [Group G] [Finite G]

/-- `Rep.ihom A` is an additive functor (it is the right adjoint of the additive
functor `A ⊗ -`), so it acts on short complexes via `mapShortComplex`.

The explicit universes match the `Rep.{0} ℤ G` category used throughout this
section (`G : Type`, `ℤ`-modules in `Type 0`). -/
noncomputable instance ihom_additive (A : Rep.{0} ℤ G) :
    Functor.Additive.{0, 1, 0, 1} (Rep.ihom A) :=
  (ihom.adjunction A).right_adjoint_additive

omit [Finite G] in
/-- **`triviality:hom-tensor`(2), induced-transport input** — `Hom(A, -)` sends an
induced module to an induced module (for finite `G`).

Reuses `TateCohomology.isInduced_ihom_ind_right` (`foundations:ind-acyclic`(iii),
the `Hom(A, Ind_G N)` half) transported across the witnessing iso `M ≅ ind N`.

-- blueprint.tex foundations:ind-acyclic (iii) -/
theorem isInduced_ihom_of_isInduced_right
    (A M : Rep.{0} ℤ G) (hM : TateCohomology.IsInduced M) :
    TateCohomology.IsInduced ((Rep.ihom A).obj M) := by
  obtain ⟨N, ⟨e⟩⟩ := hM
  refine (TateCohomology.isInduced_ihom_ind_right A N).of_iso ?_
  exact (Rep.ihom A).mapIso e

omit [Finite G] in
/-- **`foundations:ind-acyclic`(iii), subgroup-local form** — restriction commutes
with `Hom(A, -)`, so `Res_H (Hom(A, B))` is induced over `H` whenever `Res_H B` is.

The content is the compatibility natural iso
`Rep.res H.subtype ((Rep.ihom A).obj B) ≅ (Rep.ihom (Rep.res H.subtype A)).obj
(Rep.res H.subtype B)`: restriction changes neither the underlying `ℤ`-module
`A.V →ₗ[k] B.V` nor the conjugation action — `Homₖ(A, B)` with the `G`-conjugation
action restricts to `Homₖ(A, B)` with the `H`-conjugation action, both given by
`ρ h = B.ρ (h) ∘ - ∘ A.ρ (h⁻¹)` for `h : H`. Both objects are therefore
definitionally equal, and `Iso.refl` witnesses the compatibility iso. Transport
`isInduced_ihom_of_isInduced_right` over the finite group `H` along it.

Needed by `triviality-5-1-3-3` to identify `Hom(A, R/pR)` as induced over each
Sylow `G_p` from `isInduced_res_modP_freeResKernel`.

-- blueprint.tex foundations:ind-acyclic (iii) -/
theorem isInduced_res_ihom_of_isInduced_res
    (A B : Rep.{0} ℤ G) (H : Subgroup G) [Finite H]
    (hB : TateCohomology.IsInduced (Rep.res H.subtype B)) :
    TateCohomology.IsInduced (Rep.res H.subtype ((Rep.ihom A).obj B)) := by
  have key : TateCohomology.IsInduced
      ((Rep.ihom (Rep.res H.subtype A)).obj (Rep.res H.subtype B)) :=
    isInduced_ihom_of_isInduced_right (Rep.res H.subtype A) (Rep.res H.subtype B) hB
  refine key.of_iso ?_
  -- The two representations are definitionally equal (same carrier, same
  -- conjugation action), so the identity iso witnesses the compatibility iso.
  exact Iso.refl _

/-- A module on which multiplication by `p` is an epimorphism and which `p ^ r` annihilates is
zero: iterating the surjection writes every element as `p ^ r • y = 0`. The module-theoretic
last step of `isZero_tateCohomology_ihom_freeResKernel_one`. -/
theorem isZero_of_epi_nsmul_id_of_pow_smul_eq_zero {R : Type*} [Ring R] {T : ModuleCat R}
    {p r : ℕ} (hepi : Epi (p • 𝟙 T)) (hann : ∀ x : T, p ^ r • x = 0) : IsZero T := by
  have hs : ∀ y : T, ∃ x : T, p • x = y := fun y => by
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (p • 𝟙 T)).1 hepi y
    exact ⟨x, by simpa using hx⟩
  have hpow : ∀ (n : ℕ) (y : T), ∃ x : T, p ^ n • x = y := by
    intro n
    induction n with
    | zero => exact fun y => ⟨y, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro y
      obtain ⟨x, rfl⟩ := hs y
      obtain ⟨z, rfl⟩ := ih x
      exact ⟨z, by rw [pow_succ', mul_smul]⟩
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun x y => ?_⟩
  obtain ⟨x', rfl⟩ := hpow r x
  obtain ⟨y', rfl⟩ := hpow r y
  rw [hann, hann]

omit [Finite G] in
/-- Over `ℤ`, multiplication by `p` on a representation is the `ℕ`-multiple `p • 𝟙`: the
`ℤ`-module scalar `(p : ℤ) • 𝟙 R` of `mulByP` and the additive-group `nsmul` agree, which is the
form `Functor.map_nsmul` matches. -/
theorem mulByP_eq_nsmul_id (R : Rep ℤ G) (p : ℕ) : groupCohomology.mulByP R p = p • 𝟙 R := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro x
  rw [groupCohomology.mulByP_hom_apply, Nat.cast_smul_eq_nsmul]
  simp only [Rep.nsmul_hom, Rep.hom_id, Representation.IntertwiningMap.coe_nsmul,
    Pi.smul_apply, Representation.IntertwiningMap.id_apply]

/-- **Step 2 of `triviality:two-degree`: `H¹(G, Hom(A,R)) = 0` for `ℤ`-free `A`.**

Let `A` be `ℤ`-free satisfying the two-consecutive-degrees hypothesis, and
`R := freeResKernel A` the `ℤ`-free kernel of the canonical free resolution
`(∗) 0 → R → F → A → 0`.  Set `M := Hom(A, R) = (Rep.ihom A).obj R`.  Then the
first Tate cohomology `Ĥ¹(G, M)` vanishes (equivalently, since degree `1 ≥ 1`,
the ordinary `H¹(G, M) = 0`).

Blueprint proof (Step 2): applying the exact functor `Hom(A, -)` (exact because
`A` is `ℤ`-free) to the mult-by-`p` sequence `(‡) 0 → R →ᵖ R → R/pR → 0` gives
`0 → M →ᵖ M → Hom(A, R/pR) → 0`.  Over each Sylow `G_p`, `R/pR` is induced
(`isInduced_res_modP_freeResKernel`, Step 1), so `Hom(A, R/pR)` is induced over
`G_p` (`foundations:ind-acyclic`(iii)), whence `Ĥ¹(G_p, Hom(A,R/pR)) = 0`; the
Tate LES over `G_p` then makes multiplication by `p` surjective on `Ĥ¹(G_p, M)`,
and `#G_p = p^r` annihilates it (`card_smul_tateCohomology`), forcing
`Ĥ¹(G_p, M) = 0` for every `p`.  The Sylow-vanishing criterion
(`isZero_tateCohomology_of_sylow_vanish`, degree `n = 1`) upgrades this to
`Ĥ¹(G, M) = 0`. -/
-- Long proof (≈44 lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Yes: it is the blueprint's Step 2 verbatim (Sylow reduction, one
--   short exact sequence restricted to `P`, one LES segment, the `#P`-annihilation). The port
--   shortened it from ≈115 lines by extracting the two self-contained facts it used inline.
-- * A general lemma to extract, or a construction to fix? Extracted:
--   `isZero_of_epi_nsmul_id_of_pow_smul_eq_zero` (the module-theoretic closing step) and
--   `mulByP_eq_nsmul_id` (the `ℤ`-scalar/`nsmul` bridge for `mulByP`). No `CFT.*` construction is
--   forced open (seam checker: only Mathlib's `ShortComplex.cokernelSequence` — the `X₁ = X₂`
--   identification of `mulByPShortComplex` in the `change` — and `tateCohomologyFunctor`).
-- * Suboptimal or circular strategy? No: the extracted lemmas do not depend on this theorem, and
--   `isInduced_res_modP_freeResKernel` (Step 1) is proved independently in `Step1`.
-- blueprint.tex triviality:two-degree (Step 2, H¹ vanishing)
theorem isZero_tateCohomology_ihom_freeResKernel_one
    (A : Rep ℤ G) (_hfreeA : Module.Free ℤ A.V)
    (_hyp : TwoConsecutiveDegreesHypothesis A) :
    IsZero (tateCohomology
      ((Rep.ihom A).obj (groupCohomology.freeResKernel A)) 1) := by
  set R : Rep ℤ G := groupCohomology.freeResKernel A
  -- Reduce `Ĥ¹(G, M) = 0` to Sylow-local vanishing.
  refine TateCohomology.isZero_tateCohomology_of_sylow_vanish _ 1 fun p hp P _ => ?_
  have : Fact p.Prime := ⟨hp⟩
  -- (‡) `0 → R →ᵖ R → R/pR → 0` pushed through the exact functor `Hom(A, -)`
  -- (`A` is `ℤ`-free), then restricted to `P`.
  set S_P : ShortComplex (Rep ℤ (P : Subgroup G)) :=
    ((Rep.ihom A).mapShortComplex.obj (groupCohomology.mulByPShortComplex R p)).map
      (Rep.resFunctor (P : Subgroup G).subtype)
  have hSEP : S_P.ShortExact :=
    (Rep.shortExact_res (P : Subgroup G).subtype).2
      (groupCohomology.shortExact_ihom_of_free A _hfreeA
        (groupCohomology.mulByPShortComplex_shortExact R p hp.pos.ne'))
  -- `Res_P Hom(A, R/pR) = X₃` is induced (Step 1 + `Res ∘ Hom(A,-)`), hence Tate-acyclic.
  have hX3zero : IsZero (tateCohomology S_P.X₃ 1) :=
    TateCohomology.isZero_tateCohomology_of_isInduced
      (isInduced_res_ihom_of_isInduced_res A _ (P : Subgroup G)
        (isInduced_res_modP_freeResKernel A _hyp p hp P)) 1
  -- `tate_exact₂` at degree 1 with vanishing `X₃`-term ⇒ `Ĥ¹(P, S_P.f)` is epi.
  have hepi : Epi ((tateCohomologyFunctor 1).map S_P.f) :=
    (TateCohomology.tate_exact₂ hSEP 1).epi_f (hX3zero.eq_of_tgt _ _)
  have : (tateCohomologyFunctor (R := ℤ) (G := (P : Subgroup G)) 1).Additive := by
    unfold tateCohomologyFunctor
    infer_instance
  -- `S_P.f = Res_P (Hom(A, mulByP R p))` and `mulByP R p = p • 𝟙`; the three additive functors
  -- send `p • 𝟙` to `p • 𝟙`, so `Ĥ¹(P, S_P.f)` is multiplication by `p`.
  have hαeq : (tateCohomologyFunctor 1).map S_P.f = p • 𝟙 (tateCohomology S_P.X₂ 1) := by
    change (tateCohomologyFunctor 1).map
        ((Rep.resFunctor (P : Subgroup G).subtype).map
          ((Rep.ihom A).map (groupCohomology.mulByP R p)))
      = p • 𝟙 (tateCohomology
          ((Rep.resFunctor (P : Subgroup G).subtype).obj ((Rep.ihom A).obj R)) 1)
    rw [mulByP_eq_nsmul_id, Functor.map_nsmul, Functor.map_nsmul, Functor.map_nsmul,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rw [hαeq] at hepi
  -- `#P = p^r` since `P` is a `p`-group, and `#P` annihilates `Ĥ¹(P, -)`.
  obtain ⟨r, hr⟩ := P.isPGroup'.exists_card_eq
  refine isZero_of_epi_nsmul_id_of_pow_smul_eq_zero (r := r) hepi fun x => ?_
  rw [← hr, Nat.card_eq_fintype_card]
  exact TateCohomology.card_smul_tateCohomology S_P.X₂ 1 x

end groupCohomology
