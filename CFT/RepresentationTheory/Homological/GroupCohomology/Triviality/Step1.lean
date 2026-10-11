/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Basic

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.FreeResolution

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.PElementary

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.SubmoduleFree

public import Mathlib.GroupTheory.Sylow

/-!
# Triviality: the two-consecutive-degrees hypothesis and Step 1

This module carries the lower layer of the Nakayama–Tate two-consecutive-degrees
criterion (`\label{triviality:two-degree}`, skeleton "Part 4"):

* the hypothesis predicate `groupCohomology.TwoConsecutiveDegreesHypothesis`;
* **Step 1** (`groupCohomology.isInduced_res_modP_freeResKernel`): the mod-`p` reduction of
  the free-resolution kernel is an induced `G_p`-module.

These are split out of `groupCohomology.Criterion` so that the `Hom(A,-)` layer
(`groupCohomology.HomTensor`, which proves the `H¹(G, Hom(A,R)) = 0` vanishing on
top of Step 1) can be imported *back* into `Criterion` to close the Step 2
lifting `freeResPi_postcomp_surjective` without an import cycle.

See `groupCohomology.Criterion` for the statement conventions and the full proof
pipeline.
-/

@[expose] public section

open CategoryTheory Limits

namespace groupCohomology

variable {G : Type} [Group G] [Finite G]

/-- **The two-consecutive-degrees hypothesis** of `triviality:two-degree`.

For every prime `p` and every `p`-Sylow subgroup `P : Sylow p G`, there is a
degree `n ∈ ℤ` with `Ĥⁿ(P, A) = Ĥ^{n+1}(P, A) = 0`, the Tate cohomology being
that of the restriction of `A` to `P`. -/
-- blueprint.tex triviality:two-degree (hypothesis of Prop. 4.4)
def TwoConsecutiveDegreesHypothesis (A : Rep ℤ G) : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (P : Sylow p G), ∃ n : ℤ,
    haveI : Fintype (P : Subgroup G) := Fintype.ofFinite _
    IsZero (tateCohomology (Rep.res (P : Subgroup G).subtype A) n) ∧
    IsZero (tateCohomology (Rep.res (P : Subgroup G).subtype A) (n + 1))
/-- **Step 1 of `triviality:two-degree`: `R/pR` is an induced `G_p`-module.**

Let `A` be a `G`-module satisfying the two-consecutive-degrees hypothesis and
`0 → R → F → A → 0` the canonical free resolution `(∗)` of
`groupCohomology.FreeResolution` (with `R = groupCohomology.freeResKernel A`,
`F = Ind_G(ℤ^{(A)})`). Then for every prime `p` and every Sylow subgroup
`P : Sylow p G`, the mod-`p` reduction `R/pR`
(`groupCohomology.modP (freeResKernel A) p`), restricted to `P`, is an induced
`P`-module.

Blueprint proof (Step 1): `F` is induced over `P`, so `Ĥᵐ(P,F)=0`
(`TateCohomology.isZero_tateCohomology_ind`); the Tate LES
(`foundations:tate-les`) of `(∗)` gives `Ĥᵐ(P,A) ≅ Ĥ^{m+1}(P,R)`
(via `tateShiftUpIso`/`tateShiftDownIso`), whence the hypothesis yields
`(†) Ĥ^{n_p+1}(P,R) = Ĥ^{n_p+2}(P,R) = 0`. Since `R` is `ℤ`-free the
mult-by-`p` SES `(‡) 0 → R →ᵖ R → R/pR → 0` has a Tate LES over `P` whose
segment `Ĥ^{n_p+1}(P,R) → Ĥ^{n_p+1}(P,R/pR) → Ĥ^{n_p+2}(P,R)` has vanishing
outer terms by `(†)`, so `Ĥ^{n_p+1}(P,R/pR) = 0`. As `p·(R/pR) = 0` and `P` is
a `p`-group, `groupCohomology.isInduced_of_isPGroup_of_pSMul_eq_zero` (`triviality:p-elementary`,
single degree `q = n_p+1`) makes `R/pR` induced over `P`. -/
-- Long proof (≈40 tactic lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Yes: it is the blueprint's Step 1 verbatim — two short exact
--   sequences restricted to `P`, one LES segment each. The port shortened it (`port-source` had
--   ≈58 lines): the two "`δ` is an isomorphism" blocks became one `hshift` that only needs `δ`
--   epi, which is all the vanishing transfer uses.
-- * A general lemma to extract, or a construction to fix? `hshift` is "a Tate `δ` out of an
--   acyclic middle term transfers vanishing"; it is a two-line consequence of Mathlib's
--   `TateCohomology.exact₁` and has this one user, so it stays local. No construction is forced
--   open: the seam checker finds no `CFT.*` definition unfolded here.
-- * Suboptimal or circular strategy? No: the argument is the dimension shift of the blueprint,
--   closed by `isInduced_of_isPGroup_of_pSMul_eq_zero` (`triviality:p-elementary`), which does not
--   depend on this theorem.
-- blueprint.tex triviality:two-degree (Step 1)
theorem isInduced_res_modP_freeResKernel
    (A : Rep ℤ G) (hyp : TwoConsecutiveDegreesHypothesis A)
    (p : ℕ) (hp : p.Prime) (P : Sylow p G) :
    haveI : Fintype (P : Subgroup G) := Fintype.ofFinite _
    TateCohomology.IsInduced
      (Rep.res (P : Subgroup G).subtype
        (groupCohomology.modP (groupCohomology.freeResKernel A) p)) := by
  let : Fintype (P : Subgroup G) := Fintype.ofFinite _
  have : Fact p.Prime := ⟨hp⟩
  set R : Rep ℤ G := groupCohomology.freeResKernel A
  -- The hypothesis yields the two-degree vanishing for this Sylow subgroup.
  rw [TwoConsecutiveDegreesHypothesis] at hyp
  obtain ⟨n, hn0, hn1⟩ := hyp p hp P
  -- (∗) restricted to `P`: `0 → R → F → A → 0` is short exact over `P`.
  have hSEstar :
      ((groupCohomology.freeResShortComplex A).map
          (Rep.resFunctor (P : Subgroup G).subtype)).ShortExact :=
    (Rep.shortExact_res (P : Subgroup G).subtype).2
      (groupCohomology.freeResShortComplex_shortExact A)
  -- The connecting map `δ : Ĥᵐ(P,A) → Ĥᵐ⁺¹(P,R)` of (∗) is an epimorphism in every degree,
  -- since the middle term `F = Ind_G(ℤ^{(A)})` is Tate-acyclic over `P`
  -- (`isZero_tateCohomology_ind`); so `Ĥᵐ(P,A) = 0` gives `Ĥᵐ⁺¹(P,R) = 0`.
  have hshift : ∀ m : ℤ, IsZero (tateCohomology (Rep.res (P : Subgroup G).subtype A) m) →
      IsZero (tateCohomology (Rep.res (P : Subgroup G).subtype R) (m + 1)) := fun m hm => by
    have : Epi (TateCohomology.δ hSEstar m) :=
      (TateCohomology.exact₁ hSEstar m).epi_f
        ((TateCohomology.isZero_tateCohomology_ind (groupCohomology.freeBase A)
          (P : Subgroup G) (m + 1)).eq_of_tgt _ _)
    exact @IsZero.of_epi _ _ _ _ _ (TateCohomology.δ hSEstar m) this hm
  -- (‡) restricted to `P`: `0 → R →ᵖ R → R/pR → 0` is short exact over `P`.
  have hSEdag :
      ((groupCohomology.mulByPShortComplex R p).map
          (Rep.resFunctor (P : Subgroup G).subtype)).ShortExact :=
    (Rep.shortExact_res (P : Subgroup G).subtype).2
      (groupCohomology.mulByPShortComplex_shortExact R p hp.pos.ne')
  -- The Tate LES of (‡) over `P` at degree `n+1` has both `R`-neighbours zero by (†)
  -- (`hshift` at `n` and `n + 1`), so `Ĥⁿ⁺¹(P, R/pR) = 0`.
  have hmodP_zero : IsZero (tateCohomology
      (Rep.res (P : Subgroup G).subtype (groupCohomology.modP R p)) (n + 1)) := by
    have hmono : Mono (TateCohomology.δ hSEdag (n + 1)) :=
      (TateCohomology.exact₃ hSEdag (n + 1)).mono_g ((hshift n hn0).eq_of_src _ _)
    exact @IsZero.of_mono _ _ _ _ _ (TateCohomology.δ hSEdag (n + 1)) hmono
      (hshift (n + 1) hn1)
  -- `p·(R/pR) = 0` and `P` is a `p`-group, so `R/pR` is induced over `P`
  -- (triviality:p-elementary at degree `q = n+1`).
  refine groupCohomology.isInduced_of_isPGroup_of_pSMul_eq_zero p P.isPGroup'
    (Rep.res (P : Subgroup G).subtype (groupCohomology.modP R p)) ?_ ⟨n + 1, hmodP_zero⟩
  exact fun a => by exact_mod_cast groupCohomology.smul_modP_eq_zero R p a

end groupCohomology
