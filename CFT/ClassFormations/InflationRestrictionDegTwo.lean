/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.RelativeInflation
import CFT.Foundations.TateChangeOfGroup
import CFT.Foundations.TateResCorBridge

/-!
# Degree-2 inflation–restriction (Hochschild–Serre) exactness under `Ĥ¹(N,A)=0`

For a **finite** group `Γ`, a normal subgroup `N ⊴ Γ`, and `A : Rep ℤ Γ` whose
degree-1 restriction cohomology `Ĥ¹(N, A)` vanishes, the degree-2 stretch of the
Lyndon–Hochschild–Serre inflation–restriction sequence

    0 ⟶ Ĥ²(Γ/N, Aᴺ) --inf--> Ĥ²(Γ, A) --res--> Ĥ²(N, A)

is exact.  Concretely this file records the two facts making up that exactness:

* `CFT.Foundations.injective_tateInflation_two` — inflation is injective
  (exactness at the left-hand `Ĥ²(Γ/N, Aᴺ)`); and
* `CFT.Foundations.range_tateInflation_two_eq_ker_res` — the image of inflation
  equals the kernel of restriction (exactness at the middle `Ĥ²(Γ, A)`).

Here `Aᴺ = fixedRep A N = A.quotientToInvariants N`, `inf` is the positive-range
Tate inflation `CFT.ClassFormations.RelativeInflation.tateInflationHom N A 2`, and
`res` is `CFT.Foundations.tateRes A N 2`.

## Blueprint provenance / faithfulness

Faithful to `blueprint.tex` `\label{foundations:inf-res}` (Prop. 1.29), the
degree-2 case of the inflation–restriction sequence.  The hypothesis
`Ĥ¹(N, A) = 0` (`hN1`) is exactly what makes the transgression term drop and the
sequence begin `0 → Ĥ²(Γ/N, Aᴺ) → …`; it is carried as a hypothesis (it is the
class-module degree-1 vanishing supplied by the consumer
`CFT.ClassFormations.nonempty_tateCohomology_two_fixedRep_equiv`).  **Both** the
injectivity and the `im inf = ker res` halves are needed by that consumer to pin
the image order, so neither is weakened away.

## File location note

The blueprint declarations live in the `CFT.Foundations` namespace (they are the
Foundations-level inflation–restriction API), but this module *depends on*
`CFT.ClassFormations.RelativeInflation.tateInflationHom`, which sits above
`CFT/Foundations/` in the import DAG.  Placing the file in `CFT/Foundations/`
would create an import cycle, so it lives under `CFT/ClassFormations/` while
keeping the declarations in the `CFT.Foundations` namespace for the consumer
contract.

## Reuse / route

The degree-1 five-term sequence is Mathlib's `groupCohomology.H1InfRes` /
`H1InfRes_exact` (wrapped as `CFT.Foundations.infResH1`).  The degree-2 case is
obtained either by a dimension shift transporting the degree-1 inf-res across the
Tate long exact sequences (`CFT/ClassFormations/RelativeTNDimShift.lean`,
`CFT/Foundations/LongExactSequence.lean`), or by a direct seven-term assembly
from the transgression map (`CFT/Foundations/InflationRestriction.lean`,
`foundations-15-1`).
-/

open CategoryTheory CategoryTheory.Limits

namespace CFT.Foundations

variable {Γ : Type} [Group Γ] [Finite Γ] (N : Subgroup Γ) [N.Normal]
  [Finite ↥N] [Finite (Γ ⧸ N)] (A : Rep ℤ Γ)

omit [Finite Γ] [Finite ↥N] [Finite (Γ ⧸ N)] in
/-- **API lemma for `infResComplexHigher`'s first map** (the intended unfolding point of
that `ShortComplex.mk`): it is the inflation of `RelativeInflation`.  Stated here rather
than in `CFT/Foundations/InflationRestriction.lean` because `RelativeInflation.inflation`
sits above `CFT/Foundations/` in the import DAG (see the file location note above), so the
consumers below read the short complex through a lemma instead of through a defeq step
(PORT_STANDARD.md rule 2).  The definition itself is a transparent wrapper and the real fix
is `attribute [implicit_reducible] infResComplexHigher` next to that `def`; it is verified
and deferred (not forbidden) — see the `deferred` record
`dashboard/definitions/CFT.Foundations.infResComplexHigher.json` and task
`port-classformations-l02-1-1` for the measured cost of landing it. -/
private theorem infResComplexHigher_f' (n : ℕ) (hn : 1 ≤ n)
    (hvanish : ∀ i, 1 ≤ i → i ≤ n - 1 →
      IsZero (groupCohomology (Rep.res N.subtype A) i)) :
    (infResComplexHigher A N n hn hvanish).f
      = CFT.ClassFormations.RelativeInflation.inflation N A n := rfl

omit [Finite Γ] [Finite ↥N] [Finite (Γ ⧸ N)] in
set_option backward.isDefEq.respectTransparency false in
/-- **Degree-2 inflation is a monomorphism**, read off the first map of the
inflation–restriction short complex (declared seam; see the annotation). -/
theorem mono_inflation_two
    (hvanish : ∀ i, 1 ≤ i → i ≤ 2 - 1 →
      IsZero (groupCohomology (Rep.res N.subtype A) i)) :
    Mono (CFT.ClassFormations.RelativeInflation.inflation N A 2) := by
  -- The seam: transporting `Mono` along the `rfl` lemma `infResComplexHigher_f'` identifies
  -- the short complex's `X₁` with `groupCohomology (fixedRep N A) 2`, which needs the
  -- `ShortComplex.mk` wrapper `CFT.Foundations.infResComplexHigher` to unfold.  The fix is
  -- `@[implicit_reducible]` on that definition — measured to work and to keep the tree green,
  -- deferred because it must be written in the home module, whose own 14 inherited *declared*
  -- seams then come under rule 2 (see the `deferred` verdict under dashboard/definitions/ and
  -- task port-classformations-l02-1-1).
  have hmono := infResComplexHigher_mono A N 2 (by norm_num) hvanish
  rwa [infResComplexHigher_f'] at hmono

/-- **Degree-2 inflation is injective under `Ĥ¹(N, A) = 0`**
(`blueprint.tex foundations:inf-res`, Prop. 1.29, degree-2 case; exactness at the
left-hand `Ĥ²(Γ/N, Aᴺ)`).

The positive-range Tate inflation
`CFT.ClassFormations.RelativeInflation.tateInflationHom N A 2 :
Ĥ²(Γ/N, Aᴺ) →+ Ĥ²(Γ, A)` is injective whenever the middle degree-1 cohomology
`Ĥ¹(N, A)` vanishes. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — inf injective in degree 2 under Ĥ¹(N,A)=0.
theorem injective_tateInflation_two
    (hN1 : IsZero (tateCohomology (Rep.res N.subtype A) 1)) :
    Function.Injective ⇑(CFT.ClassFormations.RelativeInflation.tateInflationHom N A 2) := by
  -- For `N` finite and degree `1 ≥ 1`, Tate cohomology is ordinary cohomology,
  -- so the hypothesis `Ĥ¹(N, A) = 0` transports to `H¹(N, A) = 0`.
  have hN1' : IsZero (groupCohomology (Rep.res N.subtype A) 1) :=
    hN1.of_iso (tateCohomologyIsoGroupCohomology (Rep.res N.subtype A) 1).symm
  -- The degree-2 five-term inf–res sequence has vanishing hypothesis
  -- `Hⁱ(N, A) = 0` for `1 ≤ i ≤ 1`, i.e. exactly `H¹(N, A) = 0`.
  have hvanish : ∀ i, 1 ≤ i → i ≤ 2 - 1 →
      IsZero (groupCohomology (Rep.res N.subtype A) i) := by
    intro i hi1 hi2
    interval_cases i
    exact hN1'
  -- The leftmost `0 →` exactness of the degree-2 five-term sequence: inflation
  -- `H²(Γ/N, Aᴺ) → H²(Γ, A)` is a monomorphism (`infResComplexHigher_mono` at `n = 2`).
  -- `(infResComplexHigher A N 2 …).f = inf A N 2 = RelativeInflation.inflation N A 2`,
  -- read off through the API lemma above rather than by unfolding the short complex.
  -- `(infResComplexHigher A N 2 …).f = RelativeInflation.inflation N A 2` (the declared seam
  -- is isolated in `mono_inflation_two`, just above).
  have hmonoInfl : Mono (CFT.ClassFormations.RelativeInflation.inflation N A 2) :=
    mono_inflation_two N A hvanish
  -- Tate inflation is ordinary inflation flanked by the (iso) Tate↔ordinary bridges,
  -- hence still a monomorphism.
  have hmonoTate :
      Mono (CFT.ClassFormations.RelativeInflation.tateInflation N A 2) := by
    rw [CFT.ClassFormations.RelativeInflation.tateInflation]
    infer_instance
  -- A monomorphism of `ModuleCat` is injective on underlying elements.
  have hinj := (ModuleCat.mono_iff_injective
    (CFT.ClassFormations.RelativeInflation.tateInflation N A 2)).mp hmonoTate
  rw [CFT.ClassFormations.RelativeInflation.tateInflationHom]
  simpa using hinj

/-- **Degree-2 inflation–restriction exactness at the middle**
(`blueprint.tex foundations:inf-res`, Prop. 1.29, degree-2 case; exactness at
`Ĥ²(Γ, A)`).

The image of the positive-range Tate inflation
`CFT.ClassFormations.RelativeInflation.tateInflationHom N A 2` equals the kernel
of the Tate restriction `CFT.Foundations.tateRes A N 2 : Ĥ²(Γ, A) → Ĥ²(N, A)`,
whenever the middle degree-1 cohomology `Ĥ¹(N, A)` vanishes. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — im inf = ker res in degree 2 under Ĥ¹(N,A)=0.
-- Long proof (≈75 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly yes: the mathematical input is one line
--   (`infResComplexHigher_exact` in degree 2), and everything else is the transport of a
--   *set-level* statement (`range = ker`) across the three Tate↔ordinary comparison isos
--   `τ`, `τq`, `τr`.  A set equality is proved by two inclusions, and each inclusion has to
--   conjugate an element by `τ` and cancel it again, so the element bookkeeping is genuinely
--   twice.
-- * General lemma to extract, or a construction to fix?  The repetition that *was* there is
--   extracted: the two pointwise bridges `hInflPt` (`τ.hom ∘ tateInflationHom = inf ∘ τq.hom`)
--   and `hResPt` (`τr.hom ∘ tateRes = res ∘ τ.hom`) were each written out twice in the ported
--   proof and are now stated once and used in both inclusions (−13 lines).  The fully general
--   lemma behind the proof — "an iso-conjugated exact sequence has `range = ker`" — is
--   Mathlib's business (`ShortComplex.Exact` transported along an iso of short complexes); it
--   is not stated here because `tateInflationHom`/`tateRes` are `AddMonoidHom`s and the
--   statement asked for is about `AddMonoidHom.range`/`.ker`, not about a short complex.
-- * Strategy suboptimal or circular?  Not circular: it uses only the ordinary-cohomology
--   exactness and the comparison isos, never itself or its degree-2 mono sibling.  The one
--   shortcut that would shorten it — building the iso of short complexes and quoting
--   `ShortComplex.exact_iff_of_iso` — needs the Tate-side short complex, which this file does
--   not have (only the two maps); that is a genuine follow-up, not a defect here.
theorem range_tateInflation_two_eq_ker_res
    (hN1 : IsZero (tateCohomology (Rep.res N.subtype A) 1)) :
    (CFT.ClassFormations.RelativeInflation.tateInflationHom N A 2).range
      = (tateRes A N 2).hom.toAddMonoidHom.ker := by
  classical
  -- Comparison isomorphisms `Ĥ² ≅ H²` at the three modules involved.
  set τ := tateCohomologyIsoGroupCohomology A 2 with hτ
  set τq := tateCohomologyIsoGroupCohomology
    (CFT.ClassFormations.RelativeInflation.fixedRep N A) 2 with hτq
  set τr := tateCohomologyIsoGroupCohomology (Rep.res N.subtype A) 2 with hτr
  -- Ordinary-cohomology vanishing `H¹(N,A)=0` transported from the Tate one `hN1`.
  have hvanish : ∀ i, 1 ≤ i → i ≤ 2 - 1 →
      IsZero (groupCohomology (Rep.res N.subtype A) i) := by
    intro i hi1 hi2
    have hi : i = 1 := by omega
    subst hi
    exact hN1.of_iso (tateCohomologyIsoGroupCohomology (Rep.res N.subtype A) 1).symm
  -- Ordinary-cohomology degree-2 inf–res exactness at `H²(Γ,A)` (already proven).
  have hExact := infResComplexHigher_exact A N 2 (by norm_num) hvanish
  -- (M1) Inflation bridge: `tateInflation ≫ τ.hom = τq.hom ≫ inf` (from the
  -- definition of `tateInflation`, cancelling `τ.inv ≫ τ.hom`; `inflation = inf`).
  have M1 : CFT.ClassFormations.RelativeInflation.tateInflation N A 2 ≫ τ.hom
      = τq.hom ≫ inf A N 2 := by
    simp only [CFT.ClassFormations.RelativeInflation.tateInflation]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  -- (M2) Restriction bridge: `tateRes ≫ τr.hom = τ.hom ≫ res` (`tateRes_comp_iso_hom`).
  have M2 : tateRes A N 2 ≫ τr.hom = τ.hom ≫ res A N 2 :=
    tateRes_comp_iso_hom A N 2
  -- Ordinary complex identity `inf ≫ res = 0`.
  have hInfRes0 : inf A N 2 ≫ res A N 2 = 0 :=
    CFT.ClassFormations.RelativeInflation.inflation_comp_res N A 2
  -- The two bridges, read pointwise; each is used in both inclusions below.
  have hInflPt : ∀ x, τ.hom (CFT.ClassFormations.RelativeInflation.tateInflationHom N A 2 x)
      = (inf A N 2) (τq.hom x) := by
    intro x
    change τ.hom ((CFT.ClassFormations.RelativeInflation.tateInflation N A 2) x) = _
    rw [← ModuleCat.comp_apply, M1, ModuleCat.comp_apply]
  have hResPt : ∀ v, τr.hom ((tateRes A N 2) v) = (res A N 2) (τ.hom v) := fun v => by
    rw [← ModuleCat.comp_apply, M2, ModuleCat.comp_apply]
  rw [ShortComplex.moduleCat_exact_iff] at hExact
  ext y
  simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  constructor
  · -- `im inf ⊆ ker res`: use `res ∘ inf = 0` across the bridges.
    rintro ⟨x, rfl⟩
    set v := CFT.ClassFormations.RelativeInflation.tateInflationHom N A 2 x with hv
    -- So `τr.hom (tateRes v) = res (inf (τq.hom x)) = 0`.
    have key : τr.hom ((tateRes A N 2) v) = 0 := by
      rw [hResPt v, hInflPt x, ← ModuleCat.comp_apply, hInfRes0]
      rfl
    -- Cancel `τr` (an iso) to conclude `tateRes v = 0`.
    have hzero : (tateRes A N 2) v = 0 := by
      calc (tateRes A N 2) v
          = τr.inv (τr.hom ((tateRes A N 2) v)) := (ModuleCat.inv_hom_apply τr _).symm
        _ = τr.inv 0 := by rw [key]
        _ = 0 := map_zero _
    exact hzero
  · -- `ker res ⊆ im inf`: pull the class through `τ`, apply ordinary exactness.
    intro hy
    -- `res (τ.hom y) = 0` from `tateRes y = 0` across (M2).
    have hry : (res A N 2) (τ.hom y) = 0 := by
      rw [← hResPt y]
      have h0 : (tateRes A N 2) y = 0 := hy
      rw [h0, map_zero]
    -- Feed `τ.hom y` into the exactness (`g (τ.hom y) = 0`).
    have hg0 : (infResComplexHigher A N 2 (by norm_num) hvanish).g (τ.hom y) = 0 := by
      apply Subtype.ext
      change (res A N 2) (τ.hom y) = 0
      exact hry
    obtain ⟨x₁, hx₁⟩ := hExact (τ.hom y) hg0
    -- `hx₁ : inf x₁ = τ.hom y`.  Take `x := τq.inv x₁`.
    refine ⟨τq.inv x₁, ?_⟩
    -- Show equality after applying the iso `τ`, then cancel.
    have step : τ.hom (CFT.ClassFormations.RelativeInflation.tateInflationHom N A 2
        (τq.inv x₁)) = τ.hom y := by
      rw [hInflPt (τq.inv x₁)]
      -- BUMP (A.1): `rw [ModuleCat.hom_inv_apply]` cannot abstract `x₁` across the
      -- `(infResComplexHigher …).X₁ ≡ groupCohomology (fixedRep N A) 2` seam; apply it as a term.
      exact (congrArg (fun z => (inf A N 2) z) (ModuleCat.hom_inv_apply τq x₁)).trans hx₁
    calc CFT.ClassFormations.RelativeInflation.tateInflationHom N A 2 (τq.inv x₁)
        = τ.inv (τ.hom (CFT.ClassFormations.RelativeInflation.tateInflationHom N A 2
            (τq.inv x₁))) := (ModuleCat.inv_hom_apply τ _).symm
      _ = τ.inv (τ.hom y) := by rw [step]
      _ = y := ModuleCat.inv_hom_apply τ y

end CFT.Foundations
