/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TransitionNormColumnDelta

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactNormSideExact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteNegOneIsoQuot

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroIsoQuot

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjective

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.AugLimitJFibreSystem


/-!
# Q1(c2a): the named connecting map `δ : Ĥ⁻¹(G,A'') → Ĥ⁰(G,A')`, over the
universal-norm limit

Task
`q1c-residual-snakelift-refuted-reformulate-over-un-1` (Q1 piece (c2),
δ-construction half).  This module supplies the **named connecting map** of the
profinite Tate long exact sequence in the classical Tate degrees `(-1) → 0`,
carried over the **universal-norm limit** carriers:

    δ : Ĥ⁻¹(G, A'') = 𝔫_G A'' / I_G A''  →  Ĥ⁰(G, A') = (A')^G / N_G A',

as a `k`-linear map on the underlying quotient carriers

    Ĥ⁻¹(G, A'') = ↥(negOneLimitSub A'') ⧸ (augLimitSub A'').comap (negOneLimitSub A'').subtype,
    Ĥ⁰(G, A')  = ↥(tateZeroLimitSub A')   (blueprint Θ⁰(G,A') = (A')^G / N_G A').

## Why the *limit* carriers, not the raw residual layer (carrier correction)

The Q1(c2) residual connecting map was originally scaffolded with its **source**
over the raw residual finite Tate group of the deck group `Γ = U/V`
(`repNormKerRep (transitionLayerRep A'' V U) ⧸ repAugInNormKer …`).  The crux
lift-existence over that source is **REFUTED** — see the parent task
`q1c-residual-snakelift-refuted-reformulate-over-un` for the airtight
countermodel on `G = ℤ_p`, `k = ℤ/p`, trivial modules, `j = 0`: `hUN` controls
only the *universal* norms `N_U(-)`, which vanish for torsion trivial modules
over an infinite pro-`p` tower, while the raw-layer partial-norm kernels are
full, so no level-`V` lift of a raw-layer norm-kernel element exists.

Blueprint `cf:tate-les-lc`(i) + `cf:flexibility` build `δ` **not** at the raw
residual finite Tate group but over the universal-norm limit: for `i = -1`,
`Ĥ⁻¹(G,C) = varprojlim_U {}_N N_U(C) / varprojlim_U I_{G/U} N_U(C)` — the concrete
carrier built from `negOneLimit C` / `augLimit C` inside `layerNormLimit C`
(`UniversalNormLimits.lean`, firewall-clean), refined to `Submodule k` by
`negOneLimitSub` / `augLimitSub` (`TateProfiniteNegOneIsoQuot.lean`).

## The classical Tate snake recipe over the limit

For a norm-kernel LIMIT element `x'' ∈ negOneLimit A''` (a class of
`Ĥ⁻¹(G,A'')`):

* lift `x''` through `j` at the **limit** level via the proved whole-group
  right-exactness `layerNormLimitMap_surjective` (threading `hUN`) to
  `a ∈ layerNormLimit A` with `layerNormLimitMap A A'' j a = x''` — this is the
  step the raw layer could not perform;
* the **norm-shift** of `a` (its top/universal-norm component
  `layerNormLimitToUniversal A a ∈ N_G A`) is `j`-killed (the top component of a
  `negOneLimit` element vanishes), so by whole-group exactness `hexact` it is the
  `i`-image of a `G`-invariant `a₀ ∈ (A')^G` (`i`-mono pins `a₀`);
* `δ` sends `[x'']` to `[a₀] = tateZeroDiag A' a₀ ∈ Ĥ⁰(G,A')`.

Crucially `a₀` is an **invariant**, not a coherent norm-family: this dissolves the
`[a']=0` trap that the naive "read off a coherent `a' ∈ layerNormLimit A'`" recipe
falls into (its norm-shift lands in `N_G A' =` the killed denominator of `Θ⁰`).

## Scaffold-and-proof split (SOURCE.md clause 4)

`transitionDelta` is `Classical.choose` of `transitionDelta_exists`, whose proof
is a **machine-checked reduction**: single-valuedness of the snake value,
`k`-linearity and the `LinearMap`/`liftQ` packaging are completed and checked
here (consuming the limit middle-exactness `layerNormLimitMap_exact`, the
naturality `layerNormLimitToUniversal_naturality`, and `i`-mono `hmono`), and the
two genuinely analytic sublemmas are deferred to open follow-up children over the
LIMIT carriers:

* `sorry -- proof: …-2-3-2-1-1-1` — the limit snake lift-pair existence
  (`layerNormLimitMap_surjective` + norm-shift descent through `hexact`);
* `sorry -- proof: …-2-3-2-1-1-2` — the augmentation descent (a class in
  `I_G A''` snakes to `0`), i.e. that `δ` descends to `Ĥ⁻¹(G,A'')`.

## Reuse / firewall

Imports `TransitionNormColumnDelta`, `TateLESLimitExactNormSideExact`,
`TateProfiniteNegOneIsoQuot`, `TateProfiniteZeroIsoQuot`, all certified
transitively clean of the seven forbidden negative-descent modules.  No new norm
machinery is introduced; the `k`-linear refinements `layerNormLimitMapLinear`,
`layerNormLimitToUniversalLinear`, `tateNegOneDiagLinear`, `tateZeroDiagLinear`
are reused as-is.

-- blueprint.tex cf:tate-les-lc (connecting map `δ : Ĥ⁻¹(G,A'') → Ĥ⁰(G,A')`)
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable {A' A A'' : Rep.{u} k G} (i : A' ⟶ A) (j : A ⟶ A'')

omit [TotallyDisconnectedSpace G] in
/-- **The universal-norm shift of an augmentation-limit element vanishes.**  If a
coherent norm-family `x ∈ layerNormLimit A` has all its components in the
augmentation submodules (`x.1 ∈ augLimit A`, blueprint `I_G A`), then its
top/universal-norm projection `layerNormLimitToUniversal A x` (the `⊤`-component
`x_⊤ = N_{G/⊤}(x_⊤)`) is `0`: the `⊤`-component lies in
`augSub A ⊤ ⊆ normKer A ⊤ = ker N_{G/⊤}`, and `N_{G/⊤}` is the identity on
underlying values (`layerNorm_top_coe`), so `x_⊤ = N_{G/⊤}(x_⊤) = 0`. -/
-- blueprint.tex cf:flexibility (`N_{G/U}` kills augmentation ⇒ zero universal-norm shift)
theorem layerNormLimitToUniversal_eq_zero_of_augLimit (A : Rep.{u} k G)
    (x : ↥(layerNormLimitSub A)) (hx : x.val ∈ augLimit A) :
    ((layerNormLimitToUniversalLinear A x : universalNorms A) : A) = 0 := by
  rw [layerNormLimitToUniversalLinear_apply]
  have hmem : x.val (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))
      ∈ augSub A
        (OrderDual.ofDual (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))) :=
    hx.2 (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))
  have hker := augSub_le_normKer A
    (OrderDual.ofDual (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G))) hmem
  rw [normKer, LinearMap.mem_ker] at hker
  have htop := layerNorm_top_coe A
    (x.val (OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G)))
  -- rewrite through `N_{G/⊤} = id` and `x_⊤ ∈ ker N_{G/⊤}`
  rw [layerNormLimitToUniversal_coe, ← htop]
  exact congrArg Subtype.val hker

omit [TotallyDisconnectedSpace G] in
/-- **Augmentation lift at the limit level** (`cf:flexibility`, `i = -1`).  Every
augmentation-limit element `x'' ∈ I_G A''` (`x''.1 ∈ augLimit A''`) admits a
`j`-lift `ã ∈ layerNormLimit A` that is again an augmentation-limit element
(`ã.1 ∈ augLimit A`).  This is the augmentation-surjectivity half of the
flexibility lemma: the top map `Y(A,U) → Y(A'',U)` on augmentation submodules is
onto, assembled over `U` by the compact-product cofiltered-limit argument
(`\widetilde A_V = ∏_{σ∈G/U} A^V`, nonempty compact fibres).  Kept as the single
exported obligation (child `…-2-3-2-1-1-2-1`) consumed by the augmentation descent
inside `transitionDelta_exists`; because the lift is again augmentation, its
universal-norm shift vanishes (`layerNormLimitToUniversal_eq_zero_of_augLimit`),
which is exactly what forces `δ` to kill the augmentation classes. -/
-- blueprint.tex cf:flexibility (augmentation limit `I_G A → I_G A''` surjective; `i = -1`)
-- Length (~45 lines): necessary — one König application (the generic step is already the
-- lemma `nonempty_sections_of_compact_t2_cofiltered_system`) plus reindexing the section to
-- the dual index, its norm coherence, and the fibre condition, one fact each. No further
-- general lemma: "section of `augJFibreFunctor` ↦ element of `layerNormLimit`" has this one
-- consumer. Strategy is direct (mirrors `tateNegOneDiag_surjective`), not circular.
theorem transitionDelta_augLift_exists
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hUN : UNSurjHyp A A'' j) :
    ∀ x'' : ↥(negOneLimitSub A''), x''.val ∈ augLimit A'' →
      ∃ ã : ↥(layerNormLimitSub A),
        ã.val ∈ augLimit A ∧
        (layerNormLimitMapLinear A A'' j ã).val = x''.val := by
  -- `hi`, `hij`, `hexact`, `hmono` are part of port-source's statement but unused here.
  have _ := hi; have _ := hij; have _ := hexact; have _ := hmono
  intro x'' hx''aug
  -- The augmentation `j`-fibre inverse system over `x''.1 ∈ augLimit A''`
  -- (`AugLimitJFibreSystem.lean`) as a `Type u`-valued cofiltered inverse system.
  set F := augJFibreFunctor hA j hx''aug ⋙ forget TopCat with hF
  -- König: the compact cofiltered-limit lemma gives a nonempty set of sections,
  -- feeding the per-object nonempty/compact/Hausdorff facts and the transition
  -- continuity of the norm maps (mirrors `tateNegOneDiag_surjective`).
  have hsec : F.sections.Nonempty :=
    nonempty_sections_of_compact_t2_cofiltered_system F
      (fun V => (augJFibreFunctor hA j hx''aug).obj V |>.str)
      (fun V => augJFibreFunctor_obj_compactSpace hA hA'' j hj hx''aug V)
      (fun V => augJFibreFunctor_obj_t2Space hA j hx''aug V)
      (fun V => augJFibreFunctor_obj_nonempty hA hA'' j hj hUN hx''aug V)
      (fun {V W} f => ((augJFibreFunctor hA j hx''aug).map f).hom.continuous)
  obtain ⟨s, hs⟩ := hsec
  -- Reindex the section to the dual index: each component is the underlying
  -- `A^V`-value of the augmentation-layer element `(s V).1 ∈ augSub A V`.
  set ã : ∀ i : (OpenNormalSubgroup G)ᵒᵈ,
      Rep.quotientToInvariants A (OrderDual.ofDual i).toSubgroup :=
    fun i => (((s (OrderDual.ofDual i)).val : ↥(augSub A (OrderDual.ofDual i)))
      : Rep.quotientToInvariants A (OrderDual.ofDual i).toSubgroup) with hã
  -- Coherence: `ã` lies in the norm inverse limit `layerNormLimit A`.
  have hlim : ã ∈ layerNormLimit A := by
    rw [layerNormLimit, mem_AddInvLim]
    intro p q h
    have hVU : (OrderDual.ofDual q : OpenNormalSubgroup G) ≤ OrderDual.ofDual p :=
      OrderDual.ofDual_le_ofDual.mpr h
    have hcoh := hs (homOfLE hVU)
    change layerNormTransition (A := A) hVU (ã q) = ã p
    -- take underlying `A^U`-values of the section coherence equation
    exact congrArg
      (fun w : ↥(augJFibreSet j x''.val (OrderDual.ofDual p)) =>
        ((w.val : ↥(augSub A (OrderDual.ofDual p)))
          : Rep.quotientToInvariants A (OrderDual.ofDual p).toSubgroup)) hcoh
  -- Augmentation membership: each component lies in `augSub A`.
  have haug : ã ∈ augLimit A :=
    ⟨hlim, fun p => (s (OrderDual.ofDual p)).val.property⟩
  -- Assemble the lift; the fibre condition gives the `j`-image agreement.
  refine ⟨⟨ã, hlim⟩, haug, ?_⟩
  funext U
  rw [layerNormLimitMapLinear_coe, layerNormLimitMap_coe]
  have hmem := mem_augJFibreSet.1 (s (OrderDual.ofDual U)).property
  rw [augJTarget_apply] at hmem
  exact hmem

omit [TotallyDisconnectedSpace G] in
/-- **Limit snake lift-pair existence** (single source of truth).  For every
norm-kernel LIMIT element `x'' ∈ negOneLimit A''` (represented as
`x'' : ↥(negOneLimitSub A'')`) there is a limit lift `a ∈ layerNormLimit A` with
`layerNormLimitMap A A'' j a = x''`, together with a `G`-invariant
`a₀ ∈ (A')^G` whose `i`-image is the norm-shift `layerNormLimitToUniversal A a`.
This is the corrected (limit-level) version of the refuted raw-layer lift
(parent countermodel): at the limit level the `j`-induced map IS surjective
(`layerNormLimitMap_surjective`, threading `hUN`), so the lift exists.

Because `layerNormLimitMap_surjective` and the whole-group exactness `hexact` are
already available, this may be dischargeable directly; it is kept as the single
exported obligation (child `…-2-3-2-1-1-1`) consumed by `transitionDelta_exists`. -/
-- blueprint.tex cf:tate-les-lc(i) (limit snake lift pair exists)
-- Length (~55 lines): necessary — the snake recipe itself: limit lift through `j`, the
-- norm-shift is `G`-invariant and `j`-killed, descend through `i`, the descent is invariant.
-- Each step is a short appeal to an existing lemma; the invariance-from-`i`-mono step is a
-- five-line `Rep.hom_comm_apply` argument, not worth a general lemma here. Not circular.
theorem transitionDelta_snakeLift_exists
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hUN : UNSurjHyp A A'' j) :
    ∀ x'' : ↥(negOneLimitSub A''),
      ∃ (a : ↥(layerNormLimitSub A)) (a₀ : invariants A'.ρ),
        (layerNormLimitMapLinear A A'' j a).val = x''.val ∧
        i.hom.toLinearMap ((a₀ : A'))
            = ((layerNormLimitToUniversalLinear A a : universalNorms A) : A) := by
  classical
  -- `hij` is part of port-source's statement but unused here.
  have _ := hij
  intro x''
  -- The dual-index top layer `⊤ = G`.
  set Ut : (OpenNormalSubgroup G)ᵒᵈ :=
    OrderDual.toDual (topOpenNormal : OpenNormalSubgroup G) with hUt
  -- `x''` as a norm-kernel limit family.
  have hx2 : x''.val ∈ negOneLimit A'' := x''.property
  set z : ↥(layerNormLimit A'') := ⟨x''.val, hx2.1⟩ with hz
  -- (1) lift `x''` through `j` at the LIMIT level (whole-group right-exactness).
  obtain ⟨a, ha⟩ := layerNormLimitMap_surjective (i := i) (j := j)
    hA' hA hA'' hi hj hUN z
  -- The norm-shift `ntop` of `a` (its `⊤`/universal-norm component in `A`).
  set ntop : A :=
    ((layerNormLimitToUniversal A a : universalNorms A) : A) with hntopdef
  -- `ntop` is `G`-invariant: it is a `⊤`-fixed value (`Rep.quotientToInvariants A ⊤` = `A^G`).
  have hntop_inv : ∀ g : G, A.ρ g ntop = ntop := by
    intro g
    rw [hntopdef, layerNormLimitToUniversal_coe]
    have hmem := (Representation.mem_invariants
        (A.ρ.comp (topOpenNormal : OpenNormalSubgroup G).toSubgroup.subtype) _).mp
      (a.val Ut).property ⟨g, Subgroup.mem_top g⟩
    simpa using hmem
  -- (2) `j` kills `ntop`: by naturality it is `j.hom` of the `⊤`-component of
  -- `z = x''`, which lies in `normKer A'' ⊤ = ker(N_{G/⊤}) = ker(id) = 0`.
  have hjntop : j.hom ntop = 0 := by
    have hnat := layerNormLimitToUniversal_naturality A A'' j a
    rw [ha] at hnat
    rw [hntopdef, ← hnat, layerNormLimitToUniversal_coe, ← hUt]
    have hker : z.val Ut ∈ normKer A'' (topOpenNormal : OpenNormalSubgroup G) :=
      hx2.2 Ut
    have h0 : layerNorm A'' (topOpenNormal : OpenNormalSubgroup G) (z.val Ut) = 0 :=
      (LinearMap.mem_ker).mp hker
    have htop := layerNorm_top_coe A'' (z.val Ut)
    rw [h0] at htop
    simpa using htop.symm
  -- (3) descend `ntop` through `i` (whole-group exactness `hexact`).
  obtain ⟨a₀raw, ha₀eq⟩ := (hexact ntop).mp hjntop
  have ha₀eq' : i.hom a₀raw = ntop := ha₀eq
  -- `a₀raw` is `G`-invariant (`i`-mono + `Rep.hom_comm_apply` + `ntop` invariant).
  have ha₀inv : a₀raw ∈ invariants A'.ρ := by
    rw [Representation.mem_invariants]
    intro g
    apply hmono
    have h1 : i.hom (A'.ρ g a₀raw) = A.ρ g (i.hom a₀raw) := Rep.hom_comm_apply i g a₀raw
    change i.hom (A'.ρ g a₀raw) = i.hom a₀raw
    rw [h1, ha₀eq', hntop_inv g]
  refine ⟨⟨a.val, a.property⟩, ⟨a₀raw, ha₀inv⟩, ?_, ?_⟩
  · -- the limit lift maps to `x''`
    rw [layerNormLimitMapLinear_coe]
    exact congrArg Subtype.val ha
  · -- `i(a₀) = ntop = norm-shift of `a``
    rw [layerNormLimitToUniversalLinear_apply]
    exact ha₀eq

omit [TotallyDisconnectedSpace G] in
/-- **Single-valuedness of the snake value** (extracted from `transitionDelta_exists`).
Two valid limit snake data `(a₁, a0₁)`, `(a₂, a0₂)` over the same `j`-image give the same
class `tateZeroDiag A' a0₁ = tateZeroDiag A' a0₂`: the difference of the invariants lands in
`N_G A'` (limit middle-exactness `layerNormLimitMap_exact`, naturality of the norm-shift,
`i`-mono), i.e. in `ker (tateZeroDiagLinear A')`. -/
-- blueprint.tex cf:tate-les-lc (the snake value is independent of the chosen lifts)
-- Length (~45 lines): necessary — the snake well-definedness argument (difference is
-- `j`-killed, descends through `i`, lands in `N_G A'`). Extracted from
-- `transitionDelta_exists` (was 120+ lines) as its own lemma; the remaining bulk is the
-- `layerNormLimitSub`/`layerNormLimit` carrier bookkeeping of `hjd`. Not circular.
theorem transitionDelta_snakeValue_eq
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hUN : UNSurjHyp A A'' j)
    (a₁ a₂ : ↥(layerNormLimitSub A)) (a0₁ a0₂ : invariants A'.ρ)
    (hjeq : (layerNormLimitMapLinear A A'' j a₁).val = (layerNormLimitMapLinear A A'' j a₂).val)
    (hi1 : i.hom.toLinearMap ((a0₁ : A'))
        = ((layerNormLimitToUniversalLinear A a₁ : universalNorms A) : A))
    (hi2 : i.hom.toLinearMap ((a0₂ : A'))
        = ((layerNormLimitToUniversalLinear A a₂ : universalNorms A) : A)) :
    tateZeroDiagLinear A' a0₁ = tateZeroDiagLinear A' a0₂ := by
  -- level-`U` plain fixed-point middle exactness (input to `layerNormLimitMap_exact`)
  have hmid : ∀ U : OpenNormalSubgroup G,
      Function.Exact (fixedRepMap A' A i U.toSubgroup).hom
        (fixedRepMap A A'' j U.toSubgroup).hom :=
    fun U => fixedRepMap_exact A' A A'' i j hij hexact hmono U
  -- `a₁ - a₂` (as a `layerNormLimit A` family, the literal `d` below) is `j`-killed.
  have hjd : layerNormLimitMap A A'' j (⟨(a₁ - a₂).val, (a₁ - a₂).property⟩ : layerNormLimit A) = 0
      := by
    apply Subtype.ext
    funext U
    rw [layerNormLimitMap_coe]
    have hcU : (layerNormLimitMapLinear A A'' j a₁).val U
        = (layerNormLimitMapLinear A A'' j a₂).val U := congrFun hjeq U
    rw [layerNormLimitMapLinear_coe, layerNormLimitMapLinear_coe,
      layerNormLimitMap_coe, layerNormLimitMap_coe] at hcU
    have hdU : (⟨(a₁ - a₂).val, (a₁ - a₂).property⟩ : layerNormLimit A).val U = a₁.val U - a₂.val U
        := by
      change (a₁ - a₂).val U = _
      rw [AddSubgroupClass.coe_sub]
      rfl
    rw [hdU, map_sub, hcU, sub_self]
    rfl
  -- descend `d` through `i` at the limit level (middle exactness).
  obtain ⟨b, hb⟩ :=
    (layerNormLimitMap_exact hA' hA hA'' hi hj hUN hij hmid
      (⟨(a₁ - a₂).val, (a₁ - a₂).property⟩ : layerNormLimit A)).mp hjd
  -- `i(a0₁ - a0₂) = i(layerNormLimitToUniversal A' b)`, hence (by `i`-mono) equal.
  have key : i.hom.toLinearMap ((a0₁ - a0₂ : invariants A'.ρ) : A')
      = i.hom.toLinearMap ((layerNormLimitToUniversal A' b : universalNorms A') : A') := by
    have hnat := layerNormLimitToUniversal_naturality A' A i b
    rw [hb] at hnat
    -- hnat : ↑(LtU A d) = i.hom ↑(LtU A' b)
    rw [AddSubgroupClass.coe_sub, map_sub, hi1, hi2, ← AddSubgroupClass.coe_sub, ← map_sub]
    -- goal: ↑(LtULinear A (a₁ - a₂)) = i.hom.toLinearMap ↑(LtU A' b)
    rw [show i.hom.toLinearMap ((layerNormLimitToUniversal A' b : universalNorms A') : A')
          = i.hom ((layerNormLimitToUniversal A' b : universalNorms A') : A') from rfl,
      ← hnat]
    -- goal: ↑(LtULinear A (a₁ - a₂)) = ↑(LtU A d)
    rw [layerNormLimitToUniversalLinear_apply]
    rfl
  have heq : ((a0₁ - a0₂ : invariants A'.ρ) : A')
      = ((layerNormLimitToUniversal A' b : universalNorms A') : A') := hmono key
  -- so `a0₁ - a0₂ ∈ ker (tateZeroDiagLinear A') = N_G A'`.
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, tateZeroDiagLinear_ker,
    Submodule.mem_comap, Submodule.subtype_apply, heq]
  exact SetLike.coe_mem _

omit [TotallyDisconnectedSpace G] in
/-- **Augmentation descent** (extracted from `transitionDelta_exists`; child `…-2-3-2-1-1-2`).
A snake datum `(a, a₀)` over an augmentation class `x'' ∈ I_G A''` has snake value `0`:
an augmentation lift `ã` (`transitionDelta_augLift_exists`) has vanishing universal-norm shift,
so `(ã, 0)` is a second datum over `x''`, and single-valuedness collapses the value to `0`. -/
-- blueprint.tex cf:tate-les-lc (the snake value kills the augmentation classes)
theorem transitionDelta_snakeValue_eq_zero_of_augLimit
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hUN : UNSurjHyp A A'' j)
    (x'' : ↥(negOneLimitSub A'')) (a : ↥(layerNormLimitSub A)) (a₀ : invariants A'.ρ)
    (hx'' : x''.val ∈ augLimit A'')
    (hja : (layerNormLimitMapLinear A A'' j a).val = x''.val)
    (hia₀ : i.hom.toLinearMap ((a₀ : A'))
        = ((layerNormLimitToUniversalLinear A a : universalNorms A) : A)) :
    tateZeroDiagLinear A' a₀ = 0 := by
  have hsv := transitionDelta_snakeValue_eq i j hA' hA hA'' hi hj hij hexact hmono hUN
  -- Augmentation surjectivity: pick a lift `ã` that is again augmentation.
  obtain ⟨ã, hãaug, hãj⟩ :=
    transitionDelta_augLift_exists i j hA' hA hA'' hi hj hij hexact hmono hUN x'' hx''
  -- Its universal-norm shift vanishes (norm kills augmentation).
  have hz : ((layerNormLimitToUniversalLinear A ã : universalNorms A) : A) = 0 :=
    layerNormLimitToUniversal_eq_zero_of_augLimit A ã hãaug
  -- Hence `(ã, 0)` is a valid snake datum for `x''`: `i 0 = 0 = norm-shift(ã)`.
  have hi0 : i.hom.toLinearMap ((0 : invariants A'.ρ) : A')
      = ((layerNormLimitToUniversalLinear A ã : universalNorms A) : A) := by
    rw [hz, ZeroMemClass.coe_zero, map_zero]
  -- Single-valuedness collapses the given datum's value to that of `(ã, 0)`, i.e. `0`.
  have hcollapse := hsv a ã a₀ 0 (by rw [hja]; exact hãj.symm) hia₀ hi0
  rw [hcollapse, map_zero]

omit [TotallyDisconnectedSpace G] in
/-- **Existence of the connecting map** `δ : Ĥ⁻¹(G,A'') → Ĥ⁰(G,A')` with its
snake characterizing property.

The map is `k`-linear from `Ĥ⁻¹(G,A'') = ↥(negOneLimitSub A'') ⧸ (augLimitSub A'')…`
to `Ĥ⁰(G,A') = ↥(tateZeroLimitSub A')`, characterized by the snake recipe: for a
norm-kernel limit element `x'' ∈ negOneLimit A''`, any limit lift
`a ∈ layerNormLimit A` with `layerNormLimitMap A A'' j a = x''`, and any invariant
`a₀ ∈ (A')^G` with `i(a₀) = (norm-shift of a)`, the map sends `[x'']` to
`tateZeroDiag A' a₀`.

The analytic content — existence of such lifts (child `…-1`) and the
augmentation descent (child `…-2`) — is deferred; single-valuedness and linearity
are completed here. -/
-- blueprint.tex cf:tate-les-lc (connecting map, snake recipe over the universal-norm limit)
-- Length (~50 lines, down from 120+ after extracting `transitionDelta_snakeValue_eq` and
-- `transitionDelta_snakeValue_eq_zero_of_augLimit`): necessary — the remaining body builds
-- the `k`-linear snake map from chosen data (`map_add'`/`map_smul'` each reduce to
-- single-valuedness) and descends it along `liftQ`. Strategy is the standard one; not
-- circular.
theorem transitionDelta_exists
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hUN : UNSurjHyp A A'' j) :
    ∃ δ : (↥(negOneLimitSub A'') ⧸
              (augLimitSub A'').comap (negOneLimitSub A'').subtype)
            →ₗ[k] ↥(tateZeroLimitSub A'),
      ∀ (x'' : ↥(negOneLimitSub A''))
        (a : ↥(layerNormLimitSub A)) (a₀ : invariants A'.ρ),
        (layerNormLimitMapLinear A A'' j a).val = x''.val →
        i.hom.toLinearMap ((a₀ : A'))
            = ((layerNormLimitToUniversalLinear A a : universalNorms A) : A) →
        δ (Submodule.Quotient.mk x'') = tateZeroDiagLinear A' a₀ := by
  -- (1) limit lift-existence (child `…-2-3-2-1-1-1`)
  have hlift := transitionDelta_snakeLift_exists i j hA' hA hA'' hi hj hij hexact hmono hUN
  -- single-valuedness of the snake value
  have hsv := transitionDelta_snakeValue_eq i j hA' hA hA'' hi hj hij hexact hmono hUN
  -- augmentation descent: a class in `I_G A''` snakes to `0`
  have haug := transitionDelta_snakeValue_eq_zero_of_augLimit i j hA' hA hA'' hi hj hij hexact
    hmono hUN
  -- Choose a snake datum for every norm-kernel limit element.
  choose a a₀ ha ha₀ using hlift
  -- The snake value as a `k`-linear map on the norm-kernel limit carrier.
  let g : ↥(negOneLimitSub A'') →ₗ[k] ↥(tateZeroLimitSub A') :=
    { toFun := fun x'' => tateZeroDiagLinear A' (a₀ x'')
      map_add' := fun x y => by
        have e2 : (layerNormLimitMapLinear A A'' j (a x + a y)).val = (x + y).val := by
          rw [map_add]
          change (layerNormLimitMapLinear A A'' j (a x)).val
              + (layerNormLimitMapLinear A A'' j (a y)).val = _
          rw [ha x, ha y]
          rfl
        have e3 : i.hom.toLinearMap ((a₀ x + a₀ y : invariants A'.ρ) : A')
            = ((layerNormLimitToUniversalLinear A (a x + a y) : universalNorms A) : A) := by
          simp only [AddMemClass.coe_add, map_add, ha₀ x, ha₀ y]
        change tateZeroDiagLinear A' (a₀ (x + y))
            = tateZeroDiagLinear A' (a₀ x) + tateZeroDiagLinear A' (a₀ y)
        rw [← map_add]
        exact hsv (a (x + y)) (a x + a y) (a₀ (x + y)) (a₀ x + a₀ y)
          (by rw [ha (x + y)]; exact e2.symm) (ha₀ (x + y)) e3
      map_smul' := fun m x => by
        have e2 : (layerNormLimitMapLinear A A'' j (m • a x)).val = (m • x).val := by
          rw [map_smul]
          simp only [SetLike.val_smul, ha x]
        have e3 : i.hom.toLinearMap ((m • a₀ x : invariants A'.ρ) : A')
            = ((layerNormLimitToUniversalLinear A (m • a x) : universalNorms A) : A) := by
          simp only [SetLike.val_smul, map_smul, ha₀ x]
        change tateZeroDiagLinear A' (a₀ (m • x))
            = (RingHom.id k) m • tateZeroDiagLinear A' (a₀ x)
        rw [RingHom.id_apply, ← map_smul]
        exact hsv (a (m • x)) (m • a x) (a₀ (m • x)) (m • a₀ x)
          (by rw [ha (m • x)]; exact e2.symm) (ha₀ (m • x)) e3 }
  -- `g` kills the augmentation submodule, so it descends to `Ĥ⁻¹(G,A'')`.
  have hker : (augLimitSub A'').comap (negOneLimitSub A'').subtype ≤ LinearMap.ker g := by
    intro x'' hx''
    rw [LinearMap.mem_ker]
    rw [Submodule.mem_comap, Submodule.subtype_apply, mem_augLimitSub] at hx''
    exact haug x'' (a x'') (a₀ x'') hx'' (ha x'') (ha₀ x'')
  refine ⟨((augLimitSub A'').comap (negOneLimitSub A'').subtype).liftQ g hker, ?_⟩
  intro x'' a₁ a0₁ h1 h2
  rw [Submodule.liftQ_apply]
  change tateZeroDiagLinear A' (a₀ x'') = tateZeroDiagLinear A' a0₁
  exact hsv (a x'') a₁ (a₀ x'') a0₁ (by rw [ha x'']; exact h1.symm) (ha₀ x'') h2

/-- **The named connecting map** `δ : Ĥ⁻¹(G,A'') → Ĥ⁰(G,A')`, as a `k`-linear map
on the underlying Tate limit quotient carriers.  Defined as a choice of the map
guaranteed by `transitionDelta_exists`; its defining snake relation is
`transitionDelta_spec`. -/
-- blueprint.tex cf:tate-les-lc (named connecting map `δ`)
noncomputable def transitionDelta
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hUN : UNSurjHyp A A'' j) :
    (↥(negOneLimitSub A'') ⧸
        (augLimitSub A'').comap (negOneLimitSub A'').subtype)
      →ₗ[k] ↥(tateZeroLimitSub A') :=
  (transitionDelta_exists i j hA' hA hA'' hi hj hij hexact hmono hUN).choose

omit [TotallyDisconnectedSpace G] in
/-- **The snake characterizing property of the connecting map.**  For a
norm-kernel limit element `x'' ∈ negOneLimit A''`, any limit lift
`a ∈ layerNormLimit A` with `layerNormLimitMap A A'' j a = x''`, and any invariant
`a₀ ∈ (A')^G` with `i(a₀) = (norm-shift of a)`, the connecting map sends `[x'']`
to `tateZeroDiag A' a₀`. -/
-- blueprint.tex cf:tate-les-lc (defining snake relation of `δ`)
theorem transitionDelta_spec
    (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hA' hA i) (hj : IsContinuousFixedMap hA hA'' j)
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hUN : UNSurjHyp A A'' j)
    (x'' : ↥(negOneLimitSub A''))
    (a : ↥(layerNormLimitSub A)) (a₀ : invariants A'.ρ)
    (ha : (layerNormLimitMapLinear A A'' j a).val = x''.val)
    (ha₀ : i.hom.toLinearMap ((a₀ : A'))
        = ((layerNormLimitToUniversalLinear A a : universalNorms A) : A)) :
    transitionDelta i j hA' hA hA'' hi hj hij hexact hmono hUN
        (Submodule.Quotient.mk x'') = tateZeroDiagLinear A' a₀ :=
  (transitionDelta_exists i j hA' hA hA'' hi hj hij hexact hmono hUN).choose_spec
    x'' a a₀ ha ha₀

end ClassFieldTheory
