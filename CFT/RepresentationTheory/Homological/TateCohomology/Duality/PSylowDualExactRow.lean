/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual

public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Pontryagin (`ℚ/ℤ`) dual exactness for compact abelian groups (`dual-5-2-2-2-lowerexact`)

Task `dual-5-2-2-2-lowerexact`, Deliverable 1.  The **analytic core** of the
lower row of the pos, `p`-primary five-lemma ladder (`dual-5-2-2-2`, blueprint
`dual:abstract`(ii) / `dual:ii-content` Step 3, `i ≥ 2`): the topological
(Pontryagin) `ℚ/ℤ`-dual functor `X ↦ (X →ₜ+ QModZd) = Hom_cts(X, ℚ/ℤ)` sends a
*continuous* exact pair of **compact** (profinite / totally disconnected) abelian
groups to an exact pair in reverse order.

Unlike the discrete `A`-side row of the `i ≤ 0` general branch — whose dual
exactness is supplied by `tateDual_exact` (`CFT/Duality/DualExactRow.lean`) via
the algebraic `characterModule_dual_exact` transport — the pos `p`-primary lower
row lives over the compact `p`-Sylow comap subgroups
`(abelianProfinitePSylow p ↥(tateProfinite M n)).comap eTgt.toAddMonoidHom`
(`n = 2-i, 3-i ≤ 0`), whose `ℚ/ℤ`-dual is the topological dual
`ContinuousAddMonoidHom.compLeft QModZd φ` of *continuous* maps.  Here the
discrete/algebraic character-module transport does **not** apply: continuous
characters `X →ₜ+ QModZd` are a proper subgroup of the algebraic character module
`X →+ QModZd`, and exactness of `Hom_cts(-, ℚ/ℤ)` uses the **compactness /
continuity** essentially (it is the Pontryagin duality of compact abelian
groups).

## This module

* `compLeftQModZd_exact` — the general Pontryagin-dual exactness lemma for a
  continuous exact pair of compact totally-disconnected abelian groups.  Its
  proof (the extension-of-characters half — Pontryagin duality: a continuous
  `ℚ/ℤ`-character of a closed subgroup extends to the whole compact group) is
  deferred to the proof child `dual-5-2-2-2-lowerexact-1`.

The remaining deliverables of `dual-5-2-2-2-lowerexact` — the three A-side
negative-degree `p`-Sylow exactness nodes (Deliverable 2, child
`dual-5-2-2-2-lowerexact-2`) and the packaged dual rows (Deliverable 3, child
`dual-5-2-2-2-lowerexact-3`) — consume this lemma at the underlying maps of
`pSylowComapCtsMap` (`CFT/Duality/GeneralBijectivityPosPrimary.lean`).

## Reuse

* `QModZd`, `→ₜ+`, `ContinuousAddMonoidHom.compLeft`
  (`CFT/Duality/TopologicalDual.lean`, `Mathlib.Topology.Algebra.Group.CompactOpen`).
  We do **not** reintroduce a local dual notion.
-/

@[expose] public section

open Function

namespace TateCohomology

variable {X Y Z : Type}
  [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
  [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z]

omit [IsTopologicalAddGroup Y] [T2Space Y] [TotallyDisconnectedSpace Y]
  [IsTopologicalAddGroup Z] [CompactSpace Z] [TotallyDisconnectedSpace Z] in
/-- **Continuous factorization through the range subgroup.**  A continuous
`ℚ/ℤ`-character `ψ : Y →ₜ+ QModZd` that vanishes on `ker φ₂` factors through the
topological range subgroup `H := AddMonoidHom.range φ₂` as a *continuous* character
`ψ' : ↥H →ₜ+ QModZd` satisfying `ψ' ⟨φ₂ y, _⟩ = ψ y`.  Mathematically this is the
topological isomorphism `Y / ker φ₂ ≅ H` (a continuous bijection between compact
Hausdorff groups is a homeomorphism): `ψ` descends to the quotient and transports
to `H`, where continuity of the transported map is exactly the homeomorphism.
Deferred to the proof child `dual-5-2-2-2-lowerexact-1-1-1`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (Y/ker φ₂ ≅ range φ₂ factorization)
theorem qmodzd_factor_through_range (φ₂ : Y →ₜ+ Z) (ψ : Y →ₜ+ QModZd)
    (hker : ∀ y, φ₂ y = 0 → ψ y = 0) :
    ∃ ψ' : (↥(AddMonoidHom.range φ₂.toAddMonoidHom)) →ₜ+ QModZd,
      ∀ (y : Y) (hy : φ₂ y ∈ AddMonoidHom.range φ₂.toAddMonoidHom),
        ψ' ⟨φ₂ y, hy⟩ = ψ y := by
  set f := φ₂.toAddMonoidHom with hf
  -- `ψ` vanishes on `ker f = ker φ₂`.
  have hKψ : f.ker ≤ ψ.toAddMonoidHom.ker := fun y hy => hker y hy
  -- `ψ` descends to a character `ψbar` of the quotient `Y / ker φ₂`.
  let ψbar : (Y ⧸ f.ker) →+ QModZd := QuotientAddGroup.lift f.ker ψ.toAddMonoidHom hKψ
  -- Noether's first isomorphism theorem: `Y / ker φ₂ ≃+ range φ₂` (as groups).
  let e : (Y ⧸ f.ker) ≃+ f.range := QuotientAddGroup.quotientKerEquivRange f
  -- The transported algebraic character on the range subgroup.
  let ψ'alg : f.range →+ QModZd := ψbar.comp (e.symm : f.range →+ (Y ⧸ f.ker))
  -- The corestricted continuous surjection `p : Y → range φ₂`.
  let p : Y → f.range := f.rangeRestrict
  have hpcont : Continuous p := (map_continuous φ₂).subtype_mk _
  have hpsurj : Function.Surjective p := f.rangeRestrict_surjective
  -- A continuous surjection from a compact space onto a Hausdorff space is a
  -- quotient map (it is a closed map).
  have hquot := hpcont.isClosedMap.isQuotientMap hpcont hpsurj
  -- On `p y = ⟨φ₂ y, _⟩` the transported character recovers `ψ y`.
  have hkey : ∀ y, ψ'alg (p y) = ψ y := by
    intro y
    change ψbar (e.symm (f.rangeRestrict y)) = ψ y
    have he : e.symm (f.rangeRestrict y) = (QuotientAddGroup.mk y : Y ⧸ f.ker) := by
      rw [AddEquiv.symm_apply_eq]; rfl
    rw [he]
    exact QuotientAddGroup.lift_mk _ _ y
  -- Continuity of the transported character, via the quotient-map criterion.
  have hcont : Continuous ψ'alg := by
    rw [hquot.continuous_iff]
    have hcomp : (ψ'alg : f.range → QModZd) ∘ p = ψ := funext hkey
    rw [hcomp]
    exact map_continuous ψ
  refine ⟨{ toAddMonoidHom := ψ'alg, continuous_toFun := hcont }, ?_⟩
  intro y hy
  change ψ'alg ⟨φ₂ y, hy⟩ = ψ y
  have hpt : (⟨φ₂ y, hy⟩ : f.range) = p y := rfl
  rw [hpt]
  exact hkey y

omit [T2Space Z] in
/-- A continuous `ℚ/ℤ`-character `ψ'` of a subgroup `H` of a profinite abelian group `Z`
vanishes on the trace `N ∩ H` of some open subgroup `N` of `Z`: its kernel is open in `↥H`
(`QModZd` is discrete), hence induced from an open neighbourhood of `0` in `Z`, which
contains an open subgroup. -/
theorem exists_openAddSubgroup_qmodzd_vanishing (H : AddSubgroup Z) (ψ' : (↥H) →ₜ+ QModZd) :
    ∃ N : AddSubgroup Z, IsOpen (N : Set Z) ∧ ∀ x : ↥H, (x : Z) ∈ N → ψ' x = 0 := by
  have hSopen : IsOpen {y : ↥H | ψ' y = 0} := by
    have hpre : {y : ↥H | ψ' y = 0} = ψ' ⁻¹' {0} := by ext y; simp
    rw [hpre]
    exact (isOpen_discrete {(0 : QModZd)}).preimage (map_continuous ψ')
  obtain ⟨V, hVopen, hV⟩ := isOpen_induced_iff.mp hSopen
  have h0V : (0 : Z) ∈ V := by
    have h0S : (0 : ↥H) ∈ {y : ↥H | ψ' y = 0} := by simp
    rw [← hV] at h0S
    simpa using h0S
  obtain ⟨U, hUV⟩ :=
    ProfiniteGrp.exist_openNormalAddSubgroup_sub_open_nhds_of_zero hVopen h0V
  refine ⟨U.toOpenAddSubgroup.toAddSubgroup, U.toOpenAddSubgroup.isOpen, fun x hx => ?_⟩
  have hx0 : x ∈ {y : ↥H | ψ' y = 0} := by rw [← hV]; exact hUV hx
  exact hx0

omit [T2Space Z] in
/-- **Extension of a continuous `ℚ/ℤ`-character from a closed subgroup.**  A
continuous character `ψ' : ↥H →ₜ+ QModZd` of a *closed* subgroup `H` of a
profinite (compact, T2, totally disconnected) abelian group `Z` extends to a
continuous character `χ : Z →ₜ+ QModZd` of the whole group with `χ h = ψ' h` for
all `h ∈ H`.  This is the injectivity of discrete `ℚ/ℤ` as a cogenerator for
compact abelian groups — the character-extension step of Pontryagin duality,
where compactness/continuity is essential (the discrete `characterModule`
transport does not apply).  It is built layerwise from the finite-quotient
duality.  Deferred to the proof child `dual-5-2-2-2-lowerexact-1-1-2`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3
-- (ℚ/ℤ character extension, closed subgroup)
theorem qmodzd_extend_closed_subgroup (H : AddSubgroup Z)
    (hH : IsClosed (H : Set Z)) (ψ' : (↥H) →ₜ+ QModZd) :
    ∃ χ : Z →ₜ+ QModZd, ∀ h : ↥H, χ (h : Z) = ψ' h := by
  -- Length (~70 lines, rule 7): (1) necessary? Mostly: two `QuotientAddGroup.lift`
  -- descents (`ψ'` and `H → Z ⧸ N` through `K = N ∩ H`), injectivity of the second, and
  -- the final element trace. (2) Extracted: the topological step (an open subgroup on
  -- whose trace `ψ'` vanishes) is `exists_openAddSubgroup_qmodzd_vanishing`; the
  -- remaining algebra is the injective map `H ⧸ (N ∩ H) ↪ Z ⧸ N`, a candidate for
  -- Mathlib's `QuotientAddGroup.map` + `ker_map` API, not a construction of ours to fix.
  -- (3) Strategy: the standard finite-layer argument (cogenerator `ℚ/ℤ` at `Z ⧸ N`),
  -- not circular.
  -- `hH` (closedness) is part of port-source's statement but the open-kernel argument
  -- below does not use it; the `have` keeps the binder referenced (TechDebt.md §21).
  have _ := hH
  classical
  -- `ψ'` as an honest `ℚ/ℤ`-valued homomorphism (`QModZd = QModZ` definitionally;
  -- `QModZd.equiv` is the identity, only the topology differs).
  set ψ'q : ↥H →+ ClassFieldTheory.QModZ :=
    QModZd.equiv.toAddMonoidHom.comp ψ'.toAddMonoidHom with hψ'q
  -- An open subgroup `N ⊆ Z` on whose trace on `H` the character `ψ'` vanishes.
  obtain ⟨N, hNopen, hNψ⟩ := exists_openAddSubgroup_qmodzd_vanishing H ψ'
  -- The (discrete) finite-index quotient `Z ⧸ N` and its projection `q`.
  set q : Z →+ (Z ⧸ N) := QuotientAddGroup.mk' N with hq
  have hann : ∀ x : ↥H, (x : Z) ∈ N → ψ'q x = 0 := fun x hx => by
    simp [hψ'q, hNψ x hx]
  set K : AddSubgroup ↥H := N.comap H.subtype with hK
  have hψker : K ≤ ψ'q.ker := by
    intro x hx
    have hxN : (x : Z) ∈ N := by
      have := hx; rw [hK, AddSubgroup.mem_comap] at this; simpa using this
    simpa using hann x hxN
  set φ : ↥H →+ (Z ⧸ N) := q.comp H.subtype with hφ
  have hφker : K ≤ φ.ker := by
    intro x hx
    have hxN : (x : Z) ∈ N := by
      have := hx; rw [hK, AddSubgroup.mem_comap] at this; simpa using this
    change φ x = 0
    have hval : φ x = q (x : Z) := rfl
    rw [hval, hq]
    exact (QuotientAddGroup.eq_zero_iff (x : Z)).mpr hxN
  -- `ψ'` descends to a character `ψbar` of `↥H ⧸ K`, and `φ` descends to an
  -- *injective* map `jhom : ↥H ⧸ K ↪ Z ⧸ N` (kernel of `φ` is exactly `K`).
  set ψbar : (↥H ⧸ K) →+ ClassFieldTheory.QModZ :=
    QuotientAddGroup.lift K ψ'q hψker with hψbar
  set jhom : (↥H ⧸ K) →+ (Z ⧸ N) := QuotientAddGroup.lift K φ hφker with hjhom
  have hjinj : Function.Injective jhom := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K a
    rw [hjhom, QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk] at ha
    have hxN : (x : Z) ∈ N := (QuotientAddGroup.eq_zero_iff (x : Z)).mp ha
    have hxK : x ∈ K := by rw [hK, AddSubgroup.mem_comap]; simpa using hxN
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact hxK
  -- Injectivity of discrete `ℚ/ℤ` (`CharacterModule.dual_surjective_of_injective`):
  -- `ψbar` extends along the injection `jhom` to a character `χbar` of `Z ⧸ N`.
  obtain ⟨χbar, hχbar⟩ :=
    CharacterModule.dual_surjective_of_injective jhom.toIntLinearMap hjinj ψbar
  -- `Z ⧸ N` is discrete (`N` open), so `χbar ∘ q` is continuous.
  have : DiscreteTopology (Z ⧸ N) := QuotientAddGroup.discreteTopology hNopen
  have hqcont : Continuous (q : Z → (Z ⧸ N)) := QuotientAddGroup.continuous_mk
  refine ⟨⟨QModZd.ofHom (χbar.comp q), ?_⟩, ?_⟩
  · have hg : Continuous (fun x : Z ⧸ N => (QModZd.ofHom χbar) x) :=
      continuous_of_discreteTopology
    exact hg.comp hqcont
  · intro h
    -- Trace `χ h = χbar (q h) = χbar (jhom (mk h)) = ψbar (mk h) = ψ'q h = ψ' h`.
    have e1 : q (h : Z) = jhom (QuotientAddGroup.mk' K h) := by
      rw [hjhom]
      simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk]
      rfl
    have e2 : χbar (jhom (QuotientAddGroup.mk' K h))
        = ψbar (QuotientAddGroup.mk' K h) :=
      DFunLike.congr_fun hχbar (QuotientAddGroup.mk' K h)
    have e3 : ψbar (QuotientAddGroup.mk' K h) = ψ'q h := by
      rw [hψbar]
      simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk]
    have key : χbar (q (h : Z)) = ψ' h := by
      rw [e1, e2, e3]; rfl
    exact key

omit [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
  [IsTopologicalAddGroup Y] [T2Space Y] [TotallyDisconnectedSpace Y] in
/-- **The analytic crux (`ker ⊆ range`) of `compLeftQModZd_exact`.**  A continuous
`ℚ/ℤ`-character `ψ : Y →ₜ+ QModZd` that vanishes on `range φ₁ = ker φ₂` factors
through the closed image `φ₂(Y) ⊆ Z` and *extends* to a continuous character
`χ : Z →ₜ+ QModZd` with `χ ∘ φ₂ = ψ`.  This is the injectivity of discrete `ℚ/ℤ`
as a cogenerator for compact abelian groups — the character-extension step of
Pontryagin duality, where compactness/continuity is essential (the discrete
`characterModule_dual_exact` transport does not apply).  Reduced (machine-checked)
to `qmodzd_factor_through_range` (the `Y / ker φ₂ ≅ range φ₂` factorization) and
`qmodzd_extend_closed_subgroup` (the character extension from a closed subgroup),
whose proofs are deferred to the children `dual-5-2-2-2-lowerexact-1-1-1` and
`dual-5-2-2-2-lowerexact-1-1-2`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (compact ℚ/ℤ-dual ker⊆range)
theorem compLeftQModZd_ker_le_range (φ₁ : X →ₜ+ Y) (φ₂ : Y →ₜ+ Z)
    (h : Function.Exact φ₁ φ₂) (ψ : Y →ₜ+ QModZd)
    (hψ : (ContinuousAddMonoidHom.compLeft QModZd φ₁).toAddMonoidHom ψ = 0) :
    ψ ∈ Set.range (ContinuousAddMonoidHom.compLeft QModZd φ₂).toAddMonoidHom := by
  -- Machine-checked reduction of the analytic crux to two strictly smaller,
  -- self-contained obligations, verified below by `lake build`:
  --   * `qmodzd_factor_through_range` -- `ψ` vanishing on `ker φ₂` factors through the
  --     (topological) range subgroup `H := range φ₂` as a continuous character
  --     `ψ' : ↥H →ₜ+ QModZd` (the `Y / ker φ₂ ≅ H` topological-iso step);
  --   * `qmodzd_extend_closed_subgroup` -- a continuous `ℚ/ℤ`-character of a closed
  --     subgroup of a profinite abelian group extends to the whole group (the
  --     injective-cogenerator / Pontryagin-duality extension step).
  -- The glue here performs genuine content: it converts `Function.Exact` into the
  -- vanishing of `ψ` on `ker φ₂`, establishes that `H = range φ₂` is closed
  -- (continuous image of a compact space in a Hausdorff space), and assembles
  -- `χ := extension` with `χ ∘ φ₂ = ψ`.
  -- `ψ` vanishes on `ker φ₂ = range φ₁`.
  have hker : ∀ y, φ₂ y = 0 → ψ y = 0 := by
    intro y hy
    obtain ⟨x, rfl⟩ := (h y).mp hy
    exact DFunLike.congr_fun hψ x
  -- Continuous factorization through the range subgroup.
  obtain ⟨ψ', hψ'⟩ := qmodzd_factor_through_range φ₂ ψ hker
  -- The range subgroup is closed (compact image in a Hausdorff space).
  have hHclosed : IsClosed (↑(AddMonoidHom.range φ₂.toAddMonoidHom) : Set Z) := by
    have hrange : (↑(AddMonoidHom.range φ₂.toAddMonoidHom) : Set Z) = Set.range ⇑φ₂ := by
      ext z; simp [Set.mem_range]
    rw [hrange, ← Set.image_univ]
    exact (isCompact_univ.image (map_continuous φ₂)).isClosed
  -- Extend the continuous character of the closed range subgroup to all of `Z`.
  obtain ⟨χ, hχ⟩ := qmodzd_extend_closed_subgroup (AddMonoidHom.range φ₂.toAddMonoidHom)
    hHclosed ψ'
  refine ⟨χ, ?_⟩
  apply ContinuousAddMonoidHom.ext
  intro y
  have hmem : φ₂ y ∈ AddMonoidHom.range φ₂.toAddMonoidHom := ⟨y, rfl⟩
  change χ (φ₂ y) = ψ y
  calc χ (φ₂ y) = χ ((⟨φ₂ y, hmem⟩ : ↥(AddMonoidHom.range φ₂.toAddMonoidHom)) : Z) := rfl
    _ = ψ' ⟨φ₂ y, hmem⟩ := hχ ⟨φ₂ y, hmem⟩
    _ = ψ y := hψ' y hmem

/-- **Pontryagin (`ℚ/ℤ`) dual exactness for compact abelian groups**
(`dual:abstract`(ii) / `dual:ii-content` Step 3, the lower-row analytic core).

Given a *continuous* exact pair `φ₁ : X →ₜ+ Y`, `φ₂ : Y →ₜ+ Z` of compact
(totally disconnected Hausdorff) abelian groups with `Function.Exact φ₁ φ₂`, the
topological `ℚ/ℤ`-duals `compLeft QModZd φ₂`, `compLeft QModZd φ₁` form an exact
pair in reverse order:
```
 (Z →ₜ+ QModZd) →ᶠ (Y →ₜ+ QModZd) →ᶠ (X →ₜ+ QModZd)
```
is exact at the middle `(Y →ₜ+ QModZd)`.

This is the compact/continuous regime of the contravariant dual: the
range-in-kernel half is formal (`φ₂ ∘ φ₁ = 0`), while the kernel-in-range half is
the injectivity of `ℚ/ℤ` (discrete) as a cogenerator for compact abelian groups —
a continuous character of `Y` vanishing on `ker φ₂ = range φ₁` factors through the
closed image `φ₂(Y) ⊆ Z` and *extends* to a continuous character of `Z`.  The
discrete `characterModule_dual_exact` transport does not apply (continuous vs.
algebraic characters); the compactness/continuity is essential.

## Commutativity as a `Prop` hypothesis (not an instance)

`X`, `Y`, `Z` carry only `[AddGroup …]`, with abelian-ness supplied as the
explicit `Prop` hypotheses `hXcomm`/`hYcomm`/`hZcomm` (`∀ a b, a + b = b + a`)
rather than an `[AddCommGroup …]` instance.  This is what makes the lemma
**consumable by the `p`-Sylow comap maps** `pSylowComapCtsMap`
(`CFT/Duality/GeneralBijectivityPosPrimary.lean`), whose domain/codomain are
`AddSubgroup`s of `Additive ↥(tateProfiniteProfiniteGrp M n hn)`: that carrier is
`Additive` of a `ProfiniteGrp` (a bare `Group`), so it has the canonical
`AddGroup` (`Additive.addGroup`) but **no** canonical `AddCommGroup` — a retrofit
`[AddCommGroup]` would sit in an instance diamond (`Additive.addCommGroup` from a
transported `CommGroup` has a `toAddMonoid` that is *not* `rfl`-equal to
`Additive.addGroup.toAddMonoid`), so the maps' `→ₜ+` type would not unify.

The mathematics is unchanged (these groups are genuinely abelian): the caller
supplies commutativity from the incarnation `AddEquiv`, and internally we rebuild
the abelian structure *on top of the given `AddGroup`* — `{ (inferInstance :
AddGroup _) with add_comm := h }` — which is diamond-free (`toAddMonoid` is
definitionally the `AddGroup`'s), so the existing `[AddCommGroup]`-typed analytic
core `compLeftQModZd_ker_le_range` applies to the very same maps.
-/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (compact ℚ/ℤ-dual of exact pair)
theorem compLeftQModZd_exact {X Y Z : Type}
    [AddGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [AddGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    [AddGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z]
    (hXcomm : ∀ a b : X, a + b = b + a) (hYcomm : ∀ a b : Y, a + b = b + a)
    (hZcomm : ∀ a b : Z, a + b = b + a)
    (φ₁ : X →ₜ+ Y) (φ₂ : Y →ₜ+ Z)
    (h : Function.Exact φ₁ φ₂) :
    Function.Exact
      (ContinuousAddMonoidHom.compLeft QModZd φ₂).toAddMonoidHom
      (ContinuousAddMonoidHom.compLeft QModZd φ₁).toAddMonoidHom := by
  -- Rebuild the abelian structure on top of the given `AddGroup` instances
  -- (diamond-free: `toAddMonoid` is definitionally the `AddGroup`'s), so the
  -- `[AddCommGroup]`-typed analytic core `compLeftQModZd_ker_le_range` applies to
  -- exactly the maps `φ₁`, `φ₂` supplied by the caller.  Commutativity moves from
  -- an instance to the `Prop` hypotheses so the `AddGroup`-typed comap maps feed.
  let : AddCommGroup X := { (inferInstance : AddGroup X) with add_comm := hXcomm }
  let : AddCommGroup Y := { (inferInstance : AddGroup Y) with add_comm := hYcomm }
  let : AddCommGroup Z := { (inferInstance : AddGroup Z) with add_comm := hZcomm }
  -- `Function.Exact` splits into the formal `range ⊆ ker` half (the composite
  -- dual map vanishes because `φ₂ ∘ φ₁ = 0`) and the analytic `ker ⊆ range` half
  -- (`compLeftQModZd_ker_le_range`).
  refine Function.Exact.of_comp_of_mem_range ?_ ?_
  · -- `(compLeft φ₁) ∘ (compLeft φ₂) = 0`: for `χ : Z →ₜ+ QModZd` and `y : Y`,
    -- `((χ ∘ φ₂) ∘ φ₁) y = χ (φ₂ (φ₁ y)) = χ 0 = 0`.
    funext χ
    apply ContinuousAddMonoidHom.ext
    intro y
    change χ (φ₂ (φ₁ y)) = 0
    rw [h.apply_apply_eq_zero y, map_zero]
  · intro ψ hψ
    exact compLeftQModZd_ker_le_range φ₁ φ₂ h ψ hψ

end TateCohomology
