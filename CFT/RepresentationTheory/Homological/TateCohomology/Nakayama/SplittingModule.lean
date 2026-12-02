/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.ClassModule


/-! Since Mathlib #44219 `Rep.hV2` outranks `AddCommGroup.toIntModule` in instance search. This
module builds the splitting module `C(γ) = C.V × ℤ[G∖{1}]` as a bare product of abelian groups,
and every `ℤ`-linear map here is meant over `AddCommGroup.toIntModule` (the pre-#44219 default,
which the `toAddMonoidHom.toIntLinearMap` conversions below assume). Keep that convention in this
file only. -/

@[expose] public section

/-!
# Part 5: the splitting (cocycle) module

For a finite group `G`, a `ℤ`-linear `G`-representation `C` (`Rep ℤ G`) and a
class `γ ∈ Ĥ²(G, C)` represented by an inhomogeneous `2`-cocycle
`c : G × G → C`, the blueprint builds the **splitting module** (or **cocycle
module**) `C(γ) = C ⊕ B`, where `B = ⊕_{σ ≠ 1} ℤ·b_σ` is free on the symbols
`b_σ` for `σ ≠ 1`, and `b_1 := c(1,1) ∈ C`, with `G`-action

`σ · b_τ = b_{στ} − b_σ + c(σ, τ)`.

There is a canonical four-term exact sequence of `G`-modules
`0 → C →ⁱ C(γ) →^φ ℤ[G] →^ε ℤ → 0` (`eq:tn-four-term`), where `i` is the
inclusion of `C`, `φ(c) = 0`, `φ(b_σ) = σ − 1`, and `ε` is the augmentation.

## Main definitions / statements

* `TateCohomology.SplittingModule C c` — the splitting module `C(γ)` as a
  `Rep ℤ G`.  Underlying module `C.V × ({σ // σ ≠ 1} →₀ ℤ)`; the `G`-action is
  the blueprint rule above.  -- blueprint.tex tn:splitting-module (Def.)
* `TateCohomology.splittingIncl`, `splittingφ`, `splittingAug` — the maps
  `i`, `φ`, `ε` of the four-term sequence.
* `TateCohomology.splittingModule_fourTerm_exact` — exactness of
  `eq:tn-four-term`.  -- blueprint.tex tn:splitting-module (`eq:tn-four-term`)
* `TateCohomology.splittingModule_iso_of_sub_mem_coboundaries` — `C(γ)` depends
  only on the class `γ` (changing `c` by a coboundary gives an isomorphic
  module).  -- blueprint.tex tn:splitting-well-defined (Remark)
* `TateCohomology.splittingModule_splits_gamma` — `i_* γ = 0` in `Ĥ²(G, C(γ))`:
  the cochain `p ↦ i(c(p))` is a `2`-coboundary in `C(γ)`.
  -- blueprint.tex tn:splitting-splits-gamma (Remark)

## Design notes

* The blueprint takes `γ ∈ Ĥ²(G, C)` "represented by" a normalised inhomogeneous
  `2`-cocycle `c`.  We take the representing cocycle `c : cocycles₂ C`
  (Mathlib `groupCohomology.cocycles₂`) as the data of the construction; the
  normalisation identities `c(1,τ) = c(1,1)`, `c(σ,1) = σ·c(1,1)` are *automatic*
  for any `2`-cocycle (Mathlib `groupCohomology.cocycles₂` lemmas), so no extra
  hypotheses are needed.  That `C(γ)` depends only on the class `γ` is the remark
  `splittingModule_iso_of_sub_mem_coboundaries` below.
* That the rule `σ · b_τ = b_{στ} − b_σ + c(σ,τ)` genuinely defines a `G`-action
  is exactly the content of `tn:splitting-well-defined`; it is the cocycle
  relation.  Here it is discharged as the `map_one'`/`map_mul'` obligations of the
  `Representation` `splittingρ` (deferred to `tate-nakayama-7`).
* The iterated connecting map `δ² : Ĥⁿ(H,ℤ) → Ĥⁿ⁺²(H,C)` of the two short exact
  sequences (`eq:tn-ses1`, `eq:tn-ses2`) is *data* built from the Tate long exact
  sequence; it is defined together with `tn:cup-delta-gamma` in the theorems
  scaffold `tate-nakayama-4` (and `δ²(β) = γ_H ∪ β` proved there), so it is not
  introduced as a placeholder here.

## Reuse

`ℤ[G]` is `Rep.leftRegular ℤ G` and `ℤ` (trivial) is `Rep.trivial ℤ G ℤ`
(Mathlib).  `2`-cocycles/coboundaries are `groupCohomology.cocycles₂` /
`groupCohomology.coboundaries₂`.  We do **not** re-derive `ℤ[G]` or the
augmentation ideal here.

Proofs are deferred to `tate-nakayama-7`.
-/

open CategoryTheory CategoryTheory.Limits TateCohomology groupCohomology

namespace TateCohomology

variable {G : Type} [Group G] [DecidableEq G]

-- The source removed `Rep.hV2` with a file-level `attribute [-instance] Rep.hV2`, which the port
-- standard (rule 1) forbids. Every `ℤ`-linear map in this module is meant over
-- `AddCommGroup.toIntModule` on the carrier of a `Rep ℤ G` (the pre-Mathlib-#44219 default, which
-- the `toAddMonoidHom.toIntLinearMap` conversions below assume). This named local instance outranks
-- `Rep.hV2` (priority 1100) and is instance-reducible, so it unfolds to `AddCommGroup.toIntModule`
-- at `.implicit` transparency and the statements stay interchangeable with the source's spelling.
noncomputable local instance (priority := 1200) instIntModuleRepSplitting (A : Rep ℤ G) :
    Module ℤ A :=
  AddCommGroup.toIntModule A

variable (C : Rep ℤ G) (c : cocycles₂ C)

/-- The underlying `ℤ`-module of the splitting module: `C ⊕ B` with
`B = ⊕_{σ ≠ 1} ℤ·b_σ` modelled as the free module on `{σ : G // σ ≠ 1}`. -/
-- blueprint.tex tn:splitting-module (Def., underlying module `C(γ) = C ⊕ B`)
abbrev SplittingCarrier : Type := C.V × ({σ : G // σ ≠ 1} →₀ ℤ)

/-- The basis element `b_τ ∈ C(γ)`: for `τ ≠ 1` it is the free generator, and
`b_1 := c(1,1) ∈ C` (the `C`-summand).  This is the map underlying the rule
`σ · b_τ = b_{στ} − b_σ + c(σ,τ)`. -/
-- blueprint.tex tn:splitting-module (Def., `b_σ`, `b_1 := c(1,1)`)
noncomputable def bElt (τ : G) : SplittingCarrier C :=
  if h : τ = 1 then (c.val (1, 1), 0) else (0, Finsupp.single ⟨τ, h⟩ 1)

/-- The `ℤ`-linear map giving the action of `σ ∈ G` on `C(γ)`.  On the `C`-summand
it is `C.ρ σ`; on the free summand it sends the generator `b_τ` (`τ ≠ 1`) to
`b_{στ} − b_σ + c(σ,τ)`, extended `ℤ`-linearly. -/
-- blueprint.tex tn:splitting-module (Def., `σ · b_τ = b_{στ} − b_σ + c(σ,τ)`)
@[implicit_reducible]
noncomputable def splittingRhoMap (σ : G) : SplittingCarrier C →ₗ[ℤ] SplittingCarrier C :=
  (LinearMap.inl ℤ C.V ({σ : G // σ ≠ 1} →₀ ℤ)).comp
      ((C.ρ σ).toAddMonoidHom.toIntLinearMap.comp (LinearMap.fst ℤ C.V ({σ : G // σ ≠ 1} →₀ ℤ)))
    + (Finsupp.linearCombination ℤ (fun τ : {σ : G // σ ≠ 1} =>
          bElt C c (σ * τ.val) - bElt C c σ + ((c.val (σ, τ.val), 0) : SplittingCarrier C))).comp
        (LinearMap.snd ℤ C.V ({σ : G // σ ≠ 1} →₀ ℤ))

/-- Action on the `C`-summand: `σ · (x, 0) = (C.ρ σ x, 0)`. -/
-- blueprint.tex tn:splitting-module (action on the `C`-summand)
@[simp] lemma splittingRhoMap_inl (σ : G) (x : C.V) :
    splittingRhoMap C c σ (x, 0) = (C.ρ σ x, 0) := by
  simp [splittingRhoMap]

/-- Action on a free generator `b_τ` (`τ ≠ 1`):
`σ · b_τ = b_{στ} − b_σ + c(σ, τ)`. -/
-- blueprint.tex tn:splitting-module (`σ · b_τ = b_{στ} − b_σ + c(σ,τ)`)
lemma splittingRhoMap_single (σ : G) (τ : {σ : G // σ ≠ 1}) :
    splittingRhoMap C c σ (0, Finsupp.single τ 1) =
      bElt C c (σ * τ.val) - bElt C c σ + ((c.val (σ, τ.val), 0) : SplittingCarrier C) := by
  simp [splittingRhoMap, Finsupp.linearCombination_single]

/-- The uniform generator identity `σ · b_τ = b_{στ} − b_σ + c(σ, τ)`, valid for
*all* `τ` (including `τ = 1`, where it reduces to `c(σ,1) = C.ρ σ (c(1,1))`,
Mathlib `groupCohomology.cocycles₂_map_one_snd`). -/
-- blueprint.tex tn:splitting-module (`b_1 := c(1,1)`, uniform action rule)
lemma splittingRhoMap_bElt (σ τ : G) :
    splittingRhoMap C c σ (bElt C c τ) =
      bElt C c (σ * τ) - bElt C c σ + ((c.val (σ, τ), 0) : SplittingCarrier C) := by
  by_cases h : τ = 1
  · subst h
    rw [bElt, dite_eq_left rfl, splittingRhoMap_inl, mul_one]
    simp only [cocycles₂.val_eq_coe]
    rw [cocycles₂_map_one_snd c σ]
    abel
  · rw [bElt, dite_eq_right h]
    exact splittingRhoMap_single C c σ ⟨τ, h⟩

omit [DecidableEq G] in
/-- Extensionality for `ℤ`-linear endomorphisms of the splitting carrier: two
agree iff they agree on the `C`-summand `(x, 0)` and on the free generators
`(0, single τ 1)`. -/
private lemma splitting_ext {L L' : SplittingCarrier C →ₗ[ℤ] SplittingCarrier C}
    (h1 : ∀ x : C.V, L (x, 0) = L' (x, 0))
    (h2 : ∀ τ : {σ : G // σ ≠ 1}, L (0, Finsupp.single τ 1) = L' (0, Finsupp.single τ 1)) :
    L = L' := by
  have hfree : ∀ g : {σ : G // σ ≠ 1} →₀ ℤ, L (0, g) = L' (0, g) := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => rw [show ((0 : C.V), (0 : {σ : G // σ ≠ 1} →₀ ℤ)) = 0 from rfl,
        map_zero, map_zero]
    | add p q hp hq =>
        have : ((0 : C.V), p + q) = ((0 : C.V), p) + ((0 : C.V), q) := by ext <;> simp
        rw [this, map_add, map_add, hp, hq]
    | single a b =>
        have : ((0 : C.V), Finsupp.single a b) = b • ((0 : C.V), Finsupp.single a 1) := by
          simp [Prod.smul_mk, Finsupp.smul_single]
        rw [this, LinearMap.map_smul, LinearMap.map_smul, h2]
  refine LinearMap.ext fun v => ?_
  obtain ⟨x, f⟩ := v
  have hx : ((x, f) : SplittingCarrier C) = (x, 0) + (0, f) := by
    ext <;> simp
  rw [hx, map_add, map_add, h1, hfree]

omit [DecidableEq G] in
/-- Extensionality for `ℤ`-linear maps *out of* the splitting carrier into any
`ℤ`-module `M`: two agree iff they agree on the `C`-summand and on the free
generators.  (Target-generalised twin of `splitting_ext`.) -/
lemma splitting_ext' {M : Type*} [AddCommGroup M] [Module ℤ M]
    {L L' : SplittingCarrier C →ₗ[ℤ] M}
    (h1 : ∀ x : C.V, L (x, 0) = L' (x, 0))
    (h2 : ∀ τ : {σ : G // σ ≠ 1}, L (0, Finsupp.single τ 1) = L' (0, Finsupp.single τ 1)) :
    L = L' := by
  have hfree : ∀ g : {σ : G // σ ≠ 1} →₀ ℤ, L (0, g) = L' (0, g) := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => rw [show ((0 : C.V), (0 : {σ : G // σ ≠ 1} →₀ ℤ)) = 0 from rfl,
        map_zero, map_zero]
    | add p q hp hq =>
        have : ((0 : C.V), p + q) = ((0 : C.V), p) + ((0 : C.V), q) := by ext <;> simp
        rw [this, map_add, map_add, hp, hq]
    | single a b =>
        have : ((0 : C.V), Finsupp.single a b) = b • ((0 : C.V), Finsupp.single a 1) := by
          simp [Prod.smul_mk, Finsupp.smul_single]
        rw [this, LinearMap.map_smul, LinearMap.map_smul, h2]
  refine LinearMap.ext fun v => ?_
  obtain ⟨x, f⟩ := v
  have hx : ((x, f) : SplittingCarrier C) = (x, 0) + (0, f) := by
    ext <;> simp
  rw [hx, map_add, map_add, h1, hfree]

/-- The `G`-representation on the splitting module `C(γ)`.  The `map_one'` and
`map_mul'` obligations are precisely the statement that the blueprint rule is a
genuine `G`-action (the latter is the `2`-cocycle relation), i.e. the content of
`tn:splitting-well-defined`. -/
-- blueprint.tex tn:splitting-module (Def.) / tn:splitting-well-defined (action)
@[implicit_reducible]
noncomputable def splittingρ : Representation ℤ G (SplittingCarrier C) where
  toFun := splittingRhoMap C c
  map_one' := by
    -- `σ = 1`: on `(x,0)` the action is `C.ρ 1 = id`; on `b_τ` normalisation
    -- `c(1,τ) = c(1,1)` (`cocycles₂_map_one_fst`) makes `b_τ ↦ b_τ`.
    refine splitting_ext C (fun x => ?_) (fun τ => ?_)
    · simp
    · rw [splittingRhoMap_single, one_mul]
      have hτ : bElt C c τ.val = ((0 : C.V), Finsupp.single τ 1) := by
        rw [bElt, dite_eq_right τ.property]
      have hone : bElt C c 1 = ((c.val (1, 1)), (0 : {σ : G // σ ≠ 1} →₀ ℤ)) := by
        rw [bElt, dite_eq_left rfl]
      have hc : c.val (1, τ.val) = c.val (1, 1) := by
        simpa using cocycles₂_map_one_fst c τ.val
      rw [hτ, hone, hc]
      simp only [one_apply_eq_self]
      abel
  map_mul' := by
    -- `map_mul` on `(x,0)` is `C.ρ (ab) = C.ρ a ∘ C.ρ b`; on `b_τ` it is exactly
    -- the inhomogeneous 2-cocycle relation (`mem_cocycles₂_def`).
    intro a b
    refine splitting_ext C (fun x => ?_) (fun τ => ?_)
    · simp [map_mul]
    · have hkey : c.val (a * b, τ.val)
          = c.val (a, b * τ.val) - c.val (a, b) + C.ρ a (c.val (b, τ.val)) := by
        have h := (mem_cocycles₂_def (A := C) c.val).1 c.property a b τ.val
        apply eq_of_sub_eq_zero
        rw [show c.val (a * b, τ.val) - (c.val (a, b * τ.val) - c.val (a, b) + C.ρ a (c.val (b,
            τ.val)))
              = -(C.ρ a (c.val (b, τ.val)) - c.val (a * b, τ.val) + c.val (a, b * τ.val) - c.val (a,
                  b))
            from by abel]
        rw [h, neg_zero]
      have key : ((c.val (a * b, τ.val), 0) : SplittingCarrier C)
          = ((c.val (a, b * τ.val), 0) : SplittingCarrier C)
              - ((c.val (a, b), 0) : SplittingCarrier C)
              + ((C.ρ a (c.val (b, τ.val)), 0) : SplittingCarrier C) := by
        rw [hkey]; ext <;> simp
      simp only [mul_apply_eq_comp, splittingRhoMap_single, map_sub, map_add,
        splittingRhoMap_bElt, splittingRhoMap_inl, mul_assoc]
      rw [key]
      abel

/-- Unfolding lemma: `splittingρ` acts as `splittingRhoMap`. -/
@[simp] lemma splittingρ_apply (g : G) :
    splittingρ C c g = splittingRhoMap C c g := rfl

/-- **The splitting (cocycle) module** `C(γ)` (`tn:splitting-module`). -/
-- blueprint.tex tn:splitting-module (Def.)
@[implicit_reducible]
noncomputable def SplittingModule : Rep ℤ G := Rep.of (splittingρ C c)

/-- The representation of the splitting module is `splittingρ` (API lemma: rewrite with this
instead of unfolding `SplittingModule`). -/
lemma splittingModule_ρ : (SplittingModule C c).ρ = splittingρ C c := rfl

/-- The inclusion `i : C → C(γ)` of the `C`-summand (`eq:tn-four-term`), as the
underlying `ℤ`-linear map `x ↦ (x, 0)`.  This is `G`-equivariant (the `G`-action
on `C(γ)` restricts to the given one on the `C`-summand); the genuinely
`G`-equivariant repackaging as a `Rep` morphism is `splittingIncl` below. -/
-- blueprint.tex tn:splitting-module (`eq:tn-four-term`, `i`)
@[implicit_reducible]
noncomputable def splittingInclMap : C.V →ₗ[ℤ] SplittingCarrier C :=
  LinearMap.inl ℤ C.V ({σ : G // σ ≠ 1} →₀ ℤ)

/-- The inclusion `i : C → C(γ)`, `x ↦ (x, 0)`, as a `ℤ`-linear map whose *domain*
module is pinned to `C`'s own module `C.hV2` (rather than the ambient
`AddCommGroup.toIntModule ↑C`).  This is the `C.hV2`-typed twin of
`splittingInclMap` and is what lets `i` be packaged as a genuine `Rep ℤ G`
morphism (`splittingIncl`): the underlying representation `C.ρ` lives over
`C.hV2`, whereas the `Prod`/`toIntModule` instance on the carrier `C.V × B`
uses `AddCommGroup.toIntModule ↑C` for the `C`-summand.  The two `Module ℤ`
instances on `↑C` are propositionally equal (`AddCommMonoid.subsingletonIntModule`)
but not definitionally so.  The map is built directly as a structure (`x ↦ (x, 0)`, with
`map_smul'` from `int_smul_eq_zsmul` on both sides) rather than as a `Subsingleton.elim`
transport of `splittingInclMap`, so it computes: its application lemmas are `rfl`.
Use this map wherever a `C.hV2`-typed domain is required, and `splittingInclMap` otherwise. -/
-- blueprint.tex tn:splitting-module (`eq:tn-four-term`, `i`; module-diamond bridge)
noncomputable def splittingInclMap' :
    @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) C.V (SplittingCarrier C) _ _ C.hV2
      (AddCommGroup.toIntModule (SplittingCarrier C)) :=
  @LinearMap.mk ℤ ℤ _ _ (RingHom.id ℤ) C.V (SplittingCarrier C) _ _ C.hV2
      (AddCommGroup.toIntModule (SplittingCarrier C))
    { toFun := fun x => (x, 0)
      map_add' := fun x y => by simp }
    (fun m x => by
      have h1 := int_smul_eq_zsmul C.hV2 m x
      have h2 := int_smul_eq_zsmul (AddCommGroup.toIntModule (SplittingCarrier C)) m (x, 0)
      simp only [RingHom.id_apply]
      refine (congrArg (·, (0 : {σ : G // σ ≠ 1} →₀ ℤ)) h1).trans (Eq.trans ?_ h2.symm)
      rw [Prod.smul_mk, smul_zero])

/-- Applying a linear map transported across an equality of `ℤ`-module instances
on its domain agrees pointwise with applying the original map.  (In the source this computed
`splittingInclMap'`, then a `Subsingleton.elim`-transport of `splittingInclMap`; the port builds
`splittingInclMap'` as a structure, which computes by `rfl`.) -/
private lemma eqmpr_linmap_apply {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {i j : Module ℤ M} {jN : Module ℤ N} (hij : i = j)
    (f : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) M N _ _ j jN) (x : M) :
    (Eq.mpr (id (congrArg
        (fun m => @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) M N _ _ m jN) hij)) f) x = f x := by
  subst hij; rfl

/-- **The `G`-equivariant inclusion** `i : C ⟶ C(γ)` (`eq:tn-four-term`) as a
genuine morphism of `G`-modules (`Rep ℤ G`).  Underlying map `x ↦ (x, 0)`.
Equivariance (`i (σ · x) = σ · i x`) is the statement that the `G`-action on
`C(γ)` restricts to `C.ρ` on the `C`-summand (`splittingInclMap' x = (x, 0)` holds by
`rfl`).  -- tate-nakayama-3-1-1

The `@`-pinned instance arguments force the `C`-summand module to be `C.hV2`
throughout, working around the `Module ℤ`/`AddCommGroup.toIntModule` diamond on
the carrier `C.V × B` (see `splittingInclMap'`). -/
-- blueprint.tex tn:splitting-module (`eq:tn-four-term`, `i`)
noncomputable def splittingIncl : C ⟶ SplittingModule C c :=
  @Rep.ofHom ℤ G _ _ C.V (SplittingCarrier C) _ _ C.hV2 _ C.ρ (splittingρ C c)
    (@LinearMap.intertwiningMap_of_isIntertwiningMap ℤ G C.V (SplittingCarrier C) _ _ _ _
      C.hV2 _ C.ρ (splittingρ C c) (splittingInclMap' C)
      (fun g v => (splittingRhoMap_inl C c g v).symm))

/-- The map `φ : C(γ) → ℤ[G]` with `φ(c) = 0` and `φ(b_σ) = σ − 1`
(`eq:tn-four-term`).  Since `b_1 = c(1,1)` lies in the `C`-summand and
`(1) − 1 = 0`, this is consistent at `σ = 1`. -/
-- blueprint.tex tn:splitting-module (`eq:tn-four-term`, `φ`)
@[implicit_reducible]
noncomputable def splittingφMap : SplittingCarrier C →ₗ[ℤ] MonoidAlgebra ℤ G :=
  (Finsupp.linearCombination ℤ (fun τ : {σ : G // σ ≠ 1} =>
      MonoidAlgebra.single τ.val (1 : ℤ) - MonoidAlgebra.single (1 : G) 1)).comp
    (LinearMap.snd ℤ C.V ({σ : G // σ ≠ 1} →₀ ℤ))

omit [DecidableEq G] in
/-- `φ` vanishes on the `C`-summand: `φ(x, 0) = 0`. -/
@[simp] lemma splittingφMap_inl (x : C.V) : splittingφMap C (x, 0) = 0 := by
  simp [splittingφMap]

/-- `φ(b_τ) = τ − 1` for all `τ` (including `τ = 1`, where both sides are `0`
since `b_1` lies in the `C`-summand). -/
lemma splittingφMap_bElt (m : G) :
    splittingφMap C (bElt C c m)
      = MonoidAlgebra.single m (1 : ℤ) - MonoidAlgebra.single (1 : G) 1 := by
  by_cases h : m = 1
  · subst h
    rw [bElt, dite_eq_left rfl, splittingφMap_inl, sub_self]
  · rw [bElt, dite_eq_right h]
    simp [splittingφMap, Finsupp.linearCombination_single]

noncomputable def splittingφ : SplittingModule C c ⟶ Rep.leftRegular ℤ G :=
  Rep.ofHom
    { toLinearMap := splittingφMap C
      -- blueprint.tex tn:splitting-module (`eq:tn-four-term`, φ is a G-map)
      -- φ(ρ·b_τ) = φ(b_{ρτ} − b_ρ + c(ρ,τ)) = (ρτ−1)−(ρ−1)+0 = ρτ−ρ = ρ·(τ−1)
      isIntertwining' := fun g => by
        refine splitting_ext' C (fun x => ?_) (fun τ => ?_)
        · simp only [LinearMap.comp_apply, splittingρ_apply,
            splittingRhoMap_inl, splittingφMap_inl, map_zero]
        · simp only [LinearMap.comp_apply, splittingρ_apply]
          rw [splittingRhoMap_single, map_add, map_sub, splittingφMap_bElt,
            splittingφMap_bElt, splittingφMap_inl, add_zero]
          rw [show splittingφMap C (0, Finsupp.single τ 1)
              = MonoidAlgebra.single τ.val (1 : ℤ) - MonoidAlgebra.single (1 : G) 1 by
            rw [← splittingφMap_bElt C c τ.val, bElt, dite_eq_right τ.property]]
          rw [map_sub, Representation.ofMulAction_single, Representation.ofMulAction_single,
            smul_eq_mul, smul_eq_mul, mul_one]
          abel }

/-- The augmentation `ε : ℤ[G] → ℤ`, `ε(single g a) = a` (`eq:tn-four-term`). -/
-- blueprint.tex tn:splitting-module (`eq:tn-four-term`, `ε`)
noncomputable def splittingAug : Rep.leftRegular ℤ G ⟶ Rep.trivial ℤ G ℤ :=
  Rep.ofHom
    { toLinearMap := Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
      -- blueprint.tex tn:splitting-module (`eq:tn-four-term`, ε is a G-map)
      -- left translation permutes basis elements; target action is trivial.
      isIntertwining' := fun g => by
        refine MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring ?_
        change (Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap)
            ((Rep.leftRegular ℤ G).ρ g (MonoidAlgebra.single x 1)) =
          (Rep.trivial ℤ G ℤ).ρ g
            ((Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap) (MonoidAlgebra.single x 1))
        rw [show (Rep.leftRegular ℤ G).ρ g = Representation.ofMulAction ℤ G G g from rfl,
          Representation.ofMulAction_single, Rep.trivial_ρ_apply]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          MonoidAlgebra.coeffLinearEquiv_apply,
          MonoidAlgebra.coeff_single, Finsupp.linearCombination_single] }

/-- Applying `φ` on elements is `splittingφMap`. -/
@[simp] lemma splittingφ_hom_apply (v : SplittingCarrier C) :
    (splittingφ C c).hom v = splittingφMap C v := rfl

omit [DecidableEq G] in
/-- Applying `ε` on elements is `Σ`-of-coefficients. -/
@[simp] lemma splittingAug_hom_apply (v : MonoidAlgebra ℤ G) :
    (splittingAug (G := G)).hom v
      = Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) v.coeff := rfl

/-- Applying the inclusion `i` on elements is `x ↦ (x, 0)` (by `rfl`: `splittingInclMap'`
is a structure over the module diamond on the carrier `C.V × B`). -/
lemma splittingIncl_hom_apply (x : C.V) :
    (splittingIncl C c).hom x = ((x, 0) : SplittingCarrier C) := rfl

/-- Application lemma for the inclusion `i`: `(splittingIncl C c) x = (x, 0)`. -/
lemma splittingIncl_apply (x : C.V) :
    (splittingIncl C c) x = ((x : C.V), (0 : {σ : G // σ ≠ 1} →₀ ℤ)) := rfl

/-- Application lemma for `φ`: `(splittingφ C c) v = splittingφMap C v`. -/
lemma splittingφ_apply (v : SplittingCarrier C) :
    (splittingφ C c) v = splittingφMap C v := rfl

omit [DecidableEq G] in
/-- Application lemma for `ε`: `(splittingAug) y = Σ y`. -/
lemma splittingAug_apply (y : MonoidAlgebra ℤ G) :
    (splittingAug (G := G)) y
      = Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) y.coeff := rfl

omit [DecidableEq G] in
/-- Coordinate of `φ(x, f)` at `ρ ≠ 1`: it is the free coefficient `f ρ`. -/
lemma splittingφMap_coord_ne (x : C.V) (f : {σ : G // σ ≠ 1} →₀ ℤ) (ρ : G) (h : ρ ≠ 1) :
    (splittingφMap C ((x : C.V), f)).coeff ρ = f ⟨ρ, h⟩ := by
  classical
  rw [splittingφMap, LinearMap.comp_apply, LinearMap.snd_apply]
  change ((Finsupp.lapply ρ : (G →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap)
    (Finsupp.linearCombination ℤ (fun τ : {σ : G // σ ≠ 1} =>
      MonoidAlgebra.single τ.val (1 : ℤ) - MonoidAlgebra.single (1 : G) 1) f) = _
  rw [Finsupp.apply_linearCombination ℤ]
  rw [show (((Finsupp.lapply ρ : (G →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap) ∘
        (fun τ : {σ : G // σ ≠ 1} =>
          MonoidAlgebra.single τ.val (1 : ℤ) - MonoidAlgebra.single (1 : G) 1))
        = Pi.single (⟨ρ, h⟩ : {σ : G // σ ≠ 1}) (1 : ℤ) from ?_]
  · rw [Finsupp.linearCombination_single_index, smul_eq_mul, mul_one]
  · funext τ
    simp only [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single,
      Finsupp.lapply_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, Pi.single_apply]
    rw [ite_eq_right (Ne.symm h), sub_zero]
    by_cases hτ : τ.val = ρ
    · rw [ite_eq_left hτ, ite_eq_left (Subtype.ext hτ)]
    · rw [ite_eq_right hτ, ite_eq_right (fun he => hτ (by rw [he]))]

omit [DecidableEq G] in
/-- Coordinate of `φ(x, f)` at `1`: it is minus the sum of the free coefficients. -/
lemma splittingφMap_coord_one (x : C.V) (f : {σ : G // σ ≠ 1} →₀ ℤ) :
    (splittingφMap C ((x : C.V), f)).coeff 1 = -(f.sum fun _ a => a) := by
  classical
  rw [splittingφMap, LinearMap.comp_apply, LinearMap.snd_apply]
  change ((Finsupp.lapply (1 : G) : (G →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap)
    (Finsupp.linearCombination ℤ (fun τ : {σ : G // σ ≠ 1} =>
      MonoidAlgebra.single τ.val (1 : ℤ) - MonoidAlgebra.single (1 : G) 1) f) = _
  rw [Finsupp.apply_linearCombination ℤ]
  rw [show (((Finsupp.lapply (1 : G) : (G →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap) ∘
        (fun τ : {σ : G // σ ≠ 1} =>
          MonoidAlgebra.single τ.val (1 : ℤ) - MonoidAlgebra.single (1 : G) 1))
        = (fun _ : {σ : G // σ ≠ 1} => (-1 : ℤ)) from ?_]
  · rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [smul_eq_mul, mul_neg_one]
  · funext τ
    simp only [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single,
      Finsupp.lapply_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    rw [ite_eq_right τ.property]
    simp

omit [DecidableEq G] in
/-- The augmentation-sum splits off the identity coefficient. -/
lemma aug_subtypeDomain_sum (y : G →₀ ℤ) :
    ((Finsupp.subtypeDomain (fun σ : G => σ ≠ 1) y).sum fun _ a => a)
      = (y.sum fun _ a => a) - y 1 := by
  classical
  have hsplit : (y.sum fun _ a => a)
      = (y.sum fun x a => if x = 1 then a else 0)
        + (y.sum fun x a => if x ≠ 1 then a else 0) := by
    rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : x = 1 <;> simp [hx]
  have h1 : (y.sum fun x a => if x = 1 then a else 0) = y 1 :=
    Finsupp.sum_ite_self_eq' y 1
  have h2 : (y.sum fun x a => if x ≠ 1 then a else 0)
      = ((Finsupp.subtypeDomain (fun σ : G => σ ≠ 1) y).sum fun _ a => a) := by
    rw [Finsupp.sum, Finsupp.sum, Finsupp.support_subtypeDomain]
    simp only [Finsupp.subtypeDomain_apply]
    rw [Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
  rw [hsplit, h1, h2]; abel

/-- Exactness of `eq:tn-four-term` at `C(γ)`: `ker φ = im i` (read off coordinatewise with
`splittingφMap_coord_ne`). -/
-- blueprint.tex eq:tn-four-term (exactness at `C(γ)`)
theorem splittingIncl_splittingφ_exact :
    Function.Exact (splittingIncl C c) (splittingφ C c) := by
  intro v
  obtain ⟨x, f⟩ := v
  constructor
  · intro hv
    rw [splittingφ_apply] at hv
    -- from `φ(x,f)=0`, coordinate at every `ρ ≠ 1` gives `f = 0`.
    have hf : f = 0 := by
      ext τ
      have := splittingφMap_coord_ne C x f τ.val τ.property
      rw [hv] at this
      simpa using this.symm
    refine ⟨x, ?_⟩
    rw [splittingIncl_apply, hf]
  · rintro ⟨x', hx'⟩
    rw [splittingIncl_apply] at hx'
    rw [splittingφ_apply, ← hx']
    exact splittingφMap_inl C x'

/-- Exactness of `eq:tn-four-term` at `ℤ[G]`: `im φ = ker ε` (a preimage of `y ∈ ker ε` is
`(0, subtypeDomain (· ≠ 1) y)`, and `ε ∘ φ = 0` on the free generators). -/
-- blueprint.tex eq:tn-four-term (exactness at `ℤ[G]`)
theorem splittingφ_splittingAug_exact :
    Function.Exact ((splittingφ C c) : _ → _) (splittingAug (G := G)) := by
  intro y
  constructor
  · -- `ε y = 0 → y ∈ im φ`: build the preimage `(0, subtypeDomain (·≠1) y)`.
    intro hy
    rw [splittingAug_apply] at hy
    have haug : (y.coeff.sum fun _ a => a) = 0 := by
      rw [Finsupp.linearCombination_apply] at hy
      simpa using hy
    refine ⟨((0 : C.V), Finsupp.subtypeDomain (fun σ : G => σ ≠ 1) y.coeff), ?_⟩
    rw [splittingφ_apply]
    ext ρ
    by_cases h : ρ = 1
    · subst h
      rw [splittingφMap_coord_one, aug_subtypeDomain_sum, haug, zero_sub, neg_neg]
    · rw [splittingφMap_coord_ne C _ _ ρ h, Finsupp.subtypeDomain_apply]
  · -- `y ∈ im φ → ε y = 0`: `ε ∘ φ = 0`.
    rintro ⟨v, rfl⟩
    obtain ⟨x, f⟩ := v
    rw [splittingAug_apply, splittingφ_apply, splittingφMap, LinearMap.comp_apply,
      LinearMap.snd_apply]
    change (Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap)
      (Finsupp.linearCombination ℤ (fun τ : {σ : G // σ ≠ 1} =>
        MonoidAlgebra.single τ.val (1 : ℤ) - MonoidAlgebra.single (1 : G) 1) f) = 0
    rw [Finsupp.apply_linearCombination ℤ]
    rw [show ((Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap) ∘
          (fun τ : {σ : G // σ ≠ 1} =>
            MonoidAlgebra.single τ.val (1 : ℤ) - MonoidAlgebra.single (1 : G) 1))
          = (fun _ : {σ : G // σ ≠ 1} => (0 : ℤ)) from ?_]
    · rw [Finsupp.linearCombination_apply]
      simp
    · funext τ
      simp [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

/-- **The four-term exact sequence** `eq:tn-four-term`
`0 → C →ⁱ C(γ) →^φ ℤ[G] →^ε ℤ → 0`: `i` is injective, `ε` is surjective, and the
sequence is exact at `C(γ)` and at `ℤ[G]` (so `im φ = I_G = ker ε`, splitting the
sequence into `eq:tn-ses1`, `eq:tn-ses2`). -/
-- blueprint.tex tn:splitting-well-defined (Remark) / eq:tn-four-term
theorem splittingModule_fourTerm_exact :
    Function.Injective (splittingIncl C c) ∧
      Function.Exact (splittingIncl C c) (splittingφ C c) ∧
        Function.Exact ((splittingφ C c) : _ → _) (splittingAug (G := G)) ∧
          Function.Surjective (splittingAug (G := G)) := by
  refine ⟨?_, splittingIncl_splittingφ_exact C c, splittingφ_splittingAug_exact C c, ?_⟩
  · -- `i` injective: `x ↦ (x, 0)`.
    intro a b hab
    rw [splittingIncl_apply, splittingIncl_apply] at hab
    exact congrArg Prod.fst hab
  · -- `ε` surjective: `ε (single 1 n) = n`.
    intro n
    refine ⟨MonoidAlgebra.single (1 : G) n, ?_⟩
    rw [splittingAug_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single,
      smul_eq_mul, mul_one]

/-- The `ℤ`-linear "shift by the `1`-cochain `y`" `shiftMap C y : B →ₗ C`, sending
the free generator `b_σ = single σ 1 ↦ y σ`.  It is the `B`-component of the
change of basis `b_σ ↦ b_σ + y(σ)`. -/
-- blueprint.tex tn:splitting-well-defined (change of basis `b_σ ↦ b_σ + y(σ)`)
@[implicit_reducible]
private noncomputable def shiftMap (y : G → C.V) :
    ({σ : G // σ ≠ 1} →₀ ℤ) →ₗ[ℤ] C.V :=
  Finsupp.linearCombination ℤ (fun τ : {σ : G // σ ≠ 1} => y τ.val)

omit [DecidableEq G] in
@[simp] private lemma shiftMap_single (y : G → C.V) (τ : {σ : G // σ ≠ 1}) :
    shiftMap C y (Finsupp.single τ 1) = y τ.val := by
  simp [shiftMap, Finsupp.linearCombination_single]

/-- The nilpotent part `P` of the change of basis: `(x, f) ↦ (shiftMap C y f, 0)`
(identity on `C`, adds `y σ` to the `C`-summand for each free generator `b_σ`). -/
-- blueprint.tex tn:splitting-well-defined (change of basis `b_σ ↦ b_σ + y(σ)`)
private noncomputable def shearP (y : G → C.V) :
    SplittingCarrier C →ₗ[ℤ] SplittingCarrier C :=
  (LinearMap.inl ℤ C.V ({σ : G // σ ≠ 1} →₀ ℤ)).comp
    ((shiftMap C y).comp (LinearMap.snd ℤ C.V ({σ : G // σ ≠ 1} →₀ ℤ)))

omit [DecidableEq G] in
@[simp] private lemma shearP_apply (y : G → C.V) (v : SplittingCarrier C) :
    shearP C y v = (shiftMap C y v.2, 0) := rfl

/-- The change-of-basis automorphism `b_σ ↦ b_σ + y(σ)` (identity on `C`) as a
`ℤ`-linear equivalence of the splitting carrier: `id + P` with `P² = 0`, so its
inverse is `id - P`. -/
-- blueprint.tex tn:splitting-well-defined (change of basis `b_σ ↦ b_σ + y(σ)`)
private noncomputable def shearEquiv (y : G → C.V) :
    SplittingCarrier C ≃ₗ[ℤ] SplittingCarrier C :=
  LinearEquiv.ofLinearMap (LinearMap.id + shearP C y) (LinearMap.id - shearP C y)
    (by ext v <;> simp [shearP, shiftMap]) (by ext v <;> simp [shearP, shiftMap])

omit [DecidableEq G] in
@[simp] private lemma shearEquiv_apply (y : G → C.V) (v : SplittingCarrier C) :
    shearEquiv C y v = v + (shiftMap C y v.2, (0 : {σ : G // σ ≠ 1} →₀ ℤ)) := by
  simp only [shearEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.add_apply,
    LinearMap.id_apply, shearP_apply]

/-- Effect of the change of basis `b_σ ↦ b_σ + y(σ)` on the basis elements `b_t`, when
`∂y = c − c'`: `b_t ↦ y(t) + b'_t` for all `t`, including `t = 1`, where `b_1 = c(1,1)`
shifts by `(∂y)(1,1) = y(1)`. -/
private lemma shearEquiv_bElt (c' : cocycles₂ C) (y : G → C.V)
    (hy : ∀ σ τ : G, C.ρ σ (y τ) - y (σ * τ) + y σ = c.val (σ, τ) - c'.val (σ, τ)) (t : G) :
    shearEquiv C y (bElt C c t)
      = ((y t, (0 : {σ : G // σ ≠ 1} →₀ ℤ)) : SplittingCarrier C) + bElt C c' t := by
  by_cases ht : t = 1
  · subst ht
    have e1 : y 1 = c.val (1, 1) - c'.val (1, 1) := by
      simpa [map_one, one_apply_eq_self, mul_one, sub_self, zero_add] using hy 1 1
    rw [bElt, dite_eq_left rfl, bElt, dite_eq_left rfl]
    ext
    · simp only [shearEquiv_apply, Prod.fst_add, map_zero, add_zero, e1]
      abel
    · simp [shearEquiv_apply]
  · rw [bElt, dite_eq_right ht, bElt, dite_eq_right ht]
    ext
    · simp [shearEquiv_apply]
    · simp [shearEquiv_apply]

/-- **`C(γ)` depends only on the class `γ`** (`tn:splitting-well-defined`).
Changing the representing cocycle by a coboundary `∂y` gives an isomorphic
splitting module (absorbed by the change of basis `b_σ ↦ b_σ + y(σ)`). -/
-- blueprint.tex tn:splitting-well-defined (Remark)
theorem splittingModule_iso_of_sub_mem_coboundaries (c c' : cocycles₂ C)
    (h : (c.val - c'.val : G × G → C) ∈ coboundaries₂ C) :
    Nonempty (SplittingModule C c ≅ SplittingModule C c') := by
  -- Extract the `1`-cochain `y` with `∂y = c − c'` from the coboundary hypothesis.
  obtain ⟨y, hy0⟩ := h
  -- The coboundary identity `(∂y)(σ,τ) = σ·y(τ) − y(στ) + y(σ) = c(σ,τ) − c'(σ,τ)`
  -- (Mathlib `groupCohomology.d₁₂_hom_apply`).
  have hy : ∀ σ τ : G, C.ρ σ (y τ) - y (σ * τ) + y σ = c.val (σ, τ) - c'.val (σ, τ) := by
    intro σ τ
    simpa [d₁₂_hom_apply, Pi.sub_apply] using congrFun hy0 (σ, τ)
  -- Effect of the change of basis on the basis elements `b_t` (`shearEquiv_bElt`).
  have hbElt := shearEquiv_bElt C c c' y hy
  -- `c(g,τ)` in terms of `c'(g,τ)` and `y` (rearranged coboundary identity).
  have h2c : ∀ g : G, ∀ τ : {σ : G // σ ≠ 1},
      c.val (g, τ.val) = (C.ρ g (y τ.val) - y (g * τ.val) + y g) + c'.val (g, τ.val) := by
    intro g τ
    exact (eq_sub_iff_add_eq.mp (hy g τ.val)).symm
  -- Assemble the `Rep ℤ G` isomorphism from `shearEquiv` and its `G`-equivariance.
  refine ⟨Rep.mkIso (Representation.Equiv.mk (shearEquiv C y) (fun g => ?_))⟩
  refine splitting_ext C (fun x => ?_) (fun τ => ?_)
  · -- On the `C`-summand the change of basis is the identity: both sides are `C.ρ g`.
    simp [LinearMap.comp_apply, splittingρ_apply, splittingRhoMap_inl,
      shearEquiv_apply]
  · -- On a free generator `b_τ`: use `hbElt`, the action rule and the identity `h2c`.
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, splittingρ_apply,
      splittingRhoMap_single, map_add, map_sub, hbElt, shearEquiv_apply,
      shiftMap_single, map_zero, splittingRhoMap_inl]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sub]
      rw [h2c]
      abel
    · simp only [Prod.snd_add, Prod.snd_sub]
      abel

/-- **`γ` becomes a coboundary in `C(γ)`** (`tn:splitting-splits-gamma`).
With the `1`-cochain `σ ↦ b_σ`, the defining rule reads
`c(σ,τ) = σ·b(τ) − b(στ) + b(σ) = (∂b)(σ,τ)`, so the pushforward `i_*c` of the
cocycle `c` is a `2`-coboundary in `C(γ)`; hence `i_* γ = 0` in `Ĥ²(G, C(γ))`. -/
-- blueprint.tex tn:splitting-splits-gamma (Remark)
theorem splittingModule_splits_gamma :
    (fun p : G × G => splittingInclMap C (c.val p)) ∈ coboundaries₂ (SplittingModule C c) := by
  -- `coboundaries₂ = range (d₁₂ (SplittingModule C c))`; exhibit the `1`-cochain
  -- `b : G → C(γ)`, `b(σ) = b_σ = bElt C c σ`.  Then `(∂b)(σ,τ) = σ·b_τ − b_{στ} + b_σ`,
  -- and the defining rule `σ·b_τ = b_{στ} − b_σ + c(σ,τ)` collapses this to `(c(σ,τ), 0)`.
  rw [coboundaries₂, LinearMap.mem_range]
  refine ⟨fun σ => bElt C c σ, funext fun p => ?_⟩
  rw [d₁₂_hom_apply, splittingModule_ρ, splittingρ_apply, splittingRhoMap_bElt,
    splittingInclMap, LinearMap.inl_apply]
  abel

end TateCohomology
