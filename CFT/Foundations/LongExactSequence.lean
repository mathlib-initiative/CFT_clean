/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ForMathlib.Algebra.Exact.Basic
import CFT.ForMathlib.Algebra.Homology.ShortComplex.Basic
import CFT.ForMathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import CFT.ForMathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

/-!
# Foundations: the long exact cohomology sequence

For a short exact sequence `0 → A → B → C → 0` of `G`-modules, group cohomology
produces connecting homomorphisms `δ : Hⁿ(G, C) → Hⁿ⁺¹(G, A)` and a long exact
sequence
```
0 → A^G → B^G → C^G →[δ] H¹(G,A) → ⋯ → Hⁿ(G,A) → Hⁿ(G,B) → Hⁿ(G,C) →[δ] Hⁿ⁺¹(G,A) → ⋯
```
The maps are natural: a morphism of short exact sequences induces a commuting
ladder, and `δ` commutes with the induced maps.
-- blueprint.tex foundations:les (Thm. 1.7)

## Reuse

Per `skeleton.md`, `foundations:les` is `reuse` over
`Mathlib/RepresentationTheory/Homological/GroupCohomology/LongExactSequence.lean`:
the input short exact sequence is a `ShortComplex.ShortExact` in `Rep k G`, the
connecting map is `groupCohomology.δ`, exactness at the three consecutive spots
is `mapShortComplex₁_exact` / `mapShortComplex₂_exact` / `mapShortComplex₃_exact`,
and naturality of `δ` is `groupCohomology.δ_naturality`.  We do **not** re-derive
the snake-lemma machinery.
  -- blueprint.tex foundations:les (Thm. 1.7)

The remaining clause of the blueprint theorem — anticommutativity of the two
iterated connecting maps for a `3 × 3` commutative diagram with exact rows and
columns — is a `δ`-functor formality Mathlib does not package; it is proved here
as `les_δ_δ_anticomm` from the cochain formula `groupCohomology.δ_apply`, via the
all-degree representative interface staged in
`CFT.ForMathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence`.

## Anticommutativity of iterated `δ` for a `3 × 3` exact diagram

We model a `3 × 3` commutative diagram of `G`-modules with exact rows and
columns as a short complex of short complexes `𝒮 : ShortComplex (ShortComplex
(Rep k G))` — equivalently, a short exact sequence of short exact sequences.
The **rows** are the three inner short complexes `𝒮.X₁`, `𝒮.X₂`, `𝒮.X₃`; the
**columns** are obtained by applying the evaluation functors
`ShortComplex.π₁ / π₂ / π₃ : ShortComplex (Rep k G) ⥤ Rep k G`, giving
`𝒮.map π₁`, `𝒮.map π₂`, `𝒮.map π₃`.  "Exact rows and columns" is exactly the
hypothesis that each of these six short complexes is `ShortExact`; this is the
literal `3 × 3`-exact-diagram hypothesis of the blueprint (no strengthening).

Starting from the bottom-right corner `Hⁿ(G, 𝒮.X₃.X₃)`, there are two ways to
form an iterated connecting map into the top-left corner `Hⁿ⁺²(G, 𝒮.X₁.X₁)`:

* **row-then-column**: `δ` of the bottom row `𝒮.X₃` followed by `δ` of the
  left column `𝒮.map π₁`;
* **column-then-row**: `δ` of the right column `𝒮.map π₃` followed by `δ` of the
  top row `𝒮.X₁`.

The blueprint asserts these two composites **anticommute**.  The proof is the
classical staircase (Cartan–Eilenberg-style).  One **common lift** `c` of the corner
cocycle to the centre `A₂₂` — obtained from the composite epimorphism of the
bottom-row and middle-column epis, the only place `hcol₂`'s epi is used — feeds both
paths, and the two representatives `u`, `t` they return satisfy `u + t = d p`
(`exists_add_eq_d_of_staircase` below, where the sign appears).  All four commuting
squares of the lattice are used, in a symmetric pattern: `𝒮.g.comm₂₃` / `𝒮.g.comm₁₂`
for the lifts, `𝒮.f.comm₂₃` / `𝒮.f.comm₁₂` for the sign and for `d a = f₁ ∘ u`.  The
middle **row**'s short-exactness is never used — only its structural zero composite.

Every step of the chase is an equation between *cochains*: the square and
zero-composite helpers (`comm_hom_comp`, `comp_zero_hom_comp`) and the additivity of
post-composition (`map_comp_add` / `_sub` / `_neg`) keep it that way, so the argument
never descends to points.

The proof lives in `les_δ_δ_anticomm_aux`, whose column hypotheses are spelled
through the transposed rows `𝒮.transpose.Xₖ` (reducibly aligned with the grid); the
public statements keep the `𝒮.map πₖ` spelling and follow by `rfl`-transport,
since `𝒮.map πₖ = 𝒮.transpose.Xₖ` definitionally.  This is what lets the proof use
`rw`/`simp` freely where the previous version needed
`set_option backward.isDefEq.respectTransparency false` and a `change`.
-/

open CategoryTheory ShortComplex

namespace CFT.Foundations

universe u

variable {k G : Type u} [CommRing k] [Group G] {X : ShortComplex (Rep k G)}

open groupCohomology in
/-- General-degree cochain-representative interface for `groupCohomology.δ`: the
witnesses of `δ_apply` always exist.  Thin wrapper over the staged
`groupCohomology.exists_δ_apply` (see `CFT.ForMathlib…GroupCohomology.LongExactSequence`),
kept under its established name for the dimension-shift arguments in
`AcyclicResolution`. -/
-- blueprint.tex foundations:les (Thm. 1.7): explicit δ representatives in all degrees
theorem exists_δ_cochain_repr (hX : X.ShortExact) {n : ℕ}
    (z : (Fin n → G) → X.X₃)
    (hz : inhomogeneousCochains.d X.X₃ n z = 0) :
    ∃ (y : (Fin n → G) → X.X₂) (x : (Fin (n + 1) → G) → X.X₁)
      (_hy : X.g.hom ∘ y = z)
      (hx : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d n (n + 1) y),
      groupCohomology.δ hX n (n + 1) rfl (π X.X₃ n (cocyclesMk z hz))
        = π X.X₁ (n + 1) (cocyclesMkOfCompEqD hX hx) :=
  exists_δ_apply hX z hz

open groupCohomology in
/-- The inhomogeneous-cochain differential commutes with post-composition by any
morphism `φ` of `G`-modules: `d (φ ∘ w) = φ ∘ d w`.  Thin wrapper over the staged
`groupCohomology.cochainsMap_id_comm_apply`, kept under its established name for
`AcyclicResolution`. -/
-- blueprint.tex foundations:les (Thm. 1.7): d commutes with module maps (chain map)
lemma d_comp_cochain {A B : Rep k G} (φ : A ⟶ B) {n : ℕ} (w : (Fin n → G) → A) :
    (inhomogeneousCochains B).d n (n + 1) (φ.hom ∘ w)
      = φ.hom ∘ (inhomogeneousCochains A).d n (n + 1) w :=
  cochainsMap_id_comm_apply φ w

open groupCohomology in
/-- A short exact row/column in `Rep k G`, after forgetting the `G`-action, is an exact
pair of module maps; combined with `Function.Exact.comp_left` this inverts the mono on
any cochain valued in `ker g`. -/
-- blueprint.tex foundations:les (Thm. 1.7): ShortExact ⇒ function-level exactness
lemma shortExact_function_exact {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    Function.Exact (S.f.hom) (S.g.hom) :=
  (ShortExact.moduleCat_exact_iff_function_exact _).1
    (hS.exact.map (forget₂ (Rep k G) (ModuleCat k)))

/-- The atom of an element-level diagram chase: a cochain valued in `ker g` lifts
through the mono of a short exact sequence.  Both inversions in the sign chase below
are this one move. -/
private lemma exists_comp_eq_of_comp_eq_zero {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) {ι : Type u} {w : ι → S.X₂} (hw : S.g.hom ∘ w = 0) :
    ∃ x : ι → S.X₁, S.f.hom ∘ x = w :=
  ((shortExact_function_exact hS).comp_left _).1 hw

/-- A commuting square of `G`-module maps `p ≫ q = r ≫ s`, read pointwise. -/
private lemma comm_hom_apply {A B C D : Rep k G} {p : A ⟶ B} {q : B ⟶ D}
    {r : A ⟶ C} {s : C ⟶ D} (h : p ≫ q = r ≫ s) (x : A) :
    q.hom (p.hom x) = s.hom (r.hom x) := by
  simpa using ConcreteCategory.congr_hom h x

/-- A zero composite of `G`-module maps, read pointwise. -/
private lemma comp_zero_hom_apply {A B C : Rep k G} {p : A ⟶ B} {q : B ⟶ C}
    (h : p ≫ q = 0) (x : A) : q.hom (p.hom x) = 0 := by
  simpa using ConcreteCategory.congr_hom h x

/-- A commuting square of `G`-module maps, applied to a cochain.  This is the form the
chase below uses: it keeps every step an equation between *cochains*, so the argument
stays composition-level algebra and never descends to points. -/
private lemma comm_hom_comp {A B C D : Rep k G} {p : A ⟶ B} {q : B ⟶ D}
    {r : A ⟶ C} {s : C ⟶ D} (h : p ≫ q = r ≫ s) {ι : Type u} (x : ι → A) :
    q.hom ∘ (p.hom ∘ x) = s.hom ∘ (r.hom ∘ x) := by
  funext i; exact comm_hom_apply h (x i)

/-- A zero composite of `G`-module maps, applied to a cochain; see `comm_hom_comp`. -/
private lemma comp_zero_hom_comp {A B C : Rep k G} {p : A ⟶ B} {q : B ⟶ C}
    (h : p ≫ q = 0) {ι : Type u} (x : ι → A) : q.hom ∘ (p.hom ∘ x) = 0 := by
  funext i; exact comp_zero_hom_apply h (x i)

open groupCohomology in
/-- The heart of the `3 × 3` anticommutativity: **the sum of the two staircases is a
coboundary**, which is where the sign comes from.

Both paths start from one shared lift `c` of the corner cocycle to the centre `A₂₂`.
The row-then-column path produces `u` (through `w`, `c'`), the column-then-row path
produces `t` (through `v`, `c''`); the six hypotheses below are exactly the equations
those two staircases hand back, and the conclusion is `u + t = d p`.

The argument is four steps, each an equation between *cochains*:

1. `f₂ ∘ c' − d c` dies under `G₂` (top-left square, then `hfw`), so by exactness of
   the middle column it is `F₂ ∘ a` for a correction cochain `a : Gⁿ⁺¹ → A₁₂`.
2. **The sign.** Pushing `a` down the right-hand square and using that the middle row
   composes to zero gives `F₃ ∘ (g₁ ∘ a) = −(F₃ ∘ v)`, hence `g₁ ∘ a = −v`.
3. So `a + c''` dies under `g₁`, and exactness of the top row writes it as `f₁ ∘ p`.
4. Applying `d` to `f₁ ∘ p = a + c''` and using `d a = f₁ ∘ u` (top-left square and
   `d ∘ d = 0`) gives `f₁ ∘ (u + t) = f₁ ∘ d p`; `f₁` is mono.

Only the top row and the middle and right columns enter — which is what the hypothesis
list says.  The middle row is used only through its *structural* zero composite
`𝒮.X₂.zero` in step 2, never through its exactness. -/
private lemma exists_add_eq_d_of_staircase {n : ℕ} (𝒮 : ShortComplex (ShortComplex (Rep k G)))
    (hrow₁ : 𝒮.X₁.ShortExact)
    (hcol₂ : 𝒮.transpose.X₂.ShortExact) (hcol₃ : 𝒮.transpose.X₃.ShortExact)
    {c : (Fin n → G) → 𝒮.X₂.X₂} {w : (Fin (n + 1) → G) → 𝒮.X₃.X₁}
    {c' : (Fin (n + 1) → G) → 𝒮.X₂.X₁} {u : (Fin (n + 2) → G) → 𝒮.X₁.X₁}
    {v : (Fin (n + 1) → G) → 𝒮.X₁.X₃} {c'' : (Fin (n + 1) → G) → 𝒮.X₁.X₂}
    {t : (Fin (n + 2) → G) → 𝒮.X₁.X₁}
    (hfw : 𝒮.X₃.f.hom ∘ w
      = 𝒮.g.τ₂.hom ∘ (inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c)
    (hc' : 𝒮.g.τ₁.hom ∘ c' = w)
    (hu : 𝒮.f.τ₁.hom ∘ u = (inhomogeneousCochains 𝒮.X₂.X₁).d (n + 1) (n + 2) c')
    (hv : 𝒮.f.τ₃.hom ∘ v
      = 𝒮.X₂.g.hom ∘ (inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c)
    (hc'' : 𝒮.X₁.g.hom ∘ c'' = v)
    (ht : 𝒮.X₁.f.hom ∘ t = (inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 2) c'') :
    ∃ p : (Fin (n + 1) → G) → 𝒮.X₁.X₁,
      u + t = (inhomogeneousCochains 𝒮.X₁.X₁).d (n + 1) (n + 2) p := by
  have hF₂ : Function.Injective 𝒮.f.τ₂.hom := (Rep.mono_iff_injective _).1 hcol₂.mono_f
  have hF₃ : Function.Injective 𝒮.f.τ₃.hom := (Rep.mono_iff_injective _).1 hcol₃.mono_f
  set dc := (inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c with hdc
  -- 1. `f₂ ∘ c' − d c` dies under `G₂`, so it is `F₂ ∘ a` for a correction cochain `a`.
  obtain ⟨a, ha⟩ := exists_comp_eq_of_comp_eq_zero hcol₂
    (w := 𝒮.X₂.f.hom ∘ c' - dc) <| by
      rw [map_comp_sub, ← comm_hom_comp 𝒮.g.comm₁₂ c', hc', hdc, hfw, sub_self]
  -- 2. **The sign.** `g₂` kills `f₂ ∘ c'` and sends `d c` to `F₃ ∘ v`, so `g₁ ∘ a = −v`.
  -- (`comp_left` leaves the goal as a beta-redex, so each of these three steps states
  -- its equation explicitly with `?_ : …` before computing.)
  have hga : 𝒮.X₁.g.hom ∘ a = -v := by
    refine hF₃.comp_left (?_ : 𝒮.f.τ₃.hom ∘ (𝒮.X₁.g.hom ∘ a) = 𝒮.f.τ₃.hom ∘ (-v))
    calc 𝒮.f.τ₃.hom ∘ (𝒮.X₁.g.hom ∘ a)
      _ = 𝒮.X₂.g.hom ∘ (𝒮.f.τ₂.hom ∘ a) := (comm_hom_comp 𝒮.f.comm₂₃ a).symm
      _ = 𝒮.X₂.g.hom ∘ (𝒮.X₂.f.hom ∘ c') - 𝒮.X₂.g.hom ∘ dc := by rw [ha, map_comp_sub]
      _ = -(𝒮.f.τ₃.hom ∘ v) := by
            rw [comp_zero_hom_comp 𝒮.X₂.zero c', zero_sub, hdc, hv]
      _ = 𝒮.f.τ₃.hom ∘ (-v) := (map_comp_neg _ _).symm
  -- 3. Hence `a + c''` dies under `g₁`, and lifts through `f₁` to some `p`.
  obtain ⟨p, hp⟩ := exists_comp_eq_of_comp_eq_zero hrow₁ (w := a + c'') <| by
    rw [map_comp_add, hga, hc'', neg_add_cancel]
  -- 4. `d a = f₁ ∘ u`, from the top-left square and `d ∘ d = 0`.
  have hda : (inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 1 + 1) a = 𝒮.X₁.f.hom ∘ u := by
    refine hF₂.comp_left (?_ : 𝒮.f.τ₂.hom ∘ _ = 𝒮.f.τ₂.hom ∘ (𝒮.X₁.f.hom ∘ u))
    calc 𝒮.f.τ₂.hom ∘ ((inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 1 + 1) a)
      _ = (inhomogeneousCochains 𝒮.X₂.X₂).d (n + 1) (n + 2) (𝒮.f.τ₂.hom ∘ a) :=
            (cochainsMap_id_comm_apply 𝒮.f.τ₂ a).symm
      _ = (inhomogeneousCochains 𝒮.X₂.X₂).d (n + 1) (n + 2) (𝒮.X₂.f.hom ∘ c')
            - (inhomogeneousCochains 𝒮.X₂.X₂).d (n + 1) (n + 2) dc := by rw [ha, map_sub]
      _ = 𝒮.f.τ₂.hom ∘ (𝒮.X₁.f.hom ∘ u) := by
            rw [cochainsMap_id_comm_apply 𝒮.X₂.f c', ← hu, comm_hom_comp 𝒮.f.comm₁₂ u,
              hdc, d_comp_d_apply, sub_zero]
  -- Apply `d` to `f₁ ∘ p = a + c''` and cancel the mono `f₁`.
  refine ⟨p, ((Rep.mono_iff_injective _).1 hrow₁.mono_f).comp_left
    (?_ : 𝒮.X₁.f.hom ∘ (u + t)
      = 𝒮.X₁.f.hom ∘ (inhomogeneousCochains 𝒮.X₁.X₁).d (n + 1) (n + 2) p)⟩
  calc 𝒮.X₁.f.hom ∘ (u + t)
    _ = 𝒮.X₁.f.hom ∘ u + 𝒮.X₁.f.hom ∘ t := map_comp_add _ _ _
    _ = (inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 1 + 1) (a + c'') := by
          rw [map_add, ← hda, ← ht]
    _ = (inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 1 + 1) (𝒮.X₁.f.hom ∘ p) := by rw [hp]
    _ = 𝒮.X₁.f.hom ∘ (inhomogeneousCochains 𝒮.X₁.X₁).d (n + 1) (n + 2) p :=
          cochainsMap_id_comm_apply 𝒮.X₁.f p

open groupCohomology in
/-- `les_δ_δ_anticomm`, with the column hypotheses spelled through the literal-`mk`
rows `𝒮.transpose.Xₖ` (see `CFT.ForMathlib.Algebra.Homology.ShortComplex.Basic`): in this
spelling every object is *reducibly* a grid object `𝒮.Xᵢ.Xⱼ`, so the proof can use
`rw`/`simp` freely.  The public statements transport along
`𝒮.map πₖ = 𝒮.transpose.Xₖ := rfl`. -/
private theorem les_δ_δ_anticomm_aux
    (𝒮 : ShortComplex (ShortComplex (Rep k G)))
    (hrow₁ : 𝒮.X₁.ShortExact) (hrow₃ : 𝒮.X₃.ShortExact)
    (hcol₁ : 𝒮.transpose.X₁.ShortExact) (hcol₂ : 𝒮.transpose.X₂.ShortExact)
    (hcol₃ : 𝒮.transpose.X₃.ShortExact)
    (n : ℕ) :
    groupCohomology.δ hrow₃ n (n + 1) rfl ≫ groupCohomology.δ hcol₁ (n + 1) (n + 2) rfl
      = -(groupCohomology.δ hcol₃ n (n + 1) rfl ≫ groupCohomology.δ hrow₁ (n + 1) (n + 2) rfl) := by
  refine eq_neg_of_add_eq_zero_left (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  induction x using groupCohomology_induction_on with
  | h z =>
    -- Present the arbitrary cocycle `z` as `cocyclesMk` of its underlying cochain.
    set zc : (Fin n → G) → 𝒮.X₃.X₃ := iCocycles 𝒮.X₃.X₃ n z
    have hzc0 : inhomogeneousCochains.d 𝒮.X₃.X₃ n zc = 0 := by
      rw [← inhomogeneousCochains.d_def]
      exact congr($((inhomogeneousCochains 𝒮.X₃.X₃).iCycles_d n (n + 1)) z)
    have hzeq : cocyclesMk zc hzc0 = z :=
      (ModuleCat.mono_iff_injective (iCocycles 𝒮.X₃.X₃ n)).1 inferInstance
        (by rw [iCocycles_mk])
    rw [← hzeq]
    simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    -- The four epis needed to build lifts (the monos and exactness live in the
    -- staircase lemma, which takes the short-exact rows/columns directly).
    have hg₃ : Function.Surjective 𝒮.X₃.g.hom := (Rep.epi_iff_surjective _).1 hrow₃.epi_g
    have hg₁ : Function.Surjective 𝒮.X₁.g.hom := (Rep.epi_iff_surjective _).1 hrow₁.epi_g
    have hG₂ : Function.Surjective 𝒮.g.τ₂.hom := (Rep.epi_iff_surjective _).1 hcol₂.epi_g
    have hG₁ : Function.Surjective 𝒮.g.τ₁.hom := (Rep.epi_iff_surjective _).1 hcol₁.epi_g
    -- The common lift `c : Gⁿ → A₂₂` through the composite epi `g₃ ∘ G₂`; both paths
    -- lift `zc` through it (path 2 via the commuting square `𝒮.g.comm₂₃`).
    obtain ⟨c, hc⟩ := (hg₃.comp hG₂).comp_left zc
    have hy₃ : 𝒮.X₃.g.hom ∘ (𝒮.g.τ₂.hom ∘ c) = zc := hc
    have hy₃' : 𝒮.g.τ₃.hom ∘ (𝒮.X₂.g.hom ∘ c) = zc := by
      rw [← comm_hom_comp 𝒮.g.comm₂₃ c]; exact hy₃
    -- Row-then-column staircase: `[zc] ↦ [w] ↦ [u]`.
    obtain ⟨w, hw, step₁⟩ := exists_δ_apply_of_comp_eq hrow₃ hzc0 hy₃
    have hw0 := d_eq_zero_of_comp_eq_d hrow₃ hw
    obtain ⟨c', hc'⟩ := hG₁.comp_left w
    obtain ⟨u, hu, step₂⟩ := exists_δ_apply_of_comp_eq hcol₁ hw0 hc'
    have hu0 := d_eq_zero_of_comp_eq_d hcol₁ hu
    -- Column-then-row staircase: `[zc] ↦ [v] ↦ [t]`.
    obtain ⟨v, hv, step₃⟩ := exists_δ_apply_of_comp_eq hcol₃ hzc0 hy₃'
    have hv0 := d_eq_zero_of_comp_eq_d hcol₃ hv
    obtain ⟨c'', hc''⟩ := hg₁.comp_left v
    obtain ⟨t, ht, step₄⟩ := exists_δ_apply_of_comp_eq hrow₁ hv0 hc''
    have ht0 := d_eq_zero_of_comp_eq_d hrow₁ ht
    -- Assemble the two composites.
    have comp₁ : (groupCohomology.δ hrow₃ n (n + 1) rfl
        ≫ groupCohomology.δ hcol₁ (n + 1) (n + 2) rfl).hom
          (π 𝒮.X₃.X₃ n (cocyclesMk zc hzc0))
        = π 𝒮.X₁.X₁ (n + 2) (cocyclesMk u hu0) := by
      rw [ModuleCat.comp_apply, step₁, step₂]
    have comp₂ : (groupCohomology.δ hcol₃ n (n + 1) rfl
        ≫ groupCohomology.δ hrow₁ (n + 1) (n + 2) rfl).hom
          (π 𝒮.X₃.X₃ n (cocyclesMk zc hzc0))
        = π 𝒮.X₁.X₁ (n + 2) (cocyclesMk t ht0) := by
      rw [ModuleCat.comp_apply, step₃, step₄]
    rw [comp₁, comp₂]
    -- The sign chase: `u + t` is a coboundary, hence `π[u] + π[t] = 0`.
    obtain ⟨p, hp⟩ := exists_add_eq_d_of_staircase 𝒮 hrow₁ hcol₂ hcol₃
      (hw.trans (cochainsMap_id_comm_apply 𝒮.g.τ₂ c)) hc' hu
      (hv.trans (cochainsMap_id_comm_apply 𝒮.X₂.g c)) hc'' ht
    have hupt : inhomogeneousCochains.d 𝒮.X₁.X₁ (n + 2) (u + t) = 0 := by
      rw [← inhomogeneousCochains.d_def, hp]; exact d_comp_d_apply p
    have hd0 : inhomogeneousCochains.d 𝒮.X₁.X₁ (n + 2)
        (inhomogeneousCochains.d 𝒮.X₁.X₁ (n + 1) p) = 0 := by
      rw [← inhomogeneousCochains.d_def, ← inhomogeneousCochains.d_def]
      exact d_comp_d_apply p
    have hclass : cocyclesMk (u + t) hupt
        = cocyclesMk (inhomogeneousCochains.d 𝒮.X₁.X₁ (n + 1) p) hd0 :=
      (ModuleCat.mono_iff_injective (iCocycles 𝒮.X₁.X₁ (n + 2))).1 inferInstance (by
        rw [iCocycles_mk, iCocycles_mk, hp, inhomogeneousCochains.d_def])
    rw [← map_add, ← cocyclesMk_add hu0 ht0 hupt, hclass]
    exact π_cocyclesMk_d p hd0

open groupCohomology in
/-- Anticommutativity of the two iterated connecting homomorphisms of a `3 × 3`
diagram, with the `3 × 3`-exactness hypothesis in its packaged form: `𝒮.ShortExact`
is the exactness of the three columns and `𝒮.transpose.ShortExact` that of the three
rows.  In this spelling the row/column duality is manifest — the two composites are
exchanged by swapping `hcols` and `hrows`, since `𝒮.transpose.transpose = 𝒮`
definitionally.  See `les_δ_δ_anticomm` for the six-hypothesis form. -/
-- blueprint.tex foundations:les (Thm. 1.7): iterated δ anticommute for a 3×3 diagram
theorem les_δ_δ_anticomm_transpose
    (𝒮 : ShortComplex (ShortComplex (Rep k G)))
    (hcols : 𝒮.ShortExact) (hrows : 𝒮.transpose.ShortExact) (n : ℕ) :
    groupCohomology.δ hrows.row₃ n (n + 1) rfl
        ≫ groupCohomology.δ hcols.col₁ (n + 1) (n + 2) rfl
      = -(groupCohomology.δ hcols.col₃ n (n + 1) rfl
        ≫ groupCohomology.δ hrows.row₁ (n + 1) (n + 2) rfl) :=
  les_δ_δ_anticomm_aux 𝒮 hrows.row₁ hrows.row₃ hcols.col₁ hcols.col₂ hcols.col₃ n

open groupCohomology in
/-- Anticommutativity of the two iterated connecting homomorphisms of a `3 × 3`
commutative diagram of `G`-modules with exact rows and columns (encoded as a
short complex of short complexes `𝒮`, with exactness of the three rows and three
columns — the full `3 × 3`-exact-diagram hypothesis of the blueprint; the
middle-row short-exactness is never used, kept so the statement matches the
blueprint, while the middle column is used in full: its epi for the common lift
to the centre `A₂₂`, its mono and exactness in the sign chase).
The row-then-column iterate
`δ_{row 𝒮.X₃} ≫ δ_{col 𝒮.map π₁}` equals the negative of the column-then-row
iterate `δ_{col 𝒮.map π₃} ≫ δ_{row 𝒮.X₁}`, both maps
`Hⁿ(G, 𝒮.X₃.X₃) ⟶ Hⁿ⁺²(G, 𝒮.X₁.X₁)`. -/
-- blueprint.tex foundations:les (Thm. 1.7): iterated δ anticommute for a 3×3 diagram
theorem les_δ_δ_anticomm
    (𝒮 : ShortComplex (ShortComplex (Rep k G)))
    (hrow₁ : 𝒮.X₁.ShortExact) (_hrow₂ : 𝒮.X₂.ShortExact) (hrow₃ : 𝒮.X₃.ShortExact)
    (hcol₁ : (𝒮.map ShortComplex.π₁).ShortExact)
    (hcol₂ : (𝒮.map ShortComplex.π₂).ShortExact)
    (hcol₃ : (𝒮.map ShortComplex.π₃).ShortExact)
    (n : ℕ) :
    groupCohomology.δ hrow₃ n (n + 1) rfl ≫ groupCohomology.δ hcol₁ (n + 1) (n + 2) rfl
      = -(groupCohomology.δ hcol₃ n (n + 1) rfl ≫ groupCohomology.δ hrow₁ (n + 1) (n + 2) rfl) :=
  les_δ_δ_anticomm_aux 𝒮 hrow₁ hrow₃ hcol₁ hcol₂ hcol₃ n

end CFT.Foundations
