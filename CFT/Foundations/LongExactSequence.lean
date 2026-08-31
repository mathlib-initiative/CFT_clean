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
classical staircase (Cartan–Eilenberg-style): one **common lift** of the corner
cocycle to the centre `A₂₂` — through the composite epimorphism supplied by the
bottom-row and middle-column epis, which is the only use of `hcol₂`'s epi; the
middle-**row** hypothesis is not needed at all — feeds both paths, and the two
resulting representatives `u`, `t` satisfy `u + t = d p` (the sign enters
through the zero composite of the middle row, `exists_add_eq_d_of_staircase` below).  All four
commuting squares of the lattice are used, in a symmetric pattern:
`𝒮.g.comm₂₃` / `𝒮.g.comm₁₂` for the lifts, `𝒮.f.comm₂₃` / `𝒮.f.comm₁₂` for the
sign and for `d a = f₁ ∘ u`.

The proof lives in `les_δ_δ_anticomm_aux`, whose column hypotheses are spelled
through the literal-`mk` columns `𝒮.colₖ` (reducibly aligned with the grid); the
public statement keeps the `𝒮.map πₖ` spelling and follows by `rfl`-transport,
since `𝒮.map πₖ = 𝒮.colₖ` definitionally.  This is what lets the proof use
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

/-- A commuting square of `G`-module maps `p ≫ q = r ≫ s`, read pointwise. -/
private lemma comm_hom_apply {A B C D : Rep k G} {p : A ⟶ B} {q : B ⟶ D}
    {r : A ⟶ C} {s : C ⟶ D} (h : p ≫ q = r ≫ s) (x : A) :
    q.hom (p.hom x) = s.hom (r.hom x) := by
  simpa using ConcreteCategory.congr_hom h x

/-- A zero composite of `G`-module maps, read pointwise. -/
private lemma comp_zero_hom_apply {A B C : Rep k G} {p : A ⟶ B} {q : B ⟶ C}
    (h : p ≫ q = 0) (x : A) : q.hom (p.hom x) = 0 := by
  simpa using ConcreteCategory.congr_hom h x

open groupCohomology in
/-- The heart of the `3 × 3` anticommutativity: the sign chase.

Given the shared lift `c` of the corner cocycle to the centre `A₂₂`, the two
staircases produce representatives `u` (row-then-column, via `w`, `c'`) and `t`
(column-then-row, via `v`, `c''`), each characterised by the six equations below;
their **sum** is a coboundary.  The sign enters at `hga : g₁ ∘ a = −v`: the
correction cochain `a` (with `F₂ ∘ a = f₂ ∘ c' − d c`) hits `−v` because the
middle row composes to zero.  `hrow₂` is never needed; of `hcol₂` only the
function-level exactness `exCol₂` and the mono `hF₂` enter. -/
private lemma exists_add_eq_d_of_staircase {n : ℕ} (𝒮 : ShortComplex (ShortComplex (Rep k G)))
    (hf₁ : Function.Injective 𝒮.X₁.f.hom)
    (hF₂ : Function.Injective 𝒮.f.τ₂.hom)
    (hF₃ : Function.Injective 𝒮.f.τ₃.hom)
    (exCol₂ : Function.Exact 𝒮.f.τ₂.hom 𝒮.g.τ₂.hom)
    (exRow₁ : Function.Exact 𝒮.X₁.f.hom 𝒮.X₁.g.hom)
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
  have hc'E : ∀ i, 𝒮.g.τ₁.hom (c' i) = w i := fun i => congr_fun hc' i
  have hfwE : ∀ i, 𝒮.X₃.f.hom (w i)
      = 𝒮.g.τ₂.hom ((inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c i) :=
    fun i => congr_fun hfw i
  have hvE : ∀ i, 𝒮.f.τ₃.hom (v i)
      = 𝒮.X₂.g.hom ((inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c i) :=
    fun i => congr_fun hv i
  -- The correction cochain `a : Gⁿ⁺¹ → A₁₂` with `F₂ ∘ a = f₂ ∘ c' − d c`.
  have hker : 𝒮.g.τ₂.hom ∘ (𝒮.X₂.f.hom ∘ c'
      - (inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c) = 0 := by
    funext i
    have h1 : 𝒮.g.τ₂.hom (𝒮.X₂.f.hom (c' i)) = 𝒮.X₃.f.hom (𝒮.g.τ₁.hom (c' i)) :=
      (comm_hom_apply 𝒮.g.comm₁₂ (c' i)).symm
    simp only [Function.comp_apply, Pi.sub_apply, map_sub, Pi.zero_apply, h1, hc'E i,
      hfwE i, sub_self]
  obtain ⟨a, ha₀⟩ := (exCol₂.comp_left _).1 hker
  have ha : 𝒮.f.τ₂.hom ∘ a = 𝒮.X₂.f.hom ∘ c'
      - (inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c := ha₀
  have haE : ∀ i, 𝒮.f.τ₂.hom (a i)
      = 𝒮.X₂.f.hom (c' i) - (inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c i := by
    intro i; simpa [Pi.sub_apply] using congr_fun ha i
  -- `g₁ ∘ a = −v`: the sign, from the middle row's zero composite.
  have hga : 𝒮.X₁.g.hom ∘ a = -v := by
    refine hF₃.comp_left (?_ : 𝒮.f.τ₃.hom ∘ (𝒮.X₁.g.hom ∘ a) = 𝒮.f.τ₃.hom ∘ (-v))
    funext i
    have h2 : 𝒮.X₂.g.hom (𝒮.f.τ₂.hom (a i)) = 𝒮.f.τ₃.hom (𝒮.X₁.g.hom (a i)) :=
      comm_hom_apply 𝒮.f.comm₂₃ (a i)
    simp only [Function.comp_apply, Pi.neg_apply, map_neg, ← h2, haE i, map_sub,
      comp_zero_hom_apply 𝒮.X₂.zero (c' i), zero_sub, hvE i]
  -- `a + c''` lies in `ker g₁ = im f₁`; write it as `f₁ ∘ p`.
  have hker₂ : 𝒮.X₁.g.hom ∘ (a + c'') = 0 := by
    have hsplit : 𝒮.X₁.g.hom ∘ (a + c'') = 𝒮.X₁.g.hom ∘ a + 𝒮.X₁.g.hom ∘ c'' := by
      funext i; simp [Pi.add_apply, map_add]
    rw [hsplit, hga, hc'']; simp
  obtain ⟨p, hp₀⟩ := (exRow₁.comp_left _).1 hker₂
  have hp : 𝒮.X₁.f.hom ∘ p = a + c'' := hp₀
  -- `d a = f₁ ∘ u`, from the top-left square and `d² = 0`.
  have hda : (inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 1 + 1) a
      = 𝒮.X₁.f.hom ∘ u := by
    refine hF₂.comp_left (?_ : 𝒮.f.τ₂.hom ∘ _ = 𝒮.f.τ₂.hom ∘ _)
    have hdf₂c' : (inhomogeneousCochains 𝒮.X₂.X₂).d (n + 1) (n + 2) (𝒮.X₂.f.hom ∘ c')
        = 𝒮.f.τ₂.hom ∘ (𝒮.X₁.f.hom ∘ u) := by
      rw [cochainsMap_id_comm_apply 𝒮.X₂.f c', ← hu]
      funext i
      simpa using comm_hom_apply 𝒮.f.comm₁₂ (u i)
    rw [← cochainsMap_id_comm_apply 𝒮.f.τ₂ a, ha, map_sub, hdf₂c', d_comp_d_apply, sub_zero]
  -- Apply `d` to `a + c'' = f₁ ∘ p` and combine.
  refine ⟨p, hf₁.comp_left (?_ : 𝒮.X₁.f.hom ∘ (u + t)
    = 𝒮.X₁.f.hom ∘ (inhomogeneousCochains 𝒮.X₁.X₁).d (n + 1) (n + 2) p)⟩
  have hkey : (inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 1 + 1) (a + c'')
      = (inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 1 + 1) (𝒮.X₁.f.hom ∘ p) := by
    rw [hp]
  rw [map_add, cochainsMap_id_comm_apply 𝒮.X₁.f p, hda, ← ht] at hkey
  rw [← hkey]
  funext i; simp only [Pi.add_apply, Function.comp_apply, map_add]

open groupCohomology in
/-- `les_δ_δ_anticomm`, with the column hypotheses spelled through the literal-`mk`
columns `𝒮.colₖ` (see `CFT.ForMathlib.Algebra.Homology.ShortComplex.Basic`): in this
spelling every object is *reducibly* a grid object `𝒮.Xᵢ.Xⱼ`, so the proof can use
`rw`/`simp` freely.  The public statement transports along `𝒮.map πₖ = 𝒮.colₖ := rfl`. -/
private theorem les_δ_δ_anticomm_aux
    (𝒮 : ShortComplex (ShortComplex (Rep k G)))
    (hrow₁ : 𝒮.X₁.ShortExact) (hrow₃ : 𝒮.X₃.ShortExact)
    (hcol₁ : 𝒮.col₁.ShortExact) (hcol₂ : 𝒮.col₂.ShortExact) (hcol₃ : 𝒮.col₃.ShortExact)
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
    -- Epis, monos, and function-level exactness of the rows/columns used.
    have hg₃ : Function.Surjective 𝒮.X₃.g.hom := (Rep.epi_iff_surjective _).1 hrow₃.epi_g
    have hg₁ : Function.Surjective 𝒮.X₁.g.hom := (Rep.epi_iff_surjective _).1 hrow₁.epi_g
    have hG₂ : Function.Surjective 𝒮.g.τ₂.hom := (Rep.epi_iff_surjective _).1 hcol₂.epi_g
    have hG₁ : Function.Surjective 𝒮.g.τ₁.hom := (Rep.epi_iff_surjective _).1 hcol₁.epi_g
    have hf₁ : Function.Injective 𝒮.X₁.f.hom := (Rep.mono_iff_injective _).1 hrow₁.mono_f
    have hF₂ : Function.Injective 𝒮.f.τ₂.hom := (Rep.mono_iff_injective _).1 hcol₂.mono_f
    have hF₃ : Function.Injective 𝒮.f.τ₃.hom := (Rep.mono_iff_injective _).1 hcol₃.mono_f
    have exCol₂ : Function.Exact 𝒮.f.τ₂.hom 𝒮.g.τ₂.hom := shortExact_function_exact hcol₂
    have exRow₁ : Function.Exact 𝒮.X₁.f.hom 𝒮.X₁.g.hom := shortExact_function_exact hrow₁
    -- The common lift `c : Gⁿ → A₂₂` through the composite epi `g₃ ∘ G₂`; both paths
    -- lift `zc` through it (path 2 via the commuting square `𝒮.g.comm₂₃`).
    obtain ⟨c, hc⟩ := (hg₃.comp hG₂).comp_left zc
    have hy₃ : 𝒮.X₃.g.hom ∘ (𝒮.g.τ₂.hom ∘ c) = zc := hc
    have hy₃' : 𝒮.g.τ₃.hom ∘ (𝒮.X₂.g.hom ∘ c) = zc := by
      funext i
      have h := comm_hom_apply 𝒮.g.comm₂₃ (c i)
      simp only [Function.comp_apply, ← h]
      exact congr_fun hy₃ i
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
    obtain ⟨p, hp⟩ := exists_add_eq_d_of_staircase 𝒮 hf₁ hF₂ hF₃ exCol₂ exRow₁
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
