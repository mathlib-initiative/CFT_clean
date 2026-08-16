/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.CochainComplex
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
and naturality of `δ` is `groupCohomology.δ_naturality`. This module simply
re-exports those under the stable `CFT.Foundations` namespace; we do **not**
re-derive the snake-lemma machinery.

The remaining clause of the blueprint theorem — anticommutativity of the two
iterated connecting maps for a `3 × 3` commutative diagram with exact rows and
columns — is a `δ`-functor formality that Mathlib does not package. Stating it
faithfully needs the `3 × 3` (bicomplex / short-exact-sequence-of-short-exact-
sequences) setup, so per the faithfulness policy it is *not* stubbed here; it is
deferred to task `foundations-3-1`, which must state and prove it from the
`δ₀_apply` / `δ₁_apply` cochain formulas.
-/

open CategoryTheory ShortComplex

namespace CFT.Foundations

universe u

variable {k G : Type u} [CommRing k] [Group G]
  {X : ShortComplex (Rep k G)} (hX : X.ShortExact)

/-- The connecting homomorphism `δ : Hⁱ(G, C) → Hʲ(G, A)` (with `j = i + 1`)
associated to a short exact sequence `0 → A → B → C → 0` of `G`-modules
(here `A = X.X₁`, `B = X.X₂`, `C = X.X₃`).
Thin re-export of `groupCohomology.δ`. -/
-- blueprint.tex foundations:les (Thm. 1.7): the connecting map δ
noncomputable abbrev les_δ (i j : ℕ) (hij : i + 1 = j) :
    cohomology X.X₃ i ⟶ cohomology X.X₁ j :=
  groupCohomology.δ hX i j hij

/-- Exactness of the long exact sequence at `Hⁱ(G, C)`, i.e. of
`Hⁱ(G, B) → Hⁱ(G, C) →[δ] Hʲ(G, A)`. Re-export of
`groupCohomology.mapShortComplex₃_exact`. -/
-- blueprint.tex foundations:les (Thm. 1.7): exactness at Hⁱ(C)
theorem les_exact_at_X₃ {i j : ℕ} (hij : i + 1 = j) :
    (groupCohomology.mapShortComplex₃ hX hij).Exact :=
  groupCohomology.mapShortComplex₃_exact hX hij

/-- Exactness of the long exact sequence at `Hⁱ(G, B)`, i.e. of
`Hⁱ(G, A) → Hⁱ(G, B) → Hⁱ(G, C)`. Re-export of
`groupCohomology.mapShortComplex₂_exact`. -/
-- blueprint.tex foundations:les (Thm. 1.7): exactness at Hⁱ(B)
theorem les_exact_at_X₂ (hX : X.ShortExact) (i : ℕ) :
    (groupCohomology.mapShortComplex₂ X i).Exact :=
  groupCohomology.mapShortComplex₂_exact hX i

/-- Exactness of the long exact sequence at `Hʲ(G, A)`, i.e. of
`Hⁱ(G, C) →[δ] Hʲ(G, A) → Hʲ(G, B)`. Re-export of
`groupCohomology.mapShortComplex₁_exact`. -/
-- blueprint.tex foundations:les (Thm. 1.7): exactness at Hʲ(A)
theorem les_exact_at_X₁ {i j : ℕ} (hij : i + 1 = j) :
    (groupCohomology.mapShortComplex₁ hX hij).Exact :=
  groupCohomology.mapShortComplex₁_exact hX hij

/-- Naturality of the connecting homomorphism: a morphism `F` of short exact
sequences induces the commuting square
`δ_{X1} ≫ Hʲ(F.τ₁) = Hⁱ(F.τ₃) ≫ δ_{X2}`,
so `δ` is a natural transformation. Re-export of `groupCohomology.δ_naturality`. -/
-- blueprint.tex foundations:les (Thm. 1.7): δ is natural (the ladder commutes)
theorem les_δ_naturality {X1 X2 : ShortComplex (Rep k G)} (hX1 : X1.ShortExact)
    (hX2 : X2.ShortExact) (F : X1 ⟶ X2) (i j : ℕ) (hij : i + 1 = j) :
    les_δ hX1 i j hij ≫ groupCohomology.map (.id G) F.τ₁ j
      = groupCohomology.map (.id G) F.τ₃ i ≫ les_δ hX2 i j hij :=
  groupCohomology.δ_naturality hX1 hX2 F i j hij

/-!
## Anticommutativity of iterated `δ` for a `3 × 3` exact diagram

We model a `3 × 3` commutative diagram of `G`-modules with exact rows and
columns as a short complex of short complexes `𝒮 : ShortComplex (ShortComplex
(Rep k G))` — equivalently, a short exact sequence of short exact sequences.
The **rows** are the three inner short complexes `𝒮.X₁`, `𝒮.X₂`, `𝒮.X₃`; the
**columns** are obtained by applying the evaluation functors
`ShortComplex.π₁ / π₂ / π₃ : ShortComplex (Rep k G) ⥤ Rep k G`, giving
`𝒮.map π₁`, `𝒮.map π₂`, `𝒮.map π₃`. "Exact rows and columns" is exactly the
hypothesis that each of these six short complexes is `ShortExact`; this is the
literal `3 × 3`-exact-diagram hypothesis of the blueprint (no strengthening).

Starting from the bottom-right corner `Hⁿ(G, 𝒮.X₃.X₃)`, there are two ways to
form an iterated connecting map into the top-left corner `Hⁿ⁺²(G, 𝒮.X₁.X₁)`:

* **row-then-column**: `δ` of the bottom row `𝒮.X₃` followed by `δ` of the
  left column `𝒮.map π₁`;
* **column-then-row**: `δ` of the right column `𝒮.map π₃` followed by `δ` of the
  top row `𝒮.X₁`.

The blueprint asserts these two composites **anticommute**. This is a
`δ`-functor formality Mathlib does not package; the proof runs through the
`δ₀_apply` / `δ₁_apply` cochain formulas (and the general `δ_apply`).
-/

/-!
## A general-degree cochain-representative interface for `groupCohomology.δ`

Mathlib's `groupCohomology.δ_apply` computes `δ` on an explicit `n`-cocycle once
suitable cochain witnesses `y : Gⁿ → X₂` (a set-theoretic lift of the cocycle
through the epi `g`) and `x : Gⁿ⁺¹ → X₁` (with `f ∘ x = d y`, obtained by
inverting the mono `f` on the pointwise range) are supplied. The specialized
`δ₀_apply` / `δ₁_apply` only cover degrees `0` and `1`. For the `3 × 3`
anticommutativity computation (`les_δ_δ_anticomm`, task `foundations-3-1-2`) the
witnesses must be produced in *every* degree; the following lemma packages their
construction once and for all.
-/

open groupCohomology in
/-- For any degree, the functorial cochain map induced by a morphism `φ` of
`G`-modules acts on a cochain by post-composition with the underlying map of
`φ`. Convenience unfolding of `cochainsMap_id_f_hom_eq_compLeft`. -/
-- blueprint.tex foundations:les (Thm. 1.7): cochainsMap is pointwise post-composition
lemma cochainsMap_id_f_apply {A B : Rep k G} (φ : A ⟶ B) (i : ℕ)
    (w : (Fin i → G) → A) :
    (cochainsMap (MonoidHom.id G) φ).f i w = φ.hom ∘ w := by
  have h := congr($(cochainsMap_id_f_hom_eq_compLeft φ i) w)
  simpa [LinearMap.compLeft] using h

open groupCohomology in
/-- General-degree cochain-representative interface for `groupCohomology.δ`.

For a short exact sequence `0 → X₁ →f X₂ →g X₃ → 0` of `G`-modules and an
`n`-cocycle `z : Gⁿ → X₃`, there exist explicit cochains `y : Gⁿ → X₂` and
`x : Gⁿ⁺¹ → X₁` with `g ∘ y = z` (a set-theoretic lift through the epimorphism
`g`) and `f ∘ x = d y` (produced by inverting the monomorphism `f` on the
pointwise range, using row exactness), and the connecting map `δ` sends the class
of `z` to the class of `x`. This is the all-degree version of `δ₀_apply` /
`δ₁_apply`, obtained from `groupCohomology.δ_apply` by constructing the
witnesses. -/
-- blueprint.tex foundations:les (Thm. 1.7): explicit δ representatives in all degrees
theorem exists_δ_cochain_repr (hX : X.ShortExact) {n : ℕ}
    (z : (Fin n → G) → X.X₃)
    (hz : inhomogeneousCochains.d X.X₃ n z = 0) :
    ∃ (y : (Fin n → G) → X.X₂) (x : (Fin (n + 1) → G) → X.X₁)
      (_hy : X.g.hom ∘ y = z)
      (hx : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d n (n + 1) y),
      groupCohomology.δ hX n (n + 1) rfl (π X.X₃ n (cocyclesMk z hz))
        = π X.X₁ (n + 1) (cocyclesMkOfCompEqD hX hx) := by
  classical
  have hz' : (inhomogeneousCochains X.X₃).d n (n + 1) z = 0 := by
    rw [inhomogeneousCochains.d_def]; exact hz
  -- The epimorphism `g` is surjective, so `z` lifts pointwise through `g`.
  have hsurj : Function.Surjective (X.g.hom) := (Rep.epi_iff_surjective X.g).1 hX.epi_g
  set y : (Fin n → G) → X.X₂ := fun c => Function.surjInv hsurj (z c) with hy_def
  have hy : X.g.hom ∘ y = z := by
    funext c
    simpa [y] using Function.surjInv_eq hsurj (z c)
  -- The row is exact after forgetting the `G`-action.
  have hSE : (X.map (forget₂ (Rep k G) (ModuleCat k))).ShortExact :=
    hX.map_of_exact _
  have hExact : Function.Exact (X.f.hom) (X.g.hom) := by
    have := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (S := X.map (forget₂ (Rep k G) (ModuleCat k)))).1 hSE.exact
    exact this
  -- `g ∘ d y = d (g ∘ y) = d z = 0`, so each value of `d y` lies in `ker g`.
  set dY : (Fin (n + 1) → G) → X.X₂ := (inhomogeneousCochains X.X₂).d n (n + 1) y with hdY
  have hgy : (cochainsMap (MonoidHom.id G) X.g).f n y = z := by
    rw [cochainsMap_id_f_apply, hy]
  have hgdY : X.g.hom ∘ dY = 0 := by
    have hcomm := congr($((cochainsMap (MonoidHom.id G) X.g).comm n (n + 1)) y)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, cochainsMap_id_f_apply,
      cochainsMap_id_f_apply, hy, hz'] at hcomm
    exact hcomm.symm
  -- Invert the mono `f` on each value of `d y`.
  have hmem : ∀ c, dY c ∈ Set.range (X.f.hom) := by
    intro c
    refine (hExact (dY c)).1 ?_
    exact congr_fun hgdY c
  set x : (Fin (n + 1) → G) → X.X₁ := fun c => (hmem c).choose with hx_def
  have hx : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d n (n + 1) y := by
    funext c
    simpa [x, hdY] using (hmem c).choose_spec
  refine ⟨y, x, hy, hx, ?_⟩
  exact δ_apply hX rfl z hz' y hgy x hx

open groupCohomology in
/-- The inhomogeneous-cochain differential commutes with post-composition by any
morphism `φ` of `G`-modules: `d (φ ∘ w) = φ ∘ d w`. This is the cochain-level
chain-map property of `cochainsMap`, used throughout the `3 × 3` sign chase where
the rows/columns are strict chain maps. -/
-- blueprint.tex foundations:les (Thm. 1.7): d commutes with module maps (chain map)
lemma d_comp_cochain {A B : Rep k G} (φ : A ⟶ B) {n : ℕ} (w : (Fin n → G) → A) :
    (inhomogeneousCochains B).d n (n + 1) (φ.hom ∘ w)
      = φ.hom ∘ (inhomogeneousCochains A).d n (n + 1) w := by
  have hcomm := congr($((cochainsMap (MonoidHom.id G) φ).comm n (n + 1)) w)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, cochainsMap_id_f_apply,
    cochainsMap_id_f_apply] at hcomm
  exact hcomm

open groupCohomology in
/-- A cochain valued in the target of an epimorphism `φ` lifts pointwise through
`φ`. This is the set-theoretic lift through a surjection, packaged for cochains;
it is the first ingredient (choosing a common lift / a lift through each column
or row epi) of the `3 × 3` anticommutativity sign chase. -/
-- blueprint.tex foundations:les (Thm. 1.7): cochains lift through epimorphisms
lemma exists_cochain_lift {A B : Rep k G} (φ : A ⟶ B)
    (hφ : Function.Surjective φ.hom) {n : ℕ} (w : (Fin n → G) → B) :
    ∃ y : (Fin n → G) → A, φ.hom ∘ y = w := by
  classical
  refine ⟨fun c => Function.surjInv hφ (w c), ?_⟩
  funext c
  simpa using Function.surjInv_eq hφ (w c)

open groupCohomology in
/-- A cochain valued in the kernel of `g` (i.e. `g ∘ w = 0`) lifts through the
mono `f` of an exact pair `f, g`: there is a cochain `x` with `f ∘ x = w`.
This is the pointwise `ker g = im f` inversion used at each `f`-inversion step of
the `3 × 3` anticommutativity sign chase. -/
-- blueprint.tex foundations:les (Thm. 1.7): cochains in ker g lift through im f
lemma exists_cochain_preimage_of_exact {A B C : Rep k G} {f : A ⟶ B} {g : B ⟶ C}
    (hExact : Function.Exact f.hom g.hom) {n : ℕ} (w : (Fin n → G) → B)
    (hw : g.hom ∘ w = 0) :
    ∃ x : (Fin n → G) → A, f.hom ∘ x = w := by
  classical
  have hmem : ∀ c, w c ∈ Set.range (f.hom) := by
    intro c
    exact (hExact (w c)).1 (congr_fun hw c)
  refine ⟨fun c => (hmem c).choose, ?_⟩
  funext c
  simpa using (hmem c).choose_spec

open groupCohomology in
/-- The row/column of a short exact sequence in `Rep k G`, after forgetting the
`G`-action, is an exact pair of module maps `f.hom`, `g.hom`. Convenience wrapper
extracting `Function.Exact` from `ShortExact`, used repeatedly in the `3 × 3`
sign chase to invert monos on the pointwise range. -/
-- blueprint.tex foundations:les (Thm. 1.7): ShortExact ⇒ function-level exactness
lemma shortExact_function_exact {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    Function.Exact (S.f.hom) (S.g.hom) := by
  have hSE : (S.map (forget₂ (Rep k G) (ModuleCat k))).ShortExact :=
    hS.map_of_exact _
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (S := S.map (forget₂ (Rep k G) (ModuleCat k)))).1 hSE.exact

open groupCohomology in
/-- The cohomology class of a coboundary vanishes: for any `n`-cochain `p`, the
`(n+1)`-cocycle `d p` (which is automatically a cocycle since `d² = 0`) maps to
`0` under the projection `π` to cohomology. This is the concrete cochain-level
form of `toCycles ≫ homologyπ = 0`, used to kill the `d p` term at the end of the
`3 × 3` sign chase. -/
-- blueprint.tex foundations:les (Thm. 1.7): coboundaries are cohomologically trivial
lemma π_coboundary_eq_zero {A : Rep k G} {n : ℕ} (p : (Fin n → G) → A)
    (h : inhomogeneousCochains.d A (n + 1) (inhomogeneousCochains.d A n p) = 0) :
    π A (n + 1) (cocyclesMk (inhomogeneousCochains.d A n p) h) = 0 := by
  have hmono : Function.Injective (iCocycles A (n + 1)) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have key : cocyclesMk (inhomogeneousCochains.d A n p) h = toCocycles A n (n + 1) p := by
    apply hmono
    rw [iCocycles_mk]
    have := congr($((inhomogeneousCochains A).toCycles_i n (n + 1)) p)
    rw [ModuleCat.comp_apply] at this
    rw [this, inhomogeneousCochains.d_def]
  rw [key]
  exact congr($((inhomogeneousCochains A).toCycles_comp_homologyπ n (n + 1)) p)

/-- A commuting square of `G`-module maps `p ≫ q = r ≫ s`, read pointwise on
underlying elements: `q (p x) = s (r x)`. Used to turn the `comm₁₂ / comm₂₃`
squares of the `3 × 3` diagram into element-level identities. -/
-- blueprint.tex foundations:les (Thm. 1.7): commuting squares, pointwise
private lemma comm_hom_apply {A B C D : Rep k G} {p : A ⟶ B} {q : B ⟶ D}
    {r : A ⟶ C} {s : C ⟶ D} (h : p ≫ q = r ≫ s) (x : A) :
    q.hom (p.hom x) = s.hom (r.hom x) := by
  have h2 : (p ≫ q).hom = (r ≫ s).hom := by rw [h]
  rw [Rep.hom_comp, Rep.hom_comp] at h2
  have := congr($h2 x)
  simpa [Representation.IntertwiningMap.comp_apply] using this

/-- The composition `p ≫ q = 0` of `G`-module maps read pointwise: `q (p x) = 0`. -/
-- blueprint.tex foundations:les (Thm. 1.7): zero composition, pointwise
private lemma comp_zero_hom_apply {A B C : Rep k G} {p : A ⟶ B} {q : B ⟶ C}
    (h : p ≫ q = 0) (x : A) : q.hom (p.hom x) = 0 := by
  have h2 : (p ≫ q).hom = (0 : A ⟶ C).hom := by rw [h]
  rw [Rep.hom_comp] at h2
  have := congr($h2 x)
  simpa [Representation.IntertwiningMap.comp_apply] using this

open groupCohomology in
/-- `d ∘ d = 0` for the inhomogeneous-cochain differential, read pointwise. -/
-- blueprint.tex foundations:les (Thm. 1.7): d² = 0 pointwise
private lemma dd_complex {A : Rep k G} {n : ℕ} (w : (Fin n → G) → A) :
    (inhomogeneousCochains A).d (n + 1) (n + 2)
      ((inhomogeneousCochains A).d n (n + 1) w) = 0 := by
  have := congr($((inhomogeneousCochains A).d_comp_d n (n + 1) (n + 2)) w)
  simpa [ModuleCat.comp_apply] using this

open groupCohomology in
/-- The inhomogeneous-cochain differential is additive over differences of
cochains. -/
-- blueprint.tex foundations:les (Thm. 1.7): d respects subtraction of cochains
private lemma d_sub {A : Rep k G} {n : ℕ} (a b : (Fin n → G) → A) :
    (inhomogeneousCochains A).d n (n + 1) (a - b)
      = (inhomogeneousCochains A).d n (n + 1) a
        - (inhomogeneousCochains A).d n (n + 1) b :=
  map_sub _ a b

open groupCohomology in
/-- The inhomogeneous-cochain differential is additive over sums of cochains. -/
-- blueprint.tex foundations:les (Thm. 1.7): d respects addition of cochains
private lemma d_add {A : Rep k G} {n : ℕ} (a b : (Fin n → G) → A) :
    (inhomogeneousCochains A).d n (n + 1) (a + b)
      = (inhomogeneousCochains A).d n (n + 1) a
        + (inhomogeneousCochains A).d n (n + 1) b :=
  map_add _ a b

open groupCohomology in
/-- Additivity of `cocyclesMk`: the class construction respects sums of cocycles. -/
-- blueprint.tex foundations:les (Thm. 1.7): cocyclesMk is additive
private lemma cocyclesMk_add {A : Rep k G} {n : ℕ} {a b : (Fin n → G) → A}
    (ha : inhomogeneousCochains.d A n a = 0) (hb : inhomogeneousCochains.d A n b = 0)
    (hab : inhomogeneousCochains.d A n (a + b) = 0) :
    cocyclesMk a ha + cocyclesMk b hb = cocyclesMk (a + b) hab := by
  have hinj : Function.Injective (iCocycles A n) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hinj
  rw [map_add, iCocycles_mk, iCocycles_mk, iCocycles_mk]

open groupCohomology in
/-- Anticommutativity of the two iterated connecting homomorphisms of a `3 × 3`
commutative diagram of `G`-modules with exact rows and columns (encoded as a
short complex of short complexes `𝒮`, with the six `ShortExact` hypotheses
`hrow₁ hrow₂ hrow₃ hcol₁ hcol₂ hcol₃` being exactness of the three rows and three
columns — the full `3 × 3`-exact-diagram hypothesis of the blueprint; the middle
row/column exactness is what allows the common lift to the centre `A₂₂`).
The row-then-column iterate
`δ_{row 𝒮.X₃} ≫ δ_{col 𝒮.map π₁}` equals the negative of the column-then-row
iterate `δ_{col 𝒮.map π₃} ≫ δ_{row 𝒮.X₁}`, both maps
`Hⁿ(G, 𝒮.X₃.X₃) ⟶ Hⁿ⁺²(G, 𝒮.X₁.X₁)`. -/
-- blueprint.tex foundations:les (Thm. 1.7): iterated δ anticommute for a 3×3 diagram
theorem les_δ_δ_anticomm
    (𝒮 : ShortComplex (ShortComplex (Rep k G)))
    (hrow₁ : 𝒮.X₁.ShortExact) (hrow₂ : 𝒮.X₂.ShortExact) (hrow₃ : 𝒮.X₃.ShortExact)
    (hcol₁ : (𝒮.map ShortComplex.π₁).ShortExact)
    (hcol₂ : (𝒮.map ShortComplex.π₂).ShortExact)
    (hcol₃ : (𝒮.map ShortComplex.π₃).ShortExact)
    (n : ℕ) :
    groupCohomology.δ hrow₃ n (n + 1) rfl ≫ groupCohomology.δ hcol₁ (n + 1) (n + 2) rfl
      = -(groupCohomology.δ hcol₃ n (n + 1) rfl ≫ groupCohomology.δ hrow₁ (n + 1) (n + 2) rfl) := by
  refine eq_neg_of_add_eq_zero_left ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  induction x using groupCohomology_induction_on with
  | h z =>
    -- Present the arbitrary cocycle `z` as `cocyclesMk` of its underlying cochain.
    set zc : (Fin n → G) → 𝒮.X₃.X₃ := iCocycles 𝒮.X₃.X₃ n z with hzc
    have hzc0 : inhomogeneousCochains.d 𝒮.X₃.X₃ n zc = 0 := by
      rw [← inhomogeneousCochains.d_def]
      exact congr($((inhomogeneousCochains 𝒮.X₃.X₃).iCycles_d n (n + 1)) z)
    have hmono : Function.Injective (iCocycles 𝒮.X₃.X₃ n) :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    have hzeq : cocyclesMk zc hzc0 = z := by
      apply hmono
      rw [iCocycles_mk]
    rw [← hzeq]
    simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    -- Goal is now the element-level identity
    --   `δ hcol₁ (δ hrow₃ (π [zc])) + δ hrow₁ (δ hcol₃ (π [zc])) = 0`,
    --   i.e. `π[u] + π[t] = 0` for the two A₁₁-representatives; see task notes.
    -- The common lift to the middle object `A₂₂` uses that `g₂` (row 2) and
    -- `G₂` (column 2) are epi — this is why `hrow₂` and `hcol₂` are required
    -- (blueprint: "3×3 diagram with exact rows and columns"); see task notes.
    -- The complex-form cocycle condition on `zc`, as needed by `δ_apply`.
    have hzc0' : (inhomogeneousCochains 𝒮.X₃.X₃).d n (n + 1) zc = 0 := by
      rw [inhomogeneousCochains.d_def]; exact hzc0
    -- Surjectivity of the epimorphisms (rows/columns), including the middle ones.
    have hg₃ : Function.Surjective 𝒮.X₃.g.hom := (Rep.epi_iff_surjective _).1 hrow₃.epi_g
    have hG₂ : Function.Surjective 𝒮.g.τ₂.hom := (Rep.epi_iff_surjective _).1 hcol₂.epi_g
    have hG₁ : Function.Surjective 𝒮.g.τ₁.hom := (Rep.epi_iff_surjective _).1 hcol₁.epi_g
    have hg₁ : Function.Surjective 𝒮.X₁.g.hom := (Rep.epi_iff_surjective _).1 hrow₁.epi_g
    -- Injectivity of the monomorphisms.
    have hf₃ : Function.Injective 𝒮.X₃.f.hom := (Rep.mono_iff_injective _).1 hrow₃.mono_f
    have hF₃ : Function.Injective 𝒮.f.τ₃.hom := (Rep.mono_iff_injective _).1 hcol₃.mono_f
    have hF₂ : Function.Injective 𝒮.f.τ₂.hom := (Rep.mono_iff_injective _).1 hcol₂.mono_f
    have hF₁ : Function.Injective 𝒮.f.τ₁.hom := (Rep.mono_iff_injective _).1 hcol₁.mono_f
    have hf₁ : Function.Injective 𝒮.X₁.f.hom := (Rep.mono_iff_injective _).1 hrow₁.mono_f
    -- Function-level exactness of the rows/columns used.
    have exRow3 := shortExact_function_exact hrow₃
    have exRow1 := shortExact_function_exact hrow₁
    have exCol1 := shortExact_function_exact hcol₁
    have exCol2 := shortExact_function_exact hcol₂
    have exCol3 := shortExact_function_exact hcol₃
    -- The common lift `c : Gⁿ → A₂₂` through the composite epi `g₃ ∘ G₂`.
    have hcomp : Function.Surjective (𝒮.X₃.g.hom ∘ 𝒮.g.τ₂.hom) := hg₃.comp hG₂
    set c : (Fin n → G) → 𝒮.X₂.X₂ := fun idx => Function.surjInv hcomp (zc idx) with hc_def
    have hg₃y₃ : 𝒮.X₃.g.hom ∘ (𝒮.g.τ₂.hom ∘ c) = zc := by
      funext idx; exact Function.surjInv_eq hcomp (zc idx)
    have hgy₃E : ∀ idx, 𝒮.X₃.g.hom (𝒮.g.τ₂.hom (c idx)) = zc idx :=
      fun idx => congr_fun hg₃y₃ idx
    -- Row-then-column: representative `w` of `δ hrow₃ [z]`.
    have hdy₃ : (inhomogeneousCochains 𝒮.X₃.X₂).d n (n + 1) (𝒮.g.τ₂.hom ∘ c)
        = 𝒮.g.τ₂.hom ∘ (inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c :=
      d_comp_cochain 𝒮.g.τ₂ c
    have hgdY : 𝒮.X₃.g.hom ∘ (inhomogeneousCochains 𝒮.X₃.X₂).d n (n + 1) (𝒮.g.τ₂.hom ∘ c)
        = 0 := by
      rw [← d_comp_cochain 𝒮.X₃.g (𝒮.g.τ₂.hom ∘ c), hg₃y₃]; exact hzc0'
    obtain ⟨w, hw⟩ := exists_cochain_preimage_of_exact (f := 𝒮.X₃.f) (g := 𝒮.X₃.g)
      exRow3 ((inhomogeneousCochains 𝒮.X₃.X₂).d n (n + 1) (𝒮.g.τ₂.hom ∘ c)) hgdY
    -- `hw : 𝒮.X₃.f.hom ∘ w = d (G₂ ∘ c)`.
    have hfw : 𝒮.X₃.f.hom ∘ w
        = 𝒮.g.τ₂.hom ∘ (inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c := hw.trans hdy₃
    have hfwE : ∀ idx, 𝒮.X₃.f.hom (w idx)
        = 𝒮.g.τ₂.hom ((inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c idx) :=
      fun idx => congr_fun hfw idx
    have hgy₃cm : (cochainsMap (MonoidHom.id G) 𝒮.X₃.g).f n (𝒮.g.τ₂.hom ∘ c) = zc := by
      rw [cochainsMap_id_f_apply]; exact hg₃y₃
    -- `w` is a cocycle.
    have hw_cocycle : (inhomogeneousCochains 𝒮.X₃.X₁).d (n + 1) (n + 2) w = 0 := by
      have hfdw : 𝒮.X₃.f.hom ∘ (inhomogeneousCochains 𝒮.X₃.X₁).d (n + 1) (n + 2) w = 0 := by
        rw [← d_comp_cochain 𝒮.X₃.f w, hw]; exact dd_complex (𝒮.g.τ₂.hom ∘ c)
      have h0 : 𝒮.X₃.f.hom ∘ ((inhomogeneousCochains 𝒮.X₃.X₁).d (n + 1) (n + 2) w)
          = 𝒮.X₃.f.hom ∘ (0 : (Fin (n + 2) → G) → 𝒮.X₃.X₁) := by
        rw [hfdw]; funext idx; simp
      exact hf₃.comp_left h0
    -- Lift `w` through `G₁`, giving `c'`, and invert `F₁` to get `u`.
    obtain ⟨c', hc'⟩ := exists_cochain_lift 𝒮.g.τ₁ hG₁ w
    have hc'E : ∀ idx, 𝒮.g.τ₁.hom (c' idx) = w idx := fun idx => congr_fun hc' idx
    have hGdc' : 𝒮.g.τ₁.hom ∘ (inhomogeneousCochains 𝒮.X₂.X₁).d (n + 1) (n + 2) c' = 0 := by
      rw [← d_comp_cochain 𝒮.g.τ₁ c', hc']; exact hw_cocycle
    obtain ⟨u, hu⟩ := exists_cochain_preimage_of_exact (f := 𝒮.f.τ₁) (g := 𝒮.g.τ₁)
      exCol1 ((inhomogeneousCochains 𝒮.X₂.X₁).d (n + 1) (n + 2) c') hGdc'
    have hgc' : (cochainsMap (MonoidHom.id G) (𝒮.map ShortComplex.π₁).g).f (n + 1) c' = w := by
      rw [cochainsMap_id_f_apply]; exact hc'
    -- Column-then-row: representative `v` of `δ hcol₃ [z]`.
    have hdy₃' : (inhomogeneousCochains 𝒮.X₂.X₃).d n (n + 1) (𝒮.X₂.g.hom ∘ c)
        = 𝒮.X₂.g.hom ∘ (inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c :=
      d_comp_cochain 𝒮.X₂.g c
    have hGy₃' : 𝒮.g.τ₃.hom ∘ (𝒮.X₂.g.hom ∘ c) = zc := by
      funext idx
      have h := comm_hom_apply 𝒮.g.comm₂₃ (c idx)
      simp only [Function.comp_apply]
      rw [← h]; exact hgy₃E idx
    have hGdy₃' : 𝒮.g.τ₃.hom ∘ (inhomogeneousCochains 𝒮.X₂.X₃).d n (n + 1) (𝒮.X₂.g.hom ∘ c)
        = 0 := by
      rw [← d_comp_cochain 𝒮.g.τ₃ (𝒮.X₂.g.hom ∘ c), hGy₃']; exact hzc0'
    obtain ⟨v, hv⟩ := exists_cochain_preimage_of_exact (f := 𝒮.f.τ₃) (g := 𝒮.g.τ₃)
      exCol3 ((inhomogeneousCochains 𝒮.X₂.X₃).d n (n + 1) (𝒮.X₂.g.hom ∘ c)) hGdy₃'
    have hF₃v : 𝒮.f.τ₃.hom ∘ v
        = 𝒮.X₂.g.hom ∘ (inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c := hv.trans hdy₃'
    have hF₃vE : ∀ idx, 𝒮.f.τ₃.hom (v idx)
        = 𝒮.X₂.g.hom ((inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c idx) :=
      fun idx => congr_fun hF₃v idx
    have hGy₃cm : (cochainsMap (MonoidHom.id G) (𝒮.map ShortComplex.π₃).g).f n
        (𝒮.X₂.g.hom ∘ c) = zc := by
      rw [cochainsMap_id_f_apply]; exact hGy₃'
    have hv_cocycle : (inhomogeneousCochains 𝒮.X₁.X₃).d (n + 1) (n + 2) v = 0 := by
      have hFdv : 𝒮.f.τ₃.hom ∘ (inhomogeneousCochains 𝒮.X₁.X₃).d (n + 1) (n + 2) v = 0 := by
        rw [← d_comp_cochain 𝒮.f.τ₃ v, hv]; exact dd_complex (𝒮.X₂.g.hom ∘ c)
      have h0 : 𝒮.f.τ₃.hom ∘ ((inhomogeneousCochains 𝒮.X₁.X₃).d (n + 1) (n + 2) v)
          = 𝒮.f.τ₃.hom ∘ (0 : (Fin (n + 2) → G) → 𝒮.X₁.X₃) := by
        rw [hFdv]; funext idx; simp
      exact hF₃.comp_left h0
    -- Lift `v` through `g₁`, giving `c'''`, and invert `f₁` to get `t`.
    obtain ⟨c''', hc'''⟩ := exists_cochain_lift 𝒮.X₁.g hg₁ v
    have hgdc''' : 𝒮.X₁.g.hom ∘ (inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 2) c''' = 0 := by
      rw [← d_comp_cochain 𝒮.X₁.g c''', hc''']; exact hv_cocycle
    obtain ⟨t, ht⟩ := exists_cochain_preimage_of_exact (f := 𝒮.X₁.f) (g := 𝒮.X₁.g)
      exRow1 ((inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 2) c''') hgdc'''
    have hgc''' : (cochainsMap (MonoidHom.id G) 𝒮.X₁.g).f (n + 1) c''' = v := by
      rw [cochainsMap_id_f_apply]; exact hc'''
    -- The four δ-representative equations (via `δ_apply` with hand-chosen witnesses).
    have step1 :
        groupCohomology.δ hrow₃ n (n + 1) rfl (π 𝒮.X₃.X₃ n (cocyclesMk zc hzc0))
          = π 𝒮.X₃.X₁ (n + 1) (cocyclesMkOfCompEqD hrow₃ hw) :=
      δ_apply hrow₃ rfl zc hzc0' (𝒮.g.τ₂.hom ∘ c) hgy₃cm w hw
    have step2 :
        groupCohomology.δ hcol₁ (n + 1) (n + 2) rfl
            (π 𝒮.X₃.X₁ (n + 1) (cocyclesMkOfCompEqD hrow₃ hw))
          = π 𝒮.X₁.X₁ (n + 2) (cocyclesMkOfCompEqD hcol₁ hu) :=
      δ_apply hcol₁ rfl w hw_cocycle c' hgc' u hu
    have step3 :
        groupCohomology.δ hcol₃ n (n + 1) rfl (π 𝒮.X₃.X₃ n (cocyclesMk zc hzc0))
          = π 𝒮.X₁.X₃ (n + 1) (cocyclesMkOfCompEqD hcol₃ hv) :=
      δ_apply hcol₃ rfl zc hzc0' (𝒮.X₂.g.hom ∘ c) hGy₃cm v hv
    have step4 :
        groupCohomology.δ hrow₁ (n + 1) (n + 2) rfl
            (π 𝒮.X₁.X₃ (n + 1) (cocyclesMkOfCompEqD hcol₃ hv))
          = π 𝒮.X₁.X₁ (n + 2) (cocyclesMkOfCompEqD hrow₁ ht) :=
      δ_apply hrow₁ rfl v hv_cocycle c''' hgc''' t ht
    -- Cocycle proofs in namespaced form (for `cocyclesMk`).
    have hu_coc : inhomogeneousCochains.d 𝒮.X₁.X₁ (n + 2) u = 0 := by
      rw [← inhomogeneousCochains.d_def]
      have hFdu : 𝒮.f.τ₁.hom ∘ (inhomogeneousCochains 𝒮.X₁.X₁).d (n + 2) (n + 3) u = 0 := by
        rw [← d_comp_cochain 𝒮.f.τ₁ u, hu]; exact dd_complex c'
      have h0 : 𝒮.f.τ₁.hom ∘ ((inhomogeneousCochains 𝒮.X₁.X₁).d (n + 2) (n + 3) u)
          = 𝒮.f.τ₁.hom ∘ (0 : (Fin (n + 3) → G) → 𝒮.X₁.X₁) := by
        rw [hFdu]; funext idx; simp
      exact hF₁.comp_left h0
    have ht_coc : inhomogeneousCochains.d 𝒮.X₁.X₁ (n + 2) t = 0 := by
      rw [← inhomogeneousCochains.d_def]
      have hfdt : 𝒮.X₁.f.hom ∘ (inhomogeneousCochains 𝒮.X₁.X₁).d (n + 2) (n + 3) t = 0 := by
        rw [← d_comp_cochain 𝒮.X₁.f t, ht]; exact dd_complex c'''
      have h0 : 𝒮.X₁.f.hom ∘ ((inhomogeneousCochains 𝒮.X₁.X₁).d (n + 2) (n + 3) t)
          = 𝒮.X₁.f.hom ∘ (0 : (Fin (n + 3) → G) → 𝒮.X₁.X₁) := by
        rw [hfdt]; funext idx; simp
      exact hf₁.comp_left h0
    -- Assemble the two iterated composites (kept whole to avoid the defeq
    -- mismatch `(𝒮.map π₁).X₃ = 𝒮.X₃.X₁` that splitting would expose).
    have comp1 :
        (groupCohomology.δ hrow₃ n (n + 1) rfl
            ≫ groupCohomology.δ hcol₁ (n + 1) (n + 2) rfl).hom
            (π 𝒮.X₃.X₃ n (cocyclesMk zc hzc0))
          = π 𝒮.X₁.X₁ (n + 2) (cocyclesMk u hu_coc) :=
      (ModuleCat.comp_apply _ _ _).trans
        ((congrArg (groupCohomology.δ hcol₁ (n + 1) (n + 2) rfl) step1).trans step2)
    have comp2 :
        (groupCohomology.δ hcol₃ n (n + 1) rfl
            ≫ groupCohomology.δ hrow₁ (n + 1) (n + 2) rfl).hom
            (π 𝒮.X₃.X₃ n (cocyclesMk zc hzc0))
          = π 𝒮.X₁.X₁ (n + 2) (cocyclesMk t ht_coc) :=
      (ModuleCat.comp_apply _ _ _).trans
        ((congrArg (groupCohomology.δ hrow₁ (n + 1) (n + 2) rfl) step3).trans step4)
    -- Combine the two composites: `rw` handles the first, and term-mode
    -- `congrArg`/`trans` handles the second (avoiding the `instances`-transparency
    -- wall that `rw` hits on the mismatched second composite).
    rw [comp1]
    refine (congrArg (fun w => π 𝒮.X₁.X₁ (n + 2) (cocyclesMk u hu_coc) + w) comp2).trans ?_
    -- Now the goal is `π[u] + π[t] = 0`; run the sign chase to get `u + t = d p`.
    -- (2) Build `a : Gⁿ⁺¹ → A₁₂` with `F₂ ∘ a = f₂ ∘ c' - e`.
    have hker : 𝒮.g.τ₂.hom ∘ (𝒮.X₂.f.hom ∘ c'
        - (inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c) = 0 := by
      funext idx
      have h1 : 𝒮.g.τ₂.hom (𝒮.X₂.f.hom (c' idx)) = 𝒮.X₃.f.hom (𝒮.g.τ₁.hom (c' idx)) :=
        (comm_hom_apply 𝒮.g.comm₁₂ (c' idx)).symm
      simp only [Function.comp_apply, Pi.sub_apply, map_sub, Pi.zero_apply, h1, hc'E idx,
        hfwE idx, sub_self]
    obtain ⟨a, ha⟩ := exists_cochain_preimage_of_exact (f := 𝒮.f.τ₂) (g := 𝒮.g.τ₂)
      exCol2 (𝒮.X₂.f.hom ∘ c' - (inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c) hker
    have haE : ∀ idx, 𝒮.f.τ₂.hom (a idx)
        = 𝒮.X₂.f.hom (c' idx) - (inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c idx := by
      intro idx; have := congr_fun ha idx; simpa [Pi.sub_apply] using this
    -- `g₁ ∘ a = -v`.
    have hg₁a0 : 𝒮.f.τ₃.hom ∘ (𝒮.X₁.g.hom ∘ a) = 𝒮.f.τ₃.hom ∘ (-v) := by
      funext idx
      have h2 : 𝒮.X₂.g.hom (𝒮.f.τ₂.hom (a idx)) = 𝒮.f.τ₃.hom (𝒮.X₁.g.hom (a idx)) :=
        comm_hom_apply 𝒮.f.comm₂₃ (a idx)
      simp only [Function.comp_apply, Pi.neg_apply, map_neg, ← h2, haE idx, map_sub,
        comp_zero_hom_apply 𝒮.X₂.zero (c' idx), zero_sub, hF₃vE idx]
    have hg₁a : 𝒮.X₁.g.hom ∘ a = -v := hF₃.comp_left hg₁a0
    -- (3) `a + c'''` lies in `ker g₁ = im f₁`; get `p` with `f₁ ∘ p = a + c'''`.
    have hker2 : 𝒮.X₁.g.hom ∘ (a + c''') = 0 := by
      have hsplit : 𝒮.X₁.g.hom ∘ (a + c''')
          = 𝒮.X₁.g.hom ∘ a + 𝒮.X₁.g.hom ∘ c''' := by
        funext idx; simp [Pi.add_apply, map_add]
      rw [hsplit, hg₁a, hc''']; simp
    obtain ⟨p, hp⟩ := exists_cochain_preimage_of_exact (f := 𝒮.X₁.f) (g := 𝒮.X₁.g)
      exRow1 (a + c''') hker2
    -- (4) Show `d a = f₁ ∘ u`, then combine to `u + t = d p`.
    have hd_f₂c' : (inhomogeneousCochains 𝒮.X₂.X₂).d (n + 1) (n + 2) (𝒮.X₂.f.hom ∘ c')
        = 𝒮.f.τ₂.hom ∘ (𝒮.X₁.f.hom ∘ u) := by
      rw [d_comp_cochain 𝒮.X₂.f c', ← hu]
      funext idx
      simpa using comm_hom_apply 𝒮.f.comm₁₂ (u idx)
    have hde : (inhomogeneousCochains 𝒮.X₂.X₂).d (n + 1) (n + 2)
        ((inhomogeneousCochains 𝒮.X₂.X₂).d n (n + 1) c) = 0 := dd_complex c
    have hda0 : 𝒮.f.τ₂.hom ∘ (inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 2) a
        = 𝒮.f.τ₂.hom ∘ (𝒮.X₁.f.hom ∘ u) := by
      rw [← d_comp_cochain 𝒮.f.τ₂ a, ha, d_sub, hd_f₂c', hde, sub_zero]
    have hda : (inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 1 + 1) a = 𝒮.X₁.f.hom ∘ u :=
      hF₂.comp_left hda0
    -- Apply `d` to `a + c''' = f₁ ∘ p` and use `d a = f₁ ∘ u`, `d c''' = f₁ ∘ t`.
    have huv : u + t = (inhomogeneousCochains 𝒮.X₁.X₁).d (n + 1) (n + 1 + 1) p := by
      apply hf₁.comp_left
      change 𝒮.X₁.f.hom ∘ (u + t)
        = 𝒮.X₁.f.hom ∘ (inhomogeneousCochains 𝒮.X₁.X₁).d (n + 1) (n + 1 + 1) p
      have hkey : (inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 1 + 1) (a + c''')
          = (inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 1 + 1) (𝒮.X₁.f.hom ∘ p) := by
        rw [hp]
      have ht' : 𝒮.X₁.f.hom ∘ t
          = (inhomogeneousCochains 𝒮.X₁.X₂).d (n + 1) (n + 1 + 1) c''' := ht
      rw [d_add, d_comp_cochain 𝒮.X₁.f p, hda, ← ht'] at hkey
      rw [← hkey]
      funext idx; simp only [Pi.add_apply, Function.comp_apply, map_add]
    have huv' : u + t = inhomogeneousCochains.d 𝒮.X₁.X₁ (n + 1) p := by
      rw [huv, inhomogeneousCochains.d_def]
    have hupt_coc : inhomogeneousCochains.d 𝒮.X₁.X₁ (n + 2) (u + t) = 0 := by
      rw [← inhomogeneousCochains.d_def, huv]; exact dd_complex p
    -- Conclude: `π[u] + π[t] = π[u + t] = π[d p] = 0`.
    rw [← map_add, cocyclesMk_add hu_coc ht_coc hupt_coc]
    have hdd : inhomogeneousCochains.d 𝒮.X₁.X₁ (n + 2)
        (inhomogeneousCochains.d 𝒮.X₁.X₁ (n + 1) p) = 0 := by
      rw [← inhomogeneousCochains.d_def, ← inhomogeneousCochains.d_def]; exact dd_complex p
    have hclass : cocyclesMk (u + t) hupt_coc
        = cocyclesMk (inhomogeneousCochains.d 𝒮.X₁.X₁ (n + 1) p) hdd := by
      apply (ModuleCat.mono_iff_injective (iCocycles 𝒮.X₁.X₁ (n + 2))).1 inferInstance
      rw [iCocycles_mk, iCocycles_mk, huv']
    rw [hclass]
    exact π_coboundary_eq_zero p hdd

end CFT.Foundations
