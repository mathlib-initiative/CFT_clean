/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.CochainComplex
import CFT.Foundations.TotalComplexQuasiIso
import CFT.Foundations.LongExactSequence
import CFT.Foundations.Tate
import CFT.Foundations.ShapiroGlue
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Projective.Basic
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.RepresentationTheory.Homological.Resolution
import CFT.Foundations.TotalComplexAssembly

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary.
attribute [local instance] Fintype.ofFinite

/-!
# Foundations: cohomology from an acyclic resolution (ordinary range)

For a resolution `0 → A → Y⁰ → Y¹ → ⋯` of a `G`-module `A` by **acyclic**
`G`-modules (each `Yᵐ` has `Hⁿ(G, Yᵐ) = 0` for all `n ≥ 1`), there is a canonical
isomorphism
```
Hⁿ(G, A) ≅ Hⁿ((Y•)ᴳ)
```
for all `n`, where `(Y•)ᴳ` is the complex of `G`-invariants of the resolution.
-- blueprint.tex foundations:acyclic-resolution (Prop., ordinary range)

This module covers the **ordinary-range** half of `foundations:acyclic-resolution`
(the `Hⁿ`, `n ≥ 0` statement) and, for **finite** `G`, the complete-resolution /
Tate variant (`Ĥⁿ`, all `n ∈ ℤ`) via `CompleteAcyclicResolution`.

## The acyclic-resolution object

The blueprint hypothesis is an honest datum, not a proposition: a cochain complex
`Y : CochainComplex (Rep k G) ℕ` together with an augmentation `A → Y⁰` such that
the augmented complex `0 → A → Y⁰ → Y¹ → ⋯` is exact, and each term `Yᵐ` is
cohomologically acyclic for `G` in positive degrees. We record this as the
structure `CFT.Foundations.AcyclicResolution`; per the faithfulness policy this is
a real auxiliary structure, not a `True`-valued placeholder.

## Reuse

* invariants functor `(Y•)ᴳ`: `Rep.invariantsFunctor k G : Rep k G ⥤ ModuleCat k`
  (additive), applied termwise via `Functor.mapHomologicalComplex`.
* exactness of the complex: `HomologicalComplex.ExactAt`.
* `H⁰(G, -) ≅ (-)ᴳ`: `groupCohomology.H0Iso`.

## Proof strategy (deferred to `foundations-8-1-1`)

Break the resolution into short exact sequences `0 → Kᵐ⁻¹ → Yᵐ⁻¹ → Kᵐ → 0`
(`K⁰ = A`) and run the dimension-shift via the long exact sequence
(`foundations:les`, `CFT/Foundations/LongExactSequence.lean`) using acyclicity of
the `Yᵐ`:
`δ : H¹(G, Kⁿ⁻¹) ≅ H²(G, Kⁿ⁻²) ≅ ⋯ ≅ Hⁿ(G, A)`, while `H¹(G, Yⁿ⁻¹) = 0` forces
`H¹(G, Kⁿ⁻¹) = coker((Yⁿ⁻¹)ᴳ → (Kⁿ)ᴳ) = Hⁿ((Y•)ᴳ)`.
-/

open CategoryTheory ShortComplex CategoryTheory.Limits

namespace CFT.Foundations

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- A resolution of a `G`-module `A` by acyclic `G`-modules, i.e. the datum of an
exact augmented cochain complex `0 → A → Y⁰ → Y¹ → ⋯` in which every term `Yᵐ`
has vanishing higher `G`-cohomology.

Fields:
* `Y` — the cochain complex `Y⁰ → Y¹ → ⋯` (degree `m` is `Yᵐ`).
* `aug` — the augmentation `A → Y⁰`.
* `aug_comp` — `A → Y⁰ → Y¹` is zero, so `aug` and `d⁰` form a short complex.
* `aug_mono` — `A → Y⁰` is injective (exactness of `0 → A → Y⁰`).
* `exact_zero` — exactness at `Y⁰`: `im(A → Y⁰) = ker(Y⁰ → Y¹)`.
* `exact_succ` — exactness of `Y` at every positive degree `m + 1`.
* `acyclic` — each `Yᵐ` is acyclic: `Hⁿ⁺¹(G, Yᵐ) = 0` for all `n`. -/
-- blueprint.tex foundations:acyclic-resolution: the acyclic-resolution datum
structure AcyclicResolution (A : Rep k G) where
  /-- The cochain complex `Y⁰ → Y¹ → ⋯` of the resolution. -/
  Y : CochainComplex (Rep k G) ℕ
  /-- The augmentation `A → Y⁰`. -/
  aug : A ⟶ Y.X 0
  /-- The composite `A → Y⁰ → Y¹` vanishes. -/
  aug_comp : aug ≫ Y.d 0 1 = 0
  /-- The augmentation `A → Y⁰` is a monomorphism (exactness of `0 → A → Y⁰`). -/
  aug_mono : Mono aug
  /-- Exactness of the augmented complex at `Y⁰`. -/
  exact_zero : (ShortComplex.mk aug (Y.d 0 1) aug_comp).Exact
  /-- Exactness of the resolution at each positive degree `m + 1`. -/
  exact_succ : ∀ m : ℕ, Y.ExactAt (m + 1)
  /-- Each term `Yᵐ` is `G`-acyclic: `Hⁿ⁺¹(G, Yᵐ) = 0` for all `n`. -/
  acyclic : ∀ (m n : ℕ), IsZero (groupCohomology (Y.X m) (n + 1))

open groupCohomology in
/-- **Reusable forward two-stage snake `δ` primitive (cochain representatives).**

For a short exact sequence `X : 0 → X₁ → X₂ → X₃ → 0` of `G`-modules and a second
short exact sequence `0 → Y₁ →f2 Y₂ →g2 X₁ → 0` whose right-hand term is *the*
`X₁` of the first (so the two `groupCohomology.δ` connecting maps compose
definitionally, with no transport), the iterated snake
`δ_X n (n+1) ≫ δ_Y (n+1) (n+2)` is computed on an `n`-cocycle representative `[z]`
by a two-stage cochain zig-zag: lift `z` through `X.g` to `y`, invert `X.f` to get
a first-stage `(n+1)`-cocycle `x` for `X₁`; lift `x` through `g2` to `y'` and
invert `f2` to get the second-stage `(n+2)`-cocycle `w` for `Y₁`.  The composite
then sends `[z]` to `[w]`.

This packages the otherwise-duplicated two-stage `groupCohomology.δ_apply`
computation: `groupCohomology.δ hX = (map_cochainsFunctor_shortExact hX).δ`, which
exposes a `δ_eq`/`δ_apply` at the cochain level, so the composite is obtained by
two applications of `exists_δ_cochain_repr`.  Both callers of the forward interior
snake identity (`forwardInteriorSnakeIdentity` and the degree-1 sibling
`les_δ_one_comp_augSeamδIso_inv_interiorH1CokerIso`) instantiate this with their
seam SES for the second sequence (whose `X₃` is definitionally the `X₁` of the
interior/seam SES), and can then transport through the seam `δ`-isos and
`les_delta_comp_h1CokerIso_hom` to land on `seamZigZag` / `seamZigZagOne`. -/
-- blueprint.tex foundations:acyclic-resolution (forward two-stage snake δ primitive)
theorem δ_δ_cochain_repr {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    {Y₁ Y₂ : Rep k G} {f2 : Y₁ ⟶ Y₂} {g2 : Y₂ ⟶ X.X₁} {w2 : f2 ≫ g2 = 0}
    (hY : (ShortComplex.mk f2 g2 w2).ShortExact) {n : ℕ}
    (z : (Fin n → G) → X.X₃)
    (hz : inhomogeneousCochains.d X.X₃ n z = 0) :
    ∃ (y : (Fin n → G) → X.X₂) (x : (Fin (n + 1) → G) → X.X₁)
      (_hy : X.g.hom ∘ y = z)
      (_hx : X.f.hom ∘ x = (inhomogeneousCochains X.X₂).d n (n + 1) y)
      (y' : (Fin (n + 1) → G) → Y₂)
      (w : (Fin (n + 2) → G) → Y₁)
      (_hy' : g2.hom ∘ y' = x)
      (hw : f2.hom ∘ w = (inhomogeneousCochains Y₂).d (n + 1) (n + 2) y'),
      groupCohomology.δ hY (n + 1) (n + 2) rfl
          (groupCohomology.δ hX n (n + 1) rfl
            (groupCohomology.π X.X₃ n (groupCohomology.cocyclesMk z hz)))
        = groupCohomology.π Y₁ (n + 2) (groupCohomology.cocyclesMkOfCompEqD hY hw) := by
  classical
  obtain ⟨y, x, hy, hx, step1⟩ := exists_δ_cochain_repr hX z hz
  -- `x` is a cocycle for `X₁` (this is exactly the cocycle witness inside
  -- `cocyclesMkOfCompEqD hX hx`): `f ∘ x = d y` forces `d x = 0` by mono of `f`.
  have hz2 : inhomogeneousCochains.d X.X₁ (n + 1) x = 0 := by
    rw [← inhomogeneousCochains.d_def]
    have hinj : Function.Injective X.f.hom := (Rep.mono_iff_injective _).1 hX.mono_f
    have hFdx : X.f.hom ∘ (inhomogeneousCochains X.X₁).d (n + 1) (n + 2) x = 0 := by
      rw [← d_comp_cochain X.f x, hx]
      have hcd := congr($((inhomogeneousCochains X.X₂).d_comp_d n (n + 1) (n + 2)) y)
      rw [ModuleCat.comp_apply] at hcd
      simpa [CochainComplex.of.d, inhomogeneousCochains.d_def] using hcd
    have h0 : X.f.hom ∘ (inhomogeneousCochains X.X₁).d (n + 1) (n + 2) x
        = X.f.hom ∘ (0 : (Fin (n + 2) → G) → X.X₁) := by
      rw [hFdx]; funext idx; simp
    exact hinj.comp_left h0
  obtain ⟨y', w, hy', hw, step2⟩ := exists_δ_cochain_repr hY (n := n + 1) x hz2
  refine ⟨y, x, hy, hx, y', w, hy', hw, ?_⟩
  rw [step1]
  -- `cocyclesMkOfCompEqD hX hx` is definitionally `cocyclesMk x hz2` (proof
  -- irrelevance), so the first-stage class is exactly the second-stage input.
  exact step2

namespace AcyclicResolution

variable {A : Rep k G} (R : AcyclicResolution A)

/-- The complex of `G`-invariants `(Y•)ᴳ` of the resolution, obtained by applying
the (additive) invariants functor `Rep.invariantsFunctor k G` termwise. Its `n`-th
cohomology is the right-hand side `Hⁿ((Y•)ᴳ)` of `foundations:acyclic-resolution`.
-/
-- blueprint.tex foundations:acyclic-resolution: the fixed-point complex `(Y•)ᴳ`
noncomputable def fixedPoints : CochainComplex (ModuleCat k) ℕ :=
  ((Rep.invariantsFunctor k G).mapHomologicalComplex (ComplexShape.up ℕ)).obj R.Y

/-!
### The comparison bicomplex `Hom_G(P•, Y•)`

With `P• = Rep.barComplex k G` the bar projective resolution of the trivial
module and `Y•` the resolution complex, the comparison between
`Hⁿ(G, A)` and `Hⁿ((Y•)ᴳ)` runs through the total complex of the double complex
`D^{p,q} = Hom_{Rep k G}(P_p, Y^q)`.  This section constructs that double complex
and its total complex; the augmentation edge maps and their quasi-iso properties
are handled in the sibling machinery children.
-/

-- The `TensorSigns (ComplexShape.up ℕ)` instance (sign convention `ε' = n ↦ (-1)^n`,
-- yielding the generic `TotalComplexShape (up ℕ) (up ℕ) (up ℕ)` used to form total
-- complexes of `(up ℕ, up ℕ)`-bicomplexes) lives in
-- `CFT.Foundations.TotalComplexAssembly` and is imported transitively via
-- `CFT.Foundations.TotalComplexQuasiIso`.

/-- The comparison bicomplex `D^{p,q} = Hom_{Rep k G}(P_p, Y^q)` where
`P• = Rep.barComplex k G` is the bar (projective) resolution of the trivial
module and `Y^q = R.Y.X q`.

Built from `Functor.mapBifunctorHomologicalComplex` applied to the bifunctor
`F = (linearYoneda k (Rep k G)).flip : (Rep k G)ᵒᵖ ⥤ Rep k G ⥤ ModuleCat k`
(so `(F.obj (op P)).obj Y = Hom_{Rep}(P, Y)`), the complex `(Rep.barComplex k G).op`
in `(Rep k G)ᵒᵖ`, and `R.Y`.

Orientation: the first (outer) index `i₁ = p` is the resolution/`barComplex`
degree and the second (inner) index `i₂ = q` is the `Y`-degree, so
`(comparisonBicomplex.X p).X q = Hom_G(P_p, Y^q)`.  Downstream edge maps must
respect this `(p, q)` orientation. -/
-- blueprint.tex foundations:acyclic-resolution: comparison bicomplex Hom_G(P_p, Y^q)
noncomputable def comparisonBicomplex :
    HomologicalComplex₂ (ModuleCat k) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  ((((linearYoneda k (Rep k G)).flip).mapBifunctorHomologicalComplex
      (ComplexShape.up ℕ) (ComplexShape.up ℕ)).obj (Rep.barComplex k G).op).obj R.Y

instance : (R.comparisonBicomplex).HasTotal (ComplexShape.up ℕ) :=
  fun _ => inferInstance

/-- The total complex of the comparison bicomplex `Hom_G(P•, Y•)`. -/
-- blueprint.tex foundations:acyclic-resolution: total complex of Hom_G(P_p, Y^q)
noncomputable def comparisonTotal : CochainComplex (ModuleCat k) ℕ :=
  R.comparisonBicomplex.total (ComplexShape.up ℕ)

/-!
### The augmentation edge chain maps

The comparison isomorphism `Hⁿ(G, A) ≅ Hⁿ((Y•)ᴳ)` is realised as a roof through
the total complex `R.comparisonTotal` of `D^{p,q} = Hom_G(P_p, Y^q)`, using the two
augmentation edge chain maps:
* `R.cochainsToTotal : cochains(A) ⟶ Tot D`, the `q`-direction edge induced by the
  augmentation `R.aug : A → Y⁰`.  Under
  `groupCohomology.inhomogeneousCochainsIso`, `cochains(A) ≅ Hom_G(P•, A)`, and
  post-composition with `R.aug` lands `Hom_G(P_n, A)` in the `q = 0` column
  `D^{n,0} = Hom_G(P_n, Y⁰)`, then into the total complex via `ιTotal`.
* `R.fixedPointsToTotal : (Y•)ᴳ ⟶ Tot D`, the `p`-direction edge induced by the bar
  augmentation `P₀ → k`.  An invariant `w ∈ (Y^q)ᴳ` is the value at `1` of the
  `G`-hom `k → Y^q`; pre-composing with the bar augmentation `ε₀ : P₀ → k` lands it
  in the `p = 0` row `D^{0,q} = Hom_G(P₀, Y^q)`, then into the total complex.

The chain-map (naturality) obligations are deferred to proof children; the maps
themselves are genuine data.
-/

set_option backward.isDefEq.respectTransparency false in
/-- The `q`-direction augmentation edge chain map `cochains(A) ⟶ Tot D`.

In degree `n` it is the composite
`cochains(A)ₙ ≅ Hom_G(P_n, A) --(aug∘-)--> Hom_G(P_n, Y⁰) = D^{n,0} --ιTotal--> (Tot D)ₙ`,
where the first isomorphism is `groupCohomology.inhomogeneousCochainsIso`
(GroupCohomology/Basic.lean:149) and the middle map is post-composition with
`R.aug`, i.e. the functoriality of `linearYoneda` in its representation argument. -/
-- blueprint.tex foundations:acyclic-resolution: q-direction augmentation edge Hom_G(P•, aug)
noncomputable def cochainsToTotal :
    (groupCohomology.cochainsFunctor k G).obj A ⟶ R.comparisonTotal where
  f n := (groupCohomology.inhomogeneousCochainsIso A).hom.f n ≫
    ((linearYoneda k (Rep k G)).map R.aug).app (Opposite.op ((Rep.barComplex k G).X n)) ≫
    R.comparisonBicomplex.ιTotal (ComplexShape.up ℕ) n 0 n (by simp)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    -- Rewrite the RHS using that `inhomogeneousCochainsIso` is a chain map.
    have hcomm2 : (groupCohomology.inhomogeneousCochains A).d i (i + 1) ≫
        (groupCohomology.inhomogeneousCochainsIso A).hom.f (i + 1) =
        (groupCohomology.inhomogeneousCochainsIso A).hom.f i ≫
          ((Rep.barComplex k G).linearYonedaObj k A).d i (i + 1) :=
      ((groupCohomology.inhomogeneousCochainsIso A).hom.comm i (i + 1)).symm
    -- Work with `inhomogeneousCochains A` as the source (defeq to `cochainsFunctor.obj A`),
    -- which keeps every type synced so `rw` can operate.
    have key : ((groupCohomology.inhomogeneousCochainsIso A).hom.f i ≫
          ((linearYoneda k (Rep k G)).map R.aug).app (Opposite.op ((Rep.barComplex k G).X i)) ≫
            R.comparisonBicomplex.ιTotal (ComplexShape.up ℕ) i 0 i (by simp)) ≫
        R.comparisonTotal.d i (i + 1) =
        (groupCohomology.inhomogeneousCochains A).d i (i + 1) ≫
          (groupCohomology.inhomogeneousCochainsIso A).hom.f (i + 1) ≫
            ((linearYoneda k (Rep k G)).map R.aug).app
                (Opposite.op ((Rep.barComplex k G).X (i + 1))) ≫
              R.comparisonBicomplex.ιTotal (ComplexShape.up ℕ) (i + 1) 0 (i + 1) (by simp) := by
      -- The `q = 0` column edge is a chain map: horizontal (`D₁`) part is the bar
      -- differential's naturality; vertical (`D₂`) part vanishes because `aug ≫ d⁰ = 0`.
      have natEq : ((linearYoneda k (Rep k G)).map R.aug).app
            (Opposite.op ((Rep.barComplex k G).X i)) ≫
            (R.comparisonBicomplex.d i (i + 1)).f 0 =
          ((Rep.barComplex k G).linearYonedaObj k A).d i (i + 1) ≫
            ((linearYoneda k (Rep k G)).map R.aug).app
              (Opposite.op ((Rep.barComplex k G).X (i + 1))) := by
        dsimp only [comparisonBicomplex]
        rw [Functor.mapBifunctorHomologicalComplex_obj_obj_d_f, Functor.flip_map_app]
        exact (((linearYoneda k (Rep k G)).map R.aug).naturality _).symm
      have vanish : ((linearYoneda k (Rep k G)).map R.aug).app
            (Opposite.op ((Rep.barComplex k G).X i)) ≫
            (R.comparisonBicomplex.X i).d 0 1 = 0 := by
        dsimp only [comparisonBicomplex]
        rw [Functor.mapBifunctorHomologicalComplex_obj_obj_X_d, Functor.flip_obj_map]
        erw [← NatTrans.comp_app, ← Functor.map_comp, R.aug_comp, Functor.map_zero]
        rfl
      dsimp only [comparisonTotal]
      simp only [HomologicalComplex₂.total_d]
      rw [Preadditive.comp_add,
        Category.assoc, Category.assoc, HomologicalComplex₂.ι_D₁,
        Category.assoc, Category.assoc, HomologicalComplex₂.ι_D₂,
        R.comparisonBicomplex.d₁_eq (ComplexShape.up ℕ)
            (show (ComplexShape.up ℕ).Rel i (i + 1) by simp) 0 (i + 1) (by simp),
        R.comparisonBicomplex.d₂_eq (ComplexShape.up ℕ) i
            (show (ComplexShape.up ℕ).Rel 0 1 by simp) (i + 1) (by simp)]
      have hε1 : (ComplexShape.up ℕ).ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (i, 0) = 1 := rfl
      rw [hε1, one_smul]
      simp only [Linear.comp_units_smul, reassoc_of% vanish, zero_comp, smul_zero, comp_zero,
        add_zero, reassoc_of% natEq, reassoc_of% hcomm2]
    exact key -- proof: foundations-8-3-4-1-3-3-1-2-3-1-1-1-1-2-1

/-- The bar augmentation `ε₀ : P₀ → k` of the trivial representation, i.e. the
degree-`0` component of the bar resolution's augmentation
`(Rep.barResolution k G).π`. -/
-- blueprint.tex foundations:acyclic-resolution: bar augmentation P₀ → k
noncomputable def barAug : (Rep.barComplex k G).X 0 ⟶ Rep.trivial k G k :=
  (Rep.barResolution k G).π.f 0

/-- The `G`-hom `k → Y^q`, `r ↦ r • w.1`, associated to an invariant
`w ∈ (Y^q)ᴳ`. -/
noncomputable def invariantToTrivialHom (q : ℕ)
    (w : (Rep.invariantsFunctor k G).obj (R.Y.X q)) :
    Rep.trivial k G k ⟶ R.Y.X q :=
  Rep.ofHom ⟨LinearMap.toSpanSingleton k (R.Y.X q) w.1, fun g => by
    ext
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
      map_smul, Representation.trivial_apply, w.2 g]⟩

set_option backward.isDefEq.respectTransparency false in
/-- The component `(Y^q)ᴳ ⟶ Hom_G(P₀, Y^q) = D^{0,q}` of the `p`-direction edge:
an invariant `w` gives the `G`-hom `k → Y^q`, `r ↦ r • w`, pre-composed with the bar
augmentation `barAug : P₀ → k`. -/
-- blueprint.tex foundations:acyclic-resolution: invariant ↦ Hom_G(P₀, Y^q) via bar aug
noncomputable def fixedPointsToRow (q : ℕ) :
    (Rep.invariantsFunctor k G).obj (R.Y.X q) ⟶
      (R.comparisonBicomplex.X 0).X q :=
  ModuleCat.ofHom
    { toFun := fun w => barAug ≫ R.invariantToTrivialHom q w
      map_add' := fun w w' => by
        have : R.invariantToTrivialHom q (w + w')
            = R.invariantToTrivialHom q w + R.invariantToTrivialHom q w' := by
          apply Rep.hom_ext
          ext
          simp [invariantToTrivialHom, Rep.add_hom, LinearMap.toSpanSingleton_apply, smul_add]
        rw [this, Preadditive.comp_add]
      map_smul' := fun c w => by
        have : R.invariantToTrivialHom q (c • w) = c • R.invariantToTrivialHom q w := by
          apply Rep.hom_ext
          ext
          simp [invariantToTrivialHom, Rep.smul_hom, LinearMap.toSpanSingleton_apply,
            smul_comm]
        simp only [this, Linear.comp_smul, RingHom.id_apply] }

set_option backward.isDefEq.respectTransparency false in
/-- The `p`-direction augmentation edge chain map `(Y•)ᴳ ⟶ Tot D`.

In degree `q` it is `(Y^q)ᴳ --fixedPointsToRow--> D^{0,q} --ιTotal--> (Tot D)_q`. -/
-- blueprint.tex foundations:acyclic-resolution: p-direction augmentation edge (bar aug)
noncomputable def fixedPointsToTotal :
    R.fixedPoints ⟶ R.comparisonTotal where
  f q := R.fixedPointsToRow q ≫
    R.comparisonBicomplex.ιTotal (ComplexShape.up ℕ) 0 q q (by simp)
  comm' i j hij := by
    have rel : i + 1 = j := hij
    -- The bar augmentation kills the image of the incoming `p`-differential:
    -- `d₁ ≫ ε₀ = 0` from the chain-map property of `(barResolution).π` into `single₀`.
    have key : (Rep.barComplex k G).d 1 0 ≫ barAug = 0 := by
      have h := (Rep.barResolution k G).π.comm 1 0
      simp only [Limits.comp_zero, HomologicalComplex.single_obj_d] at h
      exact h.symm
    -- Core identity on the invariants: the vertical (`q`-)differential of the `p = 0`
    -- row matches the invariants differential.
    have hcore : ∀ w : (Rep.invariantsFunctor k G).obj (R.Y.X i),
        R.invariantToTrivialHom i w ≫ R.Y.d i j
          = R.invariantToTrivialHom j ((Rep.invariantsFunctor k G).map (R.Y.d i j) w) := by
      intro w
      apply Rep.hom_ext
      ext
      simp [invariantToTrivialHom, LinearMap.toSpanSingleton_apply]
      rfl
    -- Horizontal (`p`-)contribution vanishes on the `p = 0` row.
    have hhor : R.fixedPointsToRow i ≫ (R.comparisonBicomplex.d 0 1).f i = 0 := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun w => ?_
      simp only [comparisonBicomplex, Functor.mapBifunctorHomologicalComplex_obj_obj_d_f,
        Functor.flip_map_app, linearYoneda_obj_map, HomologicalComplex.op_d,
        ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        ModuleCat.hom_zero, LinearMap.zero_apply]
      change (Rep.barComplex k G).d 1 0 ≫ (barAug ≫ R.invariantToTrivialHom i w) = 0
      rw [← Category.assoc, key, Limits.zero_comp]
    -- Vertical contribution matches the invariants differential.
    have hvert : R.fixedPointsToRow i ≫ (R.comparisonBicomplex.X 0).d i j
        = R.fixedPoints.d i j ≫ R.fixedPointsToRow j := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun w => ?_
      simp only [comparisonBicomplex, Functor.mapBifunctorHomologicalComplex_obj_obj_X_d,
        Functor.flip_obj_map, linearYoneda_map_app, fixedPoints,
        Functor.mapHomologicalComplex_obj_d, ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.hom_ofHom]
      change (barAug ≫ R.invariantToTrivialHom i w) ≫ R.Y.d i j
        = barAug ≫ R.invariantToTrivialHom j ((Rep.invariantsFunctor k G).map (R.Y.d i j) w)
      rw [Category.assoc, hcore w]
    -- `D₁` part vanishes; `D₂` part matches the invariants differential.
    have hε1 : ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (0, i) = 1 := rfl
    have hε2 : ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (0, i) = 1 := ComplexShape.ε_zero _
    have hD1 : (R.fixedPointsToRow i ≫
        R.comparisonBicomplex.ιTotal (ComplexShape.up ℕ) 0 i i (by simp)) ≫
          R.comparisonBicomplex.D₁ (ComplexShape.up ℕ) i j = 0 := by
      rw [Category.assoc, HomologicalComplex₂.ι_D₁,
        R.comparisonBicomplex.d₁_eq (c₁₂ := ComplexShape.up ℕ) (i₁ := 0) (i₁' := 1)
          (by decide) i j (by change (1 : ℕ) + i = j; omega), hε1, one_smul]
      conv_lhs => rw [← Category.assoc]
      rw [hhor, Limits.zero_comp]
    have hD2 : (R.fixedPointsToRow i ≫
        R.comparisonBicomplex.ιTotal (ComplexShape.up ℕ) 0 i i (by simp)) ≫
          R.comparisonBicomplex.D₂ (ComplexShape.up ℕ) i j =
        R.fixedPoints.d i j ≫ R.fixedPointsToRow j ≫
          R.comparisonBicomplex.ιTotal (ComplexShape.up ℕ) 0 j j (by simp) := by
      rw [Category.assoc, HomologicalComplex₂.ι_D₂,
        R.comparisonBicomplex.d₂_eq (c₁₂ := ComplexShape.up ℕ) 0 (i₂ := i) (i₂' := j)
          hij j (by change (0 : ℕ) + j = j; omega), hε2, one_smul]
      conv_lhs => rw [← Category.assoc]
      rw [hvert, Category.assoc]
    -- Assemble: total differential is `D₁ + D₂`.
    have hcomb : (R.fixedPointsToRow i ≫
        R.comparisonBicomplex.ιTotal (ComplexShape.up ℕ) 0 i i (by simp)) ≫
        (R.comparisonBicomplex.D₁ (ComplexShape.up ℕ) i j +
          R.comparisonBicomplex.D₂ (ComplexShape.up ℕ) i j) =
        R.fixedPoints.d i j ≫ R.fixedPointsToRow j ≫
          R.comparisonBicomplex.ιTotal (ComplexShape.up ℕ) 0 j j (by simp) := by
      conv_lhs => rw [Preadditive.comp_add]
      rw [hD1, hD2, zero_add]
    dsimp only [comparisonTotal]
    rw [HomologicalComplex₂.total_d]
    exact hcomb

/-- The per-`q` column augmentation chain map feeding the reusable infra lemma
`TotalComplexQuasiIso.quasiIso_of_columns_resolution`.

Source is the single-supported complex `(single 0).obj (Y^q)ᴳ`; target is the
`q`-th column `column R.comparisonBicomplex q`, i.e. the cochain complex
`p ↦ Hom_G(P_p, Y^q)` in the outer (`p`) direction.  The degree-`0` component is
`R.fixedPointsToRow q` (bar augmentation `barAug` post-composed with
`invariantToTrivialHom`); all other components are zero (single₀ source).  The
chain-map condition reduces to `fixedPointsToRow q ≫ (comparisonBicomplex.d 0 1).f q
= 0`, which holds because the bar augmentation kills the image of the incoming
`p`-differential (`d₁ ≫ ε₀ = 0`, the `key` step of `fixedPointsToTotal`). -/
-- blueprint.tex foundations:acyclic-resolution: per-q p-direction column augmentation edge
noncomputable def fixedPointsAugCol (q : ℕ) :
    (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj
        ((Rep.invariantsFunctor k G).obj (R.Y.X q))
      ⟶ CFT.Foundations.TotalComplexQuasiIso.column R.comparisonBicomplex q :=
  HomologicalComplex.mkHomFromSingle (R.fixedPointsToRow q) <| by
    intro l hl
    have hl1 : l = 1 := by have := hl; simp only [ComplexShape.up_Rel] at this; omega
    subst hl1
    have key : (Rep.barComplex k G).d 1 0 ≫ barAug = 0 := by
      have h := (Rep.barResolution k G).π.comm 1 0
      simp only [Limits.comp_zero, HomologicalComplex.single_obj_d] at h
      exact h.symm
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun w => ?_
    change ((R.fixedPointsToRow q) ≫
        (R.comparisonBicomplex.d 0 1).f q) w = _
    simp only [comparisonBicomplex, 
      
      ]
    change (Rep.barComplex k G).d 1 0 ≫ (barAug ≫ R.invariantToTrivialHom q w) = 0
    rw [← Category.assoc, key, Limits.zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The degree-`0` (`haug`) compatibility of `fixedPointsAugCol`: its `f 0`
component, twisted by the single-object identification, is `R.fixedPointsToRow q`.
This is exactly the `haug` hypothesis of
`TotalComplexQuasiIso.quasiIso_of_columns_resolution`. -/
-- blueprint.tex foundations:acyclic-resolution: haug compatibility of fixedPointsAugCol
@[simp] lemma fixedPointsAugCol_f_zero (q : ℕ) :
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0
        ((Rep.invariantsFunctor k G).obj (R.Y.X q))).inv ≫
        (R.fixedPointsAugCol q).f 0 = R.fixedPointsToRow q := by
  rw [fixedPointsAugCol, HomologicalComplex.mkHomFromSingle_f]
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **Degree-`0` quasi-iso of the column augmentation.** The augmentation
`R.fixedPointsAugCol q` induces an isomorphism on degree-`0` homology.

Degree `0` is the seam where the column homology `H⁰(Hom_G(P•, Y^q))` is
identified with the invariants `(Y^q)ᴳ` via the group-cohomology `H⁰`
(`groupCohomology.H0Iso`), and the source `single₀ ((Y^q)ᴳ)` already sits at
`(Y^q)ᴳ`; the content is that the augmentation `fixedPointsToRow q` (bar
augmentation composed with `invariantToTrivialHom`) realises exactly this
identification.  This is the one degree not covered by the acyclicity vanishing
used in `fixedPointsAugCol_quasiIso`. -/
-- blueprint.tex foundations:acyclic-resolution: the bar augmentation `ε₀` sends the
-- degree-0 free generator `single default (single 1 1)` to `1 ∈ k`.
lemma barAug_apply :
    (barAug (k := k) (G := G)).hom
        (Finsupp.single (default : Fin 0 → G) (MonoidAlgebra.single (1 : G) (1 : k))) = (1 : k) :=
          by
  -- `barAug = (barResolution k G).π.f 0`; its value on the degree-0 bar generator is `1`,
  -- proved (as the monoidal linearization-blob computation) in `ShapiroGlue`.
  rw [barAug]
  exact CFT.Foundations.barResolution_augmentation_single (default : Fin 0 → G)

-- blueprint.tex foundations:acyclic-resolution: the augmentation `fixedPointsToRow q`
-- realises, at the cochain level, the H⁰ ≅ invariants identification of Y^q.
lemma fixedPointsToRow_comp_inhomIso (q : ℕ) :
    R.fixedPointsToRow q ≫ (groupCohomology.inhomogeneousCochainsIso (R.Y.X q)).inv.f 0 ≫
        (groupCohomology.cochainsIso₀ (R.Y.X q)).hom
      = ModuleCat.ofHom (R.Y.X q).ρ.invariants.subtype := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun w => ?_
  -- unfold the three maps on the element `w`
  have hrow : (R.fixedPointsToRow q).hom w = barAug ≫ R.invariantToTrivialHom q w := rfl
  have hinv : ((groupCohomology.inhomogeneousCochainsIso (R.Y.X q)).inv.f 0).hom
        (barAug ≫ R.invariantToTrivialHom q w)
      = fun (_ : Fin 0 → G) => (barAug ≫ R.invariantToTrivialHom q w).hom
          (Finsupp.single (default : Fin 0 → G) (MonoidAlgebra.single (1 : G) (1 : k))) := by
    funext i
    rw [Subsingleton.elim i (default : Fin 0 → G)]
    rfl
  change (groupCohomology.cochainsIso₀ (R.Y.X q)).hom.hom
      (((groupCohomology.inhomogeneousCochainsIso (R.Y.X q)).inv.f 0).hom
        ((R.fixedPointsToRow q).hom w)) = ((R.Y.X q).ρ.invariants.subtype w)
  rw [hrow, hinv]
  change (R.invariantToTrivialHom q w).hom (barAug.hom
      (Finsupp.single (default : Fin 0 → G) (MonoidAlgebra.single (1 : G) (1 : k))))
      = ((R.Y.X q).ρ.invariants.subtype w)
  rw [barAug_apply]
  change LinearMap.toSpanSingleton k (R.Y.X q) w.1 (1 : k) = ((R.Y.X q).ρ.invariants.subtype w)
  rw [LinearMap.toSpanSingleton_apply, one_smul]
  rfl

set_option backward.isDefEq.respectTransparency false in
-- blueprint.tex foundations:acyclic-resolution: degree-0 homology of the column augmentation
theorem fixedPointsAugCol_quasiIsoAt_zero (q : ℕ) :
    QuasiIsoAt (R.fixedPointsAugCol q) 0 := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  -- Retype the column augmentation with codomain `(barComplex).linearYonedaObj` (defeq
  -- to `column`), so all downstream homology/cycles maps are in the bar-resolution
  -- form matched by the H⁰ glue lemma `barResolution_homologyπ_comp_...`.
  let ψ : (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj
        (ModuleCat.of k ↥(R.Y.X q).ρ.invariants) ⟶
      (Rep.barComplex k G).linearYonedaObj k (R.Y.X q) := R.fixedPointsAugCol q
  have hf0 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0
        (ModuleCat.of k ↥(R.Y.X q).ρ.invariants)).inv ≫ ψ.f 0 = R.fixedPointsToRow q :=
    R.fixedPointsAugCol_f_zero q
  -- `ec` is the bar-resolution comparison iso.
  let ec : ((Rep.barComplex k G).linearYonedaObj k (R.Y.X q)).homology 0 ≅
      groupCohomology (R.Y.X q) 0 :=
    (groupCohomologyIso (R.Y.X q) 0 (Rep.barResolution k G)).symm
  -- The degree-0 seam identity, obtained by cancelling the epi `homologyπ` of the
  -- source single complex and the mono `shortComplexH0.f`, then reducing to
  -- `fixedPointsToRow_comp_inhomIso` via the bar-resolution H⁰ glue lemma.
  have key : HomologicalComplex.homologyMap ψ 0 ≫
        ec.hom ≫ (groupCohomology.H0Iso (R.Y.X q)).hom
      = (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0
          (ModuleCat.of k ↥(R.Y.X q).ρ.invariants)).hom := by
    have glue : ((Rep.barComplex k G).linearYonedaObj k (R.Y.X q)).homologyπ 0 ≫
          ec.hom ≫ (groupCohomology.H0Iso (R.Y.X q)).hom
        = HomologicalComplex.cyclesMap
              (groupCohomology.inhomogeneousCochainsIso (R.Y.X q)).inv 0 ≫
            (groupCohomology.cocyclesIso₀ (R.Y.X q)).hom :=
      barResolution_homologyπ_comp_groupCohomologyIso_inv_H0Iso (R.Y.X q)
    refine (cancel_epi (((HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj
        (ModuleCat.of k ↥(R.Y.X q).ρ.invariants)).homologyπ 0)).1 ?_
    rw [HomologicalComplex.homologyπ_naturality_assoc, glue]
    simp only [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
    -- G1cyc : cyclesMap ψ 0 ≫ cyclesMap inhomIso.inv 0 ≫ cocyclesIso₀.hom
    --   = singleObjCyclesSelfIso.hom
    -- `hci` restates `cocyclesIso₀_inv_comp_iCocycles` with the honest subtype (domain
    -- `ModuleCat.of k invariants`), avoiding the `shortComplexH0.X₁` projection gap.
    have hci : (groupCohomology.cocyclesIso₀ (R.Y.X q)).inv ≫
          groupCohomology.iCocycles (R.Y.X q) 0
        = ModuleCat.ofHom (R.Y.X q).ρ.invariants.subtype ≫
            (groupCohomology.cochainsIso₀ (R.Y.X q)).inv :=
      groupCohomology.cocyclesIso₀_inv_comp_iCocycles (R.Y.X q)
    refine (cancel_epi (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0
        (ModuleCat.of k ↥(R.Y.X q).ρ.invariants)).inv).1 ?_
    rw [Iso.inv_hom_id, ← Category.assoc, ← Category.assoc, ← Iso.eq_comp_inv, Category.id_comp]
    refine (cancel_mono (groupCohomology.iCocycles (R.Y.X q) 0)).1 ?_
    rw [Category.assoc, Category.assoc, hci]
    rw [HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i_assoc,
      HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc, reassoc_of% hf0]
    rw [Iso.eq_comp_inv, Category.assoc]
    exact R.fixedPointsToRow_comp_inhomIso q
  -- Conclude: `homologyMap ≫ (iso) = (iso)`, so `homologyMap` is an isomorphism.
  have hfg : IsIso (HomologicalComplex.homologyMap ψ 0 ≫
      ec.hom ≫ (groupCohomology.H0Iso (R.Y.X q)).hom) := by
    rw [key]; infer_instance
  exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap ψ 0)
    (ec.hom ≫ (groupCohomology.H0Iso (R.Y.X q)).hom)

/-- **The column augmentation is a quasi-iso** (per-`q` input to the reusable
infra lemma `TotalComplexQuasiIso.quasiIso_of_columns_resolution`).

The column `column R.comparisonBicomplex q` is *defeq* to
`(Rep.barComplex k G).linearYonedaObj k (Y^q)`, whose cohomology computes group
cohomology `H•(G, Y^q)` (`groupCohomology.groupCohomologyIso` for the bar
resolution).  Hence:
* in positive degree `n + 1`, the target column homology is
  `groupCohomology (Y^q) (n+1) = 0` by `R.acyclic q n`, so — the source
  `single₀` being exact away from degree `0` — the augmentation is a quasi-iso
  there (`quasiIsoAt_iff_exactAt`);
* in degree `0` it is the seam identification `H⁰ ≅ (Y^q)ᴳ`
  (`fixedPointsAugCol_quasiIsoAt_zero`). -/
-- blueprint.tex foundations:acyclic-resolution: column Hom_G(P•,Y^q) is a resolution
-- of (Y^q)ᴳ (uses R.acyclic)
instance fixedPointsAugCol_quasiIso (q : ℕ) : QuasiIso (R.fixedPointsAugCol q) := by
  rw [_root_.quasiIso_iff]
  intro i
  match i with
  | 0 => exact R.fixedPointsAugCol_quasiIsoAt_zero q
  | (n + 1) =>
    have hK : ((HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj
        ((Rep.invariantsFunctor k G).obj (R.Y.X q))).ExactAt (n + 1) :=
      HomologicalComplex.exactAt_single_obj _ _ _ _ (by simp)
    rw [quasiIsoAt_iff_exactAt _ _ hK, HomologicalComplex.exactAt_iff_isZero_homology]
    -- `column R.comparisonBicomplex q` is defeq to `(barComplex).linearYonedaObj k (Y^q)`,
    -- whose degree-`(n+1)` homology is `groupCohomology (Y^q) (n+1) = 0` (`R.acyclic`).
    exact (R.acyclic q n).of_iso
      (_root_.groupCohomologyIso (R.Y.X q) (n + 1) (Rep.barResolution k G)).symm

/-- **Edge quasi-iso, `p`-direction.** The augmentation edge
`R.fixedPointsToTotal : (Y•)ᴳ ⟶ Tot D` is a quasi-isomorphism.

For each fixed `q`, the `p`-augmented column
`(Y^q)ᴳ = Hom_G(k, Y^q) → Hom_G(P•, Y^q)` computes `H•(G, Y^q)`, which by
`R.acyclic` vanishes in positive degree; hence the column is a resolution of
`(Y^q)ᴳ`, and the degreewise-quasi-iso ⇒ total-quasi-iso principle (via the
Mathlib total-complex homology API) makes the total-complex edge a quasi-iso. -/
-- blueprint.tex foundations:acyclic-resolution: p-direction edge is a quasi-iso (uses R.acyclic)
theorem fixedPointsToTotal_quasiIso : QuasiIso R.fixedPointsToTotal :=
  TotalComplexQuasiIso.quasiIso_of_columns_resolution
    R.comparisonBicomplex R.fixedPoints R.fixedPointsToTotal
    (fun q => R.fixedPointsToRow q)
    (fun _ => rfl)
    (fun q => R.fixedPointsAugCol q)
    (hqi := fun q => R.fixedPointsAugCol_quasiIso q)
    (fun q => R.fixedPointsAugCol_f_zero q)

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation row chain map `single₀ (Hom_G(P_p, A)) ⟶ Hom_G(P_p, Y•)`.

For each fixed resolution degree `p`, `cochains(A).X p ≅ Hom_G(P_p, A)` (via
`groupCohomology.inhomogeneousCochainsIso`), and post-composition with the
augmentation `R.aug : A → Y⁰` (functoriality of `linearYoneda` in its
representation argument) lands it in `Hom_G(P_p, Y⁰) = (R.comparisonBicomplex.X p).X 0`.
Concentrated in inner-degree `0`, this is the augmentation of the inner
(`q`-direction) complex `R.comparisonBicomplex.X p`.  The chain-map obligation
at `0 → 1` reduces to `R.aug ≫ R.Y.d 0 1 = 0` (`R.aug_comp`) pushed through
`Hom_G(P_p, -)` — the same `vanish` computation used in `cochainsToTotal.comm'`. -/
-- blueprint.tex foundations:acyclic-resolution: augmentation row Hom_G(P_p, A) → Hom_G(P_p, Y•)
noncomputable def cochainsRow (p : ℕ) :
    (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj
        (((groupCohomology.cochainsFunctor k G).obj A).X p) ⟶
      R.comparisonBicomplex.X p :=
  HomologicalComplex.mkHomFromSingle
    ((groupCohomology.inhomogeneousCochainsIso A).hom.f p ≫
      ((linearYoneda k (Rep k G)).map R.aug).app (Opposite.op ((Rep.barComplex k G).X p)))
    (fun j hj => by
      obtain rfl : (1 : ℕ) = j := by simpa using hj
      -- The augmentation `aug ≫ d⁰ = 0` pushed through `Hom_G(P_p, -)`.
      have vanish : ((linearYoneda k (Rep k G)).map R.aug).app
            (Opposite.op ((Rep.barComplex k G).X p)) ≫
            (R.comparisonBicomplex.X p).d 0 1 = 0 := by
        dsimp only [comparisonBicomplex]
        rw [Functor.mapBifunctorHomologicalComplex_obj_obj_X_d, Functor.flip_obj_map]
        erw [← NatTrans.comp_app, ← Functor.map_comp, R.aug_comp, Functor.map_zero]
        rfl
      rw [Category.assoc, vanish, comp_zero])

/-- The kernel `ker(d⁰ : Y⁰ → Y¹)` is isomorphic to `A` via the augmentation:
`aug : A ↪ Y⁰` is a kernel of `d⁰` (`R.exact_zero`, `R.aug_mono`), so it is the
unique cone point up to isomorphism. Analogue of `kernelZeroIso` in the finite-`G`
variant. -/
-- blueprint.tex foundations:acyclic-resolution (proof, ker d⁰ ≅ A)
noncomputable def augKernelIso : kernel (R.Y.d 0 1) ≅ A :=
  haveI := R.aug_mono
  IsLimit.conePointUniqueUpToIso (kernelIsKernel (R.Y.d 0 1)) R.exact_zero.fIsKernel

/-- **Degree-0 homology of the resolution.** `H⁰(Y•) ≅ A` via the augmentation:
there is no incoming differential at degree `0`, so `H⁰(Y•) = ker(d⁰)`, and
`aug : A ↪ Y⁰` identifies `A ≅ ker(d⁰)` (`R.exact_zero`, `R.aug_mono`).  This is
the identity-functor analogue of `fixedPointsHomologyZeroIso`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, H⁰(Y•) ≅ A)
noncomputable def augHomologyZeroIso : R.Y.homology 0 ≅ A := by
  have hprev : (ComplexShape.up ℕ).prev 0 = 0 := by simp
  have hnext : (ComplexShape.up ℕ).next 0 = 1 := by simp
  have hf : (R.Y.sc' 0 0 1).f = 0 := by
    change R.Y.d 0 0 = 0
    rw [R.Y.shape 0 0 (by simp)]
  exact R.Y.homologyIsoSc' 0 0 1 hprev hnext ≪≫
    ((R.Y.sc' 0 0 1).asIsoHomologyπ hf).symm ≪≫
    (R.Y.sc' 0 0 1).cyclesIsoKernel ≪≫ R.augKernelIso

set_option backward.isDefEq.respectTransparency false in
/-- **Key degree-0 identity for `augHomologyZeroIso`.** Post-composing the
degree-0 base isomorphism with the augmentation `aug : A → Y⁰` recovers the
canonical cycles inclusion `iCycles 0`; the identity-functor analogue of
`homologyπ_fixedPointsHomologyZeroIso_hom_aug`. -/
-- blueprint.tex foundations:acyclic-resolution (degree-0 base iso through the augmentation)
@[reassoc]
lemma homologyπ_augHomologyZeroIso_hom_aug :
    R.Y.homologyπ 0 ≫ R.augHomologyZeroIso.hom ≫ R.aug = R.Y.iCycles 0 := by
  have hprev : (ComplexShape.up ℕ).prev 0 = 0 := by simp
  have hnext : (ComplexShape.up ℕ).next 0 = 1 := by simp
  have hf : (R.Y.sc' 0 0 1).f = 0 := by
    change R.Y.d 0 0 = 0
    rw [R.Y.shape 0 0 (by simp)]
  have haug : R.augKernelIso.hom ≫ R.aug = kernel.ι (R.Y.d 0 1) := by
    have := R.aug_mono
    have h := IsLimit.conePointUniqueUpToIso_hom_comp
        (kernelIsKernel (R.Y.d 0 1)) R.exact_zero.fIsKernel WalkingParallelPair.zero
    simp only [Fork.app_zero_eq_ι, Fork.ι_ofι] at h
    exact h
  change R.Y.homologyπ 0 ≫
      (R.Y.homologyIsoSc' 0 0 1 hprev hnext ≪≫
        ((R.Y.sc' 0 0 1).asIsoHomologyπ hf).symm ≪≫
          (R.Y.sc' 0 0 1).cyclesIsoKernel ≪≫ R.augKernelIso).hom ≫
        R.aug = R.Y.iCycles 0
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    ShortComplex.homologyπ_comp_asIsoHomologyπ_inv_assoc]
  have h2 : (R.Y.sc' 0 0 1).cyclesIsoKernel.hom ≫ R.augKernelIso.hom ≫ R.aug
      = (R.Y.sc' 0 0 1).iCycles := by
    rw [(R.Y.sc' 0 0 1).cyclesIsoKernel_hom]
    erw [haug]
    exact kernel.lift_ι _ _ _
  rw [h2]
  exact HomologicalComplex.cyclesIsoSc'_hom_iCycles _ _ _ _ _ _

/-- **Row augmentation is a quasi-iso.**  For each fixed resolution degree `p`,
`P_p = (Rep.barComplex k G).X p` is projective, so the covariant hom
`Hom_G(P_p, -)` is exact; applying it to the exact augmented resolution
`0 → A → Y⁰ → Y¹ → ⋯` yields the exact augmented complex
`0 → Hom_G(P_p, A) → Hom_G(P_p, Y⁰) → ⋯`, i.e. `cochainsRow p` is a
quasi-isomorphism. -/
-- blueprint.tex foundations:acyclic-resolution: row augmentation is a quasi-iso
-- (projectivity of P_p)
instance cochainsRow_quasiIso (p : ℕ) : QuasiIso (R.cochainsRow p) := by
  -- `F = Hom_G(P_p, -)` as a covariant additive functor `Rep k G ⥤ ModuleCat k`.
  set P : Rep k G := (Rep.barComplex k G).X p with hP
  -- `linearCoyoneda.obj (op P)` is defeq to `(linearYoneda ..).flip.obj (op P)`
  -- (both send `X ↦ (P ⟶ X)`); we use it because it carries the `Additive` instance.
  set F : Rep k G ⥤ ModuleCat k :=
    (linearCoyoneda k (Rep k G)).obj (Opposite.op P) with hFdef
  -- `P` is projective, so `F` is exact and preserves homology (deferred).
  have : F.Additive := by rw [hFdef]; infer_instance
  -- `P` is projective, so `F = Hom_G(P, -)` is exact and preserves homology.
  -- `F ⋙ forget = coyoneda.obj (op P)` (preserves limits, hence kernels) and
  -- `F ⋙ forget₂ .. AddCommGrp = preadditiveCoyoneda.obj (op P)` (preserves epis by
  -- projectivity, `whiskering_linearCoyoneda₂`); combine via
  -- `preservesHomology_of_preservesEpis_and_kernels`.
  have hProj : Projective P := by
    rw [hP]; exact (Rep.barResolution k G).projective p
  have hPH : ((linearCoyoneda k (Rep k G)).obj (Opposite.op P)).PreservesHomology := by
    have hlim : Limits.PreservesLimits
        ((linearCoyoneda k (Rep k G)).obj (Opposite.op P) ⋙ forget (ModuleCat k)) :=
      (inferInstance : Limits.PreservesLimits (coyoneda.obj (Opposite.op P)))
    have : Limits.PreservesLimits ((linearCoyoneda k (Rep k G)).obj (Opposite.op P)) :=
      Limits.preservesLimits_of_reflects_of_preserves _ (forget (ModuleCat k))
    have hepiComp : ((linearCoyoneda k (Rep k G)).obj (Opposite.op P) ⋙
        forget₂ (ModuleCat k) AddCommGrpCat).PreservesEpimorphisms :=
      (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj P).mp hProj
    have : ((linearCoyoneda k (Rep k G)).obj (Opposite.op P)).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_preserves_of_reflects _
        (forget₂ (ModuleCat k) AddCommGrpCat)
    exact Functor.preservesHomology_of_preservesEpis_and_kernels _
  have : F.PreservesHomology := hPH
  -- The augmentation `A → Y⁰` realises `(single 0).obj A ⟶ Y•`; its exactness
  -- (`R.aug_mono`, `R.exact_zero`, `R.exact_succ`) makes it a quasi-iso (deferred).
  let augMap : (HomologicalComplex.single (Rep k G) (ComplexShape.up ℕ) 0).obj A ⟶ R.Y :=
    HomologicalComplex.mkHomFromSingle R.aug (fun j hj => by
      obtain rfl : (1 : ℕ) = j := by simpa using hj
      exact R.aug_comp)
  have : QuasiIso augMap := by
    rw [_root_.quasiIso_iff]
    intro n
    match n with
    | 0 =>
      rw [quasiIsoAt_iff_isIso_homologyMap]
      -- `homologyMap augMap 0 = singleObjHomologySelfIso.hom ≫ augHomologyZeroIso.inv`,
      -- a composite of isomorphisms.
      have key : HomologicalComplex.homologyMap augMap 0 =
          (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 A).hom ≫
            R.augHomologyZeroIso.inv := by
        have hf0 : augMap.f 0 =
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 A).hom ≫ R.aug :=
          HomologicalComplex.mkHomFromSingle_f _ _
        rw [← cancel_epi
          (((HomologicalComplex.single (Rep k G) (ComplexShape.up ℕ) 0).obj A).homologyπ 0)]
        rw [HomologicalComplex.homologyπ_naturality,
          HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom_assoc]
        -- reduce to a statement about cycles, then use monomorphism of `aug`
        rw [← cancel_mono R.augHomologyZeroIso.hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        have := R.aug_mono
        rw [← cancel_mono R.aug]
        simp only [Category.assoc]
        rw [R.homologyπ_augHomologyZeroIso_hom_aug, HomologicalComplex.cyclesMap_i, hf0,
          HomologicalComplex.singleObjCyclesSelfIso_hom]
        simp only [Category.assoc]
      rw [key]
      infer_instance
    | (m + 1) =>
      rw [quasiIsoAt_iff_exactAt augMap (m + 1)
        (HomologicalComplex.exactAt_single_obj (ComplexShape.up ℕ) 0 A (m + 1) (by simp))]
      exact R.exact_succ m
  -- Applying the exact functor `F` to the resolution quasi-iso gives a quasi-iso.
  have hmap : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map augMap) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology (F := F) (φ := augMap)
  -- Source comparison iso: `cochains(A)_p ≅ Hom_G(P_p, A) = F.obj A`.
  let e1 : ((groupCohomology.cochainsFunctor k G).obj A).X p ≅ F.obj A :=
    (HomologicalComplex.eval _ _ p).mapIso (groupCohomology.inhomogeneousCochainsIso A)
  -- Identify the single at `cochains(A)_p` with `F` applied to the single at `A`.
  let α : (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).obj
        (((groupCohomology.cochainsFunctor k G).obj A).X p) ≅
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((HomologicalComplex.single (Rep k G) (ComplexShape.up ℕ) 0).obj A) :=
    (HomologicalComplex.single (ModuleCat k) (ComplexShape.up ℕ) 0).mapIso e1 ≪≫
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).symm.app A
  -- `cochainsRow p` factors as `α.hom ≫ F.mapHomologicalComplex.map augMap`.
  have hfact : R.cochainsRow p =
      α.hom ≫ (F.mapHomologicalComplex (ComplexShape.up ℕ)).map augMap := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [cochainsRow, HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f, α, e1, Iso.trans_hom, 
      Iso.symm_hom, Iso.app_hom, 
      
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      augMap, Category.assoc]
    rfl
  rw [hfact]
  have : IsIso α.hom := α.isIso_hom
  have : QuasiIso α.hom := quasiIso_of_isIso α.hom
  exact quasiIso_comp α.hom ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map augMap)

/-- **Edge quasi-iso, `q`-direction.** The augmentation edge
`R.cochainsToTotal : cochains(A) ⟶ Tot D` is a quasi-isomorphism.

For each fixed `p`, `P_p` is projective (`Rep.barComplex`/`Rep.barResolution`
`projective n` instances, Resolution.lean:430), so `Hom_G(P_p, -)` is exact;
hence the `q`-augmented row `Hom_G(P_p, A) → Hom_G(P_p, Y•)` is a resolution of
`Hom_G(P_p, A)`, making the total-complex edge a quasi-iso. -/
-- blueprint.tex foundations:acyclic-resolution: q-direction edge is a quasi-iso
-- (uses projectivity of P_p)
theorem cochainsToTotal_quasiIso : QuasiIso R.cochainsToTotal := by
  apply CFT.TotalComplexAssembly.quasiIso_of_rowwise_quasiIso
    R.comparisonBicomplex ((groupCohomology.cochainsFunctor k G).obj A)
    R.cochainsToTotal R.cochainsRow
  intro p
  -- `(cochainsRow p).f 0 = singleObjXSelf.hom ≫ (iso.hom.f p ≫ aug-app)` and
  -- `singleObjXSelf.inv ≫ singleObjXSelf.hom = 𝟙`, matching `cochainsToTotal.f p`.
  rw [cochainsRow, HomologicalComplex.mkHomFromSingle_f]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-!
### The comparison isomorphism on cohomology

The two augmentation edge maps `R.cochainsToTotal` and `R.fixedPointsToTotal`
are both quasi-isomorphisms into the total complex `R.comparisonTotal`, so on
homology they induce isomorphisms.  Composing the first with the inverse of the
second gives, in every degree `n`, the blueprint comparison isomorphism
```
Hⁿ(G, A) = Hⁿ(cochains(A)) ≅ Hⁿ(Tot D) ≅ Hⁿ((Y•)ᴳ)
```
(`blueprint.tex foundations:acyclic-resolution`).

**On the chain-map framing.**  The parent plan asked for a *chain map*
`cochains(A) ⟶ (Y•)ᴳ` (`R.comparisonChainMap`) lifting `id_A`.  Over a general
commutative base ring `k` no such canonical chain map exists at the level of
complexes: it would require a chain-level homotopy inverse of the quasi-iso
`R.fixedPointsToTotal`, and a quasi-isomorphism between complexes that are not
complexes of projectives/injectives need not be a homotopy equivalence (asserting
a `HomotopyEquiv R.fixedPoints R.comparisonTotal` would be *false* in general, so
that is not a faithful statement).  The honest, canonical object realising the
comparison — and the one the blueprint actually asserts — is the isomorphism on
cohomology `R.comparisonHomologyIso` below (equivalently the roof
`R.cochainsToTotal / R.fixedPointsToTotal` in the derived category).  A
placeholder `def comparisonChainMap := sorry` producing arbitrary chain-level
data is therefore deliberately *not* introduced; downstream compatibility (the
`φ` short-complex morphism) should be phrased at the homology / SES level, using
this isomorphism.
-/

/-- **Comparison isomorphism on cohomology.**  For each degree `n`,
`Hⁿ(G, A) ≅ Hⁿ((Y•)ᴳ)`, obtained from the two edge quasi-isomorphisms
`R.cochainsToTotal` and `R.fixedPointsToTotal` into the comparison total complex.

This is the faithful realisation of `blueprint.tex foundations:acyclic-resolution`
(the canonical comparison map exists on cohomology / in the derived category, not
as a chain map over a general `CommRing k`; see the section note above). -/
-- blueprint.tex foundations:acyclic-resolution: Hⁿ(G,A) ≅ Hⁿ((Y•)ᴳ) via the two edge quasi-isos
noncomputable def comparisonHomologyIso (n : ℕ) :
    ((groupCohomology.cochainsFunctor k G).obj A).homology n ≅
      R.fixedPoints.homology n :=
  haveI := R.cochainsToTotal_quasiIso
  haveI := R.fixedPointsToTotal_quasiIso
  isoOfQuasiIsoAt R.cochainsToTotal n ≪≫
    (isoOfQuasiIsoAt R.fixedPointsToTotal n).symm

/-!
### Seam objects and seam short exact sequences

The dimension-shift proof of `foundations:acyclic-resolution` (blueprint.tex,
`\label{foundations:acyclic-resolution}`, proof around line 719) breaks the
resolution into short exact sequences
```
0 → A → Y⁰ → K¹ → 0          (augmentation seam)
0 → Kᵐ → Yᵐ → Kᵐ⁺¹ → 0        (interior seam, m ≥ 1)
```
where the *seam module* `Kⁿ` for `n ≥ 1` is the module of cocycles of `Y` in
degree `n`, i.e. `Kⁿ = ker(dⁿ : Yⁿ → Yⁿ⁺¹)`. By exactness of the resolution this
is also `im(dⁿ⁻¹)`, so each `Kⁿ` sits both as the cokernel target of `dⁿ⁻¹` and
the kernel of `dⁿ`. The seam `K⁰ = A` is not a `seam` value; it is provided by the
augmentation.

**Indexing convention.** `seam R m` represents `Kᵐ⁺¹`, defined as the kernel of
the outgoing differential `d (m+1) (m+2)` from `Yᵐ⁺¹`. Thus `seam R 0 = K¹`,
`seam R 1 = K²`, and in general `seam R m = Kᵐ⁺¹ = ker(Y.d (m+1) (m+2))`.
-/

/-- The seam module `Kᵐ⁺¹ = ker(dᵐ⁺¹ : Yᵐ⁺¹ → Yᵐ⁺²)`, i.e. the cocycles of the
resolution in degree `m + 1`. By exactness this equals `im(dᵐ)`. The seam `K⁰ = A`
is handled by the augmentation, not by `seam`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, seam module Kⁿ)
@[reducible] noncomputable def seam (m : ℕ) : Rep k G := kernel (R.Y.d (m + 1) (m + 2))

/-- The corestriction `Y⁰ ⟶ K¹` of the augmentation differential `d⁰ : Y⁰ → Y¹`,
landing in `K¹ = ker(d¹)` because `d⁰ ≫ d¹ = 0`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, augmentation corestriction)
noncomputable def augCorestriction : R.Y.X 0 ⟶ R.seam 0 :=
  kernel.lift (R.Y.d 1 2) (R.Y.d 0 1) (R.Y.d_comp_d 0 1 2)

/-- The corestriction `Yᵐ⁺¹ ⟶ Kᵐ⁺² = ker(dᵐ⁺²)` of the differential
`dᵐ⁺¹ : Yᵐ⁺¹ → Yᵐ⁺²`, landing in the seam `seam R (m+1)` because
`dᵐ⁺¹ ≫ dᵐ⁺² = 0`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, interior corestriction)
noncomputable def seamCorestriction (m : ℕ) : R.Y.X (m + 1) ⟶ R.seam (m + 1) :=
  kernel.lift (R.Y.d (m + 2) (m + 3)) (R.Y.d (m + 1) (m + 2))
    (R.Y.d_comp_d (m + 1) (m + 2) (m + 3))

/-- The **augmentation seam short complex** `0 → A → Y⁰ → K¹ → 0`, built from the
augmentation `A ⟶ Y⁰` and the corestriction `Y⁰ ⟶ K¹` of `d⁰`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, augmentation seam SES)
noncomputable def augSeamShortComplex : ShortComplex (Rep k G) :=
  ShortComplex.mk R.aug R.augCorestriction (by
    rw [augCorestriction, ← cancel_mono (kernel.ι (R.Y.d 1 2)), Category.assoc,
      kernel.lift_ι]
    simp [R.aug_comp])

/-- The **interior seam short complex** `0 → Kᵐ⁺¹ → Yᵐ⁺¹ → Kᵐ⁺² → 0` (i.e.
`0 → Kᵐ → Yᵐ → Kᵐ⁺¹ → 0` for degree `m ≥ 1`), built from the inclusion
`Kᵐ⁺¹ = ker(dᵐ⁺¹) ↪ Yᵐ⁺¹` and the corestriction `Yᵐ⁺¹ ⟶ Kᵐ⁺²` of `dᵐ⁺¹`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, interior seam SES)
noncomputable def interiorSeamShortComplex (m : ℕ) : ShortComplex (Rep k G) :=
  ShortComplex.mk (kernel.ι (R.Y.d (m + 1) (m + 2))) (R.seamCorestriction m) (by
    have h : R.seamCorestriction m ≫ kernel.ι (R.Y.d (m + 2) (m + 3))
        = R.Y.d (m + 1) (m + 2) := kernel.lift_ι _ _ _
    rw [← cancel_mono (kernel.ι (R.Y.d (m + 2) (m + 3))), Category.assoc, h]
    simp [kernel.condition])

/-- The augmentation seam sequence `0 → A → Y⁰ → K¹ → 0` is short exact.

Proof: `A → Y⁰` is mono by `R.aug_mono`; the corestriction `Y⁰ → K¹` is epi
because `im(d⁰) = ker(d¹)` (exactness of `Y` at degree `1`, `R.exact_succ 0`), via
`Exact.epi_kernelLift`; exactness at `Y⁰` holds because `aug` is a kernel of the
corestriction `Y⁰ → K¹` — `R.exact_zero` with `aug` mono makes `aug` a kernel of
`d⁰` (`Exact.fIsKernel`), and `ker(augCorestriction) = ker(d⁰)` since
`augCorestriction ≫ kernel.ι = d⁰` with `kernel.ι` mono — via `isKernelOfComp` and
`exact_of_f_is_kernel`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, augmentation seam SES)
lemma augSeamShortComplex_shortExact : R.augSeamShortComplex.ShortExact := by
  -- Exactness of `Y` at degree `1` as a short-complex statement.
  have hexact : (R.Y.sc' 0 1 2).Exact :=
    (R.Y.exactAt_iff' 0 1 2 (by simp) (by simp)).1 (R.exact_succ 0)
  refine { exact := ?_, mono_f := R.aug_mono, epi_g := hexact.epi_kernelLift }
  -- Exactness at `Y⁰`: the augmentation `aug : A ↪ Y⁰` is a kernel of the
  -- corestriction `Y⁰ → K¹`. Indeed `R.exact_zero` with `aug` mono says `aug` is a
  -- kernel of `d⁰` (`Exact.fIsKernel`), and `ker(augCorestriction) = ker(d⁰)`
  -- since `augCorestriction ≫ kernel.ι = d⁰` with `kernel.ι` mono. Hence the short
  -- complex is exact by `exact_of_f_is_kernel`.
  have := R.aug_mono
  apply ShortComplex.exact_of_f_is_kernel
  exact isKernelOfComp (f := R.augCorestriction) (kernel.ι (R.Y.d 1 2))
    (R.Y.d 0 1) R.exact_zero.fIsKernel
    (by
      rw [← cancel_mono (kernel.ι (R.Y.d 1 2)), Category.assoc, zero_comp]
      simp only [augCorestriction, kernel.lift_ι]
      exact R.aug_comp)
    (by simp [augCorestriction])

/-- The interior seam sequence `0 → Kᵐ⁺¹ → Yᵐ⁺¹ → Kᵐ⁺² → 0` is short exact for
every `m` (covering `0 → Kᵐ → Yᵐ → Kᵐ⁺¹ → 0` for all degrees `m ≥ 1`).

Proof: `Kᵐ⁺¹ = ker(dᵐ⁺¹) ↪ Yᵐ⁺¹` is mono; the corestriction `Yᵐ⁺¹ → Kᵐ⁺²` is
epi because `im(dᵐ⁺¹) = ker(dᵐ⁺²)` (exactness of `Y` at degree `m+2`,
`R.exact_succ (m+1)`), via `Exact.epi_kernelLift`; exactness at `Yᵐ⁺¹` holds
because the inclusion `Kᵐ⁺¹ = ker(dᵐ⁺¹) ↪ Yᵐ⁺¹` is a kernel of the corestriction
`Yᵐ⁺¹ → Kᵐ⁺²` (their kernels agree, `ker(seamCorestriction) = ker(dᵐ⁺¹)`, since the
corestriction is `dᵐ⁺¹` followed by the mono `kernel.ι`), via `isKernelOfComp` and
`exact_of_f_is_kernel`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, interior seam SES)
lemma interiorSeamShortComplex_shortExact (m : ℕ) :
    (R.interiorSeamShortComplex m).ShortExact := by
  -- Exactness of `Y` at degree `m+2`, giving epimorphy of the outgoing
  -- corestriction `Yᵐ⁺¹ → Kᵐ⁺²`.
  have hexactSucc : (R.Y.sc' (m + 1) (m + 2) (m + 3)).Exact :=
    (R.Y.exactAt_iff' (m + 1) (m + 2) (m + 3) (by simp) (by simp)).1
      (R.exact_succ (m + 1))
  refine { exact := ?_, mono_f := ?_, epi_g := hexactSucc.epi_kernelLift }
  · -- Exactness at `Yᵐ⁺¹`: the inclusion `Kᵐ⁺¹ = ker(dᵐ⁺¹) ↪ Yᵐ⁺¹` is a kernel of
    -- the corestriction `Yᵐ⁺¹ → Kᵐ⁺²`, since `ker(seamCorestriction) = ker(dᵐ⁺¹)`
    -- (the corestriction is `dᵐ⁺¹` followed by the mono `kernel.ι`). Hence the
    -- short complex is exact by `exact_of_f_is_kernel`.
    apply ShortComplex.exact_of_f_is_kernel
    exact isKernelOfComp (f := R.seamCorestriction m)
      (kernel.ι (R.Y.d (m + 2) (m + 3))) (R.Y.d (m + 1) (m + 2))
      (kernelIsKernel (R.Y.d (m + 1) (m + 2)))
      (by
        rw [← cancel_mono (kernel.ι (R.Y.d (m + 2) (m + 3))), Category.assoc,
          zero_comp]
        simp only [seamCorestriction, kernel.lift_ι]
        exact kernel.condition _)
      (by simp [seamCorestriction])
  · -- `Kᵐ⁺¹ ↪ Yᵐ⁺¹` is the kernel inclusion, hence mono.
    exact (inferInstance : Mono (kernel.ι (R.Y.d (m + 1) (m + 2))))

/-!
### Connecting-map isomorphisms from acyclicity (dimension shift)

The dimension-shift proof of `foundations:acyclic-resolution` (blueprint.tex,
`\label{foundations:acyclic-resolution}`, proof around line 719) turns each seam
short exact sequence into an isomorphism of cohomology groups: for a short exact
sequence `0 → X₁ → X₂ → X₃ → 0` whose middle term `X₂` is acyclic in two
neighbouring positive degrees, the long-exact-sequence connecting map
`δ : Hⁿ(G, X₃) ≅ Hⁿ⁺¹(G, X₁)` is an isomorphism (it is mono by exactness at
`Hⁿ(G,X₃)` — `groupCohomology.mapShortComplex₃_exact` — and epi by exactness at `Hⁿ⁺¹(G,X₁)` —
`groupCohomology.mapShortComplex₁_exact` — with the neighbouring terms `Hⁿ(G,X₂)`, `Hⁿ⁺¹(G,X₂)`
zero).
Mathlib packages exactly this as `groupCohomology.isIso_δ_of_isZero`.
-/

/-- **Interior single-step dimension shift.** For `n ≥ 1`, the connecting map of
the interior seam SES `0 → Kᵐ → Yᵐ → Kᵐ⁺¹ → 0` (here in the form
`0 → Kᵐ⁺¹ → Yᵐ⁺¹ → Kᵐ⁺² → 0`) is an isomorphism
`δ : Hⁿ(G, Kᵐ⁺²) ≅ Hⁿ⁺¹(G, Kᵐ⁺¹)`. It is iso because the neighbouring terms
`Hⁿ(G, Yᵐ⁺¹)` and `Hⁿ⁺¹(G, Yᵐ⁺¹)` vanish by `R.acyclic (m+1)`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, interior δ iso)
noncomputable def interiorSeamδIso (m n : ℕ) :
    groupCohomology (R.seam (m + 1)) (n + 1) ≅ groupCohomology (R.seam m) (n + 2) :=
  @asIso _ _ _ _ (groupCohomology.δ (R.interiorSeamShortComplex_shortExact m)
      (n + 1) (n + 2) rfl)
    (groupCohomology.isIso_δ_of_isZero (R.interiorSeamShortComplex_shortExact m)
      (n + 1) (R.acyclic (m + 1) n) (R.acyclic (m + 1) (n + 1)))

/-- The forward map of `interiorSeamδIso m n` is, definitionally, the interior seam
connecting map `δ` in degrees `(n+1) ⟶ (n+2)`.  A `rfl`-bridge exposing the
`asIso` internals for rewriting against the raw `groupCohomology.δ` API. -/
-- blueprint.tex foundations:acyclic-resolution (proof, interior δ iso hom bridge)
@[simp] lemma interiorSeamδIso_hom (m n : ℕ) :
    (R.interiorSeamδIso m n).hom
      = groupCohomology.δ (R.interiorSeamShortComplex_shortExact m) (n + 1) (n + 2) rfl :=
  rfl

/-- **Augmentation single-step dimension shift.** For `n ≥ 1`, the connecting map
of the augmentation seam SES `0 → A → Y⁰ → K¹ → 0` is an isomorphism
`δ : Hⁿ(G, K¹) ≅ Hⁿ⁺¹(G, A)`. It is iso because the neighbouring terms
`Hⁿ(G, Y⁰)` and `Hⁿ⁺¹(G, Y⁰)` vanish by `R.acyclic 0`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, augmentation δ iso)
noncomputable def augSeamδIso (n : ℕ) :
    groupCohomology (R.seam 0) (n + 1) ≅ groupCohomology A (n + 2) :=
  @asIso _ _ _ _ (groupCohomology.δ R.augSeamShortComplex_shortExact
      (n + 1) (n + 2) rfl)
    (groupCohomology.isIso_δ_of_isZero R.augSeamShortComplex_shortExact
      (n + 1) (R.acyclic 0 n) (R.acyclic 0 (n + 1)))

/-- **Iterated interior shift.** Composing `r` interior single-step shifts gives
`Hʳ⁺¹(G, Kᵐ⁺¹) ≅ H¹(G, Kᵐ⁺ʳ⁺¹)`, i.e. `seamShift m r : Hʳ⁺¹(G, seam m) ≅
H¹(G, seam (m + r))`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, iterated interior δ chain)
noncomputable def seamShift : (m r : ℕ) →
    groupCohomology (R.seam m) (r + 1) ≅ groupCohomology (R.seam (m + r)) 1
  | _, 0 => Iso.refl _
  | m, (r + 1) =>
      (R.interiorSeamδIso m r).symm ≪≫ seamShift (m + 1) r ≪≫
        eqToIso (congrArg (fun i => groupCohomology (R.seam i) 1)
          (by omega : (m + 1) + r = m + (r + 1)))

/-- Defining equation of `seamShift` at iteration `0`: the empty chain is the
identity iso. -/
-- blueprint.tex foundations:acyclic-resolution (iterated interior δ chain, base)
@[simp] lemma seamShift_zero (m : ℕ) : R.seamShift m 0 = Iso.refl _ := rfl

/-- Defining equation of `seamShift` at iteration `r + 1`: peel off one interior
single-step shift.  A named `rfl`-bridge for the recursion so induction proofs
downstream can unfold exactly one layer. -/
-- blueprint.tex foundations:acyclic-resolution (iterated interior δ chain, step)
lemma seamShift_succ (m r : ℕ) :
    R.seamShift m (r + 1)
      = (R.interiorSeamδIso m r).symm ≪≫ R.seamShift (m + 1) r ≪≫
          eqToIso (congrArg (fun i => groupCohomology (R.seam i) 1)
            (by omega : (m + 1) + r = m + (r + 1))) := rfl

/-- **Dimension-shift isomorphism.** Iterating the augmentation step and the
interior chain assembles the blueprint chain
`δ : H¹(G, Kⁿ⁺¹) ≅ ⋯ ≅ Hⁿ⁺²(G, A)`, i.e.
`Hⁿ⁺²(G, A) ≅ H¹(G, Kⁿ⁺¹)` (with `Kⁿ⁺¹ = seam n`). This is the degree `≥ 2`
instance of the blueprint statement `Hⁿ(G, A) ≅ H¹(G, Kⁿ⁻¹)` for `n ≥ 1`; the
degree-`1` case `H¹(G, A) ≅ H¹(G, K⁰) = H¹(G, A)` is the identity. -/
-- blueprint.tex foundations:acyclic-resolution (dimension-shift sign bookkeeping)
def triSign : ℕ → ℕ
  | 0 => 0
  | (n + 1) => triSign n + (n + 1)

@[simp] lemma triSign_zero : triSign 0 = 0 := rfl

lemma triSign_succ (n : ℕ) : triSign (n + 1) = triSign n + (n + 1) := rfl

/-- The sign automorphism `(-1)^e • 𝟙 X` of a `ModuleCat k` object.  Since
`(-1)^e` squares to `1` this is an involutive isomorphism.  It is used to twist
the dimension-shift isomorphism by the accumulated anticommutation sign
`(-1)^(triSign n)` so that the connecting-map naturality square
`δ_naturality_succ_succ_dimShift` holds *unsigned*. -/
-- blueprint.tex foundations:acyclic-resolution (dimension-shift sign twist)
noncomputable def signIso (e : ℕ) (X : ModuleCat k) : X ≅ X where
  hom := ((-1 : ℤ) ^ e) • 𝟙 X
  inv := ((-1 : ℤ) ^ e) • 𝟙 X
  hom_inv_id := by
    have hsq : ((-1 : ℤ) ^ e) * ((-1 : ℤ) ^ e) = 1 := by rw [← mul_pow]; norm_num
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
      smul_smul, hsq, one_zsmul]
  inv_hom_id := by
    have hsq : ((-1 : ℤ) ^ e) * ((-1 : ℤ) ^ e) = 1 := by rw [← mul_pow]; norm_num
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
      smul_smul, hsq, one_zsmul]

@[simp] lemma signIso_hom (e : ℕ) (X : ModuleCat k) :
    (signIso e X).hom = ((-1 : ℤ) ^ e) • 𝟙 X := rfl

/-- Post-composing an iso `e : X ≅ Y` with the `(-1)`-sign automorphism `signIso 1`
negates its underlying map: `(e ≪≫ signIso 1 Y).hom = -e.hom`.  This is the algebraic
bookkeeping for the `n ≥ 1` twist of `acyclicResolutionCohomologyIso`. -/
lemma trans_signIso_one_hom {X Y : ModuleCat k} (e : X ≅ Y) :
    (e ≪≫ signIso 1 Y).hom = -e.hom := by
  rw [Iso.trans_hom, signIso_hom, pow_one, neg_one_zsmul, Preadditive.comp_neg,
    Category.comp_id]

/-- Double-sign cancellation used when both the source and target branch isos of a
`δ`-naturality square carry a `(-1)` twist: the two signs cancel. -/
lemma neg_mid_cancel {W X Y Z : ModuleCat k} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    a ≫ b ≫ c = -(a ≫ (-b) ≫ c) := by
  rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]

/-- **Dimension-shift isomorphism.** Iterating the augmentation step and the
interior chain assembles the blueprint chain
`δ : H¹(G, Kⁿ⁺¹) ≅ ⋯ ≅ Hⁿ⁺²(G, A)`, i.e.
`Hⁿ⁺²(G, A) ≅ H¹(G, Kⁿ⁺¹)` (with `Kⁿ⁺¹ = seam n`). This is the degree `≥ 2`
instance of the blueprint statement `Hⁿ(G, A) ≅ H¹(G, Kⁿ⁻¹)` for `n ≥ 1`; the
degree-`1` case `H¹(G, A) ≅ H¹(G, K⁰) = H¹(G, A)` is the identity.

**Sign convention.** The raw composite of connecting-map isos anticommutes with
the coefficient connecting map with an accumulated sign; we twist the composite
by the sign automorphism `signIso (triSign n)` so that the δ-naturality square
`δ_naturality_succ_succ_dimShift` holds *unsigned* (faithful to the blueprint's
unsigned naturality statement).  At `n = 0` the twist is `(-1)^0 = 1`, so
`dimShiftIso_zero_hom` and all degree-0 consumers are unchanged; and a global
sign leaves an iso an iso, so `acyclicResolutionIso` is unaffected. -/
-- blueprint.tex foundations:acyclic-resolution (proof, dimension-shift chain)
noncomputable def dimShiftIso (n : ℕ) :
    groupCohomology A (n + 2) ≅ groupCohomology (R.seam n) 1 :=
  signIso (triSign n) (groupCohomology A (n + 2)) ≪≫
    (R.augSeamδIso n).symm ≪≫ seamShift R 0 n ≪≫
    eqToIso (congrArg (fun i => groupCohomology (R.seam i) 1) (Nat.zero_add n))

/-- **Collapse of the degree-`0` dimension shift.** For `n = 0` the iterated
interior chain is empty (`seamShift R 0 0 = Iso.refl`) and the residual
`eqToIso` is on a reflexivity proof, so `dimShiftIso R 0` reduces to the inverse
of the augmentation seam connecting iso `augSeamδIso R 0 : H¹(G, K¹) ≅ H²(G, A)`.
This is the algebraic first step of `les_δ_one_comp_dimShiftIso_interiorH1CokerIso`:
it turns the `dimShiftIso 0` factor into the seam δ-iso. -/
-- blueprint.tex foundations:acyclic-resolution (proof, degree-0 dimension shift)
lemma dimShiftIso_zero_hom :
    (R.dimShiftIso 0).hom = (R.augSeamδIso 0).inv := by
  simp only [dimShiftIso, seamShift, signIso_hom, triSign_zero, pow_zero, one_zsmul,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    eqToIso.hom, Category.id_comp, Category.comp_id, eqToHom_refl]

/-- The `.hom` of the twisted dimension-shift iso, factored as the sign
`(-1)^(triSign n)` times the raw connecting-map composite. -/
-- blueprint.tex foundations:acyclic-resolution (dimension-shift hom, sign-factored)
lemma dimShiftIso_hom (n : ℕ) :
    (R.dimShiftIso n).hom
      = ((-1 : ℤ) ^ (triSign n)) • ((R.augSeamδIso n).symm.hom
          ≫ (R.seamShift 0 n).hom
          ≫ (eqToIso (congrArg (fun i => groupCohomology (R.seam i) 1)
              (Nat.zero_add n))).hom) := by
  simp only [dimShiftIso, signIso_hom, Iso.trans_hom, Iso.symm_hom,
    Preadditive.zsmul_comp, Category.id_comp]

/-!
### Complex-side identification: fixed-point homology as an invariants cokernel

The blueprint proof of `foundations:acyclic-resolution` (blueprint.tex,
`\label{foundations:acyclic-resolution}`, proof around line 719) identifies the
cokernel `coker((Yⁿ⁻¹)ᴳ → (Kⁿ)ᴳ)` with the `n`-th homology of the fixed-point
complex `(Y•)ᴳ`. The key input is that the invariants functor
`Rep.invariantsFunctor k G` is a **right adjoint** (of the trivial-module functor),
hence preserves all limits — in particular kernels. Applying it to the seam
corestriction factorisation `dⁿ = (seamCorestriction) ≫ kernel.ι` identifies the
cycles of `(Y•)ᴳ` in degree `n` with `(Kⁿ)ᴳ = F(ker dⁿ)` and the incoming
differential with `F(seamCorestriction)`, so that `homology n = coker(F(seam
corestriction))`.
-/

/-- **General complex-side cokernel identification.** For consecutive degrees
`i + 1 = j`, `j + 1 = l` and a corestriction `cores : Yⁱ ⟶ Kʲ = ker(dⱼₗ)`
factoring the differential (`cores ≫ kernel.ι = dᵢⱼ`), the `j`-th homology of the
fixed-point complex `(Y•)ᴳ` is the cokernel of the invariants image
`F(cores) : (Yⁱ)ᴳ ⟶ (Kʲ)ᴳ`.

Proof: `homologyIsoCokernelLift` presents `Hʲ((Y•)ᴳ)` as the cokernel of
`kernel.lift (F dⱼₗ) (F dᵢⱼ)`. Since `F = Rep.invariantsFunctor k G` preserves the
kernel of `dⱼₗ` (`PreservesKernel.iso`, `F` a right adjoint), the comparison
`kernelComparison` intertwines that lift with `F(cores)` (`map_lift_kernelComparison`
together with `cores ≫ kernel.ι = dᵢⱼ`), so the two cokernels agree. -/
-- blueprint.tex foundations:acyclic-resolution (proof, complex-side coker identification)
noncomputable def fixedPointsHomologyCokerIsoAux (i j l : ℕ) (hij : i + 1 = j)
    (hjl : j + 1 = l) (cores : R.Y.X i ⟶ kernel (R.Y.d j l))
    (hcores : cores ≫ kernel.ι (R.Y.d j l) = R.Y.d i j) :
    R.fixedPoints.homology j ≅ cokernel ((Rep.invariantsFunctor k G).map cores) := by
  have hprev : (ComplexShape.up ℕ).prev j = i := (ComplexShape.up ℕ).prev_eq' hij
  have hnext : (ComplexShape.up ℕ).next j = l := (ComplexShape.up ℕ).next_eq' hjl
  let F := Rep.invariantsFunctor k G
  -- `F(cores) ≫ kernelComparison = kernel.lift (F dⱼₗ) (F dᵢⱼ)`.
  have hmap : F.map cores ≫ (PreservesKernel.iso F (R.Y.d j l)).hom
      = kernel.lift (F.map (R.Y.d j l)) (F.map (R.Y.d i j))
          (by rw [← F.map_comp, R.Y.d_comp_d, F.map_zero]) := by
    apply (cancel_mono (kernel.ι (F.map (R.Y.d j l)))).1
    rw [Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι,
      ← F.map_comp, hcores, kernel.lift_ι]
  refine R.fixedPoints.homologyIsoSc' i j l hprev hnext ≪≫
    (R.fixedPoints.sc' i j l).homologyIsoCokernelLift ≪≫ ?_
  exact (cokernelIsoOfEq hmap).symm ≪≫
    cokernelCompIsIso (F.map cores) (PreservesKernel.iso F (R.Y.d j l)).hom

/-- **Interior cokernel identification.** For every `n`, the degree-`n + 2`
homology of `(Y•)ᴳ` is the cokernel of the invariants image of the interior seam
corestriction `seamCorestriction n : Yⁿ⁺¹ ⟶ Kⁿ⁺²`, i.e.
`Hⁿ⁺²((Y•)ᴳ) ≅ coker((Yⁿ⁺¹)ᴳ → (Kⁿ⁺²)ᴳ)`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, interior coker identification)
noncomputable def fixedPointsHomologyCokerIso (n : ℕ) :
    R.fixedPoints.homology (n + 2) ≅
      cokernel ((Rep.invariantsFunctor k G).map (R.seamCorestriction n)) :=
  R.fixedPointsHomologyCokerIsoAux (n + 1) (n + 2) (n + 3) rfl rfl
    (R.seamCorestriction n) (kernel.lift_ι _ _ _)

/-- **Degree-1 cokernel identification.** The degree-`1` homology of `(Y•)ᴳ` is
the cokernel of the invariants image of the augmentation seam corestriction
`augCorestriction : Y⁰ ⟶ K¹`, i.e. `H¹((Y•)ᴳ) ≅ coker((Y⁰)ᴳ → (K¹)ᴳ)`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, degree-1 coker identification)
noncomputable def fixedPointsHomologyOneIso :
    R.fixedPoints.homology 1 ≅
      cokernel ((Rep.invariantsFunctor k G).map R.augCorestriction) :=
  R.fixedPointsHomologyCokerIsoAux 0 1 2 rfl rfl R.augCorestriction
    (kernel.lift_ι _ _ _)

/-- The canonical section `H¹((Y•)ᴳ).cycles ⟶ (K¹)ᴳ = F(ker d¹)` presenting a degree-1
cycle as an invariant of the kernel `K¹ = ker(d¹ : Y¹ → Y²)`: it is the factorisation of
`iCycles` (which lands in the kernel of `F d¹` by `iCycles_d`) through the preserved kernel
`PreservesKernel.iso`. Used to describe `fixedPointsHomologyOneIso` on cycles. -/
-- blueprint.tex foundations:acyclic-resolution (proof, degree-1 cycle section)
noncomputable def pOne :
    R.fixedPoints.cycles 1 ⟶ (Rep.invariantsFunctor k G).obj (R.seam 0) :=
  kernel.lift ((Rep.invariantsFunctor k G).map (R.Y.d 1 2)) (R.fixedPoints.iCycles 1)
      (R.fixedPoints.iCycles_d 1 2)
    ≫ (PreservesKernel.iso (Rep.invariantsFunctor k G) (R.Y.d 1 2)).inv

set_option backward.isDefEq.respectTransparency false in
/-- Composing the cycle section `pOne` with `F(ker.ι)` recovers `iCycles`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, pOne characterisation)
lemma pOne_comp :
    R.pOne ≫ (Rep.invariantsFunctor k G).map (kernel.ι (R.Y.d 1 2))
      = R.fixedPoints.iCycles 1 := by
  rw [pOne, ← kernelComparison_comp_ι (R.Y.d 1 2) (Rep.invariantsFunctor k G),
    ← PreservesKernel.iso_hom, Category.assoc, Iso.inv_hom_id_assoc, kernel.lift_ι]

-- blueprint.tex foundations:acyclic-resolution (proof, pOne iso)
set_option backward.isDefEq.respectTransparency false in
/-- The degree-1 cycle section `pOne` is an isomorphism: its inverse is the factorisation
of `F(ker.ι d¹)` through the cycles (`liftCycles`), since `pOne ≫ F(ker.ι) = iCycles`
(`pOne_comp`) exhibits both `cycles 1` and `F(seam 0) = F(ker d¹)` as the kernel of
`F(d¹)`. -/
instance pOne_isIso : IsIso R.pOne := by
  set F := Rep.invariantsFunctor k G with hF
  have hcocyc : F.map (kernel.ι (R.Y.d 1 2)) ≫ R.fixedPoints.d 1 2 = 0 := by
    change F.map (kernel.ι (R.Y.d 1 2)) ≫ F.map (R.Y.d 1 2) = 0
    rw [← F.map_comp, kernel.condition, F.map_zero]
  set q : F.obj (R.seam 0) ⟶ R.fixedPoints.cycles 1 :=
    R.fixedPoints.liftCycles (F.map (kernel.ι (R.Y.d 1 2))) 2
      ((ComplexShape.up ℕ).next_eq' rfl) hcocyc with hq
  refine ⟨q, ?_, ?_⟩
  · apply (cancel_mono (R.fixedPoints.iCycles 1)).1
    rw [Category.assoc, hq, HomologicalComplex.liftCycles_i, pOne_comp, Category.id_comp]
  · have : Mono (F.map (kernel.ι (R.Y.d 1 2))) := F.map_mono _
    apply (cancel_mono (F.map (kernel.ι (R.Y.d 1 2)))).1
    rw [Category.assoc, pOne_comp, hq, HomologicalComplex.liftCycles_i, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- **General characterization of `fixedPointsHomologyCokerIsoAux`.** The homology
projection `homologyπ j` followed by the cokernel identification equals the cycle
section into `F(ker dⱼₗ)` followed by the cokernel projection. This is the
functoriality/naturality input for the degree-1 naturality below. The transparency
option is needed because `(fixedPoints).d j l` is only definitionally (not
`instances`-transparently) equal to `F.map (R.Y.d j l)`, so the standard
`homologyIso`/`cokernelIsoOfEq` rewrites otherwise fail their motive type-check. -/
-- blueprint.tex foundations:acyclic-resolution (proof, coker iso on homologyπ)
lemma homologyπ_comp_cokerIsoAux_hom (i j l : ℕ) (hij : i + 1 = j)
    (hjl : j + 1 = l) (cores : R.Y.X i ⟶ kernel (R.Y.d j l))
    (hcores : cores ≫ kernel.ι (R.Y.d j l) = R.Y.d i j) :
    R.fixedPoints.homologyπ j
        ≫ (R.fixedPointsHomologyCokerIsoAux i j l hij hjl cores hcores).hom
      = (kernel.lift ((Rep.invariantsFunctor k G).map (R.Y.d j l))
            (R.fixedPoints.iCycles j) (R.fixedPoints.iCycles_d j l)
          ≫ (PreservesKernel.iso (Rep.invariantsFunctor k G) (R.Y.d j l)).inv)
        ≫ cokernel.π ((Rep.invariantsFunctor k G).map cores) := by
  unfold fixedPointsHomologyCokerIsoAux
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc]
  rw [show (R.fixedPoints.sc' i j l).homologyIsoCokernelLift
      = (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
          (R.fixedPoints.sc' i j l)).homologyIso from rfl]
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
  dsimp only [ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel]
  rw [π_comp_cokernelIsoOfEq_inv_assoc, cokernelCompIsIso_hom, cokernel.π_desc,
    IsIso.Iso.inv_hom]
  have hpref : (R.fixedPoints.cyclesIsoSc' i j l
          ((ComplexShape.up ℕ).prev_eq' hij) ((ComplexShape.up ℕ).next_eq' hjl)).hom
        ≫ (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
              (R.fixedPoints.sc' i j l)).cyclesIso.hom
      = kernel.lift ((Rep.invariantsFunctor k G).map (R.Y.d j l))
          (R.fixedPoints.iCycles j) (R.fixedPoints.iCycles_d j l) := by
    apply (cancel_mono (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
      (R.fixedPoints.sc' i j l)).i).1
    rw [Category.assoc, ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
      HomologicalComplex.cyclesIsoSc'_hom_iCycles]
    exact (kernel.lift_ι _ _ _).symm
  dsimp only [ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel] at hpref
  rw [reassoc_of% hpref]

/-- Specialisation of `homologyπ_comp_cokerIsoAux_hom` to the degree-1 identification. -/
-- blueprint.tex foundations:acyclic-resolution (proof, degree-1 coker iso on homologyπ)
@[reassoc]
lemma homologyπ_comp_fixedPointsHomologyOneIso_hom :
    R.fixedPoints.homologyπ 1 ≫ R.fixedPointsHomologyOneIso.hom
      = R.pOne ≫ cokernel.π ((Rep.invariantsFunctor k G).map R.augCorestriction) :=
  R.homologyπ_comp_cokerIsoAux_hom 0 1 2 rfl rfl R.augCorestriction (kernel.lift_ι _ _ _)

/-- Specialisation of `homologyπ_comp_cokerIsoAux_hom` to the interior degree-`m+2`
identification `fixedPointsHomologyCokerIso`. -/
-- blueprint.tex foundations:acyclic-resolution (proof, interior coker iso on homologyπ)
@[reassoc]
lemma homologyπ_comp_fixedPointsHomologyCokerIso_hom (m : ℕ) :
    R.fixedPoints.homologyπ (m + 2) ≫ (R.fixedPointsHomologyCokerIso m).hom
      = (kernel.lift ((Rep.invariantsFunctor k G).map (R.Y.d (m + 2) (m + 3)))
            (R.fixedPoints.iCycles (m + 2)) (R.fixedPoints.iCycles_d (m + 2) (m + 3))
          ≫ (PreservesKernel.iso (Rep.invariantsFunctor k G)
              (R.Y.d (m + 2) (m + 3))).inv)
        ≫ cokernel.π ((Rep.invariantsFunctor k G).map (R.seamCorestriction m)) :=
  R.homologyπ_comp_cokerIsoAux_hom (m + 1) (m + 2) (m + 3) rfl rfl
    (R.seamCorestriction m) (kernel.lift_ι _ _ _)

/-- **Base case (degree 0).** The degree-`0` homology of `(Y•)ᴳ` is `Aᴳ`: by
left-exactness of invariants applied to `0 → A → Y⁰ → Y¹`, the cycles in degree `0`
are `F(ker d⁰) = F(A) = (A)ᴳ` and there is no incoming differential. -/
-- blueprint.tex foundations:acyclic-resolution (proof, degree-0 base case Aᴳ)
noncomputable def fixedPointsHomologyZeroIso :
    R.fixedPoints.homology 0 ≅ (Rep.invariantsFunctor k G).obj A := by
  set F := Rep.invariantsFunctor k G with hF
  have hprev : (ComplexShape.up ℕ).prev 0 = 0 := by simp
  have hnext : (ComplexShape.up ℕ).next 0 = 1 := by simp
  have hf : (R.fixedPoints.sc' 0 0 1).f = 0 := by
    change F.map (R.Y.d 0 0) = 0
    rw [R.Y.shape 0 0 (by simp), F.map_zero]
  refine R.fixedPoints.homologyIsoSc' 0 0 1 hprev hnext ≪≫
    ((R.fixedPoints.sc' 0 0 1).asIsoHomologyπ hf).symm ≪≫
    (R.fixedPoints.sc' 0 0 1).cyclesIsoKernel ≪≫
    (PreservesKernel.iso F (R.Y.d 0 1)).symm ≪≫ F.mapIso R.augKernelIso

set_option backward.isDefEq.respectTransparency false in
/-- **Key degree-0 identity for `fixedPointsHomologyZeroIso`.** Post-composing the
degree-0 base isomorphism with the invariants image of the augmentation
`F(aug) : F(A) → F(Y⁰)` recovers the canonical cycles inclusion `iCycles 0`.
This is the heart of the degree-0 naturality: through the base iso the degree-0
cycles are `F(ker d⁰)`, and the augmentation identifies `ker d⁰ ≅ A`
(`augKernelIso`), so `augKernelIso.hom ≫ aug = kernel.ι d⁰`. -/
-- blueprint.tex foundations:acyclic-resolution (degree-0 base iso through the augmentation)
@[reassoc]
lemma homologyπ_fixedPointsHomologyZeroIso_hom_aug :
    R.fixedPoints.homologyπ 0 ≫ R.fixedPointsHomologyZeroIso.hom ≫
      (Rep.invariantsFunctor k G).map R.aug = R.fixedPoints.iCycles 0 := by
  have hprev : (ComplexShape.up ℕ).prev 0 = 0 := by simp
  have hnext : (ComplexShape.up ℕ).next 0 = 1 := by simp
  have hf : (R.fixedPoints.sc' 0 0 1).f = 0 := by
    change (Rep.invariantsFunctor k G).map (R.Y.d 0 0) = 0
    rw [R.Y.shape 0 0 (by simp), Functor.map_zero]
  have haug : R.augKernelIso.hom ≫ R.aug = kernel.ι (R.Y.d 0 1) := by
    have := R.aug_mono
    have h := IsLimit.conePointUniqueUpToIso_hom_comp
        (kernelIsKernel (R.Y.d 0 1)) R.exact_zero.fIsKernel WalkingParallelPair.zero
    simp only [Fork.app_zero_eq_ι, Fork.ι_ofι] at h
    exact h
  change R.fixedPoints.homologyπ 0 ≫
      (R.fixedPoints.homologyIsoSc' 0 0 1 hprev hnext ≪≫
        ((R.fixedPoints.sc' 0 0 1).asIsoHomologyπ hf).symm ≪≫
          (R.fixedPoints.sc' 0 0 1).cyclesIsoKernel ≪≫
            (PreservesKernel.iso (Rep.invariantsFunctor k G) (R.Y.d 0 1)).symm ≪≫
              (Rep.invariantsFunctor k G).mapIso R.augKernelIso).hom ≫
        (Rep.invariantsFunctor k G).map R.aug = R.fixedPoints.iCycles 0
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    ShortComplex.homologyπ_comp_asIsoHomologyπ_inv_assoc]
  rw [← Functor.map_comp, haug]
  erw [PreservesKernel.iso_inv_ι]
  have h2 : (R.fixedPoints.sc' 0 0 1).cyclesIsoKernel.hom ≫
      kernel.ι ((Rep.invariantsFunctor k G).map (R.Y.d 0 1))
      = (R.fixedPoints.sc' 0 0 1).iCycles := by
    rw [(R.fixedPoints.sc' 0 0 1).cyclesIsoKernel_hom]
    exact kernel.lift_ι _ _ _
  rw [h2]
  exact HomologicalComplex.cyclesIsoSc'_hom_iCycles _ _ _ _ _ _

/-!
### Low-degree identification: `H¹(G, X₁) ≅ coker` of the invariants map

The blueprint proof of `foundations:acyclic-resolution` (blueprint.tex,
`\label{foundations:acyclic-resolution}`, proof around line 719) uses that, for a
short exact sequence `0 → X₁ →f X₂ →g X₃ → 0` with `H¹(G, X₂) = 0`, the segment
```
H⁰(G, X₂) →g* H⁰(G, X₃) →[δ] H¹(G, X₁) → H¹(G, X₂) = 0
```
of the long exact sequence exhibits the connecting map `δ` as a **cokernel** of the
degree-`0` map `g* : H⁰(G, X₂) → H⁰(G, X₃)`. Transporting the source and target of
`g*` along `groupCohomology.H0Iso` (`H⁰(G, -) ≅ (-)ᴳ`) turns `g*` into the
invariants map `(X₂)ᴳ → (X₃)ᴳ` (`groupCohomology.map_id_comp_H0Iso_hom`), giving
```
H¹(G, X₁) ≅ coker( (X₂)ᴳ → (X₃)ᴳ ).
```

**Indexing note.** For the *interior* seam SES `0 → Kᵐ⁺¹ → Yᵐ⁺¹ → Kᵐ⁺² → 0`
(`interiorSeamShortComplex m`, so `X₁ = seam m = Kᵐ⁺¹`, `X₃ = seam (m+1) = Kᵐ⁺²`)
this identifies `H¹(G, seam m)` — exactly the target named in the description's
segment `H⁰(Yᵐ⁺¹) → H⁰(seam (m+1)) →[δ] H¹(seam m)`. For the *augmentation* seam
SES `0 → A → Y⁰ → K¹ → 0` (`X₁ = A`) it identifies `H¹(G, A)`. (The task title's
`seam (m+1)` / `seam 0` phrasing refers to the seam SES being used, whose `δ`
lands in `H¹` of its `X₁`.) These are precisely the two low-degree inputs the
assembly task `foundations-8-1-1-4-3` composes with `dimShiftIso`.
-/

/-- For a short exact sequence `0 → X₁ → X₂ →g X₃ → 0` of `G`-modules with
`H¹(G, X₂) = 0`, the connecting map exhibits `H¹(G, X₁)` as the cokernel of the
invariants map `gᴳ : (X₂)ᴳ → (X₃)ᴳ`:
`H¹(G, X₁) ≅ coker( (Rep.invariantsFunctor k G).map g )`.

Proof: the LES segment `H⁰(G,X₂) →g* H⁰(G,X₃) →[δ] H¹(G,X₁) → H¹(G,X₂)=0` is exact
at `H⁰(G,X₃)` (`groupCohomology.mapShortComplex₃_exact`) and `δ` is epi
(`groupCohomology.epi_δ_of_isZero` from `H¹(G,X₂)=0`), so `δ` is a cokernel of the
degree-`0` map `g*` (`ShortComplex.Exact.gIsCokernel`); `groupCohomology.H0Iso`
intertwines `g*` with the invariants map `gᴳ`
(`groupCohomology.map_id_comp_H0Iso_hom`), so `cokernel g* ≅ cokernel gᴳ`
(`cokernel.mapIso`). -/
-- blueprint.tex foundations:acyclic-resolution (proof ~line 719: δ is a cokernel)
noncomputable def h1CokerIso {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    (h1 : IsZero (groupCohomology X.X₂ 1)) :
    groupCohomology X.X₁ 1 ≅ cokernel ((Rep.invariantsFunctor k G).map X.g) :=
  -- `δ = SC.g` is epi because `H¹(X₂) = 0`; exactness at `H⁰(X₃)` makes `δ` a
  -- cokernel of the degree-`0` map `g*` (`gIsCokernel`), then transport along
  -- `H0Iso` to the invariants map `gᴳ` (`cokernel.mapIso`).
  haveI : Epi (groupCohomology.mapShortComplex₃ hX (i := 0) (j := 1) rfl).g :=
    groupCohomology.epi_δ_of_isZero hX 0 h1
  IsColimit.coconePointUniqueUpToIso
      (groupCohomology.mapShortComplex₃_exact hX (i := 0) (j := 1) rfl).gIsCokernel
      (cokernelIsCokernel (groupCohomology.mapShortComplex₃ hX (i := 0) (j := 1) rfl).f) ≪≫
    cokernel.mapIso (groupCohomology.mapShortComplex₃ hX (i := 0) (j := 1) rfl).f
      ((Rep.invariantsFunctor k G).map X.g)
      (groupCohomology.H0Iso X.X₂) (groupCohomology.H0Iso X.X₃)
      (groupCohomology.map_id_comp_H0Iso_hom X.g)

set_option backward.isDefEq.respectTransparency false in
lemma les_delta_comp_h1CokerIso_hom {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    (h1 : IsZero (groupCohomology X.X₂ 1)) :
    groupCohomology.δ hX 0 1 rfl ≫ (h1CokerIso hX h1).hom
      = (groupCohomology.H0Iso X.X₃).hom
          ≫ cokernel.π ((Rep.invariantsFunctor k G).map X.g) := by
  have : Epi (groupCohomology.mapShortComplex₃ hX (i := 0) (j := 1) rfl).g :=
    groupCohomology.epi_δ_of_isZero hX 0 h1
  unfold h1CokerIso
  rw [Iso.trans_hom, ← Category.assoc]
  have hfac : groupCohomology.δ hX 0 1 rfl ≫ (IsColimit.coconePointUniqueUpToIso
      (groupCohomology.mapShortComplex₃_exact hX (i := 0) (j := 1) rfl).gIsCokernel
      (cokernelIsCokernel
        (groupCohomology.mapShortComplex₃ hX (i := 0) (j := 1) rfl).f)).hom
      = cokernel.π (groupCohomology.mapShortComplex₃ hX (i := 0) (j := 1) rfl).f :=
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (groupCohomology.mapShortComplex₃_exact hX (i := 0) (j := 1) rfl).gIsCokernel
      (cokernelIsCokernel (groupCohomology.mapShortComplex₃ hX (i := 0) (j := 1) rfl).f)
      WalkingParallelPair.one
  rw [hfac, cokernel.mapIso_hom]
  simp only [cokernel.map]
  exact cokernel.π_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- **Inverse-side form of `les_delta_comp_h1CokerIso_hom`.** Since `δ = groupCohomology.δ hX 0 1`
is epi and `h1CokerIso hX h1` is an isomorphism, the characterisation
`δ ≫ h1CokerIso.hom = H0Iso(X₃).hom ≫ cokernel.π` rearranges to an identity on the
cokernel side, transporting the cokernel projection back through `h1CokerIso.inv`.
This is the form needed to compare the *horizontal* seam connecting map against the
interior identification `interiorH1CokerIso.inv` (crux
`seamδ_comp_interiorH1CokerIso_eq_seamZigZagOne`), where `.hom` cannot be evaluated
on a general 1-cocycle class but `.inv` post-composed with `δ` can. -/
-- blueprint.tex foundations:acyclic-resolution (δ is a cokernel: inverse-side form)
lemma cokernelπ_comp_h1CokerIso_inv {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    (h1 : IsZero (groupCohomology X.X₂ 1)) :
    cokernel.π ((Rep.invariantsFunctor k G).map X.g) ≫ (h1CokerIso hX h1).inv
      = (groupCohomology.H0Iso X.X₃).inv ≫ groupCohomology.δ hX 0 1 rfl := by
  rw [← cancel_mono (h1CokerIso hX h1).hom]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id, Category.comp_id, les_delta_comp_h1CokerIso_hom hX h1,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **Naturality of `h1CokerIso`.** A morphism of short exact sequences of
`G`-modules `φ : X ⟶ X'`, with `H¹(G, X.X₂) = 0` and `H¹(G, X'.X₂) = 0`, induces a
commuting square intertwining the low-degree identifications `h1CokerIso` with the
cokernel map induced by `φ`:
`(map φ.τ₁ 1) ≫ h1CokerIso hX' h1' = h1CokerIso hX h1 ≫ cokernel.map (φ.τ₂) (φ.τ₃)`.
This is the first of the three ingredients from which the degree-`1` δ-square
`δ_naturality_one` is assembled.

The proof cancels the epimorphism `δ = groupCohomology.δ hX 0 1` on the left (epi since
`H¹(X.X₂) = 0`), rewrites the two vertical maps via `les_delta_comp_h1CokerIso_hom`,
and uses naturality of `δ` (`groupCohomology.δ_naturality`) and of `H0Iso`
(`map_id_comp_H0Iso_hom`) together with the cokernel factorisation
`cokernel.π ≫ cokernel.map = q ≫ cokernel.π`. -/
-- blueprint.tex foundations:acyclic-resolution (proof ~line 719: H¹ ≅ coker is natural)
lemma h1CokerIso_naturality {X X' : ShortComplex (Rep k G)}
    (hX : X.ShortExact) (hX' : X'.ShortExact)
    (h1 : IsZero (groupCohomology X.X₂ 1)) (h1' : IsZero (groupCohomology X'.X₂ 1))
    (φ : X ⟶ X') :
    groupCohomology.map (MonoidHom.id G) φ.τ₁ 1 ≫ (h1CokerIso hX' h1').hom
      = (h1CokerIso hX h1).hom
        ≫ cokernel.map ((Rep.invariantsFunctor k G).map X.g)
            ((Rep.invariantsFunctor k G).map X'.g)
            ((Rep.invariantsFunctor k G).map φ.τ₂)
            ((Rep.invariantsFunctor k G).map φ.τ₃)
            (by simp only [← Functor.map_comp, φ.comm₂₃]) := by
  have : Epi (groupCohomology.δ hX 0 1 rfl) := groupCohomology.epi_δ_of_isZero hX 0 h1
  rw [← cancel_epi (groupCohomology.δ hX 0 1 rfl)]
  rw [← Category.assoc (groupCohomology.δ hX 0 1 rfl),
    groupCohomology.δ_naturality hX hX' φ 0 1 rfl,
    Category.assoc, les_delta_comp_h1CokerIso_hom hX' h1',
    ← Category.assoc (groupCohomology.δ hX 0 1 rfl), les_delta_comp_h1CokerIso_hom hX h1]
  simp only [cokernel.map, Category.assoc, groupCohomology.map_id_comp_H0Iso_hom_assoc,
    Iso.cancel_iso_hom_left]
  exact (cokernel.π_desc _ _ _).symm

/-- **Interior low-degree identification.** For the interior seam SES
`0 → Kᵐ⁺¹ → Yᵐ⁺¹ → Kᵐ⁺² → 0` (`interiorSeamShortComplex m`), the connecting map
exhibits `H¹(G, seam m)` as the cokernel of the invariants map
`(Yᵐ⁺¹)ᴳ → (seam (m+1))ᴳ` induced by the seam corestriction. This is the
segment `H⁰(Yᵐ⁺¹) → H⁰(seam (m+1)) →[δ] H¹(seam m) → H¹(Yᵐ⁺¹)=0` of the LES, with
`H¹(G, Yᵐ⁺¹) = 0` from `R.acyclic (m+1) 0`. -/
-- blueprint.tex foundations:acyclic-resolution (proof ~line 719: interior H¹ ≅ coker)
noncomputable def interiorH1CokerIso (m : ℕ) :
    groupCohomology (R.seam m) 1 ≅
      cokernel ((Rep.invariantsFunctor k G).map (R.seamCorestriction m)) :=
  h1CokerIso (R.interiorSeamShortComplex_shortExact m) (R.acyclic (m + 1) 0)

/-- **Interior inverse-side identification.** Specialisation of
`cokernelπ_comp_h1CokerIso_inv` to the interior seam SES
`0 → seam m → Yᵐ⁺¹ → seam (m+1) → 0`.  It transports the cokernel projection
`(Yᵐ⁺¹)ᴳ → coker(F seamCorestriction m)` back through `interiorH1CokerIso.inv`,
identifying it with `H0Iso(seam (m+1)).inv ≫ δ_interior`.  This is the exact
target-side rewrite needed by the crux
`seamδ_comp_interiorH1CokerIso_eq_seamZigZagOne`: it turns `interiorH1CokerIso.hom`
(which cannot be evaluated on a general 1-cocycle class) into `.inv` post-composed
with the interior connecting map `δ`, whose action on cocycles is computable. -/
-- blueprint.tex foundations:acyclic-resolution (interior δ is a cokernel: inverse-side form)
lemma cokernelπ_comp_interiorH1CokerIso_inv (m : ℕ) :
    cokernel.π ((Rep.invariantsFunctor k G).map (R.seamCorestriction m))
        ≫ (R.interiorH1CokerIso m).inv
      = (groupCohomology.H0Iso (R.seam (m + 1))).inv
          ≫ groupCohomology.δ (R.interiorSeamShortComplex_shortExact m) 0 1 rfl :=
  cokernelπ_comp_h1CokerIso_inv (R.interiorSeamShortComplex_shortExact m)
    (R.acyclic (m + 1) 0)

/-- **Augmentation low-degree identification.** For the augmentation seam SES
`0 → A → Y⁰ → K¹ → 0` (`augSeamShortComplex`), the connecting map exhibits
`H¹(G, A)` as the cokernel of the invariants map `(Y⁰)ᴳ → (seam 0)ᴳ` induced by the
augmentation corestriction. This is the segment
`H⁰(Y⁰) → H⁰(seam 0) →[δ] H¹(A) → H¹(Y⁰)=0` of the LES, with `H¹(G, Y⁰) = 0` from
`R.acyclic 0 0`. -/
-- blueprint.tex foundations:acyclic-resolution (proof ~line 719: augmentation H¹ ≅ coker)
noncomputable def augH1CokerIso :
    groupCohomology A 1 ≅
      cokernel ((Rep.invariantsFunctor k G).map R.augCorestriction) :=
  h1CokerIso R.augSeamShortComplex_shortExact (R.acyclic 0 0)

end AcyclicResolution

/-- **Cohomology from an acyclic resolution (ordinary range).** For a resolution
`0 → A → Y⁰ → Y¹ → ⋯` of a `G`-module `A` by acyclic `G`-modules, there is a
canonical isomorphism `Hⁿ(G, A) ≅ Hⁿ((Y•)ᴳ)` for every `n`.

Proof (dimension shift along the seam short exact sequences
`0 → Kᵐ⁻¹ → Yᵐ⁻¹ → Kᵐ → 0` via `foundations:les`), assembled by cases on `n`:

* `n = 0`: `groupCohomology.H0Iso` (`H⁰(G,A) ≅ Aᴳ`) composed with the degree-0
  base case `fixedPointsHomologyZeroIso` (`H₀((Y•)ᴳ) ≅ Aᴳ`).
* `n = 1`: the augmentation-seam cokernel iso `augH1CokerIso`
  (`H¹(G,A) ≅ coker`) composed with `fixedPointsHomologyOneIso`
  (`H₁((Y•)ᴳ) ≅ coker`).
* `n = m + 2`: `dimShiftIso R m` (`Hᵐ⁺²(G,A) ≅ H¹(G, seam m)`) composed with
  `interiorH1CokerIso` (`H¹(G, seam m) ≅ coker`) and
  `fixedPointsHomologyCokerIso` (`Hᵐ⁺²((Y•)ᴳ) ≅ coker`). -/
-- blueprint.tex foundations:acyclic-resolution (Prop., ordinary range)
noncomputable def acyclicResolutionCohomologyIso
    {A : Rep k G} (R : AcyclicResolution A) : (n : ℕ) →
    (groupCohomology A n ≅ R.fixedPoints.homology n)
  | 0 => groupCohomology.H0Iso A ≪≫ R.fixedPointsHomologyZeroIso.symm
  | 1 =>
      -- **Global sign twist (n ≥ 1).**  The degree-0 resolution-comparison δ-square is
      -- genuinely signed (`augZZ_les_δ_zero_residual_signed`); to keep `δ_naturality`
      -- uniformly *unsigned* we twist every branch `n ≥ 1` by `(-1)` (`signIso 1`),
      -- leaving the `n = 0` branch untwisted.  Choosing the twist sign `c(0)=0`,
      -- `c(k)=1` (`k ≥ 1`) flips exactly the degree-0 square (odd parity difference
      -- `c(1)-c(0)=1`) while preserving every `n ≥ 1` square (even difference `0`),
      -- in the same spirit as the existing `triSign`/`dimShiftIso` twist for `n ≥ 2`.
      (R.augH1CokerIso ≪≫ R.fixedPointsHomologyOneIso.symm) ≪≫
        AcyclicResolution.signIso 1 (R.fixedPoints.homology 1)
  | (m + 2) =>
      (R.dimShiftIso m ≪≫ R.interiorH1CokerIso m ≪≫
        (R.fixedPointsHomologyCokerIso m).symm) ≪≫
        AcyclicResolution.signIso 1 (R.fixedPoints.homology (m + 2))

/-!
### Fixed-point short-exact-sequence infrastructure (δ-naturality)

To state and prove δ-naturality of `acyclicResolutionCohomologyIso` we need, for a
short exact sequence of coefficients `0 → A₁ → A₂ → A₃ → 0` together with a
compatible short exact sequence of acyclic resolutions, the induced short exact
sequence of fixed-point (invariants) complexes and its connecting homomorphism.
-/

/-- For a short exact sequence `0 → X₁ →f X₂ →g X₃ → 0` of `G`-modules with
`H¹(G, X₁) = 0`, applying the invariants functor `F = Rep.invariantsFunctor k G`
yields a short exact sequence `0 → (X₁)ᴳ → (X₂)ᴳ → (X₃)ᴳ → 0` of `k`-modules.

Mono and exactness at the middle are the left-exactness of the right adjoint `F`
(`F.IsRightAdjoint`, hence `PreservesMonomorphisms`; the middle exactness is
transported from `groupCohomology.mapShortComplex₂_exact` along `H0Iso`). Epi of
`gᴳ` uses acyclicity `H¹(G, X₁) = 0`: the group-cohomology LES segment
`H⁰(X₂) →g* H⁰(X₃) →δ H¹(X₁) = 0` (`mapShortComplex₃`, `Exact.epi_f`) makes `g*`
epi, and `groupCohomology.H0Iso` naturality (`map_id_comp_H0Iso_hom`) transports
this to `gᴳ`. -/
-- blueprint.tex foundations:acyclic-resolution (invariants of an SES with H¹(X₁)=0)
lemma invariantsShortExact_of_h1_isZero {T : ShortComplex (Rep k G)}
    (hT : T.ShortExact) (h1 : IsZero (groupCohomology T.X₁ 1)) :
    (T.map (Rep.invariantsFunctor k G)).ShortExact := by
  have := hT.mono_f
  -- The H⁰ short complex `H⁰(X₁) → H⁰(X₂) → H⁰(X₃)` is isomorphic to the invariants
  -- short complex via `groupCohomology.H0Iso` (naturality `map_id_comp_H0Iso_hom`).
  let e : groupCohomology.mapShortComplex₂ T 0 ≅ T.map (Rep.invariantsFunctor k G) :=
    ShortComplex.isoMk (groupCohomology.H0Iso T.X₁) (groupCohomology.H0Iso T.X₂)
      (groupCohomology.H0Iso T.X₃)
      (groupCohomology.map_id_comp_H0Iso_hom T.f).symm
      (groupCohomology.map_id_comp_H0Iso_hom T.g).symm
  -- `δ : H⁰(X₃) → H¹(X₁)` vanishes because `H¹(X₁) = 0`.
  have hδ : groupCohomology.δ hT 0 1 rfl = 0 := h1.eq_zero_of_tgt _
  -- Hence `g* : H⁰(X₂) → H⁰(X₃)` is epi (LES exactness at `H⁰(X₃)`).
  have hepi0 : Epi (groupCohomology.map (MonoidHom.id G) T.g 0) :=
    (groupCohomology.mapShortComplex₃_exact hT (i := 0) (j := 1) rfl).epi_f hδ
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · -- Middle exactness transported from the (left-exact) H⁰ short complex.
    exact ShortComplex.exact_of_iso e (groupCohomology.mapShortComplex₂_exact hT 0)
  · -- `F` preserves monos (right adjoint).
    exact (Rep.invariantsFunctor k G).map_mono T.f
  · -- Transport epi of `g*` to `gᴳ` along `H0Iso` naturality.
    have := hepi0
    change Epi ((Rep.invariantsFunctor k G).map T.g)
    have h2 : Epi ((groupCohomology.H0Iso T.X₂).hom ≫
        (Rep.invariantsFunctor k G).map T.g) := by
      rw [← groupCohomology.map_id_comp_H0Iso_hom T.g]
      exact @epi_comp _ _ _ _ _ (groupCohomology.map (MonoidHom.id G) T.g 0) hepi0
        (groupCohomology.H0Iso T.X₃).hom inferInstance
    exact @epi_of_epi _ _ _ _ _ (groupCohomology.H0Iso T.X₂).hom
      ((Rep.invariantsFunctor k G).map T.g) h2

/-- **A short exact sequence of acyclic resolutions.** The datum tying a short
exact sequence of coefficients `X : 0 → X₁ → X₂ → X₃ → 0` (`hX : X.ShortExact`) to
a compatible short exact sequence of `AcyclicResolution`s `R₁, R₂, R₃` for the
three terms: maps of the underlying complexes `f, g` with `f ≫ g = 0`, termwise
short-exactness of `0 → Y•₁ → Y•₂ → Y•₃ → 0`, and the two augmentation
compatibility squares. This is the input for δ-naturality of
`acyclicResolutionCohomologyIso`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: SES of resolutions)
structure AcyclicResolutionSES where
  /-- The short exact sequence of coefficients `0 → X₁ → X₂ → X₃ → 0`. -/
  X : ShortComplex (Rep k G)
  /-- `X` is short exact. -/
  hX : X.ShortExact
  /-- An acyclic resolution of `X₁`. -/
  R₁ : AcyclicResolution X.X₁
  /-- An acyclic resolution of `X₂`. -/
  R₂ : AcyclicResolution X.X₂
  /-- An acyclic resolution of `X₃`. -/
  R₃ : AcyclicResolution X.X₃
  /-- The map of complexes `Y•₁ → Y•₂`. -/
  f : R₁.Y ⟶ R₂.Y
  /-- The map of complexes `Y•₂ → Y•₃`. -/
  g : R₂.Y ⟶ R₃.Y
  /-- The composite `Y•₁ → Y•₂ → Y•₃` vanishes. -/
  fg : f ≫ g = 0
  /-- The degree-`m` sequence `0 → Y₁ᵐ → Y₂ᵐ → Y₃ᵐ → 0` is short exact. -/
  termwise_shortExact : ∀ m : ℕ,
    (ShortComplex.mk (f.f m) (g.f m)
      (by rw [← HomologicalComplex.comp_f, fg]; simp)).ShortExact
  /-- Augmentation compatibility square for `f`: `A₁ → Y₁⁰ → Y₂⁰` equals
  `A₁ → A₂ → Y₂⁰`. -/
  aug_compat_f : R₁.aug ≫ f.f 0 = X.f ≫ R₂.aug
  /-- Augmentation compatibility square for `g`: `A₂ → Y₂⁰ → Y₃⁰` equals
  `A₂ → A₃ → Y₃⁰`. -/
  aug_compat_g : R₂.aug ≫ g.f 0 = X.g ≫ R₃.aug

namespace AcyclicResolutionSES

variable (S : AcyclicResolutionSES (k := k) (G := G))

/-- The induced short complex of fixed-point (invariants) complexes
`(Y•₁)ᴳ → (Y•₂)ᴳ → (Y•₃)ᴳ`, obtained by applying the invariants functor termwise
(via `Functor.mapHomologicalComplex`) to `f` and `g`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: fixed-point SES)
noncomputable def fixedPointsShortComplex : ShortComplex (CochainComplex (ModuleCat k) ℕ) :=
  ShortComplex.mk
    (((Rep.invariantsFunctor k G).mapHomologicalComplex (ComplexShape.up ℕ)).map S.f)
    (((Rep.invariantsFunctor k G).mapHomologicalComplex (ComplexShape.up ℕ)).map S.g)
    (by rw [← Functor.map_comp, S.fg, Functor.map_zero])

/-- The induced short complex of fixed-point complexes is short exact.

By `HomologicalComplex.shortExact_of_degreewise_shortExact`, it suffices to check
short-exactness in each degree `m`, where the sequence is the invariants of the
degree-`m` short exact sequence of representations `0 → Y₁ᵐ → Y₂ᵐ → Y₃ᵐ → 0`
(`termwise_shortExact m`); this is short exact by `invariantsShortExact_of_h1_isZero`
using acyclicity `R₁.acyclic m 0` (`H¹(G, Y₁ᵐ) = 0`). -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: fixed-point SES exact)
lemma fixedPointsShortComplex_shortExact : S.fixedPointsShortComplex.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro m
  exact invariantsShortExact_of_h1_isZero (S.termwise_shortExact m) (S.R₁.acyclic m 0)

/-- **LHS row short exact.** The short complex of inhomogeneous-cochains complexes
`0 → C•(G,X₁) → C•(G,X₂) → C•(G,X₃) → 0`, i.e. `S.X.map (cochainsFunctor k G)`,
is short exact.  This is the coefficient-SES row of the δ-naturality comparison,
furnished directly by `groupCohomology.map_cochainsFunctor_shortExact`; the
fixed-point-SES row is `fixedPointsShortComplex_shortExact` above.

Together these are the "both rows short exact" deliverable of the SES-of-complexes
comparison; they feed the connecting maps `groupCohomology.δ S.hX` (cochains side) and
`S.δ_fp` (fixed-point side) whose δ-naturality is proved (via the seam/snake
route) in `δ_naturality`.

**On the SES-morphism φ.**  The plan for this comparison originally asked for a
*chain-level* `ShortComplex`-morphism
`φ : S.X.map (cochainsFunctor k G) ⟶ S.fixedPointsShortComplex` with components
the per-resolution chain maps `Rᵢ.comparisonChainMap`.  Over a general
commutative base ring `k` no such canonical chain map `cochains(A) ⟶ (Y•)ᴳ`
exists (see the section note at `comparisonHomologyIso`: it would need a
chain-level homotopy inverse of the quasi-iso `fixedPointsToTotal`, which does
not exist in general), so `comparisonChainMap` is deliberately not introduced and
neither is the direct `φ`.  The comparison is realised on cohomology by
`comparisonHomologyIso`, and the δ-square relating `groupCohomology.δ` and `δ_fp` is proved
directly in `δ_naturality` without a chain-level `φ`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: coefficient SES exact)
lemma cochainsShortComplex_shortExact :
    (S.X.map (groupCohomology.cochainsFunctor k G)).ShortExact :=
  groupCohomology.map_cochainsFunctor_shortExact S.hX

/-- The connecting homomorphism `Hⁿ((Y•₃)ᴳ) ⟶ Hʲ((Y•₁)ᴳ)` (`j = n + 1`) of the
fixed-point short exact sequence, i.e. `ShortComplex.ShortExact.δ` applied to
`fixedPointsShortComplex_shortExact`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: fixed-point δ)
noncomputable def δ_fp (n j : ℕ) (hnj : (ComplexShape.up ℕ).Rel n j) :
    S.R₃.fixedPoints.homology n ⟶ S.R₁.fixedPoints.homology j :=
  S.fixedPointsShortComplex_shortExact.δ n j hnj

/-!
### Induced seam short exact sequence and the intermediate connecting maps

The `n = m+2` δ-square of `δ_naturality` is pasted across two intermediate
connecting maps living on the *seam* of `S`: one on `H¹(G, seam)` (target of
`dimShiftIso`) and one on the invariants cokernel (target of `interiorH1CokerIso`,
matched against `δ_fp` through `fixedPointsHomologyCokerIso`). Both are built from
the short exact sequence of seam objects induced by the coefficient SES.
-/

/-- The map on seam objects `seam₁ m ⟶ seam₂ m` induced by the chain map `S.f`.
Since `S.f` commutes with the differentials, it restricts to the seam kernels
`seam_i m = ker(Rᵢ.Y.d (m+1) (m+2))`. Built with `kernel.lift`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: induced seam map f)
noncomputable def seamMapF (m : ℕ) : S.R₁.seam m ⟶ S.R₂.seam m :=
  kernel.lift (S.R₂.Y.d (m + 1) (m + 2))
    (kernel.ι (S.R₁.Y.d (m + 1) (m + 2)) ≫ S.f.f (m + 1))
    (by rw [Category.assoc, S.f.comm (m + 1) (m + 2), ← Category.assoc,
        kernel.condition, zero_comp])

/-- The map on seam objects `seam₂ m ⟶ seam₃ m` induced by the chain map `S.g`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: induced seam map g)
noncomputable def seamMapG (m : ℕ) : S.R₂.seam m ⟶ S.R₃.seam m :=
  kernel.lift (S.R₃.Y.d (m + 1) (m + 2))
    (kernel.ι (S.R₂.Y.d (m + 1) (m + 2)) ≫ S.g.f (m + 1))
    (by rw [Category.assoc, S.g.comm (m + 1) (m + 2), ← Category.assoc,
        kernel.condition, zero_comp])

@[simp] lemma seamMapF_comp_kernelι (m : ℕ) :
    S.seamMapF m ≫ kernel.ι (S.R₂.Y.d (m + 1) (m + 2))
      = kernel.ι (S.R₁.Y.d (m + 1) (m + 2)) ≫ S.f.f (m + 1) :=
  kernel.lift_ι _ _ _

@[simp] lemma seamMapG_comp_kernelι (m : ℕ) :
    S.seamMapG m ≫ kernel.ι (S.R₃.Y.d (m + 1) (m + 2))
      = kernel.ι (S.R₂.Y.d (m + 1) (m + 2)) ≫ S.g.f (m + 1) :=
  kernel.lift_ι _ _ _

/-- The induced seam maps compose to zero, from `S.fg`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: seam maps compose to 0)
lemma seamMapF_comp_seamMapG (m : ℕ) : S.seamMapF m ≫ S.seamMapG m = 0 := by
  apply (cancel_mono (kernel.ι (S.R₃.Y.d (m + 1) (m + 2)))).1
  rw [Category.assoc, seamMapG_comp_kernelι, ← Category.assoc, seamMapF_comp_kernelι,
    Category.assoc, zero_comp]
  have hfg : S.f.f (m + 1) ≫ S.g.f (m + 1) = 0 := by
    rw [← HomologicalComplex.comp_f, S.fg]; simp
  rw [hfg, comp_zero]

/-- The **induced seam short complex** `0 → seam₁ m → seam₂ m → seam₃ m → 0`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: seam short complex)
noncomputable def seamShortComplex (m : ℕ) : ShortComplex (Rep k G) :=
  ShortComplex.mk (S.seamMapF m) (S.seamMapG m) (S.seamMapF_comp_seamMapG m)

/-- The induced seam short complex `0 → seam₁ m → seam₂ m → seam₃ m → 0` is short
exact.

Mono of `seamMapF` is proved here directly: `seamMapF ≫ kernel.ι = kernel.ι ≫ f`
is mono (composite of monos, `S.f.f (m+1)` mono by `termwise_shortExact (m+1)`),
hence `seamMapF` is mono. The middle exactness and epi of `seamMapG` are the
snake/kernel argument on the map of termwise SESs between rows `m+1` and `m+2`
(using `termwise_shortExact` and acyclicity `R₁.acyclic`); this glue is deferred
to its own child task. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: seam SES exact)
lemma seamShortComplex_shortExact (m : ℕ) : (S.seamShortComplex m).ShortExact := by
  have hmono : Mono (S.seamMapF m) := by
    -- Mono of `seamMapF` from termwise mono of `S.f`.
    have h1 : Mono (S.f.f (m + 1)) := (S.termwise_shortExact (m + 1)).mono_f
    have hcomp : Mono (S.seamMapF m ≫ kernel.ι (S.R₂.Y.d (m + 1) (m + 2))) := by
      rw [seamMapF_comp_kernelι]; exact mono_comp _ _
    exact mono_of_mono (S.seamMapF m) (kernel.ι (S.R₂.Y.d (m + 1) (m + 2)))
  -- Middle exactness at `seam₂ m` and epi of `seamMapG` by a refinement
  -- diagram chase on the map of termwise short exact sequences between the
  -- outgoing differentials `d (m+1) (m+2)` of rows `m+1` and `m+2`, using
  -- acyclicity of `R₁` (`exact_succ (m+1)`) for the epi step.
  -- blueprint.tex foundations:acyclic-resolution (δ-naturality: seam SES exact, snake)
  have hexact : (S.seamShortComplex m).Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x₂ hx₂
    change A ⟶ S.R₂.seam m at x₂
    have hxg : x₂ ≫ S.seamMapG m = 0 := hx₂
    have key : (x₂ ≫ kernel.ι (S.R₂.Y.d (m + 1) (m + 2))) ≫ S.g.f (m + 1) = 0 := by
      rw [Category.assoc, ← S.seamMapG_comp_kernelι m, ← Category.assoc, hxg, zero_comp]
    obtain ⟨A', π, hπ, x₁', hx₁'⟩ :=
      (S.termwise_shortExact (m + 1)).exact.exact_up_to_refinements
        (x₂ ≫ kernel.ι (S.R₂.Y.d (m + 1) (m + 2))) key
    change A' ⟶ S.R₁.Y.X (m + 1) at x₁'
    have hx₁'' : π ≫ (x₂ ≫ kernel.ι (S.R₂.Y.d (m + 1) (m + 2)))
        = x₁' ≫ S.f.f (m + 1) := hx₁'
    -- `x₁'` is a cocycle: `x₁' ≫ d₁ = 0` (using `f (m+2)` mono).
    have hx₁d : x₁' ≫ S.R₁.Y.d (m + 1) (m + 2) = 0 := by
      have : Mono (S.f.f (m + 2)) := (S.termwise_shortExact (m + 2)).mono_f
      apply (cancel_mono (S.f.f (m + 2))).1
      rw [Category.assoc, ← S.f.comm (m + 1) (m + 2), ← Category.assoc, ← hx₁'']
      simp [kernel.condition]
    refine ⟨A', π, hπ, kernel.lift (S.R₁.Y.d (m + 1) (m + 2)) x₁' hx₁d, ?_⟩
    change π ≫ x₂ = kernel.lift (S.R₁.Y.d (m + 1) (m + 2)) x₁' hx₁d ≫ S.seamMapF m
    apply (cancel_mono (kernel.ι (S.R₂.Y.d (m + 1) (m + 2)))).1
    simp only [Category.assoc, S.seamMapF_comp_kernelι m]
    rw [← Category.assoc (kernel.lift _ _ _), kernel.lift_ι]
    exact hx₁''
  have hepi : Epi (S.seamMapG m) := by
    rw [epi_iff_surjective_up_to_refinements]
    intro A z
    have : Epi (S.g.f (m + 1)) := (S.termwise_shortExact (m + 1)).epi_g
    obtain ⟨A₁, π₁, hπ₁, y, hy⟩ :=
      surjective_up_to_refinements_of_epi (S.g.f (m + 1))
        (z ≫ kernel.ι (S.R₃.Y.d (m + 1) (m + 2)))
    -- `y ≫ d₂` maps to `0` under `g (m+2)`, hence lifts along `f (m+2)`.
    have hyd : (y ≫ S.R₂.Y.d (m + 1) (m + 2)) ≫ S.g.f (m + 2) = 0 := by
      rw [Category.assoc, ← S.g.comm (m + 1) (m + 2), ← Category.assoc, ← hy]
      simp [kernel.condition]
    obtain ⟨A₂, π₂, hπ₂, w, hw⟩ :=
      (S.termwise_shortExact (m + 2)).exact.exact_up_to_refinements
        (y ≫ S.R₂.Y.d (m + 1) (m + 2)) hyd
    change A₂ ⟶ S.R₁.Y.X (m + 2) at w
    have hw' : π₂ ≫ (y ≫ S.R₂.Y.d (m + 1) (m + 2)) = w ≫ S.f.f (m + 2) := hw
    -- `w` is a cocycle in degree `m+2` of `R₁` (using `f (m+3)` mono).
    have hwd : w ≫ S.R₁.Y.d (m + 2) (m + 3) = 0 := by
      have : Mono (S.f.f (m + 3)) := (S.termwise_shortExact (m + 3)).mono_f
      apply (cancel_mono (S.f.f (m + 3))).1
      rw [Category.assoc, ← S.f.comm (m + 2) (m + 3), ← Category.assoc, ← hw']
      simp [HomologicalComplex.d_comp_d]
    -- Acyclicity of `R₁`: the cocycle `w` is a coboundary, `π₃ ≫ w = u ≫ d₁`.
    have hR₁exact : (S.R₁.Y.sc' (m + 1) (m + 2) (m + 3)).Exact :=
      (S.R₁.Y.exactAt_iff' (m + 1) (m + 2) (m + 3) (by simp) (by simp)).1
        (S.R₁.exact_succ (m + 1))
    obtain ⟨A₃, π₃, hπ₃, u, hu⟩ := hR₁exact.exact_up_to_refinements w hwd
    change A₃ ⟶ S.R₁.Y.X (m + 1) at u
    have hu' : π₃ ≫ w = u ≫ S.R₁.Y.d (m + 1) (m + 2) := hu
    -- The corrected element `c = π₃≫π₂≫y - u≫f₁` is a cocycle in `Y₂`.
    have hcd : (π₃ ≫ π₂ ≫ y - u ≫ S.f.f (m + 1)) ≫ S.R₂.Y.d (m + 1) (m + 2) = 0 := by
      have lhs : (π₃ ≫ π₂ ≫ y) ≫ S.R₂.Y.d (m + 1) (m + 2)
          = (u ≫ S.f.f (m + 1)) ≫ S.R₂.Y.d (m + 1) (m + 2) := by
        calc (π₃ ≫ π₂ ≫ y) ≫ S.R₂.Y.d (m + 1) (m + 2)
            = π₃ ≫ (π₂ ≫ (y ≫ S.R₂.Y.d (m + 1) (m + 2))) := by simp only [Category.assoc]
          _ = π₃ ≫ (w ≫ S.f.f (m + 2)) := by rw [hw']
          _ = (π₃ ≫ w) ≫ S.f.f (m + 2) := by rw [Category.assoc]
          _ = (u ≫ S.R₁.Y.d (m + 1) (m + 2)) ≫ S.f.f (m + 2) := by rw [hu']
          _ = u ≫ (S.R₁.Y.d (m + 1) (m + 2) ≫ S.f.f (m + 2)) := by rw [Category.assoc]
          _ = u ≫ (S.f.f (m + 1) ≫ S.R₂.Y.d (m + 1) (m + 2)) := by
                rw [← S.f.comm (m + 1) (m + 2)]
          _ = (u ≫ S.f.f (m + 1)) ≫ S.R₂.Y.d (m + 1) (m + 2) := by rw [Category.assoc]
      rw [Preadditive.sub_comp, lhs, sub_self]
    have : Epi π₁ := hπ₁
    have : Epi π₂ := hπ₂
    have : Epi π₃ := hπ₃
    have hfg1 : S.f.f (m + 1) ≫ S.g.f (m + 1) = 0 := by
      rw [← HomologicalComplex.comp_f, S.fg]; simp
    refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, inferInstance,
      kernel.lift (S.R₂.Y.d (m + 1) (m + 2)) (π₃ ≫ π₂ ≫ y - u ≫ S.f.f (m + 1)) hcd, ?_⟩
    apply (cancel_mono (kernel.ι (S.R₃.Y.d (m + 1) (m + 2)))).1
    have hL : ((π₃ ≫ π₂ ≫ π₁) ≫ z) ≫ kernel.ι (S.R₃.Y.d (m + 1) (m + 2))
        = π₃ ≫ π₂ ≫ y ≫ S.g.f (m + 1) := by
      calc ((π₃ ≫ π₂ ≫ π₁) ≫ z) ≫ kernel.ι (S.R₃.Y.d (m + 1) (m + 2))
          = π₃ ≫ π₂ ≫ (π₁ ≫ (z ≫ kernel.ι (S.R₃.Y.d (m + 1) (m + 2)))) := by
            simp only [Category.assoc]
        _ = π₃ ≫ π₂ ≫ (y ≫ S.g.f (m + 1)) := by rw [hy]
        _ = π₃ ≫ π₂ ≫ y ≫ S.g.f (m + 1) := by rfl
    have hR : ((kernel.lift (S.R₂.Y.d (m + 1) (m + 2))
          (π₃ ≫ π₂ ≫ y - u ≫ S.f.f (m + 1)) hcd) ≫ S.seamMapG m)
          ≫ kernel.ι (S.R₃.Y.d (m + 1) (m + 2))
        = π₃ ≫ π₂ ≫ y ≫ S.g.f (m + 1) := by
      rw [Category.assoc, S.seamMapG_comp_kernelι m, ← Category.assoc, kernel.lift_ι,
        Preadditive.sub_comp, Category.assoc _ (S.f.f (m + 1)) (S.g.f (m + 1)), hfg1,
        comp_zero, sub_zero]
      simp only [Category.assoc]
    rw [hL, hR]
  exact { mono_f := hmono, exact := hexact, epi_g := hepi }

/-- The **seam connecting map** `δ_seam : H¹(G, seam₃ m) ⟶ H¹(G, seam₁ (m+1))`,
defined as the genuine composite of the seam-SES connecting map at index `m`
(`H¹(seam₃ m) → H²(seam₁ m)`) with the interior seam dimension shift on `R₁`
(`(interiorSeamδIso m 0).symm : H²(seam₁ m) ≅ H¹(seam₁ (m+1))`). This is the
intermediate map at which the `dimShiftIso` and `interiorH1CokerIso` naturality
squares meet. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: seam connecting map)
noncomputable def δ_seam (m : ℕ) :
    groupCohomology (S.R₃.seam m) 1 ⟶ groupCohomology (S.R₁.seam (m + 1)) 1 :=
  groupCohomology.δ (S.seamShortComplex_shortExact m) 1 2 rfl ≫
    (S.R₁.interiorSeamδIso m 0).symm.hom

set_option backward.isDefEq.respectTransparency false in
/-- **Degree-0 naturality of the fixed-point homology identification.** The
degree-`0` homology map induced by `fixedPointsShortComplex.g`
(`H⁰((Y•₂)ᴳ) ⟶ H⁰((Y•₃)ᴳ)`) is intertwined by the degree-0 identifications
`fixedPointsHomologyZeroIso` of `R₂` and `R₃` with the invariants image
`(invariantsFunctor).map X.g : (X₂)ᴳ ⟶ (X₃)ᴳ`:
```
H⁰((Y•₂)ᴳ) --homologyMap g 0--> H⁰((Y•₃)ᴳ)
   | zeroIso R₂                       | zeroIso R₃
   v                                  v
(X₂)ᴳ --------F.map X.g----------> (X₃)ᴳ
```
The key input is `S.aug_compat_g`: the augmentation square makes the kernel
identification `augKernelIso` natural, and every other iso in
`fixedPointsHomologyZeroIso` (`homologyIsoSc'`, `asIsoHomologyπ`,
`cyclesIsoKernel`, `PreservesKernel.iso`) is natural in the underlying complex
map. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: degree-0 vertical iso)
theorem fixedPointsHomologyZeroIso_naturality :
    HomologicalComplex.homologyMap S.fixedPointsShortComplex.g 0
        ≫ S.R₃.fixedPointsHomologyZeroIso.hom
      = S.R₂.fixedPointsHomologyZeroIso.hom
        ≫ (Rep.invariantsFunctor k G).map S.X.g := by
  have := S.R₃.aug_mono
  have : Mono ((Rep.invariantsFunctor k G).map S.R₃.aug) := inferInstance
  refine (cancel_mono ((Rep.invariantsFunctor k G).map S.R₃.aug)).mp ?_
  refine (cancel_epi (S.fixedPointsShortComplex.X₂.homologyπ 0)).mp ?_
  simp only [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc]
  -- Retype the objects/`g` through `R₂.fixedPoints`/`R₃.fixedPoints` (definitionally
  -- the short-complex objects) so the augmentation identities match syntactically.
  change HomologicalComplex.cyclesMap
      (S.fixedPointsShortComplex.g : S.R₂.fixedPoints ⟶ S.R₃.fixedPoints) 0 ≫
      S.R₃.fixedPoints.homologyπ 0 ≫
        S.R₃.fixedPointsHomologyZeroIso.hom ≫ (Rep.invariantsFunctor k G).map S.R₃.aug =
    S.R₂.fixedPoints.homologyπ 0 ≫
      (S.R₂.fixedPointsHomologyZeroIso.hom ≫ (Rep.invariantsFunctor k G).map S.X.g) ≫
        (Rep.invariantsFunctor k G).map S.R₃.aug
  rw [Category.assoc, ← Functor.map_comp, ← S.aug_compat_g, Functor.map_comp,
      S.R₂.homologyπ_fixedPointsHomologyZeroIso_hom_aug_assoc]
  erw [S.R₃.homologyπ_fixedPointsHomologyZeroIso_hom_aug,
      HomologicalComplex.cyclesMap_i]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Degree-1 naturality of the fixed-point homology identification.** The
degree-`1` homology map induced by `fixedPointsShortComplex.g`
(`H¹((Y•₂)ᴳ) ⟶ H¹((Y•₃)ᴳ)`) is intertwined by the degree-1 identifications
`fixedPointsHomologyOneIso` of `R₂` and `R₃` with the induced map on the cokernel
presentations `coker((invariantsFunctor).map augCorestriction)`. The cokernel map
is `cokernel.map` of the invariants images of the augmentation corestrictions,
natural via `S.aug_compat_g` and functoriality of `cokernel.map`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: degree-1 vertical iso)
theorem fixedPointsHomologyOneIso_naturality :
    HomologicalComplex.homologyMap S.fixedPointsShortComplex.g 1
        ≫ S.R₃.fixedPointsHomologyOneIso.hom
      = S.R₂.fixedPointsHomologyOneIso.hom
        ≫ cokernel.map _ _
            ((Rep.invariantsFunctor k G).map (S.g.f 0))
            ((Rep.invariantsFunctor k G).map
              (kernel.lift (S.R₃.Y.d 1 2) (kernel.ι (S.R₂.Y.d 1 2) ≫ S.g.f 1)
                (by rw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc,
                  kernel.condition, zero_comp])))
            (by
              rw [← Functor.map_comp, ← Functor.map_comp]
              congr 1
              apply (cancel_mono (kernel.ι (S.R₃.Y.d 1 2))).1
              simp only [AcyclicResolution.augCorestriction, Category.assoc,
                kernel.lift_ι]
              rw [← Category.assoc, kernel.lift_ι, HomologicalComplex.Hom.comm]) := by
  apply (cancel_epi (S.R₂.fixedPoints.homologyπ 1)).1
  have hnat : S.R₂.fixedPoints.homologyπ 1
        ≫ HomologicalComplex.homologyMap S.fixedPointsShortComplex.g 1
      = HomologicalComplex.cyclesMap S.fixedPointsShortComplex.g 1
        ≫ S.R₃.fixedPoints.homologyπ 1 :=
    HomologicalComplex.homologyπ_naturality _ _
  rw [reassoc_of% hnat,
    AcyclicResolution.homologyπ_comp_fixedPointsHomologyOneIso_hom,
    AcyclicResolution.homologyπ_comp_fixedPointsHomologyOneIso_hom_assoc]
  conv_rhs => rw [cokernel.π_desc]
  -- reduce to the identity on cycles
  have hred : HomologicalComplex.cyclesMap S.fixedPointsShortComplex.g 1 ≫ S.R₃.pOne
      = S.R₂.pOne ≫ (Rep.invariantsFunctor k G).map
          (kernel.lift (S.R₃.Y.d 1 2) (kernel.ι (S.R₂.Y.d 1 2) ≫ S.g.f 1)
            (by rw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc,
              kernel.condition, zero_comp])) := by
    have : Mono ((Rep.invariantsFunctor k G).map (kernel.ι (S.R₃.Y.d 1 2))) :=
      (Rep.invariantsFunctor k G).map_mono _
    apply (cancel_mono ((Rep.invariantsFunctor k G).map (kernel.ι (S.R₃.Y.d 1 2)))).1
    rw [Category.assoc, S.R₃.pOne_comp, Category.assoc, ← Functor.map_comp, kernel.lift_ι,
      Functor.map_comp, ← Category.assoc, S.R₂.pOne_comp]
    exact HomologicalComplex.cyclesMap_i _ _
  rw [← Category.assoc, hred, Category.assoc]

-- TODO (foundations-8-3-4-1-3-3-1-3-2-1): the *induced cokernel map*
--   coker(F(S.R₃.augCorestriction)) ⟶ coker(F(S.R₁.seamCorestriction 0))
-- that `S.δ_fp 1 2 rfl` intertwines with under `fixedPointsHomologyOneIso` (source,
-- `H¹((Y•₃)ᴳ) ≅ coker(F augCorestriction₃)`) and `fixedPointsHomologyCokerIso 0`
-- (target, `H²((Y•₁)ᴳ) ≅ coker(F seamCorestriction₁ 0)`).  It is NOT canonical from
-- functoriality: it must be a `cokernel.desc` of a concrete zig-zag composite
-- `(K¹₃)ᴳ ⟶ (K²₁)ᴳ` reconstructing the snake connecting map (see
-- `ShortComplex.SnakeInput.δ` / `.δ_eq`), then the well-definedness proof that this
-- composite kills `im(F augCorestriction₃)`.  Deferred; the δ-square that consumes
-- it is foundations-8-3-4-1-3-3-1-3-2-2.
-- blueprint.tex foundations:acyclic-resolution (δ-square: degree-1 induced coker map)

/-! ### Reusable pullback zig-zag data

The pullback zig-zag used to characterise `seamZigZagOne` / `seamZigZag` is here
promoted to top-level, reusable defs indexed by the seam degree `n : ℕ`.  With
`F := Rep.invariantsFunctor k G`, seam degree `n` corresponds to the epi
`F(g.f (n+1))` pulled back along `ι₃ := F(kernel.ι (d₃ (n+1) (n+2)))`; its second
projection is epi.  The degree-1 `seamZigZagOne` is the `n = 0` instance; the
interior `seamZigZag m` is `n = m + 1`.  These are byte-faithful to the inline
`set`-constructions in the six proofs below (same `hT1/hT2/hT3` termwise invariants
SES witnesses, same `ι₃`, same `kernel.lift`/`exact.lift` choices), so
downstream helpers can reference `S.seamZZSnd n` / `S.seamZZToSeam n` by name. -/

/-- The pullback object `P` of the epi `F(g.f (n+1))` along
`ι₃ := F(kernel.ι (d₃ (n+1) (n+2)))` (`F := Rep.invariantsFunctor k G`). -/
-- blueprint.tex foundations:acyclic-resolution (δ-square/δ_coker: pullback zig-zag object)
noncomputable def seamZZPullback (n : ℕ) : ModuleCat k :=
  pullback ((Rep.invariantsFunctor k G).map (S.g.f (n + 1)))
    ((Rep.invariantsFunctor k G).map (kernel.ι (S.R₃.Y.d (n + 1) (n + 2))))

/-- First projection `P ⟶ F(Y²ₙ₊₁)` of the pullback zig-zag. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square/δ_coker: pullback zig-zag fst)
noncomputable def seamZZFst (n : ℕ) :
    S.seamZZPullback n ⟶ (Rep.invariantsFunctor k G).obj (S.R₂.Y.X (n + 1)) :=
  pullback.fst ((Rep.invariantsFunctor k G).map (S.g.f (n + 1)))
    ((Rep.invariantsFunctor k G).map (kernel.ι (S.R₃.Y.d (n + 1) (n + 2))))

/-- Second projection `P ⟶ F(seam₃ n)` of the pullback zig-zag; it is epi. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square/δ_coker: pullback zig-zag snd)
noncomputable def seamZZSnd (n : ℕ) :
    S.seamZZPullback n ⟶ (Rep.invariantsFunctor k G).obj (S.R₃.seam n) :=
  pullback.snd ((Rep.invariantsFunctor k G).map (S.g.f (n + 1)))
    ((Rep.invariantsFunctor k G).map (kernel.ι (S.R₃.Y.d (n + 1) (n + 2))))

/-- Defining pullback condition `hpc` for the zig-zag. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square/δ_coker: pullback condition)
lemma seamZZ_condition (n : ℕ) :
    S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map (S.g.f (n + 1))
      = S.seamZZSnd n ≫ (Rep.invariantsFunctor k G).map (kernel.ι (S.R₃.Y.d (n + 1) (n + 2))) := by
  unfold seamZZFst seamZZSnd
  exact pullback.condition

/-- The second projection of the pullback zig-zag is epi (pullback of the epi
`F(g.f (n+1))` in the abelian category `ModuleCat k`). -/
-- blueprint.tex foundations:acyclic-resolution (δ-square/δ_coker: Epi snd)
instance epi_seamZZSnd (n : ℕ) : Epi (S.seamZZSnd n) := by
  have hT1 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (n + 1)) (S.R₁.acyclic (n + 1) 0)
  have := hT1.mono_f
  have : Epi ((Rep.invariantsFunctor k G).map (S.g.f (n + 1))) := hT1.epi_g
  unfold seamZZSnd
  exact CategoryTheory.Abelian.epi_pullback_of_epi_f _ _

/-- The unique lift `h : P ⟶ F(Y²₁ at level n+2)` with `h ≫ F(f.f (n+2))` equal to
`fst ≫ F(d₂ (n+1) (n+2))`, obtained from the level `n+2` invariants SES. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square/δ_coker: lifted map h)
noncomputable def seamZZH (n : ℕ) :
    S.seamZZPullback n ⟶ (Rep.invariantsFunctor k G).obj (S.R₁.Y.X (n + 2)) := by
  have hT2 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (n + 2)) (S.R₁.acyclic (n + 2) 0)
  haveI := hT2.mono_f
  refine hT2.exact.lift
    (S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 1) (n + 2))) ?_
  have hcomm : S.R₂.Y.d (n + 1) (n + 2) ≫ S.g.f (n + 2)
      = S.g.f (n + 1) ≫ S.R₃.Y.d (n + 1) (n + 2) := (S.g.comm (n + 1) (n + 2)).symm
  calc (S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 1) (n + 2)))
          ≫ (Rep.invariantsFunctor k G).map (S.g.f (n + 2))
      = S.seamZZFst n ≫ ((Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 1) (n + 2))
          ≫ (Rep.invariantsFunctor k G).map (S.g.f (n + 2))) := by rw [Category.assoc]
    _ = S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map
          (S.R₂.Y.d (n + 1) (n + 2) ≫ S.g.f (n + 2)) := by rw [← Functor.map_comp]
    _ = S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map
          (S.g.f (n + 1) ≫ S.R₃.Y.d (n + 1) (n + 2)) := by rw [hcomm]
    _ = (S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map (S.g.f (n + 1)))
          ≫ (Rep.invariantsFunctor k G).map (S.R₃.Y.d (n + 1) (n + 2)) := by
          rw [Functor.map_comp, Category.assoc]
    _ = (S.seamZZSnd n ≫ (Rep.invariantsFunctor k G).map (kernel.ι (S.R₃.Y.d (n + 1) (n + 2))))
          ≫ (Rep.invariantsFunctor k G).map (S.R₃.Y.d (n + 1) (n + 2)) := by
          rw [S.seamZZ_condition n]
    _ = S.seamZZSnd n ≫ ((Rep.invariantsFunctor k G).map (kernel.ι (S.R₃.Y.d (n + 1) (n + 2)))
          ≫ (Rep.invariantsFunctor k G).map (S.R₃.Y.d (n + 1) (n + 2))) := by rw [Category.assoc]
    _ = S.seamZZSnd n ≫ (Rep.invariantsFunctor k G).map
          (kernel.ι (S.R₃.Y.d (n + 1) (n + 2)) ≫ S.R₃.Y.d (n + 1) (n + 2)) := by
          rw [← Functor.map_comp]
    _ = S.seamZZSnd n ≫ (Rep.invariantsFunctor k G).map
          (0 : S.R₃.seam n ⟶ S.R₃.Y.X (n + 2)) := by rw [kernel.condition]
    _ = 0 := by rw [Functor.map_zero, comp_zero]

/-- Defining equation `hh` of `seamZZH`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square/δ_coker: hh)
lemma seamZZH_f (n : ℕ) :
    S.seamZZH n ≫ (Rep.invariantsFunctor k G).map (S.f.f (n + 2))
      = S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 1) (n + 2)) := by
  have hT2 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (n + 2)) (S.R₁.acyclic (n + 2) 0)
  have := hT2.mono_f
  have hcomm : S.R₂.Y.d (n + 1) (n + 2) ≫ S.g.f (n + 2)
      = S.g.f (n + 1) ≫ S.R₃.Y.d (n + 1) (n + 2) := (S.g.comm (n + 1) (n + 2)).symm
  have hq : (S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 1) (n + 2)))
        ≫ (Rep.invariantsFunctor k G).map (S.g.f (n + 2)) = 0 := by
    calc (S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 1) (n + 2)))
            ≫ (Rep.invariantsFunctor k G).map (S.g.f (n + 2))
        = S.seamZZFst n ≫ ((Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 1) (n + 2))
            ≫ (Rep.invariantsFunctor k G).map (S.g.f (n + 2))) := by rw [Category.assoc]
      _ = S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map
            (S.R₂.Y.d (n + 1) (n + 2) ≫ S.g.f (n + 2)) := by rw [← Functor.map_comp]
      _ = S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map
            (S.g.f (n + 1) ≫ S.R₃.Y.d (n + 1) (n + 2)) := by rw [hcomm]
      _ = (S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map (S.g.f (n + 1)))
            ≫ (Rep.invariantsFunctor k G).map (S.R₃.Y.d (n + 1) (n + 2)) := by
            rw [Functor.map_comp, Category.assoc]
      _ = (S.seamZZSnd n ≫ (Rep.invariantsFunctor k G).map (kernel.ι (S.R₃.Y.d (n + 1) (n + 2))))
            ≫ (Rep.invariantsFunctor k G).map (S.R₃.Y.d (n + 1) (n + 2)) := by
            rw [S.seamZZ_condition n]
      _ = S.seamZZSnd n ≫ ((Rep.invariantsFunctor k G).map (kernel.ι (S.R₃.Y.d (n + 1) (n + 2)))
            ≫ (Rep.invariantsFunctor k G).map (S.R₃.Y.d (n + 1) (n + 2))) := by rw [Category.assoc]
      _ = S.seamZZSnd n ≫ (Rep.invariantsFunctor k G).map
            (kernel.ι (S.R₃.Y.d (n + 1) (n + 2)) ≫ S.R₃.Y.d (n + 1) (n + 2)) := by
            rw [← Functor.map_comp]
      _ = S.seamZZSnd n ≫ (Rep.invariantsFunctor k G).map
            (0 : S.R₃.seam n ⟶ S.R₃.Y.X (n + 2)) := by rw [kernel.condition]
      _ = 0 := by rw [Functor.map_zero, comp_zero]
  unfold seamZZH
  exact hT2.exact.lift_f _ hq

/-- The lifted cocycle map `toSeam : P ⟶ F(seam₁ (n+1))`, factoring `seamZZH`
through the seam `ker(d₁ (n+2) (n+3))`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square/δ_coker: lifted map toSeam)
noncomputable def seamZZToSeam (n : ℕ) :
    S.seamZZPullback n ⟶ (Rep.invariantsFunctor k G).obj (S.R₁.seam (n + 1)) := by
  refine kernel.lift ((Rep.invariantsFunctor k G).map (S.R₁.Y.d (n + 2) (n + 3))) (S.seamZZH n) ?_
    ≫ (PreservesKernel.iso (Rep.invariantsFunctor k G) (S.R₁.Y.d (n + 2) (n + 3))).inv
  have hT3 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (n + 3)) (S.R₁.acyclic (n + 3) 0)
  have : Mono ((Rep.invariantsFunctor k G).map (S.f.f (n + 3))) := hT3.mono_f
  apply (cancel_mono ((Rep.invariantsFunctor k G).map (S.f.f (n + 3)))).1
  rw [zero_comp]
  calc (S.seamZZH n ≫ (Rep.invariantsFunctor k G).map (S.R₁.Y.d (n + 2) (n + 3)))
          ≫ (Rep.invariantsFunctor k G).map (S.f.f (n + 3))
      = S.seamZZH n ≫ (Rep.invariantsFunctor k G).map
          (S.R₁.Y.d (n + 2) (n + 3) ≫ S.f.f (n + 3)) := by rw [Category.assoc, ← Functor.map_comp]
    _ = S.seamZZH n ≫ (Rep.invariantsFunctor k G).map
          (S.f.f (n + 2) ≫ S.R₂.Y.d (n + 2) (n + 3)) := by rw [S.f.comm (n + 2) (n + 3)]
    _ = (S.seamZZH n ≫ (Rep.invariantsFunctor k G).map (S.f.f (n + 2)))
          ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 2) (n + 3)) := by
          rw [Functor.map_comp, Category.assoc]
    _ = (S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 1) (n + 2)))
          ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 2) (n + 3)) := by rw [S.seamZZH_f n]
    _ = S.seamZZFst n ≫ ((Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 1) (n + 2))
          ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 2) (n + 3))) := by rw [Category.assoc]
    _ = S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map
          (S.R₂.Y.d (n + 1) (n + 2) ≫ S.R₂.Y.d (n + 2) (n + 3)) := by rw [← Functor.map_comp]
    _ = S.seamZZFst n ≫ (Rep.invariantsFunctor k G).map
          (0 : S.R₂.Y.X (n + 1) ⟶ S.R₂.Y.X (n + 3)) := by rw [HomologicalComplex.d_comp_d]
    _ = 0 := by rw [Functor.map_zero, comp_zero]

/-- Defining equation `htoSeam_ι`: `toSeam` post-composed with `F(kernel.ι d₁)`
recovers `seamZZH`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square/δ_coker: htoSeam_ι)
lemma seamZZToSeam_ι (n : ℕ) :
    S.seamZZToSeam n ≫ (Rep.invariantsFunctor k G).map (kernel.ι (S.R₁.Y.d (n + 2) (n + 3)))
      = S.seamZZH n := by
  have hinv : (PreservesKernel.iso (Rep.invariantsFunctor k G) (S.R₁.Y.d (n + 2) (n + 3))).inv
        ≫ (Rep.invariantsFunctor k G).map (kernel.ι (S.R₁.Y.d (n + 2) (n + 3)))
      = kernel.ι ((Rep.invariantsFunctor k G).map (S.R₁.Y.d (n + 2) (n + 3))) := by
    rw [← kernelComparison_comp_ι (S.R₁.Y.d (n + 2) (n + 3)) (Rep.invariantsFunctor k G),
      ← PreservesKernel.iso_hom, Iso.inv_hom_id_assoc]
  unfold seamZZToSeam
  rw [Category.assoc, hinv, kernel.lift_ι]

/-- The lift `w : ker(snd) ⟶ F(Y¹ₙ₊₁)` witnessing `ker(snd) = im(F(f.f (n+1)))`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square/δ_coker: lifted map w)
noncomputable def seamZZW (n : ℕ) :
    kernel (S.seamZZSnd n) ⟶ (Rep.invariantsFunctor k G).obj (S.R₁.Y.X (n + 1)) := by
  have hT1 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (n + 1)) (S.R₁.acyclic (n + 1) 0)
  haveI := hT1.mono_f
  have hwcond : (kernel.ι (S.seamZZSnd n) ≫ S.seamZZFst n)
        ≫ (Rep.invariantsFunctor k G).map (S.g.f (n + 1)) = 0 := by
    rw [Category.assoc, S.seamZZ_condition n, ← Category.assoc, kernel.condition, zero_comp]
  exact hT1.exact.lift (kernel.ι (S.seamZZSnd n) ≫ S.seamZZFst n) hwcond

/-- Defining equation `hw` of `seamZZW`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square/δ_coker: hw)
lemma seamZZW_f (n : ℕ) :
    S.seamZZW n ≫ (Rep.invariantsFunctor k G).map (S.f.f (n + 1))
      = kernel.ι (S.seamZZSnd n) ≫ S.seamZZFst n := by
  have hT1 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (n + 1)) (S.R₁.acyclic (n + 1) 0)
  have := hT1.mono_f
  have hwcond : (kernel.ι (S.seamZZSnd n) ≫ S.seamZZFst n)
        ≫ (Rep.invariantsFunctor k G).map (S.g.f (n + 1)) = 0 := by
    rw [Category.assoc, S.seamZZ_condition n, ← Category.assoc, kernel.condition, zero_comp]
  unfold seamZZW
  exact hT1.exact.lift_f _ hwcond

/-- The crux `hkey`: on `ker(snd)`, `toSeam` is the coboundary
`F(seamCorestriction₁ n) ∘ w`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square/δ_coker: hkey)
lemma seamZZ_key (n : ℕ) :
    kernel.ι (S.seamZZSnd n) ≫ S.seamZZToSeam n
      = S.seamZZW n ≫ (Rep.invariantsFunctor k G).map (S.R₁.seamCorestriction n) := by
  have hT2 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (n + 2)) (S.R₁.acyclic (n + 2) 0)
  have : Mono ((Rep.invariantsFunctor k G).map (kernel.ι (S.R₁.Y.d (n + 2) (n + 3)))) :=
    (Rep.invariantsFunctor k G).map_mono _
  have : Mono ((Rep.invariantsFunctor k G).map (S.f.f (n + 2))) := hT2.mono_f
  apply (cancel_mono ((Rep.invariantsFunctor k G).map (kernel.ι (S.R₁.Y.d (n + 2) (n + 3))))).1
  rw [Category.assoc, S.seamZZToSeam_ι n, Category.assoc, ← Functor.map_comp,
    show S.R₁.seamCorestriction n ≫ kernel.ι (S.R₁.Y.d (n + 2) (n + 3))
      = S.R₁.Y.d (n + 1) (n + 2) from
      kernel.lift_ι _ _ _]
  apply (cancel_mono ((Rep.invariantsFunctor k G).map (S.f.f (n + 2)))).1
  calc (kernel.ι (S.seamZZSnd n) ≫ S.seamZZH n) ≫ (Rep.invariantsFunctor k G).map (S.f.f (n + 2))
      = kernel.ι (S.seamZZSnd n) ≫ (S.seamZZH n
          ≫ (Rep.invariantsFunctor k G).map (S.f.f (n + 2))) := by rw [Category.assoc]
    _ = kernel.ι (S.seamZZSnd n) ≫ (S.seamZZFst n
          ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 1) (n + 2))) := by rw [S.seamZZH_f n]
    _ = (kernel.ι (S.seamZZSnd n) ≫ S.seamZZFst n)
          ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 1) (n + 2)) := by rw [← Category.assoc]
    _ = (S.seamZZW n ≫ (Rep.invariantsFunctor k G).map (S.f.f (n + 1)))
          ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d (n + 1) (n + 2)) := by rw [S.seamZZW_f n]
    _ = S.seamZZW n ≫ (Rep.invariantsFunctor k G).map
          (S.f.f (n + 1) ≫ S.R₂.Y.d (n + 1) (n + 2)) := by rw [Category.assoc, ← Functor.map_comp]
    _ = S.seamZZW n ≫ (Rep.invariantsFunctor k G).map
          (S.R₁.Y.d (n + 1) (n + 2) ≫ S.f.f (n + 2)) := by rw [S.f.comm (n + 1) (n + 2)]
    _ = (S.seamZZW n ≫ (Rep.invariantsFunctor k G).map (S.R₁.Y.d (n + 1) (n + 2)))
          ≫ (Rep.invariantsFunctor k G).map (S.f.f (n + 2)) := by
          rw [Functor.map_comp, Category.assoc]

/-! ### Coordinated Rep/underlying-level lifts for the residual snake core (`n = 0`)

The residual δ-vs-δ core (`hres` in `seamδ_comp_interiorH1CokerIso_eq_seamZigZagOne`)
compares two `δ₀_apply`-style connecting maps evaluated on the shared pullback data
`S.seamZZSnd 0` / `S.seamZZToSeam 0`.  Both connecting maps require element-level
cochain lifts (a 0-cochain preimage of the invariant class, then a 1-cochain whose
coboundary the preimage realises through the SES).  These lifts are generally
**non-invariant** underlying preimages: by `d₀₁_ker_eq_invariants`, an invariant
0-cochain preimage would force the class to already be a coboundary, so the lifts
must live at the underlying-module level, not the invariants level.

The left lift `y_L` is any underlying preimage of `(S.seamZZSnd 0 p).1` under the
epi `(seamShortComplex 0).g` (chosen via `Function.surjInv`; the deliverable
explicitly permits an independent choice here). -/

/-- Left underlying 0-cochain lift: an underlying (generally NON-invariant)
preimage of the invariant class `(S.seamZZSnd 0 p).1 : seam₃ 0` under the epi
`(S.seamShortComplex 0).g` (surjective on underlyings by
`(seamShortComplex_shortExact 0).epi_g` + `Rep.epi_iff_surjective`). -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: residual core, left 0-cochain lift y_L)
noncomputable def y_L (n : ℕ) (p : S.seamZZPullback n) : (S.seamShortComplex n).X₂ :=
  Function.surjInv
    ((Rep.epi_iff_surjective _).1 (S.seamShortComplex_shortExact n).epi_g)
    ((S.seamZZSnd n) p).1

/-- Defining equation of `y_L`: `g (y_L p) = (snd p).1` (on underlyings). -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: residual core, y_L defining equation)
lemma seamMapG_y_L (n : ℕ) (p : S.seamZZPullback n) :
    (S.seamShortComplex n).g.hom (S.y_L n p) = ((S.seamZZSnd n) p).1 :=
  Function.surjInv_eq
    ((Rep.epi_iff_surjective _).1 (S.seamShortComplex_shortExact n).epi_g) _

/-- Right underlying 0-cochain lift: an underlying (generally NON-invariant)
preimage of the invariant class `(S.seamZZToSeam 0 p).1 : seam₁ 1` under the epi
`(S.R₁.interiorSeamShortComplex 0).g = seamCorestriction₁ 0` (surjective on
underlyings by `interiorSeamShortComplex_shortExact 0` + `Rep.epi_iff_surjective`). -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: residual core, right 0-cochain lift y_R)
noncomputable def y_R (n : ℕ) (p : S.seamZZPullback n) : S.R₁.Y.X (n + 1) :=
  Function.surjInv
    ((Rep.epi_iff_surjective _).1 (S.R₁.interiorSeamShortComplex_shortExact n).epi_g)
    ((S.seamZZToSeam n) p).1

/-- Defining equation of `y_R`: `seamCorestriction₁ 0 (y_R p) = (toSeam p).1`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: residual core, y_R defining equation)
lemma seamCorestriction_y_R (n : ℕ) (p : S.seamZZPullback n) :
    (S.R₁.seamCorestriction n).hom (S.y_R n p) = ((S.seamZZToSeam n) p).1 :=
  Function.surjInv_eq
    ((Rep.epi_iff_surjective _).1 (S.R₁.interiorSeamShortComplex_shortExact n).epi_g) _

/-- Left 1-cochain lift `x_L p : G → seam₁ 0`: the (unique, since `seamMapF 0` is
mono) underlying preimage under `f = seamMapF 0` of the coboundary
`d₀₁ (seam₂ 0) (y_L p)`.  Each value lies in the range of `f.hom` because
`g.hom (d₀₁ (seam₂ 0) (y_L p) s) = d₀₁ (seam₃ 0) (g.hom (y_L p)) s = 0` (the class
`g.hom (y_L p) = (snd p).1` is invariant), and `im(f) = ker(g)` by seam exactness. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: residual core, left 1-cochain lift x_L)
noncomputable def x_L (n : ℕ) (p : S.seamZZPullback n) : G → (S.seamShortComplex n).X₁ :=
  fun s => Function.invFun (⇑(S.seamShortComplex n).f.hom)
    (groupCohomology.d₀₁ (S.seamShortComplex n).X₂ (S.y_L n p) s)

/-- Defining equation of `x_L`: `f ∘ x_L p = d₀₁ (seam₂ 0) (y_L p)` (on underlyings). -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: residual core, x_L defining equation)
lemma seamMapF_x_L (n : ℕ) (p : S.seamZZPullback n) :
    ⇑(S.seamShortComplex n).f.hom ∘ S.x_L n p
      = groupCohomology.d₀₁ (S.seamShortComplex n).X₂ (S.y_L n p) := by
  funext s
  simp only [Function.comp_apply, x_L]
  apply Function.invFun_eq
  -- range membership from `im(f) = ker(g)` (seam exactness) since `g` kills the value
  have hmodexact :
      ((S.seamShortComplex n).map (forget₂ (Rep k G) (ModuleCat k))).Exact :=
    (S.seamShortComplex_shortExact n).exact.map _
  have hg0 : (S.seamShortComplex n).g.hom
      (groupCohomology.d₀₁ (S.seamShortComplex n).X₂ (S.y_L n p) s) = 0 := by
    have hinv := ((S.seamZZSnd n) p).2 s
    simp only [groupCohomology.d₀₁_hom_apply, map_sub]
    rw [Rep.hom_comm_apply, S.seamMapG_y_L n p]
    exact sub_eq_zero.mpr hinv
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1 hmodexact
    (groupCohomology.d₀₁ (S.seamShortComplex n).X₂ (S.y_L n p) s) hg0
  exact ⟨a, ha⟩

/-- Right 1-cochain lift `x_R p : G → seam₁ 0`: the (unique, since
`f = kernel.ι (R₁.d 1 2)` is mono) underlying preimage under `f` of the coboundary
`d₀₁ (Y¹₁) (y_R p)` for the interior seam SES `interiorSeamShortComplex₁ 0`.  Each
value lies in the range of `f.hom` because
`g.hom (d₀₁ (Y¹₁) (y_R p) s) = d₀₁ (seam₁ 1) (g.hom (y_R p)) s = 0` (the class
`g.hom (y_R p) = (toSeam p).1` is invariant), and `im(f) = ker(g)` by interior
seam exactness.  Target `seam₁ 0` is the SAME module as `(seamShortComplex 0).X₁`,
so `x_L p` and `x_R p` are pointwise-comparable 1-cochains. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: residual core, right 1-cochain lift x_R)
noncomputable def x_R (n : ℕ) (p : S.seamZZPullback n) : G → (S.R₁.interiorSeamShortComplex n).X₁ :=
  fun s => Function.invFun (⇑(S.R₁.interiorSeamShortComplex n).f.hom)
    (groupCohomology.d₀₁ (S.R₁.interiorSeamShortComplex n).X₂ (S.y_R n p) s)

set_option backward.isDefEq.respectTransparency false in
/-- Defining equation of `x_R`: `f ∘ x_R p = d₀₁ (Y¹₁) (y_R p)` (on underlyings). -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: residual core, x_R defining equation)
lemma interiorSeamMapF_x_R (n : ℕ) (p : S.seamZZPullback n) :
    ⇑(S.R₁.interiorSeamShortComplex n).f.hom ∘ S.x_R n p
      = groupCohomology.d₀₁ (S.R₁.interiorSeamShortComplex n).X₂ (S.y_R n p) := by
  funext s
  simp only [Function.comp_apply, x_R]
  apply Function.invFun_eq
  have hmodexact :
      ((S.R₁.interiorSeamShortComplex n).map (forget₂ (Rep k G) (ModuleCat k))).Exact :=
    (S.R₁.interiorSeamShortComplex_shortExact n).exact.map _
  have hg0 : (S.R₁.interiorSeamShortComplex n).g.hom
      (groupCohomology.d₀₁ (S.R₁.interiorSeamShortComplex n).X₂ (S.y_R n p) s) = 0 := by
    have hinv := ((S.seamZZToSeam n) p).2 s
    have hgy : (S.R₁.interiorSeamShortComplex n).g.hom (S.y_R n p)
        = ((S.seamZZToSeam n) p).1 := S.seamCorestriction_y_R n p
    simp only [groupCohomology.d₀₁_hom_apply, map_sub]
    rw [Rep.hom_comm_apply, hgy]
    exact sub_eq_zero.mpr hinv
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1 hmodexact
    (groupCohomology.d₀₁ (S.R₁.interiorSeamShortComplex n).X₂ (S.y_R n p) s) hg0
  exact ⟨a, ha⟩

/-! ### Coordination witness `c` and the crux coboundary identity (`n = 0`)

Building on the four coordinated lifts `y_L, x_L, y_R, x_R` above, we construct the
coordination witness `c p` and prove the KEY coboundary identity
`x_L p + x_R p = d₀₁ (seam₁ 0) (c p)`.  Note the target module is `seam₁ 0 =
ker(d¹₁)` (the common codomain of both 1-cochains `x_L`, `x_R`), not `seam₁ 1`.

The underlying-level derivation (all in `Y₁¹ = R₁.Y.X 1`): let `a := (fst p).1`
(invariant), `Y_L := ι(y_L)` its non-invariant left partner (both map to the same
class under `g`), so `a - Y_L ∈ ker g = im f`; pick `u := resU p` with
`f(u) = a - Y_L`.  Then `ι(x_L p s) = u - ρ_s u` (forced, `f` mono, using `a`
invariant), `ι(x_R p s) = ρ_s y_R - y_R`, so their sum is `ρ_s(y_R - u) - (y_R - u)`,
i.e. the coboundary of `C := y_R - u`.  Finally `C ∈ ker(d¹₁)` (both `d(y_R)` and
`d(u)` equal `seamZZH 0 p` via `seamZZToSeam_ι` / `seamZZH_f`), so `c p` is the
unique seam-`0` element with `ι(c p) = C`. -/

/-- Applying an `invariantsFunctor` morphism to an element commutes with taking the
underlying value: `(F φ x).1 = φ.hom x.1`. -/
lemma invariantsFunctor_map_apply_val {A B : Rep k G} (φ : A ⟶ B)
    (x : (Rep.invariantsFunctor k G).obj A) :
    ((Rep.invariantsFunctor k G).map φ x).1 = φ.hom x.1 := rfl

/-- Naturality of the low-degree differential `d₀₁` under a `Rep` morphism `φ`:
`φ.hom ∘ d₀₁ A x = d₀₁ B (φ.hom x)` (both `1`-cochains `G → B`). -/
lemma d₀₁_naturality {A B : Rep k G} (φ : A ⟶ B) (x : A) :
    ⇑φ.hom ∘ (groupCohomology.d₀₁ A x) = groupCohomology.d₀₁ B (φ.hom x) := by
  funext s
  simp only [Function.comp_apply, groupCohomology.d₀₁_hom_apply, map_sub, Rep.hom_comm_apply]

/-- The underlying-level preimage `u p : Y₁¹` with `f (u p) = (fst p).1 - ι(y_L p)`;
exists because `(fst p).1 - ι(y_L p) ∈ ker(g.f 1) = im(f.f 1)`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: residual core, coordination preimage u)
noncomputable def resU (n : ℕ) (p : S.seamZZPullback n) : S.R₁.Y.X (n + 1) :=
  Function.invFun (⇑(S.f.f (n + 1)).hom)
    ((S.seamZZFst n p).1 - (kernel.ι (S.R₂.Y.d (n + 1) (n + 2))).hom (S.y_L n p))

set_option backward.isDefEq.respectTransparency false in
/-- Defining equation of `resU`: `f.f 1 (u p) = (fst p).1 - ι(y_L p)`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: residual core, resU defining equation)
lemma f_resU (n : ℕ) (p : S.seamZZPullback n) :
    (S.f.f (n + 1)).hom (S.resU n p)
      = (S.seamZZFst n p).1 - (kernel.ι (S.R₂.Y.d (n + 1) (n + 2))).hom (S.y_L n p) := by
  apply Function.invFun_eq
  -- range membership from `im(f.f (n+1)) = ker(g.f (n+1))` (termwise exactness)
  have hmodexact :
      ((ShortComplex.mk (S.f.f (n + 1)) (S.g.f (n + 1))
        (by rw [← HomologicalComplex.comp_f, S.fg]; simp)).map
          (forget₂ (Rep k G) (ModuleCat k))).Exact :=
    (S.termwise_shortExact (n + 1)).exact.map _
  -- `g.f (n+1) (a) = ι₃ (snd p).1` from the pullback condition
  have hga : (S.g.f (n + 1)).hom ((S.seamZZFst n p).1)
      = (kernel.ι (S.R₃.Y.d (n + 1) (n + 2))).hom ((S.seamZZSnd n p).1) := by
    have h0 := congrArg (· p) (S.seamZZ_condition n)
    simp only [ModuleCat.comp_apply] at h0
    have h1 := congrArg Subtype.val h0
    rwa [invariantsFunctor_map_apply_val, invariantsFunctor_map_apply_val] at h1
  -- `g.f (n+1) (ι y_L) = ι₃ (snd p).1` from `seamMapG_comp_kernelι` + `seamMapG_y_L`
  have hgYL : (S.g.f (n + 1)).hom ((kernel.ι (S.R₂.Y.d (n + 1) (n + 2))).hom (S.y_L n p))
      = (kernel.ι (S.R₃.Y.d (n + 1) (n + 2))).hom ((S.seamZZSnd n p).1) := by
    have h0 := congrArg (fun m => m.hom (S.y_L n p)) (S.seamMapG_comp_kernelι n)
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h0
    -- h0 : g.f (n+1) (ι y_L) = ι₃ (seamMapG n (y_L))   (up to orientation)
    have hval : (S.seamMapG n).hom (S.y_L n p) = (S.seamZZSnd n p).1 := S.seamMapG_y_L n p
    rw [hval] at h0
    exact h0.symm
  have hker : (S.g.f (n + 1)).hom
      ((S.seamZZFst n p).1 - (kernel.ι (S.R₂.Y.d (n + 1) (n + 2))).hom (S.y_L n p)) = 0 := by
    rw [map_sub, hga, hgYL, sub_self]
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1 hmodexact _ hker
  exact ⟨a, ha⟩

/-- The coordination witness `c p : seam₁ 0`, the unique seam-`0` element with
`ι(c p) = y_R p - resU p`.  Its coboundary realises `x_L p + x_R p`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: residual core, coordination witness c)
noncomputable def coordWitness (n : ℕ) (p : S.seamZZPullback n) : S.R₁.seam n :=
  Function.invFun (⇑(kernel.ι (S.R₁.Y.d (n + 1) (n + 2))).hom) (S.y_R n p - S.resU n p)

set_option backward.isDefEq.respectTransparency false in
/-- `resU` and `y_R` have equal `d¹₁`-image, both equal to `seamZZH 0 p`. -/
lemma d_y_R_sub_resU (n : ℕ) (p : S.seamZZPullback n) :
    (S.R₁.Y.d (n + 1) (n + 2)).hom (S.y_R n p - S.resU n p) = 0 := by
  -- `d (y_R) = ι(d (n+2) (n+3)) (toSeam p).1`
  have hdyR : (S.R₁.Y.d (n + 1) (n + 2)).hom (S.y_R n p)
      = (kernel.ι (S.R₁.Y.d (n + 2) (n + 3))).hom ((S.seamZZToSeam n p).1) := by
    have hcores : S.R₁.seamCorestriction n ≫ kernel.ι (S.R₁.Y.d (n + 2) (n + 3))
        = S.R₁.Y.d (n + 1) (n + 2) := kernel.lift_ι _ _ _
    have h0 := congrArg (fun m => m.hom (S.y_R n p)) hcores
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h0
    rw [S.seamCorestriction_y_R n p] at h0
    exact h0.symm
  -- `ι(d (n+2) (n+3)) (toSeam p).1 = seamZZH n p` from `seamZZToSeam_ι`
  have hToSeamι : (kernel.ι (S.R₁.Y.d (n + 2) (n + 3))).hom ((S.seamZZToSeam n p).1)
      = (S.seamZZH n p).1 := by
    have h0 := congrArg (· p) (S.seamZZToSeam_ι n)
    simp only [ModuleCat.comp_apply] at h0
    have h1 := congrArg Subtype.val h0
    rwa [invariantsFunctor_map_apply_val] at h1
  -- `f.f (n+2) (d (u)) = R₂.d (a) = f.f (n+2) (seamZZH n p)`, so `d (u) = seamZZH n p`
  have hdu : (S.R₁.Y.d (n + 1) (n + 2)).hom (S.resU n p) = (S.seamZZH n p).1 := by
    have hmono : Function.Injective ⇑(S.f.f (n + 2)).hom :=
      (Rep.mono_iff_injective (S.f.f (n + 2))).1 (S.termwise_shortExact (n + 2)).mono_f
    apply hmono
    -- LHS: f.f (n+2) (d u) = R₂.d (f.f (n+1) u)
    have hcomm := congrArg (fun m => m.hom (S.resU n p)) (S.f.comm (n + 1) (n + 2))
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hcomm
    -- hcomm : R₂.d (f.f (n+1) (u)) = f.f (n+2) (d (u))
    rw [← hcomm, S.f_resU n p, map_sub]
    -- `R₂.d (ι y_L) = 0`
    have hzero : (S.R₂.Y.d (n + 1) (n + 2)).hom
        ((kernel.ι (S.R₂.Y.d (n + 1) (n + 2))).hom (S.y_L n p)) = 0 := by
      rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp, kernel.condition,
        Rep.zero_hom]
      rfl
    rw [hzero, sub_zero]
    -- `R₂.d (a) = f.f (n+2) (seamZZH n p)` from `seamZZH_f`
    have h0 := congrArg (· p) (S.seamZZH_f n)
    simp only [ModuleCat.comp_apply] at h0
    have h1 := congrArg Subtype.val h0
    rw [invariantsFunctor_map_apply_val, invariantsFunctor_map_apply_val] at h1
    -- h1 : f.f (n+2) (seamZZH n p).1 = R₂.d (fst p).1
    exact h1.symm
  rw [map_sub, hdyR, hToSeamι, hdu, sub_self]

/-- Defining equation of `coordWitness`: `ι(c p) = y_R p - resU p`. -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square: residual core, coordWitness defining equation)
lemma kernelι_coordWitness (n : ℕ) (p : S.seamZZPullback n) :
    (kernel.ι (S.R₁.Y.d (n + 1) (n + 2))).hom (S.coordWitness n p) = S.y_R n p - S.resU n p := by
  apply Function.invFun_eq
  -- range membership: `y_R - u ∈ ker(d¹₁) = im(ι)` via `kernelSequence` exactness
  have hmodexact :
      ((ShortComplex.kernelSequence (S.R₁.Y.d (n + 1) (n + 2))).map
        (forget₂ (Rep k G) (ModuleCat k))).Exact :=
    (ShortComplex.kernelSequence_exact (S.R₁.Y.d (n + 1) (n + 2))).map _
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1 hmodexact _ (S.d_y_R_sub_resU n p)
  exact ⟨a, ha⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Crux coboundary identity (residual snake δ-vs-δ core, `n = 0`).**
The sum of the coordinated 1-cochains `x_L p` and `x_R p` is the coboundary of the
coordination witness `c p` in `seam₁ 0`:
`x_L p + x_R p = d₀₁ (seam₁ 0) (c p)`.  This is the residue of the anticommuting
snake square; it is the fact the consumer glue task needs to discharge `hres`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square n=1: residual coboundary identity)
lemma x_L_add_x_R_eq_d₀₁_coordWitness (n : ℕ) (p : S.seamZZPullback n) (s : G) :
    (@HAdd.hAdd (S.R₁.seam n) (S.R₁.seam n) (S.R₁.seam n) _
        (S.x_L n p s) (S.x_R n p s))
      = groupCohomology.d₀₁ (S.R₁.seam n) (S.coordWitness n p) s := by
  -- work through the mono `ι := kernel.ι (d¹₁)`
  have hinj : Function.Injective ⇑(kernel.ι (S.R₁.Y.d (n + 1) (n + 2))).hom :=
    (Rep.mono_iff_injective _).1 inferInstance
  apply hinj
  -- `ι (x_R p s) = ρ_s y_R - y_R`
  have hxR : (kernel.ι (S.R₁.Y.d (n + 1) (n + 2))).hom (S.x_R n p s)
      = (S.R₁.Y.X (n + 1)).ρ s (S.y_R n p) - S.y_R n p := by
    have h := congrFun (S.interiorSeamMapF_x_R n p) s
    simp only [Function.comp_apply, groupCohomology.d₀₁_hom_apply] at h
    exact h
  -- `ι (x_L p s) = u - ρ_s u` (forced; `f.f (n+1)` mono)
  have hxL : (kernel.ι (S.R₁.Y.d (n + 1) (n + 2))).hom (S.x_L n p s)
      = S.resU n p - (S.R₁.Y.X (n + 1)).ρ s (S.resU n p) := by
    have hmono : Function.Injective ⇑(S.f.f (n + 1)).hom :=
      (Rep.mono_iff_injective (S.f.f (n + 1))).1 (S.termwise_shortExact (n + 1)).mono_f
    apply hmono
    -- `ι₂ (seamMapF n (x_L)) = f.f (n+1) (ι (x_L))`
    have e1 : (S.f.f (n + 1)).hom ((kernel.ι (S.R₁.Y.d (n + 1) (n + 2))).hom (S.x_L n p s))
        = (kernel.ι (S.R₂.Y.d (n + 1) (n + 2))).hom ((S.seamMapF n).hom (S.x_L n p s)) := by
      have h := congrArg (fun m => m.hom (S.x_L n p s)) (S.seamMapF_comp_kernelι n)
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h
      exact h.symm
    -- `seamMapF n (x_L p s) = d₀₁ (R₂.seam n) y_L s`
    have e2 : (S.seamMapF n).hom (S.x_L n p s)
        = groupCohomology.d₀₁ (S.R₂.seam n) (S.y_L n p) s := by
      have h := congrFun (S.seamMapF_x_L n p) s
      exact h
    rw [e1, e2, ← Function.comp_apply (f := ⇑(kernel.ι (S.R₂.Y.d (n + 1) (n + 2))).hom),
        d₀₁_naturality (A := S.R₂.seam n) (kernel.ι (S.R₂.Y.d (n + 1) (n + 2))) (S.y_L n p)]
    simp only [groupCohomology.d₀₁_hom_apply, map_sub, Rep.hom_comm_apply,
      S.f_resU n p, (S.seamZZFst n p).2 s]
    abel
  -- `ι (d₀₁ (seam₁ n) c s) = d₀₁ (Y¹₁) (ι c) s = d₀₁ (Y¹₁) (y_R - u) s`
  have hC : (kernel.ι (S.R₁.Y.d (n + 1) (n + 2))).hom
        (groupCohomology.d₀₁ (S.R₁.seam n) (S.coordWitness n p) s)
      = groupCohomology.d₀₁ (S.R₁.Y.X (n + 1)) (S.y_R n p - S.resU n p) s := by
    rw [← Function.comp_apply (f := ⇑(kernel.ι (S.R₁.Y.d (n + 1) (n + 2))).hom),
        d₀₁_naturality (A := S.R₁.seam n) (kernel.ι (S.R₁.Y.d (n + 1) (n + 2)))
          (S.coordWitness n p),
        S.kernelι_coordWitness n p]
  -- assemble
  rw [map_add, hxL, hxR, hC, groupCohomology.d₀₁_hom_apply, map_sub]
  abel

/-- **Packaged residual-lifts helper (consumer-facing).** Bundles the four
coordinated defining equations with the crux coboundary identity, in the shape the
glue task `foundations-8-3-4-1-3-3-1-3-4-1-1-2-1-1-2` needs to discharge the `hres`
sorry in `seamδ_comp_interiorH1CokerIso_eq_seamZigZagOne`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square n=1: packaged residual lifts)
lemma residualLifts (p : S.seamZZPullback 0) :
    (S.seamShortComplex 0).g.hom (S.y_L 0 p) = ((S.seamZZSnd 0) p).1
      ∧ (S.R₁.seamCorestriction 0).hom (S.y_R 0 p) = ((S.seamZZToSeam 0) p).1
      ∧ ⇑(S.seamShortComplex 0).f.hom ∘ S.x_L 0 p
          = groupCohomology.d₀₁ (S.seamShortComplex 0).X₂ (S.y_L 0 p)
      ∧ ⇑(S.R₁.interiorSeamShortComplex 0).f.hom ∘ S.x_R 0 p
          = groupCohomology.d₀₁ (S.R₁.interiorSeamShortComplex 0).X₂ (S.y_R 0 p)
      ∧ ∀ s, (@HAdd.hAdd (S.R₁.seam 0) (S.R₁.seam 0) (S.R₁.seam 0) _
            (S.x_L 0 p s) (S.x_R 0 p s))
          = groupCohomology.d₀₁ (S.R₁.seam 0) (S.coordWitness 0 p) s :=
  ⟨S.seamMapG_y_L 0 p, S.seamCorestriction_y_R 0 p, S.seamMapF_x_L 0 p,
    S.interiorSeamMapF_x_R 0 p, fun s => S.x_L_add_x_R_eq_d₀₁_coordWitness 0 p s⟩

/-! ### Degree-0 augmentation pullback zig-zag data and coordinated lifts

The DEGREE-0 / AUGMENTATION analogs of the interior pullback zig-zag data
(`seamZZPullback`/`seamZZFst`/`seamZZSnd`/`seamZZH`/`seamZZToSeam`) and the
coordinated cochain lifts (`y_L`/`y_R`/`x_L`/`x_R`/`resU`/`coordWitness`),
specialized to the *augmentation* pullback underlying `seamZigZagZero` /
`les_δ_zero_comp_augH1CokerIso`.  The RIGHT pullback map here is the augmentation
`F(aug₃)` (NOT `F(kernel.ι (d₃ …))` as in the interior `seamZZPullback` family), so
these are genuinely new defs — byte-faithful to the inline `set`-constructions at
the top of `les_δ_zero_comp_augH1CokerIso` (`snd`/`toSeam` are DEFEQ to those inline
`set`s, so the eventual glue can consume them).

The coordinated lifts mirror the interior defs `1:1` but with:
  * LEFT SES  = the coefficient SES `S.hX` (`S.X`, `X₁ = A`), replacing the
    interior `S.seamShortComplex n`;
  * RIGHT SES = the augmentation-seam SES `S.R₁.augSeamShortComplex_shortExact`
    (`X₁ = A` as well), replacing the interior `S.R₁.interiorSeamShortComplex n`;
  * `augZZSnd`/`augZZToSeam` in place of `seamZZSnd`/`seamZZToSeam`.
Both 1-cochains `x_L0`/`x_R0` therefore land in the common `X₁ = A = S.X.X₁`, so the
coordination witness `coordWitness0` lives in `A` (via the mono `S.R₁.aug`, the
AUGMENTATION inclusion `A ↪ Y₁⁰`, which plays the role the interior seam inclusion
`kernel.ι (d₁ (n+1) (n+2))` plays there).  NOTE: the task text describes
`coordWitness0` by analogy as landing in `S.R₁.seam 0` with `kernel.ι (d₁ 1 2)`;
that is a copy-paste artifact from the interior degree-`n` family and is
type-incorrect here (`y_R0 - resU0 : Y₁⁰`, not `Y₁¹`).  The faithful degree-0
witness is the `S.R₁.aug`-preimage in `A`, matching the sibling target
`x_L0 + x_R0 = d₀₁ (A) coordWitness0`. -/

/-- The augmentation pullback `P` of the epi `F(g.f 0)` along `ι₃ := F(aug₃)`
(`F := Rep.invariantsFunctor k G`).  Degree-0 augmentation analog of
`seamZZPullback`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square degree 0: augmentation pullback object)
noncomputable def augZZPullback : ModuleCat k :=
  pullback ((Rep.invariantsFunctor k G).map (S.g.f 0))
    ((Rep.invariantsFunctor k G).map S.R₃.aug)

/-- First projection `P ⟶ F(Y₂⁰)` of the augmentation pullback. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square degree 0: augmentation pullback fst)
noncomputable def augZZFst :
    S.augZZPullback ⟶ (Rep.invariantsFunctor k G).obj (S.R₂.Y.X 0) :=
  pullback.fst ((Rep.invariantsFunctor k G).map (S.g.f 0))
    ((Rep.invariantsFunctor k G).map S.R₃.aug)

/-- Second projection `P ⟶ F(X₃)` of the augmentation pullback; it is epi (pullback
of the epi `F(g.f 0)` in the abelian category `ModuleCat k`).  Defeq to the inline
`snd` in `les_δ_zero_comp_augH1CokerIso`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square degree 0: augmentation pullback snd)
noncomputable def augZZSnd :
    S.augZZPullback ⟶ (Rep.invariantsFunctor k G).obj S.X.X₃ :=
  pullback.snd ((Rep.invariantsFunctor k G).map (S.g.f 0))
    ((Rep.invariantsFunctor k G).map S.R₃.aug)

/-- Defining pullback condition of the augmentation zig-zag. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square degree 0: pullback condition)
lemma augZZ_condition :
    S.augZZFst ≫ (Rep.invariantsFunctor k G).map (S.g.f 0)
      = S.augZZSnd ≫ (Rep.invariantsFunctor k G).map S.R₃.aug := by
  unfold augZZFst augZZSnd
  exact pullback.condition

/-- The second projection of the augmentation pullback is epi. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square degree 0: Epi snd)
instance epi_augZZSnd : Epi S.augZZSnd := by
  have hT0 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact 0) (S.R₁.acyclic 0 0)
  have := hT0.mono_f
  have : Epi ((Rep.invariantsFunctor k G).map (S.g.f 0)) := hT0.epi_g
  unfold augZZSnd
  exact CategoryTheory.Abelian.epi_pullback_of_epi_f _ _

/-- The unique lift `h : P ⟶ F(Y₁¹)` with `h ≫ F(f.f 1)` equal to
`fst ≫ F(d₂ 0 1)`, obtained from the level-`1` invariants SES.  Degree-0
augmentation analog of `seamZZH`; defeq to the inline `h`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square degree 0: lifted map h)
noncomputable def augZZH :
    S.augZZPullback ⟶ (Rep.invariantsFunctor k G).obj (S.R₁.Y.X 1) := by
  have hT1 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact 1) (S.R₁.acyclic 1 0)
  haveI := hT1.mono_f
  refine hT1.exact.lift
    (S.augZZFst ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d 0 1)) ?_
  have hcomm : S.R₂.Y.d 0 1 ≫ S.g.f 1 = S.g.f 0 ≫ S.R₃.Y.d 0 1 := (S.g.comm 0 1).symm
  calc (S.augZZFst ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d 0 1))
          ≫ (Rep.invariantsFunctor k G).map (S.g.f 1)
      = S.augZZFst ≫ ((Rep.invariantsFunctor k G).map (S.R₂.Y.d 0 1)
          ≫ (Rep.invariantsFunctor k G).map (S.g.f 1)) := by rw [Category.assoc]
    _ = S.augZZFst ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d 0 1 ≫ S.g.f 1) := by
          rw [← Functor.map_comp]
    _ = S.augZZFst ≫ (Rep.invariantsFunctor k G).map (S.g.f 0 ≫ S.R₃.Y.d 0 1) := by
          rw [hcomm]
    _ = (S.augZZFst ≫ (Rep.invariantsFunctor k G).map (S.g.f 0))
          ≫ (Rep.invariantsFunctor k G).map (S.R₃.Y.d 0 1) := by
          rw [Functor.map_comp, Category.assoc]
    _ = (S.augZZSnd ≫ (Rep.invariantsFunctor k G).map S.R₃.aug)
          ≫ (Rep.invariantsFunctor k G).map (S.R₃.Y.d 0 1) := by rw [S.augZZ_condition]
    _ = S.augZZSnd ≫ ((Rep.invariantsFunctor k G).map S.R₃.aug
          ≫ (Rep.invariantsFunctor k G).map (S.R₃.Y.d 0 1)) := by rw [Category.assoc]
    _ = S.augZZSnd ≫ (Rep.invariantsFunctor k G).map (S.R₃.aug ≫ S.R₃.Y.d 0 1) := by
          rw [← Functor.map_comp]
    _ = S.augZZSnd ≫ (Rep.invariantsFunctor k G).map
          (0 : S.X.X₃ ⟶ S.R₃.Y.X 1) := by rw [S.R₃.aug_comp]
    _ = 0 := by rw [Functor.map_zero, comp_zero]

/-- Defining equation `hh` of `augZZH`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square degree 0: hh)
lemma augZZH_f :
    S.augZZH ≫ (Rep.invariantsFunctor k G).map (S.f.f 1)
      = S.augZZFst ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d 0 1) := by
  have hT1 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact 1) (S.R₁.acyclic 1 0)
  have := hT1.mono_f
  have hcomm : S.R₂.Y.d 0 1 ≫ S.g.f 1 = S.g.f 0 ≫ S.R₃.Y.d 0 1 := (S.g.comm 0 1).symm
  have hq : (S.augZZFst ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d 0 1))
        ≫ (Rep.invariantsFunctor k G).map (S.g.f 1) = 0 := by
    calc (S.augZZFst ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d 0 1))
            ≫ (Rep.invariantsFunctor k G).map (S.g.f 1)
        = S.augZZFst ≫ ((Rep.invariantsFunctor k G).map (S.R₂.Y.d 0 1)
            ≫ (Rep.invariantsFunctor k G).map (S.g.f 1)) := by rw [Category.assoc]
      _ = S.augZZFst ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d 0 1 ≫ S.g.f 1) := by
            rw [← Functor.map_comp]
      _ = S.augZZFst ≫ (Rep.invariantsFunctor k G).map (S.g.f 0 ≫ S.R₃.Y.d 0 1) := by
            rw [hcomm]
      _ = (S.augZZFst ≫ (Rep.invariantsFunctor k G).map (S.g.f 0))
            ≫ (Rep.invariantsFunctor k G).map (S.R₃.Y.d 0 1) := by
            rw [Functor.map_comp, Category.assoc]
      _ = (S.augZZSnd ≫ (Rep.invariantsFunctor k G).map S.R₃.aug)
            ≫ (Rep.invariantsFunctor k G).map (S.R₃.Y.d 0 1) := by rw [S.augZZ_condition]
      _ = S.augZZSnd ≫ ((Rep.invariantsFunctor k G).map S.R₃.aug
            ≫ (Rep.invariantsFunctor k G).map (S.R₃.Y.d 0 1)) := by rw [Category.assoc]
      _ = S.augZZSnd ≫ (Rep.invariantsFunctor k G).map (S.R₃.aug ≫ S.R₃.Y.d 0 1) := by
            rw [← Functor.map_comp]
      _ = S.augZZSnd ≫ (Rep.invariantsFunctor k G).map
            (0 : S.X.X₃ ⟶ S.R₃.Y.X 1) := by rw [S.R₃.aug_comp]
      _ = 0 := by rw [Functor.map_zero, comp_zero]
  unfold augZZH
  exact hT1.exact.lift_f _ hq

/-- The lifted cocycle map `toSeam : P ⟶ F(seam₁ 0)`, factoring `augZZH` through the
seam `ker(d₁ 1 2)`.  Degree-0 augmentation analog of `seamZZToSeam`; defeq to the
inline `toSeam`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square degree 0: lifted map toSeam)
noncomputable def augZZToSeam :
    S.augZZPullback ⟶ (Rep.invariantsFunctor k G).obj (S.R₁.seam 0) := by
  refine kernel.lift ((Rep.invariantsFunctor k G).map (S.R₁.Y.d 1 2)) S.augZZH ?_
    ≫ (PreservesKernel.iso (Rep.invariantsFunctor k G) (S.R₁.Y.d 1 2)).inv
  have hT2 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact 2) (S.R₁.acyclic 2 0)
  have : Mono ((Rep.invariantsFunctor k G).map (S.f.f 2)) := hT2.mono_f
  apply (cancel_mono ((Rep.invariantsFunctor k G).map (S.f.f 2))).1
  rw [zero_comp]
  calc (S.augZZH ≫ (Rep.invariantsFunctor k G).map (S.R₁.Y.d 1 2))
          ≫ (Rep.invariantsFunctor k G).map (S.f.f 2)
      = S.augZZH ≫ (Rep.invariantsFunctor k G).map (S.R₁.Y.d 1 2 ≫ S.f.f 2) := by
          rw [Category.assoc, ← Functor.map_comp]
    _ = S.augZZH ≫ (Rep.invariantsFunctor k G).map (S.f.f 1 ≫ S.R₂.Y.d 1 2) := by
          rw [S.f.comm 1 2]
    _ = (S.augZZH ≫ (Rep.invariantsFunctor k G).map (S.f.f 1))
          ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d 1 2) := by
          rw [Functor.map_comp, Category.assoc]
    _ = (S.augZZFst ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d 0 1))
          ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d 1 2) := by rw [S.augZZH_f]
    _ = S.augZZFst ≫ ((Rep.invariantsFunctor k G).map (S.R₂.Y.d 0 1)
          ≫ (Rep.invariantsFunctor k G).map (S.R₂.Y.d 1 2)) := by rw [Category.assoc]
    _ = S.augZZFst ≫ (Rep.invariantsFunctor k G).map
          (S.R₂.Y.d 0 1 ≫ S.R₂.Y.d 1 2) := by rw [← Functor.map_comp]
    _ = S.augZZFst ≫ (Rep.invariantsFunctor k G).map
          (0 : S.R₂.Y.X 0 ⟶ S.R₂.Y.X 2) := by rw [HomologicalComplex.d_comp_d]
    _ = 0 := by rw [Functor.map_zero, comp_zero]

/-- Defining equation `htoSeam_ι`: `augZZToSeam` post-composed with
`F(kernel.ι d₁)` recovers `augZZH`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square degree 0: htoSeam_ι)
lemma augZZToSeam_ι :
    S.augZZToSeam ≫ (Rep.invariantsFunctor k G).map (kernel.ι (S.R₁.Y.d 1 2))
      = S.augZZH := by
  have hinv : (PreservesKernel.iso (Rep.invariantsFunctor k G) (S.R₁.Y.d 1 2)).inv
        ≫ (Rep.invariantsFunctor k G).map (kernel.ι (S.R₁.Y.d 1 2))
      = kernel.ι ((Rep.invariantsFunctor k G).map (S.R₁.Y.d 1 2)) := by
    rw [← kernelComparison_comp_ι (S.R₁.Y.d 1 2) (Rep.invariantsFunctor k G),
      ← PreservesKernel.iso_hom, Iso.inv_hom_id_assoc]
  unfold augZZToSeam
  rw [Category.assoc, hinv, kernel.lift_ι]

/-- Left underlying 0-cochain lift (degree 0): an underlying (generally
NON-invariant) preimage of the invariant class `(augZZSnd p).1 : X₃` under the epi
`S.X.g` (`S.hX.epi_g`, via `surjInv`).  LEFT SES is the coefficient SES `S.hX`. -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square degree 0: residual core, left 0-cochain lift y_L0)
noncomputable def y_L0 (p : S.augZZPullback) : S.X.X₂ :=
  Function.surjInv ((Rep.epi_iff_surjective _).1 S.hX.epi_g) ((S.augZZSnd p).1)

/-- Defining equation of `y_L0`: `g (y_L0 p) = (augZZSnd p).1` (on underlyings). -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square degree 0: residual core, y_L0 defining equation)
lemma seamMapG_y_L0 (p : S.augZZPullback) :
    S.X.g.hom (S.y_L0 p) = (S.augZZSnd p).1 :=
  Function.surjInv_eq ((Rep.epi_iff_surjective _).1 S.hX.epi_g) _

/-- Right underlying 0-cochain lift (degree 0): an underlying (generally
NON-invariant) preimage of the invariant class `(augZZToSeam p).1 : seam₁ 0` under
the epi `augCorestriction₁ = augSeamShortComplex.g` (via `surjInv`).  RIGHT SES is
the augmentation-seam SES `S.R₁.augSeamShortComplex`. -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square degree 0: residual core, right 0-cochain lift y_R0)
noncomputable def y_R0 (p : S.augZZPullback) : S.R₁.Y.X 0 :=
  Function.surjInv
    ((Rep.epi_iff_surjective _).1 S.R₁.augSeamShortComplex_shortExact.epi_g)
    ((S.augZZToSeam p).1)

/-- Defining equation of `y_R0`: `augCorestriction₁ (y_R0 p) = (augZZToSeam p).1`. -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square degree 0: residual core, y_R0 defining equation)
lemma augCorestriction_y_R0 (p : S.augZZPullback) :
    S.R₁.augCorestriction.hom (S.y_R0 p) = (S.augZZToSeam p).1 :=
  Function.surjInv_eq
    ((Rep.epi_iff_surjective _).1 S.R₁.augSeamShortComplex_shortExact.epi_g) _

/-- Left 1-cochain lift `x_L0 p : G → A`: the (unique, `S.X.f` mono) underlying
preimage under `S.X.f` of the coboundary `d₀₁ X₂ (y_L0 p)`.  Each value lies in
`im(S.X.f) = ker(S.X.g)` because `g (d₀₁ X₂ (y_L0 p) s) = d₀₁ X₃ ((augZZSnd p).1) s
= 0` (the class `(augZZSnd p).1` is invariant). -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square degree 0: residual core, left 1-cochain lift x_L0)
noncomputable def x_L0 (p : S.augZZPullback) : G → S.X.X₁ :=
  fun s => Function.invFun (⇑S.X.f.hom)
    (groupCohomology.d₀₁ S.X.X₂ (S.y_L0 p) s)

/-- Defining equation of `x_L0`: `f ∘ x_L0 p = d₀₁ X₂ (y_L0 p)` (on underlyings). -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square degree 0: residual core, x_L0 defining equation)
lemma mapF_x_L0 (p : S.augZZPullback) :
    ⇑S.X.f.hom ∘ S.x_L0 p = groupCohomology.d₀₁ S.X.X₂ (S.y_L0 p) := by
  funext s
  simp only [Function.comp_apply, x_L0]
  apply Function.invFun_eq
  have hmodexact : (S.X.map (forget₂ (Rep k G) (ModuleCat k))).Exact := S.hX.exact.map _
  have hg0 : S.X.g.hom (groupCohomology.d₀₁ S.X.X₂ (S.y_L0 p) s) = 0 := by
    have hinv := (S.augZZSnd p).2 s
    simp only [groupCohomology.d₀₁_hom_apply, map_sub]
    rw [Rep.hom_comm_apply, S.seamMapG_y_L0 p]
    exact sub_eq_zero.mpr hinv
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1 hmodexact
    (groupCohomology.d₀₁ S.X.X₂ (S.y_L0 p) s) hg0
  exact ⟨a, ha⟩

/-- Right 1-cochain lift `x_R0 p : G → A`: the (unique, `augSeam.f = aug₁` mono)
underlying preimage under `aug₁` of the coboundary `d₀₁ Y₁⁰ (y_R0 p)`.  Each value
lies in `im(aug₁) = ker(augCorestriction₁)` because `augCorestriction₁ (d₀₁ Y₁⁰
(y_R0 p) s) = d₀₁ (seam₁ 0) ((augZZToSeam p).1) s = 0` (invariant class).  Target `A`
is the SAME module as `x_L0`'s codomain, so `x_L0`/`x_R0` are pointwise-comparable. -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square degree 0: residual core, right 1-cochain lift x_R0)
noncomputable def x_R0 (p : S.augZZPullback) : G → S.X.X₁ :=
  fun s => Function.invFun (⇑S.R₁.augSeamShortComplex.f.hom)
    (groupCohomology.d₀₁ S.R₁.augSeamShortComplex.X₂ (S.y_R0 p) s)

set_option backward.isDefEq.respectTransparency false in
/-- Defining equation of `x_R0`: `aug₁ ∘ x_R0 p = d₀₁ Y₁⁰ (y_R0 p)` (on
underlyings). -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square degree 0: residual core, x_R0 defining equation)
lemma augMapF_x_R0 (p : S.augZZPullback) :
    ⇑S.R₁.augSeamShortComplex.f.hom ∘ S.x_R0 p
      = groupCohomology.d₀₁ S.R₁.augSeamShortComplex.X₂ (S.y_R0 p) := by
  funext s
  simp only [Function.comp_apply, x_R0]
  apply Function.invFun_eq
  have hmodexact :
      (S.R₁.augSeamShortComplex.map (forget₂ (Rep k G) (ModuleCat k))).Exact :=
    S.R₁.augSeamShortComplex_shortExact.exact.map _
  have hg0 : S.R₁.augSeamShortComplex.g.hom
      (groupCohomology.d₀₁ S.R₁.augSeamShortComplex.X₂ (S.y_R0 p) s) = 0 := by
    have hinv := (S.augZZToSeam p).2 s
    have hgy : S.R₁.augSeamShortComplex.g.hom (S.y_R0 p) = (S.augZZToSeam p).1 :=
      S.augCorestriction_y_R0 p
    simp only [groupCohomology.d₀₁_hom_apply, map_sub]
    rw [Rep.hom_comm_apply, hgy]
    exact sub_eq_zero.mpr hinv
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1 hmodexact
    (groupCohomology.d₀₁ S.R₁.augSeamShortComplex.X₂ (S.y_R0 p) s) hg0
  exact ⟨a, ha⟩

/-- The underlying-level preimage `u p : Y₁⁰` with
`f.f 0 (u p) = (fst p).1 - R₂.aug (y_L0 p)`; exists because
`(fst p).1 - R₂.aug (y_L0 p) ∈ ker(g.f 0) = im(f.f 0)`.  The comparison map from
`X₂` to `Y₂⁰` is the augmentation `R₂.aug` (degree-0 analog of the interior seam
inclusion `kernel.ι`). -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square degree 0: residual core, coordination preimage resU0)
noncomputable def resU0 (p : S.augZZPullback) : S.R₁.Y.X 0 :=
  Function.invFun (⇑(S.f.f 0).hom)
    ((S.augZZFst p).1 - S.R₂.aug.hom (S.y_L0 p))

/-- Defining equation of `resU0`: `f.f 0 (resU0 p) = (fst p).1 - R₂.aug (y_L0 p)`. -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square degree 0: residual core, resU0 defining equation)
lemma f_resU0 (p : S.augZZPullback) :
    (S.f.f 0).hom (S.resU0 p)
      = (S.augZZFst p).1 - S.R₂.aug.hom (S.y_L0 p) := by
  apply Function.invFun_eq
  have hmodexact :
      ((ShortComplex.mk (S.f.f 0) (S.g.f 0)
        (by rw [← HomologicalComplex.comp_f, S.fg]; simp)).map
          (forget₂ (Rep k G) (ModuleCat k))).Exact :=
    (S.termwise_shortExact 0).exact.map _
  -- `g.f 0 ((fst p).1) = aug₃ ((snd p).1)` from the pullback condition
  have hga : (S.g.f 0).hom ((S.augZZFst p).1)
      = S.R₃.aug.hom ((S.augZZSnd p).1) := by
    have h0 := congrArg (· p) S.augZZ_condition
    simp only [ModuleCat.comp_apply] at h0
    have h1 := congrArg Subtype.val h0
    rwa [invariantsFunctor_map_apply_val, invariantsFunctor_map_apply_val] at h1
  -- `g.f 0 (R₂.aug (y_L0)) = aug₃ (X.g (y_L0)) = aug₃ ((snd p).1)` via `aug_compat_g`
  have hgYL : (S.g.f 0).hom (S.R₂.aug.hom (S.y_L0 p))
      = S.R₃.aug.hom ((S.augZZSnd p).1) := by
    have h0 := congrArg (fun m => m.hom (S.y_L0 p)) S.aug_compat_g
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h0
    rw [S.seamMapG_y_L0 p] at h0
    exact h0
  have hker : (S.g.f 0).hom
      ((S.augZZFst p).1 - S.R₂.aug.hom (S.y_L0 p)) = 0 := by
    rw [map_sub, hga, hgYL, sub_self]
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1 hmodexact _ hker
  exact ⟨a, ha⟩

/-- `resU0` and `y_R0` have equal `d₁ 0 1`-image, both equal to `(augZZH p).1`, so
their difference is a `d₁ 0 1`-cocycle. -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square degree 0: residual core, d(y_R0 - resU0) = 0)
lemma d_y_R0_sub_resU0 (p : S.augZZPullback) :
    (S.R₁.Y.d 0 1).hom (S.y_R0 p - S.resU0 p) = 0 := by
  -- `d 0 1 (y_R0) = kernel.ι(d 1 2)((augZZToSeam p).1) = (augZZH p).1`
  have hdyR : (S.R₁.Y.d 0 1).hom (S.y_R0 p) = (S.augZZH p).1 := by
    have hcores : S.R₁.augCorestriction ≫ kernel.ι (S.R₁.Y.d 1 2)
        = S.R₁.Y.d 0 1 := kernel.lift_ι _ _ _
    have h0 := congrArg (fun m => m.hom (S.y_R0 p)) hcores
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h0
    rw [S.augCorestriction_y_R0 p] at h0
    have hToSeamι : (kernel.ι (S.R₁.Y.d 1 2)).hom ((S.augZZToSeam p).1)
        = (S.augZZH p).1 := by
      have hh0 := congrArg (· p) S.augZZToSeam_ι
      simp only [ModuleCat.comp_apply] at hh0
      have hh1 := congrArg Subtype.val hh0
      rwa [invariantsFunctor_map_apply_val] at hh1
    rw [← h0, hToSeamι]
  -- `f.f 1 (d 0 1 (resU0)) = R₂.d 0 1 (f.f 0 (resU0)) = f.f 1 ((augZZH p).1)`
  have hdu : (S.R₁.Y.d 0 1).hom (S.resU0 p) = (S.augZZH p).1 := by
    have hmono : Function.Injective ⇑(S.f.f 1).hom :=
      (Rep.mono_iff_injective (S.f.f 1)).1 (S.termwise_shortExact 1).mono_f
    apply hmono
    have hcomm := congrArg (fun m => m.hom (S.resU0 p)) (S.f.comm 0 1)
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hcomm
    rw [← hcomm, S.f_resU0 p, map_sub]
    have hzero : (S.R₂.Y.d 0 1).hom (S.R₂.aug.hom (S.y_L0 p)) = 0 := by
      rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp, S.R₂.aug_comp,
        Rep.zero_hom]
      rfl
    rw [hzero, sub_zero]
    have h0 := congrArg (· p) S.augZZH_f
    simp only [ModuleCat.comp_apply] at h0
    have h1 := congrArg Subtype.val h0
    rw [invariantsFunctor_map_apply_val, invariantsFunctor_map_apply_val] at h1
    exact h1.symm
  rw [map_sub, hdyR, hdu, sub_self]

/-- The coordination witness `c0 p : A`, the unique element of `A = S.X.X₁` with
`aug₁ (c0 p) = y_R0 p - resU0 p`.  Its coboundary realises `x_L0 p + x_R0 p` in `A`
(sibling task).  The mono `S.R₁.aug` (the AUGMENTATION inclusion `A ↪ Y₁⁰`) is the
degree-0 analog of the interior seam inclusion `kernel.ι (d₁ (n+1) (n+2))`. -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square degree 0: residual core, coordination witness coordWitness0)
noncomputable def coordWitness0 (p : S.augZZPullback) : S.X.X₁ :=
  Function.invFun (⇑S.R₁.aug.hom) (S.y_R0 p - S.resU0 p)

/-- Defining equation of `coordWitness0`: `aug₁ (c0 p) = y_R0 p - resU0 p`. -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square degree 0: residual core, coordWitness0 defining equation)
lemma aug_coordWitness0 (p : S.augZZPullback) :
    S.R₁.aug.hom (S.coordWitness0 p) = S.y_R0 p - S.resU0 p := by
  apply Function.invFun_eq
  -- range membership: `y_R0 - resU0 ∈ ker(d₁ 0 1) = im(aug₁)` via `R₁.exact_zero`
  have hmodexact :
      ((ShortComplex.mk S.R₁.aug (S.R₁.Y.d 0 1) S.R₁.aug_comp).map
        (forget₂ (Rep k G) (ModuleCat k))).Exact :=
    S.R₁.exact_zero.map _
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).1 hmodexact _ (S.d_y_R0_sub_resU0 p)
  exact ⟨a, ha⟩

/-- **Crux coboundary identity (residual snake δ-vs-δ core, degree `0`).**
The sum of the coordinated 1-cochains `x_L0 p` and `x_R0 p` is the coboundary of the
coordination witness `coordWitness0 p` in `A = S.X.X₁`:
`x_L0 p + x_R0 p = d₀₁ A (coordWitness0 p)`.  This is the degree-0/augmentation
analog of `x_L_add_x_R_eq_d₀₁_coordWitness`; SIGN-FREE (a plain sum, no leading
`-`), matching the sign-free degree-0 parent statement.

Both cochains land in the common module `A = S.X.X₁`, so the identity is checked in
`A`; we transport through the AUGMENTATION mono `S.R₁.aug : A ↪ Y₁⁰` (the degree-0
analog of the interior seam inclusion `kernel.ι (d₁ (n+1) (n+2))`) via
`d₀₁_naturality`.  `aug (x_R0 s) = d₀₁ Y₁⁰ (y_R0)` is `augMapF_x_R0`;
`aug (x_L0 s) = resU0 - ρ_s resU0` is forced through the mono `f.f 0` using
`aug_compat_f`, `mapF_x_L0`, `f_resU0` and the invariance of `(augZZFst p).1`;
`aug (d₀₁ A coordWitness0) = d₀₁ Y₁⁰ (y_R0 - resU0)` is `aug_coordWitness0`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square degree 0: residual coboundary identity)
lemma x_L0_add_x_R0_eq_d₀₁_coordWitness0 (p : S.augZZPullback) (s : G) :
    S.x_L0 p s + S.x_R0 p s
      = groupCohomology.d₀₁ S.X.X₁ (S.coordWitness0 p) s := by
  -- work through the augmentation mono `aug₁ : A ↪ Y₁⁰`
  have hinj : Function.Injective ⇑S.R₁.aug.hom :=
    (Rep.mono_iff_injective _).1 S.R₁.aug_mono
  apply hinj
  -- `aug (x_R0 s) = ρ_s y_R0 - y_R0`
  have hxR : S.R₁.aug.hom (S.x_R0 p s)
      = (S.R₁.Y.X 0).ρ s (S.y_R0 p) - S.y_R0 p := by
    have h := congrFun (S.augMapF_x_R0 p) s
    simp only at h
    exact h
  -- `aug (x_L0 s) = resU0 - ρ_s resU0` (forced; `f.f 0` mono)
  have hxL : S.R₁.aug.hom (S.x_L0 p s)
      = S.resU0 p - (S.R₁.Y.X 0).ρ s (S.resU0 p) := by
    have hmono : Function.Injective ⇑(S.f.f 0).hom :=
      (Rep.mono_iff_injective (S.f.f 0)).1 (S.termwise_shortExact 0).mono_f
    apply hmono
    -- `f.f 0 (aug (x_L0 s)) = R₂.aug (X.f (x_L0 s))`  via `aug_compat_f`
    have e1 : (S.f.f 0).hom (S.R₁.aug.hom (S.x_L0 p s))
        = S.R₂.aug.hom (S.X.f.hom (S.x_L0 p s)) := by
      have h := congrArg (fun m => m.hom (S.x_L0 p s)) S.aug_compat_f
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h
      exact h
    -- `X.f (x_L0 s) = d₀₁ X₂ y_L0 s`  via `mapF_x_L0`
    have e2 : S.X.f.hom (S.x_L0 p s)
        = groupCohomology.d₀₁ S.X.X₂ (S.y_L0 p) s := by
      exact congrFun (S.mapF_x_L0 p) s
    rw [e1, e2, ← Function.comp_apply (f := ⇑S.R₂.aug.hom),
        d₀₁_naturality (A := S.X.X₂) S.R₂.aug (S.y_L0 p)]
    simp only [groupCohomology.d₀₁_hom_apply, map_sub, Rep.hom_comm_apply,
      S.f_resU0 p, (S.augZZFst p).2 s]
    abel
  -- `aug (d₀₁ A coordWitness0 s) = d₀₁ Y₁⁰ (y_R0 - resU0) s`
  have hC : S.R₁.aug.hom
        (groupCohomology.d₀₁ S.X.X₁ (S.coordWitness0 p) s)
      = groupCohomology.d₀₁ (S.R₁.Y.X 0) (S.y_R0 p - S.resU0 p) s := by
    rw [← Function.comp_apply (f := ⇑S.R₁.aug.hom),
        d₀₁_naturality (A := S.X.X₁) S.R₁.aug (S.coordWitness0 p),
        S.aug_coordWitness0 p]
  -- assemble
  rw [map_add, hxL, hxR, hC, groupCohomology.d₀₁_hom_apply, map_sub]
  abel

/-- **Packaged residual-lifts helper, degree `0` (consumer-facing).** Bundles the
four coordinated defining equations with the crux coboundary identity, in the
existential shape the parent glue `les_δ_zero_comp_augH1CokerIso` consumes (via
`δ₀_apply` on the coefficient SES `S.hX` for the LHS and the augmentation-seam SES
`S.R₁.augSeamShortComplex_shortExact` for the RHS, then `H1π_eq_iff`).  Degree-0
analog of `residualLifts`; SIGN-FREE.  Note the coordination witness `c` lives in
`A = S.X.X₁` (via the augmentation mono `S.R₁.aug`), not in `S.R₁.seam 0` — see
`aug_coordWitness0` / `x_L0_add_x_R0_eq_d₀₁_coordWitness0`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square degree 0: packaged residual lifts)
lemma residualLiftsZero (p : S.augZZPullback) :
    ∃ (yL : S.X.X₂) (yR : S.R₁.Y.X 0) (xL : G → S.X.X₁)
      (xR : G → S.X.X₁) (c : S.X.X₁),
      S.X.g.hom yL = (S.augZZSnd p).1
      ∧ S.R₁.augCorestriction.hom yR = (S.augZZToSeam p).1
      ∧ ⇑S.X.f.hom ∘ xL = groupCohomology.d₀₁ S.X.X₂ yL
      ∧ ⇑S.R₁.augSeamShortComplex.f.hom ∘ xR
          = groupCohomology.d₀₁ S.R₁.augSeamShortComplex.X₂ yR
      ∧ ∀ s, xL s + xR s = groupCohomology.d₀₁ S.X.X₁ c s :=
  ⟨S.y_L0 p, S.y_R0 p, S.x_L0 p, S.x_R0 p, S.coordWitness0 p,
    S.seamMapG_y_L0 p, S.augCorestriction_y_R0 p, S.mapF_x_L0 p,
    S.augMapF_x_R0 p, fun s => S.x_L0_add_x_R0_eq_d₀₁_coordWitness0 p s⟩

/-- **Concrete section-free snake zig-zag, degree `1 → 2`.** The morphism
`(K¹₃)ᴳ ⟶ coker(F seamCorestriction₁ 0) ≅ H²((Y•₁)ᴳ)` (with
`F := Rep.invariantsFunctor k G`) reconstructing the degree `1 → 2` snake
connecting map of `S.fixedPointsShortComplex` **without** choosing a section of the
epi `F(g.f 1)`.

Construction: form the pullback `P` of the epi `F(g.f 1)` along
`ι₃ := F(kernel.ι (d₃ 1 2)) : F(seam₃ 0) ⟶ F(Y¹₃)`; its second projection
`snd : P ⟶ F(seam₃ 0)` is epi (pullback of an epi in the abelian category
`ModuleCat k`).  The first projection `fst : P ⟶ F(Y¹₂)` post-composed with
`F(d₂ 1 2)` lands in `ker(F(g.f 2)) = im(F(f.f 2))` (termwise invariants SES at
level 2), so lifts uniquely (`F(f.f 2)` mono) to `h : P ⟶ F(Y²₁)`, which is a
cocycle (`F(f.f 3)` mono) hence factors through `F(seam₁ 1)`; post-composing
`cokernel.π` gives `φ : P ⟶ coker(F seamCorestriction₁ 0)`.  Finally `φ` kills
`ker(snd) = im(F(f.f 1))` — on that kernel `φ` is realised by a coboundary
`F(seamCorestriction₁ 0)(-)`, zero in the cokernel — so it descends along the epi
`snd` (`(kernelSequence snd).exact.desc`).

This is the independently-built concrete composite: its relation to `δ_fp 1 2` is a
*proved* characterization lemma (sibling task), NOT the definition. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: concrete snake zig-zag n=1)
noncomputable def seamZigZagOne :
    (Rep.invariantsFunctor k G).obj (S.R₃.seam 0)
      ⟶ cokernel ((Rep.invariantsFunctor k G).map (S.R₁.seamCorestriction 0)) := by
  let F := Rep.invariantsFunctor k G
  -- termwise invariants short exact sequences at levels 1, 2, 3
  have hT1 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 1) (S.R₁.acyclic 1 0)
  have hT2 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 2) (S.R₁.acyclic 2 0)
  have hT3 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 3) (S.R₁.acyclic 3 0)
  haveI := hT1.mono_f
  haveI := hT2.mono_f
  haveI : Epi (F.map (S.g.f 1)) := hT1.epi_g
  haveI : Mono (F.map (S.f.f 1)) := hT1.mono_f
  haveI : Mono (F.map (S.f.f 2)) := hT2.mono_f
  haveI : Mono (F.map (S.f.f 3)) := hT3.mono_f
  -- the pullback square
  set ι₃ : F.obj (S.R₃.seam 0) ⟶ F.obj (S.R₃.Y.X 1) :=
    F.map (kernel.ι (S.R₃.Y.d 1 2)) with hι₃
  set P := pullback (F.map (S.g.f 1)) ι₃ with hP
  set fst : P ⟶ F.obj (S.R₂.Y.X 1) := pullback.fst (F.map (S.g.f 1)) ι₃ with hfst
  set snd : P ⟶ F.obj (S.R₃.seam 0) := pullback.snd (F.map (S.g.f 1)) ι₃ with hsnd
  have hpc : fst ≫ F.map (S.g.f 1) = snd ≫ ι₃ := pullback.condition
  haveI : Epi snd := by rw [hsnd]; infer_instance
  -- `q := fst ≫ F(d₂ 1 2)` lands in `ker(F(g.f 2))`
  set q : P ⟶ F.obj (S.R₂.Y.X 2) := fst ≫ F.map (S.R₂.Y.d 1 2) with hq_def
  have hq : q ≫ F.map (S.g.f 2) = 0 := by
    have hcomm : S.R₂.Y.d 1 2 ≫ S.g.f 2 = S.g.f 1 ≫ S.R₃.Y.d 1 2 := (S.g.comm 1 2).symm
    calc q ≫ F.map (S.g.f 2)
        = fst ≫ (F.map (S.R₂.Y.d 1 2) ≫ F.map (S.g.f 2)) := by rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d 1 2 ≫ S.g.f 2) := by rw [← F.map_comp]
      _ = fst ≫ F.map (S.g.f 1 ≫ S.R₃.Y.d 1 2) := by rw [hcomm]
      _ = (fst ≫ F.map (S.g.f 1)) ≫ F.map (S.R₃.Y.d 1 2) := by
            rw [F.map_comp, Category.assoc]
      _ = (snd ≫ ι₃) ≫ F.map (S.R₃.Y.d 1 2) := by rw [hpc]
      _ = snd ≫ (F.map (kernel.ι (S.R₃.Y.d 1 2)) ≫ F.map (S.R₃.Y.d 1 2)) := by
            rw [hι₃, Category.assoc]
      _ = snd ≫ F.map (kernel.ι (S.R₃.Y.d 1 2) ≫ S.R₃.Y.d 1 2) := by rw [← F.map_comp]
      _ = snd ≫ F.map (0 : S.R₃.seam 0 ⟶ S.R₃.Y.X 2) := by rw [kernel.condition]
      _ = 0 := by rw [F.map_zero, comp_zero]
  -- unique lift `h : P ⟶ F(Y²₁)` with `h ≫ F(f.f 2) = q`
  set h : P ⟶ F.obj (S.R₁.Y.X 2) := hT2.exact.lift q hq with hh_def
  have hh : h ≫ F.map (S.f.f 2) = q := hT2.exact.lift_f q hq
  -- `h` is a cocycle: `h ≫ F(d₁ 2 3) = 0`
  have hcocyc : h ≫ F.map (S.R₁.Y.d 2 3) = 0 := by
    apply (cancel_mono (F.map (S.f.f 3))).1
    rw [zero_comp]
    calc (h ≫ F.map (S.R₁.Y.d 2 3)) ≫ F.map (S.f.f 3)
        = h ≫ F.map (S.R₁.Y.d 2 3 ≫ S.f.f 3) := by rw [Category.assoc, ← F.map_comp]
      _ = h ≫ F.map (S.f.f 2 ≫ S.R₂.Y.d 2 3) := by rw [S.f.comm 2 3]
      _ = (h ≫ F.map (S.f.f 2)) ≫ F.map (S.R₂.Y.d 2 3) := by rw [F.map_comp, Category.assoc]
      _ = q ≫ F.map (S.R₂.Y.d 2 3) := by rw [hh]
      _ = fst ≫ (F.map (S.R₂.Y.d 1 2) ≫ F.map (S.R₂.Y.d 2 3)) := by
            rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d 1 2 ≫ S.R₂.Y.d 2 3) := by rw [← F.map_comp]
      _ = fst ≫ F.map (0 : S.R₂.Y.X 1 ⟶ S.R₂.Y.X 3) := by rw [HomologicalComplex.d_comp_d]
      _ = 0 := by rw [F.map_zero, comp_zero]
  -- factor `h` through `F(seam₁ 1) = F(ker(d₁ 2 3))`
  set hker : P ⟶ kernel (F.map (S.R₁.Y.d 2 3)) :=
    kernel.lift (F.map (S.R₁.Y.d 2 3)) h hcocyc with hker_def
  set toSeam : P ⟶ F.obj (S.R₁.seam 1) :=
    hker ≫ (PreservesKernel.iso F (S.R₁.Y.d 2 3)).inv with htoSeam_def
  have hinv : (PreservesKernel.iso F (S.R₁.Y.d 2 3)).inv
        ≫ F.map (kernel.ι (S.R₁.Y.d 2 3)) = kernel.ι (F.map (S.R₁.Y.d 2 3)) := by
    rw [← kernelComparison_comp_ι (S.R₁.Y.d 2 3) F, ← PreservesKernel.iso_hom,
      Iso.inv_hom_id_assoc]
  have htoSeam_ι : toSeam ≫ F.map (kernel.ι (S.R₁.Y.d 2 3)) = h := by
    rw [htoSeam_def, Category.assoc, hinv, hker_def, kernel.lift_ι]
  set φ : P ⟶ cokernel (F.map (S.R₁.seamCorestriction 0)) :=
    toSeam ≫ cokernel.π (F.map (S.R₁.seamCorestriction 0)) with hφ_def
  -- lift `ker(snd) ⟶ F(Y¹₁)` witnessing `ker(snd) = im(F(f.f 1))`
  have hwcond : (kernel.ι snd ≫ fst) ≫ F.map (S.g.f 1) = 0 := by
    rw [Category.assoc, hpc, ← Category.assoc, kernel.condition, zero_comp]
  set w : kernel snd ⟶ F.obj (S.R₁.Y.X 1) := hT1.exact.lift (kernel.ι snd ≫ fst) hwcond
    with hw_def
  have hw : w ≫ F.map (S.f.f 1) = kernel.ι snd ≫ fst := hT1.exact.lift_f _ hwcond
  -- the crux: on `ker(snd)`, `toSeam` is the coboundary `F(seamCorestriction₁ 0) ∘ w`
  have hkey : kernel.ι snd ≫ toSeam = w ≫ F.map (S.R₁.seamCorestriction 0) := by
    have : Mono (F.map (kernel.ι (S.R₁.Y.d 2 3))) := F.map_mono _
    apply (cancel_mono (F.map (kernel.ι (S.R₁.Y.d 2 3)))).1
    rw [Category.assoc, htoSeam_ι, Category.assoc, ← F.map_comp,
      show S.R₁.seamCorestriction 0 ≫ kernel.ι (S.R₁.Y.d 2 3) = S.R₁.Y.d 1 2 from
        kernel.lift_ι _ _ _]
    apply (cancel_mono (F.map (S.f.f 2))).1
    calc (kernel.ι snd ≫ h) ≫ F.map (S.f.f 2)
        = kernel.ι snd ≫ (h ≫ F.map (S.f.f 2)) := by rw [Category.assoc]
      _ = kernel.ι snd ≫ q := by rw [hh]
      _ = (kernel.ι snd ≫ fst) ≫ F.map (S.R₂.Y.d 1 2) := by rw [hq_def, Category.assoc]
      _ = (w ≫ F.map (S.f.f 1)) ≫ F.map (S.R₂.Y.d 1 2) := by rw [hw]
      _ = w ≫ F.map (S.f.f 1 ≫ S.R₂.Y.d 1 2) := by rw [Category.assoc, ← F.map_comp]
      _ = w ≫ F.map (S.R₁.Y.d 1 2 ≫ S.f.f 2) := by rw [S.f.comm 1 2]
      _ = (w ≫ F.map (S.R₁.Y.d 1 2)) ≫ F.map (S.f.f 2) := by rw [F.map_comp, Category.assoc]
  have hkill : kernel.ι snd ≫ φ = 0 := by
    rw [hφ_def, ← Category.assoc, hkey, Category.assoc, cokernel.condition, comp_zero]
  haveI : Epi (kernelSequence snd).g := ‹Epi snd›
  exact (kernelSequence_exact snd).desc φ hkill

set_option backward.isDefEq.respectTransparency false in
/-- **Snake characterization of `seamZigZagOne`, degree `1 → 2`.** The concrete
section-free zig-zag `seamZigZagOne` realises the fixed-point snake connecting map
`δ_fp 1 2` on cocycle representatives: transported through the source degree-1 cycle
section `pOne` (`H¹((Y•₃)ᴳ)`) and the target degree-2 identification
`fixedPointsHomologyCokerIso 0` (`H²((Y•₁)ᴳ) ≅ coker(F seamCorestriction₁ 0)`), the
snake map `δ_fp 1 2` agrees with `seamZigZagOne`.

Proof: reconstruct the pullback zig-zag `(fst, snd, h, toSeam, φ)` of `seamZigZagOne`
(its defining descent gives `snd ≫ seamZigZagOne = φ`).  Since `pOne` is an
isomorphism, cancel the epi `snd ≫ pOne⁻¹`; on it the RHS is `φ` and the LHS is
computed by `HomologySequence.δ_eq` applied to the explicit zig-zag
`x₃ = snd ≫ ι₃`, `x₂ = fst`, `x₁ = h` (exactly the pullback data), followed by the
degree-2 `homologyπ_comp_fixedPointsHomologyCokerIso_hom` identification, which
recovers `toSeam ≫ cokernel.π = φ`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: seamZigZagOne realises δ_fp 1 2)
lemma pOne_seamZigZagOne :
    S.R₃.fixedPoints.homologyπ 1 ≫ S.δ_fp 1 2 rfl
        ≫ (S.R₁.fixedPointsHomologyCokerIso 0).hom
      = S.R₃.pOne ≫ S.seamZigZagOne := by
  let F := Rep.invariantsFunctor k G
  have hT1 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 1) (S.R₁.acyclic 1 0)
  have hT2 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 2) (S.R₁.acyclic 2 0)
  have hT3 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 3) (S.R₁.acyclic 3 0)
  have := hT1.mono_f
  have := hT2.mono_f
  have : Epi (F.map (S.g.f 1)) := hT1.epi_g
  have : Mono (F.map (S.f.f 1)) := hT1.mono_f
  have : Mono (F.map (S.f.f 2)) := hT2.mono_f
  have : Mono (F.map (S.f.f 3)) := hT3.mono_f
  set ι₃ : F.obj (S.R₃.seam 0) ⟶ F.obj (S.R₃.Y.X 1) :=
    F.map (kernel.ι (S.R₃.Y.d 1 2)) with hι₃
  set P := pullback (F.map (S.g.f 1)) ι₃ with hP
  set fst : P ⟶ F.obj (S.R₂.Y.X 1) := pullback.fst (F.map (S.g.f 1)) ι₃ with hfst
  set snd : P ⟶ F.obj (S.R₃.seam 0) := pullback.snd (F.map (S.g.f 1)) ι₃ with hsnd
  have hpc : fst ≫ F.map (S.g.f 1) = snd ≫ ι₃ := pullback.condition
  have : Epi snd := by rw [hsnd]; infer_instance
  set q : P ⟶ F.obj (S.R₂.Y.X 2) := fst ≫ F.map (S.R₂.Y.d 1 2) with hq_def
  have hq : q ≫ F.map (S.g.f 2) = 0 := by
    have hcomm : S.R₂.Y.d 1 2 ≫ S.g.f 2 = S.g.f 1 ≫ S.R₃.Y.d 1 2 := (S.g.comm 1 2).symm
    calc q ≫ F.map (S.g.f 2)
        = fst ≫ (F.map (S.R₂.Y.d 1 2) ≫ F.map (S.g.f 2)) := by rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d 1 2 ≫ S.g.f 2) := by rw [← F.map_comp]
      _ = fst ≫ F.map (S.g.f 1 ≫ S.R₃.Y.d 1 2) := by rw [hcomm]
      _ = (fst ≫ F.map (S.g.f 1)) ≫ F.map (S.R₃.Y.d 1 2) := by
            rw [F.map_comp, Category.assoc]
      _ = (snd ≫ ι₃) ≫ F.map (S.R₃.Y.d 1 2) := by rw [hpc]
      _ = snd ≫ (F.map (kernel.ι (S.R₃.Y.d 1 2)) ≫ F.map (S.R₃.Y.d 1 2)) := by
            rw [hι₃, Category.assoc]
      _ = snd ≫ F.map (kernel.ι (S.R₃.Y.d 1 2) ≫ S.R₃.Y.d 1 2) := by rw [← F.map_comp]
      _ = snd ≫ F.map (0 : S.R₃.seam 0 ⟶ S.R₃.Y.X 2) := by rw [kernel.condition]
      _ = 0 := by rw [F.map_zero, comp_zero]
  set h : P ⟶ F.obj (S.R₁.Y.X 2) := hT2.exact.lift q hq with hh_def
  have hh : h ≫ F.map (S.f.f 2) = q := hT2.exact.lift_f q hq
  have hcocyc : h ≫ F.map (S.R₁.Y.d 2 3) = 0 := by
    apply (cancel_mono (F.map (S.f.f 3))).1
    rw [zero_comp]
    calc (h ≫ F.map (S.R₁.Y.d 2 3)) ≫ F.map (S.f.f 3)
        = h ≫ F.map (S.R₁.Y.d 2 3 ≫ S.f.f 3) := by rw [Category.assoc, ← F.map_comp]
      _ = h ≫ F.map (S.f.f 2 ≫ S.R₂.Y.d 2 3) := by rw [S.f.comm 2 3]
      _ = (h ≫ F.map (S.f.f 2)) ≫ F.map (S.R₂.Y.d 2 3) := by rw [F.map_comp, Category.assoc]
      _ = q ≫ F.map (S.R₂.Y.d 2 3) := by rw [hh]
      _ = fst ≫ (F.map (S.R₂.Y.d 1 2) ≫ F.map (S.R₂.Y.d 2 3)) := by
            rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d 1 2 ≫ S.R₂.Y.d 2 3) := by rw [← F.map_comp]
      _ = fst ≫ F.map (0 : S.R₂.Y.X 1 ⟶ S.R₂.Y.X 3) := by rw [HomologicalComplex.d_comp_d]
      _ = 0 := by rw [F.map_zero, comp_zero]
  set hker : P ⟶ kernel (F.map (S.R₁.Y.d 2 3)) :=
    kernel.lift (F.map (S.R₁.Y.d 2 3)) h hcocyc with hker_def
  set toSeam : P ⟶ F.obj (S.R₁.seam 1) :=
    hker ≫ (PreservesKernel.iso F (S.R₁.Y.d 2 3)).inv with htoSeam_def
  have hinv : (PreservesKernel.iso F (S.R₁.Y.d 2 3)).inv
        ≫ F.map (kernel.ι (S.R₁.Y.d 2 3)) = kernel.ι (F.map (S.R₁.Y.d 2 3)) := by
    rw [← kernelComparison_comp_ι (S.R₁.Y.d 2 3) F, ← PreservesKernel.iso_hom,
      Iso.inv_hom_id_assoc]
  have htoSeam_ι : toSeam ≫ F.map (kernel.ι (S.R₁.Y.d 2 3)) = h := by
    rw [htoSeam_def, Category.assoc, hinv, hker_def, kernel.lift_ι]
  set φ : P ⟶ cokernel (F.map (S.R₁.seamCorestriction 0)) :=
    toSeam ≫ cokernel.π (F.map (S.R₁.seamCorestriction 0)) with hφ_def
  have hwcond : (kernel.ι snd ≫ fst) ≫ F.map (S.g.f 1) = 0 := by
    rw [Category.assoc, hpc, ← Category.assoc, kernel.condition, zero_comp]
  set w : kernel snd ⟶ F.obj (S.R₁.Y.X 1) := hT1.exact.lift (kernel.ι snd ≫ fst) hwcond
    with hw_def
  have hw : w ≫ F.map (S.f.f 1) = kernel.ι snd ≫ fst := hT1.exact.lift_f _ hwcond
  have hkey : kernel.ι snd ≫ toSeam = w ≫ F.map (S.R₁.seamCorestriction 0) := by
    have : Mono (F.map (kernel.ι (S.R₁.Y.d 2 3))) := F.map_mono _
    apply (cancel_mono (F.map (kernel.ι (S.R₁.Y.d 2 3)))).1
    rw [Category.assoc, htoSeam_ι, Category.assoc, ← F.map_comp,
      show S.R₁.seamCorestriction 0 ≫ kernel.ι (S.R₁.Y.d 2 3) = S.R₁.Y.d 1 2 from
        kernel.lift_ι _ _ _]
    apply (cancel_mono (F.map (S.f.f 2))).1
    calc (kernel.ι snd ≫ h) ≫ F.map (S.f.f 2)
        = kernel.ι snd ≫ (h ≫ F.map (S.f.f 2)) := by rw [Category.assoc]
      _ = kernel.ι snd ≫ q := by rw [hh]
      _ = (kernel.ι snd ≫ fst) ≫ F.map (S.R₂.Y.d 1 2) := by rw [hq_def, Category.assoc]
      _ = (w ≫ F.map (S.f.f 1)) ≫ F.map (S.R₂.Y.d 1 2) := by rw [hw]
      _ = w ≫ F.map (S.f.f 1 ≫ S.R₂.Y.d 1 2) := by rw [Category.assoc, ← F.map_comp]
      _ = w ≫ F.map (S.R₁.Y.d 1 2 ≫ S.f.f 2) := by rw [S.f.comm 1 2]
      _ = (w ≫ F.map (S.R₁.Y.d 1 2)) ≫ F.map (S.f.f 2) := by rw [F.map_comp, Category.assoc]
  have hkill : kernel.ι snd ≫ φ = 0 := by
    rw [hφ_def, ← Category.assoc, hkey, Category.assoc, cokernel.condition, comp_zero]
  have : Epi (kernelSequence snd).g := ‹Epi snd›
  -- the defining descent of `seamZigZagOne`
  have hdesc : snd ≫ S.seamZigZagOne = φ := by
    have h1 : S.seamZigZagOne = (kernelSequence_exact snd).desc φ hkill := by
      with_unfolding_all rfl
    rw [h1]
    exact (kernelSequence_exact snd).g_desc φ hkill
  -- degree-1 cocycle `snd ≫ ι₃` and its `liftCycles`
  have hx₃ : (snd ≫ ι₃) ≫ S.R₃.fixedPoints.d 1 2 = 0 := by
    change (snd ≫ F.map (kernel.ι (S.R₃.Y.d 1 2))) ≫ F.map (S.R₃.Y.d 1 2) = 0
    rw [Category.assoc, ← F.map_comp, kernel.condition, F.map_zero, comp_zero]
  -- `pOne⁻¹ ≫ iCycles = ι₃`, hence `snd ≫ pOne⁻¹` is the `liftCycles` of `snd ≫ ι₃`
  have hpinv : inv S.R₃.pOne ≫ S.R₃.fixedPoints.iCycles 1 = ι₃ := by
    rw [hι₃, ← S.R₃.pOne_comp, IsIso.inv_hom_id_assoc]
  have hβ : snd ≫ inv S.R₃.pOne
      = S.R₃.fixedPoints.liftCycles (snd ≫ ι₃) 2 ((ComplexShape.up ℕ).next_eq' rfl) hx₃ := by
    apply (cancel_mono (S.R₃.fixedPoints.iCycles 1)).1
    rw [HomologicalComplex.liftCycles_i, Category.assoc, hpinv]
  -- the snake `δ_eq` on the explicit pullback zig-zag `(snd ≫ ι₃, fst, h)`
  have hδeq := S.fixedPointsShortComplex_shortExact.δ_eq 1 2 rfl (snd ≫ ι₃) hx₃
    fst hpc h (by
      change h ≫ F.map (S.f.f 2) = fst ≫ F.map (S.R₂.Y.d 1 2)
      rw [hh, hq_def]) 3 ((ComplexShape.up ℕ).next_eq' rfl)
  -- assemble
  apply (cancel_epi (snd ≫ inv S.R₃.pOne)).1
  -- RHS collapses to `φ`
  rw [show (snd ≫ inv S.R₃.pOne) ≫ S.R₃.pOne ≫ S.seamZigZagOne = φ from by
        rw [Category.assoc, IsIso.inv_hom_id_assoc, hdesc]]
  -- LHS: unfold δ_fp, use hβ, δ_eq, and the degree-2 coker identification.
  -- Restate δ_eq in `Rᵢ.fixedPoints` form (defeq to the `fixedPointsShortComplex.Xᵢ` form).
  have hδeq2 : S.R₃.fixedPoints.liftCycles (snd ≫ ι₃) 2
          ((ComplexShape.up ℕ).next_eq' rfl) hx₃
        ≫ S.R₃.fixedPoints.homologyπ 1 ≫ S.fixedPointsShortComplex_shortExact.δ 1 2 rfl
      = S.R₁.fixedPoints.liftCycles h 3 ((ComplexShape.up ℕ).next_eq' rfl) hcocyc
        ≫ S.R₁.fixedPoints.homologyπ 2 := hδeq
  have hcoker : S.R₁.fixedPoints.homologyπ 2 ≫ (S.R₁.fixedPointsHomologyCokerIso 0).hom
      = (kernel.lift (F.map (S.R₁.Y.d 2 3)) (S.R₁.fixedPoints.iCycles 2)
            (S.R₁.fixedPoints.iCycles_d 2 3)
          ≫ (PreservesKernel.iso F (S.R₁.Y.d 2 3)).inv)
        ≫ cokernel.π (F.map (S.R₁.seamCorestriction 0)) :=
    S.R₁.homologyπ_comp_fixedPointsHomologyCokerIso_hom 0
  unfold AcyclicResolutionSES.δ_fp
  rw [hβ, reassoc_of% hδeq2, hcoker,
    hφ_def, htoSeam_def, hker_def, ← Category.assoc, ← Category.assoc]
  -- reduce to `liftCycles h ≫ kernel.lift (iCycles) = kernel.lift h`
  congr 2
  apply (cancel_mono (kernel.ι (F.map (S.R₁.Y.d 2 3)))).1
  rw [Category.assoc, kernel.lift_ι, HomologicalComplex.liftCycles_i, kernel.lift_ι]

/-- **Source-side well-definedness of the degree-`1` snake zig-zag.** The composite
`F(augCorestriction₃) ≫ seamZigZagOne` (with `F := Rep.invariantsFunctor k G`) is
zero.  Mathematically: an augmentation-image cocycle in `(K¹₃)ᴳ` is a `d⁰`-boundary,
and the snake zig-zag of a boundary is again a boundary, hence `0` in
`coker(F seamCorestriction₁ 0)`.

Section-free proof: precompose with the epi `F(g.f 0)` (level-`0` termwise
invariants SES).  Then `F(g.f 0 ≫ augCorestriction₃)` lifts along the epi
`snd : P ⟶ F(seam₃ 0)` of the `seamZigZagOne` pullback `P`, via
`t := pullback.lift (F(d₂ 0 1)) (F(g.f 0 ≫ augCorestriction₃))` — the pullback
condition holds because `augCorestriction₃ ≫ kernel.ι(d₃ 1 2) = d₃ 0 1` and
`d₂ 0 1 ≫ g.f 1 = g.f 0 ≫ d₃ 0 1`.  Along this lift the internal cocycle
`h` vanishes (`t ≫ fst ≫ F(d₂ 1 2) = F(d₂ 0 1 ≫ d₂ 1 2) = 0`), so `t ≫ toSeam = 0`
and hence `t ≫ φ = 0`; since `snd ≫ seamZigZagOne = φ` (`g_desc`), the composite is
zero. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: source well-definedness n=1)
lemma augCorestriction_comp_seamZigZagOne :
    (Rep.invariantsFunctor k G).map S.R₃.augCorestriction ≫ S.seamZigZagOne = 0 := by
  let F := Rep.invariantsFunctor k G
  -- termwise invariants short exact sequences at levels 1, 2, 3
  have hT1 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 1) (S.R₁.acyclic 1 0)
  have hT2 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 2) (S.R₁.acyclic 2 0)
  have hT3 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 3) (S.R₁.acyclic 3 0)
  have := hT1.mono_f
  have := hT2.mono_f
  have : Epi (F.map (S.g.f 1)) := hT1.epi_g
  have : Mono (F.map (S.f.f 1)) := hT1.mono_f
  have : Mono (F.map (S.f.f 2)) := hT2.mono_f
  have : Mono (F.map (S.f.f 3)) := hT3.mono_f
  -- the pullback square (reconstructed identically to `seamZigZagOne`)
  set ι₃ : F.obj (S.R₃.seam 0) ⟶ F.obj (S.R₃.Y.X 1) :=
    F.map (kernel.ι (S.R₃.Y.d 1 2)) with hι₃
  set P := pullback (F.map (S.g.f 1)) ι₃ with hP
  set fst : P ⟶ F.obj (S.R₂.Y.X 1) := pullback.fst (F.map (S.g.f 1)) ι₃ with hfst
  set snd : P ⟶ F.obj (S.R₃.seam 0) := pullback.snd (F.map (S.g.f 1)) ι₃ with hsnd
  have hpc : fst ≫ F.map (S.g.f 1) = snd ≫ ι₃ := pullback.condition
  have : Epi snd := by rw [hsnd]; infer_instance
  set q : P ⟶ F.obj (S.R₂.Y.X 2) := fst ≫ F.map (S.R₂.Y.d 1 2) with hq_def
  have hq : q ≫ F.map (S.g.f 2) = 0 := by
    have hcomm : S.R₂.Y.d 1 2 ≫ S.g.f 2 = S.g.f 1 ≫ S.R₃.Y.d 1 2 := (S.g.comm 1 2).symm
    calc q ≫ F.map (S.g.f 2)
        = fst ≫ (F.map (S.R₂.Y.d 1 2) ≫ F.map (S.g.f 2)) := by rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d 1 2 ≫ S.g.f 2) := by rw [← F.map_comp]
      _ = fst ≫ F.map (S.g.f 1 ≫ S.R₃.Y.d 1 2) := by rw [hcomm]
      _ = (fst ≫ F.map (S.g.f 1)) ≫ F.map (S.R₃.Y.d 1 2) := by
            rw [F.map_comp, Category.assoc]
      _ = (snd ≫ ι₃) ≫ F.map (S.R₃.Y.d 1 2) := by rw [hpc]
      _ = snd ≫ (F.map (kernel.ι (S.R₃.Y.d 1 2)) ≫ F.map (S.R₃.Y.d 1 2)) := by
            rw [hι₃, Category.assoc]
      _ = snd ≫ F.map (kernel.ι (S.R₃.Y.d 1 2) ≫ S.R₃.Y.d 1 2) := by rw [← F.map_comp]
      _ = snd ≫ F.map (0 : S.R₃.seam 0 ⟶ S.R₃.Y.X 2) := by rw [kernel.condition]
      _ = 0 := by rw [F.map_zero, comp_zero]
  set h : P ⟶ F.obj (S.R₁.Y.X 2) := hT2.exact.lift q hq with hh_def
  have hh : h ≫ F.map (S.f.f 2) = q := hT2.exact.lift_f q hq
  have hcocyc : h ≫ F.map (S.R₁.Y.d 2 3) = 0 := by
    apply (cancel_mono (F.map (S.f.f 3))).1
    rw [zero_comp]
    calc (h ≫ F.map (S.R₁.Y.d 2 3)) ≫ F.map (S.f.f 3)
        = h ≫ F.map (S.R₁.Y.d 2 3 ≫ S.f.f 3) := by rw [Category.assoc, ← F.map_comp]
      _ = h ≫ F.map (S.f.f 2 ≫ S.R₂.Y.d 2 3) := by rw [S.f.comm 2 3]
      _ = (h ≫ F.map (S.f.f 2)) ≫ F.map (S.R₂.Y.d 2 3) := by rw [F.map_comp, Category.assoc]
      _ = q ≫ F.map (S.R₂.Y.d 2 3) := by rw [hh]
      _ = fst ≫ (F.map (S.R₂.Y.d 1 2) ≫ F.map (S.R₂.Y.d 2 3)) := by
            rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d 1 2 ≫ S.R₂.Y.d 2 3) := by rw [← F.map_comp]
      _ = fst ≫ F.map (0 : S.R₂.Y.X 1 ⟶ S.R₂.Y.X 3) := by rw [HomologicalComplex.d_comp_d]
      _ = 0 := by rw [F.map_zero, comp_zero]
  set hker : P ⟶ kernel (F.map (S.R₁.Y.d 2 3)) :=
    kernel.lift (F.map (S.R₁.Y.d 2 3)) h hcocyc with hker_def
  set toSeam : P ⟶ F.obj (S.R₁.seam 1) :=
    hker ≫ (PreservesKernel.iso F (S.R₁.Y.d 2 3)).inv with htoSeam_def
  have hinv : (PreservesKernel.iso F (S.R₁.Y.d 2 3)).inv
        ≫ F.map (kernel.ι (S.R₁.Y.d 2 3)) = kernel.ι (F.map (S.R₁.Y.d 2 3)) := by
    rw [← kernelComparison_comp_ι (S.R₁.Y.d 2 3) F, ← PreservesKernel.iso_hom,
      Iso.inv_hom_id_assoc]
  have htoSeam_ι : toSeam ≫ F.map (kernel.ι (S.R₁.Y.d 2 3)) = h := by
    rw [htoSeam_def, Category.assoc, hinv, hker_def, kernel.lift_ι]
  set φ : P ⟶ cokernel (F.map (S.R₁.seamCorestriction 0)) :=
    toSeam ≫ cokernel.π (F.map (S.R₁.seamCorestriction 0)) with hφ_def
  have hwcond : (kernel.ι snd ≫ fst) ≫ F.map (S.g.f 1) = 0 := by
    rw [Category.assoc, hpc, ← Category.assoc, kernel.condition, zero_comp]
  set w : kernel snd ⟶ F.obj (S.R₁.Y.X 1) := hT1.exact.lift (kernel.ι snd ≫ fst) hwcond
    with hw_def
  have hw : w ≫ F.map (S.f.f 1) = kernel.ι snd ≫ fst := hT1.exact.lift_f _ hwcond
  have hkey : kernel.ι snd ≫ toSeam = w ≫ F.map (S.R₁.seamCorestriction 0) := by
    have : Mono (F.map (kernel.ι (S.R₁.Y.d 2 3))) := F.map_mono _
    apply (cancel_mono (F.map (kernel.ι (S.R₁.Y.d 2 3)))).1
    rw [Category.assoc, htoSeam_ι, Category.assoc, ← F.map_comp,
      show S.R₁.seamCorestriction 0 ≫ kernel.ι (S.R₁.Y.d 2 3) = S.R₁.Y.d 1 2 from
        kernel.lift_ι _ _ _]
    apply (cancel_mono (F.map (S.f.f 2))).1
    calc (kernel.ι snd ≫ h) ≫ F.map (S.f.f 2)
        = kernel.ι snd ≫ (h ≫ F.map (S.f.f 2)) := by rw [Category.assoc]
      _ = kernel.ι snd ≫ q := by rw [hh]
      _ = (kernel.ι snd ≫ fst) ≫ F.map (S.R₂.Y.d 1 2) := by rw [hq_def, Category.assoc]
      _ = (w ≫ F.map (S.f.f 1)) ≫ F.map (S.R₂.Y.d 1 2) := by rw [hw]
      _ = w ≫ F.map (S.f.f 1 ≫ S.R₂.Y.d 1 2) := by rw [Category.assoc, ← F.map_comp]
      _ = w ≫ F.map (S.R₁.Y.d 1 2 ≫ S.f.f 2) := by rw [S.f.comm 1 2]
      _ = (w ≫ F.map (S.R₁.Y.d 1 2)) ≫ F.map (S.f.f 2) := by rw [F.map_comp, Category.assoc]
  have hkill : kernel.ι snd ≫ φ = 0 := by
    rw [hφ_def, ← Category.assoc, hkey, Category.assoc, cokernel.condition, comp_zero]
  have : Epi (kernelSequence snd).g := ‹Epi snd›
  -- `snd` descends `seamZigZagOne` to `φ` (universal property of the desc)
  have key : snd ≫ S.seamZigZagOne = φ := by
    unfold seamZigZagOne
    exact (kernelSequence_exact snd).g_desc φ hkill
  -- reduce along the epi `F(g.f 0)` (level-0 termwise invariants SES)
  have hT0 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 0) (S.R₁.acyclic 0 0)
  have : Epi (F.map (S.g.f 0)) := hT0.epi_g
  apply (cancel_epi (F.map (S.g.f 0))).1
  rw [comp_zero, ← Category.assoc, ← F.map_comp]
  -- goal: `F(g.f 0 ≫ augCorestriction₃) ≫ seamZigZagOne = 0`
  have hab : F.map (S.R₂.Y.d 0 1) ≫ F.map (S.g.f 1)
      = F.map (S.g.f 0 ≫ S.R₃.augCorestriction) ≫ ι₃ := by
    rw [hι₃, ← F.map_comp, ← F.map_comp]
    congr 1
    rw [Category.assoc,
      show S.R₃.augCorestriction ≫ kernel.ι (S.R₃.Y.d 1 2) = S.R₃.Y.d 0 1 from
        kernel.lift_ι _ _ _]
    exact (S.g.comm 0 1).symm
  set t : F.obj (S.R₂.Y.X 0) ⟶ P :=
    pullback.lift (F.map (S.R₂.Y.d 0 1)) (F.map (S.g.f 0 ≫ S.R₃.augCorestriction)) hab
    with ht_def
  have htfst : t ≫ fst = F.map (S.R₂.Y.d 0 1) := by
    rw [ht_def, hfst]; exact pullback.lift_fst _ _ _
  have htsnd : t ≫ snd = F.map (S.g.f 0 ≫ S.R₃.augCorestriction) := by
    rw [ht_def, hsnd]; exact pullback.lift_snd _ _ _
  have hth : t ≫ h = 0 := by
    apply (cancel_mono (F.map (S.f.f 2))).1
    rw [zero_comp, Category.assoc, hh, hq_def, ← Category.assoc, htfst,
      ← F.map_comp, HomologicalComplex.d_comp_d, F.map_zero]
  have htts : t ≫ toSeam = 0 := by
    have : Mono (F.map (kernel.ι (S.R₁.Y.d 2 3))) := F.map_mono _
    apply (cancel_mono (F.map (kernel.ι (S.R₁.Y.d 2 3)))).1
    rw [zero_comp, Category.assoc, htoSeam_ι, hth]
  rw [← htsnd, Category.assoc, key, hφ_def, ← Category.assoc, htts, zero_comp]

/-- **Induced cokernel map for the degree-`1` fixed-point δ-square.** Packages the
section-free snake zig-zag `seamZigZagOne` as a map between the cokernel
presentations `coker(F augCorestriction₃) ≅ H¹((Y•₃)ᴳ)` (source) and
`coker(F seamCorestriction₁ 0) ≅ H²((Y•₁)ᴳ)` (target), via `cokernel.desc` using
the source-side well-definedness `augCorestriction_comp_seamZigZagOne`.  This is the
independently-built induced map; its intertwining with `δ_fp 1 2` is the separate
δ-square task (`foundations-8-3-4-1-3-3-1-3-2-2`), NOT its definition. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: degree-1 induced coker map)
noncomputable def inducedCokerMapOne :
    cokernel ((Rep.invariantsFunctor k G).map S.R₃.augCorestriction)
      ⟶ cokernel ((Rep.invariantsFunctor k G).map (S.R₁.seamCorestriction 0)) :=
  cokernel.desc ((Rep.invariantsFunctor k G).map S.R₃.augCorestriction) S.seamZigZagOne
    S.augCorestriction_comp_seamZigZagOne

/-- **Concrete section-free snake zig-zag, degree `0 → 1`.** The morphism
`(X₃)ᴳ ⟶ coker(F augCorestriction₁) ≅ H¹((Y•₁)ᴳ)` (with
`F := Rep.invariantsFunctor k G`) reconstructing the degree `0 → 1` snake
connecting map of `S.fixedPointsShortComplex` **without** choosing a section of the
epi `F(g.f 0)`.  This is the degree-0 analog of `seamZigZagOne`, built through the
*augmentation* SES `0 → X₃ → Y₃⁰ → seam₃ 0 → 0` (`augSeamShortComplex`) instead of
the interior seam SES: `ι₃ := F(aug₃) : F(X₃) ⟶ F(Y₃⁰)` replaces
`F(kernel.ι (d₃ 1 2))`, and every degree index is shifted down by one.

Construction: form the pullback `P` of the epi `F(g.f 0)` along `ι₃`; its second
projection `snd : P ⟶ F(X₃)` is epi (pullback of an epi in the abelian category
`ModuleCat k`).  The first projection `fst : P ⟶ F(Y₂⁰)` post-composed with
`F(d₂ 0 1)` lands in `ker(F(g.f 1)) = im(F(f.f 1))` (termwise invariants SES at
level 1), so lifts uniquely (`F(f.f 1)` mono) to `h : P ⟶ F(Y₁¹)`, which is a
cocycle (`F(f.f 2)` mono) hence factors through `F(seam₁ 0)`; post-composing
`cokernel.π` gives `φ : P ⟶ coker(F augCorestriction₁)`.  Finally `φ` kills
`ker(snd) = im(F(f.f 0))` — on that kernel `φ` is realised by a coboundary
`F(augCorestriction₁)(-)`, zero in the cokernel — so it descends along the epi
`snd` (`(kernelSequence snd).exact.desc`).

This is the independently-built concrete composite; its relation to `δ_fp 0 1` is a
*proved* characterization (sibling tasks foundations-8-3-4-1-3-3-1-2-3-3 and -4),
NOT the definition. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: concrete snake zig-zag n=0)
noncomputable def seamZigZagZero :
    (Rep.invariantsFunctor k G).obj S.X.X₃
      ⟶ cokernel ((Rep.invariantsFunctor k G).map S.R₁.augCorestriction) := by
  let F := Rep.invariantsFunctor k G
  -- termwise invariants short exact sequences at levels 0, 1, 2
  have hT0 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 0) (S.R₁.acyclic 0 0)
  have hT1 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 1) (S.R₁.acyclic 1 0)
  have hT2 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 2) (S.R₁.acyclic 2 0)
  haveI := hT0.mono_f
  haveI := hT1.mono_f
  haveI : Epi (F.map (S.g.f 0)) := hT0.epi_g
  haveI : Mono (F.map (S.f.f 0)) := hT0.mono_f
  haveI : Mono (F.map (S.f.f 1)) := hT1.mono_f
  haveI : Mono (F.map (S.f.f 2)) := hT2.mono_f
  -- the pullback square (augmentation `ι₃ := F(aug₃)`)
  set ι₃ : F.obj S.X.X₃ ⟶ F.obj (S.R₃.Y.X 0) := F.map S.R₃.aug with hι₃
  set P := pullback (F.map (S.g.f 0)) ι₃ with hP
  set fst : P ⟶ F.obj (S.R₂.Y.X 0) := pullback.fst (F.map (S.g.f 0)) ι₃ with hfst
  set snd : P ⟶ F.obj S.X.X₃ := pullback.snd (F.map (S.g.f 0)) ι₃ with hsnd
  have hpc : fst ≫ F.map (S.g.f 0) = snd ≫ ι₃ := pullback.condition
  haveI : Epi snd := by rw [hsnd]; infer_instance
  -- `q := fst ≫ F(d₂ 0 1)` lands in `ker(F(g.f 1))`
  set q : P ⟶ F.obj (S.R₂.Y.X 1) := fst ≫ F.map (S.R₂.Y.d 0 1) with hq_def
  have hq : q ≫ F.map (S.g.f 1) = 0 := by
    have hcomm : S.R₂.Y.d 0 1 ≫ S.g.f 1 = S.g.f 0 ≫ S.R₃.Y.d 0 1 := (S.g.comm 0 1).symm
    calc q ≫ F.map (S.g.f 1)
        = fst ≫ (F.map (S.R₂.Y.d 0 1) ≫ F.map (S.g.f 1)) := by rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d 0 1 ≫ S.g.f 1) := by rw [← F.map_comp]
      _ = fst ≫ F.map (S.g.f 0 ≫ S.R₃.Y.d 0 1) := by rw [hcomm]
      _ = (fst ≫ F.map (S.g.f 0)) ≫ F.map (S.R₃.Y.d 0 1) := by
            rw [F.map_comp, Category.assoc]
      _ = (snd ≫ ι₃) ≫ F.map (S.R₃.Y.d 0 1) := by rw [hpc]
      _ = snd ≫ (F.map S.R₃.aug ≫ F.map (S.R₃.Y.d 0 1)) := by rw [hι₃, Category.assoc]
      _ = snd ≫ F.map (S.R₃.aug ≫ S.R₃.Y.d 0 1) := by rw [← F.map_comp]
      _ = snd ≫ F.map (0 : S.X.X₃ ⟶ S.R₃.Y.X 1) := by rw [S.R₃.aug_comp]
      _ = 0 := by rw [F.map_zero, comp_zero]
  -- unique lift `h : P ⟶ F(Y₁¹)` with `h ≫ F(f.f 1) = q`
  set h : P ⟶ F.obj (S.R₁.Y.X 1) := hT1.exact.lift q hq with hh_def
  have hh : h ≫ F.map (S.f.f 1) = q := hT1.exact.lift_f q hq
  -- `h` is a cocycle: `h ≫ F(d₁ 1 2) = 0`
  have hcocyc : h ≫ F.map (S.R₁.Y.d 1 2) = 0 := by
    apply (cancel_mono (F.map (S.f.f 2))).1
    rw [zero_comp]
    calc (h ≫ F.map (S.R₁.Y.d 1 2)) ≫ F.map (S.f.f 2)
        = h ≫ F.map (S.R₁.Y.d 1 2 ≫ S.f.f 2) := by rw [Category.assoc, ← F.map_comp]
      _ = h ≫ F.map (S.f.f 1 ≫ S.R₂.Y.d 1 2) := by rw [S.f.comm 1 2]
      _ = (h ≫ F.map (S.f.f 1)) ≫ F.map (S.R₂.Y.d 1 2) := by rw [F.map_comp, Category.assoc]
      _ = q ≫ F.map (S.R₂.Y.d 1 2) := by rw [hh]
      _ = fst ≫ (F.map (S.R₂.Y.d 0 1) ≫ F.map (S.R₂.Y.d 1 2)) := by
            rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d 0 1 ≫ S.R₂.Y.d 1 2) := by rw [← F.map_comp]
      _ = fst ≫ F.map (0 : S.R₂.Y.X 0 ⟶ S.R₂.Y.X 2) := by rw [HomologicalComplex.d_comp_d]
      _ = 0 := by rw [F.map_zero, comp_zero]
  -- factor `h` through `F(seam₁ 0) = F(ker(d₁ 1 2))`
  set hker : P ⟶ kernel (F.map (S.R₁.Y.d 1 2)) :=
    kernel.lift (F.map (S.R₁.Y.d 1 2)) h hcocyc with hker_def
  set toSeam : P ⟶ F.obj (S.R₁.seam 0) :=
    hker ≫ (PreservesKernel.iso F (S.R₁.Y.d 1 2)).inv with htoSeam_def
  have hinv : (PreservesKernel.iso F (S.R₁.Y.d 1 2)).inv
        ≫ F.map (kernel.ι (S.R₁.Y.d 1 2)) = kernel.ι (F.map (S.R₁.Y.d 1 2)) := by
    rw [← kernelComparison_comp_ι (S.R₁.Y.d 1 2) F, ← PreservesKernel.iso_hom,
      Iso.inv_hom_id_assoc]
  have htoSeam_ι : toSeam ≫ F.map (kernel.ι (S.R₁.Y.d 1 2)) = h := by
    rw [htoSeam_def, Category.assoc, hinv, hker_def, kernel.lift_ι]
  set φ : P ⟶ cokernel (F.map S.R₁.augCorestriction) :=
    toSeam ≫ cokernel.π (F.map S.R₁.augCorestriction) with hφ_def
  -- lift `ker(snd) ⟶ F(Y₁⁰)` witnessing `ker(snd) = im(F(f.f 0))`
  have hwcond : (kernel.ι snd ≫ fst) ≫ F.map (S.g.f 0) = 0 := by
    rw [Category.assoc, hpc, ← Category.assoc, kernel.condition, zero_comp]
  set w : kernel snd ⟶ F.obj (S.R₁.Y.X 0) := hT0.exact.lift (kernel.ι snd ≫ fst) hwcond
    with hw_def
  have hw : w ≫ F.map (S.f.f 0) = kernel.ι snd ≫ fst := hT0.exact.lift_f _ hwcond
  -- the crux: on `ker(snd)`, `toSeam` is the coboundary `F(augCorestriction₁) ∘ w`
  have hkey : kernel.ι snd ≫ toSeam = w ≫ F.map S.R₁.augCorestriction := by
    have : Mono (F.map (kernel.ι (S.R₁.Y.d 1 2))) := F.map_mono _
    apply (cancel_mono (F.map (kernel.ι (S.R₁.Y.d 1 2)))).1
    rw [Category.assoc, htoSeam_ι, Category.assoc, ← F.map_comp,
      show S.R₁.augCorestriction ≫ kernel.ι (S.R₁.Y.d 1 2) = S.R₁.Y.d 0 1 from
        kernel.lift_ι _ _ _]
    apply (cancel_mono (F.map (S.f.f 1))).1
    calc (kernel.ι snd ≫ h) ≫ F.map (S.f.f 1)
        = kernel.ι snd ≫ (h ≫ F.map (S.f.f 1)) := by rw [Category.assoc]
      _ = kernel.ι snd ≫ q := by rw [hh]
      _ = (kernel.ι snd ≫ fst) ≫ F.map (S.R₂.Y.d 0 1) := by rw [hq_def, Category.assoc]
      _ = (w ≫ F.map (S.f.f 0)) ≫ F.map (S.R₂.Y.d 0 1) := by rw [hw]
      _ = w ≫ F.map (S.f.f 0 ≫ S.R₂.Y.d 0 1) := by rw [Category.assoc, ← F.map_comp]
      _ = w ≫ F.map (S.R₁.Y.d 0 1 ≫ S.f.f 1) := by rw [S.f.comm 0 1]
      _ = (w ≫ F.map (S.R₁.Y.d 0 1)) ≫ F.map (S.f.f 1) := by rw [F.map_comp, Category.assoc]
  have hkill : kernel.ι snd ≫ φ = 0 := by
    rw [hφ_def, ← Category.assoc, hkey, Category.assoc, cokernel.condition, comp_zero]
  haveI : Epi (kernelSequence snd).g := ‹Epi snd›
  exact (kernelSequence_exact snd).desc φ hkill

/-- **Induced cokernel-target map for the degree-`0` fixed-point δ-square.** In
degree 0 the source homology `H⁰((Y•₃)ᴳ)` is the invariants `(X₃)ᴳ = F(X₃)`
directly (no source-side cokernel quotient, unlike degree 1 whose source `H¹` is
`coker(F augCorestriction₃)`), so the induced map is simply the concrete zig-zag
`seamZigZagZero` itself.  Its intertwining with `δ_fp 0 1` is the separate degree-0
δ-square task, NOT its definition. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: degree-0 induced map)
noncomputable def inducedZeroMap :
    (Rep.invariantsFunctor k G).obj S.X.X₃
      ⟶ cokernel ((Rep.invariantsFunctor k G).map S.R₁.augCorestriction) :=
  S.seamZigZagZero

set_option backward.isDefEq.respectTransparency false in
/-- **Machine-checked sign of the degree-`0` residual δ-vs-δ core.** On the shared
augmentation-pullback data (`augZZSnd`/`augZZToSeam`, defeq to the inline
`snd`/`toSeam` of `les_δ_zero_comp_augH1CokerIso`), the coefficient connecting map
`groupCohomology.δ S.hX 0 1` and the augmentation-seam connecting map
`groupCohomology.δ (augSeam R₁) 0 1` are **anticommutative** (differ by a leading `-`), NOT
equal.  This is the honest value of the residual core `hres` inside
`les_δ_zero_comp_augH1CokerIso`, whose committed statement is (wrongly) SIGN-FREE.

The proof mirrors the interior degree-1 residual crux `hres` inside
`seamδ_comp_interiorH1CokerIso_eq_seamZigZagOne`: evaluate both connecting maps on
`p` via `groupCohomology.δ₀_apply` (LHS on the coefficient SES `S.hX` giving the
class `[x_L0]`, RHS on the augmentation-seam SES giving `[x_R0]`), then compare with
`H1π_eq_iff`, whose coboundary obligation `x_L0 + x_R0 ∈ B¹` is exactly the
SIGN-FREE `+`-coordination `x_L0_add_x_R0_eq_d₀₁_coordWitness0` (witness
`coordWitness0 p`).  The `+`-coordination forces `[x_L0] = -[x_R0]`, hence the
leading `-` here.  This is the degree-0 analog of the anticommutativity supplied at
degree 1 by `les_δ_one_stageA_seamδNaturality` (also `-`); at degree 0 the current
assembler has NO compensating stage to cancel it, which is precisely why the
committed SIGN-FREE `hres` in `les_δ_zero_comp_augH1CokerIso` is unprovable. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square degree 0: residual core, honest sign)
lemma augZZ_les_δ_zero_residual_signed :
    (S.augZZSnd ≫ (groupCohomology.H0Iso S.X.X₃).inv) ≫ groupCohomology.δ S.hX 0 1 rfl
      = -(S.augZZToSeam ≫ (groupCohomology.H0Iso (S.R₁.seam 0)).inv
          ≫ groupCohomology.δ S.R₁.augSeamShortComplex_shortExact 0 1 rfl) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
  change groupCohomology.δ S.hX 0 1 rfl ((groupCohomology.H0Iso S.X.X₃).inv (S.augZZSnd p))
      = -(groupCohomology.δ S.R₁.augSeamShortComplex_shortExact 0 1 rfl
          ((groupCohomology.H0Iso (S.R₁.seam 0)).inv (S.augZZToSeam p)))
  -- The two 1-cocycles produced by the coordinated lifts.
  set cL : groupCohomology.cocycles₁ S.X.X₁ :=
    ⟨S.x_L0 p, groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁ S.hX (S.mapF_x_L0 p)⟩ with hcL
  set cR : groupCohomology.cocycles₁ S.X.X₁ :=
    ⟨S.x_R0 p, groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁
      S.R₁.augSeamShortComplex_shortExact (S.augMapF_x_R0 p)⟩ with hcR
  -- LHS connecting map via `δ₀_apply` on the coefficient SES `S.hX`.
  have eL : groupCohomology.δ S.hX 0 1 rfl ((groupCohomology.H0Iso S.X.X₃).inv (S.augZZSnd p))
      = groupCohomology.H1π S.X.X₁ cL :=
    groupCohomology.δ₀_apply S.hX (S.augZZSnd p) (S.y_L0 p) (S.seamMapG_y_L0 p)
      (S.x_L0 p) (S.mapF_x_L0 p)
  -- RHS connecting map via `δ₀_apply` on the augmentation-seam SES.
  have eR : groupCohomology.δ S.R₁.augSeamShortComplex_shortExact 0 1 rfl
        ((groupCohomology.H0Iso (S.R₁.seam 0)).inv (S.augZZToSeam p))
      = groupCohomology.H1π S.X.X₁ cR :=
    groupCohomology.δ₀_apply S.R₁.augSeamShortComplex_shortExact (S.augZZToSeam p)
      (S.y_R0 p) (S.augCorestriction_y_R0 p) (S.x_R0 p) (S.augMapF_x_R0 p)
  -- Fold the leading minus into the cocycle argument, then reduce to a coboundary.
  have hR : -(groupCohomology.H1π S.X.X₁ cR)
      = groupCohomology.H1π S.X.X₁ (-cR) := by rw [map_neg]
  rw [eL, eR, hR, groupCohomology.H1π_eq_iff]
  -- Remaining goal: `x_L0 + x_R0 ∈ coboundaries₁`, witnessed by `coordWitness0 p`.
  refine ⟨S.coordWitness0 p, ?_⟩
  funext s
  simp only [Pi.sub_apply]
  rw [show cL s = S.x_L0 p s from rfl, show (-cR) s = -(S.x_R0 p s) from rfl,
    sub_neg_eq_add]
  exact (S.x_L0_add_x_R0_eq_d₀₁_coordWitness0 p s).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Group-cohomology side of the degree-`0` δ-square.** The coefficient
connecting map `groupCohomology.δ S.hX 0 1 : H⁰(G,X₃) ⟶ H¹(G,X₁)`, read on the invariants
`(X₃)ᴳ ≅ H⁰(G,X₃)` via `groupCohomology.H0Iso X₃` (source) and transported through
the augmentation-seam cokernel presentation `augH1CokerIso R₁ : H¹(G,X₁) ≅
coker(F augCorestriction₁)` (target), equals the induced degree-0 zig-zag map
`inducedZeroMap = seamZigZagZero`.  This is the degree-0 analog of the degree-1
group-cohomology side `les_δ_one_comp_dimShiftIso_interiorH1CokerIso`, but WITHOUT
any dimension shift (in degree 0, `groupCohomology.δ S.hX 0 1` already lands directly in
`H¹(G,X₁)`).

Proof route (mirror of the crux `seamδ_comp_interiorH1CokerIso_eq_seamZigZagOne`):
reconstruct the augmentation pullback `P` underlying `seamZigZagZero`, whose second
projection `snd : P ⟶ F(X₃)` is epi, so it suffices to check the identity after
precomposition with `snd`.  Its defining descent `snd ≫ inducedZeroMap = φ =
toSeam ≫ cokernel.π (F augCorestriction₁)` (`hdesc`, via `with_unfolding_all`) and
the target-side inverse-form identification `cokernelπ_comp_h1CokerIso_inv` of the
`R₁` augmentation-seam SES reduce the goal to the irreducible residual δ-vs-δ core
`hres`, a pure connecting-map identity at the underlying (invariants) level between
`groupCohomology.δ S.hX 0 1` (coefficient SES) and `groupCohomology.δ (augSeam R₁) 0 1`
(augmentation SES)
evaluated on the shared pullback data.  That element-level residual is deferred to
its own proof task. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: degree-0 group-cohomology side)
theorem les_δ_zero_comp_augH1CokerIso :
    (groupCohomology.H0Iso S.X.X₃).inv ≫ groupCohomology.δ S.hX 0 1 rfl
        ≫ S.R₁.augH1CokerIso.hom
      = -S.inducedZeroMap := by
  let F := Rep.invariantsFunctor k G
  -- termwise invariants short exact sequences at levels 0, 1, 2
  have hT0 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 0) (S.R₁.acyclic 0 0)
  have hT1 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 1) (S.R₁.acyclic 1 0)
  have hT2 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 2) (S.R₁.acyclic 2 0)
  have := hT0.mono_f
  have := hT1.mono_f
  have : Epi (F.map (S.g.f 0)) := hT0.epi_g
  have : Mono (F.map (S.f.f 0)) := hT0.mono_f
  have : Mono (F.map (S.f.f 1)) := hT1.mono_f
  have : Mono (F.map (S.f.f 2)) := hT2.mono_f
  -- the pullback square (augmentation `ι₃ := F(aug₃)`)
  set ι₃ : F.obj S.X.X₃ ⟶ F.obj (S.R₃.Y.X 0) := F.map S.R₃.aug with hι₃
  set P := pullback (F.map (S.g.f 0)) ι₃ with hP
  set fst : P ⟶ F.obj (S.R₂.Y.X 0) := pullback.fst (F.map (S.g.f 0)) ι₃ with hfst
  set snd : P ⟶ F.obj S.X.X₃ := pullback.snd (F.map (S.g.f 0)) ι₃ with hsnd
  have hpc : fst ≫ F.map (S.g.f 0) = snd ≫ ι₃ := pullback.condition
  have : Epi snd := by rw [hsnd]; infer_instance
  -- `q := fst ≫ F(d₂ 0 1)` lands in `ker(F(g.f 1))`
  set q : P ⟶ F.obj (S.R₂.Y.X 1) := fst ≫ F.map (S.R₂.Y.d 0 1) with hq_def
  have hq : q ≫ F.map (S.g.f 1) = 0 := by
    have hcomm : S.R₂.Y.d 0 1 ≫ S.g.f 1 = S.g.f 0 ≫ S.R₃.Y.d 0 1 := (S.g.comm 0 1).symm
    calc q ≫ F.map (S.g.f 1)
        = fst ≫ (F.map (S.R₂.Y.d 0 1) ≫ F.map (S.g.f 1)) := by rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d 0 1 ≫ S.g.f 1) := by rw [← F.map_comp]
      _ = fst ≫ F.map (S.g.f 0 ≫ S.R₃.Y.d 0 1) := by rw [hcomm]
      _ = (fst ≫ F.map (S.g.f 0)) ≫ F.map (S.R₃.Y.d 0 1) := by
            rw [F.map_comp, Category.assoc]
      _ = (snd ≫ ι₃) ≫ F.map (S.R₃.Y.d 0 1) := by rw [hpc]
      _ = snd ≫ (F.map S.R₃.aug ≫ F.map (S.R₃.Y.d 0 1)) := by rw [hι₃, Category.assoc]
      _ = snd ≫ F.map (S.R₃.aug ≫ S.R₃.Y.d 0 1) := by rw [← F.map_comp]
      _ = snd ≫ F.map (0 : S.X.X₃ ⟶ S.R₃.Y.X 1) := by rw [S.R₃.aug_comp]
      _ = 0 := by rw [F.map_zero, comp_zero]
  -- unique lift `h : P ⟶ F(Y₁¹)` with `h ≫ F(f.f 1) = q`
  set h : P ⟶ F.obj (S.R₁.Y.X 1) := hT1.exact.lift q hq with hh_def
  have hh : h ≫ F.map (S.f.f 1) = q := hT1.exact.lift_f q hq
  -- `h` is a cocycle: `h ≫ F(d₁ 1 2) = 0`
  have hcocyc : h ≫ F.map (S.R₁.Y.d 1 2) = 0 := by
    apply (cancel_mono (F.map (S.f.f 2))).1
    rw [zero_comp]
    calc (h ≫ F.map (S.R₁.Y.d 1 2)) ≫ F.map (S.f.f 2)
        = h ≫ F.map (S.R₁.Y.d 1 2 ≫ S.f.f 2) := by rw [Category.assoc, ← F.map_comp]
      _ = h ≫ F.map (S.f.f 1 ≫ S.R₂.Y.d 1 2) := by rw [S.f.comm 1 2]
      _ = (h ≫ F.map (S.f.f 1)) ≫ F.map (S.R₂.Y.d 1 2) := by rw [F.map_comp, Category.assoc]
      _ = q ≫ F.map (S.R₂.Y.d 1 2) := by rw [hh]
      _ = fst ≫ (F.map (S.R₂.Y.d 0 1) ≫ F.map (S.R₂.Y.d 1 2)) := by
            rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d 0 1 ≫ S.R₂.Y.d 1 2) := by rw [← F.map_comp]
      _ = fst ≫ F.map (0 : S.R₂.Y.X 0 ⟶ S.R₂.Y.X 2) := by rw [HomologicalComplex.d_comp_d]
      _ = 0 := by rw [F.map_zero, comp_zero]
  -- factor `h` through `F(seam₁ 0) = F(ker(d₁ 1 2))`
  set hker : P ⟶ kernel (F.map (S.R₁.Y.d 1 2)) :=
    kernel.lift (F.map (S.R₁.Y.d 1 2)) h hcocyc with hker_def
  set toSeam : P ⟶ F.obj (S.R₁.seam 0) :=
    hker ≫ (PreservesKernel.iso F (S.R₁.Y.d 1 2)).inv with htoSeam_def
  have hinv : (PreservesKernel.iso F (S.R₁.Y.d 1 2)).inv
        ≫ F.map (kernel.ι (S.R₁.Y.d 1 2)) = kernel.ι (F.map (S.R₁.Y.d 1 2)) := by
    rw [← kernelComparison_comp_ι (S.R₁.Y.d 1 2) F, ← PreservesKernel.iso_hom,
      Iso.inv_hom_id_assoc]
  have htoSeam_ι : toSeam ≫ F.map (kernel.ι (S.R₁.Y.d 1 2)) = h := by
    rw [htoSeam_def, Category.assoc, hinv, hker_def, kernel.lift_ι]
  set φ : P ⟶ cokernel (F.map S.R₁.augCorestriction) :=
    toSeam ≫ cokernel.π (F.map S.R₁.augCorestriction) with hφ_def
  -- lift `ker(snd) ⟶ F(Y₁⁰)` witnessing `ker(snd) = im(F(f.f 0))`
  have hwcond : (kernel.ι snd ≫ fst) ≫ F.map (S.g.f 0) = 0 := by
    rw [Category.assoc, hpc, ← Category.assoc, kernel.condition, zero_comp]
  set w : kernel snd ⟶ F.obj (S.R₁.Y.X 0) := hT0.exact.lift (kernel.ι snd ≫ fst) hwcond
    with hw_def
  have hw : w ≫ F.map (S.f.f 0) = kernel.ι snd ≫ fst := hT0.exact.lift_f _ hwcond
  -- the crux: on `ker(snd)`, `toSeam` is the coboundary `F(augCorestriction₁) ∘ w`
  have hkey : kernel.ι snd ≫ toSeam = w ≫ F.map S.R₁.augCorestriction := by
    have : Mono (F.map (kernel.ι (S.R₁.Y.d 1 2))) := F.map_mono _
    apply (cancel_mono (F.map (kernel.ι (S.R₁.Y.d 1 2)))).1
    rw [Category.assoc, htoSeam_ι, Category.assoc, ← F.map_comp,
      show S.R₁.augCorestriction ≫ kernel.ι (S.R₁.Y.d 1 2) = S.R₁.Y.d 0 1 from
        kernel.lift_ι _ _ _]
    apply (cancel_mono (F.map (S.f.f 1))).1
    calc (kernel.ι snd ≫ h) ≫ F.map (S.f.f 1)
        = kernel.ι snd ≫ (h ≫ F.map (S.f.f 1)) := by rw [Category.assoc]
      _ = kernel.ι snd ≫ q := by rw [hh]
      _ = (kernel.ι snd ≫ fst) ≫ F.map (S.R₂.Y.d 0 1) := by rw [hq_def, Category.assoc]
      _ = (w ≫ F.map (S.f.f 0)) ≫ F.map (S.R₂.Y.d 0 1) := by rw [hw]
      _ = w ≫ F.map (S.f.f 0 ≫ S.R₂.Y.d 0 1) := by rw [Category.assoc, ← F.map_comp]
      _ = w ≫ F.map (S.R₁.Y.d 0 1 ≫ S.f.f 1) := by rw [S.f.comm 0 1]
      _ = (w ≫ F.map (S.R₁.Y.d 0 1)) ≫ F.map (S.f.f 1) := by rw [F.map_comp, Category.assoc]
  have hkill : kernel.ι snd ≫ φ = 0 := by
    rw [hφ_def, ← Category.assoc, hkey, Category.assoc, cokernel.condition, comp_zero]
  have : Epi (kernelSequence snd).g := ‹Epi snd›
  -- Defining descent of `inducedZeroMap = seamZigZagZero` through the epi `snd`.
  have hdesc : snd ≫ S.inducedZeroMap = φ := by
    have h1 : S.inducedZeroMap = (kernelSequence_exact snd).desc φ hkill := by
      with_unfolding_all rfl
    rw [h1]
    exact (kernelSequence_exact snd).g_desc φ hkill
  -- Target-side inverse-form identification of the `R₁` augmentation-seam SES:
  -- `cokernel.π (F augCorestriction₁) ≫ augH1CokerIso.inv` equals
  -- `H0Iso(seam₁ 0).inv ≫ groupCohomology.δ (augSeam R₁) 0 1`.
  have hpi : cokernel.π (F.map S.R₁.augCorestriction) ≫ S.R₁.augH1CokerIso.inv
      = (groupCohomology.H0Iso (S.R₁.seam 0)).inv
          ≫ groupCohomology.δ S.R₁.augSeamShortComplex_shortExact 0 1 rfl :=
    AcyclicResolution.cokernelπ_comp_h1CokerIso_inv S.R₁.augSeamShortComplex_shortExact
      (S.R₁.acyclic 0 0)
  have hpi' : cokernel.π (F.map S.R₁.augCorestriction)
      = ((groupCohomology.H0Iso (S.R₁.seam 0)).inv
          ≫ groupCohomology.δ S.R₁.augSeamShortComplex_shortExact 0 1 rfl) ≫
            S.R₁.augH1CokerIso.hom := by
    rw [← hpi, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- Irreducible residual δ-vs-δ core (deferred to its own proof task): the coefficient
  -- connecting map `groupCohomology.δ S.hX 0 1` and the augmentation connecting map
  -- `groupCohomology.δ (augSeam R₁) 0 1` agree on the shared pullback data `snd`/`toSeam`.
  -- Honest signed residual δ-vs-δ core (`augZZ_les_δ_zero_residual_signed`): the two
  -- connecting maps are anticommutative on the shared pullback data.  `augZZSnd`/
  -- `augZZToSeam` are defeq to the inline `snd`/`toSeam`, so the committed signed lemma
  -- is consumed directly.
  have hres : (snd ≫ (groupCohomology.H0Iso S.X.X₃).inv) ≫ groupCohomology.δ S.hX 0 1 rfl
      = -(toSeam ≫ (groupCohomology.H0Iso (S.R₁.seam 0)).inv
          ≫ groupCohomology.δ S.R₁.augSeamShortComplex_shortExact 0 1 rfl) :=
    S.augZZ_les_δ_zero_residual_signed
  -- Assemble: precompose with the epi `snd`, discharge the descent (`hdesc`) and the
  -- target transport (`hpi'`), then reduce to the SIGNED residual core `hres`.  The
  -- leading `-` on `inducedZeroMap` absorbs the honest residual sign.
  apply (cancel_epi snd).1
  rw [Preadditive.comp_neg, hdesc, hφ_def, hpi']
  simp only [Category.assoc]
  rw [reassoc_of% hres]
  simp only [Preadditive.neg_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- **Snake characterization of `seamZigZagZero`, degree `0 → 1`.** The concrete
section-free zig-zag `seamZigZagZero` realises the fixed-point snake connecting map
`δ_fp 0 1` on cocycle representatives: transported through the degree-0 source
identification `fixedPointsHomologyZeroIso R₃` (`H⁰((Y•₃)ᴳ) ≅ (X₃)ᴳ`) and the
degree-1 target identification `fixedPointsHomologyOneIso R₁`
(`H¹((Y•₁)ᴳ) ≅ coker(F augCorestriction₁)`), the snake map `δ_fp 0 1` agrees with
`seamZigZagZero`.

Degree-0 mirror of `pOne_seamZigZagOne`.  The source cycle-section role played in
degree 1 by the iso `pOne` is here played by `p0 := homologyπ 0 ≫
fixedPointsHomologyZeroIso.hom` (an iso: mono via `homologyπ_fixedPointsHomologyZeroIso_hom_aug`
since `iCycles 0` factors through it, and epi as a composite of an epi and an iso).
Reconstruct the pullback zig-zag `(fst, snd, h, toSeam, φ)` of `seamZigZagZero`
(defining descent gives `snd ≫ seamZigZagZero = φ`); cancel the epi `snd ≫ inv p0`;
the LHS is computed by `ShortExact.δ_eq` on the explicit zig-zag `x₃ = snd ≫ ι₃`,
`x₂ = fst`, `x₁ = h`, followed by the degree-1 identification
`homologyπ_comp_fixedPointsHomologyOneIso_hom` (recovering `toSeam ≫ cokernel.π = φ`). -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: seamZigZagZero realises δ_fp 0 1)
lemma pZero_seamZigZagZero :
    S.R₃.fixedPoints.homologyπ 0 ≫ S.δ_fp 0 1 rfl
        ≫ S.R₁.fixedPointsHomologyOneIso.hom
      = (S.R₃.fixedPoints.homologyπ 0 ≫ S.R₃.fixedPointsHomologyZeroIso.hom)
          ≫ S.seamZigZagZero := by
  let F := Rep.invariantsFunctor k G
  have hT0 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 0) (S.R₁.acyclic 0 0)
  have hT1 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 1) (S.R₁.acyclic 1 0)
  have hT2 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 2) (S.R₁.acyclic 2 0)
  have := hT0.mono_f
  have := hT1.mono_f
  have : Epi (F.map (S.g.f 0)) := hT0.epi_g
  have : Mono (F.map (S.f.f 0)) := hT0.mono_f
  have : Mono (F.map (S.f.f 1)) := hT1.mono_f
  have : Mono (F.map (S.f.f 2)) := hT2.mono_f
  -- the pullback square (augmentation `ι₃ := F(aug₃)`)
  set ι₃ : F.obj S.X.X₃ ⟶ F.obj (S.R₃.Y.X 0) := F.map S.R₃.aug with hι₃
  set P := pullback (F.map (S.g.f 0)) ι₃ with hP
  set fst : P ⟶ F.obj (S.R₂.Y.X 0) := pullback.fst (F.map (S.g.f 0)) ι₃ with hfst
  set snd : P ⟶ F.obj S.X.X₃ := pullback.snd (F.map (S.g.f 0)) ι₃ with hsnd
  have hpc : fst ≫ F.map (S.g.f 0) = snd ≫ ι₃ := pullback.condition
  have : Epi snd := by rw [hsnd]; infer_instance
  -- `q := fst ≫ F(d₂ 0 1)` lands in `ker(F(g.f 1))`
  set q : P ⟶ F.obj (S.R₂.Y.X 1) := fst ≫ F.map (S.R₂.Y.d 0 1) with hq_def
  have hq : q ≫ F.map (S.g.f 1) = 0 := by
    have hcomm : S.R₂.Y.d 0 1 ≫ S.g.f 1 = S.g.f 0 ≫ S.R₃.Y.d 0 1 := (S.g.comm 0 1).symm
    calc q ≫ F.map (S.g.f 1)
        = fst ≫ (F.map (S.R₂.Y.d 0 1) ≫ F.map (S.g.f 1)) := by rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d 0 1 ≫ S.g.f 1) := by rw [← F.map_comp]
      _ = fst ≫ F.map (S.g.f 0 ≫ S.R₃.Y.d 0 1) := by rw [hcomm]
      _ = (fst ≫ F.map (S.g.f 0)) ≫ F.map (S.R₃.Y.d 0 1) := by
            rw [F.map_comp, Category.assoc]
      _ = (snd ≫ ι₃) ≫ F.map (S.R₃.Y.d 0 1) := by rw [hpc]
      _ = snd ≫ (F.map S.R₃.aug ≫ F.map (S.R₃.Y.d 0 1)) := by rw [hι₃, Category.assoc]
      _ = snd ≫ F.map (S.R₃.aug ≫ S.R₃.Y.d 0 1) := by rw [← F.map_comp]
      _ = snd ≫ F.map (0 : S.X.X₃ ⟶ S.R₃.Y.X 1) := by rw [S.R₃.aug_comp]
      _ = 0 := by rw [F.map_zero, comp_zero]
  -- unique lift `h : P ⟶ F(Y₁¹)` with `h ≫ F(f.f 1) = q`
  set h : P ⟶ F.obj (S.R₁.Y.X 1) := hT1.exact.lift q hq with hh_def
  have hh : h ≫ F.map (S.f.f 1) = q := hT1.exact.lift_f q hq
  -- `h` is a cocycle: `h ≫ F(d₁ 1 2) = 0`
  have hcocyc : h ≫ F.map (S.R₁.Y.d 1 2) = 0 := by
    apply (cancel_mono (F.map (S.f.f 2))).1
    rw [zero_comp]
    calc (h ≫ F.map (S.R₁.Y.d 1 2)) ≫ F.map (S.f.f 2)
        = h ≫ F.map (S.R₁.Y.d 1 2 ≫ S.f.f 2) := by rw [Category.assoc, ← F.map_comp]
      _ = h ≫ F.map (S.f.f 1 ≫ S.R₂.Y.d 1 2) := by rw [S.f.comm 1 2]
      _ = (h ≫ F.map (S.f.f 1)) ≫ F.map (S.R₂.Y.d 1 2) := by rw [F.map_comp, Category.assoc]
      _ = q ≫ F.map (S.R₂.Y.d 1 2) := by rw [hh]
      _ = fst ≫ (F.map (S.R₂.Y.d 0 1) ≫ F.map (S.R₂.Y.d 1 2)) := by
            rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d 0 1 ≫ S.R₂.Y.d 1 2) := by rw [← F.map_comp]
      _ = fst ≫ F.map (0 : S.R₂.Y.X 0 ⟶ S.R₂.Y.X 2) := by rw [HomologicalComplex.d_comp_d]
      _ = 0 := by rw [F.map_zero, comp_zero]
  -- factor `h` through `F(seam₁ 0) = F(ker(d₁ 1 2))`
  set hker : P ⟶ kernel (F.map (S.R₁.Y.d 1 2)) :=
    kernel.lift (F.map (S.R₁.Y.d 1 2)) h hcocyc with hker_def
  set toSeam : P ⟶ F.obj (S.R₁.seam 0) :=
    hker ≫ (PreservesKernel.iso F (S.R₁.Y.d 1 2)).inv with htoSeam_def
  have hinv : (PreservesKernel.iso F (S.R₁.Y.d 1 2)).inv
        ≫ F.map (kernel.ι (S.R₁.Y.d 1 2)) = kernel.ι (F.map (S.R₁.Y.d 1 2)) := by
    rw [← kernelComparison_comp_ι (S.R₁.Y.d 1 2) F, ← PreservesKernel.iso_hom,
      Iso.inv_hom_id_assoc]
  have htoSeam_ι : toSeam ≫ F.map (kernel.ι (S.R₁.Y.d 1 2)) = h := by
    rw [htoSeam_def, Category.assoc, hinv, hker_def, kernel.lift_ι]
  set φ : P ⟶ cokernel (F.map S.R₁.augCorestriction) :=
    toSeam ≫ cokernel.π (F.map S.R₁.augCorestriction) with hφ_def
  -- lift `ker(snd) ⟶ F(Y₁⁰)` witnessing `ker(snd) = im(F(f.f 0))`
  have hwcond : (kernel.ι snd ≫ fst) ≫ F.map (S.g.f 0) = 0 := by
    rw [Category.assoc, hpc, ← Category.assoc, kernel.condition, zero_comp]
  set w : kernel snd ⟶ F.obj (S.R₁.Y.X 0) := hT0.exact.lift (kernel.ι snd ≫ fst) hwcond
    with hw_def
  have hw : w ≫ F.map (S.f.f 0) = kernel.ι snd ≫ fst := hT0.exact.lift_f _ hwcond
  -- the crux: on `ker(snd)`, `toSeam` is the coboundary `F(augCorestriction₁) ∘ w`
  have hkey : kernel.ι snd ≫ toSeam = w ≫ F.map S.R₁.augCorestriction := by
    have : Mono (F.map (kernel.ι (S.R₁.Y.d 1 2))) := F.map_mono _
    apply (cancel_mono (F.map (kernel.ι (S.R₁.Y.d 1 2)))).1
    rw [Category.assoc, htoSeam_ι, Category.assoc, ← F.map_comp,
      show S.R₁.augCorestriction ≫ kernel.ι (S.R₁.Y.d 1 2) = S.R₁.Y.d 0 1 from
        kernel.lift_ι _ _ _]
    apply (cancel_mono (F.map (S.f.f 1))).1
    calc (kernel.ι snd ≫ h) ≫ F.map (S.f.f 1)
        = kernel.ι snd ≫ (h ≫ F.map (S.f.f 1)) := by rw [Category.assoc]
      _ = kernel.ι snd ≫ q := by rw [hh]
      _ = (kernel.ι snd ≫ fst) ≫ F.map (S.R₂.Y.d 0 1) := by rw [hq_def, Category.assoc]
      _ = (w ≫ F.map (S.f.f 0)) ≫ F.map (S.R₂.Y.d 0 1) := by rw [hw]
      _ = w ≫ F.map (S.f.f 0 ≫ S.R₂.Y.d 0 1) := by rw [Category.assoc, ← F.map_comp]
      _ = w ≫ F.map (S.R₁.Y.d 0 1 ≫ S.f.f 1) := by rw [S.f.comm 0 1]
      _ = (w ≫ F.map (S.R₁.Y.d 0 1)) ≫ F.map (S.f.f 1) := by rw [F.map_comp, Category.assoc]
  have hkill : kernel.ι snd ≫ φ = 0 := by
    rw [hφ_def, ← Category.assoc, hkey, Category.assoc, cokernel.condition, comp_zero]
  have : Epi (kernelSequence snd).g := ‹Epi snd›
  -- the defining descent of `seamZigZagZero`
  have hdesc : snd ≫ S.seamZigZagZero = φ := by
    have h1 : S.seamZigZagZero = (kernelSequence_exact snd).desc φ hkill := by
      with_unfolding_all rfl
    rw [h1]
    exact (kernelSequence_exact snd).g_desc φ hkill
  -- source degree-0 cycle section `p0 := homologyπ 0 ≫ fixedPointsHomologyZeroIso.hom`
  set p0 : S.R₃.fixedPoints.cycles 0 ⟶ F.obj S.X.X₃ :=
    S.R₃.fixedPoints.homologyπ 0 ≫ S.R₃.fixedPointsHomologyZeroIso.hom with hp0
  have hp0aug : p0 ≫ ι₃ = S.R₃.fixedPoints.iCycles 0 := by
    rw [hp0, hι₃, Category.assoc]
    exact S.R₃.homologyπ_fixedPointsHomologyZeroIso_hom_aug
  have : Mono p0 := mono_of_mono_fac hp0aug
  have : Epi p0 := by rw [hp0]; exact epi_comp _ _
  have : IsIso p0 := isIso_of_mono_of_epi p0
  -- degree-0 cocycle `snd ≫ ι₃`
  have hx₃ : (snd ≫ ι₃) ≫ S.R₃.fixedPoints.d 0 1 = 0 := by
    change (snd ≫ F.map S.R₃.aug) ≫ F.map (S.R₃.Y.d 0 1) = 0
    rw [Category.assoc, ← F.map_comp, S.R₃.aug_comp, F.map_zero, comp_zero]
  -- `snd ≫ inv p0` is the `liftCycles` of the cocycle `snd ≫ ι₃`
  have hpinv : inv p0 ≫ S.R₃.fixedPoints.iCycles 0 = ι₃ := by
    rw [← hp0aug, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have hβ : snd ≫ inv p0
      = S.R₃.fixedPoints.liftCycles (snd ≫ ι₃) 1 ((ComplexShape.up ℕ).next_eq' rfl) hx₃ := by
    apply (cancel_mono (S.R₃.fixedPoints.iCycles 0)).1
    rw [HomologicalComplex.liftCycles_i, Category.assoc, hpinv]
  -- the snake `δ_eq` on the explicit pullback zig-zag `(snd ≫ ι₃, fst, h)`
  have hδeq := S.fixedPointsShortComplex_shortExact.δ_eq 0 1 rfl (snd ≫ ι₃) hx₃
    fst hpc h (by
      change h ≫ F.map (S.f.f 1) = fst ≫ F.map (S.R₂.Y.d 0 1)
      rw [hh, hq_def]) 2 ((ComplexShape.up ℕ).next_eq' rfl)
  -- assemble: cancel the epi `snd ≫ inv p0`
  apply (cancel_epi (snd ≫ inv p0)).1
  -- RHS collapses to `φ`
  rw [show (snd ≫ inv p0) ≫ p0 ≫ S.seamZigZagZero = φ from by
        rw [Category.assoc, IsIso.inv_hom_id_assoc, hdesc]]
  -- LHS: unfold δ_fp, use hβ, δ_eq, and the degree-1 coker identification.
  have hδeq2 : S.R₃.fixedPoints.liftCycles (snd ≫ ι₃) 1
          ((ComplexShape.up ℕ).next_eq' rfl) hx₃
        ≫ S.R₃.fixedPoints.homologyπ 0 ≫ S.fixedPointsShortComplex_shortExact.δ 0 1 rfl
      = S.R₁.fixedPoints.liftCycles h 2 ((ComplexShape.up ℕ).next_eq' rfl) hcocyc
        ≫ S.R₁.fixedPoints.homologyπ 1 := hδeq
  unfold AcyclicResolutionSES.δ_fp
  rw [hβ, reassoc_of% hδeq2, S.R₁.homologyπ_comp_fixedPointsHomologyOneIso_hom]
  unfold AcyclicResolution.pOne
  rw [hφ_def, htoSeam_def, hker_def, ← Category.assoc, ← Category.assoc]
  -- reduce to `liftCycles h ≫ kernel.lift (iCycles) = kernel.lift h`
  congr 2
  apply (cancel_mono (kernel.ι (F.map (S.R₁.Y.d 1 2)))).1
  rw [Category.assoc, kernel.lift_ι, HomologicalComplex.liftCycles_i, kernel.lift_ι]

/-- **Degree-0 fixed-point δ-square.** The fixed-point homology identifications
intertwine the fixed-point connecting map `S.δ_fp 0 1 rfl : H⁰((Y•₃)ᴳ) ⟶
H¹((Y•₁)ᴳ)` with the induced map `inducedZeroMap`: `fixedPointsHomologyZeroIso R₃`
identifies the source `H⁰((Y•₃)ᴳ)` with `(X₃)ᴳ`, and `fixedPointsHomologyOneIso R₁`
identifies the target `H¹((Y•₁)ᴳ)` with `coker(F augCorestriction₁)`.

Degree-0 analog of `fixedPointsHomologyOneIso_δ_fp_one`, obtained from the crux
snake computation `pZero_seamZigZagZero` by cancelling the epi `homologyπ 0` and
iso-cancelling `fixedPointsHomologyOneIso.hom ≫ .symm.hom`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: degree-0 intertwining)
theorem fixedPointsHomologyZeroIso_δ_fp_zero :
    S.δ_fp 0 1 rfl
      = S.R₃.fixedPointsHomologyZeroIso.hom ≫ S.inducedZeroMap
          ≫ (S.R₁.fixedPointsHomologyOneIso).symm.hom := by
  apply (cancel_epi (S.R₃.fixedPoints.homologyπ 0)).1
  rw [inducedZeroMap, ← Category.assoc (S.R₃.fixedPoints.homologyπ 0)
      S.R₃.fixedPointsHomologyZeroIso.hom, ← Category.assoc _ S.seamZigZagZero,
    ← S.pZero_seamZigZagZero, Category.assoc, Category.assoc, Iso.symm_hom,
    Iso.hom_inv_id, Category.comp_id]

/-- **Degree-1 fixed-point δ-square.** The fixed-point homology identifications
intertwine the fixed-point connecting map `S.δ_fp 1 2 rfl : H¹((Y•₃)ᴳ) ⟶
H²((Y•₁)ᴳ)` with the induced cokernel map `inducedCokerMapOne`:
`fixedPointsHomologyOneIso R₃` identifies the source `H¹((Y•₃)ᴳ)` with
`coker(F augCorestriction₃)`, and `fixedPointsHomologyCokerIso R₁ 0` identifies the
target `H²((Y•₁)ᴳ)` with `coker(F seamCorestriction₁ 0)`.

Proved from the crux snake computation `pOne_seamZigZagOne` by cancelling the
epi `homologyπ 1` and rewriting the source identification
(`homologyπ_comp_fixedPointsHomologyOneIso_hom`) together with `cokernel.π_desc`
(unfolding `inducedCokerMapOne`). -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: degree-1 intertwining)
theorem fixedPointsHomologyOneIso_δ_fp_one :
    S.δ_fp 1 2 rfl
      = S.R₃.fixedPointsHomologyOneIso.hom ≫ S.inducedCokerMapOne
          ≫ (S.R₁.fixedPointsHomologyCokerIso 0).symm.hom := by
  apply (cancel_epi (S.R₃.fixedPoints.homologyπ 1)).1
  rw [S.R₃.homologyπ_comp_fixedPointsHomologyOneIso_hom_assoc, inducedCokerMapOne,
    cokernel.π_desc_assoc]
  -- RHS is now `pOne ≫ seamZigZagOne ≫ (cokerIso 0).symm.hom`
  rw [← Category.assoc (S.R₃.pOne), ← S.pOne_seamZigZagOne, Category.assoc,
    Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]

/-- The **3×3 augmentation-seam diagram** as a short complex of short complexes.
The three ROWS are the augmentation seam SESs `0 → Aᵢ → Yᵢ⁰ → seamᵢ 0 → 0` of
`R₁, R₂, R₃` (`augSeamShortComplex`). The three COLUMNS (across `S`) are the
coefficient SES `S.X` (`= 𝒮.map π₁`), the degree-0 term SES
`0 → Y₁⁰ → Y₂⁰ → Y₃⁰ → 0` (`= 𝒮.map π₂`, `S.termwise_shortExact 0`) and the
level-0 seam SES `S.seamShortComplex 0` (`= 𝒮.map π₃`). The vertical maps come
from `S.X.f/g`, `S.f.f 0`/`S.g.f 0` and the induced seam maps `seamMapF/G 0`; the
two augmentation squares commute by `aug_compat_f/g` and the corestriction squares
by `S.f.comm`/`S.g.comm`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: 3×3 augmentation seam diagram)
noncomputable def augSeamSES3x3 : ShortComplex (ShortComplex (Rep k G)) :=
  ShortComplex.mk
    (ShortComplex.homMk (S₁ := S.R₁.augSeamShortComplex) (S₂ := S.R₂.augSeamShortComplex)
      S.X.f (S.f.f 0) (S.seamMapF 0)
      S.aug_compat_f.symm
      (by
        change S.f.f 0 ≫ S.R₂.augCorestriction = S.R₁.augCorestriction ≫ S.seamMapF 0
        apply (cancel_mono (kernel.ι (S.R₂.Y.d 1 2))).1
        simp only [Category.assoc, seamMapF_comp_kernelι,
          AcyclicResolution.augCorestriction, kernel.lift_ι, kernel.lift_ι_assoc]
        exact S.f.comm 0 1))
    (ShortComplex.homMk (S₁ := S.R₂.augSeamShortComplex) (S₂ := S.R₃.augSeamShortComplex)
      S.X.g (S.g.f 0) (S.seamMapG 0)
      S.aug_compat_g.symm
      (by
        change S.g.f 0 ≫ S.R₃.augCorestriction = S.R₂.augCorestriction ≫ S.seamMapG 0
        apply (cancel_mono (kernel.ι (S.R₃.Y.d 1 2))).1
        simp only [Category.assoc, seamMapG_comp_kernelι,
          AcyclicResolution.augCorestriction, kernel.lift_ι, kernel.lift_ι_assoc]
        exact S.g.comm 0 1))
    (by
      apply ShortComplex.hom_ext
      · exact S.X.zero
      · change S.f.f 0 ≫ S.g.f 0 = 0
        rw [← HomologicalComplex.comp_f, S.fg]; simp
      · exact S.seamMapF_comp_seamMapG 0)

/-- **Stage-A δ-naturality for the `n = 1` group-cohomology snake.** The
degree-`0` connecting map of the `R₃` augmentation-seam SES, followed by the
coefficient connecting map `groupCohomology.δ S.hX 1 2`, anticommutes with the level-`0`
induced-seam connecting map followed by the `R₁` augmentation δ-iso `augSeamδIso`.

This is the `n = 0` instance of the iterated-δ anticommutativity
`les_δ_δ_anticomm` applied to the `3×3` augmentation-seam diagram
`augSeamSES3x3`, whose six `ShortExact` faces are the row SESs
`augSeamShortComplex_shortExact R₁/R₂/R₃` and the column SESs `S.hX` (`π₁`),
`S.termwise_shortExact 0` (`π₂`), `S.seamShortComplex_shortExact 0` (`π₃`) — each
holding by definitional unfolding of `𝒮.map πᵢ`. The `R₁` row-`δ` at degrees `1 2`
is definitionally `(augSeamδIso R₁ 0).hom` (`augSeamδIso R n = asIso (δ … (n+1) (n+2))`).

This is the epi-precomposed form of the stage-A δ-naturality square: the leading
`δ (augSeam R₃) 0 1 : H⁰(G, seam₃ 0) ⟶ H¹(G, X₃)` is only epi (it is the
connecting map of the R₃ augmentation SES, epi because `H¹(G, Y₃⁰) = 0`), not iso,
so `groupCohomology.δ S.hX 1 2` cannot be isolated on the left by `cancel_epi` into the
H¹(X₃)-source cokernel form directly; stage B
(`foundations-8-3-4-1-3-3-1-3-4-1-1-2`) composes this identity with
`augH1CokerIso R₃` / `interiorH1CokerIso R₁ 0` (both `h1CokerIso` of these seam
SESs, via `les_delta_comp_h1CokerIso_hom`) and cancels the epi at the cokernel
level to reach the parent lemma. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square n=1: stage-A δ-naturality)
theorem les_δ_one_stageA_seamδNaturality :
    groupCohomology.δ S.R₃.augSeamShortComplex_shortExact 0 1 rfl
        ≫ groupCohomology.δ S.hX 1 2 rfl
      = -(groupCohomology.δ (S.seamShortComplex_shortExact 0) 0 1 rfl
          ≫ (S.R₁.augSeamδIso 0).hom) := by
  -- `n = 0` instance of iterated-δ anticommutativity for `augSeamSES3x3`.
  have key := les_δ_δ_anticomm S.augSeamSES3x3
    S.R₁.augSeamShortComplex_shortExact S.R₂.augSeamShortComplex_shortExact
    S.R₃.augSeamShortComplex_shortExact
    (S.hX) (S.termwise_shortExact 0) (S.seamShortComplex_shortExact 0) 0
  -- The `R₁` row-δ at `1 2` is defeq to `(augSeamδIso R₁ 0).hom`.
  exact key

set_option backward.isDefEq.respectTransparency false in
/-- **Crux cokernel identification (degree `1 → 2`, group-cohomology side).** The
group-cohomology connecting map `δ` of the horizontal induced-seam SES
`0 → seam₁ 0 → seam₂ 0 → seam₃ 0 → 0` (`seamShortComplex 0`), read at degrees
`0 1` and transported through the interior low-degree identification
`interiorH1CokerIso R₁ 0 : H¹(G, seam₁ 0) ≅ coker(F seamCorestriction₁ 0)`, agrees
(up to sign) with the concrete section-free snake zig-zag `seamZigZagOne`
precomposed with `H0Iso (seam₃ 0)`.  This is the irreducible snake-lemma
comparison between the LES connecting map of the horizontal seam SES and the
explicit pullback zig-zag; its proof (a `HomologySequence.δ_eq`-style computation
on the group-cohomology LES, matching the invariants-level zig-zag of
`seamZigZagOne`) is deferred to its own task. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square n=1: crux cokernel identification)
lemma seamδ_comp_interiorH1CokerIso_eq_seamZigZagOne :
    groupCohomology.δ (S.seamShortComplex_shortExact 0) 0 1 rfl
        ≫ (S.R₁.interiorH1CokerIso 0).hom
      = -((groupCohomology.H0Iso (S.R₃.seam 0)).hom ≫ S.seamZigZagOne) := by
  let F := Rep.invariantsFunctor k G
  have hT1 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 1) (S.R₁.acyclic 1 0)
  have hT2 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 2) (S.R₁.acyclic 2 0)
  have hT3 := invariantsShortExact_of_h1_isZero (S.termwise_shortExact 3) (S.R₁.acyclic 3 0)
  have := hT1.mono_f
  have := hT2.mono_f
  have : Epi (F.map (S.g.f 1)) := hT1.epi_g
  have : Mono (F.map (S.f.f 1)) := hT1.mono_f
  have : Mono (F.map (S.f.f 2)) := hT2.mono_f
  have : Mono (F.map (S.f.f 3)) := hT3.mono_f
  set ι₃ : F.obj (S.R₃.seam 0) ⟶ F.obj (S.R₃.Y.X 1) :=
    F.map (kernel.ι (S.R₃.Y.d 1 2)) with hι₃
  set P := pullback (F.map (S.g.f 1)) ι₃ with hP
  set fst : P ⟶ F.obj (S.R₂.Y.X 1) := pullback.fst (F.map (S.g.f 1)) ι₃ with hfst
  set snd : P ⟶ F.obj (S.R₃.seam 0) := pullback.snd (F.map (S.g.f 1)) ι₃ with hsnd
  have hpc : fst ≫ F.map (S.g.f 1) = snd ≫ ι₃ := pullback.condition
  have : Epi snd := by rw [hsnd]; infer_instance
  set q : P ⟶ F.obj (S.R₂.Y.X 2) := fst ≫ F.map (S.R₂.Y.d 1 2) with hq_def
  have hq : q ≫ F.map (S.g.f 2) = 0 := by
    have hcomm : S.R₂.Y.d 1 2 ≫ S.g.f 2 = S.g.f 1 ≫ S.R₃.Y.d 1 2 := (S.g.comm 1 2).symm
    calc q ≫ F.map (S.g.f 2)
        = fst ≫ (F.map (S.R₂.Y.d 1 2) ≫ F.map (S.g.f 2)) := by rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d 1 2 ≫ S.g.f 2) := by rw [← F.map_comp]
      _ = fst ≫ F.map (S.g.f 1 ≫ S.R₃.Y.d 1 2) := by rw [hcomm]
      _ = (fst ≫ F.map (S.g.f 1)) ≫ F.map (S.R₃.Y.d 1 2) := by
            rw [F.map_comp, Category.assoc]
      _ = (snd ≫ ι₃) ≫ F.map (S.R₃.Y.d 1 2) := by rw [hpc]
      _ = snd ≫ (F.map (kernel.ι (S.R₃.Y.d 1 2)) ≫ F.map (S.R₃.Y.d 1 2)) := by
            rw [hι₃, Category.assoc]
      _ = snd ≫ F.map (kernel.ι (S.R₃.Y.d 1 2) ≫ S.R₃.Y.d 1 2) := by rw [← F.map_comp]
      _ = snd ≫ F.map (0 : S.R₃.seam 0 ⟶ S.R₃.Y.X 2) := by rw [kernel.condition]
      _ = 0 := by rw [F.map_zero, comp_zero]
  set h : P ⟶ F.obj (S.R₁.Y.X 2) := hT2.exact.lift q hq with hh_def
  have hh : h ≫ F.map (S.f.f 2) = q := hT2.exact.lift_f q hq
  have hcocyc : h ≫ F.map (S.R₁.Y.d 2 3) = 0 := by
    apply (cancel_mono (F.map (S.f.f 3))).1
    rw [zero_comp]
    calc (h ≫ F.map (S.R₁.Y.d 2 3)) ≫ F.map (S.f.f 3)
        = h ≫ F.map (S.R₁.Y.d 2 3 ≫ S.f.f 3) := by rw [Category.assoc, ← F.map_comp]
      _ = h ≫ F.map (S.f.f 2 ≫ S.R₂.Y.d 2 3) := by rw [S.f.comm 2 3]
      _ = (h ≫ F.map (S.f.f 2)) ≫ F.map (S.R₂.Y.d 2 3) := by rw [F.map_comp, Category.assoc]
      _ = q ≫ F.map (S.R₂.Y.d 2 3) := by rw [hh]
      _ = fst ≫ (F.map (S.R₂.Y.d 1 2) ≫ F.map (S.R₂.Y.d 2 3)) := by
            rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d 1 2 ≫ S.R₂.Y.d 2 3) := by rw [← F.map_comp]
      _ = fst ≫ F.map (0 : S.R₂.Y.X 1 ⟶ S.R₂.Y.X 3) := by rw [HomologicalComplex.d_comp_d]
      _ = 0 := by rw [F.map_zero, comp_zero]
  set hker : P ⟶ kernel (F.map (S.R₁.Y.d 2 3)) :=
    kernel.lift (F.map (S.R₁.Y.d 2 3)) h hcocyc with hker_def
  set toSeam : P ⟶ F.obj (S.R₁.seam 1) :=
    hker ≫ (PreservesKernel.iso F (S.R₁.Y.d 2 3)).inv with htoSeam_def
  have hinv : (PreservesKernel.iso F (S.R₁.Y.d 2 3)).inv
        ≫ F.map (kernel.ι (S.R₁.Y.d 2 3)) = kernel.ι (F.map (S.R₁.Y.d 2 3)) := by
    rw [← kernelComparison_comp_ι (S.R₁.Y.d 2 3) F, ← PreservesKernel.iso_hom,
      Iso.inv_hom_id_assoc]
  have htoSeam_ι : toSeam ≫ F.map (kernel.ι (S.R₁.Y.d 2 3)) = h := by
    rw [htoSeam_def, Category.assoc, hinv, hker_def, kernel.lift_ι]
  set φ : P ⟶ cokernel (F.map (S.R₁.seamCorestriction 0)) :=
    toSeam ≫ cokernel.π (F.map (S.R₁.seamCorestriction 0)) with hφ_def
  have hwcond : (kernel.ι snd ≫ fst) ≫ F.map (S.g.f 1) = 0 := by
    rw [Category.assoc, hpc, ← Category.assoc, kernel.condition, zero_comp]
  set w : kernel snd ⟶ F.obj (S.R₁.Y.X 1) := hT1.exact.lift (kernel.ι snd ≫ fst) hwcond
    with hw_def
  have hw : w ≫ F.map (S.f.f 1) = kernel.ι snd ≫ fst := hT1.exact.lift_f _ hwcond
  have hkey : kernel.ι snd ≫ toSeam = w ≫ F.map (S.R₁.seamCorestriction 0) := by
    have : Mono (F.map (kernel.ι (S.R₁.Y.d 2 3))) := F.map_mono _
    apply (cancel_mono (F.map (kernel.ι (S.R₁.Y.d 2 3)))).1
    rw [Category.assoc, htoSeam_ι, Category.assoc, ← F.map_comp,
      show S.R₁.seamCorestriction 0 ≫ kernel.ι (S.R₁.Y.d 2 3) = S.R₁.Y.d 1 2 from
        kernel.lift_ι _ _ _]
    apply (cancel_mono (F.map (S.f.f 2))).1
    calc (kernel.ι snd ≫ h) ≫ F.map (S.f.f 2)
        = kernel.ι snd ≫ (h ≫ F.map (S.f.f 2)) := by rw [Category.assoc]
      _ = kernel.ι snd ≫ q := by rw [hh]
      _ = (kernel.ι snd ≫ fst) ≫ F.map (S.R₂.Y.d 1 2) := by rw [hq_def, Category.assoc]
      _ = (w ≫ F.map (S.f.f 1)) ≫ F.map (S.R₂.Y.d 1 2) := by rw [hw]
      _ = w ≫ F.map (S.f.f 1 ≫ S.R₂.Y.d 1 2) := by rw [Category.assoc, ← F.map_comp]
      _ = w ≫ F.map (S.R₁.Y.d 1 2 ≫ S.f.f 2) := by rw [S.f.comm 1 2]
      _ = (w ≫ F.map (S.R₁.Y.d 1 2)) ≫ F.map (S.f.f 2) := by rw [F.map_comp, Category.assoc]
  have hkill : kernel.ι snd ≫ φ = 0 := by
    rw [hφ_def, ← Category.assoc, hkey, Category.assoc, cokernel.condition, comp_zero]
  have : Epi (kernelSequence snd).g := ‹Epi snd›
  -- the defining descent of `seamZigZagOne`
  have hdesc : snd ≫ S.seamZigZagOne = φ := by
    have h1 : S.seamZigZagOne = (kernelSequence_exact snd).desc φ hkill := by
      with_unfolding_all rfl
    rw [h1]
    exact (kernelSequence_exact snd).g_desc φ hkill
  -- Target-side rewrite: the interior cokernel projection through `interiorH1CokerIso.inv`
  -- is `H0Iso(seam₁ 1).inv ≫ δ_interior` (landed helper).
  have hhelper : cokernel.π (F.map (S.R₁.seamCorestriction 0))
        ≫ (S.R₁.interiorH1CokerIso 0).inv
      = (groupCohomology.H0Iso (S.R₁.seam 1)).inv
          ≫ groupCohomology.δ (S.R₁.interiorSeamShortComplex_shortExact 0) 0 1 rfl :=
    S.R₁.cokernelπ_comp_interiorH1CokerIso_inv 0
  -- Residual δ-vs-δ core (target coker iso eliminated, seamZigZagOne descent discharged):
  -- both sides are connecting maps evaluated on the shared pullback data `snd`/`toSeam`.
  have hres : (snd ≫ (groupCohomology.H0Iso (S.R₃.seam 0)).inv)
        ≫ groupCohomology.δ (S.seamShortComplex_shortExact 0) 0 1 rfl
      = -(toSeam ≫ (groupCohomology.H0Iso (S.R₁.seam 1)).inv
          ≫ groupCohomology.δ (S.R₁.interiorSeamShortComplex_shortExact 0) 0 1 rfl) := by
    -- Element-level glue: evaluate both connecting maps on `p : P` via `δ₀_apply`,
    -- then compare the two resulting `H¹`-classes with `H1π_eq_iff`, whose
    -- coboundary obligation `x_L + x_R ∈ B¹` is exactly the `residualLifts` output.
    refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
    change groupCohomology.δ (S.seamShortComplex_shortExact 0) 0 1 rfl
          ((groupCohomology.H0Iso (S.R₃.seam 0)).inv (snd p))
        = -(groupCohomology.δ (S.R₁.interiorSeamShortComplex_shortExact 0) 0 1 rfl
            ((groupCohomology.H0Iso (S.R₁.seam 1)).inv (toSeam p)))
    obtain ⟨hgL, hcorR, hfL, hfR, hcob⟩ := S.residualLifts p
    -- The two 1-cocycles produced by the lifts.
    set cL : groupCohomology.cocycles₁ (S.R₁.seam 0) :=
      ⟨S.x_L 0 p, groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁
        (S.seamShortComplex_shortExact 0) hfL⟩ with hcL
    set cR : groupCohomology.cocycles₁ (S.R₁.seam 0) :=
      ⟨S.x_R 0 p, groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁
        (S.R₁.interiorSeamShortComplex_shortExact 0) hfR⟩ with hcR
    -- LHS connecting map via `δ₀_apply` on the seam SES.
    have eL : groupCohomology.δ (S.seamShortComplex_shortExact 0) 0 1 rfl
          ((groupCohomology.H0Iso (S.R₃.seam 0)).inv (snd p))
        = groupCohomology.H1π (S.R₁.seam 0) cL :=
      groupCohomology.δ₀_apply (S.seamShortComplex_shortExact 0) (snd p) (S.y_L 0 p) hgL
        (S.x_L 0 p) hfL
    -- RHS connecting map via `δ₀_apply` on the interior seam SES (`groupCohomology.δ = δ`).
    have eR : groupCohomology.δ (S.R₁.interiorSeamShortComplex_shortExact 0) 0 1 rfl
          ((groupCohomology.H0Iso (S.R₁.seam 1)).inv (toSeam p))
        = groupCohomology.H1π (S.R₁.seam 0) cR :=
      groupCohomology.δ₀_apply (S.R₁.interiorSeamShortComplex_shortExact 0) (toSeam p)
        (S.y_R 0 p) hcorR (S.x_R 0 p) hfR
    -- Fold the leading minus into the cocycle argument (`map_neg`), then reduce to a
    -- coboundary membership via `H1π_eq_iff`.
    have hR : -(groupCohomology.H1π (S.R₁.seam 0) cR)
        = groupCohomology.H1π (S.R₁.seam 0) (-cR) := by
      rw [map_neg]
    rw [eL, eR, hR, groupCohomology.H1π_eq_iff]
    -- Remaining goal: `x_L + x_R ∈ coboundaries₁ (seam₁ 0)`, witnessed by `coordWitness p`.
    refine ⟨S.coordWitness 0 p, ?_⟩
    funext s
    simp only [Pi.sub_apply]
    rw [show cL s = S.x_L 0 p s from rfl, show (-cR) s = -(S.x_R 0 p s) from rfl,
      sub_neg_eq_add]
    exact (hcob s).symm
  rw [← Iso.eq_comp_inv (S.R₁.interiorH1CokerIso 0),
      ← cancel_epi (snd ≫ (groupCohomology.H0Iso (S.R₃.seam 0)).inv), hres]
  simp only [Preadditive.neg_comp, Preadditive.comp_neg]
  congr 1
  symm
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hdesc,
      hφ_def, Category.assoc, hhelper]

set_option backward.isDefEq.respectTransparency false in
/-- **Collapsed forward snake identity, degree-1 group-cohomology side.** The
type-correct residual of `les_δ_one_comp_dimShiftIso_interiorH1CokerIso` after the
degree-0 dimension-shift collapse `dimShiftIso_zero_hom`
(`(dimShiftIso 0).hom = (augSeamδIso 0).inv`).  This is the genuine snake /
dimension-shift computation: the coefficient connecting map `groupCohomology.δ S.hX 1 2`,
followed by the inverse seam δ-iso `(augSeamδIso R₁ 0).inv : H²(G,X₁) ≅ H¹(G,seam₁ 0)`
and the interior low-degree identification `interiorH1CokerIso R₁ 0`, equals the
augmentation presentation `augH1CokerIso R₃` followed by `inducedCokerMapOne`.

Proof route (two-stage snake, deferred to its own task): build a morphism of
augmentation/interior-seam short exact sequences from the augmentation-compatibility
squares `aug_compat_f`, `aug_compat_g`, apply `δ`-naturality (`groupCohomology.δ_naturality`,
`h1CokerIso_naturality`) to relate `groupCohomology.δ S.hX 1 2` to the seam connecting maps, and
identify the resulting cokernel-level map with the concrete section-free zig-zag
`seamZigZagOne` (via `les_delta_comp_h1CokerIso_hom` and
`augCorestriction_comp_seamZigZagOne`), which is the defining descent of
`inducedCokerMapOne`. -/
-- blueprint.tex foundations:acyclic-resolution
-- (δ-square: degree-1 group-cohomology side, collapsed)
lemma les_δ_one_comp_augSeamδIso_inv_interiorH1CokerIso :
    groupCohomology.δ S.hX 1 2 rfl
        ≫ (S.R₁.augSeamδIso 0).inv ≫ (S.R₁.interiorH1CokerIso 0).hom
      = S.R₃.augH1CokerIso.hom ≫ S.inducedCokerMapOne := by
  -- Precompose with the epi `δ` of the `R₃` augmentation-seam SES (epi since
  -- `H¹(G, Y₃⁰) = 0`), then match both sides through `H0Iso (seam₃ 0) ≫ seamZigZagOne`.
  have : Epi (groupCohomology.δ S.R₃.augSeamShortComplex_shortExact 0 1 rfl) :=
    groupCohomology.epi_δ_of_isZero S.R₃.augSeamShortComplex_shortExact 0
      (S.R₃.acyclic 0 0)
  apply (cancel_epi (groupCohomology.δ S.R₃.augSeamShortComplex_shortExact 0 1 rfl)).1
  -- RHS: `augH1CokerIso R₃ = h1CokerIso (augSeam₃)`, so `δ ≫ augH1CokerIso.hom`
  -- unfolds via `les_delta_comp_h1CokerIso_hom`, then `cokernel.π_desc` on
  -- `inducedCokerMapOne`.
  have h : groupCohomology.δ S.R₃.augSeamShortComplex_shortExact 0 1 rfl
        ≫ S.R₃.augH1CokerIso.hom
      = (groupCohomology.H0Iso (S.R₃.seam 0)).hom
          ≫ cokernel.π ((Rep.invariantsFunctor k G).map S.R₃.augCorestriction) :=
    AcyclicResolution.les_delta_comp_h1CokerIso_hom
      S.R₃.augSeamShortComplex_shortExact (S.R₃.acyclic 0 0)
  have hRHS : groupCohomology.δ S.R₃.augSeamShortComplex_shortExact 0 1 rfl
        ≫ S.R₃.augH1CokerIso.hom ≫ S.inducedCokerMapOne
      = (groupCohomology.H0Iso (S.R₃.seam 0)).hom ≫ S.seamZigZagOne := by
    rw [reassoc_of% h, inducedCokerMapOne, cokernel.π_desc]
  -- LHS: stage-A δ-naturality, cancel the seam iso, then the crux identification.
  have hLHS : groupCohomology.δ S.R₃.augSeamShortComplex_shortExact 0 1 rfl
        ≫ groupCohomology.δ S.hX 1 2 rfl
          ≫ (S.R₁.augSeamδIso 0).inv ≫ (S.R₁.interiorH1CokerIso 0).hom
      = (groupCohomology.H0Iso (S.R₃.seam 0)).hom ≫ S.seamZigZagOne := by
    rw [← Category.assoc, S.les_δ_one_stageA_seamδNaturality, Preadditive.neg_comp,
      Category.assoc, Iso.hom_inv_id_assoc,
      S.seamδ_comp_interiorH1CokerIso_eq_seamZigZagOne, neg_neg]
  rw [hLHS, hRHS]

/-- **Group-cohomology side of the degree-`1` δ-square.** Describes the LHS of
`δ_naturality_one`,
```
groupCohomology.δ S.hX 1 2 ≫ (acyclicResolutionCohomologyIso S.R₁ 2).hom,
```
restricted to the `dimShiftIso ≪≫ interiorH1CokerIso` part of the `m = 0` branch
of `acyclicResolutionCohomologyIso S.R₁ 2` (the remaining
`(fixedPointsHomologyCokerIso R₁ 0).symm` factor is applied afterwards when
assembling `δ_naturality_one`).

The coefficient connecting map `groupCohomology.δ S.hX 1 2 : H¹(G,X₃) ⟶ H²(G,X₁)`, followed
by the dimension shift `dimShiftIso R₁ 0 : H²(G,X₁) ≅ H¹(G, seam₁ 0)` and the
low-degree identification `interiorH1CokerIso R₁ 0 : H¹(G, seam₁ 0) ≅
coker(F seamCorestriction₁ 0)`, equals the source presentation `augH1CokerIso R₃`
(`H¹(G,X₃) ≅ coker(F augCorestriction₃)`) followed by the independently-built
induced cokernel comparison map `inducedCokerMapOne`
(`coker(F augCorestriction₃) ⟶ coker(F seamCorestriction₁ 0)`).

This is the genuine snake/dimension-shift computation on the group-cohomology
side: it relates the coefficient δ (`groupCohomology.δ S.hX 1 2`) to the augmentation-seam SES
of `R₃` and the seam SES of `R₁` underlying `dimShiftIso`/`interiorH1CokerIso`,
using the augmentation-compatibility squares `aug_compat_f`, `aug_compat_g`.
Pairing it with the fixed-point-side δ description (`foundations-8-3-4-1-3-3-1-3-2-1`
/ `-3-2-2`) closes `δ_naturality_one`. Its proof is deferred to its own task. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: degree-1 group-cohomology side)
lemma les_δ_one_comp_dimShiftIso_interiorH1CokerIso :
    groupCohomology.δ S.hX 1 2 rfl
        ≫ (S.R₁.dimShiftIso 0).hom ≫ (S.R₁.interiorH1CokerIso 0).hom
      = S.R₃.augH1CokerIso.hom ≫ S.inducedCokerMapOne := by
  -- Collapse the degree-0 dimension shift: `(dimShiftIso 0).hom = (augSeamδIso 0).inv`
  -- (`dimShiftIso_zero_hom`).  The remaining goal is the collapsed forward snake
  -- identity, deferred to its own child task.
  rw [S.R₁.dimShiftIso_zero_hom]
  exact S.les_δ_one_comp_augSeamδIso_inv_interiorH1CokerIso

/-- **fp-δ cokernel-comparison helper, degree 0.** The genuine snake-lemma content
of the `n = 0` δ-naturality square: the fixed-point connecting map `δ_fp 0 1` of
`fixedPointsShortComplex` is, once transported through the degree-0 identification
`fixedPointsHomologyZeroIso R₃` (source, `H₀((Y•₃)ᴳ) ≅ (X₃)ᴳ`) and the degree-1
branch iso `acyclicResolutionCohomologyIso R₁ 1`
(target, `H₁((Y•₁)ᴳ) ≅ H¹(G,X₁)` via `augH1CokerIso R₁` / `fixedPointsHomologyOneIso R₁`),
the group-cohomology connecting map `groupCohomology.δ S.hX 0 1` (read on `(X₃)ᴳ ≅ H⁰(G,X₃)`
via `groupCohomology.H0Iso`).

Equivalently: `δ_fp 0 1` is the composite of the inverse of the branch-`0` source
iso `(H0Iso X₃ ≪≫ (zeroIso R₃).symm)` with `groupCohomology.δ S.hX 0 1` and the branch-`1`
target iso `acyclicResolutionCohomologyIso R₁ 1`.

This is the irreducible snake-comparison step (matching the two connecting maps of
the coefficient SES and the fixed-point SES); its proof routes through the full
SES of resolutions via `HomologicalComplex.HomologySequence.δ_naturality` /
`.mapSnakeInput`, the vertical-iso naturalities
`fixedPointsHomologyZeroIso_naturality` / `fixedPointsHomologyOneIso_naturality`,
and the `augH1CokerIso` (`h1CokerIso`) cokernel presentation. It is deferred to
its own proof task. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: degree-0 fp-δ comparison)
lemma δ_fp_zero_comparison :
    S.δ_fp 0 1 rfl
      = (groupCohomology.H0Iso S.X.X₃ ≪≫ S.R₃.fixedPointsHomologyZeroIso.symm).inv
          ≫ groupCohomology.δ S.hX 0 1 rfl
          ≫ (acyclicResolutionCohomologyIso S.R₁ 1).hom := by
  -- fp-side (child -3): `δ_fp 0 1 = fpZeroIso.hom ≫ inducedZeroMap ≫ fpOneIso.symm.hom`.
  rw [S.fixedPointsHomologyZeroIso_δ_fp_zero]
  -- The target branch-`1` iso is TWISTED by `(-1)` (global sign convention):
  -- `acyclicResolutionCohomologyIso R₁ 1
  --   = (augH1CokerIso R₁ ≪≫ (fixedPointsHomologyOneIso R₁).symm) ≪≫ signIso 1 _`,
  -- hence its `.hom` is `-(augH1CokerIso.hom ≫ fixedPointsHomologyOneIso.symm.hom)`.
  have hiso1 : (acyclicResolutionCohomologyIso S.R₁ 1).hom
      = -(S.R₁.augH1CokerIso.hom ≫ S.R₁.fixedPointsHomologyOneIso.symm.hom) := by
    rw [show acyclicResolutionCohomologyIso S.R₁ 1
          = (S.R₁.augH1CokerIso ≪≫ S.R₁.fixedPointsHomologyOneIso.symm) ≪≫
            AcyclicResolution.signIso 1 (S.R₁.fixedPoints.homology 1) from rfl,
      AcyclicResolution.trans_signIso_one_hom, Iso.trans_hom]
  rw [hiso1, Iso.trans_inv, Iso.symm_inv]
  -- gc-side (child -4, now SIGNED): `(H0Iso X₃).inv ≫ groupCohomology.δ 0 1 ≫ augH1CokerIso.hom
  --   = -inducedZeroMap`.  The `(-1)` twist on the target iso absorbs this sign
  -- (double negation), leaving the square sign-free.
  simp only [Preadditive.comp_neg, Category.assoc]
  rw [reassoc_of% S.les_δ_zero_comp_augH1CokerIso]
  exact AcyclicResolution.neg_mid_cancel S.R₃.fixedPointsHomologyZeroIso.hom
    S.inducedZeroMap S.R₁.fixedPointsHomologyOneIso.symm.hom

/-- **δ-naturality, degree-0 case.** Specialisation of `δ_naturality` to `n = 0`,
with the source isomorphism written out as the concrete branch-`0` chain
`H0Iso X₃ ≪≫ (fixedPointsHomologyZeroIso R₃).symm` from the definition of
`acyclicResolutionCohomologyIso`.

Assembled from the fp-δ comparison helper `δ_fp_zero_comparison` by cancelling the
vertical identification isos (`fixedPointsHomologyZeroIso R₃` and
`groupCohomology.H0Iso X₃`). -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: degree-0 branch)
theorem δ_naturality_zero :
    groupCohomology.δ S.hX 0 1 rfl ≫ (acyclicResolutionCohomologyIso S.R₁ 1).hom
      = (groupCohomology.H0Iso S.X.X₃ ≪≫ S.R₃.fixedPointsHomologyZeroIso.symm).hom
          ≫ S.δ_fp 0 1 rfl := by
  rw [S.δ_fp_zero_comparison, Iso.hom_inv_id_assoc]

-- blueprint.tex foundations:acyclic-resolution (δ-naturality: degree-1 branch, untwisted core)
/-- **Untwisted degree-1 δ-square.** The degree-1 naturality square against the
*untwisted* branch isos (the `signIso 1` twist stripped off both sides).  This is
the genuine snake content; the public twisted `δ_naturality_one` follows by pulling
the two `(-1)` signs (one on each side) through and cancelling. -/
theorem δ_naturality_one_core :
    groupCohomology.δ S.hX 1 2 rfl ≫ (S.R₁.dimShiftIso 0 ≪≫ S.R₁.interiorH1CokerIso 0 ≪≫
          (S.R₁.fixedPointsHomologyCokerIso 0).symm).hom
      = (S.R₃.augH1CokerIso ≪≫ S.R₃.fixedPointsHomologyOneIso.symm).hom
          ≫ S.δ_fp 1 2 rfl := by
  rw [Iso.trans_hom, Iso.trans_hom]
  -- Group-cohomology side: rewrite `groupCohomology.δ ≫ dimShift ≫ interior` via the
  -- (reassociated) group-cohomology-side δ description.
  rw [reassoc_of% S.les_δ_one_comp_dimShiftIso_interiorH1CokerIso,
    Iso.trans_hom, S.fixedPointsHomologyOneIso_δ_fp_one]
  -- Both routes are now `augH1CokerIso ≫ inducedCokerMapOne ≫ cokerIso.symm`.
  simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id_assoc]

-- blueprint.tex foundations:acyclic-resolution (δ-naturality: degree-1 branch)
theorem δ_naturality_one :
    groupCohomology.δ S.hX 1 2 rfl ≫ (acyclicResolutionCohomologyIso S.R₁ 2).hom
      = ((S.R₃.augH1CokerIso ≪≫ S.R₃.fixedPointsHomologyOneIso.symm) ≪≫
          AcyclicResolution.signIso 1 (S.R₃.fixedPoints.homology 1)).hom
          ≫ S.δ_fp 1 2 rfl := by
  -- Both branch isos (`R₁ 2` target, `R₃ 1` source) carry a `signIso 1` twist; the
  -- degree-1 square has EVEN sign parity (`c(2)-c(1)=0`), so the two `(-1)`s cancel
  -- and the square reduces to the untwisted core `δ_naturality_one_core`.
  rw [show acyclicResolutionCohomologyIso S.R₁ 2
        = (S.R₁.dimShiftIso 0 ≪≫ S.R₁.interiorH1CokerIso 0 ≪≫
            (S.R₁.fixedPointsHomologyCokerIso 0).symm) ≪≫
          AcyclicResolution.signIso 1 (S.R₁.fixedPoints.homology 2) from rfl]
  simp only [AcyclicResolution.trans_signIso_one_hom, Preadditive.comp_neg,
    Preadditive.neg_comp]
  rw [neg_inj]
  exact S.δ_naturality_one_core

set_option backward.isDefEq.respectTransparency false in
/-- **Augmentation-step δ-naturality square.** Relating the coefficient connecting
map `groupCohomology.δ S.hX (m+2) (m+3)` to the level-0 seam connecting map
`δ (seamShortComplex 0) (m+1) (m+2)` across the augmentation δ-isos `augSeamδIso`
of `R₁` and `R₃`. Obtained from the anticommutativity `les_δ_δ_anticomm` of the
two iterated connecting maps of the `3×3` augmentation-seam diagram
`augSeamSES3x3` at index `n = m+1`, whose six `ShortExact` faces are the row SESs
`augSeamShortComplex_shortExact` and the column SESs `S.hX` (`π₁`),
`S.termwise_shortExact 0` (`π₂`), `S.seamShortComplex_shortExact 0` (`π₃`) — each
holding by definitional unfolding of `𝒮.map πᵢ`.

Note the **explicit sign**: `les_δ_δ_anticomm` gives
`δ_row₃ ≫ groupCohomology.δ = -(δ_col₃ ≫ δ_row₁)`, and `augSeamδIso R n` is `asIso` of the
row-`δ`, so rearranging (invert both row δ-isos) produces a *negated* square. The
sign is retained deliberately; it cancels against the interior step when pasted
into `δ_naturality_succ_succ_dimShift`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: augmentation-step square)
theorem δ_aug_step (m : ℕ) :
    groupCohomology.δ S.hX (m + 2) (m + 3) rfl ≫ (S.R₁.augSeamδIso (m + 1)).symm.hom
      = -((S.R₃.augSeamδIso m).symm.hom
          ≫ groupCohomology.δ (S.seamShortComplex_shortExact 0) (m + 1) (m + 2) rfl) := by
  -- Anticommutativity of the two iterated δ of the 3×3 augmentation-seam diagram.
  have key := les_δ_δ_anticomm S.augSeamSES3x3
    S.R₁.augSeamShortComplex_shortExact S.R₂.augSeamShortComplex_shortExact
    S.R₃.augSeamShortComplex_shortExact
    (S.hX) (S.termwise_shortExact 0) (S.seamShortComplex_shortExact 0) (m + 1)
  -- `augSeamδIso R n = asIso (δ augSeamShortComplex_shortExact (n+1) (n+2))`, so the
  -- row δ's of `key` are the hom's of the augmentation δ-isos (defeq).
  have key2 : (S.R₃.augSeamδIso m).hom ≫ groupCohomology.δ S.hX (m + 2) (m + 3) rfl
      = -(groupCohomology.δ (S.seamShortComplex_shortExact 0) (m + 1) (m + 2) rfl
          ≫ (S.R₁.augSeamδIso (m + 1)).hom) := key
  -- Invert both augmentation δ-isos to obtain the stated (negated) square.
  -- Rearrange `key2` to solve for `groupCohomology.δ` on the left of `augSeamδIso R₃ m`.
  have h := key2
  rw [← Iso.eq_inv_comp] at h
  rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, h]
  -- Pure additive/associativity identity, proved generically so as not to trip on
  -- the definitional unfolding `(seamShortComplex 0).Xᵢ = seamᵢ 0` when matching.
  have general : ∀ {P Q Rr Ss : ModuleCat k} (u : P ⟶ Q) (v : Q ⟶ Rr) (w : Rr ⟶ Ss),
      u ≫ (-(v ≫ w)) = (-(u ≫ v)) ≫ w := by
    intro P Q Rr Ss u v w
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc]
  exact general (S.R₃.augSeamδIso m).inv
    (groupCohomology.δ (S.seamShortComplex_shortExact 0) (m + 1) (m + 2) rfl)
    (S.R₁.augSeamδIso (m + 1)).hom

/-!
### The invariants-cokernel short complex (`L₀`/`L₃` of the coker snake)

The genuine independent connecting map `δ_coker` (deliverable of
`foundations-8-3-4-1-3-3-1-4-1-1-2`) is the `ShortComplex.SnakeInput.δ` of a snake
input whose `L₀`/`L₃` are the invariants-cokernel presentations
`coker_i(m) := cokernel (F.map (R_i.seamCorestriction m))` (with
`F := Rep.invariantsFunctor k G`), *not* the homology short complexes used by the
library snake behind `δ_fp`.  The building blocks below are the horizontal rows of
that snake: the short complex `coker₁(m) → coker₂(m) → coker₃(m)`.  (`L₀` is this
row at level `m`; `L₃` is the same construction at level `m+1`.)  These are pure,
sorry-free data; assembling them into the full `ShortComplex.SnakeInput` and
reading off `δ_coker` is the remaining work.
-/

/-- Square identifying how the interior corestriction `seamCorestriction m` interacts
with the induced seam map `seamMapF` one level up:
`cores₁ m ≫ seamMapF (m+1) = f (m+1) ≫ cores₂ m`.  Both sides are morphisms
`Y₁ᵐ⁺¹ ⟶ seam₂ (m+1) = ker(R₂.d (m+2) (m+3))`; checked after the mono
`kernel.ι`, where it reduces to the chain-map identity for `S.f`. -/
-- blueprint.tex foundations:acyclic-resolution (δ_coker: cores/seamMapF square)
lemma seamCorestriction_comp_seamMapF (m : ℕ) :
    S.R₁.seamCorestriction m ≫ S.seamMapF (m + 1)
      = S.f.f (m + 1) ≫ S.R₂.seamCorestriction m := by
  apply (cancel_mono (kernel.ι (S.R₂.Y.d (m + 2) (m + 3)))).1
  calc (S.R₁.seamCorestriction m ≫ S.seamMapF (m + 1))
          ≫ kernel.ι (S.R₂.Y.d (m + 2) (m + 3))
      = S.R₁.seamCorestriction m
          ≫ (S.seamMapF (m + 1) ≫ kernel.ι (S.R₂.Y.d (m + 2) (m + 3))) := by
        rw [Category.assoc]
    _ = S.R₁.seamCorestriction m
          ≫ (kernel.ι (S.R₁.Y.d (m + 2) (m + 3)) ≫ S.f.f (m + 2)) := by
        rw [S.seamMapF_comp_kernelι (m + 1)]
    _ = (S.R₁.seamCorestriction m ≫ kernel.ι (S.R₁.Y.d (m + 2) (m + 3)))
          ≫ S.f.f (m + 2) := by rw [Category.assoc]
    _ = S.R₁.Y.d (m + 1) (m + 2) ≫ S.f.f (m + 2) := by
        rw [show S.R₁.seamCorestriction m ≫ kernel.ι (S.R₁.Y.d (m + 2) (m + 3))
            = S.R₁.Y.d (m + 1) (m + 2) from kernel.lift_ι _ _ _]
    _ = S.f.f (m + 1) ≫ S.R₂.Y.d (m + 1) (m + 2) := (S.f.comm (m + 1) (m + 2)).symm
    _ = S.f.f (m + 1)
          ≫ (S.R₂.seamCorestriction m ≫ kernel.ι (S.R₂.Y.d (m + 2) (m + 3))) := by
        rw [show S.R₂.seamCorestriction m ≫ kernel.ι (S.R₂.Y.d (m + 2) (m + 3))
            = S.R₂.Y.d (m + 1) (m + 2) from kernel.lift_ι _ _ _]
    _ = (S.f.f (m + 1) ≫ S.R₂.seamCorestriction m)
          ≫ kernel.ι (S.R₂.Y.d (m + 2) (m + 3)) := by rw [Category.assoc]

/-- Square for the induced seam map `seamMapG`:
`cores₂ m ≫ seamMapG (m+1) = g (m+1) ≫ cores₃ m`.  Same proof shape as
`seamCorestriction_comp_seamMapF`, using the chain-map identity for `S.g`. -/
-- blueprint.tex foundations:acyclic-resolution (δ_coker: cores/seamMapG square)
lemma seamCorestriction_comp_seamMapG (m : ℕ) :
    S.R₂.seamCorestriction m ≫ S.seamMapG (m + 1)
      = S.g.f (m + 1) ≫ S.R₃.seamCorestriction m := by
  apply (cancel_mono (kernel.ι (S.R₃.Y.d (m + 2) (m + 3)))).1
  calc (S.R₂.seamCorestriction m ≫ S.seamMapG (m + 1))
          ≫ kernel.ι (S.R₃.Y.d (m + 2) (m + 3))
      = S.R₂.seamCorestriction m
          ≫ (S.seamMapG (m + 1) ≫ kernel.ι (S.R₃.Y.d (m + 2) (m + 3))) := by
        rw [Category.assoc]
    _ = S.R₂.seamCorestriction m
          ≫ (kernel.ι (S.R₂.Y.d (m + 2) (m + 3)) ≫ S.g.f (m + 2)) := by
        rw [S.seamMapG_comp_kernelι (m + 1)]
    _ = (S.R₂.seamCorestriction m ≫ kernel.ι (S.R₂.Y.d (m + 2) (m + 3)))
          ≫ S.g.f (m + 2) := by rw [Category.assoc]
    _ = S.R₂.Y.d (m + 1) (m + 2) ≫ S.g.f (m + 2) := by
        rw [show S.R₂.seamCorestriction m ≫ kernel.ι (S.R₂.Y.d (m + 2) (m + 3))
            = S.R₂.Y.d (m + 1) (m + 2) from kernel.lift_ι _ _ _]
    _ = S.g.f (m + 1) ≫ S.R₃.Y.d (m + 1) (m + 2) := (S.g.comm (m + 1) (m + 2)).symm
    _ = S.g.f (m + 1)
          ≫ (S.R₃.seamCorestriction m ≫ kernel.ι (S.R₃.Y.d (m + 2) (m + 3))) := by
        rw [show S.R₃.seamCorestriction m ≫ kernel.ι (S.R₃.Y.d (m + 2) (m + 3))
            = S.R₃.Y.d (m + 1) (m + 2) from kernel.lift_ι _ _ _]
    _ = (S.g.f (m + 1) ≫ S.R₃.seamCorestriction m)
          ≫ kernel.ι (S.R₃.Y.d (m + 2) (m + 3)) := by rw [Category.assoc]

/-- **The single interior-level naturality square.**  Assembling the `3 × 3`
interior seam diagram at a fixed interior level `p` and running degree `n` as a
short complex of short complexes
`𝒮 : ShortComplex (ShortComplex (Rep k G))`, whose three rows are the interior
seam SESs `interiorSeamShortComplex p` of `R₁, R₂, R₃`
(`0 → seamᵢ p → Yᵢ^{p+1} → seamᵢ (p+1) → 0`) and whose two inter-row morphisms are
induced by `S.f`, `S.g` (`seamMapF`/`seamMapG` on the seam objects, `S.f.f (p+1)` /
`S.g.f (p+1)` on the middle terms).  The three columns of `𝒮` are, up to
definitional equality, the seam SES `seamShortComplex p`, the degree-`(p+1)` term
SES `termwise_shortExact (p+1)`, and the seam SES `seamShortComplex (p+1)`.
Applying `les_δ_δ_anticomm` at running index `n + 1` gives the anticommutation of
the two connecting maps: the interior `δ`'s appear precisely in their
`interiorSeamδIso` iso form.

**Chosen indexing (for the `-2-2-2` induction worker).**  With the anticomm lemma
invoked at index `n + 1`, the row-`δ`'s land at degrees `(n+1) ⟶ (n+2)` — i.e.
`(interiorSeamδIso p n).hom = δ (interiorSeamShortComplex_shortExact p) (n+1) (n+2)`
for `R₃`, and `(interiorSeamδIso p (n+1)).hom = δ … (n+2) (n+3)` for `R₁` — while
the seam column-`δ`'s land at `(n+2) ⟶ (n+3)` (from `seamShortComplex p`) and
`(n+1) ⟶ (n+2)` (from `seamShortComplex (p+1)`).  These are exactly the degrees the
iterated interior dimension shift needs. -/
-- blueprint.tex foundations:acyclic-resolution (interior 3×3 δ-anticommutation square)
theorem δ_interior_single_step (p n : ℕ) :
    (S.R₃.interiorSeamδIso p n).hom
        ≫ groupCohomology.δ (S.seamShortComplex_shortExact p) (n + 2) (n + 3) rfl
      = -(groupCohomology.δ (S.seamShortComplex_shortExact (p + 1)) (n + 1) (n + 2) rfl
        ≫ (S.R₁.interiorSeamδIso p (n + 1)).hom) := by
  -- The inter-row morphisms of the 3×3 interior seam diagram.
  let 𝒮f : S.R₁.interiorSeamShortComplex p ⟶ S.R₂.interiorSeamShortComplex p :=
    ShortComplex.homMk (S.seamMapF p) (S.f.f (p + 1)) (S.seamMapF (p + 1))
      (S.seamMapF_comp_kernelι p) (S.seamCorestriction_comp_seamMapF p).symm
  let 𝒮g : S.R₂.interiorSeamShortComplex p ⟶ S.R₃.interiorSeamShortComplex p :=
    ShortComplex.homMk (S.seamMapG p) (S.g.f (p + 1)) (S.seamMapG (p + 1))
      (S.seamMapG_comp_kernelι p) (S.seamCorestriction_comp_seamMapG p).symm
  have hzero : 𝒮f ≫ 𝒮g = 0 := by
    refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
    · exact S.seamMapF_comp_seamMapG p
    · change S.f.f (p + 1) ≫ S.g.f (p + 1) = 0
      rw [← HomologicalComplex.comp_f, S.fg]; simp
    · exact S.seamMapF_comp_seamMapG (p + 1)
  -- The short complex of short complexes encoding the whole 3×3 diagram.
  let 𝒮 : ShortComplex (ShortComplex (Rep k G)) := ShortComplex.mk 𝒮f 𝒮g hzero
  -- Rows are the interior seam SESs; columns are the seam / termwise SESs (defeq).
  have key := les_δ_δ_anticomm 𝒮
    (S.R₁.interiorSeamShortComplex_shortExact p)
    (S.R₂.interiorSeamShortComplex_shortExact p)
    (S.R₃.interiorSeamShortComplex_shortExact p)
    (S.seamShortComplex_shortExact p)
    (S.termwise_shortExact (p + 1))
    (S.seamShortComplex_shortExact (p + 1))
    (n + 1)
  -- The interior `δ`'s in `key` are definitionally the `interiorSeamδIso` homs.
  exact key

/-- **`eqToHom`-naturality of `δ_seam`.**  The seam connecting map `δ_seam` is a
family indexed by the seam level; along an index equality `h : a = b` it commutes
with the reindexing `eqToHom`'s on its source (`seam₃`) and target (`seam₁`).  Used
to thread the `Nat`-arithmetic reindexing factors produced by the `seamShift`
recursion through `δ_seam` in `δ_interior_step_gen`. -/
-- blueprint.tex foundations:acyclic-resolution (δ_seam reindexing naturality)
lemma δ_seam_reindex {a b : ℕ} (h : a = b) :
    eqToHom (congrArg (fun i => groupCohomology (S.R₃.seam i) 1) h) ≫ S.δ_seam b
      = S.δ_seam a ≫ eqToHom (congrArg (fun i => groupCohomology (S.R₁.seam i) 1)
          (congrArg (· + 1) h)) := by
  subst h; simp

/-- Pure preadditive helper: convert the `.hom`-form anticommutation square into
the `.inv`-form used when peeling a `seamShift` layer.  Stated for abstract
morphisms so it applies through the definitional mismatch between
`(seamShortComplex _).Xᵢ` and `Rᵢ.seam _`. -/
lemma anticomm_inv {W X U Z : ModuleCat k} {i3 : W ≅ X} {i1 : U ≅ Z}
    {dδ : X ⟶ Z} {dδ' : W ⟶ U}
    (h : i3.hom ≫ dδ = -(dδ' ≫ i1.hom)) :
    dδ ≫ i1.inv = -(i3.inv ≫ dδ') := by
  rw [Iso.comp_inv_eq, Preadditive.neg_comp, Category.assoc,
    (Iso.eq_inv_comp i3).2 h, Preadditive.comp_neg]

/-- Pure preadditive helper assembling one inductive step of
`δ_interior_step_gen` from: the `.inv`-form single-step square (`star`), the
induction hypothesis at the next base level (`ihb1`), and the `δ_seam`
reindexing (`reindex`).  Abstract morphisms sidestep the seam-object defeq. -/
lemma interiorStep_combine {A B C D E G H I : ModuleCat k}
    {dδ : A ⟶ B} {i1inv : B ⟶ C} {sh1 : C ⟶ D} {e1 : D ⟶ E}
    {i3inv : A ⟶ G} {dδ' : G ⟶ C} {sh3 : G ⟶ H} {ds' : H ⟶ D}
    {e3 : H ⟶ I} {ds : I ⟶ E} {n : ℕ}
    (star : dδ ≫ i1inv = -(i3inv ≫ dδ'))
    (ihb1 : dδ' ≫ sh1 = (-1 : ℤ) ^ n • (sh3 ≫ ds'))
    (reindex : ds' ≫ e1 = e3 ≫ ds) :
    dδ ≫ i1inv ≫ sh1 ≫ e1 = (-1 : ℤ) ^ (n + 1) • (i3inv ≫ sh3 ≫ e3 ≫ ds) := by
  rw [reassoc_of% star, Preadditive.neg_comp, Category.assoc, reassoc_of% ihb1,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  simp only [Category.assoc]
  rw [reindex, pow_succ, mul_smul, neg_one_smul, smul_neg]

/-- Pure preadditive helper assembling the `b = 0` specialisation
`δ_interior_step` from `δ_interior_step_gen` and the `δ_seam` reindexing. -/
lemma interiorStep_final {A B C D H I : ModuleCat k}
    {dδ : A ⟶ B} {sh : B ⟶ C} {e1 : C ⟶ D}
    {sh3 : A ⟶ H} {ds' : H ⟶ C} {e3 : H ⟶ I} {ds : I ⟶ D} {n : ℕ}
    (gen : dδ ≫ sh = (-1 : ℤ) ^ n • (sh3 ≫ ds'))
    (reindex : ds' ≫ e1 = e3 ≫ ds) :
    dδ ≫ sh ≫ e1 = (-1 : ℤ) ^ n • (sh3 ≫ e3 ≫ ds) := by
  rw [reassoc_of% gen, Preadditive.zsmul_comp, Category.assoc, reindex]

/-- **Iterated interior naturality square (general form).**  Composing the seam
connecting map with the iterated interior dimension shift `seamShift` on `R₁`
equals the iterated interior shift on `R₃` followed by the seam connecting map
`δ_seam`, up to the anticommutation **sign** `(-1)^r` accumulated over the `r`
interior levels.

The sign is genuine: each single interior level contributes one `-1` from the
`3×3`-diagram δ-anticommutation `δ_interior_single_step`, so iterating `r` levels
gives `(-1)^r`.  The base level `r = 0` is unsigned and reduces to the definition
of `δ_seam`.  (The sibling paste task consumes this sign against the augmentation
step's sign; see `δ_aug_step`.)  Proved by induction on `r` with the base seam
level `b` generalised. -/
-- blueprint.tex foundations:acyclic-resolution (iterated interior δ-naturality square)
theorem δ_interior_step_gen (b r : ℕ) :
    groupCohomology.δ (S.seamShortComplex_shortExact b) (r + 1) (r + 2) rfl
        ≫ (S.R₁.seamShift b (r + 1)).hom
      = ((-1 : ℤ) ^ r) • ((S.R₃.seamShift b r).hom ≫ S.δ_seam (b + r)) := by
  induction r generalizing b with
  | zero =>
    simp only [pow_zero, one_smul]
    rw [S.R₁.seamShift_succ b 0]
    simp only [AcyclicResolution.seamShift_zero, Iso.trans_hom, Iso.symm_hom,
      Iso.refl_hom, eqToIso.hom, Category.id_comp, δ_seam]
    -- Remaining reindexing `eqToHom` is on a reflexivity proof (defeq identity).
    rfl
  | succ r ih =>
    -- Peel one `seamShift` layer off each side, then expand the iso homs.
    rw [S.R₁.seamShift_succ b (r + 1), S.R₃.seamShift_succ b r]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
    -- The single-step anticommutation square, rearranged to move the coefficient
    -- `δ` past the interior `δ`-iso inverse (this introduces the `-1`).
    -- `star`: the `.inv`-form of the single-step anticommutation square
    -- (introduces the `-1`); `ih (b+1)`: the induction hypothesis at base level
    -- `b+1`; `δ_seam_reindex`: threads the `Nat`-reindexing through `δ_seam`.
    exact interiorStep_combine (anticomm_inv (S.δ_interior_single_step b r))
      (ih (b + 1))
      (S.δ_seam_reindex (show (b + 1) + r = b + (r + 1) by omega)).symm

/-- **Iterated interior naturality square (blueprint form).**  Specialisation of
`δ_interior_step_gen` to base seam level `b = 0`, reindexed via `Nat.zero_add` so
the seam connecting map appears as `δ_seam m`.  The two `eqToIso` factors thread
the `0 + •`-reindexing (`seamShift 0 •` lands at seam index `0 + •`, which is not
definitionally `•`) exactly as `dimShiftIso` composes `seamShift R 0 n` with
`eqToIso (… Nat.zero_add n)`.

Carries the accumulated interior sign `(-1)^m` (see `δ_interior_step_gen`); the
sibling paste task cancels it against the augmentation step. -/
-- blueprint.tex foundations:acyclic-resolution (interior-step δ-naturality, m-form)
theorem δ_interior_step (m : ℕ) :
    groupCohomology.δ (S.seamShortComplex_shortExact 0) (m + 1) (m + 2) rfl
        ≫ (S.R₁.seamShift 0 (m + 1)).hom
        ≫ (eqToIso (congrArg (fun i => groupCohomology (S.R₁.seam i) 1)
            (Nat.zero_add (m + 1)))).hom
      = ((-1 : ℤ) ^ m) • ((S.R₃.seamShift 0 m).hom
        ≫ (eqToIso (congrArg (fun i => groupCohomology (S.R₃.seam i) 1)
            (Nat.zero_add m))).hom
        ≫ S.δ_seam m) := by
  have gen := S.δ_interior_step_gen 0 m
  rw [eqToIso.hom, eqToIso.hom]
  -- Post-compose `gen` with the target seam₁ reindexing and bridge
  -- `δ_seam (0 + m)` to `δ_seam m` via `δ_seam_reindex`.
  exact interiorStep_final gen (S.δ_seam_reindex (Nat.zero_add m)).symm

/-- **Factor-naturality helper 1 (dimension shift).** The coefficient connecting
map `groupCohomology.δ S.hX (m+2) (m+3)`, followed by the dimension shift
`dimShiftIso R₁ (m+1) : Hᵐ⁺³(G,X₁) ≅ H¹(seam₁ (m+1))`, equals the dimension shift
`dimShiftIso R₃ m : Hᵐ⁺²(G,X₃) ≅ H¹(seam₃ m)` followed by the seam connecting map
`δ_seam m`. This is the first of the three squares whose pasting yields
`δ_naturality_succ_succ`; it lives entirely on the coefficient/seam side of the
diagram (no `δ_coker`).  The `dimShiftIso` sign twist (`signIso (triSign n)`)
makes this square hold *unsigned*: the raw composite anticommutes with sign
`(-1)^(m+1)` (leading `-1` from `δ_aug_step` times `(-1)^m` from
`δ_interior_step`), which the twist `(-1)^(triSign (m+1))` on the source and
`(-1)^(triSign m)` on the target absorb (`triSign (m+1) + (m+1) ≡ triSign m`). -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: dimShift factor square)
theorem δ_naturality_succ_succ_dimShift (m : ℕ) :
    groupCohomology.δ S.hX (m + 2) (m + 3) rfl ≫ (S.R₁.dimShiftIso (m + 1)).hom
      = (S.R₃.dimShiftIso m).hom ≫ S.δ_seam m := by
  -- Abstract preadditive helper: paste the augmentation step (`δ_aug_step`, a
  -- leading `-1`) and the interior step (`δ_interior_step`, sign `(-1)^m`) on the
  -- raw connecting-map composites, tracking the net sign `(-1)^(m+1)`.  Stated
  -- generically to sidestep the `(seamShortComplex 0).Xᵢ = Rᵢ.seam 0` defeq wall.
  have general : ∀ {P Q Rr Tt Uu Vv : ModuleCat k}
      (L : P ⟶ Q) (a1 : Q ⟶ Rr) (a3 : P ⟶ Tt) (d : Tt ⟶ Rr)
      (s1 : Rr ⟶ Uu) (s3 : Tt ⟶ Vv) (ds : Vv ⟶ Uu),
      L ≫ a1 = -(a3 ≫ d) →
      d ≫ s1 = ((-1 : ℤ) ^ m) • (s3 ≫ ds) →
      L ≫ (a1 ≫ s1) = ((-1 : ℤ) ^ (m + 1)) • ((a3 ≫ s3) ≫ ds) := by
    intro P Q Rr Tt Uu Vv L a1 a3 d s1 s3 ds h1 h2
    rw [← Category.assoc, h1, Preadditive.neg_comp, Category.assoc, h2,
      Preadditive.comp_zsmul, Category.assoc,
      show ((-1 : ℤ) ^ (m + 1)) = -((-1 : ℤ) ^ m) from by rw [pow_succ]; ring,
      neg_smul]
  -- The signed pasted square on the raw (untwisted) composites.
  have star := general (groupCohomology.δ S.hX (m + 2) (m + 3) rfl)
      (S.R₁.augSeamδIso (m + 1)).symm.hom
      (S.R₃.augSeamδIso m).symm.hom
      (groupCohomology.δ (S.seamShortComplex_shortExact 0) (m + 1) (m + 2) rfl)
      ((S.R₁.seamShift 0 (m + 1)).hom
        ≫ (eqToIso (congrArg (fun i => groupCohomology (S.R₁.seam i) 1)
            (Nat.zero_add (m + 1)))).hom)
      ((S.R₃.seamShift 0 m).hom)
      ((eqToIso (congrArg (fun i => groupCohomology (S.R₃.seam i) 1)
            (Nat.zero_add m))).hom ≫ S.δ_seam m)
      (S.δ_aug_step m) (S.δ_interior_step m)
  -- Expand the twisted dimShift homs and collapse with the signed square.
  rw [AcyclicResolution.dimShiftIso_hom, AcyclicResolution.dimShiftIso_hom,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, star, smul_smul, ← pow_add]
  simp only [Category.assoc]
  congr 1
  · -- Net sign: `triSign (m+1) + (m+1) = triSign m + 2*(m+1)`, so signs agree.
    have hexp : AcyclicResolution.triSign (m + 1) + (m + 1)
        = AcyclicResolution.triSign m + 2 * (m + 1) := by
      rw [AcyclicResolution.triSign_succ]; ring
    rw [hexp, pow_add, pow_mul]
    norm_num

/-- **Augmentation corestriction / seam-map square for `f` (degree `0`).**
The augmentation corestriction `augCorestriction₁ : Y₁⁰ ⟶ seam₁ 0` composed with the
induced seam map `seamMapF 0` equals `f.f 0 ≫ augCorestriction₂`. Both sides are
morphisms `Y₁⁰ ⟶ seam₂ 0 = ker(R₂.d 1 2)`; checked after the mono `kernel.ι`, where
it reduces to the chain-map identity `S.f.comm 0 1`. This is the `m = -1` analogue of
`seamCorestriction_comp_seamMapF`, supplying the bottom compatibility square of the
augmentation-seam morphism of short exact sequences used by the `n = 1` δ-square. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square n=1: augCorestriction/seamMapF square)
lemma augCorestriction_comp_seamMapF :
    S.R₁.augCorestriction ≫ S.seamMapF 0
      = S.f.f 0 ≫ S.R₂.augCorestriction := by
  apply (cancel_mono (kernel.ι (S.R₂.Y.d (0 + 1) (0 + 2)))).1
  calc (S.R₁.augCorestriction ≫ S.seamMapF 0)
          ≫ kernel.ι (S.R₂.Y.d (0 + 1) (0 + 2))
      = S.R₁.augCorestriction
          ≫ (S.seamMapF 0 ≫ kernel.ι (S.R₂.Y.d (0 + 1) (0 + 2))) := by rw [Category.assoc]
    _ = S.R₁.augCorestriction
          ≫ (kernel.ι (S.R₁.Y.d (0 + 1) (0 + 2)) ≫ S.f.f (0 + 1)) := by
        rw [S.seamMapF_comp_kernelι 0]
    _ = (S.R₁.augCorestriction ≫ kernel.ι (S.R₁.Y.d (0 + 1) (0 + 2))) ≫ S.f.f (0 + 1) := by
        rw [Category.assoc]
    _ = S.R₁.Y.d 0 1 ≫ S.f.f (0 + 1) := by
        rw [show S.R₁.augCorestriction ≫ kernel.ι (S.R₁.Y.d (0 + 1) (0 + 2))
            = S.R₁.Y.d 0 1 from kernel.lift_ι _ _ _]
    _ = S.f.f 0 ≫ S.R₂.Y.d 0 1 := (S.f.comm 0 1).symm
    _ = S.f.f 0 ≫ (S.R₂.augCorestriction ≫ kernel.ι (S.R₂.Y.d (0 + 1) (0 + 2))) := by
        rw [show S.R₂.augCorestriction ≫ kernel.ι (S.R₂.Y.d (0 + 1) (0 + 2))
            = S.R₂.Y.d 0 1 from kernel.lift_ι _ _ _]
    _ = (S.f.f 0 ≫ S.R₂.augCorestriction) ≫ kernel.ι (S.R₂.Y.d (0 + 1) (0 + 2)) := by
        rw [Category.assoc]

/-- **Augmentation corestriction / seam-map square for `g` (degree `0`).**
The augmentation corestriction `augCorestriction₂ : Y₂⁰ ⟶ seam₂ 0` composed with the
induced seam map `seamMapG 0` equals `g.f 0 ≫ augCorestriction₃`. Same proof shape as
`augCorestriction_comp_seamMapF`, using the chain-map identity `S.g.comm 0 1`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square n=1: augCorestriction/seamMapG square)
lemma augCorestriction_comp_seamMapG :
    S.R₂.augCorestriction ≫ S.seamMapG 0
      = S.g.f 0 ≫ S.R₃.augCorestriction := by
  apply (cancel_mono (kernel.ι (S.R₃.Y.d (0 + 1) (0 + 2)))).1
  calc (S.R₂.augCorestriction ≫ S.seamMapG 0)
          ≫ kernel.ι (S.R₃.Y.d (0 + 1) (0 + 2))
      = S.R₂.augCorestriction
          ≫ (S.seamMapG 0 ≫ kernel.ι (S.R₃.Y.d (0 + 1) (0 + 2))) := by rw [Category.assoc]
    _ = S.R₂.augCorestriction
          ≫ (kernel.ι (S.R₂.Y.d (0 + 1) (0 + 2)) ≫ S.g.f (0 + 1)) := by
        rw [S.seamMapG_comp_kernelι 0]
    _ = (S.R₂.augCorestriction ≫ kernel.ι (S.R₂.Y.d (0 + 1) (0 + 2))) ≫ S.g.f (0 + 1) := by
        rw [Category.assoc]
    _ = S.R₂.Y.d 0 1 ≫ S.g.f (0 + 1) := by
        rw [show S.R₂.augCorestriction ≫ kernel.ι (S.R₂.Y.d (0 + 1) (0 + 2))
            = S.R₂.Y.d 0 1 from kernel.lift_ι _ _ _]
    _ = S.g.f 0 ≫ S.R₃.Y.d 0 1 := (S.g.comm 0 1).symm
    _ = S.g.f 0 ≫ (S.R₃.augCorestriction ≫ kernel.ι (S.R₃.Y.d (0 + 1) (0 + 2))) := by
        rw [show S.R₃.augCorestriction ≫ kernel.ι (S.R₃.Y.d (0 + 1) (0 + 2))
            = S.R₃.Y.d 0 1 from kernel.lift_ι _ _ _]
    _ = (S.g.f 0 ≫ S.R₃.augCorestriction) ≫ kernel.ι (S.R₃.Y.d (0 + 1) (0 + 2)) := by
        rw [Category.assoc]

/-- The induced map `coker₁(m) ⟶ coker₂(m)` on invariants-cokernels, i.e.
`cokernel.map` across `S.f` of the corestriction square
`seamCorestriction_comp_seamMapF`. -/
-- blueprint.tex foundations:acyclic-resolution (δ_coker: coker map f)
noncomputable def cokerMapF (m : ℕ) :
    cokernel ((Rep.invariantsFunctor k G).map (S.R₁.seamCorestriction m))
      ⟶ cokernel ((Rep.invariantsFunctor k G).map (S.R₂.seamCorestriction m)) :=
  cokernel.map _ _ ((Rep.invariantsFunctor k G).map (S.f.f (m + 1)))
    ((Rep.invariantsFunctor k G).map (S.seamMapF (m + 1)))
    (by rw [← Functor.map_comp, ← Functor.map_comp, S.seamCorestriction_comp_seamMapF m])

/-- The induced map `coker₂(m) ⟶ coker₃(m)` on invariants-cokernels (across `S.g`). -/
-- blueprint.tex foundations:acyclic-resolution (δ_coker: coker map g)
noncomputable def cokerMapG (m : ℕ) :
    cokernel ((Rep.invariantsFunctor k G).map (S.R₂.seamCorestriction m))
      ⟶ cokernel ((Rep.invariantsFunctor k G).map (S.R₃.seamCorestriction m)) :=
  cokernel.map _ _ ((Rep.invariantsFunctor k G).map (S.g.f (m + 1)))
    ((Rep.invariantsFunctor k G).map (S.seamMapG (m + 1)))
    (by rw [← Functor.map_comp, ← Functor.map_comp, S.seamCorestriction_comp_seamMapG m])

@[reassoc (attr := simp)] lemma π_cokerMapF (m : ℕ) :
    cokernel.π ((Rep.invariantsFunctor k G).map (S.R₁.seamCorestriction m)) ≫ S.cokerMapF m
      = (Rep.invariantsFunctor k G).map (S.seamMapF (m + 1))
        ≫ cokernel.π ((Rep.invariantsFunctor k G).map (S.R₂.seamCorestriction m)) :=
  cokernel.π_desc _ _ _

@[reassoc (attr := simp)] lemma π_cokerMapG (m : ℕ) :
    cokernel.π ((Rep.invariantsFunctor k G).map (S.R₂.seamCorestriction m)) ≫ S.cokerMapG m
      = (Rep.invariantsFunctor k G).map (S.seamMapG (m + 1))
        ≫ cokernel.π ((Rep.invariantsFunctor k G).map (S.R₃.seamCorestriction m)) :=
  cokernel.π_desc _ _ _

/-- The **invariants-cokernel short complex** `coker₁(m) → coker₂(m) → coker₃(m)`.
This is the `L₀` row (at level `m`) / `L₃` row (at level `m+1`) of the cokernel
snake used to build `δ_coker`.  It is deliberately built on the cokernel
presentation (not on `fixedPoints.homology`), so the resulting connecting map is
not definitionally a conjugate of `δ_fp`. -/
-- blueprint.tex foundations:acyclic-resolution (δ_coker: invariants-cokernel row)
noncomputable def invariantsCokerShortComplex (m : ℕ) : ShortComplex (ModuleCat k) :=
  ShortComplex.mk (S.cokerMapF m) (S.cokerMapG m) (by
    apply (cancel_epi (cokernel.π
      ((Rep.invariantsFunctor k G).map (S.R₁.seamCorestriction m)))).1
    rw [comp_zero, ← Category.assoc, S.π_cokerMapF m, Category.assoc, S.π_cokerMapG m,
      ← Category.assoc, ← Functor.map_comp, S.seamMapF_comp_seamMapG (m + 1),
      Functor.map_zero, zero_comp])

set_option backward.isDefEq.respectTransparency false in
/-- **Cokernel-iso naturality along `S.f`.** The identification
`fixedPointsHomologyCokerIso` intertwines the homology map induced by the fixed-point
chain map `S.fixedPointsShortComplex.f` (in degree `m+2`) with the induced
invariants-cokernel map `cokerMapF m`.  This is the vertical square `v₀₁` of the
cokernel snake.

Proof: precompose by the epimorphism `homologyπ (m+2)`, apply
`homologyπ_comp_fixedPointsHomologyCokerIso_hom` on both sides, push the cokernel
projection through `π_cokerMapF`, and reduce (via `homologyπ_naturality`) to a
cycle/kernel-level identity.  The kernel-level identity holds because `S.f`
restricts to the seam corestrictions (`seamMapF_comp_kernelι`) and
`PreservesKernel.iso` is natural in the map. -/
-- blueprint.tex foundations:acyclic-resolution (δ_coker: cokerIso naturality f)
lemma cokerIso_naturality_f (m : ℕ) :
    (S.R₁.fixedPointsHomologyCokerIso m).hom ≫ S.cokerMapF m
      = HomologicalComplex.homologyMap S.fixedPointsShortComplex.f (m + 2)
        ≫ (S.R₂.fixedPointsHomologyCokerIso m).hom := by
  apply (cancel_epi (S.R₁.fixedPoints.homologyπ (m + 2))).1
  have hnat : S.R₁.fixedPoints.homologyπ (m + 2)
        ≫ HomologicalComplex.homologyMap S.fixedPointsShortComplex.f (m + 2)
      = HomologicalComplex.cyclesMap S.fixedPointsShortComplex.f (m + 2)
        ≫ S.R₂.fixedPoints.homologyπ (m + 2) :=
    HomologicalComplex.homologyπ_naturality _ _
  have hker :
      (kernel.lift ((Rep.invariantsFunctor k G).map (S.R₁.Y.d (m + 2) (m + 3)))
          (S.R₁.fixedPoints.iCycles (m + 2)) (S.R₁.fixedPoints.iCycles_d (m + 2) (m + 3))
        ≫ (PreservesKernel.iso (Rep.invariantsFunctor k G)
            (S.R₁.Y.d (m + 2) (m + 3))).inv)
        ≫ (Rep.invariantsFunctor k G).map (S.seamMapF (m + 1))
      = HomologicalComplex.cyclesMap S.fixedPointsShortComplex.f (m + 2)
        ≫ (kernel.lift ((Rep.invariantsFunctor k G).map (S.R₂.Y.d (m + 2) (m + 3)))
            (S.R₂.fixedPoints.iCycles (m + 2)) (S.R₂.fixedPoints.iCycles_d (m + 2) (m + 3))
          ≫ (PreservesKernel.iso (Rep.invariantsFunctor k G)
              (S.R₂.Y.d (m + 2) (m + 3))).inv) := by
    have : Mono ((Rep.invariantsFunctor k G).map
        (kernel.ι (S.R₂.Y.d (m + 2) (m + 3)))) :=
      (Rep.invariantsFunctor k G).map_mono _
    apply (cancel_mono ((Rep.invariantsFunctor k G).map
      (kernel.ι (S.R₂.Y.d (m + 2) (m + 3))))).1
    simp only [Category.assoc]
    rw [← Functor.map_comp, S.seamMapF_comp_kernelι (m + 1),
      Functor.map_comp,
      ← kernelComparison_comp_ι (S.R₁.Y.d (m + 2) (m + 3)) (Rep.invariantsFunctor k G),
      ← PreservesKernel.iso_hom]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc, kernel.lift_ι_assoc,
      ← kernelComparison_comp_ι (S.R₂.Y.d (m + 2) (m + 3)) (Rep.invariantsFunctor k G),
      ← PreservesKernel.iso_hom, Iso.inv_hom_id_assoc, kernel.lift_ι]
    exact (HomologicalComplex.cyclesMap_i S.fixedPointsShortComplex.f (m + 2)).symm
  rw [reassoc_of% hnat,
    S.R₂.homologyπ_comp_fixedPointsHomologyCokerIso_hom m,
    ← Category.assoc (S.R₁.fixedPoints.homologyπ (m + 2)),
    S.R₁.homologyπ_comp_fixedPointsHomologyCokerIso_hom m,
    Category.assoc, S.π_cokerMapF m]
  simp only [Category.assoc]
  rw [reassoc_of% hker]

set_option backward.isDefEq.respectTransparency false in
/-- **Cokernel-iso naturality along `S.g`.** Companion of `cokerIso_naturality_f`
for the chain map `S.g`; this is the vertical square `v₂₃` of the cokernel snake. -/
-- blueprint.tex foundations:acyclic-resolution (δ_coker: cokerIso naturality g)
lemma cokerIso_naturality_g (m : ℕ) :
    (S.R₂.fixedPointsHomologyCokerIso m).hom ≫ S.cokerMapG m
      = HomologicalComplex.homologyMap S.fixedPointsShortComplex.g (m + 2)
        ≫ (S.R₃.fixedPointsHomologyCokerIso m).hom := by
  apply (cancel_epi (S.R₂.fixedPoints.homologyπ (m + 2))).1
  have hnat : S.R₂.fixedPoints.homologyπ (m + 2)
        ≫ HomologicalComplex.homologyMap S.fixedPointsShortComplex.g (m + 2)
      = HomologicalComplex.cyclesMap S.fixedPointsShortComplex.g (m + 2)
        ≫ S.R₃.fixedPoints.homologyπ (m + 2) :=
    HomologicalComplex.homologyπ_naturality _ _
  have hker :
      (kernel.lift ((Rep.invariantsFunctor k G).map (S.R₂.Y.d (m + 2) (m + 3)))
          (S.R₂.fixedPoints.iCycles (m + 2)) (S.R₂.fixedPoints.iCycles_d (m + 2) (m + 3))
        ≫ (PreservesKernel.iso (Rep.invariantsFunctor k G)
            (S.R₂.Y.d (m + 2) (m + 3))).inv)
        ≫ (Rep.invariantsFunctor k G).map (S.seamMapG (m + 1))
      = HomologicalComplex.cyclesMap S.fixedPointsShortComplex.g (m + 2)
        ≫ (kernel.lift ((Rep.invariantsFunctor k G).map (S.R₃.Y.d (m + 2) (m + 3)))
            (S.R₃.fixedPoints.iCycles (m + 2)) (S.R₃.fixedPoints.iCycles_d (m + 2) (m + 3))
          ≫ (PreservesKernel.iso (Rep.invariantsFunctor k G)
              (S.R₃.Y.d (m + 2) (m + 3))).inv) := by
    have : Mono ((Rep.invariantsFunctor k G).map
        (kernel.ι (S.R₃.Y.d (m + 2) (m + 3)))) :=
      (Rep.invariantsFunctor k G).map_mono _
    apply (cancel_mono ((Rep.invariantsFunctor k G).map
      (kernel.ι (S.R₃.Y.d (m + 2) (m + 3))))).1
    simp only [Category.assoc]
    rw [← Functor.map_comp, S.seamMapG_comp_kernelι (m + 1),
      Functor.map_comp,
      ← kernelComparison_comp_ι (S.R₂.Y.d (m + 2) (m + 3)) (Rep.invariantsFunctor k G),
      ← PreservesKernel.iso_hom]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc, kernel.lift_ι_assoc,
      ← kernelComparison_comp_ι (S.R₃.Y.d (m + 2) (m + 3)) (Rep.invariantsFunctor k G),
      ← PreservesKernel.iso_hom, Iso.inv_hom_id_assoc, kernel.lift_ι]
    exact (HomologicalComplex.cyclesMap_i S.fixedPointsShortComplex.g (m + 2)).symm
  rw [reassoc_of% hnat,
    S.R₃.homologyπ_comp_fixedPointsHomologyCokerIso_hom m,
    ← Category.assoc (S.R₂.fixedPoints.homologyπ (m + 2)),
    S.R₂.homologyπ_comp_fixedPointsHomologyCokerIso_hom m,
    Category.assoc, S.π_cokerMapG m]
  simp only [Category.assoc]
  rw [reassoc_of% hker]

/-- **Iso of short-complex rows: fixed-point homology row ≅ invariants-cokernel row.**
For each seam level `m`, the degree-`(m+2)` homology row
`H^{m+2}((Y•₁)ᴳ) → H^{m+2}((Y•₂)ᴳ) → H^{m+2}((Y•₃)ᴳ)` of `fixedPointsShortComplex`
(the `L₀`/`L₃` rows of the library homology snake at `i = m+2`) is isomorphic to the
invariants-cokernel row `coker₁(m) → coker₂(m) → coker₃(m)`, via the per-resolution
identifications `fixedPointsHomologyCokerIso m`.  The two commuting squares are the
cokernel-iso naturality lemmas `cokerIso_naturality_f`/`_g`.  Applied at `m` it gives
the `L₀` transport, and at `m+1` (degree `m+3`) the `L₃` transport, of the cokernel
snake. -/
-- blueprint.tex foundations:acyclic-resolution (δ_coker: homology row ≅ coker row)
noncomputable def cokerHomologyRowIso (m : ℕ) :
    (HomologicalComplex.homologyFunctor
        (ModuleCat k) (ComplexShape.up ℕ) (m + 2)).mapShortComplex.obj
        S.fixedPointsShortComplex
      ≅ S.invariantsCokerShortComplex m :=
  ShortComplex.isoMk
    (S.R₁.fixedPointsHomologyCokerIso m) (S.R₂.fixedPointsHomologyCokerIso m)
    (S.R₃.fixedPointsHomologyCokerIso m)
    (S.cokerIso_naturality_f m) (S.cokerIso_naturality_g m)

set_option backward.isDefEq.respectTransparency false in
/-- **The cokernel snake input.** The `ShortComplex.SnakeInput` whose connecting map
is the independent cokernel connecting map `δ_coker`.  It reuses the middle two rows
(`L₁ = opcycles` at `m+2`, `L₂ = cycles` at `m+3`, and the vertical `v₁₂`) of the
library homology snake
`HomologicalComplex.HomologySequence.snakeInput S.fixedPointsShortComplex_shortExact
(m+2) (m+3)`, but replaces the outer homology rows `L₀`/`L₃` by the
invariants-cokernel rows `invariantsCokerShortComplex m`/`(m+1)`, transported along
the row isos `cokerHomologyRowIso m`/`(m+1)`.

The kernel/cokernel universal
properties `h₀`/`h₃`, the middle exactness `L₁_exact`/`L₂_exact`, and
`epi_L₁_g`/`mono_L₂_f` are transported from the library snake (the outer rows being
replaced by isomorphic ones). -/
-- blueprint.tex foundations:acyclic-resolution (δ_coker: cokernel snake input)
noncomputable def cokerSnakeInput (m : ℕ) : ShortComplex.SnakeInput (ModuleCat k) :=
  let lib := HomologicalComplex.HomologySequence.snakeInput
      S.fixedPointsShortComplex_shortExact (m + 2) (m + 3) rfl
  { L₀ := S.invariantsCokerShortComplex m
    L₁ := lib.L₁
    L₂ := lib.L₂
    L₃ := S.invariantsCokerShortComplex (m + 1)
    v₀₁ := (S.cokerHomologyRowIso m).inv ≫ lib.v₀₁
    v₁₂ := lib.v₁₂
    v₂₃ := lib.v₂₃ ≫ (S.cokerHomologyRowIso (m + 1)).hom
    w₀₂ := by
      rw [Category.assoc]; exact (S.cokerHomologyRowIso m).inv ≫= lib.w₀₂ |>.trans (comp_zero)
    w₁₃ := by
      rw [← Category.assoc]
      exact lib.w₁₃ =≫ (S.cokerHomologyRowIso (m + 1)).hom |>.trans (zero_comp)
    h₀ := lib.h₀.ofIsoLimit (Fork.ext (S.cokerHomologyRowIso m)
      (by simp only [Fork.ι_ofι]; exact (S.cokerHomologyRowIso m).hom_inv_id_assoc lib.v₀₁))
    h₃ := lib.h₃.ofIsoColimit (Cofork.ext (S.cokerHomologyRowIso (m + 1))
      (by simp only [Cofork.π_ofπ]))
    L₁_exact := lib.L₁_exact
    epi_L₁_g := lib.epi_L₁_g
    L₂_exact := lib.L₂_exact
    mono_L₂_f := lib.mono_L₂_f }

/-- **The cokernel connecting map `δ_coker`.** The `ShortComplex.SnakeInput.δ` of the
cokernel snake `cokerSnakeInput m`, a map
`coker(F(R₃.seamCorestriction m)) ⟶ coker(F(R₁.seamCorestriction (m+1)))` on the
invariants-cokernel presentation of `H^{m+2}`/`H^{m+3}`.  It is built from the
invariants-cokernel rows independently of `δ_fp`/`δ_seam` (its outer rows are the
cokernel presentation, not `fixedPoints.homology`), so the downstream comparison
helpers are non-vacuous. -/
-- blueprint.tex foundations:acyclic-resolution (δ_coker: cokernel connecting map)
noncomputable def δ_coker (m : ℕ) :
    cokernel ((Rep.invariantsFunctor k G).map (S.R₃.seamCorestriction m)) ⟶
      cokernel ((Rep.invariantsFunctor k G).map (S.R₁.seamCorestriction (m + 1))) :=
  (S.cokerSnakeInput m).δ

/-- **Concrete section-free snake zig-zag, interior degree `m+2 → m+3`.** The
morphism `F(seam₃ (m+1)) ⟶ coker(F(seamCorestriction₁ (m+1)))` (with
`F := Rep.invariantsFunctor k G`) reconstructing the interior cokernel snake
connecting map `δ_coker m` on cokernel representatives **without** choosing a
section of the epi `F(g.f (m+2))`.  This is the interior analog of the fully-proved
degree-1 `seamZigZagOne`; construction and internal lemmas are identical up to the
level shift `1↦m+2, 2↦m+3, 3↦m+4, 0↦m+1` (source `seam₃ (m+1) = ker(d₃ (m+2)(m+3))`,
target `coker(F(seamCorestriction₁ (m+1)))`).

Its relation to `δ_coker m` is the *proved* characterization lemma
`π_seamCorestriction_comp_δ_coker` (sibling), NOT the definition. -/
-- blueprint.tex foundations:acyclic-resolution (δ_coker: concrete snake zig-zag interior m)
noncomputable def seamZigZag (m : ℕ) :
    (Rep.invariantsFunctor k G).obj (S.R₃.seam (m + 1))
      ⟶ cokernel ((Rep.invariantsFunctor k G).map (S.R₁.seamCorestriction (m + 1))) := by
  let F := Rep.invariantsFunctor k G
  -- termwise invariants short exact sequences at levels m+2, m+3, m+4
  have hT1 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (m + 2)) (S.R₁.acyclic (m + 2) 0)
  have hT2 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (m + 3)) (S.R₁.acyclic (m + 3) 0)
  have hT3 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (m + 4)) (S.R₁.acyclic (m + 4) 0)
  haveI := hT1.mono_f
  haveI := hT2.mono_f
  haveI : Epi (F.map (S.g.f (m + 2))) := hT1.epi_g
  haveI : Mono (F.map (S.f.f (m + 2))) := hT1.mono_f
  haveI : Mono (F.map (S.f.f (m + 3))) := hT2.mono_f
  haveI : Mono (F.map (S.f.f (m + 4))) := hT3.mono_f
  -- the pullback square
  set ι₃ : F.obj (S.R₃.seam (m + 1)) ⟶ F.obj (S.R₃.Y.X (m + 2)) :=
    F.map (kernel.ι (S.R₃.Y.d (m + 2) (m + 3))) with hι₃
  set P := pullback (F.map (S.g.f (m + 2))) ι₃ with hP
  set fst : P ⟶ F.obj (S.R₂.Y.X (m + 2)) := pullback.fst (F.map (S.g.f (m + 2))) ι₃ with hfst
  set snd : P ⟶ F.obj (S.R₃.seam (m + 1)) := pullback.snd (F.map (S.g.f (m + 2))) ι₃ with hsnd
  have hpc : fst ≫ F.map (S.g.f (m + 2)) = snd ≫ ι₃ := pullback.condition
  haveI : Epi snd := by rw [hsnd]; infer_instance
  -- `q := fst ≫ F(d₂ 1 2)` lands in `ker(F(g.f 2))`
  set q : P ⟶ F.obj (S.R₂.Y.X (m + 3)) := fst ≫ F.map (S.R₂.Y.d (m + 2) (m + 3)) with hq_def
  have hq : q ≫ F.map (S.g.f (m + 3)) = 0 := by
    have hcomm : S.R₂.Y.d (m + 2) (m + 3) ≫ S.g.f (m + 3)
        = S.g.f (m + 2) ≫ S.R₃.Y.d (m + 2) (m + 3) := (S.g.comm (m + 2) (m + 3)).symm
    calc q ≫ F.map (S.g.f (m + 3))
        = fst ≫ (F.map (S.R₂.Y.d (m + 2) (m + 3)) ≫ F.map (S.g.f (m + 3))) := by
            rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d (m + 2) (m + 3) ≫ S.g.f (m + 3)) := by rw [← F.map_comp]
      _ = fst ≫ F.map (S.g.f (m + 2) ≫ S.R₃.Y.d (m + 2) (m + 3)) := by rw [hcomm]
      _ = (fst ≫ F.map (S.g.f (m + 2))) ≫ F.map (S.R₃.Y.d (m + 2) (m + 3)) := by
            rw [F.map_comp, Category.assoc]
      _ = (snd ≫ ι₃) ≫ F.map (S.R₃.Y.d (m + 2) (m + 3)) := by rw [hpc]
      _ = snd ≫ (F.map (kernel.ι (S.R₃.Y.d (m + 2) (m + 3)))
            ≫ F.map (S.R₃.Y.d (m + 2) (m + 3))) := by rw [hι₃, Category.assoc]
      _ = snd ≫ F.map (kernel.ι (S.R₃.Y.d (m + 2) (m + 3)) ≫ S.R₃.Y.d (m + 2) (m + 3)) := by
            rw [← F.map_comp]
      _ = snd ≫ F.map (0 : S.R₃.seam (m + 1) ⟶ S.R₃.Y.X (m + 3)) := by rw [kernel.condition]
      _ = 0 := by rw [F.map_zero, comp_zero]
  -- unique lift `h : P ⟶ F(Y²₁)` with `h ≫ F(f.f 2) = q`
  set h : P ⟶ F.obj (S.R₁.Y.X (m + 3)) := hT2.exact.lift q hq with hh_def
  have hh : h ≫ F.map (S.f.f (m + 3)) = q := hT2.exact.lift_f q hq
  -- `h` is a cocycle: `h ≫ F(d₁ 2 3) = 0`
  have hcocyc : h ≫ F.map (S.R₁.Y.d (m + 3) (m + 4)) = 0 := by
    apply (cancel_mono (F.map (S.f.f (m + 4)))).1
    rw [zero_comp]
    calc (h ≫ F.map (S.R₁.Y.d (m + 3) (m + 4))) ≫ F.map (S.f.f (m + 4))
        = h ≫ F.map (S.R₁.Y.d (m + 3) (m + 4) ≫ S.f.f (m + 4)) := by
            rw [Category.assoc, ← F.map_comp]
      _ = h ≫ F.map (S.f.f (m + 3) ≫ S.R₂.Y.d (m + 3) (m + 4)) := by rw [S.f.comm (m + 3) (m + 4)]
      _ = (h ≫ F.map (S.f.f (m + 3))) ≫ F.map (S.R₂.Y.d (m + 3) (m + 4)) := by
            rw [F.map_comp, Category.assoc]
      _ = q ≫ F.map (S.R₂.Y.d (m + 3) (m + 4)) := by rw [hh]
      _ = fst ≫ (F.map (S.R₂.Y.d (m + 2) (m + 3)) ≫ F.map (S.R₂.Y.d (m + 3) (m + 4))) := by
            rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d (m + 2) (m + 3) ≫ S.R₂.Y.d (m + 3) (m + 4)) := by rw [← F.map_comp]
      _ = fst ≫ F.map (0 : S.R₂.Y.X (m + 2) ⟶ S.R₂.Y.X (m + 4)) := by
            rw [HomologicalComplex.d_comp_d]
      _ = 0 := by rw [F.map_zero, comp_zero]
  -- factor `h` through `F(seam₁ 1) = F(ker(d₁ 2 3))`
  set hker : P ⟶ kernel (F.map (S.R₁.Y.d (m + 3) (m + 4))) :=
    kernel.lift (F.map (S.R₁.Y.d (m + 3) (m + 4))) h hcocyc with hker_def
  set toSeam : P ⟶ F.obj (S.R₁.seam (m + 2)) :=
    hker ≫ (PreservesKernel.iso F (S.R₁.Y.d (m + 3) (m + 4))).inv with htoSeam_def
  have hinv : (PreservesKernel.iso F (S.R₁.Y.d (m + 3) (m + 4))).inv
        ≫ F.map (kernel.ι (S.R₁.Y.d (m + 3) (m + 4)))
      = kernel.ι (F.map (S.R₁.Y.d (m + 3) (m + 4))) := by
    rw [← kernelComparison_comp_ι (S.R₁.Y.d (m + 3) (m + 4)) F, ← PreservesKernel.iso_hom,
      Iso.inv_hom_id_assoc]
  have htoSeam_ι : toSeam ≫ F.map (kernel.ι (S.R₁.Y.d (m + 3) (m + 4))) = h := by
    rw [htoSeam_def, Category.assoc, hinv, hker_def, kernel.lift_ι]
  set φ : P ⟶ cokernel (F.map (S.R₁.seamCorestriction (m + 1))) :=
    toSeam ≫ cokernel.π (F.map (S.R₁.seamCorestriction (m + 1))) with hφ_def
  -- lift `ker(snd) ⟶ F(Y¹₁)` witnessing `ker(snd) = im(F(f.f 1))`
  have hwcond : (kernel.ι snd ≫ fst) ≫ F.map (S.g.f (m + 2)) = 0 := by
    rw [Category.assoc, hpc, ← Category.assoc, kernel.condition, zero_comp]
  set w : kernel snd ⟶ F.obj (S.R₁.Y.X (m + 2)) := hT1.exact.lift (kernel.ι snd ≫ fst) hwcond
    with hw_def
  have hw : w ≫ F.map (S.f.f (m + 2)) = kernel.ι snd ≫ fst := hT1.exact.lift_f _ hwcond
  -- the crux: on `ker(snd)`, `toSeam` is the coboundary `F(seamCorestriction₁ 0) ∘ w`
  have hkey : kernel.ι snd ≫ toSeam = w ≫ F.map (S.R₁.seamCorestriction (m + 1)) := by
    have : Mono (F.map (kernel.ι (S.R₁.Y.d (m + 3) (m + 4)))) := F.map_mono _
    apply (cancel_mono (F.map (kernel.ι (S.R₁.Y.d (m + 3) (m + 4))))).1
    rw [Category.assoc, htoSeam_ι, Category.assoc, ← F.map_comp,
      show S.R₁.seamCorestriction (m + 1) ≫ kernel.ι (S.R₁.Y.d (m + 3) (m + 4))
        = S.R₁.Y.d (m + 2) (m + 3) from
        kernel.lift_ι _ _ _]
    apply (cancel_mono (F.map (S.f.f (m + 3)))).1
    calc (kernel.ι snd ≫ h) ≫ F.map (S.f.f (m + 3))
        = kernel.ι snd ≫ (h ≫ F.map (S.f.f (m + 3))) := by rw [Category.assoc]
      _ = kernel.ι snd ≫ q := by rw [hh]
      _ = (kernel.ι snd ≫ fst) ≫ F.map (S.R₂.Y.d (m + 2) (m + 3)) := by rw [hq_def, Category.assoc]
      _ = (w ≫ F.map (S.f.f (m + 2))) ≫ F.map (S.R₂.Y.d (m + 2) (m + 3)) := by rw [hw]
      _ = w ≫ F.map (S.f.f (m + 2) ≫ S.R₂.Y.d (m + 2) (m + 3)) := by
            rw [Category.assoc, ← F.map_comp]
      _ = w ≫ F.map (S.R₁.Y.d (m + 2) (m + 3) ≫ S.f.f (m + 3)) := by rw [S.f.comm (m + 2) (m + 3)]
      _ = (w ≫ F.map (S.R₁.Y.d (m + 2) (m + 3))) ≫ F.map (S.f.f (m + 3)) := by
            rw [F.map_comp, Category.assoc]
  have hkill : kernel.ι snd ≫ φ = 0 := by
    rw [hφ_def, ← Category.assoc, hkey, Category.assoc, cokernel.condition, comp_zero]
  haveI : Epi (kernelSequence snd).g := ‹Epi snd›
  exact (kernelSequence_exact snd).desc φ hkill

set_option backward.isDefEq.respectTransparency false in
/-- **Snake characterization of `seamZigZag m`, interior degree `m+2 → m+3`.** The
concrete section-free zig-zag `seamZigZag m` realises the cokernel snake connecting
map `δ_coker m` on the cokernel presentation: precomposing `δ_coker m` with the
cokernel projection `cokernel.π (F(seamCorestriction₃ m)) : F(seam₃ (m+1)) ⟶
coker(F(seamCorestriction₃ m))` (which presents `H^{m+2}((Y•₃)ᴳ)`) yields exactly
`seamZigZag m`, computed via `(cokerSnakeInput m).δ_eq` on the explicit pullback
zig-zag (reconciled with the library `HomologySequence.snakeInput ... δ_eq` through
the outer row isos `cokerHomologyRowIso m`/`(m+1)`).  This is the interior analog of
`pOne_seamZigZagOne`. -/
-- blueprint.tex foundations:acyclic-resolution (δ_coker: seamZigZag realises δ_coker m)
lemma π_seamCorestriction_comp_δ_coker (m : ℕ) :
    cokernel.π ((Rep.invariantsFunctor k G).map (S.R₃.seamCorestriction m)) ≫ S.δ_coker m
      = S.seamZigZag m := by
  set F := Rep.invariantsFunctor k G with hF
  -- BLOCKMARKER: pullback zig-zag reconstruction (identical to `seamZigZag m`'s def)
  -- termwise invariants short exact sequences at levels m+2, m+3, m+4
  have hT1 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (m + 2)) (S.R₁.acyclic (m + 2) 0)
  have hT2 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (m + 3)) (S.R₁.acyclic (m + 3) 0)
  have hT3 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (m + 4)) (S.R₁.acyclic (m + 4) 0)
  have := hT1.mono_f
  have := hT2.mono_f
  have : Epi (F.map (S.g.f (m + 2))) := hT1.epi_g
  have : Mono (F.map (S.f.f (m + 2))) := hT1.mono_f
  have : Mono (F.map (S.f.f (m + 3))) := hT2.mono_f
  have : Mono (F.map (S.f.f (m + 4))) := hT3.mono_f
  -- the pullback square
  set ι₃ : F.obj (S.R₃.seam (m + 1)) ⟶ F.obj (S.R₃.Y.X (m + 2)) :=
    F.map (kernel.ι (S.R₃.Y.d (m + 2) (m + 3))) with hι₃
  set P := pullback (F.map (S.g.f (m + 2))) ι₃ with hP
  set fst : P ⟶ F.obj (S.R₂.Y.X (m + 2)) := pullback.fst (F.map (S.g.f (m + 2))) ι₃ with hfst
  set snd : P ⟶ F.obj (S.R₃.seam (m + 1)) := pullback.snd (F.map (S.g.f (m + 2))) ι₃ with hsnd
  have hpc : fst ≫ F.map (S.g.f (m + 2)) = snd ≫ ι₃ := pullback.condition
  have : Epi snd := by rw [hsnd]; infer_instance
  -- `q := fst ≫ F(d₂ 1 2)` lands in `ker(F(g.f 2))`
  set q : P ⟶ F.obj (S.R₂.Y.X (m + 3)) := fst ≫ F.map (S.R₂.Y.d (m + 2) (m + 3)) with hq_def
  have hq : q ≫ F.map (S.g.f (m + 3)) = 0 := by
    have hcomm : S.R₂.Y.d (m + 2) (m + 3) ≫ S.g.f (m + 3)
        = S.g.f (m + 2) ≫ S.R₃.Y.d (m + 2) (m + 3) := (S.g.comm (m + 2) (m + 3)).symm
    calc q ≫ F.map (S.g.f (m + 3))
        = fst ≫ (F.map (S.R₂.Y.d (m + 2) (m + 3)) ≫ F.map (S.g.f (m + 3))) := by
            rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d (m + 2) (m + 3) ≫ S.g.f (m + 3)) := by rw [← F.map_comp]
      _ = fst ≫ F.map (S.g.f (m + 2) ≫ S.R₃.Y.d (m + 2) (m + 3)) := by rw [hcomm]
      _ = (fst ≫ F.map (S.g.f (m + 2))) ≫ F.map (S.R₃.Y.d (m + 2) (m + 3)) := by
            rw [F.map_comp, Category.assoc]
      _ = (snd ≫ ι₃) ≫ F.map (S.R₃.Y.d (m + 2) (m + 3)) := by rw [hpc]
      _ = snd ≫ (F.map (kernel.ι (S.R₃.Y.d (m + 2) (m + 3)))
            ≫ F.map (S.R₃.Y.d (m + 2) (m + 3))) := by rw [hι₃, Category.assoc]
      _ = snd ≫ F.map (kernel.ι (S.R₃.Y.d (m + 2) (m + 3)) ≫ S.R₃.Y.d (m + 2) (m + 3)) := by
            rw [← F.map_comp]
      _ = snd ≫ F.map (0 : S.R₃.seam (m + 1) ⟶ S.R₃.Y.X (m + 3)) := by rw [kernel.condition]
      _ = 0 := by rw [F.map_zero, comp_zero]
  -- unique lift `h : P ⟶ F(Y²₁)` with `h ≫ F(f.f 2) = q`
  set h : P ⟶ F.obj (S.R₁.Y.X (m + 3)) := hT2.exact.lift q hq with hh_def
  have hh : h ≫ F.map (S.f.f (m + 3)) = q := hT2.exact.lift_f q hq
  -- `h` is a cocycle: `h ≫ F(d₁ 2 3) = 0`
  have hcocyc : h ≫ F.map (S.R₁.Y.d (m + 3) (m + 4)) = 0 := by
    apply (cancel_mono (F.map (S.f.f (m + 4)))).1
    rw [zero_comp]
    calc (h ≫ F.map (S.R₁.Y.d (m + 3) (m + 4))) ≫ F.map (S.f.f (m + 4))
        = h ≫ F.map (S.R₁.Y.d (m + 3) (m + 4) ≫ S.f.f (m + 4)) := by
            rw [Category.assoc, ← F.map_comp]
      _ = h ≫ F.map (S.f.f (m + 3) ≫ S.R₂.Y.d (m + 3) (m + 4)) := by rw [S.f.comm (m + 3) (m + 4)]
      _ = (h ≫ F.map (S.f.f (m + 3))) ≫ F.map (S.R₂.Y.d (m + 3) (m + 4)) := by
            rw [F.map_comp, Category.assoc]
      _ = q ≫ F.map (S.R₂.Y.d (m + 3) (m + 4)) := by rw [hh]
      _ = fst ≫ (F.map (S.R₂.Y.d (m + 2) (m + 3)) ≫ F.map (S.R₂.Y.d (m + 3) (m + 4))) := by
            rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d (m + 2) (m + 3) ≫ S.R₂.Y.d (m + 3) (m + 4)) := by rw [← F.map_comp]
      _ = fst ≫ F.map (0 : S.R₂.Y.X (m + 2) ⟶ S.R₂.Y.X (m + 4)) := by
            rw [HomologicalComplex.d_comp_d]
      _ = 0 := by rw [F.map_zero, comp_zero]
  -- factor `h` through `F(seam₁ 1) = F(ker(d₁ 2 3))`
  set hker : P ⟶ kernel (F.map (S.R₁.Y.d (m + 3) (m + 4))) :=
    kernel.lift (F.map (S.R₁.Y.d (m + 3) (m + 4))) h hcocyc with hker_def
  set toSeam : P ⟶ F.obj (S.R₁.seam (m + 2)) :=
    hker ≫ (PreservesKernel.iso F (S.R₁.Y.d (m + 3) (m + 4))).inv with htoSeam_def
  have hinv : (PreservesKernel.iso F (S.R₁.Y.d (m + 3) (m + 4))).inv
        ≫ F.map (kernel.ι (S.R₁.Y.d (m + 3) (m + 4)))
      = kernel.ι (F.map (S.R₁.Y.d (m + 3) (m + 4))) := by
    rw [← kernelComparison_comp_ι (S.R₁.Y.d (m + 3) (m + 4)) F, ← PreservesKernel.iso_hom,
      Iso.inv_hom_id_assoc]
  have htoSeam_ι : toSeam ≫ F.map (kernel.ι (S.R₁.Y.d (m + 3) (m + 4))) = h := by
    rw [htoSeam_def, Category.assoc, hinv, hker_def, kernel.lift_ι]
  set φ : P ⟶ cokernel (F.map (S.R₁.seamCorestriction (m + 1))) :=
    toSeam ≫ cokernel.π (F.map (S.R₁.seamCorestriction (m + 1))) with hφ_def
  -- lift `ker(snd) ⟶ F(Y¹₁)` witnessing `ker(snd) = im(F(f.f 1))`
  have hwcond : (kernel.ι snd ≫ fst) ≫ F.map (S.g.f (m + 2)) = 0 := by
    rw [Category.assoc, hpc, ← Category.assoc, kernel.condition, zero_comp]
  set w : kernel snd ⟶ F.obj (S.R₁.Y.X (m + 2)) := hT1.exact.lift (kernel.ι snd ≫ fst) hwcond
    with hw_def
  have hw : w ≫ F.map (S.f.f (m + 2)) = kernel.ι snd ≫ fst := hT1.exact.lift_f _ hwcond
  -- the crux: on `ker(snd)`, `toSeam` is the coboundary `F(seamCorestriction₁ 0) ∘ w`
  have hkey : kernel.ι snd ≫ toSeam = w ≫ F.map (S.R₁.seamCorestriction (m + 1)) := by
    have : Mono (F.map (kernel.ι (S.R₁.Y.d (m + 3) (m + 4)))) := F.map_mono _
    apply (cancel_mono (F.map (kernel.ι (S.R₁.Y.d (m + 3) (m + 4))))).1
    rw [Category.assoc, htoSeam_ι, Category.assoc, ← F.map_comp,
      show S.R₁.seamCorestriction (m + 1) ≫ kernel.ι (S.R₁.Y.d (m + 3) (m + 4))
        = S.R₁.Y.d (m + 2) (m + 3) from
        kernel.lift_ι _ _ _]
    apply (cancel_mono (F.map (S.f.f (m + 3)))).1
    calc (kernel.ι snd ≫ h) ≫ F.map (S.f.f (m + 3))
        = kernel.ι snd ≫ (h ≫ F.map (S.f.f (m + 3))) := by rw [Category.assoc]
      _ = kernel.ι snd ≫ q := by rw [hh]
      _ = (kernel.ι snd ≫ fst) ≫ F.map (S.R₂.Y.d (m + 2) (m + 3)) := by rw [hq_def, Category.assoc]
      _ = (w ≫ F.map (S.f.f (m + 2))) ≫ F.map (S.R₂.Y.d (m + 2) (m + 3)) := by rw [hw]
      _ = w ≫ F.map (S.f.f (m + 2) ≫ S.R₂.Y.d (m + 2) (m + 3)) := by
            rw [Category.assoc, ← F.map_comp]
      _ = w ≫ F.map (S.R₁.Y.d (m + 2) (m + 3) ≫ S.f.f (m + 3)) := by rw [S.f.comm (m + 2) (m + 3)]
      _ = (w ≫ F.map (S.R₁.Y.d (m + 2) (m + 3))) ≫ F.map (S.f.f (m + 3)) := by
            rw [F.map_comp, Category.assoc]
  have hkill : kernel.ι snd ≫ φ = 0 := by
    rw [hφ_def, ← Category.assoc, hkey, Category.assoc, cokernel.condition, comp_zero]
  have : Epi (kernelSequence snd).g := ‹Epi snd›
  -- defining descent of `seamZigZag m`
  have hdesc : snd ≫ S.seamZigZag m = φ := by
    have h1 : S.seamZigZag m = (kernelSequence_exact snd).desc φ hkill := by
      with_unfolding_all rfl
    rw [h1]
    exact (kernelSequence_exact snd).g_desc φ hkill
  -- the cocycle `snd ≫ ι₃` in `(Y•₃)ᴳ`
  have hx₃ : (snd ≫ ι₃) ≫ S.R₃.fixedPoints.d (m + 2) (m + 3) = 0 := by
    change (snd ≫ F.map (kernel.ι (S.R₃.Y.d (m + 2) (m + 3))))
        ≫ F.map (S.R₃.Y.d (m + 2) (m + 3)) = 0
    rw [Category.assoc, ← F.map_comp, kernel.condition, F.map_zero, comp_zero]
  have : Mono ι₃ := by rw [hι₃]; exact F.map_mono _
  have hinv₃ : (PreservesKernel.iso F (S.R₃.Y.d (m + 2) (m + 3))).inv
        ≫ F.map (kernel.ι (S.R₃.Y.d (m + 2) (m + 3)))
      = kernel.ι (F.map (S.R₃.Y.d (m + 2) (m + 3))) := by
    rw [← kernelComparison_comp_ι (S.R₃.Y.d (m + 2) (m + 3)) F, ← PreservesKernel.iso_hom,
      Iso.inv_hom_id_assoc]
  -- `snd ≫ cokernel.π` realised as a homology class transported to the cokernel row
  have hπcomp₃ : S.R₃.fixedPoints.homologyπ (m + 2) ≫ (S.R₃.fixedPointsHomologyCokerIso m).hom
      = (kernel.lift (F.map (S.R₃.Y.d (m + 2) (m + 3)))
            (S.R₃.fixedPoints.iCycles (m + 2)) (S.R₃.fixedPoints.iCycles_d (m + 2) (m + 3))
          ≫ (PreservesKernel.iso F (S.R₃.Y.d (m + 2) (m + 3))).inv)
        ≫ cokernel.π (F.map (S.R₃.seamCorestriction m)) :=
    S.R₃.homologyπ_comp_fixedPointsHomologyCokerIso_hom m
  have hsndπ : snd ≫ cokernel.π (F.map (S.R₃.seamCorestriction m))
      = S.R₃.fixedPoints.liftCycles (snd ≫ ι₃) (m + 3) ((ComplexShape.up ℕ).next_eq' rfl) hx₃
        ≫ S.R₃.fixedPoints.homologyπ (m + 2)
        ≫ (S.R₃.fixedPointsHomologyCokerIso m).hom := by
    rw [hπcomp₃, ← Category.assoc]
    congr 1
    have : Mono (F.map (kernel.ι (S.R₃.Y.d (m + 2) (m + 3)))) := F.map_mono _
    apply (cancel_mono (F.map (kernel.ι (S.R₃.Y.d (m + 2) (m + 3))))).1
    simp only [Category.assoc, hinv₃]
    rw [kernel.lift_ι, HomologicalComplex.liftCycles_i, ← hι₃]
  -- conjugation of `δ_coker` with `δ_fp` through the row isos
  have hconj : (S.R₃.fixedPointsHomologyCokerIso m).hom ≫ S.δ_coker m
      = S.fixedPointsShortComplex_shortExact.δ (m + 2) (m + 3) rfl
        ≫ (S.R₁.fixedPointsHomologyCokerIso (m + 1)).hom := by
    let lib := HomologicalComplex.HomologySequence.snakeInput
        S.fixedPointsShortComplex_shortExact (m + 2) (m + 3) rfl
    let hmor : lib ⟶ S.cokerSnakeInput m :=
      { f₀ := (S.cokerHomologyRowIso m).hom
        f₁ := 𝟙 _
        f₂ := 𝟙 _
        f₃ := (S.cokerHomologyRowIso (m + 1)).hom
        comm₀₁ := by
          have hv : (S.cokerSnakeInput m).v₀₁
              = (S.cokerHomologyRowIso m).inv ≫ lib.v₀₁ := rfl
          rw [hv]; simp
        comm₁₂ := by
          have hv : (S.cokerSnakeInput m).v₁₂ = lib.v₁₂ := rfl
          rw [hv]; simp
        comm₂₃ := by
          have hv : (S.cokerSnakeInput m).v₂₃
              = lib.v₂₃ ≫ (S.cokerHomologyRowIso (m + 1)).hom := rfl
          rw [hv]; simp }
    have hnat := ShortComplex.SnakeInput.naturality_δ hmor
    exact hnat.symm
  -- chain-level snake `δ_eq` on the explicit pullback zig-zag `(snd ≫ ι₃, fst, h)`
  have hδeq := S.fixedPointsShortComplex_shortExact.δ_eq (m + 2) (m + 3) rfl (snd ≫ ι₃) hx₃
    fst hpc h (by
      change h ≫ F.map (S.f.f (m + 3)) = fst ≫ F.map (S.R₂.Y.d (m + 2) (m + 3))
      rw [hh, hq_def]) (m + 4) ((ComplexShape.up ℕ).next_eq' rfl)
  have hδeq2 : S.R₃.fixedPoints.liftCycles (snd ≫ ι₃) (m + 3)
          ((ComplexShape.up ℕ).next_eq' rfl) hx₃
        ≫ S.R₃.fixedPoints.homologyπ (m + 2)
          ≫ S.fixedPointsShortComplex_shortExact.δ (m + 2) (m + 3) rfl
      = S.R₁.fixedPoints.liftCycles h (m + 4) ((ComplexShape.up ℕ).next_eq' rfl) hcocyc
        ≫ S.R₁.fixedPoints.homologyπ (m + 3) := hδeq
  have hcoker : S.R₁.fixedPoints.homologyπ (m + 3)
        ≫ (S.R₁.fixedPointsHomologyCokerIso (m + 1)).hom
      = (kernel.lift (F.map (S.R₁.Y.d (m + 3) (m + 4)))
            (S.R₁.fixedPoints.iCycles (m + 3)) (S.R₁.fixedPoints.iCycles_d (m + 3) (m + 4))
          ≫ (PreservesKernel.iso F (S.R₁.Y.d (m + 3) (m + 4))).inv)
        ≫ cokernel.π (F.map (S.R₁.seamCorestriction (m + 1))) :=
    S.R₁.homologyπ_comp_fixedPointsHomologyCokerIso_hom (m + 1)
  -- assemble: cancel the epi `snd`
  apply (cancel_epi snd).1
  rw [hdesc, ← Category.assoc, hsndπ]
  simp only [Category.assoc]
  rw [hconj, reassoc_of% hδeq2, hcoker, hφ_def, htoSeam_def, hker_def,
    ← Category.assoc, ← Category.assoc]
  congr 2
  apply (cancel_mono (kernel.ι (F.map (S.R₁.Y.d (m + 3) (m + 4))))).1
  rw [Category.assoc, kernel.lift_ι, HomologicalComplex.liftCycles_i, kernel.lift_ι]


/-- **Stage-A δ-naturality for the interior forward snake.** The source epi
`groupCohomology.δ (interiorSeamShortComplex₃ m) 0 1 : H⁰(seam₃ (m+1)) ⟶ H¹(seam₃ m)`,
followed by the seam-SES connecting map `δ (seamShortComplex m) 1 2 :
H¹(seam₃ m) ⟶ H²(seam₁ m)`, anticommutes with the seam-SES connecting map
`δ (seamShortComplex (m+1)) 0 1 : H⁰(seam₃ (m+1)) ⟶ H¹(seam₁ (m+1))` followed by
the interior seam δ-iso `(interiorSeamδIso R₁ m 0).hom : H¹(seam₁ (m+1)) ≅
H²(seam₁ m)`.

This is the `n = 0` instance of the iterated-δ anticommutativity `les_δ_δ_anticomm`
applied to the `3×3` interior-seam diagram (rows the interior seam SESs
`interiorSeamShortComplex_shortExact R₁/R₂/R₃ m`; columns the seam SESs
`seamShortComplex_shortExact m`, `termwise_shortExact (m+1)`,
`seamShortComplex_shortExact (m+1)`), exactly as in `δ_interior_single_step`
but read at the low degree `0`.  It is the interior analog of the degree-1
`les_δ_one_stageA_seamδNaturality`.  The `R₁` interior row-δ at `1 2` is
definitionally `(interiorSeamδIso R₁ m 0).hom`. -/
-- blueprint.tex foundations:acyclic-resolution (interior δ-square: stage-A δ-naturality)
theorem interiorForwardSnakeStageA (m : ℕ) :
    groupCohomology.δ (S.R₃.interiorSeamShortComplex_shortExact m) 0 1 rfl
        ≫ groupCohomology.δ (S.seamShortComplex_shortExact m) 1 2 rfl
      = -(groupCohomology.δ (S.seamShortComplex_shortExact (m + 1)) 0 1 rfl
          ≫ (S.R₁.interiorSeamδIso m 0).hom) := by
  -- The inter-row morphisms of the 3×3 interior seam diagram (identical to
  -- `δ_interior_single_step` with `p := m`).
  let 𝒮f : S.R₁.interiorSeamShortComplex m ⟶ S.R₂.interiorSeamShortComplex m :=
    ShortComplex.homMk (S.seamMapF m) (S.f.f (m + 1)) (S.seamMapF (m + 1))
      (S.seamMapF_comp_kernelι m) (S.seamCorestriction_comp_seamMapF m).symm
  let 𝒮g : S.R₂.interiorSeamShortComplex m ⟶ S.R₃.interiorSeamShortComplex m :=
    ShortComplex.homMk (S.seamMapG m) (S.g.f (m + 1)) (S.seamMapG (m + 1))
      (S.seamMapG_comp_kernelι m) (S.seamCorestriction_comp_seamMapG m).symm
  have hzero : 𝒮f ≫ 𝒮g = 0 := by
    refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
    · exact S.seamMapF_comp_seamMapG m
    · change S.f.f (m + 1) ≫ S.g.f (m + 1) = 0
      rw [← HomologicalComplex.comp_f, S.fg]; simp
    · exact S.seamMapF_comp_seamMapG (m + 1)
  let 𝒮 : ShortComplex (ShortComplex (Rep k G)) := ShortComplex.mk 𝒮f 𝒮g hzero
  -- `les_δ_δ_anticomm` at the low index `0`.
  have key := les_δ_δ_anticomm 𝒮
    (S.R₁.interiorSeamShortComplex_shortExact m)
    (S.R₂.interiorSeamShortComplex_shortExact m)
    (S.R₃.interiorSeamShortComplex_shortExact m)
    (S.seamShortComplex_shortExact m)
    (S.termwise_shortExact (m + 1))
    (S.seamShortComplex_shortExact (m + 1))
    0
  -- The `R₁` interior row-δ at `1 2` is defeq to `(interiorSeamδIso R₁ m 0).hom`.
  exact key

/-- **Packaged residual-lifts helper at arbitrary seam level `n` (existential).**
Generic-level analog of `residualLifts` (which packages the `n = 0` case via the
concrete `y_L`/`y_R`/`x_L`/`x_R`/`coordWitness`).  For a pullback point
`p : seamZZPullback n` it asserts the existence of the four coordinated lifts
`yL, yR, xL, xR` and the coordination witness `c`, together with their defining
equations and the crux coboundary identity `xL + xR = d₀₁ (seam₁ n) c`.  This is
exactly the shape the interior crux glue consumes via `δ₀_apply` on both the
horizontal seam SES and the interior seam SES at level `n`.  The proof generalizes
the `n = 0` machinery (defs `y_L`…`coordWitness` and lemma
`x_L_add_x_R_eq_d₀₁_coordWitness`) to arbitrary `n`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: residual lifts, generic level n)
lemma residualLiftsAt (n : ℕ) (p : S.seamZZPullback n) :
    ∃ (yL : (S.seamShortComplex n).X₂) (yR : S.R₁.Y.X (n + 1))
      (xL : G → (S.seamShortComplex n).X₁)
      (xR : G → (S.R₁.interiorSeamShortComplex n).X₁)
      (c : S.R₁.seam n),
      (S.seamShortComplex n).g.hom yL = ((S.seamZZSnd n) p).1
      ∧ (S.R₁.seamCorestriction n).hom yR = ((S.seamZZToSeam n) p).1
      ∧ ⇑(S.seamShortComplex n).f.hom ∘ xL
          = groupCohomology.d₀₁ (S.seamShortComplex n).X₂ yL
      ∧ ⇑(S.R₁.interiorSeamShortComplex n).f.hom ∘ xR
          = groupCohomology.d₀₁ (S.R₁.interiorSeamShortComplex n).X₂ yR
      ∧ ∀ s, (@HAdd.hAdd (S.R₁.seam n) (S.R₁.seam n) (S.R₁.seam n) _
            (xL s) (xR s))
          = groupCohomology.d₀₁ (S.R₁.seam n) c s :=
  ⟨S.y_L n p, S.y_R n p, S.x_L n p, S.x_R n p, S.coordWitness n p,
    S.seamMapG_y_L n p, S.seamCorestriction_y_R n p, S.seamMapF_x_L n p,
    S.interiorSeamMapF_x_R n p, fun s => S.x_L_add_x_R_eq_d₀₁_coordWitness n p s⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Interior crux cokernel identification (degree `0 → 1`, group-cohomology
side).** The connecting map `δ (seamShortComplex (m+1)) 0 1 :
H⁰(seam₃ (m+1)) ⟶ H¹(seam₁ (m+1))` of the horizontal seam SES, transported
through the interior low-degree identification
`interiorH1CokerIso R₁ (m+1) : H¹(seam₁ (m+1)) ≅ coker(F seamCorestriction₁ (m+1))`,
agrees (up to sign) with the concrete section-free snake zig-zag `seamZigZag m`
precomposed with `H0Iso (seam₃ (m+1))`.  This is the irreducible snake-lemma
comparison between the LES connecting map of the horizontal seam SES and the
explicit pullback zig-zag `seamZigZag m`; it is the interior analog of the
degree-1 `seamδ_comp_interiorH1CokerIso_eq_seamZigZagOne`, and its proof (a
`δ_eq`-style computation on cocycle representatives matching the invariants-level
zig-zag of `seamZigZag m`) is deferred to its own task. -/
-- blueprint.tex foundations:acyclic-resolution (interior δ-square: crux cokernel identification)
lemma interiorSeamδ_comp_interiorH1CokerIso_eq_seamZigZag (m : ℕ) :
    groupCohomology.δ (S.seamShortComplex_shortExact (m + 1)) 0 1 rfl
        ≫ (S.R₁.interiorH1CokerIso (m + 1)).hom
      = -((groupCohomology.H0Iso (S.R₃.seam (m + 1))).hom ≫ S.seamZigZag m) := by
  let F := Rep.invariantsFunctor k G
  have hT1 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (m + 2)) (S.R₁.acyclic (m + 2) 0)
  have hT2 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (m + 3)) (S.R₁.acyclic (m + 3) 0)
  have hT3 := invariantsShortExact_of_h1_isZero
    (S.termwise_shortExact (m + 4)) (S.R₁.acyclic (m + 4) 0)
  have := hT1.mono_f
  have := hT2.mono_f
  have : Epi (F.map (S.g.f (m + 2))) := hT1.epi_g
  have : Mono (F.map (S.f.f (m + 2))) := hT1.mono_f
  have : Mono (F.map (S.f.f (m + 3))) := hT2.mono_f
  have : Mono (F.map (S.f.f (m + 4))) := hT3.mono_f
  set ι₃ : F.obj (S.R₃.seam (m + 1)) ⟶ F.obj (S.R₃.Y.X (m + 2)) :=
    F.map (kernel.ι (S.R₃.Y.d (m + 2) (m + 3))) with hι₃
  set P := pullback (F.map (S.g.f (m + 2))) ι₃ with hP
  set fst : P ⟶ F.obj (S.R₂.Y.X (m + 2)) := pullback.fst (F.map (S.g.f (m + 2))) ι₃ with hfst
  set snd : P ⟶ F.obj (S.R₃.seam (m + 1)) := pullback.snd (F.map (S.g.f (m + 2))) ι₃ with hsnd
  have hpc : fst ≫ F.map (S.g.f (m + 2)) = snd ≫ ι₃ := pullback.condition
  have : Epi snd := by rw [hsnd]; infer_instance
  set q : P ⟶ F.obj (S.R₂.Y.X (m + 3)) := fst ≫ F.map (S.R₂.Y.d (m + 2) (m + 3)) with hq_def
  have hq : q ≫ F.map (S.g.f (m + 3)) = 0 := by
    have hcomm : S.R₂.Y.d (m + 2) (m + 3) ≫ S.g.f (m + 3)
        = S.g.f (m + 2) ≫ S.R₃.Y.d (m + 2) (m + 3) := (S.g.comm (m + 2) (m + 3)).symm
    calc q ≫ F.map (S.g.f (m + 3))
        = fst ≫ (F.map (S.R₂.Y.d (m + 2) (m + 3)) ≫ F.map (S.g.f (m + 3))) := by
            rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d (m + 2) (m + 3) ≫ S.g.f (m + 3)) := by rw [← F.map_comp]
      _ = fst ≫ F.map (S.g.f (m + 2) ≫ S.R₃.Y.d (m + 2) (m + 3)) := by rw [hcomm]
      _ = (fst ≫ F.map (S.g.f (m + 2))) ≫ F.map (S.R₃.Y.d (m + 2) (m + 3)) := by
            rw [F.map_comp, Category.assoc]
      _ = (snd ≫ ι₃) ≫ F.map (S.R₃.Y.d (m + 2) (m + 3)) := by rw [hpc]
      _ = snd ≫ (F.map (kernel.ι (S.R₃.Y.d (m + 2) (m + 3)))
            ≫ F.map (S.R₃.Y.d (m + 2) (m + 3))) := by rw [hι₃, Category.assoc]
      _ = snd ≫ F.map (kernel.ι (S.R₃.Y.d (m + 2) (m + 3)) ≫ S.R₃.Y.d (m + 2) (m + 3)) := by
            rw [← F.map_comp]
      _ = snd ≫ F.map (0 : S.R₃.seam (m + 1) ⟶ S.R₃.Y.X (m + 3)) := by rw [kernel.condition]
      _ = 0 := by rw [F.map_zero, comp_zero]
  set h : P ⟶ F.obj (S.R₁.Y.X (m + 3)) := hT2.exact.lift q hq with hh_def
  have hh : h ≫ F.map (S.f.f (m + 3)) = q := hT2.exact.lift_f q hq
  have hcocyc : h ≫ F.map (S.R₁.Y.d (m + 3) (m + 4)) = 0 := by
    apply (cancel_mono (F.map (S.f.f (m + 4)))).1
    rw [zero_comp]
    calc (h ≫ F.map (S.R₁.Y.d (m + 3) (m + 4))) ≫ F.map (S.f.f (m + 4))
        = h ≫ F.map (S.R₁.Y.d (m + 3) (m + 4) ≫ S.f.f (m + 4)) := by
            rw [Category.assoc, ← F.map_comp]
      _ = h ≫ F.map (S.f.f (m + 3) ≫ S.R₂.Y.d (m + 3) (m + 4)) := by rw [S.f.comm (m + 3) (m + 4)]
      _ = (h ≫ F.map (S.f.f (m + 3))) ≫ F.map (S.R₂.Y.d (m + 3) (m + 4)) := by
            rw [F.map_comp, Category.assoc]
      _ = q ≫ F.map (S.R₂.Y.d (m + 3) (m + 4)) := by rw [hh]
      _ = fst ≫ (F.map (S.R₂.Y.d (m + 2) (m + 3)) ≫ F.map (S.R₂.Y.d (m + 3) (m + 4))) := by
            rw [hq_def, Category.assoc]
      _ = fst ≫ F.map (S.R₂.Y.d (m + 2) (m + 3) ≫ S.R₂.Y.d (m + 3) (m + 4)) := by rw [← F.map_comp]
      _ = fst ≫ F.map (0 : S.R₂.Y.X (m + 2) ⟶ S.R₂.Y.X (m + 4)) := by
            rw [HomologicalComplex.d_comp_d]
      _ = 0 := by rw [F.map_zero, comp_zero]
  set hker : P ⟶ kernel (F.map (S.R₁.Y.d (m + 3) (m + 4))) :=
    kernel.lift (F.map (S.R₁.Y.d (m + 3) (m + 4))) h hcocyc with hker_def
  set toSeam : P ⟶ F.obj (S.R₁.seam (m + 2)) :=
    hker ≫ (PreservesKernel.iso F (S.R₁.Y.d (m + 3) (m + 4))).inv with htoSeam_def
  have hinv : (PreservesKernel.iso F (S.R₁.Y.d (m + 3) (m + 4))).inv
        ≫ F.map (kernel.ι (S.R₁.Y.d (m + 3) (m + 4)))
      = kernel.ι (F.map (S.R₁.Y.d (m + 3) (m + 4))) := by
    rw [← kernelComparison_comp_ι (S.R₁.Y.d (m + 3) (m + 4)) F, ← PreservesKernel.iso_hom,
      Iso.inv_hom_id_assoc]
  have htoSeam_ι : toSeam ≫ F.map (kernel.ι (S.R₁.Y.d (m + 3) (m + 4))) = h := by
    rw [htoSeam_def, Category.assoc, hinv, hker_def, kernel.lift_ι]
  set φ : P ⟶ cokernel (F.map (S.R₁.seamCorestriction (m + 1))) :=
    toSeam ≫ cokernel.π (F.map (S.R₁.seamCorestriction (m + 1))) with hφ_def
  have hwcond : (kernel.ι snd ≫ fst) ≫ F.map (S.g.f (m + 2)) = 0 := by
    rw [Category.assoc, hpc, ← Category.assoc, kernel.condition, zero_comp]
  set w : kernel snd ⟶ F.obj (S.R₁.Y.X (m + 2)) := hT1.exact.lift (kernel.ι snd ≫ fst) hwcond
    with hw_def
  have hw : w ≫ F.map (S.f.f (m + 2)) = kernel.ι snd ≫ fst := hT1.exact.lift_f _ hwcond
  have hkey : kernel.ι snd ≫ toSeam = w ≫ F.map (S.R₁.seamCorestriction (m + 1)) := by
    have : Mono (F.map (kernel.ι (S.R₁.Y.d (m + 3) (m + 4)))) := F.map_mono _
    apply (cancel_mono (F.map (kernel.ι (S.R₁.Y.d (m + 3) (m + 4))))).1
    rw [Category.assoc, htoSeam_ι, Category.assoc, ← F.map_comp,
      show S.R₁.seamCorestriction (m + 1) ≫ kernel.ι (S.R₁.Y.d (m + 3) (m + 4))
        = S.R₁.Y.d (m + 2) (m + 3) from
        kernel.lift_ι _ _ _]
    apply (cancel_mono (F.map (S.f.f (m + 3)))).1
    calc (kernel.ι snd ≫ h) ≫ F.map (S.f.f (m + 3))
        = kernel.ι snd ≫ (h ≫ F.map (S.f.f (m + 3))) := by rw [Category.assoc]
      _ = kernel.ι snd ≫ q := by rw [hh]
      _ = (kernel.ι snd ≫ fst) ≫ F.map (S.R₂.Y.d (m + 2) (m + 3)) := by rw [hq_def, Category.assoc]
      _ = (w ≫ F.map (S.f.f (m + 2))) ≫ F.map (S.R₂.Y.d (m + 2) (m + 3)) := by rw [hw]
      _ = w ≫ F.map (S.f.f (m + 2) ≫ S.R₂.Y.d (m + 2) (m + 3)) := by
            rw [Category.assoc, ← F.map_comp]
      _ = w ≫ F.map (S.R₁.Y.d (m + 2) (m + 3) ≫ S.f.f (m + 3)) := by rw [S.f.comm (m + 2) (m + 3)]
      _ = (w ≫ F.map (S.R₁.Y.d (m + 2) (m + 3))) ≫ F.map (S.f.f (m + 3)) := by
            rw [F.map_comp, Category.assoc]
  have hkill : kernel.ι snd ≫ φ = 0 := by
    rw [hφ_def, ← Category.assoc, hkey, Category.assoc, cokernel.condition, comp_zero]
  have : Epi (kernelSequence snd).g := ‹Epi snd›
  -- the defining descent of `seamZigZag m`
  have hdesc : snd ≫ S.seamZigZag m = φ := by
    have h1 : S.seamZigZag m = (kernelSequence_exact snd).desc φ hkill := by
      with_unfolding_all rfl
    rw [h1]
    exact (kernelSequence_exact snd).g_desc φ hkill
  -- Target-side rewrite: the interior cokernel projection through `interiorH1CokerIso.inv`
  -- is `H0Iso(seam₁ 1).inv ≫ δ_interior` (landed helper).
  have hhelper : cokernel.π (F.map (S.R₁.seamCorestriction (m + 1)))
        ≫ (S.R₁.interiorH1CokerIso (m + 1)).inv
      = (groupCohomology.H0Iso (S.R₁.seam (m + 2))).inv
          ≫ groupCohomology.δ (S.R₁.interiorSeamShortComplex_shortExact (m + 1)) 0 1 rfl :=
    S.R₁.cokernelπ_comp_interiorH1CokerIso_inv (m + 1)
  -- Residual δ-vs-δ core (target coker iso eliminated, seamZigZag m descent discharged):
  -- both sides are connecting maps evaluated on the shared pullback data `snd`/`toSeam`.
  have hres : (snd ≫ (groupCohomology.H0Iso (S.R₃.seam (m + 1))).inv)
        ≫ groupCohomology.δ (S.seamShortComplex_shortExact (m + 1)) 0 1 rfl
      = -(toSeam ≫ (groupCohomology.H0Iso (S.R₁.seam (m + 2))).inv
          ≫ groupCohomology.δ (S.R₁.interiorSeamShortComplex_shortExact (m + 1)) 0 1 rfl) := by
    -- Element-level glue (interior analog of the degree-1 `hres`): evaluate both
    -- connecting maps on `p : P` via `δ₀_apply`, then compare the two resulting
    -- `H¹`-classes with `H1π_eq_iff`, whose coboundary obligation `xL + xR ∈ B¹`
    -- is exactly the `residualLiftsAt (m+1)` output.
    refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
    change groupCohomology.δ (S.seamShortComplex_shortExact (m + 1)) 0 1 rfl
          ((groupCohomology.H0Iso (S.R₃.seam (m + 1))).inv (snd p))
        = -(groupCohomology.δ (S.R₁.interiorSeamShortComplex_shortExact (m + 1)) 0 1 rfl
            ((groupCohomology.H0Iso (S.R₁.seam (m + 2))).inv (toSeam p)))
    obtain ⟨yL, yR, xL, xR, c, hgL, hcorR, hfL, hfR, hcob⟩ := S.residualLiftsAt (m + 1) p
    set cL : groupCohomology.cocycles₁ (S.R₁.seam (m + 1)) :=
      ⟨xL, groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁
        (S.seamShortComplex_shortExact (m + 1)) hfL⟩ with hcL
    set cR : groupCohomology.cocycles₁ (S.R₁.seam (m + 1)) :=
      ⟨xR, groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁
        (S.R₁.interiorSeamShortComplex_shortExact (m + 1)) hfR⟩ with hcR
    -- LHS connecting map via `δ₀_apply` on the seam SES.
    have eL : groupCohomology.δ (S.seamShortComplex_shortExact (m + 1)) 0 1 rfl
          ((groupCohomology.H0Iso (S.R₃.seam (m + 1))).inv (snd p))
        = groupCohomology.H1π (S.R₁.seam (m + 1)) cL :=
      groupCohomology.δ₀_apply (S.seamShortComplex_shortExact (m + 1)) (snd p) yL hgL
        xL hfL
    -- RHS connecting map via `δ₀_apply` on the interior seam SES (`groupCohomology.δ = δ`).
    have eR : groupCohomology.δ (S.R₁.interiorSeamShortComplex_shortExact (m + 1)) 0 1 rfl
          ((groupCohomology.H0Iso (S.R₁.seam (m + 2))).inv (toSeam p))
        = groupCohomology.H1π (S.R₁.seam (m + 1)) cR :=
      groupCohomology.δ₀_apply (S.R₁.interiorSeamShortComplex_shortExact (m + 1)) (toSeam p)
        yR hcorR xR hfR
    -- Fold the leading minus into the cocycle argument (`map_neg`), then reduce to
    -- a coboundary membership via `H1π_eq_iff`.
    have hR : -(groupCohomology.H1π (S.R₁.seam (m + 1)) cR)
        = groupCohomology.H1π (S.R₁.seam (m + 1)) (-cR) := by
      rw [map_neg]
    rw [eL, eR, hR, groupCohomology.H1π_eq_iff]
    -- Remaining goal: `xL + xR ∈ coboundaries₁ (seam₁ (m+1))`, witnessed by `c`.
    refine ⟨c, ?_⟩
    funext s
    simp only [Pi.sub_apply]
    rw [show cL s = xL s from rfl, show (-cR) s = -(xR s) from rfl,
      sub_neg_eq_add]
    exact (hcob s).symm
  rw [← Iso.eq_comp_inv (S.R₁.interiorH1CokerIso (m + 1)),
      ← cancel_epi (snd ≫ (groupCohomology.H0Iso (S.R₃.seam (m + 1))).inv), hres]
  simp only [Preadditive.neg_comp, Preadditive.comp_neg]
  congr 1
  symm
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hdesc,
      hφ_def, Category.assoc, hhelper]

set_option backward.isDefEq.respectTransparency false in
/-- **Forward interior snake identity.** The genuine snake / dimension-shift
computation on the group-cohomology side of the interior-H¹-cokernel factor
square, collapsed onto the `H⁰(seam₃ (m+1))` cokernel representative via the
source epi `groupCohomology.δ (interiorSeamShortComplex₃ m) 0 1`: the seam connecting map
`δ_seam m`, transported through the interior low-degree identification
`interiorH1CokerIso R₁ (m+1)`, equals the concrete section-free zig-zag
`seamZigZag m`.  This is the interior analog of the degree-1
`les_δ_one_comp_augSeamδIso_inv_interiorH1CokerIso`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-square: interior group-cohomology side)
theorem forwardInteriorSnakeIdentity (m : ℕ) :
    groupCohomology.δ (S.R₃.interiorSeamShortComplex_shortExact m) 0 1 rfl ≫ S.δ_seam m
        ≫ (S.R₁.interiorH1CokerIso (m + 1)).hom
      = (groupCohomology.H0Iso (S.R₃.seam (m + 1))).hom ≫ S.seamZigZag m := by
  simp only [δ_seam, Category.assoc]
  rw [reassoc_of% (S.interiorForwardSnakeStageA m)]
  simp only [Preadditive.neg_comp, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [S.interiorSeamδ_comp_interiorH1CokerIso_eq_seamZigZag m, neg_neg]

set_option backward.isDefEq.respectTransparency false in
/-- **Factor-naturality helper 2 (interior H¹ cokernel).** The seam connecting map
`δ_seam m`, followed by the low-degree cokernel identification
`interiorH1CokerIso R₁ (m+1) : H¹(seam₁ (m+1)) ≅ coker(F(seamCorestriction₁ (m+1)))`,
equals the identification `interiorH1CokerIso R₃ m` followed by the cokernel
connecting map `δ_coker m`.  This is the middle of the three pasted squares; it
lives on the invariants-cokernel side of the diagram. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: interiorH1Coker factor square)
theorem δ_naturality_succ_succ_interiorH1Coker (m : ℕ) :
    S.δ_seam m ≫ (S.R₁.interiorH1CokerIso (m + 1)).hom
      = (S.R₃.interiorH1CokerIso m).hom ≫ S.δ_coker m := by
  -- Cancel the source-side epi `groupCohomology.δ (interior seam SES of R₃) 0 1`
  -- (epi since `H¹(G, Y₃^{m+1}) = 0`), then expand `interiorH1CokerIso R₃ m` via
  -- `les_delta_comp_h1CokerIso_hom` and rewrite `cokernel.π ≫ δ_coker` to the
  -- concrete zig-zag `seamZigZag m` (`π_seamCorestriction_comp_δ_coker`).  The
  -- residual group-cohomology-side identity is `forwardInteriorSnakeIdentity`.
  have : Epi (groupCohomology.δ (S.R₃.interiorSeamShortComplex_shortExact m) 0 1 rfl) :=
    groupCohomology.epi_δ_of_isZero (S.R₃.interiorSeamShortComplex_shortExact m) 0
      (S.R₃.acyclic (m + 1) 0)
  refine (cancel_epi (groupCohomology.δ (S.R₃.interiorSeamShortComplex_shortExact m) 0 1 rfl)).1 ?_
  -- `les_delta_comp_h1CokerIso_hom` specialised to the interior seam SES of R₃
  -- (`interiorH1CokerIso R₃ m` is definitionally `h1CokerIso` of that SES).
  have hles : groupCohomology.δ (S.R₃.interiorSeamShortComplex_shortExact m) 0 1 rfl
        ≫ (S.R₃.interiorH1CokerIso m).hom
      = (groupCohomology.H0Iso (S.R₃.seam (m + 1))).hom
        ≫ cokernel.π ((Rep.invariantsFunctor k G).map (S.R₃.seamCorestriction m)) :=
    AcyclicResolution.les_delta_comp_h1CokerIso_hom
      (S.R₃.interiorSeamShortComplex_shortExact m) (S.R₃.acyclic (m + 1) 0)
  conv_rhs =>
    erw [reassoc_of% hles]
    erw [Category.assoc, S.π_seamCorestriction_comp_δ_coker m]
  exact S.forwardInteriorSnakeIdentity m

set_option backward.isDefEq.respectTransparency false in
/-- **Factor-naturality helper 3 (fixed-point cokernel).** The cokernel connecting
map `δ_coker m`, followed by the inverse identification
`(fixedPointsHomologyCokerIso R₁ (m+1)).symm : coker ≅ Hᵐ⁺³((Y•₁)ᴳ)`, equals the
inverse identification `(fixedPointsHomologyCokerIso R₃ m).symm` followed by the
fixed-point connecting map `δ_fp (m+2) (m+3)`.  This is the third of the three
pasted squares, matching `δ_coker` against `δ_fp`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality: fixedPointsCoker factor square)
theorem δ_naturality_succ_succ_fixedPointsCoker (m : ℕ) :
    S.δ_coker m ≫ (S.R₁.fixedPointsHomologyCokerIso (m + 1)).symm.hom
      = (S.R₃.fixedPointsHomologyCokerIso m).symm.hom ≫ S.δ_fp (m + 2) (m + 3) rfl := by
  -- The cokernel snake `cokerSnakeInput m` and the library snake `lib` share the
  -- middle rows `L₁`/`L₂` and only differ in their outer rows, which are related by
  -- the row isos `cokerHomologyRowIso`.  The map of snake inputs `f` (identity on
  -- the middle, `cokerHomologyRowIso.inv` on the outer rows) then gives the
  -- naturality square for `δ` via `ShortComplex.SnakeInput.naturality_δ`, and its
  -- outer components are exactly the `(fixedPointsHomologyCokerIso _).symm.hom` maps.
  let f : S.cokerSnakeInput m ⟶ HomologicalComplex.HomologySequence.snakeInput
      S.fixedPointsShortComplex_shortExact (m + 2) (m + 3) rfl :=
    { f₀ := (S.cokerHomologyRowIso m).inv
      f₁ := 𝟙 _
      f₂ := 𝟙 _
      f₃ := (S.cokerHomologyRowIso (m + 1)).inv
      comm₀₁ := by simp [cokerSnakeInput]
      comm₁₂ := by simp [cokerSnakeInput]
      comm₂₃ := by simp [cokerSnakeInput] }
  exact ShortComplex.SnakeInput.naturality_δ f

-- blueprint.tex foundations:acyclic-resolution (δ-naturality: degree m+2 branch)
/-- **Untwisted degree-`m+2` δ-square.** The naturality square against the *untwisted*
branch isos (the `signIso 1` twist stripped off both sides).  The public twisted
`δ_naturality_succ_succ` follows by pulling the two `(-1)` signs through and
cancelling (even parity `c(m+3)-c(m+2)=0`). -/
theorem δ_naturality_succ_succ_core (m : ℕ) :
    groupCohomology.δ S.hX (m + 2) (m + 3) rfl ≫ (S.R₁.dimShiftIso (m + 1) ≪≫
          S.R₁.interiorH1CokerIso (m + 1) ≪≫
          (S.R₁.fixedPointsHomologyCokerIso (m + 1)).symm).hom
      = (S.R₃.dimShiftIso m ≪≫ S.R₃.interiorH1CokerIso m ≪≫
          (S.R₃.fixedPointsHomologyCokerIso m).symm).hom ≫ S.δ_fp (m + 2) (m + 3) rfl := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% (S.δ_naturality_succ_succ_dimShift m),
    reassoc_of% (S.δ_naturality_succ_succ_interiorH1Coker m),
    S.δ_naturality_succ_succ_fixedPointsCoker m]

theorem δ_naturality_succ_succ (m : ℕ) :
    groupCohomology.δ S.hX (m + 2) (m + 3) rfl ≫ (acyclicResolutionCohomologyIso S.R₁ (m + 3)).hom
      = ((S.R₃.dimShiftIso m ≪≫ S.R₃.interiorH1CokerIso m ≪≫
          (S.R₃.fixedPointsHomologyCokerIso m).symm) ≪≫
          AcyclicResolution.signIso 1 (S.R₃.fixedPoints.homology (m + 2))).hom
          ≫ S.δ_fp (m + 2) (m + 3) rfl := by
  -- Both branch isos carry a `signIso 1` twist; even sign parity makes the two
  -- `(-1)`s cancel, reducing to the untwisted core `δ_naturality_succ_succ_core`.
  rw [show (acyclicResolutionCohomologyIso S.R₁ (m + 3))
      = (S.R₁.dimShiftIso (m + 1) ≪≫ S.R₁.interiorH1CokerIso (m + 1) ≪≫
          (S.R₁.fixedPointsHomologyCokerIso (m + 1)).symm) ≪≫
          AcyclicResolution.signIso 1 (S.R₁.fixedPoints.homology (m + 3)) from rfl]
  simp only [AcyclicResolution.trans_signIso_one_hom, Preadditive.comp_neg,
    Preadditive.neg_comp]
  rw [neg_inj]
  exact S.δ_naturality_succ_succ_core m

/-- **δ-naturality of the acyclic-resolution isomorphism.** For a short exact
sequence of coefficients `0 → X₁ → X₂ → X₃ → 0` (with `hX := S.hX`) equipped with a
compatible short exact sequence of acyclic resolutions, the isomorphisms
`acyclicResolutionCohomologyIso` intertwine the group-cohomology connecting map
`groupCohomology.δ` with the fixed-point connecting map `δ_fp`:
```
Hⁿ(G, X₃) --groupCohomology.δ--> Hⁿ⁺¹(G, X₁)
   |                      |
(iso R₃ n)           (iso R₁ (n+1))
   v                      v
Hⁿ((Y•₃)ᴳ) --δ_fp--> Hⁿ⁺¹((Y•₁)ᴳ)
```
commutes for every `n`. The proof is assembled by cases on `n` from the three
per-case helper lemmas above (`δ_naturality_zero`, `δ_naturality_one`,
`δ_naturality_succ_succ`), mirroring the case split defining
`acyclicResolutionCohomologyIso`. -/
-- blueprint.tex foundations:acyclic-resolution (δ-naturality of the resolution iso)
theorem δ_naturality (n : ℕ) :
    groupCohomology.δ S.hX n (n + 1) rfl ≫ (acyclicResolutionCohomologyIso S.R₁ (n + 1)).hom
      = (acyclicResolutionCohomologyIso S.R₃ n).hom ≫ S.δ_fp n (n + 1) rfl := by
  -- Case split on `n` mirroring the branches defining `acyclicResolutionCohomologyIso`,
  -- discharging each branch with its per-case helper lemma. In each branch
  -- `acyclicResolutionCohomologyIso S.R₃ n` reduces definitionally to the concrete
  -- source-iso chain written out in the corresponding helper.
  match n with
  | 0 => exact S.δ_naturality_zero
  | 1 => exact S.δ_naturality_one
  | (m + 2) => exact S.δ_naturality_succ_succ m

end AcyclicResolutionSES

/-!
## The finite-`G` complete-resolution / Tate variant

For a **finite** group `G`, `foundations:acyclic-resolution` has a doubly infinite
variant computing Tate cohomology `Ĥⁿ(G, A)` for *all* `n ∈ ℤ`.

A *complete acyclic resolution* of `A` is a doubly infinite exact complex
```
⋯ → Y⁻¹ → Y⁰ → Y¹ → ⋯
```
of `G`-modules with `Ĥⁿ(G, Yᵐ) = 0` for all `n ∈ ℤ` and all `m`
(**fixed-`G` Tate-acyclicity**), glued at the seam by the norm exactly as in the
complete standard resolution `X•(G, ℤ)` of `foundations:tate-def` (whose seam map
`∂₀ : X₀ → X₋₁` is the norm `σ₀ ↦ ∑_τ τ`), with `A = im(Y⁻¹ → Y⁰)`.

**Remark (blueprint).** Fixed-`G` Tate-acyclicity — `Ĥⁿ(G, Yᵐ) = 0` for the *one*
fixed group `G` — is strictly weaker than *cohomological triviality* of `Yᵐ`
(vanishing of `Ĥⁿ(H, Yᵐ)` for **all** subgroups `H ≤ G`). Only the former is
hypothesised here: the doubly infinite complex is required to be `G`-Tate-acyclic
in each term, nothing more.
-/

variable [Finite G]

/-- A **complete acyclic resolution** of a `G`-module `A` for finite `G`: the datum
of a doubly infinite exact complex `⋯ → Y⁻¹ → Y⁰ → Y¹ → ⋯` of `G`-modules, each
term `Ĥⁿ(G, Yᵐ)`-acyclic (fixed-`G` Tate-acyclicity), together with an
identification of `A` with `im(Y⁻¹ → Y⁰) = ker(Y⁰ → Y¹)`.

This is the doubly infinite, Tate analogue of `AcyclicResolution`; per the
faithfulness policy it is an honest structure, not a `True`-valued placeholder.

Fields:
* `Y` — the doubly infinite complex `⋯ → Y⁻¹ → Y⁰ → Y¹ → ⋯` (`ℤ`-graded).
* `exact` — the complex `Y` is exact at **every** degree `n ∈ ℤ` (doubly infinite
  exactness; the seam at degree `0` is the norm gluing of `foundations:tate-def`).
* `aug` — the map `A → Y⁰` realising `A` inside `Y⁰`.
* `aug_comp` — the composite `A → Y⁰ → Y¹` vanishes.
* `aug_mono` — `A → Y⁰` is a monomorphism.
* `aug_exact` — `A → Y⁰ → Y¹` is exact, i.e. `A ≅ ker(Y⁰ → Y¹)`; combined with
  exactness of `Y` at `0` this identifies `A = im(Y⁻¹ → Y⁰)`.
* `acyclic` — each term `Yᵐ` is fixed-`G` Tate-acyclic: `Ĥⁿ(G, Yᵐ) = 0` for all
  `n ∈ ℤ`. -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` complete variant)
structure CompleteAcyclicResolution (A : Rep k G) where
  /-- The doubly infinite cochain complex `⋯ → Y⁻¹ → Y⁰ → Y¹ → ⋯`. -/
  Y : CochainComplex (Rep k G) ℤ
  /-- The complex `Y` is exact at every degree `n ∈ ℤ`. -/
  exact : ∀ n : ℤ, Y.ExactAt n
  /-- The map `A → Y⁰` realising `A` inside the complex. -/
  aug : A ⟶ Y.X 0
  /-- The composite `A → Y⁰ → Y¹` vanishes. -/
  aug_comp : aug ≫ Y.d 0 1 = 0
  /-- The map `A → Y⁰` is a monomorphism. -/
  aug_mono : Mono aug
  /-- Exactness of `A → Y⁰ → Y¹`, i.e. `A ≅ ker(Y⁰ → Y¹) = im(Y⁻¹ → Y⁰)`. -/
  aug_exact : (ShortComplex.mk aug (Y.d 0 1) aug_comp).Exact
  /-- Each term `Yᵐ` is fixed-`G` Tate-acyclic: `Ĥⁿ(G, Yᵐ) = 0` for all `n ∈ ℤ`. -/
  acyclic : ∀ (m n : ℤ), IsZero (tateCohomology (Y.X m) n)

namespace CompleteAcyclicResolution

variable {A : Rep k G} (R : CompleteAcyclicResolution A)

/-- The doubly infinite complex of `G`-invariants `(Y•)ᴳ` of a complete acyclic
resolution, obtained by applying the (additive) invariants functor termwise. Its
`n`-th cohomology is the right-hand side `Hⁿ((Y•)ᴳ)` of the finite-`G` variant of
`foundations:acyclic-resolution`. -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): `(Y•)ᴳ`
noncomputable def fixedPoints : CochainComplex (ModuleCat k) ℤ :=
  ((Rep.invariantsFunctor k G).mapHomologicalComplex (ComplexShape.up ℤ)).obj R.Y

/-!
### Kernel (cycle) objects and seam short exact sequences

The two-sided dimension-shift proof of the finite-`G` variant of
`foundations:acyclic-resolution` (blueprint.tex,
`\label{foundations:acyclic-resolution}`) breaks the doubly infinite exact complex
`⋯ → Yᵐ⁻¹ → Yᵐ → Yᵐ⁺¹ → ⋯` into the seam short exact sequences
```
0 → Kᵐ → Yᵐ → Kᵐ⁺¹ → 0
```
where the *kernel object* `Kᵐ = ker(dᵐ : Yᵐ → Yᵐ⁺¹) = im(dᵐ⁻¹)` is the module of
cocycles in degree `m`. By exactness of `Y` at every degree the outgoing map
`Yᵐ → Kᵐ⁺¹` is epi and the sequence is short exact; the seam at degree `0` is the
norm gluing of `foundations:tate-def`, and `K⁰ = ker(Y⁰ → Y¹) ≅ A` via the
augmentation.
-/

/-- The kernel/cycle object `Kᵐ = ker(dᵐ : Yᵐ → Yᵐ⁺¹)` of a complete acyclic
resolution, i.e. the cocycles of `Y` in degree `m`. By exactness of `Y` this also
equals `im(dᵐ⁻¹ : Yᵐ⁻¹ → Yᵐ)`. -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): cycle object Kᵐ
@[reducible] noncomputable def kernelObj (m : ℤ) : Rep k G := kernel (R.Y.d m (m + 1))

/-- The corestriction `Yᵐ ⟶ Kᵐ⁺¹ = ker(dᵐ⁺¹)` of the differential
`dᵐ : Yᵐ → Yᵐ⁺¹`, landing in the kernel object `kernelObj (m + 1)` because
`dᵐ ≫ dᵐ⁺¹ = 0`. -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): seam corestriction
noncomputable def seamCorestriction (m : ℤ) : R.Y.X m ⟶ R.kernelObj (m + 1) :=
  kernel.lift (R.Y.d (m + 1) (m + 1 + 1)) (R.Y.d m (m + 1))
    (R.Y.d_comp_d m (m + 1) (m + 1 + 1))

@[simp]
lemma seamCorestriction_ι (m : ℤ) :
    R.seamCorestriction m ≫ kernel.ι (R.Y.d (m + 1) (m + 1 + 1)) = R.Y.d m (m + 1) :=
  kernel.lift_ι _ _ _

/-- The **seam short complex** `0 → Kᵐ → Yᵐ → Kᵐ⁺¹ → 0`, built from the inclusion
`Kᵐ = ker(dᵐ) ↪ Yᵐ` and the corestriction `Yᵐ ⟶ Kᵐ⁺¹` of `dᵐ`. -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): seam SES
noncomputable def seamSES (m : ℤ) : ShortComplex (Rep k G) :=
  ShortComplex.mk (kernel.ι (R.Y.d m (m + 1))) (R.seamCorestriction m) (by
    rw [← cancel_mono (kernel.ι (R.Y.d (m + 1) (m + 1 + 1))), zero_comp,
      Category.assoc, seamCorestriction_ι]
    simp [kernel.condition])

set_option backward.isDefEq.respectTransparency false in
/-- The seam sequence `0 → Kᵐ → Yᵐ → Kᵐ⁺¹ → 0` is short exact for every `m : ℤ`:
`Kᵐ ↪ Yᵐ` is a mono (it is `kernel.ι`), `Yᵐ ↠ Kᵐ⁺¹` is epi (exactness of `Y` at
`m + 1`), and the sequence is exact in the middle (`Kᵐ` is the kernel of the
corestriction). -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): seam SES exact
lemma seamSES_shortExact (m : ℤ) : (R.seamSES m).ShortExact where
  exact := by
    have : Mono (R.seamSES m).f := by dsimp [seamSES]; infer_instance
    refine ShortComplex.exact_of_f_is_kernel _ ?_
    refine KernelFork.IsLimit.ofι' _ (R.seamSES m).zero
      (fun {A} k hk => ⟨kernel.lift (R.Y.d m (m + 1)) k ?_, kernel.lift_ι _ _ _⟩)
    have h : k ≫ (R.seamSES m).g ≫ kernel.ι (R.Y.d (m + 1) (m + 1 + 1)) = 0 := by
      rw [← Category.assoc, hk, zero_comp]
    simpa [seamSES] using h
  mono_f := by
    dsimp [seamSES]
    infer_instance
  epi_g := by
    have hS : (R.Y.sc' m (m + 1) (m + 1 + 1)).Exact :=
      (R.Y.exactAt_iff' m (m + 1) (m + 1 + 1) (by simp) (by simp)).mp (R.exact (m + 1))
    exact hS.epi_kernelLift

/-- The identification `K⁰ = ker(Y⁰ → Y¹) ≅ A` at the seam, coming from the
augmentation: `aug : A ⟶ Y⁰` is a mono with `A → Y⁰ → Y¹` exact (`aug_exact`), so
`aug` is a kernel of `Y⁰ → Y¹`, hence uniquely isomorphic to `K⁰ = ker(Y⁰ → Y¹)`.
-/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): K⁰ ≅ A
noncomputable def kernelZeroIso : R.kernelObj 0 ≅ A :=
  haveI := R.aug_mono
  IsLimit.conePointUniqueUpToIso (kernelIsKernel (R.Y.d 0 1)) R.aug_exact.fIsKernel

/-- The single-step **dimension-shift isomorphism**
`Ĥⁿ(G, Kᵐ⁺¹) ≅ Ĥⁿ⁺¹(G, Kᵐ)`, realised by the Tate connecting map
`TateCohomology.δ (R.seamSES_shortExact m) n` of the seam short exact sequence
`0 → Kᵐ → Yᵐ → Kᵐ⁺¹ → 0`.

The connecting map is an isomorphism because the two neighbouring terms of the
Tate long exact sequence, `Ĥⁿ(G, Yᵐ)` and `Ĥⁿ⁺¹(G, Yᵐ)`, both vanish (fixed-`G`
Tate-acyclicity `R.acyclic`): exactness at `Ĥⁿ(G, Kᵐ⁺¹)` (`TateCohomology.exact₃`) with
`Ĥⁿ(G, Yᵐ) = 0` forces `TateCohomology.δ` to be **mono**, and exactness at `Ĥⁿ⁺¹(G, Kᵐ)`
(`TateCohomology.exact₁`) with `Ĥⁿ⁺¹(G, Yᵐ) = 0` forces `TateCohomology.δ` to be **epi**; in the
abelian (hence balanced) category `ModuleCat k` a mono-epi is an isomorphism.

This is the two-sided (`n : ℤ` arbitrary) dimension shift underlying the finite-`G`
variant of `foundations:acyclic-resolution`. -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): dimension shift
noncomputable def shiftIso (m n : ℤ) :
    tateCohomology (R.kernelObj (m + 1)) n ≅ tateCohomology (R.kernelObj m) (n + 1) := by
  haveI hmono : Mono (TateCohomology.δ (R.seamSES_shortExact m) n) := by
    refine (TateCohomology.exact₃ (R.seamSES_shortExact m) n).mono_g ?_
    exact (R.acyclic m n).eq_zero_of_src _
  haveI hepi : Epi (TateCohomology.δ (R.seamSES_shortExact m) n) := by
    refine (TateCohomology.exact₁ (R.seamSES_shortExact m) n).epi_f ?_
    exact (R.acyclic m (n + 1)).eq_zero_of_tgt _
  exact @asIso _ _ _ _ (TateCohomology.δ (R.seamSES_shortExact m) n)
    (isIso_of_mono_of_epi (TateCohomology.δ (R.seamSES_shortExact m) n))

/-- `Rep.invariantsFunctor k G` is a right adjoint (`Rep.invariantsAdjunction`,
`(invariantsFunctor k G).IsRightAdjoint`), hence preserves finite limits (in
particular kernels). -/
noncomputable instance :
    Limits.PreservesFiniteLimits (Rep.invariantsFunctor k G) :=
  (Rep.invariantsAdjunction k G).rightAdjoint_preservesLimits.preservesFiniteLimits.{0,0} _

/-- **Cocycle reduction (finite-`G` variant of `foundations:acyclic-resolution`).**
For each seam index `m : ℤ`, the degree-`(m+1)` cohomology of the invariants
complex `(Y•)ᴳ` is the cokernel of the invariants of the seam corestriction
`F(seamCorestriction m) : F Yᵐ → F Kᵐ⁺¹`.

The left-exact invariants functor `F = Rep.invariantsFunctor k G` (a right adjoint,
hence `PreservesFiniteLimits`/preserves kernels) identifies the degree-`(m+1)`
cocycles `ker(F dᵐ⁺¹)` with `F Kᵐ⁺¹ = F(ker dᵐ⁺¹)` via `PreservesKernel.iso`;
the incoming differential `F dᵐ` factors through this kernel as
`F(seamCorestriction m)`, so `Hᵐ⁺¹ = cocycles / im` is the stated cokernel.
Indexed with the seam variable `m` so that the kernel object `Kᵐ⁺¹` is
defeq to the kernel `ker(F dᵐ⁺¹)` occurring in the short-complex homology. -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): cocycle reduction
private noncomputable def fixedPointsHomologyIsoCokernelAux (m : ℤ) :
    R.fixedPoints.homology (m + 1) ≅
      cokernel ((Rep.invariantsFunctor k G).map (R.seamCorestriction m)) := by
  -- Present the degree-`(m+1)` short complex with reducible `F`-image differentials
  -- (defeq to `R.fixedPoints.sc' m (m+1) (m+1+1)`), so all subsequent kernel/cokernel
  -- manipulations stay type-correct without unfolding `mapHomologicalComplex`.
  let T : ShortComplex (ModuleCat k) := ShortComplex.mk
    ((Rep.invariantsFunctor k G).map (R.Y.d m (m + 1)))
    ((Rep.invariantsFunctor k G).map (R.Y.d (m + 1) (m + 1 + 1)))
    (by rw [← Functor.map_comp, HomologicalComplex.d_comp_d, Functor.map_zero])
  refine (R.fixedPoints.homologyIsoSc' m (m + 1) (m + 1 + 1)
      ((ComplexShape.up ℤ).prev_eq' (by simp : (ComplexShape.up ℤ).Rel m (m + 1)))
      ((ComplexShape.up ℤ).next_eq'
        (by simp : (ComplexShape.up ℤ).Rel (m + 1) (m + 1 + 1)))) ≪≫
    T.homologyIsoCokernelLift ≪≫
    cokernel.mapIso _ ((Rep.invariantsFunctor k G).map (R.seamCorestriction m)) (Iso.refl _)
      (PreservesKernel.iso (Rep.invariantsFunctor k G)
        (R.Y.d (m + 1) (m + 1 + 1))).symm ?_
  -- The commuting square identifying `kernel.lift T.g T.f _` (through the
  -- preserves-kernel iso) with `F(seamCorestriction m)`.
  rw [Iso.symm_hom, Iso.refl_hom, Category.id_comp, Iso.comp_inv_eq]
  refine (cancel_mono (kernel.ι T.g)).1 ?_
  rw [kernel.lift_ι, Category.assoc, PreservesKernel.iso_hom]
  change (Rep.invariantsFunctor k G).map (R.Y.d m (m + 1)) =
      (Rep.invariantsFunctor k G).map (R.seamCorestriction m) ≫
        kernelComparison (R.Y.d (m + 1) (m + 1 + 1)) (Rep.invariantsFunctor k G) ≫
          kernel.ι ((Rep.invariantsFunctor k G).map (R.Y.d (m + 1) (m + 1 + 1)))
  rw [kernelComparison_comp_ι, ← Functor.map_comp, seamCorestriction_ι]

/-- **Cocycle reduction, degree `n`.** Reindexing
`fixedPointsHomologyIsoCokernelAux` at `m = n - 1`: for each `n : ℤ`,
`Hⁿ((Y•)ᴳ) ≅ cokernel (F(seamCorestriction (n-1)))`. -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): cocycle reduction (degree n)
noncomputable def fixedPointsHomologyIsoCokernel (n : ℤ) :
    R.fixedPoints.homology n ≅
      cokernel ((Rep.invariantsFunctor k G).map (R.seamCorestriction (n - 1))) :=
  eqToIso (congrArg (fun i => R.fixedPoints.homology i) (show n = (n - 1) + 1 by ring)) ≪≫
    R.fixedPointsHomologyIsoCokernelAux (n - 1)

/-- **Cokernels depend only on the image subobject.** If two morphisms into a
common target have equal image subobjects, their cokernels are canonically
isomorphic. (Used to glue the two cokernel presentations of the norm quotient.) -/
noncomputable def cokernelIsoOfImageSubobjectEq
    {C : Type*} [Category C] [Abelian C] {X₁ X₂ Y : C}
    (f : X₁ ⟶ Y) (g : X₂ ⟶ Y) (h : imageSubobject f = imageSubobject g) :
    cokernel f ≅ cokernel g := by
  let arrowIso : (imageSubobject f : C) ≅ (imageSubobject g : C) :=
    { hom := Subobject.ofLE _ _ h.le
      inv := Subobject.ofLE _ _ h.ge
      hom_inv_id := by rw [Subobject.ofLE_comp_ofLE, Subobject.ofLE_refl]
      inv_hom_id := by rw [Subobject.ofLE_comp_ofLE, Subobject.ofLE_refl] }
  haveI : IsIso arrowIso.hom := arrowIso.isIso_hom
  exact cokernelIsoOfEq (imageSubobject_arrow_comp f).symm ≪≫
    cokernelEpiComp (factorThruImageSubobject f) (imageSubobject f).arrow ≪≫
    cokernelIsoOfEq (Subobject.ofLE_arrow h.le).symm ≪≫
    cokernelEpiComp arrowIso.hom (imageSubobject g).arrow ≪≫
    (cokernelEpiComp (factorThruImageSubobject g) (imageSubobject g).arrow).symm ≪≫
    cokernelIsoOfEq (imageSubobject_arrow_comp g)

/-- **Image-equality crux of the norm gluing** (general index form). Working in the
invariants `F Kᵐ⁺¹ = (Rep.invariantsFunctor k G).obj Kᵐ⁺¹`, the image of the
invariants of the seam corestriction `F(g) : F Yᵐ → F Kᵐ⁺¹` coincides with the
norm submodule `N_G·Kᵐ⁺¹ = im(N_G : (Kᵐ⁺¹)_G → (Kᵐ⁺¹)ᴳ)`, transported to `F Kᵐ⁺¹`
along `groupCohomology.H0Iso`.

Proof. Both inclusions come from naturality of the norm
`normCoinvariantsToInvariants` (a natural transformation
`coinvariantsFunctor ⟶ invariantsFunctor`): with `g := seamCorestriction m`,
`(coinvariantsFunctor).map g ≫ N_{Kᵐ⁺¹} = N_{Yᵐ} ≫ (invariantsFunctor).map g`.
The seam corestriction `g` is epi (seam SES), so `(coinvariantsFunctor).map g` is
epi (left adjoint); and fixed-`G` Tate-acyclicity `Ĥ⁰(Yᵐ) = 0` (`R.acyclic m 0`)
forces `N_{Yᵐ}` epi (its cokernel is `Ĥ⁰(Yᵐ)`). Cancelling these epis against the
naturality square yields both `im F(g) ≤ N_G·Kᵐ⁺¹` and `N_G·Kᵐ⁺¹ ≤ im F(g)`. -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G`): norm gluing image crux
theorem imageSubobject_map_seamCorestriction_eq_norm' (m : ℤ) :
    imageSubobject ((Rep.invariantsFunctor k G).map (R.seamCorestriction m))
      = imageSubobject (tateH0Norm (R.kernelObj (m + 1)) ≫
          (groupCohomology.H0Iso (R.kernelObj (m + 1))).hom) := by
  set Kn := R.kernelObj (m + 1) with hKn
  set Ym := R.Y.X m with hYm
  have hg_epi : Epi (R.seamCorestriction m) := (R.seamSES_shortExact m).epi_g
  set g := R.seamCorestriction m with hg
  set Fg := (Rep.invariantsFunctor k G).map g with hFg
  set coinvg := (Rep.coinvariantsFunctor k G).map g with hcoinvg
  have : Epi coinvg := by rw [hcoinvg]; infer_instance
  -- Norm naturality square.
  have star : coinvg ≫ normCoinvariantsToInvariants Kn
      = normCoinvariantsToInvariants Ym ≫ Fg := by
    have h := normCoinvariantsToInvariants_naturality (A := Ym) (B := Kn) g
    rw [← hcoinvg, ← hFg] at h
    exact h
  -- `N_{Yᵐ}` is epi: its cokernel is `Ĥ⁰(Yᵐ) = 0`.
  have hNormYm_epi : Epi (normCoinvariantsToInvariants Ym) := by
    have hz : IsZero (cokernel (tateH0Norm Ym)) :=
      (R.acyclic m 0).of_iso (tateCohomologyIsoNormQuotient Ym).symm
    have : Epi (tateH0Norm Ym) := Preadditive.epi_of_isZero_cokernel _ hz
    have hrw : normCoinvariantsToInvariants Ym
        = (groupHomology.H0Iso Ym).inv ≫ tateH0Norm Ym ≫ (groupCohomology.H0Iso Ym).hom := by
      simp only [tateH0Norm, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
        Category.comp_id]
    rw [hrw]; infer_instance
  -- Rewrite the transported Tate norm as the concrete norm precomposed by an iso.
  have hN : tateH0Norm Kn ≫ (groupCohomology.H0Iso Kn).hom
      = (groupHomology.H0Iso Kn).hom ≫ normCoinvariantsToInvariants Kn := by
    simp only [tateH0Norm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- Core equality against the concrete norm image, then transport back to the
  -- transported Tate norm via `hN` and precomposition by the iso `H0Iso.hom`.
  -- Local image criterion (in the fixed category `ModuleCat.{u} k`): a morphism's
  -- image lies below another's as soon as it dies in the latter's cokernel.
  have himg : ∀ {Yb Zb : ModuleCat k} (fb : Yb ⟶ (Rep.invariantsFunctor k G).obj Kn)
      (gb : Zb ⟶ (Rep.invariantsFunctor k G).obj Kn),
      fb ≫ cokernel.π gb = 0 → imageSubobject fb ≤ imageSubobject gb := by
    intro Yb Zb fb gb hfb
    have hex : imageSubobject gb = kernelSubobject (cokernel.π gb) :=
      (ShortComplex.exact_iff_image_eq_kernel
        (S := ShortComplex.cokernelSequence gb)).mp (ShortComplex.cokernelSequence_exact gb)
    rw [hex]
    exact imageSubobject_le fb (factorThruKernelSubobject _ fb hfb)
      (factorThruKernelSubobject_comp_arrow _ fb hfb)
  -- Precomposing by an epi does not change the image subobject (abelian).
  have himgepi : ∀ {W1 W2 : ModuleCat k} (e : W1 ⟶ W2) [Epi e]
      (fb : W2 ⟶ (Rep.invariantsFunctor k G).obj Kn),
      imageSubobject (e ≫ fb) = imageSubobject fb := by
    intro W1 W2 e he fb
    refine le_antisymm (imageSubobject_comp_le e fb) (himg fb (e ≫ fb) ?_)
    have hz : e ≫ fb ≫ cokernel.π (e ≫ fb) = 0 := by
      rw [← Category.assoc, cokernel.condition]
    exact (cancel_epi e).mp (by rw [comp_zero]; exact hz)
  -- Both `N_{Yᵐ}` and `(coinvariantsFunctor).map g` are epi, so the naturality
  -- square `star` transports the image of `Fg` onto the norm image.
  have key : imageSubobject Fg
      = imageSubobject (normCoinvariantsToInvariants Kn) :=
    calc imageSubobject Fg
        = imageSubobject (normCoinvariantsToInvariants Ym ≫ Fg) :=
          (himgepi (normCoinvariantsToInvariants Ym) Fg).symm
      _ = imageSubobject (coinvg ≫ normCoinvariantsToInvariants Kn) :=
          congrArg (fun f => imageSubobject f) star.symm
      _ = imageSubobject (normCoinvariantsToInvariants Kn) :=
          himgepi coinvg (normCoinvariantsToInvariants Kn)
  calc imageSubobject Fg
      = imageSubobject (normCoinvariantsToInvariants Kn) := key
    _ = imageSubobject ((groupHomology.H0Iso Kn).hom ≫ normCoinvariantsToInvariants Kn) :=
        (imageSubobject_iso_comp _ _).symm
    _ = imageSubobject (tateH0Norm Kn ≫ (groupCohomology.H0Iso Kn).hom) :=
        congrArg (fun f => imageSubobject f) hN.symm

/-- **Image-equality crux of the norm gluing** (blueprint index form). For `n : ℤ`,
in `F Kⁿ = (Rep.invariantsFunctor k G).obj Kⁿ`, the image of the invariants of the
seam corestriction `Yⁿ⁻¹ → Kⁿ` equals the norm submodule
`N_G·Kⁿ = im(tateH0Norm (Kⁿ))`, transported to `F Kⁿ` along
`groupCohomology.H0Iso`.

The cycle object is written `R.kernelObj (n - 1 + 1)` — this **is** `Kⁿ`, the
codomain of `seamCorestriction (n - 1)` (equal via `n - 1 + 1 = n`, though not
`rfl`-defeq in `ℤ`). The literal-`R.kernelObj n` phrasing plus its `eqToHom`
bookkeeping is deferred to the cokernel assembly `foundations-8-2-1-3-1-2-2`;
this is the deep content deferred by `fixedPointsHomologyIsoNorm`. -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G`): norm gluing image crux
theorem imageSubobject_map_seamCorestriction_eq_norm (n : ℤ) :
    imageSubobject ((Rep.invariantsFunctor k G).map (R.seamCorestriction (n - 1)))
      = imageSubobject (tateH0Norm (R.kernelObj (n - 1 + 1)) ≫
          (groupCohomology.H0Iso (R.kernelObj (n - 1 + 1))).hom) :=
  R.imageSubobject_map_seamCorestriction_eq_norm' (n - 1)

/-- **Norm gluing** (crux of the finite-`G` variant of
`foundations:acyclic-resolution`, blueprint.tex `\label{foundations:acyclic-resolution}`,
via the norm of `foundations:tate-def`). The cokernel of the `G`-invariants of the
seam corestriction `Yⁿ⁻¹ → Kⁿ` is the degree-`0` Tate group of the kernel object:
`coker(F(seamCorestriction (n-1))) ≅ Ĥ⁰(G, Kⁿ)`.

This matches the cokernel presentation of `Hⁿ((Y•)ᴳ)` produced by
`foundations-8-2-1-3-1-1` (cocycle reduction) and, composed with it in
`foundations-8-2-1-3-1-3`, yields `fixedPointsHomologyIso`.

Mathematical content. By `tateCohomologyIsoNormQuotient (R.kernelObj n)`,
`Ĥ⁰(G, Kⁿ) ≅ cokernel (tateH0Norm (Kⁿ)) = (Kⁿ)ᴳ / N_G·Kⁿ`. The cocycles
`(Kⁿ)ᴳ = F Kⁿ` agree, and the required identification is the equality of
subobjects `im(F(seamCorestriction (n-1))) = N_G·Kⁿ = im(tateH0Norm (Kⁿ))`.
This uses fixed-`G` Tate-acyclicity of `Yⁿ⁻¹` (`R.acyclic`): from the seam SES
`0 → Kⁿ⁻¹ → Yⁿ⁻¹ → Kⁿ → 0` and the vanishing of `Ĥ⁰(Yⁿ⁻¹)`/`Ĥ⁻¹(Yⁿ⁻¹)`, the
norm on `Kⁿ` factors through the invariants of `Yⁿ⁻¹` exactly onto the image of
the corestriction.

The image-equality crux is `foundations-8-2-1-3-1-2-1`; the cokernel assembly
(this iso, from that equality plus `tateCohomologyIsoNormQuotient`) is
`foundations-8-2-1-3-1-2-2`. -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): norm gluing
noncomputable def fixedPointsHomologyIsoNorm (n : ℤ) :
    cokernel ((Rep.invariantsFunctor k G).map (R.seamCorestriction (n - 1)))
      ≅ tateCohomology (R.kernelObj n) 0 :=
  -- The cokernel depends only on the image subobject (`cokernelIsoOfImageSubobjectEq`),
  -- so the image-equality crux `imageSubobject_map_seamCorestriction_eq_norm` transports
  -- `coker(F(seamCorestriction (n-1)))` onto `coker(tateH0Norm Kⁿ ≫ H0Iso.hom)`; the iso
  -- `H0Iso.hom` is stripped by `cokernelCompIsIso`, the index `n-1+1 = n` is fixed by
  -- `eqToIso`, and `tateCohomologyIsoNormQuotient` closes to `Ĥ⁰(Kⁿ)`.
  cokernelIsoOfImageSubobjectEq _ _ (R.imageSubobject_map_seamCorestriction_eq_norm n) ≪≫
    cokernelCompIsIso (tateH0Norm (R.kernelObj (n - 1 + 1)))
        (groupCohomology.H0Iso (R.kernelObj (n - 1 + 1))).hom ≪≫
    eqToIso (congrArg (fun i => cokernel (tateH0Norm (R.kernelObj i)))
      (show n - 1 + 1 = n by ring)) ≪≫
    (tateCohomologyIsoNormQuotient (R.kernelObj n)).symm

/-- **Identification of the fixed-point cohomology with a Tate group of a kernel
object.** For each `n : ℤ`, the `n`-th cohomology of the invariants complex
`(Y•)ᴳ` is isomorphic to the degree-`0` Tate group of the cycle object `Kⁿ`:
`Hⁿ((Y•)ᴳ) ≅ Ĥ⁰(G, Kⁿ)`.

This comes from applying the left-exact invariants functor to the seam short exact
sequences `R.seamSES` and comparing `Hⁿ((Y•)ᴳ) = ker/coker` of the invariants
differentials with `Ĥ⁰`/`Ĥ¹` of the kernel objects; the seam at degree `0` uses
the norm gluing of `foundations:tate-def` (`tateCohomologyIsoNormQuotient`). -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): Hⁿ((Y•)ᴳ) ≅ Ĥ⁰(Kⁿ)
noncomputable def fixedPointsHomologyIso (n : ℤ) :
    R.fixedPoints.homology n ≅ tateCohomology (R.kernelObj n) 0 :=
  -- Compose cocycle reduction (foundations-8-2-1-3-1-1) with norm gluing
  -- (foundations-8-2-1-3-1-2), per foundations-8-2-1-3-1-3.
  R.fixedPointsHomologyIsoCokernel n ≪≫ R.fixedPointsHomologyIsoNorm n

/-- **Nonnegative dimension-shift chain.** Iterating the single-step Tate
dimension-shift isomorphism `R.shiftIso` upward: for `i : ℕ` and `d : ℤ`,
`Ĥ^d(G, K^i) ≅ Ĥ^{d+i}(G, K^0)`. -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): shift chain (i ≥ 0)
noncomputable def chainUp (R : CompleteAcyclicResolution A) :
    (i : ℕ) → (d : ℤ) →
      tateCohomology (R.kernelObj (i : ℤ)) d ≅ tateCohomology (R.kernelObj 0) (d + (i : ℤ))
  | 0, d => eqToIso (by first | rfl | (congr 1; first | rfl | (first | omega)))
  | (i + 1), d =>
      eqToIso (by first | rfl) ≪≫
        R.shiftIso (i : ℤ) d ≪≫ chainUp R i (d + 1) ≪≫
        eqToIso (by first | rfl | (congr 1; first | rfl | (first | omega)))

/-- **Nonpositive dimension-shift chain.** Iterating the single-step Tate
dimension-shift isomorphism `R.shiftIso` downward: for `i : ℕ` and `d : ℤ`,
`Ĥ^d(G, K^{-i}) ≅ Ĥ^{d-i}(G, K^0)`. -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): shift chain (i ≤ 0)
noncomputable def chainDown (R : CompleteAcyclicResolution A) :
    (i : ℕ) → (d : ℤ) →
      tateCohomology (R.kernelObj (-(i : ℤ))) d ≅ tateCohomology (R.kernelObj 0) (d - (i : ℤ))
  | 0, d => eqToIso (by first | rfl | (congr 1; first | rfl | (first | omega)))
  | (i + 1), d =>
      eqToIso (by first | rfl | (congr 1; first | rfl | (first | omega))) ≪≫
        (R.shiftIso (-((i : ℤ) + 1)) (d - 1)).symm ≪≫
        eqToIso (by
          first
          | rfl
          | (congr 1; first | rfl | (first | omega) | (congr 2; first | rfl | (first | omega)))) ≪≫
        chainDown R i (d - 1) ≪≫
        eqToIso (by first | rfl | (congr 1; first | rfl | (first | omega)))

/-- **Two-sided dimension-shift chain (base point `K^0`).** For every integer
`n`, the degree-`0` Tate group of the cycle object `Kⁿ` is isomorphic to the
`n`-th Tate group of `K⁰`: `Ĥ⁰(G, Kⁿ) ≅ Ĥⁿ(G, K⁰)`. Obtained by casing `n` into
its nonnegative (`chainUp`) and negative (`chainDown`) parts. -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): Ĥ⁰(Kⁿ) ≅ Ĥⁿ(K⁰)
noncomputable def kernelZeroChainIso (n : ℤ) :
    tateCohomology (R.kernelObj n) 0 ≅ tateCohomology (R.kernelObj 0) n := by
  cases n with
  | ofNat i =>
      exact eqToIso (by first | rfl) ≪≫
        chainUp R i 0 ≪≫
        eqToIso (by
          first
          | rfl
          | (congr 1; first | rfl | (first | omega | (simp only [Int.ofNat_eq_natCast]; omega))))
  | negSucc i =>
      exact eqToIso (by first | rfl) ≪≫
        chainDown R (i + 1) 0 ≪≫
        eqToIso (by first | rfl)

/-- **Two-sided dimension-shift chain.** Composing the single-step Tate
dimension-shift isomorphisms `R.shiftIso` and the seam identification
`R.kernelZeroIso : K⁰ ≅ A`, the `n`-th Tate group of `A` is isomorphic to the
degree-`0` Tate group of the cycle object `Kⁿ`: `Ĥⁿ(G, A) ≅ Ĥ⁰(G, Kⁿ)`, for every
`n ∈ ℤ` (both directions of the shift). -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` variant): Ĥⁿ(A) ≅ Ĥ⁰(Kⁿ)
noncomputable def tateKernelChainIso (n : ℤ) :
    tateCohomology A n ≅ tateCohomology (R.kernelObj n) 0 :=
  ((tateCohomologyFunctor n).mapIso R.kernelZeroIso).symm ≪≫ (R.kernelZeroChainIso n).symm

end CompleteAcyclicResolution

/-- **Tate cohomology from a complete acyclic resolution (finite `G`).** For a
finite group `G` and a complete acyclic resolution `⋯ → Y⁻¹ → Y⁰ → Y¹ → ⋯` of a
`G`-module `A` (each term fixed-`G` Tate-acyclic, `A = im(Y⁻¹ → Y⁰)`), there is a
canonical isomorphism `Ĥⁿ(G, A) ≅ Hⁿ((Y•)ᴳ)` for **every** `n ∈ ℤ`.

Proof strategy: as in the ordinary range, break `Y` into short exact sequences
`0 → Kᵐ⁻¹ → Yᵐ⁻¹ → Kᵐ → 0` (with `K⁰ = A` at the seam) and run the dimension
shift in **both** directions via the Tate long exact sequence
(`foundations:tate-les`, `TateCohomology.δ`/`TateCohomology.exact₁`/`TateCohomology.exact₃`), using
fixed-`G`
Tate-acyclicity `Ĥ*(G, Yᵐ) = 0` and the norm gluing across degree `0`
(`foundations:tate-def`). -/
-- blueprint.tex foundations:acyclic-resolution (finite-`G` complete variant)
noncomputable def completeAcyclicResolutionTateCohomologyIso
    {A : Rep k G} (R : CompleteAcyclicResolution A) (n : ℤ) :
    tateCohomology A n ≅ R.fixedPoints.homology n :=
  (R.tateKernelChainIso n).trans (R.fixedPointsHomologyIso n).symm

end CFT.Foundations
