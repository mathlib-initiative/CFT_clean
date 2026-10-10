/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShift

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInducedRestrictionModule

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteGroupCohomology

public import CFT.RepresentationTheory.Homological.ContCohomology.TopologicalModels

public import CFT.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Part 1 (continuous model): acyclicity of the coinduced module

This module proves the **core acyclicity** of the blueprint node
`foundations:ind-acyclic` in the *continuous* / profinite setting, for a
profinite group acting on its own continuous coinduced module.

## Main result

* `ContinuousCohomology.isZero_continuousCohomology_contInd` — for a profinite
  group `G` (`[CompactSpace G] [TotallyDisconnectedSpace G]`), a discrete
  `G`-module `B` (`IsDiscrete B`) and every `i ≥ 1`,
    `IsZero (continuousCohomology i (discreteModel (contInd B)))`.
  -- blueprint.tex foundations:ind-acyclic (core continuous acyclicity)

## Route (blueprint proof of `foundations:ind-acyclic`)

The blueprint argument runs the standard resolution `0 → B → X⁰ → X¹ → ⋯` with
`Xⁿ = Map(Gⁿ⁺¹, B)`; it is exact (contracting homotopy), each `Xⁿ` is induced,
and the complex iso `Xⁿ(G, contInd B)^G ≅ Xⁿ(G, B)` identifies the invariant
cochains, giving `Hⁿ_cont(G, contInd B) = 0` for `n ≥ 1`.

In Mathlib's continuous-cohomology formalism (Mathlib #41144) the standard resolution is
exactly the iterated coinduction `TopRep.resolution X`,
`resolutionX X (n+1) = (resolutionX X n).coind₁` with `TopRep.coind₁ X = C(G, X)` carrying
the coinduction action, so the blueprint's contracting homotopy is the *general*
acyclicity of a coinduced coefficient `X.coind₁` (an extra-degeneracy homotopy on the
homogeneous cochain complex).  We therefore reduce the deliverable to two strictly
smaller, self-contained facts:

* `discreteModelContIndIso` — the discrete model of `contInd B` agrees, as an
  object of `TopRep k G`, with the Mathlib coinduced object
  `(discreteModel B).coind₁` (both carry `C(G, B)` with the coinduction action; for
  profinite `G` and discrete `B` the compact-open topology on `C(G, B)` is already
  discrete, so the underlying topological modules coincide).
* `isZero_continuousCohomology_Iobj` — the abstract acyclicity of a coinduced
  coefficient: `Hⁱ_cont(G, X.coind₁) = 0` for `i ≥ 1`, via the contracting
  homotopy of the homogeneous cochain complex.

The main theorem is then the machine-checked glue: transport `IsZero` across the
functor image of the object iso.

(Reshaped onto Mathlib's `TopRep` API along `tasks/sources/CONTCOHOM_TOPREP.md` §2: at
`port-source` the coefficients were `Action (TopModuleCat k) G`, the coinduction was
`ContinuousCohomology.Iobj`/`I`/`const`, the resolution the functor tower
`MultiInd.functor k G n`, and cohomology the functor `continuousCohomology k G n`.)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopRep ContRepresentation

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-! ### The equivariant coinduction multiplication `μ : coind₁ ⋙ coind₁ ⟶ coind₁`

The extra-degeneracy contracting homotopy that makes `X.coind₁` acyclic is built
from the monad structure of Mathlib's coinduction functor `TopRep.coind₁Functor k G`.
We record here the monad **multiplication** (diagonal)
  `μ_X : X.coind₁.coind₁ ⟶ X.coind₁`,  `f ↦ (g ↦ (f g) g)`
together with the two unit laws relating it to the unit `TopRep.coind₁ι`.  The naive
counit `f ↦ f 1` is *not* equivariant; the diagonal `μ` restores equivariance.

All continuity uses that a profinite group `G` is locally compact
(`CompactSpace G ⇒ LocallyCompactSpace G ⇒ LocallyCompactPair G _`), so
evaluation `C(G, Y) × G → Y` is continuous (`ContinuousEval`). -/

/-- The continuous `k`-linear **diagonal** underlying the coinduction
multiplication: `C(G, C(G, X)) →L[k] C(G, X)`, `f ↦ (g ↦ (f g) g)`.

Inner continuity of `g ↦ (f g) g` and outer continuity of `f ↦ (g ↦ (f g) g)`
both follow from continuity of evaluation on the locally compact group `G`. -/
-- blueprint.tex foundations:ind-acyclic (coinduction monad multiplication, diagonal)
noncomputable def coindMulHom (X : TopRep k G) :
    TopModuleCat.of k X.coind₁.coind₁ ⟶ TopModuleCat.of k X.coind₁ :=
  TopModuleCat.ofHom
    { toFun := fun f =>
        { toFun := fun g => (f g) g
          continuous_toFun := by
            -- inner continuity of `g ↦ (f g) g` for fixed `f`
            exact f.continuous.eval (continuous_id (X := G)) }
      map_add' := fun f₁ f₂ => by ext g; simp
      map_smul' := fun c f => by ext g; simp
      cont := by
        -- outer continuity of `f ↦ (g ↦ (f g) g)` via the uncurry criterion
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        change Continuous fun p : C(G, C(G, X.V)) × G => (p.1 p.2) p.2
        exact (continuous_fst.eval continuous_snd).eval continuous_snd }

@[simp]
lemma coindMulHom_hom_apply (X : TopRep k G)
    (f : C(G, C(G, X.V))) (g : G) :
    (coindMulHom X).hom f g = (f g) g := rfl

/-- The **equivariant coinduction multiplication** at `X`
`μ_X : X.coind₁.coind₁ ⟶ X.coind₁` as a morphism of topological `G`-representations.

Equivariance: both sides of the action square send `f` to
`x ↦ X.ρ g ((f (g⁻¹ * x)) (g⁻¹ * x))`. -/
-- blueprint.tex foundations:ind-acyclic (equivariant coinduction multiplication)
noncomputable def coindMul (X : TopRep k G) : X.coind₁.coind₁ ⟶ X.coind₁ :=
  TopRep.ofHom
    { toContinuousLinearMap := (coindMulHom X).hom
      isIntertwining' := fun g => by
        ext f x
        rfl }

/-- On underlying vectors `coindMul X` is the diagonal `f ↦ (g ↦ (f g) g)` (API lemma:
consumers rewrite with it instead of unfolding `coindMul`). -/
@[simp]
lemma coindMul_hom_apply (X : TopRep k G) (f : X.coind₁.coind₁) (g : G) :
    (coindMul X).hom f g = (f g) g := rfl

/-- The coinduction multiplication assembled into a natural transformation
`μ : coind₁ ⋙ coind₁ ⟶ coind₁`. -/
-- blueprint.tex foundations:ind-acyclic (coinduction multiplication, natural transformation)
noncomputable def coindMulNatTrans : (coind₁Functor k G ⋙ coind₁Functor k G) ⟶ coind₁Functor k G
    where
  app X := coindMul X
  naturality {M N} φ := by
    ext f x
    rfl

@[simp]
lemma coindMulNatTrans_app (X : TopRep k G) :
    (coindMulNatTrans (k := k) (G := G)).app X = coindMul X := rfl

/-- **Left unit law** for the coinduction monad (unit fed into the *inner*
slot, i.e. `whiskerRight coind₁ι coind₁`): `coind₁(η) ≫ μ = 𝟙`.  On `h : C(G, X)`,
`coind₁(η)_X h = (g ↦ (g' ↦ h g))` and `μ_X` diagonalises back to `h`. -/
-- blueprint.tex foundations:ind-acyclic (coinduction monad left unit law)
lemma coindMul_map_const (X : TopRep k G) :
    (coind₁Functor k G).map (coind₁ι.app X) ≫ coindMul X = 𝟙 X.coind₁ := by
  ext h g
  rw [ContIntertwiningMap.toContinuousLinearMap_apply, TopRep.comp_apply, coindMul_hom_apply]
  simp

/-- **Right unit law** for the coinduction monad (unit fed into the *outer*
slot, i.e. `whiskerLeft coind₁ coind₁ι`): `η_{coind₁ X} ≫ μ = 𝟙`.  On `h : C(G, X)`,
`η_{X.coind₁} h = (g ↦ h)` (constant) and `μ_X` diagonalises back to `h`. -/
-- blueprint.tex foundations:ind-acyclic (coinduction monad right unit law)
lemma const_app_comp_coindMul (X : TopRep k G) :
    coind₁ι.app X.coind₁ ≫ coindMul X = 𝟙 X.coind₁ := by
  ext h g
  rw [ContIntertwiningMap.toContinuousLinearMap_apply, TopRep.comp_apply, coindMul_hom_apply]
  simp

/-! ### The extra-degeneracy contracting homotopy on the coinduced cobar complex

The cobar complex `K := TopRep.resolution X.coind₁` has
`K.X n = resolutionX X.coind₁ n = coind₁ⁿ(coind₁ X)` and differential
`K.d n (n+1) = TopRep.d X.coind₁ n`; it is the cobar / cosimplicial
resolution of the *free* coinduction-monad object `X.coind₁` (monad
`(coind₁, μ = coindMul, η = coind₁ι)`).

Because `X.coind₁` is a **free** `coind₁`-algebra with structure map
`coindMul X : X.coind₁.coind₁ ⟶ X.coind₁`, the cobar resolution is contractible via the
*extra degeneracy* built from that algebra structure applied at the innermost
coordinate, i.e. `coind₁ⁿ` applied to `coindMul X` (`resolutionXMap`).

One subtlety: `coind₁ⁿ` and `coind₁` do **not** commute definitionally for symbolic `n`,
so `resolutionXMap (coindMul X) n` has domain `resolutionX X.coind₁.coind₁ n` whereas
`K.X (n+1) = (resolutionX X.coind₁ n).coind₁`.  These are the same object but need the
commuting isomorphism `multiIndComm : (resolutionX Y n).coind₁ ≅ resolutionX Y.coind₁ n`
to bridge them.

(The naive "outermost `μ`" homotopy `coindMul (resolutionX X n)` type-checks
definitionally but is mathematically WRONG: the two-term sum reduces to `μ ≫ η`,
not `𝟙`. The correct extra degeneracy is the innermost/algebra one below.) -/

/-- Functoriality of the `n`-th term of Mathlib's resolution in the coefficient:
`resolutionX X n ⟶ resolutionX Y n` is `coind₁ⁿ` applied to `f`.  (The object-level
`TopRep.resolutionX` replaces `port-source`'s functor tower `MultiInd.functor k G n`, whose
`map` this is.) -/
-- blueprint.tex foundations:ind-acyclic (functoriality of the iterated coinduction)
noncomputable def resolutionXMap {X Y : TopRep k G} (f : X ⟶ Y) :
    ∀ n, resolutionX X n ⟶ resolutionX Y n
  | 0 => f
  | n + 1 => (coind₁Functor k G).map (resolutionXMap f n)

omit [CompactSpace G] in
@[simp]
lemma resolutionXMap_zero {X Y : TopRep k G} (f : X ⟶ Y) : resolutionXMap f 0 = f := rfl

omit [CompactSpace G] in
lemma resolutionXMap_succ {X Y : TopRep k G} (f : X ⟶ Y) (n : ℕ) :
    resolutionXMap f (n + 1) = (coind₁Functor k G).map (resolutionXMap f n) := rfl

/-- The **commuting isomorphism** `coind₁ (coind₁ⁿ Y) ≅ coind₁ⁿ (coind₁ Y)`, by induction on
`n`; needed to type the extra-degeneracy homotopy on the coinduced cobar complex. -/
-- blueprint.tex foundations:ind-acyclic (commuting iso Iⁿ⋙I ≅ I⋙Iⁿ, extra-degeneracy plumbing)
noncomputable def multiIndComm (X : TopRep k G) :
    ∀ n, (resolutionX X n).coind₁ ≅ resolutionX X.coind₁ n
  | 0 => Iso.refl _
  | n + 1 => (coind₁Functor k G).mapIso (multiIndComm X n)

/-- The **extra-degeneracy contracting homotopy** on the coinduced cobar complex
`K := TopRep.resolution X.coind₁`:
`coindExtra X n : K.X (n+1) ⟶ K.X n`, given by the free-algebra structure
`coindMul X` applied at the innermost coordinate through `resolutionXMap`, bridged by
`multiIndComm`. -/
-- blueprint.tex foundations:ind-acyclic (extra-degeneracy homotopy on the coinduced cobar complex)
noncomputable def coindExtra (X : TopRep k G) (n : ℕ) :
    (resolution X.coind₁).X (n+1) ⟶ (resolution X.coind₁).X n :=
  (multiIndComm X.coind₁ n).hom ≫ resolutionXMap (coindMul X) n

omit [CompactSpace G] in
/-- The differential of the coinduced cobar complex `K` is Mathlib's resolution differential
at `X.coind₁`: `K.d n (n+1) = TopRep.d X.coind₁ n`.
Useful for unfolding the chain-homotopy identity. -/
-- blueprint.tex foundations:ind-acyclic (cobar differential = component of MultiInd.d)
lemma coindCobar_d (X : TopRep k G) (n : ℕ) :
    (resolution X.coind₁).d n (n+1) = TopRep.d X.coind₁ n :=
  CochainComplex.of_d _ _ n

/-- `coindExtra` at degree `0` is just the free-algebra multiplication `coindMul`:
`multiIndComm _ 0 = Iso.refl` and `resolutionXMap f 0 = f`, so nothing bridges. -/
-- blueprint.tex foundations:ind-acyclic (extra degeneracy at degree 0 = μ)
lemma coindExtra_zero (X : TopRep k G) :
    coindExtra X 0 = coindMul X := by
  rw [coindExtra, multiIndComm, Iso.refl_hom, resolutionXMap_zero]
  exact Category.id_comp _

/-- **Recursion for the extra degeneracy** (`R1`): `s_{n+1} = coind₁(s_n)`.
The innermost-coordinate degeneracy at level `n+1` is the coinduction functor
applied to the level-`n` one: `multiIndComm _ (n+1)` and `resolutionXMap _ (n+1)` are both
the coinduction functor applied to their level-`n` versions. -/
-- blueprint.tex foundations:ind-acyclic (extra-degeneracy recursion s_{n+1} = I(s_n))
lemma coindExtra_succ (X : TopRep k G) (n : ℕ) :
    coindExtra X (n+1) = (coind₁Functor k G).map (coindExtra X n) := by
  rw [coindExtra, coindExtra, multiIndComm, resolutionXMap_succ, Functor.mapIso_hom,
    Functor.map_comp]

omit [CompactSpace G] in
/-- **Recursion for the cobar differential** (`R2`), morphism form:
`D_{n+1} = η_{K.X(n+1)} - coind₁(D_n)` where `η = coind₁ι` and `D_n = TopRep.d X.coind₁ n`.
This is Mathlib's `TopRep.d_succ` after `coindCobar_d` unfolds the left side. -/
-- blueprint.tex foundations:ind-acyclic (cobar differential recursion D_{n+1} = η - I(D_n))
lemma coindCobar_d_succ (X : TopRep k G) (n : ℕ) :
    (resolution X.coind₁).d (n+1) (n+1+1)
      = coind₁ι.app (resolutionX X.coind₁ (n+1))
        - (by exact (coind₁Functor k G).map (TopRep.d X.coind₁ n)) := by
  rw [coindCobar_d, TopRep.d_succ, coind₁ι_app]

/-- Small additive-cancellation helper used in the inductive step of
`coindExtra_htpyId`: the two `η`-summands (equalised by naturality of the unit)
cancel, leaving `b - a`. -/
private lemma sub_collapse {C : Type*} [Category C] [Preadditive C] {A B : C}
    (t a b : A ⟶ B) : t - a - (t - b) = b - a := by abel

/-- **Signed extra-degeneracy identity** (the mathematical core).  On the
coinduced cobar complex `K := TopRep.resolution X.coind₁`,
for every `n` (cohomological degree `n+1 ≥ 1`),
`d ≫ s - s ≫ d = (-1)^(n+1) • 𝟙`.

Note the **sign**: the cobar differential is the *alternating* sum of cofaces
`d = Σ (-1)ʲ δʲ`, and the innermost extra degeneracy `s = coindExtra` satisfies
`δⁿ ≫ s = 𝟙` (top face, right unit law) and `δʲ ≫ s = s ≫ δʲ` for `j < n`
(naturality of `μ`); telescoping the alternating sum contracts `id` only *up to
the sign* `(-1)ⁿ`.  The naive unsigned identity `s ≫ d + d ≫ s = 𝟙` is genuinely
**false** here (it equals `2·(s ≫ d) + 𝟙`), which is why the homotopy operator
carries the sign; see `coindExtraHtpy`. -/
-- blueprint.tex foundations:ind-acyclic (signed extra-degeneracy identity d s - s d = (-1)ⁿ⁺¹)
lemma coindExtra_htpyId (X : TopRep k G) (n : ℕ) :
    (resolution X.coind₁).d (n+1) (n+2) ≫ coindExtra X (n+1)
      - coindExtra X n ≫ (resolution X.coind₁).d n (n+1)
      = (-1 : ℤ) ^ (n+1) • 𝟙 ((resolution X.coind₁).X (n+1)) := by
  induction n with
  | zero =>
    rw [coindCobar_d_succ X 0, coindExtra_succ X 0, coindExtra_zero, coindCobar_d,
      TopRep.d_zero, ← coind₁ι_app, Preadditive.sub_comp, ← Functor.map_comp,
      const_app_comp_coindMul, ← coind₁ι.naturality (coindMul X), Functor.id_map,
      CategoryTheory.Functor.map_id, sub_right_comm, sub_self, zero_sub, pow_one, neg_one_smul]
  | succ n ih =>
    -- Normalise the sign on the right: `(-1)^(n+2) • 𝟙 = -((-1)^(n+1) • 𝟙)`.
    rw [pow_succ, mul_neg_one, neg_smul]
    -- Expand the two differentials (`D_{m+1} = η - I(D_m)`) and `s_{n+2} = I(s_{n+1})`.
    rw [coindCobar_d_succ X (n+1), coindCobar_d_succ X n, coindExtra_succ X (n+1),
      Preadditive.sub_comp, Preadditive.comp_sub,
      -- Naturality of the unit `η` equalises the two `η`-summands.
      ← coind₁ι.naturality (coindExtra X (n+1)), Functor.id_map,
      ← CategoryTheory.Functor.map_comp,
      -- Factor the `I(D_n)`-summand through `I` via `s_{n+1} = I(s_n)`.
      coindExtra_succ X n, ← CategoryTheory.Functor.map_comp, sub_collapse, ← Functor.map_sub,
      ← coindExtra_succ X n, ← coindCobar_d X (n+1), ← coindCobar_d X n,
      ← neg_sub, ih, Functor.map_neg, Functor.map_zsmul, CategoryTheory.Functor.map_id]

/-- The **signed contracting homotopy** `h_n = (-1)ⁿ • s_n` on the coinduced
cobar complex.  This is the honest chain-homotopy operator that contracts `id`
in positive degrees; see `coindExtra_chainHomotopyId`. -/
-- blueprint.tex foundations:ind-acyclic (signed contracting homotopy h_n = (-1)ⁿ s_n)
noncomputable def coindExtraHtpy (X : TopRep k G) (n : ℕ) :
    (resolution X.coind₁).X (n+1) ⟶ (resolution X.coind₁).X n :=
  (-1 : ℤ) ^ n • coindExtra X n

/-- **Chain-homotopy identity in positive degrees** for the extra degeneracy
`coindExtra` on the coinduced cobar complex `K := TopRep.resolution X.coind₁`:
for every `n`, at cohomological degree `n+2 ≥ 2`,
`s ≫ d + d ≫ s = 𝟙`.  This makes the homology of `K` vanish in degrees `≥ 2`,
which (after applying the additive functor `invariantsFunctor k G`, i.e. passing to
`TopRep.homogeneousCochains`) yields `Hⁱ_cont(G, X.coind₁) = 0` for `i ≥ 1`.
The `n = 0` (degree-1) identity would need the non-equivariant counit and is not
required downstream. -/
-- blueprint.tex foundations:ind-acyclic (d∘h + h∘d = 𝟙 in positive degrees)
lemma coindExtra_chainHomotopyId (X : TopRep k G) (n : ℕ) :
    coindExtraHtpy X (n+1) ≫ (resolution X.coind₁).d (n+1) (n+2)
      + (resolution X.coind₁).d (n+2) (n+3) ≫ coindExtraHtpy X (n+2)
      = 𝟙 ((resolution X.coind₁).X (n+2)) := by
  have h := coindExtra_htpyId X (n+1)
  rw [coindExtraHtpy, coindExtraHtpy, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  have e1 : (-1 : ℤ) ^ (n+1) + (-1 : ℤ) ^ (n+2) = 0 := by
    rw [pow_succ (-1 : ℤ) (n+1), mul_neg_one, add_neg_cancel]
  have e2 : (-1 : ℤ) ^ (n+2) * (-1 : ℤ) ^ (n+2) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [sub_eq_iff_eq_add] at h
  rw [h, smul_add, smul_smul, e2, one_smul, add_comm (𝟙 _), ← add_assoc, ← add_smul, e1,
    zero_smul, zero_add]

/-- **Contracting-homotopy vanishing of homology** (abstract, preadditive input
for the extra-degeneracy step): if the homology of a homological complex `K`
around a degree `j` admits a per-degree contracting homotopy
`s ≫ K.d i j + K.d j k ≫ t = 𝟙 (K.X j)`, then `K.homology j` is zero.

Standard categorical argument: the identity of `K.cycles j` factors through
`K.toCycles i j` (using `K.iCycles j ≫ K.d j k = 0` on cycles), so it dies after
`K.homologyπ j` (`K.toCycles i j ≫ K.homologyπ j = 0`); hence `K.homologyπ j = 0`,
and it is epi, so its target `K.homology j` is zero. -/
private lemma isZero_homology_of_contraction {ι : Type*} {c : ComplexShape ι}
    {C : Type*} [Category C] [Preadditive C] (K : HomologicalComplex C c)
    {i j k : ι} [K.HasHomology j] (s : K.X j ⟶ K.X i) (t : K.X k ⟶ K.X j)
    (hst : s ≫ K.d i j + K.d j k ≫ t = 𝟙 (K.X j)) :
    IsZero (K.homology j) := by
  have hz : K.iCycles j ≫ (K.d j k ≫ t) = 0 := by
    rw [← Category.assoc, K.iCycles_d, zero_comp]
  have hcancel : K.iCycles j ≫ (s ≫ K.d i j) = K.iCycles j := by
    calc K.iCycles j ≫ (s ≫ K.d i j)
        = K.iCycles j ≫ (s ≫ K.d i j) + K.iCycles j ≫ (K.d j k ≫ t) := by rw [hz, add_zero]
      _ = K.iCycles j ≫ (s ≫ K.d i j + K.d j k ≫ t) := by rw [Preadditive.comp_add]
      _ = K.iCycles j ≫ 𝟙 _ := by rw [hst]
      _ = K.iCycles j := Category.comp_id _
  have hrw : (K.iCycles j ≫ s ≫ K.toCycles i j) ≫ K.iCycles j
      = 𝟙 (K.cycles j) ≫ K.iCycles j := by
    rw [Category.id_comp, Category.assoc, Category.assoc, K.toCycles_i]
    exact hcancel
  have hid : K.iCycles j ≫ s ≫ K.toCycles i j = 𝟙 (K.cycles j) :=
    (cancel_mono (K.iCycles j)).1 hrw
  have hπ : K.homologyπ j = 0 := by
    calc K.homologyπ j
        = (K.iCycles j ≫ s ≫ K.toCycles i j) ≫ K.homologyπ j := by rw [hid, Category.id_comp]
      _ = K.iCycles j ≫ s ≫ (K.toCycles i j ≫ K.homologyπ j) := by
          rw [Category.assoc, Category.assoc]
      _ = 0 := by rw [K.toCycles_comp_homologyπ, comp_zero, comp_zero]
  exact IsZero.of_epi_eq_zero (K.homologyπ j) hπ


/-- **Abstract acyclicity of a coinduced coefficient** (blueprint
`foundations:ind-acyclic`, contracting-homotopy step): for any topological
coefficient object `X`, the continuous cohomology of the Mathlib coinduced object
`X.coind₁ = C(G, X)` vanishes in positive degrees.

This is the Mathlib-formalism incarnation of the blueprint's exact standard
resolution: the homogeneous cochain complex of a coinduced module carries a
contracting homotopy (extra degeneracy / coordinate shift).

Proof: transport the positive-degree chain-homotopy identity
`coindExtra_chainHomotopyId` on the coinduced cobar complex `K` through the
additive functor `invariantsFunctor k G` (an image of `d∘s + s∘d = 𝟙` in degrees `≥ 2`),
then feed it to `isZero_homology_of_contraction` for the shifted invariant
complex `homogeneousCochains X.coind₁`, whose degree-`(m+1)` differentials are
the `invariantsFunctor`-images of `K`'s degree-`(m+2)` differentials
(`TopRep.homogeneousCochains.d_eq`). -/
-- blueprint.tex foundations:ind-acyclic (coinduced acyclicity via contracting homotopy)
theorem isZero_continuousCohomology_Iobj (X : TopRep k G) (i : ℕ)
    (hi : 1 ≤ i) :
    IsZero (continuousCohomology i X.coind₁) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  refine isZero_homology_of_contraction (homogeneousCochains X.coind₁)
    (i := m) (j := m + 1) (k := m + 1 + 1)
    ((invariantsFunctor k G).map (coindExtraHtpy X (m + 1)))
    ((invariantsFunctor k G).map (coindExtraHtpy X (m + 2))) ?_
  -- Transport the rep-level positive-degree homotopy identity through `invariantsFunctor`.
  rw [homogeneousCochains.d_eq, homogeneousCochains.d_eq, ← coindCobar_d, ← coindCobar_d,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, coindExtra_chainHomotopyId,
    CategoryTheory.Functor.map_id]
  rfl

omit [CompactSpace G] in
/-- **Vanishing of continuous cohomology transports along a coefficient isomorphism**
`e : X ≅ Y` of topological `G`-representations, in every carrier universe.  Both directions
are Mathlib's `ContinuousCohomology.map` along the identity of `G`; the composite
`map e.hom ≫ map e.inv` is the identity by `map_comp`, `map_congr` and `map_id`, so
`Hⁿ(G, X)` is a retract of `Hⁿ(G, Y) = 0`.  (Replaces `port-source`'s
`(continuousCohomology k G n).mapIso e`: the carrier universe of the functor
`ContinuousCohomology.functor k G n` is pinned to that of `G`.) -/
theorem isZero_continuousCohomology_of_iso {X Y : TopRep k G} (e : X ≅ Y) (n : ℕ)
    (h : IsZero (continuousCohomology n Y)) : IsZero (continuousCohomology n X) := by
  rw [IsZero.iff_id_eq_zero]
  have hcomp : ContinuousCohomology.map (ContinuousMonoidHom.id G) e.hom n ≫
      ContinuousCohomology.map (ContinuousMonoidHom.id G) e.inv n = 𝟙 _ := by
    refine (ContinuousCohomology.map_comp (ContinuousMonoidHom.id G)
      (ContinuousMonoidHom.id G) e.hom e.inv n).symm.trans ?_
    rw [← ContinuousCohomology.map_id X n]
    refine ContinuousCohomology.map_congr ?_ ?_ n
    · ext; rfl
    · ext x
      exact congrArg (fun f : X ⟶ X => TopRep.Hom.hom f x) e.hom_inv_id
  rw [← hcomp, h.eq_of_src (ContinuousCohomology.map (ContinuousMonoidHom.id G) e.inv n) 0,
    comp_zero]

/-- **Uniform local constancy** of a continuous map from a compact topological group into a
discrete space: there is an open neighbourhood `u` of `1` such that `x (w * τ) = x τ` for every
`w ∈ u` and every `τ` (tube lemma for the open set `{(w, τ) | x (w τ) = x τ} ⊇ {1} × G`). -/
theorem exists_isOpen_one_mem_forall_mul_eq {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (x : C(G, A)) :
    ∃ u : Set G, IsOpen u ∧ (1 : G) ∈ u ∧ ∀ w ∈ u, ∀ τ, x (w * τ) = x τ := by
  have hn_open : IsOpen {p : G × G | x (p.1 * p.2) = x p.2} := by
    have hc : Continuous fun p : G × G => (x (p.1 * p.2), x p.2) :=
      (x.continuous.comp (continuous_fst.mul continuous_snd)).prodMk
        (x.continuous.comp continuous_snd)
    exact hc.isOpen_preimage {q : A × A | q.1 = q.2} (isOpen_discrete _)
  obtain ⟨u, v, huo, _, h1u, hunivv, hsubn⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (1 : G))) isCompact_univ hn_open (by
      rintro ⟨w, τ⟩ ⟨hw, -⟩
      simp only [Set.mem_singleton_iff] at hw
      simp [hw])
  exact ⟨u, huo, h1u rfl, fun w hw τ => hsubn (Set.mk_mem_prod hw (hunivv (Set.mem_univ τ)))⟩

section DiscreteModel

variable [DiscreteTopology k] [TotallyDisconnectedSpace G]

/-- **Topological identification of the discrete coinduced model** (blueprint
`foundations:ind-acyclic` / `foundations:ind`): for a profinite group `G` and a
discrete `G`-module `B`, the discrete model `discreteModel (contInd B)` of the
continuous coinduced module agrees, as an object of `TopRep k G`,
with Mathlib's coinduced object `(discreteModel B).coind₁`.

Both objects carry the module `C(G, B)` with the coinduction action
`(σ · x)(τ) = B.ρ σ (x (σ⁻¹ τ))`; the only difference is the topology on
`C(G, B)` (`discreteModel` uses the discrete topology `⊥`, `coind₁` the
compact-open topology).  For `G` compact profinite and `B` discrete every
continuous map `G → B` is locally constant with finite range, so the compact-open
topology on `C(G, B)` is itself discrete (cf. `isDiscrete_contInd`) and the
identity is a homeomorphism, giving the object isomorphism. -/
-- blueprint.tex foundations:ind-acyclic (discrete model = Mathlib coinduced object)
noncomputable def discreteModelContIndIso {B : Rep k G} (_hB : IsDiscrete B) :
    discreteModel (contInd B) ≅ (discreteModel B).coind₁ := by
  -- `C(G, B)` with the compact-open topology is discrete for `G` compact
  -- profinite and `B` discrete; supplied by the existing project instance
  -- `ContinuousMap.discreteTopology_continuousMap`.
  haveI : DiscreteTopology ((discreteModel B).coind₁.V) := inferInstance
  -- The identity as a continuous linear equivalence between the two topologies.
  let e : (discreteModel (contInd B)).V ≃L[k] ((discreteModel B).coind₁).V :=
    { LinearEquiv.refl k _ with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  -- The action squares commute definitionally: both actions are the same coinduction
  -- formula `(σ · x)(τ) = B.ρ σ (x (σ⁻¹ τ))`.
  let f : (discreteModel (contInd B)).ρ →ⁱL (discreteModel B).coind₁.ρ :=
    { toContinuousLinearMap := e.toContinuousLinearMap
      isIntertwining' := fun _ => rfl }
  let f' : (discreteModel B).coind₁.ρ →ⁱL (discreteModel (contInd B)).ρ :=
    { toContinuousLinearMap := e.symm.toContinuousLinearMap
      isIntertwining' := fun _ => rfl }
  exact
    { hom := ConcreteCategory.ofHom (C := TopRep k G) (X := discreteModel (contInd B)) f
      inv := ConcreteCategory.ofHom (C := TopRep k G) (Y := discreteModel (contInd B)) f'
      hom_inv_id := rfl
      inv_hom_id := rfl }

omit [TotallyDisconnectedSpace G] in
/-- **Core continuous acyclicity of the coinduced module** (blueprint
`foundations:ind-acyclic`): for a profinite group `G`, a discrete `G`-module `B`
and every `i ≥ 1`, `Hⁱ_cont(G, contInd B) = 0`.

Proof: transport `IsZero` across the functor image of the object iso
`discreteModelContIndIso` from the abstract coinduced acyclicity
`isZero_continuousCohomology_Iobj`. -/
-- blueprint.tex foundations:ind-acyclic (core continuous acyclicity)
theorem isZero_continuousCohomology_contInd {B : Rep k G} (hB : IsDiscrete B)
    (i : ℕ) (hi : 1 ≤ i) :
    IsZero (continuousCohomology i (discreteModel (contInd B))) :=
  isZero_continuousCohomology_of_iso (discreteModelContIndIso hB) i
    (isZero_continuousCohomology_Iobj (discreteModel B) i hi)

section RestrictionStability

open ContinuousMap

variable [T2Space G]

-- Length (~80 lines): the body is the currying equivalence `C(G, A) ≃ C(H, C(G ⧸ H, A))` along
-- the splitting `H × (G ⧸ H) ≃ₜ G`, written out field by field (the discrete-topology instances,
-- the local-constancy proof of the forward map, `map_add'`/`map_smul'`/inverses, continuity of
-- the inverse, equivariance). Necessary: Mathlib has no curried `ContinuousMap` equivalence along
-- a product homeomorphism into a *discrete* codomain `C(G ⧸ H, A)`. The general step, uniform
-- local constancy on a compact group, is extracted as `exists_isOpen_one_mem_forall_mul_eq`; the
-- construction itself (`contInd`, `restIndCoeff`) is not at fault and the strategy is direct.
/-- **Restriction-stability isomorphism** (blueprint `foundations:ind-acyclic`,
stability clause; `foundations:ind` twist iso): for a profinite group `G`, a
discrete `G`-module `A` and a closed subgroup `H`, the restricted continuous
coinduced module `Rep.res H.subtype (contInd A)` is `H`-isomorphic to the
continuous coinduced module `contInd (restIndCoeff A H)` over `H`, where
`restIndCoeff A H = C(G ⧸ H, A)` is the discrete `H`-module of `-4-2-1-2`.

The underlying `k`-linear equivalence is currying across the *right-handed*
product splitting `quotientProdHomeomorph' H hH : H × (G ⧸ H) ≃ₜ G`,
`(h, q) ↦ (h : G) * (contSection q)⁻¹`:
`Φ(x)(h')(q) = x ((h' : G) * (contSection q)⁻¹)`.  On the left the restricted
coinduction action is `(h · x)(τ) = A.ρ (h:G) (x ((h:G)⁻¹ τ))`; on the right the
coinduction-over-`H` action is `(h · y)(h') = restIndCoeff.ρ h (y (h⁻¹ h'))` with
`restIndCoeff.ρ h f q = A.ρ (h:G) (f q)`.  Equivariance reduces to
`(h⁻¹ h' : G) = (h:G)⁻¹ (h':G)` (`Subgroup.coe_mul`/`Subgroup.coe_inv`).

Continuity of `Φ x` into the *discrete* coefficient `restIndCoeff A H` is the
local constancy of `h' ↦ (q ↦ x ((h':G) (contSection q)⁻¹))`: since `x` is
uniformly locally constant (compact `G`, discrete `A`), there is an open
`u ∋ 1` with `x (w * τ) = x τ` for `w ∈ u`, and on the open neighbourhood
`{h' | (h':G)(h₀:G)⁻¹ ∈ u}` of any `h₀` the value is constant.  The inverse
uses continuity of evaluation on the compact space `G ⧸ H`. -/
-- blueprint.tex foundations:ind (twist iso) / foundations:ind-acyclic (stability clause)
noncomputable def resContIndIso (A : Rep k G) (_hA : IsDiscrete A)
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    Rep.res H.subtype (contInd A) ≅ contInd (restIndCoeff A H) := by
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  haveI : IsTopologicalAddGroup A :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  haveI : ContinuousConstSMul k A := ⟨fun _ => continuous_of_discreteTopology⟩
  letI : TopologicalSpace (restIndCoeff A H) := ⊥
  haveI : DiscreteTopology (restIndCoeff A H) := ⟨rfl⟩
  haveI : IsTopologicalAddGroup (restIndCoeff A H) :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  haveI : ContinuousConstSMul k (restIndCoeff A H) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hH.isCompact
  -- The right-handed splitting homeomorphism `H × (G ⧸ H) ≃ₜ G`.
  set qpe : H × (G ⧸ H) ≃ₜ G := quotientProdHomeomorph' H hH with hqpe
  have hqa : ∀ p : H × (G ⧸ H), qpe p = (p.1 : G) * (contSection H hH p.2)⁻¹ :=
    fun p => by rw [hqpe]; exact quotientProdHomeomorph'_apply H hH p
  -- Inner continuity of `q ↦ x ((h':G) (contSection q)⁻¹)` (into discrete `A`).
  have hinner : ∀ (x : C(G, A)) (h' : H),
      Continuous fun q : G ⧸ H => x (qpe (h', q)) := fun x h' =>
    x.continuous.comp (qpe.continuous.comp (continuous_const.prodMk continuous_id))
  -- Forward map `Φ x : C(H, restIndCoeff A H)`, `Φ x h' q = x (qpe (h', q))`.
  have hfwd : ∀ (x : C(G, A)),
      IsLocallyConstant (Y := restIndCoeff A H)
        (fun h' : H =>
          ((⟨fun q => x (qpe (h', q)), hinner x h'⟩ : C(G ⧸ H, A)) : restIndCoeff A H)) := by
    intro x
    rw [_root_.IsLocallyConstant.iff_exists_open]
    intro h₀
    -- Uniform local constancy of `x` (compact `G`, discrete `A`).
    obtain ⟨u, huo, hV1, hVfix⟩ := exists_isOpen_one_mem_forall_mul_eq x
    refine ⟨{h' : H | ((h' : G) * (h₀ : G)⁻¹) ∈ u}, ?_, ?_, ?_⟩
    · exact huo.preimage ((continuous_subtype_val.mul continuous_const))
    · change ((h₀ : G) * (h₀ : G)⁻¹) ∈ u
      rw [mul_inv_cancel]; exact hV1
    · intro h' hh'
      apply ContinuousMap.ext
      intro q
      change x (qpe (h', q)) = x (qpe (h₀, q))
      rw [hqa, hqa]
      have hrw : (h' : G) * (contSection H hH q)⁻¹
          = ((h' : G) * (h₀ : G)⁻¹) * ((h₀ : G) * (contSection H hH q)⁻¹) := by
        group
      rw [hrw]
      exact hVfix _ hh' _
  -- Identity coercions exposing the `ContinuousMap` structure of the `Rep` carriers.
  let cR : restIndCoeff A H → C(G ⧸ H, A) := fun f => f
  let cG : contInd A → C(G, A) := fun f => f
  -- The underlying `k`-linear equivalence `C(G, A) ≃ₗ[k] C(H, restIndCoeff A H)`.
  refine Rep.mkIso (Representation.Equiv.mk
    { toFun := fun (x : C(G, A)) =>
        (⟨fun h' => ((⟨fun q => x (qpe (h', q)), hinner x h'⟩ : C(G ⧸ H, A)) : restIndCoeff A H),
          (hfwd x).continuous⟩ : C(H, restIndCoeff A H))
      map_add' := fun (x y : C(G, A)) => by
        apply ContinuousMap.ext; intro h'; apply ContinuousMap.ext; intro q; rfl
      map_smul' := fun c (x : C(G, A)) => by
        apply ContinuousMap.ext; intro h'; apply ContinuousMap.ext; intro q; rfl
      invFun := fun (y : C(H, restIndCoeff A H)) =>
        (⟨fun g => cR (y (qpe.symm g).1) (qpe.symm g).2, by
          -- Continuity of the inverse `g ↦ (y (qpe.symm g).1) (qpe.symm g).2` into discrete `A`.
          -- Discharged inline (not as a deferred `?_`) so `invFun` carries no open metavariable
          -- when the `right_inv` field below elaborates.
          refine Continuous.eval ?_ (continuous_snd.comp qpe.symm.continuous)
          exact continuous_le_rng bot_le
            ((map_continuous y).comp (continuous_fst.comp qpe.symm.continuous))⟩ : C(G, A))
      left_inv := fun (x : C(G, A)) => by
        apply ContinuousMap.ext; intro g
        change x (qpe ((qpe.symm g).1, (qpe.symm g).2)) = x g
        rw [Prod.mk.eta, Homeomorph.apply_symm_apply]
      right_inv := fun (y : C(H, restIndCoeff A H)) => by
        apply ContinuousMap.ext; intro h'; apply ContinuousMap.ext; intro q
        change cR (y (qpe.symm (qpe (h', q))).1) (qpe.symm (qpe (h', q))).2 = cR (y h') q
        rw [Homeomorph.symm_apply_apply] } ?_)
  · -- Equivariance of the linear equivalence (the currying computation).
    intro h
    apply LinearMap.ext; intro x
    apply ContinuousMap.ext; intro h'
    apply ContinuousMap.ext; intro q
    change A.ρ (h : G) (cG x ((h : G)⁻¹ * qpe (h', q)))
      = A.ρ (h : G) (cG x (qpe (h⁻¹ * h', q)))
    rw [hqa, hqa]
    congr 2
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]

/-- **Abstract cohomology transport across a coefficient iso** (technique-5
combine lemma): for any profinite-type group `H`, a `k`-linear iso of
representations `e : X ≅ Y` transports vanishing of the continuous cohomology of
the discrete model of `Y` to that of `X`.

Stated over an *abstract* iso `e` so that instantiating with the heavy
`resContIndIso` never forces `whnf` to project its intertwining field (which
diverges through the coinduction carriers); inside this lemma `e` is opaque, so
`discreteModelFunctor.mapIso e` and the `of_iso`/`mapIso` transport are purely
symbolic. -/
theorem isZero_continuousCohomology_discreteModel_of_iso {H : Type u} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] {X Y : Rep.{u} k H} (e : X ≅ Y) (i : ℕ)
    (h : IsZero (continuousCohomology i (discreteModel Y))) :
    IsZero (continuousCohomology i (discreteModel X)) := by
  have transIso := discreteModelFunctor.mapIso e
  rw [← discreteModelFunctor_obj] at h ⊢
  exact isZero_continuousCohomology_of_iso transIso i h

/-- **Continuous acyclicity of `res (contInd A)` over a closed subgroup**
(blueprint `foundations:ind-acyclic`, stability clause — the parent `-4-2`
deliverable consumed by the δ-iso assembly): for a profinite group `G`, a
discrete `G`-module `A`, every closed subgroup `H` and every `i ≥ 1`,
`Hⁱ_cont(H, res (contInd A)) = 0`.

Proof: transport `IsZero` across the restriction-stability isomorphism
`resContIndIso : Rep.res H.subtype (contInd A) ≅ contInd (restIndCoeff A H)` (via
the abstract combine lemma `isZero_continuousCohomology_discreteModel_of_iso`),
landing on the core continuous acyclicity `isZero_continuousCohomology_contInd`
for the profinite group `↥H` (a closed subgroup of a profinite group is
profinite: `CompactSpace ↥H` from `hHc`, the other profinite instances
automatic) and the discrete `H`-module `restIndCoeff A H`
(`isDiscrete_restIndCoeff`). -/
-- blueprint.tex foundations:ind-acyclic (restriction stability of continuous acyclicity)
theorem isZero_continuousCohomology_res_contInd (A : Rep.{u} k G) (hA : IsDiscrete A)
    (H : Subgroup G) (hHc : IsClosed (H : Set G)) (i : ℕ) (hi : 1 ≤ i) :
    IsZero (continuousCohomology i
      (discreteModel (Rep.res H.subtype (contInd A)))) := by
  have : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  exact isZero_continuousCohomology_discreteModel_of_iso (resContIndIso A hA H hHc) i
    (isZero_continuousCohomology_contInd (isDiscrete_restIndCoeff hA H) i hi)

end RestrictionStability

end DiscreteModel

end ContinuousCohomology
