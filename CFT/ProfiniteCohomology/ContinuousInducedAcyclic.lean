/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.ContinuousDimensionShift
import CFT.ProfiniteCohomology.ContinuousInducedRestrictionModule
import CFT.ProfiniteCohomology.FiniteGroupCohomology
import CFT.ProfiniteCohomology.TopologicalModels
import CFT.ProfiniteCohomology.ContinuousCohomologyBasic
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Part 1 (continuous model): acyclicity of the coinduced module

This module proves the **core acyclicity** of the blueprint node
`foundations:ind-acyclic` in the *continuous* / profinite setting, for a
profinite group acting on its own continuous coinduced module.

## Main result

* `CFT.ProfiniteCohomology.isZero_continuousCohomology_contInd` — for a profinite
  group `G` (`[CompactSpace G] [TotallyDisconnectedSpace G]`), a discrete
  `G`-module `B` (`IsDiscrete B`) and every `i ≥ 1`,
    `IsZero ((continuousCohomology k G i).obj (discreteModel (contInd B)))`.
  -- blueprint.tex foundations:ind-acyclic (core continuous acyclicity)

## Route (blueprint proof of `foundations:ind-acyclic`)

The blueprint argument runs the standard resolution `0 → B → X⁰ → X¹ → ⋯` with
`Xⁿ = Map(Gⁿ⁺¹, B)`; it is exact (contracting homotopy), each `Xⁿ` is induced,
and the complex iso `Xⁿ(G, contInd B)^G ≅ Xⁿ(G, B)` identifies the invariant
cochains, giving `Hⁿ_cont(G, contInd B) = 0` for `n ≥ 1`.

In Mathlib's continuous-cohomology formalism the standard resolution is exactly
the iterated coinduction functor
`ContinuousCohomology.I : Action (TopModuleCat k) G ⥤ Action (TopModuleCat k) G`,
`I(X) = C(G, X)` with the coinduction action, so the blueprint's contracting
homotopy is the *general* acyclicity of a coinduced coefficient
`ContinuousCohomology.Iobj X` (an extra-degeneracy / shift homotopy on the
homogeneous cochain complex).  We therefore reduce the deliverable to two
strictly smaller, self-contained facts:

* `discreteModelContIndIso` — the discrete model of `contInd B` agrees, as an
  object of `Action (TopModuleCat k) G`, with the Mathlib coinduced object
  `ContinuousCohomology.Iobj (discreteModel B)` (both carry `C(G, B)` with the
  coinduction action; for profinite `G` and discrete `B` the compact-open
  topology on `C(G, B)` is already discrete, so the underlying topological
  modules coincide).  [task `-2-1`]
* `isZero_continuousCohomology_Iobj` — the abstract acyclicity of a coinduced
  coefficient: `Hⁱ_cont(G, Iobj X) = 0` for `i ≥ 1`, via the contracting
  homotopy of the homogeneous cochain complex.  [task `-2-2`]

The main theorem is then the machine-checked glue: transport `IsZero` across the
functor image of the object iso.
-/

open CategoryTheory CategoryTheory.Limits

namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
/-! ### The equivariant coinduction multiplication `μ : I ⋙ I ⟶ I`

The extra-degeneracy contracting homotopy that makes `Iobj X` acyclic (task
`-2`) is built from the monad structure of Mathlib's coinduction functor
`ContinuousCohomology.I k G`.  We record here the monad **multiplication**
(diagonal)
  `μ_X : Iobj (Iobj X) ⟶ Iobj X`,  `f ↦ (g ↦ (f g) g)`
together with the two unit laws relating it to the unit `const`.  The naive
counit `f ↦ f 1` is *not* equivariant; the diagonal `μ` restores equivariance
(the key point over the session-1 dead end).

All continuity uses that a profinite group `G` is locally compact
(`CompactSpace G ⇒ LocallyCompactSpace G ⇒ LocallyCompactPair G _`), so
evaluation `C(G, Y) × G → Y` is continuous (`ContinuousEval`). -/

open ContinuousCohomology in
/-- The continuous `k`-linear **diagonal** underlying the coinduction
multiplication: `C(G, C(G, X)) →L[k] C(G, X)`, `f ↦ (g ↦ (f g) g)`.

Inner continuity of `g ↦ (f g) g` and outer continuity of `f ↦ (g ↦ (f g) g)`
both follow from continuity of evaluation on the locally compact group `G`. -/
-- blueprint.tex foundations:ind-acyclic (coinduction monad multiplication, diagonal)
noncomputable def coindMulHom (X : Action (TopModuleCat k) G) :
    (Iobj (Iobj X)).V ⟶ (Iobj X).V :=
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
lemma coindMulHom_hom_apply (X : Action (TopModuleCat k) G)
    (f : C(G, C(G, X.V))) (g : G) :
    (coindMulHom X).hom f g = (f g) g := rfl

open ContinuousCohomology in
/-- The **equivariant coinduction multiplication** at `X`
`μ_X : Iobj (Iobj X) ⟶ Iobj X` as a morphism of `G`-representations.

Equivariance closes definitionally: both sides of the action square unfold to
`(X.ρ g).hom ((f (g⁻¹ * x)) (g⁻¹ * x))`. -/
-- blueprint.tex foundations:ind-acyclic (equivariant coinduction multiplication)
noncomputable def coindMul (X : Action (TopModuleCat k) G) :
    Iobj (Iobj X) ⟶ Iobj X where
  hom := coindMulHom X
  comm g := by
    ext f x
    rfl

open ContinuousCohomology in
/-- The coinduction multiplication assembled into a natural transformation
`μ : I ⋙ I ⟶ I`. -/
-- blueprint.tex foundations:ind-acyclic (coinduction multiplication, natural transformation)
noncomputable def coindMulNatTrans : (I k G ⋙ I k G) ⟶ I k G where
  app X := coindMul X
  naturality {M N} φ := by
    ext f
    rfl

@[simp]
lemma coindMulNatTrans_app (X : Action (TopModuleCat k) G) :
    (coindMulNatTrans (k := k) (G := G)).app X = coindMul X := rfl

open ContinuousCohomology in
/-- **Left unit law** for the coinduction monad (unit fed into the *inner*
slot, i.e. `whiskerRight const I`): `I(η) ≫ μ = 𝟙`.  On `h : C(G, X)`,
`I(η)_X h = (g ↦ (g' ↦ h g))` and `μ_X` diagonalises back to `h`. -/
-- blueprint.tex foundations:ind-acyclic (coinduction monad left unit law)
lemma coindMul_map_const (X : Action (TopModuleCat k) G) :
    (I k G).map ((const k G).app X) ≫ coindMul X = 𝟙 ((I k G).obj X) := by
  ext h g
  rfl

open ContinuousCohomology in
/-- **Right unit law** for the coinduction monad (unit fed into the *outer*
slot, i.e. `whiskerLeft I const`): `η_I ≫ μ = 𝟙`.  On `h : C(G, X)`,
`η_{Iobj X} h = (g ↦ h)` (constant) and `μ_X` diagonalises back to `h`. -/
-- blueprint.tex foundations:ind-acyclic (coinduction monad right unit law)
lemma const_app_comp_coindMul (X : Action (TopModuleCat k) G) :
    (const k G).app ((I k G).obj X) ≫ coindMul X = 𝟙 ((I k G).obj X) := by
  ext h g
  rfl

/-! ### The extra-degeneracy contracting homotopy on the coinduced cobar complex

The cobar complex `K := (MultiInd.complex k G).asFunctor.obj (Iobj X)` has
`K.X n = (MultiInd.functor k G n).obj (Iobj X) = Iⁿ(IX) = Iⁿ⁺¹ X` and differential
`K.d n (n+1) = (MultiInd.d k G n).app (Iobj X)`; it is the cobar / cosimplicial
resolution of the *free* coinduction-monad object `Iobj X = I X` (monad
`(I, μ = coindMul, η = const)`).

Because `Iobj X = I X` is a **free** `I`-algebra with structure map
`coindMul X : I(I X) ⟶ I X`, the cobar resolution is contractible via the
*extra degeneracy* built from that algebra structure applied at the innermost
coordinate, i.e. `Iⁿ` applied to `coindMul X`.

One subtlety: `Iⁿ` and `I` do **not** commute definitionally for symbolic `n`, so
`(MultiInd.functor k G n).map (coindMul X)` has domain
`(functor n).obj (Iobj (Iobj X))` whereas `K.X (n+1) = I.obj ((functor n).obj (Iobj X))`.
These are the same object `Iⁿ⁺² X` but need the natural commuting isomorphism
`multiIndComm n : functor n ⋙ I ≅ I ⋙ functor n` to bridge them.

(The naive "outermost `μ`" homotopy `coindMul (functor n.obj (Iobj X))` type-checks
definitionally but is mathematically WRONG: the two-term sum reduces to `μ ≫ η`,
not `𝟙`. The correct extra degeneracy is the innermost/algebra one below.) -/

open ContinuousCohomology in
/-- The natural **commuting isomorphism** `Iⁿ ⋙ I ≅ I ⋙ Iⁿ` (`functor n ⋙ I ≅ I ⋙ functor n`),
by induction on `n` from the associator; needed to type the extra-degeneracy
homotopy on the coinduced cobar complex. -/
-- blueprint.tex foundations:ind-acyclic (commuting iso Iⁿ⋙I ≅ I⋙Iⁿ, extra-degeneracy plumbing)
noncomputable def multiIndComm :
    ∀ n, MultiInd.functor k G n ⋙ I k G ≅ I k G ⋙ MultiInd.functor k G n
  | 0 => Iso.refl _
  | n+1 => Functor.isoWhiskerRight (multiIndComm n) (I k G) ≪≫
      Functor.associator (I k G) (MultiInd.functor k G n) (I k G)

open ContinuousCohomology in
/-- The **extra-degeneracy contracting homotopy** on the coinduced cobar complex
`K := (MultiInd.complex k G).asFunctor.obj (Iobj X)`:
`coindExtra X n : K.X (n+1) ⟶ K.X n`, given by the free-algebra structure
`coindMul X` applied at the innermost coordinate through `functor n`, bridged by
`multiIndComm`. -/
-- blueprint.tex foundations:ind-acyclic (extra-degeneracy homotopy on the coinduced cobar complex)
noncomputable def coindExtra (X : Action (TopModuleCat k) G) (n : ℕ) :
    ((MultiInd.complex k G).asFunctor.obj (Iobj X)).X (n+1) ⟶
    ((MultiInd.complex k G).asFunctor.obj (Iobj X)).X n :=
  (multiIndComm n).hom.app (Iobj X) ≫ (MultiInd.functor k G n).map (coindMul X)

open ContinuousCohomology in
/-- The differential of the coinduced cobar complex `K` is the component of
`MultiInd.d` at `Iobj X`: `K.d n (n+1) = (MultiInd.d k G n).app (Iobj X)`.
Useful for unfolding the chain-homotopy identity. -/
-- blueprint.tex foundations:ind-acyclic (cobar differential = component of MultiInd.d)
lemma coindCobar_d (X : Action (TopModuleCat k) G) (n : ℕ) :
    ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d n (n+1)
      = (MultiInd.d k G n).app (Iobj X) := by
  show (CochainComplex.of.d (MultiInd.functor k G) (MultiInd.d k G) n (n+1)).app (Iobj X) = _
  rw [CochainComplex.of_d]

open ContinuousCohomology in
/-- `coindExtra` at degree `0` is just the free-algebra multiplication `coindMul`:
`multiIndComm 0 = Iso.refl` and `functor 0 = 𝟭`, so nothing bridges. -/
-- blueprint.tex foundations:ind-acyclic (extra degeneracy at degree 0 = μ)
lemma coindExtra_zero (X : Action (TopModuleCat k) G) :
    coindExtra X 0 = coindMul X := by
  simp only [coindExtra, multiIndComm, Iso.refl_hom, NatTrans.id_app]
  rfl

open ContinuousCohomology in
set_option backward.isDefEq.respectTransparency false in
/-- **Recursion for the extra degeneracy** (`R1`): `s_{n+1} = I(s_n)`.
The innermost-coordinate degeneracy at level `n+1` is the coinduction functor
applied to the level-`n` one.  Follows by unfolding `multiIndComm (n+1)` (whose
component is `I.map (multiIndComm n).hom.app` composed with the trivial
associator) and the fact that `functor (n+1) = functor n ⋙ I`. -/
-- blueprint.tex foundations:ind-acyclic (extra-degeneracy recursion s_{n+1} = I(s_n))
lemma coindExtra_succ (X : Action (TopModuleCat k) G) (n : ℕ) :
    coindExtra X (n+1) = (I k G).map (coindExtra X n) := by
  rw [coindExtra, coindExtra, Functor.map_comp]
  congr 1

open ContinuousCohomology in
/-- **Recursion for the cobar differential** (`R2`), morphism form:
`D_{n+1} = η_{K.X(n+1)} - I(D'_n)` where `η = const` and `D'_n = (MultiInd.d n).app`.
The subtraction's second operand is coerced (`by exact`) to the differential's
hom-type, since its domain `I.obj(K.X n)` is only defeq (not syntactically equal)
to `K.X(n+1)`.  Holds definitionally after `coindCobar_d` unfolds the left side
(the functor-category `sub` acts componentwise, and whiskering is componentwise
`const`/`I.map`). -/
-- blueprint.tex foundations:ind-acyclic (cobar differential recursion D_{n+1} = η - I(D_n))
lemma coindCobar_d_succ (X : Action (TopModuleCat k) G) (n : ℕ) :
    ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d (n+1) (n+1+1)
      = (const k G).app ((MultiInd.functor k G (n+1)).obj (Iobj X))
        - (by exact (I k G).map ((MultiInd.d k G n).app (Iobj X))) := by
  rw [coindCobar_d, MultiInd.d_succ]
  rfl

/-- Small additive-cancellation helper used in the inductive step of
`coindExtra_htpyId`: the two `η`-summands (equalised by naturality of the unit)
cancel, leaving `b - a`. -/
private lemma sub_collapse {C : Type*} [Category C] [Preadditive C] {A B : C}
    (t a b : A ⟶ B) : t - a - (t - b) = b - a := by abel

-- The `respectTransparency false` option is required so that `Preadditive.sub_comp`
-- and friends can rewrite through the `𝟭 ⟶ I`-component subtractions produced by
-- `coindCobar_d_succ`/`MultiInd.d_succ` (whose `HSub` sits at `𝟭.obj _`-typed homs,
-- only defeq to the plain hom type); this is exactly the technique `MultiInd.d_comp_d` uses.
set_option backward.isDefEq.respectTransparency false in
open ContinuousCohomology in
/-- **Signed extra-degeneracy identity** (the mathematical core).  On the
coinduced cobar complex `K := (MultiInd.complex k G).asFunctor.obj (Iobj X)`,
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
lemma coindExtra_htpyId (X : Action (TopModuleCat k) G) (n : ℕ) :
    ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d (n+1) (n+2) ≫ coindExtra X (n+1)
      - coindExtra X n ≫ ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d n (n+1)
      = (-1 : ℤ) ^ (n+1) • 𝟙 (((MultiInd.complex k G).asFunctor.obj (Iobj X)).X (n+1)) := by
  induction n with
  | zero =>
    change ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d (0+1) (0+1+1) ≫ coindExtra X (0+1)
        - coindExtra X 0 ≫ ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d 0 (0+1)
        = (-1 : ℤ) ^ (0+1) • 𝟙 ((I k G).obj (Iobj X))
    rw [coindCobar_d_succ X 0, coindExtra_succ X 0, coindExtra_zero,
        coindCobar_d, MultiInd.d_zero, Preadditive.sub_comp, ← Functor.map_comp]
    -- Right unit law `η ≫ μ = 𝟙` kills the second summand `I(η) ≫ I(μ)`.
    have hunit : (const k G).app (Iobj X) ≫ coindMul X = 𝟙 (Iobj X) :=
      const_app_comp_coindMul X
    -- Naturality of the unit `η` moves it across `μ`: `η ≫ I(μ) = μ ≫ η`.
    have nat : (const k G).app ((MultiInd.functor k G (0+1)).obj (Iobj X)) ≫ (I k G).map (coindMul X)
        = coindMul X ≫ (const k G).app (Iobj X) := ((const k G).naturality (coindMul X)).symm
    have hid : (I k G).map (𝟙 (Iobj X)) = 𝟙 ((I k G).obj (Iobj X)) :=
      CategoryTheory.Functor.map_id (I k G) (Iobj X)
    rw [nat, hunit, hid]
    rw [sub_right_comm, sub_self, zero_sub]
    simp only [zero_add, pow_one]
    rw [neg_one_smul]
  | succ n ih =>
    change ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d (n+1+1) (n+1+1+1) ≫ coindExtra X (n+1+1)
        - coindExtra X (n+1) ≫ ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d (n+1) (n+1+1)
        = (-1 : ℤ) ^ (n+1+1)
            • 𝟙 ((I k G).obj (((MultiInd.complex k G).asFunctor.obj (Iobj X)).X (n+1)))
    -- Normalise the sign on the right: `(-1)^(n+2) • 𝟙 = -((-1)^(n+1) • 𝟙)`.
    rw [pow_succ, mul_neg_one, neg_smul]
    -- Expand the two differentials (`D_{m+1} = η - I(D_m)`) and `s_{n+2} = I(s_{n+1})`.
    rw [coindCobar_d_succ X (n+1), coindCobar_d_succ X n, coindExtra_succ X (n+1),
        Preadditive.sub_comp, Preadditive.comp_sub]
    -- Naturality of the unit `η` equalises the two `η`-summands.
    have ncancel : (const k G).app ((MultiInd.functor k G (n+1+1)).obj (Iobj X))
          ≫ (I k G).map (coindExtra X (n+1))
        = coindExtra X (n+1) ≫ (const k G).app ((MultiInd.functor k G (n+1)).obj (Iobj X)) :=
      ((const k G).naturality (coindExtra X (n+1))).symm
    -- Factor the `I(D_n)`-summand through `I` via `s_{n+1} = I(s_n)`.
    have hT4 : coindExtra X (n+1) ≫ (I k G).map ((MultiInd.d k G n).app (Iobj X))
        = (I k G).map (coindExtra X n ≫ (MultiInd.d k G n).app (Iobj X)) := by
      rw [CategoryTheory.Functor.map_comp, ← coindExtra_succ]
    rw [ncancel, ← CategoryTheory.Functor.map_comp, hT4, sub_collapse, ← Functor.map_sub]
    -- Turn the cobar differentials back into `MultiInd.d` components and invoke the IH.
    have ihD : ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d (n+1) (n+1+1) ≫ coindExtra X (n+1)
        - coindExtra X n ≫ ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d n (n+1)
        = (-1 : ℤ) ^ (n+1) • 𝟙 (((MultiInd.complex k G).asFunctor.obj (Iobj X)).X (n+1)) := ih
    rw [coindCobar_d X (n+1), coindCobar_d X n] at ihD
    rw [← neg_sub, ihD, Functor.map_neg, Functor.map_zsmul, CategoryTheory.Functor.map_id]

open ContinuousCohomology in
/-- The **signed contracting homotopy** `h_n = (-1)ⁿ • s_n` on the coinduced
cobar complex.  This is the honest chain-homotopy operator that contracts `id`
in positive degrees; see `coindExtra_chainHomotopyId`. -/
-- blueprint.tex foundations:ind-acyclic (signed contracting homotopy h_n = (-1)ⁿ s_n)
noncomputable def coindExtraHtpy (X : Action (TopModuleCat k) G) (n : ℕ) :
    ((MultiInd.complex k G).asFunctor.obj (Iobj X)).X (n+1) ⟶
    ((MultiInd.complex k G).asFunctor.obj (Iobj X)).X n :=
  (-1 : ℤ) ^ n • coindExtra X n

open ContinuousCohomology in
/-- **Chain-homotopy identity in positive degrees** for the extra degeneracy
`coindExtra` on the coinduced cobar complex
`K := (MultiInd.complex k G).asFunctor.obj (Iobj X)`:
for every `n`, at cohomological degree `n+2 ≥ 2`,
`s ≫ d + d ≫ s = 𝟙`.  This makes the homology of `K` vanish in degrees `≥ 2`,
which (after applying the additive functor `invariants k G` and the
`embeddingUp'Add 1 1` degree shift) yields `Hⁱ_cont(G, Iobj X) = 0` for `i ≥ 1`.
The `n = 0` (degree-1) identity would need the non-equivariant counit and is not
required downstream. -/
-- blueprint.tex foundations:ind-acyclic (d∘h + h∘d = 𝟙 in positive degrees)
lemma coindExtra_chainHomotopyId (X : Action (TopModuleCat k) G) (n : ℕ) :
    coindExtraHtpy X (n+1) ≫ ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d (n+1) (n+2)
      + ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d (n+2) (n+3) ≫ coindExtraHtpy X (n+2)
      = 𝟙 (((MultiInd.complex k G).asFunctor.obj (Iobj X)).X (n+2)) := by
  change coindExtraHtpy X (n+1)
        ≫ ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d (n+1) (n+1+1)
      + ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d (n+1+1) (n+1+2)
          ≫ coindExtraHtpy X (n+1+1)
      = 𝟙 (((MultiInd.complex k G).asFunctor.obj (Iobj X)).X (n+1+1))
  have h := coindExtra_htpyId X (n+1)
  simp only [coindExtraHtpy, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  have e1 : (-1 : ℤ) ^ (n+1) + (-1 : ℤ) ^ (n+1+1) = 0 := by rw [pow_succ]; ring
  have e2 : (-1 : ℤ) ^ (n+1+1) * (-1 : ℤ) ^ (n+1+1) = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨n+1+1, rfl⟩
  rw [sub_eq_iff_eq_add] at h
  rw [h, smul_add, smul_smul, e2, one_smul,
    add_comm (𝟙 (((MultiInd.complex k G).asFunctor.obj (Iobj X)).X (n+1+1)))
      ((-1 : ℤ) ^ (n+1+1) • (coindExtra X (n+1)
        ≫ ((MultiInd.complex k G).asFunctor.obj (Iobj X)).d (n+1) (n+1+1))),
    ← add_assoc, ← add_smul, e1, zero_smul, zero_add]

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

open ContinuousCohomology in
/-- **Abstract acyclicity of a coinduced coefficient** (blueprint
`foundations:ind-acyclic`, contracting-homotopy step): for any topological
coefficient object `X`, the continuous cohomology of the Mathlib coinduced object
`ContinuousCohomology.Iobj X = C(G, X)` vanishes in positive degrees.

This is the Mathlib-formalism incarnation of the blueprint's exact standard
resolution: the homogeneous cochain complex of a coinduced module carries a
contracting homotopy (extra degeneracy / coordinate shift).

Proof: transport the positive-degree chain-homotopy identity
`coindExtra_chainHomotopyId` on the coinduced cobar complex `K` through the
additive functor `invariants k G` (an image of `d∘s + s∘d = 𝟙` in degrees `≥ 2`),
then feed it to `isZero_homology_of_contraction` for the shifted invariant
complex `homogeneousCochains k G`, whose degree-`(m+1)` differentials are
definitionally the `invariants`-images of `K`'s degree-`(m+2)` differentials
(via `mapHomologicalComplex` and the `embeddingUp'Add 1 1` restriction). -/
-- blueprint.tex foundations:ind-acyclic (coinduced acyclicity via contracting homotopy)
theorem isZero_continuousCohomology_Iobj (X : Action (TopModuleCat k) G) (i : ℕ)
    (hi : 1 ≤ i) :
    IsZero ((continuousCohomology k G i).obj (ContinuousCohomology.Iobj X)) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  -- `Hᵐ⁺¹_cont(G, Iobj X)` is the homology at `m+1` of the shifted invariant cobar complex.
  change IsZero (((homogeneousCochains k G).obj (Iobj X)).homology (m + 1))
  refine isZero_homology_of_contraction ((homogeneousCochains k G).obj (Iobj X))
    (i := m) (j := m + 1) (k := m + 2)
    ((invariants k G).map (coindExtraHtpy X (m + 1)))
    ((invariants k G).map (coindExtraHtpy X (m + 2))) ?_
  -- Transport the rep-level positive-degree homotopy identity through `invariants`.
  have h2 := congrArg (fun φ => (invariants k G).map φ) (coindExtra_chainHomotopyId X m)
  simp only [Functor.map_add, Functor.map_comp] at h2
  exact h2

/-- **Topological identification of the discrete coinduced model** (blueprint
`foundations:ind-acyclic` / `foundations:ind`): for a profinite group `G` and a
discrete `G`-module `B`, the discrete model `discreteModel (contInd B)` of the
continuous coinduced module agrees, as an object of `Action (TopModuleCat k) G`,
with Mathlib's coinduced object `ContinuousCohomology.Iobj (discreteModel B)`.

Both objects carry the module `C(G, B)` with the coinduction action
`(σ · x)(τ) = B.ρ σ (x (σ⁻¹ τ))`; the only difference is the topology on
`C(G, B)` (`discreteModel` uses the discrete topology `⊥`, `Iobj` the
compact-open topology).  For `G` compact profinite and `B` discrete every
continuous map `G → B` is locally constant with finite range, so the compact-open
topology on `C(G, B)` is itself discrete (cf. `isDiscrete_contInd`) and the
identity is a homeomorphism, giving the object isomorphism. -/
-- blueprint.tex foundations:ind-acyclic (discrete model = Mathlib coinduced object)
noncomputable def discreteModelContIndIso {B : Rep k G} (hB : IsDiscrete B) :
    discreteModel (contInd B) ≅ ContinuousCohomology.Iobj (discreteModel B) := by
  -- The underlying module of both objects is `C(G, B)` with `B` discrete and the
  -- *same* coinduction action; the discrete model uses the discrete topology on
  -- `C(G, B)` while `Iobj` uses the compact-open topology.  For `G` compact
  -- profinite and `B` discrete the compact-open topology on `C(G, B)` is itself
  -- discrete, so the identity linear map is a homeomorphism.
  haveI : DiscreteTopology ((discreteModel (contInd B)).V) := ⟨rfl⟩
  haveI : DiscreteTopology ((discreteModel B).V) := ⟨rfl⟩
  -- `C(G, B)` with the compact-open topology is discrete for `G` compact
  -- profinite and `B` discrete; supplied by the existing project instance
  -- `ContinuousMap.discreteTopology_continuousMap`.
  haveI : DiscreteTopology ((ContinuousCohomology.Iobj (discreteModel B)).V) :=
    inferInstance
  -- The identity as a continuous linear equivalence between the two topologies.
  let e : (discreteModel (contInd B)).V ≃L[k]
      (ContinuousCohomology.Iobj (discreteModel B)).V :=
    { LinearEquiv.refl k _ with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  refine Action.mkIso (TopModuleCat.ofIso e) (fun g => ?_)
  -- The action square commutes because both actions are the same coinduction
  -- formula `(σ · x)(τ) = B.ρ σ (x (σ⁻¹ τ))`.
  apply ConcreteCategory.ext
  refine ContinuousLinearMap.ext fun f => ?_
  ext τ
  rfl

/-- **Core continuous acyclicity of the coinduced module** (blueprint
`foundations:ind-acyclic`): for a profinite group `G`, a discrete `G`-module `B`
and every `i ≥ 1`, `Hⁱ_cont(G, contInd B) = 0`.

Proof: transport `IsZero` across the functor image of the object iso
`discreteModelContIndIso` from the abstract coinduced acyclicity
`isZero_continuousCohomology_Iobj`. -/
-- blueprint.tex foundations:ind-acyclic (core continuous acyclicity)
theorem isZero_continuousCohomology_contInd {B : Rep k G} (hB : IsDiscrete B)
    (i : ℕ) (hi : 1 ≤ i) :
    IsZero ((continuousCohomology k G i).obj (discreteModel (contInd B))) :=
  (isZero_continuousCohomology_Iobj (discreteModel B) i hi).of_iso
    ((continuousCohomology k G i).mapIso (discreteModelContIndIso hB))

section RestrictionStability

open ContinuousMap

variable [T2Space G]

set_option backward.isDefEq.respectTransparency false in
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
noncomputable def resContIndIso (A : Rep k G) (hA : IsDiscrete A)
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
    have hxcont : Continuous (x : G → A) := x.continuous
    have hn_open : IsOpen {p : G × G | (x (p.1 * p.2) : A) = x p.2} := by
      have hc : Continuous fun p : G × G => ((x (p.1 * p.2), x p.2) : A × A) :=
        (hxcont.comp (continuous_fst.mul continuous_snd)).prodMk (hxcont.comp continuous_snd)
      exact hc.isOpen_preimage {q : A × A | q.1 = q.2} (isOpen_discrete _)
    obtain ⟨u, v, huo, _, h1u, hunivv, hsubn⟩ :=
      generalized_tube_lemma (X := G) (Y := G) (isCompact_singleton (x := (1 : G)))
        isCompact_univ hn_open (by
          rintro ⟨w, τ⟩ ⟨hw, -⟩
          simp only [Set.mem_singleton_iff] at hw
          change (x (w * τ) : A) = x τ
          rw [hw, one_mul])
    have hV1 : (1 : G) ∈ u := h1u rfl
    have hVfix : ∀ w ∈ u, ∀ τ, (x (w * τ) : A) = x τ := fun w hw τ =>
      hsubn (Set.mk_mem_prod hw (hunivv (Set.mem_univ τ)))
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
        (⟨fun g => cR (y (qpe.symm g).1) (qpe.symm g).2, ?_⟩ : C(G, A))
      left_inv := fun (x : C(G, A)) => by
        apply ContinuousMap.ext; intro g
        change x (qpe ((qpe.symm g).1, (qpe.symm g).2)) = x g
        rw [Prod.mk.eta, Homeomorph.apply_symm_apply]
      right_inv := fun (y : C(H, restIndCoeff A H)) => by
        apply ContinuousMap.ext; intro h'; apply ContinuousMap.ext; intro q
        change cR (y (qpe.symm (qpe (h', q))).1) (qpe.symm (qpe (h', q))).2 = cR (y h') q
        rw [Homeomorph.symm_apply_apply] } ?_)
  · -- Continuity of the inverse `g ↦ (y (qpe.symm g).1) (qpe.symm g).2` into discrete `A`.
    refine Continuous.eval ?_ (continuous_snd.comp qpe.symm.continuous)
    exact continuous_le_rng bot_le
      ((map_continuous y).comp (continuous_fst.comp qpe.symm.continuous))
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
    (h : IsZero ((continuousCohomology k H i).obj (discreteModel Y))) :
    IsZero ((continuousCohomology k H i).obj (discreteModel X)) := by
  have transIso := discreteModelFunctor.mapIso e
  rw [← discreteModelFunctor_obj] at h ⊢
  exact h.of_iso ((continuousCohomology k H i).mapIso transIso)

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
    IsZero ((continuousCohomology k ↥H i).obj
      (discreteModel (Rep.res H.subtype (contInd A)))) := by
  haveI : CompactSpace ↥H := isCompact_iff_compactSpace.mp hHc.isCompact
  exact isZero_continuousCohomology_discreteModel_of_iso (resContIndIso A hA H hHc) i
    (isZero_continuousCohomology_contInd (isDiscrete_restIndCoeff hA H) i hi)

end RestrictionStability


end CFT.ProfiniteCohomology
