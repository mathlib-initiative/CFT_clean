/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.Basic
import CFT.Cup.CochainDescent
import CFT.Cup.DiagonalChain
import CFT.Cup.HomComplexConnecting
import CFT.Cup.TateConnectingCochain
import CFT.Foundations.Tate
import CFT.Foundations.DimensionShift
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

/-!
# The Tate cup product (`cup:tate`)

For a **finite** group `G`, this module states the existence and uniqueness of the
Tate cup product: the unique family of bilinear maps
`Ĥᵖ(G, A) × Ĥᵍ(G, B) → Ĥᵖ⁺ᵍ(G, C)`, `p, q ∈ ℤ`, defined for every pairing
`A × B → C` of `G`-modules, that is functorial, agrees with the degree-`0`
invariants pairing modulo norms in bidegree `(0, 0)`, and is compatible with the
Tate connecting maps in each slot; together with its associativity and
graded-commutativity in all integer degrees.

## Modelling choices

* A **pairing** `A × B → C` is a morphism `φ : A ⊗ B ⟶ C` in `Rep k G`, exactly
  as in `CFT.Cup.Basic` (monoidal tensor: carrier `TensorProduct k A B`, action
  `A.ρ.tprod B.ρ`).
* Each member of the cup family is modelled **categorically** as a `ModuleCat k`
  morphism out of the monoidal tensor product
  `Ĥᵖ(A) ⊗ Ĥᵍ(B) ⟶ Ĥᵖ⁺ᵍ(C)` (`ModuleCat` monoidal), so that the functoriality
  and `δ`-compatibility clauses are literal composition equalities against
  `CFT.Foundations.tateδ` and `tateCohomologyFunctor`.
* The degree-`0` clause is phrased through the norm-quotient surjection
  `CFT.Foundations.tateH0ToTateZero : H⁰(G, A) ⟶ Ĥ⁰(G, A)` (`Aᴳ ↠ Aᴳ/N_G A`) and
  the invariants pairing `invariantsCup` induced by `φ` on `Aᴳ × Bᴳ → Cᴳ`, as a
  commuting square — this is the faithful categorical reading of "induced by
  `Aᴳ × Bᴳ → Cᴳ` via the quotients `Ĥ⁰ = (-)ᴳ/N_G`".

## Main declarations

* `CFT.Cup.TateCupFamily` — the type of a global family `F`.
* `CFT.Cup.invariantsCup` — the degree-`0` invariants pairing
  `H⁰(A) ⊗ H⁰(B) ⟶ H⁰(C)` induced by a pairing (a genuine definition).
* `CFT.Cup.IsTateCup` — the four defining properties (i)–(iv).
* `CFT.Cup.exists_isTateCup` — existence half (assembled from `tateCupOfDiagonal`
  and its four `IsTateCup` clause lemmas in `CFT.Cup.CochainDescent`; no `sorry`
  of its own, axiom-clean once `cup-12-1`'s and `cup-12-2-3/4/5`'s sorrys land).
* `CFT.Cup.isTateCup_unique` — uniqueness half via dimension shifting
  (`sorry -- proof: cup-12-3`).
* `CFT.Cup.exists_unique_isTateCup` — existence + uniqueness `∃! F, IsTateCup F`
  (assembled from the two halves; no `sorry`).
* `CFT.Cup.tateCup` — the chosen family, defined via `Classical.choose`, with its
  spec `CFT.Cup.tateCup_isTateCup`.
* `CFT.Cup.IsGradedCommAt` — graded-commutativity at one bidegree (over all
  modules), the induction predicate for the dimension-shift steps.
* `CFT.Cup.isGradedCommAt_right_step` — second-slot dimension-shift step
  `(p, q + 1) ↔ (p, q)` for graded-commutativity (`sorry -- proof: cup-12-4-2-2`).
* `CFT.Cup.tateCup_graded_comm` — graded-commutativity, all integer degrees;
  assembled by double integer induction from the `(0,0)` base and the two
  reversible dimension-shift steps (`tateCup_graded_comm_left_step`,
  `isGradedCommAt_right_step`).
* `CFT.Cup.tateCup_assoc` — associativity (`sorry -- proof: cup-12-5`).

## Reuse

`cup:tate` is a `build` node. We consume the Tate-cohomology API of
`CFT.Foundations` (`tateCohomology`, `tateCohomologyFunctor`, `tateδ`,
`tateH0ToTateZero`) and the dimension-shifting API of
`CFT.Foundations.DimensionShift`; nothing here is redefined. `tateCup` is not
axiom-clean until `cup-12` lands.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed TensorProduct

namespace CFT.Cup

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` on the section variable instead — the same `Fintype.ofFinite`
-- datum, `local` so it does not leak downstream (as `CFT/Cup/TateNegTwoFirstFactor.lean` does).
noncomputable local instance fintypeOfFiniteTateBase : Fintype G :=
  Fintype.ofFinite G

/-! ## Pairings and the type of a Tate cup family -/

/-- A **pairing** `A × B → C` of `G`-modules: a morphism `A ⊗ B ⟶ C` in
`Rep k G`, with the monoidal tensor product (carrier `TensorProduct k A B`,
action `A.ρ.tprod B.ρ`). Same notion as in `CFT.Cup.Basic`. -/
-- blueprint.tex cup:tate (Prop. 2.13)
abbrev Pairing (A B C : Rep k G) : Type u := A ⊗ B ⟶ C

/-- The type of a global Tate cup family: for every pairing `φ : A ⊗ B ⟶ C` and
every bidegree `(p, q) ∈ ℤ²`, a `ModuleCat k` morphism
`Ĥᵖ(G, A) ⊗ Ĥᵍ(G, B) ⟶ Ĥᵖ⁺ᵍ(G, C)` out of the monoidal tensor product. -/
-- blueprint.tex cup:tate (Prop. 2.13)
abbrev TateCupFamily (k G : Type u) [CommRing k] [Group G] [Finite G] : Type (u + 1) :=
  ∀ (A B C : Rep k G), (A ⊗ B ⟶ C) → ∀ p q : ℤ,
    (tateCohomology A p ⊗ tateCohomology B q ⟶ tateCohomology C (p + q))

/-! ## The defining properties of the Tate cup product

The degree-`0` invariants pairing `invariantsCup` (and its underlying
`invariantsBilin`) used by clause (ii) below now lives in
`CFT.Cup.CochainDescent` (imported above), so that the existence-assembly step
(`exists_isTateCup`) can consume the `tateCupOfDiagonal_*` clause lemmas without
an import cycle. -/

/-- `IsTateCup F` bundles the four defining properties of a Tate cup family `F`
(blueprint `cup:tate` (i)–(iv)), for a **finite** group `G`.

* `functorial` — naturality in `A, B, C` against a commuting square of pairings.
* `degree_zero` — in bidegree `(0, 0)` the map is induced by the invariants
  pairing `Aᴳ × Bᴳ → Cᴳ` through the norm quotients `Ĥ⁰ = (-)ᴳ/N_G`.
* `delta_left` — `δ(α″ ∪ β) = (δα″) ∪ β` for a first-slot short exact sequence.
* `delta_right` — `(-1)ᵖ δ(α ∪ β″) = α ∪ (δβ″)` for a second-slot short exact
  sequence.

The degree bookkeeping `(p + q) + 1 = (p + 1) + q` (resp. `= p + (q + 1)`) is
absorbed by `eqToHom`; the sign `(-1)ᵖ` in `delta_right` is the `Linear k` scalar
action on `ModuleCat k` homs (`(-1 : k) ^ p.natAbs`, whose parity matches `p`). -/
-- blueprint.tex cup:tate (Prop. 2.13)
structure IsTateCup (F : TateCupFamily k G) : Prop where
  /-- (i) Functoriality: for a commuting square of pairings
  `(fA ⊗ fB) ≫ φ' = φ ≫ fC`, the cup family is natural in all three variables. -/
  functorial : ∀ {A B C A' B' C' : Rep k G} (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C')
    (φ : A ⊗ B ⟶ C) (φ' : A' ⊗ B' ⟶ C')
    (_ : MonoidalCategory.tensorHom fA fB ≫ φ' = φ ≫ fC) (p q : ℤ),
    MonoidalCategory.tensorHom ((tateCohomologyFunctor p).map fA)
        ((tateCohomologyFunctor q).map fB) ≫ F A' B' C' φ' p q =
      F A B C φ p q ≫ (tateCohomologyFunctor (p + q)).map fC
  /-- (ii) Degree-`(0,0)`: induced by `Aᴳ × Bᴳ → Cᴳ` through the norm quotients. -/
  degree_zero : ∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C),
    MonoidalCategory.tensorHom (CFT.Foundations.tateH0ToTateZero A)
        (CFT.Foundations.tateH0ToTateZero B) ≫ F A B C φ 0 0 =
      invariantsCup A B C φ ≫ CFT.Foundations.tateH0ToTateZero C
  /-- (iii) First-slot `δ`-compatibility: `δ(α″ ∪ β) = (δα″) ∪ β`. -/
  delta_left : ∀ {SA SC : ShortComplex (Rep k G)} (hSA : SA.ShortExact)
    (hSC : SC.ShortExact) (B : Rep k G)
    (φ : SA.X₂ ⊗ B ⟶ SC.X₂)
    (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (_hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ = φ' ≫ SC.f)
    (_hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'') (p q : ℤ),
    MonoidalCategory.tensorHom (TateCohomology.δ hSA p) (𝟙 (tateCohomology B q)) ≫
        F SA.X₁ B SC.X₁ φ' (p + 1) q =
      F SA.X₃ B SC.X₃ φ'' p q ≫ TateCohomology.δ hSC (p + q) ≫
        eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring])
  /-- (iv) Second-slot `δ`-compatibility: `(-1)ᵖ δ(α ∪ β″) = α ∪ (δβ″)`. -/
  delta_right : ∀ (A : Rep k G) {SB SC : ShortComplex (Rep k G)} (hSB : SB.ShortExact)
    (hSC : SC.ShortExact)
    (φ : A ⊗ SB.X₂ ⟶ SC.X₂)
    (φ' : A ⊗ SB.X₁ ⟶ SC.X₁) (φ'' : A ⊗ SB.X₃ ⟶ SC.X₃)
    (_hφ' : MonoidalCategory.tensorHom (𝟙 A) SB.f ≫ φ = φ' ≫ SC.f)
    (_hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom (𝟙 A) SB.g ≫ φ'') (p q : ℤ),
    ((-1 : k) ^ p.natAbs) •
        (F A SB.X₃ SC.X₃ φ'' p q ≫ TateCohomology.δ hSC (p + q) ≫
          eqToHom (by rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring])) =
      MonoidalCategory.tensorHom (𝟙 (tateCohomology A p)) (TateCohomology.δ hSB q) ≫
        F A SB.X₁ SC.X₁ φ' p (q + 1)

/-! ## Uniqueness base case: agreement in bidegree `(0, 0)` -/

/-- **Base case of Tate-cup uniqueness** (`cup:tate` (Prop. 2.13), bidegree
`(0, 0)`): any two families satisfying `IsTateCup` agree in bidegree `(0, 0)`.
Both families' `degree_zero` clauses equate
`(tateH0ToTateZero A ⊗ tateH0ToTateZero B) ≫ F ... 0 0` with the same right-hand
side `invariantsCup A B C φ ≫ tateH0ToTateZero C`; the left tensor factor is an
epimorphism (each `tateH0ToTateZero X` is epi by
`CFT.Foundations.tateTyingExactRight`, and a monoidal tensor of surjections is
surjective in `ModuleCat k` via `TensorProduct.map_surjective`), so it cancels on
the left. No added hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13): uniqueness, bidegree (0,0) base case
theorem isTateCup_agree_zero_zero (F F' : TateCupFamily k G)
    (hF : IsTateCup F) (hF' : IsTateCup F') (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    F A B C φ 0 0 = F' A B C φ 0 0 := by
  have hepiA : Epi (CFT.Foundations.tateH0ToTateZero A) :=
    (CFT.Foundations.tateTyingExactRight A).2
  have hepiB : Epi (CFT.Foundations.tateH0ToTateZero B) :=
    (CFT.Foundations.tateTyingExactRight B).2
  -- The tensor of the two epimorphisms is an epimorphism: surjective ⊗ surjective
  -- is surjective in `ModuleCat k`.
  have : Epi (MonoidalCategory.tensorHom (CFT.Foundations.tateH0ToTateZero A)
      (CFT.Foundations.tateH0ToTateZero B)) := by
    rw [ModuleCat.epi_iff_surjective]
    have hsurj := TensorProduct.map_surjective
      ((ModuleCat.epi_iff_surjective _).1 hepiA)
      ((ModuleCat.epi_iff_surjective _).1 hepiB)
    simpa only [ModuleCat.hom_tensorHom] using hsurj
  -- Both `degree_zero` clauses have the same right-hand side; cancel the epi.
  have h := hF.degree_zero A B C φ
  have h' := hF'.degree_zero A B C φ
  exact (cancel_epi (MonoidalCategory.tensorHom (CFT.Foundations.tateH0ToTateZero A)
      (CFT.Foundations.tateH0ToTateZero B))).1 (h.trans h'.symm)

/-- If the middle term `S.X₂` of a short exact sequence is Tate-acyclic in every
degree, the Tate connecting map `tateδ hS q` is an isomorphism in every degree
`q`. This is the abstract **dimension-shift** mechanism: with both neighbours of
the connecting map zero in the Tate long exact sequence, `δ` is mono (from
`tate_exact₃` with `Ĥᵍ(X₂) = 0`) and epi (from `tate_exact₁` with
`Ĥᵍ⁺¹(X₂) = 0`), hence iso. Cf. `CFT.Foundations.tateShiftUpStepIso'`, which is
the special case `S.X₂ = Ind_G(A)`. -/
-- blueprint.tex foundations:dim-shift; cup:tate (iv) uses this to shift degrees
theorem isIso_tateδ_of_acyclic_middle {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) (hac : ∀ n, IsZero (tateCohomology S.X₂ n))
    (q : ℤ) : IsIso (TateCohomology.δ hS q) := by
  have hmono : Mono (TateCohomology.δ hS q) :=
    (TateCohomology.exact₃ hS q).mono_g ((hac q).eq_of_src _ _)
  have hepi : Epi (TateCohomology.δ hS q) :=
    (TateCohomology.exact₁ hS q).epi_f ((hac (q + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The dimension-shift **isomorphism** `Ĥᵍ(S.X₃) ≅ Ĥᵍ⁺¹(S.X₁)` induced by the
Tate connecting map of a short exact sequence with Tate-acyclic middle term.
Bundled form of `isIso_tateδ_of_acyclic_middle`. -/
-- blueprint.tex foundations:dim-shift
noncomputable def tateδIsoOfAcyclicMiddle {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) (hac : ∀ n, IsZero (tateCohomology S.X₂ n))
    (q : ℤ) :
    tateCohomology S.X₃ q ≅ tateCohomology S.X₁ (q + 1) :=
  haveI := isIso_tateδ_of_acyclic_middle hS hac q
  asIso (TateCohomology.δ hS q)

/-! ## Dimension-shift pairings (`cup-12-3-2`)

The δ-compatibility clauses of `IsTateCup` are applied to the whole-group
dimension-shift short exact sequences
`0 → B → Ind_G(B) → shiftUp B → 0` (and the `shiftDown` analogue), tensored with
a fixed module `A`.  For this we need, from a pairing `φ : A ⊗ B ⟶ C`, compatible
pairings on the *induced* middle terms.  These are built from the
projection-formula isomorphisms `CFT.Foundations.indTensorSecondIso`
(`A ⊗ Ind_G B ≅ Ind_G (A ⊗ B)`) and `CFT.Foundations.indTensorFirstIso`
(`Ind_G A ⊗ B ≅ Ind_G (A ⊗ B)`), post-composed with `Ind_G(φ)`.

The induced pairings on the shifted terms `A ⊗ shiftUp B ⟶ shiftUp C` (resp.
`shiftDown`) and the ladder-commutativity lemmas across the two short exact
sequences are delivered below (`cup-12-3-2-1`): they use that `A ⊗ -` preserves
the defining cokernel (`tensorLeft A` / `tensorRight B` is a left adjoint of the
closed monoidal structure, so preserves colimits) and the universal property of
the kernel `shiftDown _ = ker(normHom _)`. -/

/-- **Induced middle pairing, second slot** (`cup-12-3-2`): from a pairing
`φ : A ⊗ B ⟶ C`, the pairing `A ⊗ Ind_G(B) ⟶ Ind_G(C)` on the middle term of the
second-slot dimension-shift sequence, obtained by transporting `Ind_G(φ)` along
the projection-formula isomorphism `A ⊗ Ind_G(B) ≅ Ind_G(A ⊗ B)`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); foundations:ind-acyclic (Prop. 1.10)
noncomputable def indPairingRight (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    A ⊗ CFT.Foundations.ind B ⟶ CFT.Foundations.ind C :=
  (CFT.Foundations.indTensorSecondIso A B).hom ≫ CFT.Foundations.indMap φ

/-- **Induced middle pairing, first slot** (`cup-12-3-2`): from a pairing
`φ : A ⊗ B ⟶ C`, the pairing `Ind_G(A) ⊗ B ⟶ Ind_G(C)` on the middle term of the
first-slot dimension-shift sequence, obtained by transporting `Ind_G(φ)` along
the projection-formula isomorphism `Ind_G(A) ⊗ B ≅ Ind_G(A ⊗ B)`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:ind-acyclic (Prop. 1.10)
noncomputable def indPairingLeft (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    CFT.Foundations.ind A ⊗ B ⟶ CFT.Foundations.ind C :=
  (CFT.Foundations.indTensorFirstIso A B).hom ≫ CFT.Foundations.indMap φ

-- Transparent wrappers (PORT_STANDARD.md §5): each is the composite of the projection-formula
-- iso's `hom` with `Ind_G(φ)`, nothing else.  Tagged so the ladder/associator squares below
-- (`shiftDown_assoc_mid_square`) need not unfold a plain `def` at `.implicit`.
attribute [implicit_reducible] indPairingRight indPairingLeft

/-! ### Shifted-term pairings and the ladder squares (`cup-12-3-2-1`)

We now transport a pairing `φ : A ⊗ B ⟶ C` to genuine pairings on the *shifted*
terms `shiftUp _` / `shiftDown _` of the whole-group dimension-shift short exact
sequences, together with the two commuting ladder squares (across the SES
injection and projection) that make them compatible with `φ`. The construction is
symmetric in the two tensor slots and dual between `shiftUp` (cokernel of the
constant inclusion) and `shiftDown` (kernel of the norm map). -/

section DimensionShiftPairings

open CFT.Foundations CategoryTheory.MonoidalCategory

-- `erw` (PORT_STANDARD.md rule 5): every `erw` left in this section survived
-- `python3 dashboard/tools/sweep_erw.py run --files CFT/Cup/Tate` (task port-cup-l11-1), which
-- demoted the other 24 to `rw`; for each survivor plain `rw` was tried and fails (the lemma is
-- stated at `Rep.Hom.hom`/`IntertwiningMap` coercion spellings the goal only matches up to defeq).

/-- **Projection-formula iso, first slot, on elements**: the underlying map of
`indTensorFirstIso A B` sends `x ⊗ b` (with `x : G → A`) to the function
`τ ↦ x τ ⊗ b`. This is the element-level content of `TensorProduct.piLeft`. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10)
theorem indTensorFirstIso_hom_apply (A B : Rep k G) (x : G → A) (b : B) (τ : G) :
    ((indTensorFirstIso A B).hom.hom (x ⊗ₜ[k] b)) τ = x τ ⊗ₜ[k] b := by
  rw [indTensorFirstIso, Rep.mkIso]
  rw [Rep.hom_ofHom, Representation.Equiv.toIntertwiningMap_mk',
    Representation.IntertwiningMap.coe_mk, TensorProduct.piLeft]
  erw [LinearEquiv.trans_apply]
  rw [LinearEquiv.trans_apply, TensorProduct.comm_tmul, piRight_apply, piRightHom_tmul,
    LinearEquiv.piCongrRight_apply, TensorProduct.comm_tmul]

/-- **Projection-formula iso, second slot, on elements**: the underlying map of
`indTensorSecondIso A B` sends `a ⊗ x` (with `x : G → B`) to the function
`τ ↦ a ⊗ x τ`. Derived from `indTensorFirstIso_hom_apply` and the braiding. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10)
theorem indTensorSecondIso_hom_apply (A B : Rep k G) (a : A) (x : G → B) (τ : G) :
    ((indTensorSecondIso A B).hom.hom (a ⊗ₜ[k] x)) τ = a ⊗ₜ[k] x τ := by
  rw [indTensorSecondIso]
  simp only [Iso.trans_hom, Rep.hom_comp, Functor.mapIso_hom,
    Representation.IntertwiningMap.comp_apply]
  rw [show (indFunctor.map (β_ B A).hom) = indMap (β_ B A).hom from rfl]
  rw [indMap_hom_apply]; erw [indTensorFirstIso_hom_apply]
  rw [Rep.hom_braiding]
  rw [Representation.Equiv.coe_toIntertwiningMap, Representation.TensorProduct.comm_apply]

omit [Finite G] in
/-- The constant-inclusion `shiftUpHom A` on elements: `a ↦ (τ ↦ a)`
(general-`k` form of `Foundations.shiftUpHom_hom_apply`). -/
-- blueprint.tex foundations:dim-shift (Prop.)
theorem shiftUpHom_hom_apply' (A : Rep k G) (a : A) (τ : G) :
    (shiftUpHom A).hom a τ = a := rfl

/-- `tensorRight B` preserves the cokernel of `shiftUpHom A` (it is naturally
isomorphic to the colimit-preserving `tensorLeft B` in the braided category). -/
instance tensorRightPreservesShiftUp (A B : Rep k G) :
    PreservesColimit (parallelPair (shiftUpHom A) 0) (tensorRight B) :=
  preservesColimit_of_natIso _ (BraidedCategory.tensorLeftIsoTensorRight B)

/-! #### `shiftUp`, second slot -/

/-- **(L2), second slot**: whiskering the constant-inclusion `shiftUpHom B` and
transporting along the projection-formula iso is the constant-inclusion of
`A ⊗ B`: `(A ◁ shiftUpHom B) ≫ (indTensorSecondIso A B).hom = shiftUpHom (A ⊗ B)`
(element check on `a ⊗ b`: both send it to the constant `τ ↦ a ⊗ b`). -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); foundations:dim-shift, foundations:ind-acyclic
theorem shiftUpHom_indTensorSecondIso (A B : Rep k G) :
    (A ◁ shiftUpHom B) ≫ (indTensorSecondIso A B).hom = shiftUpHom (A ⊗ B) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun a b => ?_
  funext τ
  rw [Rep.hom_comp]
  erw [Representation.IntertwiningMap.comp_apply, Rep.hom_whiskerLeft, LinearMap.lTensor_tmul,
    indTensorSecondIso_hom_apply]

/-- **First ladder square (SES injection `f`), second slot**:
`(A ◁ shiftUpHom B) ≫ indPairingRight A B C φ = φ ≫ shiftUpHom C`, i.e. the
middle-term induced pairing is compatible with the constant-inclusions and `φ`.
Proof: (L2) `shiftUpHom_indTensorSecondIso` then naturality of `shiftUpHom`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); foundations:dim-shift
theorem shiftUp_ladder_right_f (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    (A ◁ shiftUpHom B) ≫ indPairingRight A B C φ = φ ≫ shiftUpHom C := by
  rw [indPairingRight, ← Category.assoc, shiftUpHom_indTensorSecondIso,
    show indMap φ = indFunctor.map φ from rfl]
  exact shiftUpHom_naturality φ

/-- **Shifted-term pairing, second slot**: the pairing
`A ⊗ shiftUp B ⟶ shiftUp C` induced by `φ`, built via the universal property of
the cokernel `shiftUp _ = coker(shiftUpHom _)`. Since `tensorLeft A` preserves
colimits, `A ◁ cokernel.π (shiftUpHom B)` is a cokernel of `A ◁ shiftUpHom B`;
we `desc` the cofork `indPairingRight A B C φ ≫ cokernel.π (shiftUpHom C)`, whose
zero condition is the first ladder square. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); foundations:dim-shift
noncomputable def shiftUpPairingRight (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    A ⊗ shiftUp B ⟶ shiftUp C :=
  (isColimitOfHasCokernelOfPreservesColimit (tensorLeft A) (shiftUpHom B)).desc
    (CokernelCofork.ofπ (indPairingRight A B C φ ≫ cokernel.π (shiftUpHom C)) (by
        change (A ◁ shiftUpHom B) ≫ indPairingRight A B C φ ≫ cokernel.π (shiftUpHom C) = 0
        rw [← Category.assoc, shiftUp_ladder_right_f, Category.assoc, cokernel.condition,
          comp_zero]))

/-- **Second ladder square (SES projection `g`), second slot**:
`(A ◁ cokernel.π (shiftUpHom B)) ≫ shiftUpPairingRight A B C φ
  = indPairingRight A B C φ ≫ cokernel.π (shiftUpHom C)` (from `IsColimit.fac`). -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); foundations:dim-shift
theorem shiftUp_ladder_right_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    (A ◁ cokernel.π (shiftUpHom B)) ≫ shiftUpPairingRight A B C φ
      = indPairingRight A B C φ ≫ cokernel.π (shiftUpHom C) :=
  (isColimitOfHasCokernelOfPreservesColimit (tensorLeft A) (shiftUpHom B)).fac
    (CokernelCofork.ofπ (indPairingRight A B C φ ≫ cokernel.π (shiftUpHom C)) (by
        change (A ◁ shiftUpHom B) ≫ indPairingRight A B C φ ≫ cokernel.π (shiftUpHom C) = 0
        rw [← Category.assoc, shiftUp_ladder_right_f, Category.assoc, cokernel.condition,
          comp_zero]))
    WalkingParallelPair.one

/-! #### `shiftUp`, first slot -/

/-- **(L2), first slot**:
`(shiftUpHom A ▷ B) ≫ (indTensorFirstIso A B).hom = shiftUpHom (A ⊗ B)`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift, foundations:ind-acyclic
theorem shiftUpHom_indTensorFirstIso (A B : Rep k G) :
    (shiftUpHom A ▷ B) ≫ (indTensorFirstIso A B).hom = shiftUpHom (A ⊗ B) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun a b => ?_
  funext τ
  rw [Rep.hom_comp]
  erw [Representation.IntertwiningMap.comp_apply, Rep.hom_whiskerRight, LinearMap.rTensor_tmul,
    indTensorFirstIso_hom_apply]

/-- **First ladder square (SES injection `f`), first slot**:
`(shiftUpHom A ▷ B) ≫ indPairingLeft A B C φ = φ ≫ shiftUpHom C`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift
theorem shiftUp_ladder_left_f (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    (shiftUpHom A ▷ B) ≫ indPairingLeft A B C φ = φ ≫ shiftUpHom C := by
  rw [indPairingLeft, ← Category.assoc, shiftUpHom_indTensorFirstIso,
    show indMap φ = indFunctor.map φ from rfl]
  exact shiftUpHom_naturality φ

/-- **Shifted-term pairing, first slot**: `shiftUp A ⊗ B ⟶ shiftUp C` via the
universal property of the cokernel, using that `tensorRight B` preserves
colimits. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift
noncomputable def shiftUpPairingLeft (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    shiftUp A ⊗ B ⟶ shiftUp C :=
  (isColimitOfHasCokernelOfPreservesColimit (tensorRight B) (shiftUpHom A)).desc
    (CokernelCofork.ofπ (indPairingLeft A B C φ ≫ cokernel.π (shiftUpHom C)) (by
        change (shiftUpHom A ▷ B) ≫ indPairingLeft A B C φ ≫ cokernel.π (shiftUpHom C) = 0
        rw [← Category.assoc, shiftUp_ladder_left_f, Category.assoc, cokernel.condition,
          comp_zero]))

/-- **Second ladder square (SES projection `g`), first slot**. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift
theorem shiftUp_ladder_left_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    (cokernel.π (shiftUpHom A) ▷ B) ≫ shiftUpPairingLeft A B C φ
      = indPairingLeft A B C φ ≫ cokernel.π (shiftUpHom C) :=
  (isColimitOfHasCokernelOfPreservesColimit (tensorRight B) (shiftUpHom A)).fac
    (CokernelCofork.ofπ (indPairingLeft A B C φ ≫ cokernel.π (shiftUpHom C)) (by
        change (shiftUpHom A ▷ B) ≫ indPairingLeft A B C φ ≫ cokernel.π (shiftUpHom C) = 0
        rw [← Category.assoc, shiftUp_ladder_left_f, Category.assoc, cokernel.condition,
          comp_zero]))
    WalkingParallelPair.one

/-! #### `shiftDown`, second slot -/

/-- **(L2)-down, second slot**: transporting along the projection-formula iso and
then the norm map is `A ◁ normHom B`:
`(indTensorSecondIso A B).hom ≫ normHom (A ⊗ B) = A ◁ normHom B` (element check:
`Σ_σ a ⊗ x σ = a ⊗ Σ_σ x σ`). -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); foundations:dim-shift, foundations:ind-acyclic
theorem indTensorSecondIso_normHom (A B : Rep k G) :
    (indTensorSecondIso A B).hom ≫ normHom (A ⊗ B) = A ◁ normHom B := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun a x => ?_
  rw [Rep.hom_comp]
  erw [Representation.IntertwiningMap.comp_apply]
  rw [normHom_hom_apply, Rep.hom_whiskerLeft]
  erw [LinearMap.lTensor_tmul, normHom_hom_apply]
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [indTensorSecondIso_hom_apply]

/-- **Projection ladder square, second slot (`shiftDown`)**:
`indPairingRight A B C φ ≫ normHom C = (A ◁ normHom B) ≫ φ`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); foundations:dim-shift
theorem shiftDown_ladder_right_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    indPairingRight A B C φ ≫ normHom C = (A ◁ normHom B) ≫ φ := by
  rw [indPairingRight, Category.assoc, indMap_comp_normHom, ← Category.assoc,
    indTensorSecondIso_normHom]

/-- Auxiliary zero-condition for the `shiftDown` second-slot kernel lift:
`((A ◁ kernel.ι (normHom B)) ≫ indPairingRight A B C φ) ≫ normHom C = 0`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); foundations:dim-shift
theorem shiftDownPairingRight_aux (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    ((A ◁ kernel.ι (normHom B)) ≫ indPairingRight A B C φ) ≫ normHom C = 0 := by
  rw [Category.assoc, shiftDown_ladder_right_g, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, kernel.condition,
    MonoidalPreadditive.whiskerLeft_zero, zero_comp]

/-- **Shifted-term pairing, second slot (`shiftDown`)**: `A ⊗ shiftDown B ⟶
shiftDown C` via the universal property of the kernel `shiftDown _ = ker(normHom
_)`: the zero condition is `shiftDownPairingRight_aux`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); foundations:dim-shift
noncomputable def shiftDownPairingRight (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    A ⊗ shiftDown B ⟶ shiftDown C :=
  kernel.lift (normHom C) ((A ◁ kernel.ι (normHom B)) ≫ indPairingRight A B C φ)
    (shiftDownPairingRight_aux A B C φ)

/-- **Injection ladder square, second slot (`shiftDown`)**:
`shiftDownPairingRight A B C φ ≫ kernel.ι (normHom C)
  = (A ◁ kernel.ι (normHom B)) ≫ indPairingRight A B C φ` (from `kernel.lift_ι`). -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); foundations:dim-shift
theorem shiftDown_ladder_right_f (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    shiftDownPairingRight A B C φ ≫ kernel.ι (normHom C)
      = (A ◁ kernel.ι (normHom B)) ≫ indPairingRight A B C φ :=
  kernel.lift_ι _ _ _

/-! #### `shiftDown`, first slot -/

/-- **(L2)-down, first slot**:
`(indTensorFirstIso A B).hom ≫ normHom (A ⊗ B) = normHom A ▷ B`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift, foundations:ind-acyclic
theorem indTensorFirstIso_normHom (A B : Rep k G) :
    (indTensorFirstIso A B).hom ≫ normHom (A ⊗ B) = normHom A ▷ B := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun x b => ?_
  rw [Rep.hom_comp]
  erw [Representation.IntertwiningMap.comp_apply]
  rw [normHom_hom_apply, Rep.hom_whiskerRight]
  erw [LinearMap.rTensor_tmul, normHom_hom_apply]
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [indTensorFirstIso_hom_apply]

/-- **Projection ladder square, first slot (`shiftDown`)**:
`indPairingLeft A B C φ ≫ normHom C = (normHom A ▷ B) ≫ φ`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift
theorem shiftDown_ladder_left_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    indPairingLeft A B C φ ≫ normHom C = (normHom A ▷ B) ≫ φ := by
  rw [indPairingLeft, Category.assoc, indMap_comp_normHom, ← Category.assoc,
    indTensorFirstIso_normHom]

/-- Auxiliary zero-condition for the `shiftDown` first-slot kernel lift. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift
theorem shiftDownPairingLeft_aux (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    ((kernel.ι (normHom A) ▷ B) ≫ indPairingLeft A B C φ) ≫ normHom C = 0 := by
  rw [Category.assoc, shiftDown_ladder_left_g, ← Category.assoc,
    ← MonoidalCategory.comp_whiskerRight, kernel.condition,
    MonoidalPreadditive.zero_whiskerRight, zero_comp]

/-- **Shifted-term pairing, first slot (`shiftDown`)**:
`shiftDown A ⊗ B ⟶ shiftDown C` via the universal property of the kernel. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift
noncomputable def shiftDownPairingLeft (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    shiftDown A ⊗ B ⟶ shiftDown C :=
  kernel.lift (normHom C) ((kernel.ι (normHom A) ▷ B) ≫ indPairingLeft A B C φ)
    (shiftDownPairingLeft_aux A B C φ)

/-- **Injection ladder square, first slot (`shiftDown`)** (from `kernel.lift_ι`). -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift
theorem shiftDown_ladder_left_f (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    shiftDownPairingLeft A B C φ ≫ kernel.ι (normHom C)
      = (kernel.ι (normHom A) ▷ B) ≫ indPairingLeft A B C φ :=
  kernel.lift_ι _ _ _

/-- **Induced-term associator square, middle-slot** (`cup-12-5-3-1-1-1`). The
`Rep k G`-morphism identity on the *induced* middle terms reconciling the two
induced-pairing routes for the middle slot `B` through the associator. Both
composites are morphisms `(A ⊗ ind B) ⊗ C ⟶ ind (A ⊗ (B ⊗ C))`. On the LEFT the
shift enters through the inner cup `A ⌣ B` (`indPairingRight`, `B` the second
factor) then the outer cup `(A ⊗ B) ⌣ C` (`indPairingLeft`, `A ⊗ B` the first
factor), post-composed with `Ind_G((α_ A B C).hom)`; on the RIGHT it is the
associator `α_ A (ind B) C` then the inner cup `B ⌣ C` (`indPairingLeft`) then
the outer cup `A ⌣ (B ⊗ C)` (`indPairingRight`). Both sides send `(a ⊗ x) ⊗ c`
(with `x : G → B`) to the function `τ ↦ a ⊗ (x τ ⊗ c)`, so they agree. This is
the induced-term square that `shiftUp_assoc_mid_square` (`cup-12-5-3-1-1`)
reduces to after precomposing with the (epi) tensored cokernel projections. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, middle-slot induced square
theorem indPairing_assoc_mid_square (A B C : Rep k G) :
    ((indPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) ▷ C) ≫
        indPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) ≫
          indMap (α_ A B C).hom
      = (α_ A (ind B) C).hom ≫
          (A ◁ indPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G))) ≫
            indPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun ab c => ?_
  induction ab using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [TensorProduct.add_tmul, map_add, hu, hv]
  | tmul a x =>
    funext τ
    have hR : (α_ A (ind B) C).hom.hom ((a ⊗ₜ[k] x) ⊗ₜ[k] c) = a ⊗ₜ[k] (x ⊗ₜ[k] c) := rfl
    simp only [indPairingRight, indPairingLeft, Rep.hom_comp, Rep.hom_whiskerRight,
      Rep.hom_whiskerLeft, Rep.hom_id, Representation.IntertwiningMap.coe_toLinearMap,
      Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.id_apply,
      indMap_hom_apply, hR]
    rw [Representation.IntertwiningMap.rTensor_apply,
      Representation.IntertwiningMap.lTensor_apply]
    simp only [Representation.IntertwiningMap.comp_apply]
    rw [indTensorSecondIso_hom_apply, indTensorFirstIso_hom_apply]
    erw [indTensorSecondIso_hom_apply, indTensorFirstIso_hom_apply]
    rfl

/-! #### Braiding-compatibility of the first- and second-slot shifted pairings

(`cup-12-4-3-1-1`).  The load-bearing middle identity is braiding-naturality of
the projection-formula isomorphisms: `indTensorFirstIso A B` (used to build the
first-slot induced pairing) equals `indTensorSecondIso B A` (the second-slot
one) conjugated by the braiding.  Descending through the cokernel (`shiftUp`) and
kernel (`shiftDown`) universal properties gives the two shifted-pairing
braiding-compatibilities, the prerequisite for the first-slot
graded-commutativity shift step `cup-12-4-3-1`. -/

omit [Finite G] in
/-- **Braiding-naturality of the projection-formula isomorphisms**
(`cup-12-4-3-1-1`): `(indTensorFirstIso A B).hom` (`Ind_G A ⊗ B ≅ Ind_G(A ⊗ B)`)
agrees with the second-slot iso `indTensorSecondIso B A` conjugated by the
braiding and `Ind_G` of the braiding. Both send `x ⊗ b` to `τ ↦ x τ ⊗ b`; here we
reduce to the symmetric-category axioms (`SymmetricCategory.symmetry`) plus
functoriality of `Ind_G`, using the definition
`indTensorSecondIso B A = β_ B (ind A) ≪≫ indTensorFirstIso A B ≪≫ indMap (β_ A B)`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii),(iv); foundations:ind-acyclic (Prop. 1.10)
theorem indMap_id (A : Rep k G) : indMap (𝟙 A) = 𝟙 (ind A) := by
  apply Rep.hom_ext; ext x; funext τ; simp

omit [Finite G] in
/-- Functoriality of `Ind_G` on morphisms: `indMap (f ≫ g) = indMap f ≫ indMap g`
(the `indMap`-level restatement of `indFunctor.map_comp`). -/
theorem indMap_comp' {A B C : Rep k G} (f : A ⟶ B) (g : B ⟶ C) :
    indMap (f ≫ g) = indMap f ≫ indMap g := by
  apply Rep.hom_ext; ext x; funext τ; simp

-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift, foundations:ind-acyclic
/-- **First-slot `shiftUp` pairing at the identity is an isomorphism**
(`cup-12-5-2-1-2-2-1-1-3-3-1`): the induced map `shiftUp A ⊗ B ⟶ shiftUp (A ⊗ B)`
of `shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))` is an iso. It is the map induced on
cokernels of the first-slot dimension-shift ladder whose left vertical map is
`𝟙 (A ⊗ B)` and whose middle vertical map is
`indPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B)) = (indTensorFirstIso A B).hom` (since
`indMap 𝟙 = 𝟙`), an iso; the (short-five) induced cokernel map is therefore an iso.
We build the explicit inverse via `cokernel.desc` of the reverse ladder using the
middle iso's inverse, checking both composites by epi-cancellation of the cokernel
projections. -/
theorem isIso_shiftUpPairingLeft_id (A B : Rep k G) :
    IsIso (shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))) := by
  -- the middle vertical map is the projection-formula iso, hence an iso
  have hi : indPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B)) = (indTensorFirstIso A B).hom := by
    rw [indPairingLeft, indMap_id, Category.comp_id]
  have hii : IsIso (indPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))) := by rw [hi]; infer_instance
  set i := indPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B)) with hidef
  refine ⟨cokernel.desc (shiftUpHom (A ⊗ B))
      (inv i ≫ (cokernel.π (shiftUpHom A) ▷ B)) ?_, ?_, ?_⟩
  · -- zero condition for the reverse `cokernel.desc`
    have hf := shiftUp_ladder_left_f A B (A ⊗ B) (𝟙 (A ⊗ B))
    rw [Category.id_comp] at hf
    rw [← hf, Category.assoc, IsIso.hom_inv_id_assoc,
      ← MonoidalCategory.comp_whiskerRight, cokernel.condition,
      MonoidalPreadditive.zero_whiskerRight]
  · -- forward ≫ inverse = 𝟙, checked after the cokernel projection (epi)
    apply Cofork.IsColimit.hom_ext
      (isColimitOfHasCokernelOfPreservesColimit (tensorRight B) (shiftUpHom A))
    change (cokernel.π (shiftUpHom A) ▷ B) ≫ _ = (cokernel.π (shiftUpHom A) ▷ B) ≫ _
    -- `shiftUp X` (`implicit_reducible`) vs the projection's codomain `cokernel (shiftUpHom X)`
    rw (transparency := .implicit) [Category.comp_id]
    rw [reassoc_of% (shiftUp_ladder_left_g A B (A ⊗ B) (𝟙 (A ⊗ B))),
      cokernel.π_desc, IsIso.hom_inv_id_assoc]
  · -- inverse ≫ forward = 𝟙, checked after the cokernel projection (epi)
    apply (cancel_epi (cokernel.π (shiftUpHom (A ⊗ B)))).1
    -- `shiftUp X` (`implicit_reducible`) vs the projection's codomain `cokernel (shiftUpHom X)`
    rw (transparency := .implicit) [Category.comp_id]
    rw [← Category.assoc, cokernel.π_desc, Category.assoc,
      shiftUp_ladder_left_g A B (A ⊗ B) (𝟙 (A ⊗ B)), IsIso.inv_hom_id_assoc]

open Classical in
/-- The `k`-splitting of the underlying `ModuleCat k` sequence of
`Foundations.shiftDownShortComplex A`: the norm map `normHom A` is split by the
coordinate inclusion at `1 ∈ G`, since `ν (single 1 a) = a`
(`Foundations.normHom_comp_single`). Mirror of `shiftUpForgetSplitting`
(GradedCommShift.lean), but built from a *section* of `g = normHom A` via
`ShortComplex.Splitting.ofExactOfSection`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift
private noncomputable def shiftDownForgetSplitting (A : Rep k G) :
    ((Foundations.shiftDownShortComplex A).map
        (forget₂ (Rep k G) (ModuleCat k))).Splitting :=
  ShortComplex.Splitting.ofExactOfSection
    ((Foundations.shiftDownShortComplex A).map (forget₂ (Rep k G) (ModuleCat k)))
    ((Foundations.shiftDownShortComplex_shortExact A).map_of_exact _).exact
    (ModuleCat.ofHom (LinearMap.single k (fun _ : G => A.V) (1 : G)))
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change ((Foundations.shiftDownShortComplex A).map
          (forget₂ (Rep k G) (ModuleCat k))).g.hom
            (LinearMap.single k (fun _ : G => A.V) (1 : G) a) = a
      rw [ShortComplex.map_g, Rep.forget₂_moduleCat_map]
      exact Foundations.normHom_hom_single A (1 : G) a)
    ((Foundations.shiftDownShortComplex_shortExact A).map_of_exact _).mono_f

/-- **Tensor-exactness of the negative dimension-shift sequence, right slot.**
Tensoring the `k`-split kernel sequence `0 → shiftDown A → Ind_G A → A → 0` by a
fixed `B` keeps it short exact in `Rep k G`. Mirror of
`shiftUpTensorRight_shortExact` (GradedCommShift.lean); proved by reflecting
short-exactness through the faithful exact `forget₂` after mapping the
`k`-splitting (`shiftDownForgetSplitting`) through the additive functor `- ⊗ B`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift; cup:assoc-comm
private theorem shiftDownTensorRight_shortExact (A B : Rep k G) :
    ((Foundations.shiftDownShortComplex A).map (tensorRight B)).ShortExact := by
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep k G) (ModuleCat k))
  have e : tensorRight B ⋙ forget₂ (Rep k G) (ModuleCat k) ≅
      forget₂ (Rep k G) (ModuleCat k) ⋙ tensorRight (ModuleCat.of k B.V) :=
    NatIso.ofComponents (fun X => Iso.refl _) (by
      intro X Y f
      simp only [Iso.refl_hom]
      rfl)
  have sT := (shiftDownForgetSplitting A).map (tensorRight (ModuleCat.of k B.V))
  exact (sT.ofIso ((Foundations.shiftDownShortComplex A).mapNatIso e).symm).shortExact

/-- **First-slot `shiftDown` pairing at the identity is an isomorphism**
(`cup-12-5-2-2-1-4-3-2-1`): the shift-DOWN mirror of `isIso_shiftUpPairingLeft_id`.
The induced map `shiftDown A ⊗ B ⟶ shiftDown (A ⊗ B)` of
`shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))` is the left vertical of a morphism
of short exact sequences: Row 1 = `(shiftDownShortComplex A).map (tensorRight B)`
(short exact by `shiftDownTensorRight_shortExact`), Row 2 =
`shiftDownShortComplex (A ⊗ B)`; the two squares are `shiftDown_ladder_left_f`
(injection) and `shiftDown_ladder_left_g` (projection). The middle vertical is
`indPairingLeft A B (A ⊗ B) (𝟙) = (indTensorFirstIso A B).hom` (an iso, since
`indMap 𝟙 = 𝟙`) and the right vertical is `𝟙 (A ⊗ B)`. The short-five lemma then
gives that the left vertical is an iso; concretely we show it is both mono
(a factor of the mono `Row1.f ≫ τ₂`) and epi (`ShortComplex.epi_of_mono_of_epi_of_mono`),
hence iso in the balanced (abelian) category `Rep k G`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift
theorem isIso_shiftDownPairingLeft_id (A B : Rep k G) :
    IsIso (shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))) := by
  -- the middle vertical map is the projection-formula iso, hence an iso
  have hi : indPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B)) = (indTensorFirstIso A B).hom := by
    rw [indPairingLeft, indMap_id, Category.comp_id]
  have hτ₂ : IsIso (indPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))) := by rw [hi]; infer_instance
  -- the two rows of the ladder
  have hR1 := shiftDownTensorRight_shortExact A B
  have hR2 := Foundations.shiftDownShortComplex_shortExact (A ⊗ B)
  -- the morphism of short complexes; τ₁ is the map we want to prove is an iso
  let φ : (Foundations.shiftDownShortComplex A).map (tensorRight B) ⟶
      Foundations.shiftDownShortComplex (A ⊗ B) :=
    { τ₁ := shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))
      τ₂ := indPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))
      τ₃ := 𝟙 (A ⊗ B)
      comm₁₂ := by
        change shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B)) ≫ kernel.ι (normHom (A ⊗ B))
            = (kernel.ι (normHom A) ▷ B) ≫ indPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B))
        exact shiftDown_ladder_left_f A B (A ⊗ B) (𝟙 (A ⊗ B))
      comm₂₃ := by
        change indPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B)) ≫ normHom (A ⊗ B)
            = (normHom A ▷ B) ≫ 𝟙 (A ⊗ B)
        exact shiftDown_ladder_left_g A B (A ⊗ B) (𝟙 (A ⊗ B)) }
  have hτ₂' : IsIso φ.τ₂ := hτ₂
  have hτ₃ : IsIso φ.τ₃ := inferInstanceAs (IsIso (𝟙 (A ⊗ B)))
  have : Mono ((Foundations.shiftDownShortComplex A).map (tensorRight B)).f := hR1.mono_f
  -- `τ₁` is mono: it is a left factor of the mono `Row1.f ≫ τ₂`
  have hmono : Mono φ.τ₁ := by
    have h1 : Mono (φ.τ₁ ≫ (Foundations.shiftDownShortComplex (A ⊗ B)).f) := by
      rw [φ.comm₁₂]; infer_instance
    exact mono_of_mono φ.τ₁ (Foundations.shiftDownShortComplex (A ⊗ B)).f
  -- `τ₁` is epi by the (short) five lemma
  have hepi : Epi φ.τ₁ :=
    ShortComplex.epi_of_mono_of_epi_of_mono φ hR1.exact hR2.mono_f inferInstance inferInstance
  exact isIso_of_mono_of_epi φ.τ₁

theorem indTensorFirstIso_braiding (A B : Rep k G) :
    (indTensorFirstIso A B).hom =
      (β_ (ind A) B).hom ≫ (indTensorSecondIso B A).hom ≫ indMap (β_ B A).hom := by
  have hc : indMap (β_ A B).hom ≫ indMap (β_ B A).hom = 𝟙 (ind (A ⊗ B)) := by
    rw [← indMap_comp', SymmetricCategory.symmetry, indMap_id]
  rw [indTensorSecondIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, indFunctor_map, Category.assoc,
    SymmetricCategory.symmetry_assoc]
  rw [hc, Category.comp_id]

/-- **Braiding-compatibility of the induced middle pairings** (`cup-12-4-3-1-1`):
the first-slot induced pairing `indPairingLeft A B C φ` equals the second-slot
induced pairing of the braided pairing `(β_ B A).hom ≫ φ`, conjugated by the
braiding. Immediate from `indTensorFirstIso_braiding` and functoriality of `Ind_G`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii),(iv)
theorem indPairingLeft_braiding (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    indPairingLeft A B C φ =
      (β_ (ind A) B).hom ≫ indPairingRight B A C ((β_ B A).hom ≫ φ) := by
  rw [indPairingLeft, indPairingRight, indTensorFirstIso_braiding, indMap_comp']
  simp only [Category.assoc]

/-- **Braiding-compatibility of the first-slot `shiftUp` pairing**
(`cup-12-4-3-1-1`): `shiftUpPairingLeft A B C φ` (on `shiftUp A ⊗ B ⟶ shiftUp C`)
equals the second-slot `shiftUp` pairing of the braided pairing, conjugated by the
braiding. Proved by the cokernel universal property (`tensorRight B` preserves the
defining cokernel), descending the middle identity `indPairingLeft_braiding`
through the ladder squares `shiftUp_ladder_left_g`/`shiftUp_ladder_right_g` and
braiding-naturality of `cokernel.π (shiftUpHom A) ▷ B`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii),(iv); cup:assoc-comm
theorem shiftUpPairingLeft_braiding (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    shiftUpPairingLeft A B C φ =
      (β_ (shiftUp A) B).hom ≫ shiftUpPairingRight B A C ((β_ B A).hom ≫ φ) := by
  refine Cofork.IsColimit.hom_ext
    (isColimitOfHasCokernelOfPreservesColimit (tensorRight B) (shiftUpHom A)) ?_
  have hnat : (cokernel.π (shiftUpHom A) ▷ B) ≫
        (β_ (shiftUp A) B).hom ≫ shiftUpPairingRight B A C ((β_ B A).hom ≫ φ)
      = (β_ (ind A) B).hom ≫
        (B ◁ cokernel.π (shiftUpHom A)) ≫ shiftUpPairingRight B A C ((β_ B A).hom ≫ φ) :=
    BraidedCategory.braiding_naturality_left_assoc (cokernel.π (shiftUpHom A)) B _
  change (cokernel.π (shiftUpHom A) ▷ B) ≫ shiftUpPairingLeft A B C φ
      = (cokernel.π (shiftUpHom A) ▷ B) ≫
        ((β_ (shiftUp A) B).hom ≫ shiftUpPairingRight B A C ((β_ B A).hom ≫ φ))
  rw [hnat, shiftUp_ladder_right_g, shiftUp_ladder_left_g, indPairingLeft_braiding]
  exact Category.assoc _ _ _

/-- **Braiding-compatibility of the first-slot `shiftDown` pairing**
(`cup-12-4-3-1-1`): `shiftDownPairingLeft A B C φ` (on
`shiftDown A ⊗ B ⟶ shiftDown C`) equals the second-slot `shiftDown` pairing of the
braided pairing, conjugated by the braiding. Proved by the kernel universal
property (`kernel.ι (normHom C)` is mono), descending the middle identity
`indPairingLeft_braiding` through the ladder squares
`shiftDown_ladder_left_f`/`shiftDown_ladder_right_f` and braiding-naturality. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii),(iv); cup:assoc-comm
theorem shiftDownPairingLeft_braiding (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    shiftDownPairingLeft A B C φ =
      (β_ (shiftDown A) B).hom ≫ shiftDownPairingRight B A C ((β_ B A).hom ≫ φ) := by
  have h : shiftDownPairingLeft A B C φ ≫ kernel.ι (normHom C)
      = ((β_ (shiftDown A) B).hom ≫ shiftDownPairingRight B A C ((β_ B A).hom ≫ φ))
          ≫ kernel.ι (normHom C) := by
    have hnat : (β_ (shiftDown A) B).hom ≫
          (B ◁ kernel.ι (normHom A)) ≫ indPairingRight B A C ((β_ B A).hom ≫ φ)
        = (kernel.ι (normHom A) ▷ B) ≫
          (β_ (ind A) B).hom ≫ indPairingRight B A C ((β_ B A).hom ≫ φ) :=
      (BraidedCategory.braiding_naturality_left_assoc (kernel.ι (normHom A)) B _).symm
    rw [shiftDown_ladder_left_f, indPairingLeft_braiding, ← hnat, Category.assoc]
    exact congrArg ((β_ (shiftDown A) B).hom ≫ ·)
      (shiftDown_ladder_right_f B A C ((β_ B A).hom ≫ φ)).symm
  exact (cancel_mono (kernel.ι (normHom C))).1 h

/-! ### Functoriality of `shiftUp` and associator transport of shifted pairings
(`cup-12-5-4-1-1`)

The slot-C associativity shift `isTateCupAssoc_shift_right_up` needs to transport
two `IsTateCup.delta_right` applications through the tensor associator on the
*target* modules `(A ⊗ B) ⊗ C` and `A ⊗ (B ⊗ C)`. This requires (1) the
shift-up short complex regarded as a functor of the coefficient module (so
`Foundations.tateδ_naturality` applies to the associator-induced morphism), and
(2) the associator-naturality of the shifted-target pairing
`shiftUpPairingRight`, the shifted analogue of `invariantsCup_assoc_zero`. -/

-- `shiftUpMap`, `cokernelπ_shiftUpMap`, `shiftUpShortComplexHom` (Deliverable 1
-- of cup-12-5-4-1-1) and the simp lemmas `shiftUpShortComplexHom_τ₁`/`_τ₃` now
-- live in the Foundations layer (`CFT.Foundations.DimensionShift`), alongside the
-- whnf-safe Tate connecting-map bridge `tateδ_shiftUpShortComplex_naturality`
-- (cup-12-5-4-1-2). They are in scope here via `open CFT.Foundations`.

/-- **Ind-level associativity of the second-slot induced pairing.** The outer
induced pairing on the composite target `(A ⊗ B) ⊗ C` (identity pairing) equals
the associator, then the inner induced pairing on `B ⊗ C` whiskered by `A`, the
outer induced pairing on `A ⊗ (B ⊗ C)`, and finally `Ind_G((α_ A B C).inv)`. This
is the ind-level content underlying `shiftUpPairingRight_assoc`, the analogue of
the `invariantsBilin`/associator step of `invariantsCup_assoc_zero`. Both sides are
maps `(A ⊗ B) ⊗ Ind_G C ⟶ Ind_G ((A ⊗ B) ⊗ C)`. -/
-- blueprint.tex cup:assoc-comm; cup:tate (Prop. 2.13)(iv); foundations:ind-acyclic
theorem indPairingRight_assoc (A B C : Rep k G) :
    indPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 (((A ⊗ B) ⊗ C : Rep k G)))
      = (α_ A B (ind C)).hom
          ≫ (A ◁ indPairingRight B C (B ⊗ C) (𝟙 ((B ⊗ C : Rep k G))))
          ≫ indPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 ((A ⊗ (B ⊗ C) : Rep k G)))
          ≫ indMap (α_ A B C).inv := by
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (TensorProduct.ext' fun w x => ?_)
  induction w using TensorProduct.inductionOn with
  | add w1 w2 h1 h2 => rw [TensorProduct.add_tmul, map_add, map_add, h1, h2]
  | tmul a b =>
    funext τ
    -- unfold the composites to underlying linear-map applications
    simp only [indPairingRight, Rep.hom_comp,
      Representation.IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply,
      Representation.IntertwiningMap.coe_toLinearMap, Rep.hom_whiskerLeft,
      Rep.hom_hom_associator, Representation.Equiv.coe_toIntertwiningMap]
    -- reduce the remaining projection-formula iso on elements; both sides agree
    erw [indTensorSecondIso_hom_apply]

-- blueprint.tex cup:assoc-comm; cup:tate (Prop. 2.13)(iv); foundations:dim-shift
-- `shiftUp` is made locally reducible (scoped to this theorem) so that
-- `cokernel (shiftUpHom X)` and `shiftUp X` unify at instances transparency; this
-- lets `rw` build motives for the ladder squares that mix cokernel projections
-- with the shifted pairings.
/-- **Deliverable 2** (`cup-12-5-4-1-1`): associator-naturality of the
shifted-target pairing `shiftUpPairingRight`, the shift-up analogue of
`invariantsCup_assoc_zero`. The outer shifted pairing on the composite target
`(A ⊗ B) ⊗ C`, followed by `shiftUpMap (α_ A B C).inv`, equals the associator
followed by the inner shifted pairing on `B ⊗ C` (whiskered by `A`) and the outer
shifted pairing on `A ⊗ (B ⊗ C)` (pairing `𝟙`), the latter transported back to the
common target `shiftUp ((A ⊗ B) ⊗ C)` by `shiftUpMap (α_ A B C).inv`. Both sides
are maps `(A ⊗ B) ⊗ shiftUp C ⟶ shiftUp ((A ⊗ B) ⊗ C)`.

Note: the parent task text names the RHS outer pairing
`shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (α_ A B C).inv`; that is
type-inconsistent (a pairing into `A ⊗ (B ⊗ C)` cannot be `(α_).inv`, which lands
in `(A ⊗ B) ⊗ C`). We use the equivalent, well-typed transport form (pairing `𝟙`
into `A ⊗ (B ⊗ C)` then `shiftUpMap (α_).inv`), matching the parent's
`(tateCohomologyFunctor _).map (α_ A B C).inv` transport at the cohomology level. -/
theorem shiftUpPairingRight_assoc (A B C : Rep k G) :
    shiftUpPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 (((A ⊗ B) ⊗ C : Rep k G)))
      = (α_ A B (shiftUp C)).hom
          ≫ (A ◁ shiftUpPairingRight B C (B ⊗ C) (𝟙 ((B ⊗ C : Rep k G))))
          ≫ shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 ((A ⊗ (B ⊗ C) : Rep k G)))
          ≫ shiftUpMap (α_ A B C).inv := by
  -- `(A ⊗ B) ◁ cokernel.π (shiftUpHom C)` is the cokernel projection (tensorLeft
  -- preserves the defining cokernel), hence epi; cancel it on the left.
  apply Cofork.IsColimit.hom_ext
    (isColimitOfHasCokernelOfPreservesColimit (tensorLeft (A ⊗ B)) (shiftUpHom C))
  change ((A ⊗ B) ◁ cokernel.π (shiftUpHom C)) ≫ _
      = ((A ⊗ B) ◁ cokernel.π (shiftUpHom C)) ≫ _
  -- LHS: second ladder square on the composite target, then ind-level assoc.
  rw [shiftUp_ladder_right_g (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 _), indPairingRight_assoc]
  -- RHS: push the epi through slot by slot (the associator is stated at `shiftUp C`, the
  -- projection at `cokernel (shiftUpHom C)`: `shiftUp` is `implicit_reducible`, so match at
  -- `.implicit`).
  rw (transparency := .implicit) [associator_naturality_right_assoc A B (cokernel.π (shiftUpHom C))]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc,
    shiftUp_ladder_right_g B C (B ⊗ C) (𝟙 _),
    MonoidalCategory.whiskerLeft_comp_assoc,
    reassoc_of% (shiftUp_ladder_right_g A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 _)),
    cokernelπ_shiftUpMap (α_ A B C).inv]
  simp only [Category.assoc]

/-! ### Associator ladder square for the middle-slot dimension shift (`cup-12-5-3-1-1`)

When the middle module `B` is shifted up via `0 → B → Ind_G B → shiftUp B → 0`,
the two bracketings of the triple cup product feed the shift into the pairings on
opposite slots: on the LEFT bracketing `B` is the second factor of the inner cup
`A ⌣ B` (`shiftUpPairingRight A B (A ⊗ B) (𝟙 _)`) and then `A ⊗ B` is the first
factor of the outer cup `(A ⊗ B) ⌣ C` (`shiftUpPairingLeft (A ⊗ B) C _ (𝟙 _)`);
on the RIGHT bracketing `B` is the first factor of the inner cup `B ⌣ C`
(`shiftUpPairingLeft B C (B ⊗ C) (𝟙 _)`) and then `B ⊗ C` is the second factor of
the outer cup `A ⌣ (B ⊗ C)` (`shiftUpPairingRight A (B ⊗ C) _ (𝟙 _)`). The
associator `α_ A B C` must intertwine these two shifted-pairing routes, so that
after applying `tateCohomologyFunctor` and the cup `delta`-transports the
associator naturality square in `isTateCupAssoc_shift_mid_up` commutes. -/

section ShiftUpAssocMid
-- Within this section `shiftUp` is made `local reducible` so that the cokernel
-- projections `cokernel.π (shiftUpHom _)` (landing in `cokernel (shiftUpHom _)`)
-- unify syntactically, during `rw`, with the `shiftUp _`-typed shifted pairings
-- (`shiftUp _ = cokernel (shiftUpHom _)` by definition). This is the only way to
-- avoid `whnf` blow-ups / motive-not-type-correct failures across the ladder
-- squares below; the attribute is dropped at the section `end`.

-- The `local reducible`/`allowUnsafeReducibility` `shiftUp` unfolding used by the
/-- **Associator ladder square, middle-slot `shiftUp`** (`cup-12-5-3-1-1`). The
`Rep k G`-morphism identity reconciling the two shifted-pairing routes through
the associator for the middle-slot (`B`) dimension shift `0 → B → Ind_G B →
shiftUp B → 0`. Both composites are morphisms `(A ⊗ shiftUp B) ⊗ C ⟶
shiftUp (A ⊗ (B ⊗ C))`. On the left the shift enters through the inner cup
`A ⌣ B` and the outer cup `(A ⊗ B) ⌣ C`; on the right through the inner cup
`B ⌣ C` and the outer cup `A ⌣ (B ⊗ C)`; the associator `α_ A B C` (transported
to the shifted terms via `shiftUpMapIso`) intertwines them. This is the ladder
square consumed by `isTateCupAssoc_shift_mid_up` (`cup-12-5-3-1`). -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, middle-slot shift ladder square
theorem shiftUp_assoc_mid_square (A B C : Rep k G) :
    (α_ A (shiftUp B) C).hom ≫
        (A ◁ shiftUpPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G))) ≫
          shiftUpPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G))
      = ((shiftUpPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) ▷ C) ≫
          shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) ≫
            (shiftUpMapIso (α_ A B C)).hom := by
  -- Precompose with the epi `((A ◁ cokernel.π (shiftUpHom B)) ▷ C)`: it is the
  -- cofork projection of the colimit `tensorLeft A ⋙ tensorRight C` applied to the
  -- defining cokernel of `shiftUpHom B` (both whiskerings preserve this colimit),
  -- hence an epimorphism.
  have hepi : Epi ((A ◁ cokernel.π (shiftUpHom B)) ▷ C) :=
    Cofork.IsColimit.epi (isColimitOfHasCokernelOfPreservesColimit
      (tensorLeft A ⋙ tensorRight C) (shiftUpHom B))
  refine (cancel_epi ((A ◁ cokernel.π (shiftUpHom B)) ▷ C)).1 ?_
  -- `cokernel.mapIso` naturality on the projections: transports the associator through
  -- the cokernel `shiftUp` of the SES.
  have hmap : cokernel.π (shiftUpHom ((A ⊗ B) ⊗ C)) ≫ (shiftUpMapIso (α_ A B C)).hom
      = indMap (α_ A B C).hom ≫ cokernel.π (shiftUpHom (A ⊗ (B ⊗ C))) := by
    rw [shiftUpMapIso]
    simp only [cokernel.mapIso_hom]
    rw [cokernel.π_desc]
    rfl
  -- Move the associator past the whiskered cokernel projection, then descend both
  -- routes to the induced-term (`Ind_G`) level via the ladder squares
  -- `shiftUp_ladder_left_g`/`shiftUp_ladder_right_g` (alternately combining and
  -- splitting the whiskerings), rewrite the `shiftUpMapIso` projection with `hmap`,
  -- and close with the ind-level associator square `indPairing_assoc_mid_square`.
  -- `shiftUp X` (`implicit_reducible`) vs the projection's codomain `cokernel (shiftUpHom X)`
  rw (transparency := .implicit)
    [associator_naturality_middle_assoc A (cokernel.π (shiftUpHom B)) C]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc,
      shiftUp_ladder_left_g B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G)),
      MonoidalCategory.whiskerLeft_comp_assoc,
      shiftUp_ladder_right_g A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)),
      ← MonoidalCategory.comp_whiskerRight_assoc,
      shiftUp_ladder_right_g A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G)),
      MonoidalCategory.comp_whiskerRight_assoc,
      reassoc_of% shiftUp_ladder_left_g (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)),
      hmap, reassoc_of% indPairing_assoc_mid_square A B C]

end ShiftUpAssocMid

/-- **Induced-term associator square, first-slot** (`cup-12-5-2-1-2-1`). The
`Rep k G`-morphism identity on the *induced* terms reconciling the two
induced-pairing routes for the first slot `A` through the associator. Both
composites are morphisms `(ind A ⊗ B) ⊗ C ⟶ ind (A ⊗ (B ⊗ C))`. On the LEFT the
shift enters through the inner cup `A ⌣ B` (`indPairingLeft A B (A ⊗ B) (𝟙 _)`
whiskered by `C`), then the outer cup `(A ⊗ B) ⌣ C`
(`indPairingLeft (A ⊗ B) C _ (𝟙 _)`), post-composed with `Ind_G((α_ A B C).hom)`;
on the RIGHT it is the associator `α_ (ind A) B C` then the outer cup
`A ⌣ (B ⊗ C)` (`indPairingLeft A (B ⊗ C) _ (𝟙 _)`). Both sides send
`(x ⊗ b) ⊗ c` (with `x : G → A`) to the function `τ ↦ x τ ⊗ (b ⊗ c)`, so they
agree. This is the induced-term square that `shiftUp_assoc_left_square`
(`cup-12-5-2-1-2-1`) reduces to after precomposing with the (epi) tensored
cokernel projections. This is the first-slot analogue of
`indPairing_assoc_mid_square`. -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, first-slot induced square
theorem indPairingLeft_assoc (A B C : Rep k G) :
    (indPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G)) ▷ C) ≫
        indPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) ≫
          indMap (α_ A B C).hom
      = (α_ (ind A) B C).hom ≫
          indPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun ab c => ?_
  induction ab using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [TensorProduct.add_tmul, map_add, hu, hv]
  | tmul x b =>
    funext τ
    simp only [indPairingLeft, Rep.hom_comp, Rep.hom_whiskerRight,
      Rep.hom_hom_associator, Rep.hom_id, Representation.IntertwiningMap.coe_toLinearMap,
      Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.id_apply,
      indMap_hom_apply]
    rw [Representation.IntertwiningMap.rTensor_apply]
    simp only [Representation.IntertwiningMap.comp_apply]
    rw [indTensorFirstIso_hom_apply]
    erw [indTensorFirstIso_hom_apply, indTensorFirstIso_hom_apply]
    rfl

section ShiftUpAssocLeft
-- As in `ShiftUpAssocMid`, make `shiftUp` locally reducible so the cokernel
-- projections `cokernel.π (shiftUpHom _)` unify syntactically with the
-- `shiftUp _`-typed shifted pairings during `rw` across the ladder squares.

/-- **Associator ladder square, first-slot `shiftUp`** (`cup-12-5-2-1-2-1`). The
`Rep k G`-morphism identity reconciling the two bracketings of the triple cup
product when the *first* module `A` is shifted up via
`0 → A → Ind_G A → shiftUp A → 0`. Both composites are morphisms
`(shiftUp A ⊗ B) ⊗ C ⟶ shiftUp (A ⊗ (B ⊗ C))`. On the LEFT bracketing the shift
enters the inner cup `A ⌣ B` (`shiftUpPairingLeft A B (A ⊗ B) (𝟙 _)`, giving
`shiftUp A ⊗ B ⟶ shiftUp (A ⊗ B)`) and then the outer cup `(A ⊗ B) ⌣ C`
(`shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 _)`), landing in
`shiftUp ((A ⊗ B) ⊗ C)`, reconciled to the common target
`shiftUp (A ⊗ (B ⊗ C))` by `shiftUpMapIso (α_ A B C)`. On the RIGHT bracketing
the inner cup `B ⌣ C` is unshifted, so after the tensor associator
`α_ (shiftUp A) B C` the shift enters only the outer cup `A ⌣ (B ⊗ C)`
(`shiftUpPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 _)`). This is the first-slot
analogue of `shiftUp_assoc_mid_square`, consumed by
`tateCup_assoc_shiftUp_step` (`cup-12-5-2-1-2`). -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, first-slot shift ladder square
theorem shiftUp_assoc_left_square (A B C : Rep k G) :
    (α_ (shiftUp A) B C).hom ≫
        shiftUpPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G))
      = ((shiftUpPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) ▷ C) ≫
          shiftUpPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) ≫
            (shiftUpMapIso (α_ A B C)).hom := by
  -- `(cokernel.π (shiftUpHom A) ▷ B) ▷ C` is the cofork projection of the colimit
  -- `tensorRight B ⋙ tensorRight C` applied to `shiftUpHom A` (both whiskerings
  -- preserve this colimit), hence an epimorphism; cancel it on the left.
  have hepi : Epi ((cokernel.π (shiftUpHom A) ▷ B) ▷ C) :=
    Cofork.IsColimit.epi (isColimitOfHasCokernelOfPreservesColimit
      (tensorRight B ⋙ tensorRight C) (shiftUpHom A))
  refine (cancel_epi ((cokernel.π (shiftUpHom A) ▷ B) ▷ C)).1 ?_
  -- `cokernel.mapIso` naturality on the projections, transporting the associator
  -- through the cokernel `shiftUp` of the SES.
  have hmap : cokernel.π (shiftUpHom ((A ⊗ B) ⊗ C)) ≫ (shiftUpMapIso (α_ A B C)).hom
      = indMap (α_ A B C).hom ≫ cokernel.π (shiftUpHom (A ⊗ (B ⊗ C))) := by
    rw [shiftUpMapIso]
    simp only [cokernel.mapIso_hom]
    rw [cokernel.π_desc]
    rfl
  -- LHS: push the associator past the whiskered cokernel projection, then descend
  -- to the induced (`Ind_G`) level via `shiftUp_ladder_left_g`. RHS: combine/split
  -- the whiskerings and descend both outer routes, rewrite the `shiftUpMapIso`
  -- projection with `hmap`, and close with `indPairingLeft_assoc`.
  -- `shiftUp X` (`implicit_reducible`) vs the projection's codomain `cokernel (shiftUpHom X)`
  rw (transparency := .implicit) [associator_naturality_left_assoc (cokernel.π (shiftUpHom A)) B C]
  rw [shiftUp_ladder_left_g A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)),
      ← MonoidalCategory.comp_whiskerRight_assoc,
      shiftUp_ladder_left_g A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G)),
      MonoidalCategory.comp_whiskerRight_assoc,
      reassoc_of% shiftUp_ladder_left_g (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)),
      hmap, reassoc_of% indPairingLeft_assoc A B C]

end ShiftUpAssocLeft

/-- The LHS route of `shiftDown_assoc_mid_square`, postcomposed with the kernel inclusion
`kernel.ι (normHom (A ⊗ (B ⊗ C)))`, collapses (injection-ladder squares + `whisker_assoc`) to
`((A ◁ κ_B) ▷ C)` followed by the RHS of the ind-level square `indPairing_assoc_mid_square`. -/
private theorem shiftDown_assoc_mid_square_lhs (A B C : Rep k G) :
    ((α_ A (shiftDown B) C).hom ≫
        (A ◁ shiftDownPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G))) ≫
          shiftDownPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)))
          ≫ kernel.ι (normHom (A ⊗ (B ⊗ C)))
      = ((A ◁ kernel.ι (normHom B)) ▷ C) ≫
          (α_ A (ind B) C).hom ≫
            (A ◁ (indTensorFirstIso B C).hom) ≫ (indTensorSecondIso A (B ⊗ C)).hom := by
  -- Length (rule 6): necessary.  Every step crosses the `shiftDown X` / `kernel (normHom X)`
  -- boundary, so each route is collapsed through `kernel.ι` with type-correct grouping, one
  -- ladder square (`shiftDown_ladder_*_f` at the identity pairing) per slot; those squares and
  -- `indMap_id` are the general lemmas, already extracted.  No construction to fix: the
  -- pairings are `kernel.lift`s by definition.  Not circular: only earlier ladder/ind squares.
  -- Associator move past the whiskered kernel inclusion (`whisker_assoc`); kept in
  -- `kernel (normHom B)` form to match `whisker_assoc`'s output (`shiftDown B` is
  -- definitionally that kernel).
  have hwa : (α_ A (kernel (normHom B)) C).hom ≫ (A ◁ (kernel.ι (normHom B) ▷ C))
      = ((A ◁ kernel.ι (normHom B)) ▷ C) ≫ (α_ A (ind B) C).hom := by
    simp [whisker_assoc]
  -- Kernel-form finishing identity for the LHS route (defeq to the `shiftDown`
  -- goal, so discharged by `exact`).
  have hfin :
      (α_ A (kernel (normHom B)) C).hom ≫
          (A ◁ ((kernel.ι (normHom B) ▷ C) ≫ (indTensorFirstIso B C).hom)) ≫
            (indTensorSecondIso A (B ⊗ C)).hom
        = ((A ◁ kernel.ι (normHom B)) ▷ C) ≫
            (α_ A (ind B) C).hom ≫
              (A ◁ (indTensorFirstIso B C).hom) ≫ (indTensorSecondIso A (B ⊗ C)).hom := by
    rw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hwa]
  have eA : shiftDownPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
        kernel.ι (normHom (A ⊗ (B ⊗ C)))
      = (A ◁ kernel.ι (normHom (B ⊗ C))) ≫ (indTensorSecondIso A (B ⊗ C)).hom := by
    rw [shiftDown_ladder_right_f A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 _), indPairingRight, indMap_id,
      Category.comp_id]
  have eLB : shiftDownPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G)) ≫
        kernel.ι (normHom (B ⊗ C))
      = (kernel.ι (normHom B) ▷ C) ≫ (indTensorFirstIso B C).hom := by
    rw [shiftDown_ladder_left_f B C (B ⊗ C) (𝟙 _), indPairingLeft, indMap_id, Category.comp_id]
  -- Merge the whiskered inner pairing with the outer pairing, keeping the
  -- `shiftDown`/`kernel` boundary inside the `A ◁ (…)` group (type-correct).
  have eABm :
      (A ◁ shiftDownPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G))) ≫
          (shiftDownPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
            kernel.ι (normHom (A ⊗ (B ⊗ C))))
        = (A ◁ (shiftDownPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G)) ≫
              kernel.ι (normHom (B ⊗ C)))) ≫ (indTensorSecondIso A (B ⊗ C)).hom := by
    rw [eA]
    conv_rhs => rw [MonoidalCategory.whiskerLeft_comp]
    exact (Category.assoc _ _ _).symm
  simp only [Category.assoc]
  rw [eABm, eLB]
  exact hfin

/-- The RHS route of `shiftDown_assoc_mid_square`, postcomposed with the kernel inclusion,
collapses to `((A ◁ κ_B) ▷ C)` followed by the LHS of `indPairing_assoc_mid_square`. -/
private theorem shiftDown_assoc_mid_square_rhs (A B C : Rep k G) :
    (((shiftDownPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) ▷ C) ≫
        shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) ≫
          (shiftDownMapIso (α_ A B C)).hom)
          ≫ kernel.ι (normHom (A ⊗ (B ⊗ C)))
      = ((A ◁ kernel.ι (normHom B)) ▷ C) ≫
          ((indTensorSecondIso A B).hom ▷ C) ≫
            (indTensorFirstIso (A ⊗ B) C).hom ≫ indMap (α_ A B C).hom := by
  -- Length (rule 6): necessary.  Every step crosses the `shiftDown X` / `kernel (normHom X)`
  -- boundary, so each route is collapsed through `kernel.ι` with type-correct grouping, one
  -- ladder square (`shiftDown_ladder_*_f` at the identity pairing) per slot; those squares and
  -- `indMap_id` are the general lemmas, already extracted.  No construction to fix: the
  -- pairings are `kernel.lift`s by definition.  Not circular: only earlier ladder/ind squares.
  -- `shiftDownMapIso` naturality on the kernel inclusion (`(shiftDownMapIso f).hom`
  -- is defeq to `shiftDownMap f.hom`, whose injection square is `shiftDownMap_ι`).
  have hiso : (shiftDownMapIso (α_ A B C)).hom ≫ kernel.ι (normHom (A ⊗ (B ⊗ C)))
      = kernel.ι (normHom ((A ⊗ B) ⊗ C)) ≫ indMap (α_ A B C).hom := by
    rw [shiftDownMapIso]
    simp only [kernel.mapIso_hom, Functor.mapIso_hom, indFunctor_map]
    exact kernel.lift_ι _ _ _
  -- Kernel-form finishing identity for the RHS route.
  have hfinR :
      ((((A ◁ kernel.ι (normHom B)) ≫ (indTensorSecondIso A B).hom) ▷ C) ≫
          (indTensorFirstIso (A ⊗ B) C).hom) ≫ indMap (α_ A B C).hom
        = ((A ◁ kernel.ι (normHom B)) ▷ C) ≫
            ((indTensorSecondIso A B).hom ▷ C) ≫
              (indTensorFirstIso (A ⊗ B) C).hom ≫ indMap (α_ A B C).hom := by
    rw [MonoidalCategory.comp_whiskerRight]
    simp only [Category.assoc]
  have s1 : shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) ≫
        ((shiftDownMapIso (α_ A B C)).hom ≫ kernel.ι (normHom (A ⊗ (B ⊗ C))))
      = (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) ≫
            kernel.ι (normHom ((A ⊗ B) ⊗ C))) ≫ indMap (α_ A B C).hom := by
    rw [hiso]; exact (Category.assoc _ _ _).symm
  have fL : shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) ≫
        kernel.ι (normHom ((A ⊗ B) ⊗ C))
      = (kernel.ι (normHom (A ⊗ B)) ▷ C) ≫ (indTensorFirstIso (A ⊗ B) C).hom := by
    rw [shiftDown_ladder_left_f (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 _), indPairingLeft, indMap_id,
      Category.comp_id]
  -- Merge the two whiskered-`▷ C` pairings, keeping the `shiftDown`/`kernel`
  -- boundary inside the `(…) ▷ C` group (type-correct endpoints).
  have fLR :
      ((shiftDownPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) ▷ C) ≫
          (shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) ≫
            kernel.ι (normHom ((A ⊗ B) ⊗ C)))
        = ((shiftDownPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G)) ≫
              kernel.ι (normHom (A ⊗ B))) ▷ C) ≫ (indTensorFirstIso (A ⊗ B) C).hom := by
    rw [fL]
    conv_rhs => rw [MonoidalCategory.comp_whiskerRight]
    exact (Category.assoc _ _ _).symm
  simp only [Category.assoc]
  rw [s1, ← Category.assoc
      ((shiftDownPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) ▷ C), fLR,
    shiftDown_ladder_right_f A B (A ⊗ B) (𝟙 _), indPairingRight, indMap_id, Category.comp_id]
  exact hfinR

/-- **Associator ladder square, middle-slot `shiftDown`** (`cup-12-5-3-2-1`).
Dual of `shiftUp_assoc_mid_square`, for the middle-slot (`B`) dimension shift
`0 → shiftDown B → Ind_G B → B → 0`. Both composites are morphisms
`(A ⊗ shiftDown B) ⊗ C ⟶ shiftDown (A ⊗ (B ⊗ C))`. On the left the shift enters
through the inner cup `B ⌣ C` and the outer cup `A ⌣ (B ⊗ C)`; on the right
through the inner cup `A ⌣ B` and the outer cup `(A ⊗ B) ⌣ C`; the associator
`α_ A B C` (transported to the shifted terms via `shiftDownMapIso`) intertwines
them. This is the ladder square consumed by `isTateCupAssoc_shift_mid_down`
(`cup-12-5-3-2`). -/
-- blueprint.tex cup:tate (Prop. 2.13): associativity, middle-slot shift ladder square (down)
theorem shiftDown_assoc_mid_square (A B C : Rep k G) :
    (α_ A (shiftDown B) C).hom ≫
        (A ◁ shiftDownPairingLeft B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G))) ≫
          shiftDownPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G))
      = ((shiftDownPairingRight A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) ▷ C) ≫
          shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) ≫
            (shiftDownMapIso (α_ A B C)).hom := by
  -- Both sides are morphisms `(A ⊗ shiftDown B) ⊗ C ⟶ shiftDown (A ⊗ (B ⊗ C))`.
  -- Since `shiftDown _ = ker (normHom _)`, `kernel.ι (normHom (A ⊗ (B ⊗ C)))` is
  -- mono, so it suffices to compare after postcomposing with it; both routes then
  -- collapse (via the injection-ladder squares + `whisker_assoc`/associator
  -- naturality) onto the SAME ind-level associator square `indPairing_assoc_mid_square`
  -- precomposed with the whiskered kernel inclusion `(A ◁ kernel.ι (normHom B)) ▷ C`.
  -- The ind-level associator square (`indPairing_assoc_mid_square`), with the
  -- identity pairings unfolded to the projection-formula isos.
  have hmid :
      ((indTensorSecondIso A B).hom ▷ C) ≫
          (indTensorFirstIso (A ⊗ B) C).hom ≫ indMap (α_ A B C).hom
        = (α_ A (ind B) C).hom ≫
            (A ◁ (indTensorFirstIso B C).hom) ≫ (indTensorSecondIso A (B ⊗ C)).hom := by
    have h := indPairing_assoc_mid_square A B C
    simp only [indPairingRight, indPairingLeft, indMap_id,
      Category.comp_id] at h
    exact h
  exact (cancel_mono (kernel.ι (normHom (A ⊗ (B ⊗ C))))).1
    ((shiftDown_assoc_mid_square_lhs A B C).trans ((congrArg
      (fun m => ((A ◁ kernel.ι (normHom B)) ▷ C) ≫ m) hmid.symm).trans
        (shiftDown_assoc_mid_square_rhs A B C).symm))

/-! #### Associator transport for slot-C shift-down pairings (`cup-12-5-4-2-1`)

The slot-C associativity shift `isTateCupAssoc_shift_right_down` (`cup-12-5-4-2`)
transports two `IsTateCup.delta_right` applications through the tensor associator
on the *target* modules `(A ⊗ B) ⊗ C` vs `A ⊗ (B ⊗ C)`. Doing so requires the
functoriality of the negative dimension shift `shiftDown` on a general
`G`-module map (only the iso version `shiftDownMapIso` exists in Foundations),
assembled into a morphism of the defining `shiftDownShortComplex`es so that
`Foundations.tateδ_naturality` can be applied to it, plus the naturality of the
shifted-target pairing `shiftDownPairingRight` across the associator. These are
the shift-DOWN analogues of the slot-C shift-up helpers (`cup-12-5-4-1-1`). -/

/-- **Functoriality of `shiftDown` on a general morphism.** A `G`-module map
`f : A ⟶ B` induces `shiftDown A ⟶ shiftDown B` via the kernel universal
property (`shiftDown _ = ker(normHom _)`) and naturality of the norm map
(`normHom_naturality`). This is the general-morphism analogue of the iso-only
`CFT.Foundations.shiftDownMapIso`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); foundations:dim-shift
noncomputable def shiftDownMap {A B : Rep k G} (f : A ⟶ B) :
    shiftDown A ⟶ shiftDown B :=
  kernel.map (f := normHom A) (normHom B) (indMap f) f (by
    rw [← indFunctor_map f]; exact (normHom_naturality f).symm)

/-- `shiftDownMap f ≫ kernel.ι (normHom B) = kernel.ι (normHom A) ≫ indMap f`
(from `kernel.lift_ι`); the injection square for `shiftDownMap`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); foundations:dim-shift
theorem shiftDownMap_ι {A B : Rep k G} (f : A ⟶ B) :
    shiftDownMap f ≫ kernel.ι (normHom B) = kernel.ι (normHom A) ≫ indMap f :=
  kernel.lift_ι _ _ _

/-- **Morphism of shift-down short complexes** induced by a `G`-module map
`f : A ⟶ B`. With `shiftDownShortComplex C : 0 → shiftDown C → Ind_G C → C → 0`
(`X₁ = shiftDown C`, `X₂ = Ind_G C`, `X₃ = C`), the components are
`τ₁ = shiftDownMap f`, `τ₂ = indMap f`, `τ₃ = f`. Specialising `f` to the
associator `(α_ A B C).inv` gives the transport used by
`isTateCupAssoc_shift_right_down`; exposing it as a `ShortComplex` map lets
`Foundations.tateδ_naturality` be applied. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); foundations:dim-shift
noncomputable def shiftDownShortComplexMap {A B : Rep k G} (f : A ⟶ B) :
    shiftDownShortComplex A ⟶ shiftDownShortComplex B where
  τ₁ := shiftDownMap f
  τ₂ := indMap f
  τ₃ := f
  comm₁₂ := shiftDownMap_ι f
  comm₂₃ := by
    change indMap f ≫ normHom B = normHom A ≫ f
    rw [← indFunctor_map f]; exact normHom_naturality f

@[simp] theorem shiftDownShortComplexMap_τ₁ {A B : Rep k G} (f : A ⟶ B) :
    (shiftDownShortComplexMap f).τ₁ = shiftDownMap f := rfl

@[simp] theorem shiftDownShortComplexMap_τ₂ {A B : Rep k G} (f : A ⟶ B) :
    (shiftDownShortComplexMap f).τ₂ = indMap f := rfl

@[simp] theorem shiftDownShortComplexMap_τ₃ {A B : Rep k G} (f : A ⟶ B) :
    (shiftDownShortComplexMap f).τ₃ = f := rfl

/-- **Projection-formula associativity for the second-slot iso.** The two ways of
assembling `A ⊗ B ⊗ Ind_G C ≅ Ind_G ((A ⊗ B) ⊗ C)` from the second-slot
projection-formula isomorphisms `indTensorSecondIso` agree: whiskering the inner
iso `B ⊗ Ind_G C ≅ Ind_G (B ⊗ C)` by `A`, applying the outer iso
`A ⊗ Ind_G (B ⊗ C) ≅ Ind_G (A ⊗ (B ⊗ C))`, and transporting back along the
associator agrees with the single iso `(A ⊗ B) ⊗ Ind_G C ≅ Ind_G ((A ⊗ B) ⊗ C)`.
Element check on `(a ⊗ b) ⊗ x` (`x : G → C`): both send it to `τ ↦ (a ⊗ b) ⊗ x τ`.
This is the induced-level heart of `shiftDown_assoc_right_square`. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); cup:assoc-comm
theorem indTensorSecondIso_assoc_right (A B C : Rep k G) :
    (α_ A B (ind C)).hom ≫ (A ◁ (indTensorSecondIso B C).hom) ≫
        (indTensorSecondIso A (B ⊗ C)).hom ≫ indMap (α_ A B C).inv
      = (indTensorSecondIso (A ⊗ B) C).hom := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun w x => ?_
  induction w using TensorProduct.inductionOn with
  | add w1 w2 h1 h2 => rw [TensorProduct.add_tmul, map_add, map_add, h1, h2]
  | tmul a b =>
    funext τ
    rw [Rep.hom_comp, Rep.hom_comp, Rep.hom_comp]
    erw [Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.comp_apply]

/-- **Projection-formula associativity for the first-slot iso.** The two ways of
assembling `(Ind_G A ⊗ B) ⊗ C ≅ Ind_G ((A ⊗ B) ⊗ C)` from the first-slot
projection-formula isomorphisms `indTensorFirstIso` agree: re-associating,
applying the outer iso `Ind_G A ⊗ (B ⊗ C) ≅ Ind_G (A ⊗ (B ⊗ C))` and
transporting back along the associator agrees with whiskering the inner iso
`Ind_G A ⊗ B ≅ Ind_G (A ⊗ B)` by `C` then applying the outer iso
`Ind_G (A ⊗ B) ⊗ C ≅ Ind_G ((A ⊗ B) ⊗ C)`. Element check on `(x ⊗ b) ⊗ c`
(`x : G → A`): both send it to `τ ↦ (x τ ⊗ b) ⊗ c`. This is the induced-level
heart of `shiftDown_assoc_left_square` (mirror of `indTensorSecondIso_assoc_right`). -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); cup:assoc-comm
theorem indTensorFirstIso_assoc_left (A B C : Rep k G) :
    (α_ (ind A) B C).hom ≫ (indTensorFirstIso A (B ⊗ C)).hom ≫ indMap (α_ A B C).inv
      = ((indTensorFirstIso A B).hom ▷ C) ≫ (indTensorFirstIso (A ⊗ B) C).hom := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun w c => ?_
  induction w using TensorProduct.inductionOn with
  | add w1 w2 h1 h2 => rw [TensorProduct.add_tmul, map_add, map_add, h1, h2]
  | tmul x b =>
    funext τ
    rw [Rep.hom_comp, Rep.hom_comp, Rep.hom_comp]
    erw [Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.comp_apply]

/-- **Associator naturality of the slot-C shift-down pairing** (`cup-12-5-4-2-1`).
The shift-DOWN analogue of `shiftUp_assoc_mid_square`, at the slot-C target shift,
mirroring `invariantsCup_assoc_zero` at the shifted-pairing level. Both composites
are morphisms `(A ⊗ B) ⊗ shiftDown C ⟶ shiftDown ((A ⊗ B) ⊗ C)`: on the RIGHT
bracketing the shift enters through the inner cup `B ⌣ C`
(`shiftDownPairingRight B C (B ⊗ C) (𝟙 _)`, whiskered by `A`) and the outer cup
`A ⌣ (B ⊗ C)` (`shiftDownPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 _)`), then is
transported back along the target associator via `shiftDownMap (α_ A B C).inv`; on
the LEFT bracketing it enters directly through `(A ⊗ B) ⌣ C`
(`shiftDownPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 _)`). This is the ladder
square consumed by `isTateCupAssoc_shift_right_down` (`cup-12-5-4-2`). -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); cup:assoc-comm; foundations:dim-shift
theorem shiftDown_assoc_right_square (A B C : Rep k G) :
    (α_ A B (shiftDown C)).hom ≫
        (A ◁ shiftDownPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G))) ≫
          shiftDownPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
            shiftDownMap (α_ A B C).inv
      = shiftDownPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) := by
  -- Length (rule 6): necessary.  Every step crosses the `shiftDown X` / `kernel (normHom X)`
  -- boundary, so each route is collapsed through `kernel.ι` with type-correct grouping, one
  -- ladder square (`shiftDown_ladder_*_f` at the identity pairing) per slot; those squares and
  -- `indMap_id` are the general lemmas, already extracted.  No construction to fix: the
  -- pairings are `kernel.lift`s by definition.  Not circular: only earlier ladder/ind squares.
  -- Both sides land in `shiftDown ((A ⊗ B) ⊗ C) = ker (normHom _)`; by
  -- `cancel_mono (kernel.ι …)` it suffices to compare after `≫ kernel.ι`.
  -- Care is needed because `kernel.ι`/`indMap` introduce `kernel (normHom X)`
  -- objects while the pairings are typed with `shiftDown X` (equal only after a
  -- `def`-unfold); we keep the mixed boundaries grouped and combine whiskers via
  -- `exact` (no `kabstract`) to avoid ill-typed `rw` targets.
  -- RHS collapse (clean pair).
  have hRHS :
      shiftDownPairingRight (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) ≫
            kernel.ι (normHom ((A ⊗ B) ⊗ C))
        = ((A ⊗ B) ◁ kernel.ι (normHom C)) ≫ (indTensorSecondIso (A ⊗ B) C).hom := by
    rw [shiftDown_ladder_right_f (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 _), indPairingRight,
      indMap_id, Category.comp_id]
  -- Clean A-slot ladder collapse (`P_A ≫ κ` is a type-correct pair).
  have eA :
      shiftDownPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
            kernel.ι (normHom (A ⊗ (B ⊗ C)))
        = (A ◁ kernel.ι (normHom (B ⊗ C))) ≫ (indTensorSecondIso A (B ⊗ C)).hom := by
    rw [shiftDown_ladder_right_f A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 _), indPairingRight,
      indMap_id, Category.comp_id]
  -- `shiftDownMap … ≫ κ` step, kept left-associated.
  have s1 :
      shiftDownPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
            shiftDownMap (α_ A B C).inv ≫ kernel.ι (normHom ((A ⊗ B) ⊗ C))
        = (shiftDownPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
              kernel.ι (normHom (A ⊗ (B ⊗ C)))) ≫ indMap (α_ A B C).inv := by
    rw [shiftDownMap_ι]; exact (Category.assoc _ _ _).symm
  -- Fold the whiskered B-pairing with the A-ladder (combine whiskers via `exact`).
  have eAB :
      (A ◁ shiftDownPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G))) ≫
          (shiftDownPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
            kernel.ι (normHom (A ⊗ (B ⊗ C))))
        = (A ◁ (shiftDownPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G)) ≫
              kernel.ι (normHom (B ⊗ C)))) ≫ (indTensorSecondIso A (B ⊗ C)).hom := by
    rw [eA]
    conv_rhs => rw [MonoidalCategory.whiskerLeft_comp]
    exact (Category.assoc _ _ _).symm
  -- Final chunk stated with a `kernel (normHom C)`-typed associator (so the whole
  -- expression is genuinely type-correct); the goal below is defeq to it since
  -- `shiftDown C = kernel (normHom C)`, so it is discharged by `exact`.
  have hfin :
      (α_ A B (kernel (normHom C))).hom ≫
          (((A ◁ ((B ◁ kernel.ι (normHom C)) ≫ (indTensorSecondIso B C).hom)) ≫
              (indTensorSecondIso A (B ⊗ C)).hom) ≫ indMap (α_ A B C).inv)
        = ((A ⊗ B) ◁ kernel.ι (normHom C)) ≫ (indTensorSecondIso (A ⊗ B) C).hom := by
    rw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (α_ A B (kernel (normHom C))).hom,
      ← associator_naturality_right A B (kernel.ι (normHom C))]
    simp only [Category.assoc]
    rw [indTensorSecondIso_assoc_right]
  -- LHS collapse using the pieces above.
  have hLHS :
      ((α_ A B (shiftDown C)).hom ≫
          (A ◁ shiftDownPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G))) ≫
            shiftDownPairingRight A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
              shiftDownMap (α_ A B C).inv) ≫ kernel.ι (normHom ((A ⊗ B) ⊗ C))
        = ((A ⊗ B) ◁ kernel.ι (normHom C)) ≫ (indTensorSecondIso (A ⊗ B) C).hom := by
    simp only [Category.assoc]
    rw [s1, ← Category.assoc (A ◁ shiftDownPairingRight B C (B ⊗ C) (𝟙 (B ⊗ C : Rep k G))),
      eAB, shiftDown_ladder_right_f B C (B ⊗ C) (𝟙 _), indPairingRight, indMap_id,
      Category.comp_id]
    exact hfin
  exact (cancel_mono (kernel.ι (normHom ((A ⊗ B) ⊗ C)) :
      shiftDown ((A ⊗ B) ⊗ C) ⟶ ind ((A ⊗ B) ⊗ C))).1 (hLHS.trans hRHS.symm)

/-! #### Associator ladder square for the first-slot shift-down pairings (`cup-12-5-2-2-3`)

When the FIRST module `A` is shifted down via the whole-group short exact
sequence `0 → shiftDown A → Ind_G A → A → 0`, the two bracketings of the triple
cup product feed the shift into the A-slot of three cups. On the LEFT bracketing
`A` is the first factor of the inner cup `A ⌣ B`
(`shiftDownPairingLeft A B (A ⊗ B) (𝟙 _)`) and then `A ⊗ B` is the first factor
of the outer cup `(A ⊗ B) ⌣ C` (`shiftDownPairingLeft (A ⊗ B) C _ (𝟙 _)`); on
the RIGHT bracketing `A` is the first factor of the cup `A ⌣ (B ⊗ C)`
(`shiftDownPairingLeft A (B ⊗ C) _ (𝟙 _)`), transported back to the common
target `shiftDown ((A ⊗ B) ⊗ C)` by `shiftDownMap (α_ A B C).inv`. The
associator `α_ A B C` must intertwine these two shifted-pairing routes, so that
after applying `tateCohomologyFunctor` and the cup `delta_left`-transports the
associator naturality square in the shiftDown associativity step commutes. This
is the first-slot / shiftDown analogue of `shiftUp_assoc_mid_square` and the
mirror of `shiftDown_assoc_right_square`. -/

/-- **Associator ladder square, first-slot `shiftDown`** (`cup-12-5-2-2-3`). The
`Rep k G`-morphism identity reconciling the two shifted-pairing routes through
the associator for the first-slot (`A`) dimension shift
`0 → shiftDown A → Ind_G A → A → 0`. Both composites are morphisms
`(shiftDown A ⊗ B) ⊗ C ⟶ shiftDown ((A ⊗ B) ⊗ C)`: on the RIGHT the shift
enters through the single cup `A ⌣ (B ⊗ C)` after re-associating and is
transported back along the target associator via `shiftDownMap (α_ A B C).inv`;
on the LEFT it enters through the inner cup `A ⌣ B` (whiskered by `C`) and the
outer cup `(A ⊗ B) ⌣ C`. The associator `α_ A B C` intertwines them. This is
the ladder square consumed by `tateCup_assoc_shiftDown_step_mp`/`_mpr`
(`cup-12-5-2-2-1`/`-2`). No added hypotheses. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv); cup:assoc-comm; foundations:dim-shift
theorem shiftDown_assoc_left_square (A B C : Rep k G) :
    (α_ (shiftDown A) B C).hom ≫
        shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
          shiftDownMap (α_ A B C).inv
      = ((shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) ▷ C) ≫
          shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) := by
  -- Length (rule 6): necessary.  Every step crosses the `shiftDown X` / `kernel (normHom X)`
  -- boundary, so each route is collapsed through `kernel.ι` with type-correct grouping, one
  -- ladder square (`shiftDown_ladder_*_f` at the identity pairing) per slot; those squares and
  -- `indMap_id` are the general lemmas, already extracted.  No construction to fix: the
  -- pairings are `kernel.lift`s by definition.  Not circular: only earlier ladder/ind squares.
  -- RHS collapse (first-slot ladder squares, whiskered by `C`).
  have hRHS :
      (((shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) ▷ C) ≫
          shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) ≫
            kernel.ι (normHom ((A ⊗ B) ⊗ C))
        = ((kernel.ι (normHom A) ▷ B) ▷ C) ≫ ((indTensorFirstIso A B).hom ▷ C) ≫
            (indTensorFirstIso (A ⊗ B) C).hom := by
    have hp : shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G)) ≫
          kernel.ι (normHom (A ⊗ B))
        = (kernel.ι (normHom A) ▷ B) ≫ (indTensorFirstIso A B).hom := by
      rw [shiftDown_ladder_left_f A B (A ⊗ B) (𝟙 _), indPairingLeft, indMap_id,
        Category.comp_id]
    -- The combine `(P_AB ▷ C) ≫ (κ ▷ C)` is only type-correct up to the
    -- defeq `shiftDown (A ⊗ B) = kernel (normHom (A ⊗ B))`, so it is handled
    -- with term-mode `comp_whiskerRight` (defeq-tolerant) rather than `rw`.
    have hcombine :
        (shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) ▷ C ≫
            (kernel.ι (normHom (A ⊗ B))) ▷ C
          = ((kernel.ι (normHom A) ▷ B) ▷ C) ≫ ((indTensorFirstIso A B).hom ▷ C) :=
      ((MonoidalCategory.comp_whiskerRight
          (shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G)))
          (kernel.ι (normHom (A ⊗ B))) C).symm.trans
        (congrArg (· ▷ C) hp)).trans
        (MonoidalCategory.comp_whiskerRight _ _ _)
    have e2 :
        shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G)) ≫
            kernel.ι (normHom ((A ⊗ B) ⊗ C))
          = (kernel.ι (normHom (A ⊗ B)) ▷ C) ≫ (indTensorFirstIso (A ⊗ B) C).hom := by
      rw [shiftDown_ladder_left_f (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 _), indPairingLeft,
        indMap_id, Category.comp_id]
    calc
      (((shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) ▷ C) ≫
            shiftDownPairingLeft (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C : Rep k G))) ≫
              kernel.ι (normHom ((A ⊗ B) ⊗ C))
          = (shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) ▷ C ≫
              ((kernel.ι (normHom (A ⊗ B)) ▷ C) ≫ (indTensorFirstIso (A ⊗ B) C).hom) := by
            rw [Category.assoc]
            exact congrArg (fun z => (shiftDownPairingLeft A B (A ⊗ B)
              (𝟙 (A ⊗ B : Rep k G))) ▷ C ≫ z) e2
        _ = ((shiftDownPairingLeft A B (A ⊗ B) (𝟙 (A ⊗ B : Rep k G))) ▷ C ≫
              (kernel.ι (normHom (A ⊗ B)) ▷ C)) ≫ (indTensorFirstIso (A ⊗ B) C).hom :=
            (Category.assoc _ _ _).symm
        _ = (((kernel.ι (normHom A) ▷ B) ▷ C) ≫ ((indTensorFirstIso A B).hom ▷ C)) ≫
              (indTensorFirstIso (A ⊗ B) C).hom :=
            congrArg (· ≫ (indTensorFirstIso (A ⊗ B) C).hom) hcombine
        _ = ((kernel.ι (normHom A) ▷ B) ▷ C) ≫ ((indTensorFirstIso A B).hom ▷ C) ≫
              (indTensorFirstIso (A ⊗ B) C).hom := Category.assoc _ _ _
  -- LHS collapse using the induced-level associator identity.
  have s1 :
      shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
            shiftDownMap (α_ A B C).inv ≫ kernel.ι (normHom ((A ⊗ B) ⊗ C))
        = (shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
              kernel.ι (normHom (A ⊗ (B ⊗ C)))) ≫ indMap (α_ A B C).inv := by
    rw [shiftDownMap_ι]; exact (Category.assoc _ _ _).symm
  have eA :
      shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
            kernel.ι (normHom (A ⊗ (B ⊗ C)))
        = (kernel.ι (normHom A) ▷ (B ⊗ C)) ≫ (indTensorFirstIso A (B ⊗ C)).hom := by
    rw [shiftDown_ladder_left_f A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 _), indPairingLeft,
      indMap_id, Category.comp_id]
  have hfin :
      (α_ (kernel (normHom A)) B C).hom ≫
          ((kernel.ι (normHom A) ▷ (B ⊗ C)) ≫ (indTensorFirstIso A (B ⊗ C)).hom) ≫
            indMap (α_ A B C).inv
        = ((kernel.ι (normHom A) ▷ B) ▷ C) ≫ ((indTensorFirstIso A B).hom ▷ C) ≫
            (indTensorFirstIso (A ⊗ B) C).hom := by
    simp only [Category.assoc]
    rw [← Category.assoc (α_ (kernel (normHom A)) B C).hom,
      ← associator_naturality_left (kernel.ι (normHom A)) B C]
    simp only [Category.assoc]
    rw [indTensorFirstIso_assoc_left]
  have hLHS :
      ((α_ (shiftDown A) B C).hom ≫
          shiftDownPairingLeft A (B ⊗ C) (A ⊗ (B ⊗ C)) (𝟙 (A ⊗ (B ⊗ C) : Rep k G)) ≫
            shiftDownMap (α_ A B C).inv) ≫ kernel.ι (normHom ((A ⊗ B) ⊗ C))
        = ((kernel.ι (normHom A) ▷ B) ▷ C) ≫ ((indTensorFirstIso A B).hom ▷ C) ≫
            (indTensorFirstIso (A ⊗ B) C).hom := by
    simp only [Category.assoc]
    rw [s1, eA]
    exact hfin
  exact (cancel_mono (kernel.ι (normHom ((A ⊗ B) ⊗ C)) :
      shiftDown ((A ⊗ B) ⊗ C) ⟶ ind ((A ⊗ B) ⊗ C))).1 (hLHS.trans hRHS.symm)

end DimensionShiftPairings

end CFT.Cup
