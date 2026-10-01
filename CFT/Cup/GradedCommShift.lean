/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.Cohomology
import CFT.Foundations.DimensionShift
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# Tensor-exactness of the dimension-shift sequences (for `cup:assoc-comm`)

This module supplies the compatibility infrastructure the blueprint uses in the
graded-commutativity proof (`\label{cup:assoc-comm}`, blueprint.tex ~1930-1965):

> "The exact sequences defining `A_p` split over `ℤ`, so tensoring them with `B_q`
> keeps them exact and `Ind_G(-) ⊗ B_q = Ind_G(- ⊗ B_q)`; thus `cup:delta`(i),(ii)
> apply to compute cup products of shifted classes."

Concretely, for the base dimension-shift short exact sequence
`shiftUpShortComplex A : 0 → A → Ind_G A → A₁ → 0`
(`CFT/Foundations/DimensionShift.lean`), tensoring on the right by a fixed
`B : Rep k G` — i.e. applying the additive functor `- ⊗ B = tensorRight B` — yields
`0 → A ⊗ B → (Ind_G A) ⊗ B → A₁ ⊗ B → 0`,
which is again short exact because the original sequence is split over the base
ring `k` (the inclusion of constants `shiftUpHom` has a `k`-linear retraction
"evaluate at `1`", so the sequence stays exact under any additive functor, in
particular `- ⊗ B`). Symmetrically for `A ⊗ -` on the left.

These tensored sequences are produced in the exact shape that `cupH_delta_left`
(`cup:delta`(i)) and `cupH_delta_right` (`cup:delta`(ii)) consume: as a
`ShortComplex (Rep k G)` with a `.ShortExact` proof, and with the pairing-compat
morphisms `φ, φ', φ''` witnessing that the (identity) cup pairing `X ⊗ B ⟶ X ⊗ B`
induces the pairings on the sub/quotient pieces. Because the target sequence is
*definitionally* `SA.map (tensorRight B)`, its objects `SC.Xᵢ` are literally
`SA.Xᵢ ⊗ B`, so the pairing morphisms are all identities and the compatibility
squares are exactly the naturality of tensoring (`whiskerRight`).

## Reuse

We reuse the `DimensionShift.lean` definitions (`shiftUpHom`, `ind`,
`shiftUpShortComplex`, `shiftUpShortComplex_shortExact`) unchanged and the
Mathlib monoidal `tensorRight` / `tensorLeft` functors together with
`ShortComplex.map`. Nothing here redefines a dimension-shift object.

The `k`-splitting exactness proof (`shiftUpTensorRight_shortExact` /
`shiftUpTensorLeft_shortExact`) is the substantive homological-algebra content
and is deferred to `cup-6-2-2-1`; the statements below are the faithful, exact
shapes `cup-6-2-3` consumes.
-/

open CategoryTheory MonoidalCategory BraidedCategory Limits CFT.Foundations

namespace CFT.Cup

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-! ## `k`-splitting infrastructure

The base dimension-shift sequence `0 → A → Ind_G A → A₁ → 0` is split over the
base ring `k` (not `G`-split): the inclusion of constants `shiftUpHom A : a ↦ (τ ↦ a)`
has the `k`-linear retraction "evaluate at `1 ∈ G`", `x ↦ x 1`. We record this
`k`-splitting of the underlying `ModuleCat k` sequence and two generic reflection
helpers (mirroring `CFT/Cyclic/Periodicity.lean`, which cannot be imported here as
it already depends on `CFT.Cup`) showing that a `k`-split short complex stays
short exact after the additive functors `- ⊗ B` and `A ⊗ -`.
-/

/-- Reflection helper (right slot): if the underlying `k`-module sequence of a
short complex `S` in `Rep k G` admits a `k`-splitting, then `S ⊗ B` is short
exact. Map the splitting through the additive functor `- ⊗ B.V` on `ModuleCat k`,
transport along `(- ⊗ B) ⋙ forget₂ ≅ forget₂ ⋙ (- ⊗ B.V)`, and reflect
short-exactness through the faithful exact `forget₂`.
-- blueprint.tex cup:assoc-comm (tex ~1930-1965) -/
theorem tensorRight_shortExact_of_forgetSplitting (B : Rep k G)
    {S : ShortComplex (Rep k G)}
    (sM : (S.map (forget₂ (Rep k G) (ModuleCat k))).Splitting) :
    (S.map (tensorRight B)).ShortExact := by
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep k G) (ModuleCat k))
  have e : tensorRight B ⋙ forget₂ (Rep k G) (ModuleCat k) ≅
      forget₂ (Rep k G) (ModuleCat k) ⋙ tensorRight (ModuleCat.of k B.V) :=
    NatIso.ofComponents (fun X => Iso.refl _) (by
      intro X Y f
      simp only [Iso.refl_hom]
      rfl)
  have sT := sM.map (tensorRight (ModuleCat.of k B.V))
  exact (sT.ofIso (S.mapNatIso e).symm).shortExact

/-- Reflection helper (left slot): the `A ⊗ -` analogue of
`tensorRight_shortExact_of_forgetSplitting`.
-- blueprint.tex cup:assoc-comm (tex ~1930-1965) -/
theorem tensorLeft_shortExact_of_forgetSplitting (A : Rep k G)
    {S : ShortComplex (Rep k G)}
    (sM : (S.map (forget₂ (Rep k G) (ModuleCat k))).Splitting) :
    (S.map (tensorLeft A)).ShortExact := by
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep k G) (ModuleCat k))
  have e : tensorLeft A ⋙ forget₂ (Rep k G) (ModuleCat k) ≅
      forget₂ (Rep k G) (ModuleCat k) ⋙ tensorLeft (ModuleCat.of k A.V) :=
    NatIso.ofComponents (fun X => Iso.refl _) (by
      intro X Y f
      simp only [Iso.refl_hom]
      rfl)
  have sT := sM.map (tensorLeft (ModuleCat.of k A.V))
  exact (sT.ofIso (S.mapNatIso e).symm).shortExact

/-- The `k`-splitting of the underlying `ModuleCat k` sequence of
`shiftUpShortComplex A`: the constants inclusion `shiftUpHom A` is retracted by
"evaluate at `1 ∈ G`", `x ↦ x 1` (`LinearMap.proj (1 : G)`), since `(τ ↦ a) 1 = a`.
-- blueprint.tex cup:assoc-comm (tex ~1930-1965); DimensionShift shiftUpHom -/
noncomputable def shiftUpForgetSplitting (A : Rep k G) :
    ((shiftUpShortComplex A).map (forget₂ (Rep k G) (ModuleCat k))).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction
    ((shiftUpShortComplex A).map (forget₂ (Rep k G) (ModuleCat k)))
    ((shiftUpShortComplex_shortExact A).map_of_exact _).exact
    (ModuleCat.ofHom (@LinearMap.proj k G _ (fun _ => A.V) _ _ (1 : G)))
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change ((shiftUpShortComplex A).map (forget₂ (Rep k G) (ModuleCat k))).f.hom a (1 : G) = a
      rw [ShortComplex.map_f, Rep.forget₂_moduleCat_map]
      rfl)
    ((shiftUpShortComplex_shortExact A).map_of_exact _).epi_g

/-! ## Right tensoring: `- ⊗ B` applied to `0 → A → Ind_G A → A₁ → 0` -/

/-- The dimension-shift short complex `0 → A → Ind_G A → A₁ → 0` tensored on the
right by a fixed `B : Rep k G`, i.e. `SA.map (tensorRight B)`. Its objects are
`A ⊗ B`, `(Ind_G A) ⊗ B`, `A₁ ⊗ B` and its maps are `shiftUpHom A ▷ B`,
`(cokernel.π _) ▷ B`. This is the sequence `cupH_delta_left` consumes as its
target short exact sequence `SC`.
-- blueprint.tex cup:assoc-comm (tex ~1930-1965): tensoring the dim-shift ses by B_q -/
@[implicit_reducible]
noncomputable def shiftUpTensorRight (A B : Rep k G) : ShortComplex (Rep k G) :=
  (shiftUpShortComplex A).map (tensorRight B)

@[simp] lemma shiftUpTensorRight_X₁ (A B : Rep k G) :
    (shiftUpTensorRight A B).X₁ = A ⊗ B := rfl

@[simp] lemma shiftUpTensorRight_X₂ (A B : Rep k G) :
    (shiftUpTensorRight A B).X₂ = ind A ⊗ B := rfl

@[simp] lemma shiftUpTensorRight_X₃ (A B : Rep k G) :
    (shiftUpTensorRight A B).X₃ = shiftUp A ⊗ B := rfl

lemma shiftUpTensorRight_f (A B : Rep k G) :
    (shiftUpTensorRight A B).f
      = MonoidalCategory.tensorHom (shiftUpShortComplex A).f (𝟙 B) := by
  rw [tensorHom_id]; rfl

lemma shiftUpTensorRight_g (A B : Rep k G) :
    (shiftUpTensorRight A B).g
      = MonoidalCategory.tensorHom (shiftUpShortComplex A).g (𝟙 B) := by
  rw [tensorHom_id]; rfl

/-- **Tensor-exactness of the dimension-shift sequence, right slot** (blueprint
`cup:assoc-comm`). Tensoring the split-over-`k` sequence `0 → A → Ind_G A → A₁ → 0`
by a fixed `B` keeps it short exact in `Rep k G`.

The underlying `k`-module sequence of `shiftUpShortComplex A` splits (the
constants inclusion `shiftUpHom A` is `k`-linearly retracted by "evaluate at `1`"),
so it remains exact after the additive functor `- ⊗ B`. -/
-- blueprint.tex cup:assoc-comm (tex ~1930-1965)
lemma shiftUpTensorRight_shortExact (A B : Rep k G) :
    (shiftUpTensorRight A B).ShortExact :=
  tensorRight_shortExact_of_forgetSplitting B (shiftUpForgetSplitting A)

/-- Pairing-compat, right slot, sub piece (`hφ'` of `cupH_delta_left`): with the
identity cup pairing `φ = φ' = 𝟙 (X ⊗ B)`, the induced-map square commutes,
`(SA.f ⊗ 𝟙 B) ≫ 𝟙 = 𝟙 ≫ SC.f`. This is just naturality of `- ⊗ B`. -/
-- blueprint.tex cup:assoc-comm: the identity pairing induces the pairing on the sub
lemma shiftUpTensorRight_hφ' (A B : Rep k G) :
    MonoidalCategory.tensorHom (shiftUpShortComplex A).f (𝟙 B)
        ≫ 𝟙 ((shiftUpShortComplex A).X₂ ⊗ B)
      = 𝟙 ((shiftUpShortComplex A).X₁ ⊗ B) ≫ (shiftUpTensorRight A B).f := by
  rw [shiftUpTensorRight_f, Category.comp_id, Category.id_comp]

/-- Pairing-compat, right slot, quotient piece (`hφ''` of `cupH_delta_left`): with
the identity cup pairing `φ = φ'' = 𝟙 (X ⊗ B)`, the induced-map square commutes,
`𝟙 ≫ SC.g = (SA.g ⊗ 𝟙 B) ≫ 𝟙`. This is just naturality of `- ⊗ B`. -/
-- blueprint.tex cup:assoc-comm: the identity pairing induces the pairing on the quotient
lemma shiftUpTensorRight_hφ'' (A B : Rep k G) :
    𝟙 ((shiftUpShortComplex A).X₂ ⊗ B) ≫ (shiftUpTensorRight A B).g
      = MonoidalCategory.tensorHom (shiftUpShortComplex A).g (𝟙 B)
          ≫ 𝟙 ((shiftUpShortComplex A).X₃ ⊗ B) := by
  rw [shiftUpTensorRight_g, Category.comp_id, Category.id_comp]

/-! ## Left tensoring: `A ⊗ -` applied to `0 → B → Ind_G B → B₁ → 0` -/

/-- The dimension-shift short complex `0 → B → Ind_G B → B₁ → 0` tensored on the
left by a fixed `A : Rep k G`, i.e. `SB.map (tensorLeft A)`. Its objects are
`A ⊗ B`, `A ⊗ (Ind_G B)`, `A ⊗ B₁`. This is the sequence `cupH_delta_right`
consumes as its target short exact sequence.
-- blueprint.tex cup:assoc-comm (tex ~1930-1965): tensoring the dim-shift ses on the left -/
@[implicit_reducible]
noncomputable def shiftUpTensorLeft (A B : Rep k G) : ShortComplex (Rep k G) :=
  (shiftUpShortComplex B).map (tensorLeft A)

@[simp] lemma shiftUpTensorLeft_X₁ (A B : Rep k G) :
    (shiftUpTensorLeft A B).X₁ = A ⊗ B := rfl

@[simp] lemma shiftUpTensorLeft_X₂ (A B : Rep k G) :
    (shiftUpTensorLeft A B).X₂ = A ⊗ ind B := rfl

@[simp] lemma shiftUpTensorLeft_X₃ (A B : Rep k G) :
    (shiftUpTensorLeft A B).X₃ = A ⊗ shiftUp B := rfl

lemma shiftUpTensorLeft_f (A B : Rep k G) :
    (shiftUpTensorLeft A B).f
      = MonoidalCategory.tensorHom (𝟙 A) (shiftUpShortComplex B).f := by
  rw [id_tensorHom]; rfl

lemma shiftUpTensorLeft_g (A B : Rep k G) :
    (shiftUpTensorLeft A B).g
      = MonoidalCategory.tensorHom (𝟙 A) (shiftUpShortComplex B).g := by
  rw [id_tensorHom]; rfl

/-- **Tensor-exactness of the dimension-shift sequence, left slot** (blueprint
`cup:assoc-comm`). Tensoring the split-over-`k` sequence `0 → B → Ind_G B → B₁ → 0`
by a fixed `A` on the left keeps it short exact in `Rep k G`. Same `k`-splitting
argument as the right slot. -/
-- blueprint.tex cup:assoc-comm (tex ~1930-1965)
lemma shiftUpTensorLeft_shortExact (A B : Rep k G) :
    (shiftUpTensorLeft A B).ShortExact :=
  tensorLeft_shortExact_of_forgetSplitting A (shiftUpForgetSplitting B)

/-- Pairing-compat, left slot, sub piece (`hφ'` of `cupH_delta_right`): the
identity cup pairing induces the pairing on the sub, `(𝟙 A ⊗ SB.f) ≫ 𝟙 = 𝟙 ≫ SC.f`. -/
-- blueprint.tex cup:assoc-comm: the identity pairing induces the pairing on the sub
lemma shiftUpTensorLeft_hφ' (A B : Rep k G) :
    MonoidalCategory.tensorHom (𝟙 A) (shiftUpShortComplex B).f
        ≫ 𝟙 (A ⊗ (shiftUpShortComplex B).X₂)
      = 𝟙 (A ⊗ (shiftUpShortComplex B).X₁) ≫ (shiftUpTensorLeft A B).f := by
  rw [shiftUpTensorLeft_f, Category.comp_id, Category.id_comp]

/-- Pairing-compat, left slot, quotient piece (`hφ''` of `cupH_delta_right`): the
identity cup pairing induces the pairing on the quotient,
`𝟙 ≫ SC.g = (𝟙 A ⊗ SB.g) ≫ 𝟙`. -/
-- blueprint.tex cup:assoc-comm: the identity pairing induces the pairing on the quotient
lemma shiftUpTensorLeft_hφ'' (A B : Rep k G) :
    𝟙 (A ⊗ (shiftUpShortComplex B).X₂) ≫ (shiftUpTensorLeft A B).g
      = MonoidalCategory.tensorHom (𝟙 A) (shiftUpShortComplex B).g
          ≫ 𝟙 (A ⊗ (shiftUpShortComplex B).X₃) := by
  rw [shiftUpTensorLeft_g, Category.comp_id, Category.id_comp]

/-! ## Single-step dimension-shift descent for graded-commutativity

The blueprint proves `cup:assoc-comm` (graded-commutativity of the cup product)
by dimension-shifting: knowing commutativity at bidegree `(p, q)` for *all*
modules `A B`, one descends it to `(p + 1, q)` (left slot) and to `(p, q + 1)`
(right slot), using that every class in `Hᵖ⁺¹(G, A)` is a `δ`-image of a class in
`Hᵖ(G, A₁)` (`shiftUp_δ_G_surjective`) and that `δ` moves across the cup by
`cupH_delta_left` / `cupH_delta_right`. Iterating these two steps from the base
case `(0, 0)` (`cupH_graded_comm_zero_zero`) yields the full statement; that
iteration is the final-assembly task `cup-6-2-3-2`. -/

/-- **Graded-commutativity at a fixed bidegree** (blueprint `cup:assoc-comm`).
`GradedCommAt p q` asserts that the graded-commutativity identity of
`cupH_graded_comm` holds at bidegree `(p, q)` *for all* modules `A B` and all
classes. This uniform-in-`A B` form is what the dimension-shift descent needs:
the step from `(p, q)` to `(p + 1, q)` (resp. `(p, q + 1)`) applies the `(p, q)`
hypothesis at the shifted module `A₁` (resp. `B₁`). The sign `(-1)^{pq}`, the
braiding transport `groupCohomology.map (MonoidHom.id G) (β_ B A).hom`, and the
degree cast `q + p = p + q` are exactly as in the `cupH_graded_comm` statement. -/
-- blueprint.tex cup:assoc-comm: α ∪ β = (-1)^{pq} β ∪ α, at fixed bidegree (p, q)
def GradedCommAt (p q : ℕ) : Prop :=
  ∀ (A B : Rep k G) (α : groupCohomology A p) (β : groupCohomology B q),
    cupH A B p q α β
      = ((-1 : k) ^ (p * q)) • (show q + p = p + q by omega) ▸
          (groupCohomology.map (MonoidHom.id G) (β_ B A).hom (q + p)).hom
            (cupH B A q p β α)

/-- **Braiding/`δ`-naturality transport** (blueprint `cup:assoc-comm`, tex
~1930-1965). The braiding components `β_ B A`, `β_ B (ind A)`, `β_ B (shiftUp A)`
assemble into a morphism of short exact sequences from `shiftUpTensorLeft B A`
(`0 → B ⊗ A → B ⊗ Ind_G A → B ⊗ A₁ → 0`) to `shiftUpTensorRight A B`
(`0 → A ⊗ B → (Ind_G A) ⊗ B → A₁ ⊗ B → 0`): the two compatibility squares are
exactly the naturality of the braiding against the SES maps `f`/`g`
(`braiding_naturality`). Hence the induced cohomology maps
`groupCohomology.map (MonoidHom.id G) (β_ …).hom` commute with the connecting
maps `δ` of the two tensored sequences (`δ`-naturality, `map_comm_δ` at
`f = MonoidHom.id G`).

This is the transport reconciliation the left-slot descent step
(`cupH_graded_comm_step_left`, via `cup-6-2-3-1-1-2`) needs to move the braiding
transport `groupCohomology.map (β_ …).hom` across the connecting map that
dimension-shifts the class. -/
-- blueprint.tex cup:assoc-comm (tex ~1930-1965): braiding is a morphism of SES,
-- so map(β_) commutes with δ
theorem cupH_braiding_delta_transport (A B : Rep k G) (i j : ℕ) (hij : i + 1 = j) :
    groupCohomology.map (MonoidHom.id G) (β_ B (shiftUp A)).hom i
        ≫ groupCohomology.δ (shiftUpTensorRight_shortExact A B) i j hij
      = groupCohomology.δ (shiftUpTensorLeft_shortExact B A) i j hij
          ≫ groupCohomology.map (MonoidHom.id G) (β_ B A).hom j := by
  refine map_comm_δ (MonoidHom.id G)
    (shiftUpTensorLeft_shortExact B A) (shiftUpTensorRight_shortExact A B)
    (β_ B A).hom (β_ B (ind A)).hom (β_ B (shiftUp A)).hom ?_ ?_ i j hij
  · -- naturality of `β_` on the sub piece: `(𝟙 B ⊗ SA.f) ≫ β = β ≫ (SA.f ⊗ 𝟙 B)`
    change (shiftUpTensorLeft B A).f ≫ (β_ B (ind A)).hom
      = (β_ B A).hom ≫ (shiftUpTensorRight A B).f
    rw [shiftUpTensorLeft_f, shiftUpTensorRight_f]
    exact BraidedCategory.braiding_naturality (𝟙 B) (shiftUpShortComplex A).f
  · -- naturality of `β_` on the quotient piece
    change (shiftUpTensorLeft B A).g ≫ (β_ B (shiftUp A)).hom
      = (β_ B (ind A)).hom ≫ (shiftUpTensorRight A B).g
    rw [shiftUpTensorLeft_g, shiftUpTensorRight_g]
    exact BraidedCategory.braiding_naturality (𝟙 B) (shiftUpShortComplex A).g

-- The left-slot descent step `cupH_graded_comm_step_left` is proved below, after
-- the shared helper lemmas of this section.

/-! ### Helper lemmas for the descent proofs -/

/-- With the *identity* pairing `φ = 𝟙 (A ⊗ B)`, the pairing-composed cup product
`cupHPairing` collapses to the plain cup product `cupH`: the functorial map induced
by `𝟙` on cohomology is the identity (`groupCohomology.map_id`). -/
private lemma cupHPairing_id (A B : Rep k G) (p q : ℕ)
    (α : groupCohomology A p) (β : groupCohomology B q) :
    cupHPairing A B (A ⊗ B) (𝟙 (A ⊗ B)) p q α β = cupH A B p q α β := by
  rw [cupHPairing_apply, groupCohomology.map_id]; rfl

/-- The connecting map `δ` commutes with the degree-cast `▸` on both source and
target degrees: reindexing a class by a propositional equality of degrees and then
applying `δ` equals applying `δ` and then reindexing. Proved by `subst`. -/
private lemma δ_deg_cast {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    {i i' j j' : ℕ} (hi : i = i') (hj : j = j') (hij : i + 1 = j) (hij' : i' + 1 = j')
    (z : groupCohomology X.X₃ i) :
    (groupCohomology.δ hX i' j' hij').hom (hi ▸ z)
      = hj ▸ (groupCohomology.δ hX i j hij).hom z := by
  subst hi; subst hj; rfl

/-- The degree-cast `▸` commutes with the `k`-scalar action on cohomology:
scaling a class then reindexing its degree equals reindexing then scaling. -/
private lemma smul_deg_cast {M : Rep k G} {i j : ℕ} (h : i = j) (c : k)
    (x : groupCohomology M i) : (h ▸ (c • x) : groupCohomology M j) = c • (h ▸ x) := by
  subst h; rfl

/-- The connecting map `δ : Hᵖ(G, A₁) → Hᵖ⁺¹(G, A)` of the dimension-shift sequence
`0 → A → Ind_G A → A₁ → 0` is an epimorphism: in degree `0` by
`shiftUp_δ_G_surjective`, in positive degree because it is an isomorphism
(`shiftUp_δ_G_iso`). Every class of degree `p + 1` is therefore a `δ`-image. -/
private lemma shiftUp_δ_epi (A : Rep k G) (p : ℕ) :
    Epi (groupCohomology.δ (shiftUpShortComplex_shortExact A) p (p + 1) rfl) := by
  cases p with
  | zero => exact shiftUp_δ_G_surjective A
  | succ n => have := shiftUp_δ_G_iso A (n + 1) (Nat.succ_pos n); infer_instance

/-- `cup:delta`(i) (`cupH_delta_left`) for the right-tensored dimension-shift sequence
`shiftUpTensorRight A B`, with the identity pairings: `δ` of the tensored sequence
moves across the left slot of the cup product without sign. -/
private lemma cupH_delta_left_shiftUp (A B : Rep k G) (p q : ℕ)
    (α' : groupCohomology (shiftUpShortComplex A).X₃ p) (β : groupCohomology B q) :
    (groupCohomology.δ (shiftUpTensorRight_shortExact A B) (p + q) (p + 1 + q)
        (by omega)).hom (cupH (shiftUpShortComplex A).X₃ B p q α' β)
      = cupH A B (p + 1) q
          ((groupCohomology.δ (shiftUpShortComplex_shortExact A) p (p + 1) rfl).hom α') β := by
  have h := cupH_delta_left (shiftUpShortComplex_shortExact A)
    (shiftUpTensorRight_shortExact A B) B (𝟙 _) (𝟙 _) (𝟙 _)
    (shiftUpTensorRight_hφ' A B) (shiftUpTensorRight_hφ'' A B) p q α' β
  rwa [show cupHPairing _ B (shiftUpTensorRight A B).X₃ (𝟙 (_ ⊗ B)) p q α' β
        = cupH _ B p q α' β from cupHPairing_id _ B p q α' β,
      show cupHPairing _ B (shiftUpTensorRight A B).X₁ (𝟙 (_ ⊗ B)) (p + 1) q
          ((groupCohomology.δ (shiftUpShortComplex_shortExact A) p (p + 1) rfl).hom α') β
        = cupH A B (p + 1) q
          ((groupCohomology.δ (shiftUpShortComplex_shortExact A) p (p + 1) rfl).hom α') β
        from cupHPairing_id _ B (p + 1) q _ β] at h

/-- `cup:delta`(ii) (`cupH_delta_right`) for the left-tensored dimension-shift sequence
`shiftUpTensorLeft A B`, with the identity pairings: `δ` of the tensored sequence
moves across the right slot of the cup product with the sign `(-1)^p`. -/
private lemma cupH_delta_right_shiftUp (A B : Rep k G) (p q : ℕ)
    (α : groupCohomology A p) (β' : groupCohomology (shiftUpShortComplex B).X₃ q) :
    ((-1 : k) ^ p) • (groupCohomology.δ (shiftUpTensorLeft_shortExact A B) (p + q) (p + q + 1)
        rfl).hom (cupH A (shiftUpShortComplex B).X₃ p q α β')
      = cupH A B p (q + 1) α
          ((groupCohomology.δ (shiftUpShortComplex_shortExact B) q (q + 1) rfl).hom β') := by
  have h := cupH_delta_right (shiftUpShortComplex_shortExact B)
    (shiftUpTensorLeft_shortExact A B) A (𝟙 _) (𝟙 _) (𝟙 _)
    (shiftUpTensorLeft_hφ' A B) (shiftUpTensorLeft_hφ'' A B) p q α β'
  rwa [show cupHPairing A _ (shiftUpTensorLeft A B).X₃ (𝟙 (A ⊗ _)) p q α β'
        = cupH A _ p q α β' from cupHPairing_id A _ p q α β',
      show cupHPairing A _ (shiftUpTensorLeft A B).X₁ (𝟙 (A ⊗ _)) p (q + 1) α
          ((groupCohomology.δ (shiftUpShortComplex_shortExact B) q (q + 1) rfl).hom β')
        = cupH A B p (q + 1) α
          ((groupCohomology.δ (shiftUpShortComplex_shortExact B) q (q + 1) rfl).hom β')
        from cupHPairing_id A _ p (q + 1) α _] at h

/-- **Left-slot descent step** (blueprint `cup:assoc-comm`). If
graded-commutativity holds at bidegree `(p, q)` for all modules, it holds at
`(p + 1, q)`. Proof (per the blueprint's dimension-shift argument): given
`α ∈ Hᵖ⁺¹(G, A)`, write `α = δ α'` with `α' ∈ Hᵖ(G, A₁)` using surjectivity of
the single-step connecting map `δ : Hᵖ(G, A₁) → Hᵖ⁺¹(G, A)`
(`shiftUp_δ_epi`); move `δ` across the cup with `cupH_delta_left`
(`cup:delta`(i), sign-free) applied to the tensored sequence
`shiftUpTensorRight A B`; discharge the resulting `(p, q)` obligation with the
hypothesis at module `A₁`; and reconcile the braiding transport
(`cupH_braiding_delta_transport`) and degree casts. The left step carries no
extra sign — the change from `(-1)^{pq}` to `(-1)^{(p+1)q}` is supplied entirely
by the `(-1)^q` of the right-slot `δ`-move on the braided side. -/
-- blueprint.tex cup:assoc-comm: left-slot dimension-shift descent (uses cup:delta(i))
theorem cupH_graded_comm_step_left (p q : ℕ)
    (H : GradedCommAt (k := k) (G := G) p q) :
    GradedCommAt (k := k) (G := G) (p + 1) q := by
  intro A B α β
  -- Step 1: write `α = δ α'` with `α' ∈ Hᵖ(G, A₁)`.
  obtain ⟨α', rfl⟩ := (ModuleCat.epi_iff_surjective _).1 (shiftUp_δ_epi A p) α
  -- Step 2: move `δ` across the left slot of the cup (`cup:delta`(i), sign-free), then
  -- apply the hypothesis `H` at the shifted module pair `(A₁, B)`.
  have hdl := cupH_delta_left_shiftUp A B p q α' β
  rw [H _ B α' β] at hdl
  -- Step 3: braiding/`δ` transport (naturality of `β_` against `δ`), from the helper.
  have htr : ∀ w, (groupCohomology.δ (shiftUpTensorRight_shortExact A B) (q + p) (q + p + 1)
        rfl).hom ((groupCohomology.map (MonoidHom.id G)
          (β_ B (shiftUpShortComplex A).X₃).hom (q + p)).hom w)
      = (groupCohomology.map (MonoidHom.id G) (β_ B A).hom (q + p + 1)).hom
          ((groupCohomology.δ (shiftUpTensorLeft_shortExact B A) (q + p) (q + p + 1)
            rfl).hom w) := fun w => LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (cupH_braiding_delta_transport A B (q + p) (q + p + 1) rfl)) w
  -- Step 4: right-slot `δ`-move on the braided side (`cup:delta`(ii), sign `(-1)^q`),
  -- solved for `δ (cupH B A₁ q p β α')` (the sign `(-1)^q` is an involution).
  have hD := congrArg (fun x => ((-1 : k) ^ q) • x) (cupH_delta_right_shiftUp B A q p β α')
  simp only [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at hD
  -- Assemble: rewrite `hdl`'s LHS (via `map_smul`, `δ_deg_cast`, the transport `htr`,
  -- `hD`, `map_smul`, `smul_deg_cast`, `smul_smul`) into the goal's RHS.
  rw [map_smul,
    δ_deg_cast _ (show q + p = p + q by omega) (show q + p + 1 = p + 1 + q by omega)
      rfl (show p + q + 1 = p + 1 + q by omega),
    htr, hD, map_smul, smul_deg_cast, smul_smul, ← pow_add] at hdl
  rw [show (p + 1) * q = p * q + q by ring]
  exact hdl.symm

/-- **Right-slot descent step** (blueprint `cup:assoc-comm`). If
graded-commutativity holds at bidegree `(p, q)` for all modules, it holds at
`(p, q + 1)`. Symmetric to `cupH_graded_comm_step_left`, but the right-slot
connecting-map compatibility `cupH_delta_right` (`cup:delta`(ii)) contributes the
factor `(-1)^p`; this feeds into the `(-1)^{p·(q+1)}` sign of the `(p, q + 1)`
target. Uses `shiftUpTensorLeft` and right-slot `δ` surjectivity. -/
-- blueprint.tex cup:assoc-comm: right-slot dimension-shift descent (uses cup:delta(ii))
theorem cupH_graded_comm_step_right (p q : ℕ)
    (H : GradedCommAt (k := k) (G := G) p q) :
    GradedCommAt (k := k) (G := G) p (q + 1) := by
  intro A B α β
  set SB := shiftUpShortComplex B with hSB_def
  -- Step 1: write `β = δ β'` with `β' ∈ Hᵍ(G, B₁)`.
  obtain ⟨β', rfl⟩ := (ModuleCat.epi_iff_surjective _).1 (shiftUp_δ_epi B q) β
  -- Step 2: move `δ` across the right slot of the cup (`cup:delta`(ii), sign `(-1)^p`),
  -- then apply the hypothesis `H` at the shifted module pair `(A, B₁)`.
  have hdr := cupH_delta_right_shiftUp A B p q α β'
  rw [H A SB.X₃ α β'] at hdr
  -- Step 3: δ-naturality of the braiding, as a morphism of short exact sequences
  -- `shiftUpTensorRight B A ⟶ shiftUpTensorLeft A B`.
  have hnat := groupCohomology.δ_naturality (shiftUpTensorRight_shortExact B A)
    (shiftUpTensorLeft_shortExact A B)
    (ShortComplex.homMk (β_ B A).hom (β_ SB.X₂ A).hom (β_ SB.X₃ A).hom
      (by rw [shiftUpTensorLeft_f, shiftUpTensorRight_f]
          exact (braiding_naturality SB.f (𝟙 A)).symm)
      (by rw [shiftUpTensorLeft_g, shiftUpTensorRight_g]
          exact (braiding_naturality SB.g (𝟙 A)).symm))
    (q + p) (q + 1 + p) (by omega)
  have hIV := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hnat) (cupH SB.X₃ A q p β' α)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ShortComplex.homMk_τ₁,
    ShortComplex.homMk_τ₃] at hIV
  -- Step 4: left-slot `δ`-move on the braided side (`cup:delta`(i), sign-free).
  have hdl := cupH_delta_left_shiftUp B A q p β' α
  -- Assemble: transform `hdr`'s LHS into the goal's RHS, then close by `← hdr`.
  rw [map_smul, smul_smul,
    δ_deg_cast _ (show q + p = p + q by omega) (show q + 1 + p = p + q + 1 by omega)
      (show q + p + 1 = q + 1 + p by omega) rfl] at hdr
  rw [← hIV, hdl] at hdr
  rw [← hdr, ← pow_add]
  -- Now both sides agree up to the sign exponent and definitional casts.
  congr 2
  ring

/-! ## Final assembly of graded-commutativity by double induction

Iterating the base case `cupH_graded_comm_zero_zero` (bidegree `(0,0)`) with the
two single-step descent lemmas `cupH_graded_comm_step_right` (raising `q`) and
`cupH_graded_comm_step_left` (raising `p`) yields `GradedCommAt p q` for every
bidegree `(p, q)`, hence the full graded-commutativity theorem.  The signs and
braiding transports are already reconciled inside `GradedCommAt` and the step
lemmas, so the assembly is a bare double induction. -/

/-- **Graded-commutativity holds at every bidegree** (blueprint `cup:assoc-comm`).
Double induction: the outer induction on `p` uses the left-slot step
`cupH_graded_comm_step_left`; the base `p = 0` is an inner induction on `q` using
the right-slot step `cupH_graded_comm_step_right` from the `(0, 0)` base case
`cupH_graded_comm_zero_zero`. -/
-- blueprint.tex cup:assoc-comm: dimension-shift assembly from (0,0)
theorem gradedCommAt_all (p q : ℕ) : GradedCommAt (k := k) (G := G) p q := by
  induction p with
  | zero =>
    induction q with
    | zero => intro A B α β; exact cupH_graded_comm_zero_zero A B α β
    | succ n ih => exact cupH_graded_comm_step_right 0 n ih
  | succ m ih => exact cupH_graded_comm_step_left m q ih

/-- **Graded-commutativity of the cup product** (blueprint `cup:assoc-comm`). For
`α ∈ Hᵖ(G,A)`, `β ∈ Hᵍ(G,B)`, `α ∪ β = (-1)ᵖᵍ β ∪ α` under the braiding
identification `A ⊗ B = B ⊗ A`; the braiding `β_ B A` in `Rep k G` is transported
to cohomology by `groupCohomology.map`, the degree swap `q + p = p + q` by `▸`,
and the exact sign `(-1)^{pq}` is the `k`-scalar action.

This is the terminal graded-commutativity statement.  It lives in this module
(rather than in `CFT/Cup/Cohomology.lean` where its scaffold originally sat)
because its proof needs the dimension-shift descent machinery defined here, and
`GradedCommShift` imports `Cohomology` (so the proof cannot be placed upstream
without an import cycle).  Obtained directly from `gradedCommAt_all`. -/
-- blueprint.tex cup:assoc-comm: α ∪ β = (-1)^{pq} β ∪ α
theorem cupH_graded_comm (A B : Rep k G) (p q : ℕ)
    (α : groupCohomology A p) (β : groupCohomology B q) :
    cupH A B p q α β
      = ((-1 : k) ^ (p * q)) • (show q + p = p + q by omega) ▸
          (groupCohomology.map (MonoidHom.id G) (β_ B A).hom (q + p)).hom
            (cupH B A q p β α) :=
  gradedCommAt_all p q A B α β

end CFT.Cup
