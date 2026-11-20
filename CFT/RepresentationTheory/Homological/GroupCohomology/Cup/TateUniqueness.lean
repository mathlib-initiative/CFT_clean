/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateBase


/-!
# Uniqueness of the Tate cup product

Dimension-shift steps for the uniqueness of a family satisfying `IsTateCup`, the existence,
uniqueness and bundling of the Tate cup product, dimension-shift corollaries of
`IsTateCup.delta_right`, and the degree-`0` base cases of associativity and graded
commutativity (`cup:tate`, `cup:assoc-comm`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed TensorProduct

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/TateBase.lean` does.
noncomputable local instance fintypeOfFiniteTateUniqueness : Fintype G := Fintype.ofFinite G


/-! ## First-slot dimension-shift step for uniqueness (`cup-12-3-4`) -/

section UniquenessSteps

open TateCohomology CategoryTheory.MonoidalCategory

/-- **First-slot dimension-shift step** (uniqueness of the Tate cup family,
`cup:tate`). For two families `F`, `F'` satisfying `IsTateCup`, pointwise
agreement in bidegree `(p + 1, q)` (over *all* objects and pairings) is
equivalent to agreement in bidegree `(p, q)`.

Both implications are the first-slot `δ`-compatibility `IsTateCup.delta_left`
applied to a whole-group first-slot dimension-shift short exact sequence whose
middle term `Ind_G(-)` is Tate-acyclic
(`TateCohomology.isZero_tateCohomology_ind_full`), so that the relevant Tate
connecting map is an isomorphism (`isIso_tateδ_of_acyclic_middle`):

* `→` (drop a degree): use `shiftDownShortComplex A`/`C` (so `X₃ = A`, `X₃ = C`)
  with the shifted pairing `shiftDownPairingLeft`; agreement at `(p + 1, q)` on
  the shifted term forces agreement at `(p, q)` after cancelling the second-slot
  connecting iso `TateCohomology.δ hSC (p + q)` on the right.
* `←` (raise a degree): use `shiftUpShortComplex A'`/`C'` (so `X₁ = A'`,
  `X₁ = C'`) with the shifted pairing `shiftUpPairingLeft`; agreement at `(p, q)`
  on the shifted term forces agreement at `(p + 1, q)` after cancelling the
  first-slot connecting iso `TateCohomology.δ hSA p ⊗ 𝟙` on the left.

No added hypotheses; the `eqToHom` degree bookkeeping is exactly the one produced
by `delta_left`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii) (delta_left): first-slot dimension shift
-- Length (rule 6, ~57 lines): necessary — two directions, each instantiating `delta_left` on a
-- whole-group dimension-shift sequence (`shiftDown` resp. `shiftUp`) and cancelling a connecting
-- iso.  The shared `delta_left` instance is already factored (`hδ`, one per direction); the two
-- directions use different sequences and cancel on different sides, so no common lemma remains.
-- Not circular; the ladder side-conditions are the existing `shift*_ladder_left_*` API.
theorem isTateCup_step_left (F F' : TateCupFamily k G)
    (hF : IsTateCup F) (hF' : IsTateCup F') (p q : ℤ) :
    (∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C), F A B C φ (p + 1) q = F' A B C φ (p + 1) q)
      ↔ (∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C), F A B C φ p q = F' A B C φ p q) := by
  constructor
  · -- Forward: agreement at `(p + 1, q)` ⇒ agreement at `(p, q)`, via `shiftDown`.
    intro hagree A B C φ
    have hSA := shiftDownShortComplex_shortExact A
    have hSC := shiftDownShortComplex_shortExact C
    have hacC : ∀ n, IsZero (tateCohomology (shiftDownShortComplex C).X₂ n) :=
      fun n => isZero_tateCohomology_ind_full C n
    have hisoC : IsIso (TateCohomology.δ hSC (p + q)) :=
      isIso_tateδ_of_acyclic_middle hSC hacC (p + q)
    -- The same `delta_left` instance serves both families.
    have hδ := fun (F₀ : TateCupFamily k G) (hF₀ : IsTateCup F₀) =>
      hF₀.delta_left hSA hSC B (indPairingLeft A B C φ)
        (shiftDownPairingLeft A B C φ) φ
        (by simpa [shiftDownShortComplex, shiftDown, MonoidalCategory.tensorHom_id] using
          (shiftDown_ladder_left_f A B C φ).symm)
        (by simpa [shiftDownShortComplex, shiftDown, MonoidalCategory.tensorHom_id] using
          shiftDown_ladder_left_g A B C φ) p q
    have hF_eq := hδ F hF
    have hF'_eq := hδ F' hF'
    have hag := hagree (shiftDownShortComplex A).X₁ B (shiftDownShortComplex C).X₁
      (shiftDownPairingLeft A B C φ)
    rw [hag] at hF_eq
    have key := hF_eq.symm.trans hF'_eq
    -- Cancel the second-slot connecting iso `TateCohomology.δ hSC (p + q) ≫ eqToHom` (a `Mono`).
    rw [cancel_mono] at key
    exact key
  · -- Backward: agreement at `(p, q)` ⇒ agreement at `(p + 1, q)`, via `shiftUp`.
    intro hagree A B C φ
    have hSA := shiftUpShortComplex_shortExact A
    have hSC := shiftUpShortComplex_shortExact C
    have hacA : ∀ n, IsZero (tateCohomology (shiftUpShortComplex A).X₂ n) :=
      fun n => isZero_tateCohomology_ind_full A n
    have hisoA : IsIso (TateCohomology.δ hSA p) :=
      isIso_tateδ_of_acyclic_middle hSA hacA p
    have : IsIso (tensorHom (TateCohomology.δ hSA p) (𝟙 (tateCohomology B q))) := by
      rw [show tensorHom (TateCohomology.δ hSA p) (𝟙 (tateCohomology B q))
          = (tensorIso (asIso (TateCohomology.δ hSA p))
              (Iso.refl (tateCohomology B q))).hom from by
        rw [tensorIso_hom, asIso_hom, Iso.refl_hom]]
      infer_instance
    -- The same `delta_left` instance serves both families.
    have hδ := fun (F₀ : TateCupFamily k G) (hF₀ : IsTateCup F₀) =>
      hF₀.delta_left hSA hSC B (indPairingLeft A B C φ) φ
        (shiftUpPairingLeft A B C φ)
        (by simpa [shiftUpShortComplex, shiftUp, MonoidalCategory.tensorHom_id] using
          shiftUp_ladder_left_f A B C φ)
        (by simpa [shiftUpShortComplex, shiftUp, MonoidalCategory.tensorHom_id] using
          (shiftUp_ladder_left_g A B C φ).symm) p q
    have hF_eq := hδ F hF
    have hF'_eq := hδ F' hF'
    have hag := hagree (shiftUpShortComplex A).X₃ B (shiftUpShortComplex C).X₃
      (shiftUpPairingLeft A B C φ)
    rw [hag] at hF_eq
    have key := hF_eq.trans hF'_eq.symm
    -- Cancel the first-slot connecting iso `TateCohomology.δ hSA p ⊗ 𝟙` (an `Epi`) on the left.
    rw [cancel_epi] at key
    exact key

end UniquenessSteps

/-! ## Second-slot dimension-shift step for uniqueness -/

open TateCohomology CategoryTheory.MonoidalCategory in
/-- **Second-slot dimension-shift step for Tate-cup uniqueness** (`cup:tate`
(Prop. 2.13), clause (iv)). For two families `F, F'` satisfying `IsTateCup`,
pointwise agreement (over all `A, B, C` and all pairings `φ : A ⊗ B ⟶ C`) in
bidegree `(p, q+1)` is equivalent to agreement in bidegree `(p, q)`.

Proof. Both implications feed the φ-compatible shifted pairings from `cup-12-3-2`
into `IsTateCup.delta_right` and cancel the connecting isomorphism.

* `(p, q+1) → (p, q)`: use the second-slot **`shiftDown`** short exact sequences
  `shiftDownShortComplex B`, `shiftDownShortComplex C` (so `SB.X₃ = B`,
  `SC.X₃ = C`) with `φ'' = φ` and `φ' = shiftDownPairingRight A B C φ`. The
  right-hand side of `delta_right` lives in bidegree `(p, q+1)` on the shifted
  terms `shiftDown B`, `shiftDown C`, where the two families agree by hypothesis;
  the second-slot connecting map `TateCohomology.δ hSC (p+q)` is an isomorphism because the
  middle term `ind C` is Tate-acyclic (`isZero_tateCohomology_ind_full`,
  `isIso_tateδ_of_acyclic_middle`), and the sign `(-1)^p` is a unit, so we cancel
  both to conclude agreement at `(p, q)`.
* `(p, q) → (p, q+1)`: use the second-slot **`shiftUp`** short exact sequences
  `shiftUpShortComplex B`, `shiftUpShortComplex C` (so `SB.X₁ = B`, `SC.X₁ = C`)
  with `φ' = φ` and `φ'' = shiftUpPairingRight A B C φ`. Now the *left*-hand side
  of `delta_right` lives in bidegree `(p, q)` on `shiftUp B`, `shiftUp C` (agree
  by hypothesis), and the right-hand side is `(𝟙 ⊗ TateCohomology.δ hSB q) ≫ F A B C φ p
  (q+1)` with `TateCohomology.δ hSB q` an isomorphism (middle `ind B` Tate-acyclic); cancel
  the (iso) first factor to conclude agreement at `(p, q+1)`.

No added hypotheses. The `(-1)^p` sign and `eqToHom` degree bookkeeping are
exactly as produced by `delta_right`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv) (delta_right); foundations:dim-shift
-- Length (rule 6, ~52 lines): necessary — the second-slot mirror of `isTateCup_step_left`
-- (`delta_right`, plus cancelling the unit sign `(-1)^p`).  The shared `delta_right` instance is
-- factored (`hδ`); the two directions differ in sequence and cancellation side.  Not circular.
theorem isTateCup_agree_right_step (F F' : TateCupFamily k G)
    (hF : IsTateCup F) (hF' : IsTateCup F') (p q : ℤ) :
    (∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C), F A B C φ p (q + 1) = F' A B C φ p (q + 1)) ↔
      (∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C), F A B C φ p q = F' A B C φ p q) := by
  have hss : ((-1 : k) ^ p.natAbs) * ((-1 : k) ^ p.natAbs) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  constructor
  · -- `(p, q+1) → (p, q)` via the second-slot `shiftDown` sequences.
    intro hq1 A B C φ
    have hSB := shiftDownShortComplex_shortExact B
    have hSC := shiftDownShortComplex_shortExact C
    -- The same `delta_right` instance serves both families.
    have hδ := fun (F₀ : TateCupFamily k G) (hF₀ : IsTateCup F₀) =>
      hF₀.delta_right A hSB hSC (indPairingRight A B C φ)
        (shiftDownPairingRight A B C φ) φ
        (by simpa [shiftDownShortComplex, shiftDown, MonoidalCategory.id_tensorHom] using
          (shiftDown_ladder_right_f A B C φ).symm)
        (by simpa [shiftDownShortComplex, shiftDown, MonoidalCategory.id_tensorHom] using
          shiftDown_ladder_right_g A B C φ) p q
    have hFd := hδ F hF
    have hF'd := hδ F' hF'
    rw [hq1 A ((shiftDownShortComplex B).X₁) ((shiftDownShortComplex C).X₁)
        (shiftDownPairingRight A B C φ), ← hF'd] at hFd
    -- `hFd : s • (F … ≫ δ_C ≫ e) = s • (F' … ≫ δ_C ≫ e)`; cancel the unit `s`.
    have hcore := congrArg (fun z => ((-1 : k) ^ p.natAbs) • z) hFd
    simp only [smul_smul, hss, one_smul] at hcore
    -- The second-slot connecting map is an isomorphism (`ind C` Tate-acyclic).
    have : IsIso (TateCohomology.δ hSC (p + q)) :=
      isIso_tateδ_of_acyclic_middle hSC
        (fun n => isZero_tateCohomology_ind_full C n) (p + q)
    simp only [← Category.assoc] at hcore
    exact (cancel_mono (TateCohomology.δ hSC (p + q))).1 ((cancel_mono (eqToHom _)).1 hcore)
  · -- `(p, q) → (p, q+1)` via the second-slot `shiftUp` sequences.
    intro hq A B C φ
    have hSB := shiftUpShortComplex_shortExact B
    have hSC := shiftUpShortComplex_shortExact C
    -- The same `delta_right` instance serves both families.
    have hδ := fun (F₀ : TateCupFamily k G) (hF₀ : IsTateCup F₀) =>
      hF₀.delta_right A hSB hSC (indPairingRight A B C φ)
        φ (shiftUpPairingRight A B C φ)
        (by simpa [shiftUpShortComplex, shiftUp, MonoidalCategory.id_tensorHom] using
          shiftUp_ladder_right_f A B C φ)
        (by simpa [shiftUpShortComplex, shiftUp, MonoidalCategory.id_tensorHom] using
          (shiftUp_ladder_right_g A B C φ).symm) p q
    have hFd := hδ F hF
    have hF'd := hδ F' hF'
    rw [hq A ((shiftUpShortComplex B).X₃) ((shiftUpShortComplex C).X₃)
        (shiftUpPairingRight A B C φ), hF'd] at hFd
    -- `hFd : (𝟙 ⊗ δ_B) ≫ F' … = (𝟙 ⊗ δ_B) ≫ F … `; cancel the (iso) first factor.
    have : IsIso (TateCohomology.δ hSB q) :=
      isIso_tateδ_of_acyclic_middle hSB
        (fun n => isZero_tateCohomology_ind_full B n) q
    have : IsIso (MonoidalCategory.tensorHom
        (𝟙 (tateCohomology A p)) (TateCohomology.δ hSB q)) := by
      rw [MonoidalCategory.id_tensorHom]; infer_instance
    exact ((cancel_epi _).1 hFd).symm


/-! ## Existence, uniqueness, and the bundled Tate cup product -/

/-- **Existence half** of `cup:tate`: for a finite group `G` there is at least one
family `F` satisfying `IsTateCup` (i.e. (i)–(iv)).  Constructed from the diagonal
approximation `φ_{p,q} : X_{p+q} ⟶ X_p ⊗ X_q` on the complete standard resolution
(the load-bearing construction of the blueprint proof, delivered by `cup-12-1`):
the induced cochain product satisfies the Leibniz rule, descends to Tate classes,
and its (i)–(iv) are then formal. -/
-- blueprint.tex cup:tate (Prop. 2.13): existence
theorem exists_isTateCup :
    ∃ F : TateCupFamily k G, IsTateCup F := by
  -- Take a diagonal approximation `D` on the complete standard resolution
  -- (`cup-12-1`) and use the descended family `F := tateCupOfDiagonal D`
  -- (`cup-12-2-3`).  Its four `IsTateCup` clauses are the reusable lemmas
  -- `tateCupOfDiagonal_functorial`/`_degree_zero` (`cup-12-2-4`) and
  -- `tateCupOfDiagonal_delta_left`/`_delta_right` (`cup-12-2-5`).
  obtain ⟨D⟩ := exists_diagonalApprox (k := k) (H := G)
  exact
    ⟨tateCupOfDiagonal D,
      { functorial := tateCupOfDiagonal_functorial D
        degree_zero := tateCupOfDiagonal_degree_zero D
        delta_left := tateCupOfDiagonal_delta_left D
        delta_right := tateCupOfDiagonal_delta_right D }⟩

/-- **Uniqueness half** of `cup:tate`: any two families satisfying `IsTateCup`
coincide.  This is the dimension-shifting argument: two families agree in
bidegree `(0,0)` by clause (ii), and clauses (iii),(iv) transport that agreement
to every bidegree `(p, q)` along the iterated Tate connecting isomorphisms
(`isIso_tateδ_of_acyclic_middle` applied to the dimension-shift sequences, whose
middle term `Ind_G(-)` is Tate-acyclic).  Independent of the existence
construction. -/
-- blueprint.tex cup:tate (Prop. 2.13): uniqueness (dimension shifting)
theorem isTateCup_unique (F F' : TateCupFamily k G)
    (hF : IsTateCup F) (hF' : IsTateCup F') : F = F' := by
  -- Agreement over *all* objects/pairings at a given bidegree.
  -- The base case `(0,0)` (`isTateCup_agree_zero_zero`) is transported to every
  -- bidegree by integer induction using the first-slot step
  -- (`isTateCup_step_left`) and second-slot step (`isTateCup_agree_right_step`).
  have agree00 : ∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C), F A B C φ 0 0 = F' A B C φ 0 0 :=
    fun A B C φ => isTateCup_agree_zero_zero F F' hF hF' A B C φ
  -- Reduce the first coordinate to `0` (both directions), at `q = 0`.
  have agree_p0 : ∀ p : ℤ, ∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C),
      F A B C φ p 0 = F' A B C φ p 0 := by
    intro p
    refine Int.induction_on p agree00 ?_ ?_
    · intro n ih; exact (isTateCup_step_left F F' hF hF' (n : ℤ) 0).2 ih
    · intro n ih
      have hstep := (isTateCup_step_left F F' hF hF' (-(n : ℤ) - 1) 0).1
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at hstep
      exact hstep ih
  -- Now fix `p` and reduce the second coordinate to `0` (both directions).
  have agree : ∀ p q : ℤ, ∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C),
      F A B C φ p q = F' A B C φ p q := by
    intro p q
    refine Int.induction_on q (agree_p0 p) ?_ ?_
    · intro n ih; exact (isTateCup_agree_right_step F F' hF hF' p (n : ℤ)).2 ih
    · intro n ih
      have hstep := (isTateCup_agree_right_step F F' hF hF' p (-(n : ℤ) - 1)).1
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at hstep
      exact hstep ih
  funext A B C φ p q
  exact agree p q A B C φ

/-- **Existence and uniqueness of the Tate cup product** (`cup:tate`): for a
finite group `G` there is a unique family `F` of bilinear cup products on Tate
cohomology in all integer degrees satisfying (i)–(iv).  Assembled from
`exists_isTateCup` and `isTateCup_unique`. -/
-- blueprint.tex cup:tate (Prop. 2.13)
theorem exists_unique_isTateCup :
    ∃! F : TateCupFamily k G, IsTateCup F := by
  obtain ⟨F, hF⟩ := exists_isTateCup (k := k) (G := G)
  exact ⟨F, hF, fun F' hF' => isTateCup_unique F' F hF' hF⟩

/-- The **Tate cup product**: the unique family satisfying `IsTateCup`, chosen via
`Classical.choose` of the existence half of `exists_unique_isTateCup`. -/
-- blueprint.tex cup:tate (Prop. 2.13)
noncomputable def tateCup : TateCupFamily k G :=
  (exists_unique_isTateCup (k := k) (G := G)).exists.choose

/-- `tateCup` satisfies the defining properties `IsTateCup`. -/
-- blueprint.tex cup:tate (Prop. 2.13)
theorem tateCup_isTateCup : IsTateCup (tateCup (k := k) (G := G)) :=
  (exists_unique_isTateCup (k := k) (G := G)).exists.choose_spec

/-! ## Dimension-shift corollaries of `IsTateCup.delta_right` -/


/-- **Reusable `(0, -1)` corollary of `IsTateCup.delta_right`** (dimension-shift
down). For any pairing, when the second short exact sequence `SC` has a
Tate-acyclic middle term (so its connecting map `TateCohomology.δ hSC (-1)` is an
isomorphism `Ĥ⁻¹(SC.X₃) ≅ Ĥ⁰(SC.X₁)`), the Tate cup product in bidegree `(0, -1)`
is computed from the `(0, 0)` cup by pre-composing with the first-slot connecting
map `TateCohomology.δ hSB (-1)` and transporting back along the inverse of the second-slot
dimension-shift isomorphism.  (If `SB.X₂` is *also* Tate-acyclic then
`TateCohomology.δ hSB (-1)` is itself an isomorphism `Ĥ⁻¹(SB.X₃) ≅ Ĥ⁰(SB.X₁)`, the genuine
dimension shift; acyclicity of `SB` is not needed for this identity, so it is
left out to keep the corollary maximally reusable.)

This is `delta_right` at `p = 0`, `q = -1`: the sign `(-1)^{(0).natAbs} = 1`
drops and the degree bookkeeping `(0 + (-1)) + 1 = 0 + ((-1) + 1) = 0` is the
`eqToHom` already present in `delta_right`; inverting the (composite) second-slot
dimension-shift isomorphism isolates the `(0, -1)` cup. Fully proved (modulo the
*statements* of the δ-API and `tateCup_isTateCup`). -/
-- blueprint.tex cup:tate (iv) (delta_right); tn:duality-QZ "Case i = 0" (~L3494-3533)
theorem tateCup_zero_negOne_of_acyclic_middle
    (A : Rep k G) {SB SC : ShortComplex (Rep k G)}
    (hSB : SB.ShortExact) (hSC : SC.ShortExact)
    (hSCac : ∀ n, IsZero (tateCohomology SC.X₂ n))
    (φ : A ⊗ SB.X₂ ⟶ SC.X₂)
    (φ' : A ⊗ SB.X₁ ⟶ SC.X₁) (φ'' : A ⊗ SB.X₃ ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom (𝟙 A) SB.f ≫ φ = φ' ≫ SC.f)
    (hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom (𝟙 A) SB.g ≫ φ'') :
    tateCup A SB.X₃ SC.X₃ φ'' 0 (-1) =
      (MonoidalCategory.tensorHom (𝟙 (tateCohomology A 0))
          (TateCohomology.δ hSB (-1)) ≫
        tateCup A SB.X₁ SC.X₁ φ' 0 (-1 + 1)) ≫
        ((tateδIsoOfAcyclicMiddle hSC hSCac (0 + -1)).trans
          (eqToIso (show tateCohomology SC.X₁ ((0 + -1) + 1)
            = tateCohomology SC.X₁ (0 + (-1 + 1)) by congr 1))).inv := by
  -- Instantiate second-slot `δ`-compatibility at `(p, q) = (0, -1)`.  The degrees
  -- are written exactly as `delta_right` produces them (`-1 + 1`, `0 + -1`,
  -- `(0 + -1) + 1`) so that no expensive `isDefEq` on `ModuleCat` objects is
  -- forced when composing.
  have h := (tateCup_isTateCup (k := k) (G := G)).delta_right A hSB hSC φ φ' φ'' hφ' hφ'' 0 (-1)
  -- The sign `(-1)^{(0 : ℤ).natAbs} = (-1)^0 = 1` drops.
  rw [show ((-1 : k) ^ (0 : ℤ).natAbs) = 1 by norm_num, one_smul] at h
  -- `h : cup'' ≫ (TateCohomology.δ hSC (0 + -1) ≫ eqToHom _)
  --        = (𝟙 ⊗ TateCohomology.δ hSB (-1)) ≫ cup'`.
  -- Isolate `cup''` by inverting the combined second-slot dimension-shift iso
  -- (the `δ`-isomorphism followed by the degree-correcting `eqToHom`).
  rw [Iso.eq_comp_inv]
  simp only [Iso.trans_hom, tateδIsoOfAcyclicMiddle_hom, eqToIso.hom]
  exact h

/-- **Reusable first-slot `(-1, q)` corollary of `IsTateCup.delta_left`**
(dimension-shift down, first slot). For any pairing and any degree `q`, when the
target short exact sequence `SC` has a Tate-acyclic middle term (so its
connecting map `TateCohomology.δ hSC (-1 + q)` is an isomorphism
`Ĥ^{-1+q}(SC.X₃) ≅ Ĥ^{(-1+q)+1}(SC.X₁)`), the Tate cup product in bidegree
`(-1, q)` is computed from the `(0, q)` cup by pre-composing with the first-slot
connecting map `TateCohomology.δ hSA (-1)` and transporting back along the inverse of the
target-slot dimension-shift isomorphism.

This is the first-slot analogue of `tateCup_zero_negOne_of_acyclic_middle`
(which is `delta_right` at `(p, q) = (0, -1)` for the SECOND slot). It is
`delta_left` at `p = -1` (arbitrary `q`): unlike `delta_right`, `delta_left`
carries **no** sign factor. The degree bookkeeping
`((-1) + q) + 1 = ((-1) + 1) + q` is the `eqToHom` already present in
`delta_left`; inverting the (composite) target-slot dimension-shift isomorphism
`TateCohomology.δ hSC (-1 + q) ≫ eqToHom` isolates the `(-1, q)` cup.

Note on acyclicity: `delta_left` post-composes the `(-1, q)` cup on the *target*
by `TateCohomology.δ hSC`, so isolating it requires acyclicity of the **target** middle
term `SC.X₂` (not the source `SA.X₂`), exactly as the second-slot corollary
requires `SC.X₂` rather than `SB.X₂`. Acyclicity of `SA.X₂` is *not* needed and
is left out to keep the corollary maximally reusable (`TateCohomology.δ hSA (-1)` appears as
a plain map, not inverted). Fully proved (modulo the *statements* of the δ-API
and `tateCup_isTateCup`). -/
-- blueprint.tex cup:tate (iii) (delta_left); tn:duality-QZ "Case i = 0" (~L3494-3533)
theorem tateCup_negOne_of_acyclic_middle
    {SA SC : ShortComplex (Rep k G)} (hSA : SA.ShortExact) (hSC : SC.ShortExact)
    (hSCac : ∀ n, IsZero (tateCohomology SC.X₂ n))
    (B : Rep k G)
    (φ : SA.X₂ ⊗ B ⟶ SC.X₂)
    (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ = φ' ≫ SC.f)
    (hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'') (q : ℤ) :
    tateCup SA.X₃ B SC.X₃ φ'' (-1) q =
      (MonoidalCategory.tensorHom (TateCohomology.δ hSA (-1))
          (𝟙 (tateCohomology B q)) ≫
        tateCup SA.X₁ B SC.X₁ φ' (-1 + 1) q) ≫
        ((tateδIsoOfAcyclicMiddle hSC hSCac (-1 + q)).trans
          (eqToIso (show tateCohomology SC.X₁ ((-1 + q) + 1)
            = tateCohomology SC.X₁ ((-1 + 1) + q) by congr 1; ring))).inv := by
  -- Instantiate first-slot `δ`-compatibility (`delta_left`) at `p = -1`.  The
  -- degrees are written exactly as `delta_left` produces them so no expensive
  -- `isDefEq` on `ModuleCat` objects is forced when composing.
  have h := (tateCup_isTateCup (k := k) (G := G)).delta_left hSA hSC B φ φ' φ'' hφ' hφ'' (-1) q
  -- `h : (TateCohomology.δ hSA (-1) ⊗ 𝟙) ≫ cup' (-1+1) q
  --        = cup'' (-1) q ≫ TateCohomology.δ hSC (-1+q) ≫ eqToHom _`.
  -- Isolate `cup'' (-1) q` by inverting the combined target-slot dimension-shift
  -- iso (the `δ`-isomorphism followed by the degree-correcting `eqToHom`).
  rw [Iso.eq_comp_inv]
  simp only [Iso.trans_hom, tateδIsoOfAcyclicMiddle_hom, eqToIso.hom]
  exact h.symm

/-! ## Associativity and graded-commutativity -/

omit [Finite G] in
/-- **Braiding symmetry of the degree-`0` invariants cup pairing**
(`cup:assoc-comm`, degree `0`). The invariants pairing induced by `φ : A ⊗ B ⟶ C`
is symmetric under the tensor braiding: on invariants `a, b` one has
`φ (a ⊗ b) = ((β_ B A).hom ≫ φ) (b ⊗ a)` (the `Rep k G` braiding `β_ B A` swaps
`b ⊗ a ↦ a ⊗ b`), so `invariantsCup A B C φ` factors as the `ModuleCat` braiding
`β_ (H⁰ A) (H⁰ B)` followed by `invariantsCup B A C ((β_ B A).hom ≫ φ)`. No added
hypotheses. -/
-- blueprint.tex cup:assoc-comm (graded-commutativity), base case (degree 0)
theorem invariantsCup_braiding (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    invariantsCup A B C φ =
      (β_ (groupCohomology.H0 A) (groupCohomology.H0 B)).hom ≫
        invariantsCup B A C ((β_ B A).hom ≫ φ) := by
  rw [invariantsCup, invariantsCup]
  -- Slide the source braiding past the `H0Iso` tensor factor (braiding naturality),
  -- so both sides share the prefix `(H0Iso A).hom ⊗ (H0Iso B).hom`.
  slice_rhs 1 2 => rw [← BraidedCategory.braiding_naturality]
  -- Prove equality of the underlying bilinear lifts on pure tensors, then
  -- transport it through the shared `H0Iso` factors.
  have key : ModuleCat.ofHom (TensorProduct.lift (invariantsBilin A B C φ)) =
      (β_ (ModuleCat.of k A.ρ.invariants) (ModuleCat.of k B.ρ.invariants)).hom ≫
        ModuleCat.ofHom
          (TensorProduct.lift (invariantsBilin B A C ((β_ B A).hom ≫ φ))) := by
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' (fun a b => ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    rw [ModuleCat.MonoidalCategory.braiding_hom_apply, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul]
    -- `((β_ B A).hom ≫ φ).hom (b ⊗ a) = φ.hom (a ⊗ b)` by braiding on `Rep k G`.
    apply Subtype.ext
    rw [invariantsBilin_apply_coe, invariantsBilin_apply_coe, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply, Rep.hom_braiding,
      Representation.Equiv.coe_toIntertwiningMap, Representation.TensorProduct.comm_apply]
  rw [key]
  simp only [Category.assoc]

/-- **Graded-commutativity base case** (`cup:assoc-comm`, bidegree `(0, 0)`): the
Tate cup product is graded-commutative in bidegree `(0, 0)`, where the sign
`(-1)^{(0*0).natAbs} = 1`. It is "the obvious symmetry `a ⊗ b = b ⊗ a` on
`(A ⊗ B)^G`": both sides factor through the `degree_zero` clause of
`tateCup_isTateCup`, reducing to `invariantsCup_braiding` after cancelling the epi
tensor `tateH0ToTateZero A ⊗ tateH0ToTateZero B` (exactly as in
`isTateCup_agree_zero_zero`). No added hypotheses. -/
-- blueprint.tex cup:assoc-comm (graded-commutativity), case p = q = 0
theorem tateCup_graded_comm_zero_zero (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    tateCup (k:=k) (G:=G) A B C φ 0 0 =
      (β_ (tateCohomology A 0) (tateCohomology B 0)).hom ≫
        tateCup (k:=k) (G:=G) B A C ((β_ B A).hom ≫ φ) 0 0 ≫
        eqToHom (by rw [show (0 + 0 : ℤ) = 0 + 0 by ring]) := by
  -- The epimorphism `tateH0ToTateZero A ⊗ tateH0ToTateZero B` (as in
  -- `isTateCup_agree_zero_zero`).
  have hepiA : Epi (TateCohomology.tateH0ToTateZero A) :=
    (TateCohomology.tateTyingExactRight A).2
  have hepiB : Epi (TateCohomology.tateH0ToTateZero B) :=
    (TateCohomology.tateTyingExactRight B).2
  have : Epi (MonoidalCategory.tensorHom (TateCohomology.tateH0ToTateZero A)
      (TateCohomology.tateH0ToTateZero B)) := by
    rw [ModuleCat.epi_iff_surjective]
    have hsurj := TensorProduct.map_surjective
      ((ModuleCat.epi_iff_surjective _).1 hepiA)
      ((ModuleCat.epi_iff_surjective _).1 hepiB)
    simpa only [ModuleCat.hom_tensorHom] using hsurj
  -- Cancel the epi on the left.
  rw [← cancel_epi (MonoidalCategory.tensorHom (TateCohomology.tateH0ToTateZero A)
      (TateCohomology.tateH0ToTateZero B))]
  -- Left factor: `degree_zero` for `(A, B, C, φ)`.
  rw [(tateCup_isTateCup (k := k) (G := G)).degree_zero A B C φ]
  -- Right factor: slide the braiding by naturality, then apply `degree_zero` for
  -- `(B, A, C, (β_ B A).hom ≫ φ)`.
  slice_rhs 1 2 => rw [BraidedCategory.braiding_naturality]
  slice_rhs 2 3 =>
    rw [(tateCup_isTateCup (k := k) (G := G)).degree_zero B A C ((β_ B A).hom ≫ φ)]
  -- Now both sides are built from `invariantsCup` and `tateH0ToTateZero C`; the
  -- `eqToHom` is the identity, and `invariantsCup_braiding` closes it.
  rw [eqToHom_refl, Category.comp_id, invariantsCup_braiding A B C φ]
  exact Category.assoc _ _ _

open TateCohomology in
/-- Sign additivity: `(-1)^{|a+b|} = (-1)^{|a|} · (-1)^{|b|}` in `k`. The map
`n ↦ (-1 : k)^n.natAbs` is the parity character of `ℤ`, so it is multiplicative;
used to reconcile the `delta_left`/`delta_right` sign bookkeeping of the swapped
Tate cup family. -/
lemma neg_one_pow_natAbs_add (a b : ℤ) :
    ((-1 : k) ^ (a + b).natAbs) = ((-1 : k) ^ a.natAbs) * ((-1 : k) ^ b.natAbs) := by
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
  · rw [(Int.natAbs_even.mpr ha).neg_one_pow, (Int.natAbs_even.mpr hb).neg_one_pow,
      (Int.natAbs_even.mpr (ha.add hb)).neg_one_pow]; ring
  · rw [(Int.natAbs_even.mpr ha).neg_one_pow, (Int.natAbs_odd.mpr hb).neg_one_pow,
      (Int.natAbs_odd.mpr (ha.add_odd hb)).neg_one_pow]; ring
  · rw [(Int.natAbs_odd.mpr ha).neg_one_pow, (Int.natAbs_even.mpr hb).neg_one_pow,
      (Int.natAbs_odd.mpr (ha.add_even hb)).neg_one_pow]; ring
  · rw [(Int.natAbs_odd.mpr ha).neg_one_pow, (Int.natAbs_odd.mpr hb).neg_one_pow,
      (Int.natAbs_even.mpr (ha.add_odd hb)).neg_one_pow]; ring

/-- `eqToHom` naturality for the degree-indexed Tate cohomology functor: for a
`G`-map `g : X ⟶ Y` and `a = b`, transporting along the degree equality commutes
with `(tateCohomologyFunctor _).map g`. -/
lemma tateCohomologyFunctor_map_eqToHom {X Y : Rep k G} (g : X ⟶ Y)
    {a b : ℤ} (h : a = b) :
    (tateCohomologyFunctor a).map g
        ≫ eqToHom (congrArg (tateCohomology Y) h)
      = eqToHom (congrArg (tateCohomology X) h)
        ≫ (tateCohomologyFunctor b).map g := by
  subst h; simp

/-- **Connecting-map transport across a degree equality**: for `h : a = b`, the
Tate connecting map `TateCohomology.δ hS` commutes with the `eqToHom` degree transports on
the two ends of the short exact sequence. Used to reconcile the `q + p` / `p + q`
bookkeeping in the `delta_left` and `delta_right` clauses of `tateCupSwap_isTateCup`. -/
lemma tateδ_eqToHom {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {a b : ℤ} (h : a = b) :
    eqToHom (congrArg (tateCohomology S.X₃) h)
        ≫ TateCohomology.δ hS b
      = TateCohomology.δ hS a
        ≫ eqToHom (congrArg (tateCohomology S.X₁)
            (show a + 1 = b + 1 by rw [h])) := by
  subst h; simp

open TateCohomology in
/-- The **braided (swapped) Tate cup family** `tateCupSwap`: the right-hand side of
the graded-commutativity identity `tateCup_graded_comm`, packaged as a
`TateCupFamily`. On `(A, B, C, φ)` at bidegree `(p, q)` it is
`(-1)^{pq} · β ≫ tateCup B A C ((β_ B A).hom ≫ φ) q p ≫ eqToHom`, so that
`IsGradedCommAt p q` is exactly the pointwise agreement of `tateCup` with
`tateCupSwap` at `(p, q)` (`isGradedCommAt_iff_agree`). The dimension-shift steps
for graded-commutativity (`cup:assoc-comm`) then reduce to the *uniqueness*
transport lemmas `isTateCup_agree_*_step` applied to `F = tateCup`,
`F' = tateCupSwap`, once `IsTateCup tateCupSwap` is established. -/
-- blueprint.tex cup:assoc-comm; cup:tate (Prop. 2.13): graded-commutativity RHS as a family
-- `@[implicit_reducible]`: a composite of existing maps (sign • braiding ≫ `tateCup` ≫ `eqToHom`)
-- with no construction of its own, i.e. a transparent wrapper.
@[implicit_reducible]
noncomputable def tateCupSwap : TateCupFamily k G := fun A B C φ p q =>
  ((-1 : k) ^ (p * q).natAbs) •
    ((β_ (tateCohomology A p) (tateCohomology B q)).hom ≫
      tateCup (k:=k) (G:=G) B A C ((β_ B A).hom ≫ φ) q p ≫
      eqToHom (by rw [show (q + p : ℤ) = p + q by ring]))

/-- Value of `tateCupSwap`: the signed, braided, degree-swapped `tateCup`.  The
consumer-facing API of `tateCupSwap` (its body need not be unfolded). -/
theorem tateCupSwap_apply (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    tateCupSwap A B C φ p q =
      ((-1 : k) ^ (p * q).natAbs) •
        ((β_ (tateCohomology A p) (tateCohomology B q)).hom ≫
          tateCup (k:=k) (G:=G) B A C ((β_ B A).hom ≫ φ) q p ≫
          eqToHom (by rw [show (q + p : ℤ) = p + q by ring])) :=
  rfl

/-- **Graded-commutativity holds at a fixed bidegree `(p, q)`** — the
graded-commutativity identity of the Tate cup product, quantified over *all*
modules `A, B, C` and all pairings `φ : A ⊗ B ⟶ C`, at one bidegree. The identity
is exactly the one asserted globally by `tateCup_graded_comm`; isolating it at a
fixed `(p, q)` lets the dimension-shift steps (`cup:assoc-comm`) transport it
between bidegrees by induction (the double integer induction is assembled in
`cup-12-4-4`). -/
-- blueprint.tex cup:assoc-comm; cup:tate (Prop. 2.13): graded-commutativity, one bidegree
-- `@[implicit_reducible]`: a named `∀`-predicate with no construction of its own (a transparent
-- wrapper); consumers `intro`/apply it as the quantified identity it abbreviates.
@[implicit_reducible]
def IsGradedCommAt (p q : ℤ) : Prop :=
  ∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C),
    tateCup (k:=k) (G:=G) A B C φ p q =
      ((-1 : k) ^ (p * q).natAbs) •
        ((β_ (tateCohomology A p) (tateCohomology B q)).hom ≫
          tateCup (k:=k) (G:=G) B A C ((β_ B A).hom ≫ φ) q p ≫
          eqToHom (by rw [show (q + p : ℤ) = p + q by ring]))

/-- `IsGradedCommAt p q` is exactly pointwise agreement of `tateCup` with the
braided family `tateCupSwap` at bidegree `(p, q)`. Definitional. -/
theorem isGradedCommAt_iff_agree (p q : ℤ) :
    IsGradedCommAt (k:=k) (G:=G) p q ↔
      ∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C),
        tateCup (k:=k) (G:=G) A B C φ p q = tateCupSwap (k:=k) (G:=G) A B C φ p q :=
  Iff.rfl

open TateCohomology CategoryTheory.MonoidalCategory in
/-- **The braided Tate cup family is a Tate cup family** (`cup:assoc-comm`,
graded-commutativity; `cup:tate` Prop. 2.13). The right-hand side of
graded-commutativity, `tateCupSwap`, again satisfies the four defining clauses
`IsTateCup`. This is the load-bearing braiding-vs-`TateCohomology.δ` compatibility behind the
dimension-shift transport of graded-commutativity: its `delta_left`/`delta_right`
clauses assert that the `Rep k G` braiding on the pairing and the `ModuleCat`
braiding on Tate cohomology commute with the first/second-slot connecting maps
across the swap, carrying exactly the sign asymmetry between `delta_left`
(no sign) and `delta_right` (sign `(-1)^p`).

* `functorial`/`degree_zero`: braiding-naturality (`braiding_naturality`) plus the
  corresponding clauses of `tateCup_isTateCup`; the base case `(0,0)` is
  `tateCup_graded_comm_zero_zero`.
* `delta_left`/`delta_right`: because the shifted module lands in the *opposite*
  internal slot after the swap, these reduce to `tateCup`'s `delta_right`/`delta_left`
  respectively, through `braiding_naturality` on the connecting maps and the
  sign identity `neg_one_pow_natAbs_add`. -/
-- blueprint.tex cup:assoc-comm; cup:tate (Prop. 2.13)(iii)(iv): braiding compatibility
-- Length (rule 6, ~98 lines): necessary — four `IsTateCup` clauses, each the matching clause of
-- `tateCup_isTateCup` transported through braiding naturality, with sign and `eqToHom` degree
-- bookkeeping.  Extraction done: the degree transport of `TateCohomology.δ` is the lemma
-- `tateδ_eqToHom` (used by `delta_left` and `delta_right`), the `eqToHom` transport of
-- `tateCohomologyFunctor.map` is `tateCohomologyFunctor_map_eqToHom`.  The remaining per-clause
-- work (pairing ladders under the braiding, sign algebra) is clause-specific.  Not circular.
theorem tateCupSwap_isTateCup : IsTateCup (tateCupSwap (k := k) (G := G)) where
  functorial := by
    intro A B C A' B' C' fA fB fC φ φ' hcomm p q
    simp only [tateCupSwap_apply, Linear.comp_smul, Linear.smul_comp]
    congr 1
    have hcomm2 : (fB ⊗ₘ fA) ≫ ((β_ B' A').hom ≫ φ') = ((β_ B A).hom ≫ φ) ≫ fC := by
      rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc, hcomm,
        ← Category.assoc]
    have hfun := (tateCup_isTateCup (k := k) (G := G)).functorial fB fA fC
      ((β_ B A).hom ≫ φ) ((β_ B' A').hom ≫ φ') hcomm2 q p
    rw [BraidedCategory.braiding_naturality_assoc, reassoc_of% hfun]
    simp only [Category.assoc]
    rw [tateCohomologyFunctor_map_eqToHom fC (show (q + p : ℤ) = p + q by ring)]
  degree_zero := by
    intro A B C φ
    have hswap : tateCupSwap (k := k) (G := G) A B C φ 0 0
        = tateCup (k := k) (G := G) A B C φ 0 0 := by
      rw [tateCupSwap_apply, show ((-1 : k) ^ ((0 : ℤ) * 0).natAbs) = 1 by norm_num, one_smul,
        ← tateCup_graded_comm_zero_zero A B C φ]
    rw [hswap]
    exact (tateCup_isTateCup (k := k) (G := G)).degree_zero A B C φ
  delta_left := by
    intro SA SC hSA hSC B φ φ' φ'' hφ' hφ'' p q
    -- Internally `tateCupSwap` puts the shifting sequence `SA` in the SECOND slot
    -- of `tateCup B SA.X_ SC.X_ ((β_ B SA.X_).hom ≫ φ_)`, so the first-slot
    -- `δ`-compatibility of the swap reduces to `tateCup`'s `delta_right` with the
    -- fixed module `B` in the first slot and degrees `(q, p)`.
    have hψ' : MonoidalCategory.tensorHom (𝟙 B) SA.f ≫ ((β_ B SA.X₂).hom ≫ φ)
        = ((β_ B SA.X₁).hom ≫ φ') ≫ SC.f := by
      rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc, hφ',
        ← Category.assoc]
    have hψ'' : ((β_ B SA.X₂).hom ≫ φ) ≫ SC.g
        = MonoidalCategory.tensorHom (𝟙 B) SA.g ≫ ((β_ B SA.X₃).hom ≫ φ'') := by
      rw [Category.assoc, hφ'', ← Category.assoc, ← BraidedCategory.braiding_naturality,
        Category.assoc]
    have hdr := (tateCup_isTateCup (k := k) (G := G)).delta_right B hSA hSC
      ((β_ B SA.X₂).hom ≫ φ) ((β_ B SA.X₁).hom ≫ φ') ((β_ B SA.X₃).hom ≫ φ'')
      hψ' hψ'' q p
    -- Bookkeeping helper: `TateCohomology.δ` transported across `q + p = p + q`.
    have htail : TateCohomology.δ hSC (q + p) ≫
          eqToHom (show tateCohomology SC.X₁ ((q + p) + 1)
            = tateCohomology SC.X₁ (q + (p + 1)) by
              rw [show ((q + p) + 1 : ℤ) = q + (p + 1) by ring]) ≫
          eqToHom (show tateCohomology SC.X₁ (q + (p + 1))
            = tateCohomology SC.X₁ ((p + 1) + q) by
              rw [show (q + (p + 1) : ℤ) = (p + 1) + q by ring])
        = eqToHom (show tateCohomology SC.X₃ (q + p)
            = tateCohomology SC.X₃ (p + q) by
              rw [show (q + p : ℤ) = p + q by ring]) ≫
          TateCohomology.δ hSC (p + q) ≫
          eqToHom (show tateCohomology SC.X₁ ((p + q) + 1)
            = tateCohomology SC.X₁ ((p + 1) + q) by
              rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]) := by
      -- the `q + p = p + q` transport of `TateCohomology.δ` is `tateδ_eqToHom`.
      rw [eqToHom_trans, ← Category.assoc (eqToHom _) (TateCohomology.δ hSC (p + q)),
        tateδ_eqToHom hSC (show (q + p : ℤ) = p + q by ring), Category.assoc, eqToHom_trans]
    -- Unfold both swapped cups; pull scalars; braiding-naturality on the front of
    -- the LHS turns `(TateCohomology.δ ⊗ₘ 𝟙) ≫ β` into `β ≫ (𝟙 ⊗ₘ TateCohomology.δ)`.
    simp only [tateCupSwap_apply, Linear.comp_smul, Linear.smul_comp, Category.assoc]
    rw [BraidedCategory.braiding_naturality_assoc, ← reassoc_of% hdr]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
    -- Reconcile the signs: `(p+1)*q = p*q + q` and `(-1)^q * (-1)^q = 1`.
    rw [show ((p + 1) * q : ℤ) = p * q + q by ring, neg_one_pow_natAbs_add,
      mul_assoc, ← pow_add, ← two_mul, pow_mul,
      show ((-1 : k) ^ 2) = 1 by norm_num, one_pow, mul_one]
    -- The remaining goal is the tail bookkeeping identity.
    rw [htail]
  delta_right := by
    intro A SB SC hSB hSC φ φ' φ'' hφ' hφ'' p q
    -- The shifted module `SB` lands in the FIRST internal slot after the swap, so
    -- we transport `tateCup`'s first-slot `delta_left` (at degrees `(q, p)`,
    -- second module `A`) through the braiding.
    have hφa : (SB.f ⊗ₘ 𝟙 A) ≫ ((β_ SB.X₂ A).hom ≫ φ)
        = ((β_ SB.X₁ A).hom ≫ φ') ≫ SC.f := by
      rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc, hφ',
        ← Category.assoc]
    have hφb : ((β_ SB.X₂ A).hom ≫ φ) ≫ SC.g
        = (SB.g ⊗ₘ 𝟙 A) ≫ ((β_ SB.X₃ A).hom ≫ φ'') := by
      rw [Category.assoc, hφ'', ← Category.assoc, ← BraidedCategory.braiding_naturality,
        Category.assoc]
    have hdl := (tateCup_isTateCup (k := k) (G := G)).delta_left (SA := SB) (SC := SC)
      hSB hSC A ((β_ SB.X₂ A).hom ≫ φ) ((β_ SB.X₁ A).hom ≫ φ')
      ((β_ SB.X₃ A).hom ≫ φ'') hφa hφb q p
    have hsign : ((-1 : k) ^ p.natAbs) * ((-1 : k) ^ (p * q).natAbs)
        = (-1 : k) ^ (p * (q + 1)).natAbs := by
      rw [show p * (q + 1) = p * q + p by ring, neg_one_pow_natAbs_add, mul_comm]
    simp only [tateCupSwap_apply, Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
    rw [hsign]
    congr 1
    -- Braiding-naturality pulls the connecting map through the swap braiding, then
    -- `delta_left` (`hdl`) discharges the inner first-slot cup step.
    rw [BraidedCategory.braiding_naturality_assoc, reassoc_of% hdl]
    congr 1
    congr 1
    -- Tail: transport the connecting map across `q + p = p + q` and collapse the
    -- residual `eqToHom` composites.
    rw [← Category.assoc, tateδ_eqToHom hSC (show (q + p : ℤ) = p + q by ring),
      Category.assoc]
    congr 1
    simp [eqToHom_trans]

/-- **Second-slot dimension-shift step for graded-commutativity** (`cup:assoc-comm`,
graded-commutativity clause; `cup:tate` clause (iv), `delta_right`).
Graded-commutativity of the Tate cup product at bidegree `(p, q + 1)` (over all
modules) is equivalent to graded-commutativity at bidegree `(p, q)`.

Proof sketch (blueprint `cup:assoc-comm`, "iterating cup:delta(ii) `q` times"):
transport the identity along the second-slot dimension-shift short exact
sequences whose middle term `Ind_G(-)` is Tate-acyclic
(`TateCohomology.isZero_tateCohomology_ind_full`, so the connecting map is an
isomorphism by `isIso_tateδ_of_acyclic_middle`). On the *unswapped* side
`tateCup A B C φ` the shifted module sits in the **second** slot, so
`IsTateCup.delta_right` applies with sign `(-1)^p`; on the *swapped* side
`tateCup B A C ((β_ B A).hom ≫ φ)` the same module sits in the **first** slot, so
`IsTateCup.delta_left` applies with no sign. The two `(-1)^p`'s combine so that
bidegree `(p, q + 1)` carries exactly one extra factor of `(-1)^p` relative to
`(p, q)` — matching the parity difference between `(-1)^{p(q+1)}` and
`(-1)^{pq}`. Reuses the `shiftUp`/`shiftDown` short-exact API of
`TateCohomology.DimensionShift`, the shifted-term pairings
`shiftUpPairingRight`/`shiftUpPairingLeft` (resp. `shiftDown…`), the projection
formula (`TateCohomology.indTensorSecondIso`/`indTensorFirstIso`), and the
Ind_G tensor identity (`TateCohomology.isInduced_ind_tensor`). No added
hypotheses. -/
-- blueprint.tex cup:assoc-comm; cup:tate (Prop. 2.13)(iv) (delta_right); foundations:dim-shift
theorem isGradedCommAt_right_step (p q : ℤ) :
    IsGradedCommAt (k:=k) (G:=G) p (q + 1) ↔ IsGradedCommAt (k:=k) (G:=G) p q := by
  -- `IsGradedCommAt p q` is pointwise agreement of `tateCup` and `tateCupSwap`
  -- (`isGradedCommAt_iff_agree`); the transport is then the generic second-slot
  -- uniqueness step `isTateCup_agree_right_step` applied to these two Tate cup
  -- families, whose `IsTateCup` witnesses are `tateCup_isTateCup` and
  -- `tateCupSwap_isTateCup` (the braiding/TateCohomology.δ compatibility from cup-12-4-2-1).
  rw [isGradedCommAt_iff_agree, isGradedCommAt_iff_agree]
  exact isTateCup_agree_right_step (tateCup (k := k) (G := G))
    (tateCupSwap (k := k) (G := G)) (tateCup_isTateCup) (tateCupSwap_isTateCup) p q

open TateCohomology CategoryTheory.MonoidalCategory in
/-- **First-slot dimension-shift step for graded-commutativity** (`cup:assoc-comm`;
`cup:tate` (Prop. 2.13), clause (iii) `delta_left`).  The graded-commutativity
identity of `tateCup_graded_comm` in bidegree `(p + 1, q)` is equivalent to the
identity in bidegree `(p, q)`. (Proof deferred to `cup-12-4-3-1`.) -/
-- blueprint.tex cup:assoc-comm (graded-commutativity); cup:tate (Prop. 2.13)(iii) (delta_left)
theorem tateCup_graded_comm_left_step (p q : ℤ) :
    (∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C),
        tateCup A B C φ (p + 1) q =
          ((-1 : k) ^ ((p + 1) * q).natAbs) •
            ((β_ (tateCohomology A (p + 1))
                (tateCohomology B q)).hom ≫
              tateCup B A C ((β_ B A).hom ≫ φ) q (p + 1) ≫
              eqToHom (by rw [show (q + (p + 1) : ℤ) = (p + 1) + q by ring]))) ↔
      (∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C),
        tateCup A B C φ p q =
          ((-1 : k) ^ (p * q).natAbs) •
            ((β_ (tateCohomology A p)
                (tateCohomology B q)).hom ≫
              tateCup B A C ((β_ B A).hom ≫ φ) q p ≫
              eqToHom (by rw [show (q + p : ℤ) = p + q by ring]))) := by
  -- Both sides are pointwise agreement of `tateCup` with the braided family
  -- `tateCupSwap` (which unfolds definitionally to the explicit swapped RHS above),
  -- at bidegrees `(p + 1, q)` and `(p, q)`. The transport is the generic first-slot
  -- uniqueness step `isTateCup_step_left` applied to `tateCup`/`tateCupSwap`, whose
  -- `IsTateCup` witnesses are `tateCup_isTateCup` and `tateCupSwap_isTateCup`.
  simpa only [tateCupSwap_apply] using
    isTateCup_step_left (tateCup (k := k) (G := G)) (tateCupSwap (k := k) (G := G))
      tateCup_isTateCup tateCupSwap_isTateCup p q

/-- **Graded-commutativity** of the Tate cup product: `α ∪ β = (-1)^{pq} β ∪ α`
in all integer degrees. Stated for a pairing `φ : A ⊗ B ⟶ C`; the swapped product
uses the braiding `β_ B A : B ⊗ A ⟶ A ⊗ B` in `Rep k G` composed with `φ`, and
the `ModuleCat` braiding on `Ĥᵖ(A) ⊗ Ĥᵍ(B)`. The degree swap `q + p = p + q` is
absorbed by `eqToHom`. -/
-- blueprint.tex cup:tate (Prop. 2.13): graded-commutativity
theorem tateCup_graded_comm (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    tateCup (k:=k) (G:=G) A B C φ p q =
      ((-1 : k) ^ (p * q).natAbs) •
        ((β_ (tateCohomology A p) (tateCohomology B q)).hom ≫
          tateCup (k:=k) (G:=G) B A C ((β_ B A).hom ≫ φ) q p ≫
          eqToHom (by rw [show (q + p : ℤ) = p + q by ring])) := by
  -- Base case in bidegree `(0, 0)`: the sign `(-1)^{(0*0).natAbs} = 1` collapses
  -- via `one_smul`, leaving exactly `tateCup_graded_comm_zero_zero`.
  have base0 : IsGradedCommAt (k:=k) (G:=G) 0 0 := by
    intro A B C φ
    simpa only [Int.mul_zero, Int.natAbs_zero, pow_zero, one_smul]
      using tateCup_graded_comm_zero_zero A B C φ
  -- The `p = 0` row: all second-slot degrees `q` from the `(0,0)` base by
  -- integer induction using the reversible second-slot shift `isGradedCommAt_right_step`.
  have hrow : ∀ q : ℤ, IsGradedCommAt (k:=k) (G:=G) 0 q := by
    intro q
    refine Int.induction_on q base0 (fun i ih => ?_) (fun i ih => ?_)
    · exact (isGradedCommAt_right_step 0 i).mpr ih
    · have h := isGradedCommAt_right_step (k:=k) (G:=G) 0 (-(i : ℤ) - 1)
      rw [show (-(i : ℤ) - 1) + 1 = -(i : ℤ) by ring] at h
      exact h.mp ih
  -- All bidegrees `(p, q)` from the `p = 0` row by integer induction on `p` using
  -- the reversible first-slot shift `tateCup_graded_comm_left_step`.
  have hall : ∀ p q : ℤ, IsGradedCommAt (k:=k) (G:=G) p q := by
    intro p
    refine Int.induction_on p hrow (fun i ih => ?_) (fun i ih => ?_)
    · intro q; exact (tateCup_graded_comm_left_step i q).mpr (ih q)
    · intro q
      have ih' : IsGradedCommAt (k:=k) (G:=G) ((-(i : ℤ) - 1) + 1) q := by
        rw [show (-(i : ℤ) - 1) + 1 = -(i : ℤ) by ring]; exact ih q
      exact (tateCup_graded_comm_left_step (-(i : ℤ) - 1) q).mp ih'
  exact hall p q A B C φ

/-! ## Associativity base case in bidegree `(0,0,0)` (`cup:assoc-comm`) -/

omit [Finite G] in
/-- Value of the degree-`0` invariants cup on a pure tensor: `invariantsCup`
applied to `x ⊗ₜ y` is the norm-quotient transport of the bilinear pairing
`invariantsBilin` evaluated at the images of `x, y` under `H0Iso`. Purely an
unfolding of `invariantsCup`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii)
theorem invariantsCup_apply (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (x : groupCohomology.H0 A) (y : groupCohomology.H0 B) :
    invariantsCup A B C φ (x ⊗ₜ[k] y)
      = (groupCohomology.H0Iso C).inv
          (invariantsBilin A B C φ ((groupCohomology.H0Iso A).hom x)
            ((groupCohomology.H0Iso B).hom y)) :=
  rfl

omit [Finite G] in
/-- The underlying vector of `invariantsBilin A B C φ a b` is `φ` applied to the
tensor of the underlying vectors of `a` and `b`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(ii)
theorem invariantsBilin_coe (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (a : A.ρ.invariants) (b : B.ρ.invariants) :
    ((invariantsBilin A B C φ a b : C.ρ.invariants) : C.V)
      = φ.hom (a.val ⊗ₜ[k] b.val) := rfl

omit [Finite G] in
/-- **Associativity of the degree-`0` invariants cup** (`cup:assoc-comm`, the
degree-`0` heart of `cup:tate` associativity). The two bracketings of the
invariants pairing on `H⁰(G,A) ⊗ H⁰(G,B) ⊗ H⁰(G,C)` into `H⁰(G,(A⊗B)⊗C)` agree
after transport along the `ModuleCat` associator on the source and the `Rep`
associator (as pairing `(α_ A B C).inv`) on the target. This is the ordinary
tensor associativity `(a ⊗ b) ⊗ c = a ⊗ (b ⊗ c)` on invariants, read through
`H0Iso`. -/
-- blueprint.tex cup:assoc-comm (degree-0 associativity)
theorem invariantsCup_assoc_zero (A B C : Rep k G) :
    MonoidalCategory.tensorHom (invariantsCup A B (A ⊗ B) (𝟙 (A ⊗ B)))
        (𝟙 (groupCohomology.H0 C)) ≫
        invariantsCup (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)) =
      (α_ (groupCohomology.H0 A) (groupCohomology.H0 B) (groupCohomology.H0 C)).hom ≫
        MonoidalCategory.tensorHom (𝟙 (groupCohomology.H0 A))
          (invariantsCup B C (B ⊗ C) (𝟙 (B ⊗ C))) ≫
        invariantsCup A (B ⊗ C) ((A ⊗ B) ⊗ C) (α_ A B C).inv := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun w z => ?_)
  induction w using TensorProduct.inductionOn with
  | add w1 w2 h1 h2 => rw [add_tmul, map_add, map_add, h1, h2]
  | tmul x y =>
    change (MonoidalCategory.tensorHom (invariantsCup A B (A ⊗ B) (𝟙 (A ⊗ B)))
          (𝟙 (groupCohomology.H0 C)) ≫
          invariantsCup (A ⊗ B) C ((A ⊗ B) ⊗ C) (𝟙 ((A ⊗ B) ⊗ C)))
        ((x ⊗ₜ[k] y) ⊗ₜ[k] z)
      = ((α_ (groupCohomology.H0 A) (groupCohomology.H0 B) (groupCohomology.H0 C)).hom ≫
          MonoidalCategory.tensorHom (𝟙 (groupCohomology.H0 A))
            (invariantsCup B C (B ⊗ C) (𝟙 (B ⊗ C))) ≫
          invariantsCup A (B ⊗ C) ((A ⊗ B) ⊗ C) (α_ A B C).inv)
        ((x ⊗ₜ[k] y) ⊗ₜ[k] z)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.associator_hom_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.tensorHom_tmul]
    simp only [ModuleCat.id_apply]
    rw [invariantsCup_apply, invariantsCup_apply, invariantsCup_apply, invariantsCup_apply,
      Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
    apply congrArg
    apply Subtype.ext
    rw [invariantsBilin_apply_coe, invariantsBilin_apply_coe, invariantsBilin_apply_coe,
      invariantsBilin_apply_coe]
    simp only [Rep.hom_inv_associator, Representation.Equiv.coe_toIntertwiningMap, Rep.hom_id,
      Representation.IntertwiningMap.id_apply]
    rw [← Representation.TensorProduct.assoc_apply A.ρ B.ρ C.ρ,
      Representation.Equiv.symm_apply_apply]


end groupCohomology
