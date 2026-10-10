/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Functorial

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Tate

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateGroupIso

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TransportApi

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.TateResCorBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCohomologyZeroRes

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCohomologyZeroCoind

public import CFT.RepresentationTheory.Homological.ContCohomology.DeflationH0Seam


/-!
# Tate-range functoriality of the cup product (`cup:res-cor-inf`, Tate range)

For a **finite** group `G`, the conjugation (i), restriction (iii) and
corestriction/projection-formula (iv) compatibilities of the cup product hold for
the **Tate** cup product `groupCohomology.tateCup` (`cup:tate`) in **every** integer
degree — not just the ordinary range `p, q ≥ 0` scaffolded in
`CFT/Cup/Functorial.lean`. Inflation (ii) is *not* extended to the nonpositive
Tate range (there is no natural inflation map on Tate `Ĥ⁰`; see the remark under
`cup:res-cor-inf` in the blueprint), so it is deliberately absent here.

This module scaffolds those Tate-range statements against the change-of-group
Tate API of `TateCohomology` (`tateRes`, `tateCor`, `tateConj`), phrased
**elementwise** and in the exact shape consumed by
`TateCohomology.nakayamaPairing` / `nakayamaPairingRes`: a pairing
`φ : A ⊗ B ⟶ C`, with the cup over the subgroup `H` taken of the restricted
pairing `(Rep.resFunctor H.subtype).map φ`. Restriction of representations is
**strictly** monoidal on carriers (`Rep.res φ (A ⊗ B) = Rep.res φ A ⊗ Rep.res φ B`
definitionally), so `(resFunctor H.subtype).map φ` is literally a pairing
`res A ⊗ res B ⟶ res C` and no comparison isomorphism is needed. Proofs are
deferred to `cup-8-3`; nothing new is defined here.

## Main statements

* `groupCohomology.tateCup_cor_proj` — blueprint `cup:res-cor-inf`(iv), Tate range: the
  projection formula `cor(α ∪_H res β) = (cor α) ∪_G β` for `tateCor`/`tateRes` in
  all integer degrees. This is the key consumer feeding `tate-nakayama-4-4-1`.
* `groupCohomology.tateCup_res` — blueprint `cup:res-cor-inf`(iii), Tate range:
  `res(α ∪_G β) = (res α) ∪_H (res β)`.
* `groupCohomology.tateCup_conj` — blueprint `cup:res-cor-inf`(i), Tate range:
  `σ_*(α ∪ β) = (σ_* α) ∪ (σ_* β)` via `tateConj`.

## Note on conjugation and normality

The Tate conjugation endomorphism available in `TateCohomology`
(`TateCohomology.tateConj`) is defined for a **normal** subgroup `H ◁ G`, where
`σHσ⁻¹ = H` so `σ_*` is an endomorphism of `Ĥⁿ(H, Res A)`. The blueprint states
(i) for a general subgroup with `σ_* : Ĥⁿ(H, A) → Ĥⁿ(σHσ⁻¹, A)`; a Tate analogue
of the non-normal change-of-group map `TateCohomology.conj` (landing in
`conjSubgroup H σ`) does not yet exist in the project. We therefore state the
Tate conjugation compatibility for normal `H`, reusing `tateConj`; this is the
case relevant to the Tate–Nakayama consumers. The general non-normal Tate
conjugation map is now available as `TateCohomology.tateConjGeneral` (the Tate
analogue of `TateCohomology.conj`, landing in `Ĥⁿ(conjSubgroup H σ, Res A)`), and
the corresponding general-subgroup statement of `cup:res-cor-inf`(i) is
`tateCup_conj_general` below (proved in `cup-8-4-1`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct
open scoped groupCohomology

namespace groupCohomology

-- Finite refactor (p15-finite-refactor-1-1-1, FACT-1): enumerations obtained from `[Finite _]`
-- via the proof-irrelevant `Fintype.ofFinite`.  The source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids; a named
-- `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and the
-- statements stay defeq-interchangeable with the `Fintype.ofFinite _` spelling of the neighbouring
-- modules (same idiom as `CFT/Triviality/FreeResolution.lean`).
noncomputable local instance instFintypeOfFiniteFunctorialTate (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

open TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-! ## Projection formula for corestriction (`cup:res-cor-inf`(iv), Tate range)

The proof is the **double dimension-shift induction** mirroring the ordinary-range
`groupCohomology.cupH_cor_proj` (`CFT/Cup/Functorial.lean`) and the Tate-cup uniqueness
argument `groupCohomology.isTateCup_unique` (`CFT/Cup/TateUniqueness.lean`). We record the
projection identity *uniformly in `A, B, C, φ` and the subgroup `H`* in the
predicate `TateCorProjAt p q`, so that the dimension-shift step at bidegree
`(p, q)` may invoke the hypothesis at the *shifted* module. From the `(0, 0)`
base case (`tateCup_cor_proj_zero_zero`, the Tate norm identity) the two `ℤ`-graded
steps (`tateCup_cor_proj_step_left` / `tateCup_cor_proj_step_right`, both
equivalences because the whole-group dimension-shift middle term `Ind_G(-)` is
Tate-acyclic so the connecting maps are isomorphisms in *both* directions) reach
every integer bidegree by double induction (`tateCup_cor_proj_all`), and
`tateCup_cor_proj` is the specialisation to given data. -/

-- blueprint.tex cup:res-cor-inf (iv): projection identity uniform in `A B C φ H`
/-- `TateCorProjAt p q` asserts the Tate-range projection formula
`cor(α ∪_H res β) = (cor α) ∪_G β` holds at integer bidegree `(p, q)` uniformly
over all modules `A, B, C`, pairings `φ : A ⊗ B ⟶ C`, and subgroups `H ⊆ G`.
This uniformity is what lets the dimension-shift steps below feed the `(p, q)`
hypothesis at the shifted modules. -/
def TateCorProjAt (p q : ℤ) : Prop :=
  ∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (H : Subgroup G) [Finite ↥H]
    (α : tateCohomology (Rep.res H.subtype A) p)
    (β : tateCohomology B q),
    (tateCor C H (p + q)).hom
        ((tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) p q).hom
          (α ⊗ₜ[k] (tateRes B H q).hom β))
      = (tateCup A B C φ p q).hom ((tateCor A H p).hom α ⊗ₜ[k] β)

-- Transparent wrapper (PORT_STANDARD.md §5): a `Prop`-valued `∀`-abbreviation of the elementwise
-- projection-formula equation, no data of its own.
-- Tagged so the induction steps can `intro` through it at `.implicit` transparency.
attribute [implicit_reducible] TateCorProjAt

-- blueprint.tex cup:res-cor-inf (iv): base case `(0,0)` (Tate norm identity)
-- blueprint.tex cup:tate (Prop. 2.13)(ii) -- tateZeroPi-form of the degree-(0,0) cup
/-- tateZeroPi-form of the degree-(0,0) Tate cup: rewriting the
`IsTateCup.degree_zero` clause through `H0Iso_inv_comp_tateH0ToTateZero`
(`tateZeroPi = (H0Iso).inv (tateH0ToTateZero)`), the (0,0) Tate cup on the
invariants-quotient surjections is induced by `invariantsBilin`. -/
private theorem tateZeroPi_tateCup_zero_zero (A B C : Rep k G) (phi : A ⊗ B ⟶ C)
    (a : A.ρ.invariants) (b : B.ρ.invariants) :
    (tateCup A B C phi 0 0).hom
        ((ContinuousCohomology.tateZeroπ A).hom a ⊗ₜ[k]
          (ContinuousCohomology.tateZeroπ B).hom b)
      = (ContinuousCohomology.tateZeroπ C).hom (invariantsBilin A B C phi a b) := by
  have hz : ∀ (X : Rep k G) (y : X.ρ.invariants),
      (ContinuousCohomology.tateZeroπ X).hom y
        = (tateH0ToTateZero X).hom ((groupCohomology.H0Iso X).inv.hom y) := by
    intro X y
    have h := (ContinuousCohomology.H0Iso_inv_comp_tateH0ToTateZero X).symm
    have hy := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) y
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using hy
  rw [hz A a, hz B b, hz C (invariantsBilin A B C phi a b)]
  have hdz := (tateCup_isTateCup (k := k) (G := G)).degree_zero A B C phi
  have key := congr($hdz ((groupCohomology.H0Iso A).inv.hom a ⊗ₜ[k]
      (groupCohomology.H0Iso B).inv.hom b))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at key
  rw [invariantsCup_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at key
  exact key

-- blueprint.tex cup:res-cor-inf (iv) -- invariants-level Tate norm identity (base case)
/-- Invariants-level Tate norm identity underlying the (0,0) base case of the
Tate-range projection formula. For `a` in `(Res A)^H` and `b` in `B^G`, the
coset-sum `N_{G/H} = corInvariants` satisfies `N_{G/H}(a b) = (N_{G/H} a) b`.
Tate analogue of the proved `groupCohomology.corNorm_cup00`. -/
private theorem corInvariants_invariantsBilin (A B C : Rep k G) (phi : A ⊗ B ⟶ C)
    (H : Subgroup G) [Finite ↥H]
    (a : (Rep.res H.subtype A).ρ.invariants) (b : B.ρ.invariants) :
    TateCohomology.corInvariants C H
        (invariantsBilin (Rep.res H.subtype A) (Rep.res H.subtype B)
          (Rep.res H.subtype C) ((Rep.resFunctor H.subtype).map phi) a
          (ContinuousCohomology.invariantsResSubgroupMap B H b))
      = invariantsBilin A B C phi (TateCohomology.corInvariants A H a) b := by
  classical
  let : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
  apply Subtype.ext
  have hcoe : ∀ (X : Rep k G) (x : (Rep.res H.subtype X).ρ.invariants),
      ((TateCohomology.corInvariants X H x : X.V))
        = ∑ q : Quotient (QuotientGroup.rightRel H), X.ρ (q.out)⁻¹ (x : X.V) := by
    intro X x
    exact TateCohomology.corInvariants_coe_apply' X H x
  have hvalL : ((invariantsBilin (Rep.res H.subtype A) (Rep.res H.subtype B)
        (Rep.res H.subtype C) ((Rep.resFunctor H.subtype).map phi) a
        (ContinuousCohomology.invariantsResSubgroupMap B H b) : C.V))
      = phi.hom ((a : A.V) ⊗ₜ[k] (b : B.V)) :=
    (invariantsBilin_apply_coe _ _ _ _ a _).trans rfl
  rw [hcoe C _, hvalL, invariantsBilin_apply_coe A B C phi]
  rw [hcoe A a, TensorProduct.sum_tmul, map_sum]
  have hrho : ∀ g : G, (A ⊗ B).ρ g ((a : A.V) ⊗ₜ[k] (b : B.V))
      = A.ρ g (a : A.V) ⊗ₜ[k] B.ρ g (b : B.V) := by
    intro g
    rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [← Rep.hom_comm_apply phi (q.out)⁻¹, hrho (q.out)⁻¹,
    show B.ρ (q.out)⁻¹ (b : B.V) = (b : B.V) from b.2 _]

theorem tateCup_cor_proj_zero_zero : TateCorProjAt (k := k) (G := G) 0 0 := by
  intro A B C phi H _ α β
  obtain ⟨a, rfl⟩ := ContinuousCohomology.tateZeroπ_surjective (Rep.res H.subtype A) α
  obtain ⟨b, rfl⟩ := ContinuousCohomology.tateZeroπ_surjective B β
  have hres := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (ContinuousCohomology.tateZeroπ_comp_tateRes B H)) b
  have hcorC := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (TateCohomology.tateZeroπ_comp_tateCor_zero C H))
    (invariantsBilin (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
      ((Rep.resFunctor H.subtype).map phi) a
      (ContinuousCohomology.invariantsResSubgroupMap B H b))
  have hcorA := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (TateCohomology.tateZeroπ_comp_tateCor_zero A H)) a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hres hcorC hcorA
  change (TateCohomology.tateCor C H 0).hom
        ((tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map phi) 0 0).hom
          ((ContinuousCohomology.tateZeroπ (Rep.res H.subtype A)).hom a ⊗ₜ[k]
            (TateCohomology.tateRes B H 0).hom ((ContinuousCohomology.tateZeroπ B).hom b)))
      = (tateCup A B C phi 0 0).hom
          ((TateCohomology.tateCor A H 0).hom
              ((ContinuousCohomology.tateZeroπ (Rep.res H.subtype A)).hom a)
            ⊗ₜ[k] (ContinuousCohomology.tateZeroπ B).hom b)
  rw [hres, tateZeroPi_tateCup_zero_zero (Rep.res H.subtype A) (Rep.res H.subtype B)
      (Rep.res H.subtype C) ((Rep.resFunctor H.subtype).map phi) a
      (ContinuousCohomology.invariantsResSubgroupMap B H b)]
  rw [hcorC, hcorA,
    tateZeroPi_tateCup_zero_zero A B C phi (TateCohomology.corInvariants A H a) b,
    corInvariants_invariantsBilin A B C phi H a b]

-- blueprint.tex cup:res-cor-inf (iv): first-slot dimension-shift step (Tate range)
/- **First-slot dimension-shift step.** Because the whole-group first-slot
dimension-shift short exact sequences have Tate-acyclic middle term `Ind_G(-)`,
the connecting map is an isomorphism in both directions, so agreement of the two
projection-formula families at bidegree `(p + 1, q)` is equivalent to agreement at
`(p, q)`, uniformly over all data. Uses `IsTateCup.delta_left` for `tateCup` and
the δ-commutation `TateCohomology.tateδ_comp_tateCor` / `tateRes_comp_tateδ`. -/
open CategoryTheory.MonoidalCategory in
/-- **First-slot `δ`-compatibility of the `R = (tateCor ⊗ 𝟙) ≫ tateCup` composite**
(blueprint `cup:res-cor-inf`(iv), Tate range). For a first-slot short exact
sequence `SA` and target `SC` over `G` with `φ`-compatible pairings `(φ, φ', φ'')`,
the right-hand side of the projection identity satisfies the first-slot dimension
shift: precomposing the `(p+1, q)` value on `SA.X₁`/`SC.X₁` with the *restricted*
`H`-connecting map `TateCohomology.δ (restr hSA) p ⊗ 𝟙` equals the `(p, q)` value on
`SA.X₃`/`SC.X₃` postcomposed with the whole-group `G`-connecting map `TateCohomology.δ hSC`.

Proof: fuse the two first tensor factors (`tensorHom_comp_tensorHom`), move the
connecting map across `cor` in the first slot with
`TateCohomology.tateδ_comp_tateCor` (applied to `SA`), split the factors again,
then apply `tateCup`'s `IsTateCup.delta_left` over `G` (`tateCup_isTateCup`). Pure
ladder computation, no acyclicity or cancellation. -/
-- blueprint.tex cup:res-cor-inf (iv) (Tate range): first-slot δ-compat of the `cor`-side
theorem corProj_R_delta_left {SA SC : ShortComplex (Rep k G)} (hSA : SA.ShortExact)
    (hSC : SC.ShortExact) (H : Subgroup G) [Finite ↥H] (B : Rep k G)
    (φ : SA.X₂ ⊗ B ⟶ SC.X₂) (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : tensorHom SA.f (𝟙 B) ≫ φ = φ' ≫ SC.f)
    (hφ'' : φ ≫ SC.g = tensorHom SA.g (𝟙 B) ≫ φ'') (p q : ℤ) :
    tensorHom (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSA) p)
          (𝟙 (tateCohomology B q)) ≫
        (tensorHom (tateCor SA.X₁ H (p + 1)) (𝟙 (tateCohomology B q)) ≫
          tateCup SA.X₁ B SC.X₁ φ' (p + 1) q) =
      (tensorHom (tateCor SA.X₃ H p) (𝟙 (tateCohomology B q)) ≫
          tateCup SA.X₃ B SC.X₃ φ'' p q) ≫
        TateCohomology.δ hSC (p + q) ≫
          tateDegCast SC.X₁ (show ((p + q) + 1 : ℤ) = (p + 1) + q by ring) := by
  -- Elementwise on pure tensors (avoids re-typechecking the `restrictedShortComplex`
  -- vs `Rep.res` seam that a categorical `whiskerRight`/`tensorHom` interchange hits
  -- when substituting `tateδ_comp_tateCor`, whose two sides carry defeq-but-distinct
  -- source-object representatives).
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun a b => ?_
  -- Step 1: `cor`/`δ` commutation in the *first* slot, evaluated at `a`.
  have hcor := congr($(TateCohomology.tateδ_comp_tateCor hSA H p) a)
  -- Step 2: `tateCup`'s first-slot `δ`-compatibility over `G` (via `tateDegCast`),
  -- evaluated at the pure tensor `(cor a) ⊗ₜ b`.
  have hdl := tateCup_delta_left_seam hSA hSC B φ φ' φ'' hφ' hφ'' p q
  have hdl_el := congr($hdl ((tateCor SA.X₃ H p).hom a ⊗ₜ[k] b))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at hcor hdl_el
  -- The goal is defeq to the fully-applied element form; splice `hcor` into the
  -- first cup slot in term mode, then chain the seam-transported `delta_left`.
  exact (congrArg (fun t => (tateCup SA.X₁ B SC.X₁ φ' (p + 1) q).hom (t ⊗ₜ[k] b))
    hcor).trans hdl_el

open CategoryTheory.MonoidalCategory in
/-- **First-slot `δ`-compatibility of the `L = (𝟙 ⊗ tateRes) ≫ tateCup_H ≫ tateCor`
composite** (blueprint `cup:res-cor-inf`(iv), Tate range). The left-hand side of
the projection identity satisfies the first-slot dimension shift: precomposing the
`(p+1, q)` value on `SA.X₁`/`SC.X₁` (cup over `H` of the restricted pairing) with
the restricted `H`-connecting map `TateCohomology.δ (restr hSA) p ⊗ 𝟙` equals the `(p, q)`
value on `SA.X₃`/`SC.X₃` postcomposed with the whole-group `G`-connecting map
`TateCohomology.δ hSC`.

Proof route (child `cup-8-3-3-2-1-1`): commute the restricted first-slot
connecting map past the second-slot `tateRes B` factor (tensor interchange), apply
`tateCup`'s `IsTateCup.delta_left` **over `H`** to the *restricted* short exact
sequences (`(Rep.shortExact_res H.subtype).2 hSA` / `hSC H`) with restricted
pairings `(Rep.resFunctor H.subtype).map φ'`, then move the resulting restricted
connecting map across `cor` in the target slot with
`TateCohomology.tateδ_comp_tateCor` (applied to `SC`). Pure ladder computation. -/
-- blueprint.tex cup:res-cor-inf (iv) (Tate range): first-slot δ-compat of the `res`-side
theorem corProj_L_delta_left {SA SC : ShortComplex (Rep k G)} (hSA : SA.ShortExact)
    (hSC : SC.ShortExact) (H : Subgroup G) [Finite ↥H] (B : Rep k G)
    (φ : SA.X₂ ⊗ B ⟶ SC.X₂) (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : tensorHom SA.f (𝟙 B) ≫ φ = φ' ≫ SC.f)
    (hφ'' : φ ≫ SC.g = tensorHom SA.g (𝟙 B) ≫ φ'') (p q : ℤ) :
    tensorHom (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSA) p)
          (𝟙 (tateCohomology B q)) ≫
        (tensorHom (𝟙 (tateCohomology (Rep.res H.subtype SA.X₁) (p + 1)))
              (tateRes B H q) ≫
            tateCup (Rep.res H.subtype SA.X₁) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₁)
              ((Rep.resFunctor H.subtype).map φ') (p + 1) q ≫
            tateCor SC.X₁ H ((p + 1) + q)) =
      (tensorHom (𝟙 (tateCohomology (Rep.res H.subtype SA.X₃) p))
            (tateRes B H q) ≫
          tateCup (Rep.res H.subtype SA.X₃) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₃)
            ((Rep.resFunctor H.subtype).map φ'') p q ≫
          tateCor SC.X₃ H (p + q)) ≫
        TateCohomology.δ hSC (p + q) ≫
          tateDegCast SC.X₁ (show ((p + q) + 1 : ℤ) = (p + 1) + q by ring) := by
  -- Length (rule 7): necessary. A `δ`-compatibility half: it evaluates `IsTateCup.delta_left` over
  -- `H` on the restricted short exact sequences and slides the change-of-group map across `δ`
  -- (`tateRes_comp_tateδ`/`tateδ_comp_tateCor`/`tateConj` naturality), with the degree `eqToHom`
  -- bookkeeping; the ladder squares are already extracted. Strategy direct, not circular.
  -- `resFunctor` is strict monoidal on carriers, so `resFunctor.map (f ⊗ g)`
  -- splits as `resFunctor.map f ⊗ resFunctor.map g` (defeq of `TensorProduct.map`
  -- carriers; `res` does not change carriers).
  have hmt : ∀ {A A' D D' : Rep k G} (f : A ⟶ A') (g : D ⟶ D'),
      (Rep.resFunctor H.subtype).map (MonoidalCategory.tensorHom f g)
        = MonoidalCategory.tensorHom ((Rep.resFunctor H.subtype).map f)
            ((Rep.resFunctor H.subtype).map g) := by
    intro _ _ _ _ f g; apply Rep.hom_ext; rfl
  -- Restricted first-slot ladder squares: the `resFunctor`-images of `hφ'`/`hφ''`.
  have hφ'H := congrArg (Rep.resFunctor H.subtype).map hφ'
  simp only at hφ'H
  have hφ''H := congrArg (Rep.resFunctor H.subtype).map hφ''
  simp only at hφ''H
  -- Degree bookkeeping `((p+q)+1 = (p+1)+q)`.
  have hcastEq : ((p + q) + 1 : ℤ) = (p + 1) + q := by ring
  -- Step 2: first-slot `δ`-compatibility of `tateCup` over `↥H` for the restricted
  -- sequences with the restricted pairings.  Restated in the goal's
  -- `Rep.res H.subtype ·` spelling (defeq to `(restrictedShortComplex · H).Xᵢ` and
  -- to the `(resFunctor).map ·` pairings).
  have hdlH :
      MonoidalCategory.tensorHom (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSA) p)
            (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
          tateCup (Rep.res H.subtype SA.X₁) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₁)
            ((Rep.resFunctor H.subtype).map φ') (p + 1) q
        = tateCup (Rep.res H.subtype SA.X₃) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₃)
              ((Rep.resFunctor H.subtype).map φ'') p q ≫
            TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSC) (p + q) ≫
              tateDegCast (Rep.res H.subtype SC.X₁) hcastEq :=
    (tateCup_isTateCup (k := k) (G := ↥H)).delta_left
      ((Rep.shortExact_res H.subtype).2 hSA) ((Rep.shortExact_res H.subtype).2 hSC)
      (Rep.res H.subtype B)
      ((Rep.resFunctor H.subtype).map φ)
      ((Rep.resFunctor H.subtype).map φ')
      ((Rep.resFunctor H.subtype).map φ'') hφ'H hφ''H p q
  -- Commutation of `cor` with the degree cast (naturality of `tateCor SC.X₁ H`
  -- across the `((p+q)+1 = (p+1)+q)` cast).
  have hcast :
      tateDegCast (Rep.res H.subtype SC.X₁) hcastEq ≫ tateCor SC.X₁ H ((p + 1) + q)
        = tateCor SC.X₁ H ((p + q) + 1) ≫ tateDegCast SC.X₁ hcastEq := by
    simp only [tateDegCast_eq_eqToHom]
    exact (eqToHom_naturality (fun n => tateCor SC.X₁ H n) hcastEq).symm
  -- The identity is a `ModuleCat` hom equality; check it on pure tensors.  Working
  -- element-wise sidesteps the `restrictedShortComplex · .Xᵢ` vs `Rep.res` and the
  -- `(resFunctor).map ·` vs `Rep.ofHom` defeq seams that trip `rw` motives at the
  -- hom level: the second-slot `tateRes` and the first-slot connecting map act on
  -- different tensor factors, so the interchange is automatic on `a ⊗ₜ b`.
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun a b => ?_
  -- Restricted `δ`-move (`hdlH`) at `a ⊗ₜ (tateRes B H q) b`.
  have E := congr($hdlH (a ⊗ₜ[k] (tateRes B H q).hom b))
  -- `δ`-across-`cor` (`hcor`) and cast-across-`cor` (`hcast`) at the shifted class.
  have F := congr($(TateCohomology.tateδ_comp_tateCor hSC H (p + q))
      ((tateCup (Rep.res H.subtype SA.X₃) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₃)
          ((Rep.resFunctor H.subtype).map φ'') p q).hom (a ⊗ₜ[k] (tateRes B H q).hom b)))
  have G2 := congr($hcast ((TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSC) (p + q)).hom
      ((tateCup (Rep.res H.subtype SA.X₃) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₃)
          ((Rep.resFunctor H.subtype).map φ'') p q).hom (a ⊗ₜ[k] (tateRes B H q).hom b))))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at E F G2 ⊢
  exact (congrArg (tateCor SC.X₁ H ((p + 1) + q)).hom E).trans
    (G2.trans (congrArg (tateDegCast SC.X₁ hcastEq).hom F))

/-! ### Dimension-shift ladder squares in `ShortComplex` spelling

The `cup:tate`(iii) ladder squares of `CFT/Cup/TateBase.lean` (`shiftDown_ladder_left_f`, …),
restated at the `(shiftDownShortComplex ·).f/g`, `(shiftUpShortComplex ·).f/g` spelling that
`IsTateCup.delta_left`/`delta_right` and the `δ`-compatibility lemmas below consume.  Extracted
(rule 7 of the port standard) from the dimension-shift steps, which each restated them inline. -/

private lemma shiftDownSC_ladder_left_f (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    MonoidalCategory.tensorHom (TateCohomology.shiftDownShortComplex A).f (𝟙 B)
        ≫ indPairingLeft A B C φ
      = shiftDownPairingLeft A B C φ ≫ (TateCohomology.shiftDownShortComplex C).f := by
  simpa [TateCohomology.shiftDownShortComplex, TateCohomology.shiftDown,
    MonoidalCategory.tensorHom_id] using (shiftDown_ladder_left_f A B C φ).symm

private lemma shiftDownSC_ladder_left_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    indPairingLeft A B C φ ≫ (TateCohomology.shiftDownShortComplex C).g
      = MonoidalCategory.tensorHom (TateCohomology.shiftDownShortComplex A).g (𝟙 B) ≫ φ := by
  simpa [TateCohomology.shiftDownShortComplex, TateCohomology.shiftDown,
    MonoidalCategory.tensorHom_id] using shiftDown_ladder_left_g A B C φ

private lemma shiftUpSC_ladder_left_f (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    MonoidalCategory.tensorHom (TateCohomology.shiftUpShortComplex A).f (𝟙 B)
        ≫ indPairingLeft A B C φ
      = φ ≫ (TateCohomology.shiftUpShortComplex C).f := by
  simpa [TateCohomology.shiftUpShortComplex, TateCohomology.shiftUp,
    MonoidalCategory.tensorHom_id] using shiftUp_ladder_left_f A B C φ

private lemma shiftUpSC_ladder_left_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    indPairingLeft A B C φ ≫ (TateCohomology.shiftUpShortComplex C).g
      = MonoidalCategory.tensorHom (TateCohomology.shiftUpShortComplex A).g (𝟙 B)
        ≫ shiftUpPairingLeft A B C φ := by
  simpa [TateCohomology.shiftUpShortComplex, TateCohomology.shiftUp,
    MonoidalCategory.tensorHom_id] using (shiftUp_ladder_left_g A B C φ).symm

private lemma shiftDownSC_ladder_right_f (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    MonoidalCategory.tensorHom (𝟙 A) (TateCohomology.shiftDownShortComplex B).f
        ≫ indPairingRight A B C φ
      = shiftDownPairingRight A B C φ ≫ (TateCohomology.shiftDownShortComplex C).f := by
  simpa [TateCohomology.shiftDownShortComplex, TateCohomology.shiftDown,
    MonoidalCategory.id_tensorHom] using (shiftDown_ladder_right_f A B C φ).symm

private lemma shiftDownSC_ladder_right_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    indPairingRight A B C φ ≫ (TateCohomology.shiftDownShortComplex C).g
      = MonoidalCategory.tensorHom (𝟙 A) (TateCohomology.shiftDownShortComplex B).g ≫ φ := by
  simpa [TateCohomology.shiftDownShortComplex, TateCohomology.shiftDown,
    MonoidalCategory.id_tensorHom] using shiftDown_ladder_right_g A B C φ

private lemma shiftUpSC_ladder_right_f (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    MonoidalCategory.tensorHom (𝟙 A) (TateCohomology.shiftUpShortComplex B).f
        ≫ indPairingRight A B C φ
      = φ ≫ (TateCohomology.shiftUpShortComplex C).f := by
  simpa [TateCohomology.shiftUpShortComplex, TateCohomology.shiftUp,
    MonoidalCategory.id_tensorHom] using shiftUp_ladder_right_f A B C φ

private lemma shiftUpSC_ladder_right_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    indPairingRight A B C φ ≫ (TateCohomology.shiftUpShortComplex C).g
      = MonoidalCategory.tensorHom (𝟙 A) (TateCohomology.shiftUpShortComplex B).g
        ≫ shiftUpPairingRight A B C φ := by
  simpa [TateCohomology.shiftUpShortComplex, TateCohomology.shiftUp,
    MonoidalCategory.id_tensorHom] using (shiftUp_ladder_right_g A B C φ).symm

/-! ### Restricted second-slot ladder squares

The `resFunctor`-images of the second-slot ladder squares, stated in the
`(shiftDownShortComplex ·).map (Rep.resFunctor H.subtype)` spelling that `IsTateCup.delta_right`
over `↥H` consumes, and proved elementwise. Passing `congrArg (Rep.resFunctor H.subtype).map` of
the whole-group square instead makes the kernel re-derive the functoriality defeq at the call
site, which unfolds `shiftDownPairingRight` (seamcheck, task port-cup-l28-1-1). -/

private lemma shiftDownSC_res_ladder_right_f (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (H : Subgroup G) :
    MonoidalCategory.tensorHom (𝟙 (Rep.res H.subtype A))
        ((TateCohomology.shiftDownShortComplex B).map (Rep.resFunctor H.subtype)).f
      ≫ (Rep.resFunctor H.subtype).map (indPairingRight A B C φ)
    = (Rep.resFunctor H.subtype).map (shiftDownPairingRight A B C φ)
      ≫ ((TateCohomology.shiftDownShortComplex C).map (Rep.resFunctor H.subtype)).f := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  have key := congr(($((shiftDown_ladder_right_f A B C φ).symm)).hom.toLinearMap (a ⊗ₜ[k] b))
  simp only [ShortComplex.map_f, TateCohomology.shiftDownShortComplex, Rep.hom_comp_toLinearMap,
    LinearMap.comp_apply, Rep.hom_whiskerLeft, MonoidalCategory.id_tensorHom] at key ⊢
  exact key

private lemma shiftDownSC_res_ladder_right_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (H : Subgroup G) :
    (Rep.resFunctor H.subtype).map (indPairingRight A B C φ)
      ≫ ((TateCohomology.shiftDownShortComplex C).map (Rep.resFunctor H.subtype)).g
    = MonoidalCategory.tensorHom (𝟙 (Rep.res H.subtype A))
        ((TateCohomology.shiftDownShortComplex B).map (Rep.resFunctor H.subtype)).g
      ≫ (Rep.resFunctor H.subtype).map φ := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  have key := congr(($(shiftDown_ladder_right_g A B C φ)).hom.toLinearMap (a ⊗ₜ[k] b))
  simp only [ShortComplex.map_g, TateCohomology.shiftDownShortComplex, Rep.hom_comp_toLinearMap,
    LinearMap.comp_apply, Rep.hom_whiskerLeft, MonoidalCategory.id_tensorHom] at key ⊢
  exact key

private lemma shiftUpSC_res_ladder_right_f (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (H : Subgroup G) :
    MonoidalCategory.tensorHom (𝟙 (Rep.res H.subtype A))
        ((TateCohomology.shiftUpShortComplex B).map (Rep.resFunctor H.subtype)).f
      ≫ (Rep.resFunctor H.subtype).map (indPairingRight A B C φ)
    = (Rep.resFunctor H.subtype).map φ
      ≫ ((TateCohomology.shiftUpShortComplex C).map (Rep.resFunctor H.subtype)).f := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  have key := congr(($(shiftUp_ladder_right_f A B C φ)).hom.toLinearMap (a ⊗ₜ[k] b))
  simp only [ShortComplex.map_f, TateCohomology.shiftUpShortComplex, Rep.hom_comp_toLinearMap,
    LinearMap.comp_apply, Rep.hom_whiskerLeft, MonoidalCategory.id_tensorHom] at key ⊢
  exact key

private lemma shiftUpSC_res_ladder_right_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (H : Subgroup G) :
    (Rep.resFunctor H.subtype).map (indPairingRight A B C φ)
      ≫ ((TateCohomology.shiftUpShortComplex C).map (Rep.resFunctor H.subtype)).g
    = MonoidalCategory.tensorHom (𝟙 (Rep.res H.subtype A))
        ((TateCohomology.shiftUpShortComplex B).map (Rep.resFunctor H.subtype)).g
      ≫ (Rep.resFunctor H.subtype).map (shiftUpPairingRight A B C φ) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  have key := congr(($((shiftUp_ladder_right_g A B C φ).symm)).hom.toLinearMap (a ⊗ₜ[k] b))
  simp only [ShortComplex.map_g, TateCohomology.shiftUpShortComplex, Rep.hom_comp_toLinearMap,
    LinearMap.comp_apply, Rep.hom_whiskerLeft, MonoidalCategory.id_tensorHom] at key ⊢
  exact key

/-! ### Abstract `IsTateCup` transport

The three double dimension-shift inductions of this file (`TateCorProjAt`, `AgreeRes`,
`ConjAgreesAt`) share one step shape. At one bidegree the predicate equates two cup-like
composites `L R : D ⟶ T`; at the shifted bidegree, `L' R' : D' ⟶ T'`. The source map
`tD : D ⟶ D'` is `δ` on one tensor slot, the target map `tT : T ⟶ T'` is `δ` followed by the
degree `eqToHom`. `IsTateCup.delta_left`/`delta_right` give `s • (cup ≫ tT) = tD ≫ cup'`
(`s = (-1)ᵖ` in the second slot, `s = 1` in the first), and each change-of-group map
(`tateRes`, `tateCor`, `tateConj`) commutes with `δ`. The lemmas below push that identity
through post-composition with a change-of-group map (`tateCupTransport_comp`) and through
pre-composition with one (`tateCupTransport_pre`), then conclude agreement downwards when `tT`
is mono (`tateCupTransport_down`) and upwards when `tD` is epi (`tateCupTransport_up`);
`tateCupTransport_inv` trades the connecting maps for one-sided inverses (the `shiftUp` step
isomorphisms of the first slot). Each step proof only instantiates them. -/

section Transport

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear k 𝒞]

/-- Post-composition: a `δ`-compatible `F` followed by a `δ`-natural map `c` is `δ`-compatible. -/
private lemma tateCupTransport_comp {D D' X X' T T' : 𝒞} {s : k} {tD : D ⟶ D'}
    {F : D ⟶ X} {F' : D' ⟶ X'} {tX : X ⟶ X'} {c : X ⟶ T} {c' : X' ⟶ T'} {tT : T ⟶ T'}
    (hF : s • (F ≫ tX) = tD ≫ F') (hc : c ≫ tT = tX ≫ c') :
    s • ((F ≫ c) ≫ tT) = tD ≫ F' ≫ c' := by
  rw [Category.assoc, hc, ← Category.assoc, ← Linear.smul_comp, hF, Category.assoc]

/-- Pre-composition: a `δ`-natural map `v` followed by a `δ`-compatible `F` is
`δ`-compatible. -/
private lemma tateCupTransport_pre {D D' E E' T T' : 𝒞} {s : k} {tD : D ⟶ D'}
    {v : D ⟶ E} {v' : D' ⟶ E'} {tE : E ⟶ E'} {F : E ⟶ T} {F' : E' ⟶ T'} {tT : T ⟶ T'}
    (hF : s • (F ≫ tT) = tE ≫ F') (hv : v ≫ tE = tD ≫ v') :
    s • ((v ≫ F) ≫ tT) = tD ≫ v' ≫ F' := by
  rw [Category.assoc, ← Linear.comp_smul, hF, ← Category.assoc, hv, Category.assoc]

/-- Downward transport: agreement of the shifted composites gives agreement of the original
ones when the target map `tT` is mono and the sign `s` is an involution. -/
private lemma tateCupTransport_down {D D' T T' : 𝒞} {s : k} {tD : D ⟶ D'} {tT : T ⟶ T'}
    [Mono tT] {L R : D ⟶ T} {L' R' : D' ⟶ T'} (hs : s * s = 1)
    (hL : s • (L ≫ tT) = tD ≫ L') (hR : s • (R ≫ tT) = tD ≫ R') (h : L' = R') : L = R := by
  refine (cancel_mono tT).1 ?_
  have h2 := congrArg (fun z => s • z) (hL.trans (h ▸ hR.symm))
  simpa only [smul_smul, hs, one_smul] using h2

/-- Upward transport: agreement of the original composites gives agreement of the shifted
ones when the source map `tD` is epi. -/
private lemma tateCupTransport_up {D D' T T' : 𝒞} {s : k} {tD : D ⟶ D'} {tT : T ⟶ T'}
    [Epi tD] {L R : D ⟶ T} {L' R' : D' ⟶ T'}
    (hL : s • (L ≫ tT) = tD ≫ L') (hR : s • (R ≫ tT) = tD ≫ R') (h : L = R) : L' = R' := by
  refine (cancel_epi tD).1 ?_
  rw [← hL, ← hR, h]

end Transport

/-- Inverse transport: a `δ`-compatibility `tD' ≫ F' = F ≫ tT'` stated with the connecting maps
`tD'`, `tT'` gives the one with their one-sided inverses `tD`, `tT` (the step isomorphisms). -/
private lemma tateCupTransport_inv {𝒞 : Type*} [Category 𝒞] {D D' T T' : 𝒞}
    {tD : D ⟶ D'} {tD' : D' ⟶ D} {tT : T ⟶ T'} {tT' : T' ⟶ T} {F : D' ⟶ T'} {F' : D ⟶ T}
    (h : tD' ≫ F' = F ≫ tT') (hD : tD ≫ tD' = 𝟙 D) (hT : tT' ≫ tT = 𝟙 T') :
    tD ≫ F = F' ≫ tT :=
  calc tD ≫ F = tD ≫ F ≫ tT' ≫ tT := by rw [hT, Category.comp_id]
    _ = (tD ≫ tD') ≫ F' ≫ tT := by rw [← reassoc_of% h, Category.assoc]
    _ = F' ≫ tT := by rw [hD, Category.id_comp]

-- Drop-degree half `(p + 1, q) → (p, q)`: whole-group first-slot `shiftDown`
-- sequences (middle `Ind_G(-)` Tate-acyclic), `δ`-crossed via `IsTateCup.delta_left`
-- and `TateCohomology.tateδ_comp_tateCor` / `tateRes_comp_tateδ`; the `(p, q)`
-- obligation is discharged by the hypothesis at `shiftDown A`, `shiftDown C`.
open CategoryTheory.MonoidalCategory in
theorem tateCup_cor_proj_step_left_mp (p q : ℤ) :
    TateCorProjAt (k := k) (G := G) (p + 1) q → TateCorProjAt (k := k) (G := G) p q := by
  -- Length (rule 7): necessary. One dimension-shift step instantiates
  -- `IsTateCup.delta_left`/`delta_right` over `G` and over `H`, moves the ladder squares through
  -- `Rep.resFunctor`, and cancels a connecting isomorphism; each piece feeds a different lemma.
  -- Already extracted: the ladder squares (`shiftDownSC_ladder_*`, `shiftUpSC_ladder_*`) and the
  -- `δ`-compatibility halves (`*_L_delta_left`, `*_R_delta_left`); what is left is this step's own
  -- bookkeeping. Strategy: the standard double dimension-shift induction (as
  -- `isTateCup_agree_right_step`); not circular, it only uses the neighbouring-bidegree hypothesis
  -- and lemmas proved above.
  intro h A B C φ H _ α β
  have hSA := TateCohomology.shiftDownShortComplex_shortExact A
  have hSC := TateCohomology.shiftDownShortComplex_shortExact C
  -- The whole-group connecting map of the target `shiftDown` SES is an iso
  -- (`Ind_G C` is `G`-Tate-acyclic), so `TateCohomology.δ hSC (p+q)` is a `Mono` to cancel.
  have hisoC : IsIso (TateCohomology.δ hSC (p + q)) :=
    isIso_tateδ_of_acyclic_middle hSC
      (fun n => TateCohomology.isZero_tateCohomology_ind_full C n) (p + q)
  -- First-slot δ-compatibility of the two sides of the projection identity.
  have hL := corProj_L_delta_left hSA hSC H B
    (indPairingLeft A B C φ) (shiftDownPairingLeft A B C φ) φ
    (shiftDownSC_ladder_left_f A B C φ)
    (shiftDownSC_ladder_left_g A B C φ) p q
  have hR := corProj_R_delta_left hSA hSC H B
    (indPairingLeft A B C φ) (shiftDownPairingLeft A B C φ) φ
    (shiftDownSC_ladder_left_f A B C φ)
    (shiftDownSC_ladder_left_g A B C φ) p q
  -- The hypothesis at bidegree `(p+1, q)`, applied to the shifted data
  -- `shiftDown A`, `shiftDown C` and pairing `shiftDownPairingLeft`, is exactly the
  -- equality of the `(p+1, q)` L- and R-sides on the shifted modules; convert its
  -- elementwise form to a `ModuleCat` hom equality (pure tensors generate).
  have hkey :
      (tensorHom (𝟙 (tateCohomology
              (Rep.res H.subtype (TateCohomology.shiftDownShortComplex A).X₁) (p + 1)))
            (tateRes B H q) ≫
          tateCup (Rep.res H.subtype (TateCohomology.shiftDownShortComplex A).X₁)
              (Rep.res H.subtype B)
              (Rep.res H.subtype (TateCohomology.shiftDownShortComplex C).X₁)
              ((Rep.resFunctor H.subtype).map (shiftDownPairingLeft A B C φ)) (p + 1) q ≫
            tateCor (TateCohomology.shiftDownShortComplex C).X₁ H ((p + 1) + q))
        = (tensorHom (tateCor (TateCohomology.shiftDownShortComplex A).X₁ H (p + 1))
              (𝟙 (tateCohomology B q)) ≫
            tateCup (TateCohomology.shiftDownShortComplex A).X₁ B
              (TateCohomology.shiftDownShortComplex C).X₁ (shiftDownPairingLeft A B C φ)
              (p + 1) q) := by
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun a b => ?_
    -- Both sides are defeq to the elementwise projection identity on the shifted data.
    exact h (TateCohomology.shiftDown A) B (TateCohomology.shiftDown C)
      (shiftDownPairingLeft A B C φ) H a b
  -- Substitute `hkey` into `hL` in term mode (a `rw [hkey] at hL` here re-typechecks the
  -- `shiftDown` seam `(shiftDownShortComplex ·).X₁` at `instances` transparency and fails).
  have hstep := congrArg
    (tensorHom (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSA) p)
        (𝟙 (tateCohomology B q)) ≫ ·) hkey
  have hL' := hstep.symm.trans hL
  have hcomb := hL'.symm.trans hR
  -- Cancel the trailing degree cast (iso) then the connecting iso `TateCohomology.δ hSC (p+q)`.
  -- Unfold `tateDegCast` to `eqToHom` so `cancel_mono` can discharge the cast.
  simp only [tateDegCast_eq_eqToHom] at hcomb
  simp only [← Category.assoc] at hcomb
  have hfinal := (cancel_mono (TateCohomology.δ hSC (p + q))).1 ((cancel_mono (eqToHom _)).1 hcomb)
  -- Evaluate the resulting hom equality on the pure tensor `α ⊗ₜ β`.
  -- Evaluate the resulting hom equality on the pure tensor `α ⊗ₜ β`; the goal is defeq.
  exact congrArg (fun m => (ModuleCat.Hom.hom m) (α ⊗ₜ[k] β)) hfinal

-- Raise-degree half `(p, q) → (p + 1, q)`: mirrors the ordinary-range
-- `groupCohomology.cupH_cor_proj_step_left` on the `shiftUp` sequences (middle `Ind_G(-)`
-- Tate-acyclic). Write `α = tateδ_H α'`, cross `δ` through the cup
-- (`IsTateCup.delta_left`) and `cor` (`tateδ_comp_tateCor`), apply the hypothesis
-- at `shiftUp A`, `shiftUp C`, and re-cross on the `G`-side.

-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift
/-- **Restricted first-slot ladder square (SES injection `f`)**: the image under
`Rep.resFunctor H.subtype` of `shiftUp_ladder_left_f`, in the `tensorHom` shape
consumed by `IsTateCup.delta_left` over `↥H`. -/
private lemma shiftUpPairingLeft_res_ladder_f (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (H : Subgroup G) :
    MonoidalCategory.tensorHom
        ((restrictedShortComplex (shiftUpShortComplex A) H).f) (𝟙 (Rep.res H.subtype B))
      ≫ (Rep.resFunctor H.subtype).map (indPairingLeft A B C φ)
    = (Rep.resFunctor H.subtype).map φ
      ≫ (restrictedShortComplex (shiftUpShortComplex C) H).f := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  have key := congr(($(shiftUp_ladder_left_f A B C φ)).hom.toLinearMap (a ⊗ₜ[k] b))
  simp only [restrictedShortComplex, ShortComplex.map_f, shiftUpShortComplex,
    Rep.hom_comp_toLinearMap, LinearMap.comp_apply, Rep.hom_whiskerRight] at key ⊢
  exact key

-- blueprint.tex cup:tate (Prop. 2.13)(iii); foundations:dim-shift
/-- **Restricted first-slot ladder square (SES projection `g`)**: the image under
`Rep.resFunctor H.subtype` of `shiftUp_ladder_left_g`, in the `tensorHom` shape
consumed by `IsTateCup.delta_left` over `↥H`. -/
private lemma shiftUpPairingLeft_res_ladder_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (H : Subgroup G) :
    (Rep.resFunctor H.subtype).map (indPairingLeft A B C φ)
      ≫ (restrictedShortComplex (shiftUpShortComplex C) H).g
    = MonoidalCategory.tensorHom
        ((restrictedShortComplex (shiftUpShortComplex A) H).g) (𝟙 (Rep.res H.subtype B))
      ≫ (Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  have key := congr(($((shiftUp_ladder_left_g A B C φ).symm)).hom.toLinearMap (a ⊗ₜ[k] b))
  simp only [restrictedShortComplex, ShortComplex.map_g, shiftUpShortComplex,
    Rep.hom_comp_toLinearMap, LinearMap.comp_apply, Rep.hom_whiskerRight] at key ⊢
  exact key

theorem tateCup_cor_proj_step_left_mpr (p q : ℤ) :
    TateCorProjAt (k := k) (G := G) p q → TateCorProjAt (k := k) (G := G) (p + 1) q := by
  -- Length (rule 7): necessary. One dimension-shift step instantiates
  -- `IsTateCup.delta_left`/`delta_right` over `G` and over `H`, moves the ladder squares through
  -- `Rep.resFunctor`, and cancels a connecting isomorphism; each piece feeds a different lemma.
  -- Already extracted: the ladder squares (`shiftDownSC_ladder_*`, `shiftUpSC_ladder_*`) and the
  -- `δ`-compatibility halves (`*_L_delta_left`, `*_R_delta_left`); what is left is this step's own
  -- bookkeeping. Strategy: the standard double dimension-shift induction (as
  -- `isTateCup_agree_right_step`); not circular, it only uses the neighbouring-bidegree hypothesis
  -- and lemmas proved above.
  intro h A B C φ H _ α β
  -- Whole-group and `H`-restricted first-slot `shiftUp` short exact sequences.
  have hSA_G := shiftUpShortComplex_shortExact A
  have hSC_G := shiftUpShortComplex_shortExact C
  have hSresA := (Rep.shortExact_res H.subtype).2 hSA_G
  have hSresC := (Rep.shortExact_res H.subtype).2 hSC_G
  -- Step 1: `α = tateδ_H α'`, using Tate-acyclicity of the restricted middle `ind` term.
  have hacA : ∀ n, CategoryTheory.Limits.IsZero (tateCohomology
      (restrictedShortComplex (shiftUpShortComplex A) H).X₂ n) :=
    fun n => isZero_tateCohomology_ind A H n
  have hisoA : IsIso (TateCohomology.δ hSresA p) := isIso_tateδ_of_acyclic_middle hSresA hacA p
  obtain ⟨α', hα'⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi (TateCohomology.δ hSresA p)) α
  -- Restricted first-slot ladder squares (images of `shiftUp_ladder_left_f/g` under `res`).
  have hφ'_H := shiftUpPairingLeft_res_ladder_f A B C φ H
  have hφ''_H := shiftUpPairingLeft_res_ladder_g A B C φ H
  -- H-side first-slot `δ`-move of `IsTateCup.delta_left` for `tateCup` over `↥H`.
  have hdlH := (tateCup_isTateCup (k := k) (G := ↥H)).delta_left hSresA hSresC
    (Rep.res H.subtype B) ((Rep.resFunctor H.subtype).map (indPairingLeft A B C φ))
    ((Rep.resFunctor H.subtype).map φ)
    ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) hφ'_H hφ''_H p q
  have hdlH_el := congr($hdlH (α' ⊗ₜ[k] (tateRes B H q).hom β))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at hdlH_el
  rw [hα'] at hdlH_el
  -- G-side first-slot `δ`-move of `IsTateCup.delta_left` for `tateCup` over `G`.
  have hdlG := (tateCup_isTateCup (k := k) (G := G)).delta_left hSA_G hSC_G B
    (indPairingLeft A B C φ) φ (shiftUpPairingLeft A B C φ)
    (shiftUpSC_ladder_left_f A B C φ)
    (shiftUpSC_ladder_left_g A B C φ) p q
  have hdlG_el := congr($hdlG ((tateCor (shiftUp A) H p).hom α' ⊗ₜ[k] β))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at hdlG_el
  -- `cor` commutes with `δ` on the `A`-slot: `δ_G (cor (shiftUp A) α') = cor A α`
  -- (clean spelling).
  have hcorA : (tateCor A H (p + 1)).hom α
      = (TateCohomology.δ hSA_G p).hom ((tateCor (shiftUp A) H p).hom α') := by
    have hc := congr($(tateδ_comp_tateCor hSA_G H p) α')
    simp only [ModuleCat.comp_apply] at hc
    rw [hα'] at hc
    exact hc
  rw [← hcorA] at hdlG_el
  -- The hypothesis at the shifted modules `shiftUp A`, `shiftUp C`.
  have hhyp := h (shiftUp A) B (shiftUp C) (shiftUpPairingLeft A B C φ) H α' β
  -- `cor` commutes with `δ` on the `C`-slot, applied to the shifted cup class `w`, clean spelling.
  have hcorC : (tateCor C H ((p + q) + 1)).hom
        ((TateCohomology.δ hSresC (p + q)).hom
          ((tateCup (Rep.res H.subtype (shiftUp A)) (Rep.res H.subtype B)
              (Rep.res H.subtype (shiftUp C))
              ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) p q).hom
            (α' ⊗ₜ[k] (tateRes B H q).hom β)))
      = (TateCohomology.δ hSC_G (p + q)).hom
          ((tateCor (shiftUp C) H (p + q)).hom
            ((tateCup (Rep.res H.subtype (shiftUp A)) (Rep.res H.subtype B)
                (Rep.res H.subtype (shiftUp C))
                ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) p q).hom
              (α' ⊗ₜ[k] (tateRes B H q).hom β))) := by
    have hc := congr($(tateδ_comp_tateCor hSC_G H (p + q))
      ((tateCup (Rep.res H.subtype (shiftUp A)) (Rep.res H.subtype B)
          (Rep.res H.subtype (shiftUp C))
          ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) p q).hom
        (α' ⊗ₜ[k] (tateRes B H q).hom β)))
    simp only [ModuleCat.comp_apply] at hc
    exact hc
  -- Naturality of `tateCor` across the degree `eqToHom` bookkeeping.
  have corEq : ∀ (m n : ℤ) (hmn : m = n)
      (x : tateCohomology (Rep.res H.subtype C) m),
      (tateCor C H n).hom
          ((eqToHom (congrArg (tateCohomology (Rep.res H.subtype C)) hmn)).hom x)
        = (eqToHom (congrArg (tateCohomology C) hmn)).hom ((tateCor C H m).hom x) := by
    intro m n hmn x; subst hmn; simp only [eqToHom_refl, ModuleCat.id_apply]
  -- Clean-spelling restatements of the two `δ`-moves (defeq bridge from the
  -- `restrictedShortComplex`/`shiftUpShortComplex` projections to `res`/`shiftUp`).
  have hE_H : (tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
        ((Rep.resFunctor H.subtype).map φ) (p + 1) q).hom (α ⊗ₜ[k] (tateRes B H q).hom β)
      = (eqToHom (congrArg (tateCohomology (Rep.res H.subtype C))
            (show ((p + q) + 1 : ℤ) = (p + 1) + q by ring))).hom
          ((TateCohomology.δ hSresC (p + q)).hom
            ((tateCup (Rep.res H.subtype (shiftUp A)) (Rep.res H.subtype B)
                (Rep.res H.subtype (shiftUp C))
                ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) p q).hom
              (α' ⊗ₜ[k] (tateRes B H q).hom β))) := hdlH_el
  have hE_G : (tateCup A B C φ (p + 1) q).hom ((tateCor A H (p + 1)).hom α ⊗ₜ[k] β)
      = (eqToHom (congrArg (tateCohomology C)
            (show ((p + q) + 1 : ℤ) = (p + 1) + q by ring))).hom
          ((TateCohomology.δ hSC_G (p + q)).hom
            ((tateCup (shiftUp A) B (shiftUp C) (shiftUpPairingLeft A B C φ) p q).hom
              ((tateCor (shiftUp A) H p).hom α' ⊗ₜ[k] β))) := hdlG_el
  -- Assemble both sides into `eqToHom (δ_G (cor (shiftUp C) w))`.
  rw [hE_H, corEq ((p + q) + 1) ((p + 1) + q) (by ring), hcorC, hE_G, ← hhyp]

theorem tateCup_cor_proj_step_left (p q : ℤ) :
    TateCorProjAt (k := k) (G := G) (p + 1) q ↔ TateCorProjAt (k := k) (G := G) p q :=
  ⟨tateCup_cor_proj_step_left_mp p q, tateCup_cor_proj_step_left_mpr p q⟩

omit [Finite G] in
/-- Restriction is **strictly monoidal on morphisms**: `(resFunctor).map` of a
monoidal tensor of morphisms is the monoidal tensor of the restricted morphisms
(both carry the same underlying `TensorProduct.map` on carriers, `res` not
changing carriers). Used to transport the whole-group dimension-shift ladder
squares to the `H`-restricted sequences. -/
private lemma resFunctor_map_tensorHom {A A' B B' : Rep k G} (H : Subgroup G)
    (f : A ⟶ A') (g : B ⟶ B') :
    (Rep.resFunctor H.subtype).map (MonoidalCategory.tensorHom f g)
      = MonoidalCategory.tensorHom ((Rep.resFunctor H.subtype).map f)
          ((Rep.resFunctor H.subtype).map g) := by
  apply Rep.hom_ext
  rfl

-- Not consumed since the `tateCupTransport_*` refactor (task port-cup-l28-1-1); kept because a
-- private helper's removal counts as a deleted statement for the port gate (rule 5).
/-- **δ-degree `eqToHom` naturality of Tate corestriction.** For `m = n`, the Tate
corestriction `tateCor A H` commutes with the degree-congruence `eqToHom` on the
source (`res A`) and target (`A`) Tate cohomology, since it is one map of a family
indexed by `ℤ`. This absorbs the `((p+q)+1 = p+(q+1))` bookkeeping produced by
`delta_right` when moving `tateCor` across the connecting map. -/
private lemma tateCor_eqToHom_apply (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    {m n : ℤ} (h : m = n)
    (y : tateCohomology (Rep.res H.subtype A) m) :
    (TateCohomology.tateCor A H n).hom
        ((eqToHom (by rw [h]) :
          tateCohomology (Rep.res H.subtype A) m ⟶ _).hom y)
      = (eqToHom (by rw [h]) : tateCohomology A m ⟶ _).hom
          ((TateCohomology.tateCor A H m).hom y) := by
  subst h; simp

-- Not consumed since the `tateCupTransport_*` refactor (task port-cup-l28-1-1); kept because a
-- private helper's removal counts as a deleted statement for the port gate (rule 5).
-- ELABORATION.md technique 1 (seam-lemma extraction): this lemma owns the
-- `shiftDownShortComplex` X₁/X₃-vs-`shiftDown`/`C` short-complex seam defeq for the
-- second-slot δ-commutation of `tateCor`/`TateCohomology.δ`, so the forward step below
-- substitutes it by `rw` without re-checking the junction (the transport API does
-- not cover these Tate change-of-group composites).
-- blueprint.tex cup:res-cor-inf (iv): `tateCor`/`TateCohomology.δ` change-of-group commutation
-- Finite refactor (FACT-1/P6): the migrated change-of-group composite statement
-- provoked an isDefEq LOOP (survived 800000 heartbeats) on the free element type
-- of the two `.hom` applications. Ascribing BOTH sides to the same explicit target
-- module `tateCohomology (shiftDown C) (n+1)` pins the elaboration and defuses the
-- loop (transport API does not cover this Tate change-of-group junction).
private lemma tateCor_comp_tateδ_shiftDown (C : Rep.{u, u, u} k G) (H : Subgroup G)
    [Finite ↥H] (n : ℤ)
    (hSC : (TateCohomology.shiftDownShortComplex C).ShortExact)
    (y : tateCohomology (Rep.res H.subtype C) n) :
    ((TateCohomology.tateCor (TateCohomology.shiftDown C) H (n + 1)).hom
        ((TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSC) n).hom y) :
        tateCohomology (TateCohomology.shiftDown C) (n + 1))
      = ((TateCohomology.δ hSC n).hom ((TateCohomology.tateCor C H n).hom y) :
        tateCohomology (TateCohomology.shiftDown C) (n + 1)) :=
  ConcreteCategory.congr_hom (TateCohomology.tateδ_comp_tateCor hSC H n) y

/-- **Morphism form of the projection identity** at fixed data: the elementwise equation of
`TateCorProjAt` on all pure tensors is the equality of the composites
`(𝟙 ⊗ tateRes) ≫ tateCup_H ≫ tateCor` and `(tateCor ⊗ 𝟙) ≫ tateCup_G`, the form the abstract
transport (`tateCupTransport_*`) acts on. -/
private lemma tateCorProj_hom_iff (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (H : Subgroup G)
    [Finite ↥H] (p q : ℤ) :
    (∀ (α : tateCohomology (Rep.res H.subtype A) p) (β : tateCohomology B q),
      (tateCor C H (p + q)).hom
          ((tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
              ((Rep.resFunctor H.subtype).map φ) p q).hom (α ⊗ₜ[k] (tateRes B H q).hom β))
        = (tateCup A B C φ p q).hom ((tateCor A H p).hom α ⊗ₜ[k] β)) ↔
      tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p)) (tateRes B H q) ≫
          tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) p q ≫ tateCor C H (p + q)
        = tensorHom (tateCor A H p) (𝟙 (tateCohomology B q)) ≫ tateCup A B C φ p q := by
  exact ⟨fun h => ModuleCat.hom_ext (TensorProduct.ext' fun a b => h a b),
    fun h α β => congr($h (α ⊗ₜ[k] β))⟩

/-- **`tateCor` slides past the Tate connecting map** (with the degree cast): the
`tateDegCast`-decorated form of `TateCohomology.tateδ_comp_tateCor`, the target naturality
square consumed by the second-slot steps. -/
private lemma tateCor_delta_slide {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (H : Subgroup G) [Finite ↥H] {n m : ℤ} (h : n + 1 = m) :
    tateCor S.X₃ H n ≫ TateCohomology.δ hS n ≫ tateDegCast S.X₁ h
      = (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) n ≫
          tateDegCast (Rep.res H.subtype S.X₁) h) ≫ tateCor S.X₁ H m := by
  subst h
  simp only [tateDegCast_refl, Category.comp_id]
  exact (tateδ_comp_tateCor hS H n).symm

-- blueprint.tex cup:res-cor-inf (iv): second-slot dimension-shift step, forward `mp`
/-- **Forward implication** of `tateCup_cor_proj_step_right`: `P(q+1) → P(q)` via
the second-slot `shiftDown` dimension-shift sequences. An instance of the abstract transport
(`tateCupTransport_down`): `L = (𝟙 ⊗ tateRes) ≫ tateCup_H ≫ tateCor`,
`R = (tateCor ⊗ 𝟙) ≫ tateCup_G`, `tD = 𝟙 ⊗ δ_G`, `tT = δ_G ≫ eqToHom` (mono). -/
private lemma tateCup_cor_proj_step_right_mp (p q : ℤ)
    (hq : TateCorProjAt (k := k) (G := G) p (q + 1)) :
    TateCorProjAt (k := k) (G := G) p q := by
  -- Length (rule 7): necessary at this size. The general lemma is already extracted: the proof
  -- only instantiates the abstract transport (`tateCupTransport_*`); what remains per direction is
  -- building its inputs (the two short exact sequences, `delta_right` with its pairing arguments
  -- spelled out, and two naturality squares). Not circular: it uses only the neighbouring-bidegree
  -- hypothesis. The directions differ in their sequences (`shiftDown`/`shiftUp`) and in the
  -- cancelled map (mono `tT` vs. epi `tD`), so they are not merged.
  intro A B C φ H _
  have hss : ((-1 : k) ^ p.natAbs) * ((-1 : k) ^ p.natAbs) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hpq : (p + q) + 1 = p + (q + 1) := by ring
  -- Whole-group second-slot dimension-shift SESs and their `H`-restrictions.
  have hSB := TateCohomology.shiftDownShortComplex_shortExact B
  have hSC := TateCohomology.shiftDownShortComplex_shortExact C
  have hSBH := (Rep.shortExact_res H.subtype).2 hSB
  have hSCH := (Rep.shortExact_res H.subtype).2 hSC
  have hf := shiftDownSC_ladder_right_f A B C φ
  have hg := shiftDownSC_ladder_right_g A B C φ
  -- `delta_right` over `G` and over `H` (restricted sequences and pairings).
  have hFd := (tateCup_isTateCup (k := k) (G := G)).delta_right A hSB hSC
    (indPairingRight A B C φ) (shiftDownPairingRight A B C φ) φ hf hg p q
  have hFdH := (tateCup_isTateCup (k := k) (G := ↥H)).delta_right
    (Rep.res H.subtype A) hSBH hSCH
    ((Rep.resFunctor H.subtype).map (indPairingRight A B C φ))
    ((Rep.resFunctor H.subtype).map (shiftDownPairingRight A B C φ))
    ((Rep.resFunctor H.subtype).map φ) (shiftDownSC_res_ladder_right_f A B C φ H)
    (shiftDownSC_res_ladder_right_g A B C φ H) p q
  -- `tT = δ_G ≫ cast` is mono: the middle `Ind_G C` is Tate-acyclic.
  have : IsIso (TateCohomology.δ hSC (p + q)) :=
    isIso_tateδ_of_acyclic_middle hSC
      (fun n => TateCohomology.isZero_tateCohomology_ind_full C n) (p + q)
  have : Mono (tateDegCast (shiftDownShortComplex C).X₁ hpq) := by
    rw [tateDegCast_eq_eqToHom]; infer_instance
  -- Naturality squares: `tateCor` against `δ` (target), `tateRes`/`tateCor` against `𝟙 ⊗ δ`.
  have hu : tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p)) (tateRes B H q) ≫
        tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p)) (TateCohomology.δ hSBH q)
      = tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p)) (TateCohomology.δ hSB q) ≫
        tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p))
          (tateRes (shiftDownShortComplex B).X₁ H (q + 1)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    exact congrArg _ (tateRes_comp_tateδ hSB H q)
  have hv : tensorHom (tateCor A H p) (𝟙 (tateCohomology B q)) ≫
        tensorHom (𝟙 (tateCohomology A p)) (TateCohomology.δ hSB q)
      = tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p)) (TateCohomology.δ hSB q) ≫
        tensorHom (tateCor A H p) (𝟙 (tateCohomology (shiftDownShortComplex B).X₁ (q + 1))) := by
    simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  exact (tateCorProj_hom_iff A B C φ H p q).2 (tateCupTransport_down hss
    (tateCupTransport_pre (tateCupTransport_comp hFdH (tateCor_delta_slide hSC H hpq)) hu)
    (tateCupTransport_pre hFd hv)
    ((tateCorProj_hom_iff A (shiftDownShortComplex B).X₁ (shiftDownShortComplex C).X₁
      (shiftDownPairingRight A B C φ) H p (q + 1)).1
      (hq A (shiftDownShortComplex B).X₁ (shiftDownShortComplex C).X₁
        (shiftDownPairingRight A B C φ) H)))

-- blueprint.tex cup:res-cor-inf (iv): second-slot dimension-shift step (Tate range)
/-- **Second-slot dimension-shift step.** As for the first slot, agreement at
bidegree `(p, q + 1)` is equivalent to agreement at `(p, q)`, via the whole-group
second-slot dimension-shift sequences (`IsTateCup.delta_right`) and the
δ-commutation of `tateCor` / `tateRes`. -/
theorem tateCup_cor_proj_step_right (p q : ℤ) :
    TateCorProjAt (k := k) (G := G) p (q + 1) ↔ TateCorProjAt (k := k) (G := G) p q := by
  -- Length (rule 7): necessary at this size. The general lemma is already extracted: the proof
  -- only instantiates the abstract transport (`tateCupTransport_*`); what remains per direction is
  -- building its inputs (the two short exact sequences, `delta_right` with its pairing arguments
  -- spelled out, and two naturality squares). Not circular: it uses only the neighbouring-bidegree
  -- hypothesis. The directions differ in their sequences (`shiftDown`/`shiftUp`) and in the
  -- cancelled map (mono `tT` vs. epi `tD`), so they are not merged.
  -- Both directions are instances of the abstract transport (`tateCupTransport_*`); the forward
  -- one is `tateCup_cor_proj_step_right_mp`, the backward one cancels the epi `𝟙 ⊗ δ_G`.
  refine ⟨tateCup_cor_proj_step_right_mp p q, fun hq A B C φ H _ => ?_⟩
  have hpq : (p + q) + 1 = p + (q + 1) := by ring
  -- Whole-group second-slot up-shift SESs and their `H`-restrictions.
  have hSB := TateCohomology.shiftUpShortComplex_shortExact B
  have hSC := TateCohomology.shiftUpShortComplex_shortExact C
  have hSBH := (Rep.shortExact_res H.subtype).2 hSB
  have hSCH := (Rep.shortExact_res H.subtype).2 hSC
  have hf := shiftUpSC_ladder_right_f A B C φ
  have hg := shiftUpSC_ladder_right_g A B C φ
  have hFd := (tateCup_isTateCup (k := k) (G := G)).delta_right A hSB hSC
    (indPairingRight A B C φ) φ (shiftUpPairingRight A B C φ) hf hg p q
  have hFdH := (tateCup_isTateCup (k := k) (G := ↥H)).delta_right
    (Rep.res H.subtype A) hSBH hSCH
    ((Rep.resFunctor H.subtype).map (indPairingRight A B C φ))
    ((Rep.resFunctor H.subtype).map φ)
    ((Rep.resFunctor H.subtype).map (shiftUpPairingRight A B C φ))
    (shiftUpSC_res_ladder_right_f A B C φ H)
    (shiftUpSC_res_ladder_right_g A B C φ H) p q
  -- `tD = 𝟙 ⊗ δ_G` is epi: the middle `Ind_G B` is Tate-acyclic.
  have : IsIso (TateCohomology.δ hSB q) :=
    isIso_tateδ_of_acyclic_middle hSB
      (fun n => TateCohomology.isZero_tateCohomology_ind_full B n) q
  have : Epi (tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p))
      (TateCohomology.δ hSB q)) := by
    rw [MonoidalCategory.id_tensorHom]; infer_instance
  have hu : tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p))
          (tateRes (shiftUpShortComplex B).X₃ H q) ≫
        tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p)) (TateCohomology.δ hSBH q)
      = tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p)) (TateCohomology.δ hSB q) ≫
        tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p)) (tateRes B H (q + 1)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    exact congrArg _ (tateRes_comp_tateδ hSB H q)
  have hv : tensorHom (tateCor A H p) (𝟙 (tateCohomology (shiftUpShortComplex B).X₃ q)) ≫
        tensorHom (𝟙 (tateCohomology A p)) (TateCohomology.δ hSB q)
      = tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p)) (TateCohomology.δ hSB q) ≫
        tensorHom (tateCor A H p) (𝟙 (tateCohomology (shiftUpShortComplex B).X₁ (q + 1))) := by
    simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  exact (tateCorProj_hom_iff A B C φ H p (q + 1)).2 (tateCupTransport_up
    (tateCupTransport_pre (tateCupTransport_comp hFdH (tateCor_delta_slide hSC H hpq)) hu)
    (tateCupTransport_pre hFd hv)
    ((tateCorProj_hom_iff A (shiftUpShortComplex B).X₃ (shiftUpShortComplex C).X₃
      (shiftUpPairingRight A B C φ) H p q).1
      (hq A (shiftUpShortComplex B).X₃ (shiftUpShortComplex C).X₃
        (shiftUpPairingRight A B C φ) H)))

-- blueprint.tex cup:res-cor-inf (iv): projection formula at every integer bidegree
/-- **Projection formula at every integer bidegree.** `TateCorProjAt p q` holds
for all `p, q : ℤ`, by double integer induction from the `(0, 0)` base case
(`tateCup_cor_proj_zero_zero`) using the first-slot step
(`tateCup_cor_proj_step_left`, to reach `(p, 0)`) and then the second-slot step
(`tateCup_cor_proj_step_right`, to reach `(p, q)`). This machine-checked induction
mirrors `groupCohomology.isTateCup_unique`. -/
-- Index-congruence helper (variables only, so the motive is unambiguous); this
-- avoids `rw`/`▸` unfolding `TateCorProjAt` under its `[Finite ↥H]` binder.
private lemma tateCorProjAt_congr {p p' q q' : ℤ} (hp : p = p') (hq : q = q')
    (h : TateCorProjAt (k := k) (G := G) p q) : TateCorProjAt (k := k) (G := G) p' q' :=
  hp ▸ hq ▸ h

theorem tateCup_cor_proj_all (p q : ℤ) : TateCorProjAt (k := k) (G := G) p q := by
  -- Reduce the first coordinate to `0` (both directions), at `q = 0`.
  have hp0 : ∀ p : ℤ, TateCorProjAt (k := k) (G := G) p 0 := by
    intro p
    induction p using Int.induction_on with
    | zero => exact tateCup_cor_proj_zero_zero
    | succ n ih => exact (tateCup_cor_proj_step_left (n : ℤ) 0).2 ih
    | pred n ih =>
      exact (tateCup_cor_proj_step_left (-(n : ℤ) - 1) 0).1
        (tateCorProjAt_congr (by ring) rfl ih)
  -- Now fix `p` and reduce the second coordinate to `0` (both directions).
  induction q using Int.induction_on with
  | zero => exact hp0 p
  | succ n ih => exact (tateCup_cor_proj_step_right p (n : ℤ)).2 ih
  | pred n ih =>
    exact (tateCup_cor_proj_step_right p (-(n : ℤ) - 1)).1
      (tateCorProjAt_congr rfl (by ring) ih)

-- blueprint.tex cup:res-cor-inf (iv) (Tate range, all integer degrees)
/-- **Tate-range projection formula** (blueprint `cup:res-cor-inf`(iv)). For a
finite-index (here: any) subgroup `H ⊆ G` of the finite group `G`, a pairing
`φ : A ⊗ B ⟶ C`, `α ∈ Ĥᵖ(H, Res A)` and `β ∈ Ĥᵍ(G, B)`, corestriction
(`TateCohomology.tateCor`) satisfies `cor(α ∪_H res β) = (cor α) ∪_G β` in
`Ĥᵖ⁺ᵍ(G, C)`, for **all** integer degrees `p, q ∈ ℤ`. The cup over `H` is
`tateCup` of the restricted pairing `(Rep.resFunctor H.subtype).map φ`, landing in
`Ĥᵖ⁺ᵍ(H, Res C)`; `tateCor C H` carries it to `Ĥᵖ⁺ᵍ(G, C)`. This is the shape
consumed by `TateCohomology.tn_nakayama_tate_naturality`. -/
theorem tateCup_cor_proj (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (H : Subgroup G)
    [Finite ↥H] (p q : ℤ)
    (α : tateCohomology (Rep.res H.subtype A) p) (β : tateCohomology B q) :
    (tateCor C H (p + q)).hom
        ((tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) p q).hom
          (α ⊗ₜ[k] (tateRes B H q).hom β))
      = (tateCup A B C φ p q).hom ((tateCor A H p).hom α ⊗ₜ[k] β) :=
  tateCup_cor_proj_all p q A B C φ H α β

/-! ## Restriction (`cup:res-cor-inf`(iii), Tate range)

The restriction compatibility is proved by the **double dimension-shift
induction** that mirrors `groupCohomology.isTateCup_unique` (`CFT/Cup/TateUniqueness.lean`).
The predicate `AgreeRes H p q` packages, at a fixed bidegree `(p, q)` and over all
modules/pairings, the morphism-level identity
`tateCup ≫ tateRes = (tateRes ⊗ tateRes) ≫ tateCup_H` whose evaluation on a pure
tensor `α ⊗ₜ β` is exactly `tateCup_res`. The `(0,0)` base case
(`agreeRes_zero_zero`) and the two reversible dimension-shift steps
(`agreeRes_step_left`/`agreeRes_step_right`) transport the identity to every
bidegree (`agreeRes_all`); the extraction to the pure-tensor form is
`tateCup_res`. The base/step obligations are the strictly smaller sublemmas whose
proofs are deferred (each is one dimension shift, resp. the invariants base case);
the transport skeleton itself is machine-checked here. -/

section AgreeRes

open CategoryTheory.MonoidalCategory

/-- **Restriction–cup agreement at a fixed bidegree** (blueprint
`cup:res-cor-inf`(iii), Tate range). Over all modules `A, B, C` and pairings
`φ : A ⊗ B ⟶ C`, the morphism-level identity
`tateCup A B C φ p q ≫ tateRes C H (p+q)
  = (tateRes A H p ⊗ tateRes B H q) ≫ tateCup (res A) (res B) (res C) (res φ) p q`.
Its evaluation on a pure tensor `α ⊗ₜ β` is exactly the elementwise statement
`tateCup_res`. Both sides are `ModuleCat k` morphisms
`Ĥᵖ(G,A) ⊗ Ĥᵍ(G,B) ⟶ Ĥᵖ⁺ᵍ(H, Res C)`, so no `eqToHom` degree bookkeeping is
needed (the target degree is `p + q` on both sides). -/
-- blueprint.tex cup:res-cor-inf (iii) (Tate range): agreement predicate for the induction
def AgreeRes (H : Subgroup G) [Finite ↥H] (p q : ℤ) : Prop :=
  ∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C),
    tateCup A B C φ p q ≫ tateRes C H (p + q) =
      MonoidalCategory.tensorHom (tateRes A H p) (tateRes B H q) ≫
        tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
          ((Rep.resFunctor H.subtype).map φ) p q

-- Transparent wrapper (PORT_STANDARD.md §5): a `Prop`-valued `∀`-abbreviation of the
-- restriction–cup equation, no data of its own.
-- Tagged so the induction steps can `intro` through it at `.implicit` transparency.
attribute [implicit_reducible] AgreeRes

/-- **Degree-`0` restriction on `H⁰`** `res^G_H : H⁰(G, X) ⟶ H⁰(H, Res X)`,
packaged through the Mathlib invariants identification `groupCohomology.H0Iso`
(`H⁰ ≅ (-)ᴳ`) as the inclusion of `G`-invariants into `H`-invariants
(`TateCohomology.resInv`). This is the invariants-level restriction map through
which the `(0,0)` base case of `cup:res-cor-inf`(iii) is expressed. -/
-- blueprint.tex foundations:res (Def. 1.14) — degree-0 restriction on H⁰ as `Xᴳ ↪ Xᴴ`
noncomputable def resH0 (X : Rep k G) (H : Subgroup G) :
    groupCohomology.H0 X ⟶ groupCohomology.H0 (Rep.res H.subtype X) :=
  (groupCohomology.H0Iso X).hom ≫ ModuleCat.ofHom (TateCohomology.resInv X H) ≫
    (groupCohomology.H0Iso (Rep.res H.subtype X)).inv

-- Transparent wrapper (PORT_STANDARD.md §5): the composite
-- `H0Iso.hom ≫ ofHom (resInv X H) ≫ H0Iso.inv` of three already-defined maps.
-- Tagged so the degree-`0` base case sees the composite at `.implicit` transparency.
attribute [implicit_reducible] resH0

set_option backward.isDefEq.respectTransparency false in
/-- **`tateH0ToTateZero` commutes with restriction at degree `0`** (blueprint
`foundations:res` / `foundations:tate-cor-res`, Prop. 1.20; degree-`0` seam).
The tying surjection `H⁰ ↠ Ĥ⁰` intertwines the ordinary `H⁰`-restriction
`resH0` with the Tate restriction `tateRes` at degree `0`. This is the single
degree-`0` change-of-group fact still open for the base case; it is a
single-module, cup-product-free statement (the Tate analogue of
`tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero`, but for the
non-iso restriction change-of-group map). Proof deferred to `cup-8-3-1-1-1`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-0 tateRes seam
theorem tateH0ToTateZero_comp_tateRes_zero (X : Rep k G) (H : Subgroup G)
    [Finite ↥H] :
    tateH0ToTateZero X ≫ tateRes X H 0
      = resH0 X H ≫ tateH0ToTateZero (Rep.res H.subtype X) := by
  -- Length (rule 7): necessary, and mostly comments. A morphism-level `rw` assembly of three
  -- cited squares: naturality of the tying surjection along the unit `η` (`h1`), its degree-`0`
  -- compatibility with the coinduced bridge (`h2`), and `unit_realizes_res` reconciled with `resH0`
  -- (`h3`/`hres`/`hrec`); no elementwise computation. Nothing general to extract (each square is
  -- already a Foundations lemma). Strategy direct, not circular.
  set Y := Rep.res H.subtype X with hY
  -- The adjunction unit `η : X ⟶ Coind^{↥H}_G (Res^G_H X)`, with its codomain
  -- ascribed to `Rep.coind H.subtype Y` (defeq to `(resFunctor ⋙ coindFunctor).obj X`)
  -- so the coinduced-object boundary matches `tateH0ToTateZero (Rep.coind ...)`.
  let η : X ⟶ Rep.coind H.subtype Y := (Rep.resCoindAdjunction k H.subtype).unit.app X
  -- `tateRes X H 0` is, definitionally, the homology map of the chain-level
  -- restriction `restrictedRes X H` (`= tateComplex.map η`) followed by the
  -- resolution-independence bridge `restrictedTateComplexHomologyIso`.  Keeping the
  -- assembly in this (`restrictedTateComplex`) vocabulary makes every intermediate
  -- composite type-correct at `instances` transparency (no `_root_.tateCohomology`
  -- vs `homology (tateComplex …)` head mismatch).
  have hA : tateRes X H 0
      = HomologicalComplex.homologyMap (TateCohomology.restrictedRes X H) 0
          ≫ (TateCohomology.restrictedTateComplexHomologyIso X H 0).hom := rfl
  -- Step 1: naturality of the tying surjection `tateH0ToTateZero` along `η`
  -- (`homologyMap (restrictedRes X H) 0 = homologyMap (tateComplex.map η) 0`, defeq).
  have h1 : HomologicalComplex.homologyMap (groupCohomology.cochainsMap (MonoidHom.id G) η) 0
        ≫ tateH0ToTateZero (Rep.coind H.subtype Y)
      = tateH0ToTateZero X
          ≫ HomologicalComplex.homologyMap (TateCohomology.restrictedRes X H) 0 :=
    TateCohomology.tateH0ToTateZero_naturality η
  -- Step 2: degree-0 coinduced-bridge compatibility of `tateH0ToTateZero`
  -- (`restrictedTateComplexHomologyIso X H 0 = tateCohomologyCoindIso Y 0`, defeq).
  have h2 : tateH0ToTateZero (Rep.coind H.subtype Y)
        ≫ (TateCohomology.restrictedTateComplexHomologyIso X H 0).hom
      = (groupCohomology.coindIso Y 0).hom ≫ tateH0ToTateZero Y :=
    TateCohomology.tateH0ToTateZero_comp_tateCohomologyCoindIso_zero (H := H) Y
  -- Step 3 (reconciliation): the unit realizes ordinary restriction on `H⁰`, and
  -- ordinary degree-0 restriction is `resH0`.
  have h3 := TateCohomology.unit_realizes_res X H 0
  have hres : resH0 X H = TateCohomology.res X H 0 := by
    dsimp only [resH0]
    rw [← Category.assoc, ← TateCohomology.res_zero_H0Iso X H, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hrec : HomologicalComplex.homologyMap
        (groupCohomology.cochainsMap (MonoidHom.id G) η) 0
        ≫ (groupCohomology.coindIso Y 0).hom = resH0 X H := by
    rw [hres, ← h3]
    rfl
  -- Assemble: unfold `tateRes` (`hA`), push the tying surjection past `η` (`← h1`),
  -- across the coinduced bridge (`h2`), and reconcile with `resH0` (`hrec`).
  rw [hA, ← Category.assoc, ← h1, Category.assoc, h2, ← Category.assoc, hrec]

omit [Finite G] in
/-- **Restriction of the invariants pairing, on pure tensors.**  `resInv` carries the
whole-group pairing value `invariantsBilin A B C φ a b` to the value of any pairing `ψ`
of the restricted modules that agrees with `φ` on pure tensors.  The junction through
which `invariantsCup_resH0` meets the restricted pairing `(Rep.resFunctor H.subtype).map φ`
(Mathlib's strict-monoidal `Rep.res` of a tensor) without unfolding `resInv` or
`invariantsBilin`: both are read through their value lemmas. -/
-- blueprint.tex cup:res-cor-inf (iii) (Tate range): invariants-level junction
private theorem resInv_invariantsBilin_of_agree (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (H : Subgroup G) (ψ : Rep.res H.subtype A ⊗ Rep.res H.subtype B ⟶ Rep.res H.subtype C)
    (hψ : ∀ (x : A) (y : B), ψ.hom (x ⊗ₜ[k] y) = φ.hom (x ⊗ₜ[k] y))
    (a : A.ρ.invariants) (b : B.ρ.invariants) :
    TateCohomology.resInv C H (invariantsBilin A B C φ a b)
      = invariantsBilin _ _ _ ψ (TateCohomology.resInv A H a)
          (TateCohomology.resInv B H b) := by
  apply Subtype.ext
  rw [TateCohomology.resInv_apply_coe, invariantsBilin_apply_coe, invariantsBilin_apply_coe,
    TateCohomology.resInv_apply_coe, TateCohomology.resInv_apply_coe, hψ]

omit [Finite G] in
/-- **Restriction is natural for the invariants pairing** (blueprint
`cup:res-cor-inf`(iii), Tate range, invariants level). The degree-`0` invariants
cup `invariantsCup` commutes with the restriction of invariants `resH0`:
`invariantsCup A B C φ ≫ resH0 C = (resH0 A ⊗ resH0 B) ≫ invariantsCup (Res φ)`.
The restriction functor is strictly monoidal on carriers and `resInv` is the
underlying inclusion, so on invariants the identity is
`φ(a ⊗ b) ↦ (Res φ)(a ⊗ b)` with the same underlying vector. -/
-- blueprint.tex cup:res-cor-inf (iii) (Tate range): invariants-pairing / restriction naturality
theorem invariantsCup_resH0 (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (H : Subgroup G) :
    invariantsCup A B C φ ≫ resH0 C H =
      MonoidalCategory.tensorHom (resH0 A H) (resH0 B H) ≫
        invariantsCup (Rep.res H.subtype A) (Rep.res H.subtype B)
          (Rep.res H.subtype C) ((Rep.resFunctor H.subtype).map φ) := by
  -- Invariants-level core: `resInv` is the underlying inclusion and `resFunctor`
  -- does not change the pairing's carrier map, so both sides send `a ⊗ b` to the
  -- same underlying vector `φ(a ⊗ b)`.
  have key : ModuleCat.ofHom (TensorProduct.lift (invariantsBilin A B C φ)) ≫
        ModuleCat.ofHom (TateCohomology.resInv C H)
      = MonoidalCategory.tensorHom (ModuleCat.ofHom (TateCohomology.resInv A H))
            (ModuleCat.ofHom (TateCohomology.resInv B H)) ≫
          ModuleCat.ofHom (TensorProduct.lift (invariantsBilin (Rep.res H.subtype A)
            (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ))) := by
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun a b => ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      ModuleCat.hom_tensorHom, TensorProduct.map_tmul, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
      ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul]
    exact resInv_invariantsBilin_of_agree A B C φ H _ (fun _ _ => rfl) a b
  rw [invariantsCup.eq_1 A B C φ, resH0, resH0, resH0,
    invariantsCup.eq_1 (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
      ((Rep.resFunctor H.subtype).map φ)]
  simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% key, MonoidalCategory.tensorHom_comp_tensorHom_assoc]

/-- **Base case `(0,0)`** of the restriction–cup agreement (blueprint
`cup:res-cor-inf`(iii), Tate range). Both cups in bidegree `(0,0)` are the
invariants pairing `invariantsCup` through the norm-quotient surjections
(`IsTateCup.degree_zero`), and `tateRes` at degree `0` is induced by the identity
inclusion of `G`-invariants into `H`-invariants; the identity is then the
invariants-level compatibility (the Tate analogue of `corNorm_cup00` /
`cupH_res` in `CFT/Cup/Functorial.lean`). -/
-- blueprint.tex cup:res-cor-inf (iii) (Tate range): (0,0) invariants base case
theorem agreeRes_zero_zero (H : Subgroup G) [Finite ↥H] :
    AgreeRes (k := k) H 0 0 := by
  -- Length (rule 7): necessary. A degree-`0` seam: the identity is checked elementwise on
  -- invariants through `groupCohomology.H0Iso` and the tying surjection `H⁰ ↠ Ĥ⁰`; each step cites
  -- an existing lemma and there is no general statement to extract. Strategy direct, not circular.
  intro A B C φ
  have hepiA : Epi (TateCohomology.tateH0ToTateZero A) :=
    (TateCohomology.tateTyingExactRight A).2
  have hepiB : Epi (TateCohomology.tateH0ToTateZero B) :=
    (TateCohomology.tateTyingExactRight B).2
  have hepi : Epi (MonoidalCategory.tensorHom (TateCohomology.tateH0ToTateZero A)
      (TateCohomology.tateH0ToTateZero B)) := by
    rw [ModuleCat.epi_iff_surjective]
    have hsurj := TensorProduct.map_surjective
      ((ModuleCat.epi_iff_surjective _).1 hepiA)
      ((ModuleCat.epi_iff_surjective _).1 hepiB)
    simpa only [ModuleCat.hom_tensorHom] using hsurj
  refine (cancel_epi (MonoidalCategory.tensorHom (TateCohomology.tateH0ToTateZero A)
      (TateCohomology.tateH0ToTateZero B))).1 ?_
  have hdzG := (tateCup_isTateCup (k := k) (G := G)).degree_zero A B C φ
  have hdzH := (tateCup_isTateCup (k := k) (G := ↥H)).degree_zero
    (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
    ((Rep.resFunctor H.subtype).map φ)
  -- RHS: fuse `(τA⊗τB) ≫ (tateRes A⊗tateRes B)`, push each slot through the
  -- degree-0 restriction seam, split off `(resH0 A⊗resH0 B)`, then `degree_zero` (H).
  slice_rhs 1 2 => rw [MonoidalCategory.tensorHom_comp_tensorHom]
  rw [tateH0ToTateZero_comp_tateRes_zero A H, tateH0ToTateZero_comp_tateRes_zero B H]
  slice_rhs 1 1 => rw [← MonoidalCategory.tensorHom_comp_tensorHom]
  slice_rhs 2 3 => rw [hdzH]
  -- LHS: `degree_zero` (G), then the degree-0 seam (defeq `0 + 0 = 0`), then the
  -- invariants-pairing naturality.
  slice_lhs 1 2 => rw [hdzG]
  -- Re-elaborate the left factor at the (definitionally equal) degree `0`, clearing
  -- the stale `0 + 0` recorded in the composite so the degree-0 seam lemma applies.
  conv_lhs => change (invariantsCup A B C φ ≫ tateH0ToTateZero C) ≫ tateRes C H 0
  rw [Category.assoc]
  -- Fix the target degree at `0` (the equation's type still carried the stale
  -- `0 + 0`); defeq restatement of the whole goal.
  change invariantsCup A B C φ ≫ tateH0ToTateZero C ≫ tateRes C H 0 =
    MonoidalCategory.tensorHom (resH0 A H) (resH0 B H) ≫
      invariantsCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
          ((Rep.resFunctor H.subtype).map φ) ≫
        tateH0ToTateZero (Rep.res H.subtype C)
  rw [tateH0ToTateZero_comp_tateRes_zero C H, ← Category.assoc,
    invariantsCup_resH0 A B C φ H, Category.assoc]

/-- **First-slot `δ`-compatibility of the left family `L = tateCup ≫ tateRes`**
(blueprint `cup:res-cor-inf`(iii), Tate range). For a first-slot short exact
sequence `SA` and target sequence `SC` over `G` with `φ`-compatible pairings
`(φ, φ', φ'')`, the composite `L X := tateCup X B (·) (·) · · ≫ tateRes (·) H (·)`
satisfies the first-slot dimension-shift identity: precomposing the `(p+1, q)`
value on `SA.X₁`/`SC.X₁` with the `G`-connecting map `TateCohomology.δ hSA p ⊗ 𝟙` equals the
`(p, q)` value on `SA.X₃`/`SC.X₃` postcomposed with the *restricted* connecting
map `TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSC) (p+q)`.

Proof route (child `cup-8-3-1-2-1`): expand `L`, apply `tateCup`'s `IsTateCup`
`delta_left` over `G` (`tateCup_isTateCup`), then slide the whole-group
connecting map `TateCohomology.δ hSC` past `tateRes` with `TateCohomology.tateRes_comp_tateδ`.
No cancellation, no acyclicity — pure ladder computation. -/
-- blueprint.tex cup:res-cor-inf (iii) (Tate range): first-slot δ-compat of L = tateCup ≫ tateRes
theorem agreeRes_L_delta_left {SA SC : ShortComplex (Rep k G)} (hSA : SA.ShortExact)
    (hSC : SC.ShortExact) (H : Subgroup G) [Finite ↥H] (B : Rep k G)
    (φ : SA.X₂ ⊗ B ⟶ SC.X₂) (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : tensorHom SA.f (𝟙 B) ≫ φ = φ' ≫ SC.f)
    (hφ'' : φ ≫ SC.g = tensorHom SA.g (𝟙 B) ≫ φ'') (p q : ℤ) :
    tensorHom (TateCohomology.δ hSA p) (𝟙 (tateCohomology B q)) ≫
        (tateCup SA.X₁ B SC.X₁ φ' (p + 1) q ≫ tateRes SC.X₁ H ((p + 1) + q)) =
      (tateCup SA.X₃ B SC.X₃ φ'' p q ≫ tateRes SC.X₃ H (p + q)) ≫
        TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSC) (p + q) ≫
          eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]; rfl) := by
  -- Step 1: `tateCup`'s first-slot δ-compatibility over `G` (`IsTateCup.delta_left`).
  have hFd := (tateCup_isTateCup (k := k) (G := G)).delta_left hSA hSC B φ φ' φ''
    hφ' hφ'' p q
  -- Step 2: `res` commutes with the whole-group connecting map `TateCohomology.δ`.
  have hRes := TateCohomology.tateRes_comp_tateδ hSC H (p + q)
  -- Expand `L = tateCup ≫ tateRes`, rewrite the first-slot connecting map with `hFd`.
  rw [← Category.assoc, hFd]
  -- Fully right-associate so the ladder pieces line up.
  simp only [Category.assoc]
  -- Slide the trailing `eqToHom` past `tateRes` (naturality of `tateRes SC.X₁ H`
  -- in the degree): `eqToHom ≫ tateRes ((p+1)+q) = tateRes ((p+q)+1) ≫ eqToHom`.
  rw [(eqToHom_naturality (fun n => tateRes SC.X₁ H n)
    (show ((p + q) + 1 : ℤ) = (p + 1) + q by ring)).symm]
  -- Slide the whole-group connecting map `TateCohomology.δ hSC` past `tateRes` via `hRes`
  -- (forward, on the right-hand side): both composites then coincide.
  rw [reassoc_of% hRes]
  -- The two trailing `eqToHom`s are defeq (proof-irrelevant, `Res` vs
  -- `restrictedShortComplex` carriers coincide definitionally).
  -- BUMP (bump-final-green-16): `rw`'s closing `rfl` now discharges the remaining
  -- associator bracketing itself (A.3); the former trailing `exact congrArg … (Category.assoc
  -- _ _ _).symm` is dead.

/-- **First-slot `δ`-compatibility of the right family
`R = (tateRes ⊗ tateRes) ≫ tateCup_H`** (blueprint `cup:res-cor-inf`(iii), Tate
range). Same shape as `agreeRes_L_delta_left`, but for the cross-group composite
`R X := (tateRes X H · ⊗ tateRes B H ·) ≫ tateCup (Res X) (Res B) (Res ·) (Res ·) · ·`.

Proof route (child `cup-8-3-1-2-2`): slide `TateCohomology.δ hSA` past the first `tateRes`
with `TateCohomology.tateRes_comp_tateδ`, then apply `tateCup`'s `delta_left`
**over `H`** to the *restricted* short exact sequences
`(Rep.shortExact_res H.subtype).2 hSA` / `hSC H` and the restricted pairings
`(Rep.resFunctor H.subtype).map φ`, whose ladder conditions are the `resFunctor`
images of `hφ'`/`hφ''`. Pure ladder computation. -/
-- blueprint.tex cup:res-cor-inf (iii) (Tate range): first-slot δ-compat of R = (tateRes⊗tateRes) ≫
-- tateCup_H
theorem agreeRes_R_delta_left {SA SC : ShortComplex (Rep k G)} (hSA : SA.ShortExact)
    (hSC : SC.ShortExact) (H : Subgroup G) [Finite ↥H] (B : Rep k G)
    (φ : SA.X₂ ⊗ B ⟶ SC.X₂) (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : tensorHom SA.f (𝟙 B) ≫ φ = φ' ≫ SC.f)
    (hφ'' : φ ≫ SC.g = tensorHom SA.g (𝟙 B) ≫ φ'') (p q : ℤ) :
    tensorHom (TateCohomology.δ hSA p) (𝟙 (tateCohomology B q)) ≫
        (tensorHom (tateRes SA.X₁ H (p + 1)) (tateRes B H q) ≫
          tateCup (Rep.res H.subtype SA.X₁) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₁)
            ((Rep.resFunctor H.subtype).map φ') (p + 1) q) =
      (tensorHom (tateRes SA.X₃ H p) (tateRes B H q) ≫
          tateCup (Rep.res H.subtype SA.X₃) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₃)
            ((Rep.resFunctor H.subtype).map φ'') p q) ≫
        TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSC) (p + q) ≫
          eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]; rfl) := by
  -- Length (rule 7): necessary. A `δ`-compatibility half: it evaluates `IsTateCup.delta_left` over
  -- `H` on the restricted short exact sequences and slides the change-of-group map across `δ`
  -- (`tateRes_comp_tateδ`/`tateδ_comp_tateCor`/`tateConj` naturality), with the degree `eqToHom`
  -- bookkeeping; the ladder squares are already extracted. Strategy direct, not circular.
  -- Apply `tateCup`'s `delta_left` over the subgroup `H` to the restricted short
  -- exact sequences and restricted pairings.  The restricted ladder conditions are
  -- the `resFunctor`-images of `hφ'`/`hφ''` (using strict monoidality on carriers).
  have hFd := (tateCup_isTateCup (k := k) (G := ↥H)).delta_left
    ((Rep.shortExact_res H.subtype).2 hSA) ((Rep.shortExact_res H.subtype).2 hSC)
    (Rep.res H.subtype B)
    ((Rep.resFunctor H.subtype).map φ) ((Rep.resFunctor H.subtype).map φ')
    ((Rep.resFunctor H.subtype).map φ'')
    (by
      have h := congrArg (Rep.resFunctor H.subtype).map hφ'
      rw [Functor.map_comp, Functor.map_comp, resFunctor_map_tensorHom,
        CategoryTheory.Functor.map_id] at h
      exact h)
    (by
      have h := congrArg (Rep.resFunctor H.subtype).map hφ''
      rw [Functor.map_comp, Functor.map_comp, resFunctor_map_tensorHom,
        CategoryTheory.Functor.map_id] at h
      exact h) p q
  -- Restate `hFd` in the `Rep.res`-spelling that occurs in the goal (defeq).
  have hFd2 :
      tensorHom (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSA) p)
          (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
        tateCup (Rep.res H.subtype SA.X₁) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₁)
          ((Rep.resFunctor H.subtype).map φ') (p + 1) q =
      tateCup (Rep.res H.subtype SA.X₃) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₃)
            ((Rep.resFunctor H.subtype).map φ'') p q ≫
        TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSC) (p + q) ≫
          eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]; rfl) := hFd
  -- Combine the leading connecting map with the first `tateRes` factor, slide it
  -- past `tateRes` via `tateRes_comp_tateδ`, and split the tensor back apart
  -- (all as a single defeq-robust equality `e1` proven in term-friendly order).
  have e1 :
      tensorHom (TateCohomology.δ hSA p) (𝟙 (tateCohomology B q)) ≫
          tensorHom (tateRes SA.X₁ H (p + 1)) (tateRes B H q) =
        tensorHom (tateRes SA.X₃ H p) (tateRes B H q) ≫
          tensorHom (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSA) p)
            (𝟙 (tateCohomology (Rep.res H.subtype B) q)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    exact congrArg (fun m => tensorHom m (tateRes B H q))
      (tateRes_comp_tateδ hSA H p).symm
  -- Assemble the ladder identity in term mode (defeq-tolerant, unlike `rw`'s motive
  -- check) — the object spellings `(restrictedShortComplex _ H).Xᵢ` and
  -- `Rep.res H.subtype _` are only defeq, which trips `rw`.
  calc
    tensorHom (TateCohomology.δ hSA p) (𝟙 (tateCohomology B q)) ≫
          (tensorHom (tateRes SA.X₁ H (p + 1)) (tateRes B H q) ≫
            tateCup (Rep.res H.subtype SA.X₁) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₁)
              ((Rep.resFunctor H.subtype).map φ') (p + 1) q)
        = (tensorHom (TateCohomology.δ hSA p) (𝟙 (tateCohomology B q)) ≫
            tensorHom (tateRes SA.X₁ H (p + 1)) (tateRes B H q)) ≫
              tateCup (Rep.res H.subtype SA.X₁) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₁)
                ((Rep.resFunctor H.subtype).map φ') (p + 1) q := (Category.assoc _ _ _).symm
    _ = (tensorHom (tateRes SA.X₃ H p) (tateRes B H q) ≫
            tensorHom (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSA) p)
              (𝟙 (tateCohomology (Rep.res H.subtype B) q))) ≫
              tateCup (Rep.res H.subtype SA.X₁) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₁)
                ((Rep.resFunctor H.subtype).map φ') (p + 1) q :=
        congrArg (fun m => m ≫
          tateCup (Rep.res H.subtype SA.X₁) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₁)
            ((Rep.resFunctor H.subtype).map φ') (p + 1) q) e1
    _ = tensorHom (tateRes SA.X₃ H p) (tateRes B H q) ≫
            (tensorHom (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSA) p)
                (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
              tateCup (Rep.res H.subtype SA.X₁) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₁)
                ((Rep.resFunctor H.subtype).map φ') (p + 1) q) := Category.assoc _ _ _
    _ = tensorHom (tateRes SA.X₃ H p) (tateRes B H q) ≫
            (tateCup (Rep.res H.subtype SA.X₃) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₃)
                ((Rep.resFunctor H.subtype).map φ'') p q ≫
              TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSC) (p + q) ≫
                eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]; rfl)) :=
        congrArg (fun m => tensorHom (tateRes SA.X₃ H p) (tateRes B H q) ≫ m) hFd2
    _ = (tensorHom (tateRes SA.X₃ H p) (tateRes B H q) ≫
            tateCup (Rep.res H.subtype SA.X₃) (Rep.res H.subtype B) (Rep.res H.subtype SC.X₃)
              ((Rep.resFunctor H.subtype).map φ'') p q) ≫
            TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSC) (p + q) ≫
              eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]; rfl) :=
        (Category.assoc _ _ _).symm

/-- **First-slot dimension-shift step** of the restriction–cup agreement
(blueprint `cup:res-cor-inf`(iii), Tate range; `cup:tate` (iii) `delta_left`).
Agreement in bidegree `(p+1, q)` is equivalent to agreement in bidegree `(p, q)`.
Both directions transport across the whole-group first-slot dimension-shift short
exact sequences `0 → X → Ind_G X → shiftUp X → 0` — restricted to `H` these stay
short exact with `Ind_G X` still `H`-Tate-acyclic (`k[G]` is `H`-free), so the
relevant Tate connecting maps are isomorphisms — using `IsTateCup.delta_left` for
`tateCup` (over both `G` and `H`) together with the δ-commutation of restriction
`TateCohomology.tateRes_comp_tateδ`. This is the `tateRes` analogue of
`groupCohomology.isTateCup_step_left`.

The transport skeleton is machine-checked here from the two single-family
δ-compatibility lemmas `agreeRes_L_delta_left` / `agreeRes_R_delta_left`: the
forward direction (`shiftDown`) cancels the restricted connecting *iso*
`TateCohomology.δ (restr hSC) (p+q)` (a mono; iso because the restricted middle term
`Res (Ind_G C)` is `H`-Tate-acyclic, `isZero_tateCohomology_ind`), and the
backward direction (`shiftUp`) cancels the whole-group first-slot connecting iso
`TateCohomology.δ hSA p ⊗ 𝟙` (an epi; iso because `Ind_G A` is `G`-Tate-acyclic,
`isZero_tateCohomology_ind_full`). Mirrors `groupCohomology.isTateCup_step_left`. -/
-- blueprint.tex cup:res-cor-inf (iii) (Tate range): first-slot dimension-shift step
theorem agreeRes_step_left (H : Subgroup G) [Finite ↥H] (p q : ℤ) :
    AgreeRes (k := k) H (p + 1) q ↔ AgreeRes (k := k) H p q := by
  -- Length (rule 7): necessary. One dimension-shift step instantiates
  -- `IsTateCup.delta_left`/`delta_right` over `G` and over `H`, moves the ladder squares through
  -- `Rep.resFunctor`, and cancels a connecting isomorphism; each piece feeds a different lemma.
  -- Already extracted: the ladder squares (`shiftDownSC_ladder_*`, `shiftUpSC_ladder_*`) and the
  -- `δ`-compatibility halves (`*_L_delta_left`, `*_R_delta_left`); what is left is this step's own
  -- bookkeeping. Strategy: the standard double dimension-shift induction (as
  -- `isTateCup_agree_right_step`); not circular, it only uses the neighbouring-bidegree hypothesis
  -- and lemmas proved above.
  constructor
  · -- Forward: agreement at `(p+1, q)` ⇒ agreement at `(p, q)`, via `shiftDown`.
    intro hagree A B C φ
    have hSA := TateCohomology.shiftDownShortComplex_shortExact A
    have hSC := TateCohomology.shiftDownShortComplex_shortExact C
    have hisoC : IsIso (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSC) (p + q)) :=
      isIso_tateδ_of_acyclic_middle ((Rep.shortExact_res H.subtype).2 hSC)
        (fun n => TateCohomology.isZero_tateCohomology_ind C H n) (p + q)
    have hmonoC : Mono (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSC) (p + q)) :=
      inferInstance
    have hL := agreeRes_L_delta_left hSA hSC H B
      (indPairingLeft A B C φ) (shiftDownPairingLeft A B C φ) φ
      (shiftDownSC_ladder_left_f A B C φ)
      (shiftDownSC_ladder_left_g A B C φ) p q
    have hR := agreeRes_R_delta_left hSA hSC H B
      (indPairingLeft A B C φ) (shiftDownPairingLeft A B C φ) φ
      (shiftDownSC_ladder_left_f A B C φ)
      (shiftDownSC_ladder_left_g A B C φ) p q
    have hag := hagree (TateCohomology.shiftDownShortComplex A).X₁ B
      (TateCohomology.shiftDownShortComplex C).X₁ (shiftDownPairingLeft A B C φ)
    rw [hag] at hL
    have key := hL.symm.trans hR
    -- `key : L A ≫ TateCohomology.δ ≫ eqToHom = R A ≫ TateCohomology.δ ≫ eqToHom`; re-associate to
    -- the left and
    -- cancel the trailing `eqToHom` (iso). Cancel the restricted connecting iso `TateCohomology.δ`
    -- (`hmonoC`) in term mode: `rw [cancel_mono]` here would re-typecheck the `shiftDown`
    -- seam `(shiftDownShortComplex A).X₃ = A` at `instances` transparency and fail.
    rw [← Category.assoc, ← Category.assoc, cancel_mono] at key
    exact (cancel_mono (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSC) (p + q))).mp key
  · -- Backward: agreement at `(p, q)` ⇒ agreement at `(p+1, q)`, via `shiftUp`.
    intro hagree A B C φ
    have hSA := TateCohomology.shiftUpShortComplex_shortExact A
    have hSC := TateCohomology.shiftUpShortComplex_shortExact C
    have hisoA : IsIso (TateCohomology.δ hSA p) :=
      isIso_tateδ_of_acyclic_middle hSA
        (fun n => TateCohomology.isZero_tateCohomology_ind_full A n) p
    have : IsIso (tensorHom (TateCohomology.δ hSA p) (𝟙 (tateCohomology B q))) := by
      rw [show tensorHom (TateCohomology.δ hSA p) (𝟙 (tateCohomology B q))
          = (tensorIso (asIso (TateCohomology.δ hSA p))
              (Iso.refl (tateCohomology B q))).hom from by
        rw [tensorIso_hom, asIso_hom, Iso.refl_hom]]
      infer_instance
    have hL := agreeRes_L_delta_left hSA hSC H B
      (indPairingLeft A B C φ) φ (shiftUpPairingLeft A B C φ)
      (shiftUpSC_ladder_left_f A B C φ)
      (shiftUpSC_ladder_left_g A B C φ) p q
    have hR := agreeRes_R_delta_left hSA hSC H B
      (indPairingLeft A B C φ) φ (shiftUpPairingLeft A B C φ)
      (shiftUpSC_ladder_left_f A B C φ)
      (shiftUpSC_ladder_left_g A B C φ) p q
    have hag := hagree (TateCohomology.shiftUpShortComplex A).X₃ B
      (TateCohomology.shiftUpShortComplex C).X₃ (shiftUpPairingLeft A B C φ)
    rw [hag] at hL
    have key := hL.trans hR.symm
    rw [cancel_epi] at key
    exact key

/-- **`tateRes` slides past the Tate connecting map on a restricted sequence.**
The `eqToHom`-decorated form of `TateCohomology.tateRes_comp_tateδ` consumed by
the dimension-shift steps below. -/
private lemma tateRes_delta_slide {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (H : Subgroup G) [Finite ↥H] {n m : ℤ} (h : n + 1 = m) :
    TateCohomology.δ hS n ≫
        tateDegCast S.X₁ h ≫ tateRes S.X₁ H m
      = tateRes S.X₃ H n ≫ TateCohomology.δ
          ((Rep.shortExact_res H.subtype).2 hS) n ≫
          tateDegCast (Rep.res H.subtype S.X₁) h := by
  subst h
  simp only [tateDegCast_refl, Category.id_comp]
  exact (TateCohomology.tateRes_comp_tateδ hS H n).symm

/-- **Second-slot dimension-shift step** of the restriction–cup agreement
(blueprint `cup:res-cor-inf`(iii), Tate range; `cup:tate` (iv) `delta_right`).
Agreement in bidegree `(p, q+1)` is equivalent to agreement in bidegree `(p, q)`,
via the whole-group second-slot dimension-shift sequences (restricted to `H`),
`IsTateCup.delta_right` for `tateCup` and `TateCohomology.tateRes_comp_tateδ`.
The `(-1)^p` sign of `delta_right` cancels between the two sides. This is the
`tateRes` analogue of `groupCohomology.isTateCup_agree_right_step`. Proof deferred to
`cup-8-3-1-3`. -/
-- blueprint.tex cup:res-cor-inf (iii) (Tate range): second-slot dimension-shift step
theorem agreeRes_step_right (H : Subgroup G) [Finite ↥H] (p q : ℤ) :
    AgreeRes (k := k) H p (q + 1) ↔ AgreeRes (k := k) H p q := by
  -- Length (rule 7): necessary at this size. The general lemma is already extracted: the proof
  -- only instantiates the abstract transport (`tateCupTransport_*`); what remains per direction is
  -- building its inputs (the two short exact sequences, `delta_right` with its pairing arguments
  -- spelled out, and two naturality squares). Not circular: it uses only the neighbouring-bidegree
  -- hypothesis. The directions differ in their sequences (`shiftDown`/`shiftUp`) and in the
  -- cancelled map (mono `tT` vs. epi `tD`), so they are not merged.
  -- One instance of the abstract transport (`tateCupTransport_*`): `L = tateCup_G ≫ tateRes`,
  -- `R = (tateRes ⊗ tateRes) ≫ tateCup_H`, `tD = 𝟙 ⊗ δ_G`, `tT = δ_H ≫ eqToHom`; the inputs
  -- are `delta_right` over `G` and over `H`, and `tateRes_comp_tateδ` on either slot.
  have hss : ((-1 : k) ^ p.natAbs) * ((-1 : k) ^ p.natAbs) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hpq : (p + q) + 1 = p + (q + 1) := by ring
  constructor
  · -- `(p, q+1) → (p, q)` via the second-slot `shiftDown` sequences (`δ_H` mono).
    intro hq1 A B C φ
    have hSB := shiftDownShortComplex_shortExact B
    have hSC := shiftDownShortComplex_shortExact C
    have hSBH := (Rep.shortExact_res H.subtype).2 hSB
    have hSCH := (Rep.shortExact_res H.subtype).2 hSC
    have hf := shiftDownSC_ladder_right_f A B C φ
    have hg := shiftDownSC_ladder_right_g A B C φ
    have hGd := (tateCup_isTateCup (k := k) (G := G)).delta_right A hSB hSC
      (indPairingRight A B C φ) (shiftDownPairingRight A B C φ) φ hf hg p q
    have hHd := (tateCup_isTateCup (k := k) (G := ↥H)).delta_right (Rep.res H.subtype A)
      hSBH hSCH ((Rep.resFunctor H.subtype).map (indPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map (shiftDownPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map φ) (shiftDownSC_res_ladder_right_f A B C φ H)
      (shiftDownSC_res_ladder_right_g A B C φ H) p q
    have : IsIso (TateCohomology.δ hSCH (p + q)) :=
      isIso_tateδ_of_acyclic_middle hSCH
        (fun n => TateCohomology.isZero_tateCohomology_ind C H n) (p + q)
    have hc : tateRes C H (p + q) ≫ TateCohomology.δ hSCH (p + q) ≫
          tateDegCast (Rep.res H.subtype ((shiftDownShortComplex C).X₁)) hpq
        = (TateCohomology.δ hSC (p + q) ≫ tateDegCast (shiftDownShortComplex C).X₁ hpq) ≫
          tateRes ((shiftDownShortComplex C).X₁) H (p + (q + 1)) := by
      rw [Category.assoc, tateRes_delta_slide hSC H hpq]
      rfl
    have hv : tensorHom (tateRes A H p) (tateRes B H q) ≫
          tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p)) (TateCohomology.δ hSBH q)
        = tensorHom (𝟙 (tateCohomology A p)) (TateCohomology.δ hSB q) ≫
          tensorHom (tateRes A H p) (tateRes ((shiftDownShortComplex B).X₁) H (q + 1)) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        Category.id_comp]
      exact congrArg _ (tateRes_comp_tateδ hSB H q)
    have : Mono (tateDegCast (Rep.res H.subtype ((shiftDownShortComplex C).X₁)) hpq) := by
      rw [tateDegCast_eq_eqToHom]; infer_instance
    exact tateCupTransport_down hss (tateCupTransport_comp hGd hc)
      (tateCupTransport_pre hHd hv)
      (hq1 A ((shiftDownShortComplex B).X₁) ((shiftDownShortComplex C).X₁)
        (shiftDownPairingRight A B C φ))
  · -- `(p, q) → (p, q+1)` via the second-slot `shiftUp` sequences (`𝟙 ⊗ δ_G` epi).
    intro hq A B C φ
    have hSB := shiftUpShortComplex_shortExact B
    have hSC := shiftUpShortComplex_shortExact C
    have hSBH := (Rep.shortExact_res H.subtype).2 hSB
    have hSCH := (Rep.shortExact_res H.subtype).2 hSC
    have hf := shiftUpSC_ladder_right_f A B C φ
    have hg := shiftUpSC_ladder_right_g A B C φ
    have hGd := (tateCup_isTateCup (k := k) (G := G)).delta_right A hSB hSC
      (indPairingRight A B C φ) φ (shiftUpPairingRight A B C φ) hf hg p q
    have hHd := (tateCup_isTateCup (k := k) (G := ↥H)).delta_right (Rep.res H.subtype A)
      hSBH hSCH ((Rep.resFunctor H.subtype).map (indPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map φ)
      ((Rep.resFunctor H.subtype).map (shiftUpPairingRight A B C φ))
      (shiftUpSC_res_ladder_right_f A B C φ H)
      (shiftUpSC_res_ladder_right_g A B C φ H) p q
    -- The whole-group middle term `Ind_G(B)` is Tate-acyclic: `𝟙 ⊗ δ_G` is an isomorphism.
    have : IsIso (TateCohomology.δ hSB q) :=
      isIso_tateδ_of_acyclic_middle hSB
        (fun n => TateCohomology.isZero_tateCohomology_ind_full B n) q
    have : Epi (tensorHom (𝟙 (tateCohomology A p)) (TateCohomology.δ hSB q)) := by
      rw [MonoidalCategory.id_tensorHom]; infer_instance
    have hc : tateRes ((shiftUpShortComplex C).X₃) H (p + q) ≫ TateCohomology.δ hSCH (p + q) ≫
          tateDegCast (Rep.res H.subtype ((shiftUpShortComplex C).X₁)) hpq
        = (TateCohomology.δ hSC (p + q) ≫ tateDegCast (shiftUpShortComplex C).X₁ hpq) ≫
          tateRes ((shiftUpShortComplex C).X₁) H (p + (q + 1)) := by
      rw [Category.assoc, tateRes_delta_slide hSC H hpq]
    have hv : tensorHom (tateRes A H p) (tateRes ((shiftUpShortComplex B).X₃) H q) ≫
          tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p)) (TateCohomology.δ hSBH q)
        = tensorHom (𝟙 (tateCohomology A p)) (TateCohomology.δ hSB q) ≫
          tensorHom (tateRes A H p) (tateRes B H (q + 1)) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        Category.id_comp]
      exact congrArg _ (tateRes_comp_tateδ hSB H q)
    exact tateCupTransport_up (tateCupTransport_comp hGd hc) (tateCupTransport_pre hHd hv)
      (hq A ((shiftUpShortComplex B).X₃) ((shiftUpShortComplex C).X₃)
        (shiftUpPairingRight A B C φ))

/-- **Agreement in every bidegree** (blueprint `cup:res-cor-inf`(iii), Tate
range). The double integer induction mirroring `groupCohomology.isTateCup_unique`:
reduce the first coordinate to `0` at `q = 0` via `agreeRes_step_left`, then the
second coordinate via `agreeRes_step_right`, bottoming out at the `(0,0)` base
case `agreeRes_zero_zero`. Machine-checked transport skeleton; the base and step
obligations are the deferred sublemmas. -/
-- blueprint.tex cup:res-cor-inf (iii) (Tate range): double dimension-shift induction
theorem agreeRes_all (H : Subgroup G) [Finite ↥H] (p q : ℤ) :
    AgreeRes (k := k) H p q := by
  have agree_p0 : ∀ p : ℤ, AgreeRes (k := k) H p 0 := by
    intro p
    refine Int.induction_on p (agreeRes_zero_zero (k := k) H) ?_ ?_
    · intro n ih; exact (agreeRes_step_left (k := k) H (n : ℤ) 0).2 ih
    · intro n ih
      have hstep := (agreeRes_step_left (k := k) H (-(n : ℤ) - 1) 0).1
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at hstep
      exact hstep ih
  refine Int.induction_on q (agree_p0 p) ?_ ?_
  · intro n ih; exact (agreeRes_step_right (k := k) H p (n : ℤ)).2 ih
  · intro n ih
    have hstep := (agreeRes_step_right (k := k) H p (-(n : ℤ) - 1)).1
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at hstep
    exact hstep ih

end AgreeRes

-- blueprint.tex cup:res-cor-inf (iii) (Tate range, all integer degrees)
/-- **Tate-range restriction compatibility** (blueprint `cup:res-cor-inf`(iii)).
For a subgroup `H ⊆ G` of the finite group `G`, a pairing `φ : A ⊗ B ⟶ C`,
`α ∈ Ĥᵖ(G, A)` and `β ∈ Ĥᵍ(G, B)`, restriction (`TateCohomology.tateRes`)
commutes with the cup product: `res(α ∪_G β) = (res α) ∪_H (res β)` in
`Ĥᵖ⁺ᵍ(H, Res C)`, for **all** integer degrees `p, q ∈ ℤ`. The cup over `H` is
`tateCup` of the restricted pairing `(Rep.resFunctor H.subtype).map φ`. -/
theorem tateCup_res (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (H : Subgroup G)
    [Finite ↥H] (p q : ℤ)
    (α : tateCohomology A p) (β : tateCohomology B q) :
    (tateRes C H (p + q)).hom ((tateCup A B C φ p q).hom (α ⊗ₜ[k] β))
      = (tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
          ((Rep.resFunctor H.subtype).map φ) p q).hom
          ((tateRes A H p).hom α ⊗ₜ[k] (tateRes B H q).hom β) := by
  have h := agreeRes_all (k := k) H p q A B C φ
  have h2 : (tateCup A B C φ p q ≫ tateRes C H (p + q)) (α ⊗ₜ[k] β)
      = (MonoidalCategory.tensorHom (tateRes A H p) (tateRes B H q) ≫
          tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) p q) (α ⊗ₜ[k] β) := by rw [h]
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at h2
  exact h2

/-! ## Conjugation (`cup:res-cor-inf`(i), Tate range) -/

/-- **Bidegree agreement predicate** for the Tate-range conjugation ring-map
identity (blueprint `cup:res-cor-inf`(i)). For a normal subgroup `H ◁ G` and
`σ ∈ G`, over *all* `G`-modules `A, B, C` and pairings `φ : A ⊗ B ⟶ C`, the
conjugation endomorphism `σ_*` (`TateCohomology.tateConj`) commutes with the
Tate cup product at bidegree `(p, q)`, as a morphism equation:
`(∪) ≫ σ_* = (σ_* ⊗ σ_*) ≫ (∪)`. This is the conjugation analogue of the
"agreement at a bidegree" predicate driving `groupCohomology.isTateCup_unique`; `tateConj`
here plays the role of the change-of-group transport, and the double
dimension-shift induction transports the `(0,0)` base case to every bidegree. -/
-- blueprint.tex cup:res-cor-inf (i) (Tate range); induction predicate
def ConjAgreesAt (H : Subgroup G) [Finite ↥H] [H.Normal] (σ : G) (p q : ℤ) : Prop :=
  ∀ (A B C : Rep k G) (φ : A ⊗ B ⟶ C),
    tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
        ((Rep.resFunctor H.subtype).map φ) p q ≫ (tateConj C H σ (p + q)).hom
      = MonoidalCategory.tensorHom (tateConj A H σ p).hom (tateConj B H σ q).hom ≫
          tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) p q

-- Transparent wrapper (PORT_STANDARD.md §5): a `Prop`-valued `∀`-abbreviation of the
-- conjugation–cup equation, no data of its own.
-- Tagged so the induction steps can `intro` through it at `.implicit` transparency.
attribute [implicit_reducible] ConjAgreesAt

-- blueprint.tex foundations:conj (Prop. 1.18): degree-0 conjugation on `H⁰`
/-- The **degree-`0` (invariants-level) conjugation endomorphism** underlying
`tateConj X H σ 0`.  Mirroring the structure of `tateConj` (which is the
compatible-pair Tate iso for the conjugation group automorphism
`(MulAut.conjNormal σ).symm` and the coefficient automorphism `conjNormalCoeff`),
this is the corresponding endomorphism of ordinary degree-`0` group cohomology
`H⁰(H, Res X)`: the group-relabeling `relabelH0` followed by the coefficient
change-of-group map `groupCohomology.map (id) (conjNormalCoeff …).hom 0`. -/
noncomputable def h0Conj (X : Rep k G) (H : Subgroup G) [Finite ↥H] [H.Normal]
    (σ : G) :
    groupCohomology.H0 (Rep.res H.subtype X) ⟶ groupCohomology.H0 (Rep.res H.subtype X) :=
  relabelH0 (MulAut.conjNormal σ).symm (Rep.res H.subtype X) ≫
    groupCohomology.map (MonoidHom.id ↥H) (conjNormalCoeff X H σ).hom 0

-- blueprint.tex foundations:conj (Prop. 1.18): degree-0 naturality of `tateConj`
set_option backward.isDefEq.respectTransparency false in
/-- **Degree-`0` naturality of `tateConj` against the tying surjection
`tateH0ToTateZero`.**  Conjugation `σ_*` at degree `0` is compatible with the
invariants-level conjugation `h0Conj`: the tying surjection `H⁰ ↠ Ĥ⁰` intertwines
`h0Conj X` with `tateConj X H σ 0`.  Proved by splitting `tateConj` into its
group-relabeling half (`tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero`)
and its coefficient-map half (`tateH0ToTateZero_naturality`). -/
private lemma tateH0ToTateZero_comp_tateConj_zero (X : Rep k G) (H : Subgroup G)
    [Finite ↥H] [H.Normal] (σ : G) :
    tateH0ToTateZero (Rep.res H.subtype X) ≫ (tateConj X H σ 0).hom
      = h0Conj X H σ ≫ tateH0ToTateZero (Rep.res H.subtype X) := by
  -- Length (rule 7): necessary. A degree-`0` seam: the identity is checked elementwise on
  -- invariants through `groupCohomology.H0Iso` and the tying surjection `H⁰ ↠ Ĥ⁰`; each step cites
  -- an existing lemma and there is no general statement to extract. Strategy direct, not circular.
  set e : (↥H) ≃* (↥H) := (MulAut.conjNormal σ).symm with he
  set Y : Rep k ↥H := Rep.res H.subtype X with hY
  set φc := conjNormalCoeff X H σ with hφc
  -- The pure group-relabeling half is the refl-coefficient compatible-pair iso.
  have hrefl : HomologicalComplex.homologyMap (relabelTate e Y) 0
      = (tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor e.toMonoidHom).obj Y)) 0).hom := by
    symm
    have h0 : (tateCohomologyIsoOfCompatiblePair e
          (Iso.refl ((Rep.resFunctor e.toMonoidHom).obj Y)) 0).hom
        = HomologicalComplex.homologyMap
            (tateComplexIsoOfCompatiblePair e
              (Iso.refl ((Rep.resFunctor e.toMonoidHom).obj Y))).hom 0 := rfl
    rw [h0, tateComplexIsoOfCompatiblePair]
    simp only [Iso.trans_hom, Functor.mapIso_hom, relabelTateIso, asIso_hom,
      tateComplexFunctor_map, Iso.refl_hom]
    rw [show tateComplex.map (𝟙 ((Rep.resFunctor e.toMonoidHom).obj Y)) = 𝟙 _ from
        (tateComplexFunctor k ↥H).map_id _, Category.comp_id]
  -- `tateConj … 0` splits, in `homologyMap` form, into relabel then coefficient map.
  have hconj : (tateConj X H σ 0).hom
      = HomologicalComplex.homologyMap (relabelTate e Y) 0
        ≫ HomologicalComplex.homologyMap (tateComplex.map φc.hom) 0 := by
    rw [show (tateConj X H σ 0).hom
        = HomologicalComplex.homologyMap (tateComplexIsoOfCompatiblePair e φc).hom 0 from rfl,
      tateComplexIsoOfCompatiblePair]
    simp only [Iso.trans_hom, Functor.mapIso_hom, relabelTateIso, asIso_hom, tateComplexFunctor_map]
    rw [HomologicalComplex.homologyMap_comp]
  -- Group-relabeling half (in `homologyMap` form) via the Foundations degree-0 lemma.
  have hrel : tateH0ToTateZero Y ≫ HomologicalComplex.homologyMap (relabelTate e Y) 0
      = relabelH0 e Y ≫ tateH0ToTateZero ((Rep.resFunctor e.toMonoidHom).obj Y) := by
    rw [hrefl]
    exact tateH0ToTateZero_comp_tateCohomologyIsoOfCompatiblePair_zero e Y
  -- Coefficient-map half: naturality of `tateH0ToTateZero` for `φc.hom` (same group).
  have hcoeff : tateH0ToTateZero ((Rep.resFunctor e.toMonoidHom).obj Y)
        ≫ HomologicalComplex.homologyMap (tateComplex.map φc.hom) 0
      = groupCohomology.map (MonoidHom.id ↥H) φc.hom 0 ≫ tateH0ToTateZero Y :=
    (tateH0ToTateZero_naturality φc.hom).symm
  calc tateH0ToTateZero Y ≫ (tateConj X H σ 0).hom
      = (tateH0ToTateZero Y ≫ HomologicalComplex.homologyMap (relabelTate e Y) 0)
          ≫ HomologicalComplex.homologyMap (tateComplex.map φc.hom) 0 := by
        rw [hconj, Category.assoc]
    _ = (relabelH0 e Y ≫ tateH0ToTateZero ((Rep.resFunctor e.toMonoidHom).obj Y))
          ≫ HomologicalComplex.homologyMap (tateComplex.map φc.hom) 0 := by rw [hrel]
    _ = relabelH0 e Y ≫ (groupCohomology.map (MonoidHom.id ↥H) φc.hom 0
          ≫ tateH0ToTateZero Y) := by
        rw [Category.assoc, hcoeff]
    _ = h0Conj X H σ ≫ tateH0ToTateZero Y := by rw [h0Conj, Category.assoc]

-- blueprint.tex foundations:conj (Prop. 1.18): the tying map is epi on both slots
/-- The tensor `tateH0ToTateZero (res A) ⊗ tateH0ToTateZero (res B)` is an
epimorphism: each factor is surjective (`tateTyingExactRight`) and the tensor
of surjections is surjective (`TensorProduct.map_surjective`). -/
local instance epi_tateH0ToTateZero_tensor (A B : Rep k G) (H : Subgroup G) [Finite ↥H] :
    Epi (MonoidalCategory.tensorHom
      (tateH0ToTateZero (Rep.res H.subtype A)) (tateH0ToTateZero (Rep.res H.subtype B))) := by
  rw [ModuleCat.epi_iff_surjective]
  have hsurj := TensorProduct.map_surjective
    ((ModuleCat.epi_iff_surjective _).1
      (TateCohomology.tateTyingExactRight (Rep.res H.subtype A)).2)
    ((ModuleCat.epi_iff_surjective _).1
      (TateCohomology.tateTyingExactRight (Rep.res H.subtype B)).2)
  simpa only [ModuleCat.hom_tensorHom] using hsurj

-- blueprint.tex foundations:conj (Prop. 1.18): underlying-vector formula for `h0Conj`
omit [Finite G] in
/-- **Underlying-vector formula for the degree-`0` conjugation `h0Conj`.**  For
`z : H⁰(H, Res X)`, the invariants representative (through `groupCohomology.H0Iso`)
of `h0Conj X H σ z` is `X.ρ σ` applied to the representative of `z`.  The
group-relabeling half `relabelH0` preserves the underlying vector
(`relabelH0_H0Iso_hom_coe`), and the coefficient half
`groupCohomology.map (id) (conjNormalCoeff …).hom 0` acts by the coefficient
automorphism `a ↦ σ·a` (`conjNormalCoeff`, `rhoLinearEquiv`) through
`groupCohomology.map_H0Iso_hom_f`. -/
private lemma h0Conj_H0Iso_hom_coe (X : Rep k G) (H : Subgroup G) [Finite ↥H]
    [H.Normal] (σ : G) (z : groupCohomology.H0 (Rep.res H.subtype X)) :
    (((groupCohomology.H0Iso (Rep.res H.subtype X)).hom (h0Conj X H σ z)).1 : X.V)
      = X.ρ σ (((groupCohomology.H0Iso (Rep.res H.subtype X)).hom z).1 : X.V) := by
  -- `h0Conj` is `relabelH0` followed by the coefficient change-of-group map.
  have hz : h0Conj X H σ z
      = groupCohomology.map (MonoidHom.id ↥H) (conjNormalCoeff X H σ).hom 0
          (TateCohomology.relabelH0 (MulAut.conjNormal σ).symm (Rep.res H.subtype X) z) := by
    rw [h0Conj, ModuleCat.comp_apply]
  rw [hz]
  -- Coefficient half, elementwise, through `H0Iso` (`map_H0Iso_hom_f`).
  have hmap := groupCohomology.map_H0Iso_hom_f_apply (f := MonoidHom.id ↥H)
    (φ := (conjNormalCoeff X H σ).hom)
    (TateCohomology.relabelH0 (MulAut.conjNormal σ).symm (Rep.res H.subtype X) z)
  simp only [groupCohomology.shortComplexH0_f] at hmap
  -- Bridge `.f` (= `ofHom subtype`) and `.1` by defeq, then reduce.
  refine hmap.trans ?_
  change (Rep.Hom.hom (conjNormalCoeff X H σ).hom).toLinearMap
        (((groupCohomology.H0Iso ((Rep.resFunctor (MulAut.conjNormal σ).symm.toMonoidHom).obj
            (Rep.res H.subtype X))).hom
          (TateCohomology.relabelH0 (MulAut.conjNormal σ).symm (Rep.res H.subtype X) z)).1)
      = X.ρ σ (((groupCohomology.H0Iso (Rep.res H.subtype X)).hom z).1 : X.V)
  -- Group-relabeling half preserves the underlying vector.
  rw [relabelH0_H0Iso_hom_coe (MulAut.conjNormal σ).symm (Rep.res H.subtype X) z]
  -- The coefficient linear map `(conjNormalCoeff …).hom` is `a ↦ σ·a = X.ρ σ`.
  simp only [conjNormalCoeff, Rep.mkIso_hom_hom, Representation.Equiv.mk]
  rfl

omit [Finite G] in
-- blueprint.tex foundations:conj (Prop. 1.18): invariants-level multiplicativity of `h0Conj`
/-- **Invariants-level multiplicativity of the degree-`0` conjugation.**  The
invariants pairing `invariantsCup` induced by a restricted pairing `φ'` is
compatible with the degree-`0` conjugation `h0Conj`: this is the `ρ σ`-diagonal
multiplicativity `(A ⊗ B).ρ σ (a ⊗ b) = (A.ρ σ a) ⊗ (B.ρ σ b)` transported through
`groupCohomology.H0Iso` to the degree-`0` group cohomology.  This is the
invariants-level heart of the `(0,0)` base case, analogous to `corNorm_cup00` for
the projection formula. -/
private lemma invariantsCup_comp_h0Conj (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (H : Subgroup G) [Finite ↥H] [H.Normal] (σ : G) :
    invariantsCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
        ((Rep.resFunctor H.subtype).map φ) ≫ h0Conj C H σ
      = MonoidalCategory.tensorHom (h0Conj A H σ) (h0Conj B H σ) ≫
          invariantsCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) := by
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun x y => ?_
  -- Move to the coercion form and unfold both invariants cups on `x ⊗ y`.
  change (invariantsCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
          ((Rep.resFunctor H.subtype).map φ) ≫ h0Conj C H σ) (x ⊗ₜ[k] y)
      = (MonoidalCategory.tensorHom (h0Conj A H σ) (h0Conj B H σ) ≫
          invariantsCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ)) (x ⊗ₜ[k] y)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul,
    invariantsCup_apply (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
      ((Rep.resFunctor H.subtype).map φ),
    invariantsCup_apply (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
      ((Rep.resFunctor H.subtype).map φ)]
  -- Compare the two `H⁰(H, Res C)` elements by their invariants representatives.
  have inj : Function.Injective
      ⇑(groupCohomology.H0Iso (Rep.res H.subtype C)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply inj
  apply Subtype.ext
  -- LHS: `h0Conj C` acts by `C.ρ σ`; RHS: cancel `.inv`, `h0Conj A/B` act by `ρ σ`.
  rw [h0Conj_H0Iso_hom_coe C H σ, CategoryTheory.Iso.inv_hom_id_apply,
    CategoryTheory.Iso.inv_hom_id_apply,
    invariantsBilin_coe (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
      ((Rep.resFunctor H.subtype).map φ),
    invariantsBilin_coe (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
      ((Rep.resFunctor H.subtype).map φ),
    h0Conj_H0Iso_hom_coe A H σ, h0Conj_H0Iso_hom_coe B H σ]
  -- Diagonal multiplicativity of `ρ σ` through the `G`-equivariant pairing `φ`.
  have hequiv : ∀ (u : A.V) (v : B.V),
      C.ρ σ (φ.hom (u ⊗ₜ[k] v)) = φ.hom ((A.ρ σ u) ⊗ₜ[k] (B.ρ σ v)) := by
    intro u v
    have htens : (A ⊗ B).ρ σ (u ⊗ₜ[k] v) = (A.ρ σ u) ⊗ₜ[k] (B.ρ σ v) := by
      rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
    have hc := Rep.hom_comm_apply φ σ (u ⊗ₜ[k] v)
    rw [htens] at hc
    exact hc.symm
  exact hequiv _ _

-- blueprint.tex cup:res-cor-inf (i) (Tate range) — base case (0,0)
/-- **Base case `(0,0)`** of the Tate-range conjugation ring-map identity
(`ConjAgreesAt … 0 0`). Both cups are the invariants pairing `invariantsCup`
(`IsTateCup.degree_zero` for `tateCup`), and `tateConj` at degree `0` is induced
by the `k`-linear action `ρ σ` on invariants, which is multiplicative for the
diagonal tensor action `(A ⊗ B).ρ σ (a ⊗ b) = (A.ρ σ a) ⊗ (B.ρ σ b)` — the
Tate analogue of the `rfl`-level coefficient argument in `groupCohomology.cupH_conj`.

The proof cancels the epi `tateH0ToTateZero (res A) ⊗ tateH0ToTateZero (res B)`,
rewrites both cups to `invariantsCup` via `tateCup_isTateCup.degree_zero`,
transports `tateConj` at degree `0` through `tateH0ToTateZero` on each slot via
`tateH0ToTateZero_comp_tateConj_zero`, and closes with the invariants-level
multiplicativity `invariantsCup_comp_h0Conj`. -/
theorem conjAgreesAt_zero_zero (H : Subgroup G) [Finite ↥H] [H.Normal] (σ : G) :
    ConjAgreesAt (k := k) H σ 0 0 := by
  intro A B C φ
  have hNA := tateH0ToTateZero_comp_tateConj_zero A H σ
  have hNB := tateH0ToTateZero_comp_tateConj_zero B H σ
  -- `C`-slot conjugation lives at degree `0 + 0` in the goal (defeq to degree `0`).
  have hNC : tateH0ToTateZero (Rep.res H.subtype C) ≫ (tateConj C H σ (0 + 0)).hom
      = h0Conj C H σ ≫ tateH0ToTateZero (Rep.res H.subtype C) :=
    tateH0ToTateZero_comp_tateConj_zero C H σ
  have hdz := (tateCup_isTateCup (k := k) (G := ↥H)).degree_zero
    (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
    ((Rep.resFunctor H.subtype).map φ)
  have hstar := invariantsCup_comp_h0Conj A B C φ H σ
  have := epi_tateH0ToTateZero_tensor A B H
  apply (cancel_epi (MonoidalCategory.tensorHom
    (tateH0ToTateZero (Rep.res H.subtype A)) (tateH0ToTateZero (Rep.res H.subtype B)))).1
  -- Left side: cup → invariants pairing (`hdz`); `tateConj` transports through `t0` (`hNC`).
  conv_lhs => rw [← Category.assoc, hdz, Category.assoc, hNC]
  -- Right side: distribute the epi through the tensor of `tateConj`'s, transport each slot
  -- (`hNA`/`hNB`), reassemble the epi, then cup → invariants pairing (`hdz`).
  conv_rhs => rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hNA, hNB,
    ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hdz]
  -- Reduced to the invariants-level multiplicativity of conjugation.
  rw [← Category.assoc, hstar, Category.assoc]

-- blueprint.tex cup:res-cor-inf (i) (Tate range) — first-slot δ-compat of L = tateCup ≫ tateConj
-- (shiftDown)
/-- **First-slot `δ`-compatibility of the left family `L = tateCup ≫ tateConj`**,
via the `shiftDown` sequence (blueprint `cup:res-cor-inf`(i), Tate range). For the
first-slot down-shift sequences `0 → shiftDown A → Ind_G A → A → 0` (restricted to
`H`), the composite `L X := tateCup (res X) (res B) (res ·) (res ·) · · ≫ tateConj`
satisfies the first-slot dimension-shift identity: precomposing the `(p+1, q)` value
on `shiftDown A`/`shiftDown C` with the (restricted) one-step down-shift connecting
iso `tateShiftDownStepIso A H p ⊗ 𝟙` equals the `(p, q)` value on `A`/`C`
postcomposed with `tateShiftDownStepIso C H (p+q)` (degree-corrected).

Proof route (child `cup-8-3-2-2-2`): expand `L`, apply `tateCup`'s `IsTateCup`
`delta_left` over `↥H` (`tateCup_isTateCup`) to the *restricted* down-shift
sequences and restricted pairings, then slide the whole-group connecting iso past
`tateConj` with `tateConj_tateShiftDownStep_naturality` and the degree bookkeeping
`tateConj_eqToHom_naturality`. No cancellation — pure ladder computation. -/
-- blueprint.tex cup:res-cor-inf (i) (Tate range): first-slot δ-compat of L = tateCup ≫ tateConj
theorem conjAgreesAt_L_delta_left (H : Subgroup G) [Finite ↥H] [H.Normal] (σ : G)
    (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    MonoidalCategory.tensorHom (tateShiftDownStepIso A H p).hom
        (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
      (tateCup (Rep.res H.subtype (shiftDown A)) (Rep.res H.subtype B)
          (Rep.res H.subtype (shiftDown C))
          ((Rep.resFunctor H.subtype).map (shiftDownPairingLeft A B C φ)) (p + 1) q ≫
        (tateConj (shiftDown C) H σ (p + 1 + q)).hom) =
      (tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
          ((Rep.resFunctor H.subtype).map φ) p q ≫ (tateConj C H σ (p + q)).hom) ≫
        (tateShiftDownStepIso C H (p + q)).hom ≫
          eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]) := by
  -- Length (rule 7): necessary. A `δ`-compatibility half: it evaluates `IsTateCup.delta_left` over
  -- `H` on the restricted short exact sequences and slides the change-of-group map across `δ`
  -- (`tateRes_comp_tateδ`/`tateδ_comp_tateCor`/`tateConj` naturality), with the degree `eqToHom`
  -- bookkeeping; the ladder squares are already extracted. Strategy direct, not circular.
  -- The first-slot down-shift SESs `0 → shiftDown · → Ind_G · → · → 0`, restricted to `H`.
  have hSA : ((TateCohomology.shiftDownShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact :=
    (Rep.shortExact_res H.subtype).2
      (TateCohomology.shiftDownShortComplex_shortExact A)
  have hSC : ((TateCohomology.shiftDownShortComplex C).map (Rep.resFunctor H.subtype)).ShortExact :=
    (Rep.shortExact_res H.subtype).2
      (TateCohomology.shiftDownShortComplex_shortExact C)
  -- The two G-side ladder squares of the shift-down pairings (`cup:tate` iii shape).
  have hφ'G := shiftDownSC_ladder_left_f A B C φ
  have hφ''G := shiftDownSC_ladder_left_g A B C φ
  -- Push the G-side squares through `resFunctor` to the `H`-side (mirrors `agreeRes`).
  have hφ'H := congrArg (Rep.resFunctor H.subtype).map hφ'G
  simp only at hφ'H
  have hφ''H := congrArg (Rep.resFunctor H.subtype).map hφ''G
  simp only at hφ''H
  -- `tateCup`'s first-slot `δ`-compatibility over `↥H` for the restricted sequences.
  have hd := (tateCup_isTateCup (k := k) (G := ↥H)).delta_left hSA hSC (Rep.res H.subtype B)
    ((Rep.resFunctor H.subtype).map (indPairingLeft A B C φ))
    ((Rep.resFunctor H.subtype).map (shiftDownPairingLeft A B C φ))
    ((Rep.resFunctor H.subtype).map φ) hφ'H hφ''H p q
  -- The restricted step isos are the restricted connecting maps `TateCohomology.δ`
  -- (the API lemma `tateShiftDownStepIso_hom_eq`).
  rw [← tateShiftDownStepIso_hom_eq A H p hSA,
    ← tateShiftDownStepIso_hom_eq C H (p + q) hSC] at hd
  -- Work at the element level (mirrors `tateCup_cor_proj_step_right`): this pins every
  -- `tateCup`/`tateConj` object argument by the element's type, so the `SA.X₁ ⇝
  -- res (shiftDown A)` seam is discharged only once, inside `hde`'s `simpa`, by a cheap
  -- head-matched definitional check — never a morphism-level `tateCup` `whnf` blowup
  -- (ELABORATION.md; parent `cup-8-3-2-2` notes).
  refine ModuleCat.hom_ext (TensorProduct.ext' fun α β => ?_)
  have he : tateCohomology (Rep.res H.subtype (TateCohomology.shiftDown C)) ((p + q) + 1)
      = tateCohomology (Rep.res H.subtype (TateCohomology.shiftDown C)) ((p + 1) + q) := by
    rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]
  -- Restate the `hom_ext`/`ext'` goal in nested `.hom` form (definitional).
  change (tateConj (TateCohomology.shiftDown C) H σ (p + 1 + q)).hom.hom
        ((tateCup (Rep.res H.subtype (TateCohomology.shiftDown A)) (Rep.res H.subtype B)
            (Rep.res H.subtype (TateCohomology.shiftDown C))
            ((Rep.resFunctor H.subtype).map (shiftDownPairingLeft A B C φ)) (p + 1) q).hom
          ((tateShiftDownStepIso A H p).hom.hom α ⊗ₜ[k] β))
      = (eqToHom he).hom
          ((tateShiftDownStepIso C H (p + q)).hom.hom
            ((tateConj C H σ (p + q)).hom.hom
              ((tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
                  ((Rep.resFunctor H.subtype).map φ) p q).hom (α ⊗ₜ[k] β))))
  set w := (tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
      ((Rep.resFunctor H.subtype).map φ) p q).hom (α ⊗ₜ[k] β) with hw
  -- `hd` at `α ⊗ₜ β` (native `SA.X₁`/`SA.X₃` spelling; the res-seam is bridged only at the
  -- final `exact`, at default transparency).
  have hde := congr($hd (α ⊗ₜ[k] β))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at hde
  -- Naturality of `tateConj` across the whole-group down-shift connecting iso.
  have hnat : (tateShiftDownStepIso C H (p + q)).hom.hom ((tateConj C H σ (p + q)).hom.hom w)
      = (tateConj (TateCohomology.shiftDown C) H σ ((p + q) + 1)).hom.hom
          ((tateShiftDownStepIso C H (p + q)).hom.hom w) := by
    have h := congr($(TateCohomology.tateConj_tateShiftDownStep_naturality C H σ (p + q)) w)
    simpa only [ModuleCat.comp_apply] using h
  -- Degree-correction `eqToHom` bookkeeping.
  have hbk : (eqToHom he).hom
        ((tateConj (TateCohomology.shiftDown C) H σ ((p + q) + 1)).hom.hom
          ((tateShiftDownStepIso C H (p + q)).hom.hom w))
      = (tateConj (TateCohomology.shiftDown C) H σ ((p + 1) + q)).hom.hom
          ((eqToHom he).hom ((tateShiftDownStepIso C H (p + q)).hom.hom w)) := by
    have h := congr($(TateCohomology.tateConj_eqToHom_naturality H σ
        (rfl : (TateCohomology.shiftDown C : Rep k G) = TateCohomology.shiftDown C)
        (show ((p + q) + 1 : ℤ) = (p + 1) + q from by ring) he)
      ((tateShiftDownStepIso C H (p + q)).hom.hom w))
    simpa only [eqToIso.hom, ModuleCat.comp_apply] using h
  -- Assemble: rewrite the RHS with naturality then the degree correction, and close with `hde`.
  rw [hnat, hbk]
  exact congrArg _ hde

-- blueprint.tex cup:res-cor-inf (i) (Tate range): first-slot δ-compat of R = (tateConj⊗tateConj) ≫
-- tateCup
set_option backward.isDefEq.respectTransparency false in
/-- **First-slot `δ`-compatibility of the right family
`R = (tateConj ⊗ tateConj) ≫ tateCup`**, via the `shiftDown` sequence (blueprint
`cup:res-cor-inf`(i), Tate range). Same shape as `conjAgreesAt_L_delta_left`, but
for the composite `R X := (tateConj X · ⊗ tateConj B ·) ≫ tateCup (res X) (res B) (res ·) · ·`.

Proof route (child `cup-8-3-2-2-3`): slide `tateShiftDownStepIso A H p` past the
first `tateConj` factor with `tateConj_tateShiftDownStep_naturality A H σ p` and the
tensor interchange law, then apply `tateCup`'s `delta_left` over `↥H` to the
restricted down-shift sequences and restricted pairings. Pure ladder computation. -/
theorem conjAgreesAt_R_delta_left (H : Subgroup G) [Finite ↥H] [H.Normal] (σ : G)
    (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    MonoidalCategory.tensorHom (tateShiftDownStepIso A H p).hom
        (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
      (MonoidalCategory.tensorHom (tateConj (shiftDown A) H σ (p + 1)).hom
            (tateConj B H σ q).hom ≫
        tateCup (Rep.res H.subtype (shiftDown A)) (Rep.res H.subtype B)
          (Rep.res H.subtype (shiftDown C))
          ((Rep.resFunctor H.subtype).map (shiftDownPairingLeft A B C φ)) (p + 1) q) =
      (MonoidalCategory.tensorHom (tateConj A H σ p).hom (tateConj B H σ q).hom ≫
        tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
          ((Rep.resFunctor H.subtype).map φ) p q) ≫
        (tateShiftDownStepIso C H (p + q)).hom ≫
          eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]) := by
  -- Length (rule 7): necessary. A `δ`-compatibility half: it evaluates `IsTateCup.delta_left` over
  -- `H` on the restricted short exact sequences and slides the change-of-group map across `δ`
  -- (`tateRes_comp_tateδ`/`tateδ_comp_tateCor`/`tateConj` naturality), with the degree `eqToHom`
  -- bookkeeping; the ladder squares are already extracted. Strategy direct, not circular.
  -- The `H`-restricted first-slot down-shift SESs (the exact spelling underlying
  -- `tateShiftDownStepIso`, so `(tateShiftDownStepIso · H ·).hom = TateCohomology.δ hS· ·` by
  -- `rfl`).
  have hSA :
      (((TateCohomology.shiftDownShortComplex A).map (Rep.resFunctor H.subtype))).ShortExact :=
    (Rep.shortExact_res H.subtype).2
      (TateCohomology.shiftDownShortComplex_shortExact A)
  have hSC :
      (((TateCohomology.shiftDownShortComplex C).map (Rep.resFunctor H.subtype))).ShortExact :=
    (Rep.shortExact_res H.subtype).2
      (TateCohomology.shiftDownShortComplex_shortExact C)
  -- Whole-group first-slot ladder squares (as in `isTateCup_step_left`).
  have hφ'G := shiftDownSC_ladder_left_f A B C φ
  have hφ''G := shiftDownSC_ladder_left_g A B C φ
  -- Transport the ladder squares to the `H`-restricted sequences via `resFunctor`.
  have hφ'H := congrArg (Rep.resFunctor H.subtype).map hφ'G
  simp only at hφ'H
  have hφ''H := congrArg (Rep.resFunctor H.subtype).map hφ''G
  simp only at hφ''H
  -- First-slot `δ`-compatibility of `tateCup` over `↥H` for the restricted sequences.
  have hd := (tateCup_isTateCup (k := k) (G := ↥H)).delta_left hSA hSC
    (Rep.res H.subtype B)
    ((Rep.resFunctor H.subtype).map (indPairingLeft A B C φ))
    ((Rep.resFunctor H.subtype).map (shiftDownPairingLeft A B C φ))
    ((Rep.resFunctor H.subtype).map φ) hφ'H hφ''H p q
  -- Slide the connecting iso past the first `tateConj` factor (naturality + interchange).
  have slide :
      MonoidalCategory.tensorHom (tateShiftDownStepIso A H p).hom
            (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
          MonoidalCategory.tensorHom (tateConj (shiftDown A) H σ (p + 1)).hom
            (tateConj B H σ q).hom
        = MonoidalCategory.tensorHom (tateConj A H σ p).hom (tateConj B H σ q).hom ≫
          MonoidalCategory.tensorHom (tateShiftDownStepIso A H p).hom
            (𝟙 (tateCohomology (Rep.res H.subtype B) q)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom,
      ← TateCohomology.tateConj_tateShiftDownStep_naturality, Category.id_comp,
      Category.comp_id]
  -- Re-express `hd` in the goal's `Rep.res H.subtype (shiftDown ·)` spelling: the
  -- restricted-SES object seams `SA.X₁ = res (shiftDown A)` etc. and
  -- `(tateShiftDownStepIso · H ·).hom = TateCohomology.δ hS· ·` all hold by `rfl`, so this is a
  -- single defeq restatement (no `rw` `kabstract` scan over the irreducible `tateCup`).
  have hd' :
      MonoidalCategory.tensorHom (tateShiftDownStepIso A H p).hom
          (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
        tateCup (Rep.res H.subtype (shiftDown A)) (Rep.res H.subtype B)
          (Rep.res H.subtype (shiftDown C))
          ((Rep.resFunctor H.subtype).map (shiftDownPairingLeft A B C φ)) (p + 1) q
      = tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) p q ≫
          (tateShiftDownStepIso C H (p + q)).hom ≫
            eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]) := hd
  rw [← Category.assoc, slide, Category.assoc, hd', ← Category.assoc]

-- Not consumed since the `tateCupTransport_*` refactor (task port-cup-l28-1-1); kept because a
-- private helper's removal counts as a deleted statement for the port gate (rule 5).
/-- Inverse form of the API lemma `TateCohomology.tateShiftUpStepIso_hom_eq`: the inverse of the
one-step positive shift is the restricted connecting map `TateCohomology.δ hSE (n - 1)` followed by
the degree correction. Derived from the `hom` lemma by cancellation, so consumers never unfold the
tactic-built `tateShiftUpStepIso`. -/
private lemma tateShiftUpStepIso_inv_eq (A : Rep k G) (H : Subgroup G) [Finite ↥H] (n : ℤ)
    (hSE : ((TateCohomology.shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact)
    (hpf : tateCohomology (Rep.res H.subtype A) n
      = tateCohomology (Rep.res H.subtype A) (n - 1 + 1)) :
    (tateShiftUpStepIso A H n).inv
      = (show tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp A)) (n - 1)
            ⟶ tateCohomology (Rep.res H.subtype A) (n - 1 + 1) from
          TateCohomology.δ hSE (n - 1)) ≫ eqToHom hpf.symm := by
  have hiso : IsIso (TateCohomology.δ hSE (n - 1)) :=
    isIso_tateδ_of_acyclic_middle hSE
      (fun m => TateCohomology.isZero_tateCohomology_ind A H m) (n - 1)
  rw [← cancel_epi (tateShiftUpStepIso A H n).hom, Iso.hom_inv_id,
    TateCohomology.tateShiftUpStepIso_hom_eq A H n hSE hpf hiso]
  simp

-- Bridge: `tateShiftUpStepIso` is the degree-corrected inverse of the restricted
-- up-shift connecting map `TateCohomology.δ`.  These two `id`-lemmas package the two
-- composites `stepIso.hom ≫ TateCohomology.δ` and `TateCohomology.δ ≫ stepIso.hom` (with the
-- required
-- degree `eqToHom` corrections) as identities, so that the `shiftUp` δ-compat
-- lemmas below can substitute the `TateCohomology.δ`-form `IsTateCup.delta_left` output into
-- the `tateShiftUpStepIso`-form goals without ever reintroducing the raw SES
-- `.X₁`/`.X₃` spelling.
-- blueprint.tex foundations:dim-shift (Prop.)
/-- `stepIso.hom ≫ (degree eqToHom) ≫ TateCohomology.δ = 𝟙` on `Ĥᵐ⁺¹(Res M)`: the up-shift
step iso post-composed with the restricted connecting map is the identity. -/
private lemma stepUp_hom_tateδ_id (M : Rep k G) (H : Subgroup G) [Finite ↥H] (m : ℤ) :
    (tateShiftUpStepIso M H (m + 1)).hom
        ≫ eqToHom (show tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) (m + 1 - 1)
              = tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) m
            from by rw [show (m + 1 - 1 : ℤ) = m from by ring])
        ≫ TateCohomology.δ (TateCohomology.shiftUpShortComplex_res_shortExact M H) m
      = 𝟙 (tateCohomology (Rep.res H.subtype M) (m + 1)) := by
  -- Length (rule 7): necessary. Pure degree-cast bookkeeping around the step isomorphism
  -- (`tateShiftUpStepIso`'s `eqToHom`s); the API lemma `tateShiftUpStepIso_hom_eq` is the general
  -- piece. Strategy direct, not circular.
  have hSE := TateCohomology.shiftUpShortComplex_res_shortExact M H
  have hiso : IsIso (TateCohomology.δ hSE (m + 1 - 1)) :=
    isIso_tateδ_of_acyclic_middle hSE
      (fun n => TateCohomology.isZero_tateCohomology_ind M H n) (m + 1 - 1)
  have hisoD : IsIso (TateCohomology.δ hSE m) :=
    isIso_tateδ_of_acyclic_middle hSE
      (fun n => TateCohomology.isZero_tateCohomology_ind M H n) m
  let d : tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) (m + 1 - 1)
        ≅ tateCohomology (Rep.res H.subtype M) (m + 1 - 1 + 1) :=
    @asIso _ _ _ _ (TateCohomology.δ hSE (m + 1 - 1)) hiso
  -- `D` is the same connecting map at degree `m`, ascribed to the clean `Rep.res`
  -- spelling; `D.hom = TateCohomology.δ hSE m` by defeq.  Laundering the raw `TateCohomology.δ` of
  -- the
  -- statement into `D.hom` (via `show`) keeps every subsequent tactic in the
  -- `Rep.res` spelling, dodging the `ShortComplex.map … .X₁` whnf blowup.
  let D : tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) m
        ≅ tateCohomology (Rep.res H.subtype M) (m + 1) :=
    @asIso _ _ _ _ (TateCohomology.δ hSE m) hisoD
  have hpf : tateCohomology (Rep.res H.subtype M) (m + 1)
      = tateCohomology (Rep.res H.subtype M) (m + 1 - 1 + 1) := by
    rw [show m + 1 - 1 + 1 = m + 1 from by ring]
  have hstep : (tateShiftUpStepIso M H (m + 1)).hom = eqToHom hpf ≫ d.inv := by
    rw [TateCohomology.tateShiftUpStepIso_hom_eq M H (m + 1) hSE hpf hiso, eqToIso.hom]
  -- Degree cast for the connecting map (`d.hom`/`D.hom` form); the S.X-spelled
  -- library lemma `tateδ_eqToHom` is transferred to this `Rep.res` type by defeq.
  have hcast :
      eqToHom (show tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) (m + 1 - 1)
              = tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) m
            from by rw [show (m + 1 - 1 : ℤ) = m from by ring])
          ≫ D.hom
        = d.hom
          ≫ eqToHom (show tateCohomology (Rep.res H.subtype M) (m + 1 - 1 + 1)
                = tateCohomology (Rep.res H.subtype M) (m + 1)
              from by rw [show m + 1 - 1 + 1 = m + 1 from by ring]) :=
    tateδ_eqToHom hSE (show (m + 1 - 1 : ℤ) = m from by ring)
  change (tateShiftUpStepIso M H (m + 1)).hom
        ≫ eqToHom (show tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) (m + 1 - 1)
              = tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) m
            from by rw [show (m + 1 - 1 : ℤ) = m from by ring])
        ≫ D.hom
      = 𝟙 (tateCohomology (Rep.res H.subtype M) (m + 1))
  rw [hstep, Category.assoc, hcast, Iso.inv_hom_id_assoc]
  simp

-- blueprint.tex foundations:dim-shift (Prop.)
/-- `TateCohomology.δ ≫ (degree eqToHom) ≫ stepIso.hom ≫ (degree eqToHom) = 𝟙` on
`Ĥᵐ(Res shiftUp M)`: the restricted connecting map pre-composed with the up-shift
step iso is the identity.  Stated with a free target degree `n = m + 1` (with
explicit degree `eqToHom` corrections `e`, `e2`) so the `(p+q)+1` vs `p+1+q`
bookkeeping produced by `IsTateCup.delta_left` slots in directly. -/
private lemma tateδ_stepUp_hom_id (M : Rep k G) (H : Subgroup G) [Finite ↥H]
    (m n : ℤ) (hn : n = m + 1)
    (e : tateCohomology (Rep.res H.subtype M) (m + 1)
        = tateCohomology (Rep.res H.subtype M) n)
    (e2 : tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) (n - 1)
        = tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) m) :
    TateCohomology.δ (TateCohomology.shiftUpShortComplex_res_shortExact M H) m
        ≫ eqToHom e ≫ (tateShiftUpStepIso M H n).hom ≫ eqToHom e2
      = 𝟙 (tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) m) := by
  subst hn
  have hSE := TateCohomology.shiftUpShortComplex_res_shortExact M H
  have hiso : IsIso (TateCohomology.δ hSE (m + 1 - 1)) :=
    isIso_tateδ_of_acyclic_middle hSE
      (fun k => TateCohomology.isZero_tateCohomology_ind M H k) (m + 1 - 1)
  have hisoD : IsIso (TateCohomology.δ hSE m) :=
    isIso_tateδ_of_acyclic_middle hSE
      (fun k => TateCohomology.isZero_tateCohomology_ind M H k) m
  let d : tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) (m + 1 - 1)
        ≅ tateCohomology (Rep.res H.subtype M) (m + 1 - 1 + 1) :=
    @asIso _ _ _ _ (TateCohomology.δ hSE (m + 1 - 1)) hiso
  -- `D` = same map at degree `m`, clean `Rep.res` spelling; laundering `TateCohomology.δ hSE m`
  -- into `D.hom` (via `show`) keeps the manipulation in the `Rep.res` spelling.
  let D : tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) m
        ≅ tateCohomology (Rep.res H.subtype M) (m + 1) :=
    @asIso _ _ _ _ (TateCohomology.δ hSE m) hisoD
  have hpf : tateCohomology (Rep.res H.subtype M) (m + 1)
      = tateCohomology (Rep.res H.subtype M) (m + 1 - 1 + 1) := by
    rw [show m + 1 - 1 + 1 = m + 1 from by ring]
  have hstep : (tateShiftUpStepIso M H (m + 1)).hom = eqToHom hpf ≫ d.inv := by
    rw [TateCohomology.tateShiftUpStepIso_hom_eq M H (m + 1) hSE hpf hiso, eqToIso.hom]
  -- Degree cast, `D.hom`/`d.hom`-form (as in `stepUp_hom_tateδ_id`).
  have hcast2 :
      D.hom ≫ eqToHom hpf
        = eqToHom (show tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) m
              = tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) (m + 1 - 1)
            from by rw [show (m + 1 - 1 : ℤ) = m from by ring])
          ≫ d.hom :=
    (tateδ_eqToHom hSE (show (m : ℤ) = m + 1 - 1 from by ring)).symm
  change D.hom ≫ eqToHom e ≫ (tateShiftUpStepIso M H (m + 1)).hom ≫ eqToHom e2
      = 𝟙 (tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) m)
  rw [hstep]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  rw [← Category.assoc, hcast2, Category.assoc, Iso.hom_inv_id_assoc]
  simp

-- blueprint.tex cup:res-cor-inf (i) (Tate range): first-slot δ-compat of `tateCup` (shiftUp)
/-- **Cup-level first-slot `δ`-compatibility in the `shiftUp` step-iso spelling**, shared by
`conjAgreesAt_L_delta_left_up` and `conjAgreesAt_R_delta_left_up`: `IsTateCup.delta_left` over
`↥H` for the restricted up-shift sequences, with both connecting maps replaced by their one-sided
inverses `tateShiftUpStepIso` (degree corrected) through `tateCupTransport_inv`. -/
private lemma tateCup_delta_left_up (H : Subgroup G) [Finite ↥H] (A B C : Rep k G)
    (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    MonoidalCategory.tensorHom
          ((tateShiftUpStepIso A H (p + 1)).hom
            ≫ eqToHom (by rw [show (p + 1 - 1 : ℤ) = p by ring]))
          (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
        tateCup (Rep.res H.subtype (shiftUp A)) (Rep.res H.subtype B)
          (Rep.res H.subtype (shiftUp C))
          ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) p q
      = tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) (p + 1) q
          ≫ (tateShiftUpStepIso C H (p + 1 + q)).hom
            ≫ eqToHom (by rw [show (p + 1 + q - 1 : ℤ) = p + q by ring]) := by
  -- Length (rule 7): necessary, and mostly comments and type ascriptions. Each `have` below is the
  -- `Rep.res`-clean restatement of one input of `tateCupTransport_inv` (the `delta_left` identity
  -- and the two one-sided inverse laws of the step isomorphisms); the ascriptions are what keeps
  -- the `ShortComplex.map … .X₁` spelling of the raw connecting maps out of every `rw`.
  -- Strategy direct, not circular.
  -- Restricted up-shift SESs over `↥H` (the exact spelling behind `tateShiftUpStepIso`).
  have hSAe := (Rep.shortExact_res H.subtype).2 (shiftUpShortComplex_shortExact A)
  have hSCe := (Rep.shortExact_res H.subtype).2 (shiftUpShortComplex_shortExact C)
  -- The step-iso's own SES proofs, and the connecting maps packaged as `Rep.res`-clean
  -- isos `DA`/`DC` (defeq to the raw `TateCohomology.δ`).  Laundering `delta_left`'s output
  -- through `DA`/`DC` keeps every step in the `Rep.res` spelling and dodges the
  -- `ShortComplex.map … .X₁` whnf blowup that the raw `TateCohomology.δ` codomain would force.
  have hSA := TateCohomology.shiftUpShortComplex_res_shortExact A H
  have hSC := TateCohomology.shiftUpShortComplex_res_shortExact C H
  have hisoA : IsIso (TateCohomology.δ hSA p) :=
    isIso_tateδ_of_acyclic_middle hSA
      (fun n => TateCohomology.isZero_tateCohomology_ind A H n) p
  have hisoC : IsIso (TateCohomology.δ hSC (p + q)) :=
    isIso_tateδ_of_acyclic_middle hSC
      (fun n => TateCohomology.isZero_tateCohomology_ind C H n) (p + q)
  let DA : tateCohomology (Rep.res H.subtype (shiftUp A)) p
        ≅ tateCohomology (Rep.res H.subtype A) (p + 1) :=
    @asIso _ _ _ _ (TateCohomology.δ hSA p) hisoA
  let DC : tateCohomology (Rep.res H.subtype (shiftUp C)) (p + q)
        ≅ tateCohomology (Rep.res H.subtype C) ((p + q) + 1) :=
    @asIso _ _ _ _ (TateCohomology.δ hSC (p + q)) hisoC
  -- First-slot ladder squares for the restricted pairings.
  have hf'_H := shiftUpPairingLeft_res_ladder_f A B C φ H
  have hf''_H := shiftUpPairingLeft_res_ladder_g A B C φ H
  -- First-slot `δ`-compatibility of `tateCup` over `↥H` for the restricted up-shift SESs.
  have hd := (tateCup_isTateCup (k := k) (G := ↥H)).delta_left hSAe hSCe
    (Rep.res H.subtype B) ((Rep.resFunctor H.subtype).map (indPairingLeft A B C φ))
    ((Rep.resFunctor H.subtype).map φ)
    ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) hf'_H hf''_H p q
  -- Restate `hd` in the goal's `Rep.res` spelling with `DA.hom`/`DC.hom` (defeq to
  -- the raw `TateCohomology.δ`); the trailing cast is now `Rep.res C` on both ends.
  have hd' :
      MonoidalCategory.tensorHom DA.hom
          (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
        tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
          ((Rep.resFunctor H.subtype).map φ) (p + 1) q
      = tateCup (Rep.res H.subtype (shiftUp A)) (Rep.res H.subtype B)
            (Rep.res H.subtype (shiftUp C))
            ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) p q
          ≫ DC.hom
            ≫ eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]) := hd
  -- Bridge facts: `stepIso`–`TateCohomology.δ` inversion for `A` (first slot) and `C` (output),
  -- restated over `DA.hom`/`DC.hom` (defeq).
  have hB1 := stepUp_hom_tateδ_id A H p
  have hB2 := tateδ_stepUp_hom_id C H (p + q) (p + 1 + q) (by ring)
    (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring])
    (by rw [show (p + 1 + q - 1 : ℤ) = p + q by ring])
  have hB2' :
      DC.hom
        ≫ eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring])
        ≫ ((tateShiftUpStepIso C H (p + 1 + q)).hom
            ≫ eqToHom (by rw [show (p + 1 + q - 1 : ℤ) = p + q by ring]))
      = 𝟙 (tateCohomology (Rep.res H.subtype (shiftUp C)) (p + q)) := hB2
  -- `(suA ⊗ 𝟙) ≫ (DA.hom ⊗ 𝟙) = 𝟙`.
  have hsuAδ :
      ((tateShiftUpStepIso A H (p + 1)).hom
            ≫ eqToHom (by rw [show (p + 1 - 1 : ℤ) = p by ring]))
          ≫ DA.hom
        = 𝟙 (tateCohomology (Rep.res H.subtype A) (p + 1)) := by
    rw [Category.assoc]; exact hB1
  have hinvA :
      MonoidalCategory.tensorHom
          ((tateShiftUpStepIso A H (p + 1)).hom
            ≫ eqToHom (by rw [show (p + 1 - 1 : ℤ) = p by ring]))
          (𝟙 (tateCohomology (Rep.res H.subtype B) q))
        ≫ MonoidalCategory.tensorHom DA.hom
            (𝟙 (tateCohomology (Rep.res H.subtype B) q))
      = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hsuAδ]
    simp
  exact tateCupTransport_inv hd' hinvA hB2'

-- blueprint.tex cup:res-cor-inf (i) (Tate range): first-slot δ-compat of L = tateCup ≫ tateConj
-- (shiftUp)
/-- **First-slot `δ`-compatibility of the left family `L = tateCup ≫ tateConj`**,
via the `shiftUp` sequence (blueprint `cup:res-cor-inf`(i), Tate range). The
`shiftUp` dual of `conjAgreesAt_L_delta_left`: for the first-slot up-shift
sequences `0 → A → Ind_G A → shiftUp A → 0` (restricted to `H`), the composite
`L X := tateCup (res X) (res B) (res ·) (res ·) · · ≫ tateConj` satisfies the
first-slot dimension-shift identity relating the `(p, q)` value on
`shiftUp A`/`shiftUp C` to the `(p+1, q)` value on `A`/`C`.

The connecting map is spelled as `tateShiftUpStepIso A H (p+1)` /
`tateShiftUpStepIso C H (p+1+q)` (both in the pure `Rep.res H.subtype (shiftUp ·)`
spelling, avoiding any `ShortComplex.map … .X₁` vs `Rep.res` isDefEq — the whnf
blowup that stalled Session 1).  Because `tateShiftUpStepIso A H n` lands in
degree `n - 1`, the first-slot connecting iso is degree-corrected on the left by
`eqToHom : Ĥ^{(p+1)-1}(res shiftUp A) = Ĥ^p(res shiftUp A)` so that its codomain
matches the `(p, q)` shifted cup.  Note this uses `tateShiftUpStepIso` (a
degree-lowering iso, `p+1 ⇝ p`), NOT the raw `TateCohomology.δ` of the restricted up-shift
SES (which would reintroduce the SES `.X₁`/`.X₃` spelling and the Session-1
whnf blowup).

Proof route (child `cup-8-3-2-2-4`): expand `L`, apply `tateCup`'s `IsTateCup`
`delta_left` over `↥H` (`tateCup_isTateCup`) to the *restricted* up-shift
sequences and restricted pairings, then slide the connecting iso past `tateConj`
with `tateConj_tateShiftUpStep_naturality` and the degree bookkeeping
`tateConj_eqToHom_naturality`. No cancellation — pure ladder computation. -/
theorem conjAgreesAt_L_delta_left_up (H : Subgroup G) [Finite ↥H] [H.Normal] (σ : G)
    (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    MonoidalCategory.tensorHom
        ((tateShiftUpStepIso A H (p + 1)).hom ≫
          eqToHom (by rw [show (p + 1 - 1 : ℤ) = p by ring]))
        (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
      (tateCup (Rep.res H.subtype (shiftUp A)) (Rep.res H.subtype B)
          (Rep.res H.subtype (shiftUp C))
          ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) p q ≫
        (tateConj (shiftUp C) H σ (p + q)).hom) =
      (tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
          ((Rep.resFunctor H.subtype).map φ) (p + 1) q ≫
        (tateConj C H σ (p + 1 + q)).hom) ≫
        (tateShiftUpStepIso C H (p + 1 + q)).hom ≫
          eqToHom (by rw [show (p + 1 + q - 1 : ℤ) = p + q by ring]) := by
  -- The cup-level identity is `tateCup_delta_left_up`; slide the output step iso past
  -- `tateConj` (naturality + degree bookkeeping).
  have hstar := tateCup_delta_left_up H A B C φ p q
  have hN :
      ((tateShiftUpStepIso C H (p + 1 + q)).hom
          ≫ eqToHom (show tateCohomology (Rep.res H.subtype (shiftUp C)) (p + 1 + q - 1)
                = tateCohomology (Rep.res H.subtype (shiftUp C)) (p + q)
              from by rw [show (p + 1 + q - 1 : ℤ) = p + q by ring]))
        ≫ (tateConj (shiftUp C) H σ (p + q)).hom
      = (tateConj C H σ (p + 1 + q)).hom
        ≫ ((tateShiftUpStepIso C H (p + 1 + q)).hom
          ≫ eqToHom (show tateCohomology (Rep.res H.subtype (shiftUp C)) (p + 1 + q - 1)
                = tateCohomology (Rep.res H.subtype (shiftUp C)) (p + q)
              from by rw [show (p + 1 + q - 1 : ℤ) = p + q by ring])) := by
    have hnat := TateCohomology.tateConj_tateShiftUpStep_naturality (A := C) (H := H) σ (p + 1 + q)
    have hcomm := TateCohomology.tateConj_eqToHom_naturality H σ
      (show TateCohomology.shiftUp C = TateCohomology.shiftUp C from rfl)
      (show (p + 1 + q - 1 : ℤ) = p + q from by ring)
      (show _root_.tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp C)) (p + 1 + q - 1)
          = _root_.tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp C)) (p + q)
        from by rw [show (p + 1 + q - 1 : ℤ) = p + q by ring])
    simp only [eqToIso.hom] at hcomm
    rw [Category.assoc, ← hcomm, ← Category.assoc, ← hnat, Category.assoc]
  -- Assemble: expand `L`, apply `(**)`, then slide via `(N)`.
  rw [← Category.assoc, hstar, Category.assoc, hN, ← Category.assoc]

-- blueprint.tex cup:res-cor-inf (i) (Tate range): first-slot δ-compat of R = (tateConj⊗tateConj) ≫
-- tateCup (shiftUp)
/-- **First-slot `δ`-compatibility of the right family
`R = (tateConj ⊗ tateConj) ≫ tateCup`**, via the `shiftUp` sequence (blueprint
`cup:res-cor-inf`(i), Tate range). The `shiftUp` dual of
`conjAgreesAt_R_delta_left`; same shape as `conjAgreesAt_L_delta_left_up`, but for
the composite `R X := (tateConj X · ⊗ tateConj B ·) ≫ tateCup (res X) (res B) (res ·) · ·`.

Proof route (child `cup-8-3-2-2-5`): slide the (degree-corrected) connecting iso
`tateShiftUpStepIso A H (p+1)` past the first `tateConj` factor with
`tateConj_tateShiftUpStep_naturality A H σ (p+1)` and the tensor interchange law,
then apply `tateCup`'s `delta_left` over `↥H` to the restricted up-shift
sequences and restricted pairings. Pure ladder computation. -/
theorem conjAgreesAt_R_delta_left_up (H : Subgroup G) [Finite ↥H] [H.Normal] (σ : G)
    (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℤ) :
    MonoidalCategory.tensorHom
        ((tateShiftUpStepIso A H (p + 1)).hom ≫
          eqToHom (by rw [show (p + 1 - 1 : ℤ) = p by ring]))
        (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
      (MonoidalCategory.tensorHom (tateConj (shiftUp A) H σ p).hom
            (tateConj B H σ q).hom ≫
        tateCup (Rep.res H.subtype (shiftUp A)) (Rep.res H.subtype B)
          (Rep.res H.subtype (shiftUp C))
          ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) p q) =
      (MonoidalCategory.tensorHom (tateConj A H σ (p + 1)).hom (tateConj B H σ q).hom ≫
        tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
          ((Rep.resFunctor H.subtype).map φ) (p + 1) q) ≫
        (tateShiftUpStepIso C H (p + 1 + q)).hom ≫
          eqToHom (by rw [show (p + 1 + q - 1 : ℤ) = p + q by ring]) := by
  -- Slide the step iso past the first `tateConj` factor (naturality + interchange), then apply
  -- the cup-level identity `tateCup_delta_left_up`.
  have e_a : tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp A)) (p + 1 - 1)
      = tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp A)) p := by
    rw [show (p + 1 - 1 : ℤ) = p by ring]
  have hconj_eq : eqToHom e_a ≫ (tateConj (TateCohomology.shiftUp A) H σ p).hom
      = (tateConj (TateCohomology.shiftUp A) H σ (p + 1 - 1)).hom ≫ eqToHom e_a :=
    (TateCohomology.tateConj_eqToHom_naturality H σ
      (rfl : TateCohomology.shiftUp A = TateCohomology.shiftUp A)
      (show (p + 1 - 1 : ℤ) = p by ring) e_a).symm
  have slide :
      MonoidalCategory.tensorHom
          ((TateCohomology.tateShiftUpStepIso A H (p + 1)).hom ≫ eqToHom e_a)
          (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
        MonoidalCategory.tensorHom (tateConj (TateCohomology.shiftUp A) H σ p).hom
          (tateConj B H σ q).hom
      = MonoidalCategory.tensorHom (tateConj A H σ (p + 1)).hom (tateConj B H σ q).hom ≫
        MonoidalCategory.tensorHom
          ((TateCohomology.tateShiftUpStepIso A H (p + 1)).hom ≫ eqToHom e_a)
          (𝟙 (tateCohomology (Rep.res H.subtype B) q)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    congr 1
    rw [Category.assoc, hconj_eq, ← Category.assoc,
      ← TateCohomology.tateConj_tateShiftUpStep_naturality, Category.assoc]
  rw [← Category.assoc, slide, Category.assoc, tateCup_delta_left_up H A B C φ p q,
    ← Category.assoc]

-- blueprint.tex cup:res-cor-inf (i) (Tate range) — first-slot dimension shift
/-- **First-slot dimension-shift step** of the Tate-range conjugation ring-map
identity: agreement at `(p + 1, q)` is equivalent to agreement at `(p, q)`.
Transports `ConjAgreesAt` across the first-slot whole-group dimension-shift
short exact sequences using `IsTateCup.delta_left` for `tateCup` together with
the δ-commutation of conjugation `tateConj_tateShiftUpStep_naturality` /
`tateConj_tateShiftDownStep_naturality`; the middle term `Ind_G(-)` is
Tate-acyclic (`isIso_tateδ_of_acyclic_middle`). Mirrors
`groupCohomology.isTateCup_step_left`.

The forward direction (`(p+1, q) ⇒ (p, q)`, `shiftDown`) is machine-checked here
from the two single-family δ-compatibility lemmas `conjAgreesAt_L_delta_left` /
`conjAgreesAt_R_delta_left`: apply the hypothesis at the shifted modules
`(shiftDown A, B, shiftDown C, shiftDownPairingLeft A B C φ)`, rewrite the shared
`L`-family value by that agreement, and cancel the (iso) restricted connecting map
`tateShiftDownStepIso C H (p+q)` together with the degree-correction `eqToHom`. The
backward direction (`(p, q) ⇒ (p+1, q)`) is the exact `shiftUp` dual, machine-checked
from the two `shiftUp` δ-compatibility lemmas `conjAgreesAt_L_delta_left_up` /
`conjAgreesAt_R_delta_left_up`: apply the hypothesis at
`(shiftUp A, B, shiftUp C, shiftUpPairingLeft A B C φ)`, rewrite the shared
`L`-family value by that agreement, and cancel the (iso) restricted connecting map
`tateShiftUpStepIso C H (p+1+q)` together with the degree-correction `eqToHom`. -/
theorem conjAgreesAt_step_left (H : Subgroup G) [Finite ↥H] [H.Normal] (σ : G) (p q : ℤ) :
    ConjAgreesAt (k := k) H σ (p + 1) q ↔ ConjAgreesAt (k := k) H σ p q := by
  constructor
  · -- Forward: agreement at `(p+1, q)` ⇒ agreement at `(p, q)`, via `shiftDown`.
    intro hyp A B C φ
    have hisoC : IsIso (tateShiftDownStepIso C H (p + q)).hom := inferInstance
    have hL := conjAgreesAt_L_delta_left H σ A B C φ p q
    have hR := conjAgreesAt_R_delta_left H σ A B C φ p q
    have hag := hyp (shiftDown A) B (shiftDown C) (shiftDownPairingLeft A B C φ)
    rw [hag] at hL
    have key := hL.symm.trans hR
    -- `key : L_orig ≫ (stepIso ≫ eqToHom) = R_orig ≫ (stepIso ≫ eqToHom)`; re-associate
    -- both sides to the left and cancel the trailing degree-correction `eqToHom` (an iso),
    -- then the restricted connecting iso `tateShiftDownStepIso C H (p+q)`.
    rw [← Category.assoc, ← Category.assoc, cancel_mono] at key
    exact (cancel_mono (tateShiftDownStepIso C H (p + q)).hom).mp key
  · -- Backward: agreement at `(p, q)` ⇒ agreement at `(p+1, q)`, via `shiftUp`.
    -- Exact `shiftUp` dual of the forward branch, using the `_up` helpers.
    intro hyp A B C φ
    have hisoC : IsIso (tateShiftUpStepIso C H (p + 1 + q)).hom := inferInstance
    have hL := conjAgreesAt_L_delta_left_up H σ A B C φ p q
    have hR := conjAgreesAt_R_delta_left_up H σ A B C φ p q
    have hag := hyp (shiftUp A) B (shiftUp C) (shiftUpPairingLeft A B C φ)
    rw [hag] at hL
    have key := hL.symm.trans hR
    -- `key : L_orig ≫ (stepIso ≫ eqToHom) = R_orig ≫ (stepIso ≫ eqToHom)`; re-associate
    -- both sides to the left and cancel the trailing degree-correction `eqToHom` (an iso),
    -- then the restricted connecting iso `tateShiftUpStepIso C H (p+1+q)`.
    rw [← Category.assoc, ← Category.assoc, cancel_mono] at key
    exact (cancel_mono (tateShiftUpStepIso C H (p + 1 + q)).hom).mp key

/-- **δ-naturality of `tateConj` under the second-slot down-shift SES**
(`TateCohomology.δ` form). For a normal `H ◁ G`, the Tate connecting map of the restricted
whole-group down-shift sequence `0 → shiftDown M → Ind_G M → M → 0` commutes with
the conjugation endomorphism. This is `TateCohomology.tateConj_tateShiftDownStep_naturality`
read as an equation of the raw connecting map `TateCohomology.δ` (definitionally the step
iso). -/
private lemma tateConj_tateδ_shiftDown (M : Rep k G) (H : Subgroup G) [Finite ↥H] [H.Normal]
    (σ : G) (n : ℤ) :
    TateCohomology.δ
          ((Rep.shortExact_res H.subtype).2
            (TateCohomology.shiftDownShortComplex_shortExact M)) n
        ≫ (tateConj (TateCohomology.shiftDown M) H σ (n + 1)).hom
      = (tateConj M H σ n).hom ≫
          TateCohomology.δ
            ((Rep.shortExact_res H.subtype).2
              (TateCohomology.shiftDownShortComplex_shortExact M)) n :=
  (TateCohomology.tateConj_tateShiftDownStep_naturality (A := M) (H := H) σ n).symm

/-- **δ-naturality of `tateConj` under the second-slot up-shift SES** (`TateCohomology.δ`
form). For a normal `H ◁ G`, the Tate connecting map of the restricted
whole-group up-shift sequence `0 → M → Ind_G M → shiftUp M → 0` commutes with the
conjugation endomorphism. Derived from
`TateCohomology.tateConj_tateShiftUpStep_naturality` by inverting the step iso
(`tateShiftUpStepIso` is the degree-corrected inverse of this `TateCohomology.δ`). -/
private lemma tateConj_tateδ_shiftUp (M : Rep k G) (H : Subgroup G) [Finite ↥H] [H.Normal]
    (σ : G) (q : ℤ) :
    TateCohomology.δ (TateCohomology.shiftUpShortComplex_res_shortExact M H) q
        ≫ (tateConj M H σ (q + 1)).hom
      = (tateConj (TateCohomology.shiftUp M) H σ q).hom ≫
          TateCohomology.δ (TateCohomology.shiftUpShortComplex_res_shortExact M H) q :=
  by
  -- The restricted up-shift SES `0 → M → Ind_G M → shiftUp M → 0`.
  have hSE := TateCohomology.shiftUpShortComplex_res_shortExact M H
  -- Its middle term `Res (Ind_G M)` is Tate-acyclic, so `TateCohomology.δ hSE` is iso in
  -- every degree (this is exactly the `IsIso` witness `tateShiftUpStepIso` pins).
  have hiso' : IsIso (TateCohomology.δ hSE (q + 1 - 1)) :=
    isIso_tateδ_of_acyclic_middle hSE
      (fun n => TateCohomology.isZero_tateCohomology_ind M H n) (q + 1 - 1)
  -- Package the connecting map at degree `q+1-1` as an explicit iso whose
  -- endpoints are spelled with `Rep.res` (definitionally the SES's `X₃`/`X₁`), so
  -- that `d.inv` and the `eqToHom`/`tateConj` transport all share one spelling and
  -- the rewrites below match syntactically (mirrors the ascription trick in
  -- `tateConj_tateShiftUpStep_naturality`).
  let d : _root_.tateCohomology (Rep.res H.subtype (TateCohomology.shiftUp M)) (q + 1 - 1)
        ≅ _root_.tateCohomology (Rep.res H.subtype M) (q + 1 - 1 + 1) :=
    @asIso _ _ _ _ (TateCohomology.δ hSE (q + 1 - 1)) hiso'
  -- Step-iso δ-naturality of `tateConj` at degree `q + 1`.
  have hnat := TateCohomology.tateConj_tateShiftUpStep_naturality (A := M) (H := H) σ (q + 1)
  -- The degree-correction equality `q + 1 = (q+1-1) + 1` on `Ĥ(Res M)`.
  have hpf : _root_.tateCohomology (Rep.res H.subtype M) (q + 1)
      = _root_.tateCohomology (Rep.res H.subtype M) (q + 1 - 1 + 1) := by
    rw [show q + 1 - 1 + 1 = q + 1 from by omega]
  -- The up-shift step iso is `eqToHom ≫ (TateCohomology.δ hSE (q+1-1))⁻¹` (degree corrected):
  -- its API lemma `tateShiftUpStepIso_hom_eq`, with `d.inv = (TateCohomology.δ hSE (q+1-1))⁻¹`.
  have hstep : (TateCohomology.tateShiftUpStepIso M H (q + 1)).hom
      = (eqToIso hpf).hom ≫ d.inv :=
    TateCohomology.tateShiftUpStepIso_hom_eq M H (q + 1) hSE hpf hiso'
  -- Transport bookkeeping: `tateConj` commutes with the degree `eqToHom`.
  have hcomm := TateCohomology.tateConj_eqToHom_naturality H σ (show M = M from rfl)
    (show q + 1 = q + 1 - 1 + 1 from by omega) hpf
  rw [hstep, ← Category.assoc, hcomm, Category.assoc, Category.assoc] at hnat
  -- Cancel the leading `eqToIso` iso to isolate the `d.inv`-form naturality.
  have key2 := (cancel_epi (eqToIso hpf).hom).1 hnat
  -- `key2 : conj(q+1-1+1) ≫ d.inv = d.inv ≫ conj_su(q+1-1)`; conjugate by `d.hom`
  -- to obtain the raw connecting-map (`d.hom = TateCohomology.δ hSE (q+1-1)`) form.
  have key : d.hom ≫ (tateConj M H σ (q + 1 - 1 + 1)).hom
      = (tateConj (TateCohomology.shiftUp M) H σ (q + 1 - 1)).hom ≫ d.hom :=
    calc d.hom ≫ (tateConj M H σ (q + 1 - 1 + 1)).hom
        = d.hom ≫ ((tateConj M H σ (q + 1 - 1 + 1)).hom ≫ d.inv) ≫ d.hom := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = d.hom ≫ (d.inv ≫ (tateConj (TateCohomology.shiftUp M) H σ (q + 1 - 1)).hom)
            ≫ d.hom := by rw [key2]
      _ = (tateConj (TateCohomology.shiftUp M) H σ (q + 1 - 1)).hom ≫ d.hom := by
          rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  -- `d.hom = TateCohomology.δ hSE (q+1-1)` (`asIso_hom`), then collapse the `q + 1 - 1 = q`
  -- degree bookkeeping.
  rw [asIso_hom] at key
  rw [show q + 1 - 1 = q from by omega] at key
  exact key

-- blueprint.tex cup:res-cor-inf (i) (Tate range) — second-slot backward transport algebra
/-- **Combine lemma for the backward (up-shift) second-slot step** of `ConjAgreesAt`
(technique 5 of `ELABORATION.md`).  Packages the pure `ModuleCat k` diagram chase
behind opaque arrows so the main theorem only *instantiates* it (no re-elaboration
of the `tateCup`/pairing terms, hence no universe-metavariable leakage), and the
single `ShortComplex.map`-projection defeq (`Res(A₁) ↔ SB.X₃`) is discharged once at
application time.  Reads: from the `delta_right` identity `hd`, the shifted
conjugation identity `hcs`, the two δ-naturality bridges `bB`/`bC`, the
degree-correction naturality `eC`, and `tB = 𝟙 ⊗ δB`, conjugation commutes with the
original cup. -/
private lemma conjAgreesAt_step_right_backward_aux
    {RA RB RC USB USC MC : ModuleCat k} {s : k}
    {cO : RA ⊗ RB ⟶ RC} {cS : RA ⊗ USB ⟶ USC}
    {δB : USB ⟶ RB} {δC : USC ⟶ MC} {eqC : MC ⟶ RC}
    {cC : RC ⟶ RC} {cC' : MC ⟶ MC} {cA : RA ⟶ RA} {cB1 : RB ⟶ RB}
    {cSB : USB ⟶ USB} {cSC : USC ⟶ USC} {tB : RA ⊗ USB ⟶ RA ⊗ RB}
    (hd : s • (cS ≫ δC ≫ eqC) = tB ≫ cO)
    (hcs : cS ≫ cSC = MonoidalCategory.tensorHom cA cSB ≫ cS)
    (bB : δB ≫ cB1 = cSB ≫ δB)
    (bC : δC ≫ cC' = cSC ≫ δC)
    (eC : cC' ≫ eqC = eqC ≫ cC)
    (htB : tB = MonoidalCategory.tensorHom (𝟙 RA) δB) (hiso : IsIso tB) :
    cO ≫ cC = MonoidalCategory.tensorHom cA cB1 ≫ cO := by
  -- An instance of the abstract transport: `L = cS ≫ cSC`, `R = (cA ⊗ cSB) ≫ cS`,
  -- `tD = tB` (epi), `tT = δC ≫ eqC`.
  have := hiso
  have hc : cSC ≫ δC ≫ eqC = (δC ≫ eqC) ≫ cC := by
    rw [← reassoc_of% bC, eC, Category.assoc]
  have hv : MonoidalCategory.tensorHom cA cSB ≫ tB = tB ≫ MonoidalCategory.tensorHom cA cB1 := by
    rw [htB, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, bB]
  exact tateCupTransport_up (tateCupTransport_comp hd hc) (tateCupTransport_pre hd hv) hcs

-- blueprint.tex cup:res-cor-inf (i) (Tate range) — second-slot dimension shift
/-- **Second-slot dimension-shift step** of the Tate-range conjugation ring-map
identity: agreement at `(p, q + 1)` is equivalent to agreement at `(p, q)`.
Transports `ConjAgreesAt` across the second-slot whole-group dimension-shift
short exact sequences using `IsTateCup.delta_right` for `tateCup` together with
the δ-commutation of conjugation; mirrors `groupCohomology.isTateCup_agree_right_step`. -/
theorem conjAgreesAt_step_right (H : Subgroup G) [Finite ↥H] [H.Normal] (σ : G) (p q : ℤ) :
    ConjAgreesAt (k := k) H σ p (q + 1) ↔ ConjAgreesAt (k := k) H σ p q := by
  -- Length (rule 7): necessary at this size. The general lemma is already extracted: the proof
  -- only instantiates the abstract transport (`tateCupTransport_*`); what remains per direction is
  -- building its inputs (the two short exact sequences, `delta_right` with its pairing arguments
  -- spelled out, and two naturality squares). Not circular: it uses only the neighbouring-bidegree
  -- hypothesis. The directions differ in their sequences (`shiftDown`/`shiftUp`) and in the
  -- cancelled map (mono `tT` vs. epi `tD`), so they are not merged.
  -- One instance of the abstract transport (`tateCupTransport_*`), entirely over `H`:
  -- `L = tateCup ≫ tateConj`, `R = (tateConj ⊗ tateConj) ≫ tateCup`, `tD = 𝟙 ⊗ δ`,
  -- `tT = δ ≫ eqToHom`; the inputs are `delta_right` over `H` and the `δ`-naturality of
  -- `tateConj` (`tateConj_tateδ_shiftDown`/`_shiftUp`, `tateConj_eqToHom_naturality`).
  have hss : ((-1 : k) ^ p.natAbs) * ((-1 : k) ^ p.natAbs) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hpq : ((p + q) + 1 : ℤ) = p + (q + 1) := by ring
  constructor
  · -- `(p, q+1) → (p, q)` via the restricted second-slot `shiftDown` sequences (`δ` mono).
    intro h A B C φ
    have hSB := (Rep.shortExact_res H.subtype).2 (shiftDownShortComplex_shortExact B)
    have hSC := (Rep.shortExact_res H.subtype).2 (shiftDownShortComplex_shortExact C)
    have hd := (tateCup_isTateCup (k := k) (G := ↥H)).delta_right (Rep.res H.subtype A)
      hSB hSC
      ((Rep.resFunctor H.subtype).map (indPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map (shiftDownPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map φ)
      (shiftDownSC_res_ladder_right_f A B C φ H)
      (shiftDownSC_res_ladder_right_g A B C φ H) p q
    have : IsIso (TateCohomology.δ hSC (p + q)) :=
      isIso_tateδ_of_acyclic_middle hSC (fun n => isZero_tateCohomology_ind C H n) (p + q)
    have hdeg : tateCohomology (Rep.res H.subtype (TateCohomology.shiftDown C)) ((p + q) + 1)
        = tateCohomology (Rep.res H.subtype (TateCohomology.shiftDown C)) (p + (q + 1)) := by
      rw [hpq]
    have hCδ : TateCohomology.δ hSC (p + q) ≫
          (tateConj (TateCohomology.shiftDown C) H σ ((p + q) + 1)).hom
        = (tateConj C H σ (p + q)).hom ≫ TateCohomology.δ hSC (p + q) :=
      tateConj_tateδ_shiftDown C H σ (p + q)
    have hBδ : TateCohomology.δ hSB q ≫ (tateConj (TateCohomology.shiftDown B) H σ (q + 1)).hom
        = (tateConj B H σ q).hom ≫ TateCohomology.δ hSB q :=
      tateConj_tateδ_shiftDown B H σ q
    have hc : (tateConj C H σ (p + q)).hom ≫ TateCohomology.δ hSC (p + q) ≫ eqToHom hdeg
        = (TateCohomology.δ hSC (p + q) ≫ eqToHom hdeg) ≫
          (tateConj (TateCohomology.shiftDown C) H σ (p + (q + 1))).hom := by
      have hnat : (tateConj (TateCohomology.shiftDown C) H σ ((p + q) + 1)).hom ≫ eqToHom hdeg
          = eqToHom hdeg ≫ (tateConj (TateCohomology.shiftDown C) H σ (p + (q + 1))).hom :=
        TateCohomology.tateConj_eqToHom_naturality H σ rfl hpq hdeg
      rw [← reassoc_of% hCδ, hnat, Category.assoc]
    have hv : tensorHom (tateConj A H σ p).hom (tateConj B H σ q).hom ≫
          tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p)) (TateCohomology.δ hSB q)
        = tensorHom (𝟙 (tateCohomology (Rep.res H.subtype A) p)) (TateCohomology.δ hSB q) ≫
          tensorHom (tateConj A H σ p).hom
            (tateConj (TateCohomology.shiftDown B) H σ (q + 1)).hom := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp, hBδ]
    exact tateCupTransport_down hss (tateCupTransport_comp hd hc) (tateCupTransport_pre hd hv)
      (h A (TateCohomology.shiftDown B) (TateCohomology.shiftDown C)
        (shiftDownPairingRight A B C φ))
  · intro h A B C φ
    have hSB := shiftUpShortComplex_res_shortExact B H
    have hSC := shiftUpShortComplex_res_shortExact C H
    have hd := (tateCup_isTateCup (k := k) (G := ↥H)).delta_right (Rep.res H.subtype A)
      hSB hSC
      ((Rep.resFunctor H.subtype).map (indPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map φ)
      ((Rep.resFunctor H.subtype).map (shiftUpPairingRight A B C φ))
      (shiftUpSC_res_ladder_right_f A B C φ H)
      (shiftUpSC_res_ladder_right_g A B C φ H) p q
    have hisoB : IsIso (TateCohomology.δ hSB q) :=
      isIso_tateδ_of_acyclic_middle hSB (fun n => isZero_tateCohomology_ind B H n) q
    have hcs := h A (TateCohomology.shiftUp B) (TateCohomology.shiftUp C)
      (shiftUpPairingRight A B C φ)
    -- Backward (up-shift) transport algebra (blueprint cup:res-cor-inf (i)):
    -- assemble the abstract combine lemma's hypotheses, then instantiate it.
    -- Degree bookkeeping `((p+q)+1) = p+(q+1)` on `Ĥ(Res C)`.
    have e : tateCohomology (Rep.res H.subtype C) ((p + q) + 1)
        = tateCohomology (Rep.res H.subtype C) (p + (q + 1)) := by
      rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring]
    -- `tateConj` commutes with the degree-correction `eqToHom`.
    have eC := TateCohomology.tateConj_eqToHom_naturality H σ (show C = C from rfl)
      (show ((p + q) + 1 : ℤ) = p + (q + 1) by ring) e
    -- Up-shift δ-naturality of `tateConj` for the two coefficient slots (cup-8-3-2-3-1),
    -- restated against the `have`-bound short exact sequences `hSB`/`hSC` (`ShortExact`
    -- is a `Prop`, so this restatement is proof-irrelevant defeq).
    have bB : TateCohomology.δ hSB q ≫ (tateConj B H σ (q + 1)).hom
        = (tateConj (TateCohomology.shiftUp B) H σ q).hom ≫ TateCohomology.δ hSB q :=
      tateConj_tateδ_shiftUp B H σ q
    have bC : TateCohomology.δ hSC (p + q) ≫ (tateConj C H σ ((p + q) + 1)).hom
        = (tateConj (TateCohomology.shiftUp C) H σ (p + q)).hom ≫ TateCohomology.δ hSC (p + q) :=
      tateConj_tateδ_shiftUp C H σ (p + q)
    -- `𝟙 ⊗ TateCohomology.δ hSB q` is an isomorphism (`Ind_G B` being Tate-acyclic), as in the
    -- uniqueness step `isTateCup_agree_right_step`.
    have htBiso : IsIso (MonoidalCategory.tensorHom
        (𝟙 (tateCohomology (Rep.res H.subtype A) p)) (TateCohomology.δ hSB q)) := by
      rw [MonoidalCategory.id_tensorHom]; infer_instance
    -- Instantiate the abstract combine lemma.  The objects/arrows are inferred from
    -- the already-elaborated hypotheses (no re-elaboration ⇒ no universe leakage);
    -- the sole `ShortComplex.map`-projection defeq `Res(A₁) ↔ SB.X₃`/`SC.X₃` is paid
    -- once here (`shiftUp`/`shiftUpShortComplex` are `implicit_reducible`, so the
    -- `.X₃` junctions collapse).
    exact conjAgreesAt_step_right_backward_aux hd hcs bB bC eC rfl htBiso

-- blueprint.tex cup:res-cor-inf (i) (Tate range) — double induction assembly
/-- **Every bidegree** satisfies the Tate-range conjugation ring-map identity,
assembled by double integer induction (`Int.induction_on`) from the `(0,0)` base
case (`conjAgreesAt_zero_zero`) and the two reversible dimension-shift steps
(`conjAgreesAt_step_left`, `conjAgreesAt_step_right`). Mirrors the assembly of
`groupCohomology.isTateCup_unique`. -/
theorem conjAgreesAt_all (H : Subgroup G) [Finite ↥H] [H.Normal] (σ : G) (p q : ℤ) :
    ConjAgreesAt (k := k) H σ p q := by
  have agree_p0 : ∀ p : ℤ, ConjAgreesAt (k := k) H σ p 0 := by
    intro p
    refine Int.induction_on p (conjAgreesAt_zero_zero H σ) ?_ ?_
    · intro n ih; exact (conjAgreesAt_step_left H σ (n : ℤ) 0).2 ih
    · intro n ih
      have hstep := (conjAgreesAt_step_left (k := k) H σ (-(n : ℤ) - 1) 0).1
      rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at hstep
      exact hstep ih
  refine Int.induction_on q (agree_p0 p) ?_ ?_
  · intro n ih; exact (conjAgreesAt_step_right H σ p (n : ℤ)).2 ih
  · intro n ih
    have hstep := (conjAgreesAt_step_right (k := k) H σ p (-(n : ℤ) - 1)).1
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at hstep
    exact hstep ih

-- blueprint.tex cup:res-cor-inf (i) (Tate range, all integer degrees; normal `H`)
/-- **Tate-range conjugation compatibility** (blueprint `cup:res-cor-inf`(i)). For
a **normal** subgroup `H ◁ G` of the finite group `G`, `σ ∈ G`, a pairing
`φ : A ⊗ B ⟶ C`, `α ∈ Ĥᵖ(H, Res A)` and `β ∈ Ĥᵍ(H, Res B)`, the conjugation
endomorphism `σ_*` (`TateCohomology.tateConj`) is a ring map for the cup product:
`σ_*(α ∪ β) = (σ_* α) ∪ (σ_* β)` in `Ĥᵖ⁺ᵍ(H, Res C)`, for **all** integer degrees
`p, q ∈ ℤ`. The cup is taken of the restricted pairing
`(Rep.resFunctor H.subtype).map φ`. (Normality is used only because the Tate
conjugation map is currently defined for normal `H`; see the module docstring.) -/
theorem tateCup_conj (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (H : Subgroup G)
    [Finite ↥H] [H.Normal] (σ : G) (p q : ℤ)
    (α : tateCohomology (Rep.res H.subtype A) p)
    (β : tateCohomology (Rep.res H.subtype B) q) :
    (tateConj C H σ (p + q)).hom.hom
        ((tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) p q).hom (α ⊗ₜ[k] β))
      = (tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
          ((Rep.resFunctor H.subtype).map φ) p q).hom
          ((tateConj A H σ p).hom.hom α ⊗ₜ[k] (tateConj B H σ q).hom.hom β) := by
  -- The morphism-level agreement at bidegree `(p, q)`, from the double
  -- dimension-shift induction, evaluated on the element `α ⊗ₜ β`.
  have hmor := conjAgreesAt_all (k := k) H σ p q A B C φ
  have h := congrArg (fun m => ModuleCat.Hom.hom m (α ⊗ₜ[k] β)) hmor
  simpa only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] using h

omit [Finite G] in
/-- The value of `TateCohomology.conjCoeffIso`'s forward map: the action of `σ` (its intended
unfolding point, `rfl`; `tateCup_conj_general` rewrites with it instead of unfolding the iso). -/
private lemma conjCoeffIso_hom_hom_apply (X : Rep k G) (H : Subgroup G) (σ : G) (v : X) :
    (TateCohomology.conjCoeffIso X H σ).hom.hom v = X.ρ σ v := rfl

/-- `tateConjGeneral` unfolded to the compatible-pair Tate isomorphism it is defined as (its
intended unfolding point, `rfl`; consumers rewrite with it instead of unfolding the definition). -/
private lemma tateConjGeneral_eq_compatiblePair (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    (σ : G) (n : ℤ) :
    tateConjGeneral A H σ n =
      tateCohomologyIsoOfCompatiblePair ((MulAut.conj σ).subgroupMap H).symm
        (TateCohomology.conjCoeffIso A H σ) n := rfl

-- blueprint.tex cup:res-cor-inf (i) (Tate range, all integer degrees; general `H`)
/-- **Tate-range conjugation compatibility, general subgroup** (blueprint
`cup:res-cor-inf`(i)). For an *arbitrary* subgroup `H ⊆ G` of the finite group
`G`, `σ ∈ G`, a pairing `φ : A ⊗ B ⟶ C`, `α ∈ Ĥᵖ(H, Res A)` and
`β ∈ Ĥᵍ(H, Res B)`, the general (non-normal) conjugation isomorphism
`σ_* : Ĥⁿ(H, Res ·) ≅ Ĥⁿ(σHσ⁻¹, Res ·)` (`TateCohomology.tateConjGeneral`) is a
ring map for the cup product:
`σ_*(α ∪_H β) = (σ_* α) ∪_{σHσ⁻¹} (σ_* β)` in `Ĥᵖ⁺ᵍ(σHσ⁻¹, Res C)`, for **all**
integer degrees `p, q ∈ ℤ`. The cup over `H` (resp. `σHσ⁻¹`) is taken of the
restricted pairing `(Rep.resFunctor H.subtype).map φ` (resp.
`(Rep.resFunctor (conjSubgroup H σ).subtype).map φ`). This is the faithful
general-subgroup form of (i); `tateCup_conj` above is its specialisation to
normal `H` (where `σHσ⁻¹ = H`). -/
theorem tateCup_conj_general (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (H : Subgroup G)
    [Finite ↥H] (σ : G) (p q : ℤ)
    (α : tateCohomology (Rep.res H.subtype A) p)
    (β : tateCohomology (Rep.res H.subtype B) q) :
    (tateConjGeneral C H σ (p + q)).hom.hom
        ((tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) p q).hom (α ⊗ₜ[k] β))
      = (tateCup (Rep.res (conjSubgroup H σ).subtype A)
          (Rep.res (conjSubgroup H σ).subtype B)
          (Rep.res (conjSubgroup H σ).subtype C)
          ((Rep.resFunctor (conjSubgroup H σ).subtype).map φ) p q).hom
          ((tateConjGeneral A H σ p).hom.hom α ⊗ₜ[k] (tateConjGeneral B H σ q).hom.hom β) := by
  -- Length (~50 lines, a fifth comments): necessary. One application of
  -- `tateCup_compatiblePair`, whose pairing hypothesis `hφ` lives on `res (A ⊗ B)` vs
  -- `res A ⊗ res B`, so its two sides are computed piecewise (seam-free, port-slab-12-finalize).
  -- Nothing to extract (single use); construction and strategy are the direct ones.
  -- The general Tate conjugation iso `tateConjGeneral · H σ n` is by definition the
  -- compatible-pair Tate isomorphism
  -- `tateCohomologyIsoOfCompatiblePair ((MulAut.conj σ).subgroupMap H).symm (conjCoeffIso · H σ)
  -- n`,
  -- so this is an instance of the group-relabeling cup naturality
  -- `tateCup_compatiblePair` for the group MulEquiv `σHσ⁻¹ ≃* H` and the coefficient
  -- isos `conjCoeffIso` — exactly the Tate analogue of how `cupH_conj` uses `cupH_map`.
  -- The pairing-compatibility hypothesis `hφ` is the `G`-equivariance of `φ` at `σ`
  -- (`Rep.hom_comm_apply φ σ`): both sides send `a ⊗ b` to
  -- `φ (A.ρ σ a ⊗ B.ρ σ b) = C.ρ σ (φ (a ⊗ b))`.
  have hφ : cupCoeff (TateCohomology.conjHom H σ) (Rep.res H.subtype A) (Rep.res H.subtype B)
        (Rep.res (conjSubgroup H σ).subtype A) (Rep.res (conjSubgroup H σ).subtype B)
        (TateCohomology.conjCoeffIso A H σ).hom (TateCohomology.conjCoeffIso B H σ).hom
        ≫ (Rep.resFunctor (conjSubgroup H σ).subtype).map φ
      = (Rep.resFunctor (TateCohomology.conjHom H σ)).map ((Rep.resFunctor H.subtype).map φ)
        ≫ (TateCohomology.conjCoeffIso C H σ).hom := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    -- `φ`-equivariance at `σ`: `φ ((A ⊗ B).ρ σ (a ⊗ b)) = C.ρ σ (φ (a ⊗ b))`.
    have key := Rep.hom_comm_apply φ σ (a ⊗ₜ[k] b)
    simp only [Rep.tensor_ρ] at key
    have hL := cupCoeff_hom_tmul (TateCohomology.conjHom H σ) (Rep.res H.subtype A)
      (Rep.res H.subtype B) (Rep.res (conjSubgroup H σ).subtype A)
      (Rep.res (conjSubgroup H σ).subtype B) (TateCohomology.conjCoeffIso A H σ).hom
      (TateCohomology.conjCoeffIso B H σ).hom a b
    simp only [Representation.IntertwiningMap.toLinearMap_apply] at hL
    rw [conjCoeffIso_hom_hom_apply, conjCoeffIso_hom_hom_apply] at hL
    have hR := conjCoeffIso_hom_hom_apply C H σ (φ.hom (a ⊗ₜ[k] b))
    exact (congrArg (fun v => ((Rep.resFunctor (conjSubgroup H σ).subtype).map φ).hom v) hL).trans
      (key.trans hR.symm)
  have hkey := tateCup_compatiblePair (k := k) ((MulAut.conj σ).subgroupMap H).symm
    (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
    (Rep.res (conjSubgroup H σ).subtype A) (Rep.res (conjSubgroup H σ).subtype B)
    (Rep.res (conjSubgroup H σ).subtype C)
    (TateCohomology.conjCoeffIso A H σ) (TateCohomology.conjCoeffIso B H σ)
    (TateCohomology.conjCoeffIso C H σ)
    ((Rep.resFunctor H.subtype).map φ) ((Rep.resFunctor (conjSubgroup H σ).subtype).map φ)
    hφ p q
  rw [hkey]
  -- `tateConjGeneral · H σ n` is definitionally `tateCohomologyIsoOfCompatiblePair … n`;
  -- unfolding it makes the conjugating isos match those produced by `hkey`, so the
  -- `inv`/`hom` pair cancels on the two input factors (`Iso.inv_hom_id_apply`).
  rw [tateConjGeneral_eq_compatiblePair, tateConjGeneral_eq_compatiblePair,
    tateConjGeneral_eq_compatiblePair, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.inv_hom_apply, ModuleCat.inv_hom_apply]

end groupCohomology
