/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.Tate
import CFT.Cup.TateGroupIso
import CFT.Cup.TransportApi
import CFT.Foundations.TateChangeOfGroup
import CFT.Foundations.TateResCorBridge
import CFT.ProfiniteCohomology.TateCohomologyZeroRes
import CFT.ProfiniteCohomology.TateCohomologyZeroCoind
import CFT.ProfiniteCohomology.DeflationH0Seam

/-!
# Tate-range functoriality of the cup product (`cup:res-cor-inf`, Tate range)

For a **finite** group `G`, the conjugation (i), restriction (iii) and
corestriction/projection-formula (iv) compatibilities of the cup product hold for
the **Tate** cup product `CFT.Cup.tateCup` (`cup:tate`) in **every** integer
degree — not just the ordinary range `p, q ≥ 0` scaffolded in
`CFT/Cup/Functorial.lean`. Inflation (ii) is *not* extended to the nonpositive
Tate range (there is no natural inflation map on Tate `Ĥ⁰`; see the remark under
`cup:res-cor-inf` in the blueprint), so it is deliberately absent here.

This module scaffolds those Tate-range statements against the change-of-group
Tate API of `CFT.Foundations` (`tateRes`, `tateCor`, `tateConj`), phrased
**elementwise** and in the exact shape consumed by
`CFT.TateNakayama.nakayamaPairing` / `nakayamaPairingRes`: a pairing
`φ : A ⊗ B ⟶ C`, with the cup over the subgroup `H` taken of the restricted
pairing `(Rep.resFunctor H.subtype).map φ`. Restriction of representations is
**strictly** monoidal on carriers (`Rep.res φ (A ⊗ B) = Rep.res φ A ⊗ Rep.res φ B`
definitionally), so `(resFunctor H.subtype).map φ` is literally a pairing
`res A ⊗ res B ⟶ res C` and no comparison isomorphism is needed. Proofs are
deferred to `cup-8-3`; nothing new is defined here.

## Main statements

* `CFT.Cup.tateCup_cor_proj` — blueprint `cup:res-cor-inf`(iv), Tate range: the
  projection formula `cor(α ∪_H res β) = (cor α) ∪_G β` for `tateCor`/`tateRes` in
  all integer degrees. This is the key consumer feeding `tate-nakayama-4-4-1`.
* `CFT.Cup.tateCup_res` — blueprint `cup:res-cor-inf`(iii), Tate range:
  `res(α ∪_G β) = (res α) ∪_H (res β)`.
* `CFT.Cup.tateCup_conj` — blueprint `cup:res-cor-inf`(i), Tate range:
  `σ_*(α ∪ β) = (σ_* α) ∪ (σ_* β)` via `tateConj`.

## Note on conjugation and normality

The Tate conjugation endomorphism available in `CFT.Foundations`
(`CFT.Foundations.tateConj`) is defined for a **normal** subgroup `H ◁ G`, where
`σHσ⁻¹ = H` so `σ_*` is an endomorphism of `Ĥⁿ(H, Res A)`. The blueprint states
(i) for a general subgroup with `σ_* : Ĥⁿ(H, A) → Ĥⁿ(σHσ⁻¹, A)`; a Tate analogue
of the non-normal change-of-group map `CFT.Foundations.conj` (landing in
`conjSubgroup H σ`) does not yet exist in the project. We therefore state the
Tate conjugation compatibility for normal `H`, reusing `tateConj`; this is the
case relevant to the Tate–Nakayama consumers. The general non-normal Tate
conjugation map is now available as `CFT.Foundations.tateConjGeneral` (the Tate
analogue of `CFT.Foundations.conj`, landing in `Ĥⁿ(conjSubgroup H σ, Res A)`), and
the corresponding general-subgroup statement of `cup:res-cor-inf`(i) is
`tateCup_conj_general` below (proved in `cup-8-4-1`).
-/

open CategoryTheory MonoidalCategory TensorProduct
open scoped groupCohomology

namespace CFT.Cup

-- Finite refactor (p15-finite-refactor-1-1-1, FACT-1): enumerations obtained from `[Finite _]`
-- via the proof-irrelevant `Fintype.ofFinite`.  The source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids; a named
-- `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and the
-- statements stay defeq-interchangeable with the `Fintype.ofFinite _` spelling of the neighbouring
-- modules (same idiom as `CFT/Triviality/FreeResolution.lean`).
noncomputable local instance instFintypeOfFiniteFunctorialTate (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

open CFT.Foundations

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-! ## Projection formula for corestriction (`cup:res-cor-inf`(iv), Tate range)

The proof is the **double dimension-shift induction** mirroring the ordinary-range
`CFT.Cup.cupH_cor_proj` (`CFT/Cup/Functorial.lean`) and the Tate-cup uniqueness
argument `CFT.Cup.isTateCup_unique` (`CFT/Cup/TateUniqueness.lean`). We record the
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
        ((CFT.ProfiniteCohomology.tateZeroπ A).hom a ⊗ₜ[k]
          (CFT.ProfiniteCohomology.tateZeroπ B).hom b)
      = (CFT.ProfiniteCohomology.tateZeroπ C).hom (invariantsBilin A B C phi a b) := by
  have hz : ∀ (X : Rep k G) (y : X.ρ.invariants),
      (CFT.ProfiniteCohomology.tateZeroπ X).hom y
        = (tateH0ToTateZero X).hom ((groupCohomology.H0Iso X).inv.hom y) := by
    intro X y
    have h := (CFT.ProfiniteCohomology.H0Iso_inv_comp_tateH0ToTateZero X).symm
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
set_option backward.isDefEq.respectTransparency false in
/-- Invariants-level Tate norm identity underlying the (0,0) base case of the
Tate-range projection formula. For `a` in `(Res A)^H` and `b` in `B^G`, the
coset-sum `N_{G/H} = corInvariants` satisfies `N_{G/H}(a b) = (N_{G/H} a) b`.
Tate analogue of the proved `CFT.Cup.corNorm_cup00`. -/
private theorem corInvariants_invariantsBilin (A B C : Rep k G) (phi : A ⊗ B ⟶ C)
    (H : Subgroup G) [Finite ↥H]
    (a : (Rep.res H.subtype A).ρ.invariants) (b : B.ρ.invariants) :
    CFT.Foundations.corInvariants C H
        (invariantsBilin (Rep.res H.subtype A) (Rep.res H.subtype B)
          (Rep.res H.subtype C) ((Rep.resFunctor H.subtype).map phi) a
          (CFT.ProfiniteCohomology.invariantsResSubgroupMap B H b))
      = invariantsBilin A B C phi (CFT.Foundations.corInvariants A H a) b := by
  classical
  let : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
  apply Subtype.ext
  have hcoe : ∀ (X : Rep k G) (x : (Rep.res H.subtype X).ρ.invariants),
      ((CFT.Foundations.corInvariants X H x : X.V))
        = ∑ q : Quotient (QuotientGroup.rightRel H), X.ρ (q.out)⁻¹ (x : X.V) := by
    intro X x
    exact CFT.Foundations.corInvariants_coe_apply' X H x
  have hvalL : ((invariantsBilin (Rep.res H.subtype A) (Rep.res H.subtype B)
        (Rep.res H.subtype C) ((Rep.resFunctor H.subtype).map phi) a
        (CFT.ProfiniteCohomology.invariantsResSubgroupMap B H b) : C.V))
      = phi.hom ((a : A.V) ⊗ₜ[k] (b : B.V)) :=
    (invariantsBilin_apply_coe _ _ _ _ a _).trans rfl
  rw [hcoe C _, hvalL]
  change (∑ q : Quotient (QuotientGroup.rightRel H),
        C.ρ (q.out)⁻¹ (phi.hom ((a : A.V) ⊗ₜ[k] (b : B.V))))
      = phi.hom ((CFT.Foundations.corInvariants A H a : A.V) ⊗ₜ[k] (b : B.V))
  rw [hcoe A a, TensorProduct.sum_tmul, map_sum]
  have hrho : ∀ g : G, (A ⊗ B).ρ g ((a : A.V) ⊗ₜ[k] (b : B.V))
      = A.ρ g (a : A.V) ⊗ₜ[k] B.ρ g (b : B.V) := by
    intro g
    rw [Rep.tensor_ρ]
    rfl
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [← Rep.hom_comm_apply phi (q.out)⁻¹, hrho (q.out)⁻¹,
    show B.ρ (q.out)⁻¹ (b : B.V) = (b : B.V) from b.2 _]

theorem tateCup_cor_proj_zero_zero : TateCorProjAt (k := k) (G := G) 0 0 := by
  intro A B C phi H _ α β
  obtain ⟨a, rfl⟩ := CFT.ProfiniteCohomology.tateZeroπ_surjective (Rep.res H.subtype A) α
  obtain ⟨b, rfl⟩ := CFT.ProfiniteCohomology.tateZeroπ_surjective B β
  have hres := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (CFT.ProfiniteCohomology.tateZeroπ_comp_tateRes B H)) b
  have hcorC := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (CFT.Foundations.tateZeroπ_comp_tateCor_zero C H))
    (invariantsBilin (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
      ((Rep.resFunctor H.subtype).map phi) a
      (CFT.ProfiniteCohomology.invariantsResSubgroupMap B H b))
  have hcorA := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (CFT.Foundations.tateZeroπ_comp_tateCor_zero A H)) a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hres hcorC hcorA
  change (CFT.Foundations.tateCor C H 0).hom
        ((tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map phi) 0 0).hom
          ((CFT.ProfiniteCohomology.tateZeroπ (Rep.res H.subtype A)).hom a ⊗ₜ[k]
            (CFT.Foundations.tateRes B H 0).hom ((CFT.ProfiniteCohomology.tateZeroπ B).hom b)))
      = (tateCup A B C phi 0 0).hom
          ((CFT.Foundations.tateCor A H 0).hom
              ((CFT.ProfiniteCohomology.tateZeroπ (Rep.res H.subtype A)).hom a)
            ⊗ₜ[k] (CFT.ProfiniteCohomology.tateZeroπ B).hom b)
  rw [hres, tateZeroPi_tateCup_zero_zero (Rep.res H.subtype A) (Rep.res H.subtype B)
      (Rep.res H.subtype C) ((Rep.resFunctor H.subtype).map phi) a
      (CFT.ProfiniteCohomology.invariantsResSubgroupMap B H b)]
  rw [hcorC, hcorA,
    tateZeroPi_tateCup_zero_zero A B C phi (CFT.Foundations.corInvariants A H a) b,
    corInvariants_invariantsBilin A B C phi H a b]

-- blueprint.tex cup:res-cor-inf (iv): first-slot dimension-shift step (Tate range)
/- **First-slot dimension-shift step.** Because the whole-group first-slot
dimension-shift short exact sequences have Tate-acyclic middle term `Ind_G(-)`,
the connecting map is an isomorphism in both directions, so agreement of the two
projection-formula families at bidegree `(p + 1, q)` is equivalent to agreement at
`(p, q)`, uniformly over all data. Uses `IsTateCup.delta_left` for `tateCup` and
the δ-commutation `CFT.Foundations.tateδ_comp_tateCor` / `tateRes_comp_tateδ`. -/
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
`CFT.Foundations.tateδ_comp_tateCor` (applied to `SA`), split the factors again,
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
  have hcor := congr($(Foundations.tateδ_comp_tateCor hSA H p) a)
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
`CFT.Foundations.tateδ_comp_tateCor` (applied to `SC`). Pure ladder computation. -/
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
  have F := congr($(CFT.Foundations.tateδ_comp_tateCor hSC H (p + q))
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
    MonoidalCategory.tensorHom (Foundations.shiftDownShortComplex A).f (𝟙 B)
        ≫ indPairingLeft A B C φ
      = shiftDownPairingLeft A B C φ ≫ (Foundations.shiftDownShortComplex C).f := by
  simpa [Foundations.shiftDownShortComplex, Foundations.shiftDown,
    MonoidalCategory.tensorHom_id] using (shiftDown_ladder_left_f A B C φ).symm

private lemma shiftDownSC_ladder_left_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    indPairingLeft A B C φ ≫ (Foundations.shiftDownShortComplex C).g
      = MonoidalCategory.tensorHom (Foundations.shiftDownShortComplex A).g (𝟙 B) ≫ φ := by
  simpa [Foundations.shiftDownShortComplex, Foundations.shiftDown,
    MonoidalCategory.tensorHom_id] using shiftDown_ladder_left_g A B C φ

private lemma shiftUpSC_ladder_left_f (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    MonoidalCategory.tensorHom (Foundations.shiftUpShortComplex A).f (𝟙 B)
        ≫ indPairingLeft A B C φ
      = φ ≫ (Foundations.shiftUpShortComplex C).f := by
  simpa [Foundations.shiftUpShortComplex, Foundations.shiftUp,
    MonoidalCategory.tensorHom_id] using shiftUp_ladder_left_f A B C φ

private lemma shiftUpSC_ladder_left_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    indPairingLeft A B C φ ≫ (Foundations.shiftUpShortComplex C).g
      = MonoidalCategory.tensorHom (Foundations.shiftUpShortComplex A).g (𝟙 B)
        ≫ shiftUpPairingLeft A B C φ := by
  simpa [Foundations.shiftUpShortComplex, Foundations.shiftUp,
    MonoidalCategory.tensorHom_id] using (shiftUp_ladder_left_g A B C φ).symm

private lemma shiftDownSC_ladder_right_f (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    MonoidalCategory.tensorHom (𝟙 A) (Foundations.shiftDownShortComplex B).f
        ≫ indPairingRight A B C φ
      = shiftDownPairingRight A B C φ ≫ (Foundations.shiftDownShortComplex C).f := by
  simpa [Foundations.shiftDownShortComplex, Foundations.shiftDown,
    MonoidalCategory.id_tensorHom] using (shiftDown_ladder_right_f A B C φ).symm

private lemma shiftDownSC_ladder_right_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    indPairingRight A B C φ ≫ (Foundations.shiftDownShortComplex C).g
      = MonoidalCategory.tensorHom (𝟙 A) (Foundations.shiftDownShortComplex B).g ≫ φ := by
  simpa [Foundations.shiftDownShortComplex, Foundations.shiftDown,
    MonoidalCategory.id_tensorHom] using shiftDown_ladder_right_g A B C φ

private lemma shiftUpSC_ladder_right_f (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    MonoidalCategory.tensorHom (𝟙 A) (Foundations.shiftUpShortComplex B).f
        ≫ indPairingRight A B C φ
      = φ ≫ (Foundations.shiftUpShortComplex C).f := by
  simpa [Foundations.shiftUpShortComplex, Foundations.shiftUp,
    MonoidalCategory.id_tensorHom] using shiftUp_ladder_right_f A B C φ

private lemma shiftUpSC_ladder_right_g (A B C : Rep k G) (φ : A ⊗ B ⟶ C) :
    indPairingRight A B C φ ≫ (Foundations.shiftUpShortComplex C).g
      = MonoidalCategory.tensorHom (𝟙 A) (Foundations.shiftUpShortComplex B).g
        ≫ shiftUpPairingRight A B C φ := by
  simpa [Foundations.shiftUpShortComplex, Foundations.shiftUp,
    MonoidalCategory.id_tensorHom] using (shiftUp_ladder_right_g A B C φ).symm

-- Drop-degree half `(p + 1, q) → (p, q)`: whole-group first-slot `shiftDown`
-- sequences (middle `Ind_G(-)` Tate-acyclic), `δ`-crossed via `IsTateCup.delta_left`
-- and `CFT.Foundations.tateδ_comp_tateCor` / `tateRes_comp_tateδ`; the `(p, q)`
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
  have hSA := Foundations.shiftDownShortComplex_shortExact A
  have hSC := Foundations.shiftDownShortComplex_shortExact C
  -- The whole-group connecting map of the target `shiftDown` SES is an iso
  -- (`Ind_G C` is `G`-Tate-acyclic), so `TateCohomology.δ hSC (p+q)` is a `Mono` to cancel.
  have hisoC : IsIso (TateCohomology.δ hSC (p + q)) :=
    isIso_tateδ_of_acyclic_middle hSC
      (fun n => Foundations.isZero_tateCohomology_ind_full C n) (p + q)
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
              (Rep.res H.subtype (Foundations.shiftDownShortComplex A).X₁) (p + 1)))
            (tateRes B H q) ≫
          tateCup (Rep.res H.subtype (Foundations.shiftDownShortComplex A).X₁)
              (Rep.res H.subtype B)
              (Rep.res H.subtype (Foundations.shiftDownShortComplex C).X₁)
              ((Rep.resFunctor H.subtype).map (shiftDownPairingLeft A B C φ)) (p + 1) q ≫
            tateCor (Foundations.shiftDownShortComplex C).X₁ H ((p + 1) + q))
        = (tensorHom (tateCor (Foundations.shiftDownShortComplex A).X₁ H (p + 1))
              (𝟙 (tateCohomology B q)) ≫
            tateCup (Foundations.shiftDownShortComplex A).X₁ B
              (Foundations.shiftDownShortComplex C).X₁ (shiftDownPairingLeft A B C φ)
              (p + 1) q) := by
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun a b => ?_
    -- Both sides are defeq to the elementwise projection identity on the shifted data.
    exact h (Foundations.shiftDown A) B (Foundations.shiftDown C)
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
-- `CFT.Cup.cupH_cor_proj_step_left` on the `shiftUp` sequences (middle `Ind_G(-)`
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

set_option backward.isDefEq.respectTransparency.types false in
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

/-- **δ-degree `eqToHom` naturality of Tate corestriction.** For `m = n`, the Tate
corestriction `tateCor A H` commutes with the degree-congruence `eqToHom` on the
source (`res A`) and target (`A`) Tate cohomology, since it is one map of a family
indexed by `ℤ`. This absorbs the `((p+q)+1 = p+(q+1))` bookkeeping produced by
`delta_right` when moving `tateCor` across the connecting map. -/
private lemma tateCor_eqToHom_apply (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    {m n : ℤ} (h : m = n)
    (y : tateCohomology (Rep.res H.subtype A) m) :
    (Foundations.tateCor A H n).hom
        ((eqToHom (by rw [h]) :
          tateCohomology (Rep.res H.subtype A) m ⟶ _).hom y)
      = (eqToHom (by rw [h]) : tateCohomology A m ⟶ _).hom
          ((Foundations.tateCor A H m).hom y) := by
  subst h; simp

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
    (hSC : (Foundations.shiftDownShortComplex C).ShortExact)
    (y : tateCohomology (Rep.res H.subtype C) n) :
    ((Foundations.tateCor (Foundations.shiftDown C) H (n + 1)).hom
        ((TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSC) n).hom y) :
        tateCohomology (Foundations.shiftDown C) (n + 1))
      = ((TateCohomology.δ hSC n).hom ((Foundations.tateCor C H n).hom y) :
        tateCohomology (Foundations.shiftDown C) (n + 1)) :=
  ConcreteCategory.congr_hom (Foundations.tateδ_comp_tateCor hSC H n) y

set_option backward.isDefEq.respectTransparency.types false in
-- blueprint.tex cup:res-cor-inf (iv): second-slot dimension-shift step, forward `mp`
/-- **Forward implication** of `tateCup_cor_proj_step_right`: `P(q+1) → P(q)` via
the second-slot `shiftDown` dimension-shift sequences. Extracted as its own lemma
(with the `shiftDownShortComplex` X₁/X₃-vs-`shiftDown`/`C` short-complex seam
factored out into `tateCor_comp_tateδ_shiftDown`, ELABORATION.md technique 1) so
that elaboration stays within the default heartbeat budget. -/
private lemma tateCup_cor_proj_step_right_mp (p q : ℤ)
    (hq : TateCorProjAt (k := k) (G := G) p (q + 1)) :
    TateCorProjAt (k := k) (G := G) p q := by
    -- Length (rule 7): necessary. One dimension-shift step instantiates
    -- `IsTateCup.delta_left`/`delta_right` over `G` and over `H`, moves the ladder squares through
    -- `Rep.resFunctor`, and cancels a connecting isomorphism; each piece feeds a different lemma.
    -- Already extracted: the ladder squares (`shiftDownSC_ladder_*`, `shiftUpSC_ladder_*`) and the
    -- `δ`-compatibility halves (`*_L_delta_left`, `*_R_delta_left`); what is left is this step's
    -- own bookkeeping. Strategy: the standard double dimension-shift induction (as
    -- `isTateCup_agree_right_step`); not circular, it only uses the neighbouring-bidegree
    -- hypothesis and lemmas proved above. Over 100 lines: the two directions mirror each other over
    -- `shiftDown`/`shiftUp` with different cancellations (`δ` an iso vs. its inverse); splitting
    -- them only moves the length. The remaining shared shape is an abstract `IsTateCup`-transport
    -- across a natural family of change-of-group maps, common to `AgreeRes`, `ConjAgreesAt` and
    -- `TateCorProjAt` (one instance is `conjAgreesAt_step_right_backward_aux`); stating it
    -- generally is a refactor of all three inductions, filed as task `port-cup-l28-1-1`.
    intro A B C φ H _ α β
    have hss : ((-1 : k) ^ p.natAbs) * ((-1 : k) ^ p.natAbs) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    -- Whole-group second-slot dimension-shift SESs and their `H`-restrictions.
    have hSB := Foundations.shiftDownShortComplex_shortExact B
    have hSC := Foundations.shiftDownShortComplex_shortExact C
    have hSBH := (Rep.shortExact_res H.subtype).2 hSB
    have hSCH := (Rep.shortExact_res H.subtype).2 hSC
    -- G-side ladder squares for `delta_right` (shiftDown pairing arrangement:
    -- `φ' = shiftDownPairingRight`, `φ'' = φ`).
    have hφ'G := shiftDownSC_ladder_right_f A B C φ
    have hφ''G := shiftDownSC_ladder_right_g A B C φ
    -- G-side `delta_right`.
    have hFd := (tateCup_isTateCup (k := k) (G := G)).delta_right A hSB hSC
      (indPairingRight A B C φ) (shiftDownPairingRight A B C φ) φ hφ'G hφ''G p q
    -- H-side ladder squares: apply `resFunctor` to the G squares.
    have hφ'H := congrArg (Rep.resFunctor H.subtype).map hφ'G
    simp only at hφ'H
    have hφ''H := congrArg (Rep.resFunctor H.subtype).map hφ''G
    simp only at hφ''H
    -- H-side `delta_right` over `↥H` for the restricted sequences.
    have hFdH := (tateCup_isTateCup (k := k) (G := ↥H)).delta_right
      (Rep.res H.subtype A) hSBH hSCH
      ((Rep.resFunctor H.subtype).map (indPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map (shiftDownPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map φ) hφ'H hφ''H p q
    -- The second-slot connecting map is an iso (`ind C` Tate-acyclic).
    have hisoC : IsIso (TateCohomology.δ hSC (p + q)) :=
      isIso_tateδ_of_acyclic_middle hSC
        (fun n => Foundations.isZero_tateCohomology_ind_full C n) (p + q)
    -- Abbreviations for the data.
    set cα := (Foundations.tateCor A H p).hom α with hcα
    set resβ := (Foundations.tateRes B H q).hom β with hresβ
    set δβ := (TateCohomology.δ hSB q).hom β with hδβ
    set resδβ := (Foundations.tateRes (Foundations.shiftDown B) H (q + 1)).hom δβ
      with hresδβ_def
    set M0 := (tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
        ((Rep.resFunctor H.subtype).map φ) p q).hom (α ⊗ₜ[k] resβ) with hM0
    set L := (Foundations.tateCor C H (p + q)).hom M0 with hL
    set R := (tateCup A B C φ p q).hom (cα ⊗ₜ[k] β) with hR
    -- `tateδ_H (res β) = res (δβ)`  (δ-naturality of `tateRes`).
    have hresδβ : (TateCohomology.δ hSBH q).hom resβ = resδβ := by
      have h := ConcreteCategory.congr_hom
        (Foundations.tateRes_comp_tateδ hSB H q) β
      simp only [ModuleCat.comp_apply] at h
      rw [hresβ, hresδβ_def, hδβ]
      exact h
    -- key H: evaluate `hFdH` at `α ⊗ resβ` (rewrite the clean res-form goal, then
    -- bridge to the restricted-form hypothesis `h` by defeq).
    have keyH : ((-1 : k) ^ p.natAbs) •
          (eqToHom (by rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring]) :
              tateCohomology (Rep.res H.subtype (Foundations.shiftDown C))
                ((p + q) + 1) ⟶ _).hom
            ((TateCohomology.δ hSCH (p + q)).hom M0)
          = (tateCup (Rep.res H.subtype A) (Rep.res H.subtype (Foundations.shiftDown B))
              (Rep.res H.subtype (Foundations.shiftDown C))
              ((Rep.resFunctor H.subtype).map (shiftDownPairingRight A B C φ)) p (q + 1)).hom
              (α ⊗ₜ[k] resδβ) := by
      have h := ConcreteCategory.congr_hom hFdH (α ⊗ₜ[k] resβ)
      simp only [ModuleCat.hom_smul, ModuleCat.comp_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at h
      rw [← hresδβ]
      exact h
    -- key G: evaluate `hFd` at `cα ⊗ β`.
    have keyG : ((-1 : k) ^ p.natAbs) •
          (eqToHom (by rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring]) :
              tateCohomology (Foundations.shiftDown C) ((p + q) + 1) ⟶ _).hom
            ((TateCohomology.δ hSC (p + q)).hom R)
          = (tateCup A (Foundations.shiftDown B) (Foundations.shiftDown C)
              (shiftDownPairingRight A B C φ) p (q + 1)).hom (cα ⊗ₜ[k] δβ) := by
      have h := ConcreteCategory.congr_hom hFd (cα ⊗ₜ[k] β)
      simp only [ModuleCat.hom_smul, ModuleCat.comp_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at h
      rw [hδβ]
      exact h
    -- `δ`-commutation of `tateCor`/`TateCohomology.δ` at `M0`, in the clean `shiftDown C`/`C`
    -- forms (the `congr_hom` result bridges the short-complex `X₁`/`X₃` seam by
    -- defeq).  Proven while `M0` is still a `let` so the seam check stays cheap.
    have hswap := tateCor_comp_tateδ_shiftDown C H (p + q) hSC M0
    -- The heavy cup values are now opaque: downstream `rw`s are purely syntactic.
    clear_value M0 L R
    -- key hq: the hypothesis at module `shiftDown B` (pairing `shiftDownPairingRight`).
    have keyHq := hq A (Foundations.shiftDown B) (Foundations.shiftDown C)
      (shiftDownPairingRight A B C φ) H α δβ
    rw [← hcα, ← hresδβ_def] at keyHq
    -- key L: transport `keyHq` back to bidegree `(p, q)` on `B, C`.
    have keyL : ((-1 : k) ^ p.natAbs) •
          (eqToHom (by rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring]) :
              tateCohomology (Foundations.shiftDown C) ((p + q) + 1) ⟶ _).hom
            ((TateCohomology.δ hSC (p + q)).hom L)
          = (tateCup A (Foundations.shiftDown B) (Foundations.shiftDown C)
              (shiftDownPairingRight A B C φ) p (q + 1)).hom (cα ⊗ₜ[k] δβ) := by
      rw [← keyH] at keyHq
      rw [map_smul, tateCor_eqToHom_apply (Foundations.shiftDown C) H
          (show ((p + q) + 1 : ℤ) = p + (q + 1) by ring)] at keyHq
      rw [hL, ← hswap]
      exact keyHq
    -- Assemble: `s • e (δ_C L) = s • e (δ_C R)`, then cancel `s`, the `eqToHom` and
    -- the (iso) connecting map `δ_C` in turn.
    have hcomb := keyL.trans keyG.symm
    have h2 := congrArg (fun t => ((-1 : k) ^ p.natAbs) • t) hcomb
    simp only [smul_smul, hss, one_smul] at h2
    have hobj : tateCohomology (Foundations.shiftDown C) ((p + q) + 1)
        = tateCohomology (Foundations.shiftDown C) (p + (q + 1)) :=
      congrArg (tateCohomology (Foundations.shiftDown C) : ℤ → ModuleCat.{u} k)
        (show ((p + q) + 1 : ℤ) = p + (q + 1) by ring)
    -- Cancel the degree `eqToHom` (an iso, hence mono).
    have hinjE : Function.Injective (eqToHom hobj).hom :=
      (ModuleCat.mono_iff_injective (eqToHom hobj)).1 inferInstance
    have h3 : (TateCohomology.δ hSC (p + q)).hom L = (TateCohomology.δ hSC (p + q)).hom R :=
      hinjE h2
    -- Cancel the connecting iso `δ_C` (mono via `hisoC`).
    have hinjδ : Function.Injective (TateCohomology.δ hSC (p + q)).hom :=
      fun x y hxy => by
        have := congrArg (inv (TateCohomology.δ hSC (p + q))).hom hxy
        simpa only [← ModuleCat.comp_apply, IsIso.hom_inv_id, ModuleCat.id_apply] using this
    exact hinjδ h3

set_option backward.isDefEq.respectTransparency.types false in
-- blueprint.tex cup:res-cor-inf (iv): second-slot dimension-shift step (Tate range)
/-- **Second-slot dimension-shift step.** As for the first slot, agreement at
bidegree `(p, q + 1)` is equivalent to agreement at `(p, q)`, via the whole-group
second-slot dimension-shift sequences (`IsTateCup.delta_right`) and the
δ-commutation of `tateCor` / `tateRes`. -/
theorem tateCup_cor_proj_step_right (p q : ℤ) :
    TateCorProjAt (k := k) (G := G) p (q + 1) ↔ TateCorProjAt (k := k) (G := G) p q := by
  -- Length (rule 7): necessary. One dimension-shift step instantiates
  -- `IsTateCup.delta_left`/`delta_right` over `G` and over `H`, moves the ladder squares through
  -- `Rep.resFunctor`, and cancels a connecting isomorphism; each piece feeds a different lemma.
  -- Already extracted: the ladder squares (`shiftDownSC_ladder_*`, `shiftUpSC_ladder_*`) and the
  -- `δ`-compatibility halves (`*_L_delta_left`, `*_R_delta_left`); what is left is this step's own
  -- bookkeeping. Strategy: the standard double dimension-shift induction (as
  -- `isTateCup_agree_right_step`); not circular, it only uses the neighbouring-bidegree hypothesis
  -- and lemmas proved above.
  constructor
  · exact tateCup_cor_proj_step_right_mp p q
  · -- backward: `P(q) → P(q+1)` via the second-slot `shiftUp` sequences.
    intro hq A B C φ H _ α β
    -- Whole-group second-slot dimension-shift SESs and their `H`-restrictions.
    have hSB := Foundations.shiftUpShortComplex_shortExact B
    have hSC := Foundations.shiftUpShortComplex_shortExact C
    have hSBH := (Rep.shortExact_res H.subtype).2 hSB
    have hSCH := (Rep.shortExact_res H.subtype).2 hSC
    -- G-side ladder squares for `delta_right` (shiftUp pairing arrangement).
    have hφ'G := shiftUpSC_ladder_right_f A B C φ
    have hφ''G := shiftUpSC_ladder_right_g A B C φ
    -- G-side `delta_right`.
    have hFd := (tateCup_isTateCup (k := k) (G := G)).delta_right A hSB hSC
      (indPairingRight A B C φ) φ (shiftUpPairingRight A B C φ) hφ'G hφ''G p q
    -- H-side ladder squares: apply `resFunctor` to the G squares.
    have hφ'H := congrArg (Rep.resFunctor H.subtype).map hφ'G
    simp only at hφ'H
    have hφ''H := congrArg (Rep.resFunctor H.subtype).map hφ''G
    simp only at hφ''H
    -- H-side `delta_right` over `↥H` for the restricted sequences.
    have hFdH := (tateCup_isTateCup (k := k) (G := ↥H)).delta_right
      (Rep.res H.subtype A) hSBH hSCH
      ((Rep.resFunctor H.subtype).map (indPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map φ)
      ((Rep.resFunctor H.subtype).map (shiftUpPairingRight A B C φ)) hφ'H hφ''H p q
    -- Write `β = TateCohomology.δ β'` (the middle `ind B` is Tate-acyclic, so `TateCohomology.δ`
    -- is iso).
    have hisoB : IsIso (TateCohomology.δ hSB q) :=
      isIso_tateδ_of_acyclic_middle hSB
        (fun n => Foundations.isZero_tateCohomology_ind_full B n) q
    obtain ⟨β', hβ'⟩ :=
      (ModuleCat.epi_iff_surjective (TateCohomology.δ hSB q)).1 inferInstance β
    -- Abbreviations for the shifted data.
    set cα := (Foundations.tateCor A H p).hom α with hcα
    set resβ' := (Foundations.tateRes (Foundations.shiftUp B) H q).hom β' with hresβ'
    set T := (tateCup (Rep.res H.subtype A) (Rep.res H.subtype (Foundations.shiftUp B))
        (Rep.res H.subtype (Foundations.shiftUp C))
        ((Rep.resFunctor H.subtype).map (shiftUpPairingRight A B C φ)) p q).hom
        (α ⊗ₜ[k] resβ') with hT
    -- `res β = tateδ_H (res β')`  (δ-naturality of `tateRes`).
    have hresβ : (Foundations.tateRes B H (q + 1)).hom β
        = (TateCohomology.δ hSBH q).hom resβ' := by
      have h := ConcreteCategory.congr_hom
        (Foundations.tateRes_comp_tateδ hSB H q) β'
      simp only [ModuleCat.comp_apply] at h
      rw [hresβ', ← hβ']
      exact h.symm
    -- key H: evaluate `hFdH` at `α ⊗ₜ resβ'`.
    have keyH : (tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) p (q + 1)).hom
            (α ⊗ₜ[k] (Foundations.tateRes B H (q + 1)).hom β)
          = ((-1 : k) ^ p.natAbs) •
              (eqToHom (by rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring]) :
                tateCohomology (Rep.res H.subtype C) ((p + q) + 1) ⟶ _).hom
                ((TateCohomology.δ hSCH (p + q)).hom T) := by
      have h := ConcreteCategory.congr_hom hFdH (α ⊗ₜ[k] resβ')
      simp only [ModuleCat.hom_smul, ModuleCat.comp_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at h ⊢
      rw [hresβ]
      exact h.symm
    -- key G: evaluate `hFd` at `cα ⊗ₜ β'`.
    have keyG : (tateCup A B C φ p (q + 1)).hom (cα ⊗ₜ[k] β)
          = ((-1 : k) ^ p.natAbs) •
              (eqToHom (by rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring]) :
                tateCohomology C ((p + q) + 1) ⟶ _).hom
                ((TateCohomology.δ hSC (p + q)).hom
                  ((tateCup A (Foundations.shiftUp B) (Foundations.shiftUp C)
                      (shiftUpPairingRight A B C φ) p q).hom (cα ⊗ₜ[k] β'))) := by
      have h := ConcreteCategory.congr_hom hFd (cα ⊗ₜ[k] β')
      simp only [ModuleCat.hom_smul, ModuleCat.comp_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at h ⊢
      rw [hβ'] at h
      exact h.symm
    -- key hq: the hypothesis at module `shiftUp B` rewrites the inner G-cup.
    have keyHq : (tateCup A (Foundations.shiftUp B) (Foundations.shiftUp C)
            (shiftUpPairingRight A B C φ) p q).hom (cα ⊗ₜ[k] β')
          = (Foundations.tateCor (Foundations.shiftUp C) H (p + q)).hom T := by
      have h := hq A (Foundations.shiftUp B) (Foundations.shiftUp C)
        (shiftUpPairingRight A B C φ) H α β'
      rw [hcα, hT, hresβ']
      exact h.symm
    -- Assemble.
    change (Foundations.tateCor C H (p + (q + 1))).hom
        ((tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) p (q + 1)).hom
          (α ⊗ₜ[k] (Foundations.tateRes B H (q + 1)).hom β))
        = (tateCup A B C φ p (q + 1)).hom (cα ⊗ₜ[k] β)
    rw [keyH, keyG, keyHq, map_smul]
    congr 1
    -- Remaining: `tateCor (eqToHom (tateδ_H T)) = eqToHom (TateCohomology.δ (tateCor T))`.
    have hδcor := ConcreteCategory.congr_hom
      (Foundations.tateδ_comp_tateCor hSC H (p + q)) T
    simp only [ModuleCat.comp_apply] at hδcor
    rw [tateCor_eqToHom_apply C H (show ((p + q) + 1 : ℤ) = p + (q + 1) by ring)]
    exact congrArg _ hδcor

-- blueprint.tex cup:res-cor-inf (iv): projection formula at every integer bidegree
/-- **Projection formula at every integer bidegree.** `TateCorProjAt p q` holds
for all `p, q : ℤ`, by double integer induction from the `(0, 0)` base case
(`tateCup_cor_proj_zero_zero`) using the first-slot step
(`tateCup_cor_proj_step_left`, to reach `(p, 0)`) and then the second-slot step
(`tateCup_cor_proj_step_right`, to reach `(p, q)`). This machine-checked induction
mirrors `CFT.Cup.isTateCup_unique`. -/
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
(`CFT.Foundations.tateCor`) satisfies `cor(α ∪_H res β) = (cor α) ∪_G β` in
`Ĥᵖ⁺ᵍ(G, C)`, for **all** integer degrees `p, q ∈ ℤ`. The cup over `H` is
`tateCup` of the restricted pairing `(Rep.resFunctor H.subtype).map φ`, landing in
`Ĥᵖ⁺ᵍ(H, Res C)`; `tateCor C H` carries it to `Ĥᵖ⁺ᵍ(G, C)`. This is the shape
consumed by `CFT.TateNakayama.tn_nakayama_tate_naturality`. -/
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
induction** that mirrors `CFT.Cup.isTateCup_unique` (`CFT/Cup/TateUniqueness.lean`).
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
(`CFT.Foundations.resInv`). This is the invariants-level restriction map through
which the `(0,0)` base case of `cup:res-cor-inf`(iii) is expressed. -/
-- blueprint.tex foundations:res (Def. 1.14) — degree-0 restriction on H⁰ as `Xᴳ ↪ Xᴴ`
noncomputable def resH0 (X : Rep k G) (H : Subgroup G) :
    groupCohomology.H0 X ⟶ groupCohomology.H0 (Rep.res H.subtype X) :=
  (groupCohomology.H0Iso X).hom ≫ ModuleCat.ofHom (CFT.Foundations.resInv X H) ≫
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
      = HomologicalComplex.homologyMap (CFT.Foundations.restrictedRes X H) 0
          ≫ (CFT.Foundations.restrictedTateComplexHomologyIso X H 0).hom := rfl
  -- Step 1: naturality of the tying surjection `tateH0ToTateZero` along `η`
  -- (`homologyMap (restrictedRes X H) 0 = homologyMap (tateComplex.map η) 0`, defeq).
  have h1 : HomologicalComplex.homologyMap (groupCohomology.cochainsMap (MonoidHom.id G) η) 0
        ≫ tateH0ToTateZero (Rep.coind H.subtype Y)
      = tateH0ToTateZero X
          ≫ HomologicalComplex.homologyMap (CFT.Foundations.restrictedRes X H) 0 :=
    CFT.Foundations.tateH0ToTateZero_naturality η
  -- Step 2: degree-0 coinduced-bridge compatibility of `tateH0ToTateZero`
  -- (`restrictedTateComplexHomologyIso X H 0 = tateCohomologyCoindIso Y 0`, defeq).
  have h2 : tateH0ToTateZero (Rep.coind H.subtype Y)
        ≫ (CFT.Foundations.restrictedTateComplexHomologyIso X H 0).hom
      = (groupCohomology.coindIso Y 0).hom ≫ tateH0ToTateZero Y :=
    CFT.Foundations.tateH0ToTateZero_comp_tateCohomologyCoindIso_zero (H := H) Y
  -- Step 3 (reconciliation): the unit realizes ordinary restriction on `H⁰`, and
  -- ordinary degree-0 restriction is `resH0`.
  have h3 := CFT.Foundations.unit_realizes_res X H 0
  have hres : resH0 X H = CFT.Foundations.res X H 0 := by
    dsimp only [resH0]
    rw [← Category.assoc, ← CFT.Foundations.res_zero_H0Iso X H, Category.assoc,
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
set_option backward.isDefEq.respectTransparency.types false in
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
        ModuleCat.ofHom (CFT.Foundations.resInv C H)
      = MonoidalCategory.tensorHom (ModuleCat.ofHom (CFT.Foundations.resInv A H))
            (ModuleCat.ofHom (CFT.Foundations.resInv B H)) ≫
          ModuleCat.ofHom (TensorProduct.lift (invariantsBilin (Rep.res H.subtype A)
            (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ))) := by
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun a b => ?_
    apply Subtype.ext
    rfl
  rw [invariantsCup, resH0, resH0, resH0, invariantsCup]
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
  have hepiA : Epi (CFT.Foundations.tateH0ToTateZero A) :=
    (CFT.Foundations.tateTyingExactRight A).2
  have hepiB : Epi (CFT.Foundations.tateH0ToTateZero B) :=
    (CFT.Foundations.tateTyingExactRight B).2
  have hepi : Epi (MonoidalCategory.tensorHom (CFT.Foundations.tateH0ToTateZero A)
      (CFT.Foundations.tateH0ToTateZero B)) := by
    rw [ModuleCat.epi_iff_surjective]
    have hsurj := TensorProduct.map_surjective
      ((ModuleCat.epi_iff_surjective _).1 hepiA)
      ((ModuleCat.epi_iff_surjective _).1 hepiB)
    simpa only [ModuleCat.hom_tensorHom] using hsurj
  refine (cancel_epi (MonoidalCategory.tensorHom (CFT.Foundations.tateH0ToTateZero A)
      (CFT.Foundations.tateH0ToTateZero B))).1 ?_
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
connecting map `TateCohomology.δ hSC` past `tateRes` with `CFT.Foundations.tateRes_comp_tateδ`.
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
  have hRes := CFT.Foundations.tateRes_comp_tateδ hSC H (p + q)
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
with `CFT.Foundations.tateRes_comp_tateδ`, then apply `tateCup`'s `delta_left`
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
`CFT.Foundations.tateRes_comp_tateδ`. This is the `tateRes` analogue of
`CFT.Cup.isTateCup_step_left`.

The transport skeleton is machine-checked here from the two single-family
δ-compatibility lemmas `agreeRes_L_delta_left` / `agreeRes_R_delta_left`: the
forward direction (`shiftDown`) cancels the restricted connecting *iso*
`TateCohomology.δ (restr hSC) (p+q)` (a mono; iso because the restricted middle term
`Res (Ind_G C)` is `H`-Tate-acyclic, `isZero_tateCohomology_ind`), and the
backward direction (`shiftUp`) cancels the whole-group first-slot connecting iso
`TateCohomology.δ hSA p ⊗ 𝟙` (an epi; iso because `Ind_G A` is `G`-Tate-acyclic,
`isZero_tateCohomology_ind_full`). Mirrors `CFT.Cup.isTateCup_step_left`. -/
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
    have hSA := Foundations.shiftDownShortComplex_shortExact A
    have hSC := Foundations.shiftDownShortComplex_shortExact C
    have hisoC : IsIso (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hSC) (p + q)) :=
      isIso_tateδ_of_acyclic_middle ((Rep.shortExact_res H.subtype).2 hSC)
        (fun n => Foundations.isZero_tateCohomology_ind C H n) (p + q)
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
    have hag := hagree (Foundations.shiftDownShortComplex A).X₁ B
      (Foundations.shiftDownShortComplex C).X₁ (shiftDownPairingLeft A B C φ)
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
    have hSA := Foundations.shiftUpShortComplex_shortExact A
    have hSC := Foundations.shiftUpShortComplex_shortExact C
    have hisoA : IsIso (TateCohomology.δ hSA p) :=
      isIso_tateδ_of_acyclic_middle hSA
        (fun n => Foundations.isZero_tateCohomology_ind_full A n) p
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
    have hag := hagree (Foundations.shiftUpShortComplex A).X₃ B
      (Foundations.shiftUpShortComplex C).X₃ (shiftUpPairingLeft A B C φ)
    rw [hag] at hL
    have key := hL.trans hR.symm
    rw [cancel_epi] at key
    exact key

/-- **`tateRes` slides past the Tate connecting map on a restricted sequence.**
The `eqToHom`-decorated form of `CFT.Foundations.tateRes_comp_tateδ` consumed by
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
  exact (CFT.Foundations.tateRes_comp_tateδ hS H n).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- **Second-slot dimension-shift step** of the restriction–cup agreement
(blueprint `cup:res-cor-inf`(iii), Tate range; `cup:tate` (iv) `delta_right`).
Agreement in bidegree `(p, q+1)` is equivalent to agreement in bidegree `(p, q)`,
via the whole-group second-slot dimension-shift sequences (restricted to `H`),
`IsTateCup.delta_right` for `tateCup` and `CFT.Foundations.tateRes_comp_tateδ`.
The `(-1)^p` sign of `delta_right` cancels between the two sides. This is the
`tateRes` analogue of `CFT.Cup.isTateCup_agree_right_step`. Proof deferred to
`cup-8-3-1-3`. -/
-- blueprint.tex cup:res-cor-inf (iii) (Tate range): second-slot dimension-shift step
theorem agreeRes_step_right (H : Subgroup G) [Finite ↥H] (p q : ℤ) :
    AgreeRes (k := k) H p (q + 1) ↔ AgreeRes (k := k) H p q := by
  -- Length (rule 7): necessary. One dimension-shift step instantiates
  -- `IsTateCup.delta_left`/`delta_right` over `G` and over `H`, moves the ladder squares through
  -- `Rep.resFunctor`, and cancels a connecting isomorphism; each piece feeds a different lemma.
  -- Already extracted: the ladder squares (`shiftDownSC_ladder_*`, `shiftUpSC_ladder_*`) and the
  -- `δ`-compatibility halves (`*_L_delta_left`, `*_R_delta_left`); what is left is this step's own
  -- bookkeeping. Strategy: the standard double dimension-shift induction (as
  -- `isTateCup_agree_right_step`); not circular, it only uses the neighbouring-bidegree hypothesis
  -- and lemmas proved above. Over 100 lines: the two directions mirror each other over
  -- `shiftDown`/`shiftUp` with different cancellations (`δ` an iso vs. its inverse); splitting them
  -- only moves the length. The remaining shared shape is an abstract `IsTateCup`-transport across a
  -- natural family of change-of-group maps, common to `AgreeRes`, `ConjAgreesAt` and
  -- `TateCorProjAt` (one instance is `conjAgreesAt_step_right_backward_aux`); stating it generally
  -- is a refactor of all three inductions, filed as task `port-cup-l28-1-1`.
  have hss : ((-1 : k) ^ p.natAbs) * ((-1 : k) ^ p.natAbs) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hpq : (p + q) + 1 = p + (q + 1) := by ring
  constructor
  · -- `(p, q+1) → (p, q)` via the second-slot `shiftDown` sequences.
    intro hq1 A B C φ
    have hSB := shiftDownShortComplex_shortExact B
    have hSC := shiftDownShortComplex_shortExact C
    have hSBH := (Rep.shortExact_res H.subtype).2 hSB
    have hSCH := (Rep.shortExact_res H.subtype).2 hSC
    have hf := shiftDownSC_ladder_right_f A B C φ
    have hg := shiftDownSC_ladder_right_g A B C φ
    have hfH := congrArg (Rep.resFunctor H.subtype).map hf
    have hgH := congrArg (Rep.resFunctor H.subtype).map hg
    have hGd := (tateCup_isTateCup (k := k) (G := G)).delta_right A hSB hSC
      (indPairingRight A B C φ) (shiftDownPairingRight A B C φ) φ hf hg p q
    have hHd := (tateCup_isTateCup (k := k) (G := ↥H)).delta_right (Rep.res H.subtype A)
      hSBH hSCH ((Rep.resFunctor H.subtype).map (indPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map (shiftDownPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map φ) hfH hgH p q
    have hisoC : IsIso (TateCohomology.δ hSCH (p + q)) :=
      isIso_tateδ_of_acyclic_middle hSCH
        (fun n => CFT.Foundations.isZero_tateCohomology_ind C H n) (p + q)
    set s : k := (-1 : k) ^ p.natAbs with hs
    set pref := MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
      (TateCohomology.δ hSB q) with hpref
    have hL2 : s • ((tateCup A B C φ p q ≫ tateRes C H (p + q)) ≫
          TateCohomology.δ hSCH (p + q) ≫
          tateDegCast (Rep.res H.subtype ((shiftDownShortComplex C).X₁)) hpq)
        = pref ≫ (tateCup A ((shiftDownShortComplex B).X₁) ((shiftDownShortComplex C).X₁)
            (shiftDownPairingRight A B C φ) p (q + 1)
          ≫ tateRes ((shiftDownShortComplex C).X₁) H (p + (q + 1))) := by
      rw [← Category.assoc pref, ← hGd, Linear.smul_comp]
      congr 1
      simp only [Category.assoc]
      rw [← tateDegCast_eq_eqToHom (shiftDownShortComplex C).X₁ hpq,
        tateRes_delta_slide hSC H hpq]
      rfl
    have hR2 : s • (((MonoidalCategory.tensorHom (tateRes A H p) (tateRes B H q)) ≫
          tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) p q) ≫
          TateCohomology.δ hSCH (p + q) ≫
          tateDegCast (Rep.res H.subtype ((shiftDownShortComplex C).X₁)) hpq)
        = pref ≫ (MonoidalCategory.tensorHom (tateRes A H p)
            (tateRes ((shiftDownShortComplex B).X₁) H (q + 1)) ≫
          tateCup (Rep.res H.subtype A) (Rep.res H.subtype ((shiftDownShortComplex B).X₁))
            (Rep.res H.subtype ((shiftDownShortComplex C).X₁))
            ((Rep.resFunctor H.subtype).map (shiftDownPairingRight A B C φ)) p (q + 1)) := by
      have hpp : MonoidalCategory.tensorHom (tateRes A H p) (tateRes B H q) ≫
            MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.res H.subtype A) p))
              (TateCohomology.δ hSBH q)
          = pref ≫ MonoidalCategory.tensorHom (tateRes A H p)
              (tateRes ((shiftDownShortComplex B).X₁) H (q + 1)) := by
        rw [hpref, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          Category.comp_id, Category.id_comp]
        -- `erw`, not `rw`: the lemma is stated at `(shiftDownShortComplex B).X₃`, the goal at `B`.
        erw [CFT.Foundations.tateRes_comp_tateδ hSB H q]
      rw [Category.assoc, ← Linear.comp_smul]
      -- `erw`, not `rw`: `hHd` is spelled at `((shiftDownShortComplex ·).map res).X₃` with
      -- `eqToHom`, the goal at `Rep.res H.subtype B` with `tateDegCast`; folding the casts and
      -- `simp only [ShortComplex.map_X₃]` still leaves `Rep.of (… ∘ H.subtype)` vs `Rep.res`.
      erw [hHd]
      have hbridge := congrArg (· ≫ tateCup (Rep.res H.subtype A)
          (Rep.res H.subtype ((shiftDownShortComplex B).X₁))
          (Rep.res H.subtype ((shiftDownShortComplex C).X₁))
          ((Rep.resFunctor H.subtype).map (shiftDownPairingRight A B C φ)) p (q + 1)) hpp
      simp only [Category.assoc] at hbridge ⊢
      exact hbridge
    have key := hq1 A ((shiftDownShortComplex B).X₁) ((shiftDownShortComplex C).X₁)
      (shiftDownPairingRight A B C φ)
    have hcore := hL2.trans ((congrArg (pref ≫ ·) key).trans hR2.symm)
    have hcore2 := congrArg (fun z => s • z) hcore
    simp only [smul_smul, hss, one_smul] at hcore2
    simp only [← Category.assoc] at hcore2
    -- Bridge the API cast back to `eqToHom` only for the final `cancel_mono`.
    simp only [tateDegCast_eq_eqToHom] at hcore2
    exact (cancel_mono (TateCohomology.δ hSCH (p + q))).1
      ((cancel_mono (eqToHom _)).1 hcore2)
  · -- `(p, q) → (p, q+1)` via the second-slot `shiftUp` sequences.
    intro hq A B C φ
    have hSB := shiftUpShortComplex_shortExact B
    have hSC := shiftUpShortComplex_shortExact C
    have hSBH := (Rep.shortExact_res H.subtype).2 hSB
    have hSCH := (Rep.shortExact_res H.subtype).2 hSC
    have hf := shiftUpSC_ladder_right_f A B C φ
    have hg := shiftUpSC_ladder_right_g A B C φ
    have hfH := congrArg (Rep.resFunctor H.subtype).map hf
    have hgH := congrArg (Rep.resFunctor H.subtype).map hg
    have hGd := (tateCup_isTateCup (k := k) (G := G)).delta_right A hSB hSC
      (indPairingRight A B C φ) φ (shiftUpPairingRight A B C φ) hf hg p q
    have hHd := (tateCup_isTateCup (k := k) (G := ↥H)).delta_right (Rep.res H.subtype A)
      hSBH hSCH ((Rep.resFunctor H.subtype).map (indPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map φ)
      ((Rep.resFunctor H.subtype).map (shiftUpPairingRight A B C φ)) hfH hgH p q
    -- The whole-group middle term `Ind_G(B)` is Tate-acyclic, so the second-slot
    -- connecting map is an isomorphism, hence `pref` is an epimorphism.
    have hisoB : IsIso (TateCohomology.δ hSB q) :=
      isIso_tateδ_of_acyclic_middle hSB
        (fun n => CFT.Foundations.isZero_tateCohomology_ind_full B n) q
    set s : k := (-1 : k) ^ p.natAbs with hs
    set pref := MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
      (TateCohomology.δ hSB q) with hpref
    have hisoPref : IsIso pref := by
      rw [hpref, MonoidalCategory.id_tensorHom]; infer_instance
    have hL2 : pref ≫ (tateCup A ((shiftUpShortComplex B).X₁) ((shiftUpShortComplex C).X₁) φ
            p (q + 1) ≫ tateRes ((shiftUpShortComplex C).X₁) H (p + (q + 1)))
        = s • ((tateCup A ((shiftUpShortComplex B).X₃) ((shiftUpShortComplex C).X₃)
            (shiftUpPairingRight A B C φ) p q ≫
            tateRes ((shiftUpShortComplex C).X₃) H (p + q)) ≫
          TateCohomology.δ hSCH (p + q) ≫
          tateDegCast (Rep.res H.subtype ((shiftUpShortComplex C).X₁)) hpq) := by
      rw [← Category.assoc pref, ← hGd, Linear.smul_comp]
      congr 1
      simp only [Category.assoc]
      rw [← tateDegCast_eq_eqToHom (shiftUpShortComplex C).X₁ hpq,
        tateRes_delta_slide hSC H hpq]
    have hpp : pref ≫ MonoidalCategory.tensorHom (tateRes A H p) (tateRes B H (q + 1))
        = MonoidalCategory.tensorHom (tateRes A H p)
            (tateRes ((shiftUpShortComplex B).X₃) H q) ≫
          MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (Rep.res H.subtype A) p))
            (TateCohomology.δ hSBH q) := by
      rw [hpref, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp]
      rw [CFT.Foundations.tateRes_comp_tateδ hSB H q]
      rfl
    have hR2 : s • ((MonoidalCategory.tensorHom (tateRes A H p)
            (tateRes ((shiftUpShortComplex B).X₃) H q) ≫
          tateCup (Rep.res H.subtype A) (Rep.res H.subtype ((shiftUpShortComplex B).X₃))
            (Rep.res H.subtype ((shiftUpShortComplex C).X₃))
            ((Rep.resFunctor H.subtype).map (shiftUpPairingRight A B C φ)) p q) ≫
          TateCohomology.δ hSCH (p + q) ≫
          tateDegCast (Rep.res H.subtype ((shiftUpShortComplex C).X₁)) hpq)
        = pref ≫ (MonoidalCategory.tensorHom (tateRes A H p) (tateRes B H (q + 1)) ≫
          tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) p (q + 1)) := by
      rw [Category.assoc, ← Linear.comp_smul]
      -- `erw`, not `rw`: `hHd` is spelled at `((shiftUpShortComplex ·).map res).X₃` with
      -- `eqToHom`, the goal at `Rep.res H.subtype (shiftUpShortComplex ·).X₃` with `tateDegCast`;
      -- folding the casts and `simp only [ShortComplex.map_X₃]` still leaves `Rep.of (… ∘ ·)`.
      erw [hHd]
      have hbridge := congrArg (· ≫ tateCup (Rep.res H.subtype A) (Rep.res H.subtype B)
          (Rep.res H.subtype C) ((Rep.resFunctor H.subtype).map φ) p (q + 1)) hpp
      simp only [Category.assoc] at hbridge ⊢
      exact hbridge.symm
    have key := hq A ((shiftUpShortComplex B).X₃) ((shiftUpShortComplex C).X₃)
      (shiftUpPairingRight A B C φ)
    have hmid := congrArg (fun t => s • (t ≫ TateCohomology.δ hSCH (p + q) ≫
        tateDegCast (Rep.res H.subtype ((shiftUpShortComplex C).X₁)) hpq)) key
    exact (cancel_epi pref).1 (hL2.trans (hmid.trans hR2))

/-- **Agreement in every bidegree** (blueprint `cup:res-cor-inf`(iii), Tate
range). The double integer induction mirroring `CFT.Cup.isTateCup_unique`:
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
`α ∈ Ĥᵖ(G, A)` and `β ∈ Ĥᵍ(G, B)`, restriction (`CFT.Foundations.tateRes`)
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
conjugation endomorphism `σ_*` (`CFT.Foundations.tateConj`) commutes with the
Tate cup product at bidegree `(p, q)`, as a morphism equation:
`(∪) ≫ σ_* = (σ_* ⊗ σ_*) ≫ (∪)`. This is the conjugation analogue of the
"agreement at a bidegree" predicate driving `CFT.Cup.isTateCup_unique`; `tateConj`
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
private instance epi_tateH0ToTateZero_tensor (A B : Rep k G) (H : Subgroup G) [Finite ↥H] :
    Epi (MonoidalCategory.tensorHom
      (tateH0ToTateZero (Rep.res H.subtype A)) (tateH0ToTateZero (Rep.res H.subtype B))) := by
  rw [ModuleCat.epi_iff_surjective]
  have hsurj := TensorProduct.map_surjective
    ((ModuleCat.epi_iff_surjective _).1 (Foundations.tateTyingExactRight (Rep.res H.subtype A)).2)
    ((ModuleCat.epi_iff_surjective _).1 (Foundations.tateTyingExactRight (Rep.res H.subtype B)).2)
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
          (CFT.Foundations.relabelH0 (MulAut.conjNormal σ).symm (Rep.res H.subtype X) z) := by
    rw [h0Conj, ModuleCat.comp_apply]
  rw [hz]
  -- Coefficient half, elementwise, through `H0Iso` (`map_H0Iso_hom_f`).
  have hmap := groupCohomology.map_H0Iso_hom_f_apply (f := MonoidHom.id ↥H)
    (φ := (conjNormalCoeff X H σ).hom)
    (CFT.Foundations.relabelH0 (MulAut.conjNormal σ).symm (Rep.res H.subtype X) z)
  simp only [groupCohomology.shortComplexH0_f] at hmap
  -- Bridge `.f` (= `ofHom subtype`) and `.1` by defeq, then reduce.
  refine hmap.trans ?_
  change (Rep.Hom.hom (conjNormalCoeff X H σ).hom).toLinearMap
        (((groupCohomology.H0Iso ((Rep.resFunctor (MulAut.conjNormal σ).symm.toMonoidHom).obj
            (Rep.res H.subtype X))).hom
          (CFT.Foundations.relabelH0 (MulAut.conjNormal σ).symm (Rep.res H.subtype X) z)).1)
      = X.ρ σ (((groupCohomology.H0Iso (Rep.res H.subtype X)).hom z).1 : X.V)
  -- Group-relabeling half preserves the underlying vector.
  rw [relabelH0_H0Iso_hom_coe (MulAut.conjNormal σ).symm (Rep.res H.subtype X) z]
  -- The coefficient linear map `(conjNormalCoeff …).hom` is `a ↦ σ·a = X.ρ σ`.
  simp only [conjNormalCoeff, Rep.mkIso_hom_hom, Representation.Equiv.mk]
  rfl

omit [Finite G] in
set_option backward.isDefEq.respectTransparency.types false in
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
    ModuleCat.MonoidalCategory.tensorHom_tmul, invariantsCup_apply, invariantsCup_apply]
  -- Compare the two `H⁰(H, Res C)` elements by their invariants representatives.
  have inj : Function.Injective
      ⇑(groupCohomology.H0Iso (Rep.res H.subtype C)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply inj
  apply Subtype.ext
  -- LHS: `h0Conj C` acts by `C.ρ σ`; RHS: cancel `.inv`, `h0Conj A/B` act by `ρ σ`.
  rw [h0Conj_H0Iso_hom_coe C H σ, CategoryTheory.Iso.inv_hom_id_apply,
    CategoryTheory.Iso.inv_hom_id_apply, invariantsBilin_coe, invariantsBilin_coe,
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
set_option backward.isDefEq.respectTransparency false in
/-- **Base case `(0,0)`** of the Tate-range conjugation ring-map identity
(`ConjAgreesAt … 0 0`). Both cups are the invariants pairing `invariantsCup`
(`IsTateCup.degree_zero` for `tateCup`), and `tateConj` at degree `0` is induced
by the `k`-linear action `ρ σ` on invariants, which is multiplicative for the
diagonal tensor action `(A ⊗ B).ρ σ (a ⊗ b) = (A.ρ σ a) ⊗ (B.ρ σ b)` — the
Tate analogue of the `rfl`-level coefficient argument in `CFT.Cup.cupH_conj`.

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
  have hSA : ((Foundations.shiftDownShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact :=
    (Rep.shortExact_res H.subtype).2
      (Foundations.shiftDownShortComplex_shortExact A)
  have hSC : ((Foundations.shiftDownShortComplex C).map (Rep.resFunctor H.subtype)).ShortExact :=
    (Rep.shortExact_res H.subtype).2
      (Foundations.shiftDownShortComplex_shortExact C)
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
  have he : tateCohomology (Rep.res H.subtype (Foundations.shiftDown C)) ((p + q) + 1)
      = tateCohomology (Rep.res H.subtype (Foundations.shiftDown C)) ((p + 1) + q) := by
    rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]
  -- Restate the `hom_ext`/`ext'` goal in nested `.hom` form (definitional).
  change (tateConj (Foundations.shiftDown C) H σ (p + 1 + q)).hom.hom
        ((tateCup (Rep.res H.subtype (Foundations.shiftDown A)) (Rep.res H.subtype B)
            (Rep.res H.subtype (Foundations.shiftDown C))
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
      = (tateConj (Foundations.shiftDown C) H σ ((p + q) + 1)).hom.hom
          ((tateShiftDownStepIso C H (p + q)).hom.hom w) := by
    have h := congr($(Foundations.tateConj_tateShiftDownStep_naturality C H σ (p + q)) w)
    simpa only [ModuleCat.comp_apply] using h
  -- Degree-correction `eqToHom` bookkeeping.
  have hbk : (eqToHom he).hom
        ((tateConj (Foundations.shiftDown C) H σ ((p + q) + 1)).hom.hom
          ((tateShiftDownStepIso C H (p + q)).hom.hom w))
      = (tateConj (Foundations.shiftDown C) H σ ((p + 1) + q)).hom.hom
          ((eqToHom he).hom ((tateShiftDownStepIso C H (p + q)).hom.hom w)) := by
    have h := congr($(Foundations.tateConj_eqToHom_naturality H σ
        (rfl : (Foundations.shiftDown C : Rep k G) = Foundations.shiftDown C)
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
      (((Foundations.shiftDownShortComplex A).map (Rep.resFunctor H.subtype))).ShortExact :=
    (Rep.shortExact_res H.subtype).2
      (Foundations.shiftDownShortComplex_shortExact A)
  have hSC :
      (((Foundations.shiftDownShortComplex C).map (Rep.resFunctor H.subtype))).ShortExact :=
    (Rep.shortExact_res H.subtype).2
      (Foundations.shiftDownShortComplex_shortExact C)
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
      ← Foundations.tateConj_tateShiftDownStep_naturality, Category.id_comp,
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

/-- Inverse form of the API lemma `Foundations.tateShiftUpStepIso_hom_eq`: the inverse of the
one-step positive shift is the restricted connecting map `TateCohomology.δ hSE (n - 1)` followed by
the degree correction. Derived from the `hom` lemma by cancellation, so consumers never unfold the
tactic-built `tateShiftUpStepIso`. -/
private lemma tateShiftUpStepIso_inv_eq (A : Rep k G) (H : Subgroup G) [Finite ↥H] (n : ℤ)
    (hSE : ((Foundations.shiftUpShortComplex A).map (Rep.resFunctor H.subtype)).ShortExact)
    (hpf : tateCohomology (Rep.res H.subtype A) n
      = tateCohomology (Rep.res H.subtype A) (n - 1 + 1)) :
    (tateShiftUpStepIso A H n).inv
      = (show tateCohomology (Rep.res H.subtype (Foundations.shiftUp A)) (n - 1)
            ⟶ tateCohomology (Rep.res H.subtype A) (n - 1 + 1) from
          TateCohomology.δ hSE (n - 1)) ≫ eqToHom hpf.symm := by
  have hiso : IsIso (TateCohomology.δ hSE (n - 1)) :=
    isIso_tateδ_of_acyclic_middle hSE
      (fun m => Foundations.isZero_tateCohomology_ind A H m) (n - 1)
  rw [← cancel_epi (tateShiftUpStepIso A H n).hom, Iso.hom_inv_id,
    Foundations.tateShiftUpStepIso_hom_eq A H n hSE hpf hiso]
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
        ≫ eqToHom (show tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) (m + 1 - 1)
              = tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) m
            from by rw [show (m + 1 - 1 : ℤ) = m from by ring])
        ≫ TateCohomology.δ (Foundations.shiftUpShortComplex_res_shortExact M H) m
      = 𝟙 (tateCohomology (Rep.res H.subtype M) (m + 1)) := by
  -- Length (rule 7): necessary. Pure degree-cast bookkeeping around the step isomorphism
  -- (`tateShiftUpStepIso`'s `eqToHom`s); the API lemma `tateShiftUpStepIso_hom_eq` is the general
  -- piece. Strategy direct, not circular.
  have hSE := Foundations.shiftUpShortComplex_res_shortExact M H
  have hiso : IsIso (TateCohomology.δ hSE (m + 1 - 1)) :=
    isIso_tateδ_of_acyclic_middle hSE
      (fun n => Foundations.isZero_tateCohomology_ind M H n) (m + 1 - 1)
  have hisoD : IsIso (TateCohomology.δ hSE m) :=
    isIso_tateδ_of_acyclic_middle hSE
      (fun n => Foundations.isZero_tateCohomology_ind M H n) m
  let d : tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) (m + 1 - 1)
        ≅ tateCohomology (Rep.res H.subtype M) (m + 1 - 1 + 1) :=
    @asIso _ _ _ _ (TateCohomology.δ hSE (m + 1 - 1)) hiso
  -- `D` is the same connecting map at degree `m`, ascribed to the clean `Rep.res`
  -- spelling; `D.hom = TateCohomology.δ hSE m` by defeq.  Laundering the raw `TateCohomology.δ` of
  -- the
  -- statement into `D.hom` (via `show`) keeps every subsequent tactic in the
  -- `Rep.res` spelling, dodging the `ShortComplex.map … .X₁` whnf blowup.
  let D : tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) m
        ≅ tateCohomology (Rep.res H.subtype M) (m + 1) :=
    @asIso _ _ _ _ (TateCohomology.δ hSE m) hisoD
  have hpf : tateCohomology (Rep.res H.subtype M) (m + 1)
      = tateCohomology (Rep.res H.subtype M) (m + 1 - 1 + 1) := by
    rw [show m + 1 - 1 + 1 = m + 1 from by ring]
  have hstep : (tateShiftUpStepIso M H (m + 1)).hom = eqToHom hpf ≫ d.inv := by
    rw [Foundations.tateShiftUpStepIso_hom_eq M H (m + 1) hSE hpf hiso, eqToIso.hom]
  -- Degree cast for the connecting map (`d.hom`/`D.hom` form); the S.X-spelled
  -- library lemma `tateδ_eqToHom` is transferred to this `Rep.res` type by defeq.
  have hcast :
      eqToHom (show tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) (m + 1 - 1)
              = tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) m
            from by rw [show (m + 1 - 1 : ℤ) = m from by ring])
          ≫ D.hom
        = d.hom
          ≫ eqToHom (show tateCohomology (Rep.res H.subtype M) (m + 1 - 1 + 1)
                = tateCohomology (Rep.res H.subtype M) (m + 1)
              from by rw [show m + 1 - 1 + 1 = m + 1 from by ring]) :=
    tateδ_eqToHom hSE (show (m + 1 - 1 : ℤ) = m from by ring)
  change (tateShiftUpStepIso M H (m + 1)).hom
        ≫ eqToHom (show tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) (m + 1 - 1)
              = tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) m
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
    (e2 : tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) (n - 1)
        = tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) m) :
    TateCohomology.δ (Foundations.shiftUpShortComplex_res_shortExact M H) m
        ≫ eqToHom e ≫ (tateShiftUpStepIso M H n).hom ≫ eqToHom e2
      = 𝟙 (tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) m) := by
  subst hn
  have hSE := Foundations.shiftUpShortComplex_res_shortExact M H
  have hiso : IsIso (TateCohomology.δ hSE (m + 1 - 1)) :=
    isIso_tateδ_of_acyclic_middle hSE
      (fun k => Foundations.isZero_tateCohomology_ind M H k) (m + 1 - 1)
  have hisoD : IsIso (TateCohomology.δ hSE m) :=
    isIso_tateδ_of_acyclic_middle hSE
      (fun k => Foundations.isZero_tateCohomology_ind M H k) m
  let d : tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) (m + 1 - 1)
        ≅ tateCohomology (Rep.res H.subtype M) (m + 1 - 1 + 1) :=
    @asIso _ _ _ _ (TateCohomology.δ hSE (m + 1 - 1)) hiso
  -- `D` = same map at degree `m`, clean `Rep.res` spelling; laundering `TateCohomology.δ hSE m`
  -- into `D.hom` (via `show`) keeps the manipulation in the `Rep.res` spelling.
  let D : tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) m
        ≅ tateCohomology (Rep.res H.subtype M) (m + 1) :=
    @asIso _ _ _ _ (TateCohomology.δ hSE m) hisoD
  have hpf : tateCohomology (Rep.res H.subtype M) (m + 1)
      = tateCohomology (Rep.res H.subtype M) (m + 1 - 1 + 1) := by
    rw [show m + 1 - 1 + 1 = m + 1 from by ring]
  have hstep : (tateShiftUpStepIso M H (m + 1)).hom = eqToHom hpf ≫ d.inv := by
    rw [Foundations.tateShiftUpStepIso_hom_eq M H (m + 1) hSE hpf hiso, eqToIso.hom]
  -- Degree cast, `D.hom`/`d.hom`-form (as in `stepUp_hom_tateδ_id`).
  have hcast2 :
      D.hom ≫ eqToHom hpf
        = eqToHom (show tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) m
              = tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) (m + 1 - 1)
            from by rw [show (m + 1 - 1 : ℤ) = m from by ring])
          ≫ d.hom :=
    (tateδ_eqToHom hSE (show (m : ℤ) = m + 1 - 1 from by ring)).symm
  change D.hom ≫ eqToHom e ≫ (tateShiftUpStepIso M H (m + 1)).hom ≫ eqToHom e2
      = 𝟙 (tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) m)
  rw [hstep]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  rw [← Category.assoc, hcast2, Category.assoc, Iso.hom_inv_id_assoc]
  simp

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
  -- Length (rule 7): necessary. A `δ`-compatibility half: it evaluates `IsTateCup.delta_left` over
  -- `H` on the restricted short exact sequences and slides the change-of-group map across `δ`
  -- (`tateRes_comp_tateδ`/`tateδ_comp_tateCor`/`tateConj` naturality), with the degree `eqToHom`
  -- bookkeeping; the ladder squares are already extracted. Strategy direct, not circular. Over 100
  -- lines: the `shiftUp` dual threads the inverse step isomorphism through the `δ` slide, which
  -- costs the extra `eqToHom` restatements. The remaining shared shape is an abstract
  -- `IsTateCup`-transport across a natural family of change-of-group maps, common to `AgreeRes`,
  -- `ConjAgreesAt` and `TateCorProjAt` (one instance is `conjAgreesAt_step_right_backward_aux`);
  -- stating it generally is a refactor of all three inductions, filed as task `port-cup-l28-1-1`.
  -- Restricted up-shift SESs over `↥H` (the exact spelling behind `tateShiftUpStepIso`).
  have hSAe := (Rep.shortExact_res H.subtype).2 (shiftUpShortComplex_shortExact A)
  have hSCe := (Rep.shortExact_res H.subtype).2 (shiftUpShortComplex_shortExact C)
  -- The step-iso's own SES proofs, and the connecting maps packaged as `Rep.res`-clean
  -- isos `DA`/`DC` (defeq to the raw `TateCohomology.δ`).  Laundering `delta_left`'s output
  -- through `DA`/`DC` keeps every step in the `Rep.res` spelling and dodges the
  -- `ShortComplex.map … .X₁` whnf blowup that the raw `TateCohomology.δ` codomain would force.
  have hSA := Foundations.shiftUpShortComplex_res_shortExact A H
  have hSC := Foundations.shiftUpShortComplex_res_shortExact C H
  have hisoA : IsIso (TateCohomology.δ hSA p) :=
    isIso_tateδ_of_acyclic_middle hSA (fun n => Foundations.isZero_tateCohomology_ind A H n) p
  have hisoC : IsIso (TateCohomology.δ hSC (p + q)) :=
    isIso_tateδ_of_acyclic_middle hSC (fun n => Foundations.isZero_tateCohomology_ind C H n) (p + q)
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
  -- `(*)`: rewrite `cupA` through the first-slot connecting iso.
  have hcupA :
      tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
          ((Rep.resFunctor H.subtype).map φ) (p + 1) q
      = MonoidalCategory.tensorHom
            ((tateShiftUpStepIso A H (p + 1)).hom
              ≫ eqToHom (by rw [show (p + 1 - 1 : ℤ) = p by ring]))
            (𝟙 (tateCohomology (Rep.res H.subtype B) q))
        ≫ (tateCup (Rep.res H.subtype (shiftUp A)) (Rep.res H.subtype B)
              (Rep.res H.subtype (shiftUp C))
              ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) p q
            ≫ DC.hom
              ≫ eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring])) := by
    rw [← hd', ← Category.assoc, hinvA, Category.id_comp]
  -- The cup-level first-slot `δ`-compat identity `(**)`.
  have hstar :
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
    rw [hcupA]
    simp only [Category.assoc]
    rw [hB2']
    simp
  -- Slide the output connecting iso past `tateConj` (naturality + degree bookkeeping).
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
    have hnat := Foundations.tateConj_tateShiftUpStep_naturality (A := C) (H := H) σ (p + 1 + q)
    have hcomm := Foundations.tateConj_eqToHom_naturality H σ
      (show Foundations.shiftUp C = Foundations.shiftUp C from rfl)
      (show (p + 1 + q - 1 : ℤ) = p + q from by ring)
      (show _root_.tateCohomology (Rep.res H.subtype (Foundations.shiftUp C)) (p + 1 + q - 1)
          = _root_.tateCohomology (Rep.res H.subtype (Foundations.shiftUp C)) (p + q)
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
  -- Length (rule 7): necessary. A `δ`-compatibility half: it evaluates `IsTateCup.delta_left` over
  -- `H` on the restricted short exact sequences and slides the change-of-group map across `δ`
  -- (`tateRes_comp_tateδ`/`tateδ_comp_tateCor`/`tateConj` naturality), with the degree `eqToHom`
  -- bookkeeping; the ladder squares are already extracted. Strategy direct, not circular. Over 100
  -- lines: the `shiftUp` dual threads the inverse step isomorphism through the `δ` slide, which
  -- costs the extra `eqToHom` restatements. The remaining shared shape is an abstract
  -- `IsTateCup`-transport across a natural family of change-of-group maps, common to `AgreeRes`,
  -- `ConjAgreesAt` and `TateCorProjAt` (one instance is `conjAgreesAt_step_right_backward_aux`);
  -- stating it generally is a refactor of all three inductions, filed as task `port-cup-l28-1-1`.
  -- The `H`-restricted first-slot up-shift SESs `0 → A → Ind_G A → shiftUp A → 0`
  -- (the exact spelling underlying `tateShiftUpStepIso`).
  have hSA :
      (((Foundations.shiftUpShortComplex A).map (Rep.resFunctor H.subtype))).ShortExact :=
    Foundations.shiftUpShortComplex_res_shortExact A H
  have hSC :
      (((Foundations.shiftUpShortComplex C).map (Rep.resFunctor H.subtype))).ShortExact :=
    Foundations.shiftUpShortComplex_res_shortExact C H
  -- Whole-group first-slot ladder squares (as in `isTateCup_step_left`).
  have hφ'G := shiftUpSC_ladder_left_f A B C φ
  have hφ''G := shiftUpSC_ladder_left_g A B C φ
  -- Transport the ladder squares to the `H`-restricted sequences via `resFunctor`.
  have hφ'H := congrArg (Rep.resFunctor H.subtype).map hφ'G
  have hφ''H := congrArg (Rep.resFunctor H.subtype).map hφ''G
  -- First-slot `δ`-compatibility of `tateCup` over `↥H` for the restricted sequences.
  -- Here `SA.X₁ = res A`, `SA.X₃ = res (shiftUp A)` (and likewise for `C`), so the
  -- connecting map `TateCohomology.δ hSA p : Ĥᵖ(res shiftUp A) → Ĥᵖ⁺¹(res A)` is the *inverse*
  -- direction of `tateShiftUpStepIso A H (p+1)` (degree corrected).
  have hd := (tateCup_isTateCup (k := k) (G := ↥H)).delta_left hSA hSC
    (Rep.res H.subtype B)
    ((Rep.resFunctor H.subtype).map (indPairingLeft A B C φ))
    ((Rep.resFunctor H.subtype).map φ)
    ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) hφ'H hφ''H p q
  -- Degree-transport of the connecting maps `TateCohomology.δ hSA`/`TateCohomology.δ hSC` along an
  -- equality of degrees (stated over the fixed `ShortExact` witnesses so the `rw`
  -- patterns match syntactically).
  have transδA : ∀ {a b : ℤ} (_hab : a = b),
      TateCohomology.δ hSA a
        = eqToHom (by rw [_hab]) ≫ TateCohomology.δ hSA b ≫ eqToHom (by rw [_hab]) := by
    intro a b hab; subst hab; simp
  have transδC : ∀ {a b : ℤ} (_hab : a = b),
      TateCohomology.δ hSC a
        = eqToHom (by rw [_hab]) ≫ TateCohomology.δ hSC b ≫ eqToHom (by rw [_hab]) := by
    intro a b hab; subst hab; simp
  -- Degree-correction `eqToIso`s matching the goal's spelling of the connecting isos.
  have e_a : tateCohomology (Rep.res H.subtype (Foundations.shiftUp A)) (p + 1 - 1)
      = tateCohomology (Rep.res H.subtype (Foundations.shiftUp A)) p := by
    rw [show (p + 1 - 1 : ℤ) = p by ring]
  have e_c : tateCohomology (Rep.res H.subtype (Foundations.shiftUp C)) (p + 1 + q - 1)
      = tateCohomology (Rep.res H.subtype (Foundations.shiftUp C)) (p + q) := by
    rw [show (p + 1 + q - 1 : ℤ) = p + q by ring]
  -- Package the degree-corrected connecting isos.  Their `.hom` is exactly the
  -- goal's connecting factor; their `.inv` is the raw `TateCohomology.δ` (up to `eqToHom`),
  -- which is what `delta_left` (`hd`) speaks about.
  let IA : tateCohomology (Rep.res H.subtype A) (p + 1)
      ≅ tateCohomology (Rep.res H.subtype (Foundations.shiftUp A)) p :=
    Foundations.tateShiftUpStepIso A H (p + 1) ≪≫ eqToIso e_a
  let IC : tateCohomology (Rep.res H.subtype C) (p + 1 + q)
      ≅ tateCohomology (Rep.res H.subtype (Foundations.shiftUp C)) (p + q) :=
    Foundations.tateShiftUpStepIso C H (p + 1 + q) ≪≫ eqToIso e_c
  have hIAhom : IA.hom
      = (Foundations.tateShiftUpStepIso A H (p + 1)).hom ≫ eqToHom e_a := rfl
  have hIChom : IC.hom
      = (Foundations.tateShiftUpStepIso C H (p + 1 + q)).hom ≫ eqToHom e_c := rfl
  -- `IA`/`IC` inverses (rfl: `Iso.trans`/`eqToIso` structure), and the step-iso inverses as raw
  -- `TateCohomology.δ` (degree corrected) via `tateShiftUpStepIso_inv_eq`.
  have hIAinv : IA.inv
      = eqToHom e_a.symm ≫ (Foundations.tateShiftUpStepIso A H (p + 1)).inv := rfl
  have hICinv : IC.inv
      = eqToHom e_c.symm ≫ (Foundations.tateShiftUpStepIso C H (p + 1 + q)).inv := rfl
  have hstepinvA : (Foundations.tateShiftUpStepIso A H (p + 1)).inv
      = TateCohomology.δ hSA (p + 1 - 1) ≫
        eqToHom (show tateCohomology (Rep.res H.subtype A) (p + 1 - 1 + 1)
            = tateCohomology (Rep.res H.subtype A) (p + 1) by
          rw [show (p + 1 - 1 + 1 : ℤ) = p + 1 by ring]) :=
    tateShiftUpStepIso_inv_eq A H (p + 1) hSA
      (by rw [show (p + 1 - 1 + 1 : ℤ) = p + 1 by ring])
  have hstepinvC : (Foundations.tateShiftUpStepIso C H (p + 1 + q)).inv
      = TateCohomology.δ hSC (p + 1 + q - 1) ≫
        eqToHom (show tateCohomology (Rep.res H.subtype C) (p + 1 + q - 1 + 1)
            = tateCohomology (Rep.res H.subtype C) (p + 1 + q) by
          rw [show (p + 1 + q - 1 + 1 : ℤ) = p + 1 + q by ring]) :=
    tateShiftUpStepIso_inv_eq C H (p + 1 + q) hSC
      (by rw [show (p + 1 + q - 1 + 1 : ℤ) = p + 1 + q by ring])
  -- `IA.inv = TateCohomology.δ hSA p`, `IC.inv = TateCohomology.δ hSC (p+q) ≫ eqToHom` (degree
  -- bookkeeping).
  have FA2 : IA.inv = TateCohomology.δ hSA p := by
    rw [hIAinv, hstepinvA, transδA (show p = p + 1 - 1 from by ring)]
  have FC2 : IC.inv = TateCohomology.δ hSC (p + q) ≫
      eqToHom (show tateCohomology
            (((Foundations.shiftUpShortComplex C).map
              (Rep.resFunctor H.subtype)).X₁) ((p + q) + 1)
          = tateCohomology
            (((Foundations.shiftUpShortComplex C).map
              (Rep.resFunctor H.subtype)).X₁) ((p + 1) + q) by
        rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]) := by
    rw [hICinv, hstepinvC, transδC (show p + q = p + 1 + q - 1 from by ring)]
    simp only [Category.assoc, eqToHom_trans]
  -- Rephrase `delta_left` (`hd`) in the inverse-iso form.
  have hd2 : MonoidalCategory.tensorHom IA.inv
        (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
        tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
          ((Rep.resFunctor H.subtype).map φ) (p + 1) q
      = tateCup (Rep.res H.subtype (Foundations.shiftUp A)) (Rep.res H.subtype B)
            (Rep.res H.subtype (Foundations.shiftUp C))
            ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) p q ≫ IC.inv := by
    rw [FA2, FC2]; exact hd
  -- Slide the connecting iso past the first `tateConj` factor (naturality + interchange).
  have hconj_eq : eqToHom e_a ≫ (tateConj (Foundations.shiftUp A) H σ p).hom
      = (tateConj (Foundations.shiftUp A) H σ (p + 1 - 1)).hom ≫ eqToHom e_a :=
    (Foundations.tateConj_eqToHom_naturality H σ
      (rfl : Foundations.shiftUp A = Foundations.shiftUp A)
      (show (p + 1 - 1 : ℤ) = p by ring) e_a).symm
  have slide :
      MonoidalCategory.tensorHom
          ((Foundations.tateShiftUpStepIso A H (p + 1)).hom ≫ eqToHom e_a)
          (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
        MonoidalCategory.tensorHom (tateConj (Foundations.shiftUp A) H σ p).hom
          (tateConj B H σ q).hom
      = MonoidalCategory.tensorHom (tateConj A H σ (p + 1)).hom (tateConj B H σ q).hom ≫
        MonoidalCategory.tensorHom
          ((Foundations.tateShiftUpStepIso A H (p + 1)).hom ≫ eqToHom e_a)
          (𝟙 (tateCohomology (Rep.res H.subtype B) q)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    congr 1
    rw [Category.assoc, hconj_eq, ← Category.assoc,
      ← Foundations.tateConj_tateShiftUpStep_naturality, Category.assoc]
  -- The `H`-side δ-move in the goal's `tateShiftUpStepIso` spelling: cancel the isos.
  have hd' :
      MonoidalCategory.tensorHom
          ((Foundations.tateShiftUpStepIso A H (p + 1)).hom ≫ eqToHom e_a)
          (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
        tateCup (Rep.res H.subtype (Foundations.shiftUp A)) (Rep.res H.subtype B)
          (Rep.res H.subtype (Foundations.shiftUp C))
          ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) p q
      = tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) (p + 1) q ≫
          ((Foundations.tateShiftUpStepIso C H (p + 1 + q)).hom ≫ eqToHom e_c) := by
    rw [← hIAhom, ← hIChom]
    calc MonoidalCategory.tensorHom IA.hom
            (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
          tateCup (Rep.res H.subtype (Foundations.shiftUp A)) (Rep.res H.subtype B)
            (Rep.res H.subtype (Foundations.shiftUp C))
            ((Rep.resFunctor H.subtype).map (shiftUpPairingLeft A B C φ)) p q
        = MonoidalCategory.tensorHom IA.hom
              (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
            (MonoidalCategory.tensorHom IA.inv
                (𝟙 (tateCohomology (Rep.res H.subtype B) q)) ≫
              tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
                ((Rep.resFunctor H.subtype).map φ) (p + 1) q) ≫ IC.hom := by
          rw [hd2, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
            ((Rep.resFunctor H.subtype).map φ) (p + 1) q ≫ IC.hom := by
          rw [← Category.assoc, ← Category.assoc,
            MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Category.comp_id,
            MonoidalCategory.id_tensorHom_id, Category.id_comp]
  -- Assemble: slide the conjugation factors, then apply the `δ`-move `hd'`.
  rw [← Category.assoc, slide, Category.assoc, hd', ← Category.assoc]

-- blueprint.tex cup:res-cor-inf (i) (Tate range) — first-slot dimension shift
/-- **First-slot dimension-shift step** of the Tate-range conjugation ring-map
identity: agreement at `(p + 1, q)` is equivalent to agreement at `(p, q)`.
Transports `ConjAgreesAt` across the first-slot whole-group dimension-shift
short exact sequences using `IsTateCup.delta_left` for `tateCup` together with
the δ-commutation of conjugation `tateConj_tateShiftUpStep_naturality` /
`tateConj_tateShiftDownStep_naturality`; the middle term `Ind_G(-)` is
Tate-acyclic (`isIso_tateδ_of_acyclic_middle`). Mirrors
`CFT.Cup.isTateCup_step_left`.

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
the conjugation endomorphism. This is `CFT.Foundations.tateConj_tateShiftDownStep_naturality`
read as an equation of the raw connecting map `TateCohomology.δ` (definitionally the step
iso). -/
private lemma tateConj_tateδ_shiftDown (M : Rep k G) (H : Subgroup G) [Finite ↥H] [H.Normal]
    (σ : G) (n : ℤ) :
    TateCohomology.δ
          ((Rep.shortExact_res H.subtype).2
            (Foundations.shiftDownShortComplex_shortExact M)) n
        ≫ (tateConj (Foundations.shiftDown M) H σ (n + 1)).hom
      = (tateConj M H σ n).hom ≫
          TateCohomology.δ
            ((Rep.shortExact_res H.subtype).2
              (Foundations.shiftDownShortComplex_shortExact M)) n :=
  (Foundations.tateConj_tateShiftDownStep_naturality (A := M) (H := H) σ n).symm

/-- **δ-naturality of `tateConj` under the second-slot up-shift SES** (`TateCohomology.δ`
form). For a normal `H ◁ G`, the Tate connecting map of the restricted
whole-group up-shift sequence `0 → M → Ind_G M → shiftUp M → 0` commutes with the
conjugation endomorphism. Derived from
`CFT.Foundations.tateConj_tateShiftUpStep_naturality` by inverting the step iso
(`tateShiftUpStepIso` is the degree-corrected inverse of this `TateCohomology.δ`). -/
private lemma tateConj_tateδ_shiftUp (M : Rep k G) (H : Subgroup G) [Finite ↥H] [H.Normal]
    (σ : G) (q : ℤ) :
    TateCohomology.δ (Foundations.shiftUpShortComplex_res_shortExact M H) q
        ≫ (tateConj M H σ (q + 1)).hom
      = (tateConj (Foundations.shiftUp M) H σ q).hom ≫
          TateCohomology.δ (Foundations.shiftUpShortComplex_res_shortExact M H) q :=
  by
  -- The restricted up-shift SES `0 → M → Ind_G M → shiftUp M → 0`.
  have hSE := Foundations.shiftUpShortComplex_res_shortExact M H
  -- Its middle term `Res (Ind_G M)` is Tate-acyclic, so `TateCohomology.δ hSE` is iso in
  -- every degree (this is exactly the `IsIso` witness `tateShiftUpStepIso` pins).
  have hiso' : IsIso (TateCohomology.δ hSE (q + 1 - 1)) :=
    isIso_tateδ_of_acyclic_middle hSE
      (fun n => Foundations.isZero_tateCohomology_ind M H n) (q + 1 - 1)
  -- Package the connecting map at degree `q+1-1` as an explicit iso whose
  -- endpoints are spelled with `Rep.res` (definitionally the SES's `X₃`/`X₁`), so
  -- that `d.inv` and the `eqToHom`/`tateConj` transport all share one spelling and
  -- the rewrites below match syntactically (mirrors the ascription trick in
  -- `tateConj_tateShiftUpStep_naturality`).
  let d : _root_.tateCohomology (Rep.res H.subtype (Foundations.shiftUp M)) (q + 1 - 1)
        ≅ _root_.tateCohomology (Rep.res H.subtype M) (q + 1 - 1 + 1) :=
    @asIso _ _ _ _ (TateCohomology.δ hSE (q + 1 - 1)) hiso'
  -- Step-iso δ-naturality of `tateConj` at degree `q + 1`.
  have hnat := Foundations.tateConj_tateShiftUpStep_naturality (A := M) (H := H) σ (q + 1)
  -- The degree-correction equality `q + 1 = (q+1-1) + 1` on `Ĥ(Res M)`.
  have hpf : _root_.tateCohomology (Rep.res H.subtype M) (q + 1)
      = _root_.tateCohomology (Rep.res H.subtype M) (q + 1 - 1 + 1) := by
    rw [show q + 1 - 1 + 1 = q + 1 from by omega]
  -- The up-shift step iso is `eqToHom ≫ (TateCohomology.δ hSE (q+1-1))⁻¹` (degree corrected):
  -- its API lemma `tateShiftUpStepIso_hom_eq`, with `d.inv = (TateCohomology.δ hSE (q+1-1))⁻¹`.
  have hstep : (Foundations.tateShiftUpStepIso M H (q + 1)).hom
      = (eqToIso hpf).hom ≫ d.inv :=
    Foundations.tateShiftUpStepIso_hom_eq M H (q + 1) hSE hpf hiso'
  -- Transport bookkeeping: `tateConj` commutes with the degree `eqToHom`.
  have hcomm := Foundations.tateConj_eqToHom_naturality H σ (show M = M from rfl)
    (show q + 1 = q + 1 - 1 + 1 from by omega) hpf
  rw [hstep, ← Category.assoc, hcomm, Category.assoc, Category.assoc] at hnat
  -- Cancel the leading `eqToIso` iso to isolate the `d.inv`-form naturality.
  have key2 := (cancel_epi (eqToIso hpf).hom).1 hnat
  -- `key2 : conj(q+1-1+1) ≫ d.inv = d.inv ≫ conj_su(q+1-1)`; conjugate by `d.hom`
  -- to obtain the raw connecting-map (`d.hom = TateCohomology.δ hSE (q+1-1)`) form.
  have key : d.hom ≫ (tateConj M H σ (q + 1 - 1 + 1)).hom
      = (tateConj (Foundations.shiftUp M) H σ (q + 1 - 1)).hom ≫ d.hom :=
    calc d.hom ≫ (tateConj M H σ (q + 1 - 1 + 1)).hom
        = d.hom ≫ ((tateConj M H σ (q + 1 - 1 + 1)).hom ≫ d.inv) ≫ d.hom := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = d.hom ≫ (d.inv ≫ (tateConj (Foundations.shiftUp M) H σ (q + 1 - 1)).hom)
            ≫ d.hom := by rw [key2]
      _ = (tateConj (Foundations.shiftUp M) H σ (q + 1 - 1)).hom ≫ d.hom := by
          rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  -- `d.hom = TateCohomology.δ hSE (q+1-1)` (`asIso_hom`), then collapse the `q + 1 - 1 = q`
  -- degree bookkeeping.
  rw [asIso_hom] at key
  rw [show q + 1 - 1 = q from by omega] at key
  exact key

-- blueprint.tex cup:res-cor-inf (i) (Tate range) — second-slot backward transport algebra
/-- **Abstract combine lemma for the backward (up-shift) second-slot step**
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
  have := hiso
  -- Swap `tB` past the `A`-slot conjugation using `tensorHom` bifunctoriality and `bB`.
  have hswap : MonoidalCategory.tensorHom cA cSB ≫ tB
      = tB ≫ MonoidalCategory.tensorHom cA cB1 := by
    rw [htB, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, bB]
  -- Cancel the (iso) first tensor factor and run the transport algebra.
  refine (cancel_epi tB).1 ?_
  calc tB ≫ (cO ≫ cC)
      = (tB ≫ cO) ≫ cC := by simp only [Category.assoc]
    _ = (s • (cS ≫ δC ≫ eqC)) ≫ cC := by rw [← hd]
    _ = s • ((cS ≫ δC ≫ eqC) ≫ cC) := by rw [Linear.smul_comp]
    _ = s • (cS ≫ δC ≫ eqC ≫ cC) := by simp only [Category.assoc]
    _ = s • (cS ≫ δC ≫ cC' ≫ eqC) := by rw [← eC]
    _ = s • (cS ≫ (δC ≫ cC') ≫ eqC) := by simp only [Category.assoc]
    _ = s • (cS ≫ (cSC ≫ δC) ≫ eqC) := by rw [bC]
    _ = s • ((cS ≫ cSC) ≫ δC ≫ eqC) := by simp only [Category.assoc]
    _ = s • ((MonoidalCategory.tensorHom cA cSB ≫ cS) ≫ δC ≫ eqC) := by rw [hcs]
    _ = s • (MonoidalCategory.tensorHom cA cSB ≫ (cS ≫ δC ≫ eqC)) := by
          simp only [Category.assoc]
    _ = MonoidalCategory.tensorHom cA cSB ≫ (s • (cS ≫ δC ≫ eqC)) := by
          rw [Linear.comp_smul]
    _ = MonoidalCategory.tensorHom cA cSB ≫ (tB ≫ cO) := by rw [hd]
    _ = (MonoidalCategory.tensorHom cA cSB ≫ tB) ≫ cO := by simp only [Category.assoc]
    _ = (tB ≫ MonoidalCategory.tensorHom cA cB1) ≫ cO := by rw [hswap]
    _ = tB ≫ (MonoidalCategory.tensorHom cA cB1 ≫ cO) := by simp only [Category.assoc]

-- blueprint.tex cup:res-cor-inf (i) (Tate range) — second-slot dimension shift
/-- **Second-slot dimension-shift step** of the Tate-range conjugation ring-map
identity: agreement at `(p, q + 1)` is equivalent to agreement at `(p, q)`.
Transports `ConjAgreesAt` across the second-slot whole-group dimension-shift
short exact sequences using `IsTateCup.delta_right` for `tateCup` together with
the δ-commutation of conjugation; mirrors `CFT.Cup.isTateCup_agree_right_step`. -/
theorem conjAgreesAt_step_right (H : Subgroup G) [Finite ↥H] [H.Normal] (σ : G) (p q : ℤ) :
    ConjAgreesAt (k := k) H σ p (q + 1) ↔ ConjAgreesAt (k := k) H σ p q := by
  -- Length (rule 7): necessary. One dimension-shift step instantiates
  -- `IsTateCup.delta_left`/`delta_right` over `G` and over `H`, moves the ladder squares through
  -- `Rep.resFunctor`, and cancels a connecting isomorphism; each piece feeds a different lemma.
  -- Already extracted: the ladder squares (`shiftDownSC_ladder_*`, `shiftUpSC_ladder_*`) and the
  -- `δ`-compatibility halves (`*_L_delta_left`, `*_R_delta_left`); what is left is this step's own
  -- bookkeeping. Strategy: the standard double dimension-shift induction (as
  -- `isTateCup_agree_right_step`); not circular, it only uses the neighbouring-bidegree hypothesis
  -- and lemmas proved above. Over 100 lines: the two directions mirror each other over
  -- `shiftDown`/`shiftUp` with different cancellations (`δ` an iso vs. its inverse); splitting them
  -- only moves the length. The remaining shared shape is an abstract `IsTateCup`-transport across a
  -- natural family of change-of-group maps, common to `AgreeRes`, `ConjAgreesAt` and
  -- `TateCorProjAt` (one instance is `conjAgreesAt_step_right_backward_aux`); stating it generally
  -- is a refactor of all three inductions, filed as task `port-cup-l28-1-1`.
  constructor
  · intro h A B C φ
    have hSB := (Rep.shortExact_res H.subtype).2 (shiftDownShortComplex_shortExact B)
    have hSC := (Rep.shortExact_res H.subtype).2 (shiftDownShortComplex_shortExact C)
    have hd := (tateCup_isTateCup (k := k) (G := ↥H)).delta_right (Rep.res H.subtype A)
      hSB hSC
      ((Rep.resFunctor H.subtype).map (indPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map (shiftDownPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map φ)
      (by refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
          have h := congrArg (fun m => (Rep.Hom.hom m).toLinearMap)
            (shiftDown_ladder_right_f A B C φ).symm
          exact h)
      (by refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
          have h := congrArg (fun m => (Rep.Hom.hom m).toLinearMap)
            (shiftDown_ladder_right_g A B C φ)
          exact h)
      p q
    have hisoC : IsIso (TateCohomology.δ hSC (p + q)) :=
      isIso_tateδ_of_acyclic_middle hSC (fun n => isZero_tateCohomology_ind C H n) (p + q)
    have hisoB : IsIso (TateCohomology.δ hSB q) :=
      isIso_tateδ_of_acyclic_middle hSB (fun n => isZero_tateCohomology_ind B H n) q
    have hcs := h A (Foundations.shiftDown B) (Foundations.shiftDown C)
      (shiftDownPairingRight A B C φ)
    -- Abbreviate the two cups (keeps `rw` working on small fvars).
    set cO := tateCup (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
      ((Rep.resFunctor H.subtype).map φ) p q with hcO
    set cS := tateCup (Rep.res H.subtype A) (Rep.res H.subtype (Foundations.shiftDown B))
      (Rep.res H.subtype (Foundations.shiftDown C))
      ((Rep.resFunctor H.subtype).map (shiftDownPairingRight A B C φ)) p (q + 1) with hcS
    -- Sign unit `s = (-1)^p` (`s * s = 1`).
    have hss : ((-1 : k) ^ p.natAbs) * ((-1 : k) ^ p.natAbs) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    -- Degree-correction object equality (the `eqToHom` of `delta_right`).
    have hdeg : tateCohomology (Rep.res H.subtype (Foundations.shiftDown C))
          ((p + q) + 1)
        = tateCohomology (Rep.res H.subtype (Foundations.shiftDown C))
          (p + (q + 1)) := by
      rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring]
    -- The two connecting maps, re-typed in the goal's `Rep.res`-form (defeq to `TateCohomology.δ
    -- hS·`).
    -- This makes every composite below syntactically homogeneous, so `rw`/`reassoc` apply.
    set dC : tateCohomology (Rep.res H.subtype C) (p + q)
        ⟶ tateCohomology (Rep.res H.subtype (Foundations.shiftDown C)) ((p + q) + 1) :=
      TateCohomology.δ hSC (p + q) with hdCdef
    set dB : tateCohomology (Rep.res H.subtype B) q
        ⟶ tateCohomology (Rep.res H.subtype (Foundations.shiftDown B)) (q + 1) :=
      TateCohomology.δ hSB q with hdBdef
    -- `hd` (from `delta_right`) re-typed with `cO`, `cS`, `dC`, `dB` (defeq bridge).
    have hd' : ((-1 : k) ^ p.natAbs) • (cO ≫ dC ≫ eqToHom hdeg)
        = MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.res H.subtype A) p)) dB ≫ cS := hd
    -- Solve `hd'` for `cO ≫ dC ≫ eqToHom` (the sign `s` is a unit).
    have hd2 : cO ≫ dC ≫ eqToHom hdeg
        = ((-1 : k) ^ p.natAbs) • (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.res H.subtype A) p)) dB ≫ cS) := by
      have h2 := congrArg (fun z => ((-1 : k) ^ p.natAbs) • z) hd'
      simp only [smul_smul, hss, one_smul] at h2
      exact h2
    -- δ commutes with conjugation on both slots (proved), restated with `dC`/`dB`.
    have hCδ : dC ≫ (tateConj (Foundations.shiftDown C) H σ ((p + q) + 1)).hom
        = (tateConj C H σ (p + q)).hom ≫ dC :=
      tateConj_tateδ_shiftDown C H σ (p + q)
    have hBδ : dB ≫ (tateConj (Foundations.shiftDown B) H σ (q + 1)).hom
        = (tateConj B H σ q).hom ≫ dB :=
      tateConj_tateδ_shiftDown B H σ q
    -- `tateConj` threads through the `eqToHom` degree correction.
    have hnat : (tateConj (Foundations.shiftDown C) H σ ((p + q) + 1)).hom ≫ eqToHom hdeg
        = eqToHom hdeg ≫ (tateConj (Foundations.shiftDown C) H σ (p + (q + 1))).hom := by
      have h2 := CFT.Foundations.tateConj_eqToHom_naturality H σ
        (rfl : Foundations.shiftDown C = Foundations.shiftDown C)
        (show ((p + q) + 1 : ℤ) = p + (q + 1) by ring) hdeg
      exact h2
    -- Cancel the (iso) connecting map `dC ≫ eqToHom`.
    have : IsIso dC := hisoC
    have : IsIso (dC ≫ eqToHom hdeg) := inferInstance
    refine (cancel_mono (dC ≫ eqToHom hdeg)).1 ?_
    rw [Category.assoc, Category.assoc, ← reassoc_of% hCδ, hnat, reassoc_of% hd2, hd2,
      Linear.smul_comp, Linear.comp_smul]
    congr 1
    -- Remaining: `((𝟙 ⊗ d_B) ≫ cS) ≫ conj_{↓C} = (conjA ⊗ conjB) ≫ (𝟙 ⊗ d_B) ≫ cS`.
    rw [Category.assoc, hcs, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, hBδ]
  · intro h A B C φ
    have hSB := shiftUpShortComplex_res_shortExact B H
    have hSC := shiftUpShortComplex_res_shortExact C H
    have hd := (tateCup_isTateCup (k := k) (G := ↥H)).delta_right (Rep.res H.subtype A)
      hSB hSC
      ((Rep.resFunctor H.subtype).map (indPairingRight A B C φ))
      ((Rep.resFunctor H.subtype).map φ)
      ((Rep.resFunctor H.subtype).map (shiftUpPairingRight A B C φ))
      (by refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
          have h := congrArg (fun m => (Rep.Hom.hom m).toLinearMap)
            (shiftUp_ladder_right_f A B C φ)
          exact h)
      (by refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
          have h := congrArg (fun m => (Rep.Hom.hom m).toLinearMap)
            (shiftUp_ladder_right_g A B C φ).symm
          exact h)
      p q
    have hisoC : IsIso (TateCohomology.δ hSC (p + q)) :=
      isIso_tateδ_of_acyclic_middle hSC (fun n => isZero_tateCohomology_ind C H n) (p + q)
    have hisoB : IsIso (TateCohomology.δ hSB q) :=
      isIso_tateδ_of_acyclic_middle hSB (fun n => isZero_tateCohomology_ind B H n) q
    have hcs := h A (Foundations.shiftUp B) (Foundations.shiftUp C)
      (shiftUpPairingRight A B C φ)
    -- Backward (up-shift) transport algebra (blueprint cup:res-cor-inf (i)):
    -- assemble the abstract combine lemma's hypotheses, then instantiate it.
    -- Degree bookkeeping `((p+q)+1) = p+(q+1)` on `Ĥ(Res C)`.
    have e : tateCohomology (Rep.res H.subtype C) ((p + q) + 1)
        = tateCohomology (Rep.res H.subtype C) (p + (q + 1)) := by
      rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring]
    -- `tateConj` commutes with the degree-correction `eqToHom`.
    have eC := Foundations.tateConj_eqToHom_naturality H σ (show C = C from rfl)
      (show ((p + q) + 1 : ℤ) = p + (q + 1) by ring) e
    -- Up-shift δ-naturality of `tateConj` for the two coefficient slots (cup-8-3-2-3-1),
    -- restated against the `have`-bound short exact sequences `hSB`/`hSC` (`ShortExact`
    -- is a `Prop`, so this restatement is proof-irrelevant defeq).
    have bB : TateCohomology.δ hSB q ≫ (tateConj B H σ (q + 1)).hom
        = (tateConj (Foundations.shiftUp B) H σ q).hom ≫ TateCohomology.δ hSB q :=
      tateConj_tateδ_shiftUp B H σ q
    have bC : TateCohomology.δ hSC (p + q) ≫ (tateConj C H σ ((p + q) + 1)).hom
        = (tateConj (Foundations.shiftUp C) H σ (p + q)).hom ≫ TateCohomology.δ hSC (p + q) :=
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
`CFT.Cup.isTateCup_unique`. -/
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
endomorphism `σ_*` (`CFT.Foundations.tateConj`) is a ring map for the cup product:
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
/-- The value of `Foundations.conjCoeffIso`'s forward map: the action of `σ` (its intended
unfolding point, `rfl`; `tateCup_conj_general` rewrites with it instead of unfolding the iso). -/
private lemma conjCoeffIso_hom_hom_apply (X : Rep k G) (H : Subgroup G) (σ : G) (v : X) :
    (Foundations.conjCoeffIso X H σ).hom.hom v = X.ρ σ v := rfl

/-- `tateConjGeneral` unfolded to the compatible-pair Tate isomorphism it is defined as (its
intended unfolding point, `rfl`; consumers rewrite with it instead of unfolding the definition). -/
private lemma tateConjGeneral_eq_compatiblePair (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    (σ : G) (n : ℤ) :
    tateConjGeneral A H σ n =
      tateCohomologyIsoOfCompatiblePair ((MulAut.conj σ).subgroupMap H).symm
        (Foundations.conjCoeffIso A H σ) n := rfl

-- blueprint.tex cup:res-cor-inf (i) (Tate range, all integer degrees; general `H`)
/-- **Tate-range conjugation compatibility, general subgroup** (blueprint
`cup:res-cor-inf`(i)). For an *arbitrary* subgroup `H ⊆ G` of the finite group
`G`, `σ ∈ G`, a pairing `φ : A ⊗ B ⟶ C`, `α ∈ Ĥᵖ(H, Res A)` and
`β ∈ Ĥᵍ(H, Res B)`, the general (non-normal) conjugation isomorphism
`σ_* : Ĥⁿ(H, Res ·) ≅ Ĥⁿ(σHσ⁻¹, Res ·)` (`CFT.Foundations.tateConjGeneral`) is a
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
  -- Length (~50 lines, a fifth comments): necessary — one application of `tateCup_compatiblePair`, whose
  -- pairing hypothesis `hφ` lives on `res (A ⊗ B)` vs `res A ⊗ res B`, so its two sides are computed
  -- piecewise (seam-free; `port-slab-12-finalize`). Nothing to extract (single use); construction and
  -- strategy are the direct ones.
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
  have hφ : cupCoeff (Foundations.conjHom H σ) (Rep.res H.subtype A) (Rep.res H.subtype B)
        (Rep.res (conjSubgroup H σ).subtype A) (Rep.res (conjSubgroup H σ).subtype B)
        (Foundations.conjCoeffIso A H σ).hom (Foundations.conjCoeffIso B H σ).hom
        ≫ (Rep.resFunctor (conjSubgroup H σ).subtype).map φ
      = (Rep.resFunctor (Foundations.conjHom H σ)).map ((Rep.resFunctor H.subtype).map φ)
        ≫ (Foundations.conjCoeffIso C H σ).hom := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    -- `φ`-equivariance at `σ`: `φ ((A ⊗ B).ρ σ (a ⊗ b)) = C.ρ σ (φ (a ⊗ b))`.
    have key := Rep.hom_comm_apply φ σ (a ⊗ₜ[k] b)
    simp only [Rep.tensor_ρ] at key
    have hL := cupCoeff_hom_tmul (Foundations.conjHom H σ) (Rep.res H.subtype A)
      (Rep.res H.subtype B) (Rep.res (conjSubgroup H σ).subtype A)
      (Rep.res (conjSubgroup H σ).subtype B) (Foundations.conjCoeffIso A H σ).hom
      (Foundations.conjCoeffIso B H σ).hom a b
    simp only [Representation.IntertwiningMap.toLinearMap_apply] at hL
    rw [conjCoeffIso_hom_hom_apply, conjCoeffIso_hom_hom_apply] at hL
    have hR := conjCoeffIso_hom_hom_apply C H σ (φ.hom (a ⊗ₜ[k] b))
    exact (congrArg (fun v => ((Rep.resFunctor (conjSubgroup H σ).subtype).map φ).hom v) hL).trans
      (key.trans hR.symm)
  have hkey := tateCup_compatiblePair (k := k) ((MulAut.conj σ).subgroupMap H).symm
    (Rep.res H.subtype A) (Rep.res H.subtype B) (Rep.res H.subtype C)
    (Rep.res (conjSubgroup H σ).subtype A) (Rep.res (conjSubgroup H σ).subtype B)
    (Rep.res (conjSubgroup H σ).subtype C)
    (Foundations.conjCoeffIso A H σ) (Foundations.conjCoeffIso B H σ)
    (Foundations.conjCoeffIso C H σ)
    ((Rep.resFunctor H.subtype).map φ) ((Rep.resFunctor (conjSubgroup H σ).subtype).map φ)
    hφ p q
  rw [hkey]
  -- `tateConjGeneral · H σ n` is definitionally `tateCohomologyIsoOfCompatiblePair … n`;
  -- unfolding it makes the conjugating isos match those produced by `hkey`, so the
  -- `inv`/`hom` pair cancels on the two input factors (`Iso.inv_hom_id_apply`).
  rw [tateConjGeneral_eq_compatiblePair, tateConjGeneral_eq_compatiblePair,
    tateConjGeneral_eq_compatiblePair, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.inv_hom_apply, ModuleCat.inv_hom_apply]

end CFT.Cup
