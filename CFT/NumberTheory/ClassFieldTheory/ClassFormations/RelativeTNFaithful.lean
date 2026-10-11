/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTateNakayama

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNDimShift

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNFgDualBase

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNCohTrivialLayer

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Theorem

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation


/-!
# Faithful-action base case of relative Tate–Nakayama finiteness (route B', gap g1)

This module isolates the **faithful base case** of the route-(B') induction that
proves `ClassFieldTheory.finite_relativeHomFixedLayer`
(`CFT/ClassFormations/RelativeHomTN.lean`), namely finiteness of the `N`-fixed
Hom layer
`Θⁱ(Γ/N, Hom_ℤ(A,D)^N)` for every `i : ℤ` (the descent is degree-free).

## Where this sits in route (B')

The route-(B') induction is on `|Γ|`.  The reduction step (child `-2`) peels
`K := N ⊓ ker(Γ → Aut A)` — a normal subgroup of `Γ` contained in `N` that acts
**trivially** on `A` — and, using the trivial-action coefficient isomorphism
`homFixedRepIso`, rewrites the target `Θⁱ(Γ/N, Hom(A,D)^N)` as
`Θⁱ((Γ/K)/(N/K), Hom(A, D^K)^{N/K})`, i.e. `finite_relativeHomFixedLayer` for the
strictly smaller group `Γ/K` (child `-1` supplies the quotient class module
`D^K`).  This reduces `|Γ|` **iff** `K ≠ 1`.

When `K = 1`, i.e. `N` acts **faithfully** on `A`, there is no trivial normal
subgroup to peel and the induction does not reduce.  This is the genuine
obstruction the parent analysis isolated: precisely the case where the Shapiro
coefficient reroute (route A) and the Tate Hochschild–Serre spectral sequence
(route B) were both shown to fail (unsound / collapsed / wrong coefficient — see
`foundations-tate-hs-invariants-dimshift` notes).  A faithful proof must control
the ordinary invariants layer `M^N = Hom_{ℤ[N]}(A,D)` directly; it is genuinely
new relative-Tate–Nakayama-with-residual-action theory, absent from the
blueprint.

The `N = 1` corner of this base case is immediate from the full finite
Tate–Nakayama theorem `TateCohomology.tn_nakayama_tate_finite`
(`Rep.quotientToInvariants M ⊥ ≅ M` over `Γ/⊥ ≅ Γ`); the substance is `N ≠ 1` acting
faithfully.

The statement below is faithful and final; its proof is the open task
`foundations-tate-hs-invariants-dimshift-3` (this file's continuation).
-/

@[expose] public section

open CategoryTheory Rep TateCohomology TateCohomology

namespace ClassFieldTheory


/-- `Hom(A, I_Γ)` is finitely generated over `ℤ` for a finitely generated `ℤ`-free `A`:
`I_Γ = splitAugIdeal` is a `ℤ`-submodule of the finitely generated free `ℤ[Γ]`
(`Module.Finite.of_injective` through the kernel inclusion), and `Module.Finite.linearMap`
applies.  Extracted from `finite_relativeHomFixedLayer_faithful_ne_bot` (long-proof rule). -/
private theorem module_finite_ihom_splitAugIdeal {Γ : Type} [Group Γ] [Finite Γ]
    (A : Rep ℤ Γ) [Module.Finite ℤ A] [Module.Free ℤ A] :
    Module.Finite ℤ ((Rep.ihom A).obj (TateCohomology.splitAugIdeal (G := Γ))) := by
  -- `I_G = splitAugIdeal` is f.g. over `ℤ` (submodule of the f.g. free `ℤ[Γ]`).
  let hIG : Module ℤ ↑(TateCohomology.splitAugIdeal (G := Γ)) :=
    (TateCohomology.splitAugIdeal (G := Γ)).hV2
  have hsc :
      @SMulCommClass ℤ ℤ ↑(TateCohomology.splitAugIdeal (G := Γ))
        (TateCohomology.splitAugIdeal (G := Γ)).hV2.toDistribMulAction.toDistribSMul.toSMul
        (TateCohomology.splitAugIdeal
          (G := Γ)).hV2.toDistribMulAction.toDistribSMul.toSMul := by
    have he : (TateCohomology.splitAugIdeal (G := Γ)).hV2
        = AddCommGroup.toIntModule ↑(TateCohomology.splitAugIdeal (G := Γ)) :=
      Subsingleton.elim _ _
    rw [he]; infer_instance
  let hReg : Module ℤ ↑(Rep.leftRegular ℤ Γ) := (Rep.leftRegular ℤ Γ).hV2
  have hinj0 : Function.Injective
      (Limits.kernel.ι (TateCohomology.splittingAug (G := Γ))).hom :=
    (Rep.mono_iff_injective _).1 inferInstance
  have hfinReg : Module.Finite ℤ ↑(Rep.leftRegular ℤ Γ) :=
    inferInstanceAs (Module.Finite ℤ ↑(Rep.leftRegular ℤ Γ))
  have hnoeth : IsNoetherian ℤ ↑(Rep.leftRegular ℤ Γ) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have hfinIG : Module.Finite ℤ ↑(TateCohomology.splitAugIdeal (G := Γ)) := by
    have hfin :=
      Module.Finite.of_injective
        (Limits.kernel.ι (TateCohomology.splittingAug (G := Γ))).hom.toLinearMap hinj0
    convert hfin using 2
  -- Hence `Hom(A,I_G)` is f.g. over `ℤ` (`Module.Finite.linearMap`).
  -- over `A.hV2`, the default since Mathlib #44219
  have hf2 : @Module.Free ℤ ↑A _ A.hV1.toAddCommMonoid A.hV2 := inferInstance
  have hfin2 : @Module.Finite ℤ ↑A _ A.hV1.toAddCommMonoid A.hV2 := inferInstance
  have key := @Module.Finite.linearMap ℤ ℤ ↑A
    ↑(TateCohomology.splitAugIdeal (G := Γ)) _ _ A.hV1 A.hV2 hf2 hfin2
    (TateCohomology.splitAugIdeal (G := Γ)).hV1
    (TateCohomology.splitAugIdeal (G := Γ)).hV2
    (TateCohomology.splitAugIdeal (G := Γ)).hV2 hsc hfinIG
  convert key using 2 <;> rfl

-- port-source's statement binds `[DecidableEq Γ]` explicitly (sigdiff forbids dropping it;
-- TechDebt.md §12 `unusedDecidableInType`).
set_option linter.unusedDecidableInType false in
/-- **`N ≠ ⊥` faithful-action sub-case** of the relative finite Tate–Nakayama
base case (route B', gap g1).  Same statement as
`finite_relativeHomFixedLayer_faithful` with the extra hypothesis `hN : N ≠ ⊥`,
so that the `N = ⊥` corner (discharged directly via full Tate–Nakayama on `Γ`) is
removed.  This is the genuine new relative-Tate–Nakayama-with-residual-action
finiteness the induction bottoms out at: `N` acts **faithfully** on `A` and is
nontrivial, so there is no trivial normal subgroup of `Γ` inside `N` to peel and
the route-(B') induction on `|Γ|` does not reduce.  Its proof is the open task
`foundations-tate-hs-invariants-dimshift-3-1`. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form, relative `N`-fixed layer;
-- faithful-action base case, `N ≠ ⊥` sub-case — new theory).
-- Long proof (≈114 lines, > 100; PORT_STANDARD rule 7).  Necessary?  Mostly: it assembles six
-- inputs for two relative dimension shifts (`finite_relativeTNDimShift_of_finite_cokernel` on the
-- `Hom(A,-)`-images `S2`, `S1` of the two splitting SESs) plus four coordinate identities for the
-- `set`-terms, and a third of the lines are the route comments.  Extraction attempt: the one
-- self-contained block, `Hom(A, I_Γ)` finitely generated over `ℤ` (≈35 lines), is now the
-- private lemma `module_finite_ihom_splitAugIdeal`; the remaining inputs are 3–6-line
-- applications of existing lemmas (`finite_tateCohomology_fixedRep_of_cohomologicallyTrivial`,
-- `tn_nakayama_tate_finite`, `TateCohomology.finite_tateCohomology`) whose statements mention the
-- local `S1`/`S2`, so lifting them out would restate those short complexes.  Strategy: the
-- task's degree-free descent to the f.g.-dual base `finite_relativeHomDualFixedLayer`, not
-- circular (it never uses this theorem or `finite_relativeHomFixedLayer_faithful`).
theorem finite_relativeHomFixedLayer_faithful_ne_bot
    {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]
    (N : Subgroup Γ) [N.Normal]
    (A : Rep ℤ Γ) [Module.Finite ℤ A] [Module.Free ℤ A]
    {D : Rep ℤ Γ} (hD : TateCohomology.IsClassModule D)
    (hfaithful : ∀ g : Γ, g ∈ N → (∀ a : A, A.ρ g a = a) → g = 1)
    (hN : N ≠ ⊥)
    (i : ℤ) :
    Finite ((_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants ((Rep.ihom A).obj D) (N : Subgroup Γ))) := by
  classical
  -- `hfaithful` and `hN` are part of port-source's statement but not needed by this proof.
  have _ := hfaithful
  have _ := hN
  -- The proof is degree-agnostic: it descends via the (degree-free) relative
  -- dimension shifts `finite_relativeTNDimShift_of_finite_cokernel` to the
  -- (degree-free) f.g.-dual base `finite_relativeHomDualFixedLayer`, with all
  -- middle/error inputs stated `∀ j : ℤ`.  No `i ≤ 0` restriction is needed —
  -- finite Nakayama–Tate `tn_nakayama_tate_finite` is finite in every degree.
  -- Discrete topology on the finite `Γ` (feeds the topological hypotheses of the
  -- `Hom(A,-)`-splitting SESs and the coh-trivial layer lemma `-3-1-5`).
  let : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  have : IsTopologicalGroup Γ := inferInstance
  let : Fintype ↥N := Fintype.ofFinite _
  let : DecidableEq ↥N := Classical.decEq _
  -- Fundamental cocycle for the class module `D` over `Γ`.
  obtain ⟨c, hγ⟩ :=
    RelativeTateNakayama.exists_fundamentalCocycle_of_isClassModule D hD
  -- The two `Hom(A,-)`-images of the class-module splitting SESs (both short exact
  -- in `Rep ℤ Γ`):
  --   S2 : 0 → Hom(A,D) → Hom(A,C(γ)) → Hom(A,I_G) → 0     (`homIhomSes2`)
  --   S1 : 0 → Hom(A,I_G) → Hom(A,ℤ[G]) → Hom(A,ℤ) → 0     (`homIhomSes1`)
  set S2 : ShortComplex (Rep ℤ Γ) :=
    (Rep.ihom A).mapShortComplex.obj (TateCohomology.splittingSes2 D c) with hS2def
  set S1 : ShortComplex (Rep ℤ Γ) :=
    (Rep.ihom A).mapShortComplex.obj (TateCohomology.splittingSes1 (G := Γ)) with hS1def
  have hSE2 : S2.ShortExact := TateCohomology.homIhomSes2_shortExact D c A
  have hSE1 : S1.ShortExact := TateCohomology.homIhomSes1_shortExact A
  -- **Middle-term inputs (`ha`).**  Both middle terms are cohomologically trivial
  -- over `Γ` (`Hom(A,C(γ))` by `tn:cup-delta-gamma`(b); `Hom(A,ℤ[G])` since `ℤ[G]`
  -- is induced), so their `N`-fixed layers are Tate-controlled in every degree by
  -- the reusable coh-trivial layer lemma `-3-1-5`.
  have ha2 : ∀ j : ℤ, Finite (tateCohomology (Rep.quotientToInvariants S2.X₂ N) j) := by
    intro j
    have hX2 : S2.X₂ = (Rep.ihom A).obj ((TateCohomology.splittingSes2 D c).X₂) := by
      rw [hS2def, Functor.mapShortComplex_obj, ShortComplex.map_X₂]
    rw [hX2]
    exact finite_tateCohomology_fixedRep_of_cohomologicallyTrivial N _
      (TateCohomology.cohomologicallyTrivial_ihom_splittingModule D c A hD hγ) j
  have ha1 : ∀ j : ℤ, Finite (tateCohomology (Rep.quotientToInvariants S1.X₂ N) j) := by
    intro j
    have hX2 : S1.X₂ = (Rep.ihom A).obj ((TateCohomology.splittingSes1 (G := Γ)).X₂) := by
      rw [hS1def, Functor.mapShortComplex_obj, ShortComplex.map_X₂]
    rw [hX2]
    exact finite_tateCohomology_fixedRep_of_cohomologicallyTrivial N _
      (TateCohomology.cohomologicallyTrivial_ihom_leftRegular A) j
  -- **Subgroup error term for S2 (`hb₁`): the `Hom(A,D)` slot.**  Full finite
  -- Tate–Nakayama over the finite subgroup `N`, with the restricted class module
  -- `D|_N` (`isClassModule_restrict`) — exactly the `hN` two-liner of
  -- `finite_relativeHomFixedLayer`.
  have : Module.Finite ℤ (Rep.res N.subtype A) := (inferInstance : Module.Finite ℤ A)
  have : Module.Free ℤ (Rep.res N.subtype A) := (inferInstance : Module.Free ℤ A)
  have hDN : TateCohomology.IsClassModule (Rep.res N.subtype D) :=
    TateCohomology.isClassModule_restrict D hD N
  obtain ⟨cN, hγN⟩ :=
    RelativeTateNakayama.exists_fundamentalCocycle_of_isClassModule (Rep.res N.subtype D) hDN
  have hb2 : ∀ j : ℤ, Finite (tateCohomology (Rep.res N.subtype S2.X₁) j) := by
    intro j
    have hX1 : S2.X₁ = (Rep.ihom A).obj D := by
      rw [hS2def, Functor.mapShortComplex_obj, ShortComplex.map_X₁]; rfl
    rw [hX1]
    exact (TateCohomology.tn_nakayama_tate_finite (Rep.res N.subtype D) cN hDN hγN
      (Rep.res N.subtype A) j).1
  -- **Subgroup error term for S1 (`hb₁`): the `Hom(A,I_G)` slot.**  `I_G` is a
  -- f.g. `ℤ`-submodule of the free `ℤ[Γ]` (`Module.Finite.of_injective` through the
  -- kernel inclusion), so `Hom(A,I_G)` is f.g. over `ℤ` (`Module.Finite.linearMap`),
  -- and `foundations:annihilation` (`finite_tateCohomology`) applies over `N`.
  have hb1 : ∀ j : ℤ, Finite (tateCohomology (Rep.res N.subtype S1.X₁) j) := by
    intro j
    have hX1 : S1.X₁ = (Rep.ihom A).obj (TateCohomology.splitAugIdeal (G := Γ)) := by
      rw [hS1def, Functor.mapShortComplex_obj, ShortComplex.map_X₁]; rfl
    rw [hX1]
    have hfinRes : Module.Finite ℤ
        (Rep.res N.subtype ((Rep.ihom A).obj (TateCohomology.splitAugIdeal (G := Γ)))) :=
      module_finite_ihom_splitAugIdeal A
    exact TateCohomology.finite_tateCohomology
      (Rep.res N.subtype ((Rep.ihom A).obj (TateCohomology.splitAugIdeal (G := Γ)))) j
  -- **The two degree-descent equivalences** (up-to-finite relative Tate dimension
  -- shift `-3-1-4`, reduced to the finite cokernel error term via
  -- `finite_invariantsCokernel`):
  --   shift2 : Finite Θⁱ(Hom(A,D)^N)   ↔ Finite Θⁱ⁻¹(Hom(A,I_G)^N)
  --   shift1 : Finite Θⁱ⁻¹(Hom(A,I_G)^N) ↔ Finite Θⁱ⁻²(Hom(A,ℤ)^N)
  -- Coordinate identities relating the (opaque) `set`-terms to their reduced
  -- `Hom(A,-)` forms (all `rfl` after unfolding `mapShortComplex`).
  have hS2X1 : S2.X₁ = (Rep.ihom A).obj D := by
    rw [hS2def, Functor.mapShortComplex_obj, ShortComplex.map_X₁]; rfl
  have hS2X3 : S2.X₃ = (Rep.ihom A).obj (TateCohomology.splitAugIdeal (G := Γ)) := by
    rw [hS2def, Functor.mapShortComplex_obj, ShortComplex.map_X₃]; rfl
  have hS1X1 : S1.X₁ = (Rep.ihom A).obj (TateCohomology.splitAugIdeal (G := Γ)) := by
    rw [hS1def, Functor.mapShortComplex_obj, ShortComplex.map_X₁]; rfl
  have hS1X3 : S1.X₃ = (Rep.ihom A).obj (Rep.trivial ℤ Γ ℤ) := by
    rw [hS1def, Functor.mapShortComplex_obj, ShortComplex.map_X₃]; rfl
  have shift2 :=
    finite_relativeTNDimShift_of_finite_cokernel hSE2 ha2
      (finite_invariantsCokernel N hSE2 hb2) i
  have shift1 :=
    finite_relativeTNDimShift_of_finite_cokernel hSE1 ha1
      (finite_invariantsCokernel N hSE1 hb1) (i - 1)
  rw [hS2X1, hS2X3] at shift2
  rw [hS1X1, hS1X3] at shift1
  -- **Base of the descent (`-3-1-2`):** the f.g.-dual layer `Θⁱ⁻²(Γ/N, Hom(A,ℤ)^N)`
  -- is finite in every degree.
  have hbase : Finite (tateCohomology
      (Rep.quotientToInvariants ((Rep.ihom A).obj (Rep.trivial ℤ Γ ℤ)) N) (i - 2)) :=
    finite_relativeHomDualFixedLayer N A (i - 2)
  -- Feed the base up through `shift1` (`(i-1)-1 = i-2`) then through `shift2`
  -- (`S2.X₃ = S1.X₁ = Hom(A,I_G)`), landing on the target `Θⁱ(Γ/N, Hom(A,D)^N)`.
  have hmid1 : Finite (tateCohomology
      (Rep.quotientToInvariants ((Rep.ihom A).obj (TateCohomology.splitAugIdeal (G := Γ))) N)
        (i - 1)) := by
    rw [shift1, show (i - 1) - 1 = i - 2 from by ring]
    exact hbase
  exact shift2.mpr hmid1

-- port-source's statement binds `[DecidableEq Γ]` explicitly (sigdiff forbids dropping it;
-- TechDebt.md §12 `unusedDecidableInType`).
set_option linter.unusedDecidableInType false in
/-- **Faithful-action base case of relative finite Tate–Nakayama finiteness**
(route B', gap g1).  For a finite group `Γ`, a normal subgroup `N ⊴ Γ` acting
**faithfully** on the finitely generated `ℤ`-free `Γ`-module `A`
(`hfaithful`: only the identity of `Γ` inside `N` fixes all of `A`, i.e.
`N ⊓ ker(Γ → Aut A) = 1`), a class module `D` over `Γ`, and any `i : ℤ`, the
`N`-fixed Hom layer `Θⁱ(Γ/N, Hom_ℤ(A,D)^N)` is a finite group.

This is the base case at which the route-(B') induction on `|Γ|` bottoms out
(the reduction step peels `K := N ⊓ ker(Γ → Aut A)`, which is trivial exactly
here).  It is genuinely new relative-Tate–Nakayama-with-residual-action theory,
absent from the blueprint. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form, relative `N`-fixed layer;
-- faithful-action base case of the route-B' induction — new theory).
theorem finite_relativeHomFixedLayer_faithful
    {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]
    (N : Subgroup Γ) [N.Normal]
    (A : Rep ℤ Γ) [Module.Finite ℤ A] [Module.Free ℤ A]
    {D : Rep ℤ Γ} (hD : TateCohomology.IsClassModule D)
    (hfaithful : ∀ g : Γ, g ∈ N → (∀ a : A, A.ρ g a = a) → g = 1)
    (i : ℤ) :
    Finite ((_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants ((Rep.ihom A).obj D) (N : Subgroup Γ))) := by
  classical
  by_cases hN : N = ⊥
  · -- **Corner `N = ⊥`.**  Here the `N`-fixed layer collapses: `M^⊥ = M` over
    -- `Γ/⊥ ≅ Γ` (`ContinuousCohomology.botLayerSourceIso`), so the target is
    -- isomorphic to the full-group Tate layer `Θⁱ(Γ, Hom(A,D))`, which is finite
    -- by the finite Tate–Nakayama theorem on `Γ` (`tn_nakayama_tate_finite`, whose
    -- fundamental cocycle for the class module `D` is supplied by
    -- `exists_fundamentalCocycle_of_isClassModule`).  This is a genuine,
    -- machine-checked discharge of the `N = ⊥` case of the base case.
    subst hN
    let : Fintype Γ := Fintype.ofFinite Γ
    -- Fundamental cocycle for the class module `D` over `Γ`.
    obtain ⟨cΓ, hγΓ⟩ :=
      RelativeTateNakayama.exists_fundamentalCocycle_of_isClassModule D hD
    -- `Θⁱ(Γ, Hom(A,D))` is finite (first conjunct of finite TN on `Γ`).
    have hΓ : Finite (tateCohomology ((Rep.ihom A).obj D) i) :=
      (TateCohomology.tn_nakayama_tate_finite D cΓ hD hγΓ A i).1
    have : Finite ((_root_.tateCohomologyFunctor i).obj ((Rep.ihom A).obj D)) := hΓ
    -- Transport finiteness across the ⊥-layer source identification
    -- `Θⁱ(Γ/⊥, Hom(A,D)^⊥) ≅ Θⁱ(Γ, Hom(A,D))`.
    exact Finite.of_equiv _
      (ContinuousCohomology.botLayerSourceIso ((Rep.ihom A).obj D)
        i).symm.toLinearEquiv.toEquiv
  · -- **`N ≠ ⊥`, faithful action** — the genuinely new relative-Tate–Nakayama-
    -- with-residual-action theory, absent from the blueprint.  Deferred to the
    -- child task, which now carries a strictly smaller obligation than the parent
    -- (the `N = ⊥` corner above is discharged).
    exact finite_relativeHomFixedLayer_faithful_ne_bot N A hD hfaithful hN i

end ClassFieldTheory
