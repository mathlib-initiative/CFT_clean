/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTateNakayama

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ReciprocityInflGamma

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNFaithful

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomReductionIso

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerDeflation

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation


/-!
# Relative finite Nakayama–Tate finiteness `Finite(Θⁱ(Γ/N, Hom(A,D)^N))`

For a **finite** group `Γ`, a normal subgroup `N ⊴ Γ`, a class module
`D : Rep ℤ Γ` (`TateCohomology.IsClassModule`, e.g. obtained from a
`FormationModule` via `FormationModule.isClassModule_fixed`), and a finitely
generated ℤ-free `Γ`-module `A` on which `N` may act **non-trivially**, the
`N`-fixed Hom layer
`Θⁱ(Γ/N, Hom_ℤ(A,D)^N) = Θⁱ(Γ/N, Hom_{ℤ[N]}(A,D))`
is a **finite** group for every `i : ℤ` (the route-B′ descent is degree-free).

This is the finite-group core of the general-`U` profinite finiteness
(`class-formations-4-2-1-1-2`, route (b)).  It is *not* a direct instance of
`tn_nakayama_tate_finite`: that theorem gives finiteness of the **full-group**
layer `Θⁱ(Γ, Hom(A,D))`, whereas here we need the `N`-fixed sub-layer over the
quotient `Γ/N`.  The naive coefficient identification `Hom(A,D)^N ≅ Hom(A^N,D^N)`
(the `homFixedRepIso` used at cofinal layers) is **false** here because `N` acts
non-trivially on `A` — this is exactly the same obstruction that appears at a
non-cofinal `U` in the profinite problem, now isolated inside a finite group.

The cofinal case (`N` acting *trivially* on `A`) is already handled by
`class-formations-4-2-1-1-1` (`finite_homFixedLayer`); this module supplies the
genuine non-trivial-`N`-action extension.  From it, the profinite general-`U`
statement follows by the coefficient reduction of `class-formations-4-2-1-1-2-2`.

## Proof route (see task notes)

Take the finite-index normal subgroup `M := N ⊓ ker(Γ → Aut A)` (acts trivially
on `A`, `M ≤ N`; every subgroup of a finite group is closed/open).  The
trivial-action layer `Θⁱ(Γ/M, Hom(A,D)^M)` is finite by `finite_homFixedLayer`
(applied to the finite group `Γ` with the discrete topology).  Relate
`Θⁱ(Γ/N, Hom(A,D)^N)` to it via a deflation/transfer whose surjectivity must be
*proved* (do NOT assume deflation surjectivity — parent notes flag it as unproven
and possibly false in negative degrees), OR reduce to the full-group finite
Tate–Nakayama via a Shapiro/coinduction identification
`Hom_{ℤ[N]}(A,D) ≅ Hom_{ℤ[Γ]}(Ind_N^Γ A, D)`.  Either way `lake build` must
succeed; this module lives in `ClassFormations` (no `CFT/Duality/` import — cycle).

The theorem statement below is faithful and final; its proof is deferred to this
task's continuation (`class-formations-4-2-1-1-2-1`).
-/

@[expose] public section

open CategoryTheory Rep TateCohomology TateCohomology

namespace ClassFieldTheory

-- Route P (p15-finite-refactor-8-2): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteRelHomTN (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α


/-- **A formation module deflates to a full-group class module.**  For a finite
topological group `Γ` (every finite group carries the discrete topology, an
`IsTopologicalGroup`), a `FormationModule D` yields `IsClassModule D` for the
whole group `Γ`: apply the layer-invariants clause of `cf:inv-map`(ii) at the
**trivial** open subgroup `U = ⊥` (`FormationModule.isClassModule_fixed`), giving
`IsClassModule (D^⊥)` over `Γ ⧸ ⊥`, then transport back along the canonical
group iso `Γ ≃* Γ ⧸ ⊥` (`QuotientGroup.quotientBot`) and the coefficient iso
`D^⊥ ≅ D` (`botLayerSourceCoeffIso`) via `isClassModule_of_mulEquiv`.

This is the coercion that lets the route-B' induction re-scope
`finite_relativeHomFixedLayer` to a `FormationModule` hypothesis while still
feeding the finite Tate–Nakayama theorem its `IsClassModule D` input. -/
-- blueprint.tex cf:axioms / cf:inv-map (ii) (`⊥`-layer of a formation module)
theorem isClassModule_of_formationModule
    {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [DiscreteTopology Γ]
    {D : Rep ℤ Γ} (fm : FormationModule D) :
    TateCohomology.IsClassModule D := by
  classical
  -- The trivial subgroup is open in the discrete finite group `Γ`.
  let U0 : OpenSubgroup Γ := ⟨(⊥ : Subgroup Γ), isOpen_discrete _⟩
  have : ((U0 : Subgroup Γ)).Normal := (inferInstance : (⊥ : Subgroup Γ).Normal)
  have : Fintype (Γ ⧸ ((U0 : Subgroup Γ))) := Fintype.ofFinite _
  have h :
      TateCohomology.IsClassModule (Rep.quotientToInvariants D ((U0 : Subgroup Γ))) :=
    fm.isClassModule_fixed U0
  exact ClassFieldTheory.isClassModule_of_mulEquiv
    (QuotientGroup.quotientBot (G := Γ)).symm
    (ContinuousCohomology.botLayerSourceCoeffIso D) h

set_option linter.unusedDecidableInType false in
/-- **Relative finite Nakayama–Tate finiteness** (`tn:nakayama-tate`, relative
`N`-fixed Hom form, finite group).  For a finite group `Γ`, a normal subgroup
`N ⊴ Γ`, a class module `D` over `Γ`, and a finitely generated ℤ-free `Γ`-module
`A` (with `N` acting possibly **non-trivially** on `A`), the `N`-fixed Hom layer
`Θⁱ(Γ/N, Hom_ℤ(A,D)^N)` is a finite group for every `i : ℤ`. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form, relative `N`-fixed layer of
-- cf:nakayama-tate-profinite; finite-group core of the general-`U` extension).
-- Long proof (≈85 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly: it is a strong induction on `|Γ|` with a faithful base
--   case and a reduction step, and the step must build the open normal subgroup `K`, the
--   quotient instances at `Γ/K`, the order decrease and the transport iso.
-- * General lemma to extract, or a construction to fix?  The f.g./free bookkeeping for `A^K`
--   (≈30 lines in port-source) is now the shared `finite_quotientToInvariants` /
--   `free_quotientToInvariants` of `FiniteLayerHomTN`; the base case is
--   `finite_relativeHomFixedLayer_faithful` and the step's iso is `homFixedReductionIso`.
--   What remains is glue specific to this induction.
-- * Strategy suboptimal or circular?  Neither: the route-B′ induction replaced a circular
--   Hochschild–Serre sandwich (see the comment in the proof); the IH is applied only at the
--   strictly smaller quotient `Γ/K`.
theorem finite_relativeHomFixedLayer
    {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [DiscreteTopology Γ]
    (N : Subgroup Γ) [N.Normal]
    (A : Rep ℤ Γ) [Module.Finite ℤ A] [Module.Free ℤ A]
    {D : Rep ℤ Γ} (fm : FormationModule D)
    (i : ℤ) :
    Finite ((_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants ((Rep.ihom A).obj D) (N : Subgroup Γ))) := by
  classical
  -- ROUTE (B′) — strong induction on the group order `|Γ| = Nat.card Γ`.
  -- Peel off the normal subgroup `K := N ⊓ ker(Γ → Aut A)` (the part of `N`
  -- acting *trivially* on `A`).  When `K ≠ ⊥`, the reduction iso
  -- `homFixedReductionIso` (Noether's third iso + the trivial-`K`-action
  -- coefficient identification) rewrites the `N`-fixed layer as the analogous
  -- layer over the strictly smaller quotient `Γ/K`, and the induction hypothesis
  -- closes the step with the deflated formation module
  -- `D^K = formationModule_fixed K fm`.  When `K = ⊥`, `N` acts *faithfully* on
  -- `A` and the faithful base case `finite_relativeHomFixedLayer_faithful`
  -- applies.  This route eliminates the former dependence on the (unprovable
  -- from its stated hypotheses) abstract Hochschild–Serre finiteness sandwich
  -- `RelativeTateNakayama.finite_fixedRep_tate_of_HS(_nonpos)`.
  -- blueprint.tex tn:nakayama-tate (finite/Hom form; route-B′ induction on |Γ|).
  suffices H : ∀ n : ℕ, ∀ (Γ : Type) [Group Γ] [Finite Γ] [DecidableEq Γ]
      [TopologicalSpace Γ] [IsTopologicalGroup Γ] [DiscreteTopology Γ]
      (N : Subgroup Γ) [N.Normal] (A : Rep ℤ Γ) [Module.Finite ℤ A] [Module.Free ℤ A]
      (D : Rep ℤ Γ), FormationModule D → ∀ (i : ℤ), Nat.card Γ ≤ n →
      Finite ((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj D) (N : Subgroup Γ))) by
    exact H (Nat.card Γ) Γ N A D fm i le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro Γ _ _ _ _ _ _ N _ A _ _ D fm i hcard
    -- `K := N ⊓ ker(Γ → Aut A)` as an open normal subgroup of the discrete `Γ`.
    let Kon : OpenNormalSubgroup Γ :=
      { toSubgroup := N ⊓ A.ρ.ker
        isOpen' := isOpen_discrete _
        isNormal' := inferInstance }
    -- Membership in `K` = simultaneously in `N` and acting trivially on `A`.
    -- Stated in applied form to sidestep the `Rep` module-instance diamond on
    -- `A.ρ g = 1` (the ker condition unfolds to the trivial-action predicate).
    have hKmem : ∀ g : Γ, g ∈ (Kon : Subgroup Γ) ↔ g ∈ N ∧ ∀ a : A, A.ρ g a = a := by
      intro g
      refine Subgroup.mem_inf.trans (and_congr_right fun _ => ?_)
      rw [MonoidHom.mem_ker]
      exact ⟨fun h a => by rw [h]; rfl, fun h => DFunLike.ext _ _ fun a => by rw [h a]; rfl⟩
    have hD : TateCohomology.IsClassModule D := isClassModule_of_formationModule fm
    by_cases hK : (Kon : Subgroup Γ) = ⊥
    · -- **Base case** `K = ⊥`: `N` acts faithfully on `A`.
      have hfaithful : ∀ g : Γ, g ∈ N → (∀ a : A, A.ρ g a = a) → g = 1 := by
        intro g hgN hgtriv
        have hmem : g ∈ (Kon : Subgroup Γ) := (hKmem g).mpr ⟨hgN, hgtriv⟩
        rw [hK, Subgroup.mem_bot] at hmem
        exact hmem
      exact finite_relativeHomFixedLayer_faithful N A hD hfaithful i
    · -- **Inductive step** `K ≠ ⊥`: peel `K` off and recurse on `Γ/K`.
      have hKN : (Kon : Subgroup Γ) ≤ N := inf_le_left
      have htriv : ∀ (u : (Kon : Subgroup Γ)) (a : A), A.ρ (u : Γ) a = a :=
        fun u a => ((hKmem (u : Γ)).mp u.2).2 a
      -- Finite discrete `Γ` is compact and totally disconnected.
      have : CompactSpace Γ := Finite.compactSpace
      have : TotallyDisconnectedSpace Γ := inferInstance
      -- Quotient-group instances for the recursion at `Γ/K`.
      have : DiscreteTopology (Γ ⧸ (Kon : Subgroup Γ)) :=
        QuotientGroup.discreteTopology (isOpen_discrete _)
      have : Fintype (Γ ⧸ (Kon : Subgroup Γ)) := Fintype.ofFinite _
      have : DecidableEq (Γ ⧸ (Kon : Subgroup Γ)) := Classical.decEq _
      -- `A^K` is finitely generated and `ℤ`-free (submodule of a f.g. free module
      -- over the PID `ℤ`): the shared lemmas of `FiniteLayerHomTN`.
      have hfinA : Module.Finite ℤ (Rep.quotientToInvariants A (Kon : Subgroup Γ)) :=
        finite_quotientToInvariants A _
      have hfreeA : Module.Free ℤ (Rep.quotientToInvariants A (Kon : Subgroup Γ)) :=
        free_quotientToInvariants A _
      -- Strict order decrease `|Γ/K| < |Γ|` (Lagrange, since `K ≠ ⊥`).
      have hlt : Nat.card (Γ ⧸ (Kon : Subgroup Γ)) < Nat.card Γ := by
        have hcardeq :=
          Subgroup.card_eq_card_quotient_mul_card_subgroup (Kon : Subgroup Γ)
        have h1 : 1 < Nat.card (Kon : Subgroup Γ) :=
          (Kon : Subgroup Γ).one_lt_card_iff_ne_bot.mpr hK
        have hqpos : 0 < Nat.card (Γ ⧸ (Kon : Subgroup Γ)) := Nat.card_pos
        rw [hcardeq]
        exact lt_mul_of_one_lt_right hqpos h1
      -- Induction hypothesis at the smaller quotient `Γ/K`, with the deflated
      -- formation module `D^K` and the reduced module `A^K`.
      have hIH := IH (Nat.card (Γ ⧸ (Kon : Subgroup Γ))) (lt_of_lt_of_le hlt hcard)
        (Γ ⧸ (Kon : Subgroup Γ)) (N.map (QuotientGroup.mk' (Kon : Subgroup Γ)))
        (Rep.quotientToInvariants A (Kon : Subgroup Γ))
        (Rep.quotientToInvariants D (Kon : Subgroup Γ))
        (formationModule_fixed (Kon : Subgroup Γ) fm) i le_rfl
      -- Transport finiteness back along the route-B′ reduction iso, relabeled by
      -- Noether's third iso `(Γ/K)/(N/K) ≃* Γ/N` via `tateCohomologyIsoOfCompatiblePair`.
      have iso := tateCohomologyIsoOfCompatiblePair
        (QuotientGroup.quotientQuotientEquivQuotient (Kon : Subgroup Γ) N hKN)
        (homFixedReductionIso A D Kon N hKN htriv) i
      exact Finite.of_equiv _ iso.symm.toLinearEquiv.toEquiv

end ClassFieldTheory
