/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.SplittingModule

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Theorem

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.TensorSes

public import CFT.RepresentationTheory.Homological.TateCohomology.HMinusTwo

public import CFT.RepresentationTheory.Homological.TateCohomology.TateConnectingReprNeg

public import CFT.RepresentationTheory.Homological.TateCohomology.TateConnectingReprNegTwo

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupCohomologyDelta

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.NakayamaMap

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.SubmoduleFree

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateExplicit


/-!
# Part 6: the explicit Nakayama map `ρ(σ) = Σ_τ c(τ,σ) mod N_G C`

This file works towards `\label{thm:finrec-explicit}` (blueprint.tex §sec:finrec):
for an inhomogeneous `2`-cocycle `c : G × G → C` representing the fundamental
class `γ ∈ Ĥ²(G, C)`, the Nakayama map `ρ` of `thm:finrec-nakayama-map` is given
on `σ mod [G,G]` by the explicit column sum

    ρ(σ̄) = Σ_{τ ∈ G} c(τ, σ)   mod N_G C.

The full identification `ν = ρ` (via the connecting-map factorisation
`ν = δ₂ ∘ δ₁` and the diagram chase through the sequences (S1)–(S4)) depends on
the Nakayama map `ρ` and the invariant map `inv` being available as Lean
declarations (`finrec-1-1`, `finrec-1-2`), and on the Tate connecting maps of the
sequences (S1),(S4).  Those pieces are formalised in follow-up tasks
(`finrec-3-1`, `finrec-3-2`, `finrec-3-3`).

The self-contained ingredient formalised here is the **`G`-invariance** of the
column sum, i.e. `Σ_τ c(τ, σ) ∈ Cᴳ` (the "separate lemma" of
`rem:finrec-explicit-lean`), proved directly from the inhomogeneous `2`-cocycle
relation (Mathlib `groupCohomology.mem_cocycles₂_def`).
-/

@[expose] public section

open Finset groupCohomology CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ClassFieldTheory

-- The source carried a file-level `attribute [local instance] Fintype.ofFinite`, which the port
-- standard (rule 1) forbids; a named `local instance` is `instanceReducible`, so the statements
-- stay defeq-interchangeable with the `Fintype.ofFinite _` spelling (TechDebt.md §21).
noncomputable local instance instFintypeOfFiniteExplicit (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α


variable {G : Type} [Group G] [Finite G] [DecidableEq G]
variable (C : Rep ℤ G) (c : cocycles₂ C)

/-- The **column sum** `Σ_{τ ∈ G} c(τ, σ) ∈ C` attached to a fixed `σ ∈ G`.
This is the representative appearing on the right-hand side of the explicit
formula `ρ(σ̄) = Σ_τ c(τ, σ) mod N_G C` of `thm:finrec-explicit`. -/
-- blueprint.tex thm:finrec-explicit (the sum `Σ_τ c(τ,σ)`)
noncomputable def cocycleColumnSum (σ : G) : C.V := ∑ τ : G, c.1 (τ, σ)

omit [DecidableEq G] in
/-- **`Σ_τ c(τ, σ) ∈ Cᴳ`**: the column sum is `G`-invariant.  This is the
"separate lemma" of `rem:finrec-explicit-lean`, and the reason the explicit
formula lands in `Cᴳ / N_G C`.  It is a direct consequence of the inhomogeneous
`2`-cocycle relation `ρ_g c(τ,σ) = c(gτ,σ) − c(g,τσ) + c(g,τ)`: summing over `τ`
the two `c(g, -)` terms telescope (reindex by `Equiv.mulRight σ`) and the
`c(gτ,σ)` term reindexes (by `Equiv.mulLeft g`) back to `Σ_τ c(τ,σ)`. -/
-- blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean (Σ_τ c(τ,σ) ∈ Cᴳ)
lemma cocycleColumnSum_isInvariant (σ g : G) :
    C.ρ g (cocycleColumnSum C c σ) = cocycleColumnSum C c σ := by
  rw [cocycleColumnSum]
  rw [map_sum]
  -- Per-term cocycle relation, from `mem_cocycles₂_def` at `(g, τ, σ)`.
  have hrel : ∀ τ : G,
      C.ρ g (c.1 (τ, σ)) = c.1 (g * τ, σ) - c.1 (g, τ * σ) + c.1 (g, τ) := by
    intro τ
    have h := (mem_cocycles₂_def (A := C) c.1).1 c.2 g τ σ
    apply eq_of_sub_eq_zero
    rw [show C.ρ g (c.1 (τ, σ)) - (c.1 (g * τ, σ) - c.1 (g, τ * σ) + c.1 (g, τ))
          = C.ρ g (c.1 (τ, σ)) - c.1 (g * τ, σ) + c.1 (g, τ * σ) - c.1 (g, τ) from by abel]
    exact h
  rw [Finset.sum_congr rfl (fun τ _ => hrel τ)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- Reindex `Σ_τ c(gτ,σ) = Σ_τ c(τ,σ)` and `Σ_τ c(g, τσ) = Σ_τ c(g, τ)`.
  have h1 : ∑ τ : G, c.1 (g * τ, σ) = ∑ τ : G, c.1 (τ, σ) :=
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have h2 : ∑ τ : G, c.1 (g, τ * σ) = ∑ τ : G, c.1 (g, τ) :=
    Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun _ => rfl)
  rw [h1, h2]
  abel

/-! ## The connecting-map composite `ν = δ₂ ∘ δ₁`

We now assemble the auxiliary map

    ν = δ₂ ∘ δ₁ : Gᵃᵇ = Ĥ⁻²(G,ℤ) → Ĥ⁻¹(G,I_G) → Ĥ⁰(G,C) = C^G/N_G C

of `rem:finrec-explicit-lean` as the composite of the two Tate connecting maps of
the sequences

    (S1)   0 → I_G → ℤ[G] →^ε ℤ → 0,
    (S4)   0 → C → C(γ) →^φ I_G → 0,

with `I_G = ker ε` the augmentation ideal.  Both sequences and their
short-exactness are already provided by `CFT/TateNakayama/Theorem.lean`
(`splittingSes1`, `splittingSes2`, and the shared middle term
`splitAugIdeal = I_G`); the Tate connecting map `δ = tateδ` and the identification
`Ĥ⁻²(G,ℤ) ≅ Gᵃᵇ` are the Foundations re-exports.  We do not re-derive any of
these here — this file only glues them into the composite `ν`.

Being a composite of connecting homomorphisms of Tate cohomology, `ν` is
automatically a `ℤ`-linear map (a `ModuleCat ℤ` morphism), hence a well-defined
group homomorphism on `Gᵃᵇ`; proofs of its *properties* (the diagram chase
`inv (ν(σ̄) ∪ δχ) = χ(σ)` and the identification `ν = ρ`) are deferred to
`finrec-3-2` / `finrec-3-3`. -/

/-- `δ₁`: the Tate connecting map of the augmentation sequence (S1)
`0 → I_G → ℤ[G] → ℤ → 0` in Tate degree `-2`,
`δ₁ : Ĥ⁻²(G,ℤ) → Ĥ⁻¹(G,I_G)`.  Thin specialisation of
`TateCohomology.δ` to `TateCohomology.splittingSes1_shortExact`. -/
-- blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean (δ₁ of (S1))
@[implicit_reducible] noncomputable def deltaOne :
    tateCohomology (Rep.trivial ℤ G ℤ) (-2) ⟶
      tateCohomology (TateCohomology.splitAugIdeal (G := G)) (-1) :=
  TateCohomology.δ (TateCohomology.splittingSes1_shortExact (G := G)) (-2)

/-- `δ₂`: the Tate connecting map of the splitting-module sequence (S4)
`0 → C → C(γ) → I_G → 0` in Tate degree `-1`,
`δ₂ : Ĥ⁻¹(G,I_G) → Ĥ⁰(G,C)`.  Thin specialisation of
`TateCohomology.δ` to `TateCohomology.splittingSes2_shortExact`. -/
-- blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean (δ₂ of (S4))
@[implicit_reducible] noncomputable def deltaTwo :
    tateCohomology (TateCohomology.splitAugIdeal (G := G)) (-1) ⟶
      tateCohomology C 0 :=
  TateCohomology.δ (TateCohomology.splittingSes2_shortExact C c) (-1)

/-- The composite `ν = δ₂ ∘ δ₁` as a `ModuleCat ℤ` morphism
`Ĥ⁻²(G,ℤ) → Ĥ⁰(G,C)`.  This is the Tate-cohomology incarnation of the Nakayama
map `ν` of `rem:finrec-explicit-lean`, prior to identifying the source
`Ĥ⁻²(G,ℤ)` with `Gᵃᵇ`. -/
-- blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean (ν = δ₂∘δ₁)
@[implicit_reducible] noncomputable def nuTate :
    tateCohomology (Rep.trivial ℤ G ℤ) (-2) ⟶
      tateCohomology C 0 :=
  deltaOne (G := G) ≫ deltaTwo C c

/-- **Reciprocity identification `Ĥ⁻²(G,ℤ) ≅ Gᵃᵇ` (finrec convention).**

`TateCohomology.tateHNegTwoIsoAbelianization` (`foundations:H-2-ab`, Prop. 1.20)
faithfully implements Mathlib's *homological* identification `H₁(G,ℤ) ≅ Gᵃᵇ`
(`groupHomology.H1AddEquivOfIsTrivial`, `single g ↦ g`).  Mathlib's degree-1
homology differential carries the built-in inverse convention
`d₁₀ (single g a) = ρ g⁻¹ a − a` (`groupHomology.d₁₀_single`).  Consequently the
Tate connecting map `δ₁` sends the class of `single σ` to `[σ⁻¹ − 1]` rather than
`[σ − 1]` (see `negTwoSeamBottomMap_singleOneCycle` and the "Inverse subtlety"
note below).

The *reciprocity* map `ρ` of `thm:finrec-nakayama-map` (cup product with the
fundamental class `γ`) fixes a definite σ/σ⁻¹ convention: the blueprint's
explicit formula is `ρ(σ̄) = Σ_τ c(τ,σ)` (**not** `Σ_τ c(τ,σ⁻¹)`).  Reconciling
the two forces the reciprocity identification used by the connecting-map
composite `ν` to send `σ̄` to the class represented by `single σ⁻¹`, i.e. to
compose the raw Mathlib identification with the inversion automorphism of `Gᵃᵇ`.
On the additive `ℤ`-module `Gᵃᵇ = Additive (Group.Abelianization G)`, group inversion
`x ↦ x⁻¹` is exactly negation `x ↦ -x`
(`Additive.ofMul (Group.Abelianization.of σ⁻¹) = -Additive.ofMul (Group.Abelianization.of σ)`),
so the inversion automorphism is `LinearEquiv.neg ℤ`.

With this convention `δ₁(recipAbelianizationIso.inv σ̄) = δ₁([single σ⁻¹])
= [σ⁻¹⁻¹ − 1] = [σ − 1] = augEltCoinvKer σ`, so the δ₁ formula
`deltaOne_augElt` is provable *as stated*, `ν(σ̄) = δ₂([σ − 1]) = [Σ_τ c(τ,σ)]`
(`nu_eq_columnSumClass`), and the headline `finrec_explicit :
ρ(σ̄) = Σ_τ c(τ,σ)` is faithful to the blueprint.  The σ/σ⁻¹ flip is a pure
Mathlib low-degree-homology convention artifact and is absorbed here, at the
finrec reciprocity identification, without altering the faithful Foundations
statement of `foundations:H-2-ab`. -/
-- blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean (reciprocity id Ĥ⁻²≅Gᵃᵇ)
@[implicit_reducible] noncomputable def recipAbelianizationIso :
    tateCohomology (Rep.trivial ℤ G ℤ) (-2) ≅
      ModuleCat.of ℤ (Additive (Group.Abelianization G)) :=
  TateCohomology.tateHNegTwoIsoAbelianization G ≪≫
    (LinearEquiv.neg ℤ : Additive (Group.Abelianization G) ≃ₗ[ℤ]
      Additive (Group.Abelianization G)).toModuleIso

/-- **`ν = δ₂ ∘ δ₁ : Gᵃᵇ → Ĥ⁰(G,C)`** (`rem:finrec-explicit-lean`).  The
connecting-map composite `nuTate`, with its source `Ĥ⁻²(G,ℤ)` identified with the
abelianisation `Gᵃᵇ = Additive (Group.Abelianization G)` via the finrec reciprocity
identification `recipAbelianizationIso` (the Mathlib identification
`tateHNegTwoIsoAbelianization` composed with the inversion automorphism of `Gᵃᵇ`;
see its docstring for why the inversion is the faithful convention).  As a
composite of Tate connecting homomorphisms it is automatically a `ℤ`-linear
(hence group) homomorphism on `Gᵃᵇ`. -/
-- blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean (ν on Gᵃᵇ)
@[implicit_reducible] noncomputable def nu :
    ModuleCat.of ℤ (Additive (Group.Abelianization G)) ⟶
      tateCohomology C 0 :=
  (recipAbelianizationIso (G := G)).inv ≫ nuTate C c

/-- Unfolding lemma: `ν = δ₂ ∘ δ₁` post-composed with the reciprocity
identification `Gᵃᵇ ≅ Ĥ⁻²(G,ℤ)` (`recipAbelianizationIso`). -/
lemma nu_eq :
    nu C c = (recipAbelianizationIso (G := G)).inv ≫
      deltaOne (G := G) ≫ deltaTwo C c := rfl

/-- Unfolding lemma: `ν`'s Tate-cohomology part is the raw composite of the two
Tate connecting maps `δ₁`, `δ₂`. -/
lemma nuTate_eq :
    nuTate C c = deltaOne (G := G) ≫ deltaTwo C c := rfl

/-! ## The δ₁ cochain formula `δ₁(σ̄) = [σ − 1]`

The first Tate connecting map `δ₁ = deltaOne` of the augmentation sequence
(S1) `0 → I_G → ℤ[G] →ε ℤ → 0` in Tate degree `-2 → -1` sends the class of
`σ̄ ∈ Ĥ⁻²(G,ℤ) = Gᵃᵇ` (read via `tateHNegTwoIsoAbelianization`) to the class of
`σ − 1 = augElt σ ∈ I_G` in `Ĥ⁻¹(G,I_G) = ₙI_G / I_G² ` (read via the concrete
norm-kernel description `tateCohomologyNegOneIsoKerNorm` / the norm
`normCoinvariantsToInvariants`).  See blueprint.tex §sec:finrec,
`rem:finrec-explicit-lean`. -/

omit [DecidableEq G] in
/-- **Converse norm-kernel packing.** For any `A : Rep ℤ G` and `x : A.V` with
`∑_{σ∈G} ρ σ x = 0`, the coinvariants class `[x]` lies in the kernel of the norm
`N_G : A_G → Aᴳ` (`normCoinvariantsToInvariants`).  This is the converse of
`groupCohomology.sum_rho_eq_zero_of_normCoinvariants_eq_zero`, stated on a general `A`
so the `Rep ℤ` module diamond on the concrete kernel `I_G` never intervenes. -/
-- blueprint.tex foundations:tate-def (`∑_σ σ·x = 0 ⇒ [x] ∈ ₙA`)
lemma normCoinvariants_mk_eq_zero_of_sum_rho {k : Type} [CommRing k] (A : Rep k G) (x : A)
    (h : ∑ σ : G, A.ρ σ x = 0) :
    (TateCohomology.normCoinvariantsToInvariants A).hom
        (((Rep.coinvariantsMk k G).app A).hom x) = 0 := by
  refine Subtype.ext ?_
  rw [ZeroMemClass.coe_zero]
  have hh := h
  rw [← LinearMap.sum_apply] at hh
  exact hh

/-- The class of `σ − 1 = augElt σ` in `Ĥ⁻¹(G,I_G) = tateCohomology I_G (-1)`,
obtained by transporting the concrete norm-kernel representative through
`tateCohomologyNegOneIsoKerNorm.inv`: the coinvariants class `[σ − 1] ∈ (I_G)_G`
lies in the kernel of the norm `N_G : (I_G)_G → (I_G)ᴳ`
(`normCoinvariantsToInvariants`).  The kernel
membership `N_G(σ − 1) = 0` is checked after the injective inclusion
`kernel.ι : I_G ↪ ℤ[G]`: `∑_g g·(σ − 1) = ∑_g (single (gσ) 1 − single g 1) = 0`
(reindex by `g ↦ gσ`).  This is the target value of the δ₁ formula. -/
-- blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean (`[σ − 1] ∈ Ĥ⁻¹(G,I_G)`)
noncomputable def augEltCoinvKer (σ : G) :
    tateCohomology (TateCohomology.splitAugIdeal (G := G)) (-1) :=
  (TateCohomology.tateCohomologyNegOneIsoKerNorm
      (TateCohomology.splitAugIdeal (G := G))).inv.hom
  ⟨((Rep.coinvariantsMk ℤ G).app (TateCohomology.splitAugIdeal (G := G))).hom
      (TateCohomology.augElt σ),
    normCoinvariants_mk_eq_zero_of_sum_rho _ _ <| by
      apply (Rep.mono_iff_injective
        (kernel.ι (TateCohomology.splittingAug (G := G)))).1 inferInstance
      rw [map_zero, map_sum]
      have hterm : ∀ g : G,
          (kernel.ι (TateCohomology.splittingAug (G := G))).hom
              ((TateCohomology.splitAugIdeal (G := G)).ρ g (TateCohomology.augElt σ))
            = MonoidAlgebra.single (g * σ) 1 - MonoidAlgebra.single g 1 := by
        intro g
        rw [Rep.hom_comm_apply, TateCohomology.leftRegular_ρ_augElt_ι]
      rw [Finset.sum_congr rfl (fun g _ => hterm g), Finset.sum_sub_distrib]
      have h1 : ∑ g : G, MonoidAlgebra.single (g * σ) (1 : ℤ) = ∑ g : G, MonoidAlgebra.single g 1 :=
        Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun _ => rfl)
      rw [h1, sub_self]⟩

/-- **The source class `[σ − 1] ∈ Ĥ⁻¹(G, I_G)` of the δ₂ formula**
(`thm:finrec-explicit`, blueprint.tex §sec:finrec / `rem:finrec-explicit-lean`),
the diamond-robust concrete representative read through
`TateCohomology.tateCohomologyNegOneIsoKerNorm (splitAugIdeal)`
(`Ĥ⁻¹(G,I_G) ≅ ₙI_G / I_G²`): the coinvariants class `[σ − 1]` of
`TateCohomology.augElt σ`, packaged with the kernel-membership proof
`N_G (σ − 1) = 0`.  This is definitionally `augEltCoinvKer σ` above (which already
solves the `Module ℤ ↥splitAugIdeal` diamond at the `ModuleCat.of`/anonymous-
constructor interface by routing the membership through the general-`A` lemma
`normCoinvariants_mk_eq_zero_of_sum_rho`, so the concrete `I_G`-module diamond
`AddCommGroup.toIntModule` vs `splitAugIdeal.hV2` never intervenes); this alias
exposes it under the deliverable name used by the δ₂ formula `deltaTwo_columnSum`
(`finrec-3-3-2-1-2-2`). -/
-- blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean ([σ − 1] ∈ Ĥ⁻¹(G,I_G))
@[implicit_reducible] noncomputable def augNegOneClass (σ : G) :
    tateCohomology (TateCohomology.splitAugIdeal (G := G)) (-1) :=
  augEltCoinvKer σ

/-! ### Concrete `-2 → -1` seam bottom value on the explicit `σ`-cycle

`finrec-3-3-2-1-1-3`.  We compute the concrete Foundations `-2 → -1` seam bottom
map `TateCohomology.negTwoSeamBottomMap` of the augmentation sequence (S1)
(`hS = splittingSes1_shortExact`, whose `X₃ = Rep.trivial ℤ G ℤ`,
`X₂ = ℤ[G] = leftRegular`, `X₁ = splitAugIdeal = I_G`) on the explicit `1`-cycle
`z_σ = singleOneCycle σ` whose underlying chain is `Finsupp.single σ (1 : ℤ)`.

**Inverse subtlety (recorded for the assembly task `finrec-3-3-2-1-1-4`).**
With Mathlib's homological convention `d₁₀ (single g a) = ρ g⁻¹ a − a`
(`groupHomology.d₁₀_single`), the honest `δ`-recipe value on `z_σ` is the class
of `augElt σ⁻¹ = σ⁻¹ − 1`, **not** `augElt σ = σ − 1`.  Concretely, the natural
termwise section-lift of `z_σ` is `c = single σ (single 1 1) ∈ G →₀ ℤ[G]`, and
`d₁₀ c = ρ σ⁻¹ (single 1 1) − single 1 1 = single σ⁻¹ 1 − single 1 1`
`= (kernel.ι) (augElt σ⁻¹)`, so the pull-back along `S.f` is `augElt σ⁻¹`.  In
the coinvariants `(I_G)_G` one has `[augElt σ] = −[augElt σ⁻¹]`
(`ρ σ⁻¹ (augElt σ) = −augElt σ⁻¹`), so equivalently the value is `−[augElt σ]`.
Hence the deliverable spelling `[augElt σ]` is obtained on the `σ⁻¹`-cycle
(`negTwoSeamBottomMap_singleOneCycle_inv`); the `-4` assembly must feed the seam
bottom map the cycle matching the source representative of `σ̄` accordingly.

**Resolution (`finrec-3-3-2-1-1-5`).**  The σ/σ⁻¹ flip is absorbed by the finrec
reciprocity identification `recipAbelianizationIso` (= Mathlib's
`tateHNegTwoIsoAbelianization` composed with the inversion automorphism of
`Gᵃᵇ`, i.e. `LinearEquiv.neg ℤ`).  Its `.inv` sends `σ̄` to the class of
`single σ⁻¹`, so `δ₁(recipAbelianizationIso.inv σ̄) = [σ⁻¹⁻¹ − 1] = [σ − 1]`
and `deltaOne_augElt : δ₁(σ̄) = augEltCoinvKer σ` holds as stated.  Concretely the
`-4` assembly feeds `negTwoSeamBottomMap` the `σ⁻¹`-cycle
(`negTwoSeamBottomMap_singleOneCycle_inv`) after unfolding
`recipAbelianizationIso.inv = neg.inv ≫ tateHNegTwoIsoAbelianization.inv` and
`neg.inv σ̄ = -σ̄ = Additive.ofMul (Group.Abelianization.of σ⁻¹)`. -/

/-- The explicit `1`-cycle `z_σ ∈ cycles₁ (Rep.trivial ℤ G ℤ)` whose underlying
chain is `Finsupp.single σ (1 : ℤ)`.  Since `X₃ = splittingSes1.X₃` is the trivial
module, `∂₁ z_σ = 0` is automatic (`single_mem_cycles₁_iff`, `ρ σ 1 = 1`). -/
-- blueprint.tex thm:finrec-explicit (source `1`-cycle representative of σ̄, deg -2)
noncomputable def singleOneCycle (σ : G) :
    groupHomology.cycles₁ (TateCohomology.splittingSes1 (G := G)).X₃ :=
  ⟨Finsupp.single σ (1 : ℤ), by
    refine (groupHomology.single_mem_cycles₁_iff
      (A := (TateCohomology.splittingSes1 (G := G)).X₃) σ
      ((1 : ℤ) : (Rep.trivial ℤ G ℤ).V)).mpr ?_
    change (Rep.trivial ℤ G ℤ).ρ σ (1 : ℤ) = (1 : ℤ)
    rw [Rep.trivial_ρ_apply]⟩

omit [Finite G] [DecidableEq G] in
@[simp] lemma singleOneCycle_coe (σ : G) :
    (singleOneCycle (G := G) σ).1 = Finsupp.single σ (1 : ℤ) := rfl

omit [DecidableEq G] in
/-- **Concrete `-2 → -1` seam bottom value on `z_σ` (`finrec-3-3-2-1-1-3`).**
The Foundations seam bottom map `negTwoSeamBottomMap` of (S1) evaluated on the
explicit `σ`-cycle has underlying coinvariants class `[augElt σ⁻¹] = [σ⁻¹ − 1]`
(see the inverse subtlety above).  Proved via the lift-independence lemma
`TateCohomology.negTwoSeamPullback_mk_eq` with the convenient lift
`c = single σ (single 1 1)` and pull-back `d = augElt σ⁻¹`. -/
-- blueprint.tex thm:finrec-explicit (δ, deg -2 → -1; seam bottom on z_σ)
lemma negTwoSeamBottomMap_singleOneCycle (σ : G) :
    (TateCohomology.negTwoSeamBottomMap
        (TateCohomology.splittingSes1_shortExact (G := G))
        (singleOneCycle σ)).1
      = ((Rep.coinvariantsMk ℤ G).app (TateCohomology.splitAugIdeal (G := G))).hom
          (TateCohomology.augElt σ⁻¹) := by
  -- `negTwoSeamBottomMap _ z = ⟨mk (negTwoSeamPullback _ z), _⟩` by definition; the
  -- packaged `(coinvariantsMk ℤ G).app`-form on the RHS avoids the `I_G`-module
  -- diamond (`AddCommGroup.toIntModule` vs `splitAugIdeal.hV2`).
  refine (TateCohomology.negTwoSeamPullback_mk_eq
    (TateCohomology.splittingSes1_shortExact (G := G)) (singleOneCycle σ)
    (c := Finsupp.single σ (MonoidAlgebra.single (1 : G) (1 : ℤ)))
    (d := TateCohomology.augElt σ⁻¹) ?_ ?_).symm
  · -- `mapRange ε c = z.1 = single σ 1`.
    change Finsupp.mapRange.linearMap
        (TateCohomology.splittingSes1 (G := G)).g.hom.toLinearMap
        (Finsupp.single σ (MonoidAlgebra.single (1 : G) (1 : ℤ)))
      = (singleOneCycle (G := G) σ).1
    rw [singleOneCycle_coe, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    congr 1
    change (TateCohomology.splittingAug (G := G)).hom (MonoidAlgebra.single (1 : G) (1 : ℤ)) = 1
    rw [TateCohomology.splittingAug_hom_apply, MonoidAlgebra.coeff_single,
      Finsupp.linearCombination_single]
    simp
  · -- `S.f (augElt σ⁻¹) = d₁₀ c`.
    change (TateCohomology.splittingSes1 (G := G)).f.hom (TateCohomology.augElt σ⁻¹)
      = (groupHomology.d₁₀ (TateCohomology.splittingSes1 (G := G)).X₂).hom
          (Finsupp.single σ (MonoidAlgebra.single (1 : G) (1 : ℤ)))
    rw [groupHomology.d₁₀_single]
    change (kernel.ι (TateCohomology.splittingAug (G := G))).hom
        (TateCohomology.augElt σ⁻¹)
      = (Rep.leftRegular ℤ G).ρ σ⁻¹ (MonoidAlgebra.single (1 : G) (1 : ℤ))
          - MonoidAlgebra.single (1 : G) (1 : ℤ)
    rw [TateCohomology.augElt_ι,
      show (Rep.leftRegular ℤ G).ρ σ⁻¹ = Representation.ofMulAction ℤ G G σ⁻¹ from rfl,
      Representation.ofMulAction_single]
    simp

omit [DecidableEq G] in
/-- **Deliverable spelling `[augElt σ]`.**  On the `σ⁻¹`-cycle the seam bottom
map yields the coinvariants class `[augElt σ] = [σ − 1]` exactly.  Immediate from
`negTwoSeamBottomMap_singleOneCycle` at `σ⁻¹` and `σ⁻¹⁻¹ = σ`. -/
-- blueprint.tex thm:finrec-explicit (δ, deg -2 → -1; `[σ − 1]` on the σ⁻¹-cycle)
lemma negTwoSeamBottomMap_singleOneCycle_inv (σ : G) :
    (TateCohomology.negTwoSeamBottomMap
        (TateCohomology.splittingSes1_shortExact (G := G))
        (singleOneCycle σ⁻¹)).1
      = ((Rep.coinvariantsMk ℤ G).app (TateCohomology.splitAugIdeal (G := G))).hom
          (TateCohomology.augElt σ) := by
  rw [negTwoSeamBottomMap_singleOneCycle, inv_inv]

/-- The explicit `1`-cycle `z_σ ∈ Z₁(G, ℤ)` (trivial module `ℤ`) whose
underlying inhomogeneous `1`-chain is `Finsupp.single σ (1 : ℤ) : G →₀ ℤ`.
Since `ℤ` is a trivial `G`-module the boundary `∂₁` vanishes identically, so the
cycle condition is automatic (`groupHomology.cycles₁_eq_top_of_isTrivial`).  This
is the explicit representative of the abstract class `σ̄ ∈ Ĥ⁻²(G,ℤ) = H₁(G,ℤ)`. -/
-- blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean (H₁ representative of σ̄)
noncomputable def h1CycleSingle (σ : G) :
    groupHomology.cycles₁ (Rep.trivial ℤ G ℤ) :=
  ⟨Finsupp.single σ (1 : ℤ), by
    rw [groupHomology.cycles₁_eq_top_of_isTrivial]; trivial⟩

omit [Finite G] [DecidableEq G] in
@[simp] lemma h1CycleSingle_coe (σ : G) :
    (h1CycleSingle (G := G) σ).1 = Finsupp.single σ (1 : ℤ) := rfl

omit [Finite G] [DecidableEq G] in
/-- **H₁ representative of `σ̄`** (`thm:finrec-explicit`, blueprint.tex §sec:finrec /
`rem:finrec-explicit-lean`).  Under the inverse of Mathlib's trivial-module
identification `H₁(G,ℤ) ≃+ Gᵃᵇ ⊗[ℤ] ℤ` (`groupHomology.H1AddEquivOfIsTrivial`),
composed with the right-unitor `TensorProduct.rid`, the class
`σ̄ = Additive.ofMul (Group.Abelianization.of σ) ∈ Gᵃᵇ` is represented by the explicit
`1`-cycle `[Finsupp.single σ 1] = groupHomology.H1π (h1CycleSingle σ)`.

This is exactly the H₁ side of the `-2 → -1` concrete seam feeding
`TateCohomology.tateNegTwoSeamBottom` in the δ₁ formula assembly
(`finrec-3-3-2-1-1-4`).  It repackages `H1AddEquivOfIsTrivial_symm_tmul` (with
module scalar `a = (1 : ℤ)`) through the right-unitor. -/
-- blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean (H₁ representative of σ̄)
theorem H1AddEquivOfIsTrivial_symm_ofMul (σ : G) :
    (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).symm
        ((TensorProduct.rid ℤ (Additive (Group.Abelianization G))).symm
          (Additive.ofMul (Group.Abelianization.of σ)))
      = groupHomology.H1π (Rep.trivial ℤ G ℤ) (h1CycleSingle σ) := by
  rw [TensorProduct.rid_symm_apply,
    groupHomology.H1AddEquivOfIsTrivial_symm_tmul]
  exact congrArg _ (Subtype.ext (h1CycleSingle_coe σ).symm)

/-! ### σ̄ as an explicit complete-resolution `1`-cocycle (`finrec-3-2-5-2-1-1-1`)

The low-degree cup formula `groupCohomology.tateCup_explicit_pNegTwo_q1` consumes the
class `σ̄ ∈ Ĥ⁻²(G,ℤ)` in the *complete-resolution* presentation `groupCohomology.tateNegClass`
(the `TateNegModel` route through `reduceCycle`/`groupHomology.π`), whereas the
finrec reciprocity identification `recipAbelianizationIso` produces it in the
*homological* presentation `H₁(G,ℤ) ≅ Gᵃᵇ` (`tateHNegTwoIsoAbelianization`
composed with inversion `LinearEquiv.neg ℤ`).  Here we give the explicit
complete-resolution cocycle `x` and prove the bridge equating the two
presentations. -/

/-- **Explicit complete-resolution `1`-cocycle representing `σ̄`**
(`finrec-3-2-5-2-1-1-1`, blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean).
The `G`-equivariant value function `τ ↦ [ (τ 0)⁻¹ * τ 1 = σ⁻¹ ]` on `Fin 2 → G`,
valued in the trivial module `ℤ`.  Its `reduce` is the inhomogeneous `1`-chain
`single (fun _ => σ⁻¹) 1` (see `reduce_sigmaBarCocycle`), i.e. the
complete-resolution representative of the class of `single σ⁻¹` — the finrec
`σ⁻¹`-convention representative of `σ̄`.  Equivariance holds because
`((g·τ) 0)⁻¹ * (g·τ) 1 = (τ 0)⁻¹ * τ 1` and `ℤ` is a trivial module. -/
-- blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean (complete-resolution cocycle of σ̄)
noncomputable def sigmaBarCocycle (σ : G) :
    Rep.EquivariantValueFun (Rep.trivial ℤ G ℤ) (Fin 2 → G) :=
  ⟨fun τ => if (τ 0)⁻¹ * τ 1 = σ⁻¹ then (1 : ℤ) else 0, by
    intro g τ
    have hpt : ∀ j, (g • τ) j = g * τ j := fun _ => rfl
    change (if ((g • τ) 0)⁻¹ * (g • τ) 1 = σ⁻¹ then (1 : ℤ) else 0)
        = (Rep.trivial ℤ G ℤ).ρ g (if (τ 0)⁻¹ * τ 1 = σ⁻¹ then (1 : ℤ) else 0)
    rw [Rep.trivial_ρ_apply]
    simp only [hpt]
    rw [show (g * τ 0)⁻¹ * (g * τ 1) = (τ 0)⁻¹ * τ 1 by group]⟩

omit [Finite G] in
/-- The value function of `sigmaBarCocycle σ` is the indicator `τ ↦ [(τ 0)⁻¹ τ 1 = σ⁻¹]`. -/
lemma sigmaBarCocycle_apply (σ : G) (τ : Fin 2 → G) :
    (sigmaBarCocycle σ : (Fin 2 → G) → ℤ) τ
      = if (τ 0)⁻¹ * τ 1 = σ⁻¹ then (1 : ℤ) else 0 :=
  rfl

omit [Finite G] in
/-- The underlying value function of `sigmaBarCocycle` on a basis section tuple
`Fin.partialProd y` (`y : Fin 1 → G`) is the indicator `[y 0 = σ⁻¹]`, which is
exactly `single (fun _ => σ⁻¹) 1` read at `y`. -/
-- blueprint.tex thm:finrec-explicit (value of σ̄ cocycle on section tuples)
lemma sigmaBarCocycle_partialProd (σ : G) (y : Fin 1 → G) :
    (sigmaBarCocycle σ : (Fin 2 → G) → ℤ) (Fin.partialProd y)
      = (Finsupp.single (fun _ : Fin 1 => σ⁻¹) (1 : ℤ)) y := by
  rw [sigmaBarCocycle_apply]
  have hdiff : (Fin.partialProd y 0)⁻¹ * Fin.partialProd y 1 = y 0 := by
    have h := Fin.partialProd_right_inv y (0 : Fin 1)
    simpa using h
  rw [hdiff, Finsupp.single_apply]
  by_cases h : y 0 = σ⁻¹
  · rw [ite_eq_left h, ite_eq_left (by funext i; fin_cases i; exact h.symm)]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (by rw [← hc]))]

/-- **`reduce` of the σ̄ cocycle is `single (fun _ => σ⁻¹) 1`**
(`finrec-3-2-5-2-1-1-1`).  The `TateNegModel` reduction of `sigmaBarCocycle σ` is
the inhomogeneous `1`-chain `single (fun _ => σ⁻¹) 1`.  Immediate from
`reduce_apply_single_sum` and `sigmaBarCocycle_partialProd`. -/
-- blueprint.tex thm:finrec-explicit (reduce σ̄ cocycle = single σ⁻¹)
lemma reduce_sigmaBarCocycle (σ : G) :
    TateCohomology.reduce (Rep.trivial ℤ G ℤ) 1 (sigmaBarCocycle σ)
      = Finsupp.single (fun _ : Fin 1 => σ⁻¹) (1 : ℤ) := by
  rw [TateCohomology.reduce_apply_single_sum]
  rw [Finset.sum_congr rfl (fun y _ => by rw [sigmaBarCocycle_partialProd σ y])]
  exact Finsupp.univ_sum_single _

/-- **The σ̄ cocycle is a complete-resolution cocycle** (`finrec-3-2-5-2-1-1-1`).
Via `reduce_d_eq_zero_iff` this is the vanishing of the inhomogeneous chain
differential on `reduce (sigmaBarCocycle σ) = single (fun _ => σ⁻¹) 1`, which
holds because `ℤ` is a trivial module (the leading face and the single
`contractNth` face cancel on the empty tuple). -/
-- blueprint.tex thm:finrec-explicit (σ̄ cocycle satisfies the cocycle condition)
lemma sigmaBarCocycle_isCocycle (σ : G) :
    TateCohomology.IsCompleteResolutionCocycle (Rep.trivial ℤ G ℤ) 1
      (sigmaBarCocycle σ) := by
  rw [← TateCohomology.reduce_d_eq_zero_iff, reduce_sigmaBarCocycle]
  have hnext : (ComplexShape.down ℕ).next 1 = 0 :=
    ComplexShape.next_eq' (ComplexShape.down ℕ) rfl
  rw [hnext, groupHomology.inhomogeneousChains.d_def,
    groupHomology.inhomogeneousChains.d_single, Fin.sum_univ_one]
  simp only [Representation.trivial_apply, Fin.val_zero, zero_add, pow_one, neg_one_smul]
  rw [show (fun i : Fin 0 => (fun _ : Fin 1 => σ⁻¹) i.succ)
        = Fin.contractNth 0 (· * ·) (fun _ : Fin 1 => σ⁻¹) from Subsingleton.elim _ _]
  rw [add_neg_cancel]

set_option backward.isDefEq.respectTransparency.types false in
/-- **Bridge: `recipAbelianizationIso.inv σ̄` is `tateNegClass` of the σ̄ cocycle**
(`finrec-3-2-5-2-1-1-1`, blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean).
The two presentations of `σ̄ ∈ Ĥ⁻²(G,ℤ)` agree: the finrec reciprocity
identification `recipAbelianizationIso.inv` (the homological `H₁ ≅ Gᵃᵇ` route
through `tateHNegTwoIsoAbelianization`, composed with inversion `LinearEquiv.neg ℤ`)
sends `σ̄` to the same class as the complete-resolution builder
`groupCohomology.tateNegClass` on the explicit cocycle `sigmaBarCocycle σ`.

Both routes factor through the resolution-independence iso
`tateCohomologyIsoGroupHomology (-2) 1 : Ĥ⁻²(G,ℤ) ≅ H₁(G,ℤ)`; the `σ⁻¹`
convention absorbed by `LinearEquiv.neg ℤ` matches the `single σ⁻¹` representative
(`H1AddEquivOfIsTrivial_symm_ofMul` at `σ⁻¹`), and
`reduce (sigmaBarCocycle σ) = single (fun _ => σ⁻¹) 1 = (chainsIso₁).inv (single σ⁻¹ 1)`
identifies the complete-resolution cycle with the inhomogeneous cycle `single σ⁻¹`
(`reduceCycle_π_sigmaBarCocycle`). -/
-- blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean (recip.inv σ̄ = tateNegClass x)
lemma recipAbelianizationIso_inv_ofMul_eq_tateNegClass (σ : G) :
    (recipAbelianizationIso (G := G)).inv.hom (Additive.ofMul (Group.Abelianization.of σ))
      = groupCohomology.tateNegClass (Rep.trivial ℤ G ℤ) 1 (sigmaBarCocycle σ)
          (sigmaBarCocycle_isCocycle σ) := by
  -- Length (~45 lines): necessary. Two presentations of `Ĥ⁻²(G,ℤ)` (homological
  -- `H₁ ≅ Gᵃᵇ` vs the complete-resolution `tateNegClass`) are bridged by hand because no
  -- Mathlib/CFT lemma compares them; the general lemma would be that comparison for any
  -- trivial module (a `TateNegModel` API item), not a local extraction. Not circular.
  -- `-Additive.ofMul (Group.Abelianization.of σ) = Additive.ofMul (Group.Abelianization.of σ⁻¹)`.
  have hneg : Additive.ofMul (Group.Abelianization.of σ⁻¹)
      = -(Additive.ofMul (Group.Abelianization.of σ)) := by
    rw [map_inv, ofMul_inv]
  -- Source representative through `Ĥ⁻²(G,ℤ) ≅ H₁(G,ℤ)`: recip.inv σ̄ ↦ H1π (single σ⁻¹).
  have hsrc : (TateCohomology.tateCohomologyIsoGroupHomology
        (Rep.trivial ℤ G ℤ) (-2) 1 (by norm_num)).hom
        ((recipAbelianizationIso (G := G)).inv.hom (Additive.ofMul (Group.Abelianization.of σ)))
      = groupHomology.H1π (Rep.trivial ℤ G ℤ) (h1CycleSingle σ⁻¹) := by
    rw [recipAbelianizationIso, TateCohomology.tateHNegTwoIsoAbelianization]
    simp only [Iso.trans_inv, ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply]
    exact H1AddEquivOfIsTrivial_symm_ofMul σ⁻¹
  -- The two homology classes agree: reduceCycle of the cocycle = single σ⁻¹ cycle.
  have key : (groupHomology.π (Rep.trivial ℤ G ℤ) 1).hom
        (TateCohomology.reduceCycle (Rep.trivial ℤ G ℤ) 1 (sigmaBarCocycle σ)
          (sigmaBarCocycle_isCocycle σ))
      = groupHomology.H1π (Rep.trivial ℤ G ℤ) (h1CycleSingle σ⁻¹) := by
    have hH1π : groupHomology.H1π (Rep.trivial ℤ G ℤ) (h1CycleSingle σ⁻¹)
        = (groupHomology.π (Rep.trivial ℤ G ℤ) 1).hom
            ((groupHomology.isoCycles₁ (Rep.trivial ℤ G ℤ)).inv (h1CycleSingle σ⁻¹)) := by
      rw [groupHomology.H1π]; rfl
    rw [hH1π]
    congr 1
    -- Compare the two cycles via the mono `iCycles`; both underlie the chain
    -- `single (fun _ => σ⁻¹) 1`.
    apply (ModuleCat.mono_iff_injective
      (groupHomology.iCycles (Rep.trivial ℤ G ℤ) 1)).1 inferInstance
    rw [TateCohomology.iCycles_reduceCycle, reduce_sigmaBarCocycle,
      ← groupHomology.cyclesMk₁_eq, groupHomology.iCycles_mk]
    change Finsupp.single (fun _ : Fin 1 => σ⁻¹) (1 : ℤ)
      = (groupHomology.chainsIso₁ (Rep.trivial ℤ G ℤ)).inv.hom
          ((h1CycleSingle σ⁻¹ : groupHomology.cycles₁ (Rep.trivial ℤ G ℤ)).1)
    rw [h1CycleSingle_coe]
    change Finsupp.single (fun _ : Fin 1 => σ⁻¹) (1 : ℤ)
      = (Finsupp.domLCongr (Equiv.funUnique (Fin 1) G)).symm (Finsupp.single σ⁻¹ (1 : ℤ))
    rw [Finsupp.domLCongr_symm, Finsupp.domLCongr_single]
    rfl
  -- Assemble: apply `isoGH.inv` to `hsrc` and compare with `tateNegClass`.
  have h2 : (recipAbelianizationIso (G := G)).inv.hom (Additive.ofMul (Group.Abelianization.of σ))
      = (TateCohomology.tateCohomologyIsoGroupHomology (Rep.trivial ℤ G ℤ) (-2) 1
            (by norm_num)).inv.hom
          (groupHomology.H1π (Rep.trivial ℤ G ℤ) (h1CycleSingle σ⁻¹)) := by
    rw [← hsrc, ModuleCat.inv_hom_apply]
  rw [h2, groupCohomology.tateNegClass, TateCohomology.tateNegClass, key]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
omit [DecidableEq G] in
/-- **δ₁ cochain formula** (`\label{thm:finrec-explicit}`, blueprint.tex
§sec:finrec / `rem:finrec-explicit-lean`).  The first Tate connecting map
`δ₁ = deltaOne` of the augmentation sequence (S1) sends the class of
`σ̄ ∈ Ĥ⁻²(G,ℤ) = Gᵃᵇ` to the class of `σ − 1` in `Ĥ⁻¹(G,I_G)`:

    δ₁(σ̄) = [σ − 1]      in `Ĥ⁻¹(G,I_G) = ₙI_G / I_G²`.

The source is read through the finrec reciprocity identification
`recipAbelianizationIso` (`Ĥ⁻²(G,ℤ) ≅ Gᵃᵇ`, the Mathlib identification composed
with the inversion automorphism of `Gᵃᵇ`; see its docstring), whose `.inv` sends
`σ̄` to the class of `single σ⁻¹`.  The target value `augEltCoinvKer σ = [σ − 1]`
is the `Ĥ⁻¹(G,I_G)`-class of `σ − 1` obtained by transporting the concrete
norm-kernel representative `[σ − 1] ∈ ker N_G` back through
`tateCohomologyNegOneIsoKerNorm`.  The inversion in `recipAbelianizationIso`
cancels the σ⁻¹ introduced by Mathlib's homology convention
(`negTwoSeamBottomMap_singleOneCycle`), so the formula holds *as stated* with
`[σ − 1]` on the right. -/
-- blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean (δ₁(σ̄) = [σ−1])
theorem deltaOne_augElt (σ : G) :
    (deltaOne (G := G)).hom
        ((recipAbelianizationIso (G := G)).inv.hom
          (Additive.ofMul (Group.Abelianization.of σ)))
      = augEltCoinvKer σ := by
  -- Length (~50 lines): necessary. Steps: source representative through
  -- `Ĥ⁻² ≅ H₁`, the `-2 → -1` seam square, then the concrete seam value on the `σ`-cycle;
  -- each step is already a named lemma (`recipAbelianizationIso_inv_ofMul_eq_tateNegClass`,
  -- `negTwoSeamBottomMap_singleOneCycle_inv`), what remains is iso bookkeeping. No
  -- further extraction pays; strategy is the blueprint's, not circular.
  -- `-Additive.ofMul (Group.Abelianization.of σ) = Additive.ofMul (Group.Abelianization.of σ⁻¹)`.
  have hneg : Additive.ofMul (Group.Abelianization.of σ⁻¹)
      = -(Additive.ofMul (Group.Abelianization.of σ)) := by
    rw [map_inv, ofMul_inv]
  -- **Step 1** — source representative through `Ĥ⁻²(G,ℤ) ≅ H₁(G,ℤ)`
  -- (`tateCohomologyIsoGroupHomology`).  Unfolding `recipAbelianizationIso.inv`
  -- (`= B.inv ≫ tateHNegTwoIso.inv`, then `= B.inv ≫ C.inv ≫ isoGH.inv`) and
  -- cancelling `isoGH.hom ∘ isoGH.inv`, the source `σ̄` maps to `H1π (single σ⁻¹)`
  -- (`H1AddEquivOfIsTrivial_symm_ofMul` at `σ⁻¹`, `finrec-3-3-2-1-1-2`).
  have hsrc : (TateCohomology.tateCohomologyIsoGroupHomology
        (TateCohomology.splittingSes1 (G := G)).X₃ (-2) 1 (by norm_num)).hom
        ((recipAbelianizationIso (G := G)).inv.hom (Additive.ofMul (Group.Abelianization.of σ)))
      = groupHomology.H1π (TateCohomology.splittingSes1 (G := G)).X₃
          (singleOneCycle σ⁻¹) := by
    -- `splittingSes1.X₃ = Rep.trivial ℤ G ℤ` and `singleOneCycle = h1CycleSingle`
    -- definitionally; switch to the trivial-module presentation via `show`.
    change (TateCohomology.tateCohomologyIsoGroupHomology
          (Rep.trivial ℤ G ℤ) (-2) 1 (by norm_num)).hom
          ((recipAbelianizationIso (G := G)).inv.hom (Additive.ofMul (Group.Abelianization.of σ)))
        = groupHomology.H1π (Rep.trivial ℤ G ℤ) (h1CycleSingle σ⁻¹)
    rw [recipAbelianizationIso, TateCohomology.tateHNegTwoIsoAbelianization]
    simp only [Iso.trans_inv, ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply]
    exact H1AddEquivOfIsTrivial_symm_ofMul σ⁻¹
  -- **Step 2** — reduce the goal through the target iso `Ĥ⁻¹(G,I_G) ≅ ker N_G`.
  apply (TateCohomology.tateCohomologyNegOneIsoKerNorm
      (TateCohomology.splitAugIdeal (G := G))).toLinearEquiv.injective
  have hsq := TateCohomology.tateCohomologyIsoGroupHomology_comp_tateNegTwoSeamBottom
    (hS := TateCohomology.splittingSes1_shortExact (G := G))
  have hsqe := congrArg (fun m => (ConcreteCategory.hom m)
    ((recipAbelianizationIso (G := G)).inv.hom (Additive.ofMul (Group.Abelianization.of σ)))) hsq
  -- RHS: cancel `isoKerNorm.hom ∘ isoKerNorm.inv` in `augEltCoinvKer`.
  rw [Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply, augEltCoinvKer,
    ModuleCat.hom_inv_apply]
  -- LHS: rewrite `isoKerNorm.hom (δ₁ σ̄)` by the commuting square (`hsqe`, up to
  -- the `splitAugIdeal = X₁` / `deltaOne = tateδ` defeqs), then Step 1 and the
  -- descent lemma, landing on the concrete seam value `[σ − 1]`.
  rw [show (TateCohomology.tateCohomologyNegOneIsoKerNorm
        (TateCohomology.splitAugIdeal (G := G))).hom ((deltaOne (G := G)).hom
          ((recipAbelianizationIso (G := G)).inv.hom (Additive.ofMul (Group.Abelianization.of σ))))
        = TateCohomology.tateNegTwoSeamBottom
            (TateCohomology.splittingSes1_shortExact (G := G))
            ((TateCohomology.tateCohomologyIsoGroupHomology
              (TateCohomology.splittingSes1 (G := G)).X₃ (-2) 1 (by norm_num)).hom
              ((recipAbelianizationIso (G := G)).inv.hom
                (Additive.ofMul (Group.Abelianization.of σ))))
        from hsqe.symm,
    hsrc, TateCohomology.tateNegTwoSeamBottom_H1π]
  -- `negTwoSeamBottomMap hS (single σ⁻¹) = ⟨[augElt σ], _⟩` (`[σ − 1]`).
  apply Subtype.ext
  exact negTwoSeamBottomMap_singleOneCycle_inv σ

/-! ## The augmentation-ideal element `ρ ↦ ρ − 1` and the `1`-cocycle `x`

The blueprint δ₄ formula (`\label{thm:finrec-explicit}`, blueprint.tex
§sec:finrec) is expressed via the `1`-cocycle `x ∈ Z¹(G, I_G)`, `x(σ) = σ − 1`,
where `I_G = TateCohomology.splitAugIdeal` is the categorical kernel of the
augmentation `ε = splittingAug`.  The underlying augmentation-ideal element
`ρ − 1 = single ρ 1 − single 1 1 ∈ I_G` is already available as
`TateCohomology.augElt` (with `ε(ρ − 1) = 0` witnessed by
`TateCohomology.augElt_ι`); here we package the map `σ ↦ σ − 1` as a genuine
inhomogeneous `1`-cocycle over the full group `G`, i.e. an element of
`groupCohomology.cocycles₁ I_G`. -/

omit [Finite G] [DecidableEq G] in
/-- The inclusion `kernel.ι ε : I_G ↪ ℤ[G]` is injective (it is a monomorphism in
`Rep ℤ G`), so it separates elements of `I_G = splitAugIdeal`. -/
-- blueprint.tex tn:splitting-well-defined (`I_G ↪ ℤ[G]` is mono)
lemma augElt_kernelι_injective :
    Function.Injective ⇑(kernel.ι (TateCohomology.splittingAug (G := G))).hom :=
  (Rep.mono_iff_injective (kernel.ι (TateCohomology.splittingAug (G := G)))).1
    inferInstance

omit [Finite G] [DecidableEq G] in
/-- **The augmentation `1`-cocycle relation** for `x(σ) = σ − 1 = augElt σ`:
`augElt (σ τ) = ρ_σ (augElt τ) + augElt σ` in `I_G`, where `ρ` is the
`splitAugIdeal` action (the restriction of the left-regular `ℤ[G]`-action).  This
is the cocycle identity `x(στ) = σ·x(τ) + x(σ)` and is checked after applying the
injective inclusion `kernel.ι` into `ℤ[G]`, where both sides read
`single (σ τ) 1 − single 1 1`. -/
-- blueprint.tex thm:finrec-explicit (`x(σ) = σ − 1` is a 1-cocycle)
lemma augElt_mul (σ τ : G) :
    TateCohomology.augElt (σ * τ)
      = (TateCohomology.splitAugIdeal (G := G)).ρ σ (TateCohomology.augElt τ)
        + TateCohomology.augElt σ := by
  apply augElt_kernelι_injective
  rw [map_add, Rep.hom_comm_apply, TateCohomology.augElt_ι,
    TateCohomology.leftRegular_ρ_augElt_ι, TateCohomology.augElt_ι]
  abel

/-- **The augmentation `1`-cocycle** `x ∈ Z¹(G, I_G)`, `x(σ) = σ − 1 = augElt σ`,
packaged as an element of `groupCohomology.cocycles₁ I_G`
(`I_G = splitAugIdeal`).  The cocycle condition `mem_cocycles₁_iff` reads
`x(σ τ) = σ·x(τ) + x(σ)`, which is `augElt_mul`. -/
-- blueprint.tex thm:finrec-explicit (`x ∈ Z¹(G, I_G)`, `x(σ) = σ − 1`)
noncomputable def augCocycle :
    groupCohomology.cocycles₁ (TateCohomology.splitAugIdeal (G := G)) :=
  ⟨fun σ => TateCohomology.augElt σ,
    (groupCohomology.mem_cocycles₁_iff _).2 (fun σ τ => augElt_mul σ τ)⟩

omit [Finite G] [DecidableEq G] in
@[simp] lemma augCocycle_apply (σ : G) :
    (augCocycle (G := G) : G → _) σ = TateCohomology.augElt σ := rfl

/-! ## The auxiliary short exact sequences (S2), (S3)

The diagram chase of `\label{thm:finrec-explicit}` (blueprint.tex §sec:finrec)
uses, besides (S1) `0 → I_G → ℤ[G] → ℤ → 0` and (S4) `0 → C → C(γ) → I_G → 0`,
two further auxiliary short exact sequences:

    (S2)  0 → I_G⊗ℚ/ℤ → ℤ[G]⊗ℚ/ℤ → ℚ/ℤ → 0,
    (S3)  0 → I_G → I_G⊗ℚ → I_G⊗ℚ/ℤ → 0,

with `I_G = TateCohomology.splitAugIdeal`.  We build them as functorial images
of the two base sequences already available:

* (S2) `= (splittingSes1) ⊗ ℚ/ℤ` — right whiskering `- ⊗ ℚ/ℤ` of the
  augmentation sequence `0 → I_G → ℤ[G] → ℤ → 0` (whose `X₃ = ℤ` gives
  `ℤ ⊗ ℚ/ℤ ≅ ℚ/ℤ` via the left unitor).
* (S3) `= I_G ⊗ (qSES)` — left whiskering `I_G ⊗ -` of the divisibility
  sequence `0 → ℤ → ℚ → ℚ/ℤ → 0` (`TateCohomology.qSES`, whose `X₁ = ℤ` gives
  `I_G ⊗ ℤ ≅ I_G` via the right unitor).
-/

/-- **(S2)** `0 → I_G⊗ℚ/ℤ → ℤ[G]⊗ℚ/ℤ → ℤ⊗ℚ/ℤ → 0`, the right whiskering
`- ⊗ ℚ/ℤ` of the augmentation sequence `splittingSes1`.  Its `X₃ = ℤ ⊗ ℚ/ℤ`
is identified with `ℚ/ℤ = QZMod` by the left unitor `sTwo_X₃_iso`. -/
-- blueprint.tex thm:finrec-explicit (S2): 0 → I_G⊗ℚ/ℤ → ℤ[G]⊗ℚ/ℤ → ℚ/ℤ → 0
@[implicit_reducible] noncomputable def sTwo : ShortComplex (Rep ℤ G) :=
  (TateCohomology.splittingSes1 (G := G)).map
    (tensorRight (TateCohomology.QZMod (G := G)))

/-- The left-unitor identification `(S2).X₃ = ℤ ⊗ ℚ/ℤ ≅ ℚ/ℤ`, so the intended
`X₃` of (S2) reads `QZMod`.  (`(splittingSes1).X₃ = Rep.trivial ℤ G ℤ = 𝟙_`.) -/
-- blueprint.tex thm:finrec-explicit (S2): ℤ⊗ℚ/ℤ ≅ ℚ/ℤ
@[implicit_reducible] noncomputable def sTwo_X₃_iso :
    (sTwo (G := G)).X₃ ≅ TateCohomology.QZMod (G := G) :=
  λ_ (TateCohomology.QZMod (G := G))

/-- **(S3)** `0 → I_G⊗ℤ → I_G⊗ℚ → I_G⊗ℚ/ℤ → 0`, the left whiskering `I_G ⊗ -`
of the divisibility sequence `qSES` `0 → ℤ → ℚ → ℚ/ℤ → 0`.  Its `X₁ = I_G ⊗ ℤ`
is identified with `I_G` by the right unitor `sThree_X₁_iso`. -/
-- blueprint.tex thm:finrec-explicit (S3): 0 → I_G → I_G⊗ℚ → I_G⊗ℚ/ℤ → 0
@[implicit_reducible] noncomputable def sThree : ShortComplex (Rep ℤ G) :=
  (TateCohomology.qSES G).map (tensorLeft (TateCohomology.splitAugIdeal (G := G)))

/-- The right-unitor identification `(S3).X₁ = I_G ⊗ ℤ ≅ I_G`, so the intended
`X₁` of (S3) reads `I_G = splitAugIdeal`.  (`(qSES).X₁ = Rep.trivial ℤ G ℤ = 𝟙_`.) -/
-- blueprint.tex thm:finrec-explicit (S3): I_G⊗ℤ ≅ I_G
@[implicit_reducible] noncomputable def sThree_X₁_iso :
    (sThree (G := G)).X₁ ≅ TateCohomology.splitAugIdeal (G := G) :=
  ρ_ (TateCohomology.splitAugIdeal (G := G))

omit [Finite G] [DecidableEq G] in
/-- **Short-exactness of (S2)** `0 → I_G⊗ℚ/ℤ → ℤ[G]⊗ℚ/ℤ → ℤ⊗ℚ/ℤ → 0`.
The base sequence `splittingSes1` `0 → I_G → ℤ[G] → ℤ → 0` is a sequence of
`ℤ`-free modules with `ℤ`-free quotient `X₃ = ℤ`.  Since `ℚ/ℤ` is *not* `ℤ`-free,
we cannot use flatness of the tensored module; instead the underlying `ModuleCat ℤ`
sequence is `ℤ`-split (`X₃ = ℤ` projective), and a split short exact sequence is
preserved by the additive functor `- ⊗ ℚ/ℤ`
(`TateCohomology.shortExact_map_tensorRight_of_projX₃`). -/
-- blueprint.tex thm:finrec-explicit (S2) short exact
theorem sTwo_shortExact : (sTwo (G := G)).ShortExact := by
  -- `QZMod = ℚ/ℤ` is *not* `ℤ`-free, so `shortExact_map_tensorRight` does not
  -- apply.  Instead use that the base sequence `splittingSes1` is `ℤ`-split: its
  -- quotient `X₃ = ℤ` (`Rep.trivial ℤ G ℤ`) is `ℤ`-free, hence its underlying
  -- `ModuleCat ℤ` short exact sequence has a `ShortComplex.Splitting`
  -- (`ShortExact.splittingOfProjective`).  A split short exact sequence is
  -- preserved by *any* additive functor, in particular `- ⊗ ℚ/ℤ` on
  -- `ModuleCat ℤ`; reflecting through the faithful exact forgetful functor
  -- recovers short-exactness at the `Rep` level.  (This is the split-sequence
  -- analogue of `TateCohomology.shortExact_map_tensorRight_generic`.)
  have : Module.Free ℤ (TateCohomology.splittingSes1 (G := G)).X₃.V := by
    change Module.Free ℤ (Rep.trivial ℤ G ℤ).V
    infer_instance
  exact TateCohomology.shortExact_map_tensorRight_of_projX₃
    (TateCohomology.splittingSes1_shortExact (G := G))
    (TateCohomology.QZMod (G := G))

-- blueprint.tex thm:finrec-explicit (`I_G = ker ε` is ℤ-free, submodule of free ℤ[G])
/-- **`ℤ`-freeness of the augmentation ideal** `I_G = ker(ε : ℤ[G] → ℤ)`.
`I_G = splitAugIdeal` is the categorical kernel of `ε = splittingAug`, so its
inclusion `kernel.ι : I_G ↪ ℤ[G]` is a mono, hence injective on underlying
modules (`Rep.mono_iff_injective`).  Its image is thus a `ℤ`-submodule of the
finite free `ℤ`-module `ℤ[G].V = (G →₀ ℤ)`, which is free over the PID `ℤ`
(`groupCohomology.free_submodule_of_free`).  We work at the level of additive
groups (`AddEquiv.toIntLinearEquiv`) to sidestep the `Module ℤ`-diamond between
the representation instance and the generic `AddCommGroup.toIntModule`; this is
exactly the pattern of `groupCohomology.freeResKernel_free`. -/
instance splitAugIdeal_free :
    Module.Free ℤ (TateCohomology.splitAugIdeal (G := G)).V := by
  -- The mono `kernel.ι` is injective (`Rep.mono_iff_injective`).
  have hinj : Function.Injective
      ⇑(kernel.ι (TateCohomology.splittingAug (G := G))).hom :=
    (Rep.mono_iff_injective (kernel.ι (TateCohomology.splittingAug (G := G)))).1
      inferInstance
  -- View it as an additive-group hom `g : I_G.V →+ ℤ[G].V`, avoiding the ℤ-linear map.
  let g : (TateCohomology.splitAugIdeal (G := G)).V →+
      (Rep.leftRegular ℤ G).V :=
    AddMonoidHom.ofClass
      (kernel.ι (TateCohomology.splittingAug (G := G))).hom
  have hgi : Function.Injective g := hinj
  -- `g.range` is a ℤ-submodule of the free ℤ-module `ℤ[G].V = (G →₀ ℤ)`; free (PID).
  have hfree : Module.Free ℤ (↑↑g.range : Type _) :=
    groupCohomology.free_submodule_of_free g.range.toIntSubmodule
  -- `I_G.V ≃+ g.range` since `g` is injective; upgrade to a ℤ-linear equiv.
  let e : (TateCohomology.splitAugIdeal (G := G)).V ≃+ g.range :=
    AddMonoidHom.ofInjective hgi
  exact Module.Free.of_equiv e.toIntLinearEquiv.symm

/-! ## The augmentation-ideal `1`-cocycle `x(σ) = σ − 1`

blueprint.tex thm:finrec-explicit / tn:cup-delta-gamma (a), tn:splitting-splits-gamma.
The `1`-cocycle `x ∈ Z¹(G, I_G)` with `x(σ) = σ − 1` (i.e.
`Finsupp.single σ 1 − Finsupp.single 1 1`, an element of the augmentation ideal
`I_G = ker ε = splitAugIdeal`), realised as a genuine element of
`groupCohomology.cocycles₁ splitAugIdeal`.  We build the kernel element as the
chosen `kernel.ι`-preimage of `σ − 1` (available by exactness of the augmentation
sequence `eq:tn-ses1`, `splittingSes1`), and prove the cocycle identity by
reducing along injectivity of `kernel.ι` to the `ℤ[G]`-level identity
`g·(h−1) − (gh−1) + (g−1) = 0`.

We route the exactness through a generic-`k` helper (`repShortExact_hom_exact`)
so that `forget₂ (Rep k G) (ModuleCat k)` is elaborated with an abstract base
ring, sidestepping the `Module ℤ`-diamond that blocks the same functor when
instantiated directly at `k = ℤ`. -/

/-- Underlying-`k`-linear exactness of a short exact sequence in `Rep k G`, kept
generic in `k` so that the forgetful functor `forget₂ (Rep k G) (ModuleCat k)`
never sees the concrete `Module ℤ`-diamond. -/
private lemma repShortExact_hom_exact {k : Type} [CommRing k] {G : Type} [Group G]
    {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    Function.Exact S.f.hom S.g.hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (S := S.map (forget₂ (Rep k G) (ModuleCat k)))).1 (hS.map_of_exact _).exact

omit [Finite G] [DecidableEq G] in
/-- The augmentation `ε = splittingAug` kills `σ − 1`: `single σ 1 − single 1 1`
lies in `ker ε` (its augmentation is `1 − 1 = 0`). -/
-- blueprint.tex thm:finrec-explicit (x(σ) = σ − 1 ∈ I_G = ker ε)
lemma splittingAug_single_sub_single (σ : G) :
    (TateCohomology.splittingAug (G := G)).hom.toLinearMap
        (MonoidAlgebra.single σ 1 - MonoidAlgebra.single (1 : G) 1) = 0 := by
  change (TateCohomology.splittingAug (G := G)).hom
      (MonoidAlgebra.single σ 1 - MonoidAlgebra.single (1 : G) 1) = 0
  rw [map_sub, TateCohomology.splittingAug_hom_apply,
    TateCohomology.splittingAug_hom_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single]
  simp

omit [Finite G] [DecidableEq G] in
/-- `σ − 1 = single σ 1 − single 1 1` lies in the range of the augmentation-ideal
inclusion `kernel.ι : I_G ↪ ℤ[G]` (`= splittingSes1.f`), by exactness of
`splittingSes1` at `ℤ[G]`. -/
-- blueprint.tex thm:finrec-explicit (x(σ) = σ − 1 ∈ range ι)
lemma single_sub_single_mem_range_ι (σ : G) :
    (MonoidAlgebra.single σ 1 - MonoidAlgebra.single (1 : G) 1)
      ∈ Set.range (TateCohomology.splittingSes1 (G := G)).f.hom :=
  (repShortExact_hom_exact (TateCohomology.splittingSes1_shortExact (G := G))
    (MonoidAlgebra.single σ 1 - MonoidAlgebra.single (1 : G) 1)).1
    (splittingAug_single_sub_single σ)

/-- The element `σ − 1 = single σ 1 − single 1 1` of the augmentation ideal
`I_G = splitAugIdeal = ker ε`, realised as a genuine element of `I_G.V` as the
chosen `kernel.ι`-preimage of `σ − 1` (`single_sub_single_mem_range_ι`). -/
-- blueprint.tex thm:finrec-explicit (x(σ) = σ − 1)
noncomputable def augIdealElt (σ : G) : (TateCohomology.splitAugIdeal (G := G)).V :=
  (single_sub_single_mem_range_ι σ).choose

omit [Finite G] [DecidableEq G] in
/-- The defining property of `augIdealElt`: it maps to `σ − 1 = single σ 1 −
single 1 1` under the augmentation-ideal inclusion `kernel.ι : I_G ↪ ℤ[G]`. -/
-- blueprint.tex thm:finrec-explicit (x(σ) = σ − 1, ι-image)
@[simp] lemma augIdealElt_ι (σ : G) :
    (kernel.ι (TateCohomology.splittingAug (G := G))).hom (augIdealElt σ)
      = MonoidAlgebra.single σ 1 - MonoidAlgebra.single (1 : G) 1 :=
  (single_sub_single_mem_range_ι σ).choose_spec

/-- **The augmentation-ideal `1`-cocycle** `x(σ) = σ − 1 ∈ Z¹(G, I_G)`
(blueprint.tex thm:finrec-explicit / tn:cup-delta-gamma (a)).  The cocycle
condition is proved by reducing along injectivity of `kernel.ι` to the
`ℤ[G]`-level identity `g·(h − 1) − (gh − 1) + (g − 1) = 0`. -/
-- blueprint.tex thm:finrec-explicit (x ∈ Z¹(G, I_G), x(σ) = σ − 1)
noncomputable def augIdealCocycle :
    groupCohomology.cocycles₁ (TateCohomology.splitAugIdeal (G := G)) :=
  ⟨fun σ => augIdealElt σ, by
    rw [mem_cocycles₁_def]
    intro g h
    have hinj : Function.Injective
        ⇑(kernel.ι (TateCohomology.splittingAug (G := G))).hom :=
      (Rep.mono_iff_injective (kernel.ι (TateCohomology.splittingAug (G := G)))).1
        inferInstance
    apply hinj
    rw [map_zero, map_add, map_sub,
      Rep.hom_comm_apply (kernel.ι (TateCohomology.splittingAug (G := G))) g
        (augIdealElt h),
      augIdealElt_ι, augIdealElt_ι, augIdealElt_ι]
    show (Rep.leftRegular ℤ G).ρ g
          (MonoidAlgebra.single h 1 - MonoidAlgebra.single (1 : G) 1)
        - (MonoidAlgebra.single (g * h) 1 - MonoidAlgebra.single (1 : G) 1)
        + (MonoidAlgebra.single g 1 - MonoidAlgebra.single (1 : G) 1) = 0
    simp only [show (Rep.leftRegular ℤ G).ρ g = Representation.ofMulAction ℤ G G g from rfl,
      map_sub, Representation.ofMulAction_single, smul_eq_mul, mul_one]
    abel⟩

omit [Finite G] [DecidableEq G] in
/-- On elements, `augIdealCocycle` is `augIdealElt`. -/
@[simp] lemma augIdealCocycle_apply (σ : G) :
    (augIdealCocycle (G := G) : G → _) σ = augIdealElt σ := rfl

omit [Finite G] [DecidableEq G] in
/-- **Short-exactness of (S3)** `0 → I_G⊗ℤ → I_G⊗ℚ → I_G⊗ℚ/ℤ → 0`.
`I_G = splitAugIdeal` is `ℤ`-free (submodule of the finite free `ℤ[G]` over the
PID `ℤ`, `splitAugIdeal_free`), hence flat, so `I_G ⊗ -` is exact: it sends the
short exact `qSES` to a short exact sequence.  The route is through `- ⊗ I_G`
(exact for `ℤ`-free `I_G` by `TateCohomology.shortExact_map_tensorRight`) via
the symmetric-braiding natural isomorphism `tensorLeft I_G ≅ tensorRight I_G`
(`BraidedCategory.tensorLeftIsoTensorRight`). -/
-- blueprint.tex thm:finrec-explicit (S3) short exact
theorem sThree_shortExact : (sThree (G := G)).ShortExact := by
  -- `I_G` is ℤ-free, hence flat, so `- ⊗ I_G` is exact on the divisibility SES
  -- `qSES`.  Route from `- ⊗ I_G` to `I_G ⊗ -` through the symmetric-braiding
  -- natural iso `tensorLeft I_G ≅ tensorRight I_G`.
  have h := TateCohomology.shortExact_map_tensorRight
    (TateCohomology.qSES_shortExact G) (TateCohomology.splitAugIdeal (G := G))
  exact ShortComplex.shortExact_of_iso
    (((TateCohomology.qSES G).mapNatIso
      (BraidedCategory.tensorLeftIsoTensorRight
        (TateCohomology.splitAugIdeal (G := G)))).symm) h

/-! ## The auxiliary Tate connecting maps `δ₃`, `δ₄`, `δ₅`

The diagram chase of `\label{thm:finrec-explicit}` (blueprint.tex §sec:finrec)
uses three further Tate connecting homomorphisms, one for each of the auxiliary
short exact sequences (S2), (S3), (S4):

    δ₃ : Ĥ⁻¹(G, ℚ/ℤ)      → Ĥ⁰(G, I_G⊗ℚ/ℤ)   (of (S2)),
    δ₄ : Ĥ⁰(G, I_G⊗ℚ/ℤ)   → Ĥ¹(G, I_G)        (of (S3)),
    δ₅ : Ĥ¹(G, I_G)        → H²(G, C)           (of (S4), Tate degree 1).

Each is a thin specialisation of `TateCohomology.δ`, pre/post-composed with
the transport isomorphisms (`tateCohomologyFunctor`-images of the unitors
`sTwo_X₃_iso`, `sThree_X₁_iso`, and the positive-degree Tate→ordinary comparison
`tateCohomologyIsoGroupCohomology`) so that source and target read the intended
types exactly. -/

/-- `δ₃`: the Tate connecting map of (S2) `0 → I_G⊗ℚ/ℤ → ℤ[G]⊗ℚ/ℤ → ℚ/ℤ → 0`
in Tate degree `-1`, `δ₃ : Ĥ⁻¹(G, ℚ/ℤ) → Ĥ⁰(G, I_G⊗ℚ/ℤ)`.  It is
`tateδ sTwo_shortExact (-1)` (whose source is `Ĥ⁻¹(sTwo.X₃) = Ĥ⁻¹(ℤ⊗ℚ/ℤ)`),
pre-composed with the `tateCohomologyFunctor (-1)`-image of the left-unitor iso
`sTwo_X₃_iso : ℤ⊗ℚ/ℤ ≅ ℚ/ℤ`, so the source reads `Ĥ⁻¹(G, ℚ/ℤ)`. -/
-- blueprint.tex thm:finrec-explicit (δ₃ of (S2), Tate degree -1)
@[implicit_reducible] noncomputable def deltaThree :
    tateCohomology (TateCohomology.QZMod (G := G)) (-1) ⟶
      tateCohomology (sTwo (G := G)).X₁ 0 :=
  (tateCohomologyFunctor (-1)).map (sTwo_X₃_iso (G := G)).inv ≫
    TateCohomology.δ (sTwo_shortExact (G := G)) (-1)

/-- `δ₄`: the Tate connecting map of (S3) `0 → I_G → I_G⊗ℚ → I_G⊗ℚ/ℤ → 0`
in Tate degree `0`, `δ₄ : Ĥ⁰(G, I_G⊗ℚ/ℤ) → Ĥ¹(G, I_G)`.  It is
`tateδ sThree_shortExact 0` (whose target is `Ĥ¹(sThree.X₁) = Ĥ¹(I_G⊗ℤ)`),
post-composed with the `tateCohomologyFunctor 1`-image of the right-unitor iso
`sThree_X₁_iso : I_G⊗ℤ ≅ I_G`, so the target reads `Ĥ¹(G, I_G)` (Tate degree
`1 = ` ordinary `H¹`). -/
-- blueprint.tex thm:finrec-explicit (δ₄ of (S3), Tate degree 0)
@[implicit_reducible] noncomputable def deltaFour :
    tateCohomology (sThree (G := G)).X₃ 0 ⟶
      tateCohomology (TateCohomology.splitAugIdeal (G := G)) 1 :=
  TateCohomology.δ (sThree_shortExact (G := G)) 0 ≫
    (tateCohomologyFunctor 1).map (sThree_X₁_iso (G := G)).hom

/-- `δ₅`: the Tate connecting map of (S4) `0 → C → C(γ) → I_G → 0` in Tate
degree `1`, `δ₅ : Ĥ¹(G, I_G) → H²(G, C)`.  It is
`tateδ splittingSes2_shortExact 1` (whose source is `Ĥ¹(splittingSes2.X₃) =
Ĥ¹(I_G)` and target `Ĥ²(splittingSes2.X₁) = Ĥ²(C)`), post-composed with the
positive-degree Tate→ordinary comparison
`tateCohomologyIsoGroupCohomology C 2 : Ĥ²(G,C) ≅ H²(G,C)`, so the target reads
the ordinary `groupCohomology C 2`. -/
-- blueprint.tex thm:finrec-explicit (δ₅ of (S4), Tate degree 1)
@[implicit_reducible] noncomputable def deltaFive :
    tateCohomology (TateCohomology.splitAugIdeal (G := G)) 1 ⟶
      groupCohomology C 2 :=
  TateCohomology.δ (TateCohomology.splittingSes2_shortExact C c) 1 ≫
    (TateCohomology.tateCohomologyIsoGroupCohomology C 2).hom

omit [DecidableEq G] in
/-- Unfolding lemma for `δ₃`. -/
lemma deltaThree_eq :
    deltaThree (G := G) =
      (tateCohomologyFunctor (-1)).map (sTwo_X₃_iso (G := G)).inv ≫
        TateCohomology.δ (sTwo_shortExact (G := G)) (-1) := rfl

omit [DecidableEq G] in
/-- Unfolding lemma for `δ₄`. -/
lemma deltaFour_eq :
    deltaFour (G := G) =
      TateCohomology.δ (sThree_shortExact (G := G)) 0 ≫
        (tateCohomologyFunctor 1).map (sThree_X₁_iso (G := G)).hom := rfl

/-! ## The δ₄ cochain formula `N_G ⊗ ā ↦ −g·a·x` (finrec-3-2-1-3-3)

The blueprint cochain formula for the connecting map `δ₄ = deltaFour` of (S3)
`0 → I_G → I_G⊗ℚ → I_G⊗ℚ/ℤ → 0` (blueprint.tex §sec:finrec, `thm:finrec-explicit`):

    δ₄ : [z] ↦ [ρ ↦ −g·a·(ρ − 1)] = [−g·a·x],

where `z = Σ_τ (τ − 1) ⊗ ā ∈ (I_G ⊗ ℚ/ℤ)ᴳ`, `ā = a mod ℤ` for `a : ℚ` with
`g·a ∈ ℤ` (`g = |G|`), and `x(ρ) = ρ − 1 = augElt ρ` is the augmentation-ideal
`1`-cocycle `augCocycle ∈ Z¹(G, I_G)`.  The scalar `−g·a` is the *coboundary*
value of `∂¹(Σ_τ (τ − 1) ⊗ a)`; it is an integer since `g·a ∈ ℤ` and is written
`−n` for `n : ℤ` with `(n : ℚ) = g·a`.  This coboundary sign is distinct from
the clause-(iv) graded sign of `finrec-3-2-3`. -/

/-- **The tensor element `z = Σ_τ (τ − 1) ⊗ ā`** in `(S3).X₃ = I_G ⊗ ℚ/ℤ`
(`thm:finrec-explicit`, blueprint.tex §sec:finrec).  Here `τ − 1 = augElt τ` and
`ā = a mod ℤ = Submodule.Quotient.mk a ∈ QZMod = ℚ ⧸ (ℤ·1)`. -/
-- blueprint.tex thm:finrec-explicit (z = Σ_τ (τ−1) ⊗ ā, source representative of δ₄)
noncomputable def deltaFourZ (a : ℚ) : (sThree (G := G)).X₃.V :=
  ∑ τ : G, @TensorProduct.tmul ℤ _ _ _ _ _
    (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.QZMod (G := G)).hV2
    (TateCohomology.augElt τ)
    (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V)

/-- **The lift `y = Σ_τ (τ − 1) ⊗ a`** in `(S3).X₂ = I_G ⊗ ℚ` of `z`
(`thm:finrec-explicit`, blueprint.tex §sec:finrec): it maps to `z = deltaFourZ a`
under `g = (S3).g = I_G ⊗ mkQ` (the whiskering of `ℚ ↠ ℚ/ℤ`), by
tensor-naturality `(id ⊗ mkQ)(Σ (τ−1)⊗a) = Σ (τ−1)⊗ā`. -/
-- blueprint.tex thm:finrec-explicit (y = Σ_τ (τ−1) ⊗ a, ℚ-lift of z)
noncomputable def deltaFourY (a : ℚ) : (sThree (G := G)).X₂.V :=
  ∑ τ : G, @TensorProduct.tmul ℤ _ _ _ _ _
    (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
    (TateCohomology.augElt τ) (a : ℚ)

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq G] in
/-- **`G`-invariance of `z = Σ_τ (τ − 1) ⊗ ā`** (`thm:finrec-explicit`).
For `g' ∈ G`, `ρ g' z = z − |G|·(g'−1) ⊗ ā = z`, since `|G|·ā = (|G|·a) mod ℤ = 0`
using `g·a ∈ ℤ` (`(n : ℚ) = |G|·a`).  Hence `z` is a class in `(I_G ⊗ ℚ/ℤ)ᴳ`.
The underlying invariance computation is deferred to `finrec-3-2-1-3-3-3`. -/
-- blueprint.tex thm:finrec-explicit (z ∈ (I_G ⊗ ℚ/ℤ)ᴳ)
theorem deltaFourZ_isInvariant (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a)
    (g' : G) :
    (sThree (G := G)).X₃.ρ g' (deltaFourZ a) = deltaFourZ a := by
  -- Length (~70 lines): necessary as written. Most of it is the `Rep ℤ`
  -- `Module ℤ` tensor diamond (BUMP.md §A.1): every `tmul` must carry the pinned `hV2`
  -- instances, so `smul_tmul`/`sum_tmul` are applied through explicit bilinear maps. The
  -- general lemma to extract is a pinned-instance `tmul` API for `Rep ℤ` whiskerings
  -- (a construction issue of the tensor structure, not of this proof). Not circular.
  -- Pin the `Rep`-bundled `Module ℤ` (`hV2`) on the two tensor factors as *local*
  -- instances, so instance resolution consistently uses `hV2` (not the competing global
  -- `AddCommGroup.toIntModule`) throughout `map_sum`/`map_nsmul`/tensor lemmas below.
  let iM : Module ℤ ↑(TateCohomology.splitAugIdeal (G := G)) :=
    (TateCohomology.splitAugIdeal (G := G)).hV2
  let iN : Module ℤ ↑(TateCohomology.QZMod (G := G)) :=
    (TateCohomology.QZMod (G := G)).hV2
  -- Work with `z = W ⊗ ā` where `W = Σ_τ (τ − 1) ∈ I_G`; this keeps the *reindexing*
  -- computation entirely inside `I_G = splitAugIdeal` (a single `Module ℤ` structure),
  -- avoiding the `Rep ℤ` tensor `Module ℤ`-diamond that plagues the `I_G ⊗ ℚ/ℤ` carrier.
  set abar : (TateCohomology.QZMod (G := G)).V :=
    (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V) with habar
  set W : (TateCohomology.splitAugIdeal (G := G)).V :=
    ∑ τ : G, TateCohomology.augElt τ with hWdef
  -- `|G| • ā = (|G|·a mod ℤ) = (n mod ℤ) = 0` in `ℚ/ℤ` (`(n : ℚ) = |G|·a`).
  have hcard : (Fintype.card G) • abar = 0 := by
    rw [habar,
      show (Fintype.card G) • (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V)
          = Submodule.Quotient.mk ((Fintype.card G) • a)
        from (Submodule.Quotient.mk_smul _ _ _).symm,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    exact ⟨n, by rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, hn]⟩
  -- `z = deltaFourZ a = W ⊗ ā` by bilinearity of `x ↦ x ⊗ ā` (`map_sum` of the pinned
  -- `hV2` linear map `(TensorProduct.mk ℤ _ _).flip ā`; avoids the `Module ℤ` diamond).
  have hz : deltaFourZ a
      = @TensorProduct.tmul ℤ _ _ _ _ _
          (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.QZMod (G := G)).hV2
          W abar := by
    rw [deltaFourZ, hWdef]
    exact (TensorProduct.sum_tmul Finset.univ (fun τ => TateCohomology.augElt τ) abar).symm
  -- `ρ g' W = W − |G| • (g' − 1)` in `I_G` (cocycle identity + reindexing `τ ↦ g'τ`).
  have hWinv : (TateCohomology.splitAugIdeal (G := G)).ρ g' W
      = W - (Fintype.card G) • TateCohomology.augElt g' := by
    rw [hWdef, map_sum]
    rw [Finset.sum_congr rfl (fun τ _ =>
      show (TateCohomology.splitAugIdeal (G := G)).ρ g' (TateCohomology.augElt τ)
          = TateCohomology.augElt (g' * τ) - TateCohomology.augElt g' from by
        rw [augElt_mul]; abel)]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft g') (fun τ => TateCohomology.augElt τ)]
    simp only [Equiv.coe_mulLeft]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  -- The core algebra, stated in the pinned `hV2` tensor type (no diamond):
  -- `(ρ g' W) ⊗ ā = W ⊗ ā − (|G| • (g'−1)) ⊗ ā = W ⊗ ā − 0 = W ⊗ ā`, where the vanishing
  -- uses `(|G| • (g'−1)) ⊗ ā = (g'−1) ⊗ (|G| • ā) = (g'−1) ⊗ 0 = 0` computed through the
  -- `hV2`-pinned bilinear map `TensorProduct.mk ℤ _ _ (g'−1)` and `map_nsmul`/`map_zero`.
  have hfinal : @TensorProduct.tmul ℤ _ _ _ _ _
        (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.QZMod (G := G)).hV2
        ((TateCohomology.splitAugIdeal (G := G)).ρ g' W) abar
      = @TensorProduct.tmul ℤ _ _ _ _ _
          (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.QZMod (G := G)).hV2
          W abar := by
    rw [hWinv, TensorProduct.sub_tmul, sub_eq_self]
    calc @TensorProduct.tmul ℤ _ _ _ _ _
            (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.QZMod (G := G)).hV2
            ((Fintype.card G) • TateCohomology.augElt g') abar
        = (Fintype.card G) • (@TensorProduct.mk ℤ _ _ _ _ _
            (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.QZMod (G := G)).hV2
            (TateCohomology.augElt g') abar) := rfl
      _ = (@TensorProduct.mk ℤ _ _ _ _ _
            (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.QZMod (G := G)).hV2
            (TateCohomology.augElt g')) ((Fintype.card G) • abar) := (map_nsmul _ _ _).symm
      _ = (@TensorProduct.mk ℤ _ _ _ _ _
            (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.QZMod (G := G)).hV2
            (TateCohomology.augElt g')) 0 := by rw [hcard]
      _ = 0 := map_zero _
  -- Assemble.  `ρ g' (W ⊗ ā) = (ρ g' W) ⊗ ā` holds definitionally (`ℚ/ℤ` factor trivial).
  rw [hz]
  exact hfinal

/-- **The source class `[z] ∈ Ĥ⁰(G, I_G ⊗ ℚ/ℤ)`** of the δ₄ formula
(`thm:finrec-explicit`), named via the norm-quotient description
`Ĥ⁰ ≅ (I_G⊗ℚ/ℤ)ᴳ / N_G(I_G⊗ℚ/ℤ)` (`tateCohomologyIsoNormQuotient`): the invariant
`z = deltaFourZ` (invariance `deltaFourZ_isInvariant`) is sent into
`H⁰ = (I_G⊗ℚ/ℤ)ᴳ` via `groupCohomology.H0Iso.inv`, reduced mod the norm by
`cokernel.π (tateH0Norm _)`, and transported back to Tate degree `0` by
`tateCohomologyIsoNormQuotient.inv`.  The invariant representative is fed directly
into `(H0Iso _).inv.hom`, so its `Module ℤ`-instance is taken from the iso's
domain (dodging the `Rep ℤ` `Module ℤ`-diamond). -/
-- blueprint.tex thm:finrec-explicit (source class [z] of δ₄)
noncomputable def deltaFourSource (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a) :
    tateCohomology (sThree (G := G)).X₃ 0 :=
  (TateCohomology.tateCohomologyIsoNormQuotient (sThree (G := G)).X₃).inv.hom
    ((cokernel.π (TateCohomology.tateH0Norm (sThree (G := G)).X₃)).hom
      ((groupCohomology.H0Iso (sThree (G := G)).X₃).inv.hom
        ⟨deltaFourZ a, fun g' => deltaFourZ_isInvariant a n hn g'⟩))

/-- **The lift `1`-cochain `x = (ρ ↦ (ρ − 1) ⊗ (−n))`** in `(S3).X₁ = I_G ⊗ ℤ`
(`thm:finrec-explicit`, blueprint.tex §sec:finrec).  This is the degree-`1`
cochain whose class realises `δ₄([z])`; it is the `I_G ⊗ ℤ` lift of the
coboundary `∂¹ y`, with `n : ℤ` the integer `g·a` (`(n : ℚ) = |G|·a`).  Uses the
pinned-`hV2` tmul pattern of `deltaFourZ`/`deltaFourY` to dodge the `Rep ℤ`
`Module ℤ` diamond.  (`a` is carried only for signature symmetry with the rest
of the δ₄ family; the cochain depends on `a` only through `n = g·a`.) -/
-- blueprint.tex thm:finrec-explicit (x = (ρ ↦ (ρ−1) ⊗ (−n)), I_G⊗ℤ lift of ∂¹y)
noncomputable def deltaFourX (a : ℚ) (n : ℤ) : G → (sThree (G := G)).X₁.V :=
  have _ := a
  fun ρ => @TensorProduct.tmul ℤ _ _ _ _ _
    (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₁.hV2
    (TateCohomology.augElt ρ) (-n : ℤ)

omit [DecidableEq G] in
/-- **`hy`: `g ∘ y = z`** (`thm:finrec-explicit`).  The map `g = (S3).g = I_G ◁ (ℚ ↠ ℚ/ℤ)`
sends the ℚ-lift `y = deltaFourY a = Σ_τ (τ−1) ⊗ a` to `z = deltaFourZ a = Σ_τ (τ−1) ⊗ ā`,
by tensor-naturality on each summand: `(id ⊗ mkQ)((τ−1) ⊗ a) = (τ−1) ⊗ ā`. -/
-- blueprint.tex thm:finrec-explicit (hy : g(y) = z)
theorem deltaFourY_maps_to_deltaFourZ (a : ℚ) :
    (sThree (G := G)).g.hom (deltaFourY a) = deltaFourZ a := by
  let iM : Module ℤ ↑(TateCohomology.splitAugIdeal (G := G)) :=
    (TateCohomology.splitAugIdeal (G := G)).hV2
  let iQ : Module ℤ ↑((TateCohomology.qSES G).X₂) :=
    ((TateCohomology.qSES G).X₂).hV2
  let iZ : Module ℤ ↑((TateCohomology.qSES G).X₁) :=
    ((TateCohomology.qSES G).X₁).hV2
  let iQZ : Module ℤ ↑(TateCohomology.QZMod (G := G)) :=
    (TateCohomology.QZMod (G := G)).hV2
  rw [deltaFourY, deltaFourZ, map_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  change ((TateCohomology.splitAugIdeal (G := G)) ◁ (TateCohomology.qSES G).g).hom
        (@TensorProduct.tmul ℤ _ _ _ _ _
          (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
          (TateCohomology.augElt τ) (a : ℚ))
      = @TensorProduct.tmul ℤ _ _ _ _ _
          (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.QZMod (G := G)).hV2
          (TateCohomology.augElt τ)
          (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V)
  rw [Rep.hom_whiskerLeft, Representation.IntertwiningMap.lTensor_apply]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
omit [DecidableEq G] in
/-- **`hx`: `f ∘ x = ∂⁰ y`** (`thm:finrec-explicit`), the coboundary computation in
`I_G ⊗ ℚ`.  With `y = deltaFourY a = W ⊗ a` (`W = Σ_τ (τ−1)`), `d₀₁ y (ρ) = ρ·y − y`,
and `ρ·W = W − |G|·(ρ−1)` (the `hWinv` reindexing of `deltaFourZ_isInvariant`), so
`d₀₁ y (ρ) = (ρ·W − W) ⊗ a = (−|G|·(ρ−1)) ⊗ a = (ρ−1) ⊗ (−n : ℚ)`
(`(n : ℚ) = |G|·a`).  On the other side `f = (S3).f = I_G ◁ (ℤ ↪ ℚ)` gives
`f(x ρ) = f((ρ−1) ⊗ (−n : ℤ)) = (ρ−1) ⊗ (−n : ℚ)`. -/
-- blueprint.tex thm:finrec-explicit (hx : f ∘ x = ∂⁰ y)
theorem deltaFourX_coboundary (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a) :
    ⇑(sThree (G := G)).f.hom ∘ deltaFourX a n
      = groupCohomology.d₀₁ (sThree (G := G)).X₂ (deltaFourY a) := by
  -- Length (~100 lines): intrinsic here, justified. The computation itself
  -- (`∂⁰(W ⊗ a)(ρ) = (ρ−1) ⊗ (−n)`) is three lines on paper; the bulk (`hrhs`, ~60 lines)
  -- routes every tensor manipulation through pinned-`hV2` bilinear maps because generic
  -- `smul_tmul`/`sub_tmul` rewrites stall on the `Rep ℤ` `Module ℤ` diamond (BUMP.md §A.1).
  -- Extracting `hrhs` alone would only move the same lines; the real fix is a pinned
  -- `tmul` API for `Rep ℤ` whiskerings (construction), out of scope for this port.
  let iM : Module ℤ ↑(TateCohomology.splitAugIdeal (G := G)) :=
    (TateCohomology.splitAugIdeal (G := G)).hV2
  let iQ : Module ℤ ↑((TateCohomology.qSES G).X₂) :=
    ((TateCohomology.qSES G).X₂).hV2
  let iZ : Module ℤ ↑((TateCohomology.qSES G).X₁) :=
    ((TateCohomology.qSES G).X₁).hV2
  funext ρ
  set W : (TateCohomology.splitAugIdeal (G := G)).V :=
    ∑ τ : G, TateCohomology.augElt τ with hWdef
  -- `ρ·W = W − |G|·(ρ−1)` (cocycle identity + reindexing `τ ↦ ρτ`).
  have hWinv : (TateCohomology.splitAugIdeal (G := G)).ρ ρ W
      = W - (Fintype.card G) • TateCohomology.augElt ρ := by
    rw [hWdef, map_sum]
    rw [Finset.sum_congr rfl (fun τ _ =>
      show (TateCohomology.splitAugIdeal (G := G)).ρ ρ (TateCohomology.augElt τ)
          = TateCohomology.augElt (ρ * τ) - TateCohomology.augElt ρ from by
        rw [augElt_mul]; abel)]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft ρ) (fun τ => TateCohomology.augElt τ)]
    simp only [Equiv.coe_mulLeft]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  -- RHS: `d₀₁ y (ρ) = (ρ·W) ⊗ a − W ⊗ a = (ρ−1) ⊗ (−n : ℚ)`.  We route the whole
  -- computation through the pinned-`hV2` bilinear map `Φ = (· ⊗ a)` and the linear map
  -- `ψ = ((ρ−1) ⊗ ·)`, avoiding generic `smul_tmul`/`sub_tmul` rewrites (which stall on
  -- the `Rep ℤ` `Module ℤ` tensor diamond).
  -- Pin the ℚ-factor as a *carrier* element `aV : ↑(qSES.X₂)` (not the raw `ℚ`), so all the
  -- tmul manipulations below are type-correct at `instances` transparency (the `Rep ℤ`
  -- `Module ℤ` tensor diamond otherwise blocks every `rw` on `· ⊗ (a : ℚ)`).
  set aV : ↑((TateCohomology.qSES G).X₂) := (a : ℚ) with haV
  set nV : ↑((TateCohomology.qSES G).X₂) := (-n : ℚ) with hnV
  have hrhs : groupCohomology.d₀₁ (sThree (G := G)).X₂ (deltaFourY a) ρ
      = @TensorProduct.tmul ℤ _ _ _ _ _
          (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
          (TateCohomology.augElt ρ) nV := by
    -- `y = deltaFourY a = W ⊗ aV`.
    have hy : deltaFourY a
        = @TensorProduct.tmul ℤ _ _ _ _ _
            (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
            W aV := by
      rw [deltaFourY, hWdef, ← haV]
      exact (TensorProduct.sum_tmul Finset.univ (fun τ => TateCohomology.augElt τ) aV).symm
    -- `(S3).X₂.ρ ρ (W ⊗ aV) = (ρ·W) ⊗ aV` (trivial ℚ-factor).
    have hact : (sThree (G := G)).X₂.ρ ρ
          (@TensorProduct.tmul ℤ _ _ _ _ _
            (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
            W aV)
        = @TensorProduct.tmul ℤ _ _ _ _ _
            (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
            ((TateCohomology.splitAugIdeal (G := G)).ρ ρ W) aV := rfl
    rw [groupCohomology.d₀₁_hom_apply, hy, hact, hWinv, TensorProduct.sub_tmul]
    -- The remaining identity is stated with an *explicit* `TensorProduct` type, so the
    -- additive/`mk` rewrites below run without stalling on the `↑sThree.X₂` vs `⊗` diamond;
    -- `exact` then transports it to the `↑sThree.X₂`-typed goal up to defeq.
    exact (show
        (@TensorProduct.tmul ℤ _ _ _ _ _
            (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2 W aV)
          - (@TensorProduct.tmul ℤ _ _ _ _ _
            (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
            ((Fintype.card G) • TateCohomology.augElt ρ) aV)
          - (@TensorProduct.tmul ℤ _ _ _ _ _
            (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2 W aV)
        = @TensorProduct.tmul ℤ _ _ _ _ _
            (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
            (TateCohomology.augElt ρ) nV from by
      rw [sub_right_comm, sub_self, zero_sub]
      calc -(@TensorProduct.tmul ℤ _ _ _ _ _
                (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
                ((Fintype.card G) • TateCohomology.augElt ρ) aV)
          = -((Fintype.card G) • (@TensorProduct.mk ℤ _ _ _ _ _
                (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
                (TateCohomology.augElt ρ) aV)) := rfl
        _ = -(@TensorProduct.mk ℤ _ _ _ _ _
                (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
                (TateCohomology.augElt ρ) ((Fintype.card G) • aV)) := by
              rw [← map_nsmul]
        _ = @TensorProduct.mk ℤ _ _ _ _ _
                (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
                (TateCohomology.augElt ρ) (-((Fintype.card G) • aV)) := by
              rw [← map_neg]
        _ = @TensorProduct.mk ℤ _ _ _ _ _
                (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
                (TateCohomology.augElt ρ) nV := by
              have hsc : (-((Fintype.card G) • aV) : ↑((TateCohomology.qSES G).X₂)) = nV := by
                have hq : (-((Fintype.card G) • (a : ℚ)) : ℚ) = (-n : ℚ) := by
                  rw [nsmul_eq_mul]; linarith [hn]
                exact hq
              rw [hsc]
        _ = @TensorProduct.tmul ℤ _ _ _ _ _
                (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
                (TateCohomology.augElt ρ) nV := rfl)
  -- LHS: `f(x ρ) = (ρ−1) ⊗ (−n : ℚ)`.
  have hlhs : (sThree (G := G)).f.hom (deltaFourX a n ρ)
      = @TensorProduct.tmul ℤ _ _ _ _ _
          (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₂.hV2
          (TateCohomology.augElt ρ) nV := by
    rw [deltaFourX]
    change ((TateCohomology.splitAugIdeal (G := G)) ◁ (TateCohomology.qSES G).f).hom
          (@TensorProduct.tmul ℤ _ _ _ _ _
            (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₁.hV2
            (TateCohomology.augElt ρ) (-n : ℤ))
        = _
    rw [Rep.hom_whiskerLeft, Representation.IntertwiningMap.lTensor_apply]
    rfl
  rw [Function.comp_apply, hlhs, hrhs]

omit [Finite G] [DecidableEq G] in
/-- **`deltaFourX` transport through the right-unitor** `sThree_X₁_iso : I_G⊗ℤ ≅ I_G`
(`thm:finrec-explicit`): the reindexed cochain `x = deltaFourX a n` read through the
right-unitor is `(−n) • x_aug`, i.e. `ρ_.hom((ρ−1) ⊗ (−n)) = (−n) • (ρ−1)`.  This is
what lets the assembly child rewrite the `H1π (sThree.X₁)`-class of `deltaFourX` into
the `H1π (I_G)`-class of `(−n) • augCocycle`. -/
-- blueprint.tex thm:finrec-explicit (x transported through ρ_ = (−n)•x_aug)
theorem deltaFourX_transport (a : ℚ) (n : ℤ) (ρ : G) :
    (sThree_X₁_iso (G := G)).hom.hom (deltaFourX a n ρ)
      = (-n) • TateCohomology.augElt ρ := by
  let iM : Module ℤ ↑(TateCohomology.splitAugIdeal (G := G)) :=
    (TateCohomology.splitAugIdeal (G := G)).hV2
  rw [deltaFourX]
  set nZ : ↑((TateCohomology.qSES G).X₁) := (-n : ℤ) with hnZ
  change (Representation.TensorProduct.rid ℤ (TateCohomology.splitAugIdeal (G := G)).ρ)
      (@TensorProduct.tmul ℤ _ _ _ _ _
        (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.qSES G).X₁.hV2
        (TateCohomology.augElt ρ) nZ)
      = (-n) • TateCohomology.augElt ρ
  rw [Representation.TensorProduct.rid_apply]
  rw [hnZ]
  -- The two `ℤ`-scalar actions on `I_G` (the pinned `hV2 Module ℤ` and the `AddGroup` `zsmul`)
  -- agree: `int_smul_eq_zsmul` (uniqueness of `Module ℤ` structures).
  exact int_smul_eq_zsmul _ (-n) (TateCohomology.augElt ρ)

omit [DecidableEq G] in
/-- **`H¹`-functoriality along the right-unitor** `sThree_X₁_iso : I_G⊗ℤ ≅ I_G`
(`thm:finrec-explicit`): the class of the lift cocycle `x = deltaFourX a n` (a cocycle by
`deltaFourX_coboundary`) maps to the class of `(−n) • augCocycle`; pointwise this is
`deltaFourX_transport`. -/
-- blueprint.tex thm:finrec-explicit ([x] ↦ [(−n)•x_aug] along ρ_)
theorem groupCohomology_map_sThree_X₁_iso_deltaFourX (a : ℚ) (n : ℤ)
    (hn : (n : ℚ) = Fintype.card G * a) :
    (groupCohomology.map (MonoidHom.id G) (sThree_X₁_iso (G := G)).hom 1).hom
        ((groupCohomology.H1π (sThree (G := G)).X₁)
          ⟨deltaFourX a n,
            groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁ (sThree_shortExact (G := G))
              (deltaFourX_coboundary a n hn)⟩)
      = (groupCohomology.H1π (TateCohomology.splitAugIdeal (G := G))).hom
          ((-n) • augCocycle (G := G)) := by
  -- Length (~40 lines): `H1π = isoCocycles₁.inv ≫ π`, then `π`-naturality on the explicit
  -- cocycle (`map_id_π_cocyclesMk`); the two `1`-cochains agree pointwise
  -- (`deltaFourX_transport`). Necessary as is: the shorter Mathlib route
  -- `H1π_comp_map_apply` + `coe_mapCocycles₁` stalls on `cochainsMap₁`'s `ModuleCat.ofHom`
  -- (the `Pi.Function.module` vs `AddCommGroup.toIntModule` diamond on `G → X`, an upstream
  -- construction); the pointwise `cochainsIso₁.inv` steps `hL`/`hR` have no Mathlib
  -- `_apply` lemma. Not circular.
  set c : groupCohomology.cocycles₁ (sThree (G := G)).X₁ :=
    ⟨deltaFourX a n,
      groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁ (sThree_shortExact (G := G))
        (deltaFourX_coboundary a n hn)⟩ with hcdef
  rw [groupCohomology.H1π, ModuleCat.comp_apply,
    ← groupCohomology.cocyclesMk₁_eq (sThree (G := G)).X₁ c]
  rw [groupCohomology.map_id_π_cocyclesMk (sThree_X₁_iso (G := G)).hom
      ((groupCohomology.cochainsIso₁ (sThree (G := G)).X₁).inv c) _]
  rw [groupCohomology.H1π, ModuleCat.comp_apply,
    ← groupCohomology.cocyclesMk₁_eq (TateCohomology.splitAugIdeal (G := G))
        ((-n) • augCocycle (G := G))]
  congr 1
  apply (ModuleCat.mono_iff_injective
    (groupCohomology.iCocycles (TateCohomology.splitAugIdeal (G := G)) 1)).1 inferInstance
  rw [groupCohomology.iCocycles_mk, groupCohomology.iCocycles_mk]
  funext σ
  change (sThree_X₁_iso (G := G)).hom.hom
        ((groupCohomology.cochainsIso₁ (sThree (G := G)).X₁).inv c σ)
      = (groupCohomology.cochainsIso₁ (TateCohomology.splitAugIdeal (G := G))).inv
          ((-n) • augCocycle (G := G)) σ
  have hL : (groupCohomology.cochainsIso₁ (sThree (G := G)).X₁).inv c σ
      = (c : G → (sThree (G := G)).X₁) (σ 0) := rfl
  have hR : (groupCohomology.cochainsIso₁ (TateCohomology.splitAugIdeal (G := G))).inv
        ((-n) • augCocycle (G := G)) σ
      = (((-n) • augCocycle (G := G)
          : groupCohomology.cocycles₁ (TateCohomology.splitAugIdeal (G := G)))
          : G → (TateCohomology.splitAugIdeal (G := G))) (σ 0) := rfl
  rw [hL, hR, ← groupCohomology.cocycles₁.val_eq_coe ((-n) • augCocycle (G := G)),
    AddSubgroupClass.coe_zsmul, Pi.smul_apply, groupCohomology.cocycles₁.val_eq_coe,
    augCocycle_apply,
    hcdef]
  exact deltaFourX_transport a n (σ 0)

omit [DecidableEq G] in
/-- **δ₄ cochain formula** `\label{thm:finrec-explicit}` (blueprint.tex §sec:finrec):
`δ₄([z]) = [−g·a·x]` in `Ĥ¹(G, I_G)`, where the right-hand side is the class of
the `1`-cocycle `ρ ↦ −g·a·(ρ − 1) = (−n) • augCocycle` (`(n : ℚ) = g·a`), viewed
in `Ĥ¹(G, I_G)` via `tateCohomologyIsoGroupCohomology (I_G) 1`.  The left-hand
side is `deltaFour` applied to the source class `deltaFourSource`.  Faithful
statement; the proof (the `∂¹(Σ_τ(τ−1)⊗a)(ρ) = −g·a·(ρ−1)` coboundary computation
via `cokernelπ_comp_tateδ_zero` + `groupCohomology.δ₀_apply`, and the `z`
invariance) is deferred to `finrec-3-2-1-3-3-3`. -/
-- blueprint.tex thm:finrec-explicit (δ₄ : N_G⊗ā ↦ −g·a·x)
theorem deltaFour_columnSum (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a) :
    (deltaFour (G := G)).hom (deltaFourSource a n hn) =
      (TateCohomology.tateCohomologyIsoGroupCohomology
            (TateCohomology.splitAugIdeal (G := G)) 1).inv.hom
        ((groupCohomology.H1π (TateCohomology.splitAugIdeal (G := G))).hom
          ((-n) • augCocycle (G := G))) := by
  -- Length (~60 lines): three independent pieces — Mathlib's `δ₀_apply` on the explicit lift
  -- (`hδ`), the `tateδ 0`/`δ` seam (`cokernelπ_comp_tateδ_zero`), and functoriality of `H¹`
  -- along `sThree_X₁_iso` (`hfun`), the last extracted as
  -- `groupCohomology_map_sThree_X₁_iso_deltaFourX`. The rest is the naturality square of
  -- `tateCohomologyIsoGroupCohomology`; no further general lemma, not circular.
  -- The lift `1`-cochain `x = deltaFourX a n` satisfies `f ∘ x = ∂⁰ y`.
  have hx : ⇑(sThree (G := G)).f.hom ∘ deltaFourX a n
      = groupCohomology.d₀₁ (sThree (G := G)).X₂ (deltaFourY a) :=
    deltaFourX_coboundary a n hn
  -- Mathlib's ordinary degree-0 connecting map on `z` (`δ₀_apply`).  `z` is the invariant
  -- `deltaFourZ a` fed to the anonymous constructor, elaborated against the expected
  -- `X₃.ρ.invariants` type (dodging the `Rep ℤ` `Module ℤ` diamond, as in `deltaFourSource`).
  have hδ := groupCohomology.δ₀_apply (sThree_shortExact (G := G))
    ⟨deltaFourZ a, fun g' => deltaFourZ_isInvariant a n hn g'⟩ (deltaFourY a)
    (deltaFourY_maps_to_deltaFourZ a) (deltaFourX a n) hx
  -- Seam interface transporting `tateδ 0` to Mathlib's ordinary `δ`.
  have seam := TateCohomology.cokernelπ_comp_tateδ_zero (sThree_shortExact (G := G))
  have happ := congrArg
    (fun m => m.hom ((groupCohomology.H0Iso (sThree (G := G)).X₃).inv.hom
      ⟨deltaFourZ a, fun g' => deltaFourZ_isInvariant a n hn g'⟩)) seam
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- `deltaFourSource` is definitionally the cokernel-representative form fed to the seam.
  have hsrc : deltaFourSource a n hn
      = (TateCohomology.tateCohomologyIsoNormQuotient (sThree (G := G)).X₃).inv.hom
          ((cokernel.π (TateCohomology.tateH0Norm (sThree (G := G)).X₃)).hom
            ((groupCohomology.H0Iso (sThree (G := G)).X₃).inv.hom
              ⟨deltaFourZ a, fun g' => deltaFourZ_isInvariant a n hn g'⟩)) := by
    rw [deltaFourSource]
  rw [← hsrc, hδ] at happ
  -- `happ : (isoGC (sThree.X₁) 1).hom (tateδ 0 (deltaFourSource))
  --   = H1π (sThree.X₁) ⟨deltaFourX,_⟩`.
  -- **Group-cohomology functoriality** sending `[deltaFourX]` to `[(-n)•augCocycle]` along `φ`.
  have hfun := groupCohomology_map_sThree_X₁_iso_deltaFourX a n hn
  rw [← groupCohomology.functor_map] at hfun
  -- **Pointwise naturality** of the comparison iso along `φ = sThree_X₁_iso.hom`.  Splitting
  -- the naturality square at a *generic* `y : Ĥ¹(sThree.X₁)` keeps every composite boundary
  -- clean (`H¹`, `↑1`), dodging the `0+1` vs `↑1` Tate-degree defeq that blocks `comp_apply`
  -- when the concrete point `tateδ 0 (deltaFourSource)` (type `Ĥ¹` at degree `0+1`) is plugged
  -- directly into a composite.  Instantiating `hnp` at that point is a plain function
  -- application, where the `0+1`/`↑1` defeq is discharged transparently.
  have hnat := TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology
    (sThree_X₁_iso (G := G)).hom 1
  rw [groupCohomology.functor_map] at hfun
  -- Instantiate the naturality square at the *concrete* point `tateδ 0 (deltaFourSource)`.  We
  -- state `hnpX` in already-split form (matching the goal exactly), proving it from the
  -- morphism-level `hnat` by `ConcreteCategory.congr_hom`; the `↑1`/`1` Tate-degree and
  -- `functor.map`/`groupCohomology.map` mismatches are all discharged by defeq in the `:=`.
  have hnpX :
      (TateCohomology.tateCohomologyIsoGroupCohomology
            (TateCohomology.splitAugIdeal (G := G)) 1).hom.hom
          (((tateCohomologyFunctor 1).map (sThree_X₁_iso (G := G)).hom).hom
            ((TateCohomology.δ (sThree_shortExact (G := G)) 0).hom (deltaFourSource a n hn)))
        = (groupCohomology.map (MonoidHom.id G) (sThree_X₁_iso (G := G)).hom 1).hom
            ((TateCohomology.tateCohomologyIsoGroupCohomology (sThree (G := G)).X₁ 1).hom.hom
              ((TateCohomology.δ (sThree_shortExact (G := G)) 0).hom
                (deltaFourSource a n hn))) :=
    ConcreteCategory.congr_hom hnat
      ((TateCohomology.δ (sThree_shortExact (G := G)) 0).hom (deltaFourSource a n hn))
  rw [deltaFour_eq, ModuleCat.hom_comp, LinearMap.comp_apply, ← hfun, ← happ]
  -- Finish with a defeq-tolerant `exact` (the residual `↑1`/`1` Tate-degree mismatch survives
  -- into the term but is discharged definitionally here, where syntactic `rw` cannot match).
  exact ((congrArg (TateCohomology.tateCohomologyIsoGroupCohomology
      (TateCohomology.splitAugIdeal (G := G)) 1).inv.hom hnpX.symm).trans
    (ModuleCat.inv_hom_apply _ _)).symm

/-! ## The δ₃ cochain formula `ā ↦ Σ_τ (τ−1) ⊗ ā` (finrec-3-2-1-3-4)

The blueprint cochain formula for the connecting map `δ₃ = deltaThree` of (S2)
`0 → I_G⊗ℚ/ℤ → ℤ[G]⊗ℚ/ℤ → ℚ/ℤ → 0` in Tate degree `-1`
(blueprint.tex §sec:finrec, `\label{thm:finrec-explicit}`):

    δ₃ : [ā] ↦ [Σ_τ (τ − 1) ⊗ ā]      (via ∂⁰(1⊗ā) = N_G(1⊗ā) = Σ_τ τ⊗ā),

where `ā = a mod ℤ` for `a : ℚ` with `|G|·ā = 0` (`(n : ℚ) = |G|·a`, so `ā`
represents a class in `Ĥ⁻¹(G, ℚ/ℤ) = ₙ(ℚ/ℤ)/I_G(ℚ/ℤ)`) and `N_G = Σ_{τ∈G} τ`.
The seam differential at `-1 → 0` is the norm `N_G` (`Rep.tateNorm`); lifting `ā`
to `1 ⊗ ā ∈ ℤ[G]⊗ℚ/ℤ` and applying `N_G` yields `Σ_τ τ ⊗ ā`, which since
`|G|·ā = 0` equals `Σ_τ (τ − 1) ⊗ ā ∈ I_G⊗ℚ/ℤ` (the `Σ_τ 1 ⊗ ā = 1 ⊗ |G|·ā = 0`
correction uses precisely the `Ĥ⁻¹` kernel condition).  This is the negative-seam
specialisation of the concrete recipe `TateCohomology.tateNegSeamBottom`
(`finrec-3-2-1-3-1-1-1`), intertwined with `tateδ (-1)` by the square lemma
`TateCohomology.tateCohomologyNegOneIso_comp_tateNegSeamBottom`
(`finrec-3-2-1-3-1-1-2`). -/

/-- **The target tensor element `Σ_τ (τ − 1) ⊗ ā`** in `(S2).X₁ = I_G ⊗ ℚ/ℤ`
(`thm:finrec-explicit`, blueprint.tex §sec:finrec).  Here `τ − 1 = augElt τ` and
`ā = a mod ℤ = Submodule.Quotient.mk a ∈ QZMod = ℚ ⧸ (ℤ·1)`.  Note `(S2).X₁` and
`(S3).X₃` are both the monoidal tensor `I_G ⊗ ℚ/ℤ`, so this is the same element as
`deltaFourZ a`; it is repeated at the `(S2).X₁` type for signature clarity. -/
-- blueprint.tex thm:finrec-explicit (Σ_τ (τ−1) ⊗ ā, target representative of δ₃)
noncomputable def deltaThreeZ (a : ℚ) : (sTwo (G := G)).X₁.V :=
  ∑ τ : G, @TensorProduct.tmul ℤ _ _ _ _ _
    (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.QZMod (G := G)).hV2
    (TateCohomology.augElt τ)
    (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V)

omit [DecidableEq G] in
/-- **`G`-invariance of `Σ_τ (τ − 1) ⊗ ā`** (`thm:finrec-explicit`): identical to
`deltaFourZ_isInvariant` since `(S2).X₁ = (S3).X₃ = I_G ⊗ ℚ/ℤ` as `Rep ℤ G`.  Uses
`|G|·ā = 0` (`(n : ℚ) = |G|·a`), so `Σ_τ (τ − 1) ⊗ ā ∈ (I_G ⊗ ℚ/ℤ)ᴳ`. -/
-- blueprint.tex thm:finrec-explicit (Σ_τ (τ−1) ⊗ ā ∈ (I_G ⊗ ℚ/ℤ)ᴳ)
theorem deltaThreeZ_isInvariant (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a)
    (g' : G) :
    (sTwo (G := G)).X₁.ρ g' (deltaThreeZ a) = deltaThreeZ a :=
  deltaFourZ_isInvariant a n hn g'

/-- **The source class `[ā] ∈ Ĥ⁻¹(G, ℚ/ℤ)` of the δ₃ formula**
(`thm:finrec-explicit`), named via the concrete norm-kernel description
`Ĥ⁻¹ ≅ ₙ(ℚ/ℤ)/I_G(ℚ/ℤ)` (`tateCohomologyNegOneIsoKerNorm`): the coinvariants
class `[ā]` of `ā = a mod ℤ`, packaged with the kernel-membership proof
`N_G ā = |G|·ā = 0` (`(n : ℚ) = |G|·a`), transported back to Tate degree `-1`
through `tateCohomologyNegOneIsoKerNorm.inv`.  Routes the membership through the
general-`A` lemma `normCoinvariants_mk_eq_zero_of_sum_rho` to dodge the `Rep ℤ`
`Module ℤ` diamond, as in `augEltCoinvKer`. -/
-- blueprint.tex thm:finrec-explicit (source class [ā] ∈ Ĥ⁻¹(G, ℚ/ℤ) of δ₃)
noncomputable def deltaThreeSource (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a) :
    tateCohomology (TateCohomology.QZMod (G := G)) (-1) :=
  (TateCohomology.tateCohomologyNegOneIsoKerNorm
      (TateCohomology.QZMod (G := G))).inv.hom
  ⟨((Rep.coinvariantsMk ℤ G).app (TateCohomology.QZMod (G := G))).hom
      (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V),
    normCoinvariants_mk_eq_zero_of_sum_rho _ _ <| by
      -- `QZMod` is trivial, so `ρ σ ā = ā` and `Σ_σ ρ σ ā = |G|·ā = mk (n : ℚ) = 0`.
      have hconst : ∀ σ : G,
          (TateCohomology.QZMod (G := G)).ρ σ
              (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V)
            = (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V) :=
        fun σ => rfl
      rw [Finset.sum_congr rfl (fun σ _ => hconst σ), Finset.sum_const, Finset.card_univ]
      have hpush :
          (Fintype.card G • (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V))
            = Submodule.Quotient.mk (Fintype.card G • a) :=
        (map_nsmul (Submodule.mkQ _) (Fintype.card G) a).symm
      rw [hpush, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      refine ⟨n, ?_⟩
      rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, hn]⟩

/-- **The target class `[Σ_τ (τ − 1) ⊗ ā] ∈ Ĥ⁰(G, I_G⊗ℚ/ℤ)` of the δ₃ formula**
(`thm:finrec-explicit`), named via the norm-quotient description
`Ĥ⁰ ≅ (I_G⊗ℚ/ℤ)ᴳ / N_G(I_G⊗ℚ/ℤ)` (`tateCohomologyIsoNormQuotient`): the
invariant `Σ_τ (τ − 1) ⊗ ā = deltaThreeZ a` (invariance `deltaThreeZ_isInvariant`)
is sent into `H⁰ = (I_G⊗ℚ/ℤ)ᴳ` via `groupCohomology.H0Iso.inv`, reduced mod the
norm by `cokernel.π (tateH0Norm _)`, and transported back to Tate degree `0` by
`tateCohomologyIsoNormQuotient.inv`.  Same construction as `deltaFourSource`. -/
-- blueprint.tex thm:finrec-explicit (target class [Σ_τ (τ−1) ⊗ ā] of δ₃)
noncomputable def deltaThreeTarget (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a) :
    tateCohomology (sTwo (G := G)).X₁ 0 :=
  (TateCohomology.tateCohomologyIsoNormQuotient (sTwo (G := G)).X₁).inv.hom
    ((cokernel.π (TateCohomology.tateH0Norm (sTwo (G := G)).X₁)).hom
      ((groupCohomology.H0Iso (sTwo (G := G)).X₁).inv.hom
        ⟨deltaThreeZ a, fun g' => deltaThreeZ_isInvariant a n hn g'⟩))

/-- **The lift `1 ⊗ ā`** in `(S2).X₂ = ℤ[G] ⊗ ℚ/ℤ` used by the negative-seam
recipe for `δ₃` (`thm:finrec-explicit`, blueprint.tex §sec:finrec).  Here
`1 = single (1:G) 1 ∈ ℤ[G] = Rep.leftRegular ℤ G` and `ā = a mod ℤ ∈ ℚ/ℤ`.  It is a
`(S2).g`-lift of the source representative `ā ∈ (S2).X₃ = ℤ ⊗ ℚ/ℤ`. -/
-- blueprint.tex thm:finrec-explicit (negSeamLift representative 1 ⊗ ā for δ₃)
noncomputable def deltaThreeLift (a : ℚ) : (sTwo (G := G)).X₂.V :=
  @TensorProduct.tmul ℤ _ _ _ _ _
    (Rep.leftRegular ℤ G).hV2 (TateCohomology.QZMod (G := G)).hV2
    (MonoidAlgebra.single (1 : G) (1 : ℤ))
    (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V)

omit [Finite G] [DecidableEq G] in
/-- **`(S2).g` sends the lift `1 ⊗ ā` to `1 ⊗ ā ∈ ℤ ⊗ ℚ/ℤ`.**  Since
`(S2).g = ε ▷ ℚ/ℤ` (whiskering the augmentation `ε : ℤ[G] → ℤ`) and
`ε(single 1 1) = 1`, we get `(ε ▷ ℚ/ℤ)(single 1 1 ⊗ ā) = 1 ⊗ ā`. -/
-- blueprint.tex thm:finrec-explicit (g(1 ⊗ ā) = 1 ⊗ ā)
theorem sTwo_g_deltaThreeLift (a : ℚ) :
    (sTwo (G := G)).g.hom (deltaThreeLift a)
      = @TensorProduct.tmul ℤ _ _ _ _ _
          (Rep.trivial ℤ G ℤ).hV2 (TateCohomology.QZMod (G := G)).hV2
          (1 : ℤ) (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V) := by
  change ((TateCohomology.splittingAug (G := G)) ▷ (TateCohomology.QZMod (G := G))).hom
        (deltaThreeLift a) = _
  rw [deltaThreeLift, Rep.hom_whiskerRight, Representation.IntertwiningMap.rTensor_apply]
  congr 1
  change (TateCohomology.splittingAug (G := G)).hom (MonoidAlgebra.single (1 : G) (1 : ℤ))
    = (1 : ℤ)
  rw [TateCohomology.splittingAug_hom_apply, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, smul_eq_mul, mul_one]

omit [DecidableEq G] in
/-- **`(S2).f` sends `Σ_τ (τ − 1) ⊗ ā` to `N_G (1 ⊗ ā)`.**  This is the core of
the negative-seam recipe for `δ₃` (`thm:finrec-explicit`).  On the left,
`(S2).f = (I_G ↪ ℤ[G]) ▷ ℚ/ℤ` maps `augElt τ ⊗ ā = (τ − 1) ⊗ ā` to
`(single τ 1 − single 1 1) ⊗ ā`; summing over `τ` gives
`Σ_τ single τ 1 ⊗ ā − |G|·(single 1 1 ⊗ ā)`, and the correction term vanishes
because `|G|·ā = 0` (`(n : ℚ) = |G|·a`), so `single 1 1 ⊗ (|G|·ā) = 0`.  On the
right, `N_G (1 ⊗ ā) = Σ_σ σ·(single 1 1) ⊗ ā = Σ_σ single σ 1 ⊗ ā`, matching. -/
-- blueprint.tex thm:finrec-explicit (f(Σ_τ (τ−1) ⊗ ā) = N_G(1 ⊗ ā) = Σ_σ σ ⊗ ā)
theorem sTwo_f_deltaThreeZ (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a) :
    (sTwo (G := G)).f.hom (deltaThreeZ a)
      = (sTwo (G := G)).X₂.ρ.norm (deltaThreeLift a) := by
  -- Length (~70 lines): necessary as written; the arithmetic
  -- (`Σ_τ (τ−1) ⊗ ā = N_G(1 ⊗ ā)` using `|G|·ā = 0`) is short, the rest is the pinned-`hV2`
  -- `tmul` bookkeeping of the `Rep ℤ` tensor diamond (BUMP.md §A.1); same missing general
  -- `tmul` API as `deltaFourZ_isInvariant`. Not circular.
  let iL : Module ℤ ↑(Rep.leftRegular ℤ G) := (Rep.leftRegular ℤ G).hV2
  let iI : Module ℤ ↑(TateCohomology.splitAugIdeal (G := G)) :=
    (TateCohomology.splitAugIdeal (G := G)).hV2
  let iQZ : Module ℤ ↑(TateCohomology.QZMod (G := G)) :=
    (TateCohomology.QZMod (G := G)).hV2
  set abar : (TateCohomology.QZMod (G := G)).V :=
    (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V) with habar
  -- `|G| • ā = 0` in `ℚ/ℤ`.
  have hcard : (Fintype.card G) • abar = 0 := by
    rw [habar,
      show (Fintype.card G) • (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V)
          = Submodule.Quotient.mk ((Fintype.card G) • a)
        from (Submodule.Quotient.mk_smul _ _ _).symm,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    exact ⟨n, by rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, hn]⟩
  -- LHS: expand `f` over the sum, using `f = (kernel.ι) ▷ ℚ/ℤ` and `augElt_ι`.
  have hlhs : (sTwo (G := G)).f.hom (deltaThreeZ a)
      = ∑ τ : G, @TensorProduct.tmul ℤ _ _ _ _ _
          (Rep.leftRegular ℤ G).hV2 (TateCohomology.QZMod (G := G)).hV2
          (MonoidAlgebra.single τ (1 : ℤ) - MonoidAlgebra.single (1 : G) (1 : ℤ)) abar := by
    rw [deltaThreeZ, map_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    change ((kernel.ι (TateCohomology.splittingAug (G := G)))
            ▷ (TateCohomology.QZMod (G := G))).hom
          (@TensorProduct.tmul ℤ _ _ _ _ _
            (TateCohomology.splitAugIdeal (G := G)).hV2 (TateCohomology.QZMod (G := G)).hV2
            (TateCohomology.augElt τ) abar)
        = _
    rw [Rep.hom_whiskerRight, Representation.IntertwiningMap.rTensor_apply,
      TateCohomology.augElt_ι]
  -- RHS: expand the norm over the group, using `leftRegular.ρ σ (single 1 1) = single σ 1`.
  have hrhs : (sTwo (G := G)).X₂.ρ.norm (deltaThreeLift a)
      = ∑ σ : G, @TensorProduct.tmul ℤ _ _ _ _ _
          (Rep.leftRegular ℤ G).hV2 (TateCohomology.QZMod (G := G)).hV2
          (MonoidAlgebra.single σ (1 : ℤ)) abar := by
    simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [deltaThreeLift]
    -- `ℚ/ℤ` factor is trivial, so `ρ σ (x ⊗ ā) = (leftRegular.ρ σ x) ⊗ ā` definitionally.
    change @TensorProduct.tmul ℤ _ _ _ _ _
          (Rep.leftRegular ℤ G).hV2 (TateCohomology.QZMod (G := G)).hV2
          ((Rep.leftRegular ℤ G).ρ σ (MonoidAlgebra.single (1 : G) (1 : ℤ))) abar
        = _
    congr 1
    rw [show (Rep.leftRegular ℤ G).ρ σ = Representation.ofMulAction ℤ G G σ from rfl,
      Representation.ofMulAction_single, smul_eq_mul, mul_one]
  rw [hlhs, hrhs,
    Finset.sum_congr rfl (fun τ (_ : τ ∈ Finset.univ) =>
      @TensorProduct.sub_tmul ℤ _ _ _ _ _
        (Rep.leftRegular ℤ G).hV2 (TateCohomology.QZMod (G := G)).hV2
        (MonoidAlgebra.single τ (1 : ℤ)) (MonoidAlgebra.single (1 : G) (1 : ℤ)) abar),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  have h0 : (Fintype.card G) • @TensorProduct.tmul ℤ _ _ _ _ _
        (Rep.leftRegular ℤ G).hV2 (TateCohomology.QZMod (G := G)).hV2
        (MonoidAlgebra.single (1 : G) (1 : ℤ)) abar = 0 :=
  calc (Fintype.card G) • @TensorProduct.tmul ℤ _ _ _ _ _
          (Rep.leftRegular ℤ G).hV2 (TateCohomology.QZMod (G := G)).hV2
          (MonoidAlgebra.single (1 : G) (1 : ℤ)) abar
      = (Fintype.card G) • (@TensorProduct.mk ℤ _ _ _ _ _
          (Rep.leftRegular ℤ G).hV2 (TateCohomology.QZMod (G := G)).hV2
          (MonoidAlgebra.single (1 : G) (1 : ℤ)) abar) := rfl
    _ = (@TensorProduct.mk ℤ _ _ _ _ _
          (Rep.leftRegular ℤ G).hV2 (TateCohomology.QZMod (G := G)).hV2
          (MonoidAlgebra.single (1 : G) (1 : ℤ))) ((Fintype.card G) • abar) :=
        (map_nsmul _ _ _).symm
    _ = (@TensorProduct.mk ℤ _ _ _ _ _
          (Rep.leftRegular ℤ G).hV2 (TateCohomology.QZMod (G := G)).hV2
          (MonoidAlgebra.single (1 : G) (1 : ℤ))) 0 := by rw [hcard]
    _ = 0 := map_zero _
  rw [h0, sub_zero]

open TateCohomology in
/-- **The norm-kernel element `[ā] ∈ ₖ(S2.X₃)/I_G(S2.X₃)`** underlying the source
class of `δ₃` (`thm:finrec-explicit`), realised concretely in
`ker (N_G : (S2.X₃)_G → (S2.X₃)ᴳ)` (`normCoinvariantsToInvariants`).  It is the
coinvariants class of `g(1 ⊗ ā) = 1 ⊗ ā ∈ ℤ ⊗ ℚ/ℤ = (S2).X₃` (`sTwo_g_deltaThreeLift`);
the kernel membership `N_G(1 ⊗ ā) = |G|·(1 ⊗ ā) = 1 ⊗ (|G|·ā) = 0` uses the
`Ĥ⁻¹` condition `|G|·ā = 0` (`(n : ℚ) = |G|·a`).  Transporting this through
`sTwo_X₃_iso : ℤ ⊗ ℚ/ℤ ≅ ℚ/ℤ` yields `deltaThreeSource`; that reconciliation is the
job of the assembly task `finrec-3-2-1-3-4-2`. -/
-- blueprint.tex thm:finrec-explicit (source [ā] ∈ ₖ(S2.X₃)/I_G(S2.X₃) for δ₃)
noncomputable def deltaThreeKer (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a) :
    LinearMap.ker (TateCohomology.normCoinvariantsToInvariants (sTwo (G := G)).X₃).hom :=
  ⟨((Rep.coinvariantsMk ℤ G).app (sTwo (G := G)).X₃).hom
      ((sTwo (G := G)).g.hom (deltaThreeLift a)),
    normCoinvariants_mk_eq_zero_of_sum_rho _ _ <| by
      let iX1 : Module ℤ ↑(sTwo (G := G)).X₁ := (sTwo (G := G)).X₁.hV2
      let iX2 : Module ℤ ↑(sTwo (G := G)).X₂ := (sTwo (G := G)).X₂.hV2
      let iX3 : Module ℤ ↑(sTwo (G := G)).X₃ := (sTwo (G := G)).X₃.hV2
      -- `Σ_σ ρσ (g b) = g (Σ_σ ρσ b) = g (N_G b) = g (f(Σ(τ−1)⊗ā)) = 0` (since `g ∘ f = 0`).
      have hcomm : ∀ σ : G,
          (sTwo (G := G)).X₃.ρ σ ((sTwo (G := G)).g.hom (deltaThreeLift a))
            = (sTwo (G := G)).g.hom ((sTwo (G := G)).X₂.ρ σ (deltaThreeLift a)) :=
        fun σ => (Rep.hom_comm_apply (sTwo (G := G)).g σ (deltaThreeLift a)).symm
      rw [Finset.sum_congr rfl (fun σ _ => hcomm σ), ← map_sum]
      have hnorm : ∑ σ : G, (sTwo (G := G)).X₂.ρ σ (deltaThreeLift a)
          = (sTwo (G := G)).X₂.ρ.norm (deltaThreeLift a) := by
        simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply]
      rw [hnorm, ← sTwo_f_deltaThreeZ a n hn]
      have h0 : ((sTwo (G := G)).f ≫ (sTwo (G := G)).g).hom (deltaThreeZ a) = 0 := by
        rw [(sTwo (G := G)).zero]; simp
      rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h0
      exact h0⟩

omit [DecidableEq G] in
/-- The underlying coinvariants class of `deltaThreeKer` is `[(S2).g (1 ⊗ ā)]`. -/
lemma deltaThreeKer_coe (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a) :
    (deltaThreeKer a n hn).1 = Representation.Coinvariants.mk (sTwo (G := G)).X₃.ρ
      ((sTwo (G := G)).g.hom (deltaThreeLift a)) :=
  rfl

omit [DecidableEq G] in
/-- The underlying coinvariants class of `deltaThreeKer`, in the `Rep.coinvariantsMk` spelling
its definition uses: `[(S2).g (1 ⊗ ā)]`. -/
lemma deltaThreeKer_val (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a) :
    (deltaThreeKer a n hn).1 = ((Rep.coinvariantsMk ℤ G).app (sTwo (G := G)).X₃).hom
      ((sTwo (G := G)).g.hom (deltaThreeLift a)) :=
  rfl

-- **δ₃ cochain formula** `deltaThree_columnSum` is stated and proved further
-- below, after the negative-seam specialisation lemma `tateNegSeamBottom_sTwo_apply`
-- it consumes (blueprint.tex thm:finrec-explicit).

/-- Unfolding lemma for `δ₅`. -/
lemma deltaFive_eq :
    deltaFive C c =
      TateCohomology.δ (TateCohomology.splittingSes2_shortExact C c) 1 ≫
        (TateCohomology.tateCohomologyIsoGroupCohomology C 2).hom := rfl

/-- **Cochain formula for `δ₅`** (`\label{thm:finrec-explicit}`, blueprint.tex
§sec:finrec): the connecting map `δ₅` of (S4) `0 → C → C(γ) → I_G → 0` (Tate
degree `1`) carries the class of the augmentation-ideal `1`-cocycle
`x(σ) = σ − 1 ∈ I_G` (`augIdealCocycle`, transported into Tate `Ĥ¹(G, I_G)` via
the positive-degree comparison `tateCohomologyIsoGroupCohomology`) to the class
of the inhomogeneous `2`-cocycle `c` in `H²(G, C)`.  This is the inhomogeneous
coboundary identity `\label{foundations:cochain-complex}`
`(∂b)(σ,τ) = σ·b_τ − b_{στ} + b_σ = c(σ,τ)`, computed via the positive-degree
interface `TateCohomology.tateδ_comp_isoGroupCohomology` (n = 1) and Mathlib's
`groupCohomology.δ₁_apply` on the φ-lift `bElt` of `x` along (S4).  `δ₅` carries
no graded sign. -/
-- blueprint.tex thm:finrec-explicit (δ₅ : x ↦ c on representatives, foundations:cochain-complex)
theorem deltaFive_augIdealCocycle :
    (deltaFive C c).hom
        ((TateCohomology.tateCohomologyIsoGroupCohomology
            (TateCohomology.splitAugIdeal (G := G)) 1).inv.hom
          ((H1π (TateCohomology.splitAugIdeal (G := G))).hom (augIdealCocycle (G := G))))
      = (H2π C).hom c := by
  -- Length (~60 lines): necessary. It is Mathlib's degree-1 connecting map
  -- (`δ₁_apply`-style) on an explicit lift: the lift (`hg`, `hy`), the coboundary identity
  -- (`hx`), then the seam into Tate degree. Each piece is a direct application; no general
  -- lemma beyond Mathlib's is missing. Not circular.
  set hS := TateCohomology.splittingSes2_shortExact C c with hS_def
  -- The `φ`-lift `y = b_•` of `x` along (S4) and the target cochain `x = c`.
  set y : G → (TateCohomology.SplittingModule C c) :=
    fun σ => TateCohomology.bElt C c σ with hy_def
  -- `g ∘ y = x`: `φToAug(b_σ) = σ − 1 = augIdealElt σ`, checked through the
  -- mono `kernel.ι` (`φToAug ≫ ι = φ`, `splittingφMap_bElt`, `augIdealElt_ι`).
  have hg : ∀ σ : G, (TateCohomology.splittingSes2 C c).g.hom (y σ) = augIdealElt σ := by
    intro σ
    have hinj : Function.Injective
        ⇑(kernel.ι (TateCohomology.splittingAug (G := G))).hom :=
      (Rep.mono_iff_injective (kernel.ι (TateCohomology.splittingAug (G := G)))).1
        inferInstance
    apply hinj
    let : Module ℤ (↑(TateCohomology.splitAugIdeal (G := G)) : Type) :=
      (TateCohomology.splitAugIdeal (G := G)).hV2
    have hmor := TateCohomology.splittingφToAug_comp_ι C c
    have hval := congr(Rep.Hom.hom $hmor (TateCohomology.bElt C c σ))
    rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      TateCohomology.splittingφ_hom_apply,
      TateCohomology.splittingφMap_bElt] at hval
    rw [augIdealElt_ι]
    exact hval
  have hy : (TateCohomology.splittingSes2 C c).g.hom ∘ y = ⇑augIdealCocycle := by
    funext σ; rw [Function.comp_apply, hg σ, augIdealCocycle_apply]
  -- `f ∘ c = d₁₂ y`: `(∂b)(σ,τ) = σ·b_τ − b_{στ} + b_σ = (c(σ,τ), 0)` (`splittingRhoMap_bElt`)
  -- and `i(c(σ,τ)) = (c(σ,τ), 0)` (`splittingIncl_hom_apply`).
  have hx : (TateCohomology.splittingSes2 C c).f.hom ∘ (fun p : G × G => c.1 p)
      = d₁₂ (TateCohomology.splittingSes2 C c).X₂ y := by
    funext p
    obtain ⟨σ, τ⟩ := p
    change (TateCohomology.splittingIncl C c).hom (c.1 (σ, τ))
        = d₁₂ (TateCohomology.splittingSes2 C c).X₂ y (σ, τ)
    rw [TateCohomology.splittingIncl_hom_apply, d₁₂_hom_apply]
    change ((c.1 (σ, τ), 0) : TateCohomology.SplittingCarrier C)
        = TateCohomology.splittingRhoMap C c σ (TateCohomology.bElt C c τ)
          - TateCohomology.bElt C c (σ * τ) + TateCohomology.bElt C c σ
    rw [TateCohomology.splittingRhoMap_bElt]
    abel
  -- Ordinary connecting map on representatives (`groupCohomology.δ₁_apply`).
  have hδ := groupCohomology.δ₁_apply hS augIdealCocycle y hy (fun p => c.1 p) hx
  -- The resulting `2`-cocycle representative is `c` (subtype proof-irrelevance).
  have hcc : (⟨fun p => c.1 p, groupCohomology.mem_cocycles₂_of_comp_eq_d₁₂ hS hx⟩ :
        cocycles₂ (TateCohomology.splittingSes2 C c).X₁) = c := Subtype.ext rfl
  rw [hcc] at hδ
  -- Positive-degree comparison intertwining `tateδ` with `groupCohomology.δ`.
  have hcomp := TateCohomology.tateδ_comp_isoGroupCohomology hS 1
  have happ := congrArg
    (fun m => m.hom
      ((TateCohomology.tateCohomologyIsoGroupCohomology
          (TateCohomology.splittingSes2 C c).X₃ 1).inv.hom
        ((H1π (TateCohomology.splittingSes2 C c).X₃).hom (augIdealCocycle (G := G)))))
    hcomp
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_inv_apply,
    Nat.reduceAdd] at happ
  -- `happ : δ (H1π x) = iso₁.hom (eqToHom (tateδ hS 1 u))`.  The degree `eqToHom` and
  -- the `X₃ = I_G`, `X₁ = C` identifications are the identity up to `defeq`.
  rw [deltaFive_eq]
  exact happ.symm.trans hδ

/-! ## The bottom square of the (S1)–(S4) diagram chase

The bottom square of the diagram of `\label{thm:finrec-explicit}` (blueprint.tex
§sec:finrec) is the first-factor δ-move over the sequence (S4)
`0 → C → C(γ) → I_G → 0`:

    δ₂(α) ∪ (δχ) = δ₅(α ∪ δχ)   in H²(G, C),   α ∈ Ĥ⁻¹(G, I_G),

where `δ₂ = deltaTwo` (of (S4) in Tate degree `-1`), `δ₅ = deltaFive` (of (S4)
in Tate degree `1`), the second factor `δχ ∈ Ĥ²(G,ℤ)` is fixed, and `∪` is
`groupCohomology.tateCup` with the trivial right-unitor pairing on the first slot.  This
is exactly clause **(iii)** `delta_left` of `groupCohomology.tateCup_isTateCup`
(`cup:tate`(iii)), which carries **no** graded sign — the connecting map acts on
the first slot which is fixed under the cup with the (fixed) second factor. -/

/-- The Tate cup `∪ : Ĥ⁻¹(G, I_G) ⊗ Ĥ²(G,ℤ) ⟶ Ĥ¹(G, I_G)` with the trivial
right-unitor pairing `I_G ⊗ ℤ → I_G` (`x ⊗ m ↦ m • x`), at bidegree `(-1, 2)`;
the trailing `eqToHom` absorbs `-1 + 2 = 1`.  This is the cup `α ∪ δχ` appearing
on the right-hand side of the bottom square (feeding into `δ₅ = deltaFive`). -/
-- blueprint.tex thm:finrec-explicit (α ∪ δχ, bidegree (-1,2))
@[implicit_reducible] noncomputable def augCup :
    tateCohomology (TateCohomology.splitAugIdeal (G := G)) (-1) ⊗
        tateCohomology (TateCohomology.Zrep (G := G)) 2 ⟶
      tateCohomology (TateCohomology.splitAugIdeal (G := G)) 1 :=
  groupCohomology.tateCup (TateCohomology.splitAugIdeal (G := G))
      (TateCohomology.Zrep (G := G)) (TateCohomology.splitAugIdeal (G := G))
      (ρ_ (TateCohomology.splitAugIdeal (G := G))).hom (-1) 2 ≫
    eqToHom (by norm_num)

/-- **Bottom square** `δ₂(α) ∪ δχ = δ₅(α ∪ δχ)` (`thm:finrec-explicit`,
blueprint.tex §sec:finrec), as an equality of `ModuleCat ℤ` morphisms out of
`Ĥ⁻¹(G, I_G) ⊗ Ĥ²(G,ℤ)`.  The left-hand composite cups `δ₂(α)` (in `Ĥ⁰(G,C)`)
with the fixed `δχ` via `nakayamaCup` and transports to `H²(G,C)`; the right-hand
composite cups `α` with `δχ` first (`augCup`, in `Ĥ¹(G, I_G)`) and then applies
`δ₅`.  Proved from clause **(iii)** `delta_left` of `groupCohomology.tateCup_isTateCup`
for `SA = SC = splittingSes2` (the (S4) sequence), the trivial right-unitor
pairings on `X₁ = C` and `X₃ = I_G`, and bidegree `(p, q) = (-1, 2)`.  No graded
sign occurs. -/
-- blueprint.tex thm:finrec-explicit (bottom square, cup:tate(iii))
theorem bottomSquare :
    MonoidalCategory.tensorHom (deltaTwo C c)
          (𝟙 (tateCohomology (TateCohomology.Zrep (G := G)) 2)) ≫
        nakayamaCup C ≫ (TateCohomology.tateCohomologyIsoGroupCohomology C 2).hom =
      augCup ≫ deltaFive C c := by
  -- Clause (iii) `delta_left` of the Tate cup, for (S4) in both slots, the
  -- trivial right-unitor pairings, bidegree `(-1, 2)`.  No graded sign.
  have key := groupCohomology.tateCup_isTateCup.delta_left
    (TateCohomology.splittingSes2_shortExact C c)
    (TateCohomology.splittingSes2_shortExact C c)
    (TateCohomology.Zrep (G := G))
    (ρ_ ((TateCohomology.splittingSes2 C c).X₂)).hom
    (ρ_ C).hom
    (ρ_ (TateCohomology.splitAugIdeal (G := G))).hom
    (by rw [MonoidalCategory.tensorHom_id]; exact
      MonoidalCategory.rightUnitor_naturality (TateCohomology.splittingSes2 C c).f)
    (by rw [MonoidalCategory.tensorHom_id]; exact
      (MonoidalCategory.rightUnitor_naturality (TateCohomology.splittingSes2 C c).g).symm)
    (-1) 2
  simp only [deltaTwo, deltaFive, nakayamaCup, augCup, trivPairing, ← Category.assoc] at key ⊢
  refine congrArg (· ≫ (TateCohomology.tateCohomologyIsoGroupCohomology C 2).hom) ?_
  simp only [Category.assoc]
  exact key

/-! ## The middle square of the diagram chase (`finrec-3-2-3`)

The middle square of the diagram of `\label{thm:finrec-explicit}` (blueprint.tex
§sec:finrec) expresses that, with the **first** cup factor `α ∈ Ĥ⁻¹(G, I_G)`
held fixed and the **second** factor moved by the Bockstein of the divisibility
sequence `qSES` `0 → ℤ → ℚ → ℚ/ℤ → 0`, the Bockstein `δ = tateδ qSES 1 :
Ĥ¹(ℚ/ℤ) → Ĥ²(ℤ)` on the second factor is carried by the cup product to the
connecting map `δ₄` of (S3) `0 → I_G → I_G⊗ℚ → I_G⊗ℚ/ℤ → 0` on the target,
up to the single graded sign `(-1)ᵖ` of clause `cup:tate`(iv) at the Tate degree
`p = -1` of the fixed first factor — i.e. `(-1)^{|-1|} = -1`.  This is the
**only** graded sign in the entire chase.

Concretely this is `IsTateCup.delta_right` (clause (iv)) specialised to
`A = I_G`, second-slot sequence `SB = qSES G`, target sequence `SC = sThree`
(`= qSES ⊗ I_G`, so that `SC.X₃ = I_G ⊗ ℚ/ℤ` and `SC.X₁ = I_G ⊗ ℤ`), the two
induced pairings both the identity `I_G ⊗ (qSES.Xᵢ) ⟶ (sThree.Xᵢ)` (definally
equal objects, since `sThree = (qSES G).map (tensorLeft I_G)`), and bidegree
`(p, q) = (-1, 1)`.  The unwound form `α ∪ (δχ) = −δ₄(α ∪ χ)` of the blueprint
is recovered by transporting the raw connecting map `tateδ sThree 0` through the
right-unitor iso `sThree_X₁_iso` (the difference between `tateδ sThree 0` and
`δ₄ = deltaFour`) and the Tate↔group comparison isos hidden in `deltaIso`; the
sign `−1` is exactly the `(-1)^{|-1|}` produced here. -/

omit [DecidableEq G] in
/-- **Middle square** of the diagram chase (`finrec-3-2-3`, clause `cup:tate`(iv)
at `p = -1`).  With the first cup factor fixed in Tate degree `-1` and the second
moved by the Bockstein `tateδ (qSES G) 1` of the divisibility sequence, the cup
product intertwines that Bockstein with the connecting map `tateδ sThree 0` of
(S3) on the target, carrying the single graded sign `(-1)^{|-1|} = -1` of the
whole chase.  This is `IsTateCup.delta_right` for `A = I_G`, `SB = qSES G`,
`SC = sThree`, identity pairings, at `(p, q) = (-1, 1)`. -/
-- blueprint.tex thm:finrec-explicit (middle square) / cup:tate (iv) at p = -1
theorem alpha_cup_delta_middle :
    -(groupCohomology.tateCup (TateCohomology.splitAugIdeal (G := G))
            (TateCohomology.qSES G).X₃ (sThree (G := G)).X₃ (𝟙 _) (-1) 1 ≫
          TateCohomology.δ (sThree_shortExact (G := G)) ((-1) + 1) ≫
            eqToHom (by rw [show (((-1 : ℤ) + 1) + 1 : ℤ) = (-1) + (1 + 1) by ring]))
      = MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (TateCohomology.splitAugIdeal (G := G)) (-1)))
            (TateCohomology.δ (TateCohomology.qSES_shortExact G) 1) ≫
          groupCohomology.tateCup (TateCohomology.splitAugIdeal (G := G))
            (TateCohomology.qSES G).X₁ (sThree (G := G)).X₁ (𝟙 _) (-1) (1 + 1) := by
  -- clause `cup:tate`(iv) at `(p, q) = (-1, 1)`; the graded sign
  -- `(-1)^{|-1|} = -1` (the single sign of the chase) becomes a `Neg`.
  have h := (groupCohomology.tateCup_isTateCup (k := ℤ) (G := G)).delta_right
    (TateCohomology.splitAugIdeal (G := G))
    (TateCohomology.qSES_shortExact G) (sThree_shortExact (G := G))
    (𝟙 _) (𝟙 _) (𝟙 _)
    (by simp [sThree, MonoidalCategory.id_tensorHom])
    (by simp [sThree, MonoidalCategory.id_tensorHom]) (-1) 1
  convert h using 2
  -- BUMP: `convert … using 2` now stops at the morphism-level `-f = (-1)^1 • f`
  -- (no `funext` layer any more).
  apply ModuleCat.hom_ext
  ext v
  simp only [ModuleCat.hom_neg, ModuleCat.hom_smul,
    LinearMap.neg_apply, LinearMap.smul_apply]
  rw [show ((-1 : ℤ) ^ ((-1 : ℤ).natAbs)) = (-1 : ℤ) by norm_num, neg_one_smul]

/-! ## The top square of the diagram chase

The upper square of the corrected diagram of `\label{thm:finrec-explicit}`
(blueprint.tex §sec:finrec, `eq:finrec-top-square`):

    δ₁(σ̄) ∪ χ = δ₃(χ(σ))   in Ĥ⁰(G, I_G⊗ℚ/ℤ),

with the fixed second cup factor `χ ∈ Ĥ¹(G, ℚ/ℤ)`.  The first factor is moved by
the connecting map `δ₁ = tateδ (S1)`, so the governing compatibility is
`cup:tate`(iii) `δ(α″ ∪ β) = (δα″) ∪ β`, which carries **no** graded sign.  Here
(S1) `0→I_G→ℤ[G]→ℤ→0` = `splittingSes1` and (S2) `= (S1)⊗ℚ/ℤ` = `sTwo`, with the
trivial (identity) pairings `SA.Xᵢ ⊗ ℚ/ℤ = sTwo.Xᵢ`, at bidegree `(p,q)=(-2,1)`.
This is the direct specialisation of `groupCohomology.tateCup_isTateCup.delta_left`.

On the right the value `σ̄ ∪ χ ∈ Ĥ⁻¹(G, ℤ⊗ℚ/ℤ)` is `δ₃`'s argument *before* the
left-unitor transport `ℤ⊗ℚ/ℤ ≅ ℚ/ℤ` (`sTwo_X₃_iso`) that `deltaThree` folds in;
the evaluation `χ(σ)` of the small diagram is this cup after that transport. -/

omit [DecidableEq G] in
/-- **Top square** (`eq:finrec-top-square`, blueprint.tex §sec:finrec):
`δ₁(σ̄) ∪ χ = (tateδ (S2)) (σ̄ ∪ χ)` in `Ĥ⁰(G, I_G⊗ℚ/ℤ)`.  The first-factor
`δ`-compatibility `cup:tate`(iii) (no graded sign) for the pair of sequences
(S1), (S2) `= (S1)⊗ℚ/ℤ`, second factor the fixed class in `Ĥ¹(G, ℚ/ℤ)`, at
bidegree `(-2, 1)`.  `δ₁ = deltaOne = tateδ (S1) (-2)`; the two cups are the
trivial-pairing `tateCup`s of `(S1)⊗ℚ/ℤ`; `tateδ (S2) (-1)` is `δ₃` before the
`sTwo_X₃_iso` transport.  Proved directly from `tateCup_isTateCup.delta_left`. -/
-- blueprint.tex thm:finrec-explicit / eq:finrec-top-square (top square, cup:tate(iii), no sign)
-- The statement's type is inferred from the term: it is *precisely*
-- `tateCup_isTateCup.delta_left` for (S1), (S2) `= (S1)⊗ℚ/ℤ`, second factor the
-- fixed class in `Ĥ¹(G,ℚ/ℤ)`, at bidegree `(-2,1)`, i.e.
--   `(tateδ (S1) (-2) ⊗ 𝟙) ≫ (– ∪ χ) = (– ∪ χ) ≫ tateδ (S2) (-1) ≫ eqToHom`,
-- with `tateδ (S1) (-2) = deltaOne` and `tateδ (S2) (-1)` the pre-transport form
-- of `deltaThree`.  No graded sign (clause (iii)).  Written in term mode with an
-- inferred type to avoid an expensive `isDefEq` reconciliation of two
-- independently written copies of the (large) square.
theorem deltaOne_cup_eq_delta_cup :
    MonoidalCategory.tensorHom
          (TateCohomology.δ (TateCohomology.splittingSes1_shortExact (G := G)) (-2))
          (𝟙 (tateCohomology (TateCohomology.QZMod (G := G)) 1)) ≫
        groupCohomology.tateCup ((TateCohomology.splittingSes1 (G := G)).X₁)
          (TateCohomology.QZMod (G := G)) (sTwo (G := G)).X₁ (𝟙 _) (-2 + 1) 1 =
      groupCohomology.tateCup ((TateCohomology.splittingSes1 (G := G)).X₃)
          (TateCohomology.QZMod (G := G)) (sTwo (G := G)).X₃ (𝟙 _) (-2) 1 ≫
        TateCohomology.δ (sTwo_shortExact (G := G)) (-2 + 1) ≫
          eqToHom (by rw [show ((-2 + 1 : ℤ) + 1) = (-2 + 1) + 1 by ring]) :=
  groupCohomology.tateCup_isTateCup.delta_left
    (TateCohomology.splittingSes1_shortExact (G := G)) (sTwo_shortExact (G := G))
    (TateCohomology.QZMod (G := G)) (𝟙 _) (𝟙 _) (𝟙 _)
    (by simp [sTwo, MonoidalCategory.tensorHom_id])
    (by simp [sTwo, MonoidalCategory.tensorHom_id]) (-2) 1


open TateCohomology in
/-- **Left-unitor contraction = character value, in coinvariants**
(`finrec-3-2-5-2-1-1-2-1`, part (b) crux).  For the σ̄ complete-resolution
cocycle `sigmaBarCocycle σ` (`finrec-3-2-5-2-1-1-1`) and an inhomogeneous
`1`-cocycle `y` representing `χ` (`hyχ : (isoGroupCohomology).inv χ = tateCocycleClass … y`),
the left-unitor `sTwo_X₃_iso : ℤ⊗ℚ/ℤ ≅ ℚ/ℤ` sends the `(-2,1)` contraction element
`E = ∑_τ (σ̄![1,τ]) ⊗ τ·y(τ⁻¹)` to `χ(σ) = hOneQModZIsoHom χ σ̄` in coinvariants:
the σ̄-indicator `σ̄![1,τ] = [τ = σ⁻¹]` contracts the sum to `σ⁻¹·y(σ) = y(σ)`
(trivial action on `ℚ/ℤ`), and `y(σ) = χ(σ)` since `1`-cocycles into a trivial
module are exactly homomorphisms. -/
-- blueprint.tex thm:finrec-explicit (σ̄ ∪ χ = χ(σ), chain-level contraction = evaluation)
theorem topSquareCupContraction_coinvMk_eq (σ : G)
    (χ : groupCohomology (TateCohomology.QZMod (G := G)) 1)
    (y : (Fin 1 → G) → (TateCohomology.QZMod (G := G)))
    (hy : inhomogeneousCochains.d (TateCohomology.QZMod (G := G)) 1 y = 0)
    (hyχ : (TateCohomology.tateCohomologyIsoGroupCohomology
              (TateCohomology.QZMod (G := G)) 1).inv.hom χ
            = groupCohomology.tateCocycleClass (TateCohomology.QZMod (G := G)) 1 y hy) :
    ((Rep.coinvariantsMk ℤ G).app (TateCohomology.QZMod (G := G))).hom
        ((sTwo_X₃_iso (G := G)).hom.hom
          (groupCohomology.tateNegTwoQ1CupElement (Rep.trivial ℤ G ℤ)
            (TateCohomology.QZMod (G := G)) ((sTwo (G := G)).X₃) (𝟙 _)
            (sigmaBarCocycle σ) y))
      = ((Rep.coinvariantsMk ℤ G).app (TateCohomology.QZMod (G := G))).hom
          ((hOneQModZIsoHom (G := G)).hom.hom χ
            (Additive.ofMul (Group.Abelianization.of σ))) := by
  -- Length (~95 lines): necessary as written. It evaluates the explicit
  -- `(-2,1)` cup element of `groupCohomology.tateNegTwoQ1CupElement` on the indicator cocycle; the
  -- sum collapses to the `τ = σ⁻¹` term and the left unitor reads it off. The general lemma
  -- would be a closed form of `tateNegTwoQ1CupElement` on indicator cocycles (a Cup API
  -- item); strategy follows the blueprint, not circular.
  -- The σ̄-indicator value `σ̄![1,τ] = [τ = σ⁻¹]`.
  have hsb : ∀ τ : G, (sigmaBarCocycle σ : (Fin 2 → G) → ℤ) ![1, τ]
      = if τ = σ⁻¹ then (1 : ℤ) else 0 := by
    intro τ
    rw [sigmaBarCocycle_apply]
    simp
  -- **Step 1.** The left-unitor transport of the contraction element is `y(σ)`.
  -- Only the `τ = σ⁻¹` summand survives (indicator `σ̄![1,τ]`), and the left unitor
  -- `ℤ ⊗ ℚ/ℤ ≅ ℚ/ℤ` reads `1 ⊗ (σ⁻¹·y(σ)) ↦ y(σ)` (trivial action on `ℚ/ℤ`).
  have hstep1 : (sTwo_X₃_iso (G := G)).hom.hom
      (groupCohomology.tateNegTwoQ1CupElement (Rep.trivial ℤ G ℤ) (TateCohomology.QZMod (G := G))
        ((sTwo (G := G)).X₃) (𝟙 _) (sigmaBarCocycle σ) y)
      = y (fun _ => σ) := by
    rw [groupCohomology.tateNegTwoQ1CupElement_eq_sum, map_sum, Finset.sum_eq_single σ⁻¹]
    · rw [hsb, ite_eq_left rfl, inv_inv]
      -- `(𝟙 _).hom` is the identity and `sTwo_X₃_iso = λ_ QZMod` reads `1 ⊗ z ↦ 1 • z`.
      change (Representation.TensorProduct.lid ℤ (TateCohomology.QZMod (G := G)).ρ)
          ((1 : ℤ) ⊗ₜ[ℤ] (TateCohomology.QZMod (G := G)).ρ σ⁻¹ (y (fun _ => σ)))
          = y (fun _ => σ)
      rw [Representation.TensorProduct.lid_apply, Rep.trivial_ρ_apply, one_smul]
    · intro b _ hb
      rw [hsb, ite_eq_right hb]
      change (Representation.TensorProduct.lid ℤ (TateCohomology.QZMod (G := G)).ρ)
          ((0 : ℤ) ⊗ₜ[ℤ] (TateCohomology.QZMod (G := G)).ρ b (y (fun _ => b⁻¹)))
          = 0
      rw [Representation.TensorProduct.lid_apply, zero_smul]
    · intro h; exact absurd (Finset.mem_univ σ⁻¹) h
  -- **Step 2.** The character value equals the same cocycle value `y(σ)`.
  have hstep2 : (hOneQModZIsoHom (G := G)).hom.hom χ
        (Additive.ofMul (Group.Abelianization.of σ)) = y (fun _ => σ) := by
    -- (i) `χ` is the class of the inhomogeneous cocycle `y`.
    have hχ : χ = (groupCohomology.π (TateCohomology.QZMod (G := G)) 1).hom
        (groupCohomology.cocyclesMk y hy) := by
      have h := hyχ
      rw [groupCohomology.tateCocycleClass] at h
      have h2 := congrArg
        (fun z => (TateCohomology.tateCohomologyIsoGroupCohomology
          (TateCohomology.QZMod (G := G)) 1).hom.hom z) h
      simpa only [ModuleCat.hom_inv_apply] using h2
    -- (ii) present that class as `H1π` of the `cocycles₁` representative `f`.
    set f : groupCohomology.cocycles₁ (TateCohomology.QZMod (G := G)) :=
      (groupCohomology.isoCocycles₁ (TateCohomology.QZMod (G := G))).hom.hom
        (groupCohomology.cocyclesMk y hy) with hf
    have hpf : (groupCohomology.π (TateCohomology.QZMod (G := G)) 1).hom
          (groupCohomology.cocyclesMk y hy)
        = (groupCohomology.H1π (TateCohomology.QZMod (G := G))).hom f := by
      conv_rhs => rw [hf, groupCohomology.H1π]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      congr 1
      exact (ModuleCat.inv_hom_apply (groupCohomology.isoCocycles₁
        (TateCohomology.QZMod (G := G))) (groupCohomology.cocyclesMk y hy)).symm
    -- (iii) the underlying function of `f` at `σ` is `y(σ)`.
    have h1 : (groupCohomology.cochainsIso₁ (TateCohomology.QZMod (G := G))).inv.hom
          (f : G → (TateCohomology.QZMod (G := G))) = y := by
      have hkey := congrArg (fun m : _ ⟶ _ => ModuleCat.Hom.hom m f)
        (groupCohomology.isoCocycles₁_inv_comp_iCocycles (TateCohomology.QZMod (G := G)))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hkey
      rw [hf, ModuleCat.inv_hom_apply, groupCohomology.iCocycles_mk] at hkey
      exact hkey.symm
    have hival : (f : G → (TateCohomology.QZMod (G := G)))
        = (groupCohomology.cochainsIso₁ (TateCohomology.QZMod (G := G))).hom.hom y := by
      rw [← h1]
      exact (ModuleCat.hom_inv_apply (groupCohomology.cochainsIso₁
        (TateCohomology.QZMod (G := G))) (f : G → (TateCohomology.QZMod (G := G)))).symm
    have hfσ : (f : G → (TateCohomology.QZMod (G := G))) σ = y (fun _ => σ) := by
      rw [hival]
      change (LinearEquiv.funCongrLeft ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})
            (Equiv.funUnique (Fin 1) G)).symm y σ = y (fun _ => σ)
      rw [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply,
        LinearMap.funLeft_apply]
      rfl
    -- assemble (ii)+(iii) through the trivial-module character presentation.
    have h1 := TateCohomology.hOneQModZIsoHom_apply (G := G) χ
      (Additive.ofMul (Group.Abelianization.of σ))
    rw [TateCohomology.homAbelianizationAddEquiv_apply_of] at h1
    rw [show (hOneQModZIsoHom (G := G)).hom.hom χ (Additive.ofMul (Group.Abelianization.of σ))
        = (groupCohomology.H1IsoOfIsTrivial (TateCohomology.QZMod (G := G))).hom χ
            (Additive.ofMul σ) from h1,
      hχ, hpf, groupCohomology.H1IsoOfIsTrivial_H1π_apply_apply]
    exact hfσ
  rw [hstep1, hstep2]

open TateCohomology in
/-- **The transported `(-2,1)` contraction class = coinvariants class of `χ(σ)`**
(`finrec-3-2-5-2-1-1-2`, blueprint.tex §sec:finrec).  For the σ̄ cocycle
`sigmaBarCocycle σ` (`finrec-3-2-5-2-1-1-1`) and an inhomogeneous `1`-cocycle `y`
representing `χ`, the `sTwo_X₃_iso` left-unitor transport of the `Ĥ⁻¹` norm-kernel
class of the explicit contraction element
`E = tateNegTwoQ1CupElement (trivial ℤ) ℚ/ℤ (sTwo.X₃) (𝟙) (sigmaBarCocycle σ) y`
equals the coinvariants class of the character value `χ(σ) = hOneQModZIsoHom χ σ̄`.
This is the second deep ingredient of `topSquareCup_eq_coinvClass`: part (a) is the
naturality `groupCohomology.tateCohomologyNegOneIsoKerNorm_hom_functorMap` (transport =
coinvariants image of the representative), part (b) the algebraic contraction =
evaluation (`topSquareCupContraction_coinvMk_eq`). -/
-- blueprint.tex thm:finrec-explicit (Ĥ⁻²(ℤ)×Ĥ¹(ℚ/ℤ)→Ĥ⁻¹(ℚ/ℤ) is σ̄∪χ = χ(σ))
theorem topSquareCupContraction_eq_coinvClass (σ : G)
    (χ : groupCohomology (TateCohomology.QZMod (G := G)) 1)
    (y : (Fin 1 → G) → (TateCohomology.QZMod (G := G)))
    (hy : inhomogeneousCochains.d (TateCohomology.QZMod (G := G)) 1 y = 0)
    (hyχ : (TateCohomology.tateCohomologyIsoGroupCohomology
              (TateCohomology.QZMod (G := G)) 1).inv.hom χ
            = groupCohomology.tateCocycleClass (TateCohomology.QZMod (G := G)) 1 y hy) :
    (TateCohomology.tateCohomologyNegOneIsoKerNorm
          (TateCohomology.QZMod (G := G))).hom.hom
        (((tateCohomologyFunctor (-1)).map
              (sTwo_X₃_iso (G := G)).hom).hom
          ((TateCohomology.tateCohomologyNegOneIsoKerNorm
                ((sTwo (G := G)).X₃)).inv.hom
            ⟨((Rep.coinvariantsMk ℤ G).app ((sTwo (G := G)).X₃)).hom
                (groupCohomology.tateNegTwoQ1CupElement (Rep.trivial ℤ G ℤ)
                  (TateCohomology.QZMod (G := G)) ((sTwo (G := G)).X₃) (𝟙 _)
                  (sigmaBarCocycle σ) y),
              LinearMap.mem_ker.2
                (groupCohomology.tateNegTwoQ1CupElement_mem_kerNorm (Rep.trivial ℤ G ℤ)
                  (TateCohomology.QZMod (G := G)) ((sTwo (G := G)).X₃) (𝟙 _)
                  (sigmaBarCocycle σ) (sigmaBarCocycle_isCocycle σ) y hy)⟩))
      = ⟨((Rep.coinvariantsMk ℤ G).app (TateCohomology.QZMod (G := G))).hom
            ((hOneQModZIsoHom (G := G)).hom.hom χ
              (Additive.ofMul (Group.Abelianization.of σ))),
          normCoinvariants_mk_eq_zero_of_sum_rho _ _ <| by
            have hconst : ∀ σ' : G,
                (TateCohomology.QZMod (G := G)).ρ σ'
                    ((hOneQModZIsoHom (G := G)).hom.hom χ
                      (Additive.ofMul (Group.Abelianization.of σ)))
                  = (hOneQModZIsoHom (G := G)).hom.hom χ
                      (Additive.ofMul (Group.Abelianization.of σ)) := fun _ => rfl
            rw [Finset.sum_congr rfl (fun σ' _ => hconst σ'), Finset.sum_const,
              Finset.card_univ]
            have hz := charValue_card_smul χ (Additive.ofMul (Group.Abelianization.of σ))
            rw [Nat.card_eq_fintype_card, natCast_zsmul] at hz
            exact hz⟩ := by
  -- Length (~60 lines): necessary; transports the element-level formula of
  -- `topSquareCupContraction_coinvMk_eq` through the norm-kernel isomorphisms. Pure
  -- bookkeeping between named lemmas, no further extraction. Not circular.
  set E := groupCohomology.tateNegTwoQ1CupElement (Rep.trivial ℤ G ℤ)
      (TateCohomology.QZMod (G := G)) ((sTwo (G := G)).X₃) (𝟙 _)
      (sigmaBarCocycle σ) y with hE
  have ha : (TateCohomology.normCoinvariantsToInvariants ((sTwo (G := G)).X₃)).hom
        (((Rep.coinvariantsMk ℤ G).app ((sTwo (G := G)).X₃)).hom E) = 0 :=
    groupCohomology.tateNegTwoQ1CupElement_mem_kerNorm (Rep.trivial ℤ G ℤ)
      (TateCohomology.QZMod (G := G)) ((sTwo (G := G)).X₃) (𝟙 _)
      (sigmaBarCocycle σ) (sigmaBarCocycle_isCocycle σ) y hy
  have hb : (TateCohomology.normCoinvariantsToInvariants
        (TateCohomology.QZMod (G := G))).hom
        (((Rep.coinvariantsMk ℤ G).app (TateCohomology.QZMod (G := G))).hom
          ((sTwo_X₃_iso (G := G)).hom.hom E)) = 0 := by
    apply groupCohomology.normCoinvariants_eq_zero_of_sum_rho
    have hsum := groupCohomology.sum_rho_eq_zero_of_normCoinvariants_eq_zero
      ((sTwo (G := G)).X₃) E ha
    have key : ∑ σ' : G, (TateCohomology.QZMod (G := G)).ρ σ'
          ((sTwo_X₃_iso (G := G)).hom.hom E)
        = (sTwo_X₃_iso (G := G)).hom.hom (∑ σ' : G, ((sTwo (G := G)).X₃).ρ σ' E) := by
      rw [map_sum]
      exact Finset.sum_congr rfl
        (fun σ' _ => (Rep.hom_comm_apply (sTwo_X₃_iso (G := G)).hom σ' E).symm)
    rw [key, hsum, map_zero]
  rw [groupCohomology.tateCohomologyNegOneIsoKerNorm_hom_functorMap
    (sTwo_X₃_iso (G := G)).hom E ha hb]
  apply Subtype.ext
  exact topSquareCupContraction_coinvMk_eq σ χ y hy hyχ

open TateCohomology in
omit [DecidableEq G] in
/-- **The low-degree Tate cup is evaluation** (`thm:finrec-explicit`,
blueprint.tex §sec:finrec — the deep cup=evaluation leaf under the top square).
The abstract Tate cup class
`C := (tateCup (S1.X₃) ℚ/ℤ (S2.X₃) (𝟙) (-2) 1) (σ̄ ⊗ χ) ∈ Ĥ⁻¹(G, ℤ⊗ℚ/ℤ)`,
transported to `Ĥ⁻¹(G, ℚ/ℤ)` by the left-unitor `sTwo_X₃_iso` giving `z`, is —
viewed through the norm-kernel description `Ĥ⁻¹ ≅ ₙ(ℚ/ℤ)/I_G(ℚ/ℤ)`
(`tateCohomologyNegOneIsoKerNorm`) — the coinvariants class of the character
value `χ(σ) = hOneQModZIsoHom χ σ ∈ ℚ/ℤ`.  This is the standard fact that the
cup `Ĥ⁻²(G,ℤ) × Ĥ¹(G,ℚ/ℤ) → Ĥ⁻¹(G,ℚ/ℤ)` is the evaluation pairing. -/
-- blueprint.tex thm:finrec-explicit (Ĥ⁻²(ℤ)×Ĥ¹(ℚ/ℤ)→Ĥ⁻¹(ℚ/ℤ) is σ̄∪χ = χ(σ))
theorem topSquareCup_eq_coinvClass
    (σ : Additive (Group.Abelianization G))
    (χ : groupCohomology (TateCohomology.QZMod (G := G)) 1) :
    (TateCohomology.tateCohomologyNegOneIsoKerNorm
          (TateCohomology.QZMod (G := G))).hom.hom
        (((tateCohomologyFunctor (-1)).map
              (sTwo_X₃_iso (G := G)).hom).hom
          ((groupCohomology.tateCup ((TateCohomology.splittingSes1 (G := G)).X₃)
              (TateCohomology.QZMod (G := G)) ((sTwo (G := G)).X₃) (𝟙 _) (-2) 1).hom
            ((recipAbelianizationIso (G := G)).inv.hom σ ⊗ₜ[ℤ]
              (TateCohomology.tateCohomologyIsoGroupCohomology
                  (TateCohomology.QZMod (G := G)) 1).inv.hom χ)))
      = ⟨((Rep.coinvariantsMk ℤ G).app (TateCohomology.QZMod (G := G))).hom
            ((hOneQModZIsoHom (G := G)).hom.hom χ σ),
          normCoinvariants_mk_eq_zero_of_sum_rho _ _ <| by
            have hconst : ∀ σ' : G,
                (TateCohomology.QZMod (G := G)).ρ σ'
                    ((hOneQModZIsoHom (G := G)).hom.hom χ σ)
                  = (hOneQModZIsoHom (G := G)).hom.hom χ σ := fun _ => rfl
            rw [Finset.sum_congr rfl (fun σ' _ => hconst σ'), Finset.sum_const,
              Finset.card_univ]
            have hz := charValue_card_smul χ σ
            rw [Nat.card_eq_fintype_card, natCast_zsmul] at hz
            exact hz⟩ := by
  -- Length (~95 lines): necessary as written. Chains the low-degree explicit
  -- cup formula `tateCup_explicit_pNegTwo_q1` with the two presentation bridges (σ̄ and χ)
  -- and the contraction lemma; the general lemma would be the cup formula stated directly
  -- on `Gᵃᵇ × H¹`, a Cup API item. Not circular.
  classical
  -- Reduce the abstract abelianization class `σ` to a group element `g` (both
  -- `Additive.ofMul` and `Group.Abelianization.of = QuotientGroup.mk` are surjective).
  obtain ⟨g, rfl⟩ : ∃ g : G, Additive.ofMul (Group.Abelianization.of g) = σ := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul σ)
    refine ⟨g, ?_⟩
    show Additive.ofMul (Group.Abelianization.of g) = σ
    rw [show (Group.Abelianization.of g : Group.Abelianization G) = Additive.toMul σ from hg]
    rfl
  -- Represent `χ ∈ Ĥ¹(G, ℚ/ℤ)` by an inhomogeneous `1`-cocycle `y` (`π` is epi).
  obtain ⟨y, hy, hyχ⟩ :
      ∃ (y : (Fin 1 → G) → (TateCohomology.QZMod (G := G)))
        (hy : inhomogeneousCochains.d (TateCohomology.QZMod (G := G)) 1 y = 0),
        (TateCohomology.tateCohomologyIsoGroupCohomology
            (TateCohomology.QZMod (G := G)) 1).inv.hom χ
          = groupCohomology.tateCocycleClass (TateCohomology.QZMod (G := G)) 1 y hy := by
    have : Epi (groupCohomology.π (TateCohomology.QZMod (G := G)) 1) := by
      change Epi ((groupCohomology.inhomogeneousCochains
        (TateCohomology.QZMod (G := G))).homologyπ 1)
      infer_instance
    obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective
      (groupCohomology.π (TateCohomology.QZMod (G := G)) 1)).1 inferInstance χ
    have hy : inhomogeneousCochains.d (TateCohomology.QZMod (G := G)) 1
        (groupCohomology.iCocycles (TateCohomology.QZMod (G := G)) 1 c) = 0 := by
      have h := (groupCohomology.inhomogeneousCochains
        (TateCohomology.QZMod (G := G))).iCycles_d (i := 1) (j := 1 + 1)
      have h2 := congrArg
        (fun m : groupCohomology.cocycles (TateCohomology.QZMod (G := G)) 1 ⟶ _ =>
          m.hom c) h
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply, CochainComplex.of.d] at h2
      exact h2
    refine ⟨groupCohomology.iCocycles (TateCohomology.QZMod (G := G)) 1 c, hy, ?_⟩
    have hmk : groupCohomology.cocyclesMk
        (groupCohomology.iCocycles (TateCohomology.QZMod (G := G)) 1 c) hy = c := by
      apply (ModuleCat.mono_iff_injective
        (groupCohomology.iCocycles (TateCohomology.QZMod (G := G)) 1)).1 inferInstance
      rw [groupCohomology.iCocycles_mk]
    rw [groupCohomology.tateCocycleClass, hmk, hc]
  -- The two cup slots agree with the explicit builders (`finrec-3-2-5-2-1-1-1`
  -- bridge for the σ̄ slot; the `y`-cocycle representative for the χ slot).  This
  -- equation lives in `Ĥ⁻²(ℤ) ⊗ Ĥ¹(ℚ/ℤ)`, so it has no `𝟙`/`sTwo.X₃` transparency
  -- issue and rewrites cleanly.
  have hslots :
      (recipAbelianizationIso (G := G)).inv.hom (Additive.ofMul (Group.Abelianization.of g))
          ⊗ₜ[ℤ] (TateCohomology.tateCohomologyIsoGroupCohomology
              (TateCohomology.QZMod (G := G)) 1).inv.hom χ
        = groupCohomology.tateNegClass (Rep.trivial ℤ G ℤ) 1 (sigmaBarCocycle g)
              (sigmaBarCocycle_isCocycle g)
            ⊗ₜ[ℤ] groupCohomology.tateCocycleClass (TateCohomology.QZMod (G := G)) 1 y hy := by
    rw [recipAbelianizationIso_inv_ofMul_eq_tateNegClass g, hyχ]
  -- The low-degree cup formula (A = trivial ℤ, C = sTwo.X₃, φ = 𝟙, at (-2,1)).
  have hcup := groupCohomology.tateCup_explicit_pNegTwo_q1 (Rep.trivial ℤ G ℤ)
    (TateCohomology.QZMod (G := G)) ((sTwo (G := G)).X₃) (𝟙 _)
    (sigmaBarCocycle g) (sigmaBarCocycle_isCocycle g) y hy
  -- Reduce to the transport + contraction evaluation leaf (`finrec-3-2-5-2-1-1-2`),
  -- staying at term level to avoid rewriting under the `𝟙 : … ⟶ sTwo.X₃` cup argument
  -- (which is only type-correct after unfolding `sTwo`).
  refine Eq.trans ?_ (topSquareCupContraction_eq_coinvClass g χ y hy hyχ)
  -- Peel off the two outer maps `Ĥ⁻¹≅ₙC/I_G` and `(functor -1).map sTwo_X₃_iso`.
  refine congrArg (fun t => (TateCohomology.tateCohomologyNegOneIsoKerNorm
        (TateCohomology.QZMod (G := G))).hom.hom
      (((tateCohomologyFunctor (-1)).map
          (sTwo_X₃_iso (G := G)).hom).hom t)) ?_
  -- Goal: `cup(S1.X₃).hom (σ̄-slot ⊗ χ-slot) = Ĥ⁻¹ norm-kernel class of the
  -- contraction element`.  Rewrite the slots (`hslots`), pass to the `trivial`
  -- presentation of the cup (defeq, `S1.X₃ = trivial ℤ G ℤ`), apply `hcup`, and
  -- collapse the degree `eqToHom` (`-1 = -2 + 1`, definitionally).
  refine (congrArg (fun t => (groupCohomology.tateCup ((TateCohomology.splittingSes1 (G := G)).X₃)
      (TateCohomology.QZMod (G := G)) ((sTwo (G := G)).X₃) (𝟙 _) (-2) 1).hom t)
      hslots).trans ?_
  exact hcup

open TateCohomology in
omit [DecidableEq G] in
/-- **Top-square output = `deltaThreeSource`** (`thm:finrec-explicit`,
blueprint.tex §sec:finrec).  The concrete link between the ABSTRACT top square
(`deltaOne_cup_eq_delta_cup`, whose `δ₃`-argument is the abstract cup class
`σ̄ ∪ χ` after the `sTwo_X₃_iso` left-unitor transport) and the CONCRETE
representative `deltaThreeSource` that `rightColumn_inv_eq` consumes: there are
`a : ℚ`, `n : ℤ` with `(n : ℚ) = #G · a` such that the transported cup equals
`deltaThreeSource a n hn`, and `charEval χ σ = n mod #G`.

The mathematics is the torsion wrapper around `topSquareCup_eq_coinvClass` (the
deep cup=evaluation leaf): the transported cup carries the character value
`χ(σ) ∈ ℚ/ℤ`; picking a `ℚ`-lift `a` of `χ(σ)` and `n = #G·a ∈ ℤ` (integral
since `χ(σ)` is `#G`-torsion, `charValue_card_smul`) makes `deltaThreeSource a n`
the class carrying `ā = χ(σ)`, and `charEval χ σ = n mod #G` by the
`(1/#G)ℤ/ℤ ≅ ZMod #G` identification (`zmodQZTorsionEquiv`). -/
-- blueprint.tex thm:finrec-explicit / eq:finrec-top-square (concrete rep. of top-square output)
theorem topSquareOutput_eq_deltaThreeSource
    (σ : Additive (Group.Abelianization G))
    (χ : groupCohomology (TateCohomology.QZMod (G := G)) 1) :
    ∃ (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a),
      ((tateCohomologyFunctor (-1)).map
              (sTwo_X₃_iso (G := G)).hom).hom
          ((groupCohomology.tateCup ((TateCohomology.splittingSes1 (G := G)).X₃)
              (TateCohomology.QZMod (G := G)) ((sTwo (G := G)).X₃) (𝟙 _) (-2) 1).hom
            ((recipAbelianizationIso (G := G)).inv.hom σ ⊗ₜ[ℤ]
              (TateCohomology.tateCohomologyIsoGroupCohomology
                  (TateCohomology.QZMod (G := G)) 1).inv.hom χ))
        = deltaThreeSource (G := G) a n hn
      ∧ charEval (G := G) χ σ = (n : ZMod (Nat.card G)) := by
  -- Length (~65 lines): necessary; identifies the top-square output with the
  -- δ₃ source by choosing a ℚ-lift of `χ(σ)` and checking both coordinates (the class and
  -- the character value). No general lemma is missing. Not circular.
  classical
  set q := (hOneQModZIsoHom (G := G)).hom.hom χ σ with hq_def
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (Submodule.span ℤ {(1 : ℚ)}) q
  -- `ha : Submodule.Quotient.mk a = q`.
  have htors : (Nat.card G : ℤ) • q = 0 := charValue_card_smul χ σ
  -- `#G · a ∈ ℤ = span{1}` because `χ(σ) = ā` is `#G`-torsion.
  have hmem : (Nat.card G : ℤ) • a ∈ Submodule.span ℤ {(1 : ℚ)} := by
    rw [← Submodule.Quotient.mk_eq_zero,
      show (Submodule.Quotient.mk ((Nat.card G : ℤ) • a)
            : ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})
          = (Nat.card G : ℤ) • Submodule.Quotient.mk a from by
        rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, map_zsmul],
      ha, htors]
  obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp hmem
  -- `hm : m • (1:ℚ) = (#G:ℤ) • a`, i.e. `(m:ℚ) = #G · a`.
  have hne : (Fintype.card G : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hn : (m : ℚ) = Fintype.card G * a := by
    rw [zsmul_eq_mul, mul_one, zsmul_eq_mul, Nat.card_eq_fintype_card] at hm
    push_cast at hm ⊢
    linarith [hm]
  refine ⟨a, m, hn, ?_, ?_⟩
  · -- transported cup class = `deltaThreeSource`
    set z := ((tateCohomologyFunctor (-1)).map
              (sTwo_X₃_iso (G := G)).hom).hom
          ((groupCohomology.tateCup ((TateCohomology.splittingSes1 (G := G)).X₃)
              (TateCohomology.QZMod (G := G)) ((sTwo (G := G)).X₃) (𝟙 _) (-2) 1).hom
            ((recipAbelianizationIso (G := G)).inv.hom σ ⊗ₜ[ℤ]
              (TateCohomology.tateCohomologyIsoGroupCohomology
                  (TateCohomology.QZMod (G := G)) 1).inv.hom χ)) with hz_def
    have key := topSquareCup_eq_coinvClass σ χ
    rw [← hz_def] at key
    -- `z = isoKerNorm.inv (isoKerNorm.hom z) = isoKerNorm.inv ⟨coinvMk χ(σ), _⟩`.
    rw [show z = (TateCohomology.tateCohomologyNegOneIsoKerNorm
            (TateCohomology.QZMod (G := G))).inv.hom
          ((TateCohomology.tateCohomologyNegOneIsoKerNorm
              (TateCohomology.QZMod (G := G))).hom.hom z) from
        (ModuleCat.inv_hom_apply _ z).symm, key, deltaThreeSource]
    have hval : ((Rep.coinvariantsMk ℤ G).app (TateCohomology.QZMod (G := G))).hom
          ((hOneQModZIsoHom (G := G)).hom.hom χ σ)
        = ((Rep.coinvariantsMk ℤ G).app (TateCohomology.QZMod (G := G))).hom
          (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V) := by
      rw [← hq_def, ha]
    exact congrArg (fun w => (TateCohomology.tateCohomologyNegOneIsoKerNorm
        (TateCohomology.QZMod (G := G))).inv.hom w)
      (Subtype.ext hval)
  · -- `charEval χ σ = m mod #G`
    rw [charEval, AddEquiv.symm_apply_eq, Subtype.ext_iff]
    change (hOneQModZIsoHom (G := G)).hom.hom χ σ
        = ((zmodQZTorsionEquiv (G := G)) (m : ZMod (Nat.card G))).val
    rw [zmodQZTorsionEquiv_apply_coe, zmodQZ_intCast, ← hq_def, ← ha]
    congr 1
    rw [Nat.card_eq_fintype_card, eq_div_iff hne, hn, mul_comm]

/-! ## The pairing identity for `ν`

The goal `\eqref{eq:finrec-nu-goal}` of `thm:finrec-explicit`: the connecting-map
composite `ν` satisfies the *same* characterizing identity as the Nakayama map
`ρ` of `thm:finrec-nakayama-map`,

    inv (ν(σ̄) ∪ δχ) = χ(σ)   for all χ ∈ H¹(G, ℚ/ℤ),

where `∪ = nakayamaCup`, `δ = deltaIso` (the Bockstein of `0 → ℤ → ℚ → ℚ/ℤ → 0`),
and `inv = invTop` — all reused from `CFT/FiniteReciprocity/NakayamaMap.lean`
(`finrec-1-1`).  Combined with the non-degeneracy of the Tate–Nakayama pairing
(`finrec-3-3`) this forces `ν = ρ`, whence the explicit column-sum formula.

The proof is the diagram chase of blueprint.tex §sec:finrec through the four
sequences (S1)–(S4) (corrected figure: evaluation routed via `Ĥ⁻¹(G,ℚ/ℤ)`, not
the zero group `Ĥ⁰(G,ℚ/ℤ)`), using the Tate cup/δ compatibilities
`cup:tate`(iii),(iv) and `cup:delta-both-tate`; the single graded sign is the
clause-(iv) sign at Tate degree `p = -1`.  It is discharged, in dependency order,
by the children `finrec-3-2-1..5`. -/

open TateCohomology in
/-- **Evaluation of the negative-seam bottom map on an explicit lift/pullback
pair.**  For `ā ∈ ker (N_G : (S.X₃)_G → (S.X₃)ᴳ)`, if `b ∈ S.X₂` lifts a
representative of `ā` (`mk (S.g b) = ā`) and `a ∈ (S.X₁)ᴳ` is a pullback of
`N_G b` along the mono `S.f` (`S.f a = N_G b`), then the bottom map value
`negSeamBottomMap hS ā` is the class `[a] ∈ (S.X₁)ᴳ/N_G(S.X₁)`.  Mirrors the
`map_add'` computation inside `negSeamBottomMap`. -/
-- blueprint.tex thm:finrec-explicit (δ₃ eval on a lift/pullback pair)
lemma negSeamBottomMap_eq_of_data {k : Type} [CommRing k] {H : Type} [Group H] [Finite H]
    {S : ShortComplex (Rep k H)} (hS : S.ShortExact)
    (ā : LinearMap.ker (TateCohomology.normCoinvariantsToInvariants S.X₃).hom)
    (b : S.X₂) (a : S.X₁) (ha : a ∈ S.X₁.ρ.invariants)
    (hb : Representation.Coinvariants.mk S.X₃.ρ (S.g.hom b) = ā.1)
    (hfa : S.f.hom a = S.X₂.ρ.norm b) :
    TateCohomology.negSeamBottomMap hS ā
      = (cokernel.π (TateCohomology.tateH0Norm S.X₁)).hom
          ((groupCohomology.H0Iso S.X₁).inv.hom ⟨a, ha⟩) := by
  obtain ⟨w, hw⟩ := TateCohomology.negSeam_pullback_diff_mem_norm_range hS
    (d₁ := TateCohomology.negSeamPullback hS ā - a)
    (c := TateCohomology.negSeamLift hS ā.1 - b)
    (by
      rw [map_sub, TateCohomology.negSeamPullback_spec hS ā, hfa, map_sub,
        TateCohomology.negSeamNorm])
    (by
      rw [map_sub, map_sub, TateCohomology.negSeamLift_g_mk hS ā.1, hb, sub_self])
  have hmem : (TateCohomology.negSeamPullback hS ā - a) ∈ S.X₁.ρ.invariants :=
    sub_mem (TateCohomology.negSeamPullback_mem_invariants hS ā) ha
  have hkey := TateCohomology.negSeam_cokernel_pi_norm_range (S := S) _ hmem hw
  rw [TateCohomology.negSeamBottomMap_apply]
  have hlin : (cokernel.π (TateCohomology.tateH0Norm S.X₁)).hom
          (TateCohomology.negSeamPullbackH0 hS ā)
        - (cokernel.π (TateCohomology.tateH0Norm S.X₁)).hom
            ((groupCohomology.H0Iso S.X₁).inv.hom ⟨a, ha⟩)
      = (cokernel.π (TateCohomology.tateH0Norm S.X₁)).hom
          ((groupCohomology.H0Iso S.X₁).inv.hom ⟨_, hmem⟩) := by
    rw [← map_sub]
    congr 1
    rw [TateCohomology.negSeamPullbackH0, ← map_sub]
    congr 1
  rw [hkey, sub_eq_zero] at hlin
  exact hlin

open TateCohomology in
omit [DecidableEq G] in
/-- **Negative-seam bottom map on `[ā]` for (S2)** (`thm:finrec-explicit`).  The
concrete recipe `negSeamBottom (sTwo_shortExact)` sends the source class
`[ā] = deltaThreeKer` to the class of `Σ_τ (τ − 1) ⊗ ā = deltaThreeZ a` in
`(S2.X₁)ᴳ / N_G(S2.X₁) = cokernel (tateH0Norm (S2).X₁)`.  This is the honest
lift→norm→pullback computation: lift `ā` to `1 ⊗ ā` (`sTwo_g_deltaThreeLift`),
`N_G(1 ⊗ ā) = Σ_σ σ ⊗ ā`, pull back along `(S2).f` to `Σ_τ (τ − 1) ⊗ ā`
(`sTwo_f_deltaThreeZ`, valid since `|G|·ā = 0`). -/
-- blueprint.tex thm:finrec-explicit (negSeamBottom(S2) [ā] = [Σ_τ (τ−1) ⊗ ā])
theorem negSeamBottom_sTwo_apply (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a) :
    (TateCohomology.negSeamBottom (sTwo_shortExact (G := G))).hom (deltaThreeKer a n hn)
      = (cokernel.π (TateCohomology.tateH0Norm (sTwo (G := G)).X₁)).hom
          ((groupCohomology.H0Iso (sTwo (G := G)).X₁).inv.hom
            ⟨deltaThreeZ a, fun g' => deltaThreeZ_isInvariant a n hn g'⟩) :=
  negSeamBottomMap_eq_of_data (sTwo_shortExact (G := G)) (deltaThreeKer a n hn)
    (deltaThreeLift a) (deltaThreeZ a) (fun g' => deltaThreeZ_isInvariant a n hn g')
    (deltaThreeKer_coe a n hn).symm (sTwo_f_deltaThreeZ a n hn)

open TateCohomology in
omit [DecidableEq G] in
/-- **`tateNegSeamBottom (sTwo_shortExact)` on the transported source class `[ā]`**
(`thm:finrec-explicit`, deliverable of `finrec-3-2-1-3-4-1`).  The concrete
negative-seam bottom map on the abstract kernel `kernel (tateH0Norm (S2).X₃)`,
evaluated on the transported norm-kernel element `[ā]` (`deltaThreeKer` pulled to
the abstract kernel through `kernelTateToKerNorm`), equals the class of
`Σ_τ (τ − 1) ⊗ ā = deltaThreeZ a` in `cokernel (tateH0Norm (S2).X₁)`.  Immediate
from `negSeamBottom_sTwo_apply` and the definition
`tateNegSeamBottom = kernelTateToKerNorm ≫ negSeamBottom`. -/
-- blueprint.tex thm:finrec-explicit (tateNegSeamBottom(S2) [ā] = [Σ_τ (τ−1) ⊗ ā])
theorem tateNegSeamBottom_sTwo_apply (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a) :
    (TateCohomology.tateNegSeamBottom (sTwo_shortExact (G := G))).hom
        ((TateCohomology.kernelTateToKerNorm (sTwo (G := G)).X₃).inv.hom
          (deltaThreeKer a n hn))
      = (cokernel.π (TateCohomology.tateH0Norm (sTwo (G := G)).X₁)).hom
          ((groupCohomology.H0Iso (sTwo (G := G)).X₁).inv.hom
            ⟨deltaThreeZ a, fun g' => deltaThreeZ_isInvariant a n hn g'⟩) := by
  have hcancel : (TateCohomology.kernelTateToKerNorm (sTwo (G := G)).X₃).hom.hom
        ((TateCohomology.kernelTateToKerNorm (sTwo (G := G)).X₃).inv.hom (deltaThreeKer a n hn))
      = deltaThreeKer a n hn := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  rw [TateCohomology.tateNegSeamBottom, ModuleCat.hom_comp, LinearMap.comp_apply, hcancel]
  exact negSeamBottom_sTwo_apply a n hn

omit [DecidableEq G] in
/-- **Pointwise form of `tateCohomologyNegOneIso_trans_kernelTateToKerNorm`**: the
concrete-kernel iso `tateCohomologyNegOneIsoKerNorm X` evaluated at `x` is the abstract
source iso followed by `kernelTateToKerNorm X`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11), element form
theorem tateCohomologyNegOneIsoKerNorm_hom_apply (X : Rep ℤ G) (x : tateCohomology X (-1)) :
    (TateCohomology.tateCohomologyNegOneIsoKerNorm X).hom.hom x
      = (TateCohomology.kernelTateToKerNorm X).hom.hom
          ((TateCohomology.tateCohomologyNegOneIso X).hom.hom x) := by
  rw [← TateCohomology.tateCohomologyNegOneIso_trans_kernelTateToKerNorm,
    ModuleCat.hom_comp, LinearMap.comp_apply]

open TateCohomology in
omit [DecidableEq G] in
/-- **The transported δ₃ source class in the concrete norm kernel** (`thm:finrec-explicit`,
step (A) of `deltaThree_columnSum`): the source class `[ā]` pushed into `Ĥ⁻¹(S2.X₃)` along
`(tateCohomologyFunctor (-1)).map sTwo_X₃_iso.inv` and read in `ker N_G (S2.X₃)` is
`deltaThreeKer = [1 ⊗ ā]`. -/
-- blueprint.tex thm:finrec-explicit (δ₃ source transported to ker N_G (S2.X₃))
theorem tateCohomologyNegOneIsoKerNorm_deltaThreeSource (a : ℚ) (n : ℤ)
    (hn : (n : ℚ) = Fintype.card G * a) :
    (TateCohomology.tateCohomologyNegOneIsoKerNorm (sTwo (G := G)).X₃).hom.hom
        (((tateCohomologyFunctor (-1)).map (sTwo_X₃_iso (G := G)).inv).hom
          (deltaThreeSource a n hn))
      = deltaThreeKer a n hn := by
  -- Length (~55 lines): necessary — a chain of four naturality squares (`tateNegOneToH0`,
  -- `H0Iso`, `coinvariantsMk`) each instantiated at a point; no further general lemma (each
  -- square is already a library lemma), no construction to fix; not circular. The terms are
  -- spelled out instead of `set`-abbreviated: the `let`-bound abbreviations made the
  -- stored term's strict `.default` re-check run out of heartbeats (seamcheck `default-hb`).
  apply Subtype.ext
  rw [tateCohomologyNegOneIsoKerNorm_hom_apply, groupCohomology.kernelTateToKerNorm_hom_val]
  -- `kernel.ι (tateCohomologyNegOneIso.hom w) = tateNegOneToH0 X₃ w`.
  have hι : (kernel.ι (TateCohomology.tateH0Norm (sTwo (G := G)).X₃)).hom
        ((TateCohomology.tateCohomologyNegOneIso (sTwo (G := G)).X₃).hom.hom
          (((tateCohomologyFunctor (-1)).map (sTwo_X₃_iso (G := G)).inv).hom
            (deltaThreeSource a n hn)))
      = (TateCohomology.tateNegOneToH0 (sTwo (G := G)).X₃).hom
          (((tateCohomologyFunctor (-1)).map (sTwo_X₃_iso (G := G)).inv).hom
            (deltaThreeSource a n hn)) := by
    rw [TateCohomology.tateNegOneToH0, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hι]
  -- naturality of the tying map across `(functor -1).map φ`.
  have hnat := congrArg (fun m => m.hom (deltaThreeSource a n hn))
    (TateCohomology.tateNegOneToH0_naturality (sTwo_X₃_iso (G := G)).inv)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  rw [hnat]
  -- `tateNegOneToH0 QZ (deltaThreeSource) = H0Iso(QZ).inv [ā]`.
  have hsrc : (TateCohomology.tateNegOneToH0 (TateCohomology.QZMod (G := G))).hom
        (deltaThreeSource a n hn)
      = (groupHomology.H0Iso (TateCohomology.QZMod (G := G))).inv.hom
          (((Rep.coinvariantsMk ℤ G).app (TateCohomology.QZMod (G := G))).hom
            (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V)) := by
    rw [← ModuleCat.inv_hom_apply (groupHomology.H0Iso (TateCohomology.QZMod (G := G)))
      ((TateCohomology.tateNegOneToH0 (TateCohomology.QZMod (G := G))).hom
        (deltaThreeSource a n hn))]
    congr 1
    rw [TateCohomology.tateNegOneToH0, ModuleCat.hom_comp, LinearMap.comp_apply,
      ← groupCohomology.kernelTateToKerNorm_hom_val, ← tateCohomologyNegOneIsoKerNorm_hom_apply,
      deltaThreeSource, ModuleCat.hom_inv_apply]
  rw [hsrc]
  -- `H0Iso` naturality across `map (id) φ 0`.
  have hmap := congrArg
    (fun m => m.hom ((groupHomology.H0Iso (TateCohomology.QZMod (G := G))).inv.hom
      (((Rep.coinvariantsMk ℤ G).app (TateCohomology.QZMod (G := G))).hom
        (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V))))
    (groupHomology.map_id_comp_H0Iso_hom (sTwo_X₃_iso (G := G)).inv)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hmap
  rw [hmap, ModuleCat.hom_inv_apply]
  -- `coinvariantsMk` naturality, then `φ (mk a) = 1 ⊗ ā = (S2).g (deltaThreeLift a)` through the
  -- left-unitor API (`Rep.hom_inv_leftUnitor`, `lid_symm_apply`).
  have hnatmk := congrArg
    (fun m => m.hom (Submodule.Quotient.mk a : (TateCohomology.QZMod (G := G)).V))
    ((Rep.coinvariantsMk ℤ G).naturality (sTwo_X₃_iso (G := G)).inv)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnatmk
  rw [← hnatmk, deltaThreeKer_val, sTwo_g_deltaThreeLift, Rep.forget₂_moduleCat_map,
    ModuleCat.hom_ofHom, sTwo_X₃_iso, Rep.hom_inv_leftUnitor,
    Representation.IntertwiningMap.toLinearMap_apply, Representation.Equiv.coe_toIntertwiningMap,
    Representation.TensorProduct.lid_symm_apply]

open TateCohomology in
omit [DecidableEq G] in
/-- **δ₃ cochain formula** (`\label{thm:finrec-explicit}`, blueprint.tex
§sec:finrec).  The connecting map `δ₃ = deltaThree` of (S2)
`0 → I_G⊗ℚ/ℤ → ℤ[G]⊗ℚ/ℤ → ℚ/ℤ → 0` (Tate degree `-1`) carries the class of
`ā = a mod ℤ` in `Ĥ⁻¹(G, ℚ/ℤ)` to the class of `Σ_τ (τ − 1) ⊗ ā` in
`Ĥ⁰(G, I_G⊗ℚ/ℤ)`:

    δ₃([ā]) = [Σ_τ (τ − 1) ⊗ ā].

The source is read through `tateCohomologyNegOneIsoKerNorm` (`deltaThreeSource`)
and the target through `tateCohomologyIsoNormQuotient` (`deltaThreeTarget`).  The
proof unfolds `δ₃ = (functor -1).map (sTwo_X₃_iso).inv ≫ tateδ` (`deltaThree_eq`),
applies the negative-seam square lemma
`tateCohomologyNegOneIso_comp_tateNegSeamBottom`, transports the source class into
`ker N_G (S2.X₃)` via the degree-(-1) naturality `tateNegOneToH0_naturality`
(`finrec-3-2-1-3-4-2-1`), the concrete unitor computation
`sTwo_X₃_iso.inv (mk a) = 1 ⊗ ā = (S2).g (deltaThreeLift a)`
(`sTwo_g_deltaThreeLift`) and `coinvariantsMk` naturality, identifying it with
`deltaThreeKer`, and finishes with `tateNegSeamBottom_sTwo_apply`. -/
-- blueprint.tex thm:finrec-explicit (δ₃ : ā ↦ Σ_τ (τ−1)⊗ā on representatives)
theorem deltaThree_columnSum (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a) :
    (deltaThree (G := G)).hom (deltaThreeSource a n hn) = deltaThreeTarget a n hn := by
  -- (B)/(C) for any class `w` whose concrete-kernel image is `deltaThreeKer`; `w` is a bound
  -- variable, not a `set` abbreviation, and the short-exactness proof is spelled
  -- `sTwo_shortExact` everywhere rather than bound by `have hS` (a `let`, or two proofs of
  -- `ShortExact` that agree only by proof irrelevance, made the strict `.default` re-check run
  -- out of heartbeats).
  have key : ∀ w, (TateCohomology.tateCohomologyNegOneIsoKerNorm (sTwo (G := G)).X₃).hom.hom w
      = deltaThreeKer a n hn →
        (TateCohomology.δ (sTwo_shortExact (G := G)) (-1)).hom w = deltaThreeTarget a n hn := by
    intro w hA
    -- (B) transport `tateCohomologyNegOneIso.hom w` to `kernelTateToKerNorm.inv deltaThreeKer`.
    have hB : (TateCohomology.tateCohomologyNegOneIso (sTwo (G := G)).X₃).hom.hom w
        = (TateCohomology.kernelTateToKerNorm (sTwo (G := G)).X₃).inv.hom
            (deltaThreeKer a n hn) := by
      rw [← hA, tateCohomologyNegOneIsoKerNorm_hom_apply, ModuleCat.inv_hom_apply]
    -- (C) the square lemma at `w`: `IsoNormQuotient.hom (tateδ w) = [Σ_τ (τ−1)⊗ā]`, rewriting
    -- through the morphism-level square.
    have hC : (TateCohomology.tateCohomologyIsoNormQuotient (sTwo (G := G)).X₁).hom.hom
          ((TateCohomology.δ (sTwo_shortExact (G := G)) (-1)).hom w)
        = (cokernel.π (TateCohomology.tateH0Norm (sTwo (G := G)).X₁)).hom
            ((groupCohomology.H0Iso (sTwo (G := G)).X₁).inv.hom
              ⟨deltaThreeZ a, fun g' => deltaThreeZ_isInvariant a n hn g'⟩) := by
      rw [← tateNegSeamBottom_sTwo_apply a n hn, ← hB, ← ModuleCat.comp_apply,
        ← ModuleCat.comp_apply, TateCohomology.tateCohomologyNegOneIso_comp_tateNegSeamBottom]
    -- cancel `IsoNormQuotient` around `tateδ w`, staying in the `tateδ` degree.
    rw [deltaThreeTarget, ← hC, ModuleCat.inv_hom_apply]
  rw [deltaThree_eq, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- (A) is `tateCohomologyNegOneIsoKerNorm_deltaThreeSource`.
  exact key _ (tateCohomologyNegOneIsoKerNorm_deltaThreeSource a n hn)

omit [Finite G] [DecidableEq G] in
/-- **`augCocycle = augIdealCocycle`** (blueprint.tex thm:finrec-explicit).  Both
are the augmentation `1`-cocycle `σ ↦ σ − 1 ∈ Z¹(G, I_G)`; they differ only in
which `Classical.choose` preimage of `single σ 1 − single 1 1` names `σ − 1`, and
those agree by injectivity of `kernel.ι`. -/
lemma augCocycle_eq_augIdealCocycle :
    augCocycle (G := G) = augIdealCocycle (G := G) := by
  refine groupCohomology.cocycles₁_ext fun σ => ?_
  rw [augCocycle_apply, augIdealCocycle_apply]
  have hinj : Function.Injective
      ⇑(kernel.ι (TateCohomology.splittingAug (G := G))).hom :=
    (Rep.mono_iff_injective (kernel.ι (TateCohomology.splittingAug (G := G)))).1
      inferInstance
  apply hinj
  rw [TateCohomology.augElt_ι, augIdealElt_ι]

set_option backward.isDefEq.respectTransparency.types false in
open TateCohomology in
/-- **The right-hand column of the (S1)–(S4) chase, composed with `inv`, returns
`χ(σ)`** (`thm:finrec-explicit`, blueprint.tex §sec:finrec — the deep right-column
leaf).  For the class `z = deltaThreeSource a n hn ∈ Ĥ⁻¹(G, ℚ/ℤ)` carrying `ā`
(`(n : ℚ) = |G|·a`), the composite `inv ∘ δ₅ ∘ (−δ₄) ∘ δ₃` evaluates to the
integer `n mod |G|`.  When `z` is the class produced by the top square from
`σ̄ ∪ χ` (so that `χ(σ) = n mod |G|`, the hypothesis `hχ`), this is exactly
`χ(σ)`.

The chase (all three column-formula lemmas are `sorry`-free): `δ₃` sends `z` to
`[Σ_τ(τ−1)⊗ā]` (`deltaThree_columnSum`); this is the source of `δ₄`
(`deltaThreeTarget = deltaFourSource`), whose value is `[(−n)•x]`
(`deltaFour_columnSum`); the clause-(iv) sign on `−δ₄` cancels the coboundary
sign to give `[n•x]`; `δ₅` sends `[x]` to `[c]` (`deltaFive_augIdealCocycle`), so
by additivity the column lands on `n • [c]`; and `inv` normalises `[c]`
(`invTop_tateClass = 1`), giving `n • 1 = (n : ZMod |G|) = χ(σ)`. -/
-- blueprint.tex thm:finrec-explicit (right column ∘ inv = χ(σ))
theorem rightColumn_inv_eq (hC : TateCohomology.IsClassModule C)
    (hγ : TateCohomology.IsFundamentalClass C (TateCohomology.tateClassOfCocycle C c))
    (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a)
    (σ : Additive (Group.Abelianization G))
    (χ : groupCohomology (TateCohomology.QZMod (G := G)) 1)
    (hχ : charEval (G := G) χ σ = (n : ZMod (Nat.card G))) :
    invTop C c hC hγ
        ((TateCohomology.tateCohomologyIsoGroupCohomology C 2).inv.hom
          ((deltaFive C c).hom
            (- (deltaFour (G := G)).hom
                ((deltaThree (G := G)).hom (deltaThreeSource a n hn)))))
      = charEval (G := G) χ σ := by
  -- Step 1: `δ₃ z = [Σ_τ(τ−1)⊗ā] = deltaThreeTarget`.
  rw [deltaThree_columnSum a n hn]
  -- Step 2: `deltaThreeTarget = deltaFourSource` (both `[Σ_τ(τ−1)⊗ā]` at the
  -- defeq type `(S2).X₁ = (S3).X₃ = I_G⊗ℚ/ℤ`).
  have hbridge : deltaThreeTarget a n hn = deltaFourSource a n hn := rfl
  rw [hbridge, deltaFour_columnSum a n hn]
  -- Step 3: cancel the two `−` signs: `−[(−n)•x] = [n•x]`.
  rw [← map_neg, ← map_neg, ← neg_smul, neg_neg]
  -- Step 4: `x = augCocycle = augIdealCocycle`.
  rw [augCocycle_eq_augIdealCocycle]
  -- Step 5: pull `n •` through `H1π`, `isoGC.inv`, `δ₅` and apply
  -- `deltaFive_augIdealCocycle` to reach `n • [c]`.
  rw [map_zsmul, map_zsmul, map_zsmul, deltaFive_augIdealCocycle C c]
  -- Step 6: `(isoGC C 2).inv [c] = tateClassOfCocycle`, `invTop tateClass = 1`,
  -- so `invTop (n • tateClass) = n • 1 = (n : ZMod |G|) = χ(σ)`.
  rw [map_zsmul]
  change invTop C c hC hγ (n • TateCohomology.tateClassOfCocycle C c) = _
  rw [map_zsmul, invTop_tateClass, zsmul_eq_mul, mul_one, hχ]

set_option backward.isDefEq.respectTransparency false in
open TateCohomology in
omit [DecidableEq G] in
/-- **Bockstein reconciliation** (step 6 of `augCup_eq`, blueprint.tex §sec:finrec).
`deltaIso χ` is, on representatives, the Tate connecting map `tateδ (qSES) 1` of the
divisibility sequence `0 → ℤ → ℚ → ℚ/ℤ → 0` applied to the Tate transport
`(isoGC ℚ/ℤ 1).inv χ` of `χ`.  `deltaIso = (hTwoZIsoHOneQModZ).symm ≪≫
(isoGC Zrep 2).symm`, and `hTwoZIsoHOneQModZ.inv = groupCohomology.δ (qSES) 1 2 rfl`
(its definition); `tateδ_comp_isoGroupCohomology (qSES) 1` relates `tateδ` to the
ordinary connecting map through `tateCohomologyIsoGroupCohomology`. -/
-- blueprint.tex foundations:H-2-ab (δχ = tateδ(qSES) 1 on the isoGC-transport of χ)
theorem deltaIso_hom_eq_tateδ_qSES
    (χ : groupCohomology (TateCohomology.QZMod (G := G)) 1) :
    (deltaIso (G := G)).hom.hom χ
      = (TateCohomology.δ (TateCohomology.qSES_shortExact G) 1).hom
          ((TateCohomology.tateCohomologyIsoGroupCohomology
              (TateCohomology.QZMod (G := G)) 1).inv.hom χ) := by
  -- Evaluate the intertwining square at `z = (isoGC (qSES).X₃ 1).inv χ`; use
  -- `(qSES).X₃` / `(qSES).X₁` (defeq to `QZMod` / `Zrep`) throughout so the `isoGC`
  -- pairs match syntactically and cancel by `hom_inv_apply` / `inv_hom_apply`.
  have key := congrArg
    (fun m => ModuleCat.Hom.hom m
      ((tateCohomologyIsoGroupCohomology ((qSES G).X₃) 1).inv.hom χ))
    (tateδ_comp_isoGroupCohomology (qSES_shortExact G) 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_inv_apply] at key
  -- `key : δ 1 (1+1) χ = isoGC((qSES).X₁,1+1).hom (eqToHom (tateδ ↑1 z))`.  Apply
  -- `isoGC((qSES).X₁,1+1).inv` to both sides and cancel that pair.
  have key2 := congrArg
    (tateCohomologyIsoGroupCohomology ((qSES G).X₁) (1 + 1)).inv.hom key
  simp only [ModuleCat.inv_hom_apply] at key2
  -- `key2 : isoGC((qSES).X₁,1+1).inv (δ 1 (1+1) χ) = eqToHom (tateδ ↑1 z)`.
  -- Unfold `deltaIso.hom = hTwoZIsoHOneQModZ.inv ≫ (isoGC Zrep 2).inv` and
  -- `hTwoZIsoHOneQModZ.inv = groupCohomology.δ (qSES) 1 2 rfl`; then `key2` closes the
  -- goal up to the reflexive degree `eqToHom` (`(1:ℤ)+1 = 2`), the `1 + 1 = 2` index,
  -- the `(qSES).X₁ = Zrep`, `(qSES).X₃ = QZMod` defeqs and the `↑1 = 1` cast.
  simp only [deltaIso, Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    TateCohomology.hTwoZIsoHOneQModZ_inv]
  exact key2

open TateCohomology in
omit [DecidableEq G] in
/-- **`augCup` = middle-square cup composed with the `sThree_X₁_iso` transport**
(step 7 of `augCup_eq`, blueprint.tex §sec:finrec).  The Tate cup `augCup` uses the
right-unitor pairing `ρ_ : I_G ⊗ ℤ → I_G` in the target slot with `Zrep` in the
second slot at bidegree `(-1, 2)`; the middle-square RHS cup uses the identity
pairing into `sThree.X₁ = I_G ⊗ ℤ` (second slot `qSES.X₁ = ℤ`) and then transports
by `sThree_X₁_iso = ρ_`.  These agree by cup naturality in the target (right-unitor
vs identity pairing composed with the right-unitor transport). -/
-- blueprint.tex thm:finrec-explicit (augCup = (identity-pairing middle cup) ≫ sThree_X₁_iso)
theorem augCup_hom_eq_middle_cup
    (α : tateCohomology (TateCohomology.splitAugIdeal (G := G)) (-1))
    (b : tateCohomology (TateCohomology.Zrep (G := G)) 2) :
    (augCup (G := G)).hom (α ⊗ₜ[ℤ] b)
      = ((tateCohomologyFunctor 1).map (sThree_X₁_iso (G := G)).hom).hom
          ((groupCohomology.tateCup (TateCohomology.splitAugIdeal (G := G))
              (TateCohomology.qSES G).X₁ (sThree (G := G)).X₁ (𝟙 _) (-1) (1 + 1)).hom
            (α ⊗ₜ[ℤ] b)) := by
  -- Target-map naturality of the Tate cup (clause (i) `functorial` of
  -- `tateCup_isTateCup`), with `A = splitAugIdeal`, `B = qSES.X₁`, identity maps
  -- in both slots, target map `fC = sThree_X₁_iso.hom = ρ_ splitAugIdeal`,
  -- source pairing `φ = 𝟙 : sThree.X₁ = splitAugIdeal ⊗ qSES.X₁` and transported
  -- target pairing `φ' = fC`.
  have hcomm :
      MonoidalCategory.tensorHom (𝟙 (TateCohomology.splitAugIdeal (G := G)))
            (𝟙 ((TateCohomology.qSES G).X₁)) ≫ (sThree_X₁_iso (G := G)).hom
        = (𝟙 ((sThree (G := G)).X₁)) ≫ (sThree_X₁_iso (G := G)).hom := by
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.id_comp]
  have hfun := (groupCohomology.tateCup_isTateCup (k := ℤ) (G := G)).functorial
    (𝟙 (TateCohomology.splitAugIdeal (G := G))) (𝟙 ((TateCohomology.qSES G).X₁))
    (sThree_X₁_iso (G := G)).hom (𝟙 ((sThree (G := G)).X₁))
    (sThree_X₁_iso (G := G)).hom hcomm (-1) (1 + 1)
  -- Simplify the identity maps out of the left-hand tensor of `hfun`.
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] at hfun
  -- Apply `hfun` at the element `α ⊗ b`.
  have hfun' := congrArg (fun m => ModuleCat.Hom.hom m (α ⊗ₜ[ℤ] b)) hfun
  simp only [ModuleCat.comp_apply] at hfun'
  -- `augCup` unfolds to `tateCup … (ρ_).hom (-1) 2 ≫ eqToHom`; the `tateCup` term
  -- is defeq to the `fC = sThree_X₁_iso.hom` term of `hfun'` and the trailing
  -- `eqToHom` is between defeq degrees, hence acts as the identity.
  rw [augCup, ModuleCat.comp_apply]
  -- The trailing `eqToHom` of `augCup` is between defeq degrees `((-1)+2) = 1`
  -- and the `tateCup` term is defeq to the `fC`-pairing term of `hfun'`; close by
  -- `hfun'` up to these definitional coincidences.
  exact hfun'

set_option backward.isDefEq.respectTransparency false in
open TateCohomology in
omit [DecidableEq G] in
/-- **Second-column (middle + top) chase output** (`thm:finrec-explicit`,
blueprint.tex §sec:finrec).  This packages the `middle square`
(`alpha_cup_delta_middle`, the single graded sign) and the `top square`
(`deltaOne_cup_eq_delta_cup` + `topSquareOutput_eq_deltaThreeSource`, the
concrete `deltaThreeSource` representative) into the identity feeding the bottom
square: with `α = δ₁(σ̄)` and `δχ = deltaIso χ`, the `augCup` of `α` with `δχ`
equals `−δ₄(δ₃(deltaThreeSource a n hn))` for the concrete data carrying `χ(σ)`.

This is exactly the right-hand column of the (S1)–(S4) chase *below* the bottom
δ-square, so combining it with `bottomSquare` and `rightColumn_inv_eq` closes
`nu_pairing_identity`.  Its own proof is the middle/top reconciliation
(deferred): the `deltaIso` vs `tateδ (qSES) 1` Bockstein identification, the
`augCup` (right-unitor pairing, `Zrep` second slot) vs the middle-square cup
(identity pairing, `qSES.X₁` second slot) composed with the `sThree_X₁_iso`
transport, and the graded sign of `alpha_cup_delta_middle`. -/
-- blueprint.tex thm:finrec-explicit (augCup(α ⊗ δχ) = −δ₄(δ₃(deltaThreeSource)))
theorem augCup_eq
    (σ : Additive (Group.Abelianization G))
    (χ : groupCohomology (TateCohomology.QZMod (G := G)) 1) :
    ∃ (a : ℚ) (n : ℤ) (hn : (n : ℚ) = Fintype.card G * a),
      (augCup (G := G)).hom
          ((deltaOne (G := G)).hom ((recipAbelianizationIso (G := G)).inv.hom σ) ⊗ₜ[ℤ]
            (deltaIso (G := G)).hom.hom χ)
        = - (deltaFour (G := G)).hom
              ((deltaThree (G := G)).hom (deltaThreeSource (G := G) a n hn))
      ∧ charEval (G := G) χ σ = (n : ZMod (Nat.card G)) := by
  -- Length (~45 lines): necessary; assembles the top and middle squares
  -- (`topSquareCup_eq_coinvClass`, `augCup_hom_eq_middle_cup`, `alpha_cup_delta_middle`),
  -- each a named lemma. Not circular.
  obtain ⟨a, n, hn, hcup, hchar⟩ := topSquareOutput_eq_deltaThreeSource (G := G) σ χ
  refine ⟨a, n, hn, ?_, hchar⟩
  set sBar := (recipAbelianizationIso (G := G)).inv.hom σ with hsBar
  set chi' := (TateCohomology.tateCohomologyIsoGroupCohomology
      (TateCohomology.QZMod (G := G)) 1).inv.hom χ with hchi'
  set cupTop := (groupCohomology.tateCup ((TateCohomology.splittingSes1 (G := G)).X₃)
      (TateCohomology.QZMod (G := G)) ((sTwo (G := G)).X₃) (𝟙 _) (-2) 1).hom
      (sBar ⊗ₜ[ℤ] chi') with hcupTop
  -- (1) `δ₃(deltaThreeSource) = tateδ(sTwo)(-1)(cupTop)` (cancel the `sTwo_X₃_iso` transport).
  have hDT : (deltaThree (G := G)).hom (deltaThreeSource (G := G) a n hn)
      = (TateCohomology.δ (sTwo_shortExact (G := G)) (-1)).hom cupTop := by
    rw [deltaThree, ModuleCat.comp_apply, ← hcup]
    congr 1
    rw [← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, ModuleCat.id_apply]
  -- (2) Top square at `(sBar ⊗ chi')`: `δ₃(deltaThreeSource) = (α ∪ chi')` (middle-square LHS cup).
  have hDTmid : (deltaThree (G := G)).hom (deltaThreeSource (G := G) a n hn)
      = (groupCohomology.tateCup (TateCohomology.splitAugIdeal (G := G))
            (TateCohomology.qSES G).X₃ (sThree (G := G)).X₃ (𝟙 _) (-1) 1).hom
          ((deltaOne (G := G)).hom sBar ⊗ₜ[ℤ] chi') := by
    rw [hDT]
    have hTopSq := congrArg (fun m => ModuleCat.Hom.hom m (sBar ⊗ₜ[ℤ] chi'))
      (deltaOne_cup_eq_delta_cup (G := G))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hTopSq
    simp only [deltaOne]
    exact hTopSq.symm
  -- (3) Middle square at `(α ⊗ chi')`, carrying the single graded sign.
  have hMid := congrArg (fun m => ModuleCat.Hom.hom m ((deltaOne (G := G)).hom sBar ⊗ₜ[ℤ] chi'))
    (alpha_cup_delta_middle (G := G))
  simp only [ModuleCat.hom_neg, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.neg_apply] at hMid
  -- (4) Assemble: rewrite the LHS `augCup` through helper 7 (augCup = middle cup ≫ transport),
  -- helper 6 (δχ = tateδ(qSES) 1 chi'), the top square (δ₃(src) as the middle cup, `hDTmid`),
  -- unfold `δ₄`, and close with the middle square `hMid` (up to the reflexive `eqToHom`
  -- degree reindexings and the definitional `tensorHom`–`tmul` identity).
  rw [augCup_hom_eq_middle_cup, deltaIso_hom_eq_tateδ_qSES, hDTmid, deltaFour,
    ModuleCat.comp_apply, ← map_neg]
  congr 1
  exact hMid.symm

set_option backward.isDefEq.respectTransparency false in
/-- **`inv (ν(σ̄) ∪ δχ) = χ(σ)`** (`eq:finrec-nu-goal`, blueprint.tex §sec:finrec).
The connecting-map composite `ν` satisfies the characterizing pairing identity of
`thm:finrec-nakayama-map`.  The diagram chase through (S1)–(S4) is assembled here
from the `bottomSquare` δ-move (`finrec-3-2-4`), the second-column output
`augCup_eq` (middle + top squares, `finrec-3-2-5-2-2-1`), and the right-column
evaluation `rightColumn_inv_eq` (`finrec-3-2-5-1`). -/
-- blueprint.tex thm:finrec-explicit / eq:finrec-nu-goal (pairing identity for ν)
theorem nu_pairing_identity (hC : TateCohomology.IsClassModule C)
    (hγ : TateCohomology.IsFundamentalClass C (TateCohomology.tateClassOfCocycle C c))
    (σ : Additive (Group.Abelianization G))
    (χ : groupCohomology (TateCohomology.QZMod (G := G)) 1) :
    charEval (G := G) χ σ =
      invTop C c hC hγ
        ((nakayamaCup C).hom
          ((nu C c).hom σ ⊗ₜ[ℤ] (deltaIso (G := G)).hom.hom χ)) := by
  -- Second column (middle + top squares): produces the concrete `deltaThreeSource`
  -- data `a, n, hn` with `augCup(α ⊗ δχ) = −δ₄(δ₃(deltaThreeSource))` and `χ(σ) = n`.
  obtain ⟨a, n, hn, hcup, hchar⟩ := augCup_eq (G := G) σ χ
  -- Right column ∘ inv on `deltaThreeSource a n hn` returns `χ(σ)` (`rightColumn_inv_eq`).
  rw [← rightColumn_inv_eq C c hC hγ a n hn σ χ hchar]
  refine congrArg (invTop C c hC hγ) ?_
  -- Fold the second-column output back into `augCup(α ⊗ δχ)`.
  rw [← hcup]
  -- Bottom square at the element `α ⊗ δχ`, `α = δ₁(recipAb.inv σ)`.
  have hbs := congrArg (fun m => m.hom
      ((deltaOne (G := G)).hom ((recipAbelianizationIso (G := G)).inv.hom σ) ⊗ₜ[ℤ]
        (deltaIso (G := G)).hom.hom χ)) (bottomSquare C c)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at hbs
  -- `hbs : isoGC.hom (nakayamaCup (δ₂(α) ⊗ δχ)) = δ₅(augCup(α ⊗ δχ))`; unfold `ν = δ₂∘δ₁`.
  have hnu : (nu C c).hom σ
      = (deltaTwo C c).hom
          ((deltaOne (G := G)).hom ((recipAbelianizationIso (G := G)).inv.hom σ)) := by
    rw [nu_eq]; rfl
  rw [hnu, ← hbs]
  exact ModuleCat.inv_hom_apply _ _

/-! ## `ν = ρ` by non-degeneracy of the Tate–Nakayama pairing

The connecting-map composite `ν` (`finrec-3-1`) and the Nakayama map `ρ`
(`finrec-1-1`) satisfy the *same* characterizing pairing identity
`inv (X(σ̄) ∪ δχ) = χ(σ)` for all `χ`: for `X = ν` this is `nu_pairing_identity`
(`eq:finrec-nu-goal`, blueprint.tex §sec:finrec), and for `X = ρ` this is
`finrec_nakayama_map_spec` (`thm:finrec-nakayama-map`).  Since the Tate–Nakayama
pairing `Ĥ⁰(G,C) × Ĥ²(G,ℤ) → ℚ/ℤ`, `α ↦ (χ ↦ inv(α ∪ δχ))`, is **non-degenerate**
(its adjoint `tnZeroDual` is an isomorphism, by `tn_nakayama_tate` at `i = 0`,
`A = ℤ`), two classes with the same pairing values against every `χ` coincide.
Hence `ν(σ̄) = ρ(σ̄)` for every `σ ∈ Gᵃᵇ`. -/

/-- **Character value of the adjoint `tnZeroDual ∘ tateZeroEvalIso.symm`** at
`a ∈ Ĥ⁰(G,C)`, evaluated on `β ∈ Ĥ²(G,ℤ)`, is the explicit Nakayama-cup pairing
`qModAddCircleEquiv (zmodQZ (inv (a ∪ β)))`.  Combines `tnZeroDual_hom_apply`
(curry unfolding) with `nakayamaCup_eq_evalPairing` (cup/eval compatibility);
the two `eqToHom` reindexings `0 + (2-0) = 2` agree by proof irrelevance. -/
-- blueprint.tex thm:finrec-nakayama-map (adjoint value = Nakayama cup pairing)
lemma tnZeroDual_tateZeroEvalIso_symm_apply
    (hC : TateCohomology.IsClassModule C)
    (hγ : TateCohomology.IsFundamentalClass C (TateCohomology.tateClassOfCocycle C c))
    (a : tateCohomology C 0)
    (β : tateCohomology (TateCohomology.Zrep (G := G)) 2) :
    (tnZeroDual C c hC hγ).hom.hom ((tateZeroEvalIso C).inv.hom a) β
      = TateCohomology.qModAddCircleEquiv
          (zmodQZ (G := G) (invTop C c hC hγ ((nakayamaCup C).hom (a ⊗ₜ[ℤ] β)))) := by
  -- `tateZeroEvalIso.hom (tateZeroEvalIso.inv a) = a`.
  have hα : (tateZeroEvalIso C).hom.hom ((tateZeroEvalIso C).inv.hom a) = a := by
    have h2 := congrArg (fun m => m.hom a) (tateZeroEvalIso C).inv_hom_id
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.id_apply] using h2
  -- cup/eval compatibility at `α = tateZeroEvalIso.inv a`.
  have e := nakayamaCup_eq_evalPairing C ((tateZeroEvalIso C).inv.hom a) β
  rw [hα] at e
  -- unfold the curry-adjoint and substitute the cup ≡ eval identity.
  rw [tnZeroDual_hom_apply, e]

/-- **Non-degeneracy of the Tate–Nakayama pairing** (`finrec-3-3`).  Two classes
`a, b ∈ Ĥ⁰(G, C)` that pair equally against every `δχ ∈ Ĥ²(G, ℤ)` coincide:
if `inv (a ∪ δχ) = inv (b ∪ δχ)` for all `χ ∈ H¹(G, ℚ/ℤ)`, then `a = b`.

This is the injectivity of the adjoint of the pairing
`Ĥ⁰(G,C) × Ĥ²(G,ℤ) → ℚ/ℤ`, `(a, β) ↦ inv (a ∪ β)`, which is an isomorphism by
`tn_nakayama_tate` at `i = 0`, `A = ℤ` (its adjoint `tnZeroDual` in
`CFT/FiniteReciprocity/NakayamaMap.lean`).  As `δ = deltaIso` is an iso onto
`Ĥ²(G,ℤ)`, ranging `δχ` over all `χ` ranges `β` over all of `Ĥ²(G,ℤ)`.  Proof
deferred to `finrec-3-3-1-1`. -/
-- blueprint.tex thm:finrec-explicit (non-degeneracy of the Tate–Nakayama pairing)
theorem tateNakayama_pairing_left_injective (hC : TateCohomology.IsClassModule C)
    (hγ : TateCohomology.IsFundamentalClass C (TateCohomology.tateClassOfCocycle C c))
    (a b : tateCohomology C 0)
    (h : ∀ χ : groupCohomology (TateCohomology.QZMod (G := G)) 1,
        invTop C c hC hγ
            ((nakayamaCup C).hom (a ⊗ₜ[ℤ] (deltaIso (G := G)).hom.hom χ)) =
          invTop C c hC hγ
            ((nakayamaCup C).hom (b ⊗ₜ[ℤ] (deltaIso (G := G)).hom.hom χ))) :
    a = b := by
  classical
  -- Range `δχ` over all of `Ĥ²(G,ℤ)` using the iso `δ = deltaIso`.
  have hβ : ∀ β : tateCohomology (TateCohomology.Zrep (G := G)) 2,
      invTop C c hC hγ ((nakayamaCup C).hom (a ⊗ₜ[ℤ] β)) =
        invTop C c hC hγ ((nakayamaCup C).hom (b ⊗ₜ[ℤ] β)) := by
    intro β
    have hδ : (deltaIso (G := G)).hom.hom ((deltaIso (G := G)).inv.hom β) = β := by
      have h2 := congrArg (fun m => m.hom β) (deltaIso (G := G)).inv_hom_id
      simpa only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
        LinearMap.id_apply] using h2
    have := h ((deltaIso (G := G)).inv.hom β)
    rwa [hδ] at this
  -- The composite adjoint `F = tateZeroEvalIso.symm ≪≫ tnZeroDual` is an iso,
  -- hence its underlying map is injective.
  set F := (tateZeroEvalIso C).symm ≪≫ tnZeroDual C c hC hγ with hF
  have hinj : Function.Injective F.hom := (ModuleCat.mono_iff_injective F.hom).1 inferInstance
  apply hinj
  -- Two characters agree iff they agree on every `β`.
  refine DFunLike.ext _ _ (fun β => ?_)
  -- Compute both sides as the Nakayama-cup pairing values, equal by `hβ`.
  have hval : ∀ x : tateCohomology C 0,
      (F.hom.hom x) β
        = TateCohomology.qModAddCircleEquiv
            (zmodQZ (G := G) (invTop C c hC hγ ((nakayamaCup C).hom (x ⊗ₜ[ℤ] β)))) := by
    intro x
    have hcomp : F.hom.hom x
        = (tnZeroDual C c hC hγ).hom.hom ((tateZeroEvalIso C).inv.hom x) := by
      simp only [hF, Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [hcomp, tnZeroDual_tateZeroEvalIso_symm_apply]
  change (F.hom.hom a) β = (F.hom.hom b) β
  rw [hval, hval, hβ]

/-- **`ν = ρ`** (blueprint.tex §sec:finrec, `thm:finrec-explicit`).  The
connecting-map composite `ν` agrees with the Nakayama map `ρ` on every
`σ ∈ Gᵃᵇ`, since both satisfy the characterizing pairing identity
`inv (X(σ̄) ∪ δχ) = χ(σ)` (`nu_pairing_identity` and `finrec_nakayama_map_spec`)
and the Tate–Nakayama pairing is non-degenerate. -/
-- blueprint.tex thm:finrec-explicit (ν = ρ by non-degeneracy)
theorem nu_eq_rho (hC : TateCohomology.IsClassModule C)
    (hγ : TateCohomology.IsFundamentalClass C (TateCohomology.tateClassOfCocycle C c))
    (σ : Additive (Group.Abelianization G)) :
    (nu C c).hom σ = (rho C c hC hγ).hom.hom σ := by
  -- Both `ν(σ̄)` and `ρ(σ̄)` satisfy the same characterizing pairing identity
  -- `inv (X(σ̄) ∪ δχ) = χ(σ)` for every `χ` (`nu_pairing_identity` and
  -- `finrec_nakayama_map_spec`), so they pair equally against every `δχ`;
  -- non-degeneracy (`tateNakayama_pairing_left_injective`) forces `ν(σ̄) = ρ(σ̄)`.
  refine tateNakayama_pairing_left_injective C c hC hγ _ _ (fun χ => ?_)
  rw [← nu_pairing_identity C c hC hγ σ χ,
    ← finrec_nakayama_map_spec C c hC hγ σ χ]

/-! ## The headline formula `ρ(σ̄) = Σ_τ c(τ,σ) mod N_G C`

We now assemble `\label{thm:finrec-explicit}` (blueprint.tex §sec:finrec).  The
right-hand side `Σ_τ c(τ,σ) mod N_G C` is read as an element of
`Ĥ⁰(G,C) = Cᴳ/N_G C = cokernel (tateH0Norm C)`: the column sum `Σ_τ c(τ,σ)` is
`G`-invariant (`cocycleColumnSum_isInvariant`), hence a class in `Cᴳ = H⁰(G,C)`
(`groupCohomology.H0Iso`), whose image `cocycleColumnSumClass` under
`cokernel.π (tateH0Norm C)` is its residue mod `N_G C`.  The left-hand side is
`ρ(σ̄)` transported to the same cokernel by `rhoNormQuot` (`finrec-1-1`).  Using
`ν = ρ` (`nu_eq_rho`, finrec-3-3-1) the identity reduces to the cochain
identification `ν(σ̄) = [Σ_τ c(τ,σ)]` (`nu_eq_columnSumClass`), whose proof via
the δ₁, δ₂ cochain formulas is deferred to `finrec-3-3-2-1`. -/

/-- **`[Σ_τ c(τ,σ)] ∈ Cᴳ/N_G C`**: the class of the column sum in
`Ĥ⁰(G,C) = cokernel (tateH0Norm C)`.  The `G`-invariant column sum
`Σ_τ c(τ,σ)` (`cocycleColumnSum_isInvariant`) is viewed in `H⁰(G,C) = Cᴳ` via
`groupCohomology.H0Iso`, then reduced mod `N_G C` by `cokernel.π (tateH0Norm C)`.
This is the right-hand side of the explicit formula `thm:finrec-explicit`.  The
invariant representative is fed directly into `(H0Iso C).inv.hom`, so its
`Module ℤ`-instance is taken from the iso's codomain (dodging the `Rep ℤ`
`Module ℤ`-diamond `AddCommGroup.toIntModule` vs the representation instance). -/
-- blueprint.tex thm:finrec-explicit (Σ_τ c(τ,σ) mod N_G C)
noncomputable def cocycleColumnSumClass (σ : G) :
    ↥(cokernel (TateCohomology.tateH0Norm C)) := by
  refine (cokernel.π (TateCohomology.tateH0Norm C)).hom
    ((groupCohomology.H0Iso C).inv.hom ?_)
  exact ⟨cocycleColumnSum C c σ, fun g => cocycleColumnSum_isInvariant C c σ g⟩

/-! ## The δ₂ cochain formula `δ₂([σ-1]) = [Σ_τ c(τ,σ)]`

We now prove `\label{thm:finrec-explicit}` (blueprint.tex §sec:finrec) at the
cochain level for the (S4) seam `-1 → 0`: the Tate connecting map `δ₂ = deltaTwo`
of `eq:tn-ses2` `0 → C → C(γ) →φ I_G → 0`, read through the representative isos,
sends the concrete source class `[σ-1] = augNegOneClass σ ∈ Ĥ⁻¹(G,I_G)` to the
column-sum class `[Σ_τ c(τ,σ)] ∈ Ĥ⁰(G,C) = Cᴳ/N_G C`. -/

/-- **The norm identity `N_G b_σ = i(Σ_τ c(τ,σ))`** (blueprint.tex §sec:finrec,
the `∂⁰ b_σ` computation).  The norm `N_G = Σ_{g∈G} ρ_g` of the φ-lift
`b_σ = bElt C c σ ∈ C(γ)` of `σ-1` equals the inclusion `i(Σ_τ c(τ,σ))` of the
invariant column sum.  Indeed `g·b_σ = b_{gσ} − b_g + (c(g,σ),0)`
(`splittingRhoMap_bElt`); summing over `g`, the `b_{gσ}` and `b_g` terms cancel
(reindex `g ↦ gσ`), leaving `(Σ_g c(g,σ), 0) = i(Σ_τ c(τ,σ))`. -/
-- blueprint.tex thm:finrec-explicit (∂⁰ b_σ = N_G b_σ = i(Σ_τ c(τ,σ)))
lemma norm_bElt_eq (σ : G) :
    (TateCohomology.splittingSes2 C c).X₂.ρ.norm (TateCohomology.bElt C c σ)
      = (TateCohomology.splittingIncl C c).hom (cocycleColumnSum C c σ) := by
  rw [TateCohomology.splittingIncl_hom_apply]
  -- Work entirely inside `SplittingCarrier C` (dodging the `↑X₂` vs `SplittingCarrier` diamond).
  have hnorm : (TateCohomology.splittingSes2 C c).X₂.ρ.norm (TateCohomology.bElt C c σ)
      = ∑ g : G, TateCohomology.splittingRhoMap C c g (TateCohomology.bElt C c σ) := by
    simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply]
    rfl
  rw [hnorm]
  have hterm : ∀ g : G, TateCohomology.splittingRhoMap C c g (TateCohomology.bElt C c σ)
      = TateCohomology.bElt C c (g * σ) - TateCohomology.bElt C c g
          + ((c.1 (g, σ), 0) : TateCohomology.SplittingCarrier C) :=
    fun g => by rw [TateCohomology.splittingRhoMap_bElt]
  rw [Finset.sum_congr rfl (fun g _ => hterm g)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcancel : (∑ g : G, TateCohomology.bElt C c (g * σ))
      = ∑ g : G, TateCohomology.bElt C c g :=
    Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun g => rfl)
  rw [hcancel, sub_self, zero_add]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum, cocycleColumnSum]
  · simp only [Prod.snd_sum, Finset.sum_const_zero]

set_option backward.isDefEq.respectTransparency false in
/-- **δ₂ cochain formula** `\label{thm:finrec-explicit}` (blueprint.tex §sec:finrec,
`rem:finrec-explicit-lean`): the Tate connecting map `δ₂ = deltaTwo` of (S4)
`eq:tn-ses2` in degree `-1 → 0`, read into `Ĥ⁰(G,C) = Cᴳ/N_G C` via
`tateCohomologyIsoNormQuotient`, sends the source class
`[σ-1] = augNegOneClass σ` to the column-sum class `[Σ_τ c(τ,σ)]`:

    δ₂([σ-1]) = [Σ_τ c(τ,σ)]   in  Ĥ⁰(G,C) = Cᴳ/N_G C.

Proof via the negative-seam commuting square
`tateCohomologyNegOneIso_comp_tateNegSeamBottom`, the identity
`tateCohomologyNegOneIsoKerNorm = tateCohomologyNegOneIso ≪≫ kernelTateToKerNorm`,
and evaluation of the concrete bottom map on the φ-lift `b_σ = bElt C c σ`
(`splittingφToAug_bElt`) with pullback `Σ_τ c(τ,σ)` (`norm_bElt_eq`).  γ enters
only through the C(γ)-action; no added hypotheses. -/
-- blueprint.tex thm:finrec-explicit / rem:finrec-explicit-lean (δ₂([σ-1]) = [Σ_τ c(τ,σ)])
theorem deltaTwo_columnSum (σ : G) :
    (TateCohomology.tateCohomologyIsoNormQuotient C).hom.hom
        ((deltaTwo C c).hom (augNegOneClass (G := G) σ))
      = cocycleColumnSumClass C c σ := by
  -- Length (~40 lines): necessary; evaluates the negative-seam bottom map on
  -- the φ-lift `bElt σ` and the pullback `Σ_τ c(τ,σ)` via `negSeamBottomMap_eq_of_data`.
  -- Not circular.
  have hS := TateCohomology.splittingSes2_shortExact C c
  have hsq := TateCohomology.tateCohomologyNegOneIso_comp_tateNegSeamBottom hS
  have happ := congrArg
    (fun m => m.hom (augNegOneClass (G := G) σ)) hsq
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  have hgoalL : (TateCohomology.tateCohomologyIsoNormQuotient C).hom.hom
        ((deltaTwo C c).hom (augNegOneClass (G := G) σ))
      = (TateCohomology.tateNegSeamBottom hS).hom
          ((TateCohomology.tateCohomologyNegOneIso (TateCohomology.splittingSes2 C c).X₃).hom.hom
            (augNegOneClass (G := G) σ)) := happ.symm
  rw [hgoalL, TateCohomology.tateNegSeamBottom, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- (2) Name `ā := …IsoKerNorm.hom [σ-1]` (over `splitAugIdeal`, so the isos match syntactically).
  set ā := (TateCohomology.tateCohomologyNegOneIsoKerNorm
      (TateCohomology.splitAugIdeal (G := G))).hom.hom (augNegOneClass (G := G) σ) with hā
  -- `kernelTateToKerNorm ∘ tateCohomologyNegOneIso = …IsoKerNorm` (defeq).
  have hcomb : (TateCohomology.kernelTateToKerNorm (TateCohomology.splittingSes2 C c).X₃).hom.hom
        ((TateCohomology.tateCohomologyNegOneIso
            (TateCohomology.splittingSes2 C c).X₃).hom.hom (augNegOneClass (G := G) σ))
      = ā := rfl
  rw [hcomb]
  -- (3) `ā.1 = [augElt σ]`: cancel `…IsoKerNorm.hom` against `augEltCoinvKer = ….inv [augElt σ]`.
  have ha1 : ā.1 = ((Rep.coinvariantsMk ℤ G).app (TateCohomology.splitAugIdeal (G := G))).hom
      (TateCohomology.augElt σ) := by
    rw [hā, show augNegOneClass (G := G) σ = augEltCoinvKer (G := G) σ from rfl, augEltCoinvKer,
      Iso.inv_hom_id_apply]
  -- (4) Evaluate the concrete bottom map on the φ-lift `b_σ = bElt σ` and pullback `Σ_τ c(τ,σ)`.
  rw [show (TateCohomology.negSeamBottom hS).hom ā
        = TateCohomology.negSeamBottomMap hS ā from rfl,
    negSeamBottomMap_eq_of_data hS ā (TateCohomology.bElt C c σ) (cocycleColumnSum C c σ)
      (fun g => cocycleColumnSum_isInvariant C c σ g)
      (by
        rw [ha1]
        exact congrArg
          (fun x => ((Rep.coinvariantsMk ℤ G).app (TateCohomology.splitAugIdeal (G := G))).hom x)
          (TateCohomology.splittingφToAug_bElt C c σ))
      (norm_bElt_eq C c σ).symm]
  rfl
/-- **`ν(σ̄) = [Σ_τ c(τ,σ)]` in `Ĥ⁰(G,C) = Cᴳ/N_G C`** (`thm:finrec-explicit`,
blueprint.tex §sec:finrec).  Transporting the connecting-map composite value
`ν(σ̄) ∈ Ĥ⁰(G,C)` to the norm-quotient description
`cokernel (tateH0Norm C)` via `tateCohomologyIsoNormQuotient` yields the class of
the column sum.  This is the cochain content of the diagram chase: unwinding
`ν = δ₂ ∘ δ₁` at the cochain level (the δ₁, δ₂ formulas of (S1), (S4)) sends
`σ̄` to `Σ_τ c(τ,σ) mod N_G C`.  Proved by composing the δ₁ formula
(`deltaOne_augElt`, `finrec-3-3-2-1-1`) with the δ₂ formula
(`deltaTwo_columnSum`, `finrec-3-3-2-1-2`). -/
-- blueprint.tex thm:finrec-explicit (cochain identification ν(σ̄) = [Σ_τ c(τ,σ)])
theorem nu_eq_columnSumClass (σ : G) :
    (TateCohomology.tateCohomologyIsoNormQuotient C).hom.hom
        ((nu C c).hom (Additive.ofMul (Group.Abelianization.of σ))) =
      cocycleColumnSumClass C c σ :=
  -- `ν = recipAbelianizationIso.inv ≫ δ₁ ≫ δ₂` (`nu_eq`, all tagged wrappers): push the
  -- δ₁ formula (`deltaOne_augElt`, σ̄ ↦ [σ − 1]) through `δ₂`, then apply the δ₂ formula
  -- (`deltaTwo_columnSum`, [σ − 1] ↦ [Σ_τ c(τ,σ)] mod N_G C; `augNegOneClass` is the
  -- tagged alias of `augEltCoinvKer`).
  -- `a₁` is given with `Additive.ofMul` elaborated at `Group.Abelianization G`, so the badly
  -- elaborated statement subterm of `deltaOne_augElt` never enters the proof term.
  (congrArg (a₁ := (deltaOne (G := G)).hom ((recipAbelianizationIso (G := G)).inv.hom
      (Additive.ofMul (Group.Abelianization.of σ) : Additive (Group.Abelianization G))))
    (fun y => (TateCohomology.tateCohomologyIsoNormQuotient C).hom.hom
    ((deltaTwo C c).hom y)) (deltaOne_augElt σ)).trans (deltaTwo_columnSum C c σ)

/-- **Explicit Nakayama map** `\label{thm:finrec-explicit}` (blueprint.tex
§sec:finrec): for an inhomogeneous `2`-cocycle `c` representing the fundamental
class `γ`, the Nakayama map `ρ` of `thm:finrec-nakayama-map`, read in
`Ĥ⁰(G,C) = Cᴳ/N_G C = cokernel (tateH0Norm C)` via `rhoNormQuot`, is

    ρ(σ mod [G,G]) = Σ_{τ ∈ G} c(τ,σ)   mod N_G C.

The left-hand side is `rhoNormQuot`; the right-hand side is
`cocycleColumnSumClass` (the class of the invariant column sum).  Proved from
`ν = ρ` (`nu_eq_rho`) and the cochain identification `nu_eq_columnSumClass`.
`γ` enters only through `rho`/`rhoNormQuot`; no added hypotheses. -/
-- blueprint.tex thm:finrec-explicit (headline: ρ(σ̄) = Σ_τ c(τ,σ) mod N_G C)
theorem finrec_explicit (hC : TateCohomology.IsClassModule C)
    (hγ : TateCohomology.IsFundamentalClass C (TateCohomology.tateClassOfCocycle C c))
    (σ : G) :
    (rhoNormQuot C c hC hγ).hom.hom (Additive.ofMul (Group.Abelianization.of σ)) =
      cocycleColumnSumClass C c σ :=
  -- `rhoNormQuot = rho ≪≫ tateCohomologyIsoNormQuotient` (tagged), so the LHS is the
  -- transport of `ρ(σ̄)`.  Replace `ρ(σ̄)` by `ν(σ̄)` (`nu_eq_rho`) and apply the
  -- cochain identification `nu_eq_columnSumClass`.
  (congrArg (TateCohomology.tateCohomologyIsoNormQuotient C).hom.hom
    (nu_eq_rho C c hC hγ (Additive.ofMul (Group.Abelianization.of σ))).symm).trans
    (nu_eq_columnSumClass C c σ)


end ClassFieldTheory
