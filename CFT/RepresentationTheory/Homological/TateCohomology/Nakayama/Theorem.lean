/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.TateResCorBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.SplittingModule

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.ClassModule

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Duality

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.FunctorialTate

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateNegCupClass

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.TwoOutOfThreeGeneral

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.Sylow

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.CriterionGeneral

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.HomTensor

public import CFT.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic.Periodicity


/-!
# Part 5: the splitting module, `δ²`, and the invariant map (statements)

For a finite group `G`, a `ℤ`-linear `G`-representation `C : Rep ℤ G`, and a class
`γ ∈ Ĥ²(G, C)` represented by a `2`-cocycle `c`, the blueprint's fundamental
theorem on the splitting module (`tn:cup-delta-gamma`) computes the iterated
connecting map `δ² : Ĥⁿ(H, ℤ) → Ĥⁿ⁺²(H, C)` of the two short exact sequences

* `eq:tn-ses1` : `0 → I_G → ℤ[G] → ℤ → 0`, and
* `eq:tn-ses2` : `0 → C → C(γ) → I_G → 0`,

as cup-product with the restricted fundamental class `γ_H = res^G_H γ`, and — under
the class-module hypotheses — inverts the degree-`0` case to the **invariant map**
`inv : Ĥ²(H, C) ≃+ (1/#H)ℤ/ℤ = ZMod (#H)`.

## Main declarations

* `TateCohomology.splitAugIdeal` — the augmentation ideal `I_G = ker ε` as a
  `Rep ℤ G`, realised as the categorical `kernel` of the augmentation
  `ε = splittingAug : ℤ[G] ⟶ ℤ`.  -- blueprint.tex tn:splitting-module (`eq:tn-ses1`)
* `TateCohomology.splittingSes1`, `splittingSes2` — the two short exact
  sequences `eq:tn-ses1`, `eq:tn-ses2` as `ShortComplex (Rep ℤ G)`, with
  short-exactness lemmas `splittingSes1_shortExact`, `splittingSes2_shortExact`.
* `TateCohomology.splitDeltaSq` — the iterated connecting map
  `δ² : Ĥⁿ(H, ℤ) ⟶ Ĥⁿ⁺²(H, C)`, `δ² = δ₂ ∘ δ₁`, both `δᵢ` restricted to `H`.
  -- blueprint.tex tn:splitting-module (`eq:tn-ses1`/`eq:tn-ses2`, `δ²`)
* `TateCohomology.tateClassOfCocycle` — the class `γ = [c] ∈ Ĥ²(G, C)` of the
  representing cocycle `c`.
* `TateCohomology.splitDeltaSq_eq_cup` — part (a) of `tn:cup-delta-gamma`:
  `δ²(β) = γ_H ∪ β`.  -- blueprint.tex tn:cup-delta-gamma (a)
* `TateCohomology.splittingModule_cohomologicallyTrivial_tfae` — part (b): the
  equivalence of cohomological triviality of `C(γ)`, the class-module property,
  and `δ²` being an iso.  -- blueprint.tex tn:cup-delta-gamma (b)
* `TateCohomology.inv` — the invariant map `Ĥ²(H, C) ≃+ ZMod (#H)`, the inverse
  of the degree-`0` iso `δ²`.  -- blueprint.tex tn:cup-delta-gamma (inv)

## Reuse

The two connecting maps `δ₁`, `δ₂` are `TateCohomology.δ` of the
`H`-restrictions (`TateCohomology.restrictedShortComplex_shortExact`) of
`eq:tn-ses1`, `eq:tn-ses2`.  The cup product is `groupCohomology.tateCup` (`cup:tate`),
the class-module notions are `TateCohomology.IsClassModule` /
`IsFundamentalClass`, and cohomological triviality is
`groupCohomology.CohomologicallyTrivial` with the two-degrees criterion
`groupCohomology.cohomologicallyTrivial_of_twoConsecutiveDegrees` (`triviality:two-degree`).
The morphisms `i = splittingIncl`, `φ = splittingφ`, `ε = splittingAug` and the
splitting module `C(γ) = SplittingModule C c` are consumed from
`SplittingModule.lean` — not re-derived here.

Proofs are deferred to the proof child `tate-nakayama-4-1-1`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TateCohomology groupCohomology
  TensorProduct

namespace TateCohomology

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance (Route-P idiom). The source carried a file-level `attribute [local instance]
-- Fintype.ofFinite`, which the port standard (rule 1) forbids; a named `local instance` is
-- `instanceReducible`, so the statements below stay defeq-interchangeable with the
-- `Fintype.ofFinite _` spelling (TechDebt.md §21; idiom of `CFT/Triviality/FreeResolution.lean`).
noncomputable local instance instFintypeOfFiniteTheorem (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {G : Type} [Group G] [Finite G] [DecidableEq G]
variable (C : Rep ℤ G) (c : cocycles₂ C)

/-! ## The augmentation ideal and the two short exact sequences -/

/-- The **augmentation ideal** `I_G = ker(ε : ℤ[G] → ℤ)` as a `Rep ℤ G`, realised
as the categorical kernel of `ε = splittingAug` in the abelian category
`Rep ℤ G`.  This is the middle term shared by `eq:tn-ses1` and `eq:tn-ses2`. -/
-- blueprint.tex tn:splitting-module (`eq:tn-ses1`/`eq:tn-ses2`, `I_G = ker ε`)
noncomputable abbrev splitAugIdeal : Rep ℤ G := kernel (splittingAug (G := G))

/-- **The short exact sequence `eq:tn-ses1`** `0 → I_G → ℤ[G] → ℤ → 0`: the
augmentation ideal, its inclusion `I_G ↪ ℤ[G]` (`kernel.ι`), and the augmentation
`ε = splittingAug`. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses1`)
@[implicit_reducible]
noncomputable def splittingSes1 : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (kernel.ι (splittingAug (G := G))) (splittingAug (G := G))
    (kernel.condition _)

omit [Finite G] in
/-- The composite `φ ≫ ε = 0`: `im φ = I_G ⊆ ker ε` (part of the exactness of the
four-term sequence `eq:tn-four-term` at `ℤ[G]`). -/
-- blueprint.tex tn:splitting-well-defined (`im φ = ker ε`)
theorem splittingφ_comp_splittingAug :
    splittingφ C c ≫ splittingAug (G := G) = 0 := by
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext ?_
  refine splitting_ext' C (fun x => ?_) (fun τ => ?_)
  · change (splittingAug (G := G)).hom ((splittingφ C c).hom (x, 0)) = (0 : ℤ)
    rw [splittingφ_hom_apply, splittingφMap_inl, map_zero]
  · change (splittingAug (G := G)).hom
        ((splittingφ C c).hom ((0 : C.V), Finsupp.single τ 1)) = (0 : ℤ)
    rw [splittingφ_hom_apply,
      show ((0 : C.V), Finsupp.single τ 1) = bElt C c τ.1 by
        rw [bElt, dite_eq_right τ.2],
      splittingφMap_bElt, splittingAug_hom_apply, MonoidAlgebra.coeff_sub, map_sub,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    simp

/-- The corestriction `φ : C(γ) ⟶ I_G` of `φ = splittingφ` onto the augmentation
ideal `I_G = ker ε`, the surjection of `eq:tn-ses2`. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses2`, `φ : C(γ) ↠ I_G`)
@[implicit_reducible]
noncomputable def splittingφToAug : SplittingModule C c ⟶ splitAugIdeal (G := G) :=
  kernel.lift (splittingAug (G := G)) (splittingφ C c) (splittingφ_comp_splittingAug C c)

omit [Finite G] in
/-- The composite `i ≫ φ = 0` (into `ℤ[G]`): `im i ⊆ ker φ` (exactness of
`eq:tn-four-term` at `C(γ)`).  Extracted from the four-term exactness
(`splittingModule_fourTerm_exact`, `tate-nakayama-7-3`), whose middle exactness
`Function.Exact (splittingIncl) (splittingφ)` gives `φ ∘ i = 0` as functions;
this avoids the `Module ℤ`/`AddCommGroup.toIntModule` diamond that blocks a naive
elementwise `Rep.hom_ext` on `↑C`. -/
-- blueprint.tex tn:splitting-well-defined (`im i = ker φ`)
theorem splittingIncl_comp_splittingφ :
    splittingIncl C c ≫ splittingφ C c = 0 := by
  have h := (splittingModule_fourTerm_exact C c).2.1.comp_eq_zero
  apply Rep.hom_ext
  rw [Rep.hom_comp, Rep.zero_hom]
  apply DFunLike.ext
  intro x
  simpa using congrFun h x

omit [Finite G] in
/-- The corestriction `φToAug` composed with the kernel inclusion recovers `φ`. -/
theorem splittingφToAug_comp_ι :
    splittingφToAug C c ≫ kernel.ι (splittingAug (G := G)) = splittingφ C c :=
  kernel.lift_ι _ _ _

omit [Finite G] in
/-- The composite `i ≫ φToAug = 0` (into `I_G`): `im i ⊆ ker φ` (exactness of
`eq:tn-four-term` at `C(γ)`). -/
-- blueprint.tex tn:splitting-well-defined (`im i = ker φ`)
theorem splittingIncl_comp_splittingφToAug :
    splittingIncl C c ≫ splittingφToAug C c = 0 := by
  -- Reduce along the mono `kernel.ι` to `i ≫ φ = 0`.
  refine (cancel_mono (kernel.ι (splittingAug (G := G)))).1 ?_
  rw [Category.assoc, splittingφToAug_comp_ι, splittingIncl_comp_splittingφ, zero_comp]

/-- **The short exact sequence `eq:tn-ses2`** `0 → C → C(γ) → I_G → 0`: the
inclusion `i = splittingIncl`, the splitting module `C(γ)`, and the corestricted
surjection `φ = splittingφToAug` onto `I_G`. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses2`)
@[implicit_reducible]
noncomputable def splittingSes2 : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (splittingIncl C c) (splittingφToAug C c)
    (splittingIncl_comp_splittingφToAug C c)

omit [Finite G] [DecidableEq G] in
/-- Short-exactness of `eq:tn-ses1` `0 → I_G → ℤ[G] → ℤ → 0`. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses1`, exact)
theorem splittingSes1_shortExact : (splittingSes1 (G := G)).ShortExact where
  exact := ShortComplex.kernelSequence_exact (splittingAug (G := G))
  mono_f := by dsimp [splittingSes1]; infer_instance
  epi_g := by
    rw [Rep.epi_iff_surjective]
    intro n
    refine ⟨MonoidAlgebra.single (1 : G) n, ?_⟩
    change (splittingAug (G := G)).hom (MonoidAlgebra.single (1 : G) n) = n
    rw [splittingAug_hom_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single,
      smul_eq_mul, mul_one]

omit [Finite G] in
/-- Middle exactness of the four-term sequence at `C(γ)` (`ker φ = im i`), as a
`ShortComplex.Exact` in `Rep ℤ G`; obtained from the function-level exactness
`splittingModule_fourTerm_exact` by reflecting across the faithful exact
forgetful functor to `ModuleCat ℤ`. -/
-- blueprint.tex tn:splitting-well-defined (`im i = ker φ`, exact at `C(γ)`)
theorem splittingFourMid_exact :
    (ShortComplex.mk (splittingIncl C c) (splittingφ C c)
      (splittingIncl_comp_splittingφ C c)).Exact := by
  apply groupCohomology.rep_exact_of_range_eq_ker
  ext b
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  exact ((splittingModule_fourTerm_exact C c).2.1 b).symm

omit [Finite G] in
/-- Exactness at `ℤ[G]` of the four-term sequence (`ker ε = im φ`), as a
`ShortComplex.Exact` in `Rep ℤ G`. -/
-- blueprint.tex tn:splitting-well-defined (`im φ = ker ε`, exact at `ℤ[G]`)
theorem splittingφAug_exact :
    (ShortComplex.mk (splittingφ C c) (splittingAug (G := G))
      (splittingφ_comp_splittingAug C c)).Exact := by
  apply groupCohomology.rep_exact_of_range_eq_ker
  ext b
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  exact ((splittingModule_fourTerm_exact C c).2.2.1 b).symm

omit [Finite G] in
/-- Short-exactness of `eq:tn-ses2` `0 → C → C(γ) → I_G → 0`. -/
-- blueprint.tex tn:splitting-well-defined (`eq:tn-ses2`, exact)
theorem splittingSes2_shortExact : (splittingSes2 C c).ShortExact where
  exact := by
    -- Compare `eq:tn-ses2 = mk i φToAug` with the four-term middle-exactness
    -- `mk i φ` via `τ₁ = τ₂ = id`, `τ₃ = ι : I_G ↪ ℤ[G]` (mono); exactness
    -- transfers by `exact_iff_of_epi_of_isIso_of_mono`.
    let φ : splittingSes2 C c ⟶
        ShortComplex.mk (splittingIncl C c) (splittingφ C c)
          (splittingIncl_comp_splittingφ C c) :=
      { τ₁ := 𝟙 _
        τ₂ := 𝟙 _
        τ₃ := kernel.ι (splittingAug (G := G))
        comm₁₂ := by simp [splittingSes2]
        comm₂₃ := by simp [splittingSes2, splittingφToAug_comp_ι] }
    have : IsIso φ.τ₁ := by change IsIso (𝟙 C); infer_instance
    have : IsIso φ.τ₂ := by change IsIso (𝟙 (SplittingModule C c)); infer_instance
    have : Mono φ.τ₃ := by change Mono (kernel.ι (splittingAug (G := G))); infer_instance
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (splittingFourMid_exact C c)
  mono_f := by
    rw [Rep.mono_iff_injective]
    exact (splittingModule_fourTerm_exact C c).1
  epi_g :=
    -- `φToAug` is epi because `φ ↠ I_G = ker ε` (four-term exactness at `ℤ[G]`);
    -- `φToAug = kernel.lift ε φ` is definitionally the lift of `mk φ ε`.
    (ShortComplex.exact_iff_epi_kernel_lift
      (ShortComplex.mk (splittingφ C c) (splittingAug (G := G))
        (splittingφ_comp_splittingAug C c))).1 (splittingφAug_exact C c)

/-! ## The iterated connecting map `δ²` -/

/-- **The iterated connecting map** `δ² : Ĥⁿ(H, ℤ) ⟶ Ĥⁿ⁺²(H, C)`
(`tn:splitting-module`), `δ² = δ₂ ∘ δ₁`, where

* `δ₁ = TateCohomology.δ` of the `H`-restriction of `eq:tn-ses1`
  (`Ĥⁿ(H, ℤ) → Ĥⁿ⁺¹(H, I_G)`), and
* `δ₂ = TateCohomology.δ` of the `H`-restriction of `eq:tn-ses2`
  (`Ĥⁿ⁺¹(H, I_G) → Ĥⁿ⁺²(H, C)`).

The shared middle object `I_G` (`splitAugIdeal`) is `eq:tn-ses1.X₁ = eq:tn-ses2.X₃`
definitionally, so the two connecting maps compose directly; the final `eqToHom`
absorbs the degree normalisation `(n + 1) + 1 = n + 2`. -/
-- blueprint.tex tn:splitting-module (`eq:tn-ses1`/`eq:tn-ses2`, `δ² = δ₂ ∘ δ₁`)
@[implicit_reducible]
noncomputable def splitDeltaSq (H : Subgroup G) [Finite ↥H] (n : ℤ) :
    tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) n ⟶
      tateCohomology (Rep.res H.subtype C) (n + 2) :=
  TateCohomology.δ ((Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G))) n ≫
    TateCohomology.δ ((Rep.shortExact_res H.subtype).2 (splittingSes2_shortExact C c)) (n + 1) ≫
    eqToHom (by congr 1; ring)

/-! ## The class of the representing cocycle -/

/-- The cohomology class `γ = [c] ∈ Ĥ²(G, C)` of the representing `2`-cocycle `c`,
via `groupCohomology.H2π` (`cocycles₂ C ↠ H²(G, C)`) and the Tate–group
comparison `Ĥ² ≅ H²` (`tateCohomologyIsoGroupCohomology`). -/
-- blueprint.tex tn:splitting-module (γ represented by c)
@[implicit_reducible]
noncomputable def tateClassOfCocycle : ↥(tateCohomology C 2) :=
  (tateCohomologyIsoGroupCohomology C 2).inv.hom ((groupCohomology.H2π C).hom c)

/-! ## The trivial pairing and part (a) of `tn:cup-delta-gamma` -/

/-- The **trivial pairing** `C ⊗ ℤ → C`, `x ⊗ m ↦ m • x` (`TensorProduct.rid`),
restricted to `H`.  Blueprint's "trivial pairing `ℤ × C → C`" in the ordering
`C`-first that makes `γ_H ∪ β` type-check (`γ_H ∈ Ĥ²(H, C)` the left factor,
`β ∈ Ĥⁿ(H, ℤ)` the right).  The underlying map is `TensorProduct.rid`
(`x ⊗ m ↦ m • x`); its `Rep`-morphism packaging runs into the same
`Module ℤ`/`AddCommGroup.toIntModule` diamond on the tensor carrier as
`splittingIncl` (see `tate-nakayama-3-1`), so the construction — the pinned
linear map and its equivariance — is deferred to the proof child. -/
-- blueprint.tex tn:cup-delta-gamma (a) (trivial pairing `ℤ × C → C`)
@[implicit_reducible]
noncomputable def trivRightPairingRes (H : Subgroup G) [Finite ↥H] :
    (Rep.res H.subtype C) ⊗ (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) ⟶
      (Rep.res H.subtype C) :=
  -- `Rep.res H.subtype (Rep.trivial ℤ G ℤ)` is the monoidal unit `𝟙_ (Rep ℤ ↥H)`
  -- (`Rep.trivial ℤ ↥H ℤ`), so the trivial pairing `x ⊗ m ↦ m • x` is exactly the
  -- right unitor `ρ_` (underlying `TensorProduct.rid`).
  (ρ_ (Rep.res H.subtype C)).hom

/-! ## The augmentation `1`-cocycle `σ ↦ σ − 1 ∈ I_G` (degree-0 seam base case) -/

omit [Finite G] [DecidableEq G] in
/-- `single g 1 − single 1 1 ∈ ℤ[G]` lies in the image of the inclusion
`I_G ↪ ℤ[G]` (`= splittingSes1.f = kernel.ι ε`), since it has augmentation
`ε(σ − 1) = 1 − 1 = 0` (exactness of `eq:tn-ses1` at `ℤ[G]`). -/
lemma augElt_mem_range (g : G) :
    (MonoidAlgebra.single g 1 - MonoidAlgebra.single (1 : G) 1) ∈
      Set.range ⇑(splittingSes1 (G := G)).f.hom :=
  (shortExact_function_exact (splittingSes1_shortExact (G := G)) _).mp <| by
    change (splittingAug (G := G)).hom
      (MonoidAlgebra.single g 1 - MonoidAlgebra.single (1 : G) 1) = 0
    rw [map_sub, splittingAug_hom_apply, splittingAug_hom_apply, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single]
    simp

/-- The augmentation-ideal element `σ·1 − 1 = single σ 1 − single 1 1 ∈ I_G = ker ε`,
as a carrier element of `splitAugIdeal = ker ε`.  It is the (chosen) preimage of
`single σ 1 − single 1 1 ∈ ℤ[G]` under the mono `kernel.ι ε = splittingSes1.f`
(exactness supplies the preimage; the inclusion is injective so it is unique). -/
-- blueprint.tex tn:cup-delta-gamma (a) (`σ ↦ σ − 1 ∈ I_G`)
noncomputable def augElt (g : G) : ↥(splitAugIdeal (G := G)) :=
  Classical.choose (augElt_mem_range g)

omit [Finite G] [DecidableEq G] in
/-- The inclusion `kernel.ι : I_G ↪ ℤ[G]` sends `augElt g` to `single g 1 − single 1 1`. -/
lemma augElt_ι (g : G) :
    (kernel.ι (splittingAug (G := G))).hom (augElt g)
      = MonoidAlgebra.single g 1 - MonoidAlgebra.single (1 : G) 1 :=
  Classical.choose_spec (augElt_mem_range g)

omit [Finite G] [DecidableEq G] in
/-- The image of `augElt g` under the augmentation `ℤ[G]`-action `σ·(−)`:
`σ·(single g 1 − single 1 1) = single (σg) 1 − single σ 1`. -/
lemma leftRegular_ρ_augElt_ι (σ g : G) :
    (Rep.leftRegular ℤ G).ρ σ
        ((kernel.ι (splittingAug (G := G))).hom (augElt g))
      = MonoidAlgebra.single (σ * g) 1 - MonoidAlgebra.single σ 1 := by
  rw [augElt_ι, map_sub,
    show (Rep.leftRegular ℤ G).ρ σ = Representation.ofMulAction ℤ G G σ from rfl,
    Representation.ofMulAction_single, Representation.ofMulAction_single]
  simp [smul_eq_mul]

/-- The **augmentation `1`-cochain** `σ ↦ σ − 1 ∈ I_G` on the subgroup `H`
(depending only on `σ 0`), as an inhomogeneous `1`-cochain valued in
`Rep.res H.subtype I_G`. -/
-- blueprint.tex tn:cup-delta-gamma (a) (`σ ↦ σ − 1 ∈ I_G`, restricted to `H`)
@[implicit_reducible]
noncomputable def augRestrictedCocycle (H : Subgroup G) [Finite ↥H] :
    (Fin 1 → ↥H) → ↥(Rep.res H.subtype (splitAugIdeal (G := G))) :=
  fun σ => augElt ((σ 0 : ↥H) : G)

omit [Finite G] [DecidableEq G] in
/-- **`σ ↦ σ − 1` is an inhomogeneous `1`-cocycle** in `Rep.res H.subtype I_G`.
Proof: the inclusion `kernel.ι : I_G ↪ ℤ[G]` is an injective `H`-map, so it
suffices to check `∂(ι ∘ (σ↦σ−1)) = 0` in `ℤ[G]`; there
`ι ∘ (σ↦σ−1) = (σ ↦ single σ 1 − single 1 1)` is the coboundary `∂⁰(single 1 1)`,
so its coboundary vanishes.  Concretely `(∂x)(σ,τ) = σ·(τ−1) − (στ−1) + (σ−1) = 0`. -/
-- blueprint.tex tn:cup-delta-gamma (a) (`σ ↦ σ − 1` is a 1-cocycle)
theorem augRestrictedCocycle_mem (H : Subgroup G) [Finite ↥H] :
    inhomogeneousCochains.d (Rep.res H.subtype (splitAugIdeal (G := G))) 1
        (augRestrictedCocycle H) = 0 := by
  -- The mono `ι = kernel.ι ε` is injective, and after pushing `ι` through the
  -- degree-1 differential the identity `ι ∘ (σ↦σ−1) = (σ ↦ single σ 1 − single 1 1)`
  -- reduces the goal to `∂(σ,τ) = σ·(τ−1) − (στ−1) + (σ−1) = 0` in `ℤ[G]`.
  -- The `SMul ℤ` diamond on the kernel carrier is sidestepped by applying `map_smul`
  -- (`ι` as a `ℤ`-linear map), which moves the sign coefficients `(-1)^ⁱ` onto the
  -- `leftRegular` carrier `(G →₀ ℤ)` where `abel` closes the computation.
  funext g
  rw [Pi.zero_apply]
  have hinj : Function.Injective (kernel.ι (splittingAug (G := G))).hom := by
    rw [← Rep.mono_iff_injective]; infer_instance
  apply hinj
  rw [map_zero, inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two]
  simp only [augRestrictedCocycle,
    Fin.contractNth_apply_of_eq (0 : Fin 2) (· * ·) g (0 : Fin 1) rfl,
    Fin.contractNth_apply_of_lt (1 : Fin 2) (· * ·) g (0 : Fin 1) (by decide),
    Fin.val_zero, Fin.val_one, zero_add, pow_one, Nat.reduceAdd, MonoidHom.comp_apply,
    map_add, map_smul]
  rw [Rep.hom_comm_apply, leftRegular_ρ_augElt_ι, augElt_ι, augElt_ι]
  simp only [Subgroup.coe_subtype]
  push_cast
  abel

/-- **Degree-0 seam for `TateCohomology.δ` on explicit representatives.**  For a short exact
sequence `S` of `Rep ℤ K` (`K` finite), an invariant `z1 ∈ S.X₃ᴷ`, a lift `y ∈ S.X₂` of `z1`
along `S.g` and a `1`-cochain `x : K → S.X₁` with `S.f ∘ x = ∂⁰y`, the Tate connecting map
`TateCohomology.δ hS 0 : Ĥ⁰(K, S.X₃) ⟶ Ĥ¹(K, S.X₁)` sends `z̄1` to the class of the
inhomogeneous `1`-cocycle `u = (σ ↦ x (σ 0))`.  This is the degree-`0` counterpart of
`groupCohomology.tateδ_tateCocycleClass` (which needs `q ≥ 1`): Mathlib's `groupCohomology.δ₀_apply`
transported through the seam interface `TateCohomology.cokernelπ_comp_tateδ_zero`. -/
-- blueprint.tex foundations:tate-les (deg 0→1 seam, explicit representatives)
private theorem tateδ_zero_tateH0Class {K : Type} [Group K] [Finite K]
    {S : ShortComplex (Rep ℤ K)} (hS : S.ShortExact) (z1 : S.X₃.ρ.invariants)
    (y : S.X₂) (hy : S.g.hom y = (z1 : S.X₃))
    (x : K → S.X₁) (hx : ⇑S.f.hom ∘ x = groupCohomology.d₀₁ S.X₂ y)
    (u : (Fin 1 → K) → S.X₁) (hu : inhomogeneousCochains.d S.X₁ 1 u = 0)
    (hux : ∀ σ, u σ = x (σ 0)) :
    (TateCohomology.δ hS 0).hom (groupCohomology.tateH0Class S.X₃ z1)
      = groupCohomology.tateCocycleClass S.X₁ 1 u hu := by
  -- Length (~45 lines): necessary.  Three bookkeeping steps, each a single Mathlib/Foundations
  -- lemma application: Mathlib's `δ₀_apply` in `H1π` form re-read as `π ∘ cocyclesMk`
  -- (`key`), the seam `cokernelπ_comp_tateδ_zero` evaluated at `z̄1` (`happ`), and injectivity
  -- of the comparison iso.  No further general lemma to extract; not circular.
  -- Mathlib's ordinary degree-0 connecting map on `z̄1`.
  have hδ := groupCohomology.δ₀_apply hS z1 y hy x hx
  -- The chosen `1`-cochain `x`, read through `cochainsIso₁`, is `u`.
  have hfun : (cochainsIso₁ S.X₁).inv
      (⟨x, groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁ hS hx⟩ :
        groupCohomology.cocycles₁ S.X₁) = u := by
    funext σ
    exact (hux σ).symm
  -- Ordinary degree-0 statement `δ₀(z̄1) = [u]`, in `cocyclesMk`/`π` form.
  have key : (groupCohomology.δ hS 0 1 rfl).hom
        ((groupCohomology.H0Iso S.X₃).inv.hom z1)
      = (groupCohomology.π S.X₁ 1).hom (groupCohomology.cocyclesMk u hu) := by
    have hδ' : (groupCohomology.δ hS 0 1 rfl).hom
          ((groupCohomology.H0Iso S.X₃).inv.hom z1)
        = (groupCohomology.H1π S.X₁)
            ⟨x, groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁ hS hx⟩ := hδ
    rw [hδ',
      show groupCohomology.H1π S.X₁
          = (groupCohomology.isoCocycles₁ S.X₁).inv ≫ groupCohomology.π S.X₁ 1 from rfl,
      ModuleCat.comp_apply]
    congr 1
    rw [← groupCohomology.cocyclesMk₁_eq S.X₁
      (⟨x, groupCohomology.mem_cocycles₁_of_comp_eq_d₀₁ hS hx⟩ :
        groupCohomology.cocycles₁ S.X₁)]
    have hi : Function.Injective ⇑(groupCohomology.iCocycles S.X₁ 1) :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    apply hi
    rw [groupCohomology.iCocycles_mk, groupCohomology.iCocycles_mk]
    exact hfun
  -- Seam interface: transport `TateCohomology.δ` at degree 0 to the ordinary `δ₀`.
  have seam := TateCohomology.cokernelπ_comp_tateδ_zero hS
  have happ := congrArg
    (fun m => m.hom ((groupCohomology.H0Iso S.X₃).inv.hom z1)) seam
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  -- `tateH0Class` in explicit cokernel-representative form.
  have hclass : groupCohomology.tateH0Class S.X₃ z1
      = (TateCohomology.tateCohomologyIsoNormQuotient S.X₃).inv.hom
          ((cokernel.π (tateH0Norm S.X₃)).hom
            ((groupCohomology.H0Iso S.X₃).inv.hom z1)) := by
    simp only [groupCohomology.tateH0Class, TateCohomology.tateH0ToTateZero,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Fold the seam equation into `iso.hom (TateCohomology.δ (z̄1)) = [u]`.
  rw [← hclass, key] at happ
  -- Conclude via injectivity (monomorphism) of the comparison iso.
  have hinj : Function.Injective
      ⇑(TateCohomology.tateCohomologyIsoGroupCohomology S.X₁ 1).hom.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hinj
  rw [show groupCohomology.tateCocycleClass S.X₁ 1 u hu
        = (TateCohomology.tateCohomologyIsoGroupCohomology S.X₁ 1).inv.hom
            ((groupCohomology.π S.X₁ 1).hom (groupCohomology.cocyclesMk u hu)) from rfl,
    ModuleCat.hom_inv_apply]
  exact happ

omit [DecidableEq G] in
/-- **`tn:cup-delta-gamma` (a), degree-0 seam base case for `δ₁`.**  The Tate
connecting map `δ₁ = TateCohomology.δ (eq:tn-ses1)|_H : Ĥ⁰(H, ℤ) ⟶ Ĥ¹(H, I_G)` at degree `0`
sends the generator `1̄ ∈ Ĥ⁰(H, ℤ) = ℤ/#Hℤ` (`tateH0Class` of the invariant
`1 ∈ ℤ`) to the class of the inhomogeneous `1`-cocycle `σ ↦ σ − 1 ∈ I_G`
(`augRestrictedCocycle`).

Blueprint (`tn:cup-delta-gamma` (a), blueprint.tex ~L3835): the `0`-cocycle
`1 ∈ Z⁰(H, ℤ)` lifts to `1 ∈ ℤ[G]` in `C⁰(H, ℤ[G])`, and `δ₁(1̄)` is represented by
`(ℂ1)(σ) = σ·1 − 1 = σ − 1 ∈ I_G`.  This is the degree-0 half of
`tate-nakayama-4-1-2-2-2` (`δ₁(1̄) = [σ ↦ σ-1]`). -/
-- blueprint.tex tn:cup-delta-gamma (a) (degree-0 seam `δ₁(1̄) = [σ↦σ-1]`)
theorem splitDelta1_one_eq_augCocycle_class (H : Subgroup G) [Finite ↥H] :
    (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G))) 0).hom
      (groupCohomology.tateH0Class (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
        ⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩)
    = groupCohomology.tateCocycleClass (Rep.res H.subtype (splitAugIdeal (G := G))) 1
        (augRestrictedCocycle H) (augRestrictedCocycle_mem H) := by
  -- Short (the generic degree-0 bookkeeping is `tateδ_zero_tateH0Class`): only the
  -- instance-specific lift `1̄ ↦ single 1 1` and `σ ↦ σ − 1` remain.
  -- Notation for the `H`-restricted SES `eq:tn-ses1` `0 → I_G → ℤ[G] → ℤ → 0`.
  have hS : (restrictedShortComplex (splittingSes1 (G := G)) H).ShortExact :=
    (Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G))
  set S := restrictedShortComplex (splittingSes1 (G := G)) H with hSdef
  set z1 : S.X₃.ρ.invariants :=
    ⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩ with hz1def
  -- Lift `1̄` to `y = single 1 1 ∈ ℤ[G]` and the `1`-cochain `x = (s ↦ augElt s)`.
  set y : S.X₂ := MonoidAlgebra.single (1 : G) (1 : ℤ) with hydef
  set x : (↥H) → S.X₁ := fun s => augElt ((s : ↥H) : G) with hxdef
  have hy : S.g.hom y = (z1 : S.X₃) := by
    change (splittingAug (G := G)).hom (MonoidAlgebra.single (1 : G) (1 : ℤ)) = (1 : ℤ)
    rw [splittingAug_hom_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
    simp
  have hx : ⇑S.f.hom ∘ x = groupCohomology.d₀₁ S.X₂ y := by
    funext s
    change (kernel.ι (splittingAug (G := G))).hom (augElt ((s : ↥H) : G))
        = (Rep.leftRegular ℤ G).ρ ((s : ↥H) : G) (MonoidAlgebra.single (1 : G) (1 : ℤ))
          - MonoidAlgebra.single (1 : G) (1 : ℤ)
    rw [augElt_ι,
      show (Rep.leftRegular ℤ G).ρ ((s : ↥H) : G)
          = Representation.ofMulAction ℤ G G ((s : ↥H) : G) from rfl,
      Representation.ofMulAction_single]
    simp
  -- The generic degree-0 seam computation, with `u = augRestrictedCocycle`.
  exact tateδ_zero_tateH0Class hS z1 y hy x hx _ (augRestrictedCocycle_mem H)
    (fun _ => rfl)

omit [Finite G] in
/-- **Cochain-level lift of `b_σ` along `φ`.**  The corestricted surjection
`φ = splittingφToAug : C(γ) ↠ I_G` sends the basis element `b_σ ∈ C(γ)` to the
augmentation-ideal element `σ − 1 ∈ I_G` (`augElt σ`).  This is the assertion that
the `1`-cochain `σ ↦ b_σ` is a lift of `σ ↦ σ − 1` along `φ`. -/
-- blueprint.tex tn:splitting-splits-gamma (`φ(b_σ) = σ − 1`)
lemma splittingφToAug_bElt (τ : G) :
    (splittingφToAug C c).hom (bElt C c τ) = augElt (G := G) τ := by
  have hmono : Function.Injective ⇑(kernel.ι (splittingAug (G := G))).hom :=
    (Rep.mono_iff_injective _).1 inferInstance
  apply hmono
  have key : (kernel.ι (splittingAug (G := G))).hom ((splittingφToAug C c).hom (bElt C c τ))
      = (splittingφ C c).hom (bElt C c τ) := by
    rw [← ConcreteCategory.comp_apply, splittingφToAug_comp_ι]
  rw [key, splittingφ_hom_apply, splittingφMap_bElt, augElt_ι]

/-- The **G-level augmentation `1`-cochain** `σ ↦ σ − 1 ∈ I_G` (depending only on
`σ 0`), as an inhomogeneous `1`-cochain valued in `splitAugIdeal = I_G`.  This is
the full-group (unrestricted) analogue of `augRestrictedCocycle`. -/
-- blueprint.tex tn:cup-delta-gamma (a) (`σ ↦ σ − 1 ∈ I_G`, full group `G`)
@[implicit_reducible]
noncomputable def augCocycle :
    (Fin 1 → G) → ↥(splitAugIdeal (G := G)) :=
  fun σ => augElt (σ 0)

omit [Finite G] [DecidableEq G] in
/-- **`σ ↦ σ − 1` is an inhomogeneous `1`-cocycle** in `I_G` (full group `G`).
Same proof as `augRestrictedCocycle_mem`: push the injective `H`-map
`kernel.ι : I_G ↪ ℤ[G]` through the degree-1 differential; there
`ι ∘ (σ↦σ−1) = (σ ↦ single σ 1 − single 1 1) = ∂⁰(single 1 1)` is a coboundary,
so `(∂x)(σ,τ) = σ·(τ−1) − (στ−1) + (σ−1) = 0`. -/
-- blueprint.tex tn:cup-delta-gamma (a) (`σ ↦ σ − 1` is a 1-cocycle, full group)
theorem augCocycle_mem :
    inhomogeneousCochains.d (splitAugIdeal (G := G)) 1 augCocycle = 0 := by
  funext g
  rw [Pi.zero_apply]
  have hinj : Function.Injective (kernel.ι (splittingAug (G := G))).hom := by
    rw [← Rep.mono_iff_injective]; infer_instance
  apply hinj
  rw [map_zero, inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two]
  simp only [augCocycle,
    Fin.contractNth_apply_of_eq (0 : Fin 2) (· * ·) g (0 : Fin 1) rfl,
    Fin.contractNth_apply_of_lt (1 : Fin 2) (· * ·) g (0 : Fin 1) (by decide),
    Fin.val_zero, Fin.val_one, zero_add, pow_one, Nat.reduceAdd,
    map_add, map_smul]
  rw [Rep.hom_comm_apply, leftRegular_ρ_augElt_ι, augElt_ι, augElt_ι]
  push_cast
  abel

omit [DecidableEq G] in
/-- **`tn:cup-delta-gamma` (a), G-level degree-0 seam base case for `δ₁`.**  The
full-group (NOT `H`-restricted) Tate connecting map
`δ₁ = TateCohomology.δ (eq:tn-ses1) 0 : Ĥ⁰(G, ℤ) ⟶ Ĥ¹(G, I_G)` of the untensored SES
`eq:tn-ses1` (`0 → I_G → ℤ[G] → ℤ → 0`, `splittingSes1`) sends the degree-`0`
generator `1̄ ∈ Ĥ⁰(G, ℤ) = ℤ/#Gℤ` (`tateH0Class` of the invariant `1 ∈ ℤ`) to
the class of the inhomogeneous `1`-cocycle `σ ↦ σ − 1 ∈ I_G` (`augCocycle`) —
equivalently the class whose lift along the middle term `ℤ[G]` is `σ ↦ b_σ`.

This is the full-group analogue of the `H`-restricted
`splitDelta1_one_eq_augCocycle_class`; the proof is the same degree-0 seam
computation applied to `splittingSes1` directly. -/
-- blueprint.tex tn:cup-delta-gamma (a) (G-level degree-0 seam `δ₁(1̄) = [σ↦σ-1]`)
theorem splitDelta1_one_eq_augCocycle_class_top :
    (TateCohomology.δ (splittingSes1_shortExact (G := G)) 0).hom
      (groupCohomology.tateH0Class (Rep.trivial ℤ G ℤ)
        ⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩)
    = groupCohomology.tateCocycleClass (splitAugIdeal (G := G)) 1
        augCocycle augCocycle_mem := by
  -- Short (the generic degree-0 bookkeeping is `tateδ_zero_tateH0Class`): only the
  -- instance-specific lift `1̄ ↦ single 1 1` and `σ ↦ σ − 1` remain.
  -- Notation for the untensored SES `eq:tn-ses1` `0 → I_G → ℤ[G] → ℤ → 0`.
  have hS : (splittingSes1 (G := G)).ShortExact := splittingSes1_shortExact
  set S := splittingSes1 (G := G) with hSdef
  set z1 : S.X₃.ρ.invariants :=
    ⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩ with hz1def
  -- Lift `1̄` to `y = single 1 1 ∈ ℤ[G]` and the `1`-cochain `x = (s ↦ augElt s)`.
  set y : S.X₂ := MonoidAlgebra.single (1 : G) (1 : ℤ) with hydef
  set x : G → S.X₁ := fun s => augElt s with hxdef
  have hy : S.g.hom y = (z1 : S.X₃) := by
    change (splittingAug (G := G)).hom (MonoidAlgebra.single (1 : G) (1 : ℤ)) = (1 : ℤ)
    rw [splittingAug_hom_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
    simp
  have hx : ⇑S.f.hom ∘ x = groupCohomology.d₀₁ S.X₂ y := by
    funext s
    change (kernel.ι (splittingAug (G := G))).hom (augElt s)
        = (Rep.leftRegular ℤ G).ρ s (MonoidAlgebra.single (1 : G) (1 : ℤ))
          - MonoidAlgebra.single (1 : G) (1 : ℤ)
    rw [augElt_ι,
      show (Rep.leftRegular ℤ G).ρ s
          = Representation.ofMulAction ℤ G G s from rfl,
      Representation.ofMulAction_single]
    simp
  -- The generic degree-0 seam computation, with `u = augCocycle`.
  exact tateδ_zero_tateH0Class hS z1 y hy x hx _ augCocycle_mem (fun _ => rfl)

/-- **`tn:cup-delta-gamma` (a), base case `n = 0`.**  The iterated connecting map
`δ² : Ĥ⁰(H, ℤ) ⟶ Ĥ²(H, C)` sends the generator `1̄ ∈ Ĥ⁰(H, ℤ) = ℤ/#Hℤ`
(`tateH0Class` of the invariant `1 ∈ ℤ`) to the restricted fundamental class
`γ_H = res^G_H γ` (`(tateRes C H 2).hom (tateClassOfCocycle C c)`).

Blueprint proof (`tn:cup-delta-gamma` (a), blueprint.tex ~L3820, and
`tn:splitting-splits-gamma`): `δ₁` sends `1̄` to the class of the `1`-cocycle
`σ ↦ σ - 1 ∈ I_G`, whose lift along `φ` is `σ ↦ b_σ`; then `δ₂δ₁(1̄)` is
represented by `(∂b)(σ,τ) = σ·b_τ − b_{στ} + b_σ = c(σ,τ)`, i.e. `γ_H` — the
coboundary computation packaged in `splittingModule_splits_gamma`
(`SplittingModule.lean`). -/
-- blueprint.tex tn:cup-delta-gamma (a) (base case n = 0), tn:splitting-splits-gamma
theorem splitDeltaSq_one_eq_tateRes_class (H : Subgroup G) [Finite ↥H] :
    (splitDeltaSq C c H 0).hom
        (groupCohomology.tateH0Class (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
          ⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩)
      = (tateRes C H 2).hom (tateClassOfCocycle C c) := by
  -- Length (~80 lines): necessary.  It is the explicit cochain computation of `δ₂` on the lifted
  -- cocycle (`b_σ`, the snake formula `tateδ_tateCocycleClass`, which is the extracted general
  -- lemma) plus the identification of `res γ` as a cocycle class; each `have` is one
  -- blueprint step.
  -- No construction is wrong (the wrappers it unfolds are tagged); not circular.
  classical
  -- The `H`-restriction of `eq:tn-ses2` `0 → C → C(γ) → I_G → 0`.
  have hS2 : (restrictedShortComplex (splittingSes2 C c) H).ShortExact :=
    (Rep.shortExact_res H.subtype).2 (splittingSes2_shortExact C c)
  -- Inhomogeneous `2`-cochain representing the cocycle `c`.
  set b2 : (Fin 2 → G) → C := (cochainsIso₂ C).inv (c : cocycles₂ C) with hb2def
  have hb2d : inhomogeneousCochains.d C 2 b2 = 0 := by
    rw [hb2def, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← inhomogeneousCochains.d_def,
      eq_d₂₃_comp_inv, ModuleCat.hom_comp, LinearMap.comp_apply, cocycles₂.d₂₃_apply c, map_zero]
  have hb2val : ∀ h : Fin 2 → G, b2 h = (c : cocycles₂ C).1 (h 0, h 1) := by
    intro h; rw [hb2def]; rfl
  -- The lifted `1`-cochain `u(σ) = b_σ` and the target `2`-cochain `x = res of c`.
  set S := restrictedShortComplex (splittingSes2 C c) H with hSdef
  set u : (Fin 1 → ↑H) → S.X₂ := fun σ => bElt C c ((σ 0 : ↑H) : G) with hudef
  set x : (Fin 2 → ↑H) → S.X₁ :=
    groupCohomology.pull H.subtype (𝟙 (Rep.res H.subtype C)) 2 b2 with hxdef
  have hxc : (inhomogeneousCochains.d S.X₁ 2).hom x = 0 :=
    groupCohomology.d_pull_eq_zero H.subtype (𝟙 _) 2 b2 hb2d
  have hxval : ∀ g : Fin 2 → ↑H, x g = (c : cocycles₂ C).1 ((g 0 : G), (g 1 : G)) := by
    intro g
    have h1 : x g = b2 (fun i => ((g i : ↥H) : G)) := by rw [hxdef, groupCohomology.pull_apply]; rfl
    rw [h1, hb2val]
  -- `φ` lifts `σ ↦ σ − 1` to `σ ↦ b_σ`.
  have hu : (groupCohomology.cochainsMap (MonoidHom.id ↑H) S.g).f 1 u
      = augRestrictedCocycle H := by
    funext σ
    change ((groupCohomology.cochainsMap (MonoidHom.id ↑H) S.g).f 1).hom u σ = _
    rw [cochainsMap_id_f_hom_eq_compLeft]
    change (S.g).hom (u σ) = augRestrictedCocycle H σ
    rw [hudef]
    exact splittingφToAug_bElt C c _
  -- `(∂u)(σ,τ) = σ·b_τ − b_{στ} + b_σ = c(σ,τ)`, i.e. `S.f ∘ x = ∂u`.
  have hx : S.f.hom ∘ x = (groupCohomology.inhomogeneousCochains S.X₂).d 1 2 u := by
    funext g
    change (S.f).hom (x g) = ((inhomogeneousCochains S.X₂).d 1 2).hom u g
    rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two]
    simp only [hudef,
      Fin.contractNth_apply_of_eq (0 : Fin 2) (· * ·) g (0 : Fin 1) rfl,
      Fin.contractNth_apply_of_lt (1 : Fin 2) (· * ·) g (0 : Fin 1) (by decide),
      Fin.val_zero, Fin.val_one, zero_add, pow_one, Nat.reduceAdd,
      Fin.succ_zero_eq_one, Fin.castSucc_zero]
    have hρ : (S.X₂.ρ (g 0)) (bElt C c ((g 1 : ↥H) : G))
        = splittingRhoMap C c ((g 0 : ↥H) : G) (bElt C c ((g 1 : ↥H) : G)) := rfl
    have hLHS : (S.f).hom (x g) = ((x g, 0) : SplittingCarrier C) := by
      change (splittingIncl C c).hom (x g) = _
      rw [splittingIncl_hom_apply]
    rw [hρ, hLHS, splittingRhoMap_bElt, hxval, Subgroup.coe_mul]
    simp only [neg_smul, neg_one_sq]
    abel
  -- Compute `δ₂([σ↦σ-1])` on the cocycle representative `x`.
  have hδ2 := groupCohomology.tateδ_tateCocycleClass hS2 1 (augRestrictedCocycle H)
    (augRestrictedCocycle_mem H) u hu x hx hxc
  -- Compute the RHS as the same `tateCocycleClass`.
  have hRHS : (tateRes C H 2).hom (tateClassOfCocycle C c)
      = groupCohomology.tateCocycleClass (Rep.res H.subtype C) 2 x hxc := by
    have hcomp := TateCohomology.tateRes_comp_iso_hom C H 2
    have happ := congrArg (fun m => m.hom (tateClassOfCocycle C c)) hcomp
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Nat.cast_ofNat] at happ
    have hg : (TateCohomology.tateCohomologyIsoGroupCohomology C 2).hom.hom
          (tateClassOfCocycle C c)
        = (groupCohomology.H2π C).hom c := by
      rw [tateClassOfCocycle, ModuleCat.hom_inv_apply]
    have hH2c : (groupCohomology.H2π C).hom c
        = (groupCohomology.π C 2).hom (cocyclesMk b2 hb2d) := by
      rw [show (groupCohomology.H2π C)
            = (isoCocycles₂ C).inv ≫ groupCohomology.π C 2 from rfl,
        ModuleCat.hom_comp, LinearMap.comp_apply]
      congr 1
      rw [← cocyclesMk₂_eq]
    rw [hg, hH2c, groupCohomology.res_π C H 2 b2 hb2d] at happ
    rw [groupCohomology.tateCocycleClass, ← happ, ModuleCat.inv_hom_apply]
  -- Assemble `δ² = δ₂ ∘ δ₁`.
  have hδ1 := splitDelta1_one_eq_augCocycle_class (H := H)
  have single : ∀ {M N : ModuleCat ℤ} (h : M = N) (z : M) (w : N), HEq z w →
      (eqToHom h).hom z = w := by
    intro M N h z w hzw; subst h; simpa using eq_of_heq hzw
  rw [splitDeltaSq, hRHS]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- `hδ2` is stated at degree `1` on `S.X₃`; the goal carries `0 + 1` on
  -- `Rep.res H.subtype splitAugIdeal` (defeq through Mathlib's `ShortComplex.map` and
  -- `Int.add`, not syntactic): plain `rw [hδ2]` fails.  Kept, annotated `upstream`
  -- (`…::erw=::splitDeltaSq_one_eq_tateRes_class`, task port-debt-tatenakayama-theorem-1).
  rw [hδ1]; erw [hδ2]
  exact single _ _ _ (by rfl)

/-- **`tn:splitting-splits-gamma`, cochain-level `δ₂` description.**  The second
connecting map `δ₂ = TateCohomology.δ (eq:tn-ses2) 1 : Ĥ¹(G, I_G) ⟶ Ĥ²(G, C)` of the
untensored SES `eq:tn-ses2` (`0 → C → C(γ) → I_G → 0`, `splittingSes2`) sends the
class of the `1`-cocycle `σ ↦ σ − 1 ∈ I_G` (`augElt`) — whose lift along
`φ = splittingφToAug` is the `1`-cochain `σ ↦ b_σ` — to the fundamental class
`γ = [c] = tateClassOfCocycle C c ∈ Ĥ²(G, C)`.

Proof: `δ₂` on `[σ ↦ σ − 1]` is computed by the snake-lemma cochain formula
(`tateδ_tateCocycleClass`): lift `σ ↦ σ − 1` to `σ ↦ b_σ` along `φ`
(`splittingφToAug_bElt`), apply the group-cohomology differential
`(∂b)(σ,τ) = σ·b_τ − b_{στ} + b_σ` and descend it into `C`; the defining rule of
`C(γ)` collapses this to `c(σ,τ)` (`splittingRhoMap_bElt`, the coboundary
computation packaged in `splittingModule_splits_gamma`).  The resulting
`2`-cocycle `c` represents `γ = tateClassOfCocycle C c`
(`cocyclesMk₂_eq`/`H2π`). -/
-- blueprint.tex tn:splitting-splits-gamma (δ₂([σ ↦ b_σ]) = γ, eq:tn-ses2)
theorem splitDelta2_augClass_eq_class
    (hy : inhomogeneousCochains.d (splitAugIdeal (G := G)) 1
        (fun σ : Fin 1 → G => augElt (G := G) (σ 0)) = 0) :
    (TateCohomology.δ (splittingSes2_shortExact C c) 1).hom
        (groupCohomology.tateCocycleClass (splitAugIdeal (G := G)) 1
          (fun σ : Fin 1 → G => augElt (G := G) (σ 0)) hy)
      = (eqToHom (congrArg (tateCohomology C)
          (by norm_num : (2 : ℤ) = (1 : ℤ) + 1))).hom (tateClassOfCocycle C c) := by
  -- Length (~50 lines): necessary; the unrestricted analogue of the `δ₂` step of
  -- `splitDeltaSq_one_eq_tateRes_class` (same snake formula `tateδ_tateCocycleClass`), with the
  -- `H2π`/`cochainsIso₂` bookkeeping that identifies the class `γ`.  Not circular.
  -- The 1-cocycle `y = (σ ↦ σ − 1)`, its lift `u = (σ ↦ b_σ)`, and the descended
  -- 2-cochain `x = c`.
  set y : (Fin 1 → G) → (splittingSes2 C c).X₃ := fun σ => augElt (G := G) (σ 0) with hydef
  set u : (Fin 1 → G) → (splittingSes2 C c).X₂ := fun σ => bElt C c (σ 0) with hudef
  set x : (Fin 2 → G) → (splittingSes2 C c).X₁ :=
    fun σ => (c : cocycles₂ C).1 (σ 0, σ 1) with hxdef
  -- `u` is a lift of `y` along `φ = S.g`.
  have hu : (groupCohomology.cochainsMap (MonoidHom.id G) (splittingSes2 C c).g).f 1 u = y := by
    funext σ
    change (splittingφToAug C c).hom (bElt C c (σ 0)) = augElt (G := G) (σ 0)
    exact splittingφToAug_bElt C c (σ 0)
  -- `x = c` is `(cochainsIso₂ C).inv` of `c`, hence a `2`-cocycle.
  have hxc : inhomogeneousCochains.d C 2 x = 0 := by
    change inhomogeneousCochains.d C 2 ((cochainsIso₂ C).inv.hom (c : cocycles₂ C).1) = 0
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← inhomogeneousCochains.d_def,
      eq_d₂₃_comp_inv, ModuleCat.hom_comp, LinearMap.comp_apply,
      show (d₂₃ C).hom (c : cocycles₂ C).1 = 0 from cocycles₂.d₂₃_apply c, map_zero]
  -- `i ∘ x = ∂u` : the coboundary of `σ ↦ b_σ` descends to `c`.
  have hx : (splittingSes2 C c).f.hom ∘ x =
      (groupCohomology.inhomogeneousCochains (splittingSes2 C c).X₂).d 1 2 u := by
    funext σ
    change (splittingIncl C c).hom ((c : cocycles₂ C).1 (σ 0, σ 1))
        = (groupCohomology.inhomogeneousCochains (SplittingModule C c)).d 1 2 u σ
    have hubridge : u = (cochainsIso₁ (SplittingModule C c)).inv.hom
        (fun g : G => bElt C c g) := rfl
    rw [splittingIncl_hom_apply, hubridge, eq_d₁₂_comp_inv_apply]
    change (((c : cocycles₂ C).1 (σ 0, σ 1)), (0 : {σ : G // σ ≠ 1} →₀ ℤ))
        = (d₁₂ (SplittingModule C c)).hom (fun g : G => bElt C c g) (σ 0, σ 1)
    rw [d₁₂_hom_apply]
    change (((c : cocycles₂ C).1 (σ 0, σ 1)), (0 : {σ : G // σ ≠ 1} →₀ ℤ))
        = splittingRhoMap C c (σ 0) (bElt C c (σ 1)) - bElt C c (σ 0 * σ 1) + bElt C c (σ 0)
    rw [splittingRhoMap_bElt]
    abel
  -- Snake-lemma cochain formula for `δ₂` on `[y]`.
  have hδ := groupCohomology.tateδ_tateCocycleClass (splittingSes2_shortExact C c)
    1 y hy u hu x hx hxc
  simp only [Nat.reduceAdd] at hδ
  -- Identify the resulting `2`-cocycle class with `γ = tateClassOfCocycle`.
  have hbase : groupCohomology.tateCocycleClass (splittingSes2 C c).X₁ 2 x hxc
      = tateClassOfCocycle C c := by
    change groupCohomology.tateCocycleClass C 2 x hxc = tateClassOfCocycle C c
    unfold groupCohomology.tateCocycleClass tateClassOfCocycle
    congr 1
    rw [groupCohomology.H2π]
    change (groupCohomology.π C 2).hom (groupCohomology.cocyclesMk x hxc)
        = (groupCohomology.π C 2).hom
            ((groupCohomology.isoCocycles₂ C).inv.hom (c : cocycles₂ C))
    congr 1
    exact cocyclesMk₂_eq C c
  rw [hbase] at hδ
  exact hδ

/-- **`tn:cup-delta-gamma` (a) / `tn:splitting-splits-gamma`, G-level base case.**
The full-group (NOT `H`-restricted) iterated connecting map
`δ² = δ₂ ∘ δ₁ : Ĥ⁰(G, ℤ) ⟶ Ĥ²(G, C)` of the two *untensored* splitting short
exact sequences `eq:tn-ses1` (`splittingSes1`) and `eq:tn-ses2` (`splittingSes2`)
sends the degree-`0` generator `1̄ ∈ Ĥ⁰(G, ℤ) = ℤ/#Gℤ` (`tateH0Class` of the
invariant `1 ∈ ℤ`) to the fundamental class `γ = [c] ∈ Ĥ²(G, C)`
(`tateClassOfCocycle`).

This is the full-group analogue of the `H`-restricted
`splitDeltaSq_one_eq_tateRes_class` (which lands `γ_H = res^G_H γ`); it is the
base case (`n = 0`, `H = ⊤`/direct-over-`G`) of the tensor-form assembly
`gammaCupTensor_eq_deltaSqTensor`.

Blueprint proof (`tn:cup-delta-gamma` (a), blueprint.tex ~L3820, and
`tn:splitting-splits-gamma`): `δ₁` sends `1̄` to the class of the `1`-cocycle
`σ ↦ σ - 1 ∈ I_G`, whose lift along `φ` is `σ ↦ b_σ`; then `δ₂δ₁(1̄)` is
represented by `(∂b)(σ,τ) = σ·b_τ − b_{στ} + b_σ = c(σ,τ)`, i.e. `γ` — the
coboundary computation packaged in `splittingModule_splits_gamma`
(`SplittingModule.lean`).  Proved here by chaining the two cochain-level
descriptions `splitDelta1_one_eq_augCocycle_class_top` (δ₁) and
`splitDelta2_augClass_eq_class` (δ₂). -/
-- blueprint.tex tn:cup-delta-gamma (a) (G-level base case n = 0), tn:splitting-splits-gamma
theorem deltaSq_one_eq_class :
    (TateCohomology.δ (splittingSes1_shortExact (G := G)) 0 ≫
        TateCohomology.δ (splittingSes2_shortExact C c) 1 ≫
        eqToHom (by congr 1)).hom
        (groupCohomology.tateH0Class (Rep.trivial ℤ G ℤ)
          ⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩)
      = tateClassOfCocycle C c := by
  -- Chain the two cochain-level descriptions δ₁(1̄) = [σ ↦ σ−1] and
  -- δ₂([σ ↦ σ−1]) = γ, absorbing the `(1+1) = 2` degree bookkeeping.
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
    splitDelta1_one_eq_augCocycle_class_top]
  unfold augCocycle
  rw [splitDelta2_augClass_eq_class C c augCocycle_mem]
  -- The residual degree-transport `eqToHom` is between the definitionally equal
  -- indices `1+1` and `2`, hence the identity.
  have hid : ∀ {M : ModuleCat ℤ} (h : M = M) (x : M), (eqToHom h).hom x = x := by
    intro M h x
    rw [show h = rfl from rfl, eqToHom_refl, ConcreteCategory.id_apply]
  exact hid _ _

/-! ### Cup/δ compatibility reduction lemmas (`tn:cup-delta-gamma` (a))

The two building blocks that let the assembly (`tate-nakayama-4-1-2-3`) push the
cup with `β` through the two connecting maps `δ₁`, `δ₂`.  Each is exactly clause
(iii) `delta_left` of `groupCohomology.tateCup_isTateCup` (the unique Tate cup on `↥H`)
applied to a single short exact sequence in the first slot with the **trivial**
B-slot pairing on each of its outer terms — the right unitor `ρ_`
(`x ⊗ m ↦ m • x`), matching `trivRightPairingRes`.  The `eqToHom` absorbs the
degree bookkeeping `(p + q) + 1 = (p + 1) + q` of `delta_left`. -/

/-- **`tn:cup-delta-gamma` (a), cup/δ compatibility for `eq:tn-ses2`.**  For the
`H`-restriction of `0 → C → C(γ) → I_G → 0`, cup (on the left, with the trivial
B-slot pairing `ρ_`) commutes with the connecting map `δ₂`:
`δ₂(x ∪ β) = δ₂(x) ∪ β`.  This is `IsTateCup.delta_left` of `tateCup_isTateCup`
for `SA = SC = restrictedShortComplex splittingSes2 H`, `B = res ℤ`, and the
trivial pairings `ρ_` on the outer terms `X₁ = res C` and `X₃ = res I_G`. -/
-- blueprint.tex tn:cup-delta-gamma (a) (δ₂ compatibility, `eq:tn-ses2`)
theorem splitDeltaSq_cup_left_ses2 (H : Subgroup G) [Finite ↥H] (p q : ℤ) :
    MonoidalCategory.tensorHom
        (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 (splittingSes2_shortExact C c)) p)
        (𝟙 (tateCohomology
          (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) q)) ≫
        groupCohomology.tateCup (restrictedShortComplex (splittingSes2 C c) H).X₁
          (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
          (restrictedShortComplex (splittingSes2 C c) H).X₁
          (ρ_ (restrictedShortComplex (splittingSes2 C c) H).X₁).hom (p + 1) q =
      groupCohomology.tateCup (restrictedShortComplex (splittingSes2 C c) H).X₃
          (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
          (restrictedShortComplex (splittingSes2 C c) H).X₃
          (ρ_ (restrictedShortComplex (splittingSes2 C c) H).X₃).hom p q ≫
        TateCohomology.δ ((Rep.shortExact_res H.subtype).2 (splittingSes2_shortExact C c)) (p + q) ≫
        eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]) :=
  groupCohomology.tateCup_isTateCup.delta_left
    ((Rep.shortExact_res H.subtype).2 (splittingSes2_shortExact C c))
    ((Rep.shortExact_res H.subtype).2 (splittingSes2_shortExact C c))
    (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
    (ρ_ (restrictedShortComplex (splittingSes2 C c) H).X₂).hom
    (ρ_ (restrictedShortComplex (splittingSes2 C c) H).X₁).hom
    (ρ_ (restrictedShortComplex (splittingSes2 C c) H).X₃).hom
    (by rw [MonoidalCategory.tensorHom_id]; exact MonoidalCategory.rightUnitor_naturality _)
    (by rw [MonoidalCategory.tensorHom_id];
        exact (MonoidalCategory.rightUnitor_naturality _).symm) p q

omit [DecidableEq G] in
/-- **`tn:cup-delta-gamma` (a), cup/δ compatibility for `eq:tn-ses1`.**  For the
`H`-restriction of `0 → I_G → ℤ[G] → ℤ → 0`, cup (on the left, with the trivial
B-slot pairing `ρ_`) commutes with the connecting map `δ₁`:
`δ₁(x ∪ β) = δ₁(x) ∪ β`.  This is `IsTateCup.delta_left` of `tateCup_isTateCup`
for `SA = SC = restrictedShortComplex splittingSes1 H`, `B = res ℤ`, and the
trivial pairings `ρ_` on the outer terms `X₁ = res I_G` and `X₃ = res ℤ`. -/
-- blueprint.tex tn:cup-delta-gamma (a) (δ₁ compatibility, `eq:tn-ses1`)
theorem splitDeltaSq_cup_left_ses1 (H : Subgroup G) [Finite ↥H] (p q : ℤ) :
    MonoidalCategory.tensorHom
        (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G))) p)
        (𝟙 (tateCohomology
          (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) q)) ≫
        groupCohomology.tateCup (restrictedShortComplex (splittingSes1 (G := G)) H).X₁
          (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
          (restrictedShortComplex (splittingSes1 (G := G)) H).X₁
          (ρ_ (restrictedShortComplex (splittingSes1 (G := G)) H).X₁).hom (p + 1) q =
      groupCohomology.tateCup (restrictedShortComplex (splittingSes1 (G := G)) H).X₃
          (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
          (restrictedShortComplex (splittingSes1 (G := G)) H).X₃
          (ρ_ (restrictedShortComplex (splittingSes1 (G := G)) H).X₃).hom p q ≫
        TateCohomology.δ
          ((Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G))) (p + q) ≫
        eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]) :=
  groupCohomology.tateCup_isTateCup.delta_left
    ((Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G)))
    ((Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G)))
    (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
    (ρ_ (restrictedShortComplex (splittingSes1 (G := G)) H).X₂).hom
    (ρ_ (restrictedShortComplex (splittingSes1 (G := G)) H).X₁).hom
    (ρ_ (restrictedShortComplex (splittingSes1 (G := G)) H).X₃).hom
    (by rw [MonoidalCategory.tensorHom_id]; exact MonoidalCategory.rightUnitor_naturality _)
    (by rw [MonoidalCategory.tensorHom_id];
        exact (MonoidalCategory.rightUnitor_naturality _).symm) p q

/-- Degree transport commutes with the Tate connecting map. -/
theorem tateδ_push {k J : Type} [CommRing k] [Group J] [Finite J]
    {S : ShortComplex (Rep k J)} (hS : S.ShortExact) {a b : ℤ} (h : a = b)
    (x : tateCohomology S.X₃ a) :
    (TateCohomology.δ hS b).hom
        ((eqToHom (by rw [h]) :
            tateCohomology S.X₃ a ⟶ tateCohomology S.X₃ b).hom x)
      = (eqToHom (by rw [h]) :
            tateCohomology S.X₁ (a + 1) ⟶ tateCohomology S.X₁ (b + 1)).hom
          ((TateCohomology.δ hS a).hom x) := by
  subst h; simp

/-- Merge two stacked degree transports on cohomology into one. -/
theorem eqToHom_hom_eqToHom {M N O : ModuleCat ℤ} (h : N = O) (h' : M = N) (x : M) :
    (eqToHom h).hom ((eqToHom h').hom x) = (eqToHom (h'.trans h)).hom x := by
  subst h; subst h'; simp

/-- **`tn:cup-delta-gamma` (a).**  For every `n ∈ ℤ` and every subgroup
`H ⊆ G`, the iterated connecting map equals cup-product with the restricted
fundamental class: `δ²(β) = γ_H ∪ β`, where `γ_H = res^G_H γ` (`tateRes`), `γ`
is the class of `c`, and the cup is `groupCohomology.tateCup` of the trivial pairing
`trivRightPairingRes`.  The `eqToHom` absorbs the degree bookkeeping `2 + n = n + 2`. -/
-- blueprint.tex tn:cup-delta-gamma (a)
theorem splitDeltaSq_eq_cup (H : Subgroup G) [Finite ↥H] (n : ℤ)
    (β : ↥(tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) n)) :
    (splitDeltaSq C c H n).hom β =
      (eqToHom (by rw [show (2 : ℤ) + n = n + 2 by ring]) :
          tateCohomology (Rep.res H.subtype C) (2 + n) ⟶
            tateCohomology (Rep.res H.subtype C) (n + 2)).hom
        ((groupCohomology.tateCup (Rep.res H.subtype C)
            (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) (Rep.res H.subtype C)
            (trivRightPairingRes C H) 2 n).hom
          ((tateRes C H 2).hom (tateClassOfCocycle C c) ⊗ₜ[ℤ] β)) := by
  -- Length (~80 lines): necessary.  The two general inputs are lemmas (`IsTateCup.delta_left`
  -- via `splitDeltaSq_cup_left_ses1/2`, the degree slide `tateδ_push`); the rest is the
  -- degree-`eqToHom` bookkeeping of composing two connecting maps at variable degree.  A general
  -- "two-step `delta_left`" lemma for `IsTateCup` would absorb it — Cup-side follow-up, not
  -- this module's.  Not circular.
  -- Abbreviations for the two restricted short-exact sequences and the objects.
  set se1 := (Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G)) with hse1
  set se2 := (Rep.shortExact_res H.subtype).2 (splittingSes2_shortExact C c) with hse2
  -- The degree-`0` generator `1̄ ∈ Ĥ⁰(H, ℤ)`.
  set g0 := groupCohomology.tateH0Class (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
    (⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩) with hg0
  -- Rewrite `γ_H` back through the base case `n = 0`.
  rw [← splitDeltaSq_one_eq_tateRes_class C c H]
  simp only [splitDeltaSq, trivRightPairingRes, ModuleCat.comp_apply]
  -- (a) cup/δ₂ reduction, applied to `δ₁(1̄) ⊗ β`.
  have h2 : (groupCohomology.tateCup (Rep.res H.subtype C) (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
        (Rep.res H.subtype C) (ρ_ (Rep.res H.subtype C)).hom 2 n).hom
        ((TateCohomology.δ se2 1).hom ((TateCohomology.δ se1 0).hom g0) ⊗ₜ[ℤ] β)
      = (eqToHom (by congr 1; ring) :
            tateCohomology (Rep.res H.subtype C) ((1 + n) + 1) ⟶
              tateCohomology (Rep.res H.subtype C) (2 + n)).hom
          ((TateCohomology.δ se2 (1 + n)).hom
            ((groupCohomology.tateCup (restrictedShortComplex (splittingSes2 C c) H).X₃
                (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
                (restrictedShortComplex (splittingSes2 C c) H).X₃
                (ρ_ (restrictedShortComplex (splittingSes2 C c) H).X₃).hom 1 n).hom
              ((TateCohomology.δ se1 0).hom g0 ⊗ₜ[ℤ] β))) := by
    have hh := congr($(splitDeltaSq_cup_left_ses2 C c H 1 n)
      (((TateCohomology.δ se1 0).hom g0) ⊗ₜ[ℤ] β))
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.id_apply] at hh
    exact hh
  -- (b) cup/δ₁ reduction, applied to `1̄ ⊗ β`.
  have h1 : (groupCohomology.tateCup (restrictedShortComplex (splittingSes2 C c) H).X₃
          (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
          (restrictedShortComplex (splittingSes2 C c) H).X₃
          (ρ_ (restrictedShortComplex (splittingSes2 C c) H).X₃).hom 1 n).hom
        ((TateCohomology.δ se1 0).hom g0 ⊗ₜ[ℤ] β)
      = (eqToHom (by congr 1; ring) :
            tateCohomology (restrictedShortComplex (splittingSes1 (G := G)) H).X₁
                ((0 + n) + 1) ⟶
              tateCohomology (restrictedShortComplex (splittingSes1 (G := G)) H).X₁
                (1 + n)).hom
          ((TateCohomology.δ se1 (0 + n)).hom
            ((groupCohomology.tateCup (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
                (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
                (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
                (ρ_ (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).hom 0 n).hom
              (g0 ⊗ₜ[ℤ] β))) := by
    have hh := congr($(splitDeltaSq_cup_left_ses1 H 0 n) (g0 ⊗ₜ[ℤ] β))
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.id_apply] at hh
    exact hh
  -- (c) cup left-unitality `1̄ ∪ β = β`.
  have h0 : (groupCohomology.tateCup (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
        (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
        (ρ_ (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).hom 0 n).hom (g0 ⊗ₜ[ℤ] β)
      = (eqToHom (by congr 1; ring) :
            tateCohomology (restrictedShortComplex (splittingSes1 (G := G)) H).X₃ n ⟶
              tateCohomology
                (restrictedShortComplex (splittingSes1 (G := G)) H).X₃ (0 + n)).hom
          β := by
    have hlr : (ρ_ (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).hom
        = (λ_ (Rep.res H.subtype (Rep.trivial ℤ G ℤ))).hom := by
      change (ρ_ (𝟙_ (Rep ℤ ↥H))).hom = (λ_ (𝟙_ (Rep ℤ ↥H))).hom
      rw [MonoidalCategory.unitors_equal]
    rw [hlr]
    exact groupCohomology.tateCup_one_left (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) n β
  -- Assemble: rewrite the clean RHS down to the LHS.
  have key :
      (eqToHom (by rw [show (2 : ℤ) + n = n + 2 by ring]) :
          tateCohomology (Rep.res H.subtype C) (2 + n) ⟶
            tateCohomology (Rep.res H.subtype C) (n + 2)).hom
        ((groupCohomology.tateCup (Rep.res H.subtype C) (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
            (Rep.res H.subtype C) (ρ_ (Rep.res H.subtype C)).hom 2 n).hom
          ((TateCohomology.δ se2 1).hom ((TateCohomology.δ se1 0).hom g0) ⊗ₜ[ℤ] β))
      = (eqToHom (by congr 1; ring) :
            tateCohomology (Rep.res H.subtype C) ((n + 1) + 1) ⟶
              tateCohomology (Rep.res H.subtype C) (n + 2)).hom
          ((TateCohomology.δ se2 (n + 1)).hom ((TateCohomology.δ se1 n).hom β)) := by
    rw [h2, h1, h0]
    rw [tateδ_push se1 (show (n : ℤ) = 0 + n by ring) β]
    simp only [eqToHom_hom_eqToHom]
    rw [tateδ_push se2 (show (n : ℤ) + 1 = 1 + n by ring) ((TateCohomology.δ se1 n).hom β)]
    exact eqToHom_hom_eqToHom _ _ _
  exact key.symm

/-! ### `tn:cup-delta-gamma` (b), (i)⇒(ii) supporting infrastructure -/

omit [DecidableEq G] in
/-- **Tate-acyclicity of the restricted group ring `Res^G_H ℤ[G]`.**  For every
subgroup `H ⊆ G` and every `n ∈ ℤ`, `Ĥⁿ(H, Res^G_H ℤ[G]) = 0`.  Since
`ℤ[G] = Ind_G(ℤ)` (`indTrivialIso`), its `H`-restriction is `H`-induced
(`isInduced_res_ind`), hence Tate-acyclic (`isZero_tateCohomology_of_isInduced`).
This is the vanishing feeding the iso of `δ₁` (`eq:tn-ses1`). -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); tn:splitting-module (`eq:tn-ses1`)
theorem isZero_tateCohomology_res_leftRegular (H : Subgroup G) [Finite ↥H] (n : ℤ) :
    IsZero (tateCohomology
      (Rep.res H.subtype (Rep.leftRegular ℤ G)) n) := by
  have hInd : TateCohomology.IsInduced (Rep.res H.subtype (Rep.leftRegular ℤ G)) :=
    (TateCohomology.isInduced_res_ind (Rep.trivial ℤ G ℤ) H).of_iso
      ((Rep.resFunctor H.subtype).mapIso (TateCohomology.indTrivialIso (G := G)).symm)
  exact TateCohomology.isZero_tateCohomology_of_isInduced hInd n

omit [DecidableEq G] in
/-- **Connecting-map iso from a Tate-acyclic middle term.**  If the middle term
`X₂` of the `H`-restriction of a short exact sequence `S` is Tate-acyclic in two
consecutive degrees `m`, `m + 1`, then the Tate connecting map
`δ : Ĥᵐ(H, X₃) → Ĥᵐ⁺¹(H, X₁)` is an isomorphism (mono + epi from the flanking
exactness of the Tate LES, `TateCohomology.exact₃`/`TateCohomology.exact₁`; cf.
`CFT/Foundations/DimensionShift.lean:511`). -/
-- blueprint.tex foundations:tate-les (Thm. 1.12) (degenerate LES ⇒ δ iso)
private theorem isIso_tateδ_of_middle_acyclic {S : ShortComplex (Rep ℤ G)}
    (hS : S.ShortExact) (H : Subgroup G) [Finite ↥H] (m : ℤ)
    (h1 : IsZero (tateCohomology (restrictedShortComplex S H).X₂ m))
    (h2 : IsZero (tateCohomology (restrictedShortComplex S H).X₂ (m + 1))) :
    IsIso (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) m) := by
  have hSE := (Rep.shortExact_res H.subtype).2 hS
  have hmono : Mono (TateCohomology.δ hSE m) :=
    (TateCohomology.exact₃ hSE m).mono_g (h1.eq_of_src _ _)
  have hepi : Epi (TateCohomology.δ hSE m) :=
    (TateCohomology.exact₁ hSE m).epi_f (h2.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- **`tn:cup-delta-gamma` (b), (i)⇒(ii), δ² iso.**  Under cohomological
triviality of `C(γ) = SplittingModule C c`, the iterated connecting map
`δ² = splitDeltaSq` is an isomorphism in every degree `n` and over every
subgroup `H`.  Cohomological triviality gives `TateTrivial (C(γ))`
(`cohomologicallyTrivial_iff_tateTrivial`), so both `Ĥ*(H, C(γ))` neighbours in
the `eq:tn-ses2` Tate LES vanish and `δ₂` is iso; the middle term `ℤ[G]` of
`eq:tn-ses1` is Tate-acyclic (`isZero_tateCohomology_res_leftRegular`), so `δ₁`
is iso; hence so is their composite `δ² = δ₁ ≫ δ₂ ≫ eqToHom`. -/
-- blueprint.tex tn:cup-delta-gamma (b) (i)⇒(ii) (δ² iso)
theorem splitDeltaSq_isIso_of_cohomologicallyTrivial
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (h : groupCohomology.CohomologicallyTrivial (SplittingModule C c)) (n : ℤ) (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    IsIso (splitDeltaSq C c H n) := by
  let : Fintype ↥H := Fintype.ofFinite _
  have hTate : groupCohomology.TateTrivial (SplittingModule C c) :=
    (groupCohomology.cohomologicallyTrivial_iff_tateTrivial _).mp h
  -- `δ₂` (connecting map of `eq:tn-ses2`) is iso: both `Ĥ*(H, C(γ))` neighbours vanish.
  have hδ2 : IsIso (TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2 (splittingSes2_shortExact C c)) (n + 1)) :=
    isIso_tateδ_of_middle_acyclic (splittingSes2_shortExact C c) H (n + 1)
      (hTate H (n + 1)) (hTate H (n + 1 + 1))
  -- `δ₁` (connecting map of `eq:tn-ses1`) is iso: the middle term `ℤ[G]` is Tate-acyclic.
  have hδ1 : IsIso (TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G))) n) :=
    isIso_tateδ_of_middle_acyclic (splittingSes1_shortExact (G := G)) H n
      (isZero_tateCohomology_res_leftRegular H n)
      (isZero_tateCohomology_res_leftRegular H (n + 1))
  rw [splitDeltaSq]
  exact IsIso.comp_isIso' hδ1 (IsIso.comp_isIso' hδ2 inferInstance)

omit [DecidableEq G] in
/-- **Mono of the norm on the trivial `ℤ`-module** (restricted to `H`).  On
`Rep.res H.subtype (Rep.trivial ℤ G ℤ) = Rep.trivial ℤ ↥H ℤ` the norm
`N_H : ℤ_H → ℤ^H` is multiplication by `#H`, hence injective (`ℤ` torsion-free);
the input for `Ĥ⁻¹ = ker N_H = 0`.  (Same computation as
`isClassModule_trivial_int_of_cyclic`, but with no cyclicity assumption.) -/
-- blueprint.tex cyclic:low-degree (norm on trivial `ℤ` is `·(#H)`, injective)
theorem mono_tateH0Norm_res_trivialInt (H : Subgroup G) [Finite ↥H] :
    Mono (TateCohomology.tateH0Norm (Rep.res H.subtype (Rep.trivial ℤ G ℤ))) := by
  have hmono0 : Mono
      (TateCohomology.normCoinvariantsToInvariants (Rep.res H.subtype (Rep.trivial ℤ G ℤ))) := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    induction a using Representation.Coinvariants.induction_on with
    | h u =>
      induction b using Representation.Coinvariants.induction_on with
      | h v =>
        have hu : ((TateCohomology.normCoinvariantsToInvariants
            (Rep.res H.subtype (Rep.trivial ℤ G ℤ)))
              (Representation.Coinvariants.mk _ u) : ℤ)
            = (Representation.trivial ℤ ↥H ℤ).norm u := rfl
        have hv : ((TateCohomology.normCoinvariantsToInvariants
            (Rep.res H.subtype (Rep.trivial ℤ G ℤ)))
              (Representation.Coinvariants.mk _ v) : ℤ)
            = (Representation.trivial ℤ ↥H ℤ).norm v := rfl
        have hnorm : (Representation.trivial ℤ ↥H ℤ).norm u
            = (Representation.trivial ℤ ↥H ℤ).norm v := by
          have := congrArg Subtype.val hab; rw [hu, hv] at this; exact this
        have hcard : ∀ x : ℤ,
            (Representation.trivial ℤ ↥H ℤ).norm x = (Fintype.card ↥H) • x := by
          intro x; simp [Representation.norm, Finset.sum_const, Finset.card_univ]
        rw [hcard, hcard, nsmul_eq_mul, nsmul_eq_mul] at hnorm
        have hne : (Fintype.card ↥H : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        exact congrArg (Representation.Coinvariants.mk _) (mul_left_cancel₀ hne hnorm)
  unfold TateCohomology.tateH0Norm; infer_instance

omit [DecidableEq G] in
/-- **`Ĥ⁻¹` of the trivial `ℤ`-module vanishes** (restricted to `H`).
`Ĥ⁻¹(H, ℤ) = ker N_H` (`tateCohomologyNegOneIso`) and `N_H = ·(#H)` is mono
(`mono_tateH0Norm_res_trivialInt`), so the kernel is zero. -/
-- blueprint.tex tn:cup-delta-gamma (b) (i)⇒(ii) (`Ĥ⁻¹(H, ℤ) = 0`)
theorem isZero_tateCohomology_trivialInt_negOne (H : Subgroup G) [Finite ↥H] :
    IsZero (tateCohomology
      (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) (-1)) := by
  have := mono_tateH0Norm_res_trivialInt (G := G) H
  exact (isZero_kernel_of_mono
      (TateCohomology.tateH0Norm (Rep.res H.subtype (Rep.trivial ℤ G ℤ)))).of_iso
    (TateCohomology.tateCohomologyNegOneIso (Rep.res H.subtype (Rep.trivial ℤ G ℤ)))

/-- **`Ĥ⁰` of the trivial `ℤ`-module is `ZMod (#H)`** (restricted to `H`).
`Ĥ⁰(H, ℤ) = ℤ^H / N_H ℤ = coker N_H` (`tateCohomologyIsoNormQuotient`) and, since
`N_H = ·(#H)` on the trivial module, `coker N_H = ℤ/(#H)ℤ = ZMod (#H)`
(`cokernelTateH0NormTrivialIsoZMod`).  Packaged as an additive equivalence. -/
-- blueprint.tex tn:cup-delta-gamma (b) (i)⇒(ii) (`Ĥ⁰(H, ℤ) = ZMod (#H)`)
noncomputable def tateCohomology_trivialInt_zero_addEquiv (H : Subgroup G) [Finite ↥H] :
    ↥(tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) 0) ≃+
      ZMod (Nat.card ↥H) :=
  -- `Rep.res H.subtype (Rep.trivial ℤ G ℤ) = Rep.trivial ℤ ↥H ℤ` definitionally, so we
  -- build both isos on the `Rep.trivial ℤ ↥H ℤ` form and compose as `AddEquiv`s (this
  -- keeps the composition point syntactically identical, avoiding a costly `tateH0Norm`
  -- defeq check; the domain matches the declared `res` form by the same defeq).
  -- Reuse the single-source-of-truth cokernel computation from the Cyclic file, now
  -- generalized to any finite group (the `CommGroup` hypothesis was unused there).
  (TateCohomology.tateCohomologyIsoNormQuotient
        (Rep.trivial ℤ ↥H ℤ)).toLinearEquiv.toAddEquiv.trans
    (TateCohomology.cokernelTateH0NormTrivialIsoZMod (↥H)).toLinearEquiv.toAddEquiv

/-! ### `tn:cup-delta-gamma` (b), implication (i)⇒(ii) -/

omit [DecidableEq G] in
/-- **The class `1̄ = tateH0Class(1)` generates `Ĥ⁰(H, ℤ)`.**  `Ĥ⁰(H, ℤ) = ℤ/#Hℤ`
is cyclic of order `#H` (`tateCohomologyIsoNormQuotient` /
`cokernelTateH0NormTrivialIsoZMod`), and the class of the invariant `1 ∈ ℤ` is a
generator: `n • 1̄ = tateH0Class(n) = 0 ↔ #H ∣ n`, so its additive order is `#H`.
Used to identify `γ = [c]` as a fundamental class in the `(i)⇒(ii)` assembly. -/
-- blueprint.tex tn:cup-delta-gamma (b) (Ĥ⁰(H,ℤ)=ℤ/#H generated by 1̄)
theorem addOrderOf_tateH0Class_one_trivialInt (H : Subgroup G) [Finite ↥H] :
    addOrderOf (groupCohomology.tateH0Class (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
        ⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩)
      = Nat.card ↥H := by
  -- Length (~45 lines): necessary; transports the order of `1̄` along the explicit iso
  -- `Ĥ⁰(H, ℤ) ≅ ZMod (#H)` (`tateCohomology_trivialInt_zero_addEquiv_one` is the extracted step).
  classical
  set A : Rep ℤ ↥H := Rep.res H.subtype (Rep.trivial ℤ G ℤ) with hA
  set x0 : A.ρ.invariants :=
    ⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩ with hx0
  set g : tateCohomology A 0 := groupCohomology.tateH0Class A x0 with hg
  -- `1̄ = tateH0Class 1` generates `Ĥ⁰(H, ℤ)`: it is the image of the generator
  -- `1 ∈ ℤ = ℤᴴ` of the invariants under `H0Iso.inv` (an iso) followed by the
  -- norm-quotient surjection `tateH0ToTateZero` (`H⁰ ↠ Ĥ⁰`), each of which sends a
  -- generator to a generator (`span_singleton_map_eq_top` pattern from Cyclic).
  have hbase : Submodule.span ℤ ({x0} : Set A.ρ.invariants) = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨v, hv⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨v, by apply Subtype.ext; simp [hx0]⟩
  -- Push `hbase` through `H0Iso.inv` (an iso, hence epi).
  have : Epi (groupCohomology.H0Iso A).inv := inferInstance
  have hrange1 : LinearMap.range (groupCohomology.H0Iso A).inv.hom = ⊤ :=
    (ModuleCat.epi_iff_range_eq_top _).mp inferInstance
  have h1 : Submodule.span ℤ
      ({(groupCohomology.H0Iso A).inv.hom x0} : Set _) = ⊤ := by
    rw [← Set.image_singleton, ← Submodule.map_span, hbase, Submodule.map_top, hrange1]
  -- Push through the surjection `tateH0ToTateZero` (`H⁰ ↠ Ĥ⁰`).
  have : Epi (TateCohomology.tateH0ToTateZero A) :=
    (TateCohomology.tateTyingExactRight A).2
  have hrange2 : LinearMap.range (TateCohomology.tateH0ToTateZero A).hom = ⊤ :=
    (ModuleCat.epi_iff_range_eq_top _).mp inferInstance
  have hspan : Submodule.span ℤ ({g} : Set (tateCohomology A 0)) = ⊤ := by
    have : g = (TateCohomology.tateH0ToTateZero A).hom
        ((groupCohomology.H0Iso A).inv.hom x0) := rfl
    rw [this, ← Set.image_singleton, ← Submodule.map_span, h1, Submodule.map_top, hrange2]
  -- `zmultiples g = ⊤` (generator), so `addOrderOf g = Nat.card` of the whole group,
  -- which is `Nat.card (ZMod #H) = #H` via `tateCohomology_trivialInt_zero_addEquiv`.
  have hz : AddSubgroup.zmultiples g = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Submodule.span ℤ ({g} : Set _) := by rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hy
    refine (AddSubgroup.mem_zmultiples_iff).2 ⟨c, ?_⟩
    rw [← Int.cast_smul_eq_zsmul (R := ℤ) c g, Int.cast_id]; exact hc
  calc addOrderOf g
      = Nat.card (AddSubgroup.zmultiples g) := (Nat.card_zmultiples _).symm
    _ = Nat.card (tateCohomology A 0) := by
          rw [hz]; exact Nat.card_congr (AddSubgroup.topEquiv).toEquiv
    _ = Nat.card (ZMod (Nat.card ↥H)) :=
          Nat.card_congr (tateCohomology_trivialInt_zero_addEquiv (G := G) H).toEquiv
    _ = Nat.card ↥H := by rw [Nat.card_zmod]

omit [DecidableEq G] in
/-- **The trivial-module identification `Ĥ⁰(H,ℤ) ≃+ ZMod (#H)` sends the generator
`1̄ = tateH0Class 1` to `1`.**  Pure iso-tracing: unfolding
`tateCohomology_trivialInt_zero_addEquiv` and pushing the class of the invariant
`1 ∈ ℤ` through `tateCohomologyIsoNormQuotient` and
`cokernelTateH0NormTrivialIsoZMod`, every `cokernel.π`/quotient map carries the
class of `1` to the class of `1`, landing on `1 ∈ ZMod (#H)`
(`Int.quotientSpanNatEquivZMod` sends `1 ↦ 1`).  Base-case normalisation for the
invariant map `inv` (`finrec:nakayama-map`). -/
-- blueprint.tex tn:cup-delta-gamma (b) (invariant map normalises 1̄ ↦ 1)
theorem tateCohomology_trivialInt_zero_addEquiv_one (H : Subgroup G) [Finite ↥H] :
    tateCohomology_trivialInt_zero_addEquiv (G := G) H
      (groupCohomology.tateH0Class (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
        ⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩)
      = (1 : ZMod (Nat.card ↥H)) := by
  classical
  set A : Rep ℤ ↥H := Rep.res H.subtype (Rep.trivial ℤ G ℤ) with hA
  set x0 : A.ρ.invariants :=
    ⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩ with hx0
  -- Step 1: `(isoNormQuot A).hom (tateH0Class A x0) = cokernel.π (tateH0Norm A) (H0Iso.inv x0)`.
  have step1 : (TateCohomology.tateCohomologyIsoNormQuotient A).hom.hom
        (groupCohomology.tateH0Class A x0)
      = Limits.cokernel.π (TateCohomology.tateH0Norm A)
          ((groupCohomology.H0Iso A).inv.hom (x0 : A.ρ.invariants)) := by
    rw [groupCohomology.tateH0Class, TateCohomology.tateH0ToTateZero]
    simp [ModuleCat.hom_comp]
  -- Step 2: unfold the additive equivalence into the composite of the two iso homs.
  have keyΦ : tateCohomology_trivialInt_zero_addEquiv (G := G) H
        (groupCohomology.tateH0Class A x0)
      = (TateCohomology.cokernelTateH0NormTrivialIsoZMod (↥H)).hom.hom
          ((TateCohomology.tateCohomologyIsoNormQuotient A).hom.hom
            (groupCohomology.tateH0Class A x0)) := by
    rw [tateCohomology_trivialInt_zero_addEquiv]
    rfl
  rw [keyΦ, step1]
  -- Step 3: the trivial-module identification sends the class of the invariant 1 to 1
  -- (, the arithmetic base case in Tate.lean).
  have hval := TateCohomology.cokernelTateH0NormTrivialIsoZMod_apply (↥H) x0
  have hx : ((x0 : ℤ) : ZMod (Nat.card ↥H)) = 1 := by
    change ((1 : ℤ) : ZMod (Nat.card ↥H)) = 1
    exact Int.cast_one
  rw [hx] at hval
  exact hval

/-- **`tn:cup-delta-gamma` (b), (i)⇒(ii).**  If the splitting module `C(γ)` is
cohomologically trivial (over the finite discrete group `G`), then `C` is a class
module and `γ = [c]` is a fundamental class.

Blueprint proof (`tn:cup-delta-gamma` (b), blueprint.tex ~L3860, (i)⇒(ii)):
cohomological triviality of `C(γ)` gives `Ĥⁿ(H, C(γ)) = 0` for every `n` and every
subgroup `H` (`cohomologicallyTrivial_iff_tateTrivial`).  In the (now degenerate)
five-term Tate LES of `eq:tn-ses2` the middle terms vanish, so `δ₂` is an
isomorphism in every degree; likewise `ℤ[G] = leftRegular` is Tate-acyclic over
every `H` (`isInduced_leftRegular`), so `δ₁` of `eq:tn-ses1` is an isomorphism.
Hence `δ² = splitDeltaSq` is an isomorphism in every degree, whence
`Ĥ¹(H, C) ≅ Ĥ⁻¹(H, ℤ) = 0` and `Ĥ²(H, C) ≅ Ĥ⁰(H, ℤ) = ZMod (#H)` (class module),
and — via part (a) `splitDeltaSq_eq_cup` at `H = ⊤`, `n = 0` — `γ` generates
`Ĥ²(G, C)` (fundamental class). -/
-- blueprint.tex tn:cup-delta-gamma (b) (i)⇒(ii)
theorem isClassModule_of_cohomologicallyTrivial_splittingModule
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (h : groupCohomology.CohomologicallyTrivial (SplittingModule C c)) :
    IsClassModule C ∧ IsFundamentalClass C (tateClassOfCocycle C c) := by
  -- Length (~80 lines): necessary; three blueprint clauses (Ĥ¹ = 0, Ĥ² ≅ ZMod #H, γ generates),
  -- each a short transport along the iso `δ²` using extracted lemmas
  -- (`splitDeltaSq_isIso_of_cohomologicallyTrivial`, `addOrderOf_tateH0Class_one_trivialInt`,
  -- `natCard_tateCohomology_two`).  Splitting the clauses into lemmas would only move the text.
  classical
  -- **(ii) `IsClassModule C`.**  For each subgroup `H`, `δ² = splitDeltaSq` is an
  -- iso (cohomological triviality of `C(γ)`), so it transports the trivial-module
  -- Tate groups `Ĥ⁻¹(H,ℤ) = 0` and `Ĥ⁰(H,ℤ) = ZMod (#H)` to `Ĥ¹(H,C)` and `Ĥ²(H,C)`.
  have hCM : IsClassModule C := by
    rw [isClassModule_iff]
    intro H
    let : Fintype ↥H := Fintype.ofFinite _
    refine ⟨?_, ?_⟩
    · -- (i) `Ĥ¹(H, C) = 0`: `δ²` at `n = -1` is an iso from `Ĥ⁻¹(H, ℤ) = 0`.
      have : IsIso (splitDeltaSq C c H (-1)) :=
        splitDeltaSq_isIso_of_cohomologicallyTrivial C c h (-1) H
      have hz : IsZero (tateCohomology (Rep.res H.subtype C) ((-1 : ℤ) + 2)) :=
        (isZero_tateCohomology_trivialInt_negOne (G := G) H).of_iso
          (asIso (splitDeltaSq C c H (-1))).symm
      have he : ((-1 : ℤ) + 2) = 1 := by norm_num
      rwa [he] at hz
    · -- (ii) `Ĥ²(H, C) ≃+ ZMod (#H)`: `δ²` at `n = 0` is an iso `Ĥ⁰(H, ℤ) ≅ Ĥ²(H, C)`.
      have : IsIso (splitDeltaSq C c H 0) :=
        splitDeltaSq_isIso_of_cohomologicallyTrivial C c h 0 H
      refine ⟨?_⟩
      have e : tateCohomology (Rep.res H.subtype C) ((0 : ℤ) + 2) ≃+
          ZMod (Nat.card ↥H) :=
        ((asIso (splitDeltaSq C c H 0)).symm.toLinearEquiv.toAddEquiv).trans
          (tateCohomology_trivialInt_zero_addEquiv (G := G) H)
      have he : ((0 : ℤ) + 2) = 2 := by norm_num
      exact he ▸ e
  refine ⟨hCM, ?_⟩
  -- **(iii) `IsFundamentalClass C γ`.**  At `H = ⊤`, `δ²` sends the generator
  -- `1̄ ∈ Ĥ⁰(⊤, ℤ)` (order `#⊤`) to `γ_⊤ = res^G_⊤ γ` and is an iso, so `γ_⊤` has
  -- order `#⊤`; hence `#⊤ ∣ ord γ ∣ #Ĥ²(G, C) = #G = #⊤`, forcing `γ` a generator.
  let : Fintype ↥(⊤ : Subgroup G) := Fintype.ofFinite _
  have : IsIso (splitDeltaSq C c ⊤ 0) :=
    splitDeltaSq_isIso_of_cohomologicallyTrivial C c h 0 ⊤
  set g₀ : tateCohomology (Rep.res (⊤ : Subgroup G).subtype (Rep.trivial ℤ G ℤ)) 0 :=
    groupCohomology.tateH0Class (Rep.res (⊤ : Subgroup G).subtype (Rep.trivial ℤ G ℤ))
      ⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩ with hg₀
  -- Part (a) base case: `δ²(1̄) = γ_⊤`.
  have hbase : (splitDeltaSq C c ⊤ 0).hom g₀
      = (tateRes C ⊤ 2).hom (tateClassOfCocycle C c) :=
    splitDeltaSq_one_eq_tateRes_class C c ⊤
  -- `1̄` has additive order `#⊤`.
  have hg₀ord : addOrderOf g₀ = Nat.card ↥(⊤ : Subgroup G) :=
    addOrderOf_tateH0Class_one_trivialInt (G := G) ⊤
  -- `δ²` iso ⇒ it preserves additive order.
  have hE : addOrderOf ((splitDeltaSq C c ⊤ 0).hom g₀) = addOrderOf g₀ :=
    addOrderOf_injective
      (asIso (splitDeltaSq C c ⊤ 0)).toLinearEquiv.toAddEquiv.toAddMonoidHom
      (asIso (splitDeltaSq C c ⊤ 0)).toLinearEquiv.toAddEquiv.injective g₀
  -- `γ_⊤ = res^G_⊤ γ` has order `#⊤`.  Bridge across `hbase` at the level of `ℕ`
  -- (`congrArg addOrderOf`) to avoid a dependent-index rewrite in the group.
  have hstep : addOrderOf ((tateRes C ⊤ 2).hom (tateClassOfCocycle C c))
      = addOrderOf ((splitDeltaSq C c ⊤ 0).hom g₀) :=
    congrArg addOrderOf hbase.symm
  have hγtoporder : addOrderOf ((tateRes C ⊤ 2).hom (tateClassOfCocycle C c))
      = Nat.card ↥(⊤ : Subgroup G) := by
    rw [hstep, hE, hg₀ord]
  -- `#⊤ = ord γ_⊤ ∣ ord γ` (image under a hom divides).
  have hdvd1 : Nat.card ↥(⊤ : Subgroup G) ∣ addOrderOf (tateClassOfCocycle C c) := by
    have hmap := addOrderOf_map_dvd (tateRes C ⊤ 2).hom.toAddMonoidHom
      (tateClassOfCocycle C c)
    simp only [LinearMap.toAddMonoidHom_coe] at hmap
    rwa [hγtoporder] at hmap
  -- `#Ĥ²(G, C) = #G` (class-module cardinality) and `#⊤ = #G`.
  have hcardA : Nat.card ↥(tateCohomology C 2) = Nat.card G :=
    natCard_tateCohomology_two C hCM
  have htop : Nat.card ↥(⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv
  have : Finite ↥(tateCohomology C 2) :=
    Nat.finite_of_card_ne_zero (by rw [hcardA]; exact Nat.card_pos.ne')
  -- `ord γ ∣ #Ĥ²(G, C)`.
  have hdvd2 : addOrderOf (tateClassOfCocycle C c)
      ∣ Nat.card ↥(tateCohomology C 2) :=
    addOrderOf_dvd_natCard _
  -- Combine to `ord γ = #Ĥ²(G, C)`, i.e. `γ` generates the cyclic `Ĥ²(G, C)`.
  have hord : addOrderOf (tateClassOfCocycle C c)
      = Nat.card ↥(tateCohomology C 2) :=
    Nat.dvd_antisymm hdvd2 (by rw [hcardA, ← htop]; exact hdvd1)
  rw [isFundamentalClass_iff]
  apply AddSubgroup.eq_top_of_card_eq
  rw [Nat.card_zmultiples, hord]

/-! ## Part (b) of `tn:cup-delta-gamma` -/

-- `isZero_tateCohomology_res_leftRegular` is now declared once (public) above; the
-- former private duplicate here was removed during the merge with `main`.

omit [DecidableEq G] in
/-- **Flank input `Ĥ⁻¹(H, ℤ) = 0`** for the trivial module `ℤ` over the finite
group `H`: `Ĥ⁻¹(H, ℤ) ≅ ker(N : H₀(H,ℤ) → H⁰(H,ℤ))`, and on the trivial module
the norm is multiplication by `#H` on `ℤ`, which is injective, so the kernel is
zero. -/
-- blueprint.tex tn:cup-delta-gamma (b), (ii)⇒(i) (flank input `Ĥ⁻¹(H,ℤ)=0`)
private theorem tateCohomology_res_trivial_negOne_isZero (H : Subgroup G) [Finite ↥H] :
    Limits.IsZero (tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) (-1)) := by
  classical
  set A : Rep ℤ ↥H := Rep.res H.subtype (Rep.trivial ℤ G ℤ) with hA
  -- On the restricted trivial module `ℤ` the norm `N_H` is multiplication by `#H`
  -- (every `h ∈ H` acts as the identity), which is injective on `ℤ` since `#H ≠ 0`.
  have hact : ∀ (c : ↥H) (u : A.V), A.ρ c u = u := fun c u => rfl
  have hnorm : ∀ u : (A.V), A.ρ.norm u = (Fintype.card ↥H) • u := by
    intro u
    simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply, hact,
      Finset.sum_const, Finset.card_univ]
  have hcard : (Fintype.card ↥H) ≠ 0 := Fintype.card_ne_zero
  -- `N_H : A_H → Aᴴ` is a monomorphism, so its kernel — hence `Ĥ⁻¹(H, ℤ)` — vanishes.
  have hmono : Mono (TateCohomology.normCoinvariantsToInvariants A) := by
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    induction a using Representation.Coinvariants.induction_on with
    | h u =>
      induction b using Representation.Coinvariants.induction_on with
      | h v =>
        have hu : ((TateCohomology.normCoinvariantsToInvariants A)
            (Representation.Coinvariants.mk A.ρ u) : A.V) = A.ρ.norm u := rfl
        have hv : ((TateCohomology.normCoinvariantsToInvariants A)
            (Representation.Coinvariants.mk A.ρ v) : A.V) = A.ρ.norm v := rfl
        have heq : A.ρ.norm u = A.ρ.norm v := by
          have := congrArg (Subtype.val) hab
          rw [hu, hv] at this; exact this
        rw [hnorm, hnorm] at heq
        exact congrArg (Representation.Coinvariants.mk A.ρ)
          ((nsmul_right_inj hcard).1 heq)
  have : Mono (TateCohomology.tateH0Norm A) := by
    unfold TateCohomology.tateH0Norm; infer_instance
  exact (Limits.isZero_kernel_of_mono (TateCohomology.tateH0Norm A)).of_iso
    (TateCohomology.tateCohomologyNegOneIso A)

omit [DecidableEq G] in
/-- **Flank input `Ĥ¹(H, ℤ) = 0`** for the trivial module `ℤ` over the finite
group `H`: `Ĥ¹(H, ℤ) ≅ H¹(H, ℤ) = Hom(H, ℤ) = 0` since `H` is finite and `ℤ` is
torsion-free. -/
-- blueprint.tex tn:cup-delta-gamma (b), (ii)⇒(i) (flank input `Ĥ¹(H,ℤ)=0`)
private theorem tateCohomology_res_trivial_one_isZero (H : Subgroup G) [Finite ↥H] :
    Limits.IsZero (tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) 1) := by
  -- `Res^G_H (trivial ℤ)` is the trivial `H`-module `ℤ`.
  have : (Rep.res H.subtype (Rep.trivial ℤ G ℤ)).ρ.IsTrivial := ⟨fun _ => rfl⟩
  -- For `n = 1 ≥ 1`, `Ĥ¹(H, ℤ) ≅ H¹(H, ℤ)`.
  refine (?_ : Limits.IsZero (groupCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) 1)).of_iso
    (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) 1)
  -- `H¹(H, ℤ) ≅ Hom(H, ℤ)` (trivial coefficients), which is zero because `H` is finite
  -- and `ℤ` is torsion-free: any group hom from a finite group to `(ℤ, +)` is trivial.
  refine (?_ : Limits.IsZero (ModuleCat.of ℤ (Additive ↥H →+ ℤ))).of_iso
    (groupCohomology.H1IsoOfIsTrivial (Rep.res H.subtype (Rep.trivial ℤ G ℤ)))
  have : Finite (Additive ↥H) := inferInstanceAs (Finite ↥H)
  have : Subsingleton (Additive ↥H →+ ℤ) := by
    refine ⟨fun f g => AddMonoidHom.ext fun x => ?_⟩
    suffices h : ∀ φ : Additive ↥H →+ ℤ, φ x = 0 by rw [h f, h g]
    intro φ
    have hz : addOrderOf x • φ x = 0 := by
      rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
    have hpos : 0 < addOrderOf x := addOrderOf_pos x
    rw [nsmul_eq_mul] at hz
    exact (mul_eq_zero.1 hz).resolve_left (by exact_mod_cast hpos.ne')
  exact ModuleCat.isZero_of_subsingleton _

/-- **Flank vanishing `Ĥ⁰(H, I_G) = 0`** for the `H`-restricted augmentation
ideal `I_G = splitAugIdeal`, the left flank of the five-term Tate LES of
`eq:tn-ses2`.  At `n = -1` the dimension-shift `δ₁`-iso of the `H`-restriction of
`eq:tn-ses1` `0 → I_G → ℤ[G] → ℤ → 0` (Tate-acyclic middle `ℤ[G]`) gives
`Ĥ⁰(H, I_G) ≅ Ĥ⁻¹(H, ℤ) = 0`. -/
-- blueprint.tex tn:cup-delta-gamma (b), (ii)⇒(i) (flank `Ĥ⁰(H,I_G)=0`, eq:tn-ses1 acyclicity)
private theorem splitAugIdeal_res_tateCohomology_zero_isZero (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    Limits.IsZero (tateCohomology
      (restrictedShortComplex (splittingSes2 C c) H).X₃ 0) := by
  let : Fintype ↥H := Fintype.ofFinite _
  -- `eq:tn-ses1` restricted to `H` has Tate-acyclic middle `Res^G_H ℤ[G]`, so its
  -- connecting map `δ₁` is a dimension-shift iso `Ĥ⁻¹(H,ℤ) ≅ Ĥ⁰(H,I_G)`.
  have iso := groupCohomology.tateδIsoOfAcyclicMiddle
    ((Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G)))
    (fun n => isZero_tateCohomology_res_leftRegular H n) (-1)
  have h0 : Limits.IsZero (tateCohomology
      (restrictedShortComplex (splittingSes1 (G := G)) H).X₁ ((-1 : ℤ) + 1)) :=
    (tateCohomology_res_trivial_negOne_isZero H).of_iso iso.symm
  have he : ((-1 : ℤ) + 1) = 0 := by ring
  rw [he] at h0
  exact h0

/-- **Flank vanishing `Ĥ²(H, I_G) = 0`** for the `H`-restricted augmentation
ideal `I_G = splitAugIdeal`, the right flank of the five-term Tate LES of
`eq:tn-ses2`.

Blueprint (`tn:cup-delta-gamma` (b), (ii)⇒(i)): as for the left flank, the
`δ₁`-iso of the `H`-restriction of `eq:tn-ses1` at `n = 1` gives
`Ĥ²(H, I_G) ≅ Ĥ¹(H, ℤ) = 0` (`Ĥ¹(H, ℤ) = Hom(H, ℤ) = 0` for the finite group
`H`, trivial coefficients). -/
-- blueprint.tex tn:cup-delta-gamma (b), (ii)⇒(i) (flank `Ĥ²(H,I_G)=0`, eq:tn-ses1 acyclicity)
private theorem splitAugIdeal_res_tateCohomology_two_isZero (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    Limits.IsZero (tateCohomology
      (restrictedShortComplex (splittingSes2 C c) H).X₃ 2) := by
  let : Fintype ↥H := Fintype.ofFinite _
  -- Same dimension-shift `δ₁` iso, now at `n = 1`: `Ĥ¹(H,ℤ) ≅ Ĥ²(H,I_G)`.
  have iso := groupCohomology.tateδIsoOfAcyclicMiddle
    ((Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G)))
    (fun n => isZero_tateCohomology_res_leftRegular H n) 1
  have h0 : Limits.IsZero (tateCohomology
      (restrictedShortComplex (splittingSes1 (G := G)) H).X₁ ((1 : ℤ) + 1)) :=
    (tateCohomology_res_trivial_one_isZero H).of_iso iso.symm
  have he : ((1 : ℤ) + 1) = 2 := by ring
  rw [he] at h0
  exact h0

omit [DecidableEq G] in
/-- **`δ₂` is an isomorphism** on `Ĥ¹(H, I_G) → Ĥ²(H, C)`, the middle connecting
map of the five-term Tate LES of `eq:tn-ses2`.

Blueprint (`tn:cup-delta-gamma` (b), (ii)⇒(i)): part (a) (`splitDeltaSq_eq_cup`,
via the base case `splitDeltaSq_one_eq_tateRes_class`) identifies
`δ² = δ₂ ∘ δ₁ : Ĥ⁰(H, ℤ) = ℤ/#Hℤ → Ĥ²(H, C)` with `1̄ ↦ γ_H`, a generator of
the cyclic group `Ĥ²(H, C)` of order `#H` (`hC`, `tateRes_isFundamentalClass`
of `hγ`).  A group homomorphism `ℤ/#Hℤ → (cyclic of order #H)` sending a
generator to a generator is an isomorphism, so `δ²` is an iso; as `δ₁` is an iso
(`eq:tn-ses1` acyclicity, degree `0`), `δ₂` is an iso. -/
-- blueprint.tex tn:cup-delta-gamma (b), (ii)⇒(i) (`δ₁` iso, `eq:tn-ses1` acyclicity, degree 0)
private theorem splittingSes1_res_tateδ_zero_isIso (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    IsIso (TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G))) 0) := by
  let : Fintype ↥H := Fintype.ofFinite _
  -- `eq:tn-ses1` restricted to `H` has Tate-acyclic middle `Res^G_H ℤ[G]`
  -- (`isZero_tateCohomology_res_leftRegular`), so its connecting map `δ₁` is an
  -- isomorphism in every degree; here degree `0`.
  exact groupCohomology.isIso_tateδ_of_acyclic_middle
    ((Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G)))
    (fun n => isZero_tateCohomology_res_leftRegular H n) 0

/-- **`δ²` at degree `0` is an isomorphism** (`tn:cup-delta-gamma` (b), (ii)⇒(i)).

Part (a) `splitDeltaSq_one_eq_tateRes_class` identifies `δ² : Ĥ⁰(H, ℤ) → Ĥ²(H, C)`
with the map sending the generator `1̄` of the cyclic group `Ĥ⁰(H, ℤ) = ℤ/#Hℤ`
to the restricted fundamental class `γ_H = res^G_H γ`, a generator of the cyclic
group `Ĥ²(H, C)` of order `#H` (`hC`, `tateRes_isFundamentalClass` of `hγ`).
A group homomorphism between cyclic groups of the same order sending a generator
to a generator is an isomorphism. -/
-- blueprint.tex tn:cup-delta-gamma (b), (ii)⇒(i)
-- (`δ²` iso at degree 0 via part (a) + fundamental class)
private theorem splitDeltaSq_zero_isIso
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    IsIso (splitDeltaSq C c H 0) := by
  -- Length (~55 lines): necessary; "a surjection between finite groups of equal order is a
  -- bijection", with both cardinalities computed from the explicit isos.  The surjectivity and the
  -- two cardinalities are each a few lines; no general lemma is missing.  Not circular.
  classical
  let : Fintype ↥H := Fintype.ofFinite _
  have : NeZero (Nat.card ↥H) := ⟨Nat.card_pos.ne'⟩
  -- The generator `1̄ ∈ Ĥ⁰(H, ℤ)` and the image `γ_H ∈ Ĥ²(H, C)`.
  set g₀ : tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) 0 :=
    groupCohomology.tateH0Class (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
      ⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩ with hg₀
  set γH : ↥(tateCohomology (Rep.res H.subtype C) (0 + 2)) :=
    (tateRes C H 2).hom (tateClassOfCocycle C c) with hγH
  -- Part (a) base case: `δ²` sends the generator `1̄` to `γ_H`.
  have hbase : (splitDeltaSq C c H 0).hom g₀ = γH :=
    splitDeltaSq_one_eq_tateRes_class C c H
  -- `γ_H` generates the cyclic group `Ĥ²(H, C)` (`tateRes_isFundamentalClass` of `hγ`).
  have hfund : AddSubgroup.zmultiples γH = ⊤ :=
    (isFundamentalClass_iff _ _).1
      (tateRes_isFundamentalClass C hC (tateClassOfCocycle C c) hγ H)
  -- Surjectivity: `range (δ²)` contains `zmultiples γ_H = ⊤`.
  have hsurj : Function.Surjective (⇑(splitDeltaSq C c H 0).hom) := by
    intro y
    have hy : y ∈ AddSubgroup.zmultiples γH := by rw [hfund]; trivial
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    refine ⟨n • g₀, ?_⟩
    rw [map_zsmul, hbase]; exact hn
  -- Cardinality of the source `Ĥ⁰(H, ℤ) = ZMod (#H)`.
  have eX : tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) 0 ≅
      ModuleCat.of ℤ (ZMod (Nat.card ↥H)) :=
    TateCohomology.tateCohomologyIsoNormQuotient (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) ≪≫
      TateCohomology.cokernelTateH0NormTrivialIsoZMod (↥H)
  have hcardX :
      Nat.card ↥(tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) 0)
        = Nat.card ↥H := by
    rw [Nat.card_congr eX.toLinearEquiv.toEquiv, Nat.card_zmod]
  -- Cardinality of the target `Ĥ²(H, C) = ZMod (#H)` (class-module condition (ii)).
  obtain ⟨_, ⟨eY0⟩⟩ := (isClassModule_iff C).1 hC H
  have eY : tateCohomology (Rep.res H.subtype C) (0 + 2) ≃+
      ZMod (Nat.card ↥H) := eY0
  have hcardY : Nat.card ↥(tateCohomology (Rep.res H.subtype C) (0 + 2))
        = Nat.card ↥H := by
    rw [Nat.card_congr eY.toEquiv, Nat.card_zmod]
  -- Both groups are finite of the same order; a surjection is a bijection.
  have : Finite ↥(tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) 0) :=
    Finite.of_equiv _ eX.toLinearEquiv.toEquiv.symm
  have : Finite ↥(tateCohomology (Rep.res H.subtype C) (0 + 2)) :=
    Finite.of_equiv _ eY.toEquiv.symm
  let : Fintype ↥(tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) 0) :=
    Fintype.ofFinite _
  let : Fintype ↥(tateCohomology (Rep.res H.subtype C) (0 + 2)) :=
    Fintype.ofFinite _
  have hbij : Function.Bijective (⇑(splitDeltaSq C c H 0).hom) := by
    -- p15-finite-refactor-5: proof-internal Mathlib cardinality API that
    -- genuinely requires `Fintype` data; supplied by the local `letI`
    -- (`Fintype.ofFinite _`) above, not by a signature binder.
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨hsurj, ?_⟩
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hcardX, hcardY]
  rw [ConcreteCategory.isIso_iff_bijective]
  exact hbij

-- blueprint.tex tn:cup-delta-gamma (b), (ii)⇒(i) (`δ₂` iso via part (a) + fundamental class)
private theorem splittingSes2_res_tateδ_one_isIso
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    IsIso (TateCohomology.δ
      ((Rep.shortExact_res H.subtype).2 (splittingSes2_shortExact C c)) 1) := by
  -- `δ² = δ₁ ≫ (δ₂ ≫ eqToHom)` at degree `0` (`splitDeltaSq`).  `δ₁` is an iso
  -- (`eq:tn-ses1` acyclicity) and `eqToHom` is an iso, so `δ²` iso forces `δ₂` iso.
  let : Fintype ↥H := Fintype.ofFinite _
  have hA : IsIso
      (TateCohomology.δ ((Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G))) 0) :=
    splittingSes1_res_tateδ_zero_isIso H
  have hB : IsIso (splitDeltaSq C c H 0) := splitDeltaSq_zero_isIso C c hC hγ H
  -- `δ² = δ₁ ≫ δ₂ ≫ eqToHom` (`splitDeltaSq`); `δ₁` and `eqToHom` are isos, so peeling
  -- them off (`isIso_comp_left_iff`, `isIso_comp_right_iff`) leaves `δ₂` an iso.
  have e1 :=
    (isIso_comp_left_iff
      (TateCohomology.δ
        ((Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G))) 0) _).mp hB
  have hδ₂ := (isIso_comp_right_iff _ _).mp e1
  exact hδ₂

/-- **Vanishing of `Ĥ¹` and `Ĥ²` of the splitting module** (restricted to any
subgroup `H`), the analytic heart of `tn:cup-delta-gamma` (b), (ii)⇒(i).

Blueprint (`tn:cup-delta-gamma` (b), (ii)⇒(i), blueprint.tex ~L3860): the
five-term Tate long exact sequence (`foundations:tate-les`) of the `H`-restriction
of `eq:tn-ses2` `0 → C → C(γ) → I_G → 0`,

`0 → Ĥ¹(H,C) → Ĥ¹(H,C(γ)) → Ĥ¹(H,I_G) →[δ₂] Ĥ²(H,C) → Ĥ²(H,C(γ)) → 0`,

whose flanks are exact because `Ĥ⁰(H,I_G) ≅ Ĥ⁻¹(H,ℤ) = 0` and
`Ĥ²(H,I_G) ≅ Ĥ¹(H,ℤ) = 0` (`eq:tn-ses1` acyclicity of `ℤ[G] = Ind_G ℤ`,
`foundations:ind-acyclic`).  Part (a) (`splitDeltaSq_eq_cup`) with
`tateRes_isFundamentalClass` identifies `δ₂ ∘ δ₁` with cup by the generator
`γ_H` of the cyclic group `Ĥ²(H,C)` of order `#H`, so `δ₂` is an isomorphism;
hence `Ĥ¹(H,C(γ)) = 0 = Ĥ²(H,C(γ))`. -/
-- blueprint.tex tn:cup-delta-gamma (b), (ii)⇒(i) (five-term Tate LES of eq:tn-ses2)
private theorem splittingModule_res_tateCohomology_isZero
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (H : Subgroup G) :
    letI : Fintype ↥H := Fintype.ofFinite _
    Limits.IsZero (tateCohomology (Rep.res H.subtype (SplittingModule C c)) 1) ∧
      Limits.IsZero (tateCohomology (Rep.res H.subtype (SplittingModule C c)) 2) := by
  -- The five-term Tate LES (`foundations:tate-les`) of the `H`-restriction of
  -- `eq:tn-ses2` `0 → C → C(γ) → I_G → 0`, in degrees 1–2:
  --   Ĥ¹(C) →f Ĥ¹(C(γ)) →g Ĥ¹(I_G) →δ₂ Ĥ²(C) →f' Ĥ²(C(γ)) →g' Ĥ²(I_G).
  let : Fintype ↥H := Fintype.ofFinite _
  set hSE := (Rep.shortExact_res H.subtype).2 (splittingSes2_shortExact C c) with hSE_def
  -- `δ₂ = TateCohomology.δ hSE 1 : Ĥ¹(I_G) → Ĥ²(C)` is an isomorphism
  -- (part (a) + fundamental class).
  have hδiso : IsIso (TateCohomology.δ hSE 1) := splittingSes2_res_tateδ_one_isIso C c hC hγ H
  set S := restrictedShortComplex (splittingSes2 C c) H with hS_def
  refine ⟨?_, ?_⟩
  · -- `Ĥ¹(H, C(γ)) = 0`.
    -- `f = 0` because `Ĥ¹(H, C) = 0` (`hC` condition (i)).
    have hf1 : (tateCohomologyFunctor 1).map S.f = 0 :=
      ((isClassModule_iff C).1 hC H).1.eq_zero_of_src _
    -- `tate_exact₂` at degree 1 with `f = 0` ⇒ `g` mono.
    have hg1mono : Mono ((tateCohomologyFunctor 1).map S.g) :=
      (tate_exact₂ hSE 1).mono_g hf1
    -- `δ₂` iso ⇒ mono ⇒ `TateCohomology.exact₃` at degree 1 (`ker δ₂ = im g`) ⇒ `g = 0`.
    have hg1zero : (tateCohomologyFunctor 1).map S.g = 0 :=
      (TateCohomology.exact₃ hSE 1).mono_g_iff.mp inferInstance
    -- a mono zero map has zero source.
    exact @IsZero.of_mono_eq_zero (ModuleCat ℤ) _ _ _ _
      ((tateCohomologyFunctor 1).map S.g) hg1mono hg1zero
  · -- `Ĥ²(H, C(γ)) = 0`.
    -- `g' = 0` because `Ĥ²(H, I_G) = 0` (right flank).
    have hg2 : (tateCohomologyFunctor 2).map S.g = 0 :=
      (splitAugIdeal_res_tateCohomology_two_isZero C c H).eq_zero_of_tgt _
    -- `tate_exact₂` at degree 2 with `g' = 0` ⇒ `f'` epi.
    have hf2epi : Epi ((tateCohomologyFunctor 2).map S.f) :=
      (tate_exact₂ hSE 2).epi_f hg2
    -- `δ₂` iso ⇒ epi ⇒ `TateCohomology.exact₁` at degree 1 (`im δ₂ = ker f'`) ⇒ `f' = 0`
    -- (`f'` at index `1 + 1`, defeq `2`).
    have hf2zero : (tateCohomologyFunctor 2).map S.f = 0 :=
      (TateCohomology.exact₁ hSE 1).epi_f_iff.mp inferInstance
    -- an epi zero map has zero target.
    exact @IsZero.of_epi_eq_zero (ModuleCat ℤ) _ _ _ _
      ((tateCohomologyFunctor 2).map S.f) hf2epi hf2zero

/-- **`tn:cup-delta-gamma` (b), (ii)⇒(i).**  If `C` is a class module with
fundamental class `γ = [c]`, then the splitting module `C(γ) = SplittingModule C c`
is cohomologically trivial.

Proof: for every subgroup `H` (in particular every `p`-Sylow) the two
consecutive Tate groups `Ĥ¹(H,C(γ)) = 0 = Ĥ²(H,C(γ))` vanish
(`splittingModule_res_tateCohomology_isZero`), so the two-consecutive-degrees
criterion `cohomologicallyTrivial_of_twoConsecutiveDegrees` (`triviality:two-degree`)
forces cohomological triviality. -/
-- blueprint.tex tn:cup-delta-gamma (b), (ii)⇒(i)
theorem splittingModule_cohomologicallyTrivial_of_isClassModule
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    groupCohomology.CohomologicallyTrivial (SplittingModule C c) := by
  apply groupCohomology.cohomologicallyTrivial_of_twoConsecutiveDegrees
  rw [groupCohomology.TwoConsecutiveDegreesHypothesis]
  -- The two-consecutive-degrees hypothesis at `n = 1`, uniformly over every
  -- subgroup (so in particular over every `p`-Sylow `P`).
  intro p _hp P
  let : Fintype (P : Subgroup G) := Fintype.ofFinite _
  obtain ⟨h1, h2⟩ :=
    splittingModule_res_tateCohomology_isZero C c hC hγ (P : Subgroup G)
  refine ⟨(1 : ℤ), h1, ?_⟩
  have e : (1 : ℤ) + 1 = 2 := by norm_num
  rw [e]
  exact h2

/-- **Cohomological triviality of the splitting module `C(γ)` — Tate form**
(`tn:cup-delta-gamma` (b), (ii)⇒(i); the Nakayama–Tate crux).

For a class module `C` with fundamental class `γ = [c]`, the splitting module
`C(γ) = SplittingModule C c` has vanishing Tate cohomology in *every* degree and
for *every* subgroup `H ⊆ G`.  This is the explicit `∀ H, ∀ i, Ĥⁱ(H, C(γ)) = 0`
form of `splittingModule_cohomologicallyTrivial_of_isClassModule`: splitting the
fundamental class trivialises all cohomology of the splitting module.

Derived from the `groupCohomology.CohomologicallyTrivial` version via
`cohomologicallyTrivial_iff_tateTrivial` (`triviality:two-degree`), which for a
finite discrete group turns cohomological triviality into `TateTrivial`, i.e.
vanishing of `Ĥⁱ(H, -)` over all subgroups and all `i ∈ ℤ`. -/
-- blueprint.tex tn:cup-delta-gamma (b), (ii)⇒(i) / tn:nakayama-tate
theorem cohTrivial_splittingModule
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (H : Subgroup G) [Finite ↥H] (i : ℤ) :
    Limits.IsZero (tateCohomology (Rep.res H.subtype (SplittingModule C c)) i) := by
  -- `G` is finite; equip it with the discrete topology to feed the topological
  -- hypotheses of the coh-triviality lemma and of `cohomologicallyTrivial_iff_tateTrivial`.
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : IsTopologicalGroup G := inferInstance
  have hCT : groupCohomology.CohomologicallyTrivial (SplittingModule C c) :=
    splittingModule_cohomologicallyTrivial_of_isClassModule C c hC hγ
  have hT : groupCohomology.TateTrivial (SplittingModule C c) :=
    (groupCohomology.cohomologicallyTrivial_iff_tateTrivial (SplittingModule C c)).mp hCT
  -- `TateTrivial` uses `Fintype.ofFinite _`; the ambient `Fintype ↥H` is a
  -- subsingleton instance, so the two agree.
  have h := hT H i
  convert h using 2

-- blueprint.tex tn:cup-delta-gamma (b), (iii)⇒(i)
/-- **`tn:cup-delta-gamma` (b), (iii)⇒(i).**  If the iterated connecting map
`δ² = splitDeltaSq C c H n` is an isomorphism for every degree `n` and every
subgroup `H`, then the splitting module `C(γ)` is cohomologically trivial.

Blueprint proof (`tn:cup-delta-gamma` (b), blueprint.tex ~L3860, (i)⇔(iii)):
`δ₁ = TateCohomology.δ` of `eq:tn-ses1` is always an iso (`ℤ[G] = Ind_G ℤ` Tate-acyclic,
`foundations:ind-acyclic`), so `δ²` iso forces `δ₂ = TateCohomology.δ` of `eq:tn-ses2` an
iso in every degree; the Tate LES (`foundations:tate-les`) of `eq:tn-ses2` then
forces `Ĥᵐ(H, C(γ)) = 0` for all `m` and all `H`, i.e. `C(γ)` is
cohomologically trivial (`cohomologicallyTrivial_iff_tateTrivial`,
`triviality:two-degree` last clause). -/
theorem cohomologicallyTrivial_of_splitDeltaSq_isIso
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (h : ∀ (n : ℤ) (H : Subgroup G),
      letI : Fintype ↥H := Fintype.ofFinite _
      IsIso (splitDeltaSq C c H n)) :
    groupCohomology.CohomologicallyTrivial (SplittingModule C c) := by
  -- Length (~75 lines): necessary; δ₁ iso in every degree (induced middle term), δ₂ iso by
  -- cancellation, then the Tate LES kills `Ĥᵐ(H, C(γ))`.  The δ₁ part is the same argument as
  -- `isIso_tateδ_of_middle_acyclic` stated for all degrees; reusing it would need its
  -- `H`-restricted `IsZero` hypotheses restated, no shorter.  Not circular.
  rw [groupCohomology.cohomologicallyTrivial_iff_tateTrivial]
  intro H m
  let : Fintype ↥H := Fintype.ofFinite _
  have se1 := (Rep.shortExact_res H.subtype).2 (splittingSes1_shortExact (G := G))
  have se2 := (Rep.shortExact_res H.subtype).2 (splittingSes2_shortExact C c)
  -- `δ₁ = TateCohomology.δ` of `eq:tn-ses1` is an iso in every degree: the middle term
  -- `ℤ[G] = leftRegular` restricts to an induced (hence Tate-acyclic) `H`-module.
  have hInd : TateCohomology.IsInduced (Rep.res H.subtype (Rep.leftRegular ℤ G)) :=
    (TateCohomology.isInduced_res_ind (Rep.trivial ℤ G ℤ) H).of_iso
      ((Rep.resFunctor H.subtype).mapIso TateCohomology.indTrivialIso).symm
  have hδ1 : ∀ k : ℤ,
      IsIso (TateCohomology.δ se1 k) := by
    intro k
    have hz1 : Limits.IsZero (tateCohomology
        (restrictedShortComplex (splittingSes1 (G := G)) H).X₂ k) :=
      TateCohomology.isZero_tateCohomology_of_isInduced hInd k
    have hz2 : Limits.IsZero (tateCohomology
        (restrictedShortComplex (splittingSes1 (G := G)) H).X₂ (k + 1)) :=
      TateCohomology.isZero_tateCohomology_of_isInduced hInd (k + 1)
    have hmono : Mono (TateCohomology.δ se1 k) :=
      (TateCohomology.exact₃ se1 k).mono_g (hz1.eq_of_src _ _)
    have hepi : Epi (TateCohomology.δ se1 k) :=
      (TateCohomology.exact₁ se1 k).epi_f (hz2.eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  -- `δ² = δ₁ ≫ δ₂ ≫ eqToHom` is an iso by hypothesis and `δ₁` is an iso, so
  -- `δ₂ = TateCohomology.δ` of `eq:tn-ses2` is an iso in every degree.
  have hδ2 : ∀ k : ℤ,
      IsIso (TateCohomology.δ se2 k) := by
    intro k
    have hk : k - 1 + 1 = k := by ring
    have hcomp : IsIso (splitDeltaSq C c H (k - 1)) := h (k - 1) H
    simp only [splitDeltaSq] at hcomp
    -- `δ² = δ₁ ≫ (δ₂ ≫ e)` with `δ₁`, `e = eqToHom` isos, so `δ₂ ≫ e` is an iso,
    -- and then so is `δ₂` (cancelling the iso `e` on the right).
    have myPF : tateCohomology (Rep.res H.subtype C) (k - 1 + 1 + 1) =
        tateCohomology (Rep.res H.subtype C) (k - 1 + 2) := by
      rw [show (k - 1 + 1 + 1 : ℤ) = k - 1 + 2 from by ring]
    have hc2 : IsIso (TateCohomology.δ se2 (k - 1 + 1) ≫ eqToHom myPF) :=
      @IsIso.of_isIso_comp_left _ _ _ _ _
        (TateCohomology.δ se1 (k - 1))
        (TateCohomology.δ se2 (k - 1 + 1) ≫ eqToHom myPF)
        (hδ1 (k - 1)) hcomp
    have hfin : IsIso (TateCohomology.δ se2 (k - 1 + 1)) :=
      @IsIso.of_isIso_comp_right _ _ _ _ _
        (TateCohomology.δ se2 (k - 1 + 1))
        (eqToHom myPF) inferInstance hc2
    rw [hk] at hfin
    exact hfin
  -- Feed the two flanking isos `δ₂` at degrees `m-1` and `m` into the Tate LES
  -- of `eq:tn-ses2` `0 → C → C(γ) → I_G → 0` to kill `Ĥᵐ(H, C(γ))`.
  have hm := hδ2 m
  have hm1 := hδ2 (m - 1)
  have hg : (tateCohomologyFunctor m).map
      (restrictedShortComplex (splittingSes2 C c) H).g = 0 :=
    zero_of_comp_mono (TateCohomology.δ se2 m)
      (TateCohomology.map_δ se2 m)
  have hf : (tateCohomologyFunctor m).map
      (restrictedShortComplex (splittingSes2 C c) H).f = 0 := by
    have hk : m - 1 + 1 = m := by ring
    have hraw := zero_of_epi_comp (TateCohomology.δ se2 (m - 1))
      (TateCohomology.δ_map se2 (m - 1))
    rw [hk] at hraw
    exact hraw
  exact (tate_exact₂ se2 m).isZero_of_both_zeros hf hg

/-- **`tn:cup-delta-gamma` (b).**  For a finite group `G` (discrete topology) and
the splitting module `C(γ)` of the cocycle `c` with class `γ = [c]`, the following
are equivalent:

* (i) `C(γ)` is a cohomologically trivial `G`-module (`CohomologicallyTrivial`);
* (ii) `C` is a class module with fundamental class `γ`
  (`IsClassModule C ∧ IsFundamentalClass C γ`);
* (iii) `δ² : Ĥⁿ(H, ℤ) → Ĥⁿ⁺²(H, C)` is an isomorphism for all `n ∈ ℤ` and all
  subgroups `H ⊆ G`. -/
-- blueprint.tex tn:cup-delta-gamma (b)
theorem splittingModule_cohomologicallyTrivial_tfae
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] :
    [ groupCohomology.CohomologicallyTrivial (SplittingModule C c),
      IsClassModule C ∧ IsFundamentalClass C (tateClassOfCocycle C c),
      ∀ (n : ℤ) (H : Subgroup G),
        letI : Fintype ↥H := Fintype.ofFinite _
        IsIso (splitDeltaSq C c H n) ].TFAE := by
  tfae_have 1 → 2 := fun h =>
    isClassModule_of_cohomologicallyTrivial_splittingModule C c h
  tfae_have 2 → 1 := fun h =>
    splittingModule_cohomologicallyTrivial_of_isClassModule C c h.1 h.2
  tfae_have 1 → 3 := fun h =>
    splitDeltaSq_isIso_of_cohomologicallyTrivial C c h
  tfae_have 3 → 1 := fun h =>
    cohomologicallyTrivial_of_splitDeltaSq_isIso C c h
  tfae_finish

/-! ## The invariant map -/

/-- **The invariant map** `inv : Ĥ²(H, C) ≃+ ZMod (#H) = (1/#H)ℤ/ℤ`
(`tn:cup-delta-gamma`), the inverse of the degree-`0` isomorphism
`δ² : Ĥ⁰(H, ℤ) = ℤ/#Hℤ ≅ Ĥ²(H, C)`, sending `γ_H ↦ 1`.  Defined under the
class-module hypotheses (`IsClassModule C`, `IsFundamentalClass C γ`). -/
-- blueprint.tex tn:cup-delta-gamma (inv)
noncomputable def inv (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (H : Subgroup G) [Finite ↥H] :
    ↥(tateCohomology (Rep.res H.subtype C) 2) ≃+ ZMod (Nat.card ↥H) := by
  -- `G` is finite; equip it with the discrete topology to feed the topological
  -- hypotheses of part (b) (`splittingModule_cohomologicallyTrivial_tfae`).
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  haveI : IsTopologicalGroup G := inferInstance
  -- Part (b): the class-module hypotheses (clause (ii)) give that `δ²` is an iso in
  -- every degree and for every subgroup (clause (iii)).  Specialise to `n = 0`, `H`.
  have hdelta : ∀ (n : ℤ) (H : Subgroup G),
      letI : Fintype ↥H := Fintype.ofFinite _
      IsIso (splitDeltaSq C c H n) :=
    ((splittingModule_cohomologicallyTrivial_tfae C c).out 2 3).mp
      (show IsClassModule C ∧ IsFundamentalClass C (tateClassOfCocycle C c) from ⟨hC, hγ⟩)
  haveI : IsIso (splitDeltaSq C c H 0) := by
    have h := hdelta 0 H
    -- `Fintype ↥H` is a subsingleton, so the instance used by `hdelta`
    -- (`Fintype.ofFinite _`) agrees with the ambient one.
    convert h using 2
  -- Assemble the isomorphism of `ℤ`-modules
  --   `Ĥ²(H, C) ≅ Ĥ⁰(H, ℤ) ≅ ℤ/#Hℤ = ZMod (#H)`
  -- from: the degree normalisation `2 = 0 + 2`, the inverse of the degree-`0` `δ²`
  -- iso, the Tate norm-quotient description `Ĥ⁰ ≅ Aᴳ/N_G A`, and the trivial-module
  -- computation `ℤᴴ/N_H ℤ = ℤ/#Hℤ = ZMod (#H)`.  The restriction of the trivial
  -- module `res_H (ℤ) = ℤ` is definitionally the trivial `H`-module.
  let e : tateCohomology (Rep.res H.subtype C) 2 ≅
      ModuleCat.of ℤ (ZMod (Nat.card ↥H)) :=
    eqToIso (by rw [zero_add]) ≪≫
      (asIso (splitDeltaSq C c H 0)).symm ≪≫
      TateCohomology.tateCohomologyIsoNormQuotient (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) ≪≫
      TateCohomology.cokernelTateH0NormTrivialIsoZMod (↥H)
  exact e.toLinearEquiv.toAddEquiv

/-- **Unfolding lemma for `inv`** (its interface; `inv` is built by tactics, so consumers
rewrite with this instead of unfolding it): `inv` is the additive form of the composite iso
`Ĥ²(H, C) = Ĥ⁰⁺²(H, C) ≅ Ĥ⁰(H, ℤ) ≅ ℤᴴ/N_H ℤ ≅ ZMod (#H)`.  The `IsIso` instance of the
degree-`0` `δ²` is any one (a `Prop`). -/
theorem inv_eq_comp_apply (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (H : Subgroup G) [Finite ↥H]
    [IsIso (splitDeltaSq C c H 0)] (x : ↥(tateCohomology (Rep.res H.subtype C) 2)) :
    inv C c hC hγ H x =
      (eqToIso (by rw [zero_add]) ≪≫ (asIso (splitDeltaSq C c H 0)).symm ≪≫
        TateCohomology.tateCohomologyIsoNormQuotient (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) ≪≫
        TateCohomology.cokernelTateH0NormTrivialIsoZMod (↥H)).hom.hom x :=
  rfl

/-- **The invariant map sends the fundamental class to `1`** (`tn:cup-delta-gamma`).
For a class module `C` with fundamental class `γ = [c]`, the invariant map
`inv : Ĥ²(H, C) ≃+ ZMod (#H)` sends the restricted fundamental class
`γ_H = res^G_H γ = (tateRes C H 2) γ` — the fundamental class of the `H`-restricted
module — to `1 ∈ ZMod (#H)`.  In the blueprint's `ℚ/ℤ`-valued normalisation this is
`inv_H(γ_H) = 1/#H`; in the `ZMod (#H) = (1/#H)ℤ/ℤ` form it is exactly `inv(γ_H) = 1`.

Proof: `inv` is (definitionally) the additive form of the composite iso
`e = eqToIso _ ≪≫ (asIso (splitDeltaSq C c H 0)).symm ≪≫
     tateCohomologyIsoNormQuotient (Res_H ℤ) ≪≫ cokernelTateH0NormTrivialIsoZMod (↥H)`.
By `splitDeltaSq_one_eq_tateRes_class`, `δ²(1̄) = γ_H`, so `(splitDeltaSq)⁻¹(γ_H) = 1̄`;
then `cokernelTateH0NormTrivialIsoZMod ∘ tateCohomologyIsoNormQuotient` carries the
degree-`0` generator `1̄ = tateH0Class 1` to `1 ∈ ZMod (#H)`
(`cokernelTateH0NormTrivialIsoZMod_hom_π_H0Iso_inv_one`). -/
-- blueprint.tex tn:cup-delta-gamma (inv normalisation: inv(γ_H) = 1)
theorem inv_tateRes_class (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (H : Subgroup G) [Finite ↥H] :
    inv C c hC hγ H ((tateRes C H 2).hom (tateClassOfCocycle C c)) = 1 := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hct := splittingModule_cohomologicallyTrivial_of_isClassModule C c hC hγ
  have : IsIso (splitDeltaSq C c H 0) := by
    have h := splitDeltaSq_isIso_of_cohomologicallyTrivial C c hct 0 H
    convert h using 2
  set g0 : tateCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) 0 :=
    groupCohomology.tateH0Class (Rep.res H.subtype (Rep.trivial ℤ G ℤ))
      ⟨(1 : ℤ), Representation.mem_invariants _ _ |>.2 (fun _ => rfl)⟩ with hg0
  -- `inv … γ_H` is, definitionally, the composite iso `e` applied to `γ_H`.
  set e' : tateCohomology (Rep.res H.subtype C) 2 ≅
      ModuleCat.of ℤ (ZMod (Nat.card ↥H)) :=
    eqToIso (by rw [zero_add]) ≪≫
      (asIso (splitDeltaSq C c H 0)).symm ≪≫
      TateCohomology.tateCohomologyIsoNormQuotient (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) ≪≫
      TateCohomology.cokernelTateH0NormTrivialIsoZMod (↥H) with he'
  have hrw : inv C c hC hγ H ((tateRes C H 2).hom (tateClassOfCocycle C c))
      = e'.hom.hom ((tateRes C H 2).hom (tateClassOfCocycle C c)) :=
    inv_eq_comp_apply C c hC hγ H _
  rw [hrw, he']
  simp only [Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply, asIso_inv]
  -- `(splitDeltaSq)⁻¹(γ_H) = 1̄` via the base case `splitDeltaSq_one_eq_tateRes_class`.
  have hinner : (ModuleCat.Hom.hom (eqToIso (by rw [zero_add]) :
        tateCohomology (Rep.res H.subtype C) 2 ≅
          tateCohomology (Rep.res H.subtype C) (0 + 2)).hom)
      ((tateRes C H 2).hom (tateClassOfCocycle C c))
      = (splitDeltaSq C c H 0).hom g0 :=
    (splitDeltaSq_one_eq_tateRes_class C c H).symm
  rw [hinner, CategoryTheory.IsIso.hom_inv_id_apply]
  -- The remaining `cokernelTateH0NormTrivialIsoZMod ∘ tateCohomologyIsoNormQuotient`
  -- applied to `1̄ = tateH0Class 1` is `1 ∈ ZMod (#H)` (foundations helper).
  rw [hg0, groupCohomology.tateH0Class, TateCohomology.tateH0ToTateZero]
  -- `res_H ℤ` and `ℤ_H` agree only up to unfolding `Rep.res`, so `Iso.trans_hom` is
  -- instantiated explicitly at this junction (simp's unifier cannot bridge it).
  rw [Iso.trans_hom (tateCohomologyIsoNormQuotient (Rep.res H.subtype (Rep.trivial ℤ G ℤ)))
    (cokernelTateH0NormTrivialIsoZMod ↥H)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [Iso.inv_hom_id_apply]
  exact TateCohomology.cokernelTateH0NormTrivialIsoZMod_hom_π_H0Iso_inv_one ↥H

/-- **Fundamental-class normalization at the full group** (`tn:cup-delta-gamma`):
the `⊤`-specialisation of `inv_tateRes_class`.  The invariant map
`inv : Ĥ²(⊤, C) ≃+ ZMod (#G)` sends the fundamental class of the `⊤`-restricted
module, `(tateRes C ⊤ 2) γ`, to `1`.  This is the single normalization prerequisite
of `infl_inv` (finrec-5-3): the blueprint recipe `inv_Γ(γ_Γ) = 1/#Γ`,
`inv_{Γ/Δ}(γ_{Γ/Δ}) = 1/#(Γ/Δ)` is, in `ZMod`-valued form, `inv(γ) = 1`.

Note on transport: `inv`'s domain is `Ĥ²(Res_⊤ C)`, and the `⊤`-restricted
fundamental class is here presented as `(tateRes C ⊤ 2) γ` (the Tate restriction to
`⊤`).  Consumers phrasing the argument via `tateCohomologyResTopIso C 2` obtain the
same statement through the `resTopIso.inv = tateRes ⊤` identification. -/
-- blueprint.tex tn:cup-delta-gamma (inv normalisation at ⊤: inv(γ) = 1)
theorem inv_tateClass (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    [Finite ↥(⊤ : Subgroup G)] :
    inv C c hC hγ ⊤ ((tateRes C (⊤ : Subgroup G) 2).hom (tateClassOfCocycle C c)) = 1 :=
  inv_tateRes_class C c hC hγ ⊤

omit [DecidableEq G] in
/-- **Bridge: the full-subgroup restriction iso agrees with Tate restriction to `⊤`.**
On Tate cohomology in degree `2`, the inverse of `tateCohomologyResTopIso C 2`
(the `H = ⊤` compatible-pair relabeling isomorphism, `foundations:tate-cor-res`)
coincides with the Tate restriction `tateRes C ⊤ 2`.  Both realise
`res^G_⊤ : Ĥ²(G,C) → Ĥ²(⊤, Res_⊤ C)`.

Proof: transport to ordinary group cohomology `H²` (in the `NeZero 2` range,
where `Ĥ² ≅ H²` via `tateCohomologyIsoGroupCohomology`).  There `tateRes` becomes
the ordinary restriction `TateCohomology.res` (`tateRes_comp_iso_hom`) and the
compatible-pair iso becomes `groupCohomology.map` of `topEquiv.symm`
(`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`); those two
ordinary maps compose to the identity because `⊤.subtype ∘ topEquiv.symm = id`
and the coefficient iso `resTopCompIso` has identity underlying linear map. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20, H = ⊤): resTopIso.inv = tateRes ⊤
theorem tateCohomologyResTopIso_inv_eq_tateRes [Finite ↥(⊤ : Subgroup G)] :
    (TateCohomology.tateCohomologyResTopIso C 2).inv = tateRes C (⊤ : Subgroup G) 2 := by
  -- Group-cohomology identity: `res^G_⊤` followed by the relabeling `map topEquiv.symm` is `𝟙`.
  have hgc : TateCohomology.res C (⊤ : Subgroup G) 2 ≫
        groupCohomology.map (Subgroup.topEquiv (G := G)).symm.toMonoidHom
          (TateCohomology.resTopCompIso C).hom 2
      = 𝟙 (groupCohomology C 2) := by
    change groupCohomology.map (⊤ : Subgroup G).subtype
          (𝟙 (Rep.res (⊤ : Subgroup G).subtype C)) 2 ≫ _ = _
    rw [← groupCohomology.map_comp]
    have hf : ((⊤ : Subgroup G).subtype).comp (Subgroup.topEquiv (G := G)).symm.toMonoidHom
        = MonoidHom.id G := by ext g; rfl
    rw [groupCohomology.map_congr (ψ := 𝟙 C) hf ?_ 2, groupCohomology.map_id]
    rw [TateCohomology.resTopCompIso]
    rfl
  -- Under `Ĥ² ≅ H²`, `resTopIso.hom` is the relabeling `map topEquiv.symm`.
  have h1 : (TateCohomology.tateCohomologyResTopIso C 2).hom ≫
        (tateCohomologyIsoGroupCohomology C 2).hom
      = (tateCohomologyIsoGroupCohomology (Rep.res (⊤ : Subgroup G).subtype C) 2).hom ≫
          groupCohomology.map (Subgroup.topEquiv (G := G)).symm.toMonoidHom
            (TateCohomology.resTopCompIso C).hom 2 := by
    rw [TateCohomology.tateCohomologyResTopIso]
    exact tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
      (Subgroup.topEquiv (G := G)).symm (TateCohomology.resTopCompIso C) 2
  -- `tateRes ⊤ ≫ resTopIso.hom = 𝟙`, checked after the iso `Ĥ² ≅ H²`.
  have key : tateRes C (⊤ : Subgroup G) 2 ≫ (TateCohomology.tateCohomologyResTopIso C 2).hom
      = 𝟙 _ := by
    have hres := tateRes_comp_iso_hom C (⊤ : Subgroup G) 2
    simp only [Nat.cast_ofNat] at hres
    rw [← cancel_mono (tateCohomologyIsoGroupCohomology C 2).hom, Category.id_comp,
      Category.assoc, h1, ← Category.assoc, hres,
      Category.assoc, hgc, Category.comp_id]
  calc (TateCohomology.tateCohomologyResTopIso C 2).inv
      = tateRes C (⊤ : Subgroup G) 2 ≫ (TateCohomology.tateCohomologyResTopIso C 2).hom ≫
          (TateCohomology.tateCohomologyResTopIso C 2).inv := by
        rw [← Category.assoc, key, Category.id_comp]
    _ = tateRes C (⊤ : Subgroup G) 2 := by rw [Iso.hom_inv_id, Category.comp_id]

/-- **Fundamental-class normalization at the full group, `resTopIso` form**
(`tn:cup-delta-gamma`).  The `⊤`-restricted fundamental class, presented via the
full-subgroup restriction isomorphism `tateCohomologyResTopIso C 2`
(`foundations:tate-cor-res`, `H = ⊤`) as `resTopIso.inv γ`, is sent by the
invariant map to `1 ∈ ZMod (#G)`.  Proof: `resTopIso.inv = tateRes ⊤`
(`tateCohomologyResTopIso_inv_eq_tateRes`), then `inv_tateClass`. -/
-- blueprint.tex tn:cup-delta-gamma (inv normalisation at ⊤, resTopIso form: inv(γ) = 1)
theorem inv_resTopIso_inv_tateClass (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    [Finite ↥(⊤ : Subgroup G)] :
    inv C c hC hγ ⊤
        ((TateCohomology.tateCohomologyResTopIso C 2).inv.hom (tateClassOfCocycle C c))
      = 1 := by
  rw [tateCohomologyResTopIso_inv_eq_tateRes]
  exact inv_tateClass C c hC hγ

/-! ## The tensor form of the Tate-Nakayama isomorphism -/

/-- Cup-product with the fundamental class `gamma`, tensor form. For a Z-free
`G`-module `A`, cup on the left with the fixed class `gamma = [c]` in `Hat H^2(G, C)`
gives a map `gamma cup : Hat H^n(G, A) -> Hat H^{n+2}(G, A tensor C)`, `b |-> gamma cup b`.

Modelled by the Tate cup product `groupCohomology.tateCup` (`cup:tate`) of the braiding
pairing `beta_ C A : C tensor A -> A tensor C` (so the tensor `A tensor C`, in the
blueprint's order, is the target), specialised at bidegree `(2, n)`, with the left
factor `Hat H^2(G, C)` pinned to `gamma` via `TensorProduct.mk` (`b |-> gamma tensor b`).
The trailing `eqToHom` absorbs `2 + n = n + 2`. -/
-- blueprint.tex tn:nakayama-tate-tensor (~L3939): tensor form gamma-cup
@[implicit_reducible]
noncomputable def gammaCupTensor (A : Rep ℤ G) (n : ℤ) :
    tateCohomology A n ⟶ tateCohomology (A ⊗ C) (n + 2) :=
  (λ_ (tateCohomology A n)).inv ≫
    MonoidalCategory.whiskerRight
      (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ (tateClassOfCocycle C c)))
      (tateCohomology A n) ≫
    groupCohomology.tateCup C A (A ⊗ C) (β_ C A).hom 2 n ≫
    eqToHom (by rw [show (2 : ℤ) + n = n + 2 by ring])

-- `TateCohomology.gammaCupTensor_isIso` (tn:nakayama-tate-tensor, blueprint.tex
-- ~L3939) is proved in `CFT/TateNakayama/TensorSes.lean` (tate-nakayama-4-3-1-4),
-- downstream of the tensored short exact sequences `tnSes1Tensor`/`tnSes2Tensor`
-- and their connecting-map isomorphisms `isIso_tateδ_tnSes1Tensor` /
-- `isIso_tateδ_tnSes2Tensor`, which live in that module (it imports this one).

/-! ## Dimension-shift infrastructure for the dual form (`Hom(A,-)` applied)

The blueprint proof of `tn:nakayama-tate` (dual form, blueprint.tex
`tn:nakayama-tate` ~L3960–3995) applies the exact functor `Hom(A,-)`
(`Rep.ihom A`, exact because `A` is `ℤ`-free ⇒ `Tor₁^ℤ(A,-) = 0`) to the two
short exact sequences `eq:tn-ses1`/`eq:tn-ses2`, notes that the two middle terms
`Hom(A, C(γ))`, `Hom(A, ℤ[G])` are cohomologically trivial, and dimension-shifts
twice: `Ĥⁱ(G, Hom(A,C)) ≅ Ĥⁱ⁻¹(G, Hom(A,I_G)) ≅ Ĥⁱ⁻²(G, Hom(A,ℤ))`.  These are
the intermediate declarations feeding the headline proof (`tate-nakayama-4-2-1-3`);
their proofs are `tate-nakayama-4-2-1-2`. -/

omit [DecidableEq G] in
/-- **Full-group Tate vanishing from Tate-triviality.**  A `TateTrivial` module
`M` has vanishing Tate cohomology over the *full* group `G` in every degree,
via the `H = ⊤` restriction isomorphism `tateCohomologyResTopIso`
(`foundations:tate-cor-res`). -/
-- blueprint.tex foundations:tate-cor-res (H = ⊤), triviality:def
theorem isZero_tateCohomology_of_tateTrivial {M : Rep ℤ G} (hM : groupCohomology.TateTrivial M)
    (n : ℤ) : IsZero (tateCohomology M n) := by
  let : Fintype ↥(⊤ : Subgroup G) := Fintype.ofFinite _
  exact (hM ⊤ n).of_iso (TateCohomology.tateCohomologyResTopIso M n).symm

omit [DecidableEq G] in
/-- **δ-naturality of the full-subgroup restriction iso** (`foundations:tate-cor-res`,
Prop. 1.20, `H = ⊤`).  For a short exact sequence `S` of `G`-modules, the
full-group Tate connecting map `TateCohomology.δ hS i` and the `H = ⊤`-restricted connecting
map `TateCohomology.δ ((Rep.shortExact_res (⊤ : Subgroup G).subtype).2 hS) i` are intertwined by the
full-subgroup restriction isomorphism `tateCohomologyResTopIso` on the flanking
objects `S.X₃` (degree `i`) and `S.X₁` (degree `i + 1`).  This is the `H = ⊤`
specialisation of the compatible-pair δ-naturality
`TateCohomology.tateCohomologyIsoOfCompatiblePair_δ_naturality` for the group
isomorphism `Subgroup.topEquiv.symm` and coefficient isos `resTopCompIso`; recall
`tateCohomologyResTopIso A i = tateCohomologyIsoOfCompatiblePair topEquiv.symm
(resTopCompIso A) i` definitionally. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20, H = ⊤): resTopIso commutes with δ
theorem tateCohomologyResTopIso_hom_comp_tateδ [Finite ↥(⊤ : Subgroup G)]
    {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact) (i : ℤ) :
    (TateCohomology.tateCohomologyResTopIso S.X₃ i).hom ≫ TateCohomology.δ hS i
      = TateCohomology.δ ((Rep.shortExact_res (⊤ : Subgroup G).subtype).2 hS) i
          ≫ (TateCohomology.tateCohomologyResTopIso S.X₁ (i + 1)).hom := by
  have h₁₂ :
      (Rep.resFunctor (Subgroup.topEquiv (G := G)).symm.toMonoidHom).map
            (restrictedShortComplex S ⊤).f
          ≫ (TateCohomology.resTopCompIso S.X₂).hom
        = (TateCohomology.resTopCompIso S.X₁).hom ≫ S.f := by
    rw [TateCohomology.resTopCompIso, TateCohomology.resTopCompIso]
    exact Rep.hom_ext rfl
  have h₂₃ :
      (Rep.resFunctor (Subgroup.topEquiv (G := G)).symm.toMonoidHom).map
            (restrictedShortComplex S ⊤).g
          ≫ (TateCohomology.resTopCompIso S.X₃).hom
        = (TateCohomology.resTopCompIso S.X₂).hom ≫ S.g := by
    rw [TateCohomology.resTopCompIso, TateCohomology.resTopCompIso]
    exact Rep.hom_ext rfl
  rw [TateCohomology.tateCohomologyResTopIso, TateCohomology.tateCohomologyResTopIso]
  exact tateCohomologyIsoOfCompatiblePair_δ_naturality
    (Subgroup.topEquiv (G := G)).symm
    hS ((Rep.shortExact_res (⊤ : Subgroup G).subtype).2 hS)
    (TateCohomology.resTopCompIso S.X₁) (TateCohomology.resTopCompIso S.X₂)
    (TateCohomology.resTopCompIso S.X₃) h₁₂ h₂₃ i

/-! ## Codomain identification for the dual-form reduction

The Tate–Nakayama reduction (`tate-nakayama-4-2-1-3-3`) reduces
`tn_nakayama_tate` (`IsIso (nakayamaAdjoint C A i)`) to `tn_duality_Z`
(`IsIso (dualityAdjointZ A (i-2))`).  The internal-hom *base* objects agree up to
the degree identity `2 - i = -(i-2)`, so the only genuine content of the codomain
identification is an isomorphism of the internal-hom *value* objects
`Ĥ⁰(G, ℤ) ≅ Ĥ²(G, C)`.  That value iso is `tnTargetIso` below. -/

/-- **Codomain identification `Ĥ⁰(G, ℤ) ≅ Ĥ²(G, C)`** for the dual-form reduction
(`tn:nakayama-tate`).  This is the degree-`0` invariant-map isomorphism
`δ² : Ĥ⁰(G, ℤ) ≅ Ĥ²(G, C)` of `tn:cup-delta-gamma`(b): under the class-module
hypotheses, `splitDeltaSq C c ⊤ 0` is an isomorphism
(`splittingModule_cohomologicallyTrivial_tfae`(iii), specialised to `H = ⊤`,
`n = 0`), and the `H = ⊤` restrictions are identified with the ambient modules by
`tateCohomologyResTopIso` (`foundations:tate-cor-res`).  Here
`Zrep = Rep.trivial ℤ G ℤ`, the value object of `Rep.ihom A` at `ℤ`, so this
provides exactly the value-object iso needed to line up `nakayamaAdjoint`'s
codomain `(ihom _).obj (Ĥ²(G,C))` with `dualityAdjointZ`'s codomain
`(ihom _).obj (Ĥ⁰(G,ℤ))`. -/
-- blueprint.tex tn:cup-delta-gamma (b) (degree-0 invariant map δ² : Ĥ⁰(G,ℤ) ≅ Ĥ²(G,C))
noncomputable def tnTargetIso
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    tateCohomology (Zrep (G := G)) 0 ≅ tateCohomology C 2 := by
  letI : Fintype ↥(⊤ : Subgroup G) := Fintype.ofFinite _
  -- Build `IsIso (splitDeltaSq …)` directly via (ii)⇒(i)⇒(iii) rather than through the
  -- packaged `splittingModule_cohomologicallyTrivial_tfae`: the bundled tfae term also
  -- contains the (i)⇒(ii) implication (`isClassModule_of_cohomologicallyTrivial_splittingModule`,
  -- still `sorry -- proof: tate-nakayama-4-1-3-2-2`), which this construction does not need.
  -- Going directly keeps `tnTargetIso`'s transitive `sorry` set minimal.
  have hct : groupCohomology.CohomologicallyTrivial (SplittingModule C c) :=
    splittingModule_cohomologicallyTrivial_of_isClassModule C c hC hγ
  have hIso : IsIso (splitDeltaSq C c ⊤ 0) :=
    splitDeltaSq_isIso_of_cohomologicallyTrivial C c hct 0 ⊤
  exact (TateCohomology.tateCohomologyResTopIso (Zrep (G := G)) 0).symm ≪≫
    asIso (splitDeltaSq C c ⊤ 0) ≪≫
    eqToIso (by norm_num) ≪≫
    TateCohomology.tateCohomologyResTopIso C 2

/-- **Unfolding lemma for `tnTargetIso`** (its interface; `tnTargetIso` is built by tactics, so
consumers rewrite with this instead of unfolding it): the forward map is
`resTopIso⁻¹ ≫ δ²|_⊤ ≫ (degree cast) ≫ resTopIso`. -/
theorem tnTargetIso_hom
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    (tnTargetIso C c hC hγ).hom =
      (TateCohomology.tateCohomologyResTopIso (Zrep (G := G)) 0).inv ≫
        splitDeltaSq C c ⊤ 0 ≫ eqToHom (by norm_num) ≫
        (TateCohomology.tateCohomologyResTopIso C 2).hom :=
  rfl

/-- **Target reconciliation: `tnTargetIso.hom` is the full-group double connecting
map.**  The invariant-map iso `tnTargetIso C c hC hγ : Ĥ⁰(G,ℤ) ≅ Ĥ²(G,C)`
(`tn:cup-delta-gamma`(b)) agrees, up to degree `eqToHom`, with the *unrestricted*
double Tate connecting map obtained by composing the two `TateCohomology.δ` of the full-group
short exact sequences `eq:tn-ses1` (`0 → I_G → ℤ[G] → ℤ → 0`, `splittingSes1`)
and `eq:tn-ses2` (`0 → C → C(γ) → I_G → 0`, `splittingSes2`):
`TateCohomology.δ ses1 0 : Ĥ⁰(ℤ) → Ĥ¹(I_G)` then
`TateCohomology.δ ses2 1 : Ĥ¹(I_G) → Ĥ²(C)`, with the shared middle object `Ĥ¹(I_G)`
(`splitAugIdeal = splittingSes1.X₁ = splittingSes2.X₃`) literally shared.

The content is the naturality of `tateCohomologyResTopIso` with respect to `TateCohomology.δ`
(`tateCohomologyResTopIso_hom_comp_tateδ`, `foundations:tate-cor-res`, `H = ⊤`):
unfolding `tnTargetIso` and `splitDeltaSq` exposes the two `H = ⊤`-restricted
`TateCohomology.δ`, which the naturality square intertwines with the full-group `TateCohomology.δ`,
cancelling the flanking `tateCohomologyResTopIso` isos. -/
-- blueprint.tex tn:cup-delta-gamma (b); foundations:tate-cor-res (Prop. 1.20, H = ⊤)
theorem tnTargetIso_hom_eq_tateδ_sq
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    (tnTargetIso C c hC hγ).hom
      = TateCohomology.δ (splittingSes1_shortExact (G := G)) 0
          ≫ TateCohomology.δ (splittingSes2_shortExact C c) 1
          ≫ eqToHom (by rfl) := by
  let : Fintype ↥(⊤ : Subgroup G) := Fintype.ofFinite _
  -- δ-naturality of the `H = ⊤` restriction iso for the two full-group SES.
  have hI : (TateCohomology.tateCohomologyResTopIso (Zrep (G := G)) 0).hom
        ≫ TateCohomology.δ (splittingSes1_shortExact (G := G)) 0
      = TateCohomology.δ
          ((Rep.shortExact_res (⊤ : Subgroup G).subtype).2 (splittingSes1_shortExact (G := G))) 0
        ≫ (TateCohomology.tateCohomologyResTopIso (splitAugIdeal (G := G)) 1).hom :=
    tateCohomologyResTopIso_hom_comp_tateδ (splittingSes1_shortExact (G := G)) 0
  have hII : (TateCohomology.tateCohomologyResTopIso (splitAugIdeal (G := G)) 1).hom
        ≫ TateCohomology.δ (splittingSes2_shortExact C c) 1
      = TateCohomology.δ
          ((Rep.shortExact_res (⊤ : Subgroup G).subtype).2 (splittingSes2_shortExact C c)) 1
        ≫ (TateCohomology.tateCohomologyResTopIso C (1 + 1)).hom :=
    tateCohomologyResTopIso_hom_comp_tateδ (splittingSes2_shortExact C c) 1
  -- Cancel the leading iso `resTopIso ℤ 0` from both sides.
  rw [← cancel_epi (TateCohomology.tateCohomologyResTopIso (Zrep (G := G)) 0).hom]
  -- Unfold `tnTargetIso` (keep `splitDeltaSq` folded); collapse `r0.hom ≫ r0.inv`.
  rw [tnTargetIso_hom, Iso.hom_inv_id_assoc]
  -- Rewrite the full-group δ chain on the RHS into the restricted δ chain via the two
  -- δ-naturality squares (plain `rw` since `splittingSes1`/`splittingSes2` are
  -- `implicit_reducible`, which exposes the shared middle object `Ĥ¹(I_G)`).
  rw [reassoc_of% hI, reassoc_of% hII]
  -- Unfold `splitDeltaSq` on the LHS and normalise degree indices; the two sides now
  -- differ only by the placement of degree/object `eqToHom` casts around
  -- `(resTopIso C 2).hom`, which are `eqToHom`-conjugates of the same map, closed by
  -- `eqToHom` proof-irrelevance and the definitional associativity of `ModuleCat` comp.
  simp only [splitDeltaSq, Int.reduceAdd, Category.assoc]
  rfl

section HomDimShift

-- `Rep.{0}` pins the module carrier to universe 0, matching the universe-0
-- `CohomologicallyTrivial` criterion lemmas in `CFT/Triviality/HomTensor.lean`
-- (`cohomologicallyTrivial_ihom_of_free`, etc.), which pin the module universe to
-- avoid a `whnf` heartbeat blowup on the heavy continuous-cohomology predicate
-- (triviality-2-3-2-1-2). The Tate–Nakayama modules are concrete universe-0
-- `ℤ`-modules, so this is no loss of generality.
variable (A : Rep.{0} ℤ G) [Module.Free ℤ A]

omit [Finite G] in
/-- **`Hom(A,-)` applied to `eq:tn-ses2`** — the short exact sequence
`0 → Hom(A,C) → Hom(A,C(γ)) → Hom(A,I_G) → 0`, obtained by applying the exact
functor `Rep.ihom A` (exact since `A` is `ℤ`-free) to `splittingSes2`.
Reuses `groupCohomology.shortExact_ihom_of_free` — not re-derived. -/
-- blueprint.tex tn:nakayama-tate (Hom(A,-) of eq:tn-ses2), triviality:hom-tensor
theorem homIhomSes2_shortExact
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] :
    ((Rep.ihom A).mapShortComplex.obj (splittingSes2 C c)).ShortExact :=
  groupCohomology.shortExact_ihom_of_free A inferInstance (splittingSes2_shortExact C c)

omit [Finite G] [DecidableEq G] in
/-- **`Hom(A,-)` applied to `eq:tn-ses1`** — the short exact sequence
`0 → Hom(A,I_G) → Hom(A,ℤ[G]) → Hom(A,ℤ) → 0`, obtained by applying the exact
functor `Rep.ihom A` (exact since `A` is `ℤ`-free) to `splittingSes1`.
Reuses `groupCohomology.shortExact_ihom_of_free` — not re-derived. -/
-- blueprint.tex tn:nakayama-tate (Hom(A,-) of eq:tn-ses1), triviality:hom-tensor
theorem homIhomSes1_shortExact
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] :
    ((Rep.ihom A).mapShortComplex.obj (splittingSes1 (G := G))).ShortExact :=
  groupCohomology.shortExact_ihom_of_free A inferInstance (splittingSes1_shortExact (G := G))

/-- **Cohomological triviality of the middle term `Hom(A, C(γ))`** of the
`Hom(A,-)`-applied `eq:tn-ses2`.  From `tn:cup-delta-gamma`(b)
(`splittingModule_cohomologicallyTrivial_tfae`: the class-module hypotheses make
`C(γ)` cohomologically trivial) together with `triviality:hom-tensor`
(`cohomologicallyTrivial_ihom_of_free`: `Hom(A,-)` preserves cohomological
triviality when `A` is `ℤ`-free). -/
-- blueprint.tex tn:cup-delta-gamma (b) + triviality:hom-tensor
theorem cohomologicallyTrivial_ihom_splittingModule
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    groupCohomology.CohomologicallyTrivial ((Rep.ihom A).obj (SplittingModule C c)) := by
  have hCT : groupCohomology.CohomologicallyTrivial (SplittingModule C c) :=
    ((splittingModule_cohomologicallyTrivial_tfae C c).out 2 1).mp
      (show IsClassModule C ∧ IsFundamentalClass C (tateClassOfCocycle C c) from ⟨hC, hγ⟩)
  exact groupCohomology.cohomologicallyTrivial_ihom_of_free A (SplittingModule C c)
    hCT inferInstance

omit [DecidableEq G] [Module.Free ℤ A] in
/-- **Cohomological triviality of the middle term `Hom(A, ℤ[G])`** of the
`Hom(A,-)`-applied `eq:tn-ses1`.  The regular module `ℤ[G] = Rep.leftRegular ℤ G`
is induced; `foundations:ind-acyclic` Hom-stability
(`isInduced_ihom_of_isInduced_right`) shows `Hom(A, ℤ[G])` is induced, hence
Tate-trivial (`tateTrivial_of_isInduced`) and cohomologically trivial. -/
-- blueprint.tex foundations:ind-acyclic (Hom-stability) + triviality:hom-tensor
theorem cohomologicallyTrivial_ihom_leftRegular
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] :
    groupCohomology.CohomologicallyTrivial ((Rep.ihom A).obj (Rep.leftRegular ℤ G)) := by
  -- Avoid the `whnf`/`isDefEq` loop that arises from `obtain`-ing the induced
  -- witness out of `isInduced_leftRegular` under `ihom`.  Instead transport the
  -- direct `Hom(A, Ind_G ℤ)`-induced result (`isInduced_ihom_ind_right`) across
  -- the *explicit* iso `(ihom A).mapIso indTrivialIso.symm`, so the elaborator
  -- never has to unfold `ofMulAction`/`MonoidAlgebra` against `ind`.
  refine (groupCohomology.cohomologicallyTrivial_iff_tateTrivial
    ((Rep.ihom A).obj (Rep.leftRegular ℤ G))).2 (groupCohomology.tateTrivial_of_isInduced ?_)
  exact (TateCohomology.isInduced_ihom_ind_right A (Rep.trivial ℤ G ℤ)).of_iso
    ((Rep.ihom A).mapIso TateCohomology.indTrivialIso.symm)

/-- **First dimension shift** — the connecting map `TateCohomology.δ` of the
`Hom(A,-)`-applied `eq:tn-ses2` is an isomorphism in every degree, because the
flanking Tate groups of the cohomologically trivial middle term `Hom(A, C(γ))`
vanish.  Gives `Ĥⁱ⁻¹(G, Hom(A,I_G)) ≅ Ĥⁱ(G, Hom(A,C))`. -/
-- blueprint.tex tn:nakayama-tate (dimension shift on eq:tn-ses2)
theorem isIso_tateδ_homIhomSes2
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (i : ℤ) :
    IsIso (TateCohomology.δ (homIhomSes2_shortExact C c A) i) := by
  have hSE := homIhomSes2_shortExact C c A
  -- Rewrite the middle term `((ihom A).mapShortComplex.obj S).X₂` to `(ihom A).obj S.X₂`
  -- syntactically (avoids a deep `ihom` defeq unfold).
  have hmid : ((Rep.ihom A).mapShortComplex.obj (splittingSes2 C c)).X₂
      = (Rep.ihom A).obj ((splittingSes2 C c).X₂) := by
    rw [Functor.mapShortComplex_obj, ShortComplex.map_X₂]
  -- The middle term `Hom(A, C(γ))` is cohomologically trivial, hence Tate-trivial,
  -- hence has vanishing Tate cohomology over `G` in every degree.
  have hTate : groupCohomology.TateTrivial ((Rep.ihom A).obj ((splittingSes2 C c).X₂)) :=
    groupCohomology.tateTrivial_of_cohomologicallyTrivial _
      (cohomologicallyTrivial_ihom_splittingModule C c A hC hγ)
  have hz1 : IsZero (tateCohomology
      ((Rep.ihom A).mapShortComplex.obj (splittingSes2 C c)).X₂ i) := by
    rw [hmid]; exact isZero_tateCohomology_of_tateTrivial hTate i
  have hz2 : IsZero (tateCohomology
      ((Rep.ihom A).mapShortComplex.obj (splittingSes2 C c)).X₂ (i + 1)) := by
    rw [hmid]; exact isZero_tateCohomology_of_tateTrivial hTate (i + 1)
  have hmono : Mono (TateCohomology.δ hSE i) :=
    (TateCohomology.exact₃ hSE i).mono_g (hz1.eq_of_src _ _)
  have hepi : Epi (TateCohomology.δ hSE i) :=
    (TateCohomology.exact₁ hSE i).epi_f (hz2.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

omit [DecidableEq G] in
/-- **Second dimension shift** — the connecting map `TateCohomology.δ` of the
`Hom(A,-)`-applied `eq:tn-ses1` is an isomorphism in every degree, because the
flanking Tate groups of the cohomologically trivial (induced) middle term
`Hom(A, ℤ[G])` vanish.  Gives `Ĥⁱ⁻²(G, Hom(A,ℤ)) ≅ Ĥⁱ⁻¹(G, Hom(A,I_G))`. -/
-- blueprint.tex tn:nakayama-tate (dimension shift on eq:tn-ses1)
theorem isIso_tateδ_homIhomSes1
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] (i : ℤ) :
    IsIso (TateCohomology.δ (homIhomSes1_shortExact A) i) := by
  have hSE := homIhomSes1_shortExact A
  -- Rewrite the middle term `((ihom A).mapShortComplex.obj S).X₂` to `(ihom A).obj S.X₂`
  -- syntactically (avoids a deep `ihom` defeq unfold), where `S.X₂ = ℤ[G]`.
  have hmid : ((Rep.ihom A).mapShortComplex.obj (splittingSes1 (G := G))).X₂
      = (Rep.ihom A).obj ((splittingSes1 (G := G)).X₂) := by
    rw [Functor.mapShortComplex_obj, ShortComplex.map_X₂]
  -- The middle term `Hom(A, ℤ[G])` is cohomologically trivial (induced), hence
  -- Tate-trivial, hence has vanishing Tate cohomology over `G` in every degree.
  have hTate : groupCohomology.TateTrivial ((Rep.ihom A).obj ((splittingSes1 (G := G)).X₂)) :=
    groupCohomology.tateTrivial_of_cohomologicallyTrivial _
      (cohomologicallyTrivial_ihom_leftRegular A)
  have hz1 : IsZero (tateCohomology
      ((Rep.ihom A).mapShortComplex.obj (splittingSes1 (G := G))).X₂ i) := by
    rw [hmid]; exact isZero_tateCohomology_of_tateTrivial hTate i
  have hz2 : IsZero (tateCohomology
      ((Rep.ihom A).mapShortComplex.obj (splittingSes1 (G := G))).X₂ (i + 1)) := by
    rw [hmid]; exact isZero_tateCohomology_of_tateTrivial hTate (i + 1)
  have hmono : Mono (TateCohomology.δ hSE i) :=
    (TateCohomology.exact₃ hSE i).mono_g (hz1.eq_of_src _ _)
  have hepi : Epi (TateCohomology.δ hSE i) :=
    (TateCohomology.exact₁ hSE i).epi_f (hz2.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- **The dimension-shift isomorphism chain** for the dual form
(`tn:nakayama-tate`): composing the two `TateCohomology.δ` isos of the `Hom(A,-)`-applied
`eq:tn-ses2`/`eq:tn-ses1` yields, for each `i : ℤ`, the double dimension shift
`Ĥⁱ(G, Hom(A,C)) ≅ Ĥⁱ⁻²(G, Hom(A,ℤ))`.  The proof composes
`isIso_tateδ_homIhomSes2` (at degree `i - 1`) with `isIso_tateδ_homIhomSes1`
(at degree `i - 2`), with the degree bookkeeping `(i - 2) + 1 = i - 1`,
`(i - 1) + 1 = i`. -/
-- blueprint.tex tn:nakayama-tate (double dimension shift Ĥⁱ(Hom(A,C)) ≅ Ĥⁱ⁻²(Hom(A,ℤ)))
noncomputable def homDimShiftIso
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (i : ℤ) :
    tateCohomology ((Rep.ihom A).obj C) i ≅
      tateCohomology ((Rep.ihom A).obj (Rep.trivial ℤ G ℤ)) (i - 2) := by
  haveI := isIso_tateδ_homIhomSes2 C c A hC hγ (i - 1)
  haveI := isIso_tateδ_homIhomSes1 A (i - 2)
  -- `e1 : Ĥⁱ⁻²(Hom(A,ℤ)) ≅ Ĥⁱ⁻¹(Hom(A,I_G))` from `eq:tn-ses1`
  -- (degree `(i-2)+1 = i-1`).
  let e1 := asIso (TateCohomology.δ (homIhomSes1_shortExact A) (i - 2))
  -- `e2 : Ĥⁱ⁻¹(Hom(A,I_G)) ≅ Ĥⁱ(Hom(A,C))` from `eq:tn-ses2`
  -- (degree `(i-1)+1 = i`); the middle object `Hom(A,I_G)` is shared with `e1`.
  let e2 := asIso (TateCohomology.δ (homIhomSes2_shortExact C c A) (i - 1))
  exact ((e1.trans (eqToIso (by congr 1; omega))).trans
    (e2.trans (eqToIso (by congr 1; omega)))).symm

/-- **Unfolding lemma for `homDimShiftIso.inv`** (its interface; `homDimShiftIso` is built by
tactics): the inverse double dimension shift is `δ₁` of `Hom(A, eq:tn-ses1)` followed by `δ₂` of
`Hom(A, eq:tn-ses2)`, with the two degree casts. -/
theorem homDimShiftIso_inv_hom_apply
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (i : ℤ)
    (z : tateCohomology ((Rep.ihom A).obj (Rep.trivial ℤ G ℤ)) (i - 2)) :
    (homDimShiftIso C c A hC hγ i).inv.hom z
      = (eqToHom (show tateCohomology ((Rep.ihom A).obj C) ((i-1)+1)
            = tateCohomology ((Rep.ihom A).obj C) i by ring_nf)).hom
          ((TateCohomology.δ (homIhomSes2_shortExact C c A) (i-1)).hom
            ((eqToHom (show tateCohomology ((Rep.ihom A).obj (splitAugIdeal (G:=G))) ((i-2)+1)
                = tateCohomology ((Rep.ihom A).obj (splitAugIdeal (G:=G))) (i-1) by ring_nf)).hom
              ((TateCohomology.δ (homIhomSes1_shortExact A) (i-2)).hom z))) :=
  rfl

end HomDimShift

/-! ## The Tate–Nakayama theorem (headline, dual form) -/

/-- The **Tate–Nakayama cup pairing** (`tn:nakayama-tate`), degree `i`:
`Ĥⁱ(G, Hom(A,C)) ⊗ Ĥ²⁻ⁱ(G, A) ⟶ Ĥ²(G, C)`, obtained by specialising the Tate
cup product `cup:tate` to the evaluation pairing `Hom(A,C) × A → C`
(`evalPairing A C`).  The two degrees `i` and `2 - i` sum to `2`, so the pairing
lands in `Ĥ²(G, C)`; the invariant map `inv` (`tn:cup-delta-gamma`) then
identifies `Ĥ²(G, C) ≅ (1/#G)ℤ/ℤ`, as in the blueprint display. -/
-- blueprint.tex tn:nakayama-tate (cup pairing)
@[implicit_reducible]
noncomputable def nakayamaPairing (A : Rep ℤ G) (i : ℤ) :
    tateCohomology ((Rep.ihom A).obj C) i ⊗
        tateCohomology A (2 - i) ⟶
      tateCohomology C (i + (2 - i)) :=
  groupCohomology.tateCup ((Rep.ihom A).obj C) A C (evalPairing A C) i (2 - i)

/-- The **adjoint** of `nakayamaPairing`: the induced map
`Ĥⁱ(G, Hom(A,C)) ⟶ Hom(Ĥ²⁻ⁱ(G, A), Ĥ²(G, C))`, i.e. `α̂ ↦ (β ↦ α̂ ⌣ β)`,
obtained by `MonoidalClosed.curry` of the braided pairing — exactly the style of
`dualityAdjointZ` in `TateCohomology.lean`.  Under the invariant-map identification
`Ĥ²(G, C) ≅ (1/#G)ℤ/ℤ ⊆ ℚ/ℤ` this is the blueprint's adjoint
`Ĥⁱ(G, Hom(A,C)) → (Ĥ²⁻ⁱ(G, A))ᵛ`. -/
-- blueprint.tex tn:nakayama-tate (adjoint of cup-then-`inv`)
@[implicit_reducible] noncomputable def nakayamaAdjoint (A : Rep ℤ G) (i : ℤ) :
    tateCohomology ((Rep.ihom A).obj C) i ⟶
      (ihom (tateCohomology A (2 - i))).obj
        (tateCohomology C (i + (2 - i))) :=
  MonoidalClosed.curry
    ((β_ (tateCohomology A (2 - i))
          (tateCohomology ((Rep.ihom A).obj C) i)).hom ≫
      nakayamaPairing C A i)

/-! ## The cup/δ intertwining identity for the dual-form reduction

The reduction of `tn_nakayama_tate` to `tn_duality_Z` (`tate-nakayama-4-2-1-3-3`)
rests on the identity `nakayamaAdjoint C A i = homDimShiftIso ≫ dualityAdjointZ A
(i-2) ≫ codomain iso`: the double dimension-shift iso `homDimShiftIso` on the left
`Hom`-factor intertwines the Tate–Nakayama adjoint with the `ℤ`-coefficient
adjoint `dualityAdjointZ`, the second factor `Ĥ²⁻ⁱ(G,A)` untouched.  The genuine
content is the two-sided δ-compatibility of the evaluation pairing
(`groupCohomology.IsTateCup.delta_left` / `evalPairing_map`) applied once per
`Hom(A,-)`-applied SES (`eq:tn-ses2`, `eq:tn-ses1`); the resulting target
connecting iso `Ĥ⁰(G,ℤ) ≅ Ĥ²(G,C)` is the invariant-map iso `tnTargetIso`. -/

/-- **Codomain identification iso for the dual-form intertwining**
(`tn:nakayama-tate`).  Transports the codomain of `dualityAdjointZ A (i-2)`,
`(ihom Ĥ⁻⁽ⁱ⁻²⁾(A)).obj Ĥ⁰(ℤ)`, to the codomain of `nakayamaAdjoint C A i`,
`(ihom Ĥ²⁻ⁱ(A)).obj Ĥ²(C)`.  The internal-hom *base* objects agree up to the
degree identity `2 - i = -(i-2)` (an `eqToIso`), and the *value* objects are
identified by the invariant-map iso `tnTargetIso : Ĥ⁰(G,ℤ) ≅ Ĥ²(G,C)`
(`tn:cup-delta-gamma`(b)), up to the degree bookkeeping
`(i-2)+(-(i-2)) = 0` and `2 = i+(2-i)`. -/
-- blueprint.tex tn:nakayama-tate (dual form): codomain internal-hom transport
noncomputable def nakayamaCodomIso
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (A : Rep.{0} ℤ G) (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (i : ℤ) :
    (ihom (tateCohomology A (-(i - 2)))).obj
        (tateCohomology (Zrep (G := G)) ((i - 2) + (-(i - 2)))) ≅
      (ihom (tateCohomology A (2 - i))).obj
        (tateCohomology C (i + (2 - i))) :=
  eqToIso (by
      rw [show (-(i - 2) : ℤ) = 2 - i from by ring,
        show ((i - 2) + (2 - i) : ℤ) = 0 from by ring]) ≪≫
    (ihom (tateCohomology A (2 - i))).mapIso (tnTargetIso C c hC hγ) ≪≫
    (ihom (tateCohomology A (2 - i))).mapIso
      (eqToIso (by congr 1; ring))

/-- General: `MonoidalClosed.pre` of an `eqToHom` between objects is the induced
`eqToHom` between the internal-hom objects.  Used to re-express the codomain iso
`nakayamaCodomIso` in the `pre … ≫ (ihom _).map …` form matching the curry algebra
of `dualityAdjointZ_shift_step`. -/
private lemma pre_app_eqToHom {D : Type*} [Category D] [MonoidalCategory D]
    [MonoidalClosed D] {X Y : D} (h : X = Y) (Z : D) :
    (MonoidalClosed.pre (eqToHom h : X ⟶ Y)).app Z = eqToHom (by rw [h]) := by
  subst h; simp

/-- **`nakayamaCodomIso` in `pre … ≫ (ihom _).map …` form.**  The base internal-hom
objects of `dualityAdjointZ A (i-2)`'s and `nakayamaAdjoint C A i`'s codomains agree
up to the degree identity `2 - i = -(i-2)` (a `pre` of an `eqToHom`); the value
objects are identified by `tnTargetIso : Ĥ⁰(G,ℤ) ≅ Ĥ²(G,C)` up to the degree
bookkeeping `(i-2)+(-(i-2)) = 0`, `2 = i+(2-i)` (an `(ihom _).map` of `tnTargetIso`
sandwiched by `eqToHom`s).  This is exactly the shape the curry manipulation of
`nakayamaAdjoint_eq` consumes. -/
-- blueprint.tex tn:nakayama-tate (dual form): codomain iso as base-`pre` / value-`map`
private lemma nakayamaCodomIso_hom_eq
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (A : Rep.{0} ℤ G) (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (i : ℤ) :
    (nakayamaCodomIso C c A hC hγ i).hom
      = (MonoidalClosed.pre (eqToHom (show tateCohomology A (2 - i)
              = tateCohomology A (-(i - 2)) by
                rw [show (2 - i : ℤ) = -(i - 2) by ring]))).app
            (tateCohomology (Zrep (G := G)) ((i - 2) + (-(i - 2)))) ≫
          (ihom (tateCohomology A (2 - i))).map
            (eqToHom (show tateCohomology (Zrep (G := G)) ((i - 2) + (-(i - 2)))
                  = tateCohomology (Zrep (G := G)) 0 by
                    rw [show ((i - 2) + (-(i - 2)) : ℤ) = 0 by ring]) ≫
              (tnTargetIso C c hC hγ).hom ≫
              eqToHom (show tateCohomology C 2
                  = tateCohomology C (i + (2 - i)) by
                    rw [show (i + (2 - i) : ℤ) = 2 by ring])) := by
  rw [nakayamaCodomIso, pre_app_eqToHom]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, eqToHom_map]
  simp only [← Category.assoc, eqToHom_trans]

omit [DecidableEq G] in
/-- Degree transport for `tateCup` on the first (`p`) slot. -/
private lemma tateCup_congr_p {X A Cc : Rep ℤ G} (φ : X ⊗ A ⟶ Cc) {p p' : ℤ} (q : ℤ)
    (h : p = p') :
    groupCohomology.tateCup X A Cc φ p q =
      MonoidalCategory.tensorHom (eqToHom (by rw [h]))
          (𝟙 (tateCohomology A q)) ≫
        groupCohomology.tateCup X A Cc φ p' q ≫ eqToHom (by rw [h]) := by
  subst h; simp

omit [DecidableEq G] in
/-- Degree transport for `tateCup` on the second (`q`) slot. -/
private lemma tateCup_congr_q'' {X A Cc : Rep ℤ G} (φ : X ⊗ A ⟶ Cc) (p : ℤ) {q q' : ℤ}
    (h : q = q') :
    groupCohomology.tateCup X A Cc φ p q =
      MonoidalCategory.tensorHom (𝟙 (tateCohomology X p))
          (eqToHom (by rw [h])) ≫
        groupCohomology.tateCup X A Cc φ p q' ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- Split the first factor of a `tensorHom` along a composition. -/
private lemma tensorHom_split_left {𝒦 : Type*} [Category 𝒦] [MonoidalCategory 𝒦]
    {W X Y U V : 𝒦} (f : W ⟶ X) (g : X ⟶ Y) (h : U ⟶ V) :
    MonoidalCategory.tensorHom (f ≫ g) h
      = MonoidalCategory.tensorHom f h ≫ MonoidalCategory.tensorHom g (𝟙 V) := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

/-- `eqToHom` between identical Tate cohomology objects acts as the identity on elements. -/
private lemma eqToHom_self_hom_apply {M : ModuleCat.{0} ℤ} (h : M = M) (x : M) :
    (eqToHom h).hom x = x := by
  rw [show h = rfl from rfl, eqToHom_refl, ConcreteCategory.id_apply]

omit [DecidableEq G] in
/-- Degree transport for the Tate connecting map `TateCohomology.δ`. -/
private lemma tateδ_congr_deg'' {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact)
    {p p' : ℤ} (h : p = p') :
    TateCohomology.δ hS p =
      eqToHom (by rw [h]) ≫ TateCohomology.δ hS p' ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- Element form of a `delta_left`-shaped identity `(f ⊗ 𝟙) ≫ g = h` at a pure tensor. -/
private lemma tensorHom_id_comp_apply {M M' N P : ModuleCat.{0} ℤ} {f : M ⟶ M'}
    {g : M' ⊗ N ⟶ P} {h : M ⊗ N ⟶ P} (H : MonoidalCategory.tensorHom f (𝟙 N) ≫ g = h)
    (u : M) (v : N) : g.hom (f.hom u ⊗ₜ[ℤ] v) = h.hom (u ⊗ₜ[ℤ] v) := by
  have hh := congr($H (u ⊗ₜ[ℤ] v))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at hh
  exact hh

/-- **Delta-assembly core of the pairing-level dual-form identity**
(`tn:nakayama-tate`, dual form).  This is `nakayamaPairing_shift_step_aux`
transported by the *inverse* double dimension-shift iso `homDimShiftIso.inv` on the
first factor (so no iso inversion remains): the composite
`(homDimShiftIso.inv ⊗ eqToHom) ≫ nakayamaPairing` equals the `ℤ`-coefficient
pairing `dualityPairingZ A (i-2)` post-composed with the target iso.  Its proof is
the pure two-step `IsTateCup.delta_left` cup/δ assembly (`eq:tn-ses2`, `eq:tn-ses1`
applied to `Hom(A,-)`), with the two connecting maps of `homDimShiftIso.inv`
(`TateCohomology.δ homIhomSes1 (i-2)`, `TateCohomology.δ homIhomSes2 (i-1)`) folded into the
two cups via `hstep1`/`hstep2`, and the target
`TateCohomology.δ splittingSes1 0 ≫ TateCohomology.δ splittingSes2 1` folded into
`tnTargetIso.hom` via `tnTargetIso_hom_eq_tateδ_sq`. -/
-- blueprint.tex tn:nakayama-tate (dual form); cup:tate (iii); cup:delta-both-tate (b)
private lemma nakayamaPairing_shift_fold
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (A : Rep.{0} ℤ G) [Module.Free ℤ A] (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (i : ℤ) :
    (MonoidalCategory.tensorHom (homDimShiftIso C c A hC hγ i).inv
        (eqToHom (show tateCohomology A (-(i - 2))
            = tateCohomology A (2 - i) by
              rw [show (-(i - 2) : ℤ) = 2 - i by ring]))) ≫ nakayamaPairing C A i
      = dualityPairingZ A (i - 2) ≫
        (eqToHom (show tateCohomology (Zrep (G := G)) ((i - 2) + (-(i - 2)))
              = tateCohomology (Zrep (G := G)) 0 by
                rw [show ((i - 2) + (-(i - 2)) : ℤ) = 0 by ring]) ≫
          (tnTargetIso C c hC hγ).hom ≫
          eqToHom (show tateCohomology C 2
              = tateCohomology C (i + (2 - i)) by
                rw [show (i + (2 - i) : ℤ) = 2 by ring])) := by
  -- Length (~100 lines after extracting `tensorHom_id_comp_apply`, the element form of a
  -- `delta_left` identity, which replaced two 15-line `have`s): the remaining length is the
  -- degree-`eqToHom` bookkeeping of a two-step `delta_left` assembly at variable degrees `i - 2`,
  -- `i - 1` against the literal degrees `0`, `1` of `tnTargetIso_hom_eq_tateδ_sq`.  The general
  -- lemma that would absorb it is a two-step `IsTateCup.delta_left` (Cup side); the constructions
  -- are right (`homDimShiftIso`/`tnTargetIso` are rewritten through their API).  Not circular.
  -- The proof term is a declared seam (marker below, `dashboard/annotations.json`): its
  -- `.default` check unfolds `tateCup` (verdict `difficult`) through the cast junctions.
  -- The flag is scoped to one `have` (`focus` block): over the rest of the proof it changes
  -- `rw [ModuleCat.comp_apply]` / `eqToHom_hom_eqToHom` matching and breaks it.
  focus
    set_option backward.isDefEq.respectTransparency false in
    have hI2 := isIso_tateδ_homIhomSes2 C c A hC hγ (i - 1)
  have hI1 := isIso_tateδ_homIhomSes1 A (i - 2)
  -- `delta_left` for `Hom(A,-)` of `eq:tn-ses2` (`0 → Hom(A,C) → Hom(A,C(γ)) → Hom(A,I_G) → 0`).
  have hstep2 := (groupCohomology.tateCup_isTateCup (k := ℤ) (G := G)).delta_left
    (homIhomSes2_shortExact C c A) (splittingSes2_shortExact C c) A
    (evalPairing A ((splittingSes2 C c).X₂))
    (evalPairing A C) (evalPairing A (splitAugIdeal (G := G)))
    (evalPairing_map A ((splittingSes2 C c).f))
    (evalPairing_map A ((splittingSes2 C c).g)).symm (i - 1) (2 - i)
  -- `delta_left` for `Hom(A,-)` of `eq:tn-ses1` (`0 → Hom(A,I_G) → Hom(A,ℤ[G]) → Hom(A,ℤ) → 0`).
  have hstep1 := (groupCohomology.tateCup_isTateCup (k := ℤ) (G := G)).delta_left
    (homIhomSes1_shortExact A) (splittingSes1_shortExact (G := G)) A
    (evalPairing A ((splittingSes1 (G := G)).X₂))
    (evalPairing A (splitAugIdeal (G := G))) (evalPairing A (Zrep (G := G)))
    (evalPairing_map A ((splittingSes1 (G := G)).f))
    (evalPairing_map A ((splittingSes1 (G := G)).g)).symm (i - 2) (2 - i)
  -- Restated with the definitional `(Rep.ihom A).obj _` object spellings, so the
  -- two cup/δ folds line up with `nakayamaPairing`/`dualityPairingZ`.
  have hstep2' :
      (MonoidalCategory.tensorHom (TateCohomology.δ (homIhomSes2_shortExact C c A) (i - 1))
          (𝟙 (tateCohomology A (2 - i)))) ≫
        groupCohomology.tateCup ((Rep.ihom A).obj C) A C (evalPairing A C) (i - 1 + 1) (2 - i) =
      groupCohomology.tateCup ((Rep.ihom A).obj (splitAugIdeal (G := G))) A (splitAugIdeal (G := G))
          (evalPairing A (splitAugIdeal (G := G))) (i - 1) (2 - i) ≫
        TateCohomology.δ (splittingSes2_shortExact C c) (i - 1 + (2 - i)) ≫
          eqToHom (by congr 1; ring) :=
    hstep2
  have hstep1' :
      (MonoidalCategory.tensorHom (TateCohomology.δ (homIhomSes1_shortExact A) (i - 2))
          (𝟙 (tateCohomology A (2 - i)))) ≫
        groupCohomology.tateCup ((Rep.ihom A).obj (splitAugIdeal (G := G))) A
          (splitAugIdeal (G := G))
          (evalPairing A (splitAugIdeal (G := G))) (i - 2 + 1) (2 - i) =
      groupCohomology.tateCup ((Rep.ihom A).obj (Zrep (G := G))) A (Zrep (G := G))
          (evalPairing A (Zrep (G := G))) (i - 2) (2 - i) ≫
        TateCohomology.δ (splittingSes1_shortExact (G := G)) (i - 2 + (2 - i)) ≫
          eqToHom (by congr 1; ring) :=
    hstep1
  -- Remaining: the two-step delta_left tensor/δ/eqToHom bookkeeping assembling
  -- `hstep1'`, `hstep2'` and `tnTargetIso_hom_eq_tateδ_sq` into this identity.
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun z a => ?_
  have hbundle_el : ∀ (y : tateCohomology (Zrep (G := G)) 0),
      (tnTargetIso C c hC hγ).hom.hom y
        = (eqToHom (show tateCohomology C (1 + 1)
              = tateCohomology C 2 by norm_num)).hom
            ((TateCohomology.δ (splittingSes2_shortExact C c) 1).hom
              ((TateCohomology.δ (splittingSes1_shortExact (G := G)) 0).hom y)) := by
    intro y
    rw [tnTargetIso_hom_eq_tateδ_sq]; rfl
  have hD : (homDimShiftIso C c A hC hγ i).inv.hom z
      = (eqToHom (show tateCohomology ((Rep.ihom A).obj C) ((i-1)+1)
            = tateCohomology ((Rep.ihom A).obj C) i by ring_nf)).hom
          ((TateCohomology.δ (homIhomSes2_shortExact C c A) (i-1)).hom
            ((eqToHom (show tateCohomology ((Rep.ihom A).obj (splitAugIdeal (G:=G))) ((i-2)+1)
                = tateCohomology ((Rep.ihom A).obj (splitAugIdeal (G:=G))) (i-1) by ring_nf)).hom
              ((TateCohomology.δ (homIhomSes1_shortExact A) (i-2)).hom z))) := by
    exact homDimShiftIso_inv_hom_apply C c A hC hγ i z
  have hf2 := tensorHom_id_comp_apply hstep2'
  have hf1 := tensorHom_id_comp_apply hstep1'
  simp only [nakayamaPairing, dualityPairingZ]
  rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, hD]
  rw [tateCup_congr_p (evalPairing A C) (2-i) (show (i:ℤ)=i-1+1 by ring)]
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply]
  simp only [eqToHom_hom_eqToHom, eqToHom_self_hom_apply]
  rw [hf2, ModuleCat.comp_apply, ModuleCat.comp_apply]
  rw [tateCup_congr_p (evalPairing A (splitAugIdeal (G:=G))) (2-i) (show (i-1:ℤ)=i-2+1 by ring)]
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply]
  simp only [eqToHom_hom_eqToHom, eqToHom_self_hom_apply]
  rw [hf1, ModuleCat.comp_apply, ModuleCat.comp_apply]
  rw [tateCup_congr_q'' (evalPairing A (Zrep (G:=G))) (i-2) (show (-(i-2):ℤ) = 2-i by ring)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hbundle_el]
  rw [ModuleCat.hom_tensorHom, TensorProduct.map_tmul, ModuleCat.id_apply]
  -- The goal is now in the model `splitDeltaSq_eq_cup` shape: both sides are
  -- `δ² ∘ Cup` applied to `z ⊗ₜ a`, all coercions in uniform `ModuleCat.Hom.hom`
  -- form.  The LHS carries the two connecting maps at the *variable* degrees
  -- `δ₁ (i-2+(2-i))`, `δ₂ (i-1+(2-i))` (from `hstep1'`/`hstep2'`); the RHS carries
  -- them at the *literal* degrees `δ₁ 0`, `δ₂ 1` (from `tnTargetIso_hom_eq_tateδ_sq`
  -- folded into `hbundle_el`).  Reconcile exactly as in `splitDeltaSq_eq_cup`'s
  -- `key` endgame: slide the degree `eqToHom` casts through the two `TateCohomology.δ` with
  -- `tateδ_push`.  The first push reconciles `δ₁` (RHS `0` → `i-2+(2-i)`); the
  -- second and third push `δ₂` on the RHS (removing its input cast) and on the
  -- LHS (through the `splittingSes1.X₁ = splittingSes2.X₃` seam cast `eMid`), so
  -- both sides end as the same `δ₂ (i-2+(2-i)+1) ∘ δ₁ (i-2+(2-i)) ∘ Cup` core
  -- wrapped in two proof-irrelevant `eqToHom` casts on `C`.
  simp only [eqToHom_hom_eqToHom]
  rw [tateδ_push (splittingSes1_shortExact (G := G)) (show (i - 2 + (2 - i) : ℤ) = 0 by ring)]
  rw [tateδ_push (splittingSes2_shortExact C c) (show (i - 2 + (2 - i) + 1 : ℤ) = 1 by ring)]
  -- The third cast sits at the degree junction `i - 2 + (2 - i) + 1` vs `i - 1 + (2 - i)`
  -- behind the `splittingSes1.X₁ = splittingSes2.X₃` object (both `splitAugIdeal`; the
  -- `@[implicit_reducible]` `splittingSes1`/`splittingSes2` let plain `rw` see it).
  rw [tateδ_push (splittingSes2_shortExact C c)
    (show (i - 2 + (2 - i) + 1 : ℤ) = i - 1 + (2 - i) by ring)]
  -- The two sides now differ only by the intermediate degree spelling inside the
  -- two adjacent outer `eqToHom` casts on `C`.  Merge each pair into a single cast
  -- `Ĥ^{i-2+(2-i)+2}(C) → Ĥ²(C)`; both reduce to the same cast and close by proof irrelevance.
  rw [eqToHom_hom_eqToHom, eqToHom_hom_eqToHom]

/-- **Pairing-level dual-form intertwining identity** (`tn:nakayama-tate`, dual
form).  The `nakayamaPairing`-level analogue of `nakayamaAdjoint_eq`: the double
dimension-shift iso `homDimShiftIso` on the first factor, together with the
degree-bookkeeping `eqToHom` on the (untouched) second factor `Ĥ²⁻ⁱ(G,A)`, carries
the Tate–Nakayama cup pairing `nakayamaPairing C A i` to the `ℤ`-coefficient cup
pairing `dualityPairingZ A (i-2)` post-composed with the target invariant-map iso
`tnTargetIso : Ĥ⁰(G,ℤ) ≅ Ĥ²(G,C)`.  Reduced (verified) to the inverse-transported
delta-assembly `nakayamaPairing_shift_fold` by cancelling `homDimShiftIso.hom ≫
homDimShiftIso.inv = 𝟙` and the second-factor `eqToHom` round-trip. -/
-- blueprint.tex tn:nakayama-tate (dual form); cup:tate (iii); cup:delta-both-tate (b)
private lemma nakayamaPairing_shift_step_aux
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (A : Rep.{0} ℤ G) [Module.Free ℤ A] (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (i : ℤ) :
    nakayamaPairing C A i =
      MonoidalCategory.tensorHom (homDimShiftIso C c A hC hγ i).hom
          (eqToHom (show tateCohomology A (2 - i)
              = tateCohomology A (-(i - 2)) by
                rw [show (2 - i : ℤ) = -(i - 2) by ring])) ≫
        dualityPairingZ A (i - 2) ≫
          (eqToHom (show tateCohomology (Zrep (G := G)) ((i - 2) + (-(i - 2)))
                = tateCohomology (Zrep (G := G)) 0 by
                  rw [show ((i - 2) + (-(i - 2)) : ℤ) = 0 by ring]) ≫
            (tnTargetIso C c hC hγ).hom ≫
            eqToHom (show tateCohomology C 2
                = tateCohomology C (i + (2 - i)) by
                  rw [show (i + (2 - i) : ℤ) = 2 by ring])) := by
  rw [← nakayamaPairing_shift_fold C c A hC hγ i, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom]
  rw [Iso.hom_inv_id, eqToHom_trans, eqToHom_refl, MonoidalCategory.id_tensorHom_id,
    Category.id_comp]

/-- **The cup/δ intertwining identity** (`tn:nakayama-tate`, dual form,
`cup:tate`(iii) = `cup:delta-both-tate`(b)).  The double dimension-shift iso
`homDimShiftIso` on the left `Hom`-factor carries the Tate–Nakayama adjoint
`nakayamaAdjoint C A i` to the `ℤ`-coefficient adjoint `dualityAdjointZ A (i-2)`,
followed by the codomain identification `nakayamaCodomIso`.  Both `homDimShiftIso`
(the two `TateCohomology.δ` isos on `Ĥ(Hom(A,-))` from `eq:tn-ses2`/`eq:tn-ses1`) and the
target iso inside `nakayamaCodomIso` (`tnTargetIso`, the degree-`0` δ² invariant
map `Ĥ⁰(G,ℤ) ≅ Ĥ²(G,C)` of `tn:cup-delta-gamma`) are the two connecting maps
exchanged by `delta_left` applied to the evaluation pairing, the second factor
`Ĥ²⁻ⁱ(G,A)` staying fixed. -/
-- blueprint.tex tn:nakayama-tate (dual form); cup:tate (iii); cup:delta-both-tate (b)
theorem nakayamaAdjoint_eq
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (A : Rep.{0} ℤ G) [Module.Free ℤ A] (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) (i : ℤ) :
    nakayamaAdjoint C A i
      = (homDimShiftIso C c A hC hγ i).hom ≫
          dualityAdjointZ A (i - 2) ≫ (nakayamaCodomIso C c A hC hγ i).hom := by
  rw [nakayamaAdjoint, dualityAdjointZ, nakayamaCodomIso_hom_eq C c A hC hγ i,
    MonoidalClosed.curry_pre_app_assoc, ← MonoidalClosed.curry_natural_right,
    ← MonoidalClosed.curry_natural_left]
  congr 1
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id]
  slice_rhs 1 2 => rw [tensorHom_comp_tensorHom]
  simp only [Category.id_comp, Category.comp_id]
  slice_rhs 1 2 => rw [BraidedCategory.braiding_naturality]
  simp only [Category.assoc]
  rw [← nakayamaPairing_shift_step_aux]

omit [DecidableEq G] in
/-- **The Tate–Nakayama theorem** (`tn:nakayama-tate`, headline dual form).  For a
finite group `G`, a class module `C` with fundamental class `γ = [c] ∈ Ĥ²(G, C)`,
every `i ∈ ℤ`, and a **`ℤ`-free** `G`-module `A`, cup-product followed by the
invariant map,
`Ĥⁱ(G, Hom(A,C)) × Ĥ²⁻ⁱ(G, A) → Ĥ²(G, C) ≅ (1/#G)ℤ/ℤ`, induces the adjoint
isomorphism `Ĥⁱ(G, Hom(A,C)) ≅ (Ĥ²⁻ⁱ(G, A))ᵛ`.  Modelled — in the style of
`tn_duality_Z` — as `IsIso` of the curried adjoint `nakayamaAdjoint`.

The `ℤ`-freeness hypothesis `[Module.Free ℤ A]` is load-bearing: it is exactly
what makes `Hom(A,-)` exact, so that `Hom(A,C(γ))` and `Hom(A,ℤ[G])` are
cohomologically trivial (`triviality:hom-tensor`, `foundations:ind-acyclic`) and
the dimension-shift/`δ`-reindex of the blueprint proof applies. -/
-- blueprint.tex tn:nakayama-tate (Thm., headline dual form)
theorem tn_nakayama_tate (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (A : Rep ℤ G) [Module.Free ℤ A] (i : ℤ) :
    IsIso (nakayamaAdjoint C A i) := by
  classical
  -- `G` is finite; give it the discrete topology to feed the topological
  -- hypotheses of `homDimShiftIso`/`nakayamaAdjoint_eq`.
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : IsTopologicalGroup G := inferInstance
  -- The intertwining identity (`tate-nakayama-4-2-1-3-2`) rewrites
  -- `nakayamaAdjoint` as a composite of three isos.
  rw [nakayamaAdjoint_eq C c A hC hγ i]
  -- Middle factor is an iso by `tn_duality_Z` (`tate-nakayama-1-2`, `[Module.Free ℤ A]`);
  -- the outer factors are `Iso.hom`s, hence isos.
  have : IsIso (dualityAdjointZ A (i - 2)) := tn_duality_Z A (i - 2)
  infer_instance

omit [DecidableEq G] in
/-- **Finite-rank corollary of `tn:nakayama-tate`.**  When `A` is additionally
finitely generated over `ℤ` (`[Module.Finite ℤ A]`, and still `ℤ`-free), the
Tate–Nakayama isomorphism `Ĥⁱ(G, Hom(A,C)) ≅ (Ĥ²⁻ⁱ(G, A))ᵛ` is an isomorphism of
**finite** abelian groups: both `Ĥⁱ(G, Hom(A,C))` and `Ĥ²⁻ⁱ(G, A)` are finite. -/
-- blueprint.tex tn:nakayama-tate (finitely-generated clause)
theorem tn_nakayama_tate_finite (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (A : Rep ℤ G) [Module.Free ℤ A] [Module.Finite ℤ A] (i : ℤ) :
    Finite (↥(tateCohomology ((Rep.ihom A).obj C) i)) ∧
      Finite (↥(tateCohomology A (2 - i))) := by
  classical
  -- `G` is finite, so give it the discrete topology to feed the topological
  -- hypotheses of `homDimShiftIso`.
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : IsTopologicalGroup G := inferInstance
  refine ⟨?_, ?_⟩
  · -- `Ĥⁱ(G, Hom(A,C))` is finite: transport finiteness across the double
    -- dimension-shift iso `homDimShiftIso` down to `Ĥⁱ⁻²(G, Hom(A,ℤ))`, whose
    -- coefficient `Hom(A,ℤ) = A*` is finitely generated over `ℤ` (dual of the
    -- f.g. free module `A`), so `foundations:annihilation` (`finite_tateCohomology`)
    -- applies.  The `ℤ`-module structure `A.hV2` on the domain differs from the
    -- canonical `AddCommGroup.toIntModule` only by the (`Subsingleton`) `ℤ`-module
    -- diamond, so the finiteness of the dual `Hom(A,ℤ)` transports across it.
    have : Module.Finite ℤ ((Rep.ihom A).obj (Rep.trivial ℤ G ℤ)) := by
      -- both over `A.hV2`, the default since Mathlib #44219
      have hf2 : @Module.Free ℤ ↑A _ A.hV1.toAddCommMonoid A.hV2 := inferInstance
      have hfin2 : @Module.Finite ℤ ↑A _ A.hV1.toAddCommMonoid A.hV2 := inferInstance
      exact @Module.Finite.linearMap ℤ ℤ ↑A ↑(Rep.trivial ℤ G ℤ) _ _ A.hV1 A.hV2 hf2 hfin2
        (Rep.trivial ℤ G ℤ).hV1 (Rep.trivial ℤ G ℤ).hV2 (Rep.trivial ℤ G ℤ).hV2 _ _
    have : Finite
        (↥(tateCohomology ((Rep.ihom A).obj (Rep.trivial ℤ G ℤ)) (i - 2))) :=
      finite_tateCohomology _ (i - 2)
    exact Finite.of_equiv _ (homDimShiftIso C c A hC hγ i).symm.toLinearEquiv.toEquiv
  · -- `Ĥ²⁻ⁱ(G, A)` is finite directly from `foundations:annihilation`.
    exact finite_tateCohomology A (2 - i)

/-! ## Subgroup naturality of Tate–Nakayama (`tn:nakayama-tate-naturality`) -/

/-- The **`H`-level Tate–Nakayama cup pairing**, the restriction of
`nakayamaPairing` to a subgroup `H ⊆ G`:
`Ĥⁱ(H, Hom(A,C)) ⊗ Ĥ²⁻ⁱ(H, A) ⟶ Ĥ²(H, C)`, the Tate cup product (`cup:tate`)
of the **restricted** evaluation pairing `(Rep.resFunctor H.subtype).map (evalPairing A C)`.
Restriction of representations is a strict monoidal functor on carriers
(`res (X ⊗ Y) = res X ⊗ res Y`), so `resFunctor.map (evalPairing A C)` is exactly a
pairing `res(Hom(A,C)) ⊗ res A ⟶ res C` and no comparison isomorphism is needed. -/
-- blueprint.tex tn:nakayama-tate-naturality (upper horizontal pairing, over `H`)
@[implicit_reducible]
noncomputable def nakayamaPairingRes (A : Rep ℤ G) (H : Subgroup G) [Finite ↥H] (i : ℤ) :
    tateCohomology (Rep.res H.subtype ((Rep.ihom A).obj C)) i ⊗
        tateCohomology (Rep.res H.subtype A) (2 - i) ⟶
      tateCohomology (Rep.res H.subtype C) (i + (2 - i)) :=
  groupCohomology.tateCup (Rep.res H.subtype ((Rep.ihom A).obj C)) (Rep.res H.subtype A)
    (Rep.res H.subtype C) ((Rep.resFunctor H.subtype).map (evalPairing A C)) i (2 - i)

omit [DecidableEq G] in
/-- **Subgroup naturality of Tate–Nakayama** (`tn:nakayama-tate-naturality`).
Let `G`, `C`, `γ = [c]` and the `ℤ`-free `G`-module `A` be as in `tn:nakayama-tate`,
and let `H ⊆ G` be a subgroup, with restricted fundamental class `γ_H = res^G_H γ`
(a fundamental class for `C` over `H` by `tn:class-module-restriction`).  Then the
two naturality squares of the blueprint commute.

We encode the squares by their underlying cup-product identities in `Ĥ²(G, C)`;
applying the invariant map `inv` and the compatibility `inv_G ∘ cor = inv_H`
(`inv_G(cor x) = inv_H(x)`, from `cor^H_G γ_H = [G:H]γ`) turns each identity into
commutativity of the corresponding square of adjoint isomorphisms
`Ĥⁱ(-, Hom(A,C)) ≅ (Ĥ²⁻ⁱ(-, A))ᵛ`:

* (1) the **`res` / `cor∨` square** rests on the *swapped* projection formula
  `cor(res α̂ ∪ y) = α̂ ∪ cor y` (corestriction on the `A`-factor,
  `cup:res-cor-inf`(iv) with graded-commutativity `cup:tate`): for
  `α̂ ∈ Ĥⁱ(G, Hom(A,C))` and `y ∈ Ĥ²⁻ⁱ(H, A)`,
  `cor(res α̂ ∪_H y) = α̂ ∪_G cor y`;
* (2) the **`cor` / `res∨` square** rests on the projection formula
  `cor(α̂ ∪ res y) = cor α̂ ∪ y` (corestriction on the `Hom(A,C)`-factor,
  `cup:res-cor-inf`(iv)): for `α̂ ∈ Ĥⁱ(H, Hom(A,C))` and `y ∈ Ĥ²⁻ⁱ(G, A)`,
  `cor(α̂ ∪_H res y) = cor α̂ ∪_G y`.

Here `∪_G = nakayamaPairing`, `∪_H = nakayamaPairingRes`, `res = tateRes`,
`cor = tateCor`. -/
-- blueprint.tex tn:nakayama-tate-naturality (Lemma, subgroup naturality)
theorem tn_nakayama_tate_naturality (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (A : Rep ℤ G) [Module.Free ℤ A] (H : Subgroup G) [Finite ↥H] (i : ℤ) :
    -- (1) `res` / `cor∨` square: `cor(res α̂ ∪ y) = α̂ ∪ cor y`
    (∀ (α : ↥(tateCohomology ((Rep.ihom A).obj C) i))
        (y : ↥(tateCohomology (Rep.res H.subtype A) (2 - i))),
        (tateCor C H (i + (2 - i))).hom
            ((nakayamaPairingRes C A H i).hom
              ((tateRes ((Rep.ihom A).obj C) H i).hom α ⊗ₜ[ℤ] y)) =
          (nakayamaPairing C A i).hom (α ⊗ₜ[ℤ] (tateCor A H (2 - i)).hom y)) ∧
    -- (2) `cor` / `res∨` square: `cor(α̂ ∪ res y) = cor α̂ ∪ y`
    (∀ (α : ↥(tateCohomology (Rep.res H.subtype ((Rep.ihom A).obj C)) i))
        (y : ↥(tateCohomology A (2 - i))),
        (tateCor C H (i + (2 - i))).hom
            ((nakayamaPairingRes C A H i).hom
              (α ⊗ₜ[ℤ] (tateRes A H (2 - i)).hom y)) =
          (nakayamaPairing C A i).hom
            ((tateCor ((Rep.ihom A).obj C) H i).hom α ⊗ₜ[ℤ] y)) := by
  -- Length (~50 lines): necessary; two projection-formula squares, each a short rewrite chain
  -- through `tateCup` naturality (`Cup` lemmas); the shared degree cast is the only bookkeeping.
  -- `hC`, `hγ` are port-source statement hypotheses the projection-formula proof does not
  -- consume; binder names are statement text, so they are kept and marked used here.
  have _ := hC
  have _ := hγ
  refine ⟨?_, ?_⟩
  · -- (1) `res` / `cor∨` square: the *swapped* projection formula
    -- `cor(res α̂ ∪_H y) = α̂ ∪_G cor y`, with corestriction on the `A`-factor.
    -- Derived from `cup:res-cor-inf`(iv) (`tateCup_cor_proj`) after moving the
    -- `A`-factor to the front via graded-commutativity of the Tate cup product
    -- (`cup:tate`, `groupCohomology.tateCup_graded_comm`); the two commutativity signs
    -- `(-1)^{i(2-i)}` cancel.
    intro α y
    -- `D = Hom(A,C)`, `φ = evalPairing A C : D ⊗ A ⟶ C`,
    -- `ψ = (β_ A D).hom ≫ φ : A ⊗ D ⟶ C` the braided (swapped) pairing.
    -- Degree-cast compatibility of `tateCor` (as in `tateCor_hom_eqToHom_deg`):
    have corEq : ∀ {m n : ℤ} (h : m = n)
        (x : tateCohomology (Rep.res H.subtype C) m),
        (tateCor C H n).hom
            ((eqToHom (congrArg (tateCohomology (Rep.res H.subtype C)) h)).hom x)
          = (eqToHom (congrArg (tateCohomology C) h)).hom ((tateCor C H m).hom x) := by
      intro m n h x; subst h; simp only [eqToHom_refl, ModuleCat.id_apply]
    -- Restriction is a *braided* functor (it sends the `Rep`-braiding to the
    -- `Rep`-braiding: both have underlying `TensorProduct.comm`, `Rep.hom_braiding`)
    -- and is strictly monoidal on carriers; hence the restricted *swapped* pairing
    -- is the restriction of `ψ`.
    have hψ : (β_ (Rep.res H.subtype A)
            (Rep.res H.subtype ((Rep.ihom A).obj C))).hom
          ≫ (Rep.resFunctor H.subtype).map (evalPairing A C)
        = (Rep.resFunctor H.subtype).map
            ((β_ A ((Rep.ihom A).obj C)).hom ≫ evalPairing A C) := by
      apply Rep.hom_ext; rfl
    have deq : (2 - i) + i = i + (2 - i) := by ring
    unfold nakayamaPairing nakayamaPairingRes
    -- Move the `A`-factor to the front on both cup products by graded commutativity.
    rw [groupCohomology.tateCup_graded_comm ((Rep.ihom A).obj C) A C (evalPairing A C) i (2 - i),
      groupCohomology.tateCup_graded_comm (Rep.res H.subtype ((Rep.ihom A).obj C))
        (Rep.res H.subtype A)
        (Rep.res H.subtype C) ((Rep.resFunctor H.subtype).map (evalPairing A C)) i (2 - i),
      hψ]
    -- Push the scalar, composite and braiding through the underlying maps.
    simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply]
    -- Pull the sign `(-1)^{i(2-i)}` out of the (ℤ-linear) corestriction; reconcile the
    -- degree `eqToHom` with `tateCor`, then apply the projection formula
    -- `cup:res-cor-inf`(iv) on the leading `A`-factor.  Both sides share the sign.
    rw [LinearMap.map_smul, corEq deq,
      groupCohomology.tateCup_cor_proj A ((Rep.ihom A).obj C) C
        ((β_ A ((Rep.ihom A).obj C)).hom ≫ evalPairing A C) H (2 - i) i y α]
  · -- (2) `cor` / `res∨` square: direct application of the Tate-range projection
    -- formula `cup:res-cor-inf`(iv) with corestriction on the `Hom(A,C)`-factor.
    intro α y
    exact groupCohomology.tateCup_cor_proj ((Rep.ihom A).obj C) A C (evalPairing A C)
      H i (2 - i) α y

/-! ## The Tate–Nakayama theorem (tensor form) -/

/-- The **tensor-form cup map** of `tn:nakayama-tate` / `tn:nakayama-tate-tensor`:
cup-product with the fundamental class `γ = [c] ∈ Ĥ²(G, C)`,
`γ ∪ - : Ĥⁿ(G, A) ⟶ Ĥⁿ⁺²(G, A ⊗ C)`.  It is the Tate cup product `cup:tate`
for the braiding pairing `C ⊗ A ≅ A ⊗ C` (`β_ C A`), with the left cohomology
factor pinned to `γ` (`b ↦ γ ⊗ b`), followed by the degree normalisation
`2 + n = n + 2` (`eqToHom`).  The braiding puts the target in the form `A ⊗ C`
of the blueprint statement.  Defined as `gammaCupTensor` (which pins `γ` via the
left unitor and `whiskerRight (toSpanSingleton γ)`), staying on the ModuleCat
monoidal tensor instance and avoiding the `TensorProduct.mk` ℤ-module diamond;
the two phrasings agree by `nakayamaTensorMap_eq_gammaCupTensor`. -/
-- blueprint.tex tn:nakayama-tate (tensor form) / tn:nakayama-tate-tensor
noncomputable def nakayamaTensorMap (A : Rep ℤ G) (n : ℤ) :
    tateCohomology A n ⟶
      tateCohomology (A ⊗ C) (n + 2) :=
  gammaCupTensor C c A n

omit [DecidableEq G] in
/-- The scaffolded `nakayamaTensorMap` is definitionally the `gammaCupTensor`
cup map (both pin the fundamental class `γ = [c]` on the left factor of the Tate
cup product for the braiding pairing `β_ C A`, sending `b ↦ γ ⊗ b` before the
cup).  This equation lets the `IsIso` conclusion `tn_nakayama_tate_tensor` be
transported from `gammaCupTensor_isIso` (proved downstream in
`CFT/TateNakayama/TensorSes.lean`). -/
-- blueprint.tex tn:nakayama-tate-tensor (~L3939): the two γ-cup phrasings agree
theorem nakayamaTensorMap_eq_gammaCupTensor (A : Rep ℤ G) (n : ℤ) :
    nakayamaTensorMap C c A n = gammaCupTensor C c A n := rfl

-- `TateCohomology.tn_nakayama_tate_tensor` (**Tate–Nakayama theorem, tensor
-- form**, `tn:nakayama-tate` / `tn:nakayama-tate-tensor`, blueprint.tex ~L3939):
-- `IsIso (nakayamaTensorMap C c A n)` for a `ℤ`-free `A`.  Its proof
-- (tate-nakayama-9-2) is assembled in `CFT/TateNakayama/TensorSes.lean`, next to
-- `gammaCupTensor_isIso` (which lives there, downstream of the tensored short
-- exact sequences), via `nakayamaTensorMap_eq_gammaCupTensor`.

/-! ## Cohomological triviality of the tensored middle terms

(`tate-nakayama-4-3-1-2`.)  The middle terms of the two tensored short exact
sequences `eq:tn-ses1 ⊗ A`, `eq:tn-ses2 ⊗ A` are cohomologically trivial for a
`ℤ`-free `A`:

* `ℤ[G] ⊗ A = leftRegular ⊗ A` — `ℤ[G]` is induced (free), hence cohomologically
  trivial, and `- ⊗ A` preserves triviality for `ℤ`-free `A`
  (`triviality:hom-tensor` clause 3);
* `C(γ) ⊗ A = SplittingModule C c ⊗ A` — `C(γ)` is cohomologically trivial under
  the class-module hypotheses (`splittingModule_cohomologicallyTrivial_tfae`,
  `tn:cup-delta-gamma`(b)), and `- ⊗ A` preserves triviality.
-/

omit [Finite G] [DecidableEq G] in
/-- A `ℤ`-free `G`-module is `p`-torsion-free for every prime `p` (in particular
every prime dividing `#G`): multiplication by a nonzero integer is injective on a
free `ℤ`-module (no torsion).  This packages `[Module.Free ℤ B.V]` as the exact
load-bearing hypothesis `groupCohomology.PrimeTorsionFreeDvdOrder B` of
`triviality:hom-tensor` clause 3, without weakening it. -/
-- blueprint.tex triviality:hom-tensor (ℤ-free ⇒ p-torsion-free, clause 3 input)
theorem primeTorsionFreeDvdOrder_of_free (B : Rep ℤ G) [Module.Free ℤ B.V] :
    groupCohomology.PrimeTorsionFreeDvdOrder B := by
  intro p hp _
  have : Module.IsTorsionFree ℤ B.V := (Module.Free.chooseBasis ℤ B.V).isTorsionFree
  -- The `•` in `PrimeTorsionFreeDvdOrder` is the raw `ZSMul` action on `B.V` (since the rc3 bump),
  -- so go through `IsAddTorsionFree`; the `ℤ`-module structures agree (`Subsingleton`).
  have : IsAddTorsionFree B.V :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by convert (inferInstance : Module.IsTorsionFree ℤ B.V) using 2; exact Subsingleton.elim _ _)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact zsmul_right_injective hp0

omit [DecidableEq G] in
/-- An induced module is cohomologically trivial (`foundations:ind-acyclic` +
`triviality:two-degree`): induced ⇒ Tate-trivial (`groupCohomology.tateTrivial_of_isInduced`)
⇒ cohomologically trivial (`groupCohomology.cohomologicallyTrivial_iff_tateTrivial`). -/
-- blueprint.tex foundations:ind-acyclic + triviality:two-degree
theorem cohomologicallyTrivial_of_isInduced
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    {M : Rep.{0} ℤ G} (hM : TateCohomology.IsInduced M) :
    groupCohomology.CohomologicallyTrivial M := by
  rw [groupCohomology.cohomologicallyTrivial_iff_tateTrivial]
  exact groupCohomology.tateTrivial_of_isInduced hM

omit [DecidableEq G] in
/-- **`ℤ[G] ⊗ A` is cohomologically trivial** (middle term of `eq:tn-ses1 ⊗ A`).
`ℤ[G] = Rep.leftRegular ℤ G` is induced (free) — `Ind_G(ℤ) ≅ ℤ[G]`
(`TateCohomology.indTrivialIso`, general finite group) — hence cohomologically
trivial (`cohomologicallyTrivial_of_isInduced`), and
`- ⊗ A` preserves cohomological triviality for `ℤ`-free `A`
(`triviality:hom-tensor` clause 3,
`groupCohomology.cohomologicallyTrivial_tensor_of_primeTorsionFree`).  `[Module.Free ℤ A.V]`
is carried exactly and consumed via `primeTorsionFreeDvdOrder_of_free`. -/
-- blueprint.tex triviality:hom-tensor (induced `ℤ[G]`; clause 3, `- ⊗ A` preserves triviality)
theorem cohomologicallyTrivial_leftRegular_tensor
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (A : Rep ℤ G) [Module.Free ℤ A.V] :
    groupCohomology.CohomologicallyTrivial (Rep.leftRegular ℤ G ⊗ A) := by
  -- `ℤ[G] = Rep.leftRegular ℤ G` is induced: `Ind_G(ℤ) ≅ ℤ[G]` for finite `G`
  -- (`TateCohomology.indTrivialIso`, general group — not the cyclic-only
  -- `groupCohomology.isInduced_leftRegular`, which assumes `[CommGroup G]`).
  have hInd : TateCohomology.IsInduced (Rep.leftRegular ℤ G) :=
    (TateCohomology.isInduced_ind (Rep.trivial ℤ G ℤ)).of_iso
      TateCohomology.indTrivialIso.symm
  have hLR : groupCohomology.CohomologicallyTrivial (Rep.leftRegular ℤ G) :=
    cohomologicallyTrivial_of_isInduced hInd
  exact groupCohomology.cohomologicallyTrivial_tensor_of_primeTorsionFree (Rep.leftRegular ℤ G) A
    hLR (primeTorsionFreeDvdOrder_of_free A)

/-- **`C(γ) ⊗ A` is cohomologically trivial** (middle term of `eq:tn-ses2 ⊗ A`).
Under the class-module hypotheses `C(γ) = SplittingModule C c` is cohomologically
trivial (`splittingModule_cohomologicallyTrivial_tfae`, `tn:cup-delta-gamma`(b)),
and `- ⊗ A` preserves cohomological triviality for `ℤ`-free `A`
(`triviality:hom-tensor` clause 3,
`groupCohomology.cohomologicallyTrivial_tensor_of_primeTorsionFree`).  `[Module.Free ℤ A.V]`
is carried exactly and consumed via `primeTorsionFreeDvdOrder_of_free`. -/
-- blueprint.tex tn:cup-delta-gamma (b) + triviality:hom-tensor (clause 3)
theorem cohomologicallyTrivial_splittingModule_tensor
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
    (A : Rep ℤ G) [Module.Free ℤ A.V]
    (hC : IsClassModule C) (hγ : IsFundamentalClass C (tateClassOfCocycle C c)) :
    groupCohomology.CohomologicallyTrivial (SplittingModule C c ⊗ A) := by
  have hSM : groupCohomology.CohomologicallyTrivial (SplittingModule C c) :=
    ((splittingModule_cohomologicallyTrivial_tfae C c).out 2 1).mp
      (show IsClassModule C ∧ IsFundamentalClass C (tateClassOfCocycle C c) from ⟨hC, hγ⟩)
  exact groupCohomology.cohomologicallyTrivial_tensor_of_primeTorsionFree
    (SplittingModule C c) A hSM (primeTorsionFreeDvdOrder_of_free A)

end TateCohomology
