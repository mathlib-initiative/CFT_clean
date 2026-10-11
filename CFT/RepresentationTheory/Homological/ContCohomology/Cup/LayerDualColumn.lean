/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftRight

public import CFT.RepresentationTheory.Homological.TateCohomology.IhomShortExact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms


/-!
# Layer universal-norm dual columns are short exact when `N_U C` is divisible
(`prop:profinite-cup-compat-divisible-neg`, LAYER route)

For the negative branch of `prop:profinite-cup-compat` (clause `(v′-α)`) the
two-sided `δ`-cup identity is run **layerwise** at each finite layer `G/U` with
the fixed target the per-layer universal-norm module `N_U C =
ClassFieldTheory.layerUniversalNormsRep C U`. Running
`cup:delta-both-tate`(b) there requires the contravariant internal-Hom dual
column of the layer sequence,

  `0 → Hom(A″, N_U C) → Hom(A, N_U C) → Hom(A′, N_U C) → 0`   (`groupCohomology.dualSC SA (N_U C)`),

to be **short exact** — this is exactly the `hSD` hypothesis of
`groupCohomology.tateCup_delta_both_eval`.

The blueprint route to this exactness (`~6740–6760`) is: `N_U C` divisible
⟹ `N_U C` is an injective `ℤ`-module (Baer over a PID, already established as
`ClassFieldTheory.layerUniversalNorms_injective_module`) ⟹ the always
left-exact contravariant functor `Hom(-, N_U C)` is also right exact, so the dual
column is short exact. The right-exactness (surjectivity of
`Hom(A, N_U C) → Hom(A′, N_U C)` along the mono `A′ ↪ A`) is the level-compact
universal-norm surjectivity input of `cf:tate-les-lc`(i).

## Main declarations

* `groupCohomology.dualSC_shortExact_of_injective` — for any short exact `SA` and any
  target `C` whose underlying `k`-module is injective, the contravariant dual
  short complex `groupCohomology.dualSC SA C` is short exact. (Restatement of
  `TateCohomology.ihomShortComplex_shortExact_of_injective` in `dualSC` terms.)
* `groupCohomology.dualSC_layerUniversalNorms_shortExact` — the divisibility corollary:
  for a short exact layer sequence `SA` over `G/U` and `C` with
  `LayerUniversalNormsDivisible C`, the dual column
  `groupCohomology.dualSC SA (layerUniversalNormsRep C U)` is short exact.

blueprint.tex prop:profinite-cup-compat-divisible-neg (v′-α), cf:tate-les-lc (i)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed

namespace groupCohomology

universe u


variable {k G : Type u} [CommRing k] [Group G] [Finite G]

omit [Finite G] in
/-- **Short-exactness of the contravariant internal-Hom dual column into an
injective target.** For a short exact sequence `SA : 0 → A′ → A → A″ → 0` in
`Rep k G` and a target `C` whose underlying `k`-module is injective
(`hC : Module.Injective k C.V`), the contravariant dual short complex
`groupCohomology.dualSC SA C = 0 → Hom(A″, C) → Hom(A, C) → Hom(A′, C) → 0` is again short
exact.

This is `TateCohomology.ihomShortComplex_shortExact_of_injective` restated for
`groupCohomology.dualSC` (which is definitionally the reversed internal-Hom short complex
`ihomShortComplex SA C`, its maps being the same `MonoidalClosed.pre`
precompositions). It supplies the `hSD` hypothesis of `tateCup_delta_both_eval`
whenever the target is an injective module — in particular a divisible one. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg
-- (N_U C divisible ⇒ k-injective ⇒ dual column short exact)
-- blueprint.tex cup:delta-both-tate (b) (dual SES exactness hypothesis `hSD`)
theorem dualSC_shortExact_of_injective {SA : ShortComplex (Rep k G)}
    (hSA : SA.ShortExact) (C : Rep k G) (hC : Module.Injective k C.V) :
    (dualSC SA C).ShortExact :=
  TateCohomology.ihomShortComplex_shortExact_of_injective hSA C hC

omit [Finite G] in
/-- `groupCohomology.dualSC SA C` *is* the reversed internal-Hom short complex
`TateCohomology.ihomShortComplex SA C` (both are the `ShortComplex` record of
`(pre SA.g).app C`, `(pre SA.f).app C`): the intended unfolding point, so that
consumers transport `ihomShortComplex` results by `rw` instead of unfolding
`ihomShortComplex` (`dashboard/definitions/TateCohomology.ihomShortComplex.json`). -/
theorem dualSC_eq_ihomShortComplex (SA : ShortComplex (Rep k G)) (C : Rep k G) :
    dualSC SA C = TateCohomology.ihomShortComplex SA C := rfl

omit [Finite G] in
/-- **Consumed left-exact content of the contravariant dual short complex.**
The two-sided `δ`-cup identities of the negative branch `(v′-α)` of
`prop:profinite-cup-compat` never use short-exactness of the dual sequence
`dualSC SA C` in full: they consume only (a) the *mono* of the first map and
(b) *middle exactness*, both of which are left-exactness of the contravariant
functor `Hom(-, C)` and hold with **no** injectivity/divisibility hypothesis on
`C` (see `ihomShortComplex_mono_f`, `ihomShortComplex_functionExact`). Bundling
exactly this consumed content lets the `(v′-α)` / part-`(i)` statements avoid the
false `Ext¹_ℤ(A″,C)=0` obligation that a full `ShortExact` would force on torsion
`A`; the blueprint runs `(v′-α)` on the only-left-exact dual
(blueprint.tex:6286, :6998, Step 2 remark). -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (v′-α): only left-exactness consumed
structure DualLeftExact (SA : ShortComplex (Rep k G)) (C : Rep k G) : Prop where
  /-- The first map of the dual sequence is a monomorphism (from `SA.g` epi). -/
  mono_f : CategoryTheory.Mono (dualSC SA C).f
  /-- The dual sequence is exact at the middle term (from exactness of `SA`). -/
  exact : Function.Exact (dualSC SA C).f.hom (dualSC SA C).g.hom

omit [Finite G] in
/-- The consumed left-exact content of the dual sequence holds **unconditionally**
given only short-exactness of the *source* sequence `SA` (no hypothesis on `C`).
This is the constructor part-`(i)` / `(v′-α)` uses in place of proving
`(dualSC SA C).ShortExact`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (v′-α)
theorem dualLeftExact_of_shortExact_source {SA : ShortComplex (Rep k G)}
    (hSA : SA.ShortExact) (C : Rep k G) : DualLeftExact SA C where
  mono_f := by
    rw [dualSC_eq_ihomShortComplex]; exact TateCohomology.ihomShortComplex_mono_f hSA C
  exact := by
    rw [dualSC_eq_ihomShortComplex]; exact TateCohomology.ihomShortComplex_functionExact hSA C

omit [Finite G] in
/-- A full short-exact dual sequence (e.g. the divisible / injective-target case)
in particular supplies the consumed left-exact content. -/
theorem DualLeftExact.of_shortExact {SA : ShortComplex (Rep k G)} {C : Rep k G}
    (hSD : (dualSC SA C).ShortExact) : DualLeftExact SA C where
  mono_f := hSD.mono_f
  exact := TateCohomology.shortExact_function_exact hSD

section Layer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- **Layer universal-norm dual columns are short exact when `N_U C` is
divisible** (`prop:profinite-cup-compat-divisible-neg`, LAYER route). Let `U` be
an open normal subgroup of `G`, `SA : 0 → A′ → A → A″ → 0` a short exact sequence
in the residual category `Rep ℤ (G/U)`, and `C : Rep ℤ G` a coefficient module
whose per-layer universal norms are all divisible
(`hdiv : LayerUniversalNormsDivisible C`). Then the contravariant dual column at
the layer target `N_U C = layerUniversalNormsRep C U`,

  `0 → Hom(A″, N_U C) → Hom(A, N_U C) → Hom(A′, N_U C) → 0`   (`groupCohomology.dualSC SA (N_U C)`),

is short exact.

Divisibility of `N_U C` upgrades to injectivity of its underlying `ℤ`-module
(`layerUniversalNorms_injective_module`, Baer over the PID `ℤ`); the dual column
is then short exact by `dualSC_shortExact_of_injective`. The surjectivity on the
right (`Hom(A, N_U C) ↠ Hom(A′, N_U C)`) is the level-compact universal-norm
surjectivity input consumed by `cf:tate-les-lc`(i). -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (v′-α), LAYER route (~6740–6760)
-- blueprint.tex cf:tate-les-lc (i) (universal-norm surjectivity from divisibility)
theorem dualSC_layerUniversalNorms_shortExact (U : OpenNormalSubgroup G)
    {SA : ShortComplex (Rep ℤ (G ⧸ U.toSubgroup))} (hSA : SA.ShortExact)
    (C : Rep ℤ G) (hdiv : ClassFieldTheory.LayerUniversalNormsDivisible C) :
    (dualSC SA (ClassFieldTheory.layerUniversalNormsRep C U)).ShortExact := by
  refine dualSC_shortExact_of_injective hSA
    (ClassFieldTheory.layerUniversalNormsRep C U) ?_
  -- `N_U C` divisible ⟹ `ℤ`-injective (`layerUniversalNorms_injective_module`);
  -- the residual-`Rep` `ℤ`-module structure agrees with the submodule one
  -- (`ℤ`-module structures are subsingletons).
  have h := ClassFieldTheory.layerUniversalNorms_injective_module (A := C) hdiv U
  convert h using 2 <;> first | rfl | exact Subsingleton.elim _ _

/-- **Layerwise two-sided `δ`-cup identity at the target `N_U C`, both factors
lifted** (`prop:profinite-cup-compat-divisible-neg`, LAYER route). This is the
direct application of the finite two-sided combinator
`cup:delta-both-tate`(b) (`groupCohomology.tateCup_delta_both_eval`) to the layer
sequence `SA : 0 → A′ → A → A″ → 0` over the finite layer `G/U`, with fixed target
the per-layer universal-norm module `N_U C = layerUniversalNormsRep C U`.

For a short exact layer sequence `SA` in `Rep ℤ (G/U)` and `C : Rep ℤ G` with
all per-layer universal norms divisible (`hdiv : LayerUniversalNormsDivisible C`),
for **every** `p, q ∈ ℤ`, on `α̂ ∈ Ĥᵖ(G/U, Hom(A′, N_U C))` and
`α ∈ Ĥᵍ(G/U, A″)`,

  `(δα̂) ∪ α + (-1)ᵖ · α̂ ∪ (δα) = 0`   in `Ĥ^{p+q+1}(G/U, N_U C)`,

with `δα̂` the connecting map of the **dual** universal-norm column
`0 → Hom(A″, N_U C) → Hom(A, N_U C) → Hom(A′, N_U C) → 0` (`groupCohomology.dualSC SA (N_U C)`)
and `δα` the ordinary connecting map of `SA`. Both connecting-map terms are
produced because the dual column is short exact — this is exactly the `hSD`
hypothesis of `tateCup_delta_both_eval`, discharged here from the divisibility of
`N_U C` via `dualSC_layerUniversalNorms_shortExact` (`profinite-cup-10-1`).

Setting `p := m`, `q := q - 1` (so `δα̂ ∈ Ĥ^{m+1}` and `δα ∈ Ĥ^q`, target degree
`m + q`) recovers the layer identity `(δα̂_U) ∪ α_U + (-1)^m α̂_U ∪ (δα_U) = 0`
in `Ĥ²(G/U, N_U C)` (`m + q = 2`) used by the negative branch of
`prop:profinite-cup-compat`. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(b) (layer specialization, target N_U C)
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (v′-α), LAYER route (~6762–6790)
theorem tateCup_layerUniversalNorms_delta_both_eval (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)]
    {SA : ShortComplex (Rep ℤ (G ⧸ U.toSubgroup))} (hSA : SA.ShortExact)
    (C : Rep ℤ G) (hdiv : ClassFieldTheory.LayerUniversalNormsDivisible C)
    (p q : ℤ) :
    MonoidalCategory.tensorHom
          (TateCohomology.δ (dualSC_layerUniversalNorms_shortExact U hSA C hdiv) p)
          (𝟙 (tateCohomology SA.X₃ q)) ≫
        tateCup (dualSC SA (ClassFieldTheory.layerUniversalNormsRep C U)).X₁ SA.X₃
            (ClassFieldTheory.layerUniversalNormsRep C U)
            (evalPairing SA.X₃ (ClassFieldTheory.layerUniversalNormsRep C U))
            (p + 1) q ≫
          eqToHom (by rw [show ((p + 1) + q : ℤ) = p + (q + 1) by ring])
      + ((-1 : ℤ) ^ p.natAbs) •
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology
                (dualSC SA (ClassFieldTheory.layerUniversalNormsRep C U)).X₃ p))
              (TateCohomology.δ hSA q) ≫
            tateCup (dualSC SA (ClassFieldTheory.layerUniversalNormsRep C U)).X₃ SA.X₁
              (ClassFieldTheory.layerUniversalNormsRep C U)
              (evalPairing SA.X₁ (ClassFieldTheory.layerUniversalNormsRep C U))
              p (q + 1))
      = 0 := by
  -- Direct application of the finite combinator `tateCup_delta_both_eval`
  -- (`cup:delta-both-tate`(b)) to `SA` at `G/U` with target `N_U C`; the dual
  -- short-exactness hypothesis `hSD` is discharged from divisibility of `N_U C`.
  -- The `convert` reconciles the two definitionally-equal scalar actions on the
  -- morphism module (the `Linear ℤ` action of the general combinator vs. the
  -- generic ℤ-action that elaborates in this concrete-`ℤ` statement).
  have h := tateCup_delta_both_eval hSA (ClassFieldTheory.layerUniversalNormsRep C U)
    (dualSC_layerUniversalNorms_shortExact U hSA C hdiv) p q
  convert h using 2
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply]
  exact (int_smul_eq_zsmul _ _ _).symm

/-- **C-coefficient form of the layerwise two-sided `δ`-cup identity**
(`prop:profinite-cup-compat` (ii), finite-layer coefficient naturality). This is
the pushforward of `tateCup_layerUniversalNorms_delta_both_eval`
(`profinite-cup-10-3`) along the coefficient inclusion
`ι = layerUniversalNormsSubtype C U : N_U C ↪ C^U` (the underlying inclusion of
the per-layer universal-norm subrepresentation into the layer module
`C^U = fixedRep C U`).

Applying the coefficient functoriality of Tate cohomology
`(tateCohomologyFunctor _).map ι` to the `N_U C`-target identity and moving it
through both `tateCup`s by the finite coefficient-naturality of the Tate cup
(`IsTateCup.functorial`, with `fA = fB = 𝟙`, `fC = ι`), the identity re-reads
with **target coefficients in `C^U`**: for all `p, q ∈ ℤ`,

  `(δα̂) ∪ α + (-1)ᵖ · α̂ ∪ (δα) = 0`   in `Ĥ^{p+(q+1)}(G/U, C^U)`,

where both cups now land in `C^U` through the composite pairing
`evalPairing SA.Xᵢ (N_U C) ≫ ι : Hom(Aᵢ, N_U C) ⊗ Aᵢ ⟶ C^U`. The two connecting
maps `δα̂` (of the dual universal-norm column `dualSC SA (N_U C)`) and `δα` (of
`SA`) are unchanged, and the first (`Hom(-, -)`) factor still lives over the
universal-norm Hom modules `Hom(Aᵢ, N_U C)`, which the final assembly re-reads as
`UN_U(Hom(Aᵢ, C))` via `rem:profinite-cup-fingen`
(`mem_layerUniversalNorms_homRep_iff`, `profinite-cup-10-2`).

Setting `p := m`, `q := q - 1` recovers the target-degree-`2` layer identity
(`m + q = 2`) consumed by the mixed-regime layer→profinite assembly
(`profinite-cup-10-5-3`). -/
-- blueprint.tex prop:profinite-cup-compat (ii) (finite-layer coefficient naturality)
-- blueprint.tex cup:delta-both-tate (b) (layer specialization, coefficient push N_U C ↪ C^U)
-- blueprint.tex rem:profinite-cup-fingen (first-factor re-reading, consumed downstream)
theorem tateCup_layerUniversalNorms_delta_both_eval_pushC (U : OpenNormalSubgroup G)
    [Finite (G ⧸ U.toSubgroup)]
    {SA : ShortComplex (Rep ℤ (G ⧸ U.toSubgroup))} (hSA : SA.ShortExact)
    (C : Rep ℤ G) (hdiv : ClassFieldTheory.LayerUniversalNormsDivisible C)
    (p q : ℤ) :
    MonoidalCategory.tensorHom
          (TateCohomology.δ (dualSC_layerUniversalNorms_shortExact U hSA C hdiv) p)
          (𝟙 (tateCohomology SA.X₃ q)) ≫
        tateCup (dualSC SA (ClassFieldTheory.layerUniversalNormsRep C U)).X₁ SA.X₃
            (Rep.quotientToInvariants C U.toSubgroup)
            (evalPairing SA.X₃ (ClassFieldTheory.layerUniversalNormsRep C U) ≫
              ClassFieldTheory.layerUniversalNormsSubtype C U)
            (p + 1) q ≫
          eqToHom (by rw [show ((p + 1) + q : ℤ) = p + (q + 1) by ring])
      + ((-1 : ℤ) ^ p.natAbs) •
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology
                (dualSC SA (ClassFieldTheory.layerUniversalNormsRep C U)).X₃ p))
              (TateCohomology.δ hSA q) ≫
            tateCup (dualSC SA (ClassFieldTheory.layerUniversalNormsRep C U)).X₃ SA.X₁
              (Rep.quotientToInvariants C U.toSubgroup)
              (evalPairing SA.X₁ (ClassFieldTheory.layerUniversalNormsRep C U) ≫
                ClassFieldTheory.layerUniversalNormsSubtype C U)
              p (q + 1))
      = 0 := by
  -- Abbreviations: the universal-norm module and the coefficient inclusion
  -- `ι : N_U C ↪ C^U`; the target degree is `d = p+(q+1)`.
  set NC := ClassFieldTheory.layerUniversalNormsRep C U
  set ι := ClassFieldTheory.layerUniversalNormsSubtype C U
  -- The finite coefficient-naturality of the Tate cup (`IsTateCup.functorial`)
  -- with `fA = fB = 𝟙`, `fC = ι`, pushing each `tateCup` from `N_U C` into `C^U`.
  have hfun : ∀ (A B : Rep ℤ (G ⧸ U.toSubgroup)) (φ : A ⊗ B ⟶ NC) (a b : ℤ),
      tateCup A B NC φ a b ≫ (tateCohomologyFunctor (a + b)).map ι
        = tateCup A B (Rep.quotientToInvariants C U.toSubgroup) (φ ≫ ι) a b := by
    intro A B φ a b
    have h := (tateCup_isTateCup (k := ℤ) (G := G ⧸ U.toSubgroup)).functorial
      (𝟙 A) (𝟙 B) ι φ (φ ≫ ι)
      (by rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]) a b
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp] at h
    exact h.symm
  -- Push the `N_U C`-target identity (`profinite-cup-10-3`) forward along `ι`,
  -- distributing over `+`, `•`, `0`.
  have hc := congrArg (· ≫ (tateCohomologyFunctor (p + (q + 1))).map ι)
    (tateCup_layerUniversalNorms_delta_both_eval U hSA C hdiv p q)
  simp only [Preadditive.add_comp, Linear.smul_comp, Limits.zero_comp, Category.assoc] at hc
  -- Rewrite both `C^U` cups of the goal as their `N_U C` cup followed by `ι` (`hfun`)
  -- and commute the degree bridge `eqToHom` past `ι` (`eqToHom_naturality`).
  rw [← hfun _ _ _ (p + 1) q, ← hfun _ _ _ p (q + 1)]
  simp only [Category.assoc]
  rw [eqToHom_naturality (fun d => (tateCohomologyFunctor d).map ι)
    (by ring : (p + 1) + q = p + (q + 1))]
  exact hc

end Layer

end groupCohomology
