/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.HomLayerFinGen

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumn

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposRecon

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftRight


/-!
# Part 10: the `UNSurjHyp` provider for the `Hom(-,C)` dual SES of a free presentation

Blueprint `\label{dual:abstract}` part (i), **Step 1** (blueprint.tex ~8437–8465).
Given a finitely generated `ℤ`-free presentation `0 → R → F → A → 0` (`SA`) with
`SA.f : R ⟶ F` mono, and a coefficient module `C` whose per-layer universal norms
are divisible (`LayerUniversalNormsDivisible C`, `dual:abstract-hypotheses`), the
contravariant dual short complex

  `groupCohomology.dualSC SA C : 0 → Hom(A,C) → Hom(F,C) → Hom(R,C)`

has **surjective** universal-norm maps on a cofinal system of open normal `U`:

  `ClassFieldTheory.UNSurjHyp (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
      (groupCohomology.dualSC SA C).g`.

This is exactly the `hLCsurj` hypothesis consumed by the level-compact Tate
sequence of `dual-4-4`'s five-lemma engine (e.g. `ProfiniteCup/Compat.lean:4031`,
`CompatDeltaFstLC.lean`).

## Blueprint Step 1 argument

On the cofinal system of open normal `U` that fix `F` and `R` (so `F^U = F`,
`R^U = R`), the identity `rem:profinite-cup-fingen`
(`ContinuousCohomology.mem_layerUniversalNorms_homRep_iff`) gives

  `\UN_U Hom(F,C) = Hom(F, \UN_U C)` and `\UN_U Hom(R,C) = Hom(R, \UN_U C)`,

so the finite-layer norm map `N_U(j) : \UN_U Hom(F,C) → \UN_U Hom(R,C)` is exactly
precomposition-restriction `Hom(F, \UN_U C) → Hom(R, \UN_U C)` along `R ↪ F`.  This
map is **surjective** because `\UN_U C` is divisible, hence a `ℤ`-injective module
(`cf:tate-les-lc-surj`, `layerUniversalNorms_injective_module` — Baer over the PID
`ℤ`); the injective-module extension property extends any `R → \UN_U C` over the
mono `R ↪ F`.  This is the only place divisibility of the universal norms enters
Step 1; no `ℤ`-splitting of `R ↪ F` is used (and none is available when `A` has
torsion).

## Reuse

* `ContinuousCohomology.mem_layerUniversalNorms_homRep_iff(_mpr)` —
  `\UN_U Hom(M,C) = Hom(M, \UN_U C)`.
* `ClassFieldTheory.layerUniversalNorms_injective_module` — `\UN_U C` is `ℤ`-injective.
* `ClassFieldTheory.unNormImageMap`, `unNormImageMap_coe`, `fixedRepMap_val` — the
  finite-layer norm map on `\UN`.
* `pre_app_hom_apply` (`CofinalLayerHomTNNonposRecon`) — `MonoidalClosed.pre` acts by
  precomposition on internal-hom vectors.
-/

@[expose] public section

open CategoryTheory MonoidalClosed Representation
open ContinuousCohomology ClassFieldTheory TateCohomology

namespace ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- **Per-layer `\UN`-surjectivity of the dual `Hom(-,C)` map** (blueprint
`dual:abstract`(i) Step 1).  For a trivializing open normal `U` (fixing both `F`
and `R`), the finite-layer norm map
`N_U(j) : \UN_U Hom(F,C) → \UN_U Hom(R,C)` of the contravariant dual of a mono
`i : R ⟶ F` is surjective, because `\UN_U C` is `ℤ`-injective (divisibility) and
`i` is injective. -/
-- blueprint.tex dual:abstract(i) Step 1 (`Hom(F,\UN_U C) ↠ Hom(R,\UN_U C)` via `Ext¹_ℤ=0`)
theorem unNormImageSurjAt_pre_of_divisible
    (F R C : Rep ℤ G) (i : R ⟶ F)
    [Module.Finite ℤ R] [Module.Free ℤ R]
    [Module.Finite ℤ F] [Module.Free ℤ F]
    (hi : Function.Injective i.hom.toLinearMap)
    (hdiv : LayerUniversalNormsDivisible C)
    (U : OpenNormalSubgroup G)
    (hfixF : ∀ (m : ↑F) (g : (U.toSubgroup : Subgroup G)), F.ρ g m = m)
    (hfixR : ∀ (m : ↑R) (g : (U.toSubgroup : Subgroup G)), R.ρ g m = m) :
    UNNormImageSurjAt (homRep F C) (homRep R C) ((MonoidalClosed.pre i).app C) U := by
  -- Length (~75 lines): necessary — six genuine steps (forward identity, lift of `ψ` into
  -- `\UN_U C`, injective extension over `i`, `U`-fixedness, backward identity, the norm
  -- equation), each a few lines; the reusable pieces are already extracted
  -- (`mem_layerUniversalNorms_homRep_iff(_mpr)`, `layerUniversalNorms_injective_module`,
  -- `pre_app_hom_apply`). Not circular. A shorter step (2) via
  -- `LinearEquiv.ofInjective qcoe` ∘ `codRestrict` was tried and hits the
  -- `AddCommGroup.toIntModule` / `Submodule.module` diamond on `range qcoe`; the basis
  -- construction sidesteps it, so it stays.
  classical
  -- `\UN_U C` is a `ℤ`-injective module (divisibility ⟹ Baer over `ℤ`).
  have hInj : Module.Injective ℤ (layerUniversalNorms C U) :=
    layerUniversalNorms_injective_module hdiv U
  -- The coercion `\UN_U C ↪ C^U ↪ C` as a `ℤ`-linear map.
  let qcoe : (layerUniversalNorms C U) →ₗ[ℤ] ↑C :=
    (Representation.invariants (C.ρ.comp U.toSubgroup.subtype)).subtype ∘ₗ
      (layerUniversalNorms C U).subtype
  -- The underlying mono `i : R.V →ₗ F.V`.
  let iLM : (R : Rep ℤ G).V →ₗ[ℤ] (F : Rep ℤ G).V := i.hom.toLinearMap
  -- `ℤ`-bases of the free f.g. modules, for internal-hom extensionality.
  let bR : Module.Basis (Module.Free.ChooseBasisIndex ℤ ↑R) ℤ ↑R := Module.Free.chooseBasis ℤ ↑R
  let bF : Module.Basis (Module.Free.ChooseBasisIndex ℤ ↑F) ℤ ↑F := Module.Free.chooseBasis ℤ ↑F
  intro ψ
  -- (1) `ψ ∈ \UN_U Hom(R,C)` ⟹ `ψ` is valued in `\UN_U C` (forward of the identity).
  have hψval : ∀ m : ↑R, ValuedInLayerNorms C U (homApply R C ψ.val.val m) :=
    (mem_layerUniversalNorms_homRep_iff R C U hfixR ψ.val).mp ψ.property
  -- (2) On the `R`-basis, choose `\UN_U C`-preimages of `ψ`'s values, giving a
  -- linear map `g : R → \UN_U C` with `qcoe ∘ g = ψ` (both sides linear, agree on `bR`).
  have hcex : ∀ idx, ∃ q : ↥(layerUniversalNorms C U),
      qcoe q = homApply R C ψ.val.val (bR idx) := by
    intro idx
    obtain ⟨y, hy_mem, hy⟩ := (valuedInLayerNorms_iff C U _).mp (hψval (bR idx))
    exact ⟨⟨y, hy_mem⟩, hy⟩
  choose c hc using hcex
  let g : ↑R →ₗ[ℤ] ↥(layerUniversalNorms C U) :=
    (Finsupp.linearCombination ℤ c).comp bR.repr.toLinearMap
  have hg_basis : ∀ idx, g (bR idx) = c idx := by
    intro idx
    change (Finsupp.linearCombination ℤ c).comp bR.repr.toLinearMap (bR idx) = c idx
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, bR.repr_self,
      Finsupp.linearCombination_single]
    exact one_smul ℤ (c idx)
  have hqg : qcoe.comp g = (ψ.val.val : homLM R C) := by
    refine bR.ext (fun idx => ?_)
    rw [LinearMap.comp_apply, hg_basis]
    exact hc idx
  -- (3) Extend `g : R → \UN_U C` over the mono `i : R ↪ F` using `ℤ`-injectivity.
  obtain ⟨h, hh⟩ := hInj.out iLM hi g
  -- Internal-hom extensionality over the chosen bases (mirrors `HomLayerFinGen`).
  have hextR : ∀ f f' : ↑(homRep R C),
      (∀ idx, homApply R C f (bR idx) = homApply R C f' (bR idx)) → f = f' :=
    fun f f' hfg => bR.ext hfg
  have hextF : ∀ f f' : ↑(homRep F C),
      (∀ idx, homApply F C f (bF idx) = homApply F C f' (bF idx)) → f = f' :=
    fun f f' hfg => bF.ext hfg
  -- (4) The extended hom `φ = qcoe ∘ h : F → C`, valued in `\UN_U C`.
  let φlin : ↑F →ₗ[ℤ] ↑C := qcoe ∘ₗ h
  let φhom : ↑(homRep F C) := φlin
  have hφval : ∀ m : ↑F, ValuedInLayerNorms C U (homApply F C φhom m) := by
    exact fun m => (valuedInLayerNorms_iff C U _).mpr ⟨(h m).val, (h m).property, rfl⟩
  -- (5) `φhom` is `U`-fixed in `Hom(F,C)` (values in `C^U`, `U` fixes `F`).
  have hφfix : φhom ∈
      Representation.invariants ((homRep F C).ρ.comp U.toSubgroup.subtype) := by
    refine (Representation.mem_invariants _ _).mpr ?_
    rintro ⟨w, hw⟩
    refine hextF _ _ (fun idx => ?_)
    change homApply F C ((homRep F C).ρ w φhom) (bF idx) = homApply F C φhom (bF idx)
    rw [homApply_rho, hfixF (bF idx) ⟨w⁻¹, U.toSubgroup.inv_mem hw⟩]
    exact (Representation.mem_invariants _ _).mp (h (bF idx)).val.property ⟨w, hw⟩
  let φfix : ↥(Rep.quotientToInvariants (homRep F C) U.toSubgroup) := ⟨φhom, hφfix⟩
  have hφmem : φfix ∈ layerUniversalNorms (homRep F C) U :=
    mem_layerUniversalNorms_homRep_iff_mpr F C U hfixF φfix hφval
  -- (6) `N_U(j) φ = ψ`: reduce to the underlying-hom equality `φhom ∘ i = ψ`.
  have hj : ((MonoidalClosed.pre i).app C).hom φhom = (ψ.val.val : ↑(homRep R C)) := by
    refine hextR _ _ (fun idx => ?_)
    calc homApply R C (((MonoidalClosed.pre i).app C).hom φhom) (bR idx)
          = φlin (i.hom.toLinearMap (bR idx)) :=
            pre_app_hom_apply (X := C) i φlin (bR idx)
      _ = qcoe (h (iLM (bR idx))) := rfl
      _ = qcoe (g (bR idx)) := by rw [hh]
      _ = homApply R C ψ.val.val (bR idx) := LinearMap.congr_fun hqg (bR idx)
  refine ⟨⟨φfix, hφmem⟩, Subtype.ext ?_⟩
  -- explicit arguments: with `?A ?A'' ?j ?U` open, `rw` misses the pattern.
  rw [unNormImageMap_coe (homRep F C) (homRep R C) ((MonoidalClosed.pre i).app C) U]
  refine Subtype.ext ?_
  rw [fixedRepMap_val (homRep F C) (homRep R C) ((MonoidalClosed.pre i).app C) U]
  exact hj

/-- **`UNSurjHyp` provider for the dual `Hom(-,C)` SES of a free presentation**
(blueprint `dual:abstract`(i), Step 1).  For a finitely generated `ℤ`-free
presentation `0 → R → F → A → 0` (`SA`, `SA.f : R ⟶ F` mono) fixed by a common
open normal `U₀`, and a coefficient module `C` whose per-layer universal norms are
divisible, the contravariant dual complex `groupCohomology.dualSC SA C` has surjective norm
maps on the cofinal system `{U | U ≤ U₀}`.  This is the `hLCsurj` input of the
`dual-4-4` five-lemma engine.

The divisibility hypothesis `hdiv` is load-bearing (it makes `\UN_U C`
`ℤ`-injective, i.e. `Ext¹_ℤ(A, \UN_U C) = 0`); nothing else about `A` is used. -/
-- blueprint.tex dual:abstract(i) Step 1 (dual `Hom(-,C)` SES has surjective `\UN`-norms)
theorem unSurjHyp_dualSC_of_divisible
    (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁]
    [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂]
    (hmono : Function.Injective SA.f.hom.toLinearMap)
    (hdiv : LayerUniversalNormsDivisible C)
    (U₀ : OpenNormalSubgroup G)
    (hfixF : ∀ (m : ↑SA.X₂) (g : (U₀.toSubgroup : Subgroup G)), SA.X₂.ρ g m = m)
    (hfixR : ∀ (m : ↑SA.X₁) (g : (U₀.toSubgroup : Subgroup G)), SA.X₁.ρ g m = m) :
    UNSurjHyp (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
      (groupCohomology.dualSC SA C).g := by
  rw [UNSurjHyp]
  refine ⟨{U : OpenNormalSubgroup G | U ≤ U₀}, ?_, ?_⟩
  · -- cofinality: `U ⊓ U₀ ≤ U₀` and `≤ U`.
    exact fun U => ⟨U ⊓ U₀, Set.mem_ofPred.mpr inf_le_right, inf_le_left⟩
  · -- surjectivity at each `U ≤ U₀`; `(dualSC SA C).X₂ = Hom(F,C)`, `.X₃ = Hom(R,C)`,
    -- `.g = (pre SA.f).app C` (`dualSC` is `@[implicit_reducible]`).
    intro U hU
    have hle : (U.toSubgroup : Subgroup G) ≤ U₀.toSubgroup := fun x hx => hU hx
    exact unNormImageSurjAt_pre_of_divisible SA.X₂ SA.X₁ C SA.f hmono hdiv U
      (fun m g => hfixF m ⟨g.val, hle g.property⟩) (fun m g => hfixR m ⟨g.val, hle g.property⟩)

end ContinuousCohomology
