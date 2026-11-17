/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerShortExact

public import CFT.RepresentationTheory.Homological.ContCohomology.TateLayerDeltaSquare

public import CFT.RepresentationTheory.Homological.ContCohomology.TateProfiniteNormMult

public import CFT.RepresentationTheory.Homological.ContCohomology.PadicKrull

public import CFT.RepresentationTheory.Homological.ContCohomology.TateDeltaDeflationNegOne

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import CFT.RepresentationTheory.Homological.TateCohomology.InflationRestriction

public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.CategoryTheory.Abelian.Exact
-- BUMP (bump-final-green-16): E.8 family — `IsColimit.eq_iff'` lives here and the module is no
-- longer re-exported through CFT's import closure at `b0df0c4b`.
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-!
# Part 7: the negative/integral profinite Tate connecting map `δ` (`i ≤ -1`)

For a short exact sequence `S : 0 → A' → A → A'' → 0` of discrete `G`-modules and
`i ≤ -1` (so both `i` and `i+1` are `≤ 0`, and `tateProfinite` is the deflation
limit on both sides), this module builds the integral-range profinite Tate
connecting homomorphism

  `tateProfiniteδNeg S hS U₀ h₁ h₂ h₃ i hi :`
  `  tateProfinite S.X₃ i ⟶ tateProfinite S.X₁ (i+1)`,

faithful to the blueprint construction of `profinite-cohom:tate-les`
(blueprint.tex ~L5531–5595). The map is assembled from the finite-layer Tate
boundaries `TateCohomology.δ (layerShortExact … V) i` at each layer `G/V`,
i.e. `Ĥⁱ(G/V, A''^V) ⟶ Ĥⁱ⁺¹(G/V, A'^V)`. These only exist once the fixed-point
sequence is short exact at the layer, which holds below a trivializing open
normal `U₀` (`profinite-cohom-5-2-3`). We therefore work over the **trivializing
cofinal subsystem** `{V ≤ U₀}` and transport to the full deflation limit via the
cofinality isomorphism `Functor.Initial.limitIso`.

SEAM-SCOPE GUARD: the integral sequence terminates at `Ĥ⁰(G, A'')`; there is
**no** integral `Ĥ⁰(G,A'') → H¹(G,A')` boundary here. The requirement `i ≤ -1`
(so `i+1 ≤ 0`) enforces this: the integral `δ` never lands in a positive degree.

## Main definitions

* `ContinuousCohomology.trivializingIncl_initial` — the trivializing subsystem
  `{V ≤ U₀}` is *initial* in `OpenNormalSubgroup G` (the deflation limit poset),
  as a coreflective (meet-with-`U₀`) subcategory. Consumed by `limitIso`.
* `ContinuousCohomology.tateProfiniteConnectingNatTrans` — the natural
  transformation of the restricted deflation inverse systems
  `(trivializingIncl U₀) ⋙ tateProfiniteDiagram A'' i ⟶ (…) ⋙ tateProfiniteDiagram A' (i+1)`
  whose `V`-component is the finite-layer boundary `TateCohomology.δ (layerShortExact … V) i`.
* `ContinuousCohomology.tateProfiniteδNeg` — the connecting map itself.

## Main results

* `tateProfiniteδNeg_comp_π` — compatibility with the limit projections: for
  `V ≤ U₀`, `δ ≫ π_V = π_V ≫ (finite-layer boundary at V)`.

The genuinely new compatibility (that the finite-layer boundaries commute with
the deflation transitions `tateProfiniteTransition`, i.e. the `naturality` of the
restricted natural transformation) is proved in
`tateProfiniteConnectingNatTrans` (closing `profinite-cohom-5-2-1-1`) from the
deflation and compatible-pair δ-compatibilities.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology
open scoped ChangeOfRings

namespace ContinuousCohomology

universe u

section Connecting

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Abstract compatibility of the cofinality iso with the limit projections
(`inv` side): `(limitIso F G).inv ≫ limit.π (F ⋙ G) j = limit.π G (F.obj j)`. -/
private theorem limitIso_inv_pi {C D E : Type*} [Category.{u} C] [Category.{u} D]
    [Category.{u} E] (F : C ⥤ D) [F.Initial] (G : D ⥤ E) [HasLimit G] (j : C) :
    (Functor.Initial.limitIso F G).inv ≫ limit.π (F ⋙ G) j = limit.π G (F.obj j) := by
  rw [Functor.Initial.limitIso_inv, limit.pre_π]

/-- Abstract compatibility of the cofinality iso with the limit projections
(`hom` side): `(limitIso F G).hom ≫ limit.π G (F.obj j) = limit.π (F ⋙ G) j`. -/
private theorem limitIso_hom_pi {C D E : Type*} [Category.{u} C] [Category.{u} D]
    [Category.{u} E] (F : C ⥤ D) [F.Initial] (G : D ⥤ E) [HasLimit G] (j : C) :
    (Functor.Initial.limitIso F G).hom ≫ limit.π G (F.obj j) = limit.π (F ⋙ G) j := by
  rw [← Iso.eq_inv_comp]
  exact (limitIso_inv_pi F G j).symm

-- `trivializingIncl_initial` (the trivializing subsystem is initial for the
-- deflation limit) is now provided by `ContinuousCohomology.LayerShortExact`;
-- we reuse it here rather than redeclaring it.

/-- The **restricted deflation inverse system** for `A` at degree `i ≤ 0`: the
composite `(trivializingIncl U₀) ⋙ tateProfiniteDiagram A i hi`, i.e. the
deflation system `V ↦ Ĥⁱ(G/V, A^V)` cut down to the trivializing subsystem
`{V ≤ U₀}`. Its limit is canonically the full deflation limit
`tateProfinite A i` (via `trivializingIncl_initial` and `Functor.Initial.limitIso`). -/
-- blueprint.tex profinite-cohom:tate-les (the deflation system on `{V ⊆ U₀}`)
noncomputable abbrev restrictedTateDiagram (A : Rep k G) (U₀ : OpenNormalSubgroup G)
    (i : ℤ) (hi : i ≤ 0) : {V : OpenNormalSubgroup G // V ≤ U₀} ⥤ ModuleCat.{u} k :=
  trivializingIncl U₀ ⋙ tateProfiniteDiagram A i hi

set_option backward.isDefEq.respectTransparency.types false in
/-- **The connecting natural transformation on the trivializing subsystem.** For
a short exact sequence `S` of `G`-modules with `U₀` fixing all three modules, and
`i ≤ -1` (so both `i ≤ 0` and `i+1 ≤ 0`), the `V`-component (for `V ≤ U₀`) is the
finite-layer Tate boundary `TateCohomology.δ (layerShortExact … V) i :`
`Ĥⁱ(G/V, A''^V) ⟶ Ĥⁱ⁺¹(G/V, A'^V)`.

The `naturality` — that these layer boundaries commute with the deflation
transitions `tateProfiniteTransition` (the one genuinely new compatibility
flagged in `profinite-cohom:tate-les-mathlib`) — is proved here by combining
the deflation δ-compatibility `tateδ_comp_deflation` (`profinite-cohom-5-2-1-1-1`)
with the compatible-pair δ-compatibility
`tateCohomologyIsoOfCompatiblePair_δ_naturality` (`profinite-cohom-5-2-1-1-2`),
mirroring `tateProfiniteDiagramNatTrans.naturality`. -/
-- blueprint.tex profinite-cohom:tate-les (the finite-layer boundaries assemble into a nat. transf.)
-- Length (l30-1): the `naturality` proof is ~50 lines. Necessary? Mostly: half of it is the
-- short-exactness `hT'` of the double-fixed sequence `(S^V)^{U/V}`, transported from `S^U`
-- along `infTransCoeffLinearEquiv`; the rest is two cited lemmas (`tateδ_comp_deflation`,
-- `tateCohomologyIsoOfCompatiblePair_δ_naturality`). Extraction candidate: `hT'` is a fact
-- about `layerShortExact` alone (a `layerShortExact_quotOfQuot` lemma in `LayerShortExact`); not
-- done here since this is its only consumer. The `rfl` unfoldings `hA`/`hB` were replaced by
-- `tateProfiniteTransition_eq`. Strategy: direct, not circular.
noncomputable def tateProfiniteConnectingNatTrans (S : ShortComplex (Rep k G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : i ≤ -1) :
    restrictedTateDiagram S.X₃ U₀ i (by omega) ⟶
      restrictedTateDiagram S.X₁ U₀ (i + 1) (by omega) where
  app V := TateCohomology.δ
    (layerShortExact S hS U₀ h₁ h₂ h₃ V.1 V.2) i
  naturality := by
    intro V U φ
    -- `φ : V ⟶ U` in the down-set poset gives `V.1 ≤ U.1` (and `U.1 ≤ U₀`).
    have hVU : (V.1 : Subgroup G) ≤ (U.1 : Subgroup G) := fun _ hx => (leOfHom φ) hx
    set P : Subgroup (G ⧸ (V.1 : Subgroup G)) :=
      quotOfQuot (V.1 : Subgroup G) (U.1 : Subgroup G) with hP
    -- The double-fixed layer sequence `(S^V)^{U/V}` is short exact: below `U₀`
    -- the action of `U` is trivial, so it is isomorphic (identity on underlying
    -- vectors, via `infTransCoeffLinearEquiv`) to the `U`-layer sequence `S^U`,
    -- which is short exact by `layerShortExact` at `U`.
    have hU := layerShortExact S hS U₀ h₁ h₂ h₃ U.1 U.2
    have hT' : (((S.map
        (Rep.quotientToInvariantsFunctor (k := k) (V.1 : Subgroup G))).map
        (Rep.quotientToInvariantsFunctor (k := k) P))).ShortExact := by
      have hUM := hU.map_of_exact
        (forget₂ (Rep k (G ⧸ (U.1 : Subgroup G))) (ModuleCat k))
      apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
        (forget₂ _ (ModuleCat k))
      refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
        (TateCohomology.infTransCoeffLinearEquiv S.X₁ (V.1 : Subgroup G)
          (U.1 : Subgroup G) hVU).symm.toModuleIso
        (TateCohomology.infTransCoeffLinearEquiv S.X₂ (V.1 : Subgroup G)
          (U.1 : Subgroup G) hVU).symm.toModuleIso
        (TateCohomology.infTransCoeffLinearEquiv S.X₃ (V.1 : Subgroup G)
          (U.1 : Subgroup G) hVU).symm.toModuleIso ?_ ?_) hUM
      · apply ModuleCat.hom_ext; ext x; exact Subtype.ext (Subtype.ext rfl)
      · apply ModuleCat.hom_ext; ext x; exact Subtype.ext (Subtype.ext rfl)
    -- Reduce the naturality square (of the restricted diagram) to the deflation
    -- transitions and the finite-layer boundaries.
    change tateProfiniteTransition S.X₃ hVU i (by omega)
        ≫ TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U.1 U.2) i
      = TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V.1 V.2) i
        ≫ tateProfiniteTransition S.X₁ hVU (i + 1) (by omega)
    -- (a) `TateCohomology.δ` commutes with `deflation` (profinite-cohom-5-2-1-1-1).
    have l1 := tateδ_comp_deflation (layerShortExact S hS U₀ h₁ h₂ h₃ V.1 V.2) P hT' i hi
    -- (b) `TateCohomology.δ` commutes with the compatible-pair Tate iso
    -- (profinite-cohom-5-2-1-1-2), instantiated at the third-isomorphism pair.
    have l2 := TateCohomology.tateCohomologyIsoOfCompatiblePair_δ_naturality
      (QuotientGroup.quotientQuotientEquivQuotient (V.1 : Subgroup G) (U.1 : Subgroup G) hVU).symm
      (layerShortExact S hS U₀ h₁ h₂ h₃ U.1 U.2) hT'
      (TateCohomology.infTransCoeffIso S.X₁ (V.1 : Subgroup G) (U.1 : Subgroup G) hVU)
      (TateCohomology.infTransCoeffIso S.X₂ (V.1 : Subgroup G) (U.1 : Subgroup G) hVU)
      (TateCohomology.infTransCoeffIso S.X₃ (V.1 : Subgroup G) (U.1 : Subgroup G) hVU)
      (infTransCoeffIso_hom_naturality S.X₁ S.X₂ S.f hVU)
      (infTransCoeffIso_hom_naturality S.X₂ S.X₃ S.g hVU) i
    -- Unfold both deflation transitions to `deflation ≫ (compatible-pair iso).hom`.
    rw [tateProfiniteTransition_eq, tateProfiniteTransition_eq, Category.assoc]
    -- `erw`: `rw [l2]` fails ("did not find an occurrence"): `l2`'s left side is stated on
    -- the double-fixed sequence `(S.map _).map _` of `hT'`, the goal's on the
    -- `Rep.quotientToInvariants` objects of `layerShortExact`; they agree only up to unfolding
    -- `Rep.quotientToInvariantsFunctor`. After `l2`, `rw [← Category.assoc]` fails the same way.
    erw [l2, ← Category.assoc, ← l1, Category.assoc]

-- Transparent wrapper: the `NatTrans` whose components are Mathlib's `TateCohomology.δ` of the
-- layer short exact sequences (naturality is a proof field); tagged so that its consumers
-- typecheck without a
-- transparency seam (PORT_STANDARD §2/§5; task port-profinitecohomology-l32-1).
attribute [implicit_reducible] tateProfiniteConnectingNatTrans

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem tateProfiniteConnectingNatTrans_app (S : ShortComplex (Rep k G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : i ≤ -1)
    (V : {V : OpenNormalSubgroup G // V ≤ U₀}) :
    (tateProfiniteConnectingNatTrans S hS U₀ h₁ h₂ h₃ i hi).app V
      = TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V.1 V.2) i := rfl

/-- **The negative/integral profinite Tate connecting homomorphism** `δ`
(`\label{profinite-cohom:tate-les}`), for `i ≤ -1`:
`δ : Ĥⁱ(G, A'') ⟶ Ĥⁱ⁺¹(G, A')`.

Both `tateProfinite S.X₃ i` and `tateProfinite S.X₁ (i+1)` are deflation limits
(`i ≤ 0`, `i+1 ≤ 0`). We identify each with the limit over the trivializing
subsystem `{V ≤ U₀}` via the cofinality isomorphism
`Functor.Initial.limitIso`, and take the map of limits `limMap` of the
finite-layer-boundary natural transformation `tateProfiniteConnectingNatTrans`. -/
-- blueprint.tex profinite-cohom:tate-les (integral connecting map `δ`, `i ≤ -1`)
-- `@[implicit_reducible]`: a transparent wrapper — the composite of the known maps
-- `eqToHom ≫ limitIso.inv ≫ limMap ≫ limitIso.hom ≫ eqToHom` (as `tateProfiniteδPos`).
@[implicit_reducible]
noncomputable def tateProfiniteδNeg (S : ShortComplex (Rep k G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : i ≤ -1) :
    tateProfinite S.X₃ i ⟶ tateProfinite S.X₁ (i + 1) :=
  eqToHom (tateProfinite_of_nonpos S.X₃ i (by omega))
    ≫ (Functor.Initial.limitIso (trivializingIncl U₀)
        (tateProfiniteDiagram S.X₃ i (by omega))).inv
    ≫ limMap (tateProfiniteConnectingNatTrans S hS U₀ h₁ h₂ h₃ i hi)
    ≫ (Functor.Initial.limitIso (trivializingIncl U₀)
        (tateProfiniteDiagram S.X₁ (i + 1) (by omega))).hom
    ≫ eqToHom (tateProfinite_of_nonpos S.X₁ (i + 1) (by omega)).symm

omit [TotallyDisconnectedSpace G] in
/-- **Compatibility with the limit projections.** For `V ≤ U₀`, projecting the
target to the layer `Ĥⁱ⁺¹(G/V, A'^V)` after `δ` equals applying the finite-layer
Tate boundary after projecting the source to `Ĥⁱ(G/V, A''^V)`:
`δ ≫ π_V = π_V ≫ TateCohomology.δ (layerShortExact … V) i`. Mirror of
`tateProfiniteMap_comp_π`. -/
-- blueprint.tex profinite-cohom:tate-les (`δ` compatible with the layer projections `π`)
-- Length (l30-1): ~50 lines, of which the statement-restating `key` is most. Necessary: the
-- limit-projection bookkeeping (`limitIso`, `limMap_π`, two `eqToHom`s) has no shorter API
-- form here; mirrors `tateProfiniteMap_comp_π`. No extraction beyond `limitIso_inv_pi`
-- (already private above). Not circular.
theorem tateProfiniteδNeg_comp_π (S : ShortComplex (Rep k G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : i ≤ -1)
    (V : {V : OpenNormalSubgroup G // V ≤ U₀}) :
    tateProfiniteδNeg S hS U₀ h₁ h₂ h₃ i hi ≫ tateProfiniteπ S.X₁ (i + 1) (by omega) V.1
      = tateProfiniteπ S.X₃ i (by omega) V.1
        ≫ TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V.1 V.2) i := by
  -- Helper: the restricted-limit projection through `limitIso`, at the layer `V`.
  have key : (Functor.Initial.limitIso (trivializingIncl U₀)
        (tateProfiniteDiagram S.X₃ i (by omega))).inv
      ≫ limMap (tateProfiniteConnectingNatTrans S hS U₀ h₁ h₂ h₃ i hi)
      ≫ (Functor.Initial.limitIso (trivializingIncl U₀)
          (tateProfiniteDiagram S.X₁ (i + 1) (by omega))).hom
      ≫ limit.π (tateProfiniteDiagram S.X₁ (i + 1) (by omega))
          ((trivializingIncl U₀).obj V)
      = limit.π (tateProfiniteDiagram S.X₃ i (by omega)) ((trivializingIncl U₀).obj V)
        ≫ TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V.1 V.2) i := by
    -- Reassociate and contract `limitIso.inv ≫ limit.π` *before* unfolding the component
    -- (`tateProfiniteConnectingNatTrans_app`): while the component is still `.app V` the composite
    -- is type-correct at `.implicit` transparency, so plain `rw` matches.
    -- Mathlib v4.36: the final `rw` now closes the statement's spelling gap
    -- (`(tateProfiniteDiagram _ _ _).obj` vs the `(S.map (quotientToInvariantsFunctor _ _)).X₁`
    -- objects of `TateCohomology.δ`) by its own terminal `rfl`; the former explicit `rfl` is
    -- redundant.
    rw [limitIso_hom_pi, limMap_π, ← Category.assoc, limitIso_inv_pi,
      tateProfiniteConnectingNatTrans_app]
  rw [tateProfiniteδNeg, tateProfiniteπ, tateProfiniteπ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg
    (fun m => eqToHom (tateProfinite_of_nonpos S.X₃ i (by omega)) ≫ m) key

end Connecting

section PadicTarget

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The `p`-primary / `⊗ ℤ_p` target of the profinite Tate objects**
(`Ĥⁱ(G,A)(p)` of blueprint `profinite-cohom:tate-les`).

Every `δ_p` branch of `profinite-cohom-5-2-2` needs a single codomain category
so that `δ_p` is an honest morphism. We render the blueprint's `p`-primary part
`Ĥⁱ(G,A)(p)` as `Ĥⁱ(G,A) ⊗ ℤ_p`, i.e. `ModuleCat.extendScalars` along the
canonical `ℤ → ℤ_[p]`, applied to the integral Tate object
`tateProfinite A i` (coefficient ring `k = ℤ`).

Rationale for `⊗ ℤ_p` over `AddCommGroup.primaryComponent`:

* the codomain must be one fixed category (`ModuleCat ℤ_[p]`) so that `δ_p` is a
  morphism, whereas `primaryComponent` lives in `ModuleCat ℤ`;
* `UniversalNorms.lean` (`colim_p_primary`) already renders the `p`-primary part
  as `extendScalars (Int.castRingHom ℤ_[p])` and proves it commutes with
  filtered colimits, so this is the model consumed by the `i ≥ 1` branch;
* `profinite-cohom:topology`(ii)
  (`tateProfiniteZero_primaryComponent_iso`) bridges `primaryComponent` with
  `⊗ ℤ_p`, so the `⊗ ℤ_p` model is the one every downstream branch expects.

Reuses `ModuleCat.extendScalars` from Mathlib (no local tensoring). -/
-- blueprint.tex profinite-cohom:tate-les (the `p`-primary codomain `Ĥⁱ(G,A)(p) = ⊗ ℤ_p`)
-- blueprint.tex profinite-cohom:topology (ii) (`Ĥ⁰(p) ≅ A^G ⊗ ℤ_p`; the `⊗ ℤ_p` bridge)
@[implicit_reducible]
noncomputable def tateProfinitePadic (A : Rep ℤ G) (p : ℕ) [Fact p.Prime]
    (i : ℤ) : ModuleCat ℤ_[p] :=
  (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj (tateProfinite A i)

omit [TotallyDisconnectedSpace G] in
/-- The `p`-primary target functor is the extension of scalars applied to the
integral Tate object, by definition. Exposed as the rewrite consumers use to
transport morphisms from `tateProfinite` to `tateProfinitePadic`. -/
theorem tateProfinitePadic_def (A : Rep ℤ G) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    tateProfinitePadic A p i
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj (tateProfinite A i) :=
  rfl

/-- **The correct degree-`0` `p`-primary Tate target** (`profinite-cohom:topology`(ii),
blueprint.tex ~5461-5489, with the profinite convention `A(p) = varprojlim_i A_i(p)`,
~5359-5360).

The generic target `tateProfinitePadic A p i = (tateProfinite A i) ⊗ ℤ_p` is the
faithful object ONLY for `i ≥ 1`, where `tateProfinite A i` is a *filtered
colimit* and `⊗ ℤ_p` commutes with it (`UniversalNorms.colim_p_primary`). At
`i = 0` the integral Tate object is an *inverse limit*
(`tateProfinite A 0 ≃+ invLim (normFiltration A)`, `tateProfinite_zero_addEquiv_invLim`),
with which neither `⊗ ℤ_p` nor `AddCommGroup.primaryComponent` commutes; both
abstract renderings disagree with the blueprint value at `i = 0`.

COUNTEREXAMPLE (recorded at `TateProfiniteZeroInvLim.lean` L603-645): for
`A^G = ℤ`, `tateProfinite A 0 ≃+ ℤ_p` (torsion-free profinite completion), so
`tateProfinitePadic A p 0 ≃ ℤ_p ⊗_ℤ ℤ_[p] ≠ ℤ_[p]`, whereas the blueprint value
is `A^G ⊗ ℤ_p = ℤ_[p] = invLimPrimary (normFiltration A) p`. Only the
`invLimPrimary`/`A^G ⊗ ℤ_p` model is faithful at `i = 0`.

We render the faithful degree-`0` target as `A^G ⊗ ℤ_p`, i.e. `extendScalars`
along `ℤ → ℤ_[p]` applied to the *invariants* `A^G = (Rep.invariantsFunctor).obj A`
(a `ModuleCat ℤ`), giving a genuine `ModuleCat ℤ_[p]`. This is defeq-clean and
carries the canonical `ℤ_[p]`-module structure; it is `≃+`-identified with the
blueprint's `varprojlim (A^G/N_{G/V}A^V)(p) = invLimPrimary (normFiltration A) p`
via `tateProfiniteZero_padic_iso` (`TateProfiniteNormMult.lean` L289), the model
in which the deeper norms genuinely vanish. This target does NOT alter
`tateProfinitePadic` for `i ≥ 1` (correct there, consumed by the colimit branch);
it is the degree-`0`-specific correction. -/
-- blueprint.tex profinite-cohom:topology (ii) (`Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p`)
-- blueprint.tex profinite-cohom:norm-padic-cofinal (`= varprojlim (A^G/N_{G/V}A^V)(p)`)
@[implicit_reducible]
noncomputable def tateProfinitePadicZero (A : Rep ℤ G) (p : ℕ) [Fact p.Prime] :
    ModuleCat ℤ_[p] :=
  (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj
    ((Rep.invariantsFunctor ℤ G).obj A)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The corrected degree-`0` `p`-primary target is `⊗ ℤ_p` of the invariants
`A^G`, by definition. Exposed as the rewrite consumers use. -/
theorem tateProfinitePadicZero_def (A : Rep ℤ G) (p : ℕ) [Fact p.Prime] :
    tateProfinitePadicZero A p
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj
          ((Rep.invariantsFunctor ℤ G).obj A) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`ℤ`-finiteness of the invariants `A^G`.** For `A` a `ℤ`-finite `G`-module,
the invariants submodule `A^G = A.ρ.invariants` is a submodule of the
`ℤ`-Noetherian `A.V`, hence `ℤ`-finite. Reusable ingredient for the base-change
finiteness of the corrected degree-`0` `p`-primary target.

The proof reconciles a genuine module-instance diamond on the invariants
carrier `↥((invariantsFunctor ℤ G).obj A) = ↥(ModuleCat.of ℤ A.ρ.invariants)`:
the `Module ℤ` instance stored by the `Rep`/`ModuleCat` layer (`A.hV2`) is not
defeq to `AddCommGroup.toIntModule`, so we pin `A.hV2` explicitly and transport
via `Subsingleton.elim` on the (unique) `Module ℤ` structures. -/
-- blueprint.tex profinite-cohom:topology (ii) (`A^G` is finitely generated over `ℤ`)
theorem invariantsFunctor_moduleFinite (A : Rep ℤ G) [Module.Finite ℤ A] :
    Module.Finite ℤ ↥((Rep.invariantsFunctor ℤ G).obj A) := by
  have : IsNoetherian ℤ A := isNoetherian_of_isNoetherianRing_of_finite ℤ A
  exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian A.ρ.invariants)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`ℤ_[p]`-finiteness of the corrected degree-`0` `p`-primary target.**
`tateProfinitePadicZero A p = ℤ_[p] ⊗_ℤ A^G` is `ℤ_[p]`-finite whenever `A` is
`ℤ`-finite, by base change (`Module.Finite.base_change`) of the `ℤ`-finite
invariants `A^G` (`invariantsFunctor_moduleFinite`). This is the reusable
finiteness hypothesis consumed by `padic_krull_mem` in the parent seam
kernel-inclusion `tateProfinitePadicπPZero_seam_ker_le_range`.

The `convert` reconciles the `extendScalars` carrier diamond: the object's
tensor first slot is `(restrictScalars (Int.castRingHom ℤ_[p])).obj
(ModuleCat.of ℤ_[p] ℤ_[p])` with the `((algebraMap _ _).comp _).toAlgebra`
ℤ_[p]-algebra structure, which is transported onto the plain `ℤ_[p]` used by
`Module.Finite.base_change ℤ ℤ_[p]`. -/
-- blueprint.tex profinite-cohom:topology (ii) (`Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p` is `ℤ_[p]`-finite)
theorem tateProfinitePadicZero_moduleFinite (A : Rep ℤ G) [Module.Finite ℤ A]
    (p : ℕ) [Fact p.Prime] : Module.Finite ℤ_[p] ↥(tateProfinitePadicZero A p) := by
  have := invariantsFunctor_moduleFinite A
  convert Module.Finite.base_change ℤ ℤ_[p] ↥((Rep.invariantsFunctor ℤ G).obj A) using 2
  rfl

/-! ### Degree-`0` `p`-primary seam morphisms re-homed into `tateProfinitePadicZero`

The seam morphisms `π₃(p)`, `g(p)`, `δ_p` at `i = 0` must land in/out of the
corrected degree-`0` target `tateProfinitePadicZero A p = A^G ⊗ ℤ_p` (the object
that is `≃+`-faithful to the blueprint value `varprojlim (A^G/N_{G/V}A^V)(p) =
invLimPrimary (normFiltration A) p`), NOT the wrong `i = 0` object
`tateProfinitePadic A p 0 = (invLim)⊗ℤ_p`. All three are built as `extendScalars`
images of honest `ModuleCat ℤ` maps on the *invariants* `A^G` and its finite
layers `A^G/N_{G/V}A^V`, so each is an honest `ModuleCat ℤ_[p]` morphism. -/

/-- The degree-`0` layer object `A^G / N_{G/V} A^V` as a `ModuleCat ℤ`
(identified with the finite-layer Tate group `Ĥ⁰(G/V, A^V)` via
`tateProfiniteLayerZeroIso`). This is the `V = U₀` component of the blueprint's
inverse system `varprojlim (A^G/N_{G/V}A^V)`. -/
-- blueprint.tex profinite-cohom:topology (ii) (finite layer `A^G/N_{G/V}A^V`)
@[implicit_reducible]
noncomputable def tateProfiniteZeroLayer (A : Rep ℤ G) (V : OpenNormalSubgroup G) :
    ModuleCat ℤ :=
  ModuleCat.of ℤ (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A V)

/-- Integral quotient projection `A^G → A^G / N_{G/V} A^V` onto the finite layer,
as a `ModuleCat ℤ` morphism (the canonical `ℤ`-linearity of `QuotientAddGroup.mk'`).
This is the source projection cutting out `invLimPrimary`'s `V`-component. -/
-- blueprint.tex profinite-cohom:topology (ii) (projection onto the finite layer)
@[implicit_reducible]
noncomputable def tateProfiniteZeroLayerProj (A : Rep ℤ G) (V : OpenNormalSubgroup G) :
    (Rep.invariantsFunctor ℤ G).obj A ⟶ tateProfiniteZeroLayer A V :=
  -- Build the `ℤ`-linear map with all module instances inferred from the ambient
  -- ModuleCat objects (`(invariantsFunctor).obj A` and the finite layer), so the
  -- underlying additive map `QuotientAddGroup.mk'` is packaged over exactly the
  -- instances the objects carry. `ℤ`-linearity is automatic
  -- (`map_intCast_smul`, `Int.cast_id`).
  -- Force the domain/codomain to be the ModuleCat *carriers* `↥((invariantsFunctor).obj A)`
  -- (and its finite-layer quotient) so `ModuleCat`'s carrier `Module ℤ` instance is
  -- used — the additive map `QuotientAddGroup.mk'` (over the defeq `↥A.ρ.invariants`)
  -- typechecks by defeq. `ℤ`-linearity is automatic (`map_intCast_smul`, `Int.cast_id`).
  @ModuleCat.ofHom.{u} ℤ _ (↥((Rep.invariantsFunctor ℤ G).obj A))
    (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A V) _ _ _ _
    { toFun := QuotientAddGroup.mk' (normFiltration A V)
      map_add' := map_add _
      map_smul' := fun (r : ℤ) x => by
        have h := map_intCast_smul
            (show ↥((Rep.invariantsFunctor ℤ G).obj A) →+
                (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A V)
              from QuotientAddGroup.mk' (normFiltration A V)) ℤ ℤ r x
        simp only [Int.cast_id] at h
        simp only [RingHom.id_apply]
        exact h }

/-- **Degree-`0` `p`-primary projection `π₃(p)`** onto the first finite layer.
Re-homed from `tateProfiniteπ S.X₃ 0 le_rfl U₀`: instead of projecting the
integral inverse limit `tateProfinite A 0`, it projects the corrected target
`tateProfinitePadicZero A p = A^G ⊗ ℤ_p` onto `(A^G/N_{G/U₀}A^{U₀}) ⊗ ℤ_p`
(the `U₀`-component of `invLimPrimary`, tensored with `ℤ_p`; a finite group so
its `⊗ ℤ_p` is exactly its `p`-primary part). Built as the `⊗ ℤ_p` image of the
integral layer projection `tateProfiniteZeroLayerProj`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: `π₃(p)` re-homed to `A^G ⊗ ℤ_p`)
-- blueprint.tex profinite-cohom:topology (ii)
@[implicit_reducible]
noncomputable def tateProfiniteπPZero (A : Rep ℤ G) (p : ℕ) [Fact p.Prime]
    (U₀ : OpenNormalSubgroup G) :
    tateProfinitePadicZero A p ⟶
      (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj (tateProfiniteZeroLayer A U₀) :=
  (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map (tateProfiniteZeroLayerProj A U₀)

/-- **Degree-`0` `p`-primary induced coefficient map `g(p)`** as an honest
`tateProfinitePadicZero A p ⟶ tateProfinitePadicZero B p`. Re-homed from
`tateProfiniteMap S.X₂ S.X₃ S.g 0`: it is the `⊗ ℤ_p` image of the induced map on
invariants `(Rep.invariantsFunctor ℤ G).map f : A^G ⟶ B^G`, which is the correct
degree-`0` object (whereas the old `extendScalars.map (tateProfiniteMap … 0)`
landed in the wrong `(invLim)⊗ℤ_p`). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: `g(p)` re-homed to `A^G ⊗ ℤ_p`)
@[implicit_reducible]
noncomputable def tateProfiniteMapPZero (A B : Rep ℤ G) (f : A ⟶ B) (p : ℕ) [Fact p.Prime] :
    tateProfinitePadicZero A p ⟶ tateProfinitePadicZero B p :=
  (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map ((Rep.invariantsFunctor ℤ G).map f)

/-- **Degree-`0` `p`-primary additive bridge.** The corrected degree-`0` target
`tateProfinitePadicZero A p = A^G ⊗ ℤ_p` is additively identified with the
blueprint's faithful value `Ĥ⁰(G,A)(p) = varprojlim (A^G/N_{G/V}A^V)(p) =
invLimPrimary (normFiltration A) p`, via `tateProfiniteZero_padic_iso`.

Reconciling the `TensorProduct` instance diamond: `tateProfinitePadicZero A p`
has carrier `(restrictScalars (Int.castRingHom ℤ_[p])).obj ℤ_[p] ⊗_ℤ A^G` — whose
`ℤ_[p]` factor carries the `restrictScalars` `Module ℤ` structure — whereas
`tateProfiniteZero_padic_iso` targets `A^G ⊗_ℤ ℤ_[p]` with the *plain* `Module ℤ`
on `ℤ_[p]`. We bridge by (1) `TensorProduct.comm` to swap the factors, then
(2) `TensorProduct.congr` with a `Subsingleton`-driven `≃ₗ[ℤ]` (identity
`AddEquiv`, `ℤ`-linear automatically) transporting the tensor's second factor
from the `restrictScalars` `Module ℤ` structure on `ℤ_[p]` to the plain one, so
the middle types unify; then `.trans` the iso's inverse. -/
-- blueprint.tex profinite-cohom:topology (ii) (`Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p`)
-- blueprint.tex profinite-cohom:norm-padic-cofinal (`= varprojlim (A^G/N_{G/V}A^V)(p)`)
noncomputable def tateProfinitePadicZero_invLimPrimary_addEquiv
    (A : Rep ℤ G) [Module.Finite ℤ A] (hd : IsDiscrete A) (p : ℕ) [Fact p.Prime]
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    tateProfinitePadicZero A p ≃+ ↥(invLimPrimary (normFiltration A) p) := by
  -- Pin the tensor's `Module ℤ` to `TensorProduct.instModule` so it wins over the
  -- competing `AddCommGroup.toIntModule` on the same carrier (the pathological
  -- `restrictScalars`/`TensorProduct` diamond flagged for `tateProfiniteZero_padic_iso`).
  letI iT : Module ℤ (TensorProduct ℤ ((Rep.invariantsFunctor ℤ G).obj A) ℤ_[p]) :=
    TensorProduct.instModule
  letI iTr : Module ℤ (TensorProduct ℤ ((Rep.invariantsFunctor ℤ G).obj A)
      ((ModuleCat.restrictScalars (Int.castRingHom ℤ_[p])).obj (ModuleCat.of ℤ_[p] ℤ_[p]))) :=
    TensorProduct.instModule
  refine AddEquiv.trans ?_ (tateProfiniteZero_padic_addEquiv A hd p hG).symm
  exact ((TensorProduct.comm ℤ
        ((ModuleCat.restrictScalars (Int.castRingHom ℤ_[p])).obj (ModuleCat.of ℤ_[p] ℤ_[p]))
        ((Rep.invariantsFunctor ℤ G).obj A)).trans
    (TensorProduct.congr
      (LinearEquiv.refl ℤ ((Rep.invariantsFunctor ℤ G).obj A))
      (show ((ModuleCat.restrictScalars (Int.castRingHom ℤ_[p])).obj
              (ModuleCat.of ℤ_[p] ℤ_[p])) ≃ₗ[ℤ] ℤ_[p]
        from AddEquiv.toIntLinearEquiv (AddEquiv.refl ℤ_[p])))).toAddEquiv

/-- **`ℤ_[p]` is flat over `ℤ`.** `ℤ_[p]` is a torsion-free module over the PID
`ℤ`, hence flat; packaged as flatness of the ring map `ℤ → ℤ_[p]`. This is the
engine behind exactness-preservation of `⊗ ℤ_p`. -/
-- blueprint.tex profinite-cohom:tate-les (the `p`-primary part `⊗ ℤ_p` is exact / flat)
theorem intCastRingHom_padic_flat (p : ℕ) [Fact p.Prime] :
    (Int.castRingHom ℤ_[p]).Flat := by
  rw [← algebraMap_int_eq, RingHom.flat_algebraMap_iff]
  infer_instance

/-- **Extension of scalars along `ℤ → ℤ_[p]` preserves homology**, since
`ℤ_[p]` is flat over `ℤ` (finite limits are preserved via
`ModuleCat.preservesFiniteLimits_extendScalars_of_flat`, and the left-adjoint
property of `extendScalars` handles cokernels/epis). -/
-- blueprint.tex profinite-cohom:tate-les (the `p`-primary functor `⊗ ℤ_p` is exact)
noncomputable instance extendScalarsPadic_preservesHomology (p : ℕ) [Fact p.Prime] :
    (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p])).PreservesHomology := by
  have hlim :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (intCastRingHom_padic_flat p)
  exact CategoryTheory.Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- **`⊗ ℤ_p` is an exact functor: it sends exact short complexes of `ℤ`-modules
to exact short complexes.** This is the flatness helper consumed by the
`p`-primary middle-spot exactness assembly of the Tate long exact sequence:
for `S : ShortComplex (ModuleCat ℤ)` with `S.Exact`, the base-changed short
complex `S.map (extendScalars (Int.castRingHom ℤ_[p]))` is again exact. -/
-- blueprint.tex profinite-cohom:tate-les
-- (tensoring with the flat ℤ-algebra ℤ_[p] preserves exactness)
theorem extendScalarsPadic_map_exact (p : ℕ) [Fact p.Prime]
    {S : ShortComplex (ModuleCat.{0} ℤ)} (hS : S.Exact) :
    (S.map (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p]))).Exact :=
  hS.map _

/-- **The `p`-primary / `⊗ ℤ_p` connecting map in the integral range `i ≤ -1`**
(`\label{profinite-cohom:tate-les}`, clause "`i ≤ -1`: the p-Sylow (⊗ ℤ_p) part
of the integral `tateProfiniteδNeg`").

We take the already-built integral boundary
`tateProfiniteδNeg S hS U₀ h₁ h₂ h₃ i hi : Ĥⁱ(G, A'') ⟶ Ĥⁱ⁺¹(G, A')` and apply
`⊗ ℤ_p` (extension of scalars along `ℤ → ℤ_[p]`); the resulting morphism lands
between the `p`-primary targets `tateProfinitePadic` by definition. -/
-- blueprint.tex profinite-cohom:tate-les (i ≤ -1)
@[implicit_reducible]
noncomputable def tateProfiniteδPNeg (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (i : ℤ) (hi : i ≤ -1) :
    tateProfinitePadic S.X₃ p i ⟶ tateProfinitePadic S.X₁ p (i + 1) :=
  (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
    (tateProfiniteδNeg S hS U₀ h₁ h₂ h₃ i hi)

omit [TotallyDisconnectedSpace G] in
/-- **Compatibility of `δ_p` with the finite-layer boundary** in the integral
range: `δ_p` projects to the `⊗ ℤ_p` image of the finite-layer boundary
`TateCohomology.δ (layerShortExact … V) i`, mirroring `tateProfiniteδNeg_comp_π`. -/
-- blueprint.tex profinite-cohom:tate-les (i ≤ -1) (`δ_p` compatible with the layer boundaries)
theorem tateProfiniteδPNeg_map_comp_π (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (i : ℤ) (hi : i ≤ -1)
    (V : {V : OpenNormalSubgroup G // V ≤ U₀}) :
    tateProfiniteδPNeg S hS U₀ h₁ h₂ h₃ p i hi
        ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (tateProfiniteπ S.X₁ (i + 1) (by omega) V.1)
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (tateProfiniteπ S.X₃ i (by omega) V.1)
        ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V.1 V.2) i) := by
  -- Both sides are `extendScalars` applied to the two sides of the integral
  -- compatibility `tateProfiniteδNeg_comp_π`, so functoriality closes the goal.
  have hcomp : tateProfiniteδPNeg S hS U₀ h₁ h₂ h₃ p i hi
        ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (tateProfiniteπ S.X₁ (i + 1) (by omega) V.1)
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
          (tateProfiniteδNeg S hS U₀ h₁ h₂ h₃ i hi
            ≫ tateProfiniteπ S.X₁ (i + 1) (by omega) V.1) := by
    rw [Functor.map_comp]; rfl
  have hcomp2 : (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
          (tateProfiniteπ S.X₃ i (by omega) V.1
            ≫ TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V.1 V.2) i)
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (tateProfiniteπ S.X₃ i (by omega) V.1)
        ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V.1 V.2) i) :=
    Functor.map_comp _ _ _
  exact hcomp.trans (((congrArg (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
    (tateProfiniteδNeg_comp_π S hS U₀ h₁ h₂ h₃ i hi V)).trans hcomp2))

/-- **The `p`-only seam connecting map** `δ_p : Ĥ⁰(G, A'')(p) ⟶ H¹(G, A')(p)`
(blueprint `profinite-cohom:tate-les`, seam `i = 0`, `p`-only).

Built as the finite-layer **ordinary** Tate connecting map at the *fixed*
trivializing layer `G/U₀`,
`TateCohomology.δ (layerShortExact … U₀) 0 : Ĥ⁰(G/U₀, A''^{U₀}) ⟶ H¹(G/U₀, A'^{U₀})`,
with the profinite limit projection `tateProfiniteπ … U₀` on the source and the
inflation-colimit inclusion `colimit.ι (finiteLayerSystem …) U₀` (identifying
`H¹(G/U₀, A'^{U₀})` with `tateProfinite A' 1 = H¹(G, A')`) on the target, the
whole composite then tensored with `ℤ_p` via
`ModuleCat.extendScalars (Int.castRingHom ℤ_[p])`.

SEAM-SCOPE GUARD: this boundary exists **only** in the `p`-primary sequence.
There is deliberately **no** integral `Ĥ⁰(G, A'') ⟶ H¹(G, A')` declaration: the
underlying finite-layer composite is only the correct seam after `⊗ ℤ_p`, where
it factors through the fixed finite layer
`Ĥ⁰(G/U₀, A'')(p) = (A''^G / N_{G/U₀}A'') ⊗ ℤ_p` and kills the norms
`N_{G/U₀}A''` — hence it is kept inline (not exposed integrally) and only the
`p`-primary morphism is named. The supporting facts (factoring through
`Ĥ⁰(G/U₀, A'')(p)`, killing `N_{G/U₀}A''`, continuity / open kernel) are the
hard lemmas deferred to `profinite-cohom-5-2-2-4`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, p-only)
-- blueprint.tex profinite-cohom:topology (ii) (source identification Ĥ⁰(p) ≅ A^G ⊗ ℤ_p)
noncomputable def tateProfiniteδPSeam (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime] :
    tateProfinitePadic S.X₃ p 0 ⟶ tateProfinitePadic S.X₁ p 1 :=
  (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
    (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀
      ≫ TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
      ≫ (TateCohomology.tateCohomologyIsoGroupCohomology
          (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom
      ≫ colimit.ι (finiteLayerSystem S.X₁ 1) (Opposite.op U₀)
      ≫ eqToHom (tateProfinite_of_pos S.X₁ 1 (by norm_num)).symm)

-- Transparent wrapper: the `extendScalars.map` of a composite of known maps (`tateProfiniteπ`,
-- `TateCohomology.δ`, the Tate/group-cohomology iso, `colimit.ι`, `eqToHom`); tagged so that its
-- consumers typecheck without a
-- transparency seam (PORT_STANDARD §2/§5; task port-profinitecohomology-l32-1).
attribute [implicit_reducible] tateProfiniteδPSeam

/-- **Fixed-layer factor of the seam boundary** (source identification, integral).
The part of `tateProfiniteδPSeam` that lives entirely on the *fixed* trivializing
layer `G/U₀`, *before* `⊗ ℤ_p`: the finite-group ordinary Tate boundary
`TateCohomology.δ (layerShortExact … U₀ le_rfl) 0 : Ĥ⁰(G/U₀, A''^{U₀}) ⟶ H¹(G/U₀, A'^{U₀})`
identified with `H¹(G, A') = tateProfinite A' 1` via
`tateCohomologyIsoGroupCohomology` and the inflation-colimit inclusion
`colimit.ι (finiteLayerSystem …) U₀`. Its **source** is exactly the fixed finite
layer `Ĥ⁰(G/U₀, A''^{U₀}) = (A''^G / N_{G/U₀}A'')`, which is where the seam
boundary factors after applying the limit projection `tateProfiniteπ … U₀`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, source id)
-- blueprint.tex profinite-cohom:topology (ii)
-- `@[implicit_reducible]`: a transparent wrapper — the composite of the known maps
-- `TateCohomology.δ _ 0 ≫ (tateCohomologyIsoGroupCohomology _ 1).hom ≫ colimit.ι _ _ ≫ eqToHom _`.
@[implicit_reducible]
noncomputable def tateProfiniteδPSeamFixedLayer (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) :
    (_root_.tateCohomologyFunctor (0 : ℤ)).obj (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))
      ⟶ tateProfinite S.X₁ 1 :=
  TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
    ≫ (TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom
    ≫ colimit.ι (finiteLayerSystem S.X₁ 1) (Opposite.op U₀)
    ≫ eqToHom (tateProfinite_of_pos S.X₁ 1 (by norm_num)).symm

/-- **Degree-`0` `p`-primary seam connecting factor `δ_p`** out of the corrected
target `tateProfinitePadicZero S.X₃ p = A''^G ⊗ ℤ_p`.

Re-homed from `tateProfiniteδPSeam` (whose source was the wrong `(invLim)⊗ℤ_p`):
project `A''^G` onto the fixed finite layer `A''^G/N_{G/U₀}A''^{U₀}`
(`tateProfiniteZeroLayerProj`), identify that layer with `Ĥ⁰(G/U₀, A''^{U₀})`
(`tateProfiniteLayerZeroIso …⁻¹`), then apply the fixed-layer boundary
`tateProfiniteδPSeamFixedLayer` (finite-group Tate `δ` at layer `U₀`, identified
with `H¹(G, A') = tateProfinite A' 1` through the inflation colimit) — the whole
composite tensored with `ℤ_p`. The `H¹` target is unchanged
(`tateProfinitePadic S.X₁ p 1`, a colimit where `⊗ ℤ_p` is faithful). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: `δ_p` re-homed out of `A''^G ⊗ ℤ_p`)
-- blueprint.tex profinite-cohom:topology (ii)
@[implicit_reducible]
noncomputable def tateProfiniteδPSeamZero (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime] :
    tateProfinitePadicZero S.X₃ p ⟶ tateProfinitePadic S.X₁ p 1 :=
  (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
    (tateProfiniteZeroLayerProj S.X₃ U₀
      ≫ (tateProfiniteLayerZeroIso S.X₃ U₀).inv
      ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃)

omit [TotallyDisconnectedSpace G] in
/-- **Source identification for `tateProfiniteδPSeam`.** The `p`-only seam
boundary factors as the `⊗ ℤ_p` image of the limit projection
`tateProfiniteπ S.X₃ 0 … U₀ : Ĥ⁰(G, A'') ⟶ Ĥ⁰(G/U₀, A''^{U₀})` followed by the
`⊗ ℤ_p` image of the fixed-layer boundary `tateProfiniteδPSeamFixedLayer`.

Thus `tateProfiniteδPSeam` factors through the **fixed finite layer**
`Ĥ⁰(G/U₀, A'')(p) = (ext).obj ((tateCohomologyFunctor 0).obj (Rep.quotientToInvariants A'' U₀))`
(the `p`-primary component of `A''^G / N_{G/U₀}A''`), matching
`profinite-cohom:topology`(ii). This is the substrate the seam exactness proofs
(`profinite-cohom-16-5-3`, `-16-6-4`) reduce to a finite-layer statement on. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, source id)
-- blueprint.tex profinite-cohom:topology (ii)
theorem tateProfiniteδPSeam_factorsThroughFixedLayer (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime] :
    tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀)
        ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃) := by
  rw [tateProfiniteδPSeam, tateProfiniteδPSeamFixedLayer, ← Functor.map_comp]

omit [TotallyDisconnectedSpace G] in
/-- **The seam boundary kills the norms `N_{G/U₀} A''`.** Its (integral)
fixed-layer factor `tateProfiniteδPSeamFixedLayer` is defined on the fixed finite
layer `Ĥ⁰(G/U₀, A''^{U₀}) = A''^G / N_{G/U₀}A''`, which is precisely
`cokernel (tateH0Norm …)` via `tateCohomologyIsoNormQuotient`. Hence the norm map
`tateH0Norm (Rep.quotientToInvariants A'' U₀) : (A'')_G → (A'')^G`, followed by the norm-quotient
projection onto `Ĥ⁰` and the fixed-layer boundary, is zero: everything in the
image of the norm `N_{G/U₀} A''` maps to `0`. Combined with
`tateProfiniteδPSeam_factorsThroughFixedLayer`, the `p`-only seam boundary kills
the norms. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, source id: kills N_{G/U₀}A'')
-- blueprint.tex profinite-cohom:topology (ii)
theorem tateProfiniteδPSeamFixedLayer_norm_eq_zero (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) :
    TateCohomology.tateH0Norm (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))
      ≫ cokernel.π (TateCohomology.tateH0Norm (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G)))
      ≫ (TateCohomology.tateCohomologyIsoNormQuotient
            (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))).inv
      ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃ = 0 := by
  rw [cokernel.condition_assoc, zero_comp]

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer Tate exactness at the fixed layer `G/U₀`, degree 0/1 (part 1).**
Exactness of the ordinary finite-group Tate long exact sequence at `Ĥ¹(G/U₀, A'^{U₀})`
for the fixed-point SES `layerShortExact … U₀ le_rfl` on `Rep ℤ (G ⧸ U₀)`:
`Ĥ⁰(G/U₀, A''^{U₀}) --TateCohomology.δ--> Ĥ¹(G/U₀, A'^{U₀}) --f--> Ĥ¹(G/U₀, A^{U₀})` is exact.
Since `Ĥ¹ ≅ H¹` (`tateCohomologyIsoGroupCohomology`), this is the exactness feeding
the seam boundary `tateProfiniteδPSeam` on its `H¹(G/U₀, A'^{U₀})` target.

This is a direct packaging of `TateCohomology.exact₁` applied to the fixed
layer; nothing is re-proved.

-- blueprint.tex foundations:tate-les (Thm. 1.12)
-- blueprint.tex profinite-cohom:tate-les (seam i = 0) -/
theorem seamLayerTate_exact₁ (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) :
    (ShortComplex.mk _ _ (TateCohomology.δ_map
      (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0)).Exact :=
  TateCohomology.exact₁ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer Tate exactness at the fixed layer `G/U₀`, degree 0/1 (part 3).**
Exactness of the ordinary finite-group Tate long exact sequence at `Ĥ⁰(G/U₀, A''^{U₀})`
for the fixed-point SES `layerShortExact … U₀ le_rfl` on `Rep ℤ (G ⧸ U₀)`:
`Ĥ⁰(G/U₀, A^{U₀}) --g--> Ĥ⁰(G/U₀, A''^{U₀}) --TateCohomology.δ--> Ĥ¹(G/U₀, A'^{U₀})` is exact.
This is the exactness feeding the seam boundary `tateProfiniteδPSeam` on its
`Ĥ⁰(G/U₀, A''^{U₀})` source.

Direct packaging of `TateCohomology.exact₃` applied to the fixed layer;
nothing is re-proved.

-- blueprint.tex foundations:tate-les (Thm. 1.12)
-- blueprint.tex profinite-cohom:tate-les (seam i = 0) -/
theorem seamLayerTate_exact₃ (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) :
    (ShortComplex.mk _ _ (TateCohomology.map_δ
      (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0)).Exact :=
  TateCohomology.exact₃ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0

omit [TotallyDisconnectedSpace G] in
/-- **Seam-projection compatibility square for the induced map `g(p)`** at the
trivializing layer `U₀` (`i = 0`).

After `⊗ ℤ_p`, the `p`-primary induced coefficient map
`g(p) = extendScalars.map (tateProfiniteMap S.X₂ S.X₃ S.g 0)` commutes with the
limit projections `tateProfiniteπ … 0 U₀` onto the finite layer `G/U₀`: the
projected map is the `⊗ ℤ_p` image of the finite-layer coefficient map
`fixedRepMap S.X₂ S.X₃ S.g U₀` on `Ĥ⁰(G/U₀, ·^{U₀})`.

This is the seam analogue of the target side of `tateProfiniteδPNeg_map_comp_π`;
it is the `extendScalars` image of `tateProfiniteMap_comp_π` at `i = 0`. It lets
`profinite-cohom-16-5-3-2` identify the seam source term with the finite-layer
`Ĥ⁰(G/U₀, A''^{U₀})(p)` and read `g(p)` there as the layer `g`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: `g(p)` compatible with the U₀-projection)
-- blueprint.tex profinite-cohom:topology (ii) (source identification Ĥ⁰(p) ≅ A^G ⊗ ℤ_p)
theorem tateProfiniteMap_extendScalars_comp_πP_seam (A B : Rep ℤ G) (f : A ⟶ B)
    (p : ℕ) [Fact p.Prime] (U₀ : OpenNormalSubgroup G) :
    (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map (tateProfiniteMap A B f 0)
        ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (tateProfiniteπ B 0 le_rfl U₀)
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (tateProfiniteπ A 0 le_rfl U₀)
        ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            ((_root_.tateCohomologyFunctor 0).map
              (fixedRepMap A B f (U₀ : Subgroup G))) := by
  -- Both sides are `extendScalars` applied to the two sides of the integral
  -- compatibility `tateProfiniteMap_comp_π` (at `i = 0`), so functoriality
  -- (`Functor.map_comp`) closes the goal.
  rw [← Functor.map_comp, ← Functor.map_comp, tateProfiniteMap_comp_π A B f 0 le_rfl U₀]

omit [TotallyDisconnectedSpace G] in
/-- **Seam factorization of `δ_p` through the `U₀`-projection** (`i = 0`).

The `p`-only seam boundary `tateProfiniteδPSeam` projects, on its source, through
the `⊗ ℤ_p` image of `tateProfiniteπ S.X₃ 0 le_rfl U₀`: it equals that projection
followed by the `⊗ ℤ_p` image of the fixed finite-layer composite
`TateCohomology.δ (layerShortExact … U₀ le_rfl) 0 ≫ (identify `H¹` with the inflation
colimit)`. In other words `δ_p` corresponds to the `⊗ ℤ_p` image of the
finite-layer ordinary Tate boundary at layer `U₀`, exactly as the seam analogue
of `tateProfiniteδPNeg_map_comp_π`.

This is definitional (unfold `tateProfiniteδPSeam` and split with
`Functor.map_comp`); it is exposed as a named lemma so `profinite-cohom-16-5-3-2`
can transport the finite-layer exactness `TateCohomology.exact₃ (layerShortExact … U₀
le_rfl) 0` through the shared source projection. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: `δ_p` factors through the U₀-projection)
theorem tateProfiniteδPSeam_eq_πP_comp (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime] :
    tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (tateProfiniteπ S.X₃ 0 le_rfl U₀)
        ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
              ≫ (TateCohomology.tateCohomologyIsoGroupCohomology
                  (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom
              ≫ colimit.ι (finiteLayerSystem S.X₁ 1) (Opposite.op U₀)
              ≫ eqToHom (tateProfinite_of_pos S.X₁ 1 (by norm_num)).symm) := by
  rw [tateProfiniteδPSeam, Functor.map_comp]

/-- `groupCohomology.map` along the inverse of a group isomorphism `e`, with an isomorphism of
coefficients, is an isomorphism: it is the `hom` of Mathlib's `groupCohomology.mapIso`. -/
theorem isIso_groupCohomology_map_symm_of_isIso {k H₁ H₂ : Type u} [CommRing k] [Group H₁]
    [Group H₂] {A : Rep k H₂} {B : Rep k H₁} (e : H₁ ≃* H₂)
    (φ : Rep.res e.symm.toMonoidHom B ⟶ A) [IsIso φ] (n : ℕ) :
    IsIso (groupCohomology.map e.symm.toMonoidHom φ n) := by
  have hI := (groupCohomology.mapIso e (Representation.equivOfIso (asIso φ)).toLinearEquiv
    (fun g => LinearMap.ext fun x => by
      have hc := Rep.hom_comm_apply φ (e g) x
      simp only [Rep.res_obj_ρ, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
        MulEquiv.symm_apply_apply] at hc
      exact hc) n).isIso_hom
  rw [groupCohomology.mapIso_hom] at hI
  rwa [groupCohomology.map_congr rfl rfl n] at hI

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Degree-1 inflation transition maps are monomorphisms.** For open normal
subgroups `V ≤ U`, the finite-layer transition map
`inflationMap h 1 : H¹(G/U, A^U) ⟶ H¹(G/V, A^V)` is `Mono`.

Mathematical justification (blueprint `profinite-cohom:colim`): this is inflation
for the group `G/V` with normal subgroup `U/V`, which is injective at degree `1`
by the inflation–restriction exact sequence (`TateCohomology.infResH1_mono`).
Proof deferred: it requires identifying `inflationMap h 1` with the leftmost map
of `infResH1 (Rep.quotientToInvariants A V) (U/V)`. -/
-- blueprint.tex profinite-cohom:colim (H¹ inflation is injective, inf-res)
theorem inflationMap_one_mono (A : Rep ℤ G) {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) : Mono (inflationMap (A := A) h 1) := by
  -- Work in the group `G ⧸ V` with normal subgroup `U/V = quotOfQuot V U`.
  -- `m` is the change-of-group iso `H¹((A^V)^{U/V}) ≅ H¹(A^U)` from Noether III.
  set e := QuotientGroup.quotientQuotientEquivQuotient V U h with he
  set φ := (TateCohomology.infTransCoeffIso A V U h).hom with hφ
  set m := groupCohomology.map e.symm.toMonoidHom φ 1 with hm
  -- `m` is an isomorphism (group iso + iso coefficient).
  have hmIso : IsIso m := isIso_groupCohomology_map_symm_of_isIso e φ 1
  -- Factorization (★): `m ≫ inflationMap h 1 = inf (A^V) (U/V) 1`.
  have star : m ≫ inflationMap (A := A) h 1
      = TateCohomology.inf (Rep.quotientToInvariants A V) (TateCohomology.quotOfQuot V U) 1 := by
    rw [hm, inflationMap, ← groupCohomology.map_comp]
    refine groupCohomology.map_congr ?_ ?_ 1
    · -- group-hom identity: `e.symm ∘ (G⧸V ↠ G⧸U) = mk' (U/V)`.
      ext x
      simp [e, QuotientGroup.quotientQuotientEquivQuotient]
    · -- coefficient side is the identity on underlying vectors of `A`.
      rfl
  -- The leftmost inf-res map `inf (A^V) (U/V) 1` is a monomorphism.
  have hinfMono :
      Mono (TateCohomology.inf (Rep.quotientToInvariants A V)
        (TateCohomology.quotOfQuot V U) 1) :=
    (inferInstance : Mono (groupCohomology.H1InfRes (Rep.quotientToInvariants A V)
      (TateCohomology.quotOfQuot V U)).f)
  -- Conclude: `inflationMap h 1 = inv m ≫ (m ≫ inflationMap h 1)`, a composite of monos.
  have hfac : inflationMap (A := A) h 1 = inv m ≫ (m ≫ inflationMap (A := A) h 1) := by
    rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  rw [hfac, star]
  infer_instance

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Target-side coprojection monomorphism** for the degree-1 inflation colimit.
The colimit leg `colimit.ι (finiteLayerSystem A 1) (op U₀)` (identifying the
fixed-layer `H¹(G/U₀, A^{U₀})` with the inflation colimit `H¹(G, A)`) is `Mono`
in `ModuleCat ℤ`.

Proof: the index category `(OpenNormalSubgroup G)ᵒᵖ` is filtered, and
`forget (ModuleCat ℤ)` preserves filtered colimits (AB5); by the concrete
filtered-colimit characterization `IsColimit.eq_iff'`, two elements with equal
colimit image already agree after one transition map, which is injective by
`inflationMap_one_mono`. -/
-- blueprint.tex profinite-cohom:colim (filtered colimit of injective inflation maps)
theorem finiteLayerSystem_ι_one_mono (A : Rep ℤ G) (U₀ : OpenNormalSubgroup G) :
    Mono (colimit.ι (finiteLayerSystem A 1) (Opposite.op U₀)) := by
  apply ConcreteCategory.mono_of_injective
  intro x y hxy
  obtain ⟨W, f, hf⟩ :=
    ((colimit.isColimit (finiteLayerSystem A 1)).eq_iff' x y).mp hxy
  have : Mono ((finiteLayerSystem A 1).map f) :=
    inflationMap_one_mono (A := A) (leOfHom f.unop)
  exact (ModuleCat.mono_iff_injective _).mp inferInstance hf

omit [TotallyDisconnectedSpace G] in
/-- **The post-`TateCohomology.δ` factor of the seam target composite is a monomorphism.**
The composite of the `tateCohomologyIsoGroupCohomology` iso, the colimit leg
`finiteLayerSystem_ι_one_mono`, and an `eqToHom` iso is `Mono`. Consequently the
full seam target composite equals `TateCohomology.δ … 0 ≫ (a monomorphism)`, so
`profinite-cohom-16-5-3-2-2` may reduce `ker δ_p` to `ker (π₃(p) ≫ TateCohomology.δ(p))`
after `⊗ ℤ_p` (flatness preserves monos). -/
-- blueprint.tex profinite-cohom:tate-les (seam target factor is mono)
theorem tateProfiniteδPSeam_target_mono (S : ShortComplex (Rep ℤ G))
    (U₀ : OpenNormalSubgroup G) :
    Mono ((TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom
          ≫ colimit.ι (finiteLayerSystem S.X₁ 1) (Opposite.op U₀)
          ≫ eqToHom (tateProfinite_of_pos S.X₁ 1 (by norm_num)).symm) := by
  have hι := finiteLayerSystem_ι_one_mono S.X₁ U₀
  exact mono_comp' inferInstance (mono_comp' hι inferInstance)

/-- The submodule inclusion `N_{G/V}A^V ↪ A^G` of the norm filtration into the
invariants `A^G`, as a `ModuleCat ℤ` morphism (`ℤ`-linearity of the `AddSubgroup`
subtype is automatic over the PID `ℤ`). Its `⊗ ℤ_p` image is the range that
absorbs the kernel of the degree-`0` layer projection `π₃(p)`. -/
-- blueprint.tex profinite-cohom:topology (ii) (B_V = N_{G/V}A^V ⊆ A^G)
@[implicit_reducible]
noncomputable def normFiltrationInclusion (A : Rep ℤ G) (V : OpenNormalSubgroup G) :
    ModuleCat.of ℤ (↥(normFiltration A V)) ⟶ (Rep.invariantsFunctor ℤ G).obj A :=
  @ModuleCat.ofHom ℤ _ (↥(normFiltration A V))
    (↥((Rep.invariantsFunctor ℤ G).obj A)) _ _ _ _
    { toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun (r : ℤ) x => by
        simp only [RingHom.id_apply]
        exact map_intCast_smul
            (show (↥(normFiltration A V)) →+ (↥((Rep.invariantsFunctor ℤ G).obj A)) from
              { toFun := fun y => y.1, map_zero' := rfl, map_add' := fun _ _ => rfl })
            ℤ ℤ r x }

/-- The integral short complex `N_{G/V}A^V ↪ A^G ↠ A^G/N_{G/V}A^V` (inclusion of
the norm filtration followed by the layer projection `tateProfiniteZeroLayerProj`). -/
-- blueprint.tex profinite-cohom:topology (ii)
@[implicit_reducible]
noncomputable def normFiltrationLayerComplex (A : Rep ℤ G) (V : OpenNormalSubgroup G) :
    ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk (normFiltrationInclusion A V) (tateProfiniteZeroLayerProj A V) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (QuotientAddGroup.eq_zero_iff x.1).2 x.2)

omit [TotallyDisconnectedSpace G] in
/-- **The norm-filtration inclusion is exactly the kernel of the layer projection.**
The integral short complex `N_{G/V}A^V ↪ A^G ↠ A^G/N_{G/V}A^V` is exact: the
range of the inclusion equals the kernel of `tateProfiniteZeroLayerProj`
(the quotient map cuts out precisely `normFiltration A V`). -/
-- blueprint.tex profinite-cohom:topology (ii)
theorem normFiltrationLayerComplex_exact (A : Rep ℤ G) (V : OpenNormalSubgroup G) :
    (normFiltrationLayerComplex A V).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact ⟨⟨x, (QuotientAddGroup.eq_zero_iff x).1 hx⟩, rfl⟩

omit [TotallyDisconnectedSpace G] in
/-- **Seam kernel reduction to the norm generators (flatness ingredient).**
The kernel of the re-homed degree-`0` `p`-primary layer projection
`π₃(p) = tateProfiniteπPZero A p V = (⊗ ℤ_p)(tateProfiniteZeroLayerProj A V)`
is contained in the `⊗ ℤ_p` image of the norm-filtration inclusion
`N_{G/V}A^V ↪ A^G`. Since `ℤ_[p]` is flat over `ℤ`
(`intCastRingHom_padic_flat`), extension of scalars is exact
(`extendScalarsPadic_map_exact`), so it carries the integral exact complex
`normFiltrationLayerComplex` to an exact complex; reading off the middle spot
gives `ker (π₃(p)) ≤ range ((⊗ ℤ_p) normFiltrationInclusion)`, i.e. the
`ℤ_[p]`-span of the norm generators `{N_{G/V}z ⊗ 1}` (which generate
`normFiltration A V` integrally, `norm_fixedRep_coe`/`normSubmodule`). This is
the inclusion the parent `profinite-cohom-16-5-3-2-2-1-1-2` consumes. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: ker(π₃(p)) ≤ ℤ_p-span of norms)
-- blueprint.tex profinite-cohom:topology (ii)
theorem tateProfiniteπPZero_ker_le_normFiltration_range
    (A : Rep ℤ G) (p : ℕ) [Fact p.Prime] (V : OpenNormalSubgroup G) :
    LinearMap.ker (tateProfiniteπPZero A p V).hom
      ≤ LinearMap.range ((ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p])).map
          (normFiltrationInclusion A V)).hom := by
  have hex := extendScalarsPadic_map_exact p (normFiltrationLayerComplex_exact A V)
  rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
  exact hex

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Naturality of the degree-`0` layer identification** `proj ≫ layerIso⁻¹ :
A^G → Ĥ⁰(G/U₀, A^{U₀})` w.r.t. the coefficient map `S.g` (integral).

The square
```
  A₂^G --proj₂--> A₂^G/N --li₂⁻¹--> Ĥ⁰(G/U₀, A₂^{U₀})
   | g^G                                     | (tateCohomologyFunctor 0).map (fixedRepMap g)
  A₃^G --proj₃--> A₃^G/N --li₃⁻¹--> Ĥ⁰(G/U₀, A₃^{U₀})
```
commutes, where `g^G = (invariantsFunctor).map S.g`. This is the shared
structural substrate consumed by both the comp-zero seam lemma
`tateProfinitePadicLES_comp_zero₃_seamZero` and the `g(p)`/π compatibility square
`tateProfiniteMapPZero_comp_πPZero` below.

Proof: reduce both sides to `tateZeroπ` via the pointwise `inv`-form of the layer
identification (`tateProfiniteLayerZeroIso_inv_proj_apply`), then use the
coefficient naturality of `tateZeroπ` (`tateZeroπ_comp_tateCohomologyFunctor_map`)
together with the fact that the invariants-of-invariants identification is natural
in the coefficient (both are `S.g` on underlying vectors). -/
-- blueprint.tex profinite-cohom:topology (ii)
theorem tateProfiniteLayerZeroIso_inv_proj_apply (A : Rep ℤ G)
    (U₀ : OpenNormalSubgroup G) (x : (Rep.invariantsFunctor ℤ G).obj A) :
    (tateProfiniteLayerZeroIso A U₀).inv.hom ((tateProfiniteZeroLayerProj A U₀).hom x)
      = (tateZeroπ (Rep.quotientToInvariants A (U₀ : Subgroup G))).hom
          ((invariantsOfInvariantsAddEquiv A (U₀ : Subgroup G)).symm x) := by
  simp only [tateProfiniteLayerZeroIso, Iso.trans_inv, tateZeroπ,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  -- Both sides are `tateCohomologyZeroIso.inv` applied to the same class in
  -- `(A^{U₀})^{G/U₀} / N_{G/U₀} A^{U₀}`; reduce to that quotient-representative equality.
  congr 1

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex profinite-cohom:topology (ii) (naturality of the layer identification)
theorem tateProfiniteZeroLayerProj_layerIso_naturality (S : ShortComplex (Rep ℤ G))
    (U₀ : OpenNormalSubgroup G) :
    (Rep.invariantsFunctor ℤ G).map S.g ≫ tateProfiniteZeroLayerProj S.X₃ U₀
        ≫ (tateProfiniteLayerZeroIso S.X₃ U₀).inv
      = tateProfiniteZeroLayerProj S.X₂ U₀ ≫ (tateProfiniteLayerZeroIso S.X₂ U₀).inv
        ≫ (_root_.tateCohomologyFunctor 0).map
            (fixedRepMap S.X₂ S.X₃ S.g (U₀ : Subgroup G)) := by
  -- Pointwise naturality of `tateZeroπ` in the coefficient map `fixedRepMap S.g`.
  have hnatpt := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (tateZeroπ_comp_tateCohomologyFunctor_map
      (fixedRepMap S.X₂ S.X₃ S.g (U₀ : Subgroup G))))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hnatpt
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  -- Apply the pointwise `inv`-form of the layer identification on each side.
  have e2 := tateProfiniteLayerZeroIso_inv_proj_apply S.X₂ U₀ x
  have e3 := tateProfiniteLayerZeroIso_inv_proj_apply S.X₃ U₀
    (((Rep.invariantsFunctor ℤ G).map S.g).hom x)
  change (tateProfiniteLayerZeroIso S.X₃ U₀).inv.hom
        ((tateProfiniteZeroLayerProj S.X₃ U₀).hom
          (((Rep.invariantsFunctor ℤ G).map S.g).hom x))
      = ((_root_.tateCohomologyFunctor 0).map
            (fixedRepMap S.X₂ S.X₃ S.g (U₀ : Subgroup G))).hom
        ((tateProfiniteLayerZeroIso S.X₂ U₀).inv.hom
          ((tateProfiniteZeroLayerProj S.X₂ U₀).hom x))
  rw [e3, e2, hnatpt]
  -- The transported representatives agree — both are `S.g` on underlying vectors.
  congr 1

omit [TotallyDisconnectedSpace G] in
/-- **Membership–class translation at layer `V`** (identifications (a)/(b)/(c) of
`profinite-cohom:topology`(ii) transported to an arbitrary open normal `V ≤ U₀`).

Under the degree-`0` layer identification
`tateProfiniteLayerZeroIso S.X₃ V : Ĥ⁰(G/V, X₃^V) ≅ X₃^G / B_V`
(`B_V := normFiltration S.X₃ V`), the integral membership
`gen ∈ range(g^G) ⊔ B_V` corresponds to the class
`[gen] = (layerIso V).inv (proj_V gen)` lying in the image of the layer-`V`
induced coefficient map `Ĥ⁰(G/V, X₂^V) --g--> Ĥ⁰(G/V, X₃^V)`
(`(tateCohomologyFunctor 0).map SL.g`, where
`SL := S.map (Rep.quotientToInvariantsFunctor V)`).

This packages the three identifications
  (a) `Ĥ⁰(G/V, X₃^V) ≅ X₃^G / B_V` (`tateProfiniteLayerZeroIso`);
  (b) the layer-`V` image of `g` on `Ĥ⁰` equals `(range(g^G) + B_V)/B_V`;
  (c) `[gen]` is the layer-`V` projection of `gen`.
Proof deferred to the identification child. -/
-- blueprint.tex profinite-cohom:topology (ii) (A^G/B_V ≅ Ĥ⁰(G/V,X₃^V); layer-V g-image)
-- Length (l30-1): ~70 lines. Necessary? The content is an abstract lemma: for `p` surjective
-- with kernel `B`, and `l` injective, `g ∈ range f ⊔ B ↔ l (p g) ∈ range (T)` when
-- `l ∘ p ∘ f = T ∘ l' ∘ p'` with `l' ∘ p'` surjective. That lemma (pure module algebra) would cut
-- this proof to ~15 lines; it has a single consumer, so it is left inline. The pointwise
-- naturality `hnat` and the iso injectivity/surjectivity facts are the bulk. Not circular.
theorem tateProfiniteLayerVClass_mem_range_iff
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (V : OpenNormalSubgroup G) (hV : (V : Subgroup G) ≤ (U₀ : Subgroup G))
    (gen : (Rep.invariantsFunctor ℤ G).obj S.X₃) :
    (gen ∈ (((Rep.invariantsFunctor ℤ G).map S.g).hom.range.toAddSubgroup)
              ⊔ normFiltration S.X₃ V)
    ↔ (tateProfiniteLayerZeroIso S.X₃ V).inv.hom
          ((tateProfiniteZeroLayerProj S.X₃ V).hom gen)
        ∈ LinearMap.range ((_root_.tateCohomologyFunctor 0).map
            (S.map (Rep.quotientToInvariantsFunctor ℤ (V : Subgroup G))).g).hom := by
  -- `hS`, `h₁`-`h₃`, `hV` are binders of `port-source`'s statement that the proof does not use.
  have _ := hS; have _ := h₁; have _ := h₂; have _ := h₃; have _ := hV
  -- Abbreviations.
  set gG := (Rep.invariantsFunctor ℤ G).map S.g with hgGdef
  set proj₂ := tateProfiniteZeroLayerProj S.X₂ V with hp2def
  set proj₃ := tateProfiniteZeroLayerProj S.X₃ V with hp3def
  set li₂ := tateProfiniteLayerZeroIso S.X₂ V with hli2def
  set li₃ := tateProfiniteLayerZeroIso S.X₃ V with hli3def
  -- Pointwise naturality of the layer identification (square commutes on vectors).
  have hnatfun := congrArg ModuleCat.Hom.hom
    (tateProfiniteZeroLayerProj_layerIso_naturality S V)
  have hnat : ∀ x : (Rep.invariantsFunctor ℤ G).obj S.X₂,
      li₃.inv.hom (proj₃.hom (gG.hom x))
        = ((_root_.tateCohomologyFunctor 0).map
              (fixedRepMap S.X₂ S.X₃ S.g (V : Subgroup G))).hom
            (li₂.inv.hom (proj₂.hom x)) := by
    intro x
    have h := DFunLike.congr_fun hnatfun x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [hgGdef, hp3def, hli3def, hp2def, hli2def]
    exact h
  -- The target coefficient map is definitionally the `fixedRepMap` one.
  change (gen ∈ (gG.hom.range.toAddSubgroup ⊔ normFiltration S.X₃ V))
      ↔ li₃.inv.hom (proj₃.hom gen)
        ∈ LinearMap.range ((_root_.tateCohomologyFunctor 0).map
            (fixedRepMap S.X₂ S.X₃ S.g (V : Subgroup G))).hom
  -- `proj₃` kills the norm filtration `B_V = ker(mk')`.
  have hproj3_ker : ∀ b, b ∈ normFiltration S.X₃ V → proj₃.hom b = 0 := by
    intro b hb
    exact (QuotientAddGroup.eq_zero_iff b).2 hb
  -- `li₂.inv ∘ proj₂` is surjective (`mk'` surjective, `li₂.inv` bijective).
  have hcompsurj : Function.Surjective (fun x => li₂.inv.hom (proj₂.hom x)) := by
    intro z
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk'_surjective (normFiltration S.X₂ V)
      (li₂.hom.hom z)
    refine ⟨q, ?_⟩
    have hpq : proj₂.hom q = li₂.hom.hom z := hq
    simp only [hpq]
    have := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom li₂.hom_inv_id) z
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using this
  -- `li₃.inv` is injective.
  have hli3_inj : Function.Injective li₃.inv.hom := by
    intro a b hab
    have ha := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom li₃.inv_hom_id) a
    have hb := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom li₃.inv_hom_id) b
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  constructor
  · intro hmem
    rw [AddSubgroup.mem_sup] at hmem
    obtain ⟨y, hy, b, hb, hyb⟩ := hmem
    obtain ⟨x, hx⟩ := hy
    refine ⟨li₂.inv.hom (proj₂.hom x), ?_⟩
    -- `T (li₂.inv (proj₂ x)) = li₃.inv (proj₃ (gG x)) = li₃.inv (proj₃ gen)`.
    rw [← hnat x]
    have hgen : proj₃.hom (gG.hom x) = proj₃.hom gen := by
      have : gen = gG.hom x + b := by rw [hx]; exact hyb.symm
      rw [this, map_add, hproj3_ker b hb, add_zero]
    rw [hgen]
  · rintro ⟨a, ha⟩
    obtain ⟨x, hx⟩ := hcompsurj a
    have hx' : li₂.inv.hom (proj₂.hom x) = a := hx
    rw [AddSubgroup.mem_sup]
    -- `gen - gG x ∈ B_V` from `proj₃ (gG x) = proj₃ gen`.
    have hTeq : li₃.inv.hom (proj₃.hom (gG.hom x)) = li₃.inv.hom (proj₃.hom gen) := by
      rw [hnat x, hx', ha]
    have hproj : proj₃.hom (gG.hom x) = proj₃.hom gen := hli3_inj hTeq
    have hz : proj₃.hom (gen - gG.hom x) = 0 := by
      rw [map_sub, hproj, sub_self]
    have hmemB : gen - gG.hom x ∈ normFiltration S.X₃ V :=
      (QuotientAddGroup.eq_zero_iff (gen - gG.hom x)).1 hz
    exact ⟨gG.hom x, ⟨x, rfl⟩, gen - gG.hom x, hmemB, by abel⟩

omit [TotallyDisconnectedSpace G] in
/-- **Layer-`V` exactness↔membership equivalence** (child α of the integral
finite-layer norm congruence, blueprint `profinite-cohom:topology`(ii) /
`profinite-cohom:tate-les`, seam `i = 0`).

For a fixed but arbitrary open normal `V ≤ U₀`, the integral membership
`gen ∈ range(g^G) ⊔ B_V` (with `B_V := normFiltration S.X₃ V`) is equivalent to
the vanishing `δ_V([gen]) = 0` of the finite-layer Tate connecting map at layer
`V`, applied to the class `[gen] ∈ Ĥ⁰(G/V, X₃^V) = X₃^G/B_V`.

This carries no divisibility / deep-layer content (that is child β); it is the
per-layer identity obtained from the finite-group Tate exactness
`TateCohomology.exact₃ (layerShortExact … V hV) 0` (image of `g` on `Ĥ⁰` = kernel of
`δ_V`) combined with the membership–class translation
`tateProfiniteLayerVClass_mem_range_iff`. The exactness half is machine-checked
here; only the identification translation is deferred. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: layer-V exactness↔membership)
-- blueprint.tex profinite-cohom:topology (ii)
theorem tateProfiniteLayerV_mem_range_sup_iff_deltaV_zero
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (V : OpenNormalSubgroup G) (hV : (V : Subgroup G) ≤ (U₀ : Subgroup G))
    (gen : (Rep.invariantsFunctor ℤ G).obj S.X₃) :
    (gen ∈ (((Rep.invariantsFunctor ℤ G).map S.g).hom.range.toAddSubgroup)
              ⊔ normFiltration S.X₃ V)
    ↔ (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V hV) 0).hom
          ((tateProfiniteLayerZeroIso S.X₃ V).inv.hom
            ((tateProfiniteZeroLayerProj S.X₃ V).hom gen)) = 0 := by
  -- Finite-group Tate exactness at layer `V`, degree 0/1, at the middle spot
  -- `Ĥ⁰(G/V, X₃^V)`: `range((tCF 0).map g) = ker(δ_V)`.
  have hexact : LinearMap.range ((_root_.tateCohomologyFunctor 0).map
        (S.map (Rep.quotientToInvariantsFunctor ℤ (V : Subgroup G))).g).hom
      = LinearMap.ker
          (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V hV) 0).hom :=
    (TateCohomology.exact₃
      (layerShortExact S hS U₀ h₁ h₂ h₃ V hV) 0).moduleCat_range_eq_ker
  rw [tateProfiniteLayerVClass_mem_range_iff S hS U₀ h₁ h₂ h₃ V hV gen, hexact]
  exact LinearMap.mem_ker
    (f := (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V hV) 0).hom)

omit [TotallyDisconnectedSpace G] in
/-- **Source `Ĥ⁰`-layer compatibility of the norm-generator class under the
degree-`0` layer deflation `V → U₀`.** The layer-`V` class `[gen]_V` of a
`G`-invariant-projected element `gen` (obtained via the layer projection
`tateProfiniteZeroLayerProj S.X₃ V` and the layer-zero identification
`(tateProfiniteLayerZeroIso S.X₃ V).inv`) is carried by the `Ĥ⁰`-source layer
deflation `layerDeflationTateZero` (`= tateProfiniteTransition S.X₃ hV 0`) onto
the layer-`U₀` class `[gen]_{U₀}`.

This is a pure degree-`0` layer-quotient identity (NOT a `δ`-statement): under
the layer-zero identifications `Ĥ⁰(G/W, X₃^W) ≅ X₃^G / B_W`, the deflation
`V → U₀` becomes the canonical quotient projection `X₃^G/B_V ↠ X₃^G/B_{U₀}`
(`normFiltration_mono : B_V ⊆ B_{U₀}`), which manifestly sends the class of `gen`
to the class of `gen`. It is the single genuinely-new, strictly-smaller
source-compatibility input consumed by `tateProfiniteNormGen_delta_layer_res_naturality`. -/
-- blueprint.tex profinite-cohom:topology (ii) (finite layer `A^G/N_{G/V}A^V`, deflation V → U₀)
theorem tateProfiniteNormGen_layerDeflationTateZero_eq
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (V : OpenNormalSubgroup G) (hV : (V : Subgroup G) ≤ (U₀ : Subgroup G))
    (gen : (Rep.invariantsFunctor ℤ G).obj S.X₃) :
    (layerDeflationTateZero S U₀ (Opposite.op ⟨V, hV⟩) hV).hom
        ((tateProfiniteLayerZeroIso S.X₃ V).inv.hom
          ((tateProfiniteZeroLayerProj S.X₃ V).hom gen))
      = (tateProfiniteLayerZeroIso S.X₃ U₀).inv.hom
          ((tateProfiniteZeroLayerProj S.X₃ U₀).hom gen) := by
  -- `hS`, `h₁`-`h₃` are binders of `port-source`'s statement that the proof does not use.
  have _ := hS; have _ := h₁; have _ := h₂; have _ := h₃
  -- `layerDeflationTateZero = tateProfiniteTransition S.X₃ hV 0`; expose it.
  rw [layerDeflationTateZero]
  -- Work with the class `z := [gen]_V ∈ A^G / B_V`.
  set z := (tateProfiniteZeroLayerProj S.X₃ V).hom gen with hz
  -- The transition-quotient compatibility square, applied pointwise at `z`:
  --   (li_U).hom (transition (li_V.inv z)) = normFiltrationQuotientMap z.
  have key : (tateProfiniteLayerZeroIso S.X₃ U₀).hom.hom
        ((tateProfiniteTransition S.X₃ hV 0 (le_refl 0)).hom
          ((tateProfiniteLayerZeroIso S.X₃ V).inv.hom z))
      = (normFiltrationQuotientMap S.X₃ hV).hom z := by
    have h := congrArg (fun m => m z)
      (tateProfiniteTransition_zero_eq_quotientMap S.X₃ hV)
    simpa only [CategoryTheory.comp_apply] using h
  -- The raw quotient transition carries the class of `gen` to the class of `gen`:
  --   normFiltrationQuotientMap [gen]_V = [gen]_{U₀}.
  have hquot : (normFiltrationQuotientMap S.X₃ hV).hom z
      = (tateProfiniteZeroLayerProj S.X₃ U₀).hom gen := by
    simp [hz, normFiltrationQuotientMap, tateProfiniteZeroLayerProj]
  -- Rewrite the target class as `li_U.inv (normFiltrationQuotientMap z)`, then use `key`
  -- to fold it back through `li_U.hom` and cancel the iso pointwise.
  -- Pointwise `hom ≫ inv = 𝟙` cancellation for the layer-`U₀` iso.
  have hc : ∀ w, (tateProfiniteLayerZeroIso S.X₃ U₀).inv.hom
        ((tateProfiniteLayerZeroIso S.X₃ U₀).hom.hom w) = w := by
    intro w
    have := congrArg (fun m => m w) (tateProfiniteLayerZeroIso S.X₃ U₀).hom_inv_id
    simpa only [CategoryTheory.comp_apply, ModuleCat.id_apply] using this
  rw [← hquot, ← key, hc]

omit [TotallyDisconnectedSpace G] in
-- `Rep.quotientToInvariantsFunctor` is `@[implicit_reducible]` upstream (Mathlib v4.36); seal
-- retired.
/-- **Layer-restriction naturality of the finite Tate `δ` across `V ≤ U₀`**
(child γ, task `profinite-cohom-16-5-3-2-2-1-1-2-4-2-1-1`).

For `V ≤ U₀` open normal (fixed at `U₀`) and `gen : (invariantsFunctor ℤ G).obj
S.X₃`, the layer-`V` finite Tate connecting class `δ_V([gen]_V)` equals the
layer-`V` inflation (`tateInflationMapH1 (A := S.X₁) hV`) of the layer-`U₀` class
`δ_{U₀}([gen]_{U₀})`, where `[gen]_W := (tateProfiniteLayerZeroIso S.X₃ W).inv.hom
((tateProfiniteZeroLayerProj S.X₃ W).hom gen)`.

This is the res(inflation)-naturality of the finite-layer Tate `δ` that the
deep-layer vanishing proof needs; injectivity of `tateInflationMapH1`
(`mono_inflationMap`) then lets it descend `δ_{U₀} = 0 ⇒ δ_V = 0`.

Proof: the fully-proven morphism-level deflate–boundary–inflate square
`layerδ_eq_deflation_comp` (`TateLayerDeltaSquare.lean`) gives
`δ_V = layerDeflationTateZero ≫ (δ_{U₀} ≫ tateInflationMapH1)` as morphisms;
applying it pointwise at `[gen]_V` and rewriting the source leg by
`tateProfiniteNormGen_layerDeflationTateZero_eq` (`[gen]_V ↦ [gen]_{U₀}`) yields
the claim. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: layer-δ res-naturality across V ≤ U₀)
theorem tateProfiniteNormGen_delta_layer_res_naturality
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (V : OpenNormalSubgroup G) (hV : (V : Subgroup G) ≤ (U₀ : Subgroup G))
    (gen : (Rep.invariantsFunctor ℤ G).obj S.X₃) :
    (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V hV) 0).hom
        ((tateProfiniteLayerZeroIso S.X₃ V).inv.hom
          ((tateProfiniteZeroLayerProj S.X₃ V).hom gen))
      = (tateInflationMapH1 (A := S.X₁) hV).hom
          ((TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0).hom
            ((tateProfiniteLayerZeroIso S.X₃ U₀).inv.hom
              ((tateProfiniteZeroLayerProj S.X₃ U₀).hom gen))) := by
  -- The deflate–boundary–inflate square as an equation of morphisms at layer `V`.
  have hmor := layerδ_eq_deflation_comp S hS U₀ h₁ h₂ h₃ (Opposite.op ⟨V, hV⟩) hV
  -- Apply the morphism equation pointwise at `[gen]_V` (avoids a `rw`-motive
  -- instance-transparency failure on the composite), unfold the composition, and
  -- rewrite the source leg `layerDeflationTateZero [gen]_V = [gen]_{U₀}`.
  -- `(f ≫ g).hom x = g.hom (f.hom x)` holds by `rfl` (`ModuleCat.hom_comp` and
  -- `LinearMap.comp_apply` are definitional), so the composite value is
  -- definitionally the nested `.hom` form; we thus transport `hmor` through
  -- `LinearMap.congr_fun` and match the nested form by `rfl` (a `rw [hmor]` here
  -- fails a motive instance-transparency check on the composite's defeq types).
  have hsrc := tateProfiniteNormGen_layerDeflationTateZero_eq S hS U₀ h₁ h₂ h₃ V hV gen
  calc (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V hV) 0).hom
          ((tateProfiniteLayerZeroIso S.X₃ V).inv.hom
            ((tateProfiniteZeroLayerProj S.X₃ V).hom gen))
      = (tateInflationMapH1 (A := S.X₁) hV).hom
          ((TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0).hom
            ((layerDeflationTateZero S U₀ (Opposite.op ⟨V, hV⟩) hV).hom
              ((tateProfiniteLayerZeroIso S.X₃ V).inv.hom
                ((tateProfiniteZeroLayerProj S.X₃ V).hom gen)))) :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hmor)
          ((tateProfiniteLayerZeroIso S.X₃ V).inv.hom
            ((tateProfiniteZeroLayerProj S.X₃ V).hom gen))
    _ = (tateInflationMapH1 (A := S.X₁) hV).hom
          ((TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0).hom
            ((tateProfiniteLayerZeroIso S.X₃ U₀).inv.hom
              ((tateProfiniteZeroLayerProj S.X₃ U₀).hom gen))) := by
        rw [hsrc]

omit [TotallyDisconnectedSpace G] in
/-- **Deep-layer `δ_V` vanishing** (child β of the integral finite-layer norm
congruence `tateProfiniteNormGen_mem_range_sup_normFiltration`, parent
`profinite-cohom-16-5-3-2-2-1-1-2-4`).

For a `U₀`-norm generator `gen ∈ normFiltration S.X₃ U₀` and any exponent `N`,
there is an open normal `V ≤ U₀` with `p^N ∣ [U₀ : V]` at which the finite-layer
Tate connecting obstruction of the class of `gen` vanishes:

  `δ_V([gen]) = 0` in `Ĥ¹(G/V, S.X₁^V)`,

where `δ_V := TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V hV) 0`
is the finite-group Tate boundary at layer `V`, and `[gen]` is the class of `gen`
in `Ĥ⁰(G/V, S.X₃^V) = S.X₃^G / B_V`, obtained by projecting `gen` onto the finite
layer (`tateProfiniteZeroLayerProj S.X₃ V`) and transporting through the layer-zero
identification (`(tateProfiniteLayerZeroIso S.X₃ V).inv`), exactly as in child α
(`profinite-cohom-16-5-3-2-2-1-1-2-4-1`).

Proof route (parent notes RUN 3 item 4): as `V ≤ U₀` shrinks, restriction sends
the obstruction into the finite group `H¹(V, S.X₁)` (`S.X₁` finite over `ℤ`,
`V` open); corestriction naturality `cor ∘ res = ·[U₀:V]` of the finite Tate `δ`,
together with the `p`-divisibility supplied by `hp` (relating `#(G/V)` to
`[U₀:V]·#(G/U₀)`), kills the `p`-part of the (finite) obstruction for deep enough
`V`. The corestriction / finite-group-annihilation inputs are deferred to the
proof child. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: deep-layer δ_V vanishing)
-- blueprint.tex profinite-cohom:topology (ii) (B_V, deep-layer vanishing of δ_V)
-- Length (l30-1): ~45 lines. Necessary: it assembles the restriction/corestriction
-- annihilation with the `p`-divisibility `hp` at a chosen deep layer; each step is a cited
-- lemma. No construction defect found; not circular.
theorem tateProfiniteNormGen_deepLayer_delta_eq_zero
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (hp : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (gen : (Rep.invariantsFunctor ℤ G).obj S.X₃)
    (hgen : gen ∈ normFiltration S.X₃ U₀) (N : ℕ) :
    ∃ V : OpenNormalSubgroup G, ∃ hV : (V : Subgroup G) ≤ (U₀ : Subgroup G),
      ((p : ℤ) ^ N ∣ (((V : Subgroup G).subgroupOf (U₀ : Subgroup G)).index : ℤ)) ∧
      (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V hV) 0).hom
          ((tateProfiniteLayerZeroIso S.X₃ V).inv.hom
            ((tateProfiniteZeroLayerProj S.X₃ V).hom gen)) = 0 := by
  classical
  -- STEP 1 (index bookkeeping): choose `V = V' ⊓ U₀ ≤ U₀` with `p^N ∣ [U₀:V]`.
  -- Same arithmetic as the proven `hcof` block of `tateProfiniteZero_padic_iso`
  -- (`TateProfiniteNormMult.lean`): take `hp` at exponent `N + v_p([G:U₀])`, so
  -- the extra factor `[G:U₀]` in `[G:V] = [U₀:V]·[G:U₀]` is absorbed.
  have hp' : p.Prime := Fact.out
  set d := (U₀ : Subgroup G).index with hd_def
  have hd0 : d ≠ 0 := Subgroup.index_ne_zero_of_finite
  obtain ⟨V', hV'⟩ := hp (N + d.factorization p)
  have hV'idx : (p : ℕ) ^ (N + d.factorization p) ∣ (V' : Subgroup G).index := by
    rw [Subgroup.index_eq_card]; exact hV'
  refine ⟨V' ⊓ U₀, inf_le_right, ?_, ?_⟩
  · -- `p^N ∣ [U₀ : V]` as an integer.
    set V : OpenNormalSubgroup G := V' ⊓ U₀ with hV_def
    have hVU0 : (V : Subgroup G) ≤ (U₀ : Subgroup G) := inf_le_right
    have hVV' : (V : Subgroup G) ≤ (V' : Subgroup G) := inf_le_left
    have hVindex_ne : (V : Subgroup G).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have hdvdV : p ^ (N + d.factorization p) ∣ (V : Subgroup G).index :=
      hV'idx.trans (Subgroup.index_dvd_of_le hVV')
    have hmul : ((V : Subgroup G).subgroupOf (U₀ : Subgroup G)).index * d
        = (V : Subgroup G).index := by
      rw [hd_def]; exact Subgroup.relIndex_mul_index hVU0
    set m := ((V : Subgroup G).subgroupOf (U₀ : Subgroup G)).index with hm_def
    have hm_ne : m ≠ 0 := by
      intro h; rw [h, zero_mul] at hmul; exact hVindex_ne hmul.symm
    have hpN : p ^ N ∣ m := by
      rw [hp'.pow_dvd_iff_le_factorization hm_ne]
      have hfac : N + d.factorization p ≤ ((V : Subgroup G).index).factorization p :=
        (hp'.pow_dvd_iff_le_factorization hVindex_ne).mp hdvdV
      rw [← hmul, Nat.factorization_mul hm_ne hd0] at hfac
      simp only [Finsupp.coe_add, Pi.add_apply] at hfac; omega
    have hcast := Int.natCast_dvd_natCast.mpr hpN
    push_cast at hcast ⊢; exact hcast
  · -- STEP 2 (vanishing): `δ_V([gen]) = inf(δ_{U₀}([gen]_{U₀}))` (child γ,
    -- `tateProfiniteNormGen_delta_layer_res_naturality`). At layer `U₀` the
    -- obstruction already vanishes: `gen ∈ B_{U₀} = normFiltration S.X₃ U₀`
    -- (`hgen`), so `gen ∈ range(g^G) ⊔ B_{U₀}`, and
    -- `tateProfiniteLayerV_mem_range_sup_iff_deltaV_zero` (at `V = U₀`, `le_rfl`)
    -- gives `δ_{U₀}([gen]_{U₀}) = 0`. Inflating `0` (child γ) yields `δ_V = 0`.
    have hdU0 : (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0).hom
          ((tateProfiniteLayerZeroIso S.X₃ U₀).inv.hom
            ((tateProfiniteZeroLayerProj S.X₃ U₀).hom gen)) = 0 := by
      rw [← tateProfiniteLayerV_mem_range_sup_iff_deltaV_zero S hS U₀ h₁ h₂ h₃ U₀ le_rfl gen]
      exact AddSubgroup.mem_sup_right hgen
    rw [tateProfiniteNormGen_delta_layer_res_naturality S hS U₀ h₁ h₂ h₃
      (V' ⊓ U₀) inf_le_right gen, hdU0]
    exact map_zero _

omit [TotallyDisconnectedSpace G] in
-- Performance: measured proof cost ~1.1k heartbeats (`hygiene-heartbeats-20`);
-- the former `maxHeartbeats 1600000` override was retired (default budget suffices).
/-- **Integral finite-layer norm congruence** (the genuinely cohomological crux of
the degree-`0` profinite Tate seam inclusion `tateProfiniteπPZero_seam_ker_le_range`).

A `U₀`-norm generator `gen ∈ normFiltration S.X₃ U₀ = N_{G/U₀}(S.X₃)^{U₀}` has
the shape `gen = N_{G/U₀} y` for a *merely `U₀`-fixed* `y ∈ S.X₃^{U₀}` (NOT a
`G`-invariant one). Its class need not lie in `range(g^G)` at layer `U₀`; the
obstruction is the connecting class `δ_{U₀}(y)` in the continuous `H¹(·, S.X₁)`.
As the open normal `V ≤ U₀` shrinks, restriction sends this obstruction into the
finite group `H¹(V, S.X₁)` (`S.X₁` finite over `ℤ`, `V` open), and the `p`-part
is killed for deep enough `V` — the same finite-layer / inflation–restriction
input tied to the `normFiltration_le_pow` divisibility governing `B_V ⊆ p^N A^G`.
Equivalently (finite-layer Tate exactness `seamLayerTate_exact₃` transported to
layer `V`), `gen ∈ range(g^G) + B_V` iff `δ_V([gen]) = 0`, which holds for deep
`V` by corestriction naturality of the finite Tate `δ` and the `p`-divisibility
supplied by `hp`.

Stated INTEGRALLY (no `⊗ ℤ_p`); this is the per-layer content the parent
`profinite-cohom-16-5-3-2-2-1-1-2` Krull-intersection glue consumes. It is NOT
circular: it does not depend on the parent and asserts genuinely different,
per-layer content. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: integral finite-layer norm congruence)
-- blueprint.tex profinite-cohom:topology (ii) (B_V, N_{G/V}A^V, deep-layer vanishing)
-- Universe note: `G : Type` (universe `0`) throughout this `PadicTarget` section,
-- and the consumed children `tateProfiniteNormGen_deepLayer_delta_eq_zero` /
-- `tateProfiniteLayerV_mem_range_sup_iff_deltaV_zero` are (via `tateProfiniteLayerZeroIso`)
-- monomorphic at the `ModuleCat` universe `0`. Pin `Rep.{0,0,0}` here so this lemma
-- is likewise universe-`0` (its only meaningful instantiation) rather than acquiring a
-- free module-universe parameter; this is purely a universe pin, not a change of content.
theorem tateProfiniteNormGen_mem_range_sup_normFiltration
    (S : ShortComplex (Rep.{0, 0, 0} ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (hp : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (gen : (Rep.invariantsFunctor ℤ G).obj S.X₃)
    (hgen : gen ∈ normFiltration S.X₃ U₀) (N : ℕ) :
    ∃ V : OpenNormalSubgroup G, (V : Subgroup G) ≤ (U₀ : Subgroup G) ∧
      ((p : ℤ) ^ N ∣ (((V : Subgroup G).subgroupOf (U₀ : Subgroup G)).index : ℤ)) ∧
      gen ∈ (((Rep.invariantsFunctor ℤ G).map S.g).hom.range.toAddSubgroup)
              ⊔ normFiltration S.X₃ V := by
  -- Child β (`-4-2`): deep `V ≤ U₀` with `p^N ∣ [U₀:V]` at which `δ_V([gen]) = 0`.
  obtain ⟨V, hV, hdiv, hδ⟩ :=
    tateProfiniteNormGen_deepLayer_delta_eq_zero (S := S) (hS := hS) (U₀ := U₀)
      (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (p := p) (hp := hp) (gen := gen)
      (hgen := hgen) (N := N)
  -- Child α (`-4-1`): the layer-`V` exactness↔membership equivalence converts the
  -- vanishing of `δ_V([gen])` into the desired `range(g^G) ⊔ B_V` membership.
  refine ⟨V, hV, hdiv, ?_⟩
  rw [tateProfiniteLayerV_mem_range_sup_iff_deltaV_zero (S := S) (hS := hS)
    (U₀ := U₀) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (V := V) (hV := hV) (gen := gen)]
  exact hδ

set_option backward.isDefEq.respectTransparency false in
/-- **`extendScalars ℤ→ℤ_[p]` integer-scalar absorption on the tensor carrier.**
On the degree-`0` `p`-adic Tate object the carrier is
`↥((extendScalars (Int.castRingHom ℤ_[p])).obj M) = TensorProduct ℤ ℤ_[p] M`, and
an integer scalar on the second tensor factor is the corresponding `ℤ_[p]`-cast
scalar on the whole element, taken with the OBJECT's `ℤ_[p]`-module instance.
This resolves the `extendScalars`/`restrictScalars` `ℤ_[p]`-module instance
diamond that blocks the seam Krull absorption in
`tateProfiniteπPZero_seam_ker_le_range`.  CFT-content-free, reusable.

The `backward.isDefEq.respectTransparency false` option mirrors Mathlib's
`ModuleCat.ExtendScalars.smul_tmul`: it lets the object's `ℤ_[p]`-module instance
(`TensorProduct.leftModule` on the `restrictScalars` first factor) be found
through the `⊗ₜ[ℤ, f]` notation, which pins the first factor's type to `ℤ_[p]`
via `Module.compHom`. -/
theorem extendScalars_padic_one_tmul_zsmul {M : ModuleCat.{0} ℤ}
    (p : ℕ) [Fact p.Prime] (r : ℤ) (m : M) :
    ((1 : ℤ_[p]) ⊗ₜ[ℤ, Int.castRingHom ℤ_[p]] (r • m)
      : (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj M)
      = (r : ℤ_[p]) • ((1 : ℤ_[p]) ⊗ₜ[ℤ, Int.castRingHom ℤ_[p]] m
          : (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj M) := by
  -- The unit `η : M ⟶ (restrictScalars f).obj ((extendScalars f).obj M)`,
  -- `η m = 1 ⊗ₜ m`, is `ℤ`-linear, so `1 ⊗ₜ (r • m) = r • (1 ⊗ₜ m)` where the
  -- right `•` is the `ℤ`-action on the `restrictScalars` carrier.  That `ℤ`-action
  -- is `Module.compHom … f`, i.e. `r • x = f r • x = (r : ℤ_[p]) • x` in the
  -- object's `ℤ_[p]`-module (`restrictScalars.smul_def'`), which is the goal's RHS.
  -- This routes around the `extendScalars`/`restrictScalars` instance diamond by
  -- using the honest ℤ-linear map instead of `TensorProduct.smul_tmul`.
  have e1 :=
    ((ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℤ_[p])).unit.app M).hom.map_smul r m
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply,
    ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at e1
  -- `e1 : 1 ⊗ₜ (r • m) = r • (1 ⊗ₜ m)`; the RHS `ℤ`-smul is `Module.compHom … f`,
  -- rewritten to the goal's `ℤ_[p]`-smul `(r : ℤ_[p]) • •` via `smul_def'`.  The two
  -- `ℤ`-smul instances on `↑M` (module-smul vs `zsmul`) are reconciled by `convert`.
  -- The only residual is the `ℤ`-smul diamond on `↑M` (`zsmul` vs the `ModuleCat ℤ`
  -- module-smul), closed by `int_smul_eq_zsmul`.
  convert e1 using 2
  all_goals first | rfl | exact (int_smul_eq_zsmul _ r m).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Generator span-inclusion for `extendScalars ℤ→ℤ_[p]` of a `ModuleCat` map.**
For `f : M ⟶ N` in `ModuleCat ℤ` and a `ℤ_[p]`-submodule `R` of the base-changed
target `(extendScalars f').obj N = ℤ_[p] ⊗ N`, if every generator `1 ⊗ f m` lies
in `R`, then the whole range of `(extendScalars f').map f` lies in `R`.  This is
a `TensorProduct.induction_on` over the base-changed source, isolated here so the
`extendScalars`/raw-`TensorProduct` carrier instance diamond (the `AddCommMonoid`,
`Module`, and semiring instances on `↥((extendScalars f').obj M)` are not
syntactically the raw `TensorProduct` ones) is handled once and reused.
CFT-content-free, reusable. -/
-- blueprint.tex profinite-cohom:topology (ii) (base-change of the norm-filtration inclusion);
-- pure module theory, no blueprint node of its own.
theorem extendScalars_padic_map_range_le {M N : ModuleCat.{0} ℤ}
    (p : ℕ) [Fact p.Prime] (f : M ⟶ N)
    (R : Submodule ℤ_[p] ↥((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj N))
    (h : ∀ m : M, ((1 : ℤ_[p]) ⊗ₜ[ℤ, Int.castRingHom ℤ_[p]] (f.hom m)
        : (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj N) ∈ R) :
    LinearMap.range ((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map f).hom ≤ R := by
  -- `TensorProduct.induction_on` over the base-changed source: the `ℤ_[p]`-span of
  -- pure tensors `s ⊗ f m = s • (1 ⊗ f m)` sits in `R` by `h` + `R.smul_mem`.
  -- The `set_option backward.isDefEq.respectTransparency false` (mirroring Mathlib's
  -- `ExtendScalars.map'_comp`/`smul_tmul`/`map_tmul`) lets `induction_on`,
  -- `map_zero`, `map_add`, `map_tmul` and `smul_tmul` fire through the carrier
  -- instance diamond.
  rintro x ⟨y, rfl⟩
  induction y using TensorProduct.inductionOn with
  | tmul s m =>
      -- `(extendScalars f).map f (s ⊗ₜ m) = s ⊗ₜ f m = s • (1 ⊗ₜ f m) ∈ R`.
      -- `s` is typed in the `restrictScalars` carrier but is defeq `ℤ_[p]`, so
      -- `R.smul_mem s _` elaborates it as the `ℤ_[p]` scalar (expected-type defeq).
      rw [ModuleCat.ExtendScalars.map_tmul]
      have hsmul := R.smul_mem s (h m)
      rwa [ModuleCat.ExtendScalars.smul_tmul, mul_one] at hsmul
  | add a b ha hb =>
      rw [map_add]
      exact R.add_mem ha hb

omit [TotallyDisconnectedSpace G] in
/-- **`p`-adic norm absorption at the seam** (the genuinely hard core of the
profinite Tate LES seam, blueprint `profinite-cohom:tate-les` lines 5620–5660
together with `profinite-cohom:topology`(ii)).

The fixed-layer projection
`π₃ := tateProfiniteπ S.X₃ 0 le_rfl U₀ : Ĥ⁰(G,A'') → Ĥ⁰(G/U₀, A''^{U₀})`
(`= A''^G / N_{G/U₀}A''`) is surjective but **not** injective: integrally its
kernel is the deeper norm subgroups `N_{G/V}A''` (`V ⊆ U₀`), so the integral
seam composite is *not* exact at the middle spot. After `⊗ ℤ_p` the deeper
norms are killed (`normFiltration_le_pow` together with the `p^∞ ∣ #G`
hypothesis `hp`), so the integral-exactness defect is absorbed and
`ker(π₃(p)) ⊆ im(g(p))`, where now (per the degree-`0` object repair,
`profinite-cohom-16-5-3-2-2-1-1-2-1-1`) `π₃(p) := tateProfiniteπPZero S.X₃ p U₀`
and `g(p) := tateProfiniteMapPZero S.X₂ S.X₃ S.g p`, both re-homed into the
corrected degree-`0` target `tateProfinitePadicZero · p = A^G ⊗ ℤ_p`
(`= invLimPrimary (normFiltration ·) p`), where the deeper norms genuinely
vanish — NOT the old, broken `(invLim) ⊗ ℤ_p`.

This is the inclusion the seam assembly (`profinite-cohom-16-5-3-2-2-2`) consumes
to upgrade the finite-layer exactness `seamLayerTate_exact₃` — which only
controls the image of `π₃(p) ≫ TateCohomology.δ(p)` — to genuine exactness of the
`p`-primary seam short complex `(g(p), δ_p)` at `Ĥ⁰(G,A'')(p)`.

Proof deferred to `profinite-cohom-16-5-3-2-2-1-1`: it requires transporting the
integral kernel description of `tateProfiniteπ … U₀` through the `⊗ ℤ_p`
functor and applying the `p`-adic vanishing of the norm filtration
(`tateProfiniteZero_padic_iso`, `normFiltration_le_pow`, `norm_mult_U0`). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: p-adic norm absorption)
-- blueprint.tex profinite-cohom:topology (ii) (norms N_{G/V}A'' die after ⊗ ℤ_p)
-- FAITHFUL re-statement in the corrected degree-`0` target `tateProfinitePadicZero`
-- (`= A^G ⊗ ℤ_p = invLimPrimary (normFiltration ·) p`), where the deeper norms
-- genuinely vanish. This is the version the seam assembly should consume.
-- Deliverable 3 of `profinite-cohom-16-5-3-2-2-1-1-2-1-1`.
-- Length (l30-1): ~80 lines. Necessary? The proof is flatness of `⊗ ℤ_p` (kernel of
-- `π₃(p)` = `ℤ_p`-span of the norm generators) plus the Krull-intersection step
-- `padic_krull_mem`; the inner `key` membership (~40 lines) is the extraction candidate (a
-- lemma "`1 ⊗ b ∈ range g(p) ⊔ p^n • ⊤` for `b ∈ B_{U₀}`"), single consumer, left inline. The
-- `extendScalars` carrier diamond forces the restated `Module.Finite` instance. Not circular.
theorem tateProfiniteπPZero_seam_ker_le_range (S : ShortComplex (Rep.{0, 0, 0} ℤ G))
    (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (hp : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    LinearMap.ker (tateProfiniteπPZero S.X₃ p U₀).hom
      ≤ LinearMap.range (tateProfiniteMapPZero S.X₂ S.X₃ S.g p).hom := by
  have : Module.Finite ℤ_[p] ↥((ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p])).obj
      ((Rep.invariantsFunctor ℤ G).obj S.X₃)) :=
    tateProfinitePadicZero_moduleFinite S.X₃ p
  -- Unfold `π₃(p)`/`g(p)` to their `extendScalars`-of-integral-map definitions so every
  -- object below is the SAME term `extendScalars.obj (invariantsFunctor.obj S.X₃)`
  -- (avoids a folded/unfolded `tateProfinitePadicZero` ModuleCat-instance mismatch).
  change LinearMap.ker ((ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p])).map
        (tateProfiniteZeroLayerProj S.X₃ U₀)).hom
      ≤ LinearMap.range ((ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p])).map
        ((Rep.invariantsFunctor ℤ G).map S.g)).hom
  set R := LinearMap.range ((ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p])).map
        ((Rep.invariantsFunctor ℤ G).map S.g)).hom with hR
  -- `ι m := 1 ⊗ₜ m`, landing in `extendScalars.obj (invariantsFunctor.obj S.X₃)`.
  let ι : ↥((Rep.invariantsFunctor ℤ G).obj S.X₃)
      → ↥((ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p])).obj
          ((Rep.invariantsFunctor ℤ G).obj S.X₃)) :=
    fun m => (1 : ℤ_[p]) ⊗ₜ[ℤ, Int.castRingHom ℤ_[p]] m
  have hι : ∀ m, ι m = ((1 : ℤ_[p]) ⊗ₜ[ℤ, Int.castRingHom ℤ_[p]] m
      : (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj
          ((Rep.invariantsFunctor ℤ G).obj S.X₃)) := fun _ => rfl
  -- KEY: each norm generator `1 ⊗ b`, `b ∈ B_{U₀}`, lands in `range(g(p))`.
  have key : ∀ b : ↥((Rep.invariantsFunctor ℤ G).obj S.X₃),
      b ∈ normFiltration S.X₃ U₀ → ι b ∈ R := by
    intro b hb
    apply padic_krull_mem R
    intro n
    -- Deep `V ≤ U₀`, `p^n ∣ [U₀:V]`, with `b ∈ range(g^G) ⊔ B_V` (finite-layer input).
    obtain ⟨V, hVU, hdiv, hmem⟩ :=
      tateProfiniteNormGen_mem_range_sup_normFiltration S hS U₀ h₁ h₂ h₃ p hp b hb n
    rw [AddSubgroup.mem_sup] at hmem
    obtain ⟨r, hr, c, hc, hrc⟩ := hmem
    have hsplit : ι b = ι r + ι c := by
      rw [hι b, hι r, hι c, ← hrc]
      exact TensorProduct.tmul_add (1 : ℤ_[p]) r c
    -- `ι r ∈ range(g(p))`: `r = g^G y`, and `g(p) = (⊗ ℤ_p)(g^G)`.
    have hpart1 : ι r ∈ R := by
      rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range] at hr
      obtain ⟨y, hy⟩ := hr
      rw [hR, LinearMap.mem_range]
      refine ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ, Int.castRingHom ℤ_[p]] y, ?_⟩
      rw [hι r]
      rw [ModuleCat.ExtendScalars.map_tmul]
      exact congrArg _ hy
    -- `ι c ∈ (p)ⁿ • ⊤`: `c ∈ B_V ⊆ pⁿ · A^G` (normFiltration_le_pow) + flatness.
    have hpart2 : ι c ∈ (Ideal.span {(p : ℤ_[p])}) ^ n
        • (⊤ : Submodule ℤ_[p] ↥((ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p])).obj
            ((Rep.invariantsFunctor ℤ G).obj S.X₃))) := by
      have hle := normFiltration_le_pow S.X₃ U₀ V (fun a g => h₃ a g g.2) hVU p n hdiv
      have hcmem := hle hc
      rw [AddMonoidHom.mem_range] at hcmem
      obtain ⟨c'0, hc'⟩ := hcmem
      simp only [smulAddHom_apply] at hc'
      -- Re-cast `c'0 : ↥S.X₃.ρ.invariants` into the ModuleCat carrier type (defeq).
      set c' : ↥((Rep.invariantsFunctor ℤ G).obj S.X₃) := c'0 with hc'def
      have hιc : ι c = (p : ℤ_[p]) ^ n • ι c' := by
        rw [hι c, hι c']
        rw [show (c : ↥((Rep.invariantsFunctor ℤ G).obj S.X₃)) = (p : ℤ) ^ n • c'
            from hc'.symm]
        rw [extendScalars_padic_one_tmul_zsmul p ((p : ℤ) ^ n) c']
        congr 1
        push_cast
        ring
      rw [hιc]
      exact Submodule.smul_mem_smul
        (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) Submodule.mem_top
    rw [hsplit]
    exact Submodule.add_mem_sup hpart1 hpart2
  -- Reduce `ker(π₃(p))` to the `ℤ_p`-span of the norm generators (flatness); the
  -- generator span-inclusion is the reusable `extendScalars` fact (child `-2-7`),
  -- fed the `key` membership of each `1 ⊗ b`.
  intro x hx
  have hx2 : x ∈ LinearMap.range ((ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p])).map
      (normFiltrationInclusion S.X₃ U₀)).hom :=
    tateProfiniteπPZero_ker_le_normFiltration_range S.X₃ p U₀ hx
  refine extendScalars_padic_map_range_le p (normFiltrationInclusion S.X₃ U₀) R ?_ hx2
  intro m
  -- `normFiltrationInclusion.hom m = ↑m ∈ normFiltration`, so `1 ⊗ ↑m ∈ R` by `key`.
  exact key m.1 m.2

omit [TotallyDisconnectedSpace G] in
/-- **Surjectivity of the corrected degree-`0` seam source projection after
`⊗ ℤ_p`.** The integral layer projection `tateProfiniteZeroLayerProj A U₀` is the
quotient map `A^G ↠ A^G/N_{G/U₀}A^{U₀}` (`QuotientAddGroup.mk'`), which is
surjective; `tateProfiniteπPZero A p U₀ = (⊗ ℤ_p)(that projection)` and
`extendScalars` (a left adjoint) preserves epis, so the `⊗ ℤ_p` image is again
surjective. This is the corrected-object analogue of
`tateProfiniteπP_seam_source_surjective` (TateLES.lean ~L920), re-homed onto
`tateProfinitePadicZero A p = A^G ⊗ ℤ_p`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: source projection is onto, corrected object)
-- blueprint.tex profinite-cohom:topology (ii)
theorem tateProfiniteπPZero_seam_source_surjective (A : Rep ℤ G) (p : ℕ) [Fact p.Prime]
    (U₀ : OpenNormalSubgroup G) :
    Function.Surjective ((ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p])).map
        (tateProfiniteZeroLayerProj.{0} A U₀)) := by
  -- The stated map is `tateProfiniteπPZero A p U₀` by definition
  -- (`tateProfiniteπPZero := extendScalars.map (tateProfiniteZeroLayerProj A U₀)`).
  -- The integral quotient projection `A^G ↠ A^G/N_{G/U₀}A^{U₀}` is surjective.
  have hInt : Function.Surjective (tateProfiniteZeroLayerProj.{0} A U₀) := by
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H a => exact ⟨a, rfl⟩
  have hepi : Epi (tateProfiniteZeroLayerProj.{0} A U₀) :=
    (ModuleCat.epi_iff_surjective _).2 hInt
  have : (ModuleCat.extendScalars.{0, 0, 0} (Int.castRingHom ℤ_[p])).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction
      (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℤ_[p]))
  exact (ModuleCat.epi_iff_surjective _).1 inferInstance

omit [TotallyDisconnectedSpace G] in
/-- **Seam factorization of `δ_p` through the corrected `U₀`-projection**
(`i = 0`), analogue of `tateProfiniteδPSeam_eq_πP_comp` (TateConnecting.lean ~L745).

The corrected degree-`0` `p`-primary seam boundary `tateProfiniteδPSeamZero`
factors, on its source `tateProfinitePadicZero S.X₃ p = A''^G ⊗ ℤ_p`, through the
corrected `⊗ ℤ_p` layer projection `tateProfiniteπPZero S.X₃ p U₀`, followed by
the `⊗ ℤ_p` image of the fixed-layer factor
`(tateProfiniteLayerZeroIso S.X₃ U₀).inv ≫ tateProfiniteδPSeamFixedLayer …`.

Definitional: unfold both defs and split with `Functor.map_comp`. -/
-- blueprint.tex profinite-cohom:tate-les
-- (seam i = 0: δ_p factors through the corrected U₀-projection)
theorem tateProfiniteδPSeamZero_eq_πPZero_comp (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime] :
    tateProfiniteδPSeamZero S hS U₀ h₁ h₂ h₃ p
      = tateProfiniteπPZero S.X₃ p U₀
        ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            ((tateProfiniteLayerZeroIso S.X₃ U₀).inv
              ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃) := by
  rw [tateProfiniteδPSeamZero, Functor.map_comp, tateProfiniteπPZero]

/-- **Induced finite-layer coefficient map** `A₂^G/N_{G/U₀}A₂^{U₀} →
A₃^G/N_{G/U₀}A₃^{U₀}` for `S.g`, built as the `tateProfiniteLayerZeroIso`-conjugate
of the finite-group Tate coefficient map
`(tateCohomologyFunctor 0).map (fixedRepMap S.X₂ S.X₃ S.g U₀)` on
`Ĥ⁰(G/U₀, ·^{U₀})`. This is the integral finite-layer map whose `⊗ ℤ_p` image
realises `g(p)` read on the finite layer (deliverable 3 below). -/
-- blueprint.tex profinite-cohom:topology (ii) (coefficient functoriality on the finite layer)
noncomputable def tateProfiniteZeroLayerMap (S : ShortComplex (Rep ℤ G))
    (U₀ : OpenNormalSubgroup G) :
    tateProfiniteZeroLayer S.X₂ U₀ ⟶ tateProfiniteZeroLayer S.X₃ U₀ :=
  (tateProfiniteLayerZeroIso S.X₂ U₀).inv
    ≫ (_root_.tateCohomologyFunctor 0).map (fixedRepMap S.X₂ S.X₃ S.g (U₀ : Subgroup G))
    ≫ (tateProfiniteLayerZeroIso S.X₃ U₀).hom


omit [TotallyDisconnectedSpace G] in
-- `Rep.quotientToInvariantsFunctor` is `@[implicit_reducible]` upstream (Mathlib v4.36); seal
-- retired.
/-- **The corrected degree-`0` seam composite is zero** (deliverable 1):
`g(p) ≫ δ_p = 0` in the corrected object `tateProfinitePadicZero`.

Both `tateProfiniteMapPZero` and `tateProfiniteδPSeamZero` are `⊗ ℤ_p` images of
integral maps, so the composite is the `⊗ ℤ_p` image of the integral composite
`g^G ≫ (proj₃ ≫ li₃⁻¹ ≫ tateProfiniteδPSeamFixedLayer)`. By the layer-identification
naturality `tateProfiniteZeroLayerProj_layerIso_naturality` this equals
`proj₂ ≫ li₂⁻¹ ≫ ((tateCohomologyFunctor 0).map (fixedRepMap g) ≫ δ-fixedLayer)`, and
`(tateCohomologyFunctor 0).map (fixedRepMap g) ≫ tateProfiniteδPSeamFixedLayer = 0`
since `tateProfiniteδPSeamFixedLayer` starts with the finite-group Tate boundary
`TateCohomology.δ` and `map g ≫ TateCohomology.δ = 0` (`TateCohomology.map_δ`). Analogue of the seam
branch of `tateProfinitePadicLES_comp_zero₃` (TateLES.lean ~L750). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: g(p) ≫ δ_p = 0, corrected object)
theorem tateProfinitePadicLES_comp_zero₃_seamZero (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime] :
    tateProfiniteMapPZero S.X₂ S.X₃ S.g p ≫ tateProfiniteδPSeamZero S hS U₀ h₁ h₂ h₃ p = 0 := by
  -- `map g ≫ δ-fixedLayer = 0` from the finite-group Tate composite-zero `map_δ`.
  have hmapδ : (_root_.tateCohomologyFunctor 0).map (fixedRepMap S.X₂ S.X₃ S.g (U₀ : Subgroup G))
        ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃ = 0 := by
    rw [tateProfiniteδPSeamFixedLayer, ← Category.assoc,
      show (_root_.tateCohomologyFunctor 0).map (fixedRepMap S.X₂ S.X₃ S.g (U₀ : Subgroup G))
            ≫ TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0 = 0 from
        TateCohomology.map_δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0,
      Limits.zero_comp]
  -- the integral composite `g^G ≫ (proj₃ ≫ li₃⁻¹ ≫ δ-fixedLayer)` is zero.
  have hint : (Rep.invariantsFunctor ℤ G).map S.g
        ≫ (tateProfiniteZeroLayerProj S.X₃ U₀
          ≫ (tateProfiniteLayerZeroIso S.X₃ U₀).inv
          ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃) = 0 := by
    have h := tateProfiniteZeroLayerProj_layerIso_naturality S U₀
    calc (Rep.invariantsFunctor ℤ G).map S.g
            ≫ (tateProfiniteZeroLayerProj S.X₃ U₀
              ≫ (tateProfiniteLayerZeroIso S.X₃ U₀).inv
              ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃)
          = ((Rep.invariantsFunctor ℤ G).map S.g ≫ tateProfiniteZeroLayerProj S.X₃ U₀
              ≫ (tateProfiniteLayerZeroIso S.X₃ U₀).inv)
              ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃ := by
            simp only [Category.assoc]
        _ = (tateProfiniteZeroLayerProj S.X₂ U₀ ≫ (tateProfiniteLayerZeroIso S.X₂ U₀).inv
              ≫ (_root_.tateCohomologyFunctor 0).map (fixedRepMap S.X₂ S.X₃ S.g (U₀ : Subgroup G)))
              ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃ := by rw [h]
        _ = tateProfiniteZeroLayerProj S.X₂ U₀ ≫ (tateProfiniteLayerZeroIso S.X₂ U₀).inv
              ≫ ((_root_.tateCohomologyFunctor 0).map (fixedRepMap S.X₂ S.X₃ S.g (U₀ : Subgroup G))
                ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃) := by
            simp only [Category.assoc]
        _ = 0 := by rw [hmapδ]; simp
  have hsplit : tateProfiniteMapPZero S.X₂ S.X₃ S.g p ≫ tateProfiniteδPSeamZero S hS U₀ h₁ h₂ h₃ p
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
          ((Rep.invariantsFunctor ℤ G).map S.g ≫ (tateProfiniteZeroLayerProj S.X₃ U₀
            ≫ (tateProfiniteLayerZeroIso S.X₃ U₀).inv
            ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃)) := by
    rw [tateProfiniteMapPZero, tateProfiniteδPSeamZero]
    exact (Functor.map_comp _ _ _).symm
  rw [hsplit, hint]
  exact Functor.map_zero _ _ _

omit [TotallyDisconnectedSpace G] in
/-- **`g(p)`/π compatibility square in the corrected degree-`0` object**
(deliverable 3), analogue of `tateProfiniteMap_extendScalars_comp_πP_seam`
(TateConnecting.lean ~L730).

After `⊗ ℤ_p`, the corrected induced coefficient map `g(p) = tateProfiniteMapPZero`
commutes with the corrected layer projections `π₃(p) = tateProfiniteπPZero`:
the projected map is the `⊗ ℤ_p` image of the induced finite-layer map
`tateProfiniteZeroLayerMap`. Reduces to the integral naturality square of
`tateProfiniteZeroLayerProj` w.r.t. `(invariantsFunctor).map S.g`
(`tateProfiniteZeroLayerProj_layerIso_naturality`), then `Functor.map_comp`. -/
-- blueprint.tex profinite-cohom:tate-les
-- (seam i = 0: g(p) compatible with the U₀-projection, corrected)
theorem tateProfiniteMapPZero_comp_πPZero (S : ShortComplex (Rep ℤ G))
    (p : ℕ) [Fact p.Prime] (U₀ : OpenNormalSubgroup G) :
    tateProfiniteMapPZero S.X₂ S.X₃ S.g p ≫ tateProfiniteπPZero S.X₃ p U₀
      = tateProfiniteπPZero S.X₂ p U₀
        ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (tateProfiniteZeroLayerMap S U₀) := by
  have hL : tateProfiniteMapPZero S.X₂ S.X₃ S.g p ≫ tateProfiniteπPZero S.X₃ p U₀
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
          ((Rep.invariantsFunctor ℤ G).map S.g ≫ tateProfiniteZeroLayerProj S.X₃ U₀) := by
    rw [tateProfiniteMapPZero, tateProfiniteπPZero]
    exact (Functor.map_comp _ _ _).symm
  have hR : tateProfiniteπPZero S.X₂ p U₀
        ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map (tateProfiniteZeroLayerMap S U₀)
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
          (tateProfiniteZeroLayerProj S.X₂ U₀ ≫ tateProfiniteZeroLayerMap S U₀) := by
    rw [tateProfiniteπPZero]
    exact (Functor.map_comp _ _ _).symm
  rw [hL, hR]
  congr 1
  -- integral: g^G ≫ proj₃ = proj₂ ≫ layerMap
  have h := tateProfiniteZeroLayerProj_layerIso_naturality S U₀
  rw [tateProfiniteZeroLayerMap]
  -- Reassociate the substrate square and cancel `li₃.inv ≫ li₃.hom` at the term
  -- level (via `Iso.comp_inv_eq`), sidestepping the `HasQuotient` instance diamond
  -- on the finite-layer object that blocks a direct `rw [Iso.inv_hom_id]`.
  have h' : ((Rep.invariantsFunctor ℤ G).map S.g ≫ tateProfiniteZeroLayerProj S.X₃ U₀)
        ≫ (tateProfiniteLayerZeroIso S.X₃ U₀).inv
      = tateProfiniteZeroLayerProj S.X₂ U₀ ≫ (tateProfiniteLayerZeroIso S.X₂ U₀).inv
        ≫ (_root_.tateCohomologyFunctor 0).map (fixedRepMap S.X₂ S.X₃ S.g (U₀ : Subgroup G)) := by
    rw [Category.assoc]; exact h
  have hthis := (Iso.comp_inv_eq (tateProfiniteLayerZeroIso S.X₃ U₀)).mp h'
  simp only [Category.assoc] at hthis ⊢
  exact hthis

omit [TotallyDisconnectedSpace G] in
/-- **The coset-sum generator projects to `0` at the `U₀` layer.** Any `G`-invariant `gen` of
`A` whose underlying vector is the coset sum `∑_{q∈G/U₀} A.ρ q.out z` of an invariant `z` is the
image under `invariantsOfInvariantsAddHom` of the genuine `G/U₀`-norm
`tateNormToInvariants (Rep.quotientToInvariants A U₀) z`, hence lies in
`normFiltration A U₀ = N_{G/U₀}A^{U₀}`, the kernel of the integral layer projection
`tateProfiniteZeroLayerProj A U₀`. Shared step of `tateProfiniteδPSeamZero_norm_eq_zero`. -/
theorem tateProfiniteZeroLayerProj_cosetSum_eq_zero (A : Rep ℤ G) (U₀ : OpenNormalSubgroup G)
    (z : (Rep.invariantsFunctor ℤ G).obj A) (gen : (Rep.invariantsFunctor ℤ G).obj A)
    (hgen : (gen.1 : A.V) = ∑ q : G ⧸ (U₀ : Subgroup G), A.ρ q.out z.1) :
    (tateProfiniteZeroLayerProj A U₀).hom gen = 0 := by
  classical
  have : (U₀ : Subgroup G).Normal := U₀.isNormal'
  -- `z.1` viewed as a `U₀`-fixed vector, obtained through the invariants-of-invariants
  -- identification to avoid the `Module ℤ` diamond on `Rep ℤ G`.
  set y0 : (Rep.quotientToInvariants A (U₀ : Subgroup G)).V :=
    ((invariantsOfInvariantsAddEquiv A (U₀ : Subgroup G)).symm z).1 with hy0
  have hy0_coe : (y0 : A.V) = z.1 := rfl
  -- The constructed norm generator: the genuine `G/U₀`-norm of `z`, manifestly in
  -- `normFiltration`.
  set gconstruct := invariantsOfInvariantsAddHom A (U₀ : Subgroup G)
    (tateNormToInvariants (Rep.quotientToInvariants A (U₀ : Subgroup G)) y0) with hgc
  have hgc_coe : (gconstruct.1 : A.V)
      = ∑ q : G ⧸ (U₀ : Subgroup G), A.ρ q.out z.1 := by
    have h := norm_fixedRep_coe (A := A) U₀ y0
    rw [hy0_coe] at h
    exact h
  have hgen_eq : gen = gconstruct := by
    apply Subtype.ext
    rw [hgen, hgc_coe]
  have hmem : gconstruct ∈ normFiltration A U₀ := by
    rw [hgc]
    refine AddSubgroup.mem_map_of_mem _ ?_
    rw [Submodule.mem_toAddSubgroup]
    exact ⟨y0, rfl⟩
  rw [hgen_eq]
  change QuotientAddGroup.mk' (normFiltration A U₀) gconstruct = 0
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact hmem

omit [TotallyDisconnectedSpace G] in
/-- **Connecting-map `p`-part vanishing on the norm class** (deliverable of
`profinite-cohom-16-5-3-2-2-1-1-2-2-5`). The corrected degree-`0` `p`-primary
seam boundary `tateProfiniteδPSeamZero` applied to the norm generator
`N_{G/U₀} z = ∑_{q∈G/U₀} S.X₃.ρ q.out z` (any invariants element `gen` whose
underlying vector is that coset sum) tensored with `1 : ℤ_[p]` is exactly `0` in
`Ĥ¹(G,A₁)(p) = tateProfinitePadic S.X₁ p 1`.

This is the genuine cohomological vanishing that unblocks the parent seam
`p`-adic generator absorption `-2-2`: by degree-`0` seam `p`-primary exactness
it places `(N_{G/U₀}z)⊗1` in `range(g(p))` directly, with no norm-lift/unit/Krull
ladder.

Proof. `δ_p` factors through the corrected `U₀`-layer projection
(`tateProfiniteδPSeamZero_eq_πPZero_comp` / the integral layer projection
`tateProfiniteZeroLayerProj`). The norm generator is the image under
`invariantsOfInvariantsAddHom` of the genuine `G/U₀`-norm
`tateNormToInvariants (Rep.quotientToInvariants S.X₃ U₀) ⟨z, _⟩`, hence lies in
`normFiltration S.X₃ U₀ = N_{G/U₀}A''^{U₀}` — the kernel of the layer projection.
So `π₃(p)(gen ⊗ 1) = 0` and thus `δ_p(gen ⊗ 1) = 0` outright.

(The `pⁿ`-divisibility form `tateProfiniteδPSeamZero_norm_padic_divisible`
(child `-5-1`) is the immediate corollary `w = 0`; the finiteness + Krull
vanishing child `-5-2` is not required for the *fixed*-layer `δ_p`, since the
norm generator vanishes at the `U₀` layer directly rather than only being
`pⁿ`-divisible for all `n`.) -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: δ_p kills the norm class N_{G/U₀}z)
-- blueprint.tex profinite-cohom:topology (ii)
theorem tateProfiniteδPSeamZero_norm_eq_zero
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (z : (Rep.invariantsFunctor ℤ G).obj S.X₃)
    (gen : (Rep.invariantsFunctor ℤ G).obj S.X₃)
    (hgen : (gen.1 : S.X₃.V)
      = ∑ q : G ⧸ (U₀ : Subgroup G), S.X₃.ρ q.out z.1) :
    (tateProfiniteδPSeamZero S hS U₀ h₁ h₂ h₃ p).hom
        ((1 : ℤ_[p]) ⊗ₜ[ℤ, Int.castRingHom ℤ_[p]] gen) = 0 := by
  -- The integral layer projection kills the norm generator, hence so does `δ_p`.
  have hproj := tateProfiniteZeroLayerProj_cosetSum_eq_zero S.X₃ U₀ z gen hgen
  rw [tateProfiniteδPSeamZero]
  have hcomp : (tateProfiniteZeroLayerProj S.X₃ U₀
        ≫ (tateProfiniteLayerZeroIso S.X₃ U₀).inv
        ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃).hom gen = 0 := by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, hproj, map_zero]
  rw [ModuleCat.ExtendScalars.map_tmul, hcomp, TensorProduct.tmul_zero]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Transfer divisibility of `δ_p` on the norm class.** For the corrected
degree-`0` `p`-primary seam boundary `tateProfiniteδPSeamZero` out of
`tateProfinitePadicZero S.X₃ p = A''^G ⊗ ℤ_p`, its value on the norm generator
`N_{G/U₀} z = ∑_{q∈G/U₀} S.X₃.ρ q.out z` (any invariants element `gen` whose
underlying vector is that coset sum), tensored with `1 : ℤ_[p]`, is
`pⁿ`-divisible in `Ĥ¹(G,A₁)(p) = tateProfinitePadic S.X₁ p 1` for **every** `n`.

This is child `-5-1` of the connecting-map `p`-part vanishing on the norm class.
The stated `pⁿ`-divisibility (existence of `w` with the value `= pⁿ • w`) is the
cohomological input `-5-2` (finiteness + Krull vanishing) consumes.

Proof. `δ_p` factors through the corrected `U₀`-layer projection
`tateProfiniteπPZero S.X₃ p U₀` (`tateProfiniteδPSeamZero_eq_πPZero_comp`), which
is the `⊗ ℤ_p` image of the integral quotient projection
`A''^G ↠ A''^G / N_{G/U₀}A''^{U₀}` (`tateProfiniteZeroLayerProj`). The norm
generator `gen = N_{G/U₀} z` is, by construction, the image under
`invariantsOfInvariantsAddHom` of the genuine `G/U₀`-norm
`tateNormToInvariants (Rep.quotientToInvariants S.X₃ U₀) ⟨z, _⟩` of the (automatically `U₀`-fixed)
representative `z`, hence lies in `normFiltration S.X₃ U₀ = N_{G/U₀}A''^{U₀}` — the
kernel of the `U₀`-layer projection. So `π₃(p)(gen ⊗ 1) = 0`, thus
`δ_p(gen ⊗ 1) = 0`, and `w = 0` witnesses the `pⁿ`-divisibility for every `n`.

(The stronger transfer route `cor ∘ res = ·[U₀:V]` via `seam_deep_norm_lift` is
not needed for the *fixed*-layer `δ_p`: the norm generator is already a genuine
`U₀`-norm, so it vanishes at the `U₀` layer directly. The transfer content is what
would be required for a `δ_p` valued in the full inverse limit; here the corrected
degree-`0` target `tateProfinitePadicZero` factors through the single `U₀` layer.) -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: δ_p kills the norm class N_{G/U₀}z)
-- blueprint.tex profinite-cohom:topology (ii)
theorem tateProfiniteδPSeamZero_norm_padic_divisible
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (z : (Rep.invariantsFunctor ℤ G).obj S.X₃)
    (gen : (Rep.invariantsFunctor ℤ G).obj S.X₃)
    (hgen : (gen.1 : S.X₃.V)
      = ∑ q : G ⧸ (U₀ : Subgroup G), S.X₃.ρ q.out z.1)
    (n : ℕ) :
    ∃ w : (tateProfinitePadic S.X₁ p 1),
      (tateProfiniteδPSeamZero S hS U₀ h₁ h₂ h₃ p).hom
          ((1 : ℤ_[p]) ⊗ₜ[ℤ, Int.castRingHom ℤ_[p]] gen)
        = (p : ℤ_[p]) ^ n • w := by
  -- `w = 0`: the value is already `0` (`tateProfiniteδPSeamZero_norm_eq_zero`).
  refine ⟨0, ?_⟩
  rw [smul_zero]
  exact tateProfiniteδPSeamZero_norm_eq_zero S hS U₀ h₁ h₂ h₃ p z gen hgen

end PadicTarget

section PadicConnectingPos

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The **restricted positive-degree inflation system** for `A` at degree `n`:
the inflation direct system `finiteLayerSystem A n : (OpenNormalSubgroup G)ᵒᵖ ⥤
ModuleCat ℤ` cut down to the trivializing subsystem `{V ≤ U₀}ᵒᵖ` via
`(trivializingIncl U₀).op`. Its colimit is canonically the full inflation colimit
`colimit (finiteLayerSystem A n) = Hⁿ(G, A)` via `trivializingIncl_op_final` and
`Functor.Final.colimitIso` (mirror of `restrictedTateDiagram` on the colimit
side). -/
-- blueprint.tex profinite-cohom:colim (the inflation system on `{V ⊆ U₀}`)
noncomputable abbrev restrictedFiniteLayerSystem (A : Rep ℤ G)
    (U₀ : OpenNormalSubgroup G) (n : ℕ) :
    ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ ⥤ ModuleCat ℤ :=
  (trivializingIncl U₀).op ⋙ finiteLayerSystem A n

/-- **Target-side colimit + ⊗ℤ_p transfer identification** for the positive-degree
`p`-primary profinite Tate object. For `i > 0` (so `tateProfinite A i` is the
inflation colimit `Hⁱ(G, A) = colimit (finiteLayerSystem A i.toNat)`), the
`p`-primary target `tateProfinitePadic A p i = Hⁱ(G, A)(p)` is canonically
identified with the filtered colimit over the trivializing subsystem
`{V ≤ U₀}ᵒᵖ` of the base-changed finite layers `Hⁱ(G/V, A^V) ⊗ ℤ_p`:

  `Hⁱ(G, A)(p) ≅ colim_{V ≤ U₀} (Hⁱ(G/V, A^V) ⊗ ℤ_p)`.

This is the **transfer bridge** of `profinite-cohom:colim` /
`profinite-cohom:colim-p-primary`: it composes three canonical isomorphisms,

* `tateProfinite_of_pos` (the definitional `Hⁱ(G,A) = colimit (finiteLayerSystem)`),
* the finality isomorphism `Functor.Final.colimitIso (trivializingIncl U₀).op`
  (`trivializingIncl_op_final`) identifying the full inflation colimit with the
  colimit over the trivializing subsystem, and
* `Functor.preservesColimitIso` for `⊗ ℤ_p = extendScalars (ℤ → ℤ_[p])` — the
  left-adjoint / flatness fact that `⊗ ℤ_p` commutes with the filtered colimit
  (this is exactly the isomorphism underlying `colim_p_primary`,
  `UniversalNorms.lean`).

Used to transport finite-layer exactness at `Hⁱ(G/V, A^V)` (in particular the
seam target `H¹(G/U₀, A'^{U₀})` from `seamLayerTate_exact₁`) through the
inflation colimit and `⊗ ℤ_p` to the profinite `p`-primary object `Hⁱ(G,A)(p)`. -/
-- blueprint.tex profinite-cohom:colim
-- blueprint.tex profinite-cohom:colim-p-primary
@[implicit_reducible]
noncomputable def tateProfinitePadicPosColimIso (A : Rep ℤ G)
    (U₀ : OpenNormalSubgroup G) (p : ℕ) [Fact p.Prime] (i : ℤ) (hi : ¬ i ≤ 0) :
    tateProfinitePadic A p i ≅
      colimit (restrictedFiniteLayerSystem A U₀ i.toNat
        ⋙ ModuleCat.extendScalars (Int.castRingHom ℤ_[p])) :=
  eqToIso (by rw [tateProfinitePadic_def, tateProfinite_of_pos A i hi])
    ≪≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).mapIso
        (Functor.Final.colimitIso (trivializingIncl U₀).op
          (finiteLayerSystem A i.toNat)).symm
    ≪≫ preservesColimitIso
        (ModuleCat.extendScalars (Int.castRingHom ℤ_[p]))
        (restrictedFiniteLayerSystem A U₀ i.toNat)

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the target-side transfer bridge `tateProfinitePadicPosColimIso`.**
For a `G`-module map `f : A ⟶ B` and `i > 0`, the induced `p`-primary map
`tateProfinitePadicMap A B f p i = (⊗ ℤ_p)(Ĥⁱ(G,f))` corresponds, under
`tateProfinitePadicPosColimIso`, to the colimit of the base-changed finite-layer
coefficient maps: on `colim_{V ≤ U₀} (Hⁱ(G/V,·^V) ⊗ ℤ_p)` it is
`colimMap (whiskerRight (whiskerLeft (trivializingIncl U₀).op
  (finiteLayerSystemNatTrans A B f i.toNat)) (⊗ ℤ_p))`.

This is the map-side half of the transfer bridge (its object-side half is the
iso itself): together they let a consumer transport a finite-layer exact triple
in the coefficient variable through the inflation colimit and `⊗ ℤ_p` to the
profinite `p`-primary object, which is exactly what the seam-exactness assembly
(`profinite-cohom-16-6-4`, reused by `profinite-cohom-16-5-3`) consumes. -/
-- blueprint.tex profinite-cohom:colim (map-side naturality of the transfer bridge)
-- blueprint.tex profinite-cohom:colim-p-primary
-- Length (l30-1): ~55 lines. Necessary: three colimit-iso naturalities (`Final.colimitIso`,
-- `preservesColimitIso`, the `eqToIso` of `tateProfinite_of_pos`) checked on colimit
-- coprojections; no Mathlib lemma packages the composite. Not circular.
theorem tateProfinitePadicPosColimIso_hom_naturality (A B : Rep ℤ G) (f : A ⟶ B)
    (U₀ : OpenNormalSubgroup G) (p : ℕ) [Fact p.Prime] (i : ℤ) (hi : ¬ i ≤ 0) :
    (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map (tateProfiniteMap A B f i)
        ≫ (tateProfinitePadicPosColimIso B U₀ p i hi).hom
      = (tateProfinitePadicPosColimIso A U₀ p i hi).hom
        ≫ colimMap (Functor.whiskerRight (Functor.whiskerLeft (trivializingIncl U₀).op
            (finiteLayerSystemNatTrans A B f i.toNat))
          (ModuleCat.extendScalars (Int.castRingHom ℤ_[p]))) := by
  -- Finality naturality: `cI_A.hom ≫ colimMap nt ≫ cI_B.inv = colimMap (whiskerLeft I nt)`.
  have hfin' : (Functor.Final.colimitIso (trivializingIncl U₀).op
          (finiteLayerSystem A i.toNat)).hom
        ≫ colimMap (finiteLayerSystemNatTrans A B f i.toNat)
        ≫ (Functor.Final.colimitIso (trivializingIncl U₀).op
            (finiteLayerSystem B i.toNat)).inv
      = colimMap (Functor.whiskerLeft (trivializingIncl U₀).op
          (finiteLayerSystemNatTrans A B f i.toNat)) := by
    refine colimit.hom_ext fun j => ?_
    rw [Functor.Final.ι_colimitIso_hom_assoc]
    rw [ι_colimMap_assoc, Functor.Final.ι_colimitIso_inv, ι_colimMap]
    rfl
  -- Rephrase for the shape needed after unfolding (`nt ≫ cI_B.inv = cI_A.inv ≫ whiskerLeft`).
  have hfin'' : colimMap (finiteLayerSystemNatTrans A B f i.toNat)
        ≫ (Functor.Final.colimitIso (trivializingIncl U₀).op
            (finiteLayerSystem B i.toNat)).inv
      = (Functor.Final.colimitIso (trivializingIncl U₀).op
            (finiteLayerSystem A i.toNat)).inv
        ≫ colimMap (Functor.whiskerLeft (trivializingIncl U₀).op
          (finiteLayerSystemNatTrans A B f i.toNat)) := by
    rw [← hfin', Iso.inv_hom_id_assoc]
  -- Base-change naturality (`⊗ ℤ_p` preserves the filtered colimit).
  have hpres : (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
          (colimMap (Functor.whiskerLeft (trivializingIncl U₀).op
            (finiteLayerSystemNatTrans A B f i.toNat)))
        ≫ (preservesColimitIso (ModuleCat.extendScalars (Int.castRingHom ℤ_[p]))
            (restrictedFiniteLayerSystem B U₀ i.toNat)).hom
      = (preservesColimitIso (ModuleCat.extendScalars (Int.castRingHom ℤ_[p]))
            (restrictedFiniteLayerSystem A U₀ i.toNat)).hom
        ≫ colimMap (Functor.whiskerRight (Functor.whiskerLeft (trivializingIncl U₀).op
            (finiteLayerSystemNatTrans A B f i.toNat))
          (ModuleCat.extendScalars (Int.castRingHom ℤ_[p]))) := by
    rw [← Iso.inv_comp_eq]
    refine colimit.hom_ext fun j => ?_
    rw [ι_colimMap]
    rw [ι_preservesColimitIso_inv_assoc, ← Functor.map_comp_assoc, ι_colimMap,
      Functor.map_comp, Category.assoc, ι_preservesColimitIso_hom]
    rfl
  -- Push `hfin''` under `⊗ ℤ_p`.
  have hfin3 : (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
          (colimMap (finiteLayerSystemNatTrans A B f i.toNat))
        ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (Functor.Final.colimitIso (trivializingIncl U₀).op
              (finiteLayerSystem B i.toNat)).inv
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (Functor.Final.colimitIso (trivializingIncl U₀).op
              (finiteLayerSystem A i.toNat)).inv
        ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (colimMap (Functor.whiskerLeft (trivializingIncl U₀).op
              (finiteLayerSystemNatTrans A B f i.toNat))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hfin'']
  rw [tateProfiniteMap_of_pos A B f i hi]
  simp only [tateProfinitePadicPosColimIso, tateProfinitePadic, Iso.trans_hom, eqToIso.hom,
    Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp, eqToHom_map, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% hfin3, hpres]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Naturality of the fixed-point inclusion `fixedIncl`.** For a `G`-module map
`φ : A ⟶ B` and open normal `V ≤ U`, the coefficient inclusions `A^U ↪ A^V` (as
`G ⧸ V`-maps) commute with the induced maps on invariants. This is the square
feeding the two `comm` obligations of `map_comm_δ` for the finite-layer inflation
of a short exact sequence. -/
-- blueprint.tex profinite-cohom:colim (naturality of the inclusions `A^U ↪ A^V`)
private theorem fixedIncl_naturality {A B : Rep ℤ G} (φ : A ⟶ B)
    {V U : Subgroup G} [V.Normal] [U.Normal] (h : V ≤ U) :
    (Rep.resFunctor (QuotientGroup.map (N := V) U (MonoidHom.id G) (by simpa using h))).map
          ((Rep.quotientToInvariantsFunctor (k := ℤ) U).map φ) ≫ fixedIncl (A := B) h
      = fixedIncl (A := A) h ≫ (Rep.quotientToInvariantsFunctor (k := ℤ) V).map φ := by
  ext
  rfl

/-- **The positive-degree connecting natural transformation on the trivializing
subsystem.** For a short exact sequence `S` of `G`-modules with `U₀` fixing all
three modules, and `i ≥ 1`, the `V`-component (for `V ≤ U₀`) is the finite-layer
*ordinary* group-cohomology connecting map `groupCohomology.δ` for the layer SES
`0 → S.X₁^V → S.X₂^V → S.X₃^V → 0` (`layerShortExact`, `profinite-cohom-5-2-3`):
`Hⁱ(G/V, A''^V) ⟶ Hⁱ⁺¹(G/V, A'^V)`.

We reuse Mathlib's connecting map `groupCohomology.δ` and the layer
short-exactness; nothing is redefined. The `naturality` — that these layer
boundaries commute with the inflation transitions of `finiteLayerSystem` — is
deferred to `profinite-cohom-5-2-2-3-1`; the transformation itself typechecks
against a real natural transformation. -/
-- blueprint.tex profinite-cohom:tate-les (i ≥ 1)
-- (finite-layer ordinary boundaries assemble into a nat. transf.)
noncomputable def finiteLayerConnectingNatTrans (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (i : ℤ) (hi : 1 ≤ i) :
    restrictedFiniteLayerSystem S.X₃ U₀ i.toNat ⟶
      restrictedFiniteLayerSystem S.X₁ U₀ (i + 1).toNat where
  app X := groupCohomology.δ
    (layerShortExact S hS U₀ h₁ h₂ h₃ X.unop.1 X.unop.2) i.toNat (i + 1).toNat (by omega)
  naturality := by
    intro X Y f
    -- `f : X ⟶ Y` in `{V ≤ U₀}ᵒᵖ` gives `Y.unop.1 ≤ X.unop.1`, i.e. the layer
    -- `G/Y.unop.1` sits below `G/X.unop.1`; the transition maps of
    -- `restrictedFiniteLayerSystem` are the inflations
    -- `Hⁿ(G/X.unop.1, ·) ⟶ Hⁿ(G/Y.unop.1, ·)`.
    have hVU : (Y.unop.1 : Subgroup G) ≤ (X.unop.1 : Subgroup G) := leOfHom f.unop
    -- The commuting square is exactly `map_comm_δ` (naturality of the ordinary
    -- group-cohomology connecting map under the group-changing inflation), with
    -- group hom the quotient projection `G/Y.unop.1 ↠ G/X.unop.1` and coefficient
    -- maps the fixed-point inclusions `fixedIncl`.
    exact TateCohomology.map_comm_δ
      (QuotientGroup.map (N := (Y.unop.1 : Subgroup G)) (X.unop.1 : Subgroup G)
          (MonoidHom.id G) (by simpa using hVU))
      (layerShortExact S hS U₀ h₁ h₂ h₃ X.unop.1 X.unop.2)
      (layerShortExact S hS U₀ h₁ h₂ h₃ Y.unop.1 Y.unop.2)
      (fixedIncl (A := S.X₁) hVU) (fixedIncl (A := S.X₂) hVU) (fixedIncl (A := S.X₃) hVU)
      (fixedIncl_naturality S.f hVU) (fixedIncl_naturality S.g hVU)
      i.toNat (i + 1).toNat (by omega)

-- Transparent wrapper: the `NatTrans` whose components are Mathlib's `groupCohomology.δ` of the
-- layer short exact sequences (naturality is a proof field); tagged so that its consumers
-- typecheck without a
-- transparency seam (PORT_STANDARD §2/§5; task port-profinitecohomology-l32-1).
attribute [implicit_reducible] finiteLayerConnectingNatTrans

/-- **The `p`-primary profinite Tate connecting homomorphism** `δ_p`
(`\label{profinite-cohom:tate-les}`), for `i ≥ 1`:
`δ_p : Ĥⁱ(G, A'')(p) ⟶ Ĥⁱ⁺¹(G, A')(p)`.

Both `tateProfinitePadic S.X₃ p i` and `tateProfinitePadic S.X₁ p (i+1)` are
`⊗ ℤ_p` (`ModuleCat.extendScalars (Int.castRingHom ℤ_[p])`) applied to the
inflation colimits `Hⁱ(G, A'') = colimit (finiteLayerSystem S.X₃ i.toNat)` and
`Hⁱ⁺¹(G, A') = colimit (finiteLayerSystem S.X₁ (i+1).toNat)`
(`tateProfinite_of_pos`, `i ≥ 1`).

We form the integral colimit map — the filtered colimit over `V` of the
finite-layer ordinary connecting maps `finiteLayerConnectingNatTrans`, identified
with the full inflation colimit via the finality isomorphism
`Functor.Final.colimitIso ((trivializingIncl U₀).op) …` — and then tensor with
`ℤ_p` by applying `extendScalars`. Since `extendScalars` is a left adjoint it
commutes with the filtered colimit (`colim_p_primary`, `UniversalNorms.lean`), so
this is faithfully the blueprint's `colim_V (δ) ⊗ ℤ_p`. -/
-- blueprint.tex profinite-cohom:tate-les (i ≥ 1) (`p`-primary connecting map `δ_p`)
-- blueprint.tex profinite-cohom:colim / profinite-cohom:colim-p-primary
noncomputable def tateProfiniteδPPos (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (i : ℤ) (hi : 1 ≤ i) :
    tateProfinitePadic S.X₃ p i ⟶ tateProfinitePadic S.X₁ p (i + 1) :=
  eqToHom (by
      rw [tateProfinitePadic_def, tateProfinite_of_pos S.X₃ i (by omega)])
    ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
        ((Functor.Final.colimitIso (trivializingIncl U₀).op
              (finiteLayerSystem S.X₃ i.toNat)).inv
          ≫ colimMap (finiteLayerConnectingNatTrans S hS U₀ h₁ h₂ h₃ i hi)
          ≫ (Functor.Final.colimitIso (trivializingIncl U₀).op
              (finiteLayerSystem S.X₁ (i + 1).toNat)).hom)
    ≫ eqToHom (by
        rw [tateProfinitePadic_def, tateProfinite_of_pos S.X₁ (i + 1) (by omega)])

-- Transparent wrapper: an `eqToHom`/`extendScalars.map`/`colimitIso`/`colimMap` composite of
-- known maps; tagged so that its consumers typecheck without a
-- transparency seam (PORT_STANDARD §2/§5; task port-profinitecohomology-l32-1).
attribute [implicit_reducible] tateProfiniteδPPos

end PadicConnectingPos

section PadicConnectingAll

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The unified `p`-primary profinite Tate connecting homomorphism**
`δ_p : Ĥⁱ(G, A'')(p) ⟶ Ĥⁱ⁺¹(G, A')(p)` for **all** `i : ℤ` (blueprint
`profinite-cohom:tate-les`).

This assembles the three branch definitions of `profinite-cohom-5-2-2`:
* `i ≤ -1`: `tateProfiniteδPNeg` — the `⊗ ℤ_p` image of the integral negative
  boundary `tateProfiniteδNeg`;
* `i = 0`: `tateProfiniteδPSeam` — the `p`-only seam boundary
  `Ĥ⁰(G, A'')(p) ⟶ H¹(G, A')(p)`;
* `i ≥ 1`: `tateProfiniteδPPos` — the `⊗ ℤ_p` image of the filtered colimit of
  the finite-layer ordinary connecting maps.

The trivializing subgroup `U₀` and the fixed-by hypotheses `h₁ h₂ h₃` are
threaded exactly as the branch defs require (matching
`tateProfiniteδNeg`/`profinite-cohom-5-2-1`). The hypothesis `hp` encodes
`p^∞ ∣ #G` via the same predicate used by `tateProfiniteZero_padic_iso`
(`tateProfiniteZero_primaryComponent_iso` bridge): for every `n` there is an open
normal `V` with `p^n ∣ #(G/V)`; the blueprint requires this for the `p`-primary
Tate long exact sequence (in particular for the seam) to be well-defined. -/
-- blueprint.tex profinite-cohom:tate-les (p-primary δ_p, all i)
noncomputable def tateProfiniteδP (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (hp : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (i : ℤ) :
    tateProfinitePadic S.X₃ p i ⟶ tateProfinitePadic S.X₁ p (i + 1) :=
  if hneg : i ≤ -1 then
    tateProfiniteδPNeg S hS U₀ h₁ h₂ h₃ p i hneg
  else if hpos : 1 ≤ i then
    tateProfiniteδPPos S hS U₀ h₁ h₂ h₃ p i hpos
  else by
    -- the remaining case is the seam `i = 0`
    have _ := hp
    have h0 : i = 0 := by omega
    subst h0
    exact tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p

omit [TotallyDisconnectedSpace G] in
/-- On the integral range `i ≤ -1`, `tateProfiniteδP` reduces to the negative
branch `tateProfiniteδPNeg`. -/
-- blueprint.tex profinite-cohom:tate-les (p-primary δ_p, i ≤ -1)
theorem tateProfiniteδP_neg (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (hp : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (i : ℤ) (hi : i ≤ -1) :
    tateProfiniteδP S hS U₀ h₁ h₂ h₃ p hp i
      = tateProfiniteδPNeg S hS U₀ h₁ h₂ h₃ p i hi := by
  rw [tateProfiniteδP, dite_eq_left hi]

omit [TotallyDisconnectedSpace G] in
/-- On the range `i ≥ 1`, `tateProfiniteδP` reduces to the positive branch
`tateProfiniteδPPos`. -/
-- blueprint.tex profinite-cohom:tate-les (p-primary δ_p, i ≥ 1)
theorem tateProfiniteδP_pos (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (hp : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (i : ℤ) (hi : 1 ≤ i) :
    tateProfiniteδP S hS U₀ h₁ h₂ h₃ p hp i
      = tateProfiniteδPPos S hS U₀ h₁ h₂ h₃ p i hi := by
  rw [tateProfiniteδP, dite_eq_right (by omega : ¬ i ≤ -1), dite_eq_left hi]

omit [TotallyDisconnectedSpace G] in
/-- At the seam `i = 0`, `tateProfiniteδP` reduces to the `p`-only seam branch
`tateProfiniteδPSeam`. -/
-- blueprint.tex profinite-cohom:tate-les (p-primary δ_p, seam i = 0)
theorem tateProfiniteδP_seam (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    (hp : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    tateProfiniteδP S hS U₀ h₁ h₂ h₃ p hp 0
      = tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p := by
  rw [tateProfiniteδP, dite_eq_right (by norm_num : ¬ (0 : ℤ) ≤ -1),
    dite_eq_right (by norm_num : ¬ (1 : ℤ) ≤ 0)]

end PadicConnectingAll

end ContinuousCohomology
