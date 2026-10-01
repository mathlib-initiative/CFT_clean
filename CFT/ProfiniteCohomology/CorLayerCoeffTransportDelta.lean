/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.CorLayerCoinvShortComplex
import CFT.ProfiniteCohomology.TransportTailNormalForm
import CFT.ProfiniteCohomology.Deflation
import CFT.ProfiniteCohomology.ShapiroHomologyDelta

/-!
# Coinvariants-side (RHS) single-step homology-δ tail squares

This module holds the **coinvariants-side** single-step whole-group group-homology
δ-naturality squares of the transport tail, relocated out of the cycle-entangled
`HomologyMackeySidesDelta.lean` (which imports the cycle-carrier
`CorLayerCoeffTransport.lean`) into this **cycle-free** module so downstream
cycle-free consumers can reuse them without transitively importing
`CorLayerCoeffTransport`:

* `corLayerCoeffHomologyTransport_δ_naturality` — the coefficient-transport
  (compat-pair relabel `⋙` coeffNorm) δ-square;
* `corLayerCoinvIndIso_δ_naturality` — the Shapiro (`groupHomology.indIso`)
  δ-square (carries a justified `maxHeartbeats 800000`, preserved verbatim);
* `transportTailPrefix_δ_naturality` — the transport-prefix δ-square;
* `homologyMackeyCoinvariantsSide_δ_naturality_tail` — the assembled coinvariants
  Mackey-side tail δ-square (proof deferred to child
  `…-3-2-2-1-2-2-1-2`).

together with the `Rep`-level naturality helpers those proofs consume
(`indUnitCoeff_naturality`, `quotientToCoinvariantsFunctor_hom_mk`,
`quotientToCoinvariantsIndCorLayerIso_naturality`,
`transportTailPrefix_coeff_naturality`, `groupHomology_map_id_δ_naturality`,
`transportTailPrefix_eq_functor_map`).

## Reuse

The proofs cite only cycle-free API: `groupHomologyIsoOfCompatiblePair_inv_δ_naturality`
/ `δ_comp_coeffNorm` / `groupHomology_map_δ_naturality` (`Deflation.lean`),
`groupHomology.indIso_naturality_δ` (`ShapiroHomologyDelta.lean`), the STEP-A short
complexes `corLayerCoinvShortComplex` / `corLayerCoinvIndShortComplex`
(`CorLayerCoinvShortComplex.lean`), and `transportTailPrefix` /
`corLayerCoeffHomologyTransport` / `corLayerCoinvCompatIso` /
`quotientToCoinvariantsIndCorLayerIso` (`TransportTailNormalForm.lean` and its
import closure).  None imports `CorLayerCoeffTransport`.

-- blueprint.tex profinite-cohom:functor-limit (b) (coinvariants side tail, single-step δ)
-/

open CategoryTheory Rep CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (U : Subgroup G) [U.Normal] [Finite U]
  (K : Subgroup G) [Finite K]

omit [Finite G] in
/-- `quotientToCoinvariantsFunctor S` acts on a coinvariant generator by pushing the
underlying morphism through.  Definitional: its underlying map is `Coinvariants.map` of
the restricted intertwiner (`Coinvariants.map_mk` / `res_map_hom` are both `rfl`). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (coinvariants functoriality on generators)
theorem quotientToCoinvariantsFunctor_hom_mk {S : Subgroup G} [S.Normal]
    {A B : Rep k G} (ψ : A ⟶ B) (x : A) :
    ((Rep.quotientToCoinvariantsFunctor (k := k) S).map ψ).hom
        (Representation.Coinvariants.mk (A.ρ.comp S.subtype) x)
      = Representation.Coinvariants.mk (B.ρ.comp S.subtype) (ψ.hom x) := rfl

omit [Finite K] in
/-- **Rep-level naturality of the induction adjunction unit `indUnitCoeff`.**

`indUnitCoeff X K = (Rep.resIndAdjunction k K).unit.app X` (`resIndAdjunction_unit_app`,
which is `rfl`), so this is just the naturality of the adjunction unit
`𝟭 ⟶ resFunctor K.subtype ⋙ indFunctor k K.subtype`. -/
-- blueprint.tex foundations:tate-cor-res (Prop 1.20) (Res⊣Ind unit naturality)
theorem indUnitCoeff_naturality {X Y : Rep k G} (f : X ⟶ Y) :
    f ≫ indUnitCoeff Y K
      = indUnitCoeff X K
        ≫ (Rep.indFunctor k K.subtype).map ((Rep.resFunctor K.subtype).map f) := by
  classical
  have : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have h := (Rep.resIndAdjunction k K).unit.naturality f
  -- `unit.naturality f : 𝟭.map f ≫ unit.app Y = unit.app X ≫ (res ⋙ ind).map f`;
  -- `indUnitCoeff · K = (resIndAdjunction k K).unit.app ·` (`resIndAdjunction_unit_app`, `rfl`).
  rw [Functor.id_map, Functor.comp_map] at h
  exact h

-- blueprint.tex profinite-cohom:functor-limit (c) (cross-quotient base-change naturality)
set_option linter.unusedDecidableInType false in
-- Kept suppression (TechDebt.md Part I §12): the `[DecidableEq G] [DecidableEq (G ⧸ U)]` binders
-- are part of the `port-source` statement (the proof uses `classical`); dropping them is a
-- statement change the textual sigdiff rejects, so they stay and are listed for Edison.
set_option maxHeartbeats 800000 in
-- maxHeartbeats bump: the element-descent reductions (`erw` bridging the `obj`/`Coinvariants`
-- motive gap, then `indMap_mk` on the induced generators) force repeated `Rep.ind`/`IndV`
-- carrier defeqs that the transport API cannot lighten for this base-change coefficient
-- (measured: fails at the default 200000).
set_option maxRecDepth 4000 in
-- maxRecDepth bump: the `show` normal-form defeq below compares two coefficient functors
-- applied to the enormous induced-then-coinvariants object; the `whnf`/`isDefEq` recursion
-- exceeds the default 512 depth (not a loop — the composition is definitional).
omit [Finite G] [Finite U] [Finite K] in
/-- **Rep-level naturality of the cross-quotient base-change iso
`quotientToCoinvariantsIndCorLayerIso`.**  For a morphism `f : X ⟶ Y` of
`Rep k G`-modules, the base-change iso `.hom` intertwines the functorial images of
`f` under the two composite coefficient functors of the coinvariants transport tail:
the `U`-coinvariants-of-induction-of-restriction functor on the left, and the
`Ind`-of-restriction-of-`U'`-coinvariants-of-restriction functor on the right.

This is the naturality of the 8-fold `Iso.trans` composite
`quotientToCoinvariantsIndCorLayerIso` (`CoinvariantsIndCorLayer.lean`); it is proved by
element descent (technique 7): descend the domain `U`-coinvariants of the induced module
through `Coinvariants.hom_ext`/`IndV.hom_ext` to the generator `⟦single h ⊗ a⟧`, on which
both composites are computed by `quotientToCoinvariantsIndCorLayerIso_hom_mk` together with
the functoriality generator formulas (`indMap_mk`, `quotientToCoinvariantsFunctor_hom_mk`).
The Mackey/double-coset correction stays explicit inside the base-change iso. -/
theorem quotientToCoinvariantsIndCorLayerIso_naturality
    [DecidableEq G] [DecidableEq (G ⧸ U)] {X Y : Rep k G} (f : X ⟶ Y) :
    (Rep.quotientToCoinvariantsFunctor (k := k) U).map
          ((Rep.indFunctor k K.subtype).map ((Rep.resFunctor K.subtype).map f))
        ≫ (quotientToCoinvariantsIndCorLayerIso Y U K).hom
      = (quotientToCoinvariantsIndCorLayerIso X U K).hom
        ≫ (Rep.indFunctor k (corLayerSubgroup K U).subtype).map
            ((Rep.resFunctor (corLayerEquiv K U).symm.toMonoidHom).map
              ((Rep.quotientToCoinvariantsFunctor (k := k) (U.subgroupOf K)).map
                ((Rep.resFunctor K.subtype).map f))) := by
  classical
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    (Representation.Coinvariants.hom_ext
      (Representation.IndV.hom_ext _ _ (fun h => LinearMap.ext (fun a => ?_)))))
  -- Expose both composites as their action on the generator `⟦single h ⊗ a⟧`
  -- (composition is definitional).
  change (quotientToCoinvariantsIndCorLayerIso Y U K).hom.hom
        (((Rep.quotientToCoinvariantsFunctor (k := k) U).map
            ((Rep.indFunctor k K.subtype).map ((Rep.resFunctor K.subtype).map f))).hom
          (Representation.Coinvariants.mk
            ((Rep.ind K.subtype (Rep.res K.subtype X)).ρ.comp U.subtype)
            (Representation.IndV.mk K.subtype (Rep.res K.subtype X).ρ h a)))
      = ((Rep.indFunctor k (corLayerSubgroup K U).subtype).map
            ((Rep.resFunctor (corLayerEquiv K U).symm.toMonoidHom).map
              ((Rep.quotientToCoinvariantsFunctor (k := k) (U.subgroupOf K)).map
                ((Rep.resFunctor K.subtype).map f)))).hom
          ((quotientToCoinvariantsIndCorLayerIso X U K).hom.hom
            (Representation.Coinvariants.mk
              ((Rep.ind K.subtype (Rep.res K.subtype X)).ρ.comp U.subtype)
              (Representation.IndV.mk K.subtype (Rep.res K.subtype X).ρ h a)))
  -- LHS: `coinv U` (definitional, `erw` bridges the `obj`/`Coinvariants` motive gap)
  -- then `ind K.subtype` (`indMap_mk`) push `f` through the generator; the base-change
  -- iso then computes on `⟦single h ⊗ f a⟧`.
  -- `erw` kept: `rw` does not find the `.obj`-form pattern (measured).
  erw [quotientToCoinvariantsFunctor_hom_mk]
  rw [Rep.indFunctor_map]
  rw [Rep.indMap_mk]
  -- `indMap_mk` leaves the coefficient in `.obj` form, so match `_hom_mk` up to defeq.
  -- `erw` kept: plain `rw` rewrites the RHS occurrence instead, and the next step fails (measured).
  erw [quotientToCoinvariantsIndCorLayerIso_hom_mk]
  -- RHS: base-change iso on the generator, then `ind (corLayerSubgroup).subtype`
  -- (`indMap_mk`) of the corLayer-relabelled inner `U'`-coinvariants morphism.
  rw [quotientToCoinvariantsIndCorLayerIso_hom_mk, Rep.indFunctor_map]
  -- `_hom_mk` leaves the inner coefficient as `corLayerCoinvCoeff X`, so match `indMap_mk`
  -- up to defeq (its domain is that coefficient by definition).
  -- `erw` kept: `rw [Rep.indMap_mk]` fails here ("did not find an occurrence", measured).
  erw [Rep.indMap_mk]
  -- The residual `coinv U'`/`res` pushforward on the inner generator is definitional.
  rfl

-- blueprint.tex profinite-cohom:functor-limit (b) (transport-prefix coefficient naturality)
set_option linter.unusedDecidableInType false in
-- Kept suppression (TechDebt.md Part I §12): the `[DecidableEq G] [DecidableEq (G ⧸ U)]` binders
-- are part of the `port-source` statement (the proof uses `classical`); dropping them is a
-- statement change the textual sigdiff rejects, so they stay and are listed for Edison.
set_option maxHeartbeats 800000 in
-- maxHeartbeats bump: the `rw [Functor.map_comp]` and `congr 1` steps still force
-- `indUnitCoeff`/`ind`/`res` carrier defeqs over the induced-coinvariants objects that are
-- genuinely heavy (same base-change wall the sibling
-- `quotientToCoinvariantsIndCorLayerIso_naturality` needed 800000 for); the keyed-`rw`
-- route keeps them bounded (passes at 800000) but the transport API does not lighten this
-- base-change coefficient junction.
-- BUMP (A.1): the goal's middle object is `(quotientToCoinvariantsFunctor k U).obj (ind …)` while
-- `quotientToCoinvariantsIndCorLayerIso` is typed at `(ind …).quotientToCoinvariants U`; the
-- `rw [Category.assoc]` motive is only type-correct at `default` transparency.
set_option backward.isDefEq.respectTransparency.types false in
omit [Finite U] [Finite K] in
/-- **Rep-level naturality of the composite coinvariants transport-prefix
coefficient** `ψ X := coinv(indUnitCoeff X) ≫ quotientToCoinvariantsIndCorLayerIso X`.
Tiles `indUnitCoeff_naturality` (through `quotientToCoinvariantsFunctor U`) with
`quotientToCoinvariantsIndCorLayerIso_naturality`. -/
theorem transportTailPrefix_coeff_naturality
    [DecidableEq G] [DecidableEq (G ⧸ U)] {X Y : Rep k G} (f : X ⟶ Y) :
    (Rep.quotientToCoinvariantsFunctor (k := k) U).map f
        ≫ ((Rep.quotientToCoinvariantsFunctor (k := k) U).map (indUnitCoeff Y K)
            ≫ (quotientToCoinvariantsIndCorLayerIso Y U K).hom)
      = ((Rep.quotientToCoinvariantsFunctor (k := k) U).map (indUnitCoeff X K)
            ≫ (quotientToCoinvariantsIndCorLayerIso X U K).hom)
        ≫ (Rep.indFunctor k (corLayerSubgroup K U).subtype).map
            ((Rep.resFunctor (corLayerEquiv K U).symm.toMonoidHom).map
              ((Rep.quotientToCoinvariantsFunctor (k := k) (U.subgroupOf K)).map
                ((Rep.resFunctor K.subtype).map f))) := by
  -- PROOF ROUTE.  Tile the two Rep-level naturalities `indUnitCoeff_naturality` (through
  -- `coinv U`) and `quotientToCoinvariantsIndCorLayerIso_naturality` (hB).  The whole
  -- development MUST stay in keyed-`rw`/structural tactics: every term-mode construction
  -- over the induced-coinvariants carrier (`have hA : …`, `exact congrArg …`, element
  -- descent by `exact … .trans …`) `whnf`-times-out on the `Representation.IndV` carrier
  -- (MEASURED: still times out at 4000000; sealing `IndV` `[local irreducible]` removes the
  -- blow-up but then breaks module-instance synthesis / the theorem's own statement type),
  -- and a whole-goal `rw [hB]` builds a motive over those objects that is ill-typed at
  -- `instances` transparency.
  classical
  -- Keyed-`rw` route (no `whnf` blow-up: every step is a syntactic rewrite / structural
  -- `congr`, never a fresh `have`/`exact` defeq over the induced-coinvariants carrier).
  -- Fold the two `coinv U` factors with `← Functor.map_comp`, rewrite by
  -- `indUnitCoeff_naturality` under `coinv U`, unfold again (a plain `rw` suffices on this
  -- toolchain; the port-source `erw` was measured unnecessary), then peel the shared
  -- `coinv U (indUnitCoeff X K)` factor with
  -- `congr 1` so the residual goal is exactly hB (closes syntactically — no `rw` motive).
  rw [← Category.assoc, ← Functor.map_comp, indUnitCoeff_naturality (K := K) f]
  rw [Functor.map_comp, Category.assoc]
  conv_rhs => rw [Category.assoc]
  -- Goal: `F.map uX ≫ (F.map (ind(res f)) ≫ iso Y) = F.map uX ≫ (iso X ≫ Φ f)`.
  -- Peel the shared `F.map uX` with `congr 1` (structural, no motive), leaving exactly hB
  -- `F.map (ind(res f)) ≫ iso Y = iso X ≫ Φ f` — which closes syntactically, so no `rw`
  -- motive over the induced objects and no term-mode `whnf` blow-up.
  congr 1
  exact quotientToCoinvariantsIndCorLayerIso_naturality U K f

/-- **δ-naturality of group-homology functoriality over the identity homomorphism.**
The `f = MonoidHom.id H` specialization of `groupHomology_map_δ_naturality`, restated
with the coefficient morphisms `φᵢ : S.Xᵢ ⟶ S'.Xᵢ` and the naturality squares
`hf/hg` in their *clean* form (no `Rep.res (id)` wrapper on `S'.f`/`S'.g`).

This is the key elaboration lever for the transport-prefix δ-square below
(ELABORATION.md technique 8, pin the coefficient): over abstract `S'` the
`Rep.res (MonoidHom.id H) S'.Xᵢ = S'.Xᵢ` defeq that `groupHomology_map_δ_naturality`
forces is discharged *once* here, cheaply, rather than being re-`whnf`'d over the
large induced/coinvariants coefficient objects at each concrete use site. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (identity-map homology δ-naturality)
theorem groupHomology_map_id_δ_naturality {H : Type u} [Group H]
    {S S' : ShortComplex (Rep k H)} (hS : S.ShortExact) (hS' : S'.ShortExact)
    (φ₁ : S.X₁ ⟶ S'.X₁) (φ₂ : S.X₂ ⟶ S'.X₂) (φ₃ : S.X₃ ⟶ S'.X₃)
    (hf : S.f ≫ φ₂ = φ₁ ≫ S'.f) (hg : S.g ≫ φ₃ = φ₂ ≫ S'.g)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hS i j hij ≫ groupHomology.map (MonoidHom.id H) φ₁ j
      = groupHomology.map (MonoidHom.id H) φ₃ i ≫ groupHomology.δ hS' i j hij :=
  groupHomology_map_δ_naturality (MonoidHom.id H) hS hS' φ₁ φ₂ φ₃ hf hg i j hij

set_option maxHeartbeats 800000 in
-- The `Functor.map_comp` collapse `whnf`s the `quotientToCoinvariantsFunctor.obj`
-- vs `quotientToCoinvariants` middle-object junction over the induced module; a
-- base-change seam, so the transport API does not package it (green at 800000).
omit [Finite U] [Finite K] in
/-- **`transportTailPrefix` as a single endofunctor image.**  Collapse the two
`groupHomology.functor.map` factors of `transportTailPrefix` into the endofunctor
image of the composite coefficient morphism
`coinv(indUnitCoeff A K) ≫ quotientToCoinvariantsIndCorLayerIso A U K`.

Extracted so the `Functor.map_comp` fold — which must bridge the definitional
`(quotientToCoinvariantsFunctor U).obj (ind …)` / `quotientToCoinvariants (ind …) U`
middle-object mismatch — is paid here, letting the δ-square below rewrite into the
clean `groupHomology.functor.map` normal form before applying
`groupHomology_map_id_δ_naturality`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (transport-prefix single-map normal form)
theorem transportTailPrefix_eq_functor_map (A : Rep k G) (n : ℕ) :
    transportTailPrefix A U K n
      = (groupHomology.functor k (G ⧸ U) n).map
          ((Rep.quotientToCoinvariantsFunctor (k := k) U).map (indUnitCoeff A K)
            ≫ (quotientToCoinvariantsIndCorLayerIso A U K).hom) := by
  rw [transportTailPrefix]
  exact (Functor.map_comp _ _ _).symm

omit [Finite U] in
/-- **Per-factor δ-square #3 of the coinvariants transport tail: the coefficient
transport `corLayerCoeffHomologyTransport`.**

The group-homology connecting map `groupHomology.δ` intertwines the coefficient
transport `corLayerCoeffHomologyTransport A U K` across one degree, with the
source `δ` on the `U'`-coinvariants-of-restriction SES (relabelled to the layer
`L = corLayerSubgroup K U`, `hCorCoinv`) and the target `δ` on the
`U'`-invariants-of-restriction SES over `K ⧸ U'` (`hTt`).

`corLayerCoeffHomologyTransport = compatIso.inv ≫ map (coeffNorm C U')`
(`CorLayerCoeffTransport.lean`), so the square is tiled from the two per-factor
δ-squares: the compatible-pair relabel iso `.inv` δ-square along the group iso
`corLayerEquiv K U` (from the layer SES `hCorCoinv` to the intermediate
`U'`-coinvariants SES over `K ⧸ U'`, `hCoinvK`), by
`groupHomologyIsoOfCompatiblePair_inv_δ_naturality`; and the coefficient-norm
`map (coeffNorm C U')` δ-square (from `hCoinvK` to `hTt`), by `δ_comp_coeffNorm`
at the ambient group `K` on the restricted sequence `T.map (resFunctor K.subtype)`.

The intermediate `U'`-coinvariants SES `hCoinvK` is a genuine extra hypothesis:
coinvariants is only right exact, so it is **not** derivable from the source-`G`
SES `T` nor from the `U`-coinvariants SES over `G ⧸ U` (see the module note in
`CorLayerCoeffTransport.lean`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coefficient-transport homology δ-square)
theorem corLayerCoeffHomologyTransport_δ_naturality
    {T : ShortComplex (Rep k G)}
    (hCorCoinv : (corLayerCoinvShortComplex T U K).ShortExact)
    (hCoinvK : (T.map (Rep.resFunctor K.subtype ⋙
        Rep.quotientToCoinvariantsFunctor (k := k) (U.subgroupOf K))).ShortExact)
    (hTt : (T.map (Rep.resFunctor K.subtype ⋙
        Rep.quotientToInvariantsFunctor (k := k) (U.subgroupOf K))).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    haveI : DecidableEq G := Classical.decEq _
    haveI : DecidableEq (G ⧸ U) := Classical.decEq _
    groupHomology.δ hCorCoinv i j hij ≫ corLayerCoeffHomologyTransport T.X₁ U K j
      = corLayerCoeffHomologyTransport T.X₃ U K i ≫ groupHomology.δ hTt i j hij := by
  -- `letI` (not `haveI`): the local instances must be *transparent* so that the
  -- `coeffNorm` `Fintype` argument reduces to the same `Fintype.ofFinite _` that
  -- `corLayerCoeffHomologyTransport` uses internally (an opaque `haveI` fvar would
  -- not be defeq to it, breaking the term-mode glue).
  let : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  let : Fintype ↥(U.subgroupOf K) := Fintype.ofFinite _
  let : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
  let : DecidableEq G := Classical.decEq _
  let : DecidableEq (G ⧸ U) := Classical.decEq _
  -- FACTOR 1: the compatible-pair relabel iso `.inv` δ-square along `corLayerEquiv K U`.
  have hI := groupHomologyIsoOfCompatiblePair_inv_δ_naturality (corLayerEquiv K U)
    hCoinvK hCorCoinv
    (corLayerCoinvCompatIso T.X₁ U K) (corLayerCoinvCompatIso T.X₂ U K)
    (corLayerCoinvCompatIso T.X₃ U K)
    (by apply Rep.hom_ext; ext x; rfl) (by apply Rep.hom_ext; ext x; rfl) i j hij
  -- FACTOR 2: the coefficient-norm δ-square from `hCoinvK` to `hTt` at ambient group `K`.
  -- Ascribe the `coeffNorm` coefficients in the `Rep.res K.subtype`-form used by
  -- `corLayerCoeffHomologyTransport` (defeq to `(T.map (resFunctor K.subtype)).Xᵢ`).
  have hII : groupHomology.δ hCoinvK i j hij
        ≫ (groupHomology.functor k (↥K ⧸ U.subgroupOf K) j).map
            (coeffNorm (Rep.res K.subtype T.X₁) (U.subgroupOf K))
      = (groupHomology.functor k (↥K ⧸ U.subgroupOf K) i).map
            (coeffNorm (Rep.res K.subtype T.X₃) (U.subgroupOf K))
          ≫ groupHomology.δ hTt i j hij :=
    δ_comp_coeffNorm (T := T.map (Rep.resFunctor K.subtype))
      (P := U.subgroupOf K) (hT' := hTt) hCoinvK i j hij
  -- GLUE: unfold the transport and tile `hI` (compat-pair) with `hII` (coeffNorm),
  -- term-mode (`rw` would rebuild a motive across the `groupHomology.functor.obj`
  -- vs `groupHomology` seam).  The `Fintype.ofFinite` vs local-`haveI` instance in
  -- `coeffNorm` is defeq (proof irrelevance on `Finite`), discharged by unification.
  simp only [corLayerCoeffHomologyTransport]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (groupHomology.functor k (↥K ⧸ U.subgroupOf K) j).map
      (coeffNorm (Rep.res K.subtype T.X₁) (U.subgroupOf K))) hI.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
      (corLayerCoinvCompatIso T.X₃ U K) i).inv ≫ ·) hII).trans ?_
  exact (Category.assoc _ _ _).symm

omit [Finite U] [Finite K] in
/-- **Per-factor δ-square #2 of the coinvariants transport tail: the Shapiro
`indIso` factor** (square `sqIndIso` of the coinvariants Mackey-side tail
assembly `homologyMackeyCoinvariantsSide_δ_naturality_tail`).

The Shapiro group-homology isomorphism
`groupHomology.indIso (corLayerSubgroup K U) (corLayerCoinvCoeff · U K)`
intertwines the connecting map `groupHomology.δ` of the intermediate induced SES
`hInd` (`corLayerCoinvIndShortComplex`, over `G ⧸ U`) with the connecting map of
the coefficient SES `hCorCoinv` (`corLayerCoinvShortComplex`, over
`corLayerSubgroup K U`) across one homological degree (`Hᵢ → Hⱼ`, `j + 1 = i`).

Proved by instantiating the homology-side Shapiro-`indIso` δ-naturality theorem
`groupHomology.indIso_naturality_δ` (`ShapiroHomologyDelta.lean`, child `…-2-1`)
at `S := corLayerSubgroup K U` and the coefficient short complex
`S₀ := corLayerCoinvShortComplex T U K`.  Then `S₀.Xℓ = corLayerCoinvCoeff T.Xℓ U K`
definitionally, and `S₀.map (Rep.indFunctor k (corLayerSubgroup K U).subtype)
= corLayerCoinvIndShortComplex T U K` by definition, so `hInd` is exactly the
induced-sequence short-exactness witness that `indIso_naturality_δ` consumes.

The coefficient objects are written via the short-complex accessors
`(corLayerCoinvShortComplex T U K).Xℓ`, which are *definitionally* `corLayerCoinvCoeff
T.Xℓ U K` (child `…-2-2-1-2-3`); writing them this way keeps the `δ hInd ≫ indIso`
composition in the statement syntactic (the `δ hInd` codomain `ind((…).Xℓ)` matches the
`indIso` domain through the structural `ShortComplex.map`/`indFunctor` projections),
avoiding a `whnf` of the enormous induced-representation objects.  The explicit
`[DecidableEq (G ⧸ U)]` binder (rather than `open Classical`) aligns the statement's
`indIso` `DecidableEq` instance with the LES `δ`; it is reconciled with the
`Classical.decEq` used by `indIso_naturality_δ` via `Subsingleton.elim` before the
application (ELABORATION.md technique 12, mirroring `groupHomology_indIso_δ_naturality`).

-- blueprint.tex foundations:shapiro (Prop 1.13) (Shapiro homology δ-square, corLayer instance) -/
theorem corLayerCoinvIndIso_δ_naturality [DecidableEq (G ⧸ U)]
    {T : ShortComplex (Rep k G)}
    (hCorCoinv : (corLayerCoinvShortComplex T U K).ShortExact)
    (hInd : (corLayerCoinvIndShortComplex T U K).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hInd i j hij
        ≫ (groupHomology.indIso (corLayerSubgroup K U)
              (corLayerCoinvShortComplex T U K).X₁ j).hom
      = (groupHomology.indIso (corLayerSubgroup K U)
              (corLayerCoinvShortComplex T U K).X₃ i).hom
        ≫ groupHomology.δ hCorCoinv i j hij := by
  -- Align the ambient `DecidableEq (G ⧸ U)` with the `Classical.decEq` used by
  -- `indIso_naturality_δ` (both `Subsingleton`), so the two `indIso` occurrences use the
  -- same instance and the application does not whnf-loop reconciling the induced-resolution
  -- objects across differing instances (ELABORATION.md technique 12).
  have hdec : ‹DecidableEq (G ⧸ U)› = Classical.decEq (G ⧸ U) := Subsingleton.elim _ _
  rw [hdec]
  -- Unfold `corLayerCoinvIndShortComplex` in `hInd` to the `.map (indFunctor …)` normal
  -- form (a single def-unfold), so `groupHomology.δ hInd` in the goal matches the
  -- `indIso_naturality_δ` output *syntactically* on the induced short complex.
  simp only [corLayerCoinvIndShortComplex] at hInd
  exact groupHomology.indIso_naturality_δ (corLayerSubgroup K U) hCorCoinv hInd i j hij

set_option linter.unusedDecidableInType false in
-- Kept suppression (TechDebt.md Part I §12): the `[DecidableEq G] [DecidableEq (G ⧸ U)]` binders
-- are part of the `port-source` statement (the proof uses `classical`); dropping them is a
-- statement change the textual sigdiff rejects, so they stay and are listed for Edison.
set_option maxHeartbeats 800000 in
-- The `groupHomology_map_δ_naturality` assembly `whnf`s `transportTailPrefix` /
-- `δ hInd` over the large induced/coinvariants coefficient objects (base-change
-- seam, not a degree-cast/shift junction, so the transport API does not package it).
omit [Finite U] [Finite K] in
/-- **Per-factor δ-square of the coinvariants transport prefix `transportTailPrefix`**
(square `sqTP` of the coinvariants Mackey-side tail assembly).

The group-homology connecting map `groupHomology.δ` intertwines
`transportTailPrefix` across one homological degree (`Hᵢ → Hⱼ`, `j + 1 = i`), with
the source `δ` on the `U`-coinvariants SES `hCoinv` and the target `δ` on the
intermediate induced SES `hInd` (`corLayerCoinvIndShortComplex`).

`transportTailPrefix` is two `groupHomology.functor.map` base-change factors
(`groupHomology.functor_map`): the coinvariants image of the adjunction unit
`indUnitCoeff` and the cross-quotient base change
`quotientToCoinvariantsIndCorLayerIso.hom`.  Fold them into a single
`groupHomology.map (id (G⧸U))` (`map_id_comp`) and discharge the δ-square by
`groupHomology_map_δ_naturality` for `f = MonoidHom.id (G⧸U)`; the required Rep-level
naturality square (`natΨ`) tiles `indUnitCoeff_naturality` with
`quotientToCoinvariantsIndCorLayerIso_naturality`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (transport-prefix homology δ-square)
theorem transportTailPrefix_δ_naturality
    [DecidableEq G] [DecidableEq (G ⧸ U)]
    {T : ShortComplex (Rep k G)}
    (hCoinv : (T.map (Rep.quotientToCoinvariantsFunctor (k := k) U)).ShortExact)
    (hInd : (corLayerCoinvIndShortComplex T U K).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hCoinv i j hij ≫ transportTailPrefix T.X₁ U K j
      = transportTailPrefix T.X₃ U K i ≫ groupHomology.δ hInd i j hij := by
  -- Collapse each `transportTailPrefix` into the endofunctor image of its composite
  -- coefficient morphism (`transportTailPrefix_eq_functor_map`), then convert the
  -- endofunctor image to `groupHomology.map (id)` normal form (`functor_map`).  This
  -- keeps the coefficient codomain the *clean* `ind … corLayerCoinvCoeff` object (never
  -- the `Rep.res (id) S'.Xᵢ` form that `whnf`-times-out), so the δ-square closes via
  -- `groupHomology_map_id_δ_naturality` whose `hf/hg` are exactly the coefficient
  -- naturality squares `transportTailPrefix_coeff_naturality` (RHS defeq `S'.f`/`S'.g`).
  classical
  rw [transportTailPrefix_eq_functor_map, transportTailPrefix_eq_functor_map]
  simp only [groupHomology.functor_map]
  exact groupHomology_map_id_δ_naturality hCoinv hInd _ _ _
    (transportTailPrefix_coeff_naturality U K T.f)
    (transportTailPrefix_coeff_naturality U K T.g) i j hij

-- BUMP (A.1): the statement composes `transportTailPrefix` (codomain the sealed
-- `corLayerShapiroCoeff`) with `indIso` (domain `Rep.ind … (corLayerCoinvCoeff …)`), a seam that
-- `simp only [Category.assoc]` can no longer cross at `implicit` transparency.
set_option backward.isDefEq.respectTransparency.types false in
omit [Finite U] in
/-- **Residual δ-square of the coinvariants Mackey side** after peeling the
leading `coinflationHomology` factor.  States that `groupHomology.δ` intertwines
the *tail* of `homologyMackeyCoinvariantsSide` — the transport prefix
(`transportTailPrefix` then the Shapiro `indIso`) followed by the coefficient
transport `corLayerCoeffHomologyTransport` — across one degree, with the
intermediate source `δ` taken on the `U`-coinvariants sequence `hCoinv`.
This is the strictly-smaller obligation left by the machine-checked peel in
`homologyMackeyCoinvariantsSide_δ_naturality`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coinvariants side tail, single-step δ)
theorem homologyMackeyCoinvariantsSide_δ_naturality_tail
    {T : ShortComplex (Rep k G)}
    (hCoinv : (T.map (Rep.quotientToCoinvariantsFunctor (k := k) U)).ShortExact)
    (hCoinvK : (T.map (Rep.resFunctor K.subtype ⋙
        Rep.quotientToCoinvariantsFunctor (k := k) (U.subgroupOf K))).ShortExact)
    (hTt : (T.map (Rep.resFunctor K.subtype ⋙
        Rep.quotientToInvariantsFunctor (k := k) (U.subgroupOf K))).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    haveI : DecidableEq G := Classical.decEq _
    haveI : DecidableEq (G ⧸ U) := Classical.decEq _
    groupHomology.δ hCoinv i j hij
        ≫ ((transportTailPrefix T.X₁ U K j
              ≫ (groupHomology.indIso (corLayerSubgroup K U)
                    (corLayerCoinvCoeff T.X₁ U K) j).hom)
            ≫ corLayerCoeffHomologyTransport T.X₁ U K j)
      = ((transportTailPrefix T.X₃ U K i
              ≫ (groupHomology.indIso (corLayerSubgroup K U)
                    (corLayerCoinvCoeff T.X₃ U K) i).hom)
            ≫ corLayerCoeffHomologyTransport T.X₃ U K i)
        ≫ groupHomology.δ hTt i j hij := by
  -- Length (PORT_STANDARD rule 7, ~55 lines): about half is commentary; the code is three
  -- child δ-squares plus their tiling.  Necessary as written: the tiling must stay term-mode.
  -- Tried (this task, after tagging `corLayerShapiroCoeff`): `simp only [Category.assoc]; rw
  -- [reassoc_of% sqTP]; simp only [Category.assoc]; rw [reassoc_of% sqIndIso', sqCT]` — the
  -- second `simp` fails because the target is ill-typed at `.implicit`: `groupHomology.δ hInd`
  -- lives on `(corLayerCoinvIndShortComplex T U K).X₃`, a Mathlib `ShortComplex.map`
  -- projection, against `transportTailPrefix`'s `corLayerShapiroCoeff` codomain.  So no
  -- `rw`-based pasting lemma applies; the residue is upstream.  Not circular.
  -- Match the statement's ambient instances (`Classical.decEq`/`Fintype.ofFinite`)
  -- exactly, so the three per-factor δ-squares invoked below use the *same*
  -- instance terms as the goal's `groupHomology.δ`/`indIso` occurrences.
  let : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  let : DecidableEq G := Classical.decEq _
  let : DecidableEq (G ⧸ U) := Classical.decEq _
  -- The two intermediate SES witnesses (child `…-2-3`): the coefficient SES over the
  -- layer `corLayerSubgroup K U` (`hCorCoinv`) and the induced SES over `G ⧸ U`
  -- (`hInd`), both derived from the `U'`-coinvariants-of-restriction SES `hCoinvK`
  -- (coinvariants is only right exact, so `hCoinvK` is a genuine hypothesis).
  have hCorCoinv := corLayerCoinvShortComplex_shortExact T U K hCoinvK
  have hInd := corLayerCoinvIndShortComplex_shortExact T U K hCoinvK
  -- The three per-factor δ-squares (children `…-2-4`/`…-2-6`/`…-2-5`).
  have sqTP := transportTailPrefix_δ_naturality U K hCoinv hInd i j hij
  have sqIndIso := corLayerCoinvIndIso_δ_naturality U K hCorCoinv hInd i j hij
  have sqCT := corLayerCoeffHomologyTransport_δ_naturality U K hCorCoinv hCoinvK hTt i j hij
  -- Re-ascribe the Shapiro `indIso` square in the `corLayerCoinvCoeff` coefficient form
  -- used by the goal (defeq to the short-complex accessor `(corLayerCoinvShortComplex
  -- T U K).Xℓ` that the child lemma is stated with), so the tiling `rw`s match
  -- syntactically.
  have sqIndIso' :
      groupHomology.δ hInd i j hij
          ≫ (groupHomology.indIso (corLayerSubgroup K U)
                (corLayerCoinvCoeff T.X₁ U K) j).hom
        = (groupHomology.indIso (corLayerSubgroup K U)
              (corLayerCoinvCoeff T.X₃ U K) i).hom
          ≫ groupHomology.δ hCorCoinv i j hij := sqIndIso
  -- Tile the three squares.  We stay in *term mode* (`congrArg` + `Category.assoc`
  -- as terms) rather than `rw`: the transport-prefix codomain is the sealed
  -- `corLayerShapiroCoeff` while `groupHomology.δ hInd`'s domain is the raw
  -- `(corLayerCoinvIndShortComplex …).X₃` (defeq by `corLayerShapiroCoeff_def`), and
  -- `rw` rebuilds its motive at `instances` transparency where that seam does not
  -- unfold; term-mode elaboration checks the composites at default transparency,
  -- which does.  Each step reassociates by one bracket or rewrites one square.
  -- Reassociate to the right, then thread the equalities with `Eq.trans`
  -- (`refine _ .trans ?_`).  Unlike `calc`, the closing `exact` performs a single
  -- lenient defeq unification with the goal, so the sealed `corLayerShapiroCoeff`
  -- seam is reconciled at default transparency (no `Trans`-typeclass synthesis over
  -- a metavariable codomain).
  simp only [Category.assoc]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (groupHomology.indIso (corLayerSubgroup K U)
      (corLayerCoinvCoeff T.X₁ U K) j).hom
    ≫ corLayerCoeffHomologyTransport T.X₁ U K j) sqTP).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (transportTailPrefix T.X₃ U K i ≫ ·)
    (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (fun m => transportTailPrefix T.X₃ U K i
    ≫ m ≫ corLayerCoeffHomologyTransport T.X₁ U K j) sqIndIso').trans ?_
  refine (congrArg (transportTailPrefix T.X₃ U K i ≫ ·) (Category.assoc _ _ _)).trans ?_
  exact congrArg (transportTailPrefix T.X₃ U K i ≫ ·)
    (congrArg ((groupHomology.indIso (corLayerSubgroup K U)
      (corLayerCoinvCoeff T.X₃ U K) i).hom ≫ ·) sqCT)

end CFT.ProfiniteCohomology
