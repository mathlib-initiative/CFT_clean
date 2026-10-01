/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.ShapiroHomologyDelta
import CFT.ProfiniteCohomology.HomologyRestriction
import CFT.ProfiniteCohomology.TransportTailNormalForm
import CFT.ProfiniteCohomology.Deflation
import CFT.ProfiniteCohomology.CorestrictionLimit
import CFT.ProfiniteCohomology.TateRestrictionLimit
import CFT.ProfiniteCohomology.RestrictionLimit
import CFT.Foundations.DimensionShift
import CFT.Foundations.HomologyGroupIso

/-!
# Cycle-free invariants-side homology restriction δ-naturality squares

This module hosts the invariants-side single-step whole-group homology-`δ` tail
square `homologyMackeyInvariantsSide_δ_naturality_tail` (with its residual
`homologyMackeyInvariantsSide_δ_naturality_tail_residual`) together with the
Shapiro/restriction δ-naturality ingredients it consumes
(`groupHomology_indIso_δ_naturality`, `indUnitCoeff_natL`,
`homologyRes_δ_mapFactor`, `homologyRes_δ_naturality`).

These declarations were relocated **verbatim** out of the cycle-entangled
`HomologyMackeySidesDelta` (which `import`s `CorLayerCoeffTransport`) so that
cycle-free downstream consumers — whose import closure must exclude
`CorLayerCoeffTransport` / `HomologyMackeySides*` — can consume them.  Every proof here
cites only cycle-free upstream API, so this module's import closure excludes
`CorLayerCoeffTransport`.

-- blueprint.tex profinite-cohom:functor-limit (b) (invariants side tail, single-step δ)
-/

open CategoryTheory Rep CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (U : Subgroup G) [U.Normal] [Finite U]
  (K : Subgroup G) [Finite K]

set_option maxHeartbeats 400000 in
-- maxHeartbeats bump: the composition `groupHomology.δ hSind ≫ (indIso …).hom`
-- typechecks by an `isDefEq` between the connecting map's induced-coefficient
-- codomain `(S.map (Res⋙Ind)).X₁` and the Shapiro iso's domain
-- `Ind_{K'}^{G'}(Res S.X₁)`; that comparison reduces the enormous induced
-- representation objects and costs ~300k heartbeats (genuine cost, not a loop —
-- passes deterministically at 400k; the transport API offers no lighter shape).
/-- **Shapiro (`indIso`) δ-square for the homology restriction bridge.**

For a short exact sequence `S` of `Rep k G'`-modules whose induced-coefficient
push-forward over `G'` (`hSind`, the SES with coefficients
`Ind_{K'}^{G'}(Res^{G'}_{K'} S.Xₗ)`) and restriction to `K'` (`hResS`) are both
short exact, the Shapiro group-homology isomorphism
`groupHomology.indIso K' (Res^{G'}_{K'} S.Xₗ) n` intertwines the connecting map
`groupHomology.δ` of the `G'`-level induced sequence with the connecting map of
the `K'`-level restricted sequence across one homological degree.

This is the substantive Shapiro sub-obligation of `homologyRes_δ_naturality`.
There is no `indIso` δ-naturality lemma in Mathlib (only the definition
`groupHomology.indIso`, `Shapiro.lean`) nor in the project (only the Tate
analogue `CFT.Foundations.tateCohomologyCoindIso_naturality_δ`,
`Foundations/TateChangeOfGroup.lean`), so it is established here.  Uses an
*explicit* `[DecidableEq G']` (not `open Classical`) to keep the
`groupHomology.indIso` `DecidableEq` instance aligned with the `groupHomology.δ`
LES instance (ELABORATION.md technique 12).
-- blueprint.tex foundations:shapiro (Prop 1.13) (group-homology indIso δ-naturality) -/
theorem groupHomology_indIso_δ_naturality {G' : Type u} [Group G'] [Finite G']
    [DecidableEq G'] (K' : Subgroup G') [Finite K']
    {S : ShortComplex (Rep k G')}
    (hSind : (S.map (Rep.resFunctor K'.subtype ⋙ Rep.indFunctor k K'.subtype)).ShortExact)
    (hResS : (S.map (Rep.resFunctor K'.subtype)).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hSind i j hij
        ≫ (groupHomology.indIso K' (Rep.res K'.subtype S.X₁) j).hom
      = (groupHomology.indIso K' (Rep.res K'.subtype S.X₃) i).hom
        ≫ groupHomology.δ hResS i j hij := by
  -- The Shapiro δ-square is the already-proven two-factor assembly
  -- `groupHomology.indIso_naturality_δ` (`ShapiroHomologyDelta.lean`), instantiated at
  -- the subgroup `K'` and the *restricted* short complex `S₀ := S.map (Rep.resFunctor
  -- K'.subtype)`.  Then `S₀.Xℓ = Rep.res K'.subtype S.Xℓ` definitionally, and
  -- `S₀.map (Rep.indFunctor k K'.subtype) = S.map (Rep.resFunctor K'.subtype ⋙
  -- Rep.indFunctor k K'.subtype)` by `ShortComplex.map` of a composite functor being the
  -- iterated map (defeq), so `hSind` is exactly the induced-sequence short-exactness
  -- witness `hInd` that `indIso_naturality_δ` consumes.
  --
  -- The only friction is the `DecidableEq G'` instance: this theorem carries an *explicit*
  -- `[DecidableEq G']` binder (to align `indIso`/`δ` with the LES instance), whereas
  -- `indIso_naturality_δ` is stated under `open Classical` and so its `indIso` uses
  -- `Classical.propDecidable`.  `DecidableEq G'` is a `Subsingleton`, so the two instances
  -- are equal; we rewrite the ambient binder to the classical one before applying the lemma,
  -- making both `indIso` occurrences use the same instance and avoiding the whnf-loop
  -- reconciliation across the enormous induced-resolution objects (ELABORATION.md tech. 12).
  have hdec : ‹DecidableEq G'› = Classical.decEq G' := Subsingleton.elim _ _
  rw [hdec]
  exact groupHomology.indIso_naturality_δ K' hResS hSind i j hij

/-- **Change-of-group (`id`) naturality of the induction-unit coefficient**
`indUnitCoeff`, in the *exact shape* consumed by `groupHomology_map_δ_naturality`
for the homomorphism `MonoidHom.id G'`: the naturality square of the `Res ⊣ Ind`
unit, with the target morphism wrapped in `(Rep.resFunctor (MonoidHom.id G')).map`
of the composite `Res ⋙ Ind` functor.  Stating it in this precise form (rather
than the bare `indFunctor.map (resFunctor.map f)` of `indUnitCoeff_naturality`)
lets the map-factor δ-square below apply the general lemma by a *syntactic* match,
avoiding a `(resFunctor id).map`-wrapper `whnf` over the induced objects at the
application site.
-- blueprint.tex foundations:tate-cor-res (Prop 1.20) (Res⊣Ind unit naturality, over G') -/
theorem indUnitCoeff_natL {G' : Type u} [Group G'] [Finite G']
    (K' : Subgroup G') [Finite K'] {X Y : Rep k G'} (f : X ⟶ Y) :
    f ≫ indUnitCoeff Y K'
      = indUnitCoeff X K'
        ≫ (Rep.indFunctor k K'.subtype).map ((Rep.resFunctor K'.subtype).map f) := by
  classical
  have : K'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  -- `unit.naturality f : 𝟭.map f ≫ unit.app Y = unit.app X ≫ (Res ⋙ Ind).map f`;
  -- `indUnitCoeff · K' = (resIndAdjunction k K').unit.app ·` (`resIndAdjunction_unit_app`, `rfl`).
  have h := (Rep.resIndAdjunction k K').unit.naturality f
  rw [Functor.id_map, Functor.comp_map] at h
  exact h

/-- **Map-factor δ-square of `homologyRes`.**  The `Res ⊣ Ind` unit coefficient
family `indUnitCoeff` assembles into a morphism of short complexes `S ⟶ S.map (Res ⋙
Ind)` over the *fixed* group `G'` (naturality `indUnitCoeff_natL`); the induced
connecting-map square is then the fixed-group homology-sequence naturality
(`HomologicalComplex.HomologySequence.δ_naturality` applied to the `chainsFunctor`
image), read back through `groupHomology.map (MonoidHom.id G') · = homologyMap
(chainsFunctor.map ·)` (definitional).  This is the coefficient half of
`homologyRes_δ_naturality`; the Shapiro `indIso` half is
`groupHomology_indIso_δ_naturality`. -/
-- blueprint.tex foundations:tate-cor-res (Prop 1.20) (homologyRes δ-square, map factor)
theorem homologyRes_δ_mapFactor {G' : Type u} [Group G'] [Finite G']
    (K' : Subgroup G') [Finite K']
    {S : ShortComplex (Rep k G')} (hS : S.ShortExact)
    (hSind :
      (S.map (Rep.resFunctor K'.subtype ⋙ Rep.indFunctor k K'.subtype)).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hS i j hij
        ≫ groupHomology.map (MonoidHom.id G') (indUnitCoeff S.X₁ K') j
      = groupHomology.map (MonoidHom.id G') (indUnitCoeff S.X₃ K') i
        ≫ groupHomology.δ hSind i j hij := by
  classical
  -- The coefficient family as a morphism of short complexes over `G'` (fixed group).
  let Ψ : S ⟶ S.map (Rep.resFunctor K'.subtype ⋙ Rep.indFunctor k K'.subtype) :=
    { τ₁ := indUnitCoeff S.X₁ K'
      τ₂ := indUnitCoeff S.X₂ K'
      τ₃ := indUnitCoeff S.X₃ K'
      comm₁₂ := (indUnitCoeff_natL K' S.f).symm
      comm₂₃ := (indUnitCoeff_natL K' S.g).symm }
  -- Fixed-group homology-sequence naturality of `δ` for the `chainsFunctor` image of `Ψ`.
  exact HomologicalComplex.HomologySequence.δ_naturality
    ((groupHomology.chainsFunctor k G').mapShortComplex.map Ψ)
    (groupHomology.map_chainsFunctor_shortExact hS)
    (groupHomology.map_chainsFunctor_shortExact hSind) i j hij

/-- **δ-naturality of the homology restriction map `homologyRes`.**

For a short exact sequence `S` of `Rep k G'`-modules whose restriction to a
subgroup `K ≤ G'` is still short exact (`hResS`; `Rep.res` is exact, so this is
automatic — it is passed explicitly only so the intermediate connecting map is
the canonical one), the group-homology connecting map `groupHomology.δ`
intertwines `homologyRes _ K` across one homological degree.  This is the
homology analogue of `CFT.Foundations.tateRes` δ-naturality, obtained by
unfolding `homologyRes` through the Shapiro normal form
`homologyRes_eq_map_unit_indIso` and tiling the coefficient-map δ-square with the
Shapiro `groupHomology.indIso` δ-square.
-- blueprint.tex foundations:tate-cor-res (Prop 1.20) (homology restriction δ-naturality) -/
theorem homologyRes_δ_naturality {G' : Type u} [Group G'] [Finite G']
    (K' : Subgroup G') [Finite K']
    {S : ShortComplex (Rep k G')} (hS : S.ShortExact)
    (hResS : (S.map (Rep.resFunctor K'.subtype)).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hS i j hij ≫ homologyRes S.X₁ K' j
      = homologyRes S.X₃ K' i ≫ groupHomology.δ hResS i j hij := by
  -- Match the `open Classical` convention of `homologyRes_eq_map_unit_indIso`: the
  -- `Rep.indCoindIso` `DecidableRel (rightRel K')` instance and the Shapiro
  -- `groupHomology.indIso` `DecidableEq G'` instance must be the SAME as the ones
  -- baked into that lemma, so the tiling rewrites match syntactically (do NOT
  -- introduce a bespoke `K'.FiniteIndex` — the global `finiteIndex_of_finite`
  -- resolves it exactly as `homologyRes_eq` does; ELABORATION.md technique 12).
  classical
  -- The induced-coefficient push-forward of `S` over `G'`.  `Rep.res` is exact and
  -- `Rep.ind` is exact at finite index (`indFunctor` is a left adjoint via
  -- `indResAdjunction` and, at finite index, a right adjoint via `resIndAdjunction`),
  -- so the composite is exact and maps the SES `hS` to a SES.
  have hSind :
      (S.map (Rep.resFunctor K'.subtype ⋙ Rep.indFunctor k K'.subtype)).ShortExact :=
    hS.map_of_exact _
  -- MAP FACTOR δ-square, coefficient family `indUnitCoeff` (= the `Res ⊣ Coind`
  -- unit transported to `Ind`, exactly the coefficient of `homologyRes`); proved
  -- as the fixed-group homology-sequence naturality `homologyRes_δ_mapFactor`.
  have hMap := homologyRes_δ_mapFactor K' hS hSind i j hij
  -- INDISO (Shapiro) δ-square.
  have hInd := groupHomology_indIso_δ_naturality K' hSind hResS i j hij
  -- Abbreviate every homology / connecting map so the tiling reassociation is a
  -- purely formal computation on opaque morphisms — this avoids re-elaborating
  -- (whnf'ing) the enormous induced representation objects during the `rw` glue
  -- (ELABORATION.md techniques 11 & 12; mirrors `indIso_naturality_δ`).
  set dS := groupHomology.δ hS i j hij with hdS
  set dRes := groupHomology.δ hResS i j hij with hdRes
  set dInd := groupHomology.δ hSind i j hij with hdInd
  set m1 := groupHomology.map (MonoidHom.id G')
      (B := (S.map (Rep.resFunctor K'.subtype ⋙ Rep.indFunctor k K'.subtype)).X₁)
      (indUnitCoeff S.X₁ K') j with hm1
  set m3 := groupHomology.map (MonoidHom.id G')
      (B := (S.map (Rep.resFunctor K'.subtype ⋙ Rep.indFunctor k K'.subtype)).X₃)
      (indUnitCoeff S.X₃ K') i with hm3
  set iiL := (groupHomology.indIso K' (Rep.res K'.subtype S.X₁) j).hom with hiiL
  set iiR := (groupHomology.indIso K' (Rep.res K'.subtype S.X₃) i).hom with hiiR
  -- The Shapiro normal form of `homologyRes` (`homologyRes_eq_map_unit_indIso`),
  -- stated with the opaque abbreviations (`B` pinned to match `hMap`) so both
  -- sides are cheap to compare.
  have eL : homologyRes S.X₁ K' j = m1 ≫ iiL :=
    homologyRes_eq_map_unit_indIso S.X₁ K' j
  have eR : homologyRes S.X₃ K' i = m3 ≫ iiR :=
    homologyRes_eq_map_unit_indIso S.X₃ K' i
  -- Tile the two δ-squares through the normal form (pure reassociation on locals).
  calc dS ≫ homologyRes S.X₁ K' j
      = dS ≫ (m1 ≫ iiL) := by rw [eL]
    _ = (dS ≫ m1) ≫ iiL := (Category.assoc _ _ _).symm
    _ = (m3 ≫ dInd) ≫ iiL := by rw [hMap]
    _ = m3 ≫ (dInd ≫ iiL) := Category.assoc _ _ _
    _ = m3 ≫ (iiR ≫ dRes) := congrArg (m3 ≫ ·) hInd
    _ = (m3 ≫ iiR) ≫ dRes := (Category.assoc _ _ _).symm
    _ = homologyRes S.X₃ K' i ≫ dRes := by rw [eR]

omit [Finite U] [Finite K] in
-- Declared seam (dashboard/annotations.json): the relabel isos `tateLayerRelabelIso` must unfold
-- (verdict `difficult`, dashboard/definitions/CFT.ProfiniteCohomology.tateLayerRelabelIso.json).
set_option backward.isDefEq.respectTransparency false in
/-- **Two-factor residual δ-square of the invariants Mackey side tail**, after
also peeling the trailing `map fixedInclRes` factor.  States that `groupHomology.δ`
intertwines the composite of `homologyRes` and the compatible-pair relabel iso
`.inv` across one degree, with the intermediate target `δ` taken on the
restriction-to-`K⧸U'` of the `U`-invariants sequence (`hRel`, the SES `hInv`
pushed through `Rep.resFunctor (restrictionQuotientMap K U)`; `Rep.res` is exact).
This is the strictly-smaller obligation left by the machine-checked
`map fixedInclRes` peel in `homologyMackeyInvariantsSide_δ_naturality_tail`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (invariants side, homologyRes+relabel δ)
theorem homologyMackeyInvariantsSide_δ_naturality_tail_residual
    {T : ShortComplex (Rep k G)}
    (hInv : (T.map (Rep.quotientToInvariantsFunctor (k := k) U)).ShortExact)
    (hRel : ((T.map (Rep.quotientToInvariantsFunctor (k := k) U)).map
        (Rep.resFunctor (restrictionQuotientMap K U))).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    groupHomology.δ hInv i j hij
        ≫ (homologyRes (Rep.quotientToInvariants T.X₁ U) (corLayerSubgroup K U) j
          ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
              (tateLayerRelabelIso T.X₁ K) j).inv)
      = (homologyRes (Rep.quotientToInvariants T.X₃ U) (corLayerSubgroup K U) i
          ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
              (tateLayerRelabelIso T.X₃ K) i).inv)
        ≫ groupHomology.δ hRel i j hij := by
  have : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  -- Intermediate SES over the layer `L = corLayerSubgroup K U ⊆ G⧸U`: push the
  -- `U`-invariants sequence `hInv` through the (exact) restriction to `L`.
  have hInt : ((T.map (Rep.quotientToInvariantsFunctor (k := k) U)).map
      (Rep.resFunctor (corLayerSubgroup K U).subtype)).ShortExact :=
    (Rep.shortExact_res (corLayerSubgroup K U).subtype).2 hInv
  -- FACTOR 1: the `homologyRes` δ-square over `L ⊆ G⧸U` (`homologyRes_δ_naturality`).
  have hA := homologyRes_δ_naturality (corLayerSubgroup K U) hInv hInt i j hij
  -- FACTOR 2: the compatible-pair relabel `.inv` δ-square, relabelling the layer
  -- `L` to `K⧸U'` along the group iso `corLayerEquiv K U`.  Its `.hom` δ-square is
  -- `groupHomology_map_δ_naturality (corLayerEquiv K U).toMonoidHom`, taking the
  -- `K⧸U'` sequence `hRel` to the layer sequence `hInt`; the `.inv` square follows
  -- by iso cancellation (mirroring `groupHomologyIsoOfCompatiblePair_inv_naturality`).
  have hkey := groupHomology_map_δ_naturality (corLayerEquiv K U).toMonoidHom hRel hInt
    (tateLayerRelabelIso T.X₁ K).inv (tateLayerRelabelIso T.X₂ K).inv
    (tateLayerRelabelIso T.X₃ K).inv
    (by apply Rep.hom_ext; ext x; rfl) (by apply Rep.hom_ext; ext x; rfl) i j hij
  -- Rewrite the `groupHomology.map`s in `hkey` as the relabel iso `.hom` factors.
  -- BUMP (A.1, translation 4): `rw [← groupHomologyIsoOfCompatiblePair_hom] at hkey` no
  -- longer finds the pattern (the `map`'s implicit coefficient objects in `hkey` are
  -- `hInt`'s `X₁`/`X₃`, defeq to `Rep.quotientToInvariants _ U` only at `default`); the lemma
  -- is `rfl`, so restate `hkey` at the intended type by a single term-mode defeq check.
  have hkey' : groupHomology.δ hRel i j hij
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (tateLayerRelabelIso T.X₁ K) j).hom
      = (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (tateLayerRelabelIso T.X₃ K) i).hom
        ≫ groupHomology.δ hInt i j hij := hkey
  -- `.inv` square by iso cancellation, in *term mode* (`.mpr` of the iso iffs,
  -- no `rw` motive recomputation — the `Rep.quotientToInvariants`/`quotientToInvariantsFunctor`
  -- defeq on `hRel.X₃` vs the relabel-iso codomain is only default-transparent).
  have hB : groupHomology.δ hInt i j hij
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (tateLayerRelabelIso T.X₁ K) j).inv
      = (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (tateLayerRelabelIso T.X₃ K) i).inv
        ≫ groupHomology.δ hRel i j hij := by
    refine (Iso.comp_inv_eq _).mpr ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact (Iso.eq_inv_comp _).mpr hkey'.symm
  -- GLUE (term-mode reassociation; `rw`/`simp` would re-typecheck the motive at
  -- `instances` transparency, where `Rep.quotientToInvariants _ U` vs `(quotientToInvariantsFunctor
  -- U).obj _` is not defeq — mirror the parent tail's `congrArg`/`Category.assoc`).
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
      (tateLayerRelabelIso T.X₁ K) j).inv) hA).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg
    (homologyRes (Rep.quotientToInvariants T.X₃ U) (corLayerSubgroup K U) i ≫ ·) hB).trans ?_
  exact (Category.assoc _ _ _).symm

omit [Finite U] [Finite K] in
/-- **Residual δ-square of the invariants Mackey side** after peeling the leading
`deflationHomology` factor.  States that `groupHomology.δ` intertwines the *tail*
of `homologyMackeyInvariantsSide` — the three factors `homologyRes`, the
compatible-pair relabel iso `.inv`, and `map fixedInclRes` — across one degree,
with the intermediate source `δ` taken on the `U`-invariants sequence `hInv`.
This is the strictly-smaller obligation left by the machine-checked peel in
`homologyMackeyInvariantsSide_δ_naturality`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (invariants side tail, single-step δ)
theorem homologyMackeyInvariantsSide_δ_naturality_tail
    {T : ShortComplex (Rep k G)}
    (hInv : (T.map (Rep.quotientToInvariantsFunctor (k := k) U)).ShortExact)
    (hTt : (T.map (Rep.resFunctor K.subtype ⋙
        Rep.quotientToInvariantsFunctor (k := k) (U.subgroupOf K))).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    groupHomology.δ hInv i j hij
        ≫ (homologyRes (Rep.quotientToInvariants T.X₁ U) (corLayerSubgroup K U) j
          ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
              (tateLayerRelabelIso T.X₁ K) j).inv
          ≫ (groupHomology.functor k (K ⧸ U.subgroupOf K) j).map
              (fixedInclRes (A := T.X₁) (H := K) (U := U)))
      = (homologyRes (Rep.quotientToInvariants T.X₃ U) (corLayerSubgroup K U) i
          ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
              (tateLayerRelabelIso T.X₃ K) i).inv
          ≫ (groupHomology.functor k (K ⧸ U.subgroupOf K) i).map
              (fixedInclRes (A := T.X₃) (H := K) (U := U)))
        ≫ groupHomology.δ hTt i j hij := by
  have : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  -- Intermediate SES over `K⧸U'`: push `hInv` through the (exact) restriction
  -- functor along the finite-layer map `restrictionQuotientMap K U : K⧸U' → G⧸U`.
  have hRel : ((T.map (Rep.quotientToInvariantsFunctor (k := k) U)).map
      (Rep.resFunctor (restrictionQuotientMap K U))).ShortExact :=
    (Rep.shortExact_res (restrictionQuotientMap K U)).2 hInv
  -- LAST-FACTOR PEEL: the coefficient δ-square of `map fixedInclRes`
  -- (`groupHomology_map_δ_naturality` over the identity of `K⧸U'`).
  have hM : groupHomology.δ hRel i j hij
        ≫ (groupHomology.functor k (K ⧸ U.subgroupOf K) j).map
            (fixedInclRes (A := T.X₁) (H := K) (U := U))
      = (groupHomology.functor k (K ⧸ U.subgroupOf K) i).map
            (fixedInclRes (A := T.X₃) (H := K) (U := U))
        ≫ groupHomology.δ hTt i j hij := by
    simp only [groupHomology.functor_map]
    exact groupHomology_map_δ_naturality (MonoidHom.id (K ⧸ U.subgroupOf K)) hRel hTt
      (fixedInclRes (A := T.X₁) (H := K) (U := U))
      (fixedInclRes (A := T.X₂) (H := K) (U := U))
      (fixedInclRes (A := T.X₃) (H := K) (U := U))
      (by apply Rep.hom_ext; ext x; rfl) (by apply Rep.hom_ext; ext x; rfl) i j hij
  -- RESIDUAL: the two-factor δ-square over `homologyRes` and the relabel iso `.inv`.
  have hRP := homologyMackeyInvariantsSide_δ_naturality_tail_residual U K hInv hRel i j hij
  -- GLUE (term-mode reassociation, mirroring the parent's `deflationHomology` peel):
  -- tile the residual square `hRP` with the peeled `map fixedInclRes` square `hM`.
  -- We avoid `rw`/`simp` on the goal because the `Rep.quotientToInvariants A U` vs
  -- `(quotientToInvariantsFunctor U).obj A` defeq is only seen at default (not
  -- `instances`) transparency; term-mode `congrArg`/`Category.assoc` keeps that defeq.
  refine (congrArg (groupHomology.δ hInv i j hij ≫ ·)
      (Category.assoc _ _ _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (groupHomology.functor k (K ⧸ U.subgroupOf K) j).map
      (fixedInclRes (A := T.X₁) (H := K) (U := U))) hRP).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((homologyRes (Rep.quotientToInvariants T.X₃ U) (corLayerSubgroup K U) i
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (tateLayerRelabelIso T.X₃ K) i).inv) ≫ ·) hM).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ groupHomology.δ hTt i j hij) (Category.assoc _ _ _)

end CFT.ProfiniteCohomology
