/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GeneralDegreeNormKernelDescent

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DegreeZeroFlexibility


/-!
# Residual-rep degree-`n` homology-carrier transition (upstream of the UN-carrier bridge)

This module hosts the **residual-rep degree-`n` homology-carrier transition**
`flexibilityResidualTransitionHomology` and its presentation-naturality lemma
`flexibilityResidualTransitionHomology_presentation_conj`.  These two items were
originally defined in `FlexibilityUNCarrierBridge.lean`, but the residual
fibre-infrastructure modules (`ResidualHomologyCompact`,
`ResidualHomologyFibreSet`, `FlexibilityResidualTransitionFunctoriality`) need
them while the bridge in turn needs to import that fibre infrastructure.  Hosting
them here — upstream of both — breaks the import cycle:

* this module imports only `GeneralDegreeNormKernelDescent` (which supplies the
  restricted-deflation transition machinery `restrictedDeflationHomologyLE`,
  `restrictedInfTransCoeffIso`, `restrictedDeflationTateNeg_eq`, …) and
  `DegreeZeroFlexibility` (which supplies `FlexibleFamily` and its residual API
  `residualRep`, `sub`, `transition`, `transition_le`);
* it does NOT import the UN-carrier bridge.

Nothing else moved: `unInclusion`, `residualUNsubrepUDIncl`, the residual UN
inclusion naturality lemmas and
`flexibilityResidualTransitionHomology_unInclusion_square` stay in the bridge.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

section UNCarrierBridge

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep k G}

/-- **The residual-rep degree-`n` homology-carrier transition** on the flexibility
family (`\label{cf:flexibility}`, `\label{cf:universal-norms-lc}`, `i ≤ -2`).  For
`W ≤ V` open normal in `G` and `n ≥ 1`, this is the map on the residual-rep
homology carriers
`Hₙ(G⧸W, F.residualRep W) ⟶ Hₙ(G⧸V, F.residualRep V)` induced by the module-level
norm-transition restricted to the residual submodules `F.sub W`/`F.sub V` (via
`F.transition_le`).

It is the exact analogue of `layerUniversalNormsTransitionHomology`
(`GeneralDegreeNormKernelDescent.lean`) with the per-layer universal norms
`layerUniversalNorms A W` replaced by the residual submodules `F.sub W`: the
restricted whole-layer deflation on homology `restrictedDeflationHomologyLE`
followed by the restricted third-isomorphism transport
`(G/W)/(V/W) ≅ G/V` (`restrictedInfTransCoeffIso`).  It is the homology-carrier
shadow of the Tate-level modified deflation `F.transition` (this is precisely the
content of `flexibilityResidualTransitionHomology_presentation_conj`). -/
-- blueprint.tex cf:flexibility (residual-rep general-degree transition, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
-- `@[implicit_reducible]`: a transparent wrapper — the composite of the named maps
-- `restrictedDeflationHomologyLE ≫ groupHomology.map … (restrictedInfTransCoeffIso …).hom`.
@[implicit_reducible]
noncomputable def flexibilityResidualTransitionHomology (F : FlexibleFamily A)
    {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (n : ℕ) [NeZero n] :
    groupHomology (F.residualRep W) n ⟶
      groupHomology (F.residualRep V) n :=
  restrictedDeflationHomologyLE hWV (F.sub W) (F.sub V)
      (F.sub_le_comap W) (F.sub_le_comap V) (F.transition_le hWV) n
    ≫ groupHomology.map
        (QuotientGroup.quotientQuotientEquivQuotient W.toSubgroup V.toSubgroup
          hWV).symm.symm.toMonoidHom
        (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient W.toSubgroup V.toSubgroup
              hWV).symm
            (subrepUD hWV (F.sub V) (F.sub_le_comap V))
          ≫ (Rep.resFunctor
              (QuotientGroup.quotientQuotientEquivQuotient W.toSubgroup V.toSubgroup
                hWV).symm.symm.toMonoidHom).map
              (restrictedInfTransCoeffIso hWV (F.sub V)
                (F.sub_le_comap V)).hom) n

omit [TotallyDisconnectedSpace G] in
/-- **Presentation naturality of the residual-rep transition**
(`\label{cf:flexibility}`, `\label{cf:universal-norms-lc}`, `i ≤ -2`).  For
`W ≤ V` open normal and `n ≥ 1`, the presentation iso `tateNegIsoHomology` for the
residual reps conjugates the Tate-level modified deflation `F.transition` into the
residual-rep homology-carrier transition `flexibilityResidualTransitionHomology`:

  `(tateNegIsoHomology (F.residualRep W) i n hmn).hom`
  `    ≫ flexibilityResidualTransitionHomology F hWV n`
  `  = F.transition hWV i hi ≫ (tateNegIsoHomology (F.residualRep V) i n hmn).hom`.

This pins `flexibilityResidualTransitionHomology` to `F.transition`; it is the
residual-submodule analogue of `tateNegLayerPresentation_transition_conj` (which
conjugates the whole-layer transition `tateProfiniteTransition` into
`layerNormTransitionHomology`), obtained by the same compatible-pair transport
descent across `tateNegIsoHomology`, now for the restricted deflation
`restrictedDeflationTransition` underlying `F.transition`.  Proof deferred to
`class-formations-5-2-2-2-1-1-1-2-1-3-2-1-2-1-2`. -/
-- blueprint.tex cf:flexibility (residual presentation transition naturality, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
-- Length (≈43 lines): necessary — most of it is the statement of `hd`, the descent of the
-- third-isomorphism transport past `tateNegIsoHomology`, whose proof is one library call
-- (`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology`); the rest is three `rw`s.
-- No construction is at fault (`flexibilityResidualTransitionHomology` is tagged
-- `@[implicit_reducible]`, so the closing `rfl` is seam-free); the strategy is direct.
theorem flexibilityResidualTransitionHomology_presentation_conj (F : FlexibleFamily A)
    {i : ℤ} (hi : i ≤ -1) (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n]
    {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) :
    (tateNegIsoHomology (F.residualRep W) i n hmn).hom
        ≫ flexibilityResidualTransitionHomology F hWV n
      = F.transition (show W ≤ V from hWV) i hi
        ≫ (tateNegIsoHomology (F.residualRep V) i n hmn).hom := by
  -- `i = -(n+1)` with `n ≥ 1`, so only the `i ≤ -2` clause of `F.transition` is
  -- reachable.
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hi2 : i ≤ -2 := by omega
  -- Descent of the restricted third-isomorphism transport past the
  -- homology-duality iso (mirror of `hdVU` in `restrictedDeflationTateNeg_comp`).
  have hd :
      (restrictedInfTransTateIso (V := W) (U := V) (show W ≤ V from hWV) (F.sub V)
          (F.sub_le_comap V) i).hom
        ≫ (tateNegIsoHomology (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup)
            (F.sub V) (F.sub_le_comap V)) i n hmn).hom
      = (tateNegIsoHomology (subrepUD (V := W) (U := V) (show W ≤ V from hWV) (F.sub V)
            (F.sub_le_comap V)) i n hmn).hom
        ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient W.toSubgroup V.toSubgroup
              (toSubgroup_le (show W ≤ V from hWV))).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient W.toSubgroup V.toSubgroup
                  (toSubgroup_le (show W ≤ V from hWV))).symm
                (subrepUD (V := W) (U := V) (show W ≤ V from hWV) (F.sub V) (F.sub_le_comap V))
              ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient W.toSubgroup
                    V.toSubgroup
                    (toSubgroup_le (show W ≤ V from hWV))).symm.symm.toMonoidHom).map
                  (restrictedInfTransCoeffIso (show W ≤ V from hWV) (F.sub V)
                    (F.sub_le_comap V)).hom) n := by
    exact TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology
      (QuotientGroup.quotientQuotientEquivQuotient W.toSubgroup V.toSubgroup
        (toSubgroup_le (show W ≤ V from hWV))).symm
      (restrictedInfTransCoeffIso (show W ≤ V from hWV) (F.sub V) (F.sub_le_comap V)) i n hmn
  -- Unfold `F.transition` to `restrictedDeflationTateNegLayer ≫ transport`, then
  -- unfold the layer deflation to its `tateNegIsoHomology`-conjugated form and the
  -- residual homology transition.
  simp only [FlexibleFamily.residualRep] at *
  rw [FlexibleFamily.transition,
    restrictedDeflationTransition_neg (show W ≤ V from hWV) (F.sub W) (F.sub V)
      (F.sub_le_comap W) (F.sub_le_comap V) (F.transition_le (show W ≤ V from hWV)) i hi hi2,
    restrictedDeflationTateNeg_eq (show W ≤ V from hWV) (F.sub W) (F.sub V)
      (F.sub_le_comap W) (F.sub_le_comap V) (F.transition_le (show W ≤ V from hWV)) i hi2 n hmn]
  simp only [restrictedDeflationTateNegLayer, Category.assoc]
  -- Descend the transport across the duality iso and cancel the inv–hom pair.
  rw [hd]
  simp only [Iso.inv_hom_id_assoc]
  -- The right-hand tail is definitionally `flexibilityResidualTransitionHomology`
  -- (the two sides differ only by proof-irrelevant proof arguments).
  rfl

end UNCarrierBridge

end ClassFieldTheory
