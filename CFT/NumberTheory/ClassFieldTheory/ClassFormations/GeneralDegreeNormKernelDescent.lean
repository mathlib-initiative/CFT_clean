/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GeneralDegreeUniversalNormCarrier

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GeneralDegreePresentation

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GeneralDegreeNormKernelInjective


/-!
# General-degree (`n ≥ 1`) UN-side homology-carrier transition and the MONO
(kernel-descent) half of the flexibility lemma

This module is the injective-half (MONO / kernel-descent) companion of the
RANGE-side surjectivity core
`iInf_layerNormTransitionHomology_range_le_universalNorms`
(`GeneralDegreeUniversalNormCarrier.lean`), for `n ≥ 1` (`[NeZero n]`, Tate
degree `i = Int.negSucc n ≤ -2`).

## What this provides

* `layerUniversalNormsTransitionHomology` — the residual-rep (UN-side) degree-`n`
  homology-carrier transition
  `Hₙ(G⧸V, layerUniversalNormsRep A V) ⟶ Hₙ(G⧸U, layerUniversalNormsRep A U)`,
  the exact analogue of `layerNormTransitionHomology`
  (`GeneralDegreePresentation.lean`) with `Rep.quotientToInvariants A V.toSubgroup` replaced by
  the residual rep `layerUniversalNormsRep A V`
  (`GeneralDegreeUniversalNormCarrier.lean`).  It is built from the restricted
  layer deflation on homology `restrictedDeflationHomologyLE`
  (`RestrictedDeflationNeg.lean`, instantiated at the invariant submodules
  `layerUniversalNorms A V ↪ layerUniversalNorms A U` via the norm-transition
  stability `layerUniversalNorms_transition_le`, `LayerUniversalNorms.lean`)
  followed by the restricted third-isomorphism transport
  `restrictedInfTransCoeffIso`.

* `layerUniversalNormsSubtype_transition_square` — the inclusion-compatibility
  square: the inclusions `j_V : UN_V ↪ A^V` intertwine the UN-side transition
  `layerUniversalNormsTransitionHomology` with the `A^V`-side transition
  `layerNormTransitionHomology`.  This is the honest functorial naturality of
  the restricted deflation with respect to the subrepresentation inclusion; it
  is proved (not deferred).

* `layerUniversalNormsTransitionHomology_ker_descent` — the kernel-descent MONO
  lemma (proof deferred), the injective-half analogue of `tateNegOneDiag_ker`
  (`UniversalNormLimits.lean`) and the "varprojlim is exact on compact groups"
  content of `\label{cf:flexibility}`: a coherent family compatible under the
  UN-side transition, all of whose components vanish after the inclusion, is
  zero.

## Reuse

`layerNormTransitionHomology`, `layerUniversalNormsRep`,
`layerUniversalNormsSubtype`, `layerUniversalNorms_le_comap`,
`layerUniversalNorms_transition_le`, `restrictedDeflationHomologyLE`,
`restrictedDeflationHomologyLE_as_map`, `deflationHomology`,
`deflationHomology_as_map`, `subrepUD`, `SUdown`, `restrictedInfTransCoeffIso`,
`restrictedCoeffNormLE_coe`, `coeffNorm_hom_apply_mk`, `groupHomology.map`,
`groupHomology.map_congr`, `QuotientGroup.quotientQuotientEquivQuotient`, `resSymmResHom`,
`infTransCoeffIso`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

section KernelDescent

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep k G}

/-- **The residual-rep (UN-side) degree-`n` homology-carrier transition**
(`\label{cf:flexibility}`, `\label{cf:universal-norms-lc}`, `i ≤ -2`).  For
`V ≤ U` open normal in `G` and `n ≥ 1`, this is the map on the residual-rep
homology carriers
`Hₙ(G⧸V, layerUniversalNormsRep A V) ⟶ Hₙ(G⧸U, layerUniversalNormsRep A U)`
induced by the module-level norm-transition `layerNormTransition (A := A) hVU`
restricted to the per-layer universal norms (via `layerUniversalNorms_transition_le`).

It is the exact analogue of `layerNormTransitionHomology`
(`GeneralDegreePresentation.lean`) with `Rep.quotientToInvariants A V.toSubgroup` replaced by the
residual rep `layerUniversalNormsRep A V`: the restricted whole-layer deflation
on homology `restrictedDeflationHomologyLE` (whose effect on carriers is the norm
`N_{U/V}`, corestricted to `UN`) followed by the restricted third-isomorphism
transport `(G/V)/(U/V) ≅ G/U` on homology (`restrictedInfTransCoeffIso`). -/
-- blueprint.tex cf:flexibility (UN-side general-degree transition, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
-- `@[implicit_reducible]`: a transparent wrapper — the composite of the named maps
-- `restrictedDeflationHomologyLE ≫ groupHomology.map … (restrictedInfTransCoeffIso …).hom`
-- (UN analogue of `flexibilityResidualTransitionHomology`, tagged for the same reason).
@[implicit_reducible]
noncomputable def layerUniversalNormsTransitionHomology {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    groupHomology (layerUniversalNormsRep A V) n ⟶
      groupHomology (layerUniversalNormsRep A U) n :=
  restrictedDeflationHomologyLE hVU (layerUniversalNorms A V) (layerUniversalNorms A U)
      (layerUniversalNorms_le_comap A V) (layerUniversalNorms_le_comap A U)
      (layerUniversalNorms_transition_le hVU) n
    ≫ groupHomology.map
        (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
          hVU).symm.symm.toMonoidHom
        (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                         hVU).symm
            (subrepUD hVU (layerUniversalNorms A U) (layerUniversalNorms_le_comap A U))
          ≫ (Rep.resFunctor
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                hVU).symm.symm.toMonoidHom).map
              (restrictedInfTransCoeffIso hVU (layerUniversalNorms A U)
                (layerUniversalNorms_le_comap A U)).hom) n

omit [TotallyDisconnectedSpace G] in
/-- **Deflation-half of the inclusion square** (`\label{cf:flexibility}`, `i ≤ -2`):
over the layer `G/V` and its quotient `(G/V)/Q` (`Q = U/V`), the change-of-group
map on homology of the inclusion `UN_V ↪ A^V` commutes with the *unrestricted*
whole-layer deflation `deflationHomology (Rep.quotientToInvariants A V) Q` on one side and the
*restricted* deflation `restrictedDeflationHomologyLE` followed by the layer
subrepresentation inclusion `subrepUD ⊆ (A^V)^Q` on the other.

This is the UN-instantiation of the homology-level layer naturality behind the
inclusion square; both composites fold (`groupHomology.map_comp`) into a single
`groupHomology.map` along `mk' Q`, and the two coefficient morphisms agree on
underlying vectors (`coeffNorm_hom_apply_mk` / `restrictedCoeffNormLE_coe`). -/
-- blueprint.tex cf:flexibility (UN deflation naturality vs UN_V ↪ A^V on homology, i ≤ -2)
private theorem un_inclusion_deflationHomology_naturality {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) :
    groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) (layerUniversalNormsSubtype A V) n
        ≫ deflationHomology (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup) n
      = restrictedDeflationHomologyLE hVU (layerUniversalNorms A V) (layerUniversalNorms A U)
            (layerUniversalNorms_le_comap A V) (layerUniversalNorms_le_comap A U)
            (layerUniversalNorms_transition_le hVU) n
        ≫ groupHomology.map
            (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
            (Rep.subtype (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                (quotOfQuot V.toSubgroup U.toSubgroup))
              (SUdown hVU (layerUniversalNorms A U))
              (SUdown_invariant hVU (layerUniversalNorms A U)
                (layerUniversalNorms_le_comap A U))) n := by
  rw [deflationHomology_as_map,
      restrictedDeflationHomologyLE_as_map hVU (layerUniversalNorms A V)
        (layerUniversalNorms A U) (layerUniversalNorms_le_comap A V)
        (layerUniversalNorms_le_comap A U) (layerUniversalNorms_transition_le hVU)]
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ n
  · simp only [MonoidHom.id_comp, MonoidHom.comp_id]
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (((coeffNorm (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)).hom.toLinearMap
          (Coinvariants.mk _ ((layerUniversalNormsSubtype A V).hom x))
          : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)).V) : Rep.quotientToInvariants A V.toSubgroup)
      = ((((restrictedCoeffNormLE hVU (layerUniversalNorms A V) (layerUniversalNorms A U)
            (layerUniversalNorms_le_comap A V) (layerUniversalNorms_le_comap A U)
            (layerUniversalNorms_transition_le hVU)).hom
            (Coinvariants.mk _ x)).val
          : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)).V) : Rep.quotientToInvariants A V.toSubgroup)
    rw [coeffNorm_hom_apply_mk, restrictedCoeffNormLE_coe]
    rfl

omit [TotallyDisconnectedSpace G] in
/-- **Transport-half of the inclusion square** (`\label{cf:flexibility}`, `i ≤ -2`):
the third-isomorphism transport `groupHomology.map (quotientQuotientEquivQuotient V U h) (·)`,
which is the identity on underlying `A`-vectors on coefficients, commutes with the
layer subrepresentation inclusion `subrepUD ⊆ (A^V)^Q` on the source and
`UN_U ↪ A^U` on the target.

Both composites fold into a single `groupHomology.map` along the third-isomorphism
equivalence `QuotientGroup.quotientQuotientEquivQuotient`, and
the coefficient morphisms agree on underlying `A`-vectors because both third-iso
coefficient isos (`infTransCoeffIso` / `restrictedInfTransCoeffIso`) are the
identity on `A`-vectors and the inclusions are literal. -/
-- blueprint.tex cf:flexibility (UN transport naturality vs subrepUD ↪ (A^V)^Q, i ≤ -2)
private theorem un_inclusion_transport_naturality {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    groupHomology.map
        (MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
        (Rep.subtype (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup))
          (SUdown hVU (layerUniversalNorms A U))
          (SUdown_invariant hVU (layerUniversalNorms A U)
            (layerUniversalNorms_le_comap A U))) n
        ≫ groupHomology.map
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              hVU).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                             hVU).symm
                (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                  (quotOfQuot V.toSubgroup U.toSubgroup))
              ≫ (Rep.resFunctor
                  (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                    hVU).symm.symm.toMonoidHom).map
                  (infTransCoeffIso A V.toSubgroup U.toSubgroup hVU).hom) n
      = groupHomology.map
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              hVU).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                             hVU).symm
                (subrepUD hVU (layerUniversalNorms A U) (layerUniversalNorms_le_comap A U))
              ≫ (Rep.resFunctor
                  (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                    hVU).symm.symm.toMonoidHom).map
                  (restrictedInfTransCoeffIso hVU (layerUniversalNorms A U)
                    (layerUniversalNorms_le_comap A U)).hom) n
        ≫ groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerUniversalNormsSubtype A U) n := by
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ n
  · simp only [MonoidHom.id_comp, MonoidHom.comp_id]
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

omit [TotallyDisconnectedSpace G] in
/-- **The inclusion-compatibility square** (`\label{cf:flexibility}`,
`\label{cf:universal-norms-lc}`, `i ≤ -2`).  For `V ≤ U` open normal and `n ≥ 1`,
the subrepresentation inclusions `j_V : UN_V ↪ A^V` intertwine the UN-side
transition `layerUniversalNormsTransitionHomology hVU n` with the `A^V`-side
transition `layerNormTransitionHomology hVU n`:

  `groupHomology.map 𝟙 j_V n ≫ layerNormTransitionHomology hVU n`
  `  = layerUniversalNormsTransitionHomology hVU n ≫ groupHomology.map 𝟙 j_U n`.

This is the honest functorial naturality of the restricted deflation with respect
to the subrepresentation inclusion; it is definitional/functorial and proved here
(not deferred), by combining the deflation-half `un_inclusion_deflationHomology_naturality`
and the transport-half `un_inclusion_transport_naturality`. -/
-- blueprint.tex cf:flexibility (UN inclusion-compatibility square, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem layerUniversalNormsSubtype_transition_square {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) [NeZero n] :
    groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup)) (layerUniversalNormsSubtype A V) n
        ≫ layerNormTransitionHomology (A := A) hVU n
      = layerUniversalNormsTransitionHomology (A := A) hVU n
        ≫ groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerUniversalNormsSubtype A U) n := by
  rw [layerNormTransitionHomology, layerUniversalNormsTransitionHomology,
      reassoc_of% (un_inclusion_deflationHomology_naturality (A := A) hVU n)]
  conv_rhs => rw [Category.assoc]
  set r := restrictedDeflationHomologyLE hVU (layerUniversalNorms A V) (layerUniversalNorms A U)
      (layerUniversalNorms_le_comap A V) (layerUniversalNorms_le_comap A U)
      (layerUniversalNorms_transition_le hVU) n with hr
  exact r ≫= un_inclusion_transport_naturality hVU n

omit [TotallyDisconnectedSpace G] in
/-- **A UN-thread element dying in `A^V` also dies in `A^U`** (`\label{cf:flexibility}`,
`i ≤ -2`).  Machine-checked consequence of the inclusion-compatibility square
`layerUniversalNormsSubtype_transition_square` (SQ1): for `V ≤ U` and `yV`
transporting to `yU` under the UN-side transition, if `yV` dies after the layer
inclusion `UN_V ↪ A^V` then `yU` dies after the layer inclusion `UN_U ↪ A^U`.

This is the honest first half of the `_vanish` reduction: applying SQ1 at `yV`,
the `A^V`-side transition sends the (zero) image of `yV` to the image of
`yU = transition yV`, so the latter is zero.  It is NOT enough on its own to
conclude the tower-level vanishing (`_vanish`), because the inclusion
`N_{U/V} A^V ↪ A^U` is not mono on homology; but it records the part of the
argument that IS purely functorial and fully proved. -/
-- blueprint.tex cf:flexibility (UN-thread element dying in A^V dies in A^U, i ≤ -2)
theorem layerUniversalNormsTransitionHomology_toAU_vanish
    {V U : OpenNormalSubgroup G} (hVU : V ≤ U) (n : ℕ) [NeZero n]
    (yV : groupHomology (layerUniversalNormsRep A V) n)
    (yU : groupHomology (layerUniversalNormsRep A U) n)
    (hy : (layerUniversalNormsTransitionHomology (A := A) hVU n).hom yV = yU)
    (h0 : ((groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup))
        (layerUniversalNormsSubtype A V) n :
          groupHomology (layerUniversalNormsRep A V) n ⟶
            groupHomology (Rep.quotientToInvariants A V.toSubgroup) n)).hom yV = 0) :
    ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
        (layerUniversalNormsSubtype A U) n :
          groupHomology (layerUniversalNormsRep A U) n ⟶
            groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)).hom yU = 0 := by
  have sq := layerUniversalNormsSubtype_transition_square (A := A) hVU n
  have e := congrArg (fun m : groupHomology (layerUniversalNormsRep A V) n ⟶
      groupHomology (Rep.quotientToInvariants A U.toSubgroup) n => m.hom yV) sq
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [h0, hy, map_zero] at e
  exact e.symm

/-- **Per-`V` functorial vanishing of a UN-thread step on the norm-image tower**
(`\label{cf:flexibility}`, `i ≤ -2`).  For `V ≤ U` open normal and `n ≥ 1`, if
`yV : Hₙ(G⧸V, UN_V A)` transports under the UN-side transition to
`yU : Hₙ(G⧸U, UN_U A)` and dies after the layer inclusion `UN_V ↪ A^V`
(`groupHomology.map 𝟙 (layerUniversalNormsSubtype A V) n yV = 0`), then `yU`
vanishes after the limit-carrier-to-tower inclusion `UN_U ↪ N_{U/V} A^V`
(`layerUniversalNormsToNormImage hVU`).

This is the purely functorial per-`V` core of the assembly: the UN-side
transition post-composed with the tower inclusion `UN_U ↪ N_{U/V} A^V` factors
through the layer inclusion `UN_V ↪ A^V` followed by the norm-image
corestriction `Hₙ(G/U, A^V) → Hₙ(G/U, N_{U/V} A^V)` supplied by the range per-`V`
factorisation `range_layerNormTransitionHomology_le_normImage`
(`GeneralDegreeNormImageFactor.lean`); applying that factorisation to `yV`, whose
layer-inclusion image is `0`, kills `yU`'s tower component.  It contains NO
Mittag-Leffler / compactness content (single `V ≤ U`, no inverse limit) — that
sits entirely in `layerUniversalNormsRep_homology_toTower_injective`.

Proof deferred to `class-formations-5-2-2-2-1-1-1-2-1-2-2-2-1`. -/
-- blueprint.tex cf:flexibility (per-V UN-thread-to-tower vanishing, i ≤ -2)
-- Long proof (≈72 tactic lines); three questions (PORT_STANDARD.md §3 rule 7):
-- * Is the length necessary?  Mostly statement bulk: the square `hsq` (≈55 lines) has to
--   spell both composites over the nested `Rep.quotientToInvariants` coefficients; the
--   closing application to `yV` is six lines.
-- * General lemma to extract, or a construction to fix?  `hsq` is the natural extraction,
--   but its only input is the existential `Φ` of `exists_normImage_coeff_factor`, whose
--   ≈20-line coefficient equation would have to be restated as a hypothesis; as a `have`
--   it is shorter.  The vector-level step already goes through the API lemmas
--   `restrictedCoeffNormLE_coe` / `normEndo_quotOfQuot_coe`.
-- * Suboptimal or circular?  Neither: peel the coinflation, fuse the tails with
--   `groupHomology.map_comp`, compare coefficients on generators.
theorem layerUniversalNormsTransitionHomology_toNormImage_vanish
    {V U : OpenNormalSubgroup G} (hVU : V ≤ U) (n : ℕ) [NeZero n]
    (yV : groupHomology (layerUniversalNormsRep A V) n)
    (yU : groupHomology (layerUniversalNormsRep A U) n)
    (_hy : (layerUniversalNormsTransitionHomology (A := A) hVU n).hom yV = yU)
    (_h0 : ((groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup))
        (layerUniversalNormsSubtype A V) n :
          groupHomology (layerUniversalNormsRep A V) n ⟶
            groupHomology (Rep.quotientToInvariants A V.toSubgroup) n)).hom yV = 0) :
    ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
        (layerUniversalNormsToNormImage hVU) n :
          groupHomology (layerUniversalNormsRep A U) n ⟶
            groupHomology (layerNormImageRep (A := A) hVU) n)).hom yU = 0 := by
  classical
  -- The norm-image coefficient factor `Φ` (with its coefficient equation `hΦ`).
  obtain ⟨Φ, hΦ⟩ := exists_normImage_coeff_factor (A := A) hVU
  -- **The honest per-`V` square `SQ*`.**  The leading UN-coinflation is peeled off
  -- both sides (`coinflationHomology_naturality`) and the resulting tails — whose
  -- change-of-groups are only `𝟙`/`φ` — are fused (`groupHomology.map_comp`) into a
  -- single `groupHomology.map`, reducing to a Rep-level coefficient identity.
  have hsq :
      layerUniversalNormsTransitionHomology (A := A) hVU n
          ≫ groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (layerUniversalNormsToNormImage hVU) n
        = groupHomology.map (MonoidHom.id (G ⧸ V.toSubgroup))
              (layerUniversalNormsSubtype A V) n
          ≫ (ContinuousCohomology.coinflationHomology (Rep.quotientToInvariants A V.toSubgroup)
                (quotOfQuot V.toSubgroup U.toSubgroup) n
              ≫ groupHomology.map
                  (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                    hVU).symm.symm.toMonoidHom Φ n) := by
    -- Peel the coinflation on the RHS (naturality) while the LHS stays folded.
    conv_rhs => rw [← Category.assoc,
      ← coinflationHomology_naturality (quotOfQuot V.toSubgroup U.toSubgroup) n
        (layerUniversalNormsSubtype A V), Category.assoc]
    -- Unfold the LHS restricted deflation into its own coinflation + tail.
    rw [layerUniversalNormsTransitionHomology]
    unfold restrictedDeflationHomologyLE
    rw [groupHomology.functor_map]
    -- Present both leading coinflations on the *same* (subrepresentation) coefficient
    -- rep so that peeling them is a definitional match.
    unfold layerUniversalNormsRep
    conv_lhs => rw [Category.assoc, Category.assoc]
    congr 1
    -- Tail identity: only `𝟙`/`φ` change-of-groups; fuse both sides into one map.
    -- Without core's `.types` knob the fold fails (`Did not find an occurrence of the
    -- pattern`): the implicit argument types at the `Rep.resFunctor` / coinvariants junction
    -- agree only after unfolding Mathlib definitions.  Scoped to this one rewrite.
    set_option backward.isDefEq.respectTransparency.types false in
    rw [← groupHomology.map_comp, ← groupHomology.map_comp, ← groupHomology.map_comp]
    refine groupHomology.map_congr ?_ ?_ n
    · simp only [MonoidHom.id_comp, MonoidHom.comp_id]
    · -- Rep-level coefficient identity, NO group homology: both underlying maps send
      -- a UN-coinvariants class `[x]` (x ∈ UN_V ⊆ A^V) to `N_{U/V} x ∈ N_{U/V} A^V`.
      -- LHS route: `restrictedCoeffNormLE` (→ `normEndo`) then the identity-on-vectors
      -- transport `t_UN` then the tower inclusion.  RHS route: push `UN_V ↪ A^V`
      -- through coinvariants then `Φ`, characterised on vectors by `hΦ`.
      apply LinearMap.ext
      intro x
      induction x using Representation.Coinvariants.induction_on with
      | _ v =>
      -- `hΦ` evaluated at the A^V-coinvariants class `[↑v]`.
      have hΦv := DFunLike.congr_fun hΦ
        (Coinvariants.mk _ (v : (Rep.quotientToInvariants A V.toSubgroup).V))
      -- Its underlying `A`-vector form.
      have hc := congrArg
        (fun z => ((z : (Rep.quotientToInvariants A U.toSubgroup).V) : A)) hΦv
      apply Subtype.ext
      -- Both routes agree with the layer norm transition `N_{U/V}` on vectors.
      trans (layerNormTransition (A := A) hVU (v : (Rep.quotientToInvariants A V.toSubgroup).V))
      · -- LHS route: `restrictedCoeffNormLE` gives `normEndo`, matched by the bridge.
        apply Subtype.ext
        exact (congrArg Subtype.val (restrictedCoeffNormLE_coe hVU (layerUniversalNorms A V)
          (layerUniversalNorms A U) (layerUniversalNorms_le_comap A V)
          (layerUniversalNorms_le_comap A U) (layerUniversalNorms_transition_le hVU) v)).trans
          (normEndo_quotOfQuot_coe hVU _)
      · -- RHS route: `Φ` computes `N_{U/V}` on vectors by `hΦ`.
        apply Subtype.ext
        exact (normEndo_quotOfQuot_coe hVU _).symm.trans hc
  -- Apply `SQ*` to `yV` and use the two hypotheses.
  have e := congrArg (fun m : groupHomology (layerUniversalNormsRep A V) n ⟶
      groupHomology (layerNormImageRep (A := A) hVU) n => m.hom yV) hsq
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [_hy, _h0] at e
  simp only [map_zero] at e
  exact e

/-- **The kernel-descent MONO lemma** (`\label{cf:flexibility}`, varprojlim
exactness on compact groups, `i ≤ -2`; `\label{cf:universal-norms-lc}`), the
injective-half analogue of `tateNegOneDiag_ker` (`UniversalNormLimits.lean`).

For `A` level-compact and `n ≥ 1`: any coherent family
`x : ∀ V, Hₙ(G⧸V, layerUniversalNormsRep A V)` compatible under the UN-side
transition (`layerUniversalNormsTransitionHomology hWV n (x W) = x V` for
`W ≤ V`), all of whose components vanish after the inclusion
(`groupHomology.map 𝟙 (layerUniversalNormsSubtype A U) n (x U) = 0` for all `U`),
is identically zero.

Proof deferred to the assembly task `class-formations-5-2-2-2-1-1-1-2-1-2-2-2`,
which consumes the strictly-smaller kernel-side norm-image factorization core
`class-formations-5-2-2-2-1-1-1-2-1-2-2-1`. -/
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem layerUniversalNormsTransitionHomology_ker_descent
    (_hlc : IsLevelCompact A) (n : ℕ) [NeZero n]
    (x : ∀ U : OpenNormalSubgroup G,
        groupHomology (layerUniversalNormsRep A U) n)
    (_hcoh : ∀ {W V : OpenNormalSubgroup G} (hWV : (W : Subgroup G) ≤ (V : Subgroup G)),
        (layerUniversalNormsTransitionHomology (A := A) hWV n).hom (x W) = x V)
    (_hzero : ∀ U : OpenNormalSubgroup G,
        ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerUniversalNormsSubtype A U) n :
              groupHomology (layerUniversalNormsRep A U) n ⟶
                groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)).hom (x U) = 0) :
    ∀ U : OpenNormalSubgroup G, x U = 0 := by
  intro U
  -- Feed the analytic kernel Mittag-Leffler core on the norm-image tower: it
  -- suffices that `x U` dies at every tower level `Hₙ(G/U, N_{U/V} A^V)`.
  refine layerUniversalNormsRep_homology_toTower_injective _hlc U n (x U) ?_
  rintro ⟨V, hVU⟩
  -- Each level vanishing is the purely functorial per-`V` step, fed the coherence
  -- `trans (x V) = x U` and the layer-inclusion vanishing of `x V`.
  exact layerUniversalNormsTransitionHomology_toNormImage_vanish (A := A) hVU n
    (x V) (x U) (_hcoh hVU) (_hzero V)

end KernelDescent

end ClassFieldTheory
