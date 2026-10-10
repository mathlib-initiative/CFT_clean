/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedNormSnakeDeflation'

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedNormSnakeDeflationKerMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedTatePresReconcile

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTransition

public import CFT.RepresentationTheory.Homological.ContCohomology.TateDeltaNegOneSeam

public import CFT.RepresentationTheory.Homological.ContCohomology.NormSnakeSeamMorphism


/-!
# Restricted norm-δ bridge transport (`Q → G/U`, δ-free from `tateδ`)

This module supplies the **coupled `Q → G/U` norm-δ transport coherence**
`restrictedNormSESδ_bridgeTransport'` split out of the residual proof of
`ClassFieldTheory.restrictedTateδ_deflationCore_negOne'`
(task `class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-2-1-3`).

It is the naturality of the norm-SES connecting map `normSESδ` with respect to the
change-of-group **bridge** from the honest `Q`-invariants short exact sequence
`hSEQ : D.QShortExact` (over `(G ⧸ V) ⧸ Q`) to the `G/U`-layer short exact
sequence `D.shortExactU`: the kernel bridge `restrictedNormKerBridge_a' D` and the
cokernel bridge `restrictedNormCokerBridge_a' D` (both the functor-image-domain
forms, built from the coefficient norm `restrictedInvCoeffNormLE` and the
change-of-group conjugations `restrictedNormKerConjIso` / `restrictedNormCokerConjIso`)
intertwine `normSESδ hSEQ` with `normSESδ D.shortExactU`:

  `normSESδ hSEQ ≫ restrictedNormCokerBridge_a' D
    = restrictedNormKerBridge_a' D ≫ normSESδ D.shortExactU`.

It contains no `tateδ` (it is δ-free from the finite-layer Tate connecting map),
and is strictly smaller than the coupled parent residual: the parent residual is
reduced to *exactly* this square by the machine-checked glue in
`RestrictedDeflationTateZeroCore.lean`, after consuming the seam
`tateδNegOne_seam D.shortExactU`, the position-`3` kernel coherence
`restrictedDeflationTateNegOne_kernelMap'`, and the kernel-leg transport
`restrictedNormSnakeKerLeg_subrepU'`.

Proof route (the `Q → G/U` transport the parent `notes` recorded): rewrite both
`normSESδ` factors to the finite-layer `tateδ (-1)` via the norm-cokernel seam
`tateδNegOne_seam` (over `hSEQ` and over `D.shortExactU`), reconcile the two
`(G/V)/Q` presentations via `restrictedTateδ_presReconcile' D hSEQ (-1)` (a
morphism-of-SES `tateδ`-naturality square whose intertwiners are the coefficient
norm `restrictedInvCoeffNormLE`, *not* isos — the `|Q|` obstruction), then move
`tateδ D.subrepUDShortComplex_shortExact` to `tateδ D.shortExactU` via
`D.restrictedInfTransTateIso_δ_naturality (-1)`, matching the bridges' conjugation
legs on the way.

This is `class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-2-1-3-2`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation
open ContinuousCohomology TateCohomology

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-4): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
/-- `Fintype` from `Finite`, as `port-source`'s file-level `attribute [local instance]
Fintype.ofFinite` did (the port standard forbids file-level attributes). Same idiom as
`RestrictedDeflationTransition.lean`. -/
noncomputable local instance instFintypeOfFiniteRestrictedNormSnakeDeltaTransport (α :
    Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

-- The elementwise API of the norm-cokernel relabelling equivalences of
-- `CFT/Foundations/NormKernelChangeOfGroup.lean` (both act by the identity resp. by `φ.hom` on
-- underlying vectors). Stated here rather than in that Foundations module only to avoid
-- rebuilding the whole library for two `rfl` lemmas; they belong next to the definitions.

/-- `invariantsIsoEquiv φ` acts as `φ.hom` on underlying vectors. -/
theorem invariantsIsoEquiv_apply_coe {k G : Type u} [CommRing k] [Group G] [Finite G]
    {C D : Rep k G} (φ : C ≅ D) (y : C.ρ.invariants) :
    ((invariantsIsoEquiv φ y : D.ρ.invariants) : D.V) = φ.hom.hom (y : C.V) := rfl

/-- `(invariantsResEquiv e B).symm` is the identity on underlying vectors. -/
theorem invariantsResEquiv_symm_apply_coe {k H₁ H₂ : Type u} [CommRing k] [Group H₁] [Group H₂]
    [Finite H₁] [Finite H₂] (e : H₂ ≃* H₁) (B : Rep k H₁) (x : B.ρ.invariants) :
    (((invariantsResEquiv e B).symm x : (Rep.res e.toMonoidHom B).ρ.invariants) : B.V)
      = (x : B.V) := rfl

section RestrictedNormSnakeδBridgeTransport'

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite (G ⧸ V.toSubgroup)]

/-- **Degree-`0` third-isomorphism transport through the `tateCohomologyZeroIso`
presentations**: `(tateCohomologyZeroIso subrepUD).inv ≫ restrictedInfTransTateIso … 0` is the
`Submodule.mapQ` of the compatible-pair invariants map followed by
`(tateCohomologyZeroIso subrep_U).inv` (from `tateCohomologyIsoOfCompatiblePair_zero_conj`).
Extracted from `restrictedNormCokerConjIso_tateZeroCokernelIso'`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
theorem tateCohomologyZeroIso_inv_comp_restrictedInfTransTateIso_zero
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (tateCohomologyZeroIso (subrepUD.{u, u} h D.SU₁ D.hU₁)).inv
        ≫ (restrictedInfTransTateIso h D.SU₁ D.hU₁ 0).hom
      = ModuleCat.ofHom (Submodule.mapQ (normSubmodule (subrepUD.{u, u} h D.SU₁ D.hU₁))
            (normSubmodule
              (Rep.subrepresentation (Rep.quotientToInvariants A₁ U.toSubgroup) D.SU₁ D.hU₁))
            (compatibleInvariantsMap
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                  (toSubgroup_le h)).symm
              (restrictedInfTransCoeffIso h D.SU₁ D.hU₁))
            (compatibleInvariantsMap_norm_le
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                  (toSubgroup_le h)).symm
              (restrictedInfTransCoeffIso h D.SU₁ D.hU₁)))
          ≫ (tateCohomologyZeroIso (Rep.subrepresentation
              (Rep.quotientToInvariants A₁ U.toSubgroup) D.SU₁ D.hU₁)).inv := by
  rw [← tateCohomologyIsoOfCompatiblePair_zero_conj, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  rfl

-- Port note: `port-source` carried `maxHeartbeats 400000` and `respectTransparency false` here;
-- the transparency option was dropped (the final residual is proved elementwise below instead of
-- by `congr 1` closing it at default transparency through the relabelling equivalences); the
-- heartbeat bump is still needed (next comment).
set_option maxHeartbeats 400000 in
-- Heartbeats: the elementwise `rw [restrictedH0CoeffNormNormCoker_changeOfGroupIso_mk]` step
-- makes the final proof-term check reconcile the cokernel/quotient carriers of `subrepUD`
-- (measured: times out at the 200000 default at the declaration, passes at 400000 —
-- `port-source` used 400000 here too).
/-- **Change-of-group naturality of the degree-`0` cokernel presentation**
(cokernel-side companion of `restrictedNormKerConjIso_kernelBridgeNegOne'`).  The
change-of-group cokernel conjugation `restrictedNormCokerConjIso` followed by the
cokernel presentation `tateZeroCokernelIso (subrep_U₁)` equals the cokernel
presentation `tateZeroCokernelIso (subrepUD)` followed by the change-of-group Tate
iso `restrictedInfTransTateIso (0)`.  δ-free, position-`1`; the cokernel/`Ĥ⁰`
mirror of the kernel/`Ĥ⁻¹` identity `restrictedNormKerConjIso_kernelBridgeNegOne'`.

Split out as the single δ-free residual of the coupled bridge transport
`restrictedNormSESδ_bridgeTransport'`, whose glue below reduces to exactly this
square (the kernel side is already discharged by
`restrictedNormKerConjIso_kernelBridgeNegOne'`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (cokernel presentation natural w.r.t. change-of-group Tate iso, position 1)
theorem restrictedNormCokerConjIso_tateZeroCokernelIso'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (restrictedNormCokerConjIso h D.SU₁ D.hU₁).hom
        ≫ (tateZeroCokernelIso
            (Rep.subrepresentation (Rep.quotientToInvariants A₁ U.toSubgroup) D.SU₁ D.hU₁)).hom
      = (tateZeroCokernelIso (subrepUD.{u, u} h D.SU₁ D.hU₁)).hom
        ≫ (restrictedInfTransTateIso h D.SU₁ D.hU₁ 0).hom := by
  -- The change-of-group data (relabel `e = G/U ≃* (G/V)/Q`, coefficient iso `φ`).
  set A := Rep.subrepresentation (Rep.quotientToInvariants A₁ U.toSubgroup) D.SU₁ D.hU₁ with hA
  set B := subrepUD.{u, u} h D.SU₁ D.hU₁ with hB
  -- Degree-`0` transport through the two `tateCohomologyZeroIso` presentations.
  have hconj' := tateCohomologyZeroIso_inv_comp_restrictedInfTransTateIso_zero D
  -- Cancel the cokernel epi `cokernel.π N_B` on the left.
  refine (cancel_epi (cokernel.π (normCoinvariantsToInvariants.{u, u} B))).1 ?_
  -- RHS normal form: `cokernel.π N_B ≫ tateZeroCokernelIso B = tateZeroπ B`, then use `hconj'`.
  rw [← Category.assoc (cokernel.π (normCoinvariantsToInvariants.{u, u} B))
      (tateZeroCokernelIso B).hom, cokernelπ_comp_tateZeroCokernelIso_hom B, tateZeroπ,
    Category.assoc, hconj']
  -- LHS normal form: unfold the cokernel conjugation and the cokernel presentation.
  rw [restrictedNormCokerConjIso, tateZeroCokernelIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← Category.assoc (cokernel.π (normCoinvariantsToInvariants.{u, u} B))
      (ModuleCat.cokernelIsoRangeQuotient _).hom,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom, Iso.inv_hom_id_assoc]
  -- Cancel the trailing homology presentation iso `(tateCohomologyZeroIso A).inv`;
  -- the pure invariants/cokernel residual (the change-of-group cokernel conjugation
  -- on representatives is the compatible-pair invariants map, modulo `N_A A`) is proved
  -- elementwise: both spellings send the class of `x` to the class of `φ.hom.hom x`
  -- (`invariantsResEquiv`/`invariantsIsoEquiv` act on underlying vectors exactly as
  -- `compatibleInvariantsMap`; `port-source` closed it by default-transparency `congr 1`).
  simp only [← Category.assoc]
  refine congrArg (fun f => f ≫ (tateCohomologyZeroIso A).inv) ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.mapQ_apply, LinearEquiv.toModuleIso_hom, LinearEquiv.coe_coe]
  rw [restrictedH0CoeffNormNormCoker_changeOfGroupIso_mk, Submodule.quotEquivOfEq_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  rw [compatibleInvariantsMap_coe, invariantsIsoEquiv_apply_coe, invariantsResEquiv_symm_apply_coe]

/-- **Cokernel leg of the bridge transport, conjugated into `tateCohomologyFunctor` form**:
the cokernel bridge `restrictedNormCokerBridge_a' D`, conjugated by the two `tateZeroCokernelIso`
presentations, is `(tateCohomologyFunctor 0).map τ₁` followed by the change-of-group `Ĥ⁰`
transport. Extracted from `restrictedNormSESδ_bridgeTransport'`. -/
-- blueprint.tex cf:tate-les-lc(i) / profinite-cohom:deflation (i)
theorem restrictedNormCokerBridge_a'_conj
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (tateZeroCokernelIso
          (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
            (quotOfQuot V.toSubgroup U.toSubgroup))).X₁)).inv
        ≫ restrictedNormCokerBridge_a' D
        ≫ (tateZeroCokernelIso
            (Rep.subrepresentation (Rep.quotientToInvariants A₁ U.toSubgroup) D.SU₁ D.hU₁)).hom
      = (tateCohomologyFunctor 0).map (restrictedInvCoeffNormRow' D).τ₁
        ≫ (restrictedInfTransTateIso h D.SU₁ D.hU₁ 0).hom := by
  rw [restrictedNormCokerBridge_a']
  simp only [Category.assoc]
  rw [restrictedNormCokerConjIso_tateZeroCokernelIso' D,
    reassoc_of% (tateZeroCokernelIso_naturality (k := k)
      (G := (G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)),
    Iso.inv_hom_id_assoc]
  simp only [eqToHom_refl]
  -- `𝟙 ((mk …).map QIF).X₁ ≫ g = (restrictedInvCoeffNormRow' D).τ₁` with `g` typed at the
  -- `quotientToInvariants` spelling of the same object (the `eqToHom rfl` of
  -- `restrictedNormCokerBridge_a'`). The row leg is replaced by `rw` with its API lemma, not by
  -- `simp only [restrictedTateδ_presReconcile_τ₁']`: `simp` with an `rfl` lemma rewrites
  -- definitionally and the stored cast then unfolds `restrictedInvCoeffNormRow'`
  -- (port-slab-08-fix-1).
  -- The remaining `𝟙` object mismatch is upstream (`ShortComplex.map` spelling) only.
  rw [restrictedTateδ_presReconcile_τ₁']
  exact congrArg (fun f => (tateCohomologyFunctor _).map f ≫ _) (Category.id_comp _)

/-- **Kernel leg of the bridge transport, conjugated into `tateCohomologyFunctor` form**:
the kernel bridge `restrictedNormKerBridge_a' D`, conjugated by the two `kernelBridgeNegOne`
presentations, is `(tateCohomologyFunctor (-1)).map τ₃` followed by the change-of-group `Ĥ⁻¹`
transport. Extracted from `restrictedNormSESδ_bridgeTransport'`. -/
-- blueprint.tex cf:tate-les-lc(i) / profinite-cohom:deflation (i)
theorem restrictedNormKerBridge_a'_conj
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (kernelBridgeNegOne
          (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
            (quotOfQuot V.toSubgroup U.toSubgroup))).X₃)).hom
        ≫ restrictedNormKerBridge_a' D
        ≫ (kernelBridgeNegOne
            (Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup) D.SU₃ D.hU₃)).inv
      = (tateCohomologyFunctor (-1)).map (restrictedInvCoeffNormRow' D).τ₃
        ≫ (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-1)).hom := by
  rw [restrictedNormKerBridge_a']
  simp only [Category.assoc]
  rw [← reassoc_of% (kernelBridgeNegOne_naturality (k := k)
    (G := (G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)),
    reassoc_of% (restrictedNormKerConjIso_kernelBridgeNegOne' D), Iso.hom_inv_id,
    Category.comp_id]
  simp only [eqToHom_refl]
  -- As in `restrictedNormCokerBridge_a'_conj`: the row leg is named by its API lemma.
  rw [restrictedTateδ_presReconcile_τ₃']
  exact congrArg (fun f => (tateCohomologyFunctor _).map f ≫ _) (Category.id_comp _)

set_option maxHeartbeats 800000 in
-- Heartbeat bump: the assembly composes `normSESδ` (whose kernel/cokernel domains
-- are the funcimg `((mk).map QIF).Xⱼ` norm objects) with the bridges
-- `restrictedNormKerBridge_a'` / `restrictedNormCokerBridge_a'`; the `isDefEq`
-- reconciliation of the funcimg ↔ `subrepUD` ↔ `G/U` norm spellings is the
-- documented `|Q|` change-of-group seam (ELABORATION.md technique 10), which the
-- TRANSPORT-API does not cover for this per-position residual.  The seam rewrites
-- are done via `conv` (local motive) to stay cheap, and the final presentation
-- reconciliation needs no transparency override on rc3 (the port dropped it).  MEASURED
-- (hygiene-heartbeats-27): retained at the 800000 policy ceiling -- the proof
-- fails at both 400000 and 600000 (`isDefEq` timeout at the funcimg↔subrepUD↔G/U
-- norm-spelling reconciliation) and passes at 800000; `#count_heartbeats` under-
-- reports (377303) because its `maxHeartbeats 0` wrapper changes the heartbeat-
-- gated `whnf` path across this seam.  Not a transport-API case (per-position |Q| seam).
-- Re-measured after extracting the two bridge legs (port-classformations-l16-4): still
-- fails at 200000 (`whnf`) and at 400000 (`isDefEq`, at
-- `conv_lhs => rw [← tateδNegOne_seam hSEQ]`).
/-- **Coupled `Q → G/U` norm-δ bridge transport coherence.**  The norm-SES
connecting map `normSESδ` is natural with respect to the change-of-group bridge
from the honest `Q`-invariants short exact sequence `hSEQ : D.QShortExact` (over
`(G ⧸ V) ⧸ Q`) to the `G/U`-layer short exact sequence `D.shortExactU`: the
functor-image-domain kernel / cokernel bridges `restrictedNormKerBridge_a' D` /
`restrictedNormCokerBridge_a' D` intertwine `normSESδ hSEQ` with
`normSESδ D.shortExactU`.

δ-free (no `tateδ`); strictly smaller than the coupled residual of
`restrictedTateδ_deflationCore_negOne'`, which the machine-checked glue in
`RestrictedDeflationTateZeroCore.lean` reduces to exactly this square.  Proved by
transporting both `normSESδ` factors to the finite-layer `tateδ (-1)` (the seam
`tateδNegOne_seam`), reconciling the two `(G/V)/Q` presentations
(`restrictedTateδ_presReconcile'`), and moving to `G/U` via the change-of-group
transport `restrictedInfTransTateIso_δ_naturality`. -/
-- blueprint.tex cf:tate-les-lc(i) / profinite-cohom:deflation (i)
--   (norm-δ natural w.r.t. the Q → G/U change-of-group bridge, per-position)
theorem restrictedNormSESδ_bridgeTransport'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h)
    (hSEQ : D.QShortExact) :
    normSESδ hSEQ ≫ restrictedNormCokerBridge_a' D
      = restrictedNormKerBridge_a' D ≫ normSESδ D.shortExactU := by
  -- `tateδ`-level reconciliation of the two `(G/V)/Q` presentations (intertwiners
  -- the coefficient norm `restrictedInvCoeffNormLE`, i.e. the row `.τ₁`/`.τ₃`).
  have hpres := restrictedTateδ_presReconcile' D hSEQ (-1)
  -- Change-of-group `tateδ`-transport `(G/V)/Q → G/U`.
  have hinf := D.restrictedInfTransTateIso_δ_naturality (-1)
  -- The two conjugated bridge legs (cokernel `Ĥ⁰`, kernel `Ĥ⁻¹`).
  have hCBs := restrictedNormCokerBridge_a'_conj D
  have hKBs := restrictedNormKerBridge_a'_conj D
  -- Assemble: rewrite `normSESδ` factors to `tateδ (-1)` via the seam (via `conv`,
  -- keeping the motive local so the big `restrictedNorm*Bridge_a'` compositions are
  -- not re-elaborated), then conjugate through the two presentation companions and
  -- reconcile via `hpres`/`hinf`.
  conv_lhs => rw [← tateδNegOne_seam hSEQ]
  conv_rhs => rw [← tateδNegOne_seam D.shortExactU]
  rw [← cancel_epi (kernelBridgeNegOne
      (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
        (quotOfQuot V.toSubgroup U.toSubgroup))).X₃)).hom,
    ← cancel_mono (tateZeroCokernelIso
      (Rep.subrepresentation (Rep.quotientToInvariants A₁ U.toSubgroup) D.SU₁ D.hU₁)).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  -- Conjugate through the two presentation companions and reconcile via `hpres`/`hinf`
  -- (the port dropped `port-source`'s nested `respectTransparency false` here: not needed).
  simp only [hCBs, reassoc_of% hKBs, hinf]
  -- Remaining goal (`tateδ hSEQ ≫ F₀.map τ₁ ≫ inf₁` = `F(-1).map τ₃ ≫ tateδ_subrepUD ≫ inf₁`)
  -- is exactly the reassociated presentation reconciliation `hpres`; the residual
  -- `0` ↔ `-1 + 1` degree indices on `tateCohomologyFunctor`/`restrictedInfTransTateIso`
  -- are definitionally equal (dependent positions, not rewritable), closed by `exact`.
  have hpres2 := reassoc_of% hpres
  exact hpres2 _

end RestrictedNormSnakeδBridgeTransport'

end ClassFieldTheory
