/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflationTateZeroLE

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedNormSnakeDeflation

public import CFT.RepresentationTheory.Homological.ContCohomology.NormSnakeInputHomNegOne


/-!
# Honest single-`N_Q` degree-`(-1)` (Ĥ⁻¹) kernel leg of `normSESδ`

**REFUTATION-DRIVEN RESPEC** (task
`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-2-1-3-4-3-2-2`): the
deg-`0` (`Ĥ⁰`) cokernel leg `cokLegLE`, the presentation-level naturality
`normSESδ_naturality_LE`, and the representative lemma `cokernelπ_comp_cokLegLE`
**have been DELETED**.  They were stated on the refuted `N_Q`/`subrepUD`-layer
deg-0 cokernel leg, which is off by exactly `|Q|` at the Tate `-1 → 0` norm
boundary (verified refutation in task `…-3-4-3-1-3`).  Their honest,
blueprint-faithful replacements already exist and are proven sorry-free on `main`:
the honest deg-0 boundary δ-naturality is
`ClassFieldTheory.restrictedNormSnakeδ_naturality_QLegTransport'`
(`RestrictedNormSnakeDeflation'.lean`), and the honest identity-inclusion
deg-0 cokernel leg (landing at `G/U`, per `profinite-cohom:deflation` (ii)) is
`ClassFieldTheory.restrictedNormCokerLegTransport'` (same file).

What remains in this module is the honest degree-`(-1)` (`Ĥ⁻¹`) kernel leg
`kerLegLE` and its representative characterisation `kerLegLE_comp_kernel_ι`, which
are correct as-is (honest `N_Q` on norm kernels).  The historical narrative below
about the deg-0 cokernel leg is retained only for provenance.

---

This module states the **honest single-`N_Q` change-of-group naturality of the
norm-SES connecting map `ContinuousCohomology.normSESδ`** at the
`Submodule.mapQ` / presentation level, for the honest coefficient family
`coeff₁/coeff₃` of the morphism of short exact sequences
`D.shortExactV → D.subrepUDShortComplex` of a
`ClassFieldTheory.CompatibleRestrictedSES'` `D`, over the two groups `G/V` and
`(G/V)/Q` (`Q = U/V = quotOfQuot V U`).

It is the `-1 → 0` norm-boundary analogue of `groupHomology_map_δ_naturality`
consumed by the honest LE-core Tate-`δ` bridge
`restrictedTateδ_deflationCoreLE_negOne'`
(`CFT/ClassFormations/RestrictedDeflationTateZeroCore.lean`, task `…-3-4-3`).

## The two legs are the HONEST single-`N_Q` legs (NOT the |Q|-obstructed square)

The connecting map `normSESδ` goes `kernel N_{X₃} ⟶ cokernel N_{X₁}`.  The two
vertical legs here are:

* **cokernel side** (`cokLegLE`): the map `cokernel N_{subrep_V₁} ⟶
  cokernel N_{subrepUD₁}` obtained by conjugating the honest degree-`0`
  invariants leg `D.restrictedTateZeroDeflationLE` (`= Submodule.mapQ` of the
  honest `N_Q`-on-invariants map `restrictedInvariantsTransitionLE`) across the
  cokernel presentation `tateZeroCokernelIso` (`cokernel N ≅ Ĥ⁰`).

* **kernel side** (`kerLegLE`): the map `kernel N_{subrep_V₃} ⟶
  kernel N_{subrepUD₃}` obtained by conjugating the honest degree-`(-1)`
  norm-kernel leg `D.restrictedDeflationTateNegOneLE` (`= Submodule.mapQ` of the
  honest `N_Q`-on-norm-kernel map `restrictedCoeffNormLEKer`, equivalently
  `restrictedH0CoeffNormNormKer`) across the kernel presentation
  `kernelBridgeNegOne` (`Ĥ⁻¹ ≅ kernel N`).

**Crucially this is NOT the categorical `cokernel.map`/`kernel.map` of an
objectwise tying square.**  The objectwise square with verticals
`restrictedH0CoeffNorm` (coinvariants) and `restrictedInvariantsTransitionLE`
(invariants) is `|Q| = [U:V]`-obstructed and rigorously refuted (see the header of
`CFT/ClassFormations/RestrictedNormSnakeDeflation.lean`, "the |Q| obstruction —
DO NOT RE-ATTEMPT", and the completed refutation task `…-3-negoneleg-refactor`):
on `⟦x⟧`, `N_Q(N_{G/V} x) = |Q|·N_{G/V} x` while `N_{(G/V)/Q}(N_Q x) = N_{G/V} x`.
The honest naturality nonetheless holds because the connecting map *crosses the
norm* — it is the ordinary `δ`-naturality of the coefficient morphism of short
exact sequences `D.shortExactV → D.subrepUDShortComplex`, whose honest vertical
legs `cokLegLE`/`kerLegLE` are the `Submodule.mapQ` presentations directly (they
descend because `restrictedInvariantsTransitionLE` / `restrictedCoeffNormLEKer`
preserve the norm submodule / norm kernel, `restrictedNormSubmodule_le_comapLE` /
`restrictedH0CoeffNorm_mapsTo_normKer`), NOT the `cokernel.map`/`kernel.map` of
the non-commuting square.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Representation
open ContinuousCohomology TateCohomology

namespace ClassFieldTheory

/-- `Fintype` from `Finite`, module-local: Mathlib's Tate API binds `[Fintype _]`, while this
module binds `[Finite _]` (`port-source`'s signatures; replaces its file-level
`attribute [local instance] Fintype.ofFinite`, PORT_STANDARD.md rule 1). -/
noncomputable local instance instFintypeOfFiniteRestrictedNormSESDeltaNaturalityLE
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)

-- REFUTATION-DRIVEN RESPEC (task
-- `class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-2-1-3-4-3-2-2`): the
-- former deg-0 (`Ĥ⁰`) cokernel leg `cokLegLE` (= `restrictedTateZeroDeflationLE`,
-- `N_Q` on invariants, landing in the `subrepUD` layer over `(G/V)/Q`) has been
-- DELETED together with the `normSESδ_naturality_LE` square it fed and the
-- representative lemma `cokernelπ_comp_cokLegLE`.  That leg is OFF BY EXACTLY `|Q|`
-- at the Tate `-1 → 0` norm boundary (verified refutation in task `…-3-4-3-1-3`).
-- The blueprint deg-`0` deflation is the IDENTITY inclusion on invariants
-- (`profinite-cohom:deflation` (ii)), and the DEFS finding of task `…-3-4-3-2-1`
-- established that the honest identity-inclusion deg-0 boundary leg CANNOT live at
-- the `subrepUD`/`(G/V)/Q` layer (its well-definedness needs the obstructed
-- containment `(S_V₁)^{G/V} ⊆ S_U₁`, off by exactly `|Q|`); it lands at `G/U`
-- instead and ALREADY EXISTS, proven sorry-free, as
-- `ClassFieldTheory.restrictedNormCokerLegTransport'`
-- (`RestrictedNormSnakeDeflation'.lean`).  The honest deg-0 boundary
-- δ-naturality is likewise already proven as
-- `ClassFieldTheory.restrictedNormSnakeδ_naturality_QLegTransport'` (same file,
-- uses `hSEQ : D.QShortExact`), so no restated `subrepUD`-layer square is
-- reintroduced here (reuse before redefining; single corrected statement).  Only
-- the honest degree-`(-1)` (`Ĥ⁻¹`) kernel leg `kerLegLE` (correct as-is) is kept.

/-- **The honest single-`N_Q` degree-`(-1)` (Ĥ⁻¹) kernel leg**, read on the
categorical kernels of the tying norm at position 3: the honest
`restrictedDeflationTateNegOneLE` conjugated by the kernel presentation
`kernelBridgeNegOne`.  See the module header — this is the honest `N_Q`
norm-kernel leg (`= restrictedH0CoeffNormNormKer`), NOT the `kernel.map` of the
`|Q|`-obstructed objectwise square. -/
noncomputable def kerLegLE
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    kernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃))
      ⟶ kernel (normCoinvariantsToInvariants.{u, u} (subrepUD h D.SU₃ D.hU₃)) :=
  (kernelBridgeNegOne
      (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃)).inv
    ≫ D.restrictedDeflationTateNegOneLE
    ≫ (kernelBridgeNegOne.{u} (A := subrepUD h D.SU₃ D.hU₃)).hom

section ModHomHandle

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- **Computational handle** (the Deflation-private `modHomIso_tateNegOneToH0_H0Iso_mk`,
re-stated locally; cf. the public companion in `RestrictedNormSnakeDeflationKerMap.lean`).
On the concrete modified-homology quotient,
`modifiedHomologyZeroIsoTateNegOne ≫ tateNegOneToH0 ≫ (H₀ ≅ A_G)` sends the class `[c]` of a
norm-kernel element `c ∈ {}_{N_G}A` to its coinvariants class `[c] ∈ A_G`.  Discharged by the
public `ContinuousCohomology.H0Iso_tateNegOneToH0_modHomIso_mk`. -/
-- blueprint.tex profinite-cohom:homology-duality (Ĥ₀ ↪ H₀; tying map on a norm-kernel class)
private lemma modHomIso_tateNegOneToH0_H0Iso_mk''
    (A : Rep k G) (c : ContinuousCohomology.normKer A) :
    (groupHomology.H0Iso A).hom.hom
        ((tateNegOneToH0 A).hom
          ((modifiedHomologyZeroIsoTateNegOne A).hom.hom
            (Submodule.Quotient.mk c)))
      = ((Rep.coinvariantsMk k G).app A).hom (c : A.V) :=
  ContinuousCohomology.H0Iso_tateNegOneToH0_modHomIso_mk A c

end ModHomHandle

omit [TotallyDisconnectedSpace G] in
/-- **Element/representative `_apply` characterisation of the honest single-`N_Q`
degree-`(-1)` kernel leg `kerLegLE`.**  Read through the categorical kernel
inclusion `kernel.ι`, `kerLegLE h D` descends to the honest `N_Q`-on-norm-kernel
coefficient leg on coinvariants classes: composing with the kernel inclusion into
`(subrepUD)_{(G/V)/Q}` equals the kernel inclusion into `(subrep_V₃)_{G/V}`
followed by the honest coinvariants coefficient-norm leg `restrictedH0CoeffNorm`
(the `Ĥ₀`-side leg whose norm-kernel restriction is `restrictedH0CoeffNormNormKer`).

There is NO `|Q|` factor: on `⟦x⟧` the leg is `⟦N_Q x⟧`, not `⟦N_{G/V} x⟧`.  This
is the kernel-side (`Ĥ⁻¹`) leg of the honest naturality square, expressed via the
kernel inclusion and independent of the snake connecting map `normSESδ`; it is the
restricted analogue of the `deflationTateNegOne_kernelMap` bridge but stated on
the honest coinvariants leg (the objectwise `kernel.map` square is `|Q|`-obstructed
— see the module header). -/
-- blueprint.tex cf:tate-les-lc / profinite-cohom:deflation (iii)
--   (honest single-N_Q deg-(-1) kernel leg on a norm-kernel representative, δ-free)
theorem kerLegLE_comp_kernel_ι
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    kerLegLE h D
        ≫ kernel.ι (normCoinvariantsToInvariants.{u, u} (subrepUD h D.SU₃ D.hU₃))
      = kernel.ι (normCoinvariantsToInvariants.{u, u}
          (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃))
        ≫ restrictedH0CoeffNorm h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ := by
  set P := Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃
  set Q := subrepUD h D.SU₃ D.hU₃
  -- Unfold the leg and chase `kernelBridgeNegOne_hom_ι` on the codomain side.
  rw [kerLegLE, CompatibleRestrictedSES'.restrictedDeflationTateNegOneLE,
    restrictedDeflationTateNegOneLE]
  simp only [Category.assoc]
  rw [kernelBridgeNegOne_hom_ι Q]
  -- Cancel the leading kernel-bridge iso on the source side (epi).
  refine (cancel_epi (kernelBridgeNegOne P).hom).1 ?_
  rw [kernelBridgeNegOne_hom_ι_assoc P, Iso.hom_inv_id_assoc]
  -- Cancel the modified-homology presentation iso (epi) and go to generators.
  refine (cancel_epi (modifiedHomologyZeroIsoTateNegOne P).hom).1 ?_
  rw [Iso.hom_inv_id_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  refine Submodule.Quotient.induction_on _ w fun c => ?_
  -- LHS: `restrictedDeflationModHomZeroLE [c] = [restrictedCoeffNormLEKer c]`, then the
  -- modified-homology handle sends it to `⟦(restrictedCoeffNormLEKer c).val⟧` in `Q_{…}`.
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [restrictedDeflationModHomZeroLE, ModuleCat.hom_ofHom, Submodule.mapQ_apply]
  rw [modHomIso_tateNegOneToH0_H0Iso_mk'' Q
      (restrictedCoeffNormLEKer h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ c),
    modHomIso_tateNegOneToH0_H0Iso_mk'' P c]
  -- Both sides are `Coinvariants.mk` of the restricted coefficient norm on `c.val`.
  rw [Rep.coinvariantsMk_app_hom, Rep.coinvariantsMk_app_hom, restrictedH0CoeffNorm_apply_mk,
    restrictedCoeffNormLEKer_coe, restrictedCoeffNormLEVal, LinearMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply]

-- REFUTATION-DRIVEN RESPEC (task
-- `class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-2-1-3-4-3-2-2`): the
-- deg-0 (`Ĥ⁰`) presentation-level naturality `normSESδ_naturality_LE` and the
-- representative lemma `cokernelπ_comp_cokLegLE` have been DELETED.  Both were
-- stated on the refuted `N_Q`/`subrepUD`-layer deg-0 cokernel leg `cokLegLE`
-- (off by exactly `|Q|` at the Tate `-1 → 0` norm boundary; verified refutation in
-- task `…-3-4-3-1-3`).  Their honest, blueprint-faithful replacements already
-- exist and are proven sorry-free on `main` (reuse before redefining; single
-- corrected statement):
--   * the honest deg-0 boundary δ-naturality is
--     `ClassFieldTheory.restrictedNormSnakeδ_naturality_QLegTransport'`
--     (`RestrictedNormSnakeDeflation'.lean`, uses `hSEQ : D.QShortExact`), whose
--     deg-0 leg is the honest identity-inclusion cokernel transport
--     `restrictedNormCokerLegTransport'` landing at `G/U` (NOT `N_Q` at `(G/V)/Q`);
--   * the honest cokernel-leg representative content is
--     `restrictedTateZeroDeflation_eq_cokernelLegTransport'`
--     (`RestrictedDeflationTateZeroCore.lean`), which identifies the honest
--     `restrictedTateZeroDeflation` with the identity-inclusion cokernel transport.
-- The honest degree-`(-1)` (`Ĥ⁻¹`) kernel leg `kerLegLE` / `kerLegLE_comp_kernel_ι`
-- above is correct and retained.

end ClassFieldTheory
