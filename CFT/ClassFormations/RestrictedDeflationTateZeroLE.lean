/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- NOTE (task `…-3`): this module was previously `import`ing
-- `RestrictedDeflationTateZeroCore`, but it references NO declaration from that
-- module — it only supplies the *upstream* honest single-`N_Q` layer legs that the
-- core degree-`(-1)→0` δ-bridge consumes.  To let the assembly of
-- `restrictedTateδ_deflationCore_negOne'` (in `RestrictedDeflationTateZeroCore`)
-- consume these layer decompositions, the dependency is flipped: this module now
-- imports Core's own upstream dependencies directly, and Core imports THIS module.
import CFT.ClassFormations.RestrictedTatePresReconcile
import CFT.ClassFormations.RestrictedDeflationTransition
import CFT.ClassFormations.RestrictedTateDeltaZeroSeam
import CFT.ClassFormations.RestrictedDeflationZero

/-!
# Part 9: honest single-`N_Q` deg-`0` / deg-`(-1)` coefficient legs over `subrepUD`

This module supplies the *object-spelling* layer required by the core
degree-`(-1 → 0)` δ-naturality bridge
(`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-2-1-3-3-2`): the
degree-`0` / degree-`(-1)` companions of the negative-degree layer decomposition
`restrictedDeflationTateNeg_eq_layer` (`RestrictedDeflationNeg.lean`).

The negative-degree flexibility deflation `restrictedDeflationTateNeg`
(`i ≤ -2`) is *defined* as
`restrictedDeflationTateNegLayer ≫ (restrictedInfTransTateIso …).hom`, so its
layer decomposition is definitional.  By contrast the degree-`0` /
degree-`(-1)` deflations `restrictedTateZeroDeflation` /
`restrictedDeflationTateNegOne` are built *directly* over the pair `G/V → G/U`
via the coefficient norm transition `N_{U/V}` (on the invariants-cokernel and
norm-kernel presentations respectively), so their factorization through a
same-`(G/V)/Q` coefficient leg over `subrepUD` followed by the third-isomorphism
transport `restrictedInfTransTateIso` is a genuine coherence theorem, not `rfl`.

## Main definitions and results (this module — degree `-1`)

* `restrictedDeflationTateNegOneLE` — the honest single-`N_Q` degree-`(-1)` Tate
  change-of-group map
  `Θ⁻¹(subrep_V over G/V) ⟶ Θ⁻¹(subrepUD over (G/V)/Q)`, induced by the restricted
  degree-`0` norm-kernel coefficient map `restrictedCoeffNormLEKer` (leg `coeff₃`)
  in the modified-homology presentation `modifiedHomologyZeroIsoTateNegOne`.
* `restrictedCoeffNormKer_eq_compatibleNormKerMap_comp` — the norm-kernel
  identity `N_{U/V} = φ ∘ N_Q` (`φ = restrictedInfTransCoeffIso`, identity on
  underlying `A`-vectors), i.e. the honest single-`N_Q` factorization of the
  full-layer norm-kernel deflation coefficient through the leg over `subrepUD`.
  (Declared in `RestrictedDeflationTransition.lean`, where the port extracted the
  same statement from the H₀ bridge; `port-source` restated it here.)
* `restrictedDeflationTateNegOne_eq_layer` — **Deliverable B2**: the subrepUD-layer
  decomposition
  `restrictedDeflationTateNegOne = restrictedDeflationTateNegOneLE ≫
  (restrictedInfTransTateIso … (-1)).hom`.

The degree-`0` (position-1) companions
`restrictedTateZeroDeflationLE` / `restrictedTateZeroDeflation_eq_layer`
(Deliverables A1 / B1) are handled by the sibling child
`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-2-1-3-3-1-1`.

## Reuse

We reuse `restrictedCoeffNormLEKer` / `restrictedCoeffNormLEKer_augmentation_le`
(`RestrictedDeflationNeg.lean`), `restrictedDeflationTateNegOne` /
`restrictedCoeffNormKer` (`RestrictedDeflation.lean`), `restrictedInfTransTateIso`
/ `restrictedInfTransCoeffIso` (`RestrictedDeflationNeg.lean`), the norm-kernel
compatible-pair map `CFT.ProfiniteCohomology.compatibleNormKerMap` and its
conjugation `tateCohomologyIsoOfCompatiblePair_negOne_conj`
(`TateNegOneNaturality.lean`), and the deflation ↔ norm-transition bridge
`normEndo_quotOfQuot_coe` (`DeflationNormBridge.lean`).  The norm-kernel factoring
`restrictedCoeffNormKer_eq_compatibleNormKerMap_comp` mirrors the inline `hlin`
step of `restrictedDeflationTateNegOne_comp_modifiedHomologyZeroToHomologyZero`
(`RestrictedDeflationTransition.lean`).
-/

open CategoryTheory Representation CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.ClassFormations
-- Route P (p15-finite-refactor-8-4): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
/-- `Fintype` from `Finite`, as `port-source`'s file-level `attribute [local instance]
Fintype.ofFinite` did (the port standard forbids file-level attributes). Same idiom as
`RestrictedDeflationTransition.lean`. -/
private noncomputable local instance instFintypeOfFiniteRestrictedDeflationTateZeroLE (α : Type*)
    [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

section RestrictedDeflationTateNegOneLE

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup)) (SU : Submodule k
      (Rep.quotientToInvariants A U.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)

include hcompat in
/-- **Modified-homology (`Ĥ₀`) presentation of the honest single-`N_Q` degree-`0`
norm-kernel coefficient leg.**  The `Submodule.mapQ` induced by
`restrictedCoeffNormLEKer` on the norm-kernel / augmentation quotients
`Ĥ₀(G/V, S_V) = {}_{N_{G/V}}S_V / I_{G/V} S_V ⟶ Ĥ₀((G/V)/Q, S_U_down)`.  Factored
out as its own definition (with a clean `modifiedHomologyZero` codomain) so the
Tate-degree-`(-1)` companion `restrictedDeflationTateNegOneLE` composes without a
type ascription forcing a costly `isDefEq` `whnf` of the nested `subrepUD`
carrier (per `tasks/sources/ELABORATION.md` #26a). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (iii)
--   (restricted deg-0 norm-kernel coefficient leg, Ĥ₀ presentation)
noncomputable def restrictedDeflationModHomZeroLE :
    modifiedHomologyZero (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) ⟶
      modifiedHomologyZero (subrepUD h SU hU) :=
  ModuleCat.ofHom
    (Submodule.mapQ _ _ (restrictedCoeffNormLEKer h SV SU hV hU hcompat)
      (restrictedCoeffNormLEKer_augmentation_le h SV SU hV hU hcompat))

include hcompat in
/-- **Deliverable A2: the honest single-`N_Q` degree-`(-1)` coefficient leg over
`subrepUD`.**

  `Θ⁻¹(G/V, S_V) ⟶ Θ⁻¹((G/V)/Q, S_U_down)`,   `Q = U/V`.

Through the degree-`(-1)` modified-homology presentation
`Θ⁻¹(G/X, S_X) ≅ {}_{N_{G/X}}S_X / I_{G/X} S_X` (`modifiedHomologyZeroIsoTateNegOne`)
on both ends, it is the map induced by the restricted degree-`0` norm-kernel
coefficient map `restrictedCoeffNormLEKer` (the change-of-group / quotient-inflation
leg `coeff₃` folded into `subrepUD`, `N_Q` along `mk'(quotOfQuot V U)`), which
carries `{}_{N_{G/V}}S_V` into `{}_{N_{(G/V)/Q}}S_U_down`
(`restrictedCoeffNormLEKer_augmentation_le`).

This is the honest single-`N_Q` companion of the negative-degree
`restrictedDeflationTateNegLayer`: no `N_Q` double count — the change-of-group
kernel snake is *not* re-entered at `(subrep_V₃)^Q`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (iii)
--   (restricted deg-(-1) coefficient leg over subrepUD, honest single-N_Q)
noncomputable def restrictedDeflationTateNegOneLE :
    (tateCohomologyFunctor (-1)).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) ⟶
      (tateCohomologyFunctor (-1)).obj (subrepUD h SU hU) :=
  (modifiedHomologyZeroIsoTateNegOne
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).inv ≫
    restrictedDeflationModHomZeroLE h SV SU hV hU hcompat ≫
    (@modifiedHomologyZeroIsoTateNegOne k
      ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) _ _ _
      (subrepUD h SU hU)).hom

omit [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **The degree-`(-1)` third-isomorphism transport in the modified-homology presentation.**
`(mhz subrepUD).hom ≫ (restrictedInfTransTateIso … (-1)).hom` is the `Submodule.mapQ` of the
compatible-pair norm-kernel map followed by `(mhz subrep_U).hom`; obtained by right-cancelling
the `(mhz subrep_U)` iso in `tateCohomologyIsoOfCompatiblePair_negOne_conj`.  Extracted from
`restrictedDeflationTateNegOne_eq_layer`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (iii)
theorem modifiedHomologyZeroIsoTateNegOne_hom_comp_restrictedInfTransTateIso :
    (@modifiedHomologyZeroIsoTateNegOne k
        ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) _ _ _
        (subrepUD h SU hU)).hom
      ≫ (restrictedInfTransTateIso h SU hU (-1)).hom
    = ModuleCat.ofHom (Submodule.mapQ _ _
        (compatibleNormKerMap
          (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              (toSubgroup_le h)).symm
          (restrictedInfTransCoeffIso h SU hU))
        (compatibleNormKerMap_augmentation_le
          (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              (toSubgroup_le h)).symm
          (restrictedInfTransCoeffIso h SU hU)))
      ≫ (modifiedHomologyZeroIsoTateNegOne
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom := by
  have hc := tateCohomologyIsoOfCompatiblePair_negOne_conj
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup (toSubgroup_le h)).symm
    (restrictedInfTransCoeffIso h SU hU)
  rw [← Category.assoc] at hc
  exact (Iso.comp_inv_eq _).mp hc

include hcompat in
/-- **Deliverable B2: the subrepUD-layer decomposition of the degree-`(-1)`
deflation.**  The honest single-`N` degree-`(-1)` flexibility deflation
`Θ⁻¹(G/V, S_V) ⟶ Θ⁻¹(G/U, S_U)` factors through the same-`(G/V)/Q` coefficient
leg `restrictedDeflationTateNegOneLE` over `subrepUD` followed by the
third-isomorphism transport `restrictedInfTransTateIso` at Tate degree `-1`,
exactly as `restrictedDeflationTateNeg_eq_layer` does for `i ≤ -2`.

The proof works entirely in the modified-homology presentation: the transport
`restrictedInfTransTateIso … (-1)` conjugated by `modifiedHomologyZeroIsoTateNegOne`
is a `Submodule.mapQ` of `compatibleNormKerMap` (`tateCohomologyIsoOfCompatiblePair_negOne_conj`),
and the two `mapQ`s fuse via the honest single-`N_Q` norm-kernel factorization
`restrictedCoeffNormKer_eq_compatibleNormKerMap_comp` (`Submodule.mapQ_comp`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (iii)
--   (subrepUD-layer decomposition of the deg-(-1) deflation)
theorem restrictedDeflationTateNegOne_eq_layer :
    restrictedDeflationTateNegOne h SV SU hV hU hcompat
      = restrictedDeflationTateNegOneLE h SV SU hV hU hcompat
        ≫ (restrictedInfTransTateIso h SU hU (-1)).hom := by
  -- Fuse the two coefficient `mapQ`s via the honest single-`N_Q` norm-kernel
  -- factorization `restrictedCoeffNormKer = compatibleNormKerMap ∘ restrictedCoeffNormLEKer`
  -- (`Submodule.mapQ_comp`).  This mirrors the `hmapQeq` step of
  -- `restrictedDeflationTateNegOne_comp_modifiedHomologyZeroToHomologyZero`; the
  -- submodule spellings match by construction because both `ofHom (mapQ …)` factors
  -- here are read straight off the definitions we unfold.
  have hfuse : ModuleCat.ofHom (Submodule.mapQ _ _
        (restrictedCoeffNormKer h SV SU hV hU hcompat)
        (restrictedCoeffNormKer_augmentation_le h SV SU hV hU hcompat))
      = ModuleCat.ofHom (Submodule.mapQ _ _
          (restrictedCoeffNormLEKer h SV SU hV hU hcompat)
          (restrictedCoeffNormLEKer_augmentation_le h SV SU hV hU hcompat))
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (compatibleNormKerMap
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                (toSubgroup_le h)).symm
            (restrictedInfTransCoeffIso h SU hU))
          (compatibleNormKerMap_augmentation_le
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                (toSubgroup_le h)).symm
            (restrictedInfTransCoeffIso h SU hU))) := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp]
    rw [← Submodule.mapQ_comp]
    congr 1
    exact restrictedCoeffNormKer_eq_compatibleNormKerMap_comp h SV SU hV hU hcompat
  -- The conjugated Tate transport at degree `-1`.
  have hconj := modifiedHomologyZeroIsoTateNegOne_hom_comp_restrictedInfTransTateIso h SU hU
  -- Assemble: unfold both deflations to their conjugation forms, fuse the
  -- coefficient `mapQ`s, and replace the transport by the conjugated Tate map.
  rw [restrictedDeflationTateNegOne, restrictedDeflationTateNegOneLE,
    restrictedDeflationModHomZeroLE, hfuse]
  simp only [Category.assoc]
  rw [hconj]

end RestrictedDeflationTateNegOneLE

section RestrictedTateZeroDeflationLE

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep.{u} k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup)) (SU : Submodule k
      (Rep.quotientToInvariants A U.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)

omit [TotallyDisconnectedSpace G] in
include hcompat in
/-- **Equivariance of the honest single-`N_Q` degree-`0` coefficient leg**
`restrictedCoeffNormLEVal` along the quotient map `mk'(quotOfQuot V U)`
(`G/V → (G/V)/Q`): the composite `Coinvariants.mk ≥ restrictedCoeffNormLE` is a
change-of-group morphism, so it intertwines `subrep_V.ρ ḡ` with
`subrepUD.ρ (mk ḡ)`.  Extracted from the `key` step of
`restrictedCoeffNormLEVal_coinvariantsKer_le` (`RestrictedDeflationNeg.lean`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (ii)
--   (restricted deg-0 coefficient leg equivariant along mk' Q)
theorem restrictedCoeffNormLEVal_ρ (g : G)
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    restrictedCoeffNormLEVal h SV SU hV hU hcompat
        ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ
            (QuotientGroup.mk g) x)
      = (subrepUD h SU hU).ρ (QuotientGroup.mk (QuotientGroup.mk g))
          (restrictedCoeffNormLEVal h SV SU hV hU hcompat x) := by
  simp only [restrictedCoeffNormLEVal, LinearMap.coe_comp, Function.comp_apply]
  rw [show Coinvariants.mk _
          ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ
              (QuotientGroup.mk g) x)
        = ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV
            hV).quotientToCoinvariants
              (quotOfQuot V.toSubgroup U.toSubgroup)).ρ
            (QuotientGroup.mk (QuotientGroup.mk g)) (Coinvariants.mk _ x) from rfl]
  exact Rep.hom_comm_apply (restrictedCoeffNormLE h SV SU hV hU hcompat)
    (QuotientGroup.mk (QuotientGroup.mk g)) (Coinvariants.mk _ x)

include hcompat in
/-- **The honest single-`N_Q` degree-`0` invariants coefficient leg over
`subrepUD`** `(subrep_V)^{G/V} →ₗ (subrepUD)^{(G/V)/Q}`: the corestriction to the
invariants of the coefficient leg `restrictedCoeffNormLEVal` (`= N_Q` into the
`(G/V)/Q` picture).  Mirror of `restrictedInvariantsTransition`
(`RestrictedDeflationZero.lean`), but the leg over `subrepUD` (coefficient
`coeff₁` along `mk'(quotOfQuot V U)`) instead of the full-layer `N_{U/V}` over
`subrep_U`.  A `G/V`-invariant is carried by `N_Q` to a `(G/V)/Q`-invariant
(`restrictedCoeffNormLEVal_ρ` + `mk`-surjectivity). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (ii)
--   (restricted deg-0 invariants coefficient leg over subrepUD, honest single-N_Q)
noncomputable def restrictedInvariantsTransitionLE :
    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ.invariants →ₗ[k]
      (subrepUD h SU hU).ρ.invariants :=
  (restrictedCoeffNormLEVal h SV SU hV hU hcompat).restrict (fun x hx => by
    rw [Representation.mem_invariants] at hx ⊢
    intro g
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨g'', rfl⟩ := QuotientGroup.mk_surjective g'
    rw [← restrictedCoeffNormLEVal_ρ h SV SU hV hU hcompat g'' x, hx (QuotientGroup.mk g'')])

omit [TotallyDisconnectedSpace G] in
include hcompat in
/-- **Underlying value of the degree-`0` invariants coefficient leg.** -/
theorem restrictedInvariantsTransitionLE_coe
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ.invariants) :
    (restrictedInvariantsTransitionLE h SV SU hV hU hcompat x).1
      = restrictedCoeffNormLEVal h SV SU hV hU hcompat x.1 :=
  rfl

omit [TotallyDisconnectedSpace G] in
include hcompat in
-- BUMP: A.1 — flexibility / restricted-deflation `eqToHom` seams need the pre-v4.35 defeq check;
-- Mathlib's knob.
/-- **The honest single-`N_Q` factorization of the full-layer degree-`0`
invariants coefficient.**  The full-layer invariants norm transition
`restrictedInvariantsTransition` (`= N_{U/V}` corestricted, into `subrep_U` over
`G/U`) equals the composite of the honest single-`N_Q` leg
`restrictedInvariantsTransitionLE` (`= N_Q` into the `(G/V)/Q` picture) with the
third-isomorphism invariants map `compatibleInvariantsMap e φ`
(`φ = restrictedInfTransCoeffIso`, the identity on underlying `A`-vectors).  Both
sides send an invariant `c` to `layerNormTransition h c` on underlying `A`-vectors
(`normEndo_quotOfQuot_coe`).  Degree-`0` mirror of the norm-kernel factorization
`restrictedCoeffNormKer_eq_compatibleNormKerMap_comp`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (ii)
--   (honest single-N_Q invariants factorization N_{U/V} = φ ∘ N_Q)
theorem restrictedInvariantsTransition_eq_compatibleInvariantsMap_comp :
    restrictedInvariantsTransition h SV SU hV hU hcompat
      = (compatibleInvariantsMap
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                (toSubgroup_le h)).symm
            (restrictedInfTransCoeffIso h SU hU)).comp
          (restrictedInvariantsTransitionLE h SV SU hV hU hcompat) := by
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  rw [LinearMap.comp_apply, restrictedInvariantsTransition_coe, compatibleInvariantsMap_coe]
  apply Subtype.ext
  rw [restrictedNormTransition_coe]
  rw [show ((restrictedInfTransCoeffIso h SU hU).hom.hom
          (restrictedInvariantsTransitionLE h SV SU hV hU hcompat c :
            (subrepUD h SU hU).V) : ↑SU)
        = restrictedInfTransCoeffLinearEquiv h SU
            (restrictedInvariantsTransitionLE h SV SU hV hU hcompat c :
              (subrepUD h SU hU).V) from rfl]
  apply Subtype.ext
  rw [restrictedInfTransCoeffLinearEquiv_coe]
  have hitc : ∀ y : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)).V,
      ((infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup (toSubgroup_le h) y
          : (Rep.quotientToInvariants A U.toSubgroup).V) : A)
        = ((y : (Rep.quotientToInvariants A V.toSubgroup).V) : A) := fun _ => rfl
  rw [hitc, restrictedInvariantsTransitionLE_coe, restrictedCoeffNormLEVal_coe]
  exact (normEndo_quotOfQuot_coe h _).symm

omit [TotallyDisconnectedSpace G] in
include hcompat in
/-- **Well-definedness of the honest single-`N_Q` degree-`0` leg on the
invariants/norm-cokernel quotients.**  The invariants leg
`restrictedInvariantsTransitionLE` (`= N_Q` into the `(G/V)/Q` picture) carries the
norm submodule `N_{G/V}(S_V)` into `N_{(G/V)/Q}(S_U_down)`, so it descends to the
degree-`0` Tate quotients `Ĥ⁰(subrep_V) → Ĥ⁰(subrepUD)`.

Proved by *reflection through the third-isomorphism invariants iso*: the
full-layer transition `restrictedInvariantsTransition` factors as
`compatibleInvariantsMap e φ ∘ restrictedInvariantsTransitionLE`
(`restrictedInvariantsTransition_eq_compatibleInvariantsMap_comp`) with `φ` an
iso, and it already preserves the norm submodule
(`restrictedNormSubmodule_le_comap`); since `compatibleInvariantsMap e φ` is a
norm-submodule-*reflecting* iso (`compatible_hom_norm`), the leg alone preserves
the norm submodule. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (ii)
--   (restricted deg-0 leg mapQ well-definedness over subrepUD, honest single-N_Q)
theorem restrictedNormSubmodule_le_comapLE :
    CFT.ProfiniteCohomology.normSubmodule
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
      ≤ (@CFT.ProfiniteCohomology.normSubmodule k
            ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) _ _ _
            (subrepUD h SU hU)).comap
          (restrictedInvariantsTransitionLE h SV SU hV hU hcompat) := by
  -- Reflection route: the full-layer transition factors as `compat ∘ leg`
  -- (`restrictedInvariantsTransition_eq_compatibleInvariantsMap_comp`) with
  -- `compat = compatibleInvariantsMap e φ` an iso, and the full-layer transition
  -- carries the norm submodule (`restrictedNormSubmodule_le_comap`).  Since
  -- `compat` *reflects* the norm submodule
  -- (`compatibleInvariantsMap_comap_norm_le`, phrased abstractly over the
  -- transported rep so no `tateNormToInvariants (subrepUD …)` unfolding happens on
  -- the nested `(G/V)/Q` carrier), the leg alone carries `N_{G/V}(S_V)` into
  -- `N_{(G/V)/Q}(S_U_down)`.
  intro z hz
  rw [Submodule.mem_comap]
  have hz2 := restrictedNormSubmodule_le_comap h SV SU hV hU hcompat hz
  rw [Submodule.mem_comap, restrictedInvariantsTransition_eq_compatibleInvariantsMap_comp
      h SV SU hV hU hcompat, LinearMap.comp_apply] at hz2
  exact CFT.ProfiniteCohomology.compatibleInvariantsMap_comap_norm_le
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup (toSubgroup_le h)).symm
    (restrictedInfTransCoeffIso h SU hU) (Submodule.mem_comap.2 hz2)

include hcompat in
/-- **The honest single-`N_Q` degree-`0` sub-transition on the norm-cokernel
quotients** `(subrep_V)^{G/V}/N_{G/V} ⟶ (subrepUD)^{(G/V)/Q}/N_{(G/V)/Q}`: the
`Submodule.mapQ` of the invariants leg `restrictedInvariantsTransitionLE`.  The
leg over `subrepUD` companion of `restrictedTateZeroSubTransition`
(`RestrictedDeflationZero.lean`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (ii)
--   (restricted deg-0 sub-transition over subrepUD)
noncomputable def restrictedTateZeroSubTransitionLE :
    ModuleCat.of k ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV
        hV).ρ.invariants ⧸
        CFT.ProfiniteCohomology.normSubmodule
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)) ⟶
      ModuleCat.of k ((subrepUD h SU hU).ρ.invariants ⧸
        @CFT.ProfiniteCohomology.normSubmodule k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) _ _ _
          (subrepUD h SU hU)) :=
  ModuleCat.ofHom <| Submodule.mapQ _ _
    (restrictedInvariantsTransitionLE h SV SU hV hU hcompat)
    (restrictedNormSubmodule_le_comapLE h SV SU hV hU hcompat)

include hcompat in
/-- **Deliverable A1: the honest single-`N_Q` degree-`0` coefficient leg over
`subrepUD`.**

  `Ĥ⁰(G/V, S_V) ⟶ Ĥ⁰((G/V)/Q, S_U_down)`,   `Q = U/V`.

In the invariants/norm-cokernel presentation
`Ĥ⁰(G/X, S_X) ≅ (S_X)^{G/X}/N_{G/X}(S_X)` (`tateCohomologyZeroIso`) on both ends,
it is the map induced by the restricted degree-`0` invariants coefficient leg
`restrictedInvariantsTransitionLE` (the change-of-group / quotient-inflation leg
`coeff₁`, `N_Q` along `mk'(quotOfQuot V U)`).  Degree-`0` companion of the
degree-`(-1)` `restrictedDeflationTateNegOneLE`, and mirror of the full-layer
`restrictedTateZeroDeflation` (`RestrictedDeflationZero.lean`) but over `subrepUD`
(honest single-`N_Q`, no `N_Q` double count). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (ii)
--   (restricted deg-0 coefficient leg over subrepUD, honest single-N_Q)
noncomputable def restrictedTateZeroDeflationLE :
    tateCohomology
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) 0 ⟶
      (tateCohomologyFunctor 0).obj (subrepUD h SU hU) :=
  (CFT.ProfiniteCohomology.tateCohomologyZeroIso
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom
    ≫ restrictedTateZeroSubTransitionLE h SV SU hV hU hcompat
    ≫ (@CFT.ProfiniteCohomology.tateCohomologyZeroIso k
        ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) _ _ _
        (subrepUD h SU hU)).inv

omit [TotallyDisconnectedSpace G] in
include hcompat in
/-- **Degree-`0` `tateZeroπ` bridge for the leg.**  The canonical surjection
`tateZeroπ` intertwines `restrictedTateZeroDeflationLE` with the invariants leg
`restrictedInvariantsTransitionLE`.  Leg-over-`subrepUD` companion of
`tateZeroπ_comp_restrictedTateZeroDeflation`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (ii)
theorem tateZeroπ_comp_restrictedTateZeroDeflationLE :
    CFT.ProfiniteCohomology.tateZeroπ (Rep.subrepresentation (Rep.quotientToInvariants A
        V.toSubgroup) SV hV)
        ≫ restrictedTateZeroDeflationLE h SV SU hV hU hcompat
      = ModuleCat.ofHom (restrictedInvariantsTransitionLE h SV SU hV hU hcompat)
        ≫ @CFT.ProfiniteCohomology.tateZeroπ k
            ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) _ _ _
            (subrepUD h SU hU) := by
  rw [restrictedTateZeroDeflationLE, ← Category.assoc]
  rw [CFT.ProfiniteCohomology.tateZeroπ_comp_tateCohomologyZeroIso_hom
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)]
  rw [CFT.ProfiniteCohomology.tateZeroπ, restrictedTateZeroSubTransitionLE]
  have key : ModuleCat.ofHom (Submodule.mkQ
          (CFT.ProfiniteCohomology.normSubmodule
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)))
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _
            (restrictedInvariantsTransitionLE h SV SU hV hU hcompat)
            (restrictedNormSubmodule_le_comapLE h SV SU hV hU hcompat))
      = ModuleCat.ofHom (restrictedInvariantsTransitionLE h SV SU hV hU hcompat)
        ≫ ModuleCat.ofHom (Submodule.mkQ
            (@CFT.ProfiniteCohomology.normSubmodule k
              ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) _ _ _
              (subrepUD h SU hU))) := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
  rw [← Category.assoc, key, Category.assoc]

omit [TotallyDisconnectedSpace G] [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **The degree-`0` third-isomorphism transport on `tateZeroπ`.**  The canonical surjection
`tateZeroπ : S_U_down^{(G/V)/Q} ↠ Ĥ⁰((G/V)/Q, subrepUD)` followed by
`restrictedInfTransTateIso … 0` is the compatible-pair invariants map followed by
`tateZeroπ (subrep_U)` (from `tateCohomologyIsoOfCompatiblePair_zero_conj`).  Extracted from
`restrictedTateZeroDeflation_eq_layer`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (ii)
theorem tateZeroπ_comp_restrictedInfTransTateIso_zero :
    @CFT.ProfiniteCohomology.tateZeroπ k
        ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) _ _ _
        (subrepUD h SU hU)
        ≫ (restrictedInfTransTateIso h SU hU 0).hom
      = ModuleCat.ofHom (compatibleInvariantsMap
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                (toSubgroup_le h)).symm
            (restrictedInfTransCoeffIso h SU hU))
        ≫ CFT.ProfiniteCohomology.tateZeroπ
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) := by
  have hconj := tateCohomologyIsoOfCompatiblePair_zero_conj
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup (toSubgroup_le h)).symm
    (restrictedInfTransCoeffIso h SU hU)
  have hdef : (restrictedInfTransTateIso h SU hU 0).hom
      = (CFT.Foundations.tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              (toSubgroup_le h)).symm
          (restrictedInfTransCoeffIso h SU hU) 0).hom := rfl
  have hconj' : (restrictedInfTransTateIso h SU hU 0).hom
        ≫ (CFT.ProfiniteCohomology.tateCohomologyZeroIso
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom
      = (@CFT.ProfiniteCohomology.tateCohomologyZeroIso k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) _ _ _
          (subrepUD h SU hU)).hom
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _
            (compatibleInvariantsMap
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                  (toSubgroup_le h)).symm
              (restrictedInfTransCoeffIso h SU hU))
            (compatibleInvariantsMap_norm_le
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                  (toSubgroup_le h)).symm
              (restrictedInfTransCoeffIso h SU hU))) := by
    rw [hdef, ← hconj, Iso.hom_inv_id_assoc]
  rw [← cancel_mono (CFT.ProfiniteCohomology.tateCohomologyZeroIso
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom]
  rw [Category.assoc, hconj', Category.assoc]
  rw [CFT.ProfiniteCohomology.tateZeroπ_comp_tateCohomologyZeroIso_hom
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)]
  rw [← Category.assoc,
    (@CFT.ProfiniteCohomology.tateZeroπ_comp_tateCohomologyZeroIso_hom k
      ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) _ _ _
      (subrepUD h SU hU))]
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom]
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]

omit [TotallyDisconnectedSpace G] in
include hcompat in
/-- **Deliverable B1: the subrepUD-layer decomposition of the degree-`0`
deflation.**  The honest single-`N` degree-`0` flexibility deflation
`Ĥ⁰(G/V, S_V) ⟶ Ĥ⁰(G/U, S_U)` factors through the same-`(G/V)/Q` coefficient leg
`restrictedTateZeroDeflationLE` over `subrepUD` followed by the third-isomorphism
transport `restrictedInfTransTateIso` at Tate degree `0`, exactly as
`restrictedDeflationTateNeg_eq_layer` does for `i ≤ -2` and
`restrictedDeflationTateNegOne_eq_layer` (Deliverable B2) does at degree `-1`.

Proved at the `tateZeroπ`-surjection level: cancel the epi `tateZeroπ (subrep_V)`,
then reduce both sides to the invariants factorization
`restrictedInvariantsTransition = compatibleInvariantsMap e φ ∘ restrictedInvariantsTransitionLE`
(`restrictedInvariantsTransition_eq_compatibleInvariantsMap_comp`), moving the
transport past `tateZeroπ` via the degree-`0` conjugation
`tateCohomologyIsoOfCompatiblePair_zero_conj`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (ii)
--   (subrepUD-layer decomposition of the deg-0 deflation, position 1)
theorem restrictedTateZeroDeflation_eq_layer :
    restrictedTateZeroDeflation h SV SU hV hU hcompat
      = restrictedTateZeroDeflationLE h SV SU hV hU hcompat
        ≫ (restrictedInfTransTateIso h SU hU 0).hom := by
  -- Transport at the `tateZeroπ` level: `tateZeroπ UD ≫ transport = ofHom compat ≫ tateZeroπ U`.
  have hTrans := tateZeroπ_comp_restrictedInfTransTateIso_zero h SU hU
  have hepi : Epi (CFT.ProfiniteCohomology.tateZeroπ
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)) :=
    (ModuleCat.epi_iff_surjective _).2 (CFT.ProfiniteCohomology.tateZeroπ_surjective _)
  rw [← cancel_epi (CFT.ProfiniteCohomology.tateZeroπ
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV))]
  rw [tateZeroπ_comp_restrictedTateZeroDeflation]
  rw [← Category.assoc, tateZeroπ_comp_restrictedTateZeroDeflationLE, Category.assoc, hTrans,
    ← Category.assoc, ← ModuleCat.ofHom_comp]
  rw [restrictedInvariantsTransition_eq_compatibleInvariantsMap_comp]

end RestrictedTateZeroDeflationLE

/-! ### `D`-parametrized re-exports for `CompatibleRestrictedSES'`

Thin specializations of the generic single-position degree-`0`/degree-`(-1)`
`subrepUD` coefficient legs (`restrictedTateZeroDeflationLE` /
`restrictedDeflationTateNegOneLE`) and their subrepUD-layer decompositions
(Deliverables B1/B2) to the per-position data carried by a
`CompatibleRestrictedSES'` datum `D`.  These are the object spellings the core
δ-naturality bridge
`CompatibleRestrictedSES'.restrictedTateδ_deflationCore_negTwo`'s degree-`(-1→0)`
analogue consumes: the deg-`0` leg over `D.SV₁/D.SU₁` (position 1) and the
deg-`(-1)` leg over `D.SV₃/D.SU₃` (position 3).  Each is a literal delegation to
the generic result specialized with `D`'s `SVⱼ`/`SUⱼ`/`hVⱼ`/`hUⱼ` and its
layer-compat hypothesis — NOT a re-proof.  Placed here (not in
`RestrictedDeflationTransition.lean`, which cannot import the generic legs without
an import cycle) because this module imports both the generic legs and
`CompatibleRestrictedSES'`. -/
section CompatibleRestrictedSESPrimeLegs

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]

namespace CompatibleRestrictedSES'

/-- **Deliverable A1, `D`-parametrized.**  The honest single-`N_Q` degree-`0`
position-1 coefficient leg over `subrepUD`, specialized to `D`'s position-1 data
`D.SV₁/D.SU₁` over ambient rep `A₁`.  Delegates to the generic
`CFT.ClassFormations.restrictedTateZeroDeflationLE`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (ii)
--   (restricted deg-0 position-1 coefficient leg over subrepUD, D-parametrized)
noncomputable def restrictedTateZeroDeflationLE
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    tateCohomology
        (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁) 0 ⟶
      (tateCohomologyFunctor 0).obj (subrepUD h D.SU₁ D.hU₁) :=
  CFT.ClassFormations.restrictedTateZeroDeflationLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁

/-- **Deliverable A2, `D`-parametrized.**  The honest single-`N_Q` degree-`(-1)`
position-3 coefficient leg over `subrepUD`, specialized to `D`'s position-3 data
`D.SV₃/D.SU₃` over ambient rep `A₃`.  Delegates to the generic
`CFT.ClassFormations.restrictedDeflationTateNegOneLE`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (iii)
--   (restricted deg-(-1) position-3 coefficient leg over subrepUD, D-parametrized)
noncomputable def restrictedDeflationTateNegOneLE
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    (tateCohomologyFunctor (-1)).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃) ⟶
      (tateCohomologyFunctor (-1)).obj (subrepUD h D.SU₃ D.hU₃) :=
  CFT.ClassFormations.restrictedDeflationTateNegOneLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃

omit [TotallyDisconnectedSpace G] in
/-- **Deliverable B1, `D`-parametrized.**  Subrepresentation-layer decomposition of
the degree-`0` position-1 deflation for `D`: the full-layer
`restrictedTateZeroDeflation` factors through `D.restrictedTateZeroDeflationLE`
followed by the third-isomorphism transport `restrictedInfTransTateIso` at Tate
degree `0`.  Thin specialization of the generic
`CFT.ClassFormations.restrictedTateZeroDeflation_eq_layer`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (ii)
--   (subrepUD-layer decomposition of the deg-0 deflation, position 1, D-parametrized)
theorem restrictedTateZeroDeflation_eq_layer
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    restrictedTateZeroDeflation h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁
      = D.restrictedTateZeroDeflationLE
        ≫ (restrictedInfTransTateIso h D.SU₁ D.hU₁ 0).hom :=
  CFT.ClassFormations.restrictedTateZeroDeflation_eq_layer h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁

omit [TotallyDisconnectedSpace G] in
/-- **Deliverable B2, `D`-parametrized.**  Subrepresentation-layer decomposition of
the degree-`(-1)` position-3 deflation for `D`: the full-layer
`restrictedDeflationTateNegOne` factors through `D.restrictedDeflationTateNegOneLE`
followed by the third-isomorphism transport `restrictedInfTransTateIso` at Tate
degree `-1`.  Thin specialization of the generic
`CFT.ClassFormations.restrictedDeflationTateNegOne_eq_layer`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (iii)
--   (subrepUD-layer decomposition of the deg-(-1) deflation, position 3, D-parametrized)
theorem restrictedDeflationTateNegOne_eq_layer
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    restrictedDeflationTateNegOne h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃
      = D.restrictedDeflationTateNegOneLE
        ≫ (restrictedInfTransTateIso h D.SU₃ D.hU₃ (-1)).hom :=
  CFT.ClassFormations.restrictedDeflationTateNegOne_eq_layer h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃

end CompatibleRestrictedSES'

end CompatibleRestrictedSESPrimeLegs

end CFT.ClassFormations
