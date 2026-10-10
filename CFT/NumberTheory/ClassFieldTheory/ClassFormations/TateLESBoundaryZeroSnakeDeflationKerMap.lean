/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflation

public import CFT.RepresentationTheory.Homological.ContCohomology.NormSnakeInputHomNegOne



/-!
# Residual analogue of `deflationTateNegOne_kernelMap` (kerNorm presentation)

This module reconciles the two Foundations-level presentations of the residual
degree-`(-1)` Tate group used by the terminal-snake q-transition proof.

`restrictedDeflationTateNegOne h S_V S_U` (`RestrictedDeflation.lean`) is written
over the **modified-homology** presentation
`modifiedHomologyZeroIsoTateNegOne` (`Θ⁻¹ ≅ {}_N M / I·M`), as the
`Submodule.mapQ` induced by the restricted coefficient norm `restrictedCoeffNormKer`.
The honest snake quotient presentation of Θ⁻¹ instead uses the **kernel-of-norm**
presentation `tateCohomologyNegOneIsoKerNorm` (`Θ⁻¹ ≅ ker(N : M_G → M^G)`).

The main theorem `restrictedDeflationTateNegOne_kernelNormMap` transports
`restrictedDeflationTateNegOne` across the kerNorm presentations: conjugated by
`tateCohomologyNegOneIsoKerNorm`, it is the honest `k`-linear map on norm-kernels
of coinvariants induced by the same underlying norm transition `N_{U/V} =
layerNormTransition h` that drives `restrictedCoeffNormKer` / `unLayerTransition`.

This is the residual analogue of the whole-layer
`ContinuousCohomology.deflationTateNegOne_kernelMap`
(`CFT/ProfiniteCohomology/Deflation.lean`), specialised — with **no** change of
group — to the subrepresentations `S_V ⊆ A^V`, `S_U ⊆ A^U` (so
`Rep.subrepresentation … = (univNormFamily A'').residualRep`).

## Route

Mirror `deflationTateNegOne_conj` → `deflationTateNegOne_kernelMap`:

* `restrictedDeflationTateNegOne` is already the `Submodule.mapQ` of
  `restrictedCoeffNormKer` over the `modifiedHomologyZeroIsoTateNegOne`
  presentations (its very definition);
* the reconciliation `modHomIso_tateIsoKerNorm_mk` (both presentations send a
  norm-kernel representative `c` to its coinvariants class `[c]`) transports the
  map across the two presentations, checking both sides agree on generators `[c]`.

This is `class-formations-2-1-3-1-5-1-1-4-1-2-1-1-2-3-2-4-3-1-2-6-2-1-2` (piece C2
of the q-transition-compatibility proof-discharge).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

/-- `Fintype` from `Finite`, module-local: Mathlib's Tate API binds `[Fintype _]`, while this
module binds `[Finite _]` (`port-source`'s signatures; replaces its file-level
`attribute [local instance] Fintype.ofFinite`, PORT_STANDARD.md rule 1). -/
noncomputable local instance instFintypeOfFiniteTateLESBoundaryZeroSnakeDeflationKerMap
    (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

section ModHomIsoHelper

variable {k : Type u} [CommRing k] {G : Type u} [Group G] [Finite G]

/-- **Local re-statement of the computational handle**
`ContinuousCohomology.H0Iso_tateNegOneToH0_modHomIso_mk` (`ContinuousCohomology.Deflation`).
On the concrete modified-homology quotient,
`modifiedHomologyZeroIsoTateNegOne ≫ tateNegOneToH0 ≫ (H₀ ≅ A_G)` sends the class
`[c]` of a norm-kernel element `c ∈ {}_{N_G}A` to its coinvariants class
`[c] ∈ A_G`. -/
-- blueprint.tex profinite-cohom:homology-duality (Ĥ₀ ↪ H₀; tying map on a norm-kernel class)
private lemma modHomIso_tateNegOneToH0_H0Iso_mk_res
    (A : Rep k G) (c : ContinuousCohomology.normKer A) :
    (groupHomology.H0Iso A).hom.hom
        ((tateNegOneToH0 A).hom
          ((modifiedHomologyZeroIsoTateNegOne A).hom.hom
            (Submodule.Quotient.mk c)))
      = ((Rep.coinvariantsMk k G).app A).hom (c : A.V) :=
  ContinuousCohomology.H0Iso_tateNegOneToH0_modHomIso_mk A c

/-- **Reconciliation of the two degree-`(-1)` presentations on a generator.**
`tateCohomologyNegOneIsoKerNorm.hom (modifiedHomologyZeroIsoTateNegOne.hom [c])` is the
coinvariants class `[c] ∈ ker(N : A_G → Aᴳ)` of a norm-kernel element `c`. -/
-- blueprint.tex profinite-cohom:deflation (i) (kerNorm ↔ modHom presentation on a class [c])
private lemma modHomIso_tateIsoKerNorm_mk
    (A : Rep k G) (c : ContinuousCohomology.normKer A) :
    (tateCohomologyNegOneIsoKerNorm A).hom.hom
          ((modifiedHomologyZeroIsoTateNegOne A).hom.hom (Submodule.Quotient.mk c))
      = ⟨Representation.Coinvariants.mk A.ρ (c : A.V),
          LinearMap.mem_ker.mpr (by
            apply Subtype.ext
            change Representation.norm A.ρ (c : A.V) = 0
            exact LinearMap.mem_ker.1 c.2)⟩ := by
  apply Subtype.ext
  have hsub := tateCohomologyNegOneIsoKerNorm_hom_subtype A
  have happ := congrArg (fun m => m.hom
      ((modifiedHomologyZeroIsoTateNegOne A).hom.hom (Submodule.Quotient.mk c))) hsub
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.subtype_apply] at happ
  rw [happ, modHomIso_tateNegOneToH0_H0Iso_mk_res A c]
  rfl

end ModHomIsoHelper

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup))
      (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)

/-- **The restricted coefficient norm on norm-kernels of coinvariants**
`ker(N_{G/V}) → ker(N_{G/U})`: the restriction of `restrictedNormTransitionCoinv`
to the kernels of the tying norms `normCoinvariantsToInvariants`.  This is the
`k`-linear map through which the residual degree-`(-1)` deflation acts under the
kerNorm presentation `tateCohomologyNegOneIsoKerNorm`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (iii) (residual deg-(-1) kernel leg)
noncomputable def restrictedCoeffNormKerNorm :
    LinearMap.ker (normCoinvariantsToInvariants
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom →ₗ[k]
      LinearMap.ker (normCoinvariantsToInvariants
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom :=
  (restrictedNormTransitionCoinv h SV SU hV hU hcompat).restrict
    (fun _ hc => restrictedNormTransitionCoinv_ker_le h SV SU hV hU hcompat hc)

attribute [implicit_reducible] restrictedCoeffNormKerNorm

/-- The norm-kernel leg `restrictedCoeffNormKerNorm` is the restriction of
`restrictedNormTransitionCoinv`: postcomposing with the inclusion `ker N ↪ M_G` is
precomposing the inclusion with the coinvariant norm transition. -/
lemma restrictedCoeffNormKerNorm_subtype :
    ModuleCat.ofHom (restrictedCoeffNormKerNorm h SV SU hV hU hcompat)
        ≫ ModuleCat.ofHom (LinearMap.ker (normCoinvariantsToInvariants
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom).subtype
      = ModuleCat.ofHom (LinearMap.ker (normCoinvariantsToInvariants
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom).subtype
        ≫ ModuleCat.ofHom (restrictedNormTransitionCoinv h SV SU hV hU hcompat) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- **Conjugated `mapQ` form of the residual degree-`(-1)` deflation.**  Conjugated
through the modified-homology presentations `modifiedHomologyZeroIsoTateNegOne`,
`restrictedDeflationTateNegOne` is the `Submodule.mapQ` induced by
`restrictedCoeffNormKer`.  Immediate from the definition (residual analogue of
`deflationTateNegOne_conj`). -/
-- blueprint.tex cf:flexibility (restricted degree -1 deflation, conjugated form)
theorem restrictedDeflationTateNegOne_conj :
    (modifiedHomologyZeroIsoTateNegOne
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom
        ≫ restrictedDeflationTateNegOne h SV SU hV hU hcompat
        ≫ (modifiedHomologyZeroIsoTateNegOne
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).inv
      = ModuleCat.ofHom (Submodule.mapQ _ _ (restrictedCoeffNormKer h SV SU hV hU hcompat)
          (restrictedCoeffNormKer_augmentation_le h SV SU hV hU hcompat)) := by
  rw [restrictedDeflationTateNegOne]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [Iso.hom_inv_id, Category.comp_id]

/-- **Residual analogue of `deflationTateNegOne_kernelMap` (kerNorm presentation).**
Conjugated through the kernel-of-norm presentations `tateCohomologyNegOneIsoKerNorm`
(`Θ⁻¹ ≅ ker(N : M_G → M^G)`), the restricted degree-`(-1)` modified deflation
`restrictedDeflationTateNegOne` is the honest `k`-linear map
`restrictedCoeffNormKerNorm` on norm-kernels of coinvariants induced by the same
underlying norm transition `N_{U/V} = layerNormTransition h`.

This is the residual, change-of-group-free mirror of
`ContinuousCohomology.deflationTateNegOne_kernelMap`: `restrictedDeflationTateNegOne`
is the `Submodule.mapQ` of `restrictedCoeffNormKer` over the
`modifiedHomologyZeroIsoTateNegOne` presentation (its definition), and the
reconciliation `modHomIso_tateIsoKerNorm_mk` (both presentations send a norm-kernel
representative `c` to its coinvariants class `[c]`) transports it across the two
presentations, matching on generators `[c]`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (iii)
--   (restricted deg-(-1) deflation ↔ coinvariant norm-kernel leg; residual, no change of group)
-- Proof length (≈65 lines; PORT_STANDARD rule 6). Necessary: the conjugation crosses two
-- presentations (`modifiedHomologyZeroIsoTateNegOne`, `tateCohomologyNegOneIsoKerNorm`) on both
-- sides, so it needs the element-level conjugation `hconjEl`, a surjectivity lift of `y`, and
-- the reconciliation `modHomIso_tateIsoKerNorm_mk` twice. `hconjEl` is the only reusable piece
-- and has no other consumer; the strategy is direct and not circular.
theorem restrictedDeflationTateNegOne_kernelNormMap :
    (tateCohomologyNegOneIsoKerNorm
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).inv
        ≫ restrictedDeflationTateNegOne h SV SU hV hU hcompat
        ≫ (tateCohomologyNegOneIsoKerNorm
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom
      = ModuleCat.ofHom (restrictedCoeffNormKerNorm h SV SU hV hU hcompat) := by
  -- Precompose with the iso `modIso_V.hom ≫ tateIso_V.hom` (epi); this cancels the source
  -- presentation isos.
  -- **Conjugated form (element level).**  For a norm-kernel class `[c]`,
  -- `restrictedDefl (modIso_V.hom [c]) = modIso_U.hom [N_{U/V} c]` (from the `mapQ` form).
  have hconjEl : ∀ c : ContinuousCohomology.normKer
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV),
      (restrictedDeflationTateNegOne h SV SU hV hU hcompat).hom
          ((modifiedHomologyZeroIsoTateNegOne
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom.hom
            (Submodule.Quotient.mk c))
        = (modifiedHomologyZeroIsoTateNegOne
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom.hom
            (Submodule.Quotient.mk
              (restrictedCoeffNormKer h SV SU hV hU hcompat c)) := by
    intro c
    have hc := congrArg (fun m => m.hom (Submodule.Quotient.mk c))
      (restrictedDeflationTateNegOne_conj h SV SU hV hU hcompat)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    have hc2 := congrArg (modifiedHomologyZeroIsoTateNegOne
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom.hom hc
    rw [← ModuleCat.comp_apply (modifiedHomologyZeroIsoTateNegOne
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).inv
        (modifiedHomologyZeroIsoTateNegOne
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom,
      Iso.inv_hom_id, ModuleCat.id_apply] at hc2
    exact hc2
  -- Check the equality of maps `ker N_V → ker N_U` on an element `y`.
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  -- Write `tateIso_V.inv y = modIso_V.hom [c]`.
  obtain ⟨w, hw⟩ : ∃ w, (modifiedHomologyZeroIsoTateNegOne
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom.hom w
      = (tateCohomologyNegOneIsoKerNorm
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).inv.hom y :=
    ⟨(modifiedHomologyZeroIsoTateNegOne
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).inv.hom
        ((tateCohomologyNegOneIsoKerNorm
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).inv.hom y),
      by rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]⟩
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  -- `y = tateIso_V.hom (modIso_V.hom [c])`, hence `= ⟨coinvMk c, _⟩` (reconciliation).
  have hy : y = (tateCohomologyNegOneIsoKerNorm
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom.hom
        ((modifiedHomologyZeroIsoTateNegOne
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom.hom
          (Submodule.Quotient.mk c)) := by
    rw [hw, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  rw [← hw, hconjEl c,
    modHomIso_tateIsoKerNorm_mk (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU
        hU)
      (restrictedCoeffNormKer h SV SU hV hU hcompat c)]
  conv_rhs => rw [hy, modHomIso_tateIsoKerNorm_mk
    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) c]
  -- Both sides are the coinvariants class of `N_{U/V} c`.
  apply Subtype.ext
  change Representation.Coinvariants.mk
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).ρ
      ((restrictedCoeffNormKer h SV SU hV hU hcompat c :
          ContinuousCohomology.normKer (Rep.subrepresentation
              (Rep.quotientToInvariants A U.toSubgroup) SU hU))
        : (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).V)
    = restrictedNormTransitionCoinv h SV SU hV hU hcompat
        (Representation.Coinvariants.mk
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ
          (c : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V))
  rw [restrictedNormTransitionCoinv_mk]
  exact congrArg (Representation.Coinvariants.mk _)
    (restrictedCoeffNormKer_coe h SV SU hV hU hcompat c)

end ClassFieldTheory
