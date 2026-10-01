/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.TateExplicit
import CFT.ProfiniteCohomology.ModifiedHomologyZero

/-!
# Compatibility of the two degree-`(-1)` presentations of `Ĥ⁻¹(G, A)`

Two identifications of degree-`(-1)` Tate cohomology are used across the
codebase and must be reconciled on explicit norm-kernel classes:

* `CFT.Foundations.tateCohomologyNegOneIso`
  (`Ĥ⁻¹ ≅ ker (tateH0Norm A)`), the kernel-of-norm form used by
  `CFT.Cup.tateNegOneClass` (`CFT/Cup/TateExplicit.lean`);
* `CFT.ProfiniteCohomology.modifiedHomologyZeroIsoTateNegOne`
  (`{}_{N_G}A / I_G A ≅ Ĥ⁻¹`), the modified-homology / norm-short-complex form
  used by `CFT.ProfiniteCohomology.deflationTateNegOne`
  (`CFT/ProfiniteCohomology/ModifiedHomologyZero.lean`).

The main deliverable is
`CFT.ProfiniteCup.modifiedHomologyZeroIsoTateNegOne_inv_tateNegOneClass`:
`modifiedHomologyZeroIsoTateNegOne.inv` sends the explicit class
`tateNegOneClass A a ha` (represented by a norm-kernel element `a ∈ ₙA`) to the
explicit quotient class `[a] ∈ {}_{N_G}A / I_G A`.

Both isos factor through `(tateComplex A).homologyIsoSc' (-2) (-1) 0`, so the
proof is a diagram chase reconciling the kernel-of-`tateH0Norm` presentation with
the norm-short-complex `ModuleCat`-homology presentation on the class `[a]`.
-/

open CategoryTheory CategoryTheory.Limits groupHomology groupCohomology

namespace CFT.ProfiniteCup

universe u

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/Cup/TateExplicit.lean`).
private noncomputable local instance instFintypeOfFiniteTNOP (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- The membership `a ∈ {}_{N_G}A = ker (Representation.norm A.ρ)` extracted from
the hypothesis `ha` packaging `a ∈ ₙA` as `N_G [a] = 0` in `Aᴳ`
(`foundations:tate-def`): unfolding `Representation.norm = ∑_{σ} A.ρ σ`, this is
exactly `∑_{σ∈G} A.ρ σ a = 0` (`sum_rho_eq_zero_of_normCoinvariants_eq_zero`). -/
-- blueprint.tex profinite-cohom:homology ({}_{N_G}A = ker N_G) ∩ foundations:tate-def
theorem mem_normKer_of_normCoinvariants_eq_zero (A : Rep k G) (a : A)
    (ha : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom a) = 0) :
    a ∈ CFT.ProfiniteCohomology.normKer A := by
  rw [CFT.ProfiniteCohomology.normKer, LinearMap.mem_ker, Representation.norm,
    LinearMap.sum_apply]
  exact CFT.Cup.sum_rho_eq_zero_of_normCoinvariants_eq_zero A a ha

/-- **Value of the tying map `Ĥ⁻¹ → H₀` on an explicit norm-kernel class.**

`CFT.Foundations.tateNegOneToH0` sends the explicit class `tateNegOneClass A a ha`
to the `H₀`-class `[a]` (via `groupHomology.H0Iso.inv ∘ coinvariantsMk`).  This is
immediate from the public identity `tateNegOneToH0 = tateCohomologyNegOneIso.hom ≫
kernel.ι (tateH0Norm A)` and the definition of `tateNegOneClass` as
`tateCohomologyNegOneIso.inv ∘ kernelIsoKer.inv ⟨H0Iso.inv [a], _⟩`, using
`ModuleCat.kernelIsoKer_inv_kernel_ι` to collapse `kernel.ι ∘ kernelIsoKer.inv`
to the subtype coercion. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — tying map on explicit class
theorem tateNegOneToH0_tateNegOneClass (A : Rep k G) (a : A)
    (ha : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom a) = 0) :
    (CFT.Foundations.tateNegOneToH0 A).hom (CFT.Cup.tateNegOneClass A a ha)
      = (groupHomology.H0Iso A).inv.hom (((Rep.coinvariantsMk k G).app A).hom a) := by
  have hcancel : ∀ y, (CFT.Foundations.tateCohomologyNegOneIso A).hom.hom
      ((CFT.Foundations.tateCohomologyNegOneIso A).inv.hom y) = y := fun y => by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  have hker : ∀ (v : (CFT.Foundations.tateH0Norm A).hom.ker),
      (Limits.kernel.ι (CFT.Foundations.tateH0Norm A)).hom
        ((ModuleCat.kernelIsoKer (CFT.Foundations.tateH0Norm A)).inv.hom v) = (v : _) := fun v => by
    rw [← ModuleCat.comp_apply, ModuleCat.kernelIsoKer_inv_kernel_ι]; rfl
  rw [CFT.Foundations.tateNegOneToH0, CFT.Cup.tateNegOneClass, ModuleCat.comp_apply,
    hcancel, hker]

set_option backward.isDefEq.respectTransparency.types false in
/-- On a short complex of modules, `moduleCatHomologyIso.inv` sends the quotient class of a
cycle `x ∈ ker g` to the `homologyπ` class of the corresponding element of `S.cycles`. -/
private lemma moduleCatHomologyIso_inv_mk (S : ShortComplex (ModuleCat.{u} k))
    (x : LinearMap.ker S.g.hom) :
    S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk x)
      = S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom x) := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- **`modifiedHomologyZeroIsoTateNegOne.hom` on an explicit norm-kernel class.**
The class `[a] ∈ {}_{N_G}A / I_G A` of a norm-kernel element `a` is sent to the
`homologyIsoSc'`-transport of the `moduleCatHomologyIso` class of the same element read in
the degree-`(-1)` short complex `(tateComplex A).sc' (-2) (-1) 0`.  Extracted from
`modifiedHomologyZeroIsoTateNegOne_inv_tateNegOneClass` (rule 6): the short-complex
transport (`tateComplexScNegOneIso`) and the two `moduleCat` homology presentations are
reconciled here, once. -/
private lemma modifiedHomologyZeroIsoTateNegOne_hom_mk (A : Rep k G) (a : A)
    (hcyc : a ∈ LinearMap.ker (CFT.ProfiniteCohomology.normShortComplex A).g.hom)
    (hmemsc : (chainsIso₀ A).inv.hom a ∈
      LinearMap.ker ((tateComplex A).sc' (-2) (-1) 0).g.hom) :
    (CFT.ProfiniteCohomology.modifiedHomologyZeroIsoTateNegOne A).hom.hom
        (Submodule.Quotient.mk (⟨a, hcyc⟩ : CFT.ProfiniteCohomology.normKer A))
      = ((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom
          (((tateComplex A).sc' (-2) (-1) 0).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk ⟨(chainsIso₀ A).inv.hom a, hmemsc⟩)) := by
  -- Length (rule 6, ~45 lines): necessary — four transport steps (cycles across
  -- `tateComplexScNegOneIso`, the two `moduleCatHomologyIso` presentations, `homologyπ`
  -- naturality), each a two-line rewrite; the step shared by both short complexes is
  -- extracted (`moduleCatHomologyIso_inv_mk`).  No construction to fix; strategy is direct.
  -- Transport the norm-kernel cycle across the short-complex iso.
  have hcyceq :
      (ShortComplex.cyclesMap
          (CFT.ProfiniteCohomology.tateComplexScNegOneIso A).inv).hom
          ((CFT.ProfiniteCohomology.normShortComplex A).moduleCatCyclesIso.inv.hom
            ⟨a, hcyc⟩)
        = ((tateComplex A).sc' (-2) (-1) 0).moduleCatCyclesIso.inv.hom
            ⟨(chainsIso₀ A).inv.hom a, hmemsc⟩ := by
    apply (ModuleCat.mono_iff_injective
      ((tateComplex A).sc' (-2) (-1) 0).iCycles).1 inferInstance
    rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
    rfl
  have hBrel := moduleCatHomologyIso_inv_mk (CFT.ProfiniteCohomology.normShortComplex A) ⟨a, hcyc⟩
  -- Naturality of `homologyπ` along the short-complex iso.
  have hnat : (ShortComplex.homologyMap
          (CFT.ProfiniteCohomology.tateComplexScNegOneIso A).inv).hom
        ((CFT.ProfiniteCohomology.normShortComplex A).homologyπ.hom
          ((CFT.ProfiniteCohomology.normShortComplex A).moduleCatCyclesIso.inv.hom ⟨a, hcyc⟩))
      = ((tateComplex A).sc' (-2) (-1) 0).homologyπ.hom
          ((ShortComplex.cyclesMap
              (CFT.ProfiniteCohomology.tateComplexScNegOneIso A).inv).hom
            ((CFT.ProfiniteCohomology.normShortComplex A).moduleCatCyclesIso.inv.hom
              ⟨a, hcyc⟩)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ShortComplex.homologyπ_naturality,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  have hDrel := (moduleCatHomologyIso_inv_mk ((tateComplex A).sc' (-2) (-1) 0)
    ⟨(chainsIso₀ A).inv.hom a, hmemsc⟩).symm
  rw [CFT.ProfiniteCohomology.modifiedHomologyZeroIsoTateNegOne]
  simp only [Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    ShortComplex.homologyMapIso_inv]
  -- Kept as `show … from rfl`: unfolding `modifiedHomologyZeroIsoNormShortComplexH` and
  -- rewriting with `LinearEquiv.toModuleIso_hom` leaves `(ModuleCat.ofHom e).hom x`, where
  -- `rw [ModuleCat.hom_ofHom]` fails (`Did not find an occurrence of the pattern
  -- ModuleCat.Hom.hom (ModuleCat.ofHom ?f)`): the `ofHom` has codomain
  -- `ModuleCat.of (ker ⧸ range)` but the morphism lives in `moduleCatLeftHomologyData.H`,
  -- equal only after unfolding Mathlib's `ShortComplex.moduleCatLeftHomologyData` (upstream);
  -- `erw` instead rewrites the unrelated `homologyIsoSc'.inv`.
  rw [show (CFT.ProfiniteCohomology.modifiedHomologyZeroIsoNormShortComplexH A).hom.hom
          (Submodule.Quotient.mk (⟨a, hcyc⟩ : CFT.ProfiniteCohomology.normKer A))
        = Submodule.Quotient.mk
            (⟨a, hcyc⟩ : LinearMap.ker (CFT.ProfiniteCohomology.normShortComplex A).g.hom)
      from rfl,
    hBrel, hnat, hcyceq, hDrel]
  rfl

/-- **Presentation-compatibility on explicit norm-kernel classes.**

`modifiedHomologyZeroIsoTateNegOne A .inv` sends the explicit kernel-of-norm class
`tateNegOneClass A a ha` (`Ĥ⁻¹` represented by `a ∈ ₙA`) to the explicit
modified-homology class `[a] ∈ {}_{N_G}A / I_G A`.

This reconciles the two degree-`(-1)` presentations of `Ĥ⁻¹(G, A)` used across the
codebase (see the module docstring), and is a prerequisite of
`profinite-cup-1-1-2-1-2`.

Proof strategy (recorded for the follow-up `profinite-cup-1-1-2-1-1-1`): apply the
monomorphism `CFT.Foundations.tateNegOneToH0` (mono by
`CFT.Foundations.tateTyingExactLeft`) to both sides. On `tateNegOneClass` the
value is `H0Iso.inv [a]` (`tateNegOneToH0_tateNegOneClass`). It therefore remains
to compute the composite `modifiedHomologyZeroIsoTateNegOne.hom ≫ tateNegOneToH0`
on `[a] ∈ {}_{N_G}A / I_G A`, which — using the `key`-style unfolding of
`modifiedHomologyZeroIsoTateNegOne.inv` from `TateNegOneNaturality.lean`
(`= homologyIsoSc'.hom ≫ homologyMapIso.hom ≫ moduleCatHomologyIso.hom ≫
modifiedHomologyZeroIsoNormShortComplexH.inv`) together with
`tateNegOneToH0 = tateCohomologyNegOneIso.hom ≫ kernel.ι` and
`homologyIsoSc'.hom ≫ tateCohomologyNegOneIso.hom = homologyIsoSc'` cancellation —
reduces to a `moduleCat` short-complex homology computation identifying the
`normShortComplex A` homology class of the cycle `a` with `H0Iso.inv [a]`. -/
-- blueprint.tex profinite-cohom:homology-rk (Ĥ₀ ≅ Θ⁻¹) ∩ cup:tate-explicit (p = -1)
theorem modifiedHomologyZeroIsoTateNegOne_inv_tateNegOneClass (A : Rep k G) (a : A)
    (ha : (CFT.Foundations.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom a) = 0) :
    (CFT.ProfiniteCohomology.modifiedHomologyZeroIsoTateNegOne A).inv.hom
        (CFT.Cup.tateNegOneClass A a ha)
      = Submodule.Quotient.mk
          (⟨a, mem_normKer_of_normCoinvariants_eq_zero A a ha⟩ :
            CFT.ProfiniteCohomology.normKer A) := by
  classical
  have hnorm : Representation.norm A.ρ a = 0 :=
    LinearMap.mem_ker.1 (mem_normKer_of_normCoinvariants_eq_zero A a ha)
  set q : CFT.ProfiniteCohomology.modifiedHomologyZero A :=
    Submodule.Quotient.mk (⟨a, mem_normKer_of_normCoinvariants_eq_zero A a ha⟩ :
      CFT.ProfiniteCohomology.normKer A) with hq
  -- cycle memberships in the two presentations of the degree-`(-1)` short complex.
  have hcyc : a ∈ LinearMap.ker (CFT.ProfiniteCohomology.normShortComplex A).g.hom :=
    mem_normKer_of_normCoinvariants_eq_zero A a ha
  have tateNorm_eq' : Rep.tateNorm A =
      (chainsIso₀ A).hom ≫ ModuleCat.ofHom (Representation.norm A.ρ) ≫
        (cochainsIso₀ A).inv := rfl
  have hmemsc : (chainsIso₀ A).inv.hom a ∈
      LinearMap.ker ((tateComplex A).sc' (-2) (-1) 0).g.hom := by
    change (Rep.tateNorm A).hom ((chainsIso₀ A).inv.hom a) = 0
    rw [tateNorm_eq', ModuleCat.hom_comp, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.comp_apply,
      ModuleCat.hom_inv_apply, hnorm, map_zero]
  -- Reduce `iso.inv x = q` to the forward statement `x = iso.hom q`.
  suffices hforward : CFT.Cup.tateNegOneClass A a ha
      = (CFT.ProfiniteCohomology.modifiedHomologyZeroIsoTateNegOne A).hom.hom q by
    rw [hforward]
    change ((CFT.ProfiniteCohomology.modifiedHomologyZeroIsoTateNegOne A).hom
      ≫ (CFT.ProfiniteCohomology.modifiedHomologyZeroIsoTateNegOne A).inv).hom q = q
    rw [Iso.hom_inv_id]
    rfl
  -- Apply the monomorphism `tateNegOneToH0` (mono by `tateTyingExactLeft`).
  refine (ModuleCat.mono_iff_injective (CFT.Foundations.tateNegOneToH0 A)).1
    (CFT.Foundations.tateTyingExactLeft A).2 ?_
  change (CFT.Foundations.tateNegOneToH0 A).hom (CFT.Cup.tateNegOneClass A a ha)
      = (CFT.Foundations.tateNegOneToH0 A).hom
          ((CFT.ProfiniteCohomology.modifiedHomologyZeroIsoTateNegOne A).hom.hom q)
  rw [tateNegOneToH0_tateNegOneClass A a ha]
  symm
  rw [hq, modifiedHomologyZeroIsoTateNegOne_hom_mk A a hcyc hmemsc]
  exact CFT.Foundations.tateNegOneToH0_moduleCatHomologyClass A a hnorm

end CFT.ProfiniteCup
