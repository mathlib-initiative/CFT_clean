/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.ConcreteLayerTransition
import CFT.Duality.PresentationHomologyIso
import CFT.Duality.PresentationBridgeNegOne
import CFT.Duality.DeflationCoeffCochainNegOne
import CFT.ProfiniteCohomology.Tate

/-!
# Duality — compatibility square: abstract transition vs concrete `Zⁱ/Bⁱ` model

This module states and proves the compatibility square of `dual-3-2-2-2-1-3`:
the concrete cochain-level transition `concreteLayerTransition`
(`CFT/Duality/ConcreteLayerTransition.lean`, `dual-3-2-2-2-1-2`) genuinely
induces the abstract deflation transition
`tateProfiniteTransition (homRep A C) hVU i hi`
(`CFT/ProfiniteCohomology/Tate.lean`) on the finite Tate layers, once those are
identified with the concrete `Zⁱ/Bⁱ` model via the additive equivalence
`finiteLayerHomologyEquiv` (`CFT/Duality/FiniteLayerCompact.lean`).

The square proved is

  `finiteLayerHomologyEquiv A C U i ∘ tateProfiniteTransition (homRep A C) hVU i hi`
    `= concreteLayerTransition A C hVU i hi ∘ finiteLayerHomologyEquiv A C V i`

as maps of the abstract finite-layer carriers.  Here `coeffM A C U`
(`= Rep.quotientToInvariants (homRep A C) U`) is exactly the coefficient object the abstract
transition acts on, so the domain of `finiteLayerHomologyEquiv A C V i` is the
codomain of `tateProfiniteTransition (homRep A C) hVU i hi`.

The proof is a degreewise case split mirroring `deflation`
(`deflation_apply_zero`/`_negOne`/`_neg`, degrees `i = 0`, `i = -1`, `i ≤ -2`).
Each per-degree obligation is a genuinely large identification of
`deflationTateZero`/`deflationTateNegOne`/`deflationTateNeg` (composed with the
compatible-pair transport) against the `Submodule.mapQ` cochain-level map on the
`moduleCatHomologyIso` presentation; they are deferred to the child tasks
`dual-3-2-2-2-1-3-1` (`i = 0`), `dual-3-2-2-2-1-3-2` (`i = -1`),
`dual-3-2-2-2-1-3-3` (`i ≤ -2`).

Faithful to blueprint `profinite-cohom:deflation` / `dual:topological-pairing`.
-/

open CategoryTheory CFT.ProfiniteCohomology

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  {V U : OpenNormalSubgroup G}
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

-- blueprint.tex profinite-cohom:deflation (compatibility square, degree 0)
-- Length (~80 lines). Necessary as written: a dozen lines pin the `ℤ`-module instances
-- on the invariants and norm quotients, the rest is three morphism identities (`hconj`,
-- `hmapQ`, `htpt`) and the transport to functions. The general lemma behind `hconj`/`htpt`
-- ("degree-0 transition = `mapQ` conjugated by `tateCohomologyZeroIso`") is already
-- `deflationTateZero_eq` + `tateCohomologyIsoOfCompatiblePair_zero_conj`; what is left is
-- the relabel between the private `coeffM A C V` and `Rep.quotientToInvariants (homRep A C) V`
-- (the declared seam), a construction issue upstream of this file. Not circular.
set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Compatibility square, degree `i = 0`** (`dual-3-2-2-2-1-3-1`).  The
concrete `Z⁰/B⁰` transition `concreteLayerTransition A C hVU 0`
(`= deflationTateZeroConcrete A C hVU`) matches the abstract deflation
transition `tateProfiniteTransition (homRep A C) hVU 0` under
`finiteLayerHomologyEquiv`. -/
theorem finiteLayerCompatSquare_zero (hi : (0 : ℤ) ≤ 0) :
    (fun x => finiteLayerHomologyEquiv A C U 0
        ((tateProfiniteTransition (homRep A C) hVU 0 hi).hom x))
      = (fun x => concreteLayerTransition A C hVU 0 hi
          (finiteLayerHomologyEquiv A C V 0 x)) := by
  -- Abbreviations for the layer coefficient objects and the third-isomorphism
  -- transport pair `(e, φ)` used by `tateProfiniteTransition`.
  set B := Rep.quotientToInvariants (homRep A C) (V : Subgroup G) with hB
  set D := Rep.quotientToInvariants (homRep A C) (U : Subgroup G) with hD
  set P := Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G) with hP
  set e := (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G)
    hVU).symm with he
  set φ := Foundations.infTransCoeffIso (homRep A C) (V : Subgroup G) (U : Subgroup G) hVU
    with hφ
  -- Pin the `Submodule.module`/`Submodule.Quotient.module` ℤ-instances on the
  -- invariants and their norm quotients (the same ones `deflZeroInvMap`/`mapQ` use).
  let := B.hV2
  let := D.hV2
  let := (Rep.quotientToInvariants B P).hV2
  let : Module ℤ (Representation.invariants B.ρ) := Submodule.module _
  let : Module ℤ (Representation.invariants D.ρ) := Submodule.module _
  let : Module ℤ (Representation.invariants (Rep.quotientToInvariants B P).ρ) :=
    Submodule.module _
  let : Module ℤ (Representation.invariants B.ρ ⧸ normSubmodule B) :=
    Submodule.Quotient.module _
  let : Module ℤ (Representation.invariants D.ρ ⧸ normSubmodule D) :=
    Submodule.Quotient.module _
  let : Module ℤ (Representation.invariants (Rep.quotientToInvariants B P).ρ ⧸
      normSubmodule (Rep.quotientToInvariants B P)) :=
    Submodule.Quotient.module _
  -- `concreteLayerTransition _ 0` is `deflationTateZeroConcrete`.
  have hclt : concreteLayerTransition A C hVU 0 hi = deflationTateZeroConcrete A C hVU := rfl
  rw [hclt]
  -- `tateProfiniteTransition _ 0` unfolds (at degree 0) to `deflationTateZero ≫ transport`.
  have hunfold : tateProfiniteTransition (homRep A C) hVU 0 hi
      = deflationTateZero B P
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair e φ 0).hom := rfl
  -- Conjugation bridge for the transport (`B := Rep.quotientToInvariants B P`, `A := D`).
  have hconj : (tateCohomologyZeroIso
        (Rep.quotientToInvariants B (P : Subgroup (G ⧸ (V : Subgroup G))))).inv
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair e φ 0).hom
      = ModuleCat.ofHom (Submodule.mapQ _ _ (compatibleInvariantsMap e φ)
          (compatibleInvariantsMap_norm_le e φ))
        ≫ (tateCohomologyZeroIso D).inv := by
    rw [Iso.eq_comp_inv, Category.assoc]
    exact tateCohomologyIsoOfCompatiblePair_zero_conj e φ
  -- Coefficient-map content lemma: on the `Z⁰/B⁰` quotient, the composite of
  -- `invariantsInclToFixed` and the compatible-pair map agrees with `deflZeroInvMap`
  -- (both are the identity on underlying `Hom^G` vectors).
  have hmapQ :
      ModuleCat.ofHom (Submodule.mapQ (normSubmodule B) _
          (invariantsInclToFixed B P) (normSubmodule_le_comap B P))
        ≫ ModuleCat.ofHom (Submodule.mapQ _ (normSubmodule D)
          (compatibleInvariantsMap e φ) (compatibleInvariantsMap_norm_le e φ))
      = ModuleCat.ofHom (Submodule.mapQ (normSubmodule B) (normSubmodule D)
          (deflZeroInvMap A C hVU) (deflZeroInvMap_normSubmodule_le_comap A C hVU)) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, Submodule.mapQ_apply]
    congr 1
  -- Morphism-level identity: `tateProfiniteTransition` at degree 0, expanded, is the
  -- `mapQ` of `deflZeroInvMap` conjugated by the degree-0 presentation isos.
  have htpt : tateProfiniteTransition (homRep A C) hVU 0 hi
      = (tateCohomologyZeroIso B).hom
        ≫ ModuleCat.ofHom (Submodule.mapQ (normSubmodule B) (normSubmodule D)
            (deflZeroInvMap A C hVU) (deflZeroInvMap_normSubmodule_le_comap A C hVU))
        ≫ (tateCohomologyZeroIso D).inv := by
    rw [hunfold, deflationTateZero_eq]
    slice_lhs 3 4 => rw [hconj]
    slice_lhs 2 3 => rw [hmapQ]
  -- Convert the morphism identity into the required function equality.
  funext x
  show finiteLayerHomologyEquiv A C U 0
        ((tateProfiniteTransition (homRep A C) hVU 0 hi).hom x)
      = deflationTateZeroConcrete A C hVU (finiteLayerHomologyEquiv A C V 0 x)
  -- `finiteLayerHomologyEquiv _ = moduleCatHomologyIso _ .hom` (as functions).
  have hUcoe : ∀ y, finiteLayerHomologyEquiv A C U 0 y
      = (ShortComplex.moduleCatHomologyIso (finiteLayerSc A C U 0)).hom.hom y := fun _ => rfl
  have hVcoe : ∀ y, finiteLayerHomologyEquiv A C V 0 y
      = (ShortComplex.moduleCatHomologyIso (finiteLayerSc A C V 0)).hom.hom y := fun _ => rfl
  rw [hUcoe, htpt, deflationTateZeroConcrete, hVcoe]
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.inv_hom_apply]
  rfl

/-- Solve a conjugation equation `eX.hom ≫ f ≫ eY.inv = m` for `f`
(reuse of the `RestrictedDeflationTransition` helper of the same name; kept local
to avoid a cross-module `private` dependency).  The point is that the composite
`eX.inv ≫ m ≫ eY.hom` is built by unification through this generic lemma, which
unifies the presentation objects `modifiedHomologyZero _` with the underlying
norm-kernel quotients defeq-transparently. -/
private lemma expand_conj {D : Type*} [Category D] {X₀ X Y₀ Y : D}
    (eX : X₀ ≅ X) (eY : Y₀ ≅ Y) (f : X ⟶ Y) (m : X₀ ⟶ Y₀)
    (H : eX.hom ≫ f ≫ eY.inv = m) : f = eX.inv ≫ m ≫ eY.hom := by
  rw [← H]; simp

/-- A degree-`0` chain killed by the Tate norm lands, under `chainsIso₀`, in the norm
kernel `normKer` (the Tate norm is `Representation.norm` conjugated by `chainsIso₀` and
`cochainsIso₀`, `Foundations.tateNorm_cochains`). -/
private lemma chainsIso₀_mem_normKer {H : Type} [Group H] [Finite H] [Fintype H] (B : Rep ℤ H)
    (x : (groupHomology.inhomogeneousChains B).X 0) (hx : (Rep.tateNorm B).hom x = 0) :
    (groupHomology.chainsIso₀ B).hom.hom x ∈ normKer B := by
  obtain rfl : ‹Fintype H› = Foundations.instFintypeOfFiniteLocal H := Subsingleton.elim _ _
  have h := congr($(Foundations.tateNorm_cochains B).hom x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero, ModuleCat.hom_ofHom] at h
  exact LinearMap.mem_ker.mpr h.symm

-- blueprint.tex profinite-cohom:deflation (compatibility square, degree -1)
-- Length (~100 lines). Extraction done: the norm-cocycle step is `chainsIso₀_mem_normKer`;
-- the two presentation bridges and the coefficient cochain identity are already lemmas
-- (`finiteLayerHomologyEquiv_modifiedHomologyZeroIsoTateNegOne`,
-- `deflNegTermMap_zero_chainsIso₀_coeff`). What remains is the representative chase between
-- them (steps 1-12); the `V`- and `U`-side representatives come from different
-- constructions (a `π`-lift vs `deflNegCyclesMap`), so folding them into one lemma gains
-- little. Strategy is direct (cocycle representatives), not circular.
set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Compatibility square, degree `i = -1`** (`dual-3-2-2-2-1-3-2`). -/
theorem finiteLayerCompatSquare_negOne (hi : (-1 : ℤ) ≤ 0) :
    (fun x => finiteLayerHomologyEquiv A C U (-1)
        ((tateProfiniteTransition (homRep A C) hVU (-1) hi).hom x))
      = (fun x => concreteLayerTransition A C hVU (-1) hi
          (finiteLayerHomologyEquiv A C V (-1) x)) := by
  -- Abbreviations for the layer coefficient objects, the transport pair `(e, φ)`,
  -- and the three modified-homology presentation isos.
  set B := Rep.quotientToInvariants (homRep A C) (V : Subgroup G) with hB
  set D := Rep.quotientToInvariants (homRep A C) (U : Subgroup G) with hD
  set P := Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G) with hP
  set e := (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G)
    hVU).symm with he
  set φ := Foundations.infTransCoeffIso (homRep A C) (V : Subgroup G) (U : Subgroup G) hVU
    with hφ
  set eB := modifiedHomologyZeroIsoTateNegOne B with heB
  set eP := modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants B P) with heP
  set eD := modifiedHomologyZeroIsoTateNegOne D with heD
  -- `tateProfiniteTransition _ (-1)` unfolds to `deflationTateNegOne ≫ transport`.
  have hunfold : tateProfiniteTransition (homRep A C) hVU (-1) hi
      = deflationTateNegOne B P
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair e φ (-1)).hom := rfl
  -- The abstract deflation half, in conjugated `mapQ` form (`deflationTateNegOne_conj`).
  have hD' := expand_conj eB eP _ _ (deflationTateNegOne_conj B P)
  -- The compatible-pair transport, in conjugated `mapQ` form.
  have hT := expand_conj eP eD _ _ (tateCohomologyIsoOfCompatiblePair_negOne_conj e φ)
  -- Rewrite the abstract transition into the two conjugated coefficient-norm
  -- `mapQ`s (the presentation-iso `eP` cancels between the two halves).
  rw [hunfold, hD', hT]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  funext x
  -- Presentation bridge glue: identify the `moduleCatHomologyIso` (`Zⁱ/Bⁱ`) model
  -- against the `modifiedHomologyZeroIsoTateNegOne` (`{}_N/I`) model on cocycle
  -- representatives (`dual-3-2-2-2-1-3-2-b-a`), and match the coefficient-norm
  -- composite `compatibleNormKerMap e φ ∘ coeffNormNormKer B P` against the
  -- concrete `deflNegTermMap` (`dual-3-2-2-2-1-3-2-b-b`).
  let := B.hV2
  let := D.hV2
  let := (Rep.quotientToInvariants B P).hV2
  let : Module ℤ ↥(normKer B) := (normKer B).module
  let : Module ℤ ↥(normKer (Rep.quotientToInvariants B P)) :=
    (normKer (Rep.quotientToInvariants B P)).module
  let : Module ℤ ↥(normKer D) := (normKer D).module
  let : Module ℤ ↥(finiteLayerCycles A C V (-1)) := (finiteLayerCycles A C V (-1)).module
  let : Module ℤ ↥(finiteLayerCycles A C U (-1)) := (finiteLayerCycles A C U (-1)).module
  -- Step 1: write the image class `finiteLayerHomologyEquiv A C V (-1) x` as `π z`.
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective
      (finiteLayerSc A C V (-1)).moduleCatLeftHomologyData.π).1 inferInstance
      (finiteLayerHomologyEquiv A C V (-1) x)
  -- Step 3: `z` is a norm-cocycle: `tateNorm B (z.val) = 0`.
  have hnext : (ComplexShape.up ℤ).next (-1) = 0 := by rw [CochainComplex.next]; norm_num
  have hzcoc : (Rep.tateNorm B).hom z.val = 0 := by
    have h0 := (tateComplex_d_next_hom_eq_zero_iff B (-1) 0 hnext z.val).mp
      (LinearMap.mem_ker.mp z.property)
    rwa [tateComplex_d_neg_one] at h0
  -- Step 4: `c := chainsIso₀ z` lies in `normKer B`.
  have hmem : (groupHomology.chainsIso₀ B).hom.hom z.val ∈ normKer B :=
    chainsIso₀_mem_normKer B z.val hzcoc
  -- Step 5: package `c` and record `chainsIso₀.inv c = z.val`.
  set c : ↥(normKer B) := ⟨(groupHomology.chainsIso₀ B).hom.hom z.val, hmem⟩ with hc
  have hcinv : (groupHomology.chainsIso₀ B).inv.hom c.val = z.val := by
    change (groupHomology.chainsIso₀ B).inv.hom ((groupHomology.chainsIso₀ B).hom.hom z.val)
      = z.val
    rw [ModuleCat.inv_hom_apply]
  -- Step 6: presentation bridge for `V`, and invert it to `eB.inv x = mk c`.
  have hcz : (tateComplexScNegOneIso B).hom.τ₂.hom z.val = c.val := rfl
  have hbridgeV : finiteLayerHomologyEquiv A C V (-1)
        ((modifiedHomologyZeroIsoTateNegOne B).hom.hom
          (@Submodule.Quotient.mk ℤ _ _ _ (normKer B).module _ c))
      = (finiteLayerSc A C V (-1)).moduleCatLeftHomologyData.π.hom z :=
    finiteLayerHomologyEquiv_modifiedHomologyZeroIsoTateNegOne A C V c z hcz
  have hEBhom : eB.hom.hom (@Submodule.Quotient.mk ℤ _ _ _ (normKer B).module _ c) = x :=
    (finiteLayerHomologyEquiv A C V (-1)).injective (hbridgeV.trans hz)
  have hEBinv : eB.inv.hom x = @Submodule.Quotient.mk ℤ _ _ _ (normKer B).module _ c := by
    rw [← hEBhom, ModuleCat.inv_hom_apply]
  -- Step 7: name the two coefficient-norm images.
  set c1 := coeffNormNormKer B P c with hc1
  set c' := compatibleNormKerMap e φ c1 with hc'
  -- Step 8: the concrete cocycle `zU := deflNegCyclesMap 0 z` on the `U` layer
  -- (its underlying vector is `deflNegTermMap 0 z.val`).
  set zU : ↥(finiteLayerCycles A C U (-1)) := deflNegCyclesMap A C hVU 0 z with hzUdef
  -- Step 9: coefficient cochain identity (`b-b`), transported by `chainsIso₀`.
  have hbb := deflNegTermMap_zero_chainsIso₀_coeff A C hVU c
  rw [hcinv] at hbb
  have hzUval : zU.val = (groupHomology.chainsIso₀ D).inv.hom c'.val := hbb
  have hcz_U : (tateComplexScNegOneIso D).hom.τ₂.hom zU.val = c'.val := by
    change (groupHomology.chainsIso₀ D).hom.hom zU.val = c'.val
    rw [hzUval, ModuleCat.hom_inv_apply]
  -- Step 10: presentation bridge for `U`.
  have hbridgeU : finiteLayerHomologyEquiv A C U (-1)
        ((modifiedHomologyZeroIsoTateNegOne D).hom.hom
          (@Submodule.Quotient.mk ℤ _ _ _ (normKer D).module _ c'))
      = (finiteLayerSc A C U (-1)).moduleCatLeftHomologyData.π.hom zU :=
    finiteLayerHomologyEquiv_modifiedHomologyZeroIsoTateNegOne A C U c' zU hcz_U
  -- Step 11: concrete side is `π zU` (negSucc-0 branch is `mapQ deflNegCyclesMap`).
  have hconc : concreteLayerTransition A C hVU (-1) hi
        ((finiteLayerSc A C V (-1)).moduleCatLeftHomologyData.π.hom z)
      = (finiteLayerSc A C U (-1)).moduleCatLeftHomologyData.π.hom zU := by
    change (finiteLayerSc A C U (-1)).moduleCatLeftHomologyData.π.hom
        (deflNegCyclesMap A C hVU 0 z) = _
    rfl
  -- Step 12: assemble.
  rw [← hz, hconc, ← hbridgeU]
  congr 1
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, hEBinv]
  rfl

-- blueprint.tex profinite-cohom:deflation
-- (abstract transition = deflNegSc homology map, degree i = -(n+1) ≤ -2)
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Abstract transition = concrete chain map's homology map, degree `i ≤ -2`**
(`dual-3-2-2-2-1-3-3-2`).  For `i = -(n+1)` with `NeZero n`, the abstract
deflation transition `(tateProfiniteTransition (homRep A C) hVU i hi).hom` on the
finite Tate layer coincides with the map induced on homology by the concrete
deflation short complex `deflNegSc A C hVU n`, transported by
`finiteLayerHomologyEquiv` on both sides.

Route: `tateProfiniteTransition_eq` unfolds the transition into
`deflation ≫ tateCohomologyIsoOfCompatiblePair`; `deflation_apply_neg` rewrites
`deflation` at `i = -(n+1)` into `deflationTateNeg`; the reconciliation lemma
`deflNegSc_homologyMap_eq_deflationTateNeg_compatiblePair`
(`CFT/Duality/PresentationHomologyIso.lean`, deliverable of
`dual-3-2-2-2-1-3-3-2-1`) identifies that composite with
`ShortComplex.homologyMap (deflNegSc A C hVU n)`.  Chaining this with the
concrete-side `finiteLayerHomologyEquiv_homologyMap_deflNegSc`
(`CFT/Duality/ConcreteLayerTransition.lean`) discharges
`finiteLayerCompatSquare_neg` (`dual-3-2-2-2-1-3-3`). -/
theorem tateProfiniteTransition_hom_eq_homologyMap_deflNegSc (n : ℕ) [NeZero n]
    (hi : (-(n + 1 : ℤ)) ≤ 0) :
    (fun x => finiteLayerHomologyEquiv A C U (-(n + 1 : ℤ))
        ((tateProfiniteTransition (homRep A C) hVU (-(n + 1 : ℤ)) hi).hom x))
      = (fun x => finiteLayerHomologyEquiv A C U (-(n + 1 : ℤ))
          (ShortComplex.homologyMap (deflNegSc A C hVU n) x)) := by
  -- The two morphisms are equal on the nose; both fun bodies transport the same
  -- map through `finiteLayerHomologyEquiv`.
  have hkey : tateProfiniteTransition (homRep A C) hVU (-(n + 1 : ℤ)) hi
      = ShortComplex.homologyMap (deflNegSc A C hVU n) := by
    rw [tateProfiniteTransition_eq,
      deflation_apply_neg _ _ (-(n + 1 : ℤ)) hi n rfl,
      ← deflNegSc_homologyMap_eq_deflationTateNeg_compatiblePair]
  funext x
  rw [hkey]
  rfl

-- blueprint.tex profinite-cohom:deflation (compatibility square, degree ≤ -2)
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Compatibility square, degree `i ≤ -2`** (`dual-3-2-2-2-1-3-3`), stated for
`i = -(n+1)` with `n ≥ 1` (`NeZero n`). -/
theorem finiteLayerCompatSquare_neg (i : ℤ) (hi : i ≤ 0) (n : ℕ) (hmn : i = -(n + 1))
    [NeZero n] :
    (fun x => finiteLayerHomologyEquiv A C U i
        ((tateProfiniteTransition (homRep A C) hVU i hi).hom x))
      = (fun x => concreteLayerTransition A C hVU i hi
          (finiteLayerHomologyEquiv A C V i x)) := by
  -- Reduce to `i = -(n+1)` and chain the two halves of the bridge:
  -- the abstract side (`tateProfiniteTransition_hom_eq_homologyMap_deflNegSc`) and the
  -- concrete side (`finiteLayerHomologyEquiv_homologyMap_deflNegSc`) both meet at the
  -- homology map of the concrete chain map `deflNegSc A C hVU n`.
  subst hmn
  rw [tateProfiniteTransition_hom_eq_homologyMap_deflNegSc A C hVU n hi,
    finiteLayerHomologyEquiv_homologyMap_deflNegSc A C hVU n hi]

-- blueprint.tex profinite-cohom:deflation (compatibility square, all i ≤ 0)
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **The compatibility square** (`dual-3-2-2-2-1-3`, blueprint.tex
`profinite-cohom:deflation`).  For every `i ≤ 0` the concrete `Zⁱ/Bⁱ` transition
`concreteLayerTransition A C hVU i hi` induces the abstract deflation transition
`tateProfiniteTransition (homRep A C) hVU i hi` on the finite Tate layers,
transported along `finiteLayerHomologyEquiv`:

  `finiteLayerHomologyEquiv A C U i ∘ (tateProfiniteTransition (homRep A C) hVU i hi).hom`
    `= concreteLayerTransition A C hVU i hi ∘ finiteLayerHomologyEquiv A C V i`.

Assembled from the three degreewise clauses `finiteLayerCompatSquare_zero`
(`i = 0`), `finiteLayerCompatSquare_negOne` (`i = -1`),
`finiteLayerCompatSquare_neg` (`i ≤ -2`) by the same `i ≤ 0` case split used for
`deflation`.  This is what makes `concreteLayerTransition` faithful (it reduces
to `tateProfiniteTransition` on homology) and is consumed by `dual-3-2-2-2-3`. -/
theorem finiteLayerCompatSquare (i : ℤ) (hi : i ≤ 0) :
    (fun x => finiteLayerHomologyEquiv A C U i
        ((tateProfiniteTransition (homRep A C) hVU i hi).hom x))
      = (fun x => concreteLayerTransition A C hVU i hi
          (finiteLayerHomologyEquiv A C V i x)) := by
  match i, hi with
  | Int.ofNat 0, hi => exact finiteLayerCompatSquare_zero A C hVU hi
  | Int.ofNat (n + 1), hi => simp only [Int.ofNat_eq_natCast] at hi; omega
  | Int.negSucc 0, hi => exact finiteLayerCompatSquare_negOne A C hVU hi
  | Int.negSucc (n + 1), hi =>
      have hmn : (Int.negSucc (n + 1)) = -((n + 1 : ℕ) + 1) := by
        omega
      have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
      exact finiteLayerCompatSquare_neg A C hVU (Int.negSucc (n + 1)) hi (n + 1) hmn

end CFT.Duality
