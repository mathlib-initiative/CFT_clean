/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateDeltaZeroConcrete

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeTargetTopology


/-!
# Part 9: continuity of the degree-`0` invariants → `Ĥ⁰` tie map

Standalone, generic-`k` companion to `SeamCompactLayer.lean`.  This module proves
the layer-`W` **tie continuity**

  `m ↦ tateH0ToTateZero (H0Iso.inv ((invariantsOfInvariantsEquiv A W).symm m))`

is continuous from the compact-Hausdorff invariants topology `invariantsTopology
hlc` on `A^G` to the finite-layer whole-layer topology `wholeLayerTopology hlc W 0`
on `Ĥ⁰(G/W, A^W)`.

It is kept **generic over `k`** (not specialised to `ℤ`) precisely so that the
invariants submodules resolve to `Submodule.module` — the carrier the
profinite-cohomology `k`-module presentation machinery (`tateCohomologyZeroIso`,
`normSubmodule`, `invariantsOfInvariantsEquiv`) was elaborated with.  Restating
these types freshly at `k = ℤ` makes `AddCommGroup.toIntModule` compete with
`Submodule.module`, triggering the `Module ℤ` diamond on the invariants
submodules; keeping the proof generic sidesteps that entirely.  The `ℤ`-specific
consumer `seamCompactProj_layerW_continuous` in `SeamCompactLayer.lean`
instantiates this lemma (whose statement's underlying map is defeq to the
`layerInvariant`-based tie via the `invariantsOfInvariantsAddEquiv` shadow).

Route (the profinite-base analogue of the target-topology tie in
`unSnakeTargetLayerToTateZero_continuous`, `TateLESBoundaryZeroSnakeTargetTopology.lean`):
via the presentation bridge `H0Iso_inv_comp_tateH0ToTateZero` the tie is
`(tateCohomologyZeroIso B).inv ∘ mkQ ∘ (invariantsOfInvariantsEquiv A W).symm`
(`B = Rep.quotientToInvariants A W`); the inverse presentation iso is continuous by the
compact→T2 homeomorphism inversion of `continuous_tateCohomologyZeroIso_hom_wholeLayer`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Layer-`W` tie continuity** (blueprint.tex cf:tate-les-lc(iii)).  The degree-`0`
tie `m ↦ tateH0ToTateZero (H0Iso.inv ((invariantsOfInvariantsEquiv A W).symm m))`
(i.e. `A^G → Ĥ⁰(G/W, A^W)`) is continuous from `invariantsTopology hlc` to
`wholeLayerTopology hlc W 0`. -/
-- blueprint.tex cf:tate-les-lc(iii) (layer-`W` invariants → Ĥ⁰ tie continuity)
-- Long proof (≈71 lines, PORT_STANDARD rule 7).  Necessary?  Yes: continuity of the inverse of
-- the presentation `tateCohomologyZeroIso` comes from compact → T2, so the quotient topology
-- on `(A^W)^{G/W} / N` must be shown Hausdorff (closedness of the norm submodule transported
-- along `invariantsOfInvariantsEquiv`), and the target map must be matched with
-- `inv ∘ mkQ` by the presentation bridge `H0Iso_inv_comp_tateH0ToTateZero`.  Extraction: the
-- 20-line membership argument for the transported norm submodule is now one `rw` through
-- `normSubmodule_map_eq` and `Set.preimage_image_eq`; the rest is specific `@`-topology
-- plumbing with one user.  Strategy: direct, not circular.
theorem tateZeroInvariantsTie_continuous (A : Rep k G) (hlc : IsLevelCompact A)
    (W : OpenNormalSubgroup G) :
    @Continuous _ _ (invariantsTopology hlc)
      (wholeLayerTopology hlc W 0)
      (fun m => (TateCohomology.tateH0ToTateZero (Rep.quotientToInvariants A (W : Subgroup G))).hom
        ((groupCohomology.H0Iso (Rep.quotientToInvariants A (W : Subgroup G))).inv.hom
          ((invariantsOfInvariantsEquiv A (W : Subgroup G)).symm m))) := by
  have : (W : Subgroup G).Normal := W.isNormal'
  set B := Rep.quotientToInvariants A (W : Subgroup G) with hBdef
  set hlcB := interLevelCompact A W hlc with hhlcB
  let tI : TopologicalSpace (invariants A.ρ) := invariantsTopology hlc
  let tB : TopologicalSpace (invariants B.ρ) := invariantsTopology hlcB
  let tNorm : TopologicalSpace (invariants B.ρ ⧸ normSubmodule B) :=
    TopologicalSpace.coinduced ⇑(normSubmodule B).mkQ tB
  let twhole : TopologicalSpace ((_root_.tateCohomologyFunctor 0).obj B) :=
    wholeLayerTopology hlc W 0
  have hcompact : @CompactSpace _ twhole := wholeLayerTopology_compactSpace hlc W 0
  -- `tNorm` is Hausdorff: the quotient of the compact-Hausdorff invariants group of
  -- `B` by the closed submodule `normSubmodule B`, whose closedness transports across
  -- the `invariantsOfInvariantsEquiv` homeomorphism from the closed denominator
  -- `N_{G/W}(A)^W ∩ A^G` (`tateZeroDenom_isClosed`).
  have hT2 : @T2Space _ tNorm := by
    have hcompA : @CompactSpace _ tI := invariants_compactSpace hlc
    have hT2B : @T2Space _ tB := invariants_t2Space hlcB
    have hAGB : @IsTopologicalAddGroup _ tB _ := invariants_topologicalAddGroup hlcB
    have hincl : @Continuous _ _ tI tB
        ⇑(invariantsOfInvariantsEquiv A (W : Subgroup G)).symm :=
      continuous_invariantsInclToFixed_base A hlc W
    let e : invariants A.ρ ≃ invariants B.ρ :=
      (invariantsOfInvariantsEquiv A (W : Subgroup G)).symm.toEquiv
    have hcont_e : @Continuous _ _ tI tB ⇑e := hincl
    let homeo : @Homeomorph _ _ tI tB := hcont_e.homeoOfEquivCompactToT2
    have hE : @Continuous _ _ tB tI
        ⇑(invariantsOfInvariantsEquiv A (W : Subgroup G)) := homeo.symm.continuous
    have hRHSclosed : @IsClosed _ tI
        (SetLike.coe ((normImage A W).comap (invariants A.ρ).subtype)) :=
      tateZeroDenom_isClosed hlc W
    have hpre : SetLike.coe (normSubmodule B)
        = ⇑(invariantsOfInvariantsEquiv A (W : Subgroup G)) ⁻¹'
            (SetLike.coe ((normImage A W).comap (invariants A.ρ).subtype)) := by
      rw [← normSubmodule_map_eq A W, Submodule.map_coe, LinearEquiv.coe_toLinearMap,
        Set.preimage_image_eq _ (invariantsOfInvariantsEquiv A (W : Subgroup G)).injective]
    have hclosed : @IsClosed _ tB (SetLike.coe (normSubmodule B)) := by
      rw [hpre]; exact hRHSclosed.preimage hE
    have h3 := @Submodule.t3_quotient_of_isClosed k (invariants B.ρ) _ _ _ tB
        (normSubmodule B) _ hclosed
    exact @T25Space.t2Space _ _ (@T3Space.t25Space _ _ h3)
  -- Invert the forward presentation continuity via compact → T2.
  have hhom : @Continuous _ _ twhole tNorm ⇑(tateCohomologyZeroIso B).hom :=
    continuous_tateCohomologyZeroIso_hom_wholeLayer (A := A) (V := W) hlc W
  let epres : ((_root_.tateCohomologyFunctor 0).obj B) ≃
      (invariants B.ρ ⧸ normSubmodule B) :=
    { toFun := ⇑(tateCohomologyZeroIso B).hom
      invFun := ⇑(tateCohomologyZeroIso B).inv
      left_inv := fun x => by
        rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
      right_inv := fun x => by
        rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply] }
  have hinvcont : @Continuous _ _ tNorm twhole ⇑(tateCohomologyZeroIso B).inv :=
    @Continuous.continuous_symm_of_equiv_compact_to_t2 _ _ twhole tNorm hcompact hT2
      epres hhom
  have hmkI : @Continuous _ _ tB tNorm ⇑(normSubmodule B).mkQ := continuous_coinduced_rng
  have hincl2 : @Continuous _ _ tI tB
      ⇑(invariantsOfInvariantsEquiv A (W : Subgroup G)).symm :=
    continuous_invariantsInclToFixed_base A hlc W
  have hψ : @Continuous _ _ tI twhole
      (fun m => ⇑(tateCohomologyZeroIso B).inv
        ((normSubmodule B).mkQ ((invariantsOfInvariantsEquiv A (W : Subgroup G)).symm m))) :=
    hinvcont.comp (hmkI.comp hincl2)
  refine hψ.congr (fun m => ?_)
  -- Presentation bridge: `tateH0ToTateZero ∘ H0Iso.inv = tateZeroπ = inv ∘ mkQ`.
  have hbridge := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (ContinuousCohomology.H0Iso_inv_comp_tateH0ToTateZero B))
    ((invariantsOfInvariantsEquiv A (W : Subgroup G)).symm m)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hbridge
  rw [hbridge]
  simp only [ContinuousCohomology.tateZeroπ, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    LinearMap.comp_apply]

end ClassFieldTheory
