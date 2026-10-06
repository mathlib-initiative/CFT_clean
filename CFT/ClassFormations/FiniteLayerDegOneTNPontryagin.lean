/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.FiniteLayerDegOneTNChar
import CFT.ClassFormations.HomLayerDegreeOneCoeffTransport
import CFT.ClassFormations.FiniteLayerPontryaginBridge

/-!
# Finite-layer degree-1 Tate–Nakayama, packaged onto the Pontryagin dual

This module assembles the finite-layer degree-1 Tate–Nakayama isomorphism at a
trivial-action open normal `U₀ ◁ G` (the `i = 1` regime of
`cf:nakayama-tate-profinite`) into the exact `AddEquiv`

```
  H¹(G ⧸ U₀, Hom(A,C)^{U₀}) ≃+
    Additive (PontryaginDual (Multiplicative (H¹(G ⧸ U₀, A^{U₀}))))
```

consumed by `class-formations-8-2`.  It is a `.trans` assembly of the three
independently-established pieces (no new mathematics):

* `homFixedLayerDegreeOneCoeffTransport` (`class-formations-8-2-3-2`): the
  coefficient-identification transport
  `H¹(G/U₀, Hom(A,C)^{U₀}) ≃+ Ĥ¹(G/U₀, Hom(A^{U₀},C^{U₀}))`;
* `finiteLayerDegOneTNCharacterModule` (`class-formations-8-2-3-1`): the finite
  Tate–Nakayama isomorphism in `CharacterModule` form
  `Ĥ¹(G/U₀, Hom(A^{U₀},C^{U₀})) ≃+ CharacterModule (Ĥ¹(G/U₀, A^{U₀}))`;
* `characterModulePontryaginDualAddEquiv` (`class-formations-8-2-3-3`): the
  finite-group bridge `CharacterModule M ≃+ Additive (PontryaginDual (Multiplicative M))`.

The A-side `Ĥ¹ ≅ H¹` identification (`tateCohomologyIsoGroupCohomology`, valid in
positive degree) is folded in via `CharacterModule.congr`, converting the
`CharacterModule` of `Ĥ¹(A^{U₀})` to the `CharacterModule` of the ordinary
`H¹(A^{U₀})` before the Pontryagin bridge.  Finiteness of `H¹(G/U₀, A^{U₀})`
(needed for the bridge) comes from `tn_nakayama_tate_finite` transported across
`tateCohomologyIsoGroupCohomology`.

## Deliverables

* `CFT.ClassFormations.finiteLayerDegOneTNPontryagin` — the stated `AddEquiv`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
  CFT.Foundations CFT.TateNakayama groupCohomology


namespace CFT.ClassFormations

/-- Contravariant `CharacterModule` congruence along an `AddEquiv`, built by
pointwise pre/post-composition of `AddMonoidHom`s.  We avoid `CharacterModule.congr`
(a `ℓ`-linear equiv, whose `.toAddEquiv` triggers the `CharacterModule` `Module ℤ`
diamond) and stay purely additive, matching the additive `.trans` chain. -/
noncomputable def charModAddCongr {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃+ Y) : CharacterModule X ≃+ CharacterModule Y where
  toFun f := f.comp e.symm.toAddMonoidHom
  invFun g := g.comp e.toAddMonoidHom
  left_inv f := by
    ext x
    simp only [AddMonoidHom.comp_apply]
    exact congrArg f (e.symm_apply_apply x)
  right_inv g := by
    ext y
    simp only [AddMonoidHom.comp_apply]
    exact congrArg g (e.apply_symm_apply y)
  map_add' f g := by
    ext x; rfl

section Layer

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Finiteness of the degree-1 A-side finite layer** `H¹(G ⧸ U₀, A^{U₀})`.
For a f.g. `ℤ`-free `A` and a formation module `C`, the finite quotient `G ⧸ U₀`
has finite degree-1 cohomology with the f.g. coefficients `A^{U₀}`.  Finiteness of
the Tate group `Ĥ¹` comes from `tn_nakayama_tate_finite`, transported to ordinary
`H¹` across `tateCohomologyIsoGroupCohomology`.  Exposed as a named lemma so that
both `finiteLayerDegOneTNPontryagin` and its coordinate-agreement consumers pick up
the *same* `Finite` instance (avoiding a costly instance-mismatch defeq check). -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1; A-side degree-1 finite layer is finite)
theorem finite_degOneALayer
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    {C : Rep ℤ G} (fm : FormationModule C) (U₀ : OpenNormalSubgroup G) :
    Finite (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) := by
  classical
  haveI : (U₀ : Subgroup G).Normal := U₀.isNormal'
  haveI hAnoeth : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2 <;>
      try (first | rfl | exact Subsingleton.elim _ _)
  have hFG := hAnoeth.noetherian
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2 (A.ρ.comp (U₀ : Subgroup G).subtype))
  haveI hfinA : Module.Finite ℤ (Rep.quotientToInvariants A (U₀ : Subgroup G)) := by
    convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
      (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp (U₀ : Subgroup G).subtype))).mpr hFG using 2 <;>
      try (first | rfl | exact Subsingleton.elim _ _)
  -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ` instance are
  -- over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the default since Mathlib #44219).
  haveI hATF : IsAddTorsionFree ↑A :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by convert (inferInstance : Module.IsTorsionFree ℤ A) using 2 <;> exact Subsingleton.elim _ _)
  haveI hTFA : Module.IsTorsionFree ℤ ↑A :=
    ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
      (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
  -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
  haveI hTF : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (U₀ : Subgroup G)) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  -- f.g. + torsion-free over the PID `ℤ` ⇒ free
  haveI hfreeA : Module.Free ℤ (Rep.quotientToInvariants A (U₀ : Subgroup G)) := Module.free_of_finite_type_torsion_free'
  have h21 : (2 : ℤ) - 1 = 1 := by norm_num
  haveI hfinTate : Finite (↥(tateCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1)) := by
    have := (CFT.TateNakayama.tn_nakayama_tate_finite (Rep.quotientToInvariants C (U₀ : Subgroup G))
      (fundamentalCocycleLayer fm U₀.toOpenSubgroup)
      (fm.isClassModule_fixed U₀.toOpenSubgroup)
      (fundamentalCocycleLayer_isFundamental fm U₀.toOpenSubgroup)
      (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1).2
    rwa [h21] at this
  exact Finite.of_equiv _
    (CFT.Foundations.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1).toLinearEquiv.toEquiv

/-- **Finite-layer degree-1 Tate–Nakayama onto the Pontryagin dual**
(`cf:nakayama-tate-profinite`, `i = 1` regime; `tn:nakayama-tate` at `G ⧸ U₀`).

For an open normal `U₀ ◁ G` acting trivially on the f.g. `ℤ`-free discrete
`G`-module `A` (so `A^{U₀} = A`), with `C` a formation module, the finite
Tate–Nakayama isomorphism at the finite quotient `G ⧸ U₀` in degree `i = 1`,
packaged as an `AddEquiv` onto the (discrete) Pontryagin dual of the A-side
finite layer:
`H¹(G/U₀, Hom(A,C)^{U₀}) ≃+ Additive (PontryaginDual (Multiplicative (H¹(G/U₀, A^{U₀}))))`.

Assembly (all pieces independently established):
`(8-2-3-2) ≫ (8-2-3-1) ≫ (Ĥ¹ ≅ H¹ CharacterModule congruence) ≫ (8-2-3-3)`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1); tn:nakayama-tate (Pontryagin form)
noncomputable def finiteLayerDegOneTNPontryagin
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    {C : Rep ℤ G} (fm : FormationModule C)
    (U₀ : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    letI : TopologicalSpace (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) := ⊥
    groupCohomology (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U₀ : Subgroup G)) 1 ≃+
      Additive (PontryaginDual (Multiplicative
        (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1))) := by
  classical
  haveI : (U₀ : Subgroup G).Normal := U₀.isNormal'
  -- `A^{U₀} = Rep.quotientToInvariants A U₀` is f.g. `ℤ`-free (same derivation as `finite_homFixedLayer`).
  haveI hAnoeth : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2 <;>
      try (first | rfl | exact Subsingleton.elim _ _)
  have hFG := hAnoeth.noetherian
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2 (A.ρ.comp (U₀ : Subgroup G).subtype))
  haveI hfinA : Module.Finite ℤ (Rep.quotientToInvariants A (U₀ : Subgroup G)) := by
    convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
      (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp (U₀ : Subgroup G).subtype))).mpr hFG using 2 <;>
      try (first | rfl | exact Subsingleton.elim _ _)
  -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ` instance are
  -- over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the default since Mathlib #44219).
  haveI hATF : IsAddTorsionFree ↑A :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by convert (inferInstance : Module.IsTorsionFree ℤ A) using 2 <;> exact Subsingleton.elim _ _)
  haveI hTFA : Module.IsTorsionFree ℤ ↑A :=
    ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
      (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
  -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
  haveI hTF : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A (U₀ : Subgroup G)) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  -- f.g. + torsion-free over the PID `ℤ` ⇒ free
  haveI hfreeA : Module.Free ℤ (Rep.quotientToInvariants A (U₀ : Subgroup G)) := Module.free_of_finite_type_torsion_free'
  -- Finiteness of the A-side finite layer `H¹(G/U₀, A^{U₀})`, factored out into the
  -- named lemma `finite_degOneALayer` so that coordinate-agreement consumers can pick
  -- up the *same* `Finite` instance for the Pontryagin-dual last leg.
  haveI hfinH : Finite (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) :=
    finite_degOneALayer A fm U₀
  letI : TopologicalSpace (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1) := ⊥
  -- The `.trans` assembly of the three pieces plus the A-side `Ĥ¹ ≅ H¹` congruence.
  exact
    (homFixedLayerDegreeOneCoeffTransport A C U₀ htriv).trans
      ((finiteLayerDegOneTNCharacterModule A fm U₀).trans
        ((charModAddCongr
            (CFT.Foundations.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1).toLinearEquiv.toAddEquiv).trans
          (characterModulePontryaginDualAddEquiv
            (groupCohomology (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1))))

end Layer

end CFT.ClassFormations
