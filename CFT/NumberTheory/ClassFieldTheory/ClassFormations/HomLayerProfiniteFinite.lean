/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomLayerCoeffReduction

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeHomTN

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerDeflation

public import CFT.RepresentationTheory.Homological.ContCohomology.TopologyFiniteLayers


/-!
# Finiteness of all internal-hom finite layers `Θⁱ(G/U, Hom(A,C)^U)`

Final assembly of `cf:nakayama-tate-profinite` (finiteness of the finite layers).
For a profinite group `G`, a discrete `G`-module `A` that is finitely generated
and `ℤ`-free, coefficients `C` with a `FormationModule` structure, and `i ≤ 0`,
**every** finite layer `Θⁱ(G/U, Hom(A,C)^U)` is finite — for *all* open normal
`U`, not merely the cofinal trivial-action ones.

## Route (blueprint `cf:nakayama-tate-profinite`, general-`U` extension)

The direct finite Tate–Nakayama argument (`finite_homFixedLayer`) only closes the
cofinal layers where `U` acts trivially on `A`.  For a general `U` we reduce to a
*finite* group:

1. Choose an open normal `W ≤ U` acting trivially on `A` (`exists_openNormal_isFixedBy`
   for `A`, intersected with `U`), so `A^W = A`.
2. The coefficient-reduction iso identifies the profinite layer `Hom(A,C)^U` with
   the relative Hom layer `Θⁱ(Γ/N, Hom(A, C^W)^N)` over the **finite** group
   `Γ = G ⧸ W`, `N = U/W`; its finiteness transfers via
   `homLayerCoeffReductionFinite`.
3. That finite relative layer is finite by `finite_relativeHomFixedLayer` (the
   relative finite Nakayama–Tate finiteness), applied to the finite group
   `Γ = G ⧸ W`, the f.g. `ℤ`-free module `A^W`, and the deflated formation module
   `C^W = Rep.quotientToInvariants C W` (`formationModule_fixed`).

Quantifying over all `U` gives
`ContinuousCohomology.TateProfiniteLayersFinite ((Rep.ihom A).obj C) i hi`.

This module lives in the `ClassFormations` part and imports no `CFT/Duality/`
module (avoiding the import cycle).
-/

@[expose] public section

open CategoryTheory Rep

namespace ClassFieldTheory

open ContinuousCohomology
  (IsDiscrete IsFixedBy TateProfiniteLayersFinite exists_openNormal_isFixedBy
    tateProfiniteDiagram)

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **The fixed points of a f.g. `ℤ`-free module are f.g. and `ℤ`-free.**  For a normal
subgroup `W`, the invariants `A^W = Rep.quotientToInvariants A W` of a finitely generated,
`ℤ`-free `G`-module `A` are finitely generated (a submodule over the Noetherian ring `ℤ`)
and `ℤ`-free (f.g. and torsion-free over the PID `ℤ`). -/
-- blueprint.tex cf:nakayama-tate-profinite (finiteness of the finite layers: `A^W` f.g. free)
theorem finite_free_quotientToInvariants (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (W : Subgroup G) [W.Normal] :
    Module.Finite ℤ (Rep.quotientToInvariants A W) ∧
      Module.Free ℤ (Rep.quotientToInvariants A W) := by
  -- `A^W` is finitely generated over `ℤ` (submodule of the f.g. `A` over the
  -- Noetherian ring `ℤ`); same diamond bridge as `finite_homFixedLayer`.
  have hAnoeth : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2
  have hFG := hAnoeth.noetherian
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
      (A.ρ.comp W.subtype))
  have hfinA : Module.Finite ℤ (Rep.quotientToInvariants A W) := by
    convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
      (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp W.subtype))).mpr hFG using 2
    exact Subsingleton.elim _ _
  -- `A^W` is `ℤ`-free (f.g. torsion-free over the PID `ℤ`).
  -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ`
  -- instance are over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the default
  -- since Mathlib #44219).
  have hATF : IsAddTorsionFree ↑A :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by convert (inferInstance : Module.IsTorsionFree ℤ A) using 2
          exact Subsingleton.elim _ _)
  have hTFA : Module.IsTorsionFree ℤ ↑A :=
    ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
      (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
  -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
  have hTF : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A W) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  -- f.g. + torsion-free over the PID `ℤ` ⇒ free
  exact ⟨hfinA, Module.free_of_finite_type_torsion_free'⟩

/-- **Finiteness of a single internal-hom finite Tate layer, every degree**
(`cf:nakayama-tate-profinite`, finiteness of the finite layers; degree-general
form).  For a profinite group `G`, a discrete `G`-module `A` finitely generated
and `ℤ`-free, coefficients `C` with a `FormationModule` structure, an **arbitrary**
degree `i : ℤ`, and any open normal `U`, the finite Tate layer
`Θⁱ(G/U, Hom(A,C)^U)` is finite.

The general-`U` reduction is identical to the `i ≤ 0` sibling
`tateProfiniteLayersFinite_homRep`, but the degree restriction has been removed:
the relative finite Nakayama–Tate finiteness `finite_relativeHomFixedLayer` and
the coefficient-reduction transfer `homLayerCoeffReductionFinite` are both
degree-free (finite Nakayama–Tate `tn_nakayama_tate_finite` is finite in every
degree).  Positive degrees `i ≥ 1` feed the internal-hom finiteness needed by the
colimit-side layer duality `cf:nakayama-tate-profinite` (`i ≥ 2`). -/
-- blueprint.tex cf:nakayama-tate-profinite (finiteness of the finite layers, all `U`, all `i`).
theorem finite_tateLayer_homRep
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
    {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ) (U : OpenNormalSubgroup G) :
    Finite ((_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U : Subgroup G))) := by
  classical
  -- Step 1: an open normal `W₀` with `A^{W₀} = A`, then `W := U ⊓ W₀ ≤ U`.
  obtain ⟨W₀, hW₀⟩ := exists_openNormal_isFixedBy A hA
    (by convert (inferInstance : Module.Finite ℤ A) using 2; exact Subsingleton.elim _ _)
  set W : OpenNormalSubgroup G := U ⊓ W₀ with hWdef
  have hWU : (W : Subgroup G) ≤ (U : Subgroup G) := inf_le_left
  have hW : IsFixedBy A (W : Subgroup G) := hW₀.mono inf_le_right
  -- Step 2: transfer finiteness from the finite relative layer over `Γ = G ⧸ W`.
  refine homLayerCoeffReductionFinite A C U W hW hWU i ?_
  -- Step 3: the finite relative layer is finite by relative Nakayama–Tate.
  -- Instances for the finite discrete quotient group `Γ = G ⧸ W`.
  let : (W : Subgroup G).Normal := W.isNormal'
  let : (U : Subgroup G).Normal := U.isNormal'
  have : Finite (G ⧸ (W : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (W : Subgroup G) W.isOpen
  let : Fintype (G ⧸ (W : Subgroup G)) := Fintype.ofFinite _
  have : DiscreteTopology (G ⧸ (W : Subgroup G)) :=
    QuotientGroup.discreteTopology W.toOpenSubgroup.isOpen
  let : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
  -- `N = Ū = U/W` is normal in `Γ`.
  have : ((U : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map U.isNormal' _ (QuotientGroup.mk'_surjective _)
  -- `A^W` is finitely generated and `ℤ`-free.
  obtain ⟨hfinA, hfreeA⟩ := finite_free_quotientToInvariants A (W : Subgroup G)
  -- Relative finite Nakayama–Tate finiteness over the finite group `Γ = G ⧸ W`,
  -- with the deflated formation module `C^W = Rep.quotientToInvariants C W`.
  exact finite_relativeHomFixedLayer
    ((U : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))
    (Rep.quotientToInvariants A (W : Subgroup G))
    (formationModule_fixed (W : Subgroup G) fm) i

/-- **Finiteness of all internal-hom finite layers** (`cf:nakayama-tate-profinite`,
finiteness of the finite layers).  For a profinite group `G`, a discrete `G`-module
`A` finitely generated and `ℤ`-free, coefficients `C` with a `FormationModule`
structure, and `i ≤ 0`, every finite layer `Θⁱ(G/U, Hom(A,C)^U)` is finite.  Thin
wrapper over the degree-general `finite_tateLayer_homRep`. -/
-- blueprint.tex cf:nakayama-tate-profinite (finiteness of the finite layers, all `U`).
theorem tateProfiniteLayersFinite_homRep
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
    {C : Rep ℤ G} (fm : FormationModule C) (i : ℤ) (hi : i ≤ 0) :
    TateProfiniteLayersFinite ((Rep.ihom A).obj C) i hi :=
  fun U => finite_tateLayer_homRep A hA fm i U

end ClassFieldTheory
