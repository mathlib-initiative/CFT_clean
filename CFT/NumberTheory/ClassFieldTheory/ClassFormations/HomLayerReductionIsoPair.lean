/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomLayerProfiniteFinite

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup


/-!
# General-`U` coefficient-reduction matched-iso pair (profinite layer ≅ finite relative layer)

For a profinite group `G`, coefficients `C` with a `FormationModule` structure, a
discrete `G`-module `A` (finitely generated, `ℤ`-free), an open normal subgroup
`U`, an open normal `W ≤ U` acting **trivially** on `A` (`hW : IsFixedBy A W`,
i.e. `A^W = A`), and `i ≤ 0`, this file packages the **matched pair of reduction
isomorphisms** that reduce the profinite per-`U` Tate layers (the Hom-side and the
A-side) to the *finite* relative Tate layers over the finite quotient
`Γ = G ⧸ W`, `N := Ū = (U : Subgroup G).map (mk' W)`.

These are the iso analogs of the finiteness transfer
`ClassFieldTheory.homLayerCoeffReductionFinite`
(`CFT/ClassFormations/HomLayerCoeffReduction.lean`), on both sides, packaged as
group isomorphisms (`MulEquiv`) of the `Multiplicative` underlyings — the shape
consumed by the per-`U` Nakayama–Tate Pontryagin duality
`class-formations-8-1-1-1-2`.

## Main definitions

* `ClassFieldTheory.homLayerReductionMulEquiv` — the **Hom-side** reduction iso
    `Ĥⁱ(G/U, Hom(A,C)^U) ≃* Ĥⁱ(Γ/N, Hom(A^W, C^W)^N)`,
  the underlying `MulEquiv` of the exact `ModuleCat ℤ`-iso whose bijection
  `homLayerCoeffReductionFinite` uses, with the LHS in the layer-object type
  `(tateProfiniteDiagram ((Rep.ihom A).obj C) i hi).obj U`.

* `ClassFieldTheory.aSideLayerReductionMulEquiv` — the **A-side** reduction iso
    `H^{(2-i).toNat}(G/U, A^U) ≃* Ĥ^{2-i}(Γ/N, (A^W)^N)`,
  built from `A^U = (A^W)^{U/W}` (Noether's third-iso coefficient identification
  `infTransCoeffIso`) and the positive-degree comparison `Ĥ^{2-i} = H^{2-i}`
  (`tateCohomologyIsoGroupCohomology`, valid since `2 - i ≥ 2 ≥ 1` for `i ≤ 0`),
  with the ordinary-cohomology LHS in the layer-object type
  `(finiteLayerSystem A (2 - i).toNat).obj (op U)`.

Together these let `class-formations-8-1-1-1-2` conjugate the finite relative
Nakayama–Tate Pontryagin duality (`class-formations-8-1-1-1-2-1`) at
`Γ = G ⧸ W`, `N = Ū`, coefficients `A^W` (`= A`, since `W` acts trivially) and
`D = C^W = Rep.quotientToInvariants C W`, into the profinite per-`U` MulEquiv for all `U`.

This module lives in the `ClassFormations` part and imports no `CFT/Duality/`
module (avoiding the import cycle).
-/

@[expose] public section

open CategoryTheory Rep Opposite

namespace ClassFieldTheory

open ContinuousCohomology (IsDiscrete IsFixedBy tateProfiniteDiagram
  finiteLayerSystem)

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Hom-side coefficient-reduction iso, `MulEquiv` form** (`cf:nakayama-tate-profinite`,
general-`U` coefficient reduction; iso analog of `homLayerCoeffReductionFinite`).

For an open normal `W ≤ U` acting trivially on `A` (`hW : IsFixedBy A W`), the
underlying `MulEquiv` of the exact `ModuleCat ℤ`-iso
`tateCohomologyIsoOfCompatiblePair (quotientQuotientEquivQuotient W U hWU).symm
(homLayerCoeffReductionIso A C U W hW hWU).symm i` (whose bijection
`homLayerCoeffReductionFinite` uses), reducing the profinite Hom-side layer to the
finite relative Hom-side layer over `Γ = G ⧸ W`, `N = Ū`:
  `Ĥⁱ(G/U, Hom(A,C)^U) ≃* Ĥⁱ(Γ/N, Hom(A^W, C^W)^N)`.
The LHS is packaged in the layer-object type
`(tateProfiniteDiagram ((Rep.ihom A).obj C) i hi).obj U`. -/
-- blueprint.tex cf:nakayama-tate-profinite (Hom-side general-`U` coefficient reduction, iso form)
noncomputable def homLayerReductionMulEquiv
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (C : Rep ℤ G) (U W : OpenNormalSubgroup G)
    (hW : IsFixedBy A (W : Subgroup G)) (hWU : (W : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) (hi : i ≤ 0) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    Multiplicative ↥((tateProfiniteDiagram ((Rep.ihom A).obj C) i hi).obj U)
      ≃* Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
              (Rep.quotientToInvariants C (W : Subgroup G)))
            ((U : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))) := by
  letI : (U : Subgroup G).Normal := U.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  -- `ē : G ⧸ U ≃* (G ⧸ W) ⧸ Ū`, the inverse of Noether's third isomorphism.
  set e := (QuotientGroup.quotientQuotientEquivQuotient
    (W : Subgroup G) (U : Subgroup G) hWU).symm with he
  -- The compatible-pair coefficient iso, exactly as `homLayerCoeffReductionFinite`.
  have φ := homLayerCoeffReductionIso A C U W hW hWU
  -- `Ĥⁱ(Γ/N, Hom(A^W,C^W)^N) ≅ Ĥⁱ(G/U, Hom(A,C)^U)`; take `.symm` for the stated
  -- LHS = profinite per-`U` layer.
  exact AddEquiv.toMultiplicative
    (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ.symm i).symm.toLinearEquiv.toAddEquiv

/-- **A-side coefficient-reduction iso, `MulEquiv` form** (`cf:nakayama-tate-profinite`,
general-`U` coefficient reduction; A-side analog).

For an open normal `W ≤ U` acting trivially on `A` (`hW : IsFixedBy A W`), the
underlying `MulEquiv` of the `ModuleCat ℤ`-iso reducing the profinite A-side
ordinary-cohomology layer to the finite relative A-side Tate layer over
`Γ = G ⧸ W`, `N = Ū`:
  `H^{(2-i).toNat}(G/U, A^U) ≃* Ĥ^{2-i}(Γ/N, (A^W)^N)`.
It is the composite of the positive-degree comparison
`H^{(2-i).toNat}(G/U, A^U) ≅ Ĥ^{(2-i).toNat}(G/U, A^U)`
(`tateCohomologyIsoGroupCohomology`, since `2 - i ≥ 2 ≥ 1`), the degree relabel
`Ĥ^{(2-i).toNat} = Ĥ^{2-i}`, and the third-isomorphism relabel of the A-side layer
built from `A^U = (A^W)^{U/W}` (`infTransCoeffIso`).  The LHS is packaged in the
layer-object type `(finiteLayerSystem A (2 - i).toNat).obj (op U)`. -/
-- blueprint.tex cf:nakayama-tate-profinite (A-side general-`U` coefficient reduction, iso form)
noncomputable def aSideLayerReductionMulEquiv
    (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (U W : OpenNormalSubgroup G)
    (hWU : (W : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) (hi : i ≤ 0) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    Multiplicative ↥((finiteLayerSystem A (2 - i).toNat).obj (op U))
      ≃* Multiplicative ↥((_root_.tateCohomologyFunctor (2 - i)).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
            ((U : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))) := by
  letI : (U : Subgroup G).Normal := U.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  haveI : NeZero (2 - i).toNat := ⟨by omega⟩
  have hdeg : ((2 - i).toNat : ℤ) = 2 - i := by omega
  -- Positive-degree comparison `H^{(2-i).toNat}(G/U, A^U) ≅ Ĥ^{(2-i).toNat}(G/U, A^U)`.
  let g1 := (TateCohomology.tateCohomologyIsoGroupCohomology
    (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i).toNat).symm
  -- Degree relabel `Ĥ^{(2-i).toNat} = Ĥ^{2-i}`.
  let gcast : tateCohomology (Rep.quotientToInvariants A (U : Subgroup G))
        ((2 - i).toNat : ℤ)
      ≅ tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) (2 - i) :=
    eqToIso (by rw [hdeg])
  -- Third-isomorphism relabel: `Ĥ^{2-i}(Γ/N, (A^W)^N) ≅ Ĥ^{2-i}(G/U, A^U)`.
  let g2 := TateCohomology.tateCohomologyIsoOfCompatiblePair
    (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (U : Subgroup G) hWU).symm
    (TateCohomology.infTransCoeffIso A (W : Subgroup G) (U : Subgroup G) hWU) (2 - i)
  -- Assemble `H^{(2-i).toNat}(G/U, A^U) ≅ Ĥ^{2-i}(Γ/N, (A^W)^N)`.
  let iso := g1 ≪≫ gcast ≪≫ g2.symm
  exact AddEquiv.toMultiplicative iso.toLinearEquiv.toAddEquiv

end ClassFieldTheory
