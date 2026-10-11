/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchHfixCFreeDefs


/-!
# Honest (hfixC-free) STEP-A orientation pin for the nonpos primal deflation match
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-1-1-3-A`)

This module PINS and EXPORTS the exact orientation of the honest, `IsFixedBy C`-free
STEP-A of the nonpos primal deflation match assembly `…-3-3-1-1-3`, so that the
PRE/POST reconcile lemmas (`…-2-1` / `…-2-2`) can be stated on the same shape and
so the `-3` assembly can consume a single, agreed-upon deflation-transport shape.

## Why STEP-A is a SQUARE, not a factorization (verified finding)

The Route-1 STEP-A
(`cofinalNonposHomSideLayerResidualPrimalMatch`,
`CofinalLayerHomTNNonposResidualPrimalMatch.lean` ~968) rewrites the abstract
quotient deflation on the reduced Hom layer

  `deflation (res q̄ (ihom Apar Cpar)) q̄.ker`

as a *sandwich* of `deflation (ihom A^W C^W) (quotOfQuot W V)` via
`deflation_compatiblePair_naturality_general`, which requires an **iso** coefficient
relabel `φ` (`residualNonposHomCollapseCoeffIso`, needs `hfixC`).

Honestly (child `-1-1` FINDING 1), the collapse coefficient relabel is only a
**morphism** `residualNonposHomCollapseCoeffMor : res q̄ (ihom Apar Cpar) ⟶
res e (ihom A^W C^W)` (`e = cofinalResidualQuotientEquiv W`), because its C-slot is
the non-invertible inclusion `C^V ↪ C^W`.  A non-invertible coefficient morphism
does **not** yield a factorization of `deflation (res q̄ …)`; the honest STEP-A is
therefore the plain coefficient-naturality **SQUARE** of `deflation`
(`deflation_naturality`, SAME group `Q_W`) composed with the pure group-relabel
`CP(e, Iso.refl)` (`deflation_compatiblePair_naturality_general` at `φ = Iso.refl`):

  `deflation (res q̄ M') q̄.ker ≫ (Ĥⁱ).map (φ^{q̄.ker})`
    = (Ĥⁱ).map φ ≫ CP(e, refl).inv ≫ deflation (ihom A^W C^W) (quotOfQuot) ≫ CP(eQ, refl).hom`

with `M' = ihom Apar Cpar`, `φ = residualNonposHomCollapseCoeffMor`,
`φ^{q̄.ker} = (quotientToInvariantsFunctor q̄.ker).map φ`, `eQ =
residualNonposHomQuotEquiv`.  The image `φ^{q̄.ker}` sits on the deflation-**output**
(target) side; `φ` on the deflation-**input** (source) side.  This is exactly the
DIRECTION mismatch that the POST task `…-2-2` recorded: the honest transport runs the
`.inv` direction of the Route-1 iso.

## Exported orientation

`nonposHomHfixCFreeDeflInputTransport` (τ_in): the honest **deflation-INPUT** transport
(source side; the target that PRE `…-2-1` must land on), of type

  `Ĥⁱ(res q̄ (ihom Apar Cpar)) ⟶ Ĥⁱ(ihom A^W C^W)`,

with the fixed composite

  `(Ĥⁱ).map (residualNonposHomCollapseCoeffMor …)`
    `≫ CP(cofinalResidualQuotientEquiv W, Iso.refl (res e (ihom A^W C^W))).inv`.

The honest **deflation-OUTPUT** transport (target side; POST `…-2-2`'s target) is
the reversed-orientation composite
`(Ĥⁱ).map (residualNonposHomLayerCompatMor …) ≫ CP(residualNonposHomQuotEquiv V W hVW,
Iso.refl (res eQ (Rep.quotientToInvariants (ihom A^W C^W) (quotOfQuot W V)))).inv`
running `Ĥⁱ(Rep.quotientToInvariants (res q̄ (ihom Apar Cpar)) q̄.ker) ⟶
Ĥⁱ(Rep.quotientToInvariants (ihom A^W C^W) (quotOfQuot W V))`, i.e. it sits on the deflation-source
image `φ^{q̄.ker}` side (see the SQUARE above), NOT following `deflation (ihom A^W C^W)`.
This asymmetry — input transport is a clean pre-composition, output transport is the
image of the layer-compat morphism trapped on the source side of the square — is the
co-verified shape PRE/POST must be stated against.

CONSTRAINTS.  Compile with `lake build`; no new axioms; no `IsFixedBy C` consumption;
`ClassFormations`-local; `[Module.Finite ℤ A]`, `[Module.Free ℤ A]`.  Coeff reps
pinned to universe 0.  The residual STEP-A square proof is deferred to
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-1-1-3-A-1`.
-/

@[expose] public section

open CategoryTheory Rep ContinuousCohomology

namespace ClassFieldTheory

open TateCohomology (tateCohomologyIsoOfCompatiblePair)

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep.{0, 0, 0} ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]

/-- **Honest (hfixC-free) deflation-INPUT transport** (τ_in), the source-side
orientation of the honest STEP-A that the PRE reconcile lemma `…-2-1` must land on.
It is the honest collapse-coefficient morphism transport followed by the pure
group-relabel `CP(e, refl).inv` collapsing `res e (ihom A^W C^W)` to `ihom A^W C^W`:

  `Ĥⁱ(res q̄ (ihom Apar Cpar))  ⟶  Ĥⁱ(ihom A^W C^W)`.

This is the clean deflation-input leg of the honest STEP-A SQUARE (see module
docstring); PRE `…-2-1` reconciles the source `eL_W`/`f1_W`/`Ce_id` prefix into it. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — honest hfixC-free deflation-input transport
noncomputable def nonposHomHfixCFreeDeflInputTransport (i : ℤ)
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : Fintype (G ⧸ (W : Subgroup G)) := Fintype.ofFinite _
    letI : Fintype ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
    (_root_.tateCohomologyFunctor i).obj
        (Rep.res (cofinalNonposReducedQuot V W hVW)
          ((Rep.ihom
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))) ⟶
      (_root_.tateCohomologyFunctor i).obj
        ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
            (Rep.quotientToInvariants C (W : Subgroup G))) :=
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : Fintype (G ⧸ (W : Subgroup G)) := Fintype.ofFinite _
  letI : Fintype ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
  (_root_.tateCohomologyFunctor i).map (residualNonposHomCollapseCoeffMor A C V W hVW hfixA) ≫
    (tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W)
      (Iso.refl (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
        ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
            (Rep.quotientToInvariants C (W : Subgroup G))))) i).inv

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] [Module.Free ℤ A] in
/-- **Honest (hfixC-free) STEP-A coefficient-naturality SQUARE of the reduced-Hom-layer
deflation.**  Because the honest collapse coefficient relabel is only a MORPHISM
`φ = residualNonposHomCollapseCoeffMor : res q̄ (ihom Apar Cpar) ⟶ res e (ihom A^W C^W)`
(not the Route-1 iso, which needs `hfixC`), the honest STEP-A is the plain
coefficient-naturality square of `deflation` over the SAME group `Q_W` at the layer
`q̄.ker` (`deflation_naturality`), NOT a factorization.  The image of `φ` on the
`q̄.ker`-fixed points, `(Rep.quotientToInvariantsFunctor q̄.ker).map φ`, sits on the
deflation-OUTPUT (target) side; `φ` itself on the deflation-INPUT (source) side.
This is the exact orientation the honest PRE/POST reconcile lemmas must respect. -/
-- blueprint.tex profinite-cohom:deflation — honest hfixC-free STEP-A naturality square
theorem nonposHomHfixCFreeDeflStepANatSquare (i : ℤ) (hi : i ≤ 0)
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : Fintype (G ⧸ (W : Subgroup G)) := Fintype.ofFinite _
    letI : Fintype ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
    letI : Fintype ↥(cofinalNonposReducedQuot V W hVW).ker := Fintype.ofFinite _
    ContinuousCohomology.deflation
          (Rep.res (cofinalNonposReducedQuot V W hVW)
            ((Rep.ihom
                (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                  ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))))
          (cofinalNonposReducedQuot V W hVW).ker i hi
        ≫ (_root_.tateCohomologyFunctor i).map
            ((Rep.quotientToInvariantsFunctor (k := ℤ) (cofinalNonposReducedQuot V W hVW).ker).map
              (residualNonposHomCollapseCoeffMor A C V W hVW hfixA))
      = (_root_.tateCohomologyFunctor i).map
            (residualNonposHomCollapseCoeffMor A C V W hVW hfixA)
          ≫ ContinuousCohomology.deflation
            (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
              ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
                  (Rep.quotientToInvariants C (W : Subgroup G))))
            (cofinalNonposReducedQuot V W hVW).ker i hi := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : Fintype (G ⧸ (W : Subgroup G)) := Fintype.ofFinite _
  let : Fintype ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
  let : Fintype ↥(cofinalNonposReducedQuot V W hVW).ker := Fintype.ofFinite _
  exact ContinuousCohomology.deflation_naturality
    (residualNonposHomCollapseCoeffMor A C V W hVW hfixA)
    (cofinalNonposReducedQuot V W hVW).ker i hi

end ClassFieldTheory
