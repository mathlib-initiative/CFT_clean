/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosResidualCoeffTransport

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNTAsideTransport


/-!
# Tate-level factorization of `coeffTransportTate` (`Ttate`) into elementary transports

The residual-coefficient-clause final assembly must rewrite `E_K (Ttate z)` —
the K-native residual NT equiv applied to the Tate-level coefficient transport of
`z` — using the two landed transport-naturality lemmas, which are phrased in terms
of the elementary transport maps `classModuleTateHomMap` / `coeffModuleTateHomMap`.
For that, the Tate-level transport `Ttate = coeffTransportTate` must be exposed as
the composite of those elementary maps.

This module supplies exactly that factorization:

    Ttate = coeffModuleTateHomMap (residualCoeffReconIsoA …).symm
              ∘ classModuleTateHomMap (residualCoeffReconIsoC …)

matching `ihomCongr eA eB = (Rep.ihom A₁).map eB.hom ≫ (pre eA.hom).app B₂` under
the Tate cohomology functor: the class factor is the covariant
`(Rep.ihom A₁).map eB.hom` in the second `Rep.ihom` slot, and the A-module factor
is the contravariant `((internalHom.mapIso eA.op).app B₂).inv = (pre eA.inv).app B₂`
in the first slot — hence the `.symm` on `residualCoeffReconIsoA`.

## Reuse

Pure bookkeeping over the landed
`coeffTransportTate` / `coeffTransportIso` / `ihomCongr`
(`CofinalLayerHomTNPosResidualCoeffTransport`), the transport maps
`classModuleTateHomMap` (`NakayamaTateNonposResidualNTRecon`) and
`coeffModuleTateHomMap` (`ResidualNTAsideTransport`), and the reconciliation isos
`residualCoeffReconIsoA` / `residualCoeffReconIsoC`
(`CofinalLayerHomTNPosResidualNTRecon`).  `ClassFormations`-local (no
`CFT/Duality/` import).
-/

@[expose] public section

open CategoryTheory Rep MonoidalClosed Opposite

namespace ClassFieldTheory

open ContinuousCohomology (IsDiscrete IsFixedBy)

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Route-2 morphism form of `coeffTransportTate_hom_factor`.**  The Tate-level
coefficient transport MORPHISM `Ttate = coeffTransportTateMor` (carrying only
`hAU`) factors, on elements, as the covariant class-module MORPHISM transport
`classModuleTateHomMapMor (residualCoeffReconMorphismC …)` (the honest forward
C-side morphism from the route-2 core primitive `-3-4-2-1`, over the res-`q̄`
A-module), followed by the contravariant A-module transport
`coeffModuleTateHomMap (residualCoeffReconIsoA …).symm` (over the K-native class
module).

This is the exact analogue of `coeffTransportTate_hom_factor` with the covariant
factor `classModuleTateHomMap (residualCoeffReconIsoC …)` (`.hom` of an iso)
replaced by `classModuleTateHomMapMor (residualCoeffReconMorphismC …)` (a `.map`
of a morphism); the A-module factor and `.symm` are unchanged.  Proof route is
identical: `ihomCongrMor = (Rep.ihom A₁).map fB ≫ (pre eA.hom).app B₂` transported
through `Ĥⁱ(Q_K, -)`, split by `Functor.map_comp`.  Drops `hfixC`. -/
-- blueprint.tex tn:nakayama-tate (Hom form) — Ttate morphism factors as class(mor) ∘ A-module
-- transport
theorem coeffTransportTateMor_hom_factor
    (A C : Rep ℤ G) (U K : OpenNormalSubgroup G)
    (hUK : (K : Subgroup G) ≤ (U : Subgroup G))
    (hfixA : IsFixedBy A (U : Subgroup G)) (i : ℤ)
    (hFK : Finite (G ⧸ (K : Subgroup G))) :
    letI : (U : Subgroup G).Normal := U.isNormal'
    letI : (K : Subgroup G).Normal := K.isNormal'
    letI : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
    haveI : Finite ((G ⧸ (K : Subgroup G)) ⧸
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G)))) :=
      Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
    letI : Fintype ((G ⧸ (K : Subgroup G)) ⧸
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G)))) :=
      Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (K : Subgroup G)) ⧸
        ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G)))) :=
      Classical.decEq _
    ∀ (x : ↥(tateCohomology
        ((Rep.ihom (Rep.res (homReducedQuot U K U K hUK hUK)
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))).obj
          (Rep.res (homReducedQuot U K U K hUK hUK)
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
              ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))))) i)),
    (coeffTransportTateMor A C U K hUK hfixA i).hom x
      = (coeffModuleTateHomMap
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (K : Subgroup G))
              ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))))
            (residualCoeffReconIsoA A U K hUK hfixA).symm i).hom
          ((classModuleTateHomMapMor (residualCoeffReconMorphismC C U K hUK)
              (Rep.res (homReducedQuot U K U K hUK hUK)
                (Rep.quotientToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
                  ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))))) i).hom x) := by
  let : (U : Subgroup G).Normal := U.isNormal'
  let : (K : Subgroup G).Normal := K.isNormal'
  let : ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G))).Normal :=
    Subgroup.Normal.map (K).isNormal' _ (QuotientGroup.mk'_surjective _)
  have : Finite ((G ⧸ (K : Subgroup G)) ⧸
      ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G)))) :=
    Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  let : Fintype ((G ⧸ (K : Subgroup G)) ⧸
      ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G)))) :=
    Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (K : Subgroup G)) ⧸
      ((K : Subgroup G).map (QuotientGroup.mk' (K : Subgroup G)))) :=
    Classical.decEq _
  intro x
  -- `Ttate x = (Ĥⁱ(Q_K,-).map T) x` where `T = coeffTransportMor = ihomCongrMor eA fB`.
  change ((_root_.tateCohomologyFunctor i).map
      (coeffTransportMor A C U K hUK hfixA)).hom x = _
  -- Unfold `T = (Rep.ihom A₁).map fB ≫ (pre eA.hom).app B₂` and split via `Functor.map_comp`;
  -- each factor is the corresponding elementary transport map (class mor / A-module).
  simp only [coeffTransportMor, ihomCongrMor]
  rw [(_root_.tateCohomologyFunctor i).map_comp]
  rfl

end ClassFieldTheory
