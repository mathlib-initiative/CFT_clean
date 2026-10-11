/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN


/-!
# Degree-1 coefficient-identification transport on the Hom layer

For a profinite group `G`, a discrete `G`-module `A`, and a `G`-module `C`, and an
open normal `U₀` of `G` that acts *trivially* on `A`
(`htriv : ∀ (u : U₀) (a : A), A.ρ u a = a`), this file packages the degree-1
identification of the finite-layer object
`H¹(G ⧸ U₀, Hom(A, C)^{U₀})` — the value of
`ContinuousCohomology.finiteLayerSystem ((Rep.ihom A).obj C) 1` at `U₀`,
i.e. ordinary group cohomology over the finite quotient `G ⧸ U₀` — with the
finite Tate cohomology of the coefficient-identified module
`Ĥ¹(G ⧸ U₀, Hom(A^{U₀}, C^{U₀}))`.

This is the coefficient-identification transport step (`class-formations-8-2-3-2`)
behind the finite-layer degree-1 Tate–Nakayama packaging of the `i = 1` regime of
`cf:nakayama-tate-profinite`.

The transport is a composite of two isomorphisms in `ModuleCat ℤ`:

1. the degree bridge `Ĥ¹ ≅ H¹` in positive degree
   (`TateCohomology.tateCohomologyIsoGroupCohomology _ 1`), taken in reverse to
   turn `H¹(G/U₀, Hom(A,C)^{U₀})` into `Ĥ¹(G/U₀, Hom(A,C)^{U₀})`; and
2. the coefficient identification transport
   `(tateCohomologyFunctor 1).mapIso (homFixedRepIso A C U₀ htriv)`,
   built from the trivial-action coefficient identification
   `homFixedRepIso : Hom(A,C)^{U₀} ≅ Hom(A^{U₀}, C^{U₀})`
   (`ClassFieldTheory.homFixedRepIso`, valid because `U₀` acts trivially on
   `A`).

The result is delivered as a bare `AddEquiv` (`.toLinearEquiv.toAddEquiv`) so that
consumers avoid the `Module ℤ` diamond on the fixed/internal-hom carriers.
-/

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ClassFieldTheory


variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Degree-1 coefficient-identification transport on the Hom layer**
(`tn:nakayama-tate`, finite/Hom form; coefficient-identification step at a
trivial-action layer, applied at `i = 1`).

For the finite quotient `G ⧸ U₀` (open normal `U₀` of the profinite `G`) acting
trivially on `A` (`htriv`), with `C` an arbitrary `G`-module, the finite-layer
object `H¹(G/U₀, Hom(A,C)^{U₀})` (ordinary group cohomology, the value of
`finiteLayerSystem ((Rep.ihom A).obj C) 1` at `U₀`) is identified with the finite
Tate cohomology `Ĥ¹(G/U₀, Hom(A^{U₀}, C^{U₀}))` of the coefficient-identified
module.

Route: compose the reversed degree bridge `Ĥ¹ ≅ H¹`
(`tateCohomologyIsoGroupCohomology _ 1`) with the coefficient identification
transport `(tateCohomologyFunctor 1).mapIso (homFixedRepIso A C U₀ htriv)`. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form; coefficient identification at a
-- trivial-action layer, degree i = 1) behind cf:nakayama-tate-profinite (i = 1).
noncomputable def homFixedLayerDegreeOneCoeffTransport
    (A C : Rep ℤ G) (U₀ : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    groupCohomology (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U₀ : Subgroup G)) 1 ≃+
      tateCohomology
        ((Rep.ihom (Rep.quotientToInvariants A (U₀ : Subgroup G))).obj
          (Rep.quotientToInvariants C (U₀ : Subgroup G))) 1 :=
  ((TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U₀ : Subgroup G)) 1).symm ≪≫
      (tateCohomologyFunctor 1).mapIso
        (homFixedRepIso A C U₀ htriv)).toLinearEquiv.toAddEquiv

omit [TotallyDisconnectedSpace G] in
/-- The value of `homFixedLayerDegreeOneCoeffTransport` (its rfl API lemma, the intended
unfolding point for consumers): the reversed degree bridge `Ĥ¹ ≅ H¹` followed by the
coefficient transport, applied as a morphism. -/
theorem homFixedLayerDegreeOneCoeffTransport_apply
    (A C : Rep ℤ G) (U₀ : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    (x : groupCohomology (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U₀ : Subgroup G)) 1) :
    homFixedLayerDegreeOneCoeffTransport A C U₀ htriv x
      = ((TateCohomology.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U₀ : Subgroup G)) 1).symm ≪≫
          (tateCohomologyFunctor 1).mapIso (homFixedRepIso A C U₀ htriv)).hom.hom x :=
  rfl

end ClassFieldTheory
