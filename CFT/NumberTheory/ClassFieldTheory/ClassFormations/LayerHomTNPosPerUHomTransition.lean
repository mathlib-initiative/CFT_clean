/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerHomTNPosPerU

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomLayerReducedInflation


/-!
# Reduced Hom-side transition map across the two reduction worlds `W_K ≤ W_U`

For a transition `f : U ⟶ K` in `(OpenNormalSubgroup G)ᵒᵖ` (so `K.unop ≤ U.unop`),
this module packages the **reduced Hom-side inflation** on the positive-degree
Tate layer as the group homomorphism

```
homSidePosLayerReducedHomTransition A hA fm i hi f :
  Multiplicative ↥((tateCohomologyFunctor i).obj
    (Rep.quotientToInvariants
      ((Rep.ihom (Rep.quotientToInvariants A W_U)).obj (Rep.quotientToInvariants C W_U)) N_U))
   →* Multiplicative ↥((tateCohomologyFunctor i).obj
    (Rep.quotientToInvariants
      ((Rep.ihom (Rep.quotientToInvariants A W_K)).obj (Rep.quotientToInvariants C W_K)) N_K))
```

with `W_U = posLayerRedW A hA U`, `W_K = posLayerRedW A hA K`,
`N_? = ?.unop.map (mk' W_?)`.  It is the shared junction between the per-factor
naturality factors `class-formations-8-3-1-1-1-1-4-1` (Hom-side reduction factor,
target) and `-4-2` (relative NT factor, source) of
`homSidePosLayerPontryaginEquiv`.  Since `2 ≤ i` this is a positive-degree
(cohomological) inflation `Ĥⁱ = Hⁱ`.

## Construction (reuse of the honest reduced-target inflation)

The genuine, content-bearing reduced inflation `Ĥⁱ(Γ_U/N_U, …) ⟶ Ĥⁱ(Γ_K/N_K, …)`
already exists as `ClassFieldTheory.homLayerReducedInflation`
(`HomLayerReducedInflation.lean`, deliverable of `class-formations-8-3-1-1-1-1-4-1-1-1`):
it is `groupCohomology.map homReducedQuot homReducedCoeffMap i.toNat` transported
through the comparison iso `tateCohomologyIsoGroupCohomology` at both endpoints,
i.e. the honest `inf_change_of_group` inflation along the reduced surjection
`q̄ : Γ_K/N_K ↠ Γ_U/N_U` with the honest coefficient inclusion
`Hom(A^{W_U},C^{W_U})^{N_U} → Hom(A^{W_K},C^{W_K})^{N_K}`
(`f ↦ inclC ∘ f ∘ retrA`, the reduced form of the finite-layer `fixedIncl`).
This is **not** the tautological conjugate of the `finiteLayerSystem` inflation
through the reduction equivs; the reduction/change-of-group content lives inside
`homLayerReducedInflation` (= `groupCohomology.map`).

The Hom-side reduced transition of this task is exactly that ModuleCat `ℤ`
morphism specialised at the class-formation reduction groups
`W_U = posLayerRedW A hA U`, `W_K = posLayerRedW A hA K` and repackaged
multiplicatively via `AddMonoidHom.toMultiplicative`, mirroring how
`homSidePosFiniteLayerFunctor.map` (`LayerHomTNNaturalPos.lean`) repackages the
`finiteLayerSystem` transition.  Reusing `homLayerReducedInflation` guarantees the
junction map here is *definitionally* the one the completed reduction factor
`class-formations-8-3-1-1-1-1-4-1` already uses (via
`HomLayerCoeffReductionInfNat.lean`), so the two per-factor squares compose in the
overall `layerNakayamaTatePosNatIso` naturality assembly.

The reduced coefficient morphism `homSidePosLayerReducedHomCoeff`
(`LayerHomTNPosPerUHomCoeff.lean`, `class-formations-8-3-1-1-1-1-4-4-3-1`) encodes
the same honest coefficient inclusion `inclC ∘ x.1 ∘ retrA` as
`homReducedCoeffMap`; we consume the latter here only because
`homLayerReducedInflation` is already assembled around it and is what the sibling
factor `-4-1` was completed against.
-/

@[expose] public section

open CategoryTheory Rep Opposite ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] {C : Rep ℤ G}

/-- **Reduced Hom-side transition map** across the two reduction worlds
`W_K ≤ W_U` for a transition `f : U ⟶ K` in `(OpenNormalSubgroup G)ᵒᵖ`.

This is the reduced (cohomological, `i ≥ 2`) inflation on the Hom-side Tate layer
`Ĥⁱ((G⧸W_U)⧸N_U, Hom(A^{W_U},C^{W_U})^{N_U}) → Ĥⁱ((G⧸W_K)⧸N_K, Hom(A^{W_K},C^{W_K})^{N_K})`,
packaged as a group homomorphism between the `Multiplicative` layer objects.

Its content is the honest reduced-target inflation
`homLayerReducedInflation` (a `groupCohomology.map` along the reduced surjection
`homReducedQuot` with the honest coefficient inclusion `homReducedCoeffMap`,
transported through `tateCohomologyIsoGroupCohomology`), specialised at the
class-formation reduction groups `posLayerRedW` and repackaged via
`AddMonoidHom.toMultiplicative` — the same repackaging
`homSidePosFiniteLayerFunctor.map` applies to the `finiteLayerSystem` transition.
Reusing `homLayerReducedInflation` keeps this junction defeq to the map the
completed reduction factor `class-formations-8-3-1-1-1-1-4-1` already uses.

`fm : FormationModule C` is carried in the signature to match the shared
deliverable contract of `class-formations-8-3-1-1-1-1-4-4` (the consumer factor
`-4-2` calls `homSidePosLayerReducedHomTransition A hA fm i hi f`); the honest
reduced inflation itself does not consume it (the body names it in a discarded
`have` so the unused-variable linter stays on). -/
-- blueprint.tex cf:nakayama-tate-profinite (reduced Hom-side transition, `i ≥ 2`)
noncomputable def homSidePosLayerReducedHomTransition (hA : IsDiscrete A)
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) :
    letI : (posLayerRedW A hA U : Subgroup G).Normal := (posLayerRedW A hA U).isNormal'
    letI : (posLayerRedW A hA K : Subgroup G).Normal := (posLayerRedW A hA K).isNormal'
    letI : ((U.unop : Subgroup G).map
        (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((K.unop : Subgroup G).map
        (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants
            ((Rep.ihom (Rep.quotientToInvariants A (posLayerRedW A hA U : Subgroup G))).obj
              (Rep.quotientToInvariants C (posLayerRedW A hA U : Subgroup G)))
          ((U.unop : Subgroup G).map
            (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))))) →*
      Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants
            ((Rep.ihom (Rep.quotientToInvariants A (posLayerRedW A hA K : Subgroup G))).obj
              (Rep.quotientToInvariants C (posLayerRedW A hA K : Subgroup G)))
          ((K.unop : Subgroup G).map
            (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G))))) :=
  have _ := fm
  (homLayerReducedInflation A C U.unop K.unop (posLayerRedW A hA U) (posLayerRedW A hA K)
      (leOfHom f.unop) (posLayerRedW_le_of_unop_le A hA (leOfHom f.unop))
      (posLayerRedW_isFixedBy A hA U) i hi).hom.toAddMonoidHom.toMultiplicative

omit [Module.Free ℤ A] in
/-- **Computational unfolding / defeq bridge** for
`homSidePosLayerReducedHomTransition`: it is the `Multiplicative` repackaging of
the honest reduced-target inflation `homLayerReducedInflation` (specialised at the
`posLayerRedW` reduction groups).  From this, values are recovered via
`AddMonoidHom.coe_toMultiplicative` and the underlying `homLayerReducedInflation`
API (`homLayerReducedInflation_eq`).  This is the form the naturality factors
`-4-1`/`-4-2` rewrite against.  Proved by `rfl`. -/
theorem homSidePosLayerReducedHomTransition_eq (hA : IsDiscrete A)
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) :
    homSidePosLayerReducedHomTransition A hA fm i hi f
      = (homLayerReducedInflation A C U.unop K.unop
          (posLayerRedW A hA U) (posLayerRedW A hA K)
          (leOfHom f.unop) (posLayerRedW_le_of_unop_le A hA (leOfHom f.unop))
          (posLayerRedW_isFixedBy A hA U) i hi).hom.toAddMonoidHom.toMultiplicative := rfl

omit [Module.Free ℤ A] in
/-- **Value unfolding** of `homSidePosLayerReducedHomTransition` on an element:
apply the underlying reduced-target inflation `homLayerReducedInflation` (a linear
map on the Tate layer) inside `Multiplicative.ofAdd`.  This lets the naturality
factors `-4-1`/`-4-2` compute the junction map on cohomology classes.  Proved by
`rfl`. -/
theorem homSidePosLayerReducedHomTransition_apply (hA : IsDiscrete A)
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (x : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants
            ((Rep.ihom (Rep.quotientToInvariants A (posLayerRedW A hA U : Subgroup G))).obj
              (Rep.quotientToInvariants C (posLayerRedW A hA U : Subgroup G)))
          ((U.unop : Subgroup G).map
            (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G)))))) :
    homSidePosLayerReducedHomTransition A hA fm i hi f x
      = Multiplicative.ofAdd
          ((homLayerReducedInflation A C U.unop K.unop
              (posLayerRedW A hA U) (posLayerRedW A hA K)
              (leOfHom f.unop) (posLayerRedW_le_of_unop_le A hA (leOfHom f.unop))
              (posLayerRedW_isFixedBy A hA U) i hi).hom (Multiplicative.toAdd x)) := rfl

end ClassFieldTheory
