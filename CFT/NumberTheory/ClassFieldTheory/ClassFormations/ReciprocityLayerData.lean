/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.InvMap

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.Theorem


/-!
# Layer data feeding the reciprocity assembly (`cf:rec` prerequisites)

This module supplies the two pieces of *uniform-in-`U`* data that the
`cf:rec` assembly (`class-formations-4-1`, `def rec : C^G → Gᵃᵇ`) needs to turn
the finite-layer reciprocity maps into a single reciprocity homomorphism on the
blueprint domain `C^G`.  Both are genuine `def`s / choices, not sorriable proof
obligations, which is why they blocked the scaffold.

## Part 1 — the domain identification `H⁰(C^U) ≅ C^G`

`ClassFieldTheory.rec` applied to the layer class module `Rep.quotientToInvariants A U`
(a `Rep ℤ (G ⧸ U)`) has domain `groupCohomology.H0 (Rep.quotientToInvariants A U)`.  To assemble
those maps into a single `rec` with domain `C^G = A.ρ.invariants` we compose:

* `groupCohomology.H0Iso (Rep.quotientToInvariants A U) :
  H⁰ ≅ (Rep.quotientToInvariants A U).ρ.invariants`
  (Mathlib), with
* `fixedInvariantsEquiv A U :
  (Rep.quotientToInvariants A U).ρ.invariants ≃ₗ[k] A.ρ.invariants`,
  the natural linear equivalence `(A^U)^{G/U} = A^G` — the *identity on underlying
  vectors*, restricting the inclusion `A^U ↪ A`: a vector of `A^U` fixed by all of
  `G/U` is `G`-fixed, and conversely.

giving `cohH0FixedIsoInvariants A U : H⁰(C^U) ≅ ModuleCat.of k A.ρ.invariants`.
`A.ρ.invariants` is exactly `C^G` as used by `universalNorms`
(`CFT/ClassFormations/UniversalNorms.lean`); no proxy is introduced.

## Part 2 — a cocycle representative of the layer fundamental class

`ClassFieldTheory.rec` is parametrised by an explicit 2-*cocycle*
`c : cocycles₂ (Rep.quotientToInvariants A U)` with
`IsFundamentalClass (Rep.quotientToInvariants A U) (tateClassOfCocycle _ c)`.  We choose one
(`fundamentalCocycleLayer`) whose class is the fundamental class
`fundamentalClassLayer fm U` (InvMap.lean), using surjectivity (`Epi`) of
`groupCohomology.H2π`, and transport `fundamentalClassLayer_isFundamental` along
the `tateClassOfCocycle` bookkeeping to get
`fundamentalCocycleLayer_isFundamental`.

## Reuse

`Rep.quotientToInvariants`/`fundamentalClassLayer`/`fundamentalClassLayer_isFundamental` from
Part 9 (`ProfiniteCohomology`/`ClassFieldTheory.InvMap`);
`IsFundamentalClass`/`tateClassOfCocycle` from Part 5
(`TateCohomology.ClassModule`/`Theorem`); `H0Iso`/`H2π` from Mathlib.  Nothing is
redefined locally.
-/

@[expose] public section

open CategoryTheory Rep groupCohomology
open TateCohomology (IsFundamentalClass tateClassOfCocycle)
open TateCohomology (tateCohomologyIsoGroupCohomology)

namespace ClassFieldTheory

universe u

/-! ## Part 1: the domain identification `H⁰(C^U) ≅ C^G` -/

section DomainBridge

variable {k G : Type u} [CommRing k] [Group G]

/-- **The natural linear equivalence `(A^U)^{G/U} = A^G`.**  A vector of the fixed
submodule `A^U` (as a `G/U`-representation, `Rep.quotientToInvariants A U`) that is fixed by all of
`G/U` is exactly a `G`-fixed vector of `A`; the underlying vector is unchanged.
This is the restriction of the inclusion `A^U ↪ A` to the respective invariants.
It is uniform in `U`, so the reciprocity assembly's cone squares are stateable. -/
-- blueprint.tex cf:inv-map (ii) / cf:rec (domain identification `(C^U)^{G/U} = C^G`)
noncomputable def fixedInvariantsEquiv (A : Rep k G) (U : Subgroup G) [U.Normal] :
    (Rep.quotientToInvariants A U).ρ.invariants ≃ₗ[k] A.ρ.invariants where
  toFun y := ⟨y.val.val, by
    rw [Representation.mem_invariants]
    intro g
    have h := congrArg (fun z => (z.val : A)) (y.property (QuotientGroup.mk g))
    simpa using h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨⟨z.val, by
      rw [Representation.mem_invariants]
      intro s
      exact z.property s.val⟩, by
      rw [Representation.mem_invariants]
      intro g
      refine QuotientGroup.induction_on g fun g => ?_
      apply Subtype.ext
      exact z.property g⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `fixedInvariantsEquiv` is the identity on underlying vectors (inverse direction): the
unfolding point of `fixedInvariantsEquiv` for consumers. -/
theorem fixedInvariantsEquiv_symm_apply_coe_coe (A : Rep k G) (U : Subgroup G) [U.Normal]
    (x : A.ρ.invariants) :
    ((((fixedInvariantsEquiv A U).symm x : (Rep.quotientToInvariants A U).ρ.invariants)
      : Rep.quotientToInvariants A U) : A.V) = (x : A.V) :=
  rfl

/-- **The domain identification `H⁰(C^U) ≅ C^G`** (`cf:rec` prerequisite).  For a
class formation on `A : Rep k G` and an open normal `U ◁ G`, the degree-`0`
cohomology of the layer class module `Rep.quotientToInvariants A U` is naturally the module of
global invariants `C^G = A.ρ.invariants`: compose Mathlib's
`groupCohomology.H0Iso` (`H⁰ ≅ (Rep.quotientToInvariants A U).ρ.invariants`) with the linear
equivalence `fixedInvariantsEquiv` (`(A^U)^{G/U} = A^G`).  Uniform in `U`. -/
-- blueprint.tex cf:rec (domain of `rec_{G/U}` identified with `C^G`)
noncomputable def cohH0FixedIsoInvariants (A : Rep k G) (U : Subgroup G) [U.Normal] :
    groupCohomology.H0 (Rep.quotientToInvariants A U) ≅ ModuleCat.of k A.ρ.invariants :=
  groupCohomology.H0Iso (Rep.quotientToInvariants A U) ≪≫ (fixedInvariantsEquiv A U).toModuleIso

-- A transparent wrapper (the iso composite `H0Iso ≪≫ toModuleIso`): tagged so consumers
-- read its components at `.implicit` (PORT_STANDARD rule 3).
attribute [implicit_reducible] cohH0FixedIsoInvariants

end DomainBridge

/-! ## Part 2: a cocycle representative of the layer fundamental class -/

section CocycleLayer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **A `2`-cocycle representing the layer fundamental class** (`cf:rec`
prerequisite).  Since `groupCohomology.H2π` is an epimorphism (surjective), the
fundamental class `γ_U = fundamentalClassLayer fm U ∈ H²(G/U, C^U)` (InvMap.lean)
is the class of some `2`-cocycle on `C^U = Rep.quotientToInvariants A U`; we choose one.  This is
the cocycle input `c` required by `ClassFieldTheory.rec`. -/
-- blueprint.tex cf:rec (representing cocycle of the layer fundamental class)
noncomputable def fundamentalCocycleLayer {A : Rep ℤ G} (fm : FormationModule A)
    (U : OpenSubgroup G) [(U : Subgroup G).Normal]
    [Finite (G ⧸ (U : Subgroup G))] :
    cocycles₂ (Rep.quotientToInvariants A (U : Subgroup G)) :=
  Classical.choose ((ModuleCat.epi_iff_surjective
    (groupCohomology.H2π (Rep.quotientToInvariants A (U : Subgroup G)))).1 inferInstance
    (fundamentalClassLayer fm U))

omit [IsTopologicalGroup G] in
/-- Defining property of `fundamentalCocycleLayer`: its class in `H²(G/U, C^U)` is
the layer fundamental class `γ_U = fundamentalClassLayer fm U`. -/
theorem fundamentalCocycleLayer_H2π {A : Rep ℤ G} (fm : FormationModule A)
    (U : OpenSubgroup G) [(U : Subgroup G).Normal]
    [Finite (G ⧸ (U : Subgroup G))] :
    (groupCohomology.H2π (Rep.quotientToInvariants A (U : Subgroup G))).hom
        (fundamentalCocycleLayer fm U)
      = fundamentalClassLayer fm U :=
  Classical.choose_spec ((ModuleCat.epi_iff_surjective
    (groupCohomology.H2π (Rep.quotientToInvariants A (U : Subgroup G)))).1 inferInstance
    (fundamentalClassLayer fm U))

set_option linter.unusedDecidableInType false in
-- port-source binds `[DecidableEq (G ⧸ U)]` explicitly; the signature diff forbids dropping it.
omit [IsTopologicalGroup G] in
/-- **The chosen cocycle's Tate class is a fundamental class** (`cf:rec`
prerequisite).  Transporting `fundamentalClassLayer_isFundamental` (InvMap.lean)
along the `tateClassOfCocycle` bookkeeping: since `tateClassOfCocycle C c` is the
image of `[c]` under the positive-range comparison `tateCohomologyIsoGroupCohomology`
and `[fundamentalCocycleLayer fm U] = γ_U`, the Tate class of the chosen cocycle
is the fundamental class.  This is the `hγ` witness required by
`ClassFieldTheory.rec`. -/
-- blueprint.tex cf:rec (the representing cocycle's class is fundamental)
theorem fundamentalCocycleLayer_isFundamental {A : Rep ℤ G} (fm : FormationModule A)
    (U : OpenSubgroup G) [(U : Subgroup G).Normal]
    [Finite (G ⧸ (U : Subgroup G))] [DecidableEq (G ⧸ (U : Subgroup G))] :
    IsFundamentalClass (Rep.quotientToInvariants A (U : Subgroup G))
      (tateClassOfCocycle (Rep.quotientToInvariants A (U : Subgroup G))
        (fundamentalCocycleLayer fm U)) := by
  have h := fundamentalClassLayer_isFundamental fm U
  rw [tateClassOfCocycle, fundamentalCocycleLayer_H2π fm U]
  exact h

end CocycleLayer

end ClassFieldTheory
