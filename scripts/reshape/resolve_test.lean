import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

open CategoryTheory

namespace ContinuousCohomology
open groupCohomology

-- Q1: with NO type expectation, does enclosing CC win, or is it ambiguous?
#check @cochainsMap

-- Q2: GROUP-typed term use, bare. Compiles only if Lean type-directs to groupCohomology.
example {k G H : Type} [CommRing k] [Group G] [Group H]
    (f : G →* H) (A : Rep k H) (B : Rep k G)
    (φ : (Action.res _ f).obj A ⟶ B) :
    inhomogeneousCochains A ⟶ inhomogeneousCochains B :=
  cochainsMap f φ

end ContinuousCohomology
