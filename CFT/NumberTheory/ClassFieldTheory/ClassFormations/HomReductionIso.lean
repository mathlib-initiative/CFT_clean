/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN

public import CFT.RepresentationTheory.Homological.ContCohomology.NestedInvariants


/-!
# Route-B′ reduction iso `Hom(A,D)^N ≅ Hom(A, D^K)^{N/K}` (trivial-action layer)

For a finite group `Γ` (given the discrete topology so its subgroups are open),
a normal subgroup `N ⊴ Γ`, a finitely-generated ℤ-free module `A : Rep ℤ Γ`, a
class module `D : Rep ℤ Γ`, and an **open normal** subgroup `K` with
`(K : Subgroup Γ) ≤ N` that acts **trivially** on `A`
(`htriv : ∀ (u : K) (a : A), A.ρ u a = a`), the `N`-fixed internal-hom layer over
`Γ` identifies with the `(N/K)`-fixed internal-hom layer over `Γ/K` with the
smaller coefficient `D^K`:

  `Rep.res e.toMonoidHom (Hom(A,D)^N)  ≅  Hom(A^K, D^K)^{N/K}`,

where `e := QuotientGroup.quotientQuotientEquivQuotient K N hKN` is Noether's
third isomorphism `(Γ ⧸ K) ⧸ (N/K) ≃* Γ ⧸ N`.

This is ingredient 2 of the route-B′ reduction step
(`foundations-tate-hs-invariants-dimshift-2`).  It is the composite of

* the reusable **nested-invariants** iso
  `ContinuousCohomology.nestedInvariantsIso`
  (`M^N ≅ (M^K)^{N/K}` transported along Noether III), applied to
  `M := Hom(A,D)`, giving
  `Rep.res e (Hom(A,D)^N) ≅ (Hom(A,D)^K)^{N/K}`, and

* the **trivial-action coefficient** iso
  `ClassFieldTheory.homFixedRepIso A D K htriv`
  (`Hom(A,D)^K ≅ Hom(A^K, D^K)` over `Γ/K`, valid *because* `K` acts trivially on
  `A`), pushed through the outer `(N/K)`-invariants by functoriality of
  `Rep.quotientToInvariantsFunctor ℤ (N/K)`.

## Direction / typing note

The parent task wrote the target as `fixedRep M N ≅ Rep.res e (…)`, but that is a
type error: `Rep.res e.toMonoidHom X` requires `X` over the *codomain* `Γ ⧸ N` of
`e.toMonoidHom`, whereas the reduced coefficient lives over the *domain*
`(Γ ⧸ K) ⧸ (N/K)`.  We therefore adopt the well-typed direction
`Rep.res e.toMonoidHom (fixedRep M N) ≅ (reduced)` — matching the shape of
`nestedInvariantsIso` and `fixedRepCompatIso` — as already recorded in the notes
of child `-2-1`.

The coefficient is written honestly as `fixedRep A K = A^K` over `Γ ⧸ K` (which
equals `A` on underlying vectors since `K` fixes `A`), so both sides typecheck
over the same group `Γ ⧸ K`; the parent's `(Rep.ihom A).obj (fixedRep D K)`
shorthand only typechecks once `A` is transported to `Γ ⧸ K` as `A^K`.
-/

@[expose] public section

open CategoryTheory Rep TateCohomology TateCohomology

namespace ClassFieldTheory

open ContinuousCohomology (nestedInvariantsIso)

universe u

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Route-B′ reduction isomorphism at a trivial-action layer**
(`tn:nakayama-tate`, relative Hom form).  For an open normal `K ⊴ G` acting
trivially on `A` (`htriv`) with `(K : Subgroup G) ≤ N` and `N ⊴ G`, the
`N`-fixed internal-hom layer over `G` reduces, along Noether's third iso
`e := QuotientGroup.quotientQuotientEquivQuotient K N hKN`, to the `(N/K)`-fixed
internal-hom layer over `G/K` with coefficient `D^K` and module `A^K`:

`Rep.res e.toMonoidHom (Hom(A,D)^N) ≅ Hom(A^K, D^K)^{N/K}`.

Composite of `nestedInvariantsIso` (invariants factor through `K`) with
`homFixedRepIso` (trivial-`K`-action coefficient identification), the latter
pushed through the outer `(N/K)`-invariants functor. -/
-- blueprint.tex tn:nakayama-tate (finite/Hom form; route-B′ reduction step,
-- trivial-action coefficient layer). See also profinite-cohom:colim.
noncomputable def homFixedReductionIso (A D : Rep ℤ G)
    (K : OpenNormalSubgroup G) (N : Subgroup G) [N.Normal]
    (hKN : (K : Subgroup G) ≤ N)
    (htriv : ∀ (u : (K : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    Rep.res
        (QuotientGroup.quotientQuotientEquivQuotient
          (K : Subgroup G) N hKN).toMonoidHom
        (Rep.quotientToInvariants ((Rep.ihom A).obj D) N) ≅
      Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (K : Subgroup G))).obj
          (Rep.quotientToInvariants D (K : Subgroup G)))
        (N.map (QuotientGroup.mk' (K : Subgroup G))) :=
  nestedInvariantsIso ((Rep.ihom A).obj D) (K : Subgroup G) N hKN ≪≫
    (Rep.quotientToInvariantsFunctor ℤ
        (N.map (QuotientGroup.mk' (K : Subgroup G)))).mapIso
      (homFixedRepIso A D K htriv)

end ClassFieldTheory
