/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.ContCohomology.InvariantsLeftExact

public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

/-!
# Reusable up-to-finite relative Tate dimension-shift infrastructure

This module builds the **reusable up-to-finite dimension-shift core** consumed by
the faithful relative Tate–Nakayama base case
`ClassFieldTheory.finite_relativeHomFixedLayer_faithful_ne_bot` (task
`foundations-tate-hs-invariants-dimshift-3-1`).

## The abstract exact-pair finiteness equivalence

The homological content of the degree descent is packaged, `Tate`-free, as a pure
abelian-group lemma about a 4-term exact sequence

  `W --p--> B --δ--> C --f--> D`

(exact at `B` and at `C`): if the two *outer* vertices `W` and `D` are finite,
then the two *inner* vertices satisfy `Finite C ↔ Finite B`.  Instantiated at the
Tate long exact sequence of a short exact sequence of `Rep ℤ Q` over a finite
quotient `Q = Γ/N`, with the middle term Tate-controlled (so `W = Θⁱ⁻¹(X₂)` and
`D = Θⁱ(X₂)` are finite), this yields the genuine-SES dimension shift

  `Finite (Θⁱ(Q, X₁)) ↔ Finite (Θⁱ⁻¹(Q, X₃))`.

blueprint.tex foundations:tate-les (Thm. 1.12); tn:nakayama-tate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

/-- `Fintype` from `Finite`, module-local: Mathlib's Tate API binds `[Fintype _]`, while this
module binds `[Finite _]` (`port-source`'s signatures; replaces its file-level
`attribute [local instance] Fintype.ofFinite`, PORT_STANDARD.md rule 1). -/
noncomputable local instance instFintypeOfFiniteRelativeTNDimShift (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

namespace ClassFieldTheory

universe u

section HonestSES

/-! ## The two honest invariants short exact sequences of a `Rep k G` SES

Applying the invariants-on-a-quotient functor `Rep.quotientToInvariantsFunctor N`
(`= Rep.quotientToInvariants · N` on objects, `fixedRepMap · N` on maps) to a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of `Rep k G` is only *left* exact, so it does not directly
produce a short exact sequence of `Rep k (G ⧸ N)`.  Splitting the induced map
`g' := fixedRepMap S.g N : X₂^N ⟶ X₃^N` through its (abelian-category) image
`K := Abelian.image g'` recovers two honest short exact sequences:

* `invariantsSESImage`  : `0 → X₁^N → X₂^N → K → 0`  — needs left-exactness of
  invariants (mono at `X₁^N`, exactness at `X₂^N`), supplied by
  `ContinuousCohomology.quotientToInvariantsFunctor_map_exact`;
* `invariantsSESCokernel` : `0 → K → X₃^N → C → 0`, `C := cokernel g'` — a purely
  formal abelian kernel/cokernel sequence, needing no left-exactness.

No `ℤ`-split hypothesis is needed for either honest SES; the split only enters the
downstream finiteness step (task `-3-1-4-1-2`).  Hence these are stated for a
general `S.ShortExact`.

blueprint.tex foundations:tate-les (Thm. 1.12). -/

open ContinuousCohomology

variable {k : Type u} [CommRing k] {G : Type u} [Group G]

/-- The invariants-induced map `g' : X₂^N ⟶ X₃^N` whose image is split off to build
the two honest short exact sequences. -/
-- blueprint.tex foundations:tate-les
noncomputable abbrev invariantsMidMap (S : ShortComplex (Rep k G))
    (N : Subgroup G) [N.Normal] :
    Rep.quotientToInvariants S.X₂ N ⟶ Rep.quotientToInvariants S.X₃ N :=
  fixedRepMap S.X₂ S.X₃ S.g N

/-- **Honest SES (i).** `0 → X₁^N → X₂^N → K → 0`, where `K = Abelian.image g'`
is the image of `g' = fixedRepMap S.g N` and the epimorphism `X₂^N → K` is the
canonical `Abelian.factorThruImage g'`.  The middle-zero condition holds because
`f' ≫ g' = 0` and `image.ι g'` is a mono. -/
-- blueprint.tex foundations:tate-les
@[implicit_reducible]
noncomputable def invariantsSESImage (S : ShortComplex (Rep k G))
    (N : Subgroup G) [N.Normal] : ShortComplex (Rep k (G ⧸ N)) :=
  ShortComplex.mk (fixedRepMap S.X₁ S.X₂ S.f N)
    (Abelian.factorThruImage (invariantsMidMap S N)) <| by
    rw [← cancel_mono (Abelian.image.ι (invariantsMidMap S N)), Category.assoc,
      Abelian.image.fac, zero_comp]
    exact (S.map (Rep.quotientToInvariantsFunctor (k := k) N)).zero

/-- **Honest SES (ii).** `0 → K → X₃^N → C → 0`, where `K = Abelian.image g'`,
`C = cokernel g'`, the mono `K → X₃^N` is the image inclusion `image.ι g'`, and
the epi `X₃^N → C` is the cokernel projection.  This is the kernel/cokernel
sequence of `cokernel.π g'`, so it needs no left-exactness. -/
-- blueprint.tex foundations:tate-les
@[implicit_reducible]
noncomputable def invariantsSESCokernel (S : ShortComplex (Rep k G))
    (N : Subgroup G) [N.Normal] : ShortComplex (Rep k (G ⧸ N)) :=
  ShortComplex.mk (Abelian.image.ι (invariantsMidMap S N))
    (cokernel.π (invariantsMidMap S N)) (kernel.condition _)

/-- **Honest SES (i) is short exact.** Left map mono by left-exactness of
invariants (`quotientToInvariantsFunctor_map_mono_f`); right map epi since
`factorThruImage` is always epi; exact at the middle transported from the
left-exactness middle exactness `quotientToInvariantsFunctor_map_exact` along the
mono `image.ι g'`. -/
-- blueprint.tex foundations:tate-les
theorem invariantsSESImage_shortExact {S : ShortComplex (Rep k G)}
    (N : Subgroup G) [N.Normal] (hS : S.ShortExact) :
    (invariantsSESImage S N).ShortExact := by
  have hmid := quotientToInvariantsFunctor_map_exact hS N
  have hmono := quotientToInvariantsFunctor_map_mono_f hS N
  -- Compare `invariantsSESImage` with the (left-exact) mapped complex `S.map F`.
  let φ : invariantsSESImage S N ⟶
      S.map (Rep.quotientToInvariantsFunctor (k := k) N) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := Abelian.image.ι (invariantsMidMap S N)
      comm₁₂ := by
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      comm₂₃ := by
        simp only [invariantsSESImage]
        exact (Category.id_comp _).trans (Abelian.image.fac (invariantsMidMap S N)).symm }
  have : Mono φ.τ₃ := (inferInstance : Mono (Abelian.image.ι (invariantsMidMap S N)))
  have : Epi φ.τ₁ := (inferInstance : Epi (𝟙 (Rep.quotientToInvariants S.X₁ N)))
  have : IsIso φ.τ₂ := (inferInstance : IsIso (𝟙 (Rep.quotientToInvariants S.X₂ N)))
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hmid
  · exact hmono
  · exact (inferInstance :
      Epi (Abelian.factorThruImage (invariantsMidMap S N)))

/-- **Honest SES (ii) is short exact.** The kernel/cokernel sequence of
`cokernel.π g'`: `image.ι g'` is a mono, `cokernel.π g'` an epi, exact in the
middle by `kernelSequence_exact`.  No left-exactness needed. -/
-- blueprint.tex foundations:tate-les
theorem invariantsSESCokernel_shortExact (S : ShortComplex (Rep k G))
    (N : Subgroup G) [N.Normal] :
    (invariantsSESCokernel S N).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact ShortComplex.kernelSequence_exact (cokernel.π (invariantsMidMap S N))
  · exact (inferInstance : Mono (Abelian.image.ι (invariantsMidMap S N)))
  · exact (inferInstance : Epi (cokernel.π (invariantsMidMap S N)))

end HonestSES

/-- **Abstract exact-pair finiteness equivalence.** Given additive commutative
groups and homomorphisms forming a sequence exact at `B` and at `C`

  `W --p--> B --δ--> C --f--> D`   (`range p = ker δ`, `range δ = ker f`),

if the outer vertices `W` and `D` are finite, then the inner vertices satisfy
`Finite C ↔ Finite B`.

This is the `Tate`-free homological core of the relative dimension shift: `ker δ`
is a quotient of the finite `W`, `range f` is a subgroup of the finite `D`, and
`range δ = ker f`, so each of `B`, `C` is an extension of two groups that are
finite as soon as the other inner vertex is. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12); tn:nakayama-tate.
theorem finite_iff_of_exact_pair
    {W B C D : Type*} [AddCommGroup W] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] (p : W →+ B) (δ : B →+ C) (f : C →+ D)
    (h1 : p.range = δ.ker) (h2 : δ.range = f.ker)
    [Finite W] [Finite D] : Finite C ↔ Finite B := by
  -- `ker δ = range p` is a quotient of the finite `W`, hence finite.
  have hkerδ : Finite δ.ker := by
    rw [← h1]
    exact Finite.of_surjective p.rangeRestrict p.rangeRestrict_surjective
  constructor
  · -- `C` finite ⇒ `B` finite: `δ : B → C` has finite kernel and finite range.
    intro _
    rw [δ.finite_iff_finite_ker_range]
    exact ⟨hkerδ, Subtype.finite⟩
  · -- `B` finite ⇒ `C` finite: `f : C → D` has finite kernel (`= range δ`,
    -- a quotient of the finite `B`) and finite range (`⊆ D`).
    intro _
    rw [f.finite_iff_finite_ker_range]
    refine ⟨?_, Subtype.finite⟩
    rw [← h2]
    exact Finite.of_surjective δ.rangeRestrict δ.rangeRestrict_surjective

section GenuineSES

variable {Q : Type} [Group Q] [Finite Q] {S : ShortComplex (Rep ℤ Q)}

/-- **Genuine-SES Tate dimension shift over a finite group.** For a finite group
`Q`, a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of `Rep ℤ Q` whose middle term
`X₂` is Tate-controlled (`Θⁱ(Q, X₂)` finite in every degree), the Tate connecting
map is an isomorphism up to finite kernel/cokernel, giving for every `n`

  `Finite (Θⁿ⁺¹(Q, X₁)) ↔ Finite (Θⁿ(Q, X₃))`.

Proof: instantiate `finite_iff_of_exact_pair` at the segment
`Θⁿ(X₂) → Θⁿ(X₃) --δ--> Θⁿ⁺¹(X₁) → Θⁿ⁺¹(X₂)` of the Tate long exact sequence
(`tate_exact₃`, `tate_exact₁`), whose outer vertices `Θⁿ(X₂)`, `Θⁿ⁺¹(X₂)` are
finite by hypothesis. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12); tn:nakayama-tate.
theorem finite_tateCohomology_shift_of_finite_middle (hS : S.ShortExact)
    (hmid : ∀ i : ℤ, Finite (tateCohomology S.X₂ i)) (n : ℤ) :
    Finite (tateCohomology S.X₁ (n + 1)) ↔
      Finite (tateCohomology S.X₃ n) := by
  have := hmid n
  have := hmid (n + 1)
  -- The three maps of the LES segment, as additive group homomorphisms.
  set p := ((_root_.tateCohomologyFunctor n).map S.g).hom.toAddMonoidHom with hp
  set δ := (TateCohomology.δ hS n).hom.toAddMonoidHom with hδ
  set f := ((_root_.tateCohomologyFunctor (n + 1)).map S.f).hom.toAddMonoidHom with hf
  -- Exactness at `Θⁿ(X₃)`: `range p = ker δ`.
  have e3 := (TateCohomology.exact₃ hS n).moduleCat_range_eq_ker
  -- Exactness at `Θⁿ⁺¹(X₁)`: `range δ = ker f`.
  have e1 := (TateCohomology.exact₁ hS n).moduleCat_range_eq_ker
  have h1 : p.range = δ.ker := by
    ext x
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    have hx := SetLike.ext_iff.mp e3 x
    rw [LinearMap.mem_range, LinearMap.mem_ker] at hx
    exact hx
  have h2 : δ.range = f.ker := by
    ext x
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    have hx := SetLike.ext_iff.mp e1 x
    rw [LinearMap.mem_range, LinearMap.mem_ker] at hx
    exact hx
  exact finite_iff_of_exact_pair p δ f h1 h2

/-- **Genuine-SES Tate finiteness equivalence with finite third term.** For a
finite group `Q`, a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of `Rep ℤ Q`
whose *third* term `X₃` is Tate-controlled (`Θⁱ(Q, X₃)` finite in every degree),
the Tate long exact sequence forces, in each fixed degree,

  `Finite (Θⁿ⁺¹(Q, X₂)) ↔ Finite (Θⁿ⁺¹(Q, X₁))`.

Proof: instantiate `finite_iff_of_exact_pair` at the LES segment
`Θⁿ(X₃) --δ--> Θⁿ⁺¹(X₁) --f--> Θⁿ⁺¹(X₂) --g--> Θⁿ⁺¹(X₃)` (exact at `Θⁿ⁺¹(X₁)`
via `tate_exact₁`, at `Θⁿ⁺¹(X₂)` via `tate_exact₂`), whose two outer vertices
`Θⁿ(X₃)`, `Θⁿ⁺¹(X₃)` are finite by hypothesis. Unlike the middle-controlled
version this preserves the cohomological degree. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12); tn:nakayama-tate.
theorem finite_tateCohomology_iff_of_finite_third (hS : S.ShortExact)
    (hthird : ∀ i : ℤ, Finite (tateCohomology S.X₃ i)) (n : ℤ) :
    Finite (tateCohomology S.X₂ (n + 1)) ↔
      Finite (tateCohomology S.X₁ (n + 1)) := by
  have := hthird n
  have := hthird (n + 1)
  -- The three maps of the LES segment at `Θⁿ⁺¹(X₁) → Θⁿ⁺¹(X₂) → Θⁿ⁺¹(X₃)`.
  set p := (TateCohomology.δ hS n).hom.toAddMonoidHom with hp
  set δ := ((_root_.tateCohomologyFunctor (n + 1)).map S.f).hom.toAddMonoidHom with hδ
  set f := ((_root_.tateCohomologyFunctor (n + 1)).map S.g).hom.toAddMonoidHom with hf
  -- Exactness at `Θⁿ⁺¹(X₁)`: `range (TateCohomology.δ n) = ker (map S.f)`.
  have e1 := (TateCohomology.exact₁ hS n).moduleCat_range_eq_ker
  -- Exactness at `Θⁿ⁺¹(X₂)`: `range (map S.f) = ker (map S.g)`.
  have e2 := (TateCohomology.tate_exact₂ hS (n + 1)).moduleCat_range_eq_ker
  have h1 : p.range = δ.ker := by
    ext x
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    have hx := SetLike.ext_iff.mp e1 x
    rw [LinearMap.mem_range, LinearMap.mem_ker] at hx
    exact hx
  have h2 : δ.range = f.ker := by
    ext x
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    have hx := SetLike.ext_iff.mp e2 x
    rw [LinearMap.mem_range, LinearMap.mem_ker] at hx
    exact hx
  exact finite_iff_of_exact_pair p δ f h1 h2

end GenuineSES

section RelativeAssembly

open ContinuousCohomology

variable {Γ : Type} [Group Γ] {N : Subgroup Γ} [N.Normal]
  [Finite (Γ ⧸ N)] {S : ShortComplex (Rep ℤ Γ)}

/-- **Up-to-finite relative Tate dimension shift, reduced to a finite cokernel.**
For a finite group `Γ`, `N ⊴ Γ`, and a short exact sequence of `Rep ℤ Γ`
`0 → X₁ → X₂ → X₃ → 0`, suppose

* `ha` : the `N`-fixed middle layer is Tate-controlled,
  `∀ i, Finite (Θⁱ(Γ/N, X₂^N))`;
* `hC` : the cokernel error term `C = cokernel (fixedRepMap S.g N)` of the
  invariants-induced map `X₂^N → X₃^N` has finite underlying module.

Then for every `i`

  `Finite (Θⁱ(Γ/N, X₁^N)) ↔ Finite (Θⁱ⁻¹(Γ/N, X₃^N))`.

Proof: split `g' = fixedRepMap S.g N` through its image `K`, giving the two
honest short exact sequences of `Rep ℤ (Γ/N)`

* (i)  `0 → X₁^N → X₂^N → K → 0`  (`invariantsSESImage`),
* (ii) `0 → K → X₃^N → C → 0`     (`invariantsSESCokernel`).

Since `C.V` is finite, `Θⁱ(Γ/N, C)` is finite in every degree
(`TateCohomology.finite_tateCohomology`), so SES (ii) gives via
`finite_tateCohomology_iff_of_finite_third`
`Finite (Θⁱ⁻¹(X₃^N)) ↔ Finite (Θⁱ⁻¹(K))`; SES (i) with `X₂^N` Tate-controlled
gives via `finite_tateCohomology_shift_of_finite_middle`
`Finite (Θⁱ(X₁^N)) ↔ Finite (Θⁱ⁻¹(K))`. Compose.

This is the assembly of parent `-3-1-4`, reduced to the finite-cokernel input
supplied by `-3-1-4-1-2` (`finite_invariantsCokernel`). -/
-- blueprint.tex foundations:tate-les (Thm. 1.12); tn:nakayama-tate.
theorem finite_relativeTNDimShift_of_finite_cokernel (hS : S.ShortExact)
    (ha : ∀ i : ℤ, Finite (tateCohomology (Rep.quotientToInvariants S.X₂ N) i))
    (hC : Finite (cokernel (invariantsMidMap S N)).V) (i : ℤ) :
    Finite (tateCohomology (Rep.quotientToInvariants S.X₁ N) i) ↔
      Finite (tateCohomology (Rep.quotientToInvariants S.X₃ N) (i - 1)) := by
  have := hC
  -- SES (i): middle-controlled shift `Finite (Θⁱ(X₁^N)) ↔ Finite (Θⁱ⁻¹(K))`.
  have hSi := invariantsSESImage_shortExact N hS
  have hshift := finite_tateCohomology_shift_of_finite_middle hSi ha (i - 1)
  rw [show i - 1 + 1 = i from by ring] at hshift
  -- SES (ii): finite third term `C` ⇒ direct equivalence
  -- `Finite (Θⁱ⁻¹(X₃^N)) ↔ Finite (Θⁱ⁻¹(K))`.
  have hSii := invariantsSESCokernel_shortExact S N
  have : Finite ((invariantsSESCokernel S N).X₃).V := hC
  have hthird : ∀ j : ℤ,
      Finite (tateCohomology (invariantsSESCokernel S N).X₃ j) :=
    fun j => TateCohomology.finite_tateCohomology _ j
  have hdir := finite_tateCohomology_iff_of_finite_third hSii hthird (i - 2)
  rw [show i - 2 + 1 = i - 1 from by ring] at hdir
  -- `hshift : Finite (Θⁱ(X₁^N)) ↔ Finite (Θⁱ⁻¹(K))`,
  -- `hdir   : Finite (Θⁱ⁻¹(X₃^N)) ↔ Finite (Θⁱ⁻¹(K))`.
  exact hshift.trans hdir.symm

end RelativeAssembly

section RestrictedSES

/-! ## Restriction of a short exact sequence to a subgroup `N`

The connecting embedding `C ↪ H¹(N, res X₁)` of the cokernel error term (task
`-3-1-4-1-2-1`) is built from the group-cohomology long exact sequence of the
subgroup `N` applied to the SES `0 → X₁ → X₂ → X₃ → 0` **restricted** along
`N.subtype : ↥N →* G`.  This section supplies that restricted short exact
sequence and the connecting embedding.

Restriction `Rep.resFunctor N.subtype` is exact (it preserves finite limits and
colimits — it is both a left and a right adjoint), so it sends a short exact
sequence of `Rep k G` to one of `Rep k ↥N`, with the *same* underlying
`k`-linear maps.

Everything here is stated for a general commutative base ring `k` and group `G`
(both in the *same* universe `u`, as required by `groupCohomology`), which
specialises to `Rep ℤ Γ` with `Γ : Type`.  Keeping `k` generic is deliberate:
over `k = ℤ` the `ℤ`-module structure on the invariants submodule triggers the
`AddCommGroup.toIntModule` vs representation-field module diamond, and the
`forget₂ (Rep k G) (ModuleCat k)` term-elaboration path becomes fragile; the
generic statement side-steps both.

blueprint.tex foundations:tate-les (Thm. 1.12). -/

open groupCohomology ContinuousCohomology

universe w

variable {k : Type u} [CommRing k] {G : Type u} [Group G] {S : ShortComplex (Rep k G)}

/-- The short exact sequence `0 → X₁ → X₂ → X₃ → 0` of `Rep k G` restricted along
`N.subtype : ↥N →* G`, as a short complex of `Rep k ↥N`.  Its underlying
`k`-linear maps agree with those of `S`. -/
-- blueprint.tex foundations:tate-les
@[implicit_reducible]
noncomputable def resShortComplex (S : ShortComplex (Rep k G)) (N : Subgroup G) :
    ShortComplex (Rep k ↥N) :=
  S.map (Rep.resFunctor N.subtype)

/-- **The restricted sequence is short exact.** `Rep.resFunctor N.subtype`
preserves finite limits and colimits, so it sends a short exact sequence to a
short exact sequence (`ShortComplex.ShortExact.map_of_exact`). -/
-- blueprint.tex foundations:tate-les
theorem resShortComplex_shortExact (N : Subgroup G) (hS : S.ShortExact) :
    (resShortComplex S N).ShortExact :=
  hS.map_of_exact (Rep.resFunctor N.subtype)

/-- The map `X₃^N ⟶ H¹(N, res X₁)` obtained by identifying `X₃^N` with
`H⁰(N, res X₃)` (via the forgetful natural iso `quotientToInvariantsForgetIso`
and `groupCohomology.H0Iso`) and applying the connecting map `δ⁰₁` of the LES of
`N` for the restricted SES.  This is the map that will descend to the cokernel
error term. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12)
@[implicit_reducible]
noncomputable def invariantsToH1 (N : Subgroup G) [N.Normal] (hS : S.ShortExact) :=
  ((quotientToInvariantsForgetIso (k := k) N).app S.X₃).hom ≫
    (H0Iso (resShortComplex S N).X₃).inv ≫
      groupCohomology.δ (resShortComplex_shortExact N hS) 0 1 rfl

variable (N : Subgroup G) [N.Normal] (hS : S.ShortExact)

/-- The invariants map `g' = invariantsMidMap` (as a map of `ModuleCat k`, through
the forgetful functor) composed with `invariantsToH1` vanishes: the `H⁰`-map
followed by the connecting map `δ` is zero in the LES. -/
-- blueprint.tex foundations:tate-les
theorem invMidMap_comp_invariantsToH1 :
    (Rep.quotientToInvariantsFunctor (k := k) N ⋙ forget₂ (Rep k (G ⧸ N)) (ModuleCat k)).map S.g
        ≫ invariantsToH1 N hS = 0 := by
  have hnat := (quotientToInvariantsForgetIso (k := k) N).hom.naturality S.g
  have hz : groupCohomology.map (MonoidHom.id ↥N) (A := (resShortComplex S N).X₂)
      (resShortComplex S N).g 0 ≫ groupCohomology.δ (resShortComplex_shortExact N hS) 0 1 rfl = 0 :=
    (groupCohomology.mapShortComplex₃ (resShortComplex_shortExact N hS) (i := 0) (j := 1) rfl).zero
  have hstep : (resFunctor N.subtype ⋙ invariantsFunctor k ↥N).map S.g
        ≫ (H0Iso (resShortComplex S N).X₃).inv
      = (H0Iso (resShortComplex S N).X₂).inv ≫
          groupCohomology.map (MonoidHom.id ↥N) (A := (resShortComplex S N).X₂)
            (resShortComplex S N).g 0 := by
    have h := groupCohomology.map_id_comp_H0Iso_hom (resShortComplex S N).g
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact h.symm
  dsimp only [invariantsToH1]
  simp only [Iso.app_hom]
  slice_lhs 1 2 => rw [hnat]
  slice_lhs 2 3 => rw [hstep]
  slice_lhs 3 4 => rw [hz]
  simp

/-- The `H⁰`-segment `X₂^N ⟶ X₃^N ⟶ H¹(N, res X₁)` of the LES, phrased as a short
complex of `ModuleCat k`. -/
-- blueprint.tex foundations:tate-les
@[implicit_reducible]
noncomputable def h0ShortComplex : ShortComplex (ModuleCat k) :=
  ShortComplex.mk
    ((Rep.quotientToInvariantsFunctor (k := k) N ⋙ forget₂ (Rep k (G ⧸ N)) (ModuleCat k)).map S.g)
    (invariantsToH1 N hS) (invMidMap_comp_invariantsToH1 N hS)

-- Declared seam, `upstream` (dashboard/annotations.json): the `isoMk` components identify
-- `(resFunctor ⋙ invariantsFunctor).obj X` with Mathlib's `H0` through `groupCohomology.H0Iso`,
-- whose source only matches `mapShortComplex₃`'s `X₁` after unfolding Mathlib's
-- `groupCohomology` / `HomologySequence.snakeInput` (our definitions are all tagged).
set_option backward.isDefEq.respectTransparency false in
/-- **Exactness of the `H⁰`-segment.** `h0ShortComplex` is isomorphic (via
`quotientToInvariantsForgetIso` and `H0Iso`) to the LES short complex
`mapShortComplex₃` of the restricted SES, which is exact. -/
-- blueprint.tex foundations:tate-les
theorem h0ShortComplex_exact : (h0ShortComplex N hS).Exact := by
  have hnat := (quotientToInvariantsForgetIso (k := k) N).hom.naturality S.g
  have hstep : (resFunctor N.subtype ⋙ invariantsFunctor k ↥N).map S.g
        ≫ (H0Iso (resShortComplex S N).X₃).inv
      = (H0Iso (resShortComplex S N).X₂).inv ≫
          groupCohomology.map (MonoidHom.id ↥N) (A := (resShortComplex S N).X₂)
            (resShortComplex S N).g 0 := by
    have h := groupCohomology.map_id_comp_H0Iso_hom (resShortComplex S N).g
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact h.symm
  refine ShortComplex.exact_of_iso (Iso.symm ?_)
      (groupCohomology.mapShortComplex₃_exact (resShortComplex_shortExact N hS)
        (i := 0) (j := 1) rfl)
  refine ShortComplex.isoMk
    ((quotientToInvariantsForgetIso (k := k) N).app S.X₂ ≪≫ (H0Iso (resShortComplex S N).X₂).symm)
    ((quotientToInvariantsForgetIso (k := k) N).app S.X₃ ≪≫ (H0Iso (resShortComplex S N).X₃).symm)
    (Iso.refl _) ?_ ?_
  · dsimp only [h0ShortComplex]
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc]
    slice_rhs 1 2 => rw [hnat]
    slice_rhs 2 3 => rw [hstep]
    rfl
  · dsimp only [h0ShortComplex, invariantsToH1]
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.refl_hom,
      Category.assoc, Category.comp_id]
    rfl

/-- The cokernel projection `X₃^N ⟶ C = cokernel g'` as a `k`-linear map (through
the forgetful functor). -/
-- blueprint.tex foundations:tate-les
noncomputable def cokerProjL :=
  ((forget₂ (Rep k (G ⧸ N)) (ModuleCat k)).map (cokernel.π (invariantsMidMap S N))).hom

/-- The cokernel projection is surjective (`forget₂` preserves the epimorphism
`cokernel.π`). -/
-- blueprint.tex foundations:tate-les
theorem cokerProjL_surjective : Function.Surjective (cokerProjL (S := S) N) := by
  have : Epi ((forget₂ (Rep k (G ⧸ N)) (ModuleCat k)).map (cokernel.π (invariantsMidMap S N))) :=
    inferInstance
  exact (ModuleCat.epi_iff_surjective _).mp this

/-- **Cokernel exactness.** `range g' = ker (cokernel.π g')` at the level of
`k`-modules, obtained by pushing the abelian cokernel sequence of `g'` through the
exact forgetful functor `forget₂ (Rep k (G ⧸ N)) (ModuleCat k)`. -/
-- blueprint.tex foundations:tate-les
theorem cokernel_range_eq_ker :
    LinearMap.range ((forget₂ (Rep k (G ⧸ N)) (ModuleCat k)).map (invariantsMidMap S N)).hom
      = LinearMap.ker (cokerProjL (S := S) N) := by
  have hex := (ShortComplex.cokernelSequence_exact (invariantsMidMap S N)).map
      (forget₂ (Rep k (G ⧸ N)) (ModuleCat k))
  exact hex.moduleCat_range_eq_ker

/-- The kernel of the cokernel projection equals the kernel of `invariantsToH1`:
both equal `range g'` (cokernel exactness and `H⁰`-segment exactness). -/
-- blueprint.tex foundations:tate-les
theorem invariantsCokernel_ker_eq :
    LinearMap.ker (cokerProjL (S := S) N) = LinearMap.ker ((invariantsToH1 N hS).hom) := by
  have hB := (h0ShortComplex_exact N hS).moduleCat_range_eq_ker
  have hA := cokernel_range_eq_ker (S := S) N
  exact hA.symm.trans hB

/-- **The connecting embedding `C ↪ H¹(N, res X₁)`.** The cokernel error term
`C = cokernel (invariantsMidMap S N)` embeds into `H¹(N, res X₁)` via the map
`invariantsToH1` descended along the surjection `X₃^N ↠ C`; well-defined because
`ker (X₃^N ↠ C) = ker (invariantsToH1)` (`invariantsCokernel_ker_eq`). -/
-- blueprint.tex foundations:tate-les (Thm. 1.12)
noncomputable def invariantsCokernelToH1 :
    ↑(cokernel (invariantsMidMap S N)).V →ₗ[k] ↑(groupCohomology (Rep.res N.subtype S.X₁) 1) :=
  (Submodule.liftQ (LinearMap.ker (cokerProjL (S := S) N)) ((invariantsToH1 N hS).hom)
      (invariantsCokernel_ker_eq N hS).le).comp
    (LinearMap.quotKerEquivOfSurjective (cokerProjL (S := S) N)
      (cokerProjL_surjective N)).symm.toLinearMap

/-- **The connecting embedding is injective.** `liftQ` by the full kernel is
injective, and it is precomposed with a linear equivalence. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12)
theorem invariantsCokernelToH1_injective :
    Function.Injective (invariantsCokernelToH1 N hS) := by
  have hinj_lift : Function.Injective
      (Submodule.liftQ (LinearMap.ker (cokerProjL (S := S) N)) ((invariantsToH1 N hS).hom)
        (invariantsCokernel_ker_eq N hS).le) :=
    LinearMap.ker_eq_bot.mp
      (Submodule.ker_liftQ_eq_bot _ _ _ (invariantsCokernel_ker_eq N hS).ge)
  rw [invariantsCokernelToH1]
  exact hinj_lift.comp (LinearEquiv.injective _)

include hS in
/-- **Finiteness of the cokernel error term.** If every Tate cohomology group
`Ĥʲ(N, res X₁)` of the finite subgroup `N` is finite, then the cokernel error
term `C = cokernel (invariantsMidMap S N)` is finite.  Proof: `Ĥ¹ ≅ H¹` for the
positive range (`tateCohomologyIsoGroupCohomology`), so `H¹(N, res X₁)` is
finite; and `C` injects into it via the connecting embedding
`invariantsCokernelToH1`, hence is finite (`Finite.of_injective`). -/
-- blueprint.tex foundations:tate-les (Thm. 1.12)
theorem finite_invariantsCokernel [Finite ↥N]
    (hfin : ∀ j : ℤ, Finite (tateCohomology (Rep.res N.subtype S.X₁) j)) :
    Finite (cokernel (invariantsMidMap S N)).V := by
  -- Step 1: `H¹(N, res X₁)` is finite, transported from `Ĥ¹` via `Ĥ¹ ≅ H¹`.
  have h1 : Finite (groupCohomology (Rep.res N.subtype S.X₁) 1) := by
    have := hfin 1
    exact Finite.of_equiv _
      (TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.res N.subtype S.X₁) 1).toLinearEquiv.toEquiv
  -- Step 2: `C` injects into the finite `H¹` via `invariantsCokernelToH1`.
  have := h1
  exact Finite.of_injective _ (invariantsCokernelToH1_injective N hS)

include hS in
/-- **Right-exactness of the `N`-invariants of an SES from `H¹(N, res X₁) = 0`.**
For a short exact `S : 0 → X₁ → X₂ → X₃ → 0` of `Rep k G` and a normal `N ≤ G` with
vanishing `H¹(N, res X₁)`, the mapped map `(S.map (·)^N).g` is an epimorphism, i.e.
the `N`-invariants sequence is right exact.  This is the honest
invariants-cohomology input: `A ↦ A^N` is only left exact over a general
`CommRing`, and epi of `(·)^N.g` is exactly the `H¹(N, X₁)`-vanishing obstruction.

Proof: the cokernel `C = cokernel (invariantsMidMap S N)` embeds into
`H¹(N, res X₁)` (`invariantsCokernelToH1_injective`); with the target a
subsingleton, `C` is a subsingleton, so the cokernel projection `cokerProjL` is
`0`, hence `range (invariantsMidMap S N) = ker (cokerProjL) = ⊤`
(`cokernel_range_eq_ker`), i.e. the invariants middle map (defeq to
`(S.map (·)^N).g`) is surjective, i.e. epi (through the forgetful functor). -/
-- blueprint.tex foundations:tate-les (invariants right-exactness under `H¹(N,X₁)=0`)
theorem epi_invariantsMidMap_of_h1_isZero
    (h1 : IsZero (groupCohomology (Rep.res N.subtype S.X₁) 1)) :
    Epi (S.map (Rep.quotientToInvariantsFunctor (k := k) N)).g := by
  have hssH1 := ModuleCat.subsingleton_of_isZero h1
  have hssC : Subsingleton (cokernel (invariantsMidMap S N)).V :=
    ⟨fun a b => invariantsCokernelToH1_injective N hS (Subsingleton.elim _ _)⟩
  have hzero : cokerProjL (S := S) N = 0 := by ext x; exact Subsingleton.elim _ _
  have hrange := cokernel_range_eq_ker (S := S) N
  rw [hzero, LinearMap.ker_zero] at hrange
  have hsurj := LinearMap.range_eq_top.mp hrange
  -- Assemble epi of the invariants middle map through the forgetful functor,
  -- staying on the `ModuleCat` image so no heavy `forget₂` defeq is forced.
  have hepiMod : Epi ((forget₂ (Rep k (G ⧸ N)) (ModuleCat k)).map (invariantsMidMap S N)) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  have hepi : Epi (invariantsMidMap S N) :=
    (forget₂ (Rep k (G ⧸ N)) (ModuleCat k)).epi_of_epi_map hepiMod
  rw [ShortComplex.map_g]
  exact hepi

end RestrictedSES

section RelativeTNDimShiftFinal

/-! ## The Rep.quotientToInvariants up-to-finite relative Tate dimension-shift lemma

The final assembly (deliverable of parent `-3-1-4`): the abstract
`finite_relativeTNDimShift_of_finite_cokernel` reduced the shift to a single
finite-cokernel input `Finite C.V`; `finite_invariantsCokernel` supplies exactly
that from the finiteness of the subgroup error terms `Θ*(N, res Xₖ)`.  Composing
the two yields the faithful blueprint statement with hypotheses (a)/(b). -/

open ContinuousCohomology

variable {Γ : Type} [Group Γ] {N : Subgroup Γ} [N.Normal]
  [Finite (Γ ⧸ N)] [Finite ↥N] {S : ShortComplex (Rep ℤ Γ)}

/-- **Up-to-finite relative Tate dimension shift (final deliverable of `-3-1-4`).**
For a finite group `Γ`, `N ⊴ Γ` (both `Γ/N` and `N` finite), and a short exact
sequence of `Rep ℤ Γ` `0 → X₁ → X₂ → X₃ → 0`, suppose

* `ha` : the `N`-fixed middle layer is Tate-controlled,
  `∀ i, Finite (Θⁱ(Γ/N, X₂^N))`;
* `hb₁`, `hb₂`, `hb₃` : the subgroup error terms are finite in every degree,
  `∀ j, Finite (Θʲ(N, res Xₖ))` for `k = 1, 2, 3`.

Then for every `i`

  `Finite (Θⁱ(Γ/N, X₁^N)) ↔ Finite (Θⁱ⁻¹(Γ/N, X₃^N))`.

Proof: `hb₁` gives `Finite C.V` for the cokernel error term
`C = cokernel (fixedRepMap S.g N)` via `finite_invariantsCokernel` (which embeds
`C ↪ H¹(N, res X₁) ≅ Ĥ¹(N, res X₁)`), and then
`finite_relativeTNDimShift_of_finite_cokernel` performs the two-SES degree
descent using `ha`.  Faithfully to the blueprint the hypotheses `hb₂`, `hb₃`
(the `X₂`, `X₃` subgroup error terms) are recorded, though this route consumes
only `hb₁`: the cokernel `C` sits between `X₂^N` and `X₃^N` and is controlled by
the `X₁`-connecting map alone.  No `ℤ`-split hypothesis is needed here — the
restricted invariants SES stays short exact and left-exactness of invariants
supplies the embedding directly. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12); tn:nakayama-tate.
theorem finite_relativeTNDimShift
    (hS : S.ShortExact)
    (ha : ∀ i : ℤ, Finite (tateCohomology (Rep.quotientToInvariants S.X₂ N) i))
    (hb₁ : ∀ j : ℤ, Finite (tateCohomology (Rep.res N.subtype S.X₁) j))
    (_hb₂ : ∀ j : ℤ, Finite (tateCohomology (Rep.res N.subtype S.X₂) j))
    (_hb₃ : ∀ j : ℤ, Finite (tateCohomology (Rep.res N.subtype S.X₃) j))
    (i : ℤ) :
    Finite (tateCohomology (Rep.quotientToInvariants S.X₁ N) i) ↔
      Finite (tateCohomology (Rep.quotientToInvariants S.X₃ N) (i - 1)) :=
  finite_relativeTNDimShift_of_finite_cokernel hS ha
    (finite_invariantsCokernel N hS hb₁) i

end RelativeTNDimShiftFinal

end ClassFieldTheory
