/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNDimShift

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift


/-!
# Honest image/cokernel short-exact SES infrastructure for the pushed shiftDown SES

STEP 0 (DEFINITIONS/INFRA) of the honest-SES reformulation of the general-`n`
homology Mackey dimension-shift route (task
`profinite-cohom-homology-mackey-assembly-honest-ses-1`).  This module is the
**true replacement** for the four *refuted* single-SES families in
`HomologyMackeyGeneralEquality.lean`
(`shiftDownIter_map_{quotientToInvariants,quotientToCoinvariants,
resQuotientToCoinvariants,resQuotientToInvariants}_shortExact`).

## Why a single pushed SES is not short exact

Applying a `(co)invariants` functor `F` to the short exact shiftDown sequence

  `S := 0 → shiftDown(A₋q) → Ind_G(A₋q) → A₋q → 0`

does **not** give a short exact sequence of the mapped complex `S.map F`: the
functor `Rep.quotientToInvariantsFunctor N` is only **left** exact and
`Rep.quotientToCoinvariantsFunctor N` is only **right** exact.  A Tate group of
an *outer* term obstructs the missing exactness (the concrete refutation is the
Tate-`H⁰(ℤ/2, ℤ) = ℤ/2` counterexample recorded in the parent task
`profinite-cohom-homology-mackey-assembly-honest-ses`).

## The honest fix: split the mapped map through its (co)image

The remedy (documented in `ClassFieldTheory.RelativeTNDimShift`, section
`HonestSES`, for the invariants case) is to split the relevant mapped map
through its abelian (co)image into **two honest short exact sequences**:

* **Invariants (left exact).**  Split `g' := F.map S.g : F(X₂) → F(X₃)` through
  `K := Abelian.image g'`:
    - `invariantsSESImage`    : `0 → F(X₁) → F(X₂) → K → 0`  (needs left-exactness);
    - `invariantsSESCokernel` : `0 → K → F(X₃) → cokernel g' → 0`  (categorical).
  These are `ClassFieldTheory.{invariantsSESImage, invariantsSESCokernel}`,
  reused directly here.

* **Coinvariants (right exact — the categorical dual).**  Split
  `f' := F.map S.f : F(X₁) → F(X₂)` through the abelian **coimage**
  `coimage f' = cokernel (kernel.ι f')`:
    - `coinvariantsSESCokernel` : `0 → ker f' → F(X₁) → coimage f' → 0`
      (categorical: the cokernel sequence of `kernel.ι f'`);
    - `coinvariantsSESImage`    : `0 → coimage f' → F(X₂) → F(X₃) → 0`
      (needs right-exactness: `epi_g` + middle exactness).
  This is the exact op-dual of the invariants pair (image ↔ coimage,
  kernel ↔ cokernel, arrows reversed) and is built here.

## Coinvariants right-exactness

`Rep.quotientToCoinvariantsFunctor N` preserves finite colimits: forgetting the
`G ⧸ N`-action reduces it to `resFunctor N.subtype ⋙ coinvariantsFunctor k N`, a
composite of colimit-preserving functors (`resFunctor` is a left adjoint via
`Rep.resCoindAdjunction`; `coinvariantsFunctor` is a left adjoint via
`Rep.coinvariantsAdjunction`), and `forget₂ (Rep k (G ⧸ N)) (ModuleCat k)`
reflects finite colimits.  Hence it preserves epimorphisms and sends a short
exact sequence to a complex that is exact at its middle term (deliverables
`quotientToCoinvariantsFunctor_map_epi_g` / `quotientToCoinvariantsFunctor_map_exact`),
the right-exact dual of `InvariantsLeftExact.lean`.

## Deliverables at the shiftDown SES (for all `q`)

For the shiftDown short complex `shiftDownShortComplex (shiftDownIter A q)` and
each of the four Mackey functors `F_inv`, `F_coinv`, `F_coinvK`, `F_invK`, the
honest short-exact **pair** and its `.ShortExact` proofs, `sorry`-free.  The
`res ∘ …` variants over `U' := U.subgroupOf K` feed the *restricted* short
complex `S.map (Rep.resFunctor K.subtype)` (restriction is exact,
`Rep.shortExact_res`) into the same invariants/coinvariants splitting.

## Reuse

`ClassFieldTheory.{invariantsMidMap, invariantsSESImage, invariantsSESCokernel,
invariantsSESImage_shortExact, invariantsSESCokernel_shortExact}` (invariants
template); `TateCohomology.{shiftDownShortComplex, shiftDownShortComplex_shortExact,
shiftDownIter}`, `Rep.shortExact_res`; `Rep.quotientToCoinvariantsFunctor`,
`Rep.coinvariantsFunctor`, `Rep.resFunctor` + their adjunctions.

-- blueprint.tex profinite-cohom:functor-limit (b); foundations:ind-acyclic (Prop. 1.10);
--   foundations:tate-les (Thm. 1.12)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] {G : Type u} [Group G]

/-! ### Right-exactness of the coinvariants-on-a-quotient functor

The right-exact dual of `ContinuousCohomology.InvariantsLeftExact`. -/

/-- Forgetting the `G ⧸ N`-action from `Rep.quotientToCoinvariantsFunctor N`
yields the composite `resFunctor N.subtype ⋙ coinvariantsFunctor k N`, both of
whose factors are left adjoints and hence preserve finite colimits. -/
-- blueprint.tex foundations:tate-les (right-exactness of `A ↦ A_N`)
noncomputable def quotientToCoinvariantsForgetIso (N : Subgroup G) [N.Normal] :
    Rep.quotientToCoinvariantsFunctor (k := k) N ⋙ forget₂ (Rep k (G ⧸ N)) (ModuleCat k) ≅
      Rep.resFunctor N.subtype ⋙ Rep.coinvariantsFunctor k N :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y f; rfl)

/-- **Right-exactness of the coinvariants-on-a-quotient functor.**
`Rep.quotientToCoinvariantsFunctor N` preserves finite colimits.  Forgetting the
quotient action reduces it to `resFunctor N.subtype ⋙ coinvariantsFunctor k N`, a
composite of colimit-preserving functors, and `forget₂ (Rep k (G ⧸ N))
(ModuleCat k)` reflects finite colimits. -/
-- blueprint.tex foundations:tate-les (right-exactness of `A ↦ A_N`)
noncomputable instance quotientToCoinvariantsFunctor_preservesFiniteColimits
    (N : Subgroup G) [N.Normal] :
    PreservesFiniteColimits (Rep.quotientToCoinvariantsFunctor (k := k) N) := by
  have hcompRHS : PreservesFiniteColimits
      (Rep.resFunctor (k := k) N.subtype ⋙ Rep.coinvariantsFunctor k N) :=
    comp_preservesFiniteColimits _ _
  have hcomp : PreservesFiniteColimits
      (Rep.quotientToCoinvariantsFunctor (k := k) N ⋙
        forget₂ (Rep k (G ⧸ N)) (ModuleCat k)) :=
    preservesFiniteColimits_of_natIso (quotientToCoinvariantsForgetIso N).symm
  exact preservesFiniteColimits_of_reflects_of_preserves
    (Rep.quotientToCoinvariantsFunctor (k := k) N)
    (forget₂ (Rep k (G ⧸ N)) (ModuleCat k))

/-- **(a) Epi preservation.** Applying `Rep.quotientToCoinvariantsFunctor N` to a
short exact sequence keeps the right map an epimorphism (right-exactness). -/
-- blueprint.tex foundations:tate-les (coinvariants preserve epis)
theorem quotientToCoinvariantsFunctor_map_epi_g {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) (N : Subgroup G) [N.Normal] :
    Epi ((S.map (Rep.quotientToCoinvariantsFunctor (k := k) N)).g) := by
  have := hS.epi_g
  exact (Rep.quotientToCoinvariantsFunctor (k := k) N).map_epi S.g

/-- **(b) Middle exactness.** Applying `Rep.quotientToCoinvariantsFunctor N` to a
short exact sequence `S` yields a complex `S.map …` that is `Exact` at its middle
term `X₂_N`.  Together with `quotientToCoinvariantsFunctor_map_epi_g` this says the
induced sequence `X₁_N → X₂_N → X₃_N → 0` is right exact. -/
-- blueprint.tex foundations:tate-les (right-exactness of `A ↦ A_N`)
theorem quotientToCoinvariantsFunctor_map_exact {S : ShortComplex (Rep k G)}
    (hS : S.ShortExact) (N : Subgroup G) [N.Normal] :
    (S.map (Rep.quotientToCoinvariantsFunctor (k := k) N)).Exact := by
  have := hS.epi_g
  refine hS.exact.map_of_epi_of_preservesCokernel _ inferInstance ?_
  exact ((quotientToCoinvariantsFunctor_preservesFiniteColimits (k := k) N).preservesFiniteColimits
      (WalkingParallelPair)).preservesColimit

/-! ### The two honest coinvariants short exact sequences (op-dual of `HonestSES`)

Splitting the mapped first map `f' := F.map S.f : X₁_N → X₂_N` through its abelian
**coimage** `coimage f' = cokernel (kernel.ι f')`. -/

/-- The coinvariants-induced map `f' : X₁_N ⟶ X₂_N` whose coimage is split off to
build the two honest short exact sequences (op-dual of `invariantsMidMap`). -/
-- blueprint.tex foundations:tate-les
noncomputable abbrev coinvariantsMidMap (S : ShortComplex (Rep k G))
    (N : Subgroup G) [N.Normal] :
    (Rep.quotientToCoinvariantsFunctor (k := k) N).obj S.X₁ ⟶
      (Rep.quotientToCoinvariantsFunctor (k := k) N).obj S.X₂ :=
  (Rep.quotientToCoinvariantsFunctor (k := k) N).map S.f

/-- **Honest coinvariants SES (i).** `0 → ker f' → X₁_N → coimage f' → 0`, the
cokernel sequence of `kernel.ι f'` (`coimage f' = cokernel (kernel.ι f')`).  A
purely formal abelian kernel/cokernel sequence — the op-dual of
`invariantsSESCokernel`, needing no right-exactness.

`@[implicit_reducible]`: a transparent wrapper — Mathlib's `ShortComplex.cokernelSequence` of a
known map (as `invariantsSESCokernel`), with no API of its own. -/
-- blueprint.tex foundations:tate-les
@[implicit_reducible]
noncomputable def coinvariantsSESCokernel (S : ShortComplex (Rep k G))
    (N : Subgroup G) [N.Normal] : ShortComplex (Rep k (G ⧸ N)) :=
  ShortComplex.cokernelSequence (kernel.ι (coinvariantsMidMap S N))

/-- **Honest coinvariants SES (ii).** `0 → coimage f' → X₂_N → X₃_N → 0`, where
the mono `coimage f' → X₂_N` is `Abelian.factorThruCoimage f'` and the epi
`X₂_N → X₃_N` is `g' = F.map S.g` (`epi_g` by right-exactness).  The op-dual of
`invariantsSESImage`; needs right-exactness.

`@[implicit_reducible]`: a transparent wrapper — `ShortComplex.mk` of the known maps
`Abelian.factorThruCoimage f'` and `F.map S.g` (as `invariantsSESImage`), the zero condition
a `Prop` field. -/
-- blueprint.tex foundations:tate-les
@[implicit_reducible]
noncomputable def coinvariantsSESImage (S : ShortComplex (Rep k G))
    (N : Subgroup G) [N.Normal] : ShortComplex (Rep k (G ⧸ N)) :=
  ShortComplex.mk (Abelian.factorThruCoimage (coinvariantsMidMap S N))
    ((Rep.quotientToCoinvariantsFunctor (k := k) N).map S.g) <| by
    rw [← cancel_epi (Abelian.coimage.π (coinvariantsMidMap S N)), comp_zero,
      ← Category.assoc, Abelian.coimage.fac]
    exact (S.map (Rep.quotientToCoinvariantsFunctor (k := k) N)).zero

/-- **Honest coinvariants SES (i) is short exact.**  The cokernel sequence of
`kernel.ι f'`: `kernel.ι f'` is a mono, `coimage.π f' = cokernel.π (kernel.ι f')`
an epi, exact in the middle by `cokernelSequence_exact`.  No right-exactness
needed. -/
-- blueprint.tex foundations:tate-les
theorem coinvariantsSESCokernel_shortExact (S : ShortComplex (Rep k G))
    (N : Subgroup G) [N.Normal] :
    (coinvariantsSESCokernel S N).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact ShortComplex.cokernelSequence_exact (kernel.ι (coinvariantsMidMap S N))
  · exact (inferInstance : Mono (kernel.ι (coinvariantsMidMap S N)))
  · exact (inferInstance :
      Epi (cokernel.π (kernel.ι (coinvariantsMidMap S N))))

/-- **Honest coinvariants SES (ii) is short exact.**  Left map mono since
`factorThruCoimage` is always mono; right map epi by right-exactness
(`quotientToCoinvariantsFunctor_map_epi_g`); exact at the middle transported from
the right-exactness middle exactness `quotientToCoinvariantsFunctor_map_exact`
along the epi `coimage.π f'`. -/
-- blueprint.tex foundations:tate-les
theorem coinvariantsSESImage_shortExact {S : ShortComplex (Rep k G)}
    (N : Subgroup G) [N.Normal] (hS : S.ShortExact) :
    (coinvariantsSESImage S N).ShortExact := by
  have hmid := quotientToCoinvariantsFunctor_map_exact hS N
  have hepi := quotientToCoinvariantsFunctor_map_epi_g hS N
  -- Compare `S.map F` with `coinvariantsSESImage` via the epi `coimage.π f'`.
  let φ : S.map (Rep.quotientToCoinvariantsFunctor (k := k) N) ⟶
      coinvariantsSESImage S N :=
    { τ₁ := Abelian.coimage.π (coinvariantsMidMap S N)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        simp only [coinvariantsSESImage]
        exact (Abelian.coimage.fac (coinvariantsMidMap S N)).trans (Category.comp_id _).symm
      comm₂₃ := by
        exact (Category.id_comp _).trans (Category.comp_id _).symm }
  have : Epi φ.τ₁ := (inferInstance : Epi (Abelian.coimage.π (coinvariantsMidMap S N)))
  have : IsIso φ.τ₂ := (inferInstance : IsIso (𝟙 _))
  have : Mono φ.τ₃ := (inferInstance : Mono (𝟙 _))
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp hmid
  · exact (inferInstance : Mono (Abelian.factorThruCoimage (coinvariantsMidMap S N)))
  · exact hepi

/-! ### The four honest Mackey SES pairs at the shiftDown SES

For a finite group `G`, `A : Rep k G`, a normal subgroup `U ⊴ G`, and a subgroup
`K ≤ G`, and for every `q`, the honest image/cokernel pair (eight short-exactness
facts) obtained by pushing the short exact shiftDown SES
`shiftDownShortComplex (shiftDownIter A q)` through each of the four Mackey
functors.  These are TRUE (unlike the four refuted single-SES families) and are
the inputs consumed by the honest single-step δ reformulation (`…-honest-ses-2`).
-/

open ClassFieldTheory TateCohomology

variable [Finite G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] (K : Subgroup G)

/-- **`F_inv := quotientToInvariantsFunctor U` honest image SES** at
`shiftDownShortComplex (shiftDownIter A q)`, short exact via left-exactness. -/
-- blueprint.tex profinite-cohom:functor-limit (b); foundations:ind-acyclic (Prop. 1.10)
theorem shiftDownIter_invariantsSESImage_shortExact (q : ℕ) :
    (invariantsSESImage (shiftDownShortComplex (shiftDownIter A q)) U).ShortExact :=
  invariantsSESImage_shortExact U (shiftDownShortComplex_shortExact _)

/-- **`F_inv` honest cokernel SES** at `shiftDownShortComplex (shiftDownIter A q)`
(purely categorical kernel/cokernel sequence). -/
-- blueprint.tex profinite-cohom:functor-limit (b)
theorem shiftDownIter_invariantsSESCokernel_shortExact (q : ℕ) :
    (invariantsSESCokernel (shiftDownShortComplex (shiftDownIter A q)) U).ShortExact :=
  invariantsSESCokernel_shortExact _ U

/-- **`F_coinv := quotientToCoinvariantsFunctor U` honest image SES** at
`shiftDownShortComplex (shiftDownIter A q)`, short exact via right-exactness. -/
-- blueprint.tex profinite-cohom:functor-limit (b); foundations:ind-acyclic (Prop. 1.10)
theorem shiftDownIter_coinvariantsSESImage_shortExact (q : ℕ) :
    (coinvariantsSESImage (shiftDownShortComplex (shiftDownIter A q)) U).ShortExact :=
  coinvariantsSESImage_shortExact U (shiftDownShortComplex_shortExact _)

/-- **`F_coinv` honest cokernel SES** at `shiftDownShortComplex (shiftDownIter A q)`
(purely categorical kernel/cokernel sequence). -/
-- blueprint.tex profinite-cohom:functor-limit (b)
theorem shiftDownIter_coinvariantsSESCokernel_shortExact (q : ℕ) :
    (coinvariantsSESCokernel (shiftDownShortComplex (shiftDownIter A q)) U).ShortExact :=
  coinvariantsSESCokernel_shortExact _ U

/-- **`F_invK := resFunctor K.subtype ⋙ quotientToInvariantsFunctor U'` honest
image SES** over `U' := U.subgroupOf K`, at the `K`-restricted shiftDown SES.
Restriction is exact (`Rep.shortExact_res`), so the same invariants
splitting applies. -/
-- blueprint.tex profinite-cohom:functor-limit (b); foundations:ind-acyclic (Prop. 1.10)
theorem shiftDownIter_resInvariantsSESImage_shortExact (q : ℕ) :
    (invariantsSESImage
      ((shiftDownShortComplex (shiftDownIter A q)).map (Rep.resFunctor K.subtype))
      (U.subgroupOf K)).ShortExact :=
  invariantsSESImage_shortExact (U.subgroupOf K)
    ((Rep.shortExact_res K.subtype).2 (shiftDownShortComplex_shortExact _))

/-- **`F_invK` honest cokernel SES** over `U' := U.subgroupOf K`, at the
`K`-restricted shiftDown SES (purely categorical). -/
-- blueprint.tex profinite-cohom:functor-limit (b)
theorem shiftDownIter_resInvariantsSESCokernel_shortExact (q : ℕ) :
    (invariantsSESCokernel
      ((shiftDownShortComplex (shiftDownIter A q)).map (Rep.resFunctor K.subtype))
      (U.subgroupOf K)).ShortExact :=
  invariantsSESCokernel_shortExact _ (U.subgroupOf K)

/-- **`F_coinvK := resFunctor K.subtype ⋙ quotientToCoinvariantsFunctor U'` honest
image SES** over `U' := U.subgroupOf K`, at the `K`-restricted shiftDown SES,
short exact via right-exactness (restriction is exact). -/
-- blueprint.tex profinite-cohom:functor-limit (b); foundations:ind-acyclic (Prop. 1.10)
theorem shiftDownIter_resCoinvariantsSESImage_shortExact (q : ℕ) :
    (coinvariantsSESImage
      ((shiftDownShortComplex (shiftDownIter A q)).map (Rep.resFunctor K.subtype))
      (U.subgroupOf K)).ShortExact :=
  coinvariantsSESImage_shortExact (U.subgroupOf K)
    ((Rep.shortExact_res K.subtype).2 (shiftDownShortComplex_shortExact _))

/-- **`F_coinvK` honest cokernel SES** over `U' := U.subgroupOf K`, at the
`K`-restricted shiftDown SES (purely categorical). -/
-- blueprint.tex profinite-cohom:functor-limit (b)
theorem shiftDownIter_resCoinvariantsSESCokernel_shortExact (q : ℕ) :
    (coinvariantsSESCokernel
      ((shiftDownShortComplex (shiftDownIter A q)).map (Rep.resFunctor K.subtype))
      (U.subgroupOf K)).ShortExact :=
  coinvariantsSESCokernel_shortExact _ (U.subgroupOf K)

end ContinuousCohomology
