/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.CoinvariantsIndCorLayer

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup

public import Mathlib.RepresentationTheory.FiniteIndex

/-!
# Coinduction commutes with `N`-coinvariants (the coinflation/`H_0` bridge)

For a **finite** group `Q`, a subgroup `K : Subgroup Q`, a normal subgroup
`N : Subgroup Q` with `N ≤ K`, and coefficients `B : Rep k Q`, this module
constructs the coinvariants (`H_0` / homology) counterpart of `coindFixedIso`
(`TateCorInvariants.lean`): an honest `Rep` isomorphism identifying the
`N`-coinvariants of the coinduced module `Coind_K^Q(Res_K B)` with the *layer*
coinduced module `Coind_{corLayerSubgroup K N}^{Q/N}(Res(B_N))`.

Whereas `coindFixedIso` identifies the `N`-INVARIANTS
`fixedRep (coind_K^Q (res_K B)) N` with `coind_{corLayerSubgroup K N}^{Q/N}
(res (fixedRep B N))`, this file provides the `N`-COINVARIANTS identification
needed by the coinflation half (route B) of the negative-degree
deflation/Shapiro square.

## Construction (Shapiro / `Ind`-side base change route)

`Q` is finite, so `K` and `corLayerSubgroup K N` have finite index and Mathlib's
`Rep.indCoindIso` identifies `Coind` with `Ind`.  We therefore reduce to the
already-landed `Ind`-side base change `quotientToCoinvariantsIndCorLayerIso`:

  `(A_N)` of `Coind_K^Q(Res_K B)`
    ≅ `(A_N)` of `Ind_K^Q(Res_K B)`                       (functorial `Coind ≅ Ind`)
    ≅ `Ind_{corLayerSubgroup K N}^{Q/N}(corLayerCoinvCoeff B N K)`
                                                           (`…IndCorLayerIso`)
    ≅ `Coind_{corLayerSubgroup K N}^{Q/N}(corLayerCoinvCoeff B N K)`
                                                           (`indCoindIso`)
    ≅ `Coind_{corLayerSubgroup K N}^{Q/N}(Res(B_N))`      (coefficient iso).

The coefficient isomorphism `corLayerCoinvCoeffIso` is the coinvariants analogue
of `corLayerCoeff` (`CorestrictionLimit.lean`): because `N ≤ K`, the
`N.subgroupOf K`-coinvariants of `Res_K B` and the `N`-coinvariants of `B` are
literally the same quotient of `B.V` (same generators `ρ n x - x`, `n ∈ N`), so
the underlying map is the identity descended through both quotients.

## Main declarations

* `ContinuousCohomology.corLayerCoinvCoeffIso` — the coefficient `Rep` iso
  `corLayerCoinvCoeff B N K ≅ Res(B_N)` over `corLayerSubgroup K N`.
* `ContinuousCohomology.coindCoinvIso` — the main iso (deliverable).

## Reuse

`quotientToCoinvariantsIndCorLayerIso` / `corLayerCoinvCoeff`
(`CoinvariantsIndCorLayer.lean`); `Rep.indCoindIso` (Mathlib `FiniteIndex.lean`);
`Rep.quotientToCoinvariantsFunctor`, `Representation.Coinvariants.lift/mk`
(Mathlib `Coinvariants.lean`); `corLayerEquiv` / `corLayerSubgroup`
(`CorestrictionLimit.lean`).

-- blueprint.tex profinite-cohom:functor-limit (c) (coind commutes with N-coinvariants)
-/

@[expose] public section

open CategoryTheory Rep Representation TateCohomology

namespace ContinuousCohomology

universe u

-- Route P (p15-finite-refactor-6-3): hypothesis binders [Fintype _] -> [Finite _];
-- enumerations are supplied locally via `Fintype.ofFinite` (Route-P idiom). The source carried a
-- file-level `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1)
-- forbids; a named `local instance` is `instanceReducible`, so it unfolds at `.implicit`
-- transparency (same idiom as `CFT/ProfiniteCohomology/Deflation.lean`).
noncomputable local instance instFintypeOfFiniteTateCorCoinv (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {k Q : Type u} [CommRing k] [Group Q] [Finite Q]
  (B : Rep k Q) (K N : Subgroup Q) [N.Normal]

section Coeff

variable {B K N}

/-- The forward coefficient map `(Res_K B)_{N∩K} → B_N`, descent of the identity
`B.V → B.V` through both coinvariants quotients.  Well defined because for
`x ∈ N.subgroupOf K` we have `(x : Q) ∈ N`, so `mk_N (ρ (x:Q) v) = mk_N v`. -/
noncomputable def corLayerCoinvForward (_hNK : N ≤ K) :
    (corLayerCoinvCoeff B N K).V →ₗ[k]
      (quotientToCoinvariants B N).V :=
  Coinvariants.lift ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype)
    (Coinvariants.mk (B.ρ.comp N.subtype))
    (fun x => by
      refine LinearMap.ext fun v => ?_
      change Coinvariants.mk (B.ρ.comp N.subtype) (B.ρ ((x : K) : Q) v)
        = Coinvariants.mk (B.ρ.comp N.subtype) v
      exact Coinvariants.mk_self_apply (B.ρ.comp N.subtype)
        ⟨((x : K) : Q), Subgroup.mem_subgroupOf.mp x.2⟩ v)

/-- The inverse coefficient map `B_N → (Res_K B)_{N∩K}`, descent of the identity
`B.V → B.V`.  Well defined because for `n ∈ N` we have `(n : Q) ∈ K` (`N ≤ K`),
giving the element `⟨(n:Q), _⟩ ∈ N.subgroupOf K` with `ρ (n:Q) v ∼ v`. -/
noncomputable def corLayerCoinvInverse (hNK : N ≤ K) :
    (quotientToCoinvariants B N).V →ₗ[k]
      (corLayerCoinvCoeff B N K).V :=
  Coinvariants.lift (B.ρ.comp N.subtype)
    (Coinvariants.mk ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype))
    (fun n => by
      refine LinearMap.ext fun v => ?_
      change Coinvariants.mk ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype)
            (B.ρ ((n : Q)) v)
        = Coinvariants.mk ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) v
      exact Coinvariants.mk_self_apply
        ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype)
        ⟨⟨(n : Q), hNK n.2⟩, Subgroup.mem_subgroupOf.mpr n.2⟩ v)

/-- The coefficient linear identification `(Res_K B)_{N∩K} ≃ₗ B_N`, both being the
same quotient `B.V ⧸ ⟨ρ n v - v | n ∈ N⟩`. -/
noncomputable def corLayerCoinvCoeffLinearEquiv (hNK : N ≤ K) :
    (corLayerCoinvCoeff B N K).V ≃ₗ[k]
      (quotientToCoinvariants B N).V where
  toFun := corLayerCoinvForward hNK
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := corLayerCoinvInverse hNK
  left_inv z := by refine Coinvariants.induction_on z fun x => ?_; rfl
  right_inv y := by refine Coinvariants.induction_on y fun x => ?_; rfl

omit [Finite Q] in
/-- The forward map of `corLayerCoinvCoeffLinearEquiv` is `corLayerCoinvForward` (the
structure's intended unfolding point; consumers rewrite with it instead of unfolding). -/
lemma corLayerCoinvCoeffLinearEquiv_apply (hNK : N ≤ K) (x : (corLayerCoinvCoeff B N K).V) :
    corLayerCoinvCoeffLinearEquiv hNK x = corLayerCoinvForward hNK x := rfl

omit [Finite Q] in
@[simp]
lemma corLayerCoinvForward_mk (hNK : N ≤ K) (v : B.V) :
    corLayerCoinvForward hNK
        (Coinvariants.mk ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) v)
      = Coinvariants.mk (B.ρ.comp N.subtype) v := rfl

omit [Finite Q] in
/-- The `corLayerCoinvCoeff`-action of the corestriction-layer class of `a : K` on the class
of `v` is the class of `B.ρ a v` (both actions are the residual `K ⧸ (N∩K)`-action).
Extracted from the equivariance proof of `corLayerCoinvCoeffIso`. -/
theorem corLayerCoinvCoeff_ρ_corLayerEquiv_mk (a : K) (v : B.V) :
    (corLayerCoinvCoeff B N K).ρ (corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a))
        (Coinvariants.mk ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) v)
      = Coinvariants.mk ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype)
          (B.ρ (a : Q) v) := by
  -- The `corLayerCoinvCoeff`-action is the `D₀`-action along `mk' (N∩K) a`
  -- (proved in term mode to avoid `rw` motive re-checks across the `res`
  -- coercion, which are ill-typed at `instances` transparency).
  have hcoeff : (corLayerCoinvCoeff B N K).ρ
        (corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a))
      = (quotientToCoinvariants (Rep.res K.subtype B)
          (N.subgroupOf K)).ρ (QuotientGroup.mk' (N.subgroupOf K) a) := by
    change (quotientToCoinvariants (Rep.res K.subtype B) (N.subgroupOf K)).ρ
        ((corLayerEquiv K N).symm.toMonoidHom
          (corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a))) = _
    congr 1
    exact (corLayerEquiv K N).symm_apply_apply _
  exact (LinearMap.congr_fun hcoeff
      (Coinvariants.mk ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) v)).trans
    (quotientToCoinvariants_mk_apply (Rep.res K.subtype B) (N.subgroupOf K) a v)

omit [Finite Q] in
/-- The action of the corestriction-layer class of `a : K` on the class of `v` in
`Res(B_N)` is the class of `B.ρ a v`. Extracted from the equivariance proof of
`corLayerCoinvCoeffIso`. -/
theorem res_quotientToCoinvariants_ρ_corLayerEquiv_mk (a : K) (v : B.V) :
    (Rep.res (corLayerSubgroup K N).subtype (quotientToCoinvariants B N)).ρ
        (corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a))
        (Coinvariants.mk (B.ρ.comp N.subtype) v)
      = Coinvariants.mk (B.ρ.comp N.subtype) (B.ρ (a : Q) v) := by
  -- `corLayerEquiv K N (mk (N∩K) a)` maps to `mk' N (a : Q)` in `Q/N`.
  have he : ((corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a) :
        Q ⧸ N)) = QuotientGroup.mk' N ((a : Q)) := by
    rw [corLayerEquiv_coe]; rfl
  change (quotientToCoinvariants B N).ρ
      ((corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a) : Q ⧸ N))
      (Coinvariants.mk (B.ρ.comp N.subtype) v) = _
  rw [he]; exact quotientToCoinvariants_mk_apply B N (a : Q) v

/-- **Coefficient identification for the coinvariants layer bridge.**  The
`corLayer`-transported `N.subgroupOf K`-coinvariants of `Res_K B` are the
`N`-coinvariants of `B`, restricted along `(corLayerSubgroup K N).subtype`.  The
coinvariants analogue of `corLayerCoeff`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (coefficient module `B_N` common)
noncomputable def corLayerCoinvCoeffIso (hNK : N ≤ K) :
    corLayerCoinvCoeff B N K ≅
      Rep.res (corLayerSubgroup K N).subtype (quotientToCoinvariants B N) :=
  Rep.mkIso <| Representation.Equiv.mk (corLayerCoinvCoeffLinearEquiv hNK) <| by
    intro g
    -- Reduce `g` to the class of `a : K`, and the vector to the class of `v : B.V`; both
    -- sides are then the class of `B.ρ a v` (the two extracted lemmas above).
    obtain ⟨c, rfl⟩ := (corLayerEquiv K N).surjective g
    refine QuotientGroup.induction_on c fun a => ?_
    refine LinearMap.ext fun z => ?_
    refine Coinvariants.induction_on z fun v => ?_
    change corLayerCoinvForward hNK
          ((corLayerCoinvCoeff B N K).ρ
            (corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a))
            (Coinvariants.mk ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) v))
        = (Rep.res (corLayerSubgroup K N).subtype (quotientToCoinvariants B N)).ρ
          (corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a))
          (corLayerCoinvForward hNK
            (Coinvariants.mk ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) v))
    rw [corLayerCoinvCoeff_ρ_corLayerEquiv_mk, corLayerCoinvForward_mk, corLayerCoinvForward_mk,
      res_quotientToCoinvariants_ρ_corLayerEquiv_mk]

omit [Finite Q] in
/-- The underlying map of `corLayerCoinvCoeffIso` is `corLayerCoinvForward` (the API through
which consumers read the iso off, instead of unfolding `Rep.mkIso`). -/
lemma corLayerCoinvCoeffIso_hom_hom_apply (hNK : N ≤ K) (x : (corLayerCoinvCoeff B N K).V) :
    (corLayerCoinvCoeffIso hNK).hom.hom x = corLayerCoinvForward hNK x := rfl

end Coeff

section Main

noncomputable local instance instFintypeQuotNCoindCoinv : Fintype (Q ⧸ N) :=
  Fintype.ofFinite _

set_option maxHeartbeats 400000 in
-- Performance (`hygiene-heartbeats-20`): the Shapiro-route composite chains
-- several heavy `Rep`-level isos; MEASURED elaboration cost is ~338k heartbeats,
-- so the over-ceiling `maxHeartbeats 1600000` override was lowered to 400000
-- (the smallest policy-clean budget above the measured cost; the transport API
-- does not cover this single multi-iso assembly step). The former
-- `synthInstance.maxHeartbeats 800000` override is not needed (removed in the port).
/-- **Coinduction commutes with `N`-coinvariants** (iso of `Q/N`-representations):
`(Coind_K^Q(Res_K B))_N ≅ Coind_{corLayerSubgroup K N}^{Q/N}(Res(B_N))`.
This is the coinvariants/`H_0` counterpart of `coindFixedIso`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (coind commutes with N-coinvariants)
noncomputable def coindCoinvIso (hNK : N ≤ K) :
    quotientToCoinvariants (Rep.coind K.subtype (Rep.res K.subtype B)) N
      ≅ Rep.coind (corLayerSubgroup K N).subtype
          (Rep.res (corLayerSubgroup K N).subtype (quotientToCoinvariants B N)) := by
  classical
  exact
    (quotientToCoinvariantsFunctor k N).mapIso
        (Rep.indCoindIso (Rep.res K.subtype B)).symm ≪≫
      quotientToCoinvariantsIndCorLayerIso B N K ≪≫
      Rep.indCoindIso (corLayerCoinvCoeff B N K) ≪≫
      (coindFunctor k (corLayerSubgroup K N).subtype).mapIso (corLayerCoinvCoeffIso hNK)

end Main

end ContinuousCohomology
