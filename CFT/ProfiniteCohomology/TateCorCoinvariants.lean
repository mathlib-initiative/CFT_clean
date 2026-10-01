/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.CoinvariantsIndCorLayer
import CFT.ProfiniteCohomology.FiniteLayers
import CFT.Foundations.ChangeOfGroup
import Mathlib.RepresentationTheory.FiniteIndex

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

* `CFT.ProfiniteCohomology.corLayerCoinvCoeffIso` — the coefficient `Rep` iso
  `corLayerCoinvCoeff B N K ≅ Res(B_N)` over `corLayerSubgroup K N`.
* `CFT.ProfiniteCohomology.coindCoinvIso` — the main iso (deliverable).

## Reuse

`quotientToCoinvariantsIndCorLayerIso` / `corLayerCoinvCoeff`
(`CoinvariantsIndCorLayer.lean`); `Rep.indCoindIso` (Mathlib `FiniteIndex.lean`);
`Rep.quotientToCoinvariantsFunctor`, `Representation.Coinvariants.lift/mk`
(Mathlib `Coinvariants.lean`); `corLayerEquiv` / `corLayerSubgroup`
(`CorestrictionLimit.lean`).

-- blueprint.tex profinite-cohom:functor-limit (c) (coind commutes with N-coinvariants)
-/

open CategoryTheory Rep Representation CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

-- Route P (p15-finite-refactor-6-3): hypothesis binders [Fintype _] -> [Finite _];
-- enumerations are supplied locally via Fintype.ofFinite (Route-P idiom).
attribute [local instance] Fintype.ofFinite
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

@[simp]
lemma corLayerCoinvForward_mk (hNK : N ≤ K) (v : B.V) :
    corLayerCoinvForward hNK
        (Coinvariants.mk ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) v)
      = Coinvariants.mk (B.ρ.comp N.subtype) v := rfl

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
    -- Reduce the `corLayerSubgroup`-element `g` to a class `k̄ : K ⧸ (N∩K)`.
    have key : ∀ c : K ⧸ N.subgroupOf K,
        (Rep.res (corLayerSubgroup K N).subtype (quotientToCoinvariants B N)).ρ
              (corLayerEquiv K N c)
            ∘ₗ (corLayerCoinvCoeffLinearEquiv hNK).toLinearMap
          = (corLayerCoinvCoeffLinearEquiv hNK).toLinearMap
            ∘ₗ (corLayerCoinvCoeff B N K).ρ (corLayerEquiv K N c) := by
      intro c
      refine QuotientGroup.induction_on c fun a => ?_
      refine LinearMap.ext fun z => ?_
      refine Coinvariants.induction_on z fun v => ?_
      -- `corLayerEquiv K N (mk (N∩K) a)` maps to `mk' N (a : Q)` in `Q/N`.
      have he : ((corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a) :
            Q ⧸ N)) = QuotientGroup.mk' N ((a : Q)) := by
        rw [corLayerEquiv_coe]; rfl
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
      -- Inner value of the `corLayerCoinvCoeff`-action on the class of `v`.
      have hinner : (corLayerCoinvCoeff B N K).ρ
            (corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a))
            (Coinvariants.mk
              ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) v)
          = Coinvariants.mk
              ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) (B.ρ (a : Q) v) :=
        (LinearMap.congr_fun hcoeff
            (Coinvariants.mk ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) v)).trans
          (quotientToCoinvariants_mk_apply (Rep.res K.subtype B) (N.subgroupOf K) a v)
      -- Right-hand side.
      have hR : corLayerCoinvForward hNK
            ((corLayerCoinvCoeff B N K).ρ
              (corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a))
              (Coinvariants.mk
                ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) v))
          = Coinvariants.mk (B.ρ.comp N.subtype) (B.ρ (a : Q) v) :=
        (congrArg (corLayerCoinvForward hNK) hinner).trans
          (corLayerCoinvForward_mk hNK (B.ρ (a : Q) v))
      -- Left-hand side.
      have hLforward : corLayerCoinvForward hNK
            (Coinvariants.mk ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) v)
          = Coinvariants.mk (B.ρ.comp N.subtype) v := corLayerCoinvForward_mk hNK v
      have hstep : (Rep.res (corLayerSubgroup K N).subtype (quotientToCoinvariants B N)).ρ
            (corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a))
            (Coinvariants.mk (B.ρ.comp N.subtype) v)
          = Coinvariants.mk (B.ρ.comp N.subtype) (B.ρ (a : Q) v) := by
        change (quotientToCoinvariants B N).ρ
            ((corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a) : Q ⧸ N))
            (Coinvariants.mk (B.ρ.comp N.subtype) v) = _
        rw [he]; exact quotientToCoinvariants_mk_apply B N (a : Q) v
      have hL : (Rep.res (corLayerSubgroup K N).subtype (quotientToCoinvariants B N)).ρ
            (corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a))
            (corLayerCoinvForward hNK
              (Coinvariants.mk
                ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) v))
          = Coinvariants.mk (B.ρ.comp N.subtype) (B.ρ (a : Q) v) :=
        (congrArg (_root_.DFunLike.coe
          ((Rep.res (corLayerSubgroup K N).subtype (quotientToCoinvariants B N)).ρ
            (corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a)))) hLforward).trans hstep
      change (Rep.res (corLayerSubgroup K N).subtype (quotientToCoinvariants B N)).ρ
            (corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a))
            (corLayerCoinvForward hNK
              (Coinvariants.mk
                ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) v))
          = corLayerCoinvForward hNK
              ((corLayerCoinvCoeff B N K).ρ
                (corLayerEquiv K N (QuotientGroup.mk' (N.subgroupOf K) a))
                (Coinvariants.mk
                  ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) v))
      exact hL.trans hR.symm
    have hk := key ((corLayerEquiv K N).symm g)
    rw [MulEquiv.apply_symm_apply] at hk
    exact hk.symm

end Coeff

section Main

noncomputable local instance instFintypeQuotNCoindCoinv : Fintype (Q ⧸ N) :=
  Fintype.ofFinite _

-- Performance (`hygiene-heartbeats-20`): the Shapiro-route composite chains
-- several heavy `Rep`-level isos; MEASURED elaboration cost is ~338k heartbeats,
-- so the over-ceiling `maxHeartbeats 1600000` override was lowered to 400000
-- (the smallest policy-clean budget above the measured cost; the transport API
-- does not cover this single multi-iso assembly step). The `synthInstance`
-- budget below is retained for the same assembly.
set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 800000 in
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

end CFT.ProfiniteCohomology
