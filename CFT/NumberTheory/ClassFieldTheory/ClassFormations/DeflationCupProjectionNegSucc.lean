/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationCupProjection


/-!
# Deflation–cup leg, `q ≤ -2` branch (`q = Int.negSucc m`, `m ≥ 1`)

blueprint.tex `eq:finrec-infl-cup` (A-side quotient deflation, general degree);
`profinite-cohom:deflation`.

This module supplies the **Tate degree `q ≤ -2` branch** of the deflation–cup leg
(parent `class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3-2-2`), the exact
`q ≤ -2` analogue of `deflCupAt_negOne`
(`CFT/ClassFormations/DeflationCupProjectionNegOne.lean`, the `q = -1` branch).

The braided leg lemma `deflCupAt_negSucc` proves the `DeflCupAt`-shaped
compatibility identity at bidegree `(p, Int.negSucc m)` (`m ≥ 1`, so `q ≤ -2`,
and `p ≥ m + 3` so `p + q ≥ 2`).  Its proof is a **machine-checked reduction**
that mirrors `deflCupAt_negOne` verbatim: graded-commutativity of the Tate cup
product (`groupCohomology.tateCup_graded_comm`) moves the special (deflation) factor to
the front on both cups, the shared sign `(-1)^{(p·q).natAbs}` cancels on both
sides, and the mixed `(p, q)` deflation-slot orientation becomes the native
negative-first-slot `(Int.negSucc m, p)` orientation (second slot `p ≥ 2`).  The
restricted swapped pairing equals `res` of the swapped pairing because `Rep.res`
is braided monoidal (`hψ`).  The residual, native-orientation projection identity
`deflCupProj_negSucc` (the genuine per-branch cochain content) is a strictly
smaller obligation, deferred to child
`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3-2-2-3-1`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory groupCohomology
open TateCohomology ContinuousCohomology

namespace ClassFieldTheory

/-- Module-local `Fintype` from `Finite` (replaces port-source's file-level
`attribute [local instance] Fintype.ofFinite`, PORT_STANDARD rule 1). -/
noncomputable local instance instFintypeOfFiniteDCPNS (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

-- blueprint.tex foundations:tate-def (Def. 1.11) — `Fin.partialProd` commutes with a group iso
/-- `Fin.partialProd` intertwines coordinatewise application of the inverse group
isomorphism `e.symm`: `∏_{<j} e.symm (y i) = e.symm (∏_{<j} y i)`.  This is the
bijective-relabel companion of `Phi_pull`'s `hpp` (which uses a plain group hom `π`);
here the hom is the `MulEquiv` `e.symm`, so the reindex introduces no fibre sum. -/
private lemma partialProd_symm_map {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) {n : ℕ} (y : Fin n → H₂) (j : Fin (n + 1)) :
    Fin.partialProd (fun i => e.symm (y i)) j = e.symm (Fin.partialProd y j) := by
  induction j using Fin.induction with
  | zero => simp only [Fin.partialProd_zero, map_one]
  | succ j ih => rw [Fin.partialProd_succ, Fin.partialProd_succ, map_mul, ih]

/-- The relabel of an equivariant value function along a group isomorphism `e : H₁ ≃* H₂`
and a coefficient map `A ⟶ Rep.res e B` is equivariant: `tbar ↦ φinv (xbar₀ (e.symm ∘ tbar))`. -/
private lemma relabel_mem_equivariantValueFun {k H₁ H₂ : Type} [CommRing k] [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂} (φinv : A ⟶ Rep.res e.toMonoidHom B) (n : ℕ)
    (xbar₀ : Rep.EquivariantValueFun A (Fin n → H₁)) :
    (fun tbar : Fin n → H₂ => φinv.hom ((xbar₀ : (Fin n → H₁) → A) (fun i => e.symm (tbar i))))
      ∈ Rep.EquivariantValueFun B (Fin n → H₂) := by
  refine (Rep.mem_equivariantValueFun _ _).2 fun g tbar => ?_
  change φinv.hom ((xbar₀ : (Fin n → H₁) → A) (fun i => e.symm ((g • tbar) i)))
      = B.ρ g (φinv.hom ((xbar₀ : (Fin n → H₁) → A) (fun i => e.symm (tbar i))))
  have hact : (fun i => e.symm ((g • tbar) i)) = (e.symm g) • (fun i => e.symm (tbar i)) := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [hact, Rep.EquivariantValueFun.apply_smul xbar₀ (e.symm g), Rep.hom_comm_apply,
    Rep.coe_res_obj_ρ', MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]

/-- Pulling a complete-resolution cocycle back along an injective change-of-group chain map:
if the chain map of `ψ` (along an injective `f`, with `ψ` mono) sends `reduce B m xbar` to
`reduce A m xbar₀` and `xbar₀` is a complete-resolution cocycle, then so is `xbar`.  Extracted from
`tateCohomologyIsoOfCompatiblePair_negSucc_inv_tateNegClass` (long-proof rule). -/
private lemma isCompleteResolutionCocycle_of_chainsMap_reduce
    {k H₁ H₂ : Type} [CommRing k] [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    [DecidableEq H₁] [DecidableEq H₂] {A : Rep k H₁} {B : Rep k H₂}
    (f : H₂ →* H₁) (hf : Function.Injective f) (ψ : B ⟶ Rep.res f A) [Mono ψ] (m : ℕ)
    {xbar : Rep.EquivariantValueFun B (Fin (m + 1) → H₂)}
    {xbar₀ : Rep.EquivariantValueFun A (Fin (m + 1) → H₁)}
    (hxbar₀ : TateCohomology.IsCompleteResolutionCocycle A m xbar₀)
    (hrel : (groupHomology.chainsMap f ψ).f m (TateCohomology.reduce B m xbar)
      = TateCohomology.reduce A m xbar₀) :
    TateCohomology.IsCompleteResolutionCocycle B m xbar := by
  rw [← TateCohomology.reduce_d_eq_zero_iff]
  set j := (ComplexShape.down ℕ).next m with hj
  have hA0 : (groupHomology.inhomogeneousChains A).d m j
      (TateCohomology.reduce A m xbar₀) = 0 := by
    have h := (TateCohomology.reduce_d_eq_zero_iff A m xbar₀).mpr hxbar₀
    rwa [← hj] at h
  have : Mono ((groupHomology.chainsMap f ψ).f j) := groupHomology.chainsMap_f_map_mono f ψ hf j
  apply (ModuleCat.mono_iff_injective ((groupHomology.chainsMap f ψ).f j)).1 inferInstance
  rw [map_zero]
  have hcomm := congrArg ModuleCat.Hom.hom ((groupHomology.chainsMap f ψ).comm m j)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at hcomm
  have hval := LinearMap.congr_fun hcomm (TateCohomology.reduce B m xbar)
  simp only [LinearMap.comp_apply] at hval
  rw [← hval, hrel, hA0]

/-- Under the same hypotheses, the change-of-group cycle map sends `reduceCycle B m xbar` to
`reduceCycle A m xbar₀`.  Extracted from
`tateCohomologyIsoOfCompatiblePair_negSucc_inv_tateNegClass` (long-proof rule). -/
private lemma cyclesMap_reduceCycle_of_chainsMap_reduce
    {k H₁ H₂ : Type} [CommRing k] [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    [DecidableEq H₁] [DecidableEq H₂] {A : Rep k H₁} {B : Rep k H₂}
    (f : H₂ →* H₁) (ψ : B ⟶ Rep.res f A) (m : ℕ)
    {xbar : Rep.EquivariantValueFun B (Fin (m + 1) → H₂)}
    {xbar₀ : Rep.EquivariantValueFun A (Fin (m + 1) → H₁)}
    (hxbar : TateCohomology.IsCompleteResolutionCocycle B m xbar)
    (hxbar₀ : TateCohomology.IsCompleteResolutionCocycle A m xbar₀)
    (hrel : (groupHomology.chainsMap f ψ).f m (TateCohomology.reduce B m xbar)
      = TateCohomology.reduce A m xbar₀) :
    groupHomology.cyclesMap f ψ m (TateCohomology.reduceCycle B m xbar hxbar)
      = TateCohomology.reduceCycle A m xbar₀ hxbar₀ := by
  apply (ModuleCat.mono_iff_injective (groupHomology.iCycles A m)).1 inferInstance
  have hpt := congrArg ModuleCat.Hom.hom
    (HomologicalComplex.cyclesMap_i (groupHomology.chainsMap f ψ) m)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at hpt
  have hval := LinearMap.congr_fun hpt (TateCohomology.reduceCycle B m xbar hxbar)
  simp only [LinearMap.comp_apply] at hval
  rw [hval, TateCohomology.iCycles_reduceCycle, TateCohomology.iCycles_reduceCycle]
  exact hrel

open groupCohomology in
-- blueprint.tex foundations:conj (Prop. 1.18) — compatible-pair Tate iso `.inv` on `tateNegClass`
/-- **Compatible-pair Tate iso (inverse) on an explicit negative Tate class (`q ≤ -2`).**
For a group isomorphism `e : H₁ ≃* H₂`, `A : Rep k H₁`, `B : Rep k H₂` and a
compatible coefficient iso `φ : Rep.res e B ≅ A`, the inverse of the
negative-degree compatible-pair Tate iso `tateCohomologyIsoOfCompatiblePair e φ
(Int.negSucc m)` sends the explicit complete-resolution class
`tateNegClass A m xbar₀ hxbar₀` (`Ĥ^{Int.negSucc m}(H₁, A)`) to a
`tateNegClass B m xbar hxbar` (`Ĥ^{Int.negSucc m}(H₂, B)`) whose value function is
the relabel of `xbar₀` along `e` on the group arguments and along `φ.inv` on the
coefficient: on each `H₂`-tuple `tbar`, `xbar tbar = φ.inv.hom (xbar₀ (e.symm ∘ tbar))`.
This is the negative-degree (homology-duality) analogue of
`tateCohomologyIsoOfCompatiblePair_hom_tateCocycleClass` (degree 2, cocycle form) and
of `tateCohomologyIsoOfCompatiblePair_negOne_tateNegOneClass` (degree `-1`); its
cochain content is `tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology`
(reducing the Tate iso to `groupHomology.map e.symm ψ`) combined with the
change-of-group functoriality of `reduceCycle` (a `mapDomain` relabel along the
*bijection* `e`, so no fibre-sum arises) and the coefficient naturality
`tateNegClass_map`.  Proof deferred to child
`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3-2-2-3-1-1-1`. -/
theorem tateCohomologyIsoOfCompatiblePair_negSucc_inv_tateNegClass
    {k H₁ H₂ : Type} [CommRing k] [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    [DecidableEq H₁] [DecidableEq H₂]
    (e : H₁ ≃* H₂) {A : Rep k H₁} {B : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (m : ℕ) [NeZero m]
    (xbar₀ : Rep.EquivariantValueFun A (Fin (m + 1) → H₁))
    (hxbar₀ : TateCohomology.IsCompleteResolutionCocycle A m xbar₀) :
    ∃ (xbar : Rep.EquivariantValueFun B (Fin (m + 1) → H₂))
      (hxbar : TateCohomology.IsCompleteResolutionCocycle B m xbar),
      (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ (Int.negSucc m)).inv.hom
          (groupCohomology.tateNegClass A m xbar₀ hxbar₀)
        = groupCohomology.tateNegClass B m xbar hxbar
      ∧ ∀ tbar : Fin (m + 1) → H₂,
          ((xbar : (Fin (m + 1) → H₂) → B) tbar : B)
            = φ.inv.hom ((xbar₀ : (Fin (m + 1) → H₁) → A) (fun i => e.symm (tbar i))) := by
  -- Length (~90 lines, was 121): the steps are distinct — the relabelled value function, the
  -- chain-level relabel identity `hrelabel`, the cocycle pull-back, the cycle map, and the reading
  -- of both Tate classes through the homology comparison. Extracted (this port):
  -- `relabel_mem_equivariantValueFun`, `isCompleteResolutionCocycle_of_chainsMap_reduce` and
  -- `cyclesMap_reduceCycle_of_chainsMap_reduce`, general in `e`/`f`, `ψ`. `hrelabel` stays inline:
  -- it depends on the local `ψ` and `hψ`/`hφ`, and its natural home (a change-of-group lemma for
  -- `TateCohomology.reduce` in `Foundations/TateNegModel.lean`) has no second consumer yet.
  -- Strategy is the docstring's, not circular.
  classical
  have hmn : (Int.negSucc m : ℤ) = -(m + 1) := by rw [Int.negSucc_eq]
  -- The composite coefficient morphism appearing in the homology comparison lemma.
  set ψ : B ⟶ Rep.res e.symm.toMonoidHom A :=
    TateCohomology.resSymmResHom e B ≫ (Rep.resFunctor e.symm.toMonoidHom).map φ.hom with hψdef
  -- `ψ` is underlyingly `φ.hom` (the `resSymmResHom` leg is the identity).
  have hψ : ∀ c : B, ψ.hom c = φ.hom.hom c := by
    intro c
    rw [← Representation.IntertwiningMap.toLinearMap_apply,
      ← Representation.IntertwiningMap.toLinearMap_apply, hψdef, Rep.hom_comp_toLinearMap,
      LinearMap.comp_apply, resSymmResHom_hom_toLinearMap, LinearMap.id_apply,
      Rep.resMap_hom_toLinearMap]
  -- `φ.hom ∘ φ.inv = id` on `A`.
  have hφ : ∀ c : A, φ.hom.hom (φ.inv.hom c) = c := by
    intro c
    exact congrArg (fun f : A ⟶ A => f.hom c) φ.inv_hom_id
  -- The group-relabel value function `xbar tbar = φ.inv (xbar₀ (e.symm ∘ tbar))`.
  have hequiv := relabel_mem_equivariantValueFun e φ.inv (m + 1) xbar₀
  set xbar : Rep.EquivariantValueFun B (Fin (m + 1) → H₂) := ⟨_, hequiv⟩ with hxbardef
  -- Core relabel identity: the change-of-group chain map on `reduce B m xbar` is
  -- `reduce A m xbar₀` (a clean `mapDomain` reindex, `e` bijective, no fibre sum).
  have hrelabel : (groupHomology.chainsMap e.symm.toMonoidHom ψ).f m
        (TateCohomology.reduce B m xbar) = TateCohomology.reduce A m xbar₀ := by
    rw [TateCohomology.reduce_apply_single_sum, map_sum,
      TateCohomology.reduce_apply_single_sum]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin m => e.symm.toEquiv) _ _ (fun y => ?_)
    rw [groupHomology.chainsMap_f_single]
    have hidx : (⇑e.symm.toMonoidHom ∘ y)
        = (Equiv.piCongrRight fun _ : Fin m => e.symm.toEquiv) y := by
      funext i; rfl
    rw [hidx]
    congr 1
    show ψ.hom ((xbar : (Fin (m + 1) → H₂) → B) (Fin.partialProd y))
      = (xbar₀ : (Fin (m + 1) → H₁) → A)
          (Fin.partialProd ((Equiv.piCongrRight fun _ : Fin m => e.symm.toEquiv) y))
    rw [hψ]
    change φ.hom.hom (φ.inv.hom ((xbar₀ : (Fin (m + 1) → H₁) → A)
          (fun i => e.symm ((Fin.partialProd y) i)))) = _
    rw [hφ]
    have harg : Fin.partialProd ((Equiv.piCongrRight fun _ : Fin m => e.symm.toEquiv) y)
        = (fun i => e.symm (Fin.partialProd y i)) := by
      funext j; exact partialProd_symm_map e y j
    rw [harg]
  -- `xbar` is a complete-resolution cocycle: pull the vanishing differential back
  -- through the (injective) change-of-group chain map.
  have hinj : Function.Injective ⇑e.symm.toMonoidHom := e.symm.injective
  have hψmono : Mono ψ := by
    rw [Rep.mono_iff_injective]
    intro a b hab
    have hb : φ.hom.hom a = φ.hom.hom b := by rw [← hψ a, ← hψ b, hab]
    exact (Rep.mono_iff_injective φ.hom).1 inferInstance hb
  have hxbar : TateCohomology.IsCompleteResolutionCocycle B m xbar :=
    isCompleteResolutionCocycle_of_chainsMap_reduce e.symm.toMonoidHom hinj ψ m hxbar₀ hrelabel
  -- The change-of-group cycle map sends `reduceCycle B m xbar` to `reduceCycle A m xbar₀`.
  have hcyc : groupHomology.cyclesMap e.symm.toMonoidHom ψ m
        (TateCohomology.reduceCycle B m xbar hxbar)
      = TateCohomology.reduceCycle A m xbar₀ hxbar₀ :=
    cyclesMap_reduceCycle_of_chainsMap_reduce e.symm.toMonoidHom ψ m hxbar hxbar₀ hrelabel
  -- The two homology-comparison identifications and their action on the explicit classes.
  set NA := TateCohomology.tateCohomologyIsoGroupHomology A (Int.negSucc m) m hmn with hNA
  set NB := TateCohomology.tateCohomologyIsoGroupHomology B (Int.negSucc m) m hmn with hNB
  have hTB : NB.hom.hom (groupCohomology.tateNegClass B m xbar hxbar)
      = (groupHomology.π B m).hom (TateCohomology.reduceCycle B m xbar hxbar) := by
    change NB.hom.hom (NB.inv.hom
        ((groupHomology.π B m).hom (TateCohomology.reduceCycle B m xbar hxbar))) = _
    exact ModuleCat.hom_inv_apply NB _
  have hTA : NA.hom.hom (groupCohomology.tateNegClass A m xbar₀ hxbar₀)
      = (groupHomology.π A m).hom (TateCohomology.reduceCycle A m xbar₀ hxbar₀) := by
    change NA.hom.hom (NA.inv.hom
        ((groupHomology.π A m).hom (TateCohomology.reduceCycle A m xbar₀ hxbar₀))) = _
    exact ModuleCat.hom_inv_apply NA _
  -- The `.hom` direction, via the homology comparison lemma.
  set CP := TateCohomology.tateCohomologyIsoOfCompatiblePair e φ (Int.negSucc m) with hCP
  have hhom : CP.hom.hom (groupCohomology.tateNegClass B m xbar hxbar)
      = groupCohomology.tateNegClass A m xbar₀ hxbar₀ := by
    have heq := TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology
      e φ (Int.negSucc m) m hmn
    rw [← hCP] at heq
    have happ := congrArg ModuleCat.Hom.hom heq
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at happ
    have happ2 := LinearMap.congr_fun happ (groupCohomology.tateNegClass B m xbar hxbar)
    simp only [LinearMap.comp_apply] at happ2
    have key : NA.hom.hom (CP.hom.hom (groupCohomology.tateNegClass B m xbar hxbar))
        = NA.hom.hom (groupCohomology.tateNegClass A m xbar₀ hxbar₀) := by
      rw [happ2, hTB, hTA, groupHomology.π_map_apply, hcyc]
    exact (ModuleCat.mono_iff_injective NA.hom).1 inferInstance key
  refine ⟨xbar, hxbar, ?_, ?_⟩
  · -- Invert the `.hom` direction to the required `.inv` statement.
    rw [← hhom]
    exact ModuleCat.inv_hom_apply CP (groupCohomology.tateNegClass B m xbar hxbar)
  · intro tbar; rfl

-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, surjection framework) — deflation leg at ℤ
/-- **`k = ℤ` re-statement of the subgroup fibre-sum deflation leg.**  A thin
seam-lemma that re-states the subgroup fibre-sum deflation leg at `k = ℤ`,
`G = Γ'`, `U = π.ker`.  The generic content already exists
(`ContinuousCohomology.deflation_tateNegClass_fiberwise`), but that form bakes
`Classical.propDecidable` (via `open scoped Classical`) into its `tateNegClass`
and fibre-subtype `Fintype`; invoking it from this file — which carries a
computable `[DecidableEq Γ']` — forces reconciling the two `DecidableEq`
instances, a divergent `whnf` on the `Finset.univ`/`Fintype.elems` reduction over
`Fin (m+1) → Γ'` (confirmed a loop, not a budget issue: times out at 1.6M
heartbeats; `tasks/sources/ELABORATION.md`, anti-pattern C).  The fix is to route
through `ContinuousCohomology.deflation_tateNegClass_fiberwise'`, the
`[DecidableEq G] [DecidableEq (G ⧸ U)]`-parameterised variant that keeps the
caller's own (computable) instances throughout, so no `DecidableEq` seam is
crossed. -/
theorem deflation_tateNegClass_fiberwise_int (π : Γ' →* Γ)
    (A : Rep ℤ Γ) (m : ℕ) [NeZero m] (hq : (Int.negSucc m : ℤ) ≤ 0)
    (x : Rep.EquivariantValueFun (Rep.res π A) (Fin (m + 1) → Γ'))
    (hx : TateCohomology.IsCompleteResolutionCocycle (Rep.res π A) m x) :
    ∃ (xbar₀ : Rep.EquivariantValueFun
          (Rep.quotientToInvariants (Rep.res π A) π.ker) (Fin (m + 1) → Γ' ⧸ π.ker))
      (hxbar₀ : TateCohomology.IsCompleteResolutionCocycle
          (Rep.quotientToInvariants (Rep.res π A) π.ker) m xbar₀),
      (ContinuousCohomology.deflation (Rep.res π A) π.ker (Int.negSucc m) hq).hom
            (groupCohomology.tateNegClass (Rep.res π A) m x hx)
          = groupCohomology.tateNegClass
              (Rep.quotientToInvariants (Rep.res π A) π.ker) m xbar₀ hxbar₀
        ∧ ∀ tbar : Fin (m + 1) → Γ' ⧸ π.ker,
            ((xbar₀ : (Fin (m + 1) → Γ' ⧸ π.ker) →
                  (Rep.quotientToInvariants (Rep.res π A) π.ker)) tbar : (Rep.res π A))
              = ∑ τ : {τ : Fin (m + 1) → Γ' //
                    (fun i => QuotientGroup.mk' π.ker (τ i)) = tbar},
                  ((x : (Fin (m + 1) → Γ') → (Rep.res π A)) τ.1 : (Rep.res π A)) := by
  exact ContinuousCohomology.deflation_tateNegClass_fiberwise' (Rep.res π A) π.ker m x hx hq

section
-- `port-source` pinned `attribute [local instance 100000] Rep.hV2` here; deleted in the port: dead
-- since `Rep.hV2` carries priority 1100 in Mathlib (`TechDebt.md` §C17).

open groupCohomology in
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, surjection framework) — relabel step
/-- **Relabel step of the surjection-framework fibre-sum deflation.**  Given the
subgroup fibre-sum deflation leg outputs `xbar₀`, `hxbar₀`, `hdefl₀`, `hX₀` (from
`ContinuousCohomology.deflation_tateNegClass_fiberwise` at `U = π.ker`), applies the
compatible-pair Tate iso `.inv` (via
`tateCohomologyIsoOfCompatiblePair_negSucc_inv_tateNegClass`) that finishes the
definition of `tateSurjDeflation` and re-expresses the `mk' π.ker`-fibre-sum as the
`π`-fibre-sum.  Split off from `tateSurjDeflation_tateNegClass_fiberwise` so the
`k = ℤ` compatible-pair relabel avoids the `Module ℤ` diamond that the subgroup
deflation leg would otherwise re-trigger. -/
theorem tateSurjDeflation_tateNegClass_fiberwise_relabel (π : Γ' →* Γ)
    (hπ : Function.Surjective π) (A : Rep ℤ Γ) (m : ℕ) [NeZero m]
    (hq : (Int.negSucc m : ℤ) ≤ 0)
    (x : Rep.EquivariantValueFun (Rep.res π A) (Fin (m + 1) → Γ'))
    (hx : TateCohomology.IsCompleteResolutionCocycle (Rep.res π A) m x)
    (xbar₀ : Rep.EquivariantValueFun
        (Rep.quotientToInvariants (Rep.res π A) π.ker) (Fin (m + 1) → Γ' ⧸ π.ker))
    (hxbar₀ : TateCohomology.IsCompleteResolutionCocycle
        (Rep.quotientToInvariants (Rep.res π A) π.ker) m xbar₀)
    (hdefl₀ : (ContinuousCohomology.deflation (Rep.res π A) π.ker (Int.negSucc m) hq).hom
          (groupCohomology.tateNegClass (Rep.res π A) m x hx)
        = groupCohomology.tateNegClass
            (Rep.quotientToInvariants (Rep.res π A) π.ker) m xbar₀ hxbar₀)
    (hX₀ : ∀ tbar : Fin (m + 1) → Γ' ⧸ π.ker,
        ((xbar₀ : (Fin (m + 1) → Γ' ⧸ π.ker) → (Rep.quotientToInvariants (Rep.res π A) π.ker))
            tbar : (Rep.res π A))
          = ∑ τ : {τ : Fin (m + 1) → Γ' //
                (fun i => QuotientGroup.mk' π.ker (τ i)) = tbar},
              ((x : (Fin (m + 1) → Γ') → (Rep.res π A)) τ.1 : (Rep.res π A))) :
    ∃ (xbar : Rep.EquivariantValueFun A (Fin (m + 1) → Γ))
      (hxbar : TateCohomology.IsCompleteResolutionCocycle A m xbar),
      (tateSurjDeflation π hπ A (Int.negSucc m) hq).hom
          (groupCohomology.tateNegClass (Rep.res π A) m x hx)
        = groupCohomology.tateNegClass A m xbar hxbar
      ∧ ∀ tbar : Fin (m + 1) → Γ,
          ((xbar : (Fin (m + 1) → Γ) → A) tbar : A)
            = ∑ τ : {τ : Fin (m + 1) → Γ' // (fun i => π (τ i)) = tbar},
                ((x : (Fin (m + 1) → Γ') → (Rep.res π A)) τ.1 : A) := by
  -- Compatible-pair relabel `.inv` of the deflated class along `(kerQuotEquiv, resFixedTrivIso)`.
  obtain ⟨xbar, hxbar, hrelabel, hxbarval⟩ :=
    tateCohomologyIsoOfCompatiblePair_negSucc_inv_tateNegClass
      (A := Rep.quotientToInvariants (Rep.res π A) π.ker) (B := A)
      (kerQuotEquiv π hπ)
      (resFixedTrivIso π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A)
      m xbar₀ hxbar₀
  refine ⟨xbar, hxbar, ?_, ?_⟩
  · -- Class equality: unfold `tateSurjDeflation`, then chain the two legs.
    rw [tateSurjDeflation_eq_deflation_comp_deflCoeffIso_inv, deflCoeffIso_eq,
      ModuleCat.comp_apply, hdefl₀, hrelabel]
  · -- Fibre-sum characterisation: relabel the `mk' ker π`-fibres to the `π`-fibres.
    intro tbar
    rw [hxbarval tbar,
      resFixedTrivIso_inv_hom_apply π (kerQuotEquiv π hπ) (kerQuotEquiv_mk π hπ) A,
      hX₀ (fun i => (kerQuotEquiv π hπ).symm (tbar i))]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun τ => ?_)) _ _ (fun τ => rfl)
    -- `(fun i => mk' ker π (τ i)) = e.symm ∘ tbar  ↔  (fun i => π (τ i)) = tbar`.
    rw [funext_iff, funext_iff]
    refine forall_congr' (fun i => ?_)
    rw [QuotientGroup.mk'_apply, MulEquiv.eq_symm_apply, kerQuotEquiv_mk]

open groupCohomology in
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, surjection framework) — fibre-sum form
/-- **Surjection-framework fibre-sum deflation on `tateNegClass` in degrees `q ≤ -2`.**
The honest quotient deflation `tateSurjDeflation π hπ A (Int.negSucc m)` sends the
complete-resolution negative Tate class `tateNegClass (Rep.res π A) m x hx` to a
`tateNegClass A m xbar hxbar` (in the *coefficient-relabeled* `Γ`-framework), whose
deflated value function `xbar` has the blueprint's **transversal fibre-sum**
characterisation over the fibres of `π`: on each `Γ`-tuple `tbar`, the value
`xbar tbar` is `∑_{τ : π ∘ τ = tbar} x τ`.  This is the surjection-framework
analogue of `ContinuousCohomology.deflation_tateNegClass_fiberwise` (subgroup form,
`U = π.ker`), transported to the `Γ`-coefficients along the compatible pair
`(kerQuotEquiv π hπ, resFixedTrivIso …)` that defines `tateSurjDeflation`; the class
bridge needs the compatible-pair Tate iso cochain form on `tateNegClass`.  It is the
`q ≤ -2` analogue of `tateSurjDeflation_negOne_tateNegOneClass`
(`DeflationCupProjectionNegOne.lean`, the `q = -1` `tateNegOneClass` fibre form).
Proof deferred to child
`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3-2-2-3-1-1`. -/
theorem tateSurjDeflation_tateNegClass_fiberwise (π : Γ' →* Γ)
    (hπ : Function.Surjective π) (A : Rep ℤ Γ) (m : ℕ) [NeZero m]
    (hq : (Int.negSucc m : ℤ) ≤ 0)
    (x : Rep.EquivariantValueFun (Rep.res π A) (Fin (m + 1) → Γ'))
    (hx : TateCohomology.IsCompleteResolutionCocycle (Rep.res π A) m x) :
    ∃ (xbar : Rep.EquivariantValueFun A (Fin (m + 1) → Γ))
      (hxbar : TateCohomology.IsCompleteResolutionCocycle A m xbar),
      (tateSurjDeflation π hπ A (Int.negSucc m) hq).hom
          (groupCohomology.tateNegClass (Rep.res π A) m x hx)
        = groupCohomology.tateNegClass A m xbar hxbar
      ∧ ∀ tbar : Fin (m + 1) → Γ,
          ((xbar : (Fin (m + 1) → Γ) → A) tbar : A)
            = ∑ τ : {τ : Fin (m + 1) → Γ' // (fun i => π (τ i)) = tbar},
                ((x : (Fin (m + 1) → Γ') → (Rep.res π A)) τ.1 : A) := by
  -- Subgroup fibre-sum deflation leg for the normal subgroup `ker π` (diamond-owned).
  obtain ⟨xbar₀, hxbar₀, hdefl₀, hX₀⟩ :=
    deflation_tateNegClass_fiberwise_int π A m hq x hx
  -- The `k = ℤ` compatible-pair relabel step is discharged in the diamond-pinned lemma.
  exact tateSurjDeflation_tateNegClass_fiberwise_relabel π hπ A m hq x hx
    xbar₀ hxbar₀ hdefl₀ hX₀

end

section

omit [Finite Γ'] [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
/-- **`Ψ` commutes with the honest inflation `pull π (𝟙 …)`.**  Surjection-framework
analogue of `ContinuousCohomology.Psi_infCochain`: the homogeneous comparison map `Ψ`
intertwines the coefficient-inclusion / pullback inflation `pull π (𝟙 (res D))`
(`π` is a group hom, so `π (a⁻¹ * b) = (π a)⁻¹ * π b`; and `(res D).ρ g = D.ρ (π g)`). -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2) / foundations:inf (Def. 1.15)
theorem Psi_pull (π : Γ' →* Γ) (D : Rep ℤ Γ) (n : ℕ) (y : (Fin n → Γ) → D) :
    groupCohomology.Psi (Rep.res π D) n (groupCohomology.pull π (𝟙 (Rep.res π D)) n y)
      = groupCohomology.pull π (𝟙 (Rep.res π D)) (n + 1) (groupCohomology.Psi D n y) := by
  funext h
  have harg : (fun i : Fin n => π ((h i.castSucc)⁻¹ * h i.succ))
      = fun i : Fin n => (π (h i.castSucc))⁻¹ * π (h i.succ) := by
    funext i; rw [map_mul, map_inv]
  simp only [groupCohomology.Psi, groupCohomology.pull_id_apply, LinearMap.coe_mk, AddHom.coe_mk,
    MonoidHom.coe_comp, Function.comp_apply, harg]

omit [Finite Γ'] [Finite Γ] [DecidableEq Γ'] [DecidableEq Γ] in
/-- **`Φ` commutes with the honest inflation `pull π (𝟙 …)`.**  Surjection-framework
analogue of `ContinuousCohomology.Phi_infCochain`: the homogeneous-to-inhomogeneous
comparison map `Φ` (evaluate on `Fin.partialProd`) intertwines `pull π (𝟙 (res D))`,
using that the group hom `π` commutes with `Fin.partialProd`. -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2) / foundations:inf (Def. 1.15)
theorem Phi_pull (π : Γ' →* Γ) (D : Rep ℤ Γ) (q : ℕ)
    (W : (Fin (q + 1) → Γ) → D) :
    groupCohomology.pull π (𝟙 (Rep.res π D)) q (groupCohomology.Phi D q W)
      = groupCohomology.Phi (Rep.res π D) q
          (groupCohomology.pull π (𝟙 (Rep.res π D)) (q + 1) W) := by
  funext g
  have hpp : ∀ j : Fin (q + 1),
      Fin.partialProd (fun i => π (g i)) j = π (Fin.partialProd g j) := by
    intro j
    induction j using Fin.induction with
    | zero => simp only [Fin.partialProd_zero, map_one]
    | succ j ih => rw [Fin.partialProd_succ, Fin.partialProd_succ, map_mul, ih]
  have hpp' : (Fin.partialProd fun i => π (g i)) = fun i => π (Fin.partialProd g i) := by
    funext j; exact hpp j
  simp only [groupCohomology.Phi, groupCohomology.pull_id_apply, LinearMap.coe_mk, AddHom.coe_mk,
    hpp']

attribute [local implicit_reducible] LinearMap.ofClass Representation.tprod in
open scoped Classical in
open groupCohomology in
omit [DecidableEq Γ'] in
/-- **Transversal cochain identity** for the strictly-negative range (`q ≤ -2`),
surjection-framework analogue of `ContinuousCohomology.infCochain_tateNegCupCochain`
(with the honest surjection pull `groupCohomology.pull π (𝟙 …)` in place of the subgroup
`infCochain … U`).  For a top complete-resolution value function `x : (Fin j → Γ') → res A`
whose fibre sums over `π` reconstitute the deflated `xbar : (Fin j → Γ) → A` (`hX`),
the inflation of the bottom `Γ`-cup cochain built from `xbar` and `y` equals the top
`Γ'`-cup cochain built from `x` and the inflated `pull π (𝟙 (res B)) … y`.

Proof: evaluate at `σ`, expand `pull`/`tateNegCupCochain_apply`; group the top sum
`∑_{τ : Fin j → Γ'}` fibrewise over `(Fin j → Γ)` along `τ ↦ π ∘ τ`
(`Fintype.sum_fiberwise`).  On each fibre the `B`-slot argument
`π ∘ (append (reverse τ) σ)` is the constant `append (reverse tbar) (π ∘ σ)` (`harg`),
so the `B`-slot factors out; collect the `A`-slot fibre sum via `TensorProduct.sum_tmul`
and `hX`, matching the deflated coefficient `xbar tbar`.  Here the pairing is a general
`φ` (resp. `(resFunctor π).map φ`), so `map_sum` commutes it with the fibre sum. -/
-- blueprint.tex eq:finrec-infl-cup — deflation–cup q ≤ -2 cochain heart (surjection framework)
theorem pull_tateNegCupCochain (π : Γ' →* Γ) (A B C : Rep ℤ Γ) (φ : A ⊗ B ⟶ C)
    (j q : ℕ) (x : (Fin j → Γ') → (Rep.res π A))
    (xbar : (Fin j → Γ) → A)
    (hX : ∀ tbar : Fin j → Γ,
        (xbar tbar : A)
          = ∑ τ : {τ : Fin j → Γ' // (fun i => π (τ i)) = tbar}, (x τ.1 : A))
    (y : (Fin (j + (q + 1)) → Γ) → B) :
    groupCohomology.pull π (𝟙 (Rep.res π C)) (q + 1)
        (tateNegCupCochain A B C φ j q xbar y)
      = tateNegCupCochain (Rep.res π A) (Rep.res π B) (Rep.res π C)
          (show Rep.res π A ⊗ Rep.res π B ⟶ Rep.res π C from (Rep.resFunctor π).map φ) j q x
          (groupCohomology.pull π (𝟙 (Rep.res π B)) (j + (q + 1)) y) := by
  classical
  funext σ
  simp only [groupCohomology.pull_id_apply, tateNegCupCochain_apply]
  -- Fibrewise grouping of the top sum over `τ ↦ π ∘ τ`.
  rw [← Fintype.sum_fiberwise (fun τ : Fin j → Γ' => fun i => π (τ i))]
  refine Finset.sum_congr rfl (fun tbar _ => ?_)
  -- The common `B`-slot argument, constant along the fibre over `tbar`.
  set ARG : Fin (j + (q + 1)) → Γ :=
    Fin.append (fun i => tbar i.rev) (fun i => π (σ i)) with hARG
  have harg : ∀ τ : {τ : Fin j → Γ' // (fun i => π (τ i)) = tbar},
      (fun i => π ((Fin.append (fun k => (τ.1) k.rev) σ : Fin (j + (q + 1)) → Γ') i)) = ARG := by
    intro τ; funext i
    rw [hARG]
    induction i using Fin.addCases with
    | left l => simp only [Fin.append_left]; exact congrArg (fun f => f l.rev) τ.2
    | right r => simp only [Fin.append_right]
  simp only [harg]
  -- Collect the `A`-slot fibre sum, factoring the constant `B`-slot through `φ`.
  rw [hX tbar, TensorProduct.sum_tmul, map_sum]
  rfl

end

-- The statement's hypothesis `hπ` is unused by the proof; renaming it changes the `port-source`
-- signature (rule 5, textual sigdiff), so the linter is silenced here.
set_option linter.unusedVariables false in
open groupCohomology in
-- blueprint.tex eq:finrec-infl-cup — residual q ≤ -2 deflation–cup cochain identity (native slot)
omit [DecidableEq Γ'] in
/-- **Residual `q ≤ -2` deflation–cup cochain identity (native `(Int.negSucc m, p)`
orientation).**  The concrete cochain-level residual left by `deflCupProj_negSucc`
after the representatives are extracted, the honest inflation is pushed through the
`B`-slot, the fibre-sum deflation through the `A`-slot
(`tateSurjDeflation_tateNegClass_fiberwise`), and both explicit cups
(`groupCohomology.tateCup_explicit_pNeg`) and the outer inflation
(`tateSurjInflation_tateCocycleClass_gen`) are made explicit: the two resulting
`q`-cochains into `res C` agree.  On a tuple `σ : Fin q → Γ'` this is the fibrewise
reindexing `∑_{τ' : Γ'} = ∑_{t : Γ} ∑_{u : ker π}` of the negative cup cochain
`tateNegCupCochain`, combined with the transversal fibre-sum `hX`, exactly as in
the subgroup residual `ContinuousCohomology.infCochain_tateNegCupCochain`.  It is the
`q ≤ -2` analogue of `deflCupProj_negOne_cochain` (the `q = -1` residual).  Proof
deferred to child
`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3-2-2-3-1-2`. -/
theorem deflCupProj_negSucc_cochain (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A B C : Rep ℤ Γ) (φ : A ⊗ B ⟶ C) (m q : ℕ)
    (x : (Fin (m + 1) → Γ') → (Rep.res π A))
    (xbar : (Fin (m + 1) → Γ) → A)
    (hX : ∀ tbar : Fin (m + 1) → Γ,
        (xbar tbar : A)
          = ∑ τ : {τ : Fin (m + 1) → Γ' // (fun i => π (τ i)) = tbar}, (x τ.1 : A))
    (βc : (Fin ((m + 1) + q) → Γ) → B) :
    groupCohomology.Phi (Rep.res π C) q
        (tateNegCupCochain (Rep.res π A) (Rep.res π B) (Rep.res π C)
          (show Rep.res π A ⊗ Rep.res π B ⟶ Rep.res π C from (Rep.resFunctor π).map φ)
          (m + 1) q x
          (groupCohomology.Psi (Rep.res π B) ((m + 1) + q)
            (groupCohomology.pull π (𝟙 (Rep.res π B)) ((m + 1) + q) βc)))
      = groupCohomology.pull π (𝟙 (Rep.res π C)) q
          (groupCohomology.Phi C q
            (tateNegCupCochain A B C φ (m + 1) q xbar
              (groupCohomology.Psi B ((m + 1) + q) βc))) := by
  -- Push `Φ`, the cup-cochain heart, and `Ψ` across the honest inflation `pull π (𝟙 …)`,
  -- mirroring the subgroup residual `infCochain_tateNegCupCochain` combination.
  rw [Phi_pull π C q,
    pull_tateNegCupCochain π A B C φ (m + 1) q x xbar hX (groupCohomology.Psi B ((m + 1) + q) βc),
    Psi_pull π B ((m + 1) + q) βc]
  -- The two pull indices `(m+1)+q+1` and `(m+1)+(q+1)` are `Nat`-defeq.
  rfl

open groupCohomology in
-- blueprint.tex eq:finrec-infl-cup — native `(Int.negSucc m, p)` deflation–cup projection
-- (q ≤ -2 residual)
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **`deflCupProj_negSucc` — the deflation–cup projection identity at the native
`(Int.negSucc m, p)` orientation (the genuine `q ≤ -2` per-branch content).**  For a
surjection `π : Γ' ↠ Γ`, modules `A B C` and a pairing `φ : A ⊗ B ⟶ C`, `m ≥ 1`,
a class `a ∈ Ĥ^{Int.negSucc m}(Γ', res A)` and `b ∈ Ĥ^p(Γ, B)` with `p ≥ m + 3`
(so the target degree `Int.negSucc m + p = p - (m + 1) ≥ 2`),

  `a ∪ inf b  =  inf (defl a ∪ b)`   in `Ĥ^{p - (m + 1)}(Γ', res C)`,

with the degree-`(Int.negSucc m)` quotient deflation `tateSurjDeflation π hπ A`
on the first (`A`) slot, honest inflation `tateSurjInflation` on the degree-`p`
`B`-slot (second) and the outer inflation `tateSurjInflation π C` on the target.
This is the `q ≤ -2` analogue of `deflCupProj_negOne` (the `(-1, p)` native
orientation of the `q = -1` branch): the residual native-orientation projection
that the braided leg lemma `deflCupAt_negSucc` dispatches to after
`tateCup_graded_comm` turns the mixed `(p, q)` deflation-slot orientation into the
negative-first-slot `(Int.negSucc m, p)` orientation.  Its cochain content is the
`deflationChainsTerm`/`tateSurjDeflation_tateNegClass` deflation cochain form on the
`A`-slot together with the explicit negative-first-slot cup formula
`groupCohomology.tateCup_explicit_pNeg` and the general-degree inflation cochain form
`tateSurjInflation_tateCocycleClass_gen`.  Proof deferred to child
`class-formations-8-3-1-1-1-1-1-4-1-2-1-1-2-1-4-3-2-2-3-1`. -/
theorem deflCupProj_negSucc (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (A B C : Rep ℤ Γ) (φ : A ⊗ B ⟶ C) (m : ℕ) (hm : 1 ≤ m)
    (p : ℤ) (hp : (m : ℤ) + 3 ≤ p)
    (a : tateCohomology (Rep.res π A) (Int.negSucc m))
    (b : tateCohomology B p) :
    (groupCohomology.tateCup (Rep.res π A) (Rep.res π B) (Rep.res π C)
        ((Rep.resFunctor π).map φ) (Int.negSucc m) p).hom
        (a ⊗ₜ[ℤ] (tateSurjInflation π B p (by omega)).hom b)
      = (tateSurjInflation π C (Int.negSucc m + p) (by omega)).hom
          ((groupCohomology.tateCup A B C φ (Int.negSucc m) p).hom
            ((tateSurjDeflation π hπ A (Int.negSucc m) (by omega)).hom a ⊗ₜ[ℤ] b)) := by
  -- Length (~45 lines): necessary — degree bookkeeping (`p = (m+1) + q`), representative
  -- extraction, the fibre-sum deflation leg and the two explicit cups, then the cochain identity
  -- `deflCupProj_negSucc_cochain`. Extracted: `tateSurjInflation_eqToHom_apply` (was a local
  -- `infEq`). Strategy direct, not circular.
  classical
  have : NeZero m := ⟨by omega⟩
  -- Write `p = (m+1) + q` with `q ≥ 2` (from `p ≥ m + 3`); the target degree is `q`.
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = (((m + 1) + q : ℕ) : ℤ) :=
    ⟨(p - (m + 1)).toNat, by
      have h : (0 : ℤ) ≤ p - (m + 1) := by omega
      push_cast [Int.toNat_of_nonneg h]; ring⟩
  have : NeZero q := ⟨by
    have : (2 : ℤ) ≤ (q : ℤ) := by push_cast at hp ⊢; omega
    exact_mod_cast (by omega : q ≠ 0)⟩
  -- Degree bridge `(q : ℤ) = negSucc m + ((m+1)+q)`.
  have hbridge : ((q : ℕ) : ℤ) = Int.negSucc m + (((m + 1) + q : ℕ) : ℤ) := by
    push_cast [Int.negSucc_eq]; ring
  -- Extract explicit representatives of `a` and `b`.
  obtain ⟨x, hx, rfl⟩ := ContinuousCohomology.exists_tateNegClass (Rep.res π A) m a
  obtain ⟨βc, hβc, rfl⟩ := ContinuousCohomology.exists_tateCocycleClass B ((m + 1) + q) b
  -- Fibre-sum deflation of the first-slot Tate class.
  obtain ⟨xbar, hxbar, hdefl, hX⟩ :=
    tateSurjDeflation_tateNegClass_fiberwise π hπ A m (by omega) x hx
  -- Push honest inflation on the `B`-slot.
  rw [tateSurjInflation_tateCocycleClass_gen π B ((m + 1) + q) (by omega) βc hβc]
  -- LHS explicit cup (native `(Int.negSucc m, (m+1)+q)` orientation).
  rw [groupCohomology.tateCup_explicit_pNeg (Rep.res π A) (Rep.res π B) (Rep.res π C)
      ((Rep.resFunctor π).map φ) m x hx q
      (groupCohomology.pull π (𝟙 (Rep.res π B)) ((m + 1) + q) βc)
      (groupCohomology.d_pull_eq_zero π (𝟙 (Rep.res π B)) ((m + 1) + q) βc hβc)]
  -- Push the fibre-sum deflation on the `A`-slot, then RHS explicit cup.
  rw [hdefl, groupCohomology.tateCup_explicit_pNeg A B C φ m xbar hxbar q βc hβc]
  -- Reconcile the outer inflation degree cast and push it through.
  rw [tateSurjInflation_eqToHom_apply π C hbridge (by omega) (by omega),
    tateSurjInflation_tateCocycleClass_gen π C q (by omega) _ _]
  -- Both sides: `eqToHom (bridge)` of a `tateCocycleClass (res C) q`; the two underlying
  -- `q`-cochains agree by the residual cochain identity, so the classes agree.
  have key : ∀ (c₁ c₂ : (Fin q → Γ') → (Rep.res π C))
      (h₁ : inhomogeneousCochains.d (Rep.res π C) q c₁ = 0)
      (h₂ : inhomogeneousCochains.d (Rep.res π C) q c₂ = 0),
      c₁ = c₂ →
      (eqToHom (congrArg (tateCohomology (Rep.res π C)) hbridge)).hom
          (groupCohomology.tateCocycleClass (Rep.res π C) q c₁ h₁)
        = (eqToHom (congrArg (tateCohomology (Rep.res π C)) hbridge)).hom
          (groupCohomology.tateCocycleClass (Rep.res π C) q c₂ h₂) := by
    intro c₁ c₂ h₁ h₂ hcc; subst hcc; rfl
  exact key _ _ _ _ (deflCupProj_negSucc_cochain π hπ A B C φ m q x xbar hX βc)

set_option backward.isDefEq.respectTransparency false in
open groupCohomology in
-- blueprint.tex eq:finrec-infl-cup — deflation–cup leg, q ≤ -2 branch (braid to (Int.negSucc m, p))
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **`deflCupAt_negSucc` — the `q ≤ -2` branch of the deflation–cup leg.**  For a
surjection `π : Γ' ↠ Γ`, `m ≥ 1` (so `q = Int.negSucc m ≤ -2`) and `p ≥ m + 3` (so
`p + q = p - (m + 1) ≥ 2`), the deflation–cup projection identity
`DeflCupAt π hπ p (Int.negSucc m)` holds uniformly over all `Γ`-modules `X Y Z` and
pairings `φ : X ⊗ Y ⟶ Z`: honest inflation `tateSurjInflation` on the `X`/`Z` slots
(degree `p` / `p - (m + 1)`), quotient deflation `tateSurjDeflation` on the
degree-`(Int.negSucc m)` `Y`-slot.

**Machine-checked reduction** (mirrors `deflCupAt_negOne`, the `q = -1` branch, and
`deflCupAt_base`, the `(2, 0)` branch).  Graded-commutativity of the Tate cup
product (`groupCohomology.tateCup_graded_comm`) moves the special factors to the front on
both cups; the shared sign `(-1)^{(p·q).natAbs}` cancels on both sides (it is the
same `(p, Int.negSucc m)` on each cup), turning the mixed `(p, Int.negSucc m)`
deflation-slot orientation into the native negative-first-slot `(Int.negSucc m, p)`
orientation (`p ≥ m + 3 ⇒` second slot `≥ 2`); the restricted swapped pairing equals
`res` of the swapped pairing because `Rep.res` is braided monoidal (`hψ`,
`Rep.hom_ext; rfl`); the residual negative-first-slot projection identity is
`deflCupProj_negSucc` (child `…-4-3-2-2-3-1`), and a degree-cast reconciliation
(`infEq`) matches the outer inflation. -/
theorem deflCupAt_negSucc (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (m : ℕ) (hm : 1 ≤ m) (p : ℤ) (hp : (m : ℤ) + 3 ≤ p) :
    DeflCupAt π hπ p (Int.negSucc m) (by omega) (by omega) (by omega) := by
  intro X Y Z φ x y
  -- `Rep.res` is braided monoidal: the restricted swapped pairing is the
  -- restriction of the swapped pairing (both carry `TensorProduct.comm`).
  have hψ : (β_ (Rep.res π Y) (Rep.res π X)).hom ≫ (Rep.resFunctor π).map φ
      = (Rep.resFunctor π).map ((β_ Y X).hom ≫ φ) := by
    apply Rep.hom_ext; rfl
  -- Degree-cast compatibility of the outer inflation.
  have infEq : ∀ {j n : ℤ} (h : j = n) (hj : 2 ≤ j) (hn : 2 ≤ n)
      (t : tateCohomology Z j),
      (eqToHom (congrArg (tateCohomology (Rep.res π Z)) h)).hom
          ((tateSurjInflation π Z j hj).hom t)
        = (tateSurjInflation π Z n hn).hom
            ((eqToHom (congrArg (tateCohomology Z) h)).hom t) := by
    intro j n h hj hn t; subst h; rfl
  -- Move the special factors to the front by graded commutativity on both cups.
  rw [groupCohomology.tateCup_graded_comm (Rep.res π X) (Rep.res π Y) (Rep.res π Z)
        ((Rep.resFunctor π).map φ) p (Int.negSucc m),
      groupCohomology.tateCup_graded_comm X Y Z φ p (Int.negSucc m), hψ]
  -- Push the composite / braiding through; keep the (nonzero) sign symbolic.
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply]
  -- Apply the native negative-first-slot `(Int.negSucc m, p)` projection identity,
  -- then reconcile the outer inflation degree cast and the shared sign.
  rw [deflCupProj_negSucc π hπ Y X Z ((β_ Y X).hom ≫ φ) m hm p hp y x,
    infEq (show Int.negSucc m + p = p + Int.negSucc m by ring) (by omega) (by omega),
    LinearMap.map_smul]

end ClassFieldTheory
