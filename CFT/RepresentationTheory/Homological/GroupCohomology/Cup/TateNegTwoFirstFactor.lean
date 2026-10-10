/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateNegTwoChainRepr

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalBasis

public import CFT.RepresentationTheory.Homological.TateCohomology.TateNegModel


/-!
# First-factor `iCycles` value of the `(-2,1)` cup corner

blueprint.tex `cup:tate-explicit` (Prop. 2.14, corner `(-2,1)`, first slot).

This helper is **block (A)** of `cup-13-5-2-3-2-2-3-1-2-1-1-3-1-3-2-1`: the
explicit value of the degree-`(-2)` first-slot chain representative

    za := groupCohomology.tateNegTwoHomCycle A x hx : (homCochainComplex A).cycles (-2)

read through the cycles inclusion `(homCochainComplex A).iCycles (-2)` (a
`Rep`-morphism `X_{-2} ⟶ A`), evaluated on the complete-resolution basis single
`(mixedNegIso k G 1 1).inv (single w 1)` of `X_{-2}`.  The value is read off from
`x`'s equivariant value function: it is simply `x w`.

## Main result

* `groupCohomology.iCycles_tateNegTwoHomCycle_hom_mixedNegIso_inv_single` — for every
  `w : Fin 2 → G`,
  `(iCycles za).hom ((mixedNegIso 1 1).inv (single w 1)) = x w`.

In the landed `(-2,1)` diagonal `t`-sum
(`groupCohomology.Dstd_phi_negTwo_one_hom_mixedDomainIso_inv_single`) the first factor is
the single at `w = fun i => Fin.append σ t (finCongr (Nat.add_comm 1 1) i)`, whose
image is `x` on that tuple (`= x ![σ 0, t 0]`), matching the `x ![1, τ]` content of
`tateNegTwoQ1CupElement_eq_sum`.

Route (from parent notes): `tateNegTwoHomCycle` is the `cyclesMap` of the chain
comparison `tateComplexIsoLinearYoneda` applied to `tateNegTwoTateCycle`; the
comparison-`cyclesMap` commutes with `iCycles` (`HomologicalComplex.cyclesMap_i`),
the source cycle's `iCycles` is `reduce A 1 x`
(`TateCohomology.negTwoCyclesIsoCycles₁_inv_iCycles`,
`groupHomology.isoCycles₁_hom_comp_i`, `TateCohomology.iCycles_reduceCycle`), and
the negative-degree comparison component `componentNeg` is the transpose
`diagonalHomEquiv`-morphism whose value on the basis single is read off through
`reduce_apply_single_sum` and the equivariance of `x`.  Snake-free.
-/

@[expose] public section

open CategoryTheory

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteTateNegTwoFirstFactor : Fintype G := Fintype.ofFinite G

/-- The negative-degree term iso `mixedNegIso k G 1 1` and the self-duality
`dualStandardComplex_xIso k G 1` agree on the `X_{-2}` basis single: both underlying
functionals are `(MonoidAlgebra.basis _ k).toDual (single w 1)`, the term isos differing only by the
`rfl`-`eqToHom` bridges `X_negSucc` (`completeStandardComplex.X (-2) = dualStandardComplex.X 1`)
and `termEntries_neg_add`.  The defeq is genuine but heavy (it forces `whnf` through the
self-duality `Rep.ofMulActionDualIso`); it is isolated here with a bounded heartbeat budget
so downstream evaluation stays cheap.  The transport API (`tasks/sources/TRANSPORT-API.md`)
covers only `tateCohomology` degree casts, not the `dualStandardComplex` self-duality bridge,
hence the local override. -/
private lemma mixedNegIso_inv_single_eq_dual (w : Fin 2 → G) :
    (mixedNegIso k G 1 1).inv.hom (MonoidAlgebra.single w (1 : k))
      = (TateCohomology.dualStandardComplex_xIso k G 1).inv.hom (MonoidAlgebra.single w (1 : k)) :=
  rfl

/-- Transport helper: cancel `dualStandardComplex_xIso.hom ∘ dualStandardComplex_xIso.inv`
inside the argument of a transpose morphism `F`.  Stated with `F`'s domain written as
`Rep.ofMulAction k G (Fin (1+1) → G)` (definitionally `Rep.diagonal k G (1+1)`, the transpose
morphism's domain, and the `dualStandardComplex_xIso` codomain) so that the internal `rw`
motive `fun t => F.hom t = c` is *syntactically* well-typed — the `diagonal`/`ofMulAction`
abbrev is otherwise opaque at `instances` transparency and blocks the rewrite. -/
private lemma transport_bridge {A : Rep k G}
    (F : Rep.ofMulAction k G (Fin (1 + 1) → G) ⟶ A) (w : Fin 2 → G) (c : A)
    (hval : F.hom (MonoidAlgebra.single w (1 : k)) = c) :
    F.hom ((TateCohomology.dualStandardComplex_xIso k G 1).hom.hom
        ((TateCohomology.dualStandardComplex_xIso k G 1).inv.hom (MonoidAlgebra.single w (1 : k))))
      = c := by
  have hb2 : (TateCohomology.dualStandardComplex_xIso k G 1).hom.hom
        ((TateCohomology.dualStandardComplex_xIso k G 1).inv.hom (MonoidAlgebra.single w (1 : k)))
      = MonoidAlgebra.single w (1 : k) := by
    rw [TateCohomology.dualStandardComplex_xIso_hom_hom_apply,
      TateCohomology.dualStandardComplex_xIso_inv_hom_apply,
      show (MonoidAlgebra.basis (Fin (1 + 1) → G) k).toDual
            (MonoidAlgebra.single w (1 : k))
          = (MonoidAlgebra.basis (Fin (1 + 1) → G) k).toDualEquiv
            (MonoidAlgebra.single w (1 : k)) from rfl]
    rw [LinearEquiv.symm_apply_apply]
  rw [hb2]; exact hval

section
attribute [local irreducible] TateCohomology.dualStandardComplex_xIso

/-- **Diagonal-typed transport glue.**  With the transpose morphism `F` kept *abstract*
(a variable, not the `componentNegEquiv`-derived term) and the heavy self-duality iso
`dualStandardComplex_xIso` marked `local irreducible`, the round-trip `hroundtrip` can be
rewritten inside `F.hom (…)` without any `whnf` digging into the self-duality: the only
defeq the motive typecheck needs is the cheap `Rep.diagonal k G (1+1)` = `Rep.ofMulAction
k G (Fin (1+1) → G)` abbrev.  `F` is declared with the `Rep.diagonal` domain of the actual
transpose morphism `symm`, so applying this lemma to `symm` at the call site is a direct
substitution (no `isDefEq` wall).  This is the formulation refactor the parent task calls
for: it moves the `diagonal`/`ofMulAction` reconciliation off the heavy term and onto a
variable. -/
private lemma diagonal_transport_glue {A : Rep k G}
    (F : Rep.diagonal k G (1 + 1) ⟶ A) (w : Fin 2 → G) (c : A)
    (hroundtrip : (TateCohomology.dualStandardComplex_xIso k G 1).hom.hom
        ((TateCohomology.dualStandardComplex_xIso k G 1).inv.hom (MonoidAlgebra.single w (1 : k)))
      = MonoidAlgebra.single w (1 : k))
    (hval : F.hom (MonoidAlgebra.single w (1 : k)) = c) :
    F.hom ((TateCohomology.dualStandardComplex_xIso k G 1).hom.hom
        ((TateCohomology.dualStandardComplex_xIso k G 1).inv.hom (MonoidAlgebra.single w (1 : k))))
      = c := by
  rw [hroundtrip]; exact hval

-- The final glue applies `diagonal_transport_glue` to the transpose morphism `symm`; with
-- `dualStandardComplex_xIso` kept `local irreducible` for the whole theorem, the `exact`
-- at the call site matches the goal without any `whnf` digging into the heavy self-duality.
-- The transport API (`tasks/sources/TRANSPORT-API.md`) covers only `tateCohomology`
-- degree casts, not this bridge.
/-- **Value of the first-slot chain representative on the `X_{-2}` basis single.**

The degree-`(-2)` first-slot chain representative `tateNegTwoHomCycle A x hx`, read
as a `Rep`-morphism `X_{-2} ⟶ A` through `(homCochainComplex A).iCycles (-2)`, sends
the complete-resolution basis single `(mixedNegIso k G 1 1).inv (single w 1)` to the
equivariant value `x w`.

blueprint.tex `cup:tate-explicit` (Prop. 2.14, corner `(-2,1)`, first slot). -/
-- Rule 7 (~90 lines): four steps (cyclesMap_i, the iCycles value `reduce A 1 x`, the negative
-- component, the transpose evaluation); step D duplicates the home-module bridge
-- `tateComplexIsoLinearYoneda.componentNegEquiv_reduce_dsx_inv_single`, but using it here
-- whnf-diverges (heartbeat timeout) because the goal's single is typed through `mixedNegIso`
-- rather than `dualStandardComplex_xIso` — the frame problem filed as port-cup-l09-1-1.
-- The unused `hbridge` duplicate was removed. Not circular.
theorem iCycles_tateNegTwoHomCycle_hom_mixedNegIso_inv_single (A : Rep k G)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A 1 x) (w : Fin 2 → G) :
    (((homCochainComplex A).iCycles (-2)).hom (tateNegTwoHomCycle A x hx)).hom
        ((mixedNegIso k G 1 1).inv.hom (MonoidAlgebra.single w (1 : k)))
      = (x : (Fin 2 → G) → A) w := by
  classical
  -- === Step A: push `iCycles` through the comparison `cyclesMap`. ===
  have key := HomologicalComplex.cyclesMap_i (tateComplexIsoLinearYoneda A).hom (-2 : ℤ)
  have hA := congrArg
    (fun m : (tateComplex A).cycles (-2) ⟶ (homCochainComplex A).X (-2) =>
      m.hom (tateNegTwoTateCycle A x hx)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hA
  -- hA : (homCochainComplex A).iCycles (-2) (tateNegTwoHomCycle …)
  --        = (φ.f (-2)) ((tateComplex A).iCycles (-2) (tateNegTwoTateCycle …))
  rw [tateNegTwoHomCycle, hA]
  -- === Step B: the source-cycle `iCycles` value is `reduce A 1 x`. ===
  have hB : ((tateComplex A).iCycles (-2)).hom (tateNegTwoTateCycle A x hx)
      = TateCohomology.reduce A 1 x := by
    rw [tateNegTwoTateCycle, TateCohomology.negTwoCyclesIsoCycles₁_inv_iCycles]
    have hi := groupHomology.isoCycles₁_hom_comp_i_apply A
      (TateCohomology.reduceCycle A 1 x hx)
    rw [TateCohomology.iCycles_reduceCycle] at hi
    rw [show (((groupHomology.isoCycles₁ A).hom.hom
          (TateCohomology.reduceCycle A 1 x hx)) : (G →₀ A))
        = (groupHomology.chainsIso₁ A).hom.hom (TateCohomology.reduce A 1 x) from hi]
    exact Iso.hom_inv_id_apply (groupHomology.chainsIso₁ A) (TateCohomology.reduce A 1 x)
  rw [hB]
  -- === Step C: the negative comparison component is `componentNeg A 1`. ===
  have hf : (tateComplexIsoLinearYoneda A).hom.f (-2)
      = (tateComplexIsoLinearYoneda.componentNeg A 1).hom :=
    tateComplexIsoLinearYoneda_hom_f_negSucc A 1
  rw [hf]
  -- `componentNeg A 1 = (componentNegEquiv A 1).toModuleIso`, so its `.hom` on
  -- `reduce A 1 x` is the transpose morphism `componentNegEquiv A 1 (reduce A 1 x)`.
  change (tateComplexIsoLinearYoneda.componentNegEquiv A 1
      (TateCohomology.reduce A 1 x)).hom
        ((mixedNegIso k G 1 1).inv.hom (MonoidAlgebra.single w (1 : k)))
      = (x : (Fin 2 → G) → A) w
  rw [tateComplexIsoLinearYoneda.componentNegEquiv_eq]
  -- === Step D: evaluate the transpose morphism on the basis single. ===
  -- Value of the transpose morphism on the clean basis single `single w 1`.
  have hval : (((Rep.diagonalHomEquiv k G 1 A).symm
        (Finsupp.linearEquivFunOnFinite k A (Fin 1 → G) (TateCohomology.reduce A 1 x))).hom)
      (MonoidAlgebra.single w (1 : k)) = (x : (Fin 2 → G) → A) w := by
    rw [TateCohomology.diagonalHomEquiv_symm_apply, Finsupp.linearEquivFunOnFinite_apply]
    -- value = `A.ρ (w 0) ((reduce A 1 x) (fun i => (w i.castSucc)⁻¹ * w i.succ))`.
    have hv : (fun i : Fin 1 => (w i.castSucc)⁻¹ * w i.succ) = fun _ : Fin 1 => (w 0)⁻¹ * w 1 := by
      funext i; fin_cases i; rfl
    rw [hv]
    -- coefficient of `reduce A 1 x` at the length-1 tuple `fun _ => (w0)⁻¹ w1`.
    rw [TateCohomology.reduce_apply_single_sum]
    have hcoe : (∑ y : Fin 1 → G, Finsupp.single y
          ((x : (Fin 2 → G) → A) (Fin.partialProd y)))
          (fun _ : Fin 1 => (w 0)⁻¹ * w 1)
        = (x : (Fin 2 → G) → A) (Fin.partialProd (fun _ : Fin 1 => (w 0)⁻¹ * w 1)) := by
      rw [Finsupp.finsetSum_apply,
        Finset.sum_eq_single (fun _ : Fin 1 => (w 0)⁻¹ * w 1)]
      · rw [Finsupp.single_eq_same]
      · intro b _ hb; exact Finsupp.single_eq_of_ne hb.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcoe]
    -- `Fin.partialProd (fun _ => (w0)⁻¹ w1) = ![1, (w0)⁻¹ w1]`; apply `x`-equivariance.
    have hpp : (Fin.partialProd (fun _ : Fin 1 => (w 0)⁻¹ * w 1)) = ![1, (w 0)⁻¹ * w 1] := by
      funext i; fin_cases i
      · simp [Fin.partialProd_zero]
      · simp [Fin.partialProd]
    rw [hpp, ← Rep.EquivariantValueFun.apply_smul x (w 0) ![1, (w 0)⁻¹ * w 1]]
    -- `A.ρ (w0) (x ![1, (w0)⁻¹ w1]) = x (w0 • ![1, (w0)⁻¹ w1]) = x w`.
    have hsmul : (w 0) • (![1, (w 0)⁻¹ * w 1] : Fin 2 → G) = w := by
      funext i; fin_cases i
      · simp
      · simp [mul_inv_cancel_left]
    rw [hsmul]
  -- Transport `hval` across the `mixedNegIso`/`dualStandardComplex_xIso` bridge,
  -- cancelling `dualStandardComplex_xIso` at the *morphism* level (cheap) rather than
  -- reducing the heavy self-duality element defeq.
  rw [mixedNegIso_inv_single_eq_dual, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  -- `symm.hom (dualStandardComplex_xIso.hom.hom (dualStandardComplex_xIso.inv.hom single))`.
  -- The self-duality round-trip on the argument.
  have hroundtrip : (TateCohomology.dualStandardComplex_xIso k G 1).hom.hom
        ((TateCohomology.dualStandardComplex_xIso k G 1).inv.hom (MonoidAlgebra.single w (1 : k)))
      = MonoidAlgebra.single w (1 : k) := by
    rw [TateCohomology.dualStandardComplex_xIso_hom_hom_apply,
      TateCohomology.dualStandardComplex_xIso_inv_hom_apply,
      show (MonoidAlgebra.basis (Fin (1 + 1) → G) k).toDual
            (MonoidAlgebra.single w (1 : k))
          = (MonoidAlgebra.basis (Fin (1 + 1) → G) k).toDualEquiv
            (MonoidAlgebra.single w (1 : k)) from rfl]
    rw [LinearEquiv.symm_apply_apply]
  -- FINAL GLUE.  Goal here is
  --   `symm.hom (dualStandardComplex_xIso.hom.hom (dualStandardComplex_xIso.inv.hom single)) = x w`
  -- with `hroundtrip : dualStandardComplex_xIso.hom.hom (….inv.hom single) = single` and
  -- `hval : symm.hom single = x w` both proven above.  Rewriting `hroundtrip` *into `hval`*
  -- (rather than the goal) keeps the motive well-typed: in `hval` the pattern `single w 1`
  -- already sits in the `Rep.diagonal`-typed argument slot of `symm.hom`, so the motive
  -- `fun t => symm.hom t = x w` is elaborated with `t : (Rep.diagonal k G (1+1)).V` and the
  -- substituted `ofMulAction`-typed round-trip term unifies through the cheap `diagonal`/
  -- `ofMulAction` abbrev defeq — no `whnf` is forced through the heavy self-duality.
  convert diagonal_transport_glue _ w _ hroundtrip hval using 6

end

end groupCohomology
