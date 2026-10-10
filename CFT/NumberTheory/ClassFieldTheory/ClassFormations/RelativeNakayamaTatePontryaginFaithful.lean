/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryagin

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTateNakayama

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation


/-!
# Pontryagin-dual congruence helper (formerly: faithful-action relative NT base case)

This module previously hosted the *faithful-action base case* of a relative finite
Nakayama–Tate *Pontryagin duality* MulEquiv on the `N`-fixed `Hom(A,D)` layer with
`N` acting non-trivially on `A`.  That iso was **REFUTED**
(`class-formations-8-1-1-1-2-1-1-1-3`: for `Γ=(ℤ/2)²`, `N=⟨a⟩` faithful, `Q=ℤ/2`,
`A=ℤ²`, `D=Ω²ℤ`, the two sides have distinct orders) and is **absent from the
blueprint** (which only ever uses `A^U = A` trivial-action layers, handled by
`cofinalLayerNakayamaTatePontryaginEquiv`).  The false declarations
`nakayamaTatePontryaginRelativeEquiv_faithful{,_ne_bot}` and the sorry they gated
(`class-formations-8-1-1-1-2-1-1-1`) have therefore been **eliminated**
(`class-formations-8-1-1-1-2-1-3-2`).

What remains here is only the reusable, correct helper `pontryaginDualMulCongr`
(contravariant `PontryaginDual`-functorial transport of an `X ≃+ Y` between finite
discrete abelian groups).  This module lives in the `ClassFormations` part and
imports no `CFT/Duality/` module.
-/

@[expose] public section

open CategoryTheory Rep TateCohomology TateCohomology
open ContinuousCohomology (botLayerSourceIso multiplicativeCtsHom)

namespace ClassFieldTheory

-- `Fintype` out of `[Finite]` for Mathlib's Tate cohomology: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids; a named
-- `local instance` is `instanceReducible`, so statements stay defeq-interchangeable with the
-- `Fintype.ofFinite _` spelling.
noncomputable local instance instFintypeOfFiniteRelativeNTPFaithful (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]

/-- Discrete topology on a functorial Tate cohomology group, so the topological
Pontryagin dual in the target of the relative duality MulEquiv is well-typed.
Mirrors `instTopTateCohomology`, stated on the `tateCohomologyFunctor`-form. -/
instance instTopTateFunctor (X : Rep ℤ Γ) (n : ℤ) :
    TopologicalSpace ↥((_root_.tateCohomologyFunctor n).obj X) := ⊥

instance instDiscreteTateFunctor (X : Rep ℤ Γ) (n : ℤ) :
    DiscreteTopology ↥((_root_.tateCohomologyFunctor n).obj X) := ⟨rfl⟩

/-- **Contravariant Pontryagin-dual congruence as a `MulEquiv`.**  From an additive
isomorphism `e : X ≃+ Y` of finite discrete abelian groups, the functoriality of
`PontryaginDual` (contravariant) produces
`PontryaginDual (Multiplicative Y) ≃* PontryaginDual (Multiplicative X)`.  This is
the `MulEquiv`-shaped form of `addPontryaginDualCongr` used to transport the A-side
of the duality across `botLayerSourceIso`. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20); PontryaginDual-functorial transport
noncomputable def pontryaginDualMulCongr {X Y : Type}
    [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X]
    [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y] (e : X ≃+ Y) :
    PontryaginDual (Multiplicative Y) ≃* PontryaginDual (Multiplicative X) where
  toFun := PontryaginDual.map (multiplicativeCtsHom e.toAddMonoidHom)
  invFun := PontryaginDual.map (multiplicativeCtsHom e.symm.toAddMonoidHom)
  left_inv := fun a => PontryaginDual.ext fun y => by
    simp only [PontryaginDual.map_apply]
    congr 1
    change (AddMonoidHom.toMultiplicative e.toAddMonoidHom)
        ((AddMonoidHom.toMultiplicative e.symm.toAddMonoidHom) y) = y
    simp
  right_inv := fun b => PontryaginDual.ext fun x => by
    simp only [PontryaginDual.map_apply]
    congr 1
    change (AddMonoidHom.toMultiplicative e.symm.toAddMonoidHom)
        ((AddMonoidHom.toMultiplicative e.toAddMonoidHom) x) = x
    simp
  map_mul' := map_mul _

end ClassFieldTheory
