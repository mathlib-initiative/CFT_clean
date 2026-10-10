/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosResidualCoeffTransport

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualNTRecon


/-!
# Honest (hfixC-free) coefficient-transport MORPHISM for the nonpos deflation clause

Task `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-1` (Route 2, hfixC-free).

This module supplies the **honest coefficient-transport morphism** the hfixC-free
nonpos coefficient clause needs — the deflation analogue of the positive-degree
`coeffTransportMor` (`CofinalLayerHomTNPosResidualCoeffTransport.lean`), carrying
**only** the A-trivialization hypothesis and NO `IsFixedBy C`.

## The direction correction (see the task `notes:` for the full refutation)

The landed Route-1 nonpos coefficient reconciliation `residualNonposHomCoeffRecon`
(`CofinalLayerHomTNNonposResidualPrimalMatch.lean`) is an **iso**
`ihom(A^W-par, C^W-par) ≅ res q̄ (ihom(A^V-par, C^V-par))` whose `.hom` moves the
C-coefficient the *wrong way* for a genuine class module (`C^V ↠ C^W`, only valid
as an iso via `hfixC`).  Its inverse `.inv` runs in the **honest** direction: on
the C-slot it is the invariant-submodule **inclusion** `C^V ↪ C^W` (for `W ≤ V`,
`C^V ⊆ C^W`), which needs no `IsFixedBy C` hypothesis at all.

Accordingly the honest, hfixC-free primitive is the deflation analogue of
`coeffTransportMor` built as `.inv` runs:

  `nonposCoeffTransportMor : ihom(res q̄ A^V-par, res q̄ C^V-par) ⟶ ihom(A^W-par, C^W-par)`

via `ihomCongrMor` of the kept A-side reconciliation **iso** `residualCoeffReconIsoA`
(valid via `hfixA = IsFixedBy A V`, contravariant first slot) and the honest C-side
forward **morphism** `residualCoeffReconMorphismC` (needs only `W ≤ V`, covariant
second slot).  `q̄ = cofinalNonposReducedQuot V W hVW = homReducedQuot V W V W hVW hVW
: Q_W ↠ Q_V`.

Convention here matches `residualNonposHomCoeffRecon`: `V` is the **larger**
subgroup (`hVW : (W : Subgroup G) ≤ (V : Subgroup G)`), where `A` (and hence `C`
on the doubly-fixed layer) is trivialized on the source side.

## Reuse

Nothing new is derived: `ihomCongrMor`, `residualCoeffReconIsoA`,
`residualCoeffReconMorphismC` are all imported from the positive-degree modules;
`cofinalNonposReducedQuot` is `homReducedQuot V W V W hVW hVW` definitionally, so the
inferred `res (homReducedQuot …)` coefficient objects agree with the nonpos
`res (cofinalNonposReducedQuot …)` forms the clause consumes.  `ClassFormations`-local
(no `CFT/Duality/` import).  No new axioms.
-/

@[expose] public section

open CategoryTheory Rep MonoidalClosed Opposite

namespace ClassFieldTheory

open ContinuousCohomology (IsFixedBy)

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Honest (hfixC-free) coefficient-transport MORPHISM `ψ`** over `Q_W`, the
deflation analogue of the positive `coeffTransportMor`.  For layers with `W ≤ V`
(`hVW`) and `A` trivialized on the larger layer `V` (`hfixA : IsFixedBy A V`), it
is the `ihomCongrMor` of

* the A-side reconciliation **iso** `residualCoeffReconIsoA A V W hVW hfixA`
  (`res q̄ (A^V-par) ≅ A^W-par`, valid via `hfixA`, used contravariantly in the
  first internal-hom slot), and
* the C-side honest forward **morphism** `residualCoeffReconMorphismC C V W hVW`
  (`res q̄ (C^V-par) ⟶ C^W-par`, the invariant-submodule inclusion `C^V ↪ C^W`,
  needing only `W ≤ V`, used covariantly in the second slot),

with `q̄ = cofinalNonposReducedQuot V W hVW : Q_W ↠ Q_V`.  It carries **no**
`IsFixedBy C` hypothesis — the honest replacement for `residualNonposHomCoeffRecon.inv`
(whose C-slot is the same inclusion, but which the Route-1 form only exposed as an
iso via `hfixC`).  Its underlying map is conjugation `φ ↦ (C-incl) ∘ φ ∘ reconA.inv`. -/
-- blueprint.tex tn:nakayama-tate (dual form); foundations:inf-res (Prop. 1.29)
-- honest hfixC-free coefficient transport morphism ψ over Q_W (nonpos deflation)
@[implicit_reducible]
noncomputable def nonposCoeffTransportMor (A C : Rep ℤ G) (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :=
  ihomCongrMor (residualCoeffReconIsoA A V W hVW hfixA)
    (residualCoeffReconMorphismC C V W hVW)

/-- **Tate-level honest coefficient-transport MORPHISM `ψ_tate`** over `Q_W`, the
image of `nonposCoeffTransportMor` under the Tate cohomology functor `Ĥⁱ(Q_W, -)`
— a `ModuleCat ℤ`-morphism (NOT an iso).  The hfixC-free replacement for
`(cofinalNonposCoeffTransportTate …).inv`, carrying only `hfixA`. -/
-- blueprint.tex tn:nakayama-tate (dual form) — Tate-level honest coeff transport morphism ψ_tate
@[implicit_reducible]
noncomputable def nonposCoeffTransportTateMor (A C : Rep ℤ G) (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) (i : ℤ) :=
  (_root_.tateCohomologyFunctor i).map (nonposCoeffTransportMor A C V W hVW hfixA)

omit [TotallyDisconnectedSpace G] in
/-- `rfl`-unfolding of `nonposCoeffTransportTateMor` as the `tateCohomologyFunctor i`
`.map` of `nonposCoeffTransportMor` (mirrors `cofinalNonposCoeffTransportTate_eq`),
so consumers can rewrite the def-form transport into the `map` form. -/
theorem nonposCoeffTransportTateMor_eq (A C : Rep ℤ G) (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) (i : ℤ) :
    nonposCoeffTransportTateMor A C V W hVW hfixA i
      = (_root_.tateCohomologyFunctor i).map (nonposCoeffTransportMor A C V W hVW hfixA) := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Unfolding of `nonposCoeffTransportMor` to its `ihomCongrMor` definiens, so the
`ihomCongrMor_hom_apply` simp lemma (conjugation `φ ↦ (C-incl) ∘ₗ φ ∘ₗ reconA.inv`)
fires on the transport after rewriting.  On underlying `A`/`C` vectors both outer
factors are the identity inclusion. -/
-- blueprint.tex tn:nakayama-tate (dual form) — ψ = ihomCongrMor (reconA iso, C inclusion)
theorem nonposCoeffTransportMor_eq_ihomCongrMor (A C : Rep ℤ G) (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    nonposCoeffTransportMor A C V W hVW hfixA
      = ihomCongrMor (residualCoeffReconIsoA A V W hVW hfixA)
          (residualCoeffReconMorphismC C V W hVW) := rfl

end ClassFieldTheory
