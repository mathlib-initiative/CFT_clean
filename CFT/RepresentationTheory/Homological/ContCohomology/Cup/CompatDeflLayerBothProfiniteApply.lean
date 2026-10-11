/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDisc

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeflLayerBothProfinite

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosLayerDatumBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatCommonLayer

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerShortExact

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalChain


/-!
# Application-boundary regression test for `deflLayer_chainLeibniz_both_profinite`

blueprint.tex `prop:profinite-cup-compat` (v'-β) / `profinite-cup:cts-delta`.

This module is the **composition harness** for task
`dual-5-2-2-4-3-compat-lc-3-3-1-4-1-3`.  It reproduces the route-(1) final-assembly
**stage-1** glue exactly: it obtains the bundle/bridge/diagonal-approximation data
from the three producers (`exists_Brepr_commonLayer`, `exists_diagonalApprox`,
`exists_posLayerDatum_bridge`) and then applies
`deflLayer_chainLeibniz_both_profinite` to that externally-produced data.

Historically that final application (`have hE := …`) diverged at `whnf`, enumerating
`Finset.univ`/`Fintype.elems`/decidability over the finite quotient `G ⧸ W` during
the argument-vs-hypothesis `isDefEq`, and timed out even at `maxHeartbeats 1600000`
(~87 s).  The root cause was an instance mismatch: `CompatDeflLayerBothProfinite`
declared a local `Fintype (G ⧸ W)` that shadowed the canonical
`instFintypeQuotientOpenNormal`, and its `DecidableEq (G ⧸ W)` was a *fixed* local
term rather than an instance parameter, so the boundary `isDefEq` had to reduce two
distinct `Fintype.ofFinite`/`Classical.decEq` proofs.

The fix (in `CompatDeflLayerBothProfinite.lean`) removes the shadowing local
instances and makes `DecidableEq (G ⧸ W)` an instance *parameter* of the theorem, so
the caller's instances flow in and the boundary check is syntactic.  This harness
then elaborates at the **default** heartbeat budget (~4 s), and is kept as a
regression guard: if the boundary ever regresses, `lake build` fails here.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace ContinuousCohomology

open TateCohomology ContinuousCohomology groupCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Application-boundary regression test.**  The stage-1 composition of the three
producers followed by `deflLayer_chainLeibniz_both_profinite` elaborates within the
ELABORATION.md budget (default heartbeats).  See the module docstring. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
example
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (hd₁ : ContinuousCohomology.IsDiscrete S.X₁) (hd₂ : ContinuousCohomology.IsDiscrete S.X₂)
    (hd₃ : ContinuousCohomology.IsDiscrete S.X₃)
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m : ℤ) (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    (N : ℕ) [NeZero N] (hi : (Int.negSucc N : ℤ) ≤ 0)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (α : tateProfinite T.X₃ (Int.negSucc N)) : True := by
  classical
  -- Producer 1: the B-repr common-layer bundle (continuous cochains + negative datum).
  obtain ⟨W, hWU, z'', hz'', z, hlift, x, hx, hxv, hahat, hcz, hcdz, hcx, y, hy, hyclass⟩ :=
    exists_Brepr_commonLayer S hS hd₁ hd₂ hd₃ m hm hmn ahat T N hi UT α
  -- Level-`W` short-exactness for the trivializing `T`.
  have hTW := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWU
  -- Producer 2: a diagonal approximation on `completeStandardComplex ℤ (G ⧸ W)`.
  obtain ⟨D⟩ := groupCohomology.exists_diagonalApprox (k := ℤ) (H := G ⧸ (W : Subgroup G))
  -- Producer 3: the positive layer datum bridge into `completeStandardComplex`/`fixedRep`.
  obtain ⟨a_lift, a_conn, a'', hga, hfa⟩ :=
    exists_posLayerDatum_bridge S m W z'' z hlift x hx hcz hcdz hcx
  -- THE APPLICATION BOUNDARY: this used to diverge at `whnf`; it now elaborates cheaply.
  have hE := deflLayer_chainLeibniz_both_profinite S T C W hTW φ φ_left φ_right
    hleft hright D N y hy m a_lift a_conn a'' hga hfa
  trivial

end ContinuousCohomology
