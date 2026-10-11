/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentOneIso

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.SeamZeroPSylowComapCtsMap

public import Mathlib.Topology.Algebra.Group.CompactOpen

/-!
# Budget-safe ladder maps & θ-verticals for the `i = 2` boundary five-lemma
(`dual-5-2-2-5-1`)

Task `dual-5-2-2-5-1`.  The pos, `p`-primary analog of `GeneralBijectivityLadder` /
`GeneralBijectivityPosPrimary` ladder maps and θ-verticals, specialized to the
**`i = 2` boundary**, where the general `i ≥ 3` machinery of
`GeneralBijectivityPosPrimary` does NOT apply.

## Why the `i = 2` boundary needs its own left-corner maps (blueprint `dual:ii-content` Step 3)

At `i = 2` the pos five-lemma comparison degenerates on the left:

* the `(i-1)` incarnation bundle `ThetaResolutionVerticalsPos … (i-1)` requires
  `2 - (i-1) ≤ 0`, i.e. `i ≥ 3`; at `i = 2` its degree is `i-1 = 1` and the target
  degree `2 - (i-1) = 1 > 0` is OUTSIDE the profinite (`≤ 0`) regime the structure
  assumes.  So the upper-left corners degenerate to the *discrete* degree-1
  (`i = 1`) Tate regime;
* the raised `R`-corner of the δ-rung `ladderMapG2Pos` and the raised transport
  `eTgtRaised`/`dualRaisedHom`/`ladderMapGrhoRaised` all carry `hi3 : 3 ≤ i` and
  place the raised `R`-corner at degree `3 - i ≤ 0`; at `i = 2`, `3 - i = 1 > 0`,
  a *discrete* corner, so they do not typecheck.

Thus the degree-1 left corners (upper-left degree `i-1 = 1`; lower connecting
corner `D(R, 3-i) = D(R, 1)`) need their own corner shapes and their own δ-rung.

## The `i = 2` ladder window (`FiveLemmaLadder f₁..f₄ g₁..g₄ θ₁..θ₅`)

```
 Θ⁰(F̃)(p) ─f₁→ Θ⁰(R̃)(p) ─f₂→ Θ²(Ã)(p) ─f₃→ Θ²(F̃)(p) ─f₄→ Θ²(R̃)(p)   (upper, deg 1,1,2,2,2)
   │θ₁            │θ₂            │θ₃             │θ₄            │θ₅
 D(F,1)(p) ─g₁→ D(R,1)(p) ─g₂→ D(A,0)(p) ─g₃→ D(F,0)(p) ─g₄→ D(R,0)(p)   (lower, deg 1,1,0,0,0)
```

with `F̃ = Hom(F,C)`, `R̃ = Hom(R,C)`, `Ã = Hom(A,C)`, over the `ℤ`-free
presentation `0 → R → F → A → 0`.  Note `θ₁,θ₂` are at the *discrete* upper degree
`i-1 = 1`; `g₁` is between two *discrete* degree-1 duals; `g₂` bridges the discrete
degree-1 dual `D(R,1)(p)` and the *profinite* degree-`0` comap dual `D(A,0)(p)`
(it is the genuinely seam-crossing rung).

## What this module supplies vs. what is reused

* **Upper maps `f₁ … f₄`** — reuse `ladderMapF1..F4Pos hSES p 2` verbatim
  (generic in `i`, valid at `i = 2`).  No new declaration.
* **θ-verticals, right corners** `θ₃,θ₄,θ₅` and lower functoriality rungs
  `g₃,g₄` — reuse the degree-`2` bundle
  `Vi : ThetaResolutionVerticalsPos C fmC hCd p 2 hi hj A F R` (valid: needs only
  `2 ≤ i` and `2-i = 0 ≤ 0`): `θ₃ = Vi.ladderThetaAPos`, `θ₄ = Vi.ladderThetaFPos`,
  `θ₅ = Vi.ladderThetaRPos`, `g₃ = Vi.ladderMapGpiPos`, `g₄ = Vi.ladderMapGrhoPos`,
  with `bij₄ = Vi.ladderThetaFPos_bijective_primary hp`,
  `bij₅ = Vi.ladderThetaRPos_bijective_primary hp`.  No new declaration.
* **θ-verticals, left corners** `θ₁,θ₂` (at discrete degree `i-1 = 1`) — reuse the
  degree-`1` `p`-primary corner maps `thetaOnePrimaryMap F C fmC hCd p` and
  `thetaOnePrimaryMap R C fmC hCd p` (`CFT/Duality/PrimaryComponentOneIso.lean`,
  built from the degree-1 free bijectivity `FreeBijectivityOne`/`thetaOne`).
  Their domains `primaryComponent (TateDisc (homRep F/R C) 1) p` are DEFEQ (via
  `TateDisc M j := ↥(tateProfinite M j)`) to the upper-left ladder nodes
  `primaryComponent (tateProfinite (homRep F/R C) (i-1)) p` at `i = 2`, and their
  codomains `primaryComponent (TateDisc F/R 1) p →ₜ+ QModZd` are the boundary
  lower-left nodes `D(F,1)(p)`, `D(R,1)(p)`.  Corner bijectivities
  `bij₁,bij₂` are `thetaOnePrimaryMap_bijective F/R C … p …` (deferred proof
  `dual-5-3-1-1`).  No new declaration.
* **Lower functoriality rung `g₁ = ladderMapGrhoBoundary`** — GENUINELY NEW
  (built below): the discrete degree-1 `ℚ/ℤ`-dual `D(F,1)(p) → D(R,1)(p)` of the
  `p`-part of `ρ_* : Ĥ¹(G,R) → Ĥ¹(G,F)`.
* **Lower connecting rung `g₂`** — GENUINELY NEW and *seam-crossing*: the source
  `D(R,1)(p)` is discrete (degree 1) but the target `D(A,0)(p)` is the profinite
  `p`-Sylow comap dual (degree `2-i = 0`), so `g₂` is the `ℚ/ℤ`-dual of the seam
  connecting map `δ : Ĥ⁰(G,A) → Ĥ¹(G,R)` of `0 → R → F → A → 0`.  Its underlying
  continuous map from the compact `p`-Sylow comap subgroup of `Ĥ⁰(G,A)` into the
  discrete `primaryComponent` of `Ĥ¹(G,R)` requires the degree-`0→1` `p`-primary
  seam substrate (`tateProfiniteδPSeam`/`…SeamZero`, `TateConnecting.lean`,
  identified with the `p`-Sylow comap regime).  That substrate is NOT the profinite
  `pSylowComapConnectingCtsMap` (which assumes both degrees `≤ 0`); it is filed as
  the prerequisite `dual-5-2-2-5-1-1` and `g₂` is built there.  (See the comment
  at the end of this file where `g₂` will live.)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Lower functoriality rung `g₁` (discrete degree-1 `ℚ/ℤ`-dual of `ρ_*`) -/

section LowerBoundary

variable {R F : Rep ℤ G}

/-- **The degree-1 `A`-side coefficient functoriality map, typed on `TateDisc`.**
The additive map `ρ_* : Ĥ¹(G,R) → Ĥ¹(G,F)` (`tateProfiniteMap R F ρ 1`) re-typed
through the identity identifications `TateDisc.equiv` so its domain/codomain are
the *discretely-topologized* incarnations `TateDisc R 1`, `TateDisc F 1` (same
underlying map — `TateDisc.equiv` is `AddEquiv.refl` — the retyping only fixes the
topology so the `p`-primary components are discrete). -/
@[implicit_reducible]
noncomputable def tateProfiniteMapDisc (ρ : R ⟶ F) :
    TateDisc R 1 →+ TateDisc F 1 :=
  (TateDisc.equiv F 1).symm.toAddMonoidHom.comp
    (((tateProfiniteMap R F ρ 1).hom.toAddMonoidHom).comp (TateDisc.equiv R 1).toAddMonoidHom)

/-- **Boundary ladder lower functoriality map `g₁`** (`dual:abstract`(ii) Step 3,
`i = 2` boundary).  The discrete degree-1 topological `ℚ/ℤ`-dual
`D(F,1)(p) → D(R,1)(p)` of the `p`-part of the A-side row map
`ρ_* = tateProfiniteMap R F ρ 1 : Ĥ¹(G,R) → Ĥ¹(G,F)`.

Built (as `ladderMapGrhoPos`, but over the *discrete* degree-1 `primaryComponent`
rather than the profinite `p`-Sylow comap) as `compLeft QModZd φ` of the
`p`-primary restriction `φ = primaryComponentMap (ρ_*) p` of the coefficient
functoriality map, bundled as a `ContinuousAddMonoidHom` with continuity automatic
(`continuous_of_discreteTopology`) because both degree-1 Tate incarnations
`TateDisc F/R 1` carry the discrete topology.

This is the `i = 2` analog of the `i ≥ 3` rung `Vim1.ladderMapGrhoRaised`
(`GeneralBijectivityPosPrimaryDeltaSquare.lean`), which lives at the profinite
raised degree `3-i ≤ 0` on `p`-Sylow comap subgroups and does not apply at `i = 2`
(where `3-i = 1 > 0`).  The nodes match the reuse of `thetaOnePrimaryMap F/R` for
`θ₁,θ₂`: domain `= D(F,1)(p) = θ₁`-codomain, codomain `= D(R,1)(p) = θ₂`-codomain. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 2 boundary lower map g₁ = dual of ρ_* on p-parts)
noncomputable def ladderMapGrhoBoundary (ρ : R ⟶ F) (p : ℕ) :
    (↥(AddCommGroup.primaryComponent (TateDisc F 1) p) →ₜ+ QModZd) →+
      (↥(AddCommGroup.primaryComponent (TateDisc R 1) p) →ₜ+ QModZd) :=
  (ContinuousAddMonoidHom.compLeft QModZd
    (⟨primaryComponentMap (tateProfiniteMapDisc ρ) p,
        continuous_of_discreteTopology⟩ :
      ContinuousAddMonoidHom ↥(AddCommGroup.primaryComponent (TateDisc R 1) p)
        ↥(AddCommGroup.primaryComponent (TateDisc F 1) p))).toAddMonoidHom

omit [TotallyDisconnectedSpace G] in
/-- **Value of `ladderMapGrhoBoundary`.**  Applied to a target `p`-primary
character `χ : D(F,1)(p)` and a source `p`-primary class `x : D(R,1)(p)`-carrier,
it is `χ` precomposed with the `p`-part of `ρ_*`.  Definitional. -/
theorem ladderMapGrhoBoundary_apply_apply (ρ : R ⟶ F) (p : ℕ)
    (χ : ↥(AddCommGroup.primaryComponent (TateDisc F 1) p) →ₜ+ QModZd)
    (x : ↥(AddCommGroup.primaryComponent (TateDisc R 1) p)) :
    ladderMapGrhoBoundary ρ p χ x
      = χ (primaryComponentMap (tateProfiniteMapDisc ρ) p x) :=
  rfl

end LowerBoundary

/-! ## Lower connecting rung `g₂` (seam-crossing) — deferred to `dual-5-2-2-5-1-1`

The boundary connecting rung `g₂ : D(R,1)(p) → D(A,0)(p)` is the `ℚ/ℤ`-dual of the
seam connecting map `δ : Ĥ⁰(G,A) → Ĥ¹(G,R)` of `0 → R → F → A → 0`, scaled by the
δ-move sign `(-1)^{|i-1|+1} = (-1)^{1+1} = +1` at `i = 2` (same formula as
`ladderMapG2Pos`).  Its type must be

    (↥(AddCommGroup.primaryComponent (TateDisc R 1) p) →ₜ+ QModZd) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite A 0)).comap eTgtA.toAddMonoidHom)
        →ₜ+ QModZd)

so that `g₂`-domain `= θ₂`-codomain `= D(R,1)(p)` and `g₂`-codomain `= θ₃`-codomain
`= g₃`-domain `= Vi.ladderThetaAPos`-codomain.  Because the source is discrete
(degree 1) and the target profinite (degree `2-i = 0`), `g₂` cannot reuse the
profinite `pSylowComapConnectingCtsMap` of the `i ≥ 3` rung (which assumes both
degrees `≤ 0`): it needs the degree-`0→1` `p`-primary seam connecting substrate
(`tateProfiniteδPSeam` / `tateProfiniteδPSeamZero`, `TateConnecting.lean`)
identified with the `p`-Sylow comap regime, plus continuity from the compact
`p`-Sylow comap subgroup into the discrete `primaryComponent`.  That substrate is
filed as the prerequisite `dual-5-2-2-5-1-1-1` (`seamZeroPSylowComapCtsMap`), and
`g₂` is constructed below from it.
-/

section LowerConnectingBoundary

variable (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
  [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
  (U₀ : OpenNormalSubgroup G)
  (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
  (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ)

/-- **Boundary ladder lower connecting rung `g₂`** (`dual:abstract`(ii) Step 3,
`i = 2` boundary; `dual-5-2-2-5-1-1`).  The seam-crossing topological `ℚ/ℤ`-dual
`D(R,1)(p) → D(A,0)(p)` of the seam connecting map `δ : Ĥ⁰(G,A) → Ĥ¹(G,R)` of the
presentation `0 → R → F → A → 0` (`S.X₁ = R`, `S.X₃ = A`), scaled by the
connecting-rung δ-move sign `(-1)^{|i-1|+1} = (-1)^{1+1} = +1` at `i = 2` (the same
formula as `ladderMapG2Pos`, evaluated at `i = 2`).

Built as `compLeft QModZd φ` of the genuinely seam-crossing continuous `p`-part
seam connecting map `φ = seamZeroPSylowComapCtsMap`
(`CFT/Duality/SeamZeroPSylowComapCtsMap.lean`, `dual-5-2-2-5-1-1-1`), whose source
is the compact profinite `p`-Sylow comap subgroup of `Ĥ⁰(G,A)` (degree `2-i = 0`)
and whose target is the *discrete* `p`-primary component of `Ĥ¹(G,R)`
(degree `3-i = 1`).  Because the source is profinite and the target discrete, `φ`
cannot be the `i ≥ 3` rung's `pSylowComapConnectingCtsMap` (which needs both
degrees `≤ 0`): it is the degree-`0 → 1` `p`-primary seam substrate.

Domain `= D(R,1)(p) = θ₂`-codomain (`thetaOnePrimaryMap R C fmC hCd p`), codomain
`= D(A,0)(p) = θ₃`-codomain `= g₃`-domain `= Vi.ladderThetaAPos`-codomain at
degree `2-i = 0`, so the `dual-5-2-2-5-4` assembly nodes line up. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 2 boundary connecting rung g₂ = sign • dual of δ)
-- blueprint.tex cup:delta-both-tate (δ-move sign (-1)^{p+1} at p = i-1 = 1, so +1)
noncomputable def ladderMapG2Boundary (hp : p.Prime)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))) ≃+
        ↥(tateProfinite S.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    (↥(AddCommGroup.primaryComponent (TateDisc S.X₁ 1) p) →ₜ+ QModZd) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgtA.toAddMonoidHom)
        →ₜ+ QModZd) :=
  ((-1 : ℤ) ^ (((2 : ℤ) - 1).natAbs + 1)) •
    (ContinuousAddMonoidHom.compLeft QModZd
      (seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA)).toAddMonoidHom

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑S.X₁] [Module.Finite ℤ ↑S.X₂] in
/-- **Value of `ladderMapG2Boundary`.**  Applied to a target `p`-primary character
`χ : D(R,1)(p)` and a source `p`-Sylow comap class `x`, it is the δ-move sign
(`+1` at `i = 2`) times `χ` precomposed with the seam connecting map `φ`.
Definitional (the sign scalar acts pointwise on the `AddMonoidHom`). -/
theorem ladderMapG2Boundary_apply_apply (hp : p.Prime)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))) ≃+
        ↥(tateProfinite S.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (χ : ↥(AddCommGroup.primaryComponent (TateDisc S.X₁ 1) p) →ₜ+ QModZd)
    (x : ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgtA.toAddMonoidHom)) :
    ladderMapG2Boundary S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA χ x
      = ((-1 : ℤ) ^ (((2 : ℤ) - 1).natAbs + 1)) •
          χ (seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA x) := by
  rw [ladderMapG2Boundary,
    show ((-1 : ℤ) ^ (((2 : ℤ) - 1).natAbs + 1)) = 1 from by norm_num, one_smul, one_smul]
  rfl

end LowerConnectingBoundary

end TateCohomology
