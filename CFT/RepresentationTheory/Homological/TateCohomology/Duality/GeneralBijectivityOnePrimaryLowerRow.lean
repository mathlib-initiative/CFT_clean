/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityLadder

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.SeamConnectingPrimary


/-!
# Lower-row ladder maps for the `i = 1` seam `p`-primary bijectivity `θ₁(p)`
(`dual-5-3-1-1-1-3`)

Task `dual-5-3-1-1-1-3` (child 3/3 of the `i = 1` seam ladder-defs task
`dual-5-3-1-1-1`).  The **lower row** of the `i = 1` seam, `p`-primary five-lemma
diagram (blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3, degree
`i = 1`): the `ℚ/ℤ`-duals (`tateDual`) of the `A`-side `p`-part Tate LES of the
`ℤ`-free presentation `0 → R → F → A → 0` around the seam degrees.

## The seam subtlety

The middle vertical `thetaOnePrimaryMap` sits at cohomological degree `i = 1`, so
the flanking corners of the five-lemma ladder straddle the seam `Ĥ⁰ → Ĥ¹`: the
`A`-side **target** Tate degrees `2 - j` of the θ-verticals span both regimes,

* target degree `≥ 1` (θ-degrees `j = 0, 1`) — the discrete torsion incarnation
  `TateDisc`, whose `p`-part is `AddCommGroup.primaryComponent`; here the lower
  functoriality dual is the `primaryComponent`-restriction of `tateDual (ρ_*)` /
  `tateDual (π_*)` — the analog of `ladderMapGrho`/`ladderMapGpi`
  (`CFT/Duality/GeneralBijectivityLadder.lean`), but taken over the
  `primaryComponent` characters that the seam θ-verticals `thetaLeZeroPrimaryMap`
  (target degree `2`) and `thetaOnePrimaryMap` (target degree `1`) dualise;
* target degree `≤ 0` (θ-degree `j = 2`) — the profinite incarnation
  `tateProfinite`, whose `p`-part is the `p`-Sylow closed subgroup
  `abelianProfinitePSylow`; here the lower functoriality dual is
  `compLeft QModZd (pSylowComapCtsMap …)` — the analog of
  `ladderMapGrhoPos`/`ladderMapGpiPos`
  (`CFT/Duality/GeneralBijectivityPosPrimary.lean`), reusing the shared continuous
  `p`-Sylow comap infrastructure `pSylowComapCtsMap` rather than re-deriving it.

These maps are stated **generically** in `ρ`/`π`/`n` (independent of the child-1
`θ`-vertical bundle, per the parent decomposition), so the eventual assembly wires
them at the concrete seam degrees; their (co)domains are exactly the
`primaryComponent` / `abelianProfinitePSylow`-comap `ℚ/ℤ`-duals that the child-1
θ-verticals `thetaLeZeroPrimaryMap` / `thetaOnePrimaryMap` / `thetaGeTwoPrimaryMap`
land in.

## Deferred

The **lower connecting rung** `ladderMapG2One` — the `ℚ/ℤ`-dual of the `A`-side
connecting map recast across the seam degree shift, scaled by the blueprint
connecting-rung sign `(-1)^{|i-1|+1}` (`i = 1`) — is a genuinely different
construction: it crosses the seam `Ĥ⁰ → Ĥ¹`, joining a profinite (target degree
`0`) corner to a discrete (target degree `1`) corner, so it needs the seam-crossing
`δ` infrastructure.  It is filed as the child task `dual-5-3-1-1-1-3-1` (the analog
of `ladderMapG2Pos`, deferred by the pos sibling to `dual-5-2-2-1-1-2`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Discrete-regime lower functoriality duals (target degree `≥ 1`)

At the seam target degrees `1` and `2` the `A`-side Tate group is discrete torsion
(`TateDisc`) and its `p`-part is `AddCommGroup.primaryComponent`.  The lower
functoriality dual is the `primaryComponent`-restriction of the `ℚ/ℤ`-dual
`tateDual` of the `A`-side row map: precomposition (`ContinuousAddMonoidHom.compLeft`)
with the `p`-primary restriction `primaryComponentMap` of `tateProfiniteMap`.  Since
`TateDisc` is discrete (`⊥` topology) the restricted map is continuous by
`continuous_of_discreteTopology`, so the dual is again a topological `ℚ/ℤ`-character
map.  These are the `primaryComponent` analogs of `ladderMapGrho`/`ladderMapGpi`
(`CFT/Duality/GeneralBijectivityLadder.lean`, the `i ≤ 0` branch). -/

/-- **Discrete-regime lower functoriality map along `ρ`, restricted to the
`p`-primary component** (`dual:abstract`(ii) Step 3, `i = 1` seam, target degree
`≥ 1`).  The `ℚ/ℤ`-dual `D(F,n)(p) → D(R,n)(p)` of the `A`-side row map
`ρ_* = tateProfiniteMap R F ρ n`, restricted to the `p`-primary components
`AddCommGroup.primaryComponent (TateDisc · n) p` of the discrete torsion Tate
groups.  Built as `compLeft QModZd φ` of the continuous `p`-primary restriction
`φ = primaryComponentMap (ρ_*)` (continuous since `TateDisc` is discrete). -/
-- blueprint.tex dual:abstract (ii) Step 3 (primaryComponent dual of ρ_*, target deg ≥ 1)
noncomputable def ladderMapGrhoOnePrimaryDisc {R F : Rep ℤ G} (ρ : R ⟶ F) (n : ℤ) (p : ℕ) :
    (↥(AddCommGroup.primaryComponent (TateDisc F n) p) →ₜ+ QModZd) →+
      (↥(AddCommGroup.primaryComponent (TateDisc R n) p) →ₜ+ QModZd) :=
  (ContinuousAddMonoidHom.compLeft QModZd
    (⟨primaryComponentMap (tateProfiniteMap R F ρ n).hom.toAddMonoidHom p,
      continuous_of_discreteTopology⟩ :
        ↥(AddCommGroup.primaryComponent (TateDisc R n) p)
          →ₜ+ ↥(AddCommGroup.primaryComponent (TateDisc F n) p))).toAddMonoidHom

/-- **Discrete-regime lower functoriality map along `π`, restricted to the
`p`-primary component** (`dual:abstract`(ii) Step 3, `i = 1` seam, target degree
`≥ 1`).  The `ℚ/ℤ`-dual `D(A,n)(p) → D(F,n)(p)` of the `A`-side row map
`π_* = tateProfiniteMap F A π n`, restricted to the `p`-primary components.
Analog of `ladderMapGpi`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (primaryComponent dual of π_*, target deg ≥ 1)
noncomputable def ladderMapGpiOnePrimaryDisc {F A : Rep ℤ G} (π : F ⟶ A) (n : ℤ) (p : ℕ) :
    (↥(AddCommGroup.primaryComponent (TateDisc A n) p) →ₜ+ QModZd) →+
      (↥(AddCommGroup.primaryComponent (TateDisc F n) p) →ₜ+ QModZd) :=
  (ContinuousAddMonoidHom.compLeft QModZd
    (⟨primaryComponentMap (tateProfiniteMap F A π n).hom.toAddMonoidHom p,
      continuous_of_discreteTopology⟩ :
        ↥(AddCommGroup.primaryComponent (TateDisc F n) p)
          →ₜ+ ↥(AddCommGroup.primaryComponent (TateDisc A n) p))).toAddMonoidHom

omit [TotallyDisconnectedSpace G] in
/-- **Value of `ladderMapGrhoOnePrimaryDisc`.**  Definitional: it precomposes the
target character with the `p`-primary restriction of `ρ_*`. -/
@[simp] theorem ladderMapGrhoOnePrimaryDisc_apply {R F : Rep ℤ G} (ρ : R ⟶ F) (n : ℤ)
    (p : ℕ) (χ : ↥(AddCommGroup.primaryComponent (TateDisc F n) p) →ₜ+ QModZd)
    (x : ↥(AddCommGroup.primaryComponent (TateDisc R n) p)) :
    ladderMapGrhoOnePrimaryDisc ρ n p χ x
      = χ (primaryComponentMap (tateProfiniteMap R F ρ n).hom.toAddMonoidHom p x) := rfl

omit [TotallyDisconnectedSpace G] in
/-- **Value of `ladderMapGpiOnePrimaryDisc`.**  Definitional. -/
@[simp] theorem ladderMapGpiOnePrimaryDisc_apply {F A : Rep ℤ G} (π : F ⟶ A) (n : ℤ)
    (p : ℕ) (χ : ↥(AddCommGroup.primaryComponent (TateDisc A n) p) →ₜ+ QModZd)
    (x : ↥(AddCommGroup.primaryComponent (TateDisc F n) p)) :
    ladderMapGpiOnePrimaryDisc π n p χ x
      = χ (primaryComponentMap (tateProfiniteMap F A π n).hom.toAddMonoidHom p x) := rfl

/-! ## Profinite-regime lower functoriality duals (target degree `≤ 0`)

At the seam target degree `0` (θ-degree `j = 2`) the `A`-side Tate group is the
profinite incarnation `tateProfinite`, whose `p`-part is the `p`-Sylow closed
subgroup `abelianProfinitePSylow`, restricted to the `θ`-vertical comap codomain
`(abelianProfinitePSylow p …).comap eTgt.toAddMonoidHom`.  The lower functoriality
dual reuses the shared continuous `p`-Sylow comap map `pSylowComapCtsMap`
(`CFT/Duality/GeneralBijectivityPosPrimary.lean`, landed by `dual-5-2-2-1-1`)
rather than re-deriving it: it is `compLeft QModZd (pSylowComapCtsMap …)`, exactly
the pattern of `ladderMapGrhoPos`/`ladderMapGpiPos`.  Stated generically in the two
projection-compatible incarnations so the assembly threads the concrete seam data. -/

variable {R F A : Rep ℤ G} [Module.Finite ℤ R] [Module.Finite ℤ F] [Module.Finite ℤ A]

/-- **Profinite-regime lower functoriality map along `ρ`, restricted to the
`p`-Sylow comap subgroup** (`dual:abstract`(ii) Step 3, `i = 1` seam, target degree
`≤ 0`).  The `ℚ/ℤ`-dual `D(F,n)(p) → D(R,n)(p)` of the `A`-side row map
`ρ_* = tateProfiniteMap R F ρ n` (`n ≤ 0`), restricted to the `p`-Sylow comap
subgroups, via the shared continuous restriction `pSylowComapCtsMap`.  Analog of
`ladderMapGrhoPos`, stated generically in the incarnation data. -/
-- blueprint.tex dual:abstract (ii) Step 3 (p-Sylow dual of ρ_*, target deg ≤ 0)
noncomputable def ladderMapGrhoOnePrimaryProf (ρ : R ⟶ F) (p : ℕ) (n : ℤ) (hn : n ≤ 0)
    (eTgtR : Additive ↥(tateProfiniteProfiniteGrp R n hn) ≃+ ↥(tateProfinite R n))
    (hTgtπR : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp R n hn)),
        (tateProfiniteπ R n hn U) (eTgtR (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram R n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgtF : Additive ↥(tateProfiniteProfiniteGrp F n hn) ≃+ ↥(tateProfinite F n))
    (hTgtπF : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp F n hn)),
        (tateProfiniteπ F n hn U) (eTgtF (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram F n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    (↥((abelianProfinitePSylow p ↥(tateProfinite F n)).comap eTgtF.toAddMonoidHom)
        →ₜ+ QModZd) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite R n)).comap eTgtR.toAddMonoidHom)
        →ₜ+ QModZd) :=
  (ContinuousAddMonoidHom.compLeft QModZd
    (pSylowComapCtsMap ρ p n hn eTgtR hTgtπR eTgtF hTgtπF)).toAddMonoidHom

/-- **Profinite-regime lower functoriality map along `π`, restricted to the
`p`-Sylow comap subgroup** (`dual:abstract`(ii) Step 3, `i = 1` seam, target degree
`≤ 0`).  The `ℚ/ℤ`-dual `D(A,n)(p) → D(F,n)(p)` of `π_* = tateProfiniteMap F A π n`
(`n ≤ 0`), via `pSylowComapCtsMap`.  Analog of `ladderMapGpiPos`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (p-Sylow dual of π_*, target deg ≤ 0)
noncomputable def ladderMapGpiOnePrimaryProf (π : F ⟶ A) (p : ℕ) (n : ℤ) (hn : n ≤ 0)
    (eTgtF : Additive ↥(tateProfiniteProfiniteGrp F n hn) ≃+ ↥(tateProfinite F n))
    (hTgtπF : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp F n hn)),
        (tateProfiniteπ F n hn U) (eTgtF (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram F n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp A n hn) ≃+ ↥(tateProfinite A n))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A n hn)),
        (tateProfiniteπ A n hn U) (eTgtA (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A n hn ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    (↥((abelianProfinitePSylow p ↥(tateProfinite A n)).comap eTgtA.toAddMonoidHom)
        →ₜ+ QModZd) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite F n)).comap eTgtF.toAddMonoidHom)
        →ₜ+ QModZd) :=
  (ContinuousAddMonoidHom.compLeft QModZd
    (pSylowComapCtsMap π p n hn eTgtF hTgtπF eTgtA hTgtπA)).toAddMonoidHom

/-! ## Lower connecting rung (seam-crossing `Ĥ⁰ → Ĥ¹`)

The genuinely different, seam-crossing construction: the `ℚ/ℤ`-dual of the
`A`-side connecting map `δ : Ĥ⁰(G,A'') → Ĥ¹(G,A')` of the presentation
`0 → R → F → A → 0` recast across the seam degree shift, scaled by the blueprint
connecting-rung sign `(-1)^{|i-1|+1}` (here `i = 1`).  This joins a **profinite**
(target degree `0`, `abelianProfinitePSylow`-comap) corner to a **discrete**
(target degree `1`, `primaryComponent`) corner, so it consumes the seam-crossing
continuous connecting map `seamPSylowComapCtsMap`
(`CFT/Duality/SeamConnectingPrimary.lean`, landed by `dual-5-3-1-1-1-3-1-pre1`)
rather than the both-profinite `pSylowComapConnectingCtsMap` used by
`ladderMapG2Pos`. -/

/-- **Ladder lower connecting rung `ladderMapG2One`** (`dual:abstract`(ii) Step 3,
`i = 1` seam).  The topological `ℚ/ℤ`-dual `D(R,1)(p) → D(A,0)(p)` of the `A`-side
seam connecting map `δ : Ĥ⁰(G,A'') → Ĥ¹(G,A')` of the presentation
`0 → R → F → A → 0` at the seam target degrees (`S.X₃ = A` the deg-`0` profinite
corner, `S.X₁ = R` the deg-`1` discrete corner), restricted to the mixed
profinite/discrete `p`-parts, scaled by the connecting-rung sign.  Built as
`compLeft QModZd φ` of the continuous seam restriction `φ = seamPSylowComapCtsMap`.

Source `D(R,1)(p) = ↥(primaryComponent (TateDisc S.X₁ 1) p) →ₜ+ QModZd` matches the
`thetaOnePrimaryMap` codomain at target degree `1`; target
`D(A,0)(p) = ↥((abelianProfinitePSylow p (tateProfinite S.X₃ 0)).comap eTgt₃) →ₜ+ QModZd`
matches the `thetaGeTwoPrimaryMap` codomain at target degree `0` (through the
projection-compatible incarnation `eTgt₃`/`hTgtπ₃` of the `A`-corner threaded from
the seam bundle).

The absorbed sign is the connecting-rung blueprint δ-move sign `(-1)^{|i-1|+1}`
(exactly as in `ladderMapG2`/`ladderMapG2Pos` at `m = i-1`; `i = 1` here, so the
sign is `(-1)^{0+1} = -1`; blueprint `prop:profinite-cup-compat` (v'-α) /
`cup:delta-both-tate` second-factor move `(δα̂)∪α = (-1)^{p+1}α̂∪(δα)` at
`p = i-1`).  It carries no additional graded sign, which is baked into the
swapped-cup θ-verticals, exactly as for `ladderMapG2Pos`.  Analog of
`ladderMapG2Pos` (`CFT/Duality/GeneralBijectivityPosPrimary.lean`, the `i ≥ 3`
branch), but crossing the seam. -/
-- blueprint.tex dual:abstract (ii) Step 3 (p-primary five lemma, i = 1 seam; lower connecting rung)
-- blueprint.tex prop:profinite-cup-compat (v'-α) (connecting-rung sign (-1)^{|i-1|+1})
noncomputable def ladderMapG2One (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G) (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G))
    (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G)) (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (p : ℕ) (hp : p.Prime)
    (eTgt₃ : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))
        ≃+ ↥(tateProfinite S.X₃ 0))
    (hTgtπ₃ : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgt₃ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ)) ⋙ forget₂ FiniteGrp ProfiniteGrp)
              U a) :
    (↥(AddCommGroup.primaryComponent (TateDisc S.X₁ 1) p) →ₜ+ QModZd) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgt₃.toAddMonoidHom)
        →ₜ+ QModZd) :=
  ((-1 : ℤ) ^ (((1 : ℤ) - 1).natAbs + 1)) •
    (ContinuousAddMonoidHom.compLeft QModZd
      (seamPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgt₃ hTgtπ₃)).toAddMonoidHom

/-! ## Discrete-regime lower connecting rung `g₂` for the `thetaOnePrimaryMap`
five-lemma seam square `sq₂` (`dual-5-3-1-1-3-3-pre1`)

The `thetaOnePrimaryMap` (`i = 1`) five-lemma has an **all-discrete** lower row:
its middle vertical `θ₃ = thetaOnePrimaryMap A` lands in `D(A,1)` (discrete,
`primaryComponent`) and its `R`-corner vertical `θ₂ = thetaLeZeroPrimaryMap R … 0`
lands in `D(R,2)` (discrete, `primaryComponent`).  Hence the lower connecting rung
`g₂` of the seam δ-square `sq₂` joins **two discrete corners**

    g₂ : D(R,2)(p) → D(A,1)(p),

the `p`-primary `ℚ/ℤ`-dual of the module-side connecting map
`δ_A : Ĥ¹(G,A) → Ĥ²(G,R)` (degree `1`, i.e. `tateProfiniteδ S … 1 :
tateProfinite S.X₃ 1 ⟶ tateProfinite S.X₁ 2` for `S : 0 → R → F → A → 0`), scaled
by the connecting-rung sign `(-1)^{|i-1|+1}` (`i = 1`, so `(-1)^{0+1} = -1`).
This is the exact seam analog of the pos `ladderMapG2Pos` at `i = 1`
(`D(R,3-i) = D(R,2)`, `D(A,2-i) = D(A,1)`), and it is precisely the connecting
map used by the landed seam engine `thetaOneDeltaLadderRung`
(`CFT/Duality/TateLESDeltaRungOneSquare.lean`), whose `δ_A = tateProfiniteδ SA hSA
UA … (2-(0+1)) = …1`.

Because both corners are discrete torsion (`TateDisc`, `⊥` topology), this uses
the **discrete** `primaryComponentMap` / `compLeft QModZd` pattern of
`ladderMapGrhoOnePrimaryDisc` above (NOT the seam-crossing `seamPSylowComapCtsMap`
of `ladderMapG2One`, which is at the WRONG degrees `D(R,1) → D(A,0)` — the
connecting rung of the `thetaGeTwoPrimaryMap` (`i = 2`) five-lemma). -/

/-- **Discrete-regime lower connecting rung `ladderMapG2OneDisc`**
(`dual:abstract`(ii) Step 3, `i = 1` seam; correct all-discrete regime).  The
topological `ℚ/ℤ`-dual `D(R,2)(p) → D(A,1)(p)` of the `A`-side seam connecting map
`δ_A : Ĥ¹(G,A) → Ĥ²(G,R)` (`= tateProfiniteδ S hS U₀ … 1 : tateProfinite S.X₃ 1 ⟶
tateProfinite S.X₁ 2`, `S.X₁ = R`, `S.X₃ = A`) of the presentation
`0 → R → F → A → 0`, restricted to the `p`-primary components of the discrete
torsion Tate groups, scaled by the connecting-rung sign `(-1)^{|i-1|+1}` (`i = 1`,
value `(-1)^{0+1} = -1`).

Source `D(R,2)(p) = ↥(primaryComponent (TateDisc S.X₁ 2) p) →ₜ+ QModZd` matches
the `thetaLeZeroPrimaryMap R … 0` codomain (target degree `2`); target
`D(A,1)(p) = ↥(primaryComponent (TateDisc S.X₃ 1) p) →ₜ+ QModZd` matches the
`thetaOnePrimaryMap A` codomain (target degree `1`).  Built as `compLeft QModZd φ`
of the continuous `p`-primary restriction `φ = primaryComponentMap (δ_A)`
(continuous since `TateDisc` is discrete).

The absorbed sign is the connecting-rung blueprint δ-move sign `(-1)^{|i-1|+1}`
(exactly as in `ladderMapG2Pos`/`ladderMapG2One` at `m = i-1`; `i = 1` here).
Analog of `ladderMapGrhoOnePrimaryDisc` (discrete regime), and of
`ladderMapG2Pos` at `i = 1`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 1 seam δ-rung lower connecting g₂; discrete)
-- blueprint.tex prop:profinite-cup-compat (v'-α) (connecting-rung sign (-1)^{|i-1|+1})
noncomputable def ladderMapG2OneDisc (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G) (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G))
    (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G)) (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (p : ℕ) :
    (↥(AddCommGroup.primaryComponent (TateDisc S.X₁ 2) p) →ₜ+ QModZd) →+
      (↥(AddCommGroup.primaryComponent (TateDisc S.X₃ 1) p) →ₜ+ QModZd) :=
  ((-1 : ℤ) ^ (((1 : ℤ) - 1).natAbs + 1)) •
    (ContinuousAddMonoidHom.compLeft QModZd
      (⟨primaryComponentMap (tateProfiniteδ S hS U₀ h₁ h₂ h₃ 1).hom.toAddMonoidHom p,
        continuous_of_discreteTopology⟩ :
          ↥(AddCommGroup.primaryComponent (TateDisc S.X₃ 1) p)
            →ₜ+ ↥(AddCommGroup.primaryComponent (TateDisc S.X₁ 2) p))).toAddMonoidHom

end TateCohomology
