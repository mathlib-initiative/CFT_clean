/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TateLESDeltaRungPosSquare

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimaryDeltaTransport

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimaryDeltaF2

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimaryDeltaSquareLHS


/-!
# The pos, `p`-primary δ-rung connecting square `sq₂` (`dual-5-2-2-3-3`)

Pos, `p`-primary analog of `ladderSquare2`
(`CFT/Duality/GeneralBijectivityLadder.lean`), the δ-rung of the `i ≥ 2`
five-lemma ladder — the square carrying the genuine analytic content.

## The `R`-corner degree-transport bridge

Unlike the `i ≤ 0` mirror `ladderSquare2` (where the connecting rung `ladderMapG2`
consumes the `R`-corner at the *same* degree that `ladderThetaR` produces it), the
pos lower connecting rung `ladderMapG2Pos` reads its `R`-corner at the **raised**
degree `3-i`, whereas the `R`-corner θ-vertical `ladderThetaRPos Vim1` (over the
degree-`i-1` bundle `Vim1`) produces it at degree `2-(i-1)`.  These two integers
are equal (`2-(i-1) = 3-i` by `ring`) but *not definitionally* equal (stuck `ℤ`
subtraction), so the profinite incarnation datum `Vim1.eTgtR`/`Vim1.hTgtπR` and the
θ-vertical value must be transported across the degree equality.  The three helpers
`eTgtRaised`/`hTgtRaised`/`dualRaised` perform this transport (the pos analog of the
`eqToHom`/`ladderThetaA_deltaDegreeBridge` casts of the `i ≤ 0` proof), by
generalizing the degree to a free variable and `subst`ing the equality.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- The degree-transport helpers `eTgtRaised`/`hTgtRaised`/`dualRaised` now live in the
-- shared base module `TateCohomology.GeneralBijectivityPosPrimaryDeltaTransport` (imported
-- above) so that both this square and its two transport bridges can consume them without
-- an import cycle.

omit [TotallyDisconnectedSpace G] in
/-- **Heterogeneous transport of `tateProfiniteδ` across an equality of short
complexes** (analog of the `tateProfiniteδ_congr` of the `f₂` bridge module): two
propositionally-equal short complexes with defeq objects have
heterogeneously-equal connecting maps; the `IsFixedBy` witnesses are
proof-irrelevant. -/
private lemma tateProfiniteδ_heq {S T : ShortComplex (Rep ℤ G)} (hST : S = T)
    (hS : S.ShortExact) (hT : T.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (h₁' : IsFixedBy T.X₁ (U₀ : Subgroup G)) (h₂' : IsFixedBy T.X₂ (U₀ : Subgroup G))
    (h₃' : IsFixedBy T.X₃ (U₀ : Subgroup G)) (n : ℤ) :
    HEq (tateProfiniteδ S hS U₀ h₁ h₂ h₃ n) (tateProfiniteδ T hT U₀ h₁' h₂' h₃' n) := by
  subst hST; rfl

/-- **Degree-`n` recast of the pos δ-rung engine** `thetaGeTwoDeltaLadderRung`
(`CFT/Duality/TateLESDeltaRungPosSquare.lean`) at `m = i-1`.  The engine produces
its clean identity `TA + (-1)^{|m|}•TR = 0` at the raised cohomology degree
`(i-1)+1`; this helper restates it at a generic degree `n` (with `hn : (i-1)+1 = n`),
so the two transport bridges — which read the natural degree `i` — can consume it.
The `subst hn` collapses the recast (`eqToHom hTAdeg` becomes the identity by proof
irrelevance) onto the engine's own degree.  Applied at `n := i` with `eAn := Vi.eTgtA`
it matches the bridge outputs exactly. -/
-- blueprint.tex dual:abstract (ii) Step 3 (degree recast of the pos δ-rung engine)
private theorem deltaLadderRungAtN
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁]
    [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂]
    [Module.Finite ℤ SA.X₃]
    (p : ℕ) (i : ℤ) (hi3 : 3 ≤ i)
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hX₃fin : Module.Finite ℤ SA.X₃.V)
    (hClc : IsLevelCompact C) (hDiv : LayerUniversalNormsDivisible C)
    (hLCd₁ : IsLevelCompact (groupCohomology.dualSC SA C).X₁)
    (hLCd₂ : IsLevelCompact (groupCohomology.dualSC SA C).X₂)
    (hLCd₃ : IsLevelCompact (groupCohomology.dualSC SA C).X₃)
    (hcfd : IsContinuousFixedMap hLCd₁ hLCd₂ (groupCohomology.dualSC SA C).f)
    (hcgd : IsContinuousFixedMap hLCd₂ hLCd₃ (groupCohomology.dualSC SA C).g)
    (hLCsurj : UNSurjHyp (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
        (groupCohomology.dualSC SA C).g)
    (U₀ : OpenNormalSubgroup G)
    (hFixR : IsFixedBy SA.X₁ (U₀ : Subgroup G)) (hFixF : IsFixedBy SA.X₂ (U₀ : Subgroup G))
    (hFixA : IsFixedBy SA.X₃ (U₀ : Subgroup G))
    (Vim1 : ThetaResolutionVerticalsPos C fmC hCd p (i - 1) (by omega) (by omega)
      SA.X₃ SA.X₂ SA.X₁)
    (u : ↥(AddCommGroup.primaryComponent (TateDisc (homRep SA.X₁ C) (i - 1)) p))
    (n : ℤ) (hn : (i - 1) + 1 = n) (hn2 : 2 ≤ n) (hjn : (2 : ℤ) - n ≤ 0)
    (eAn : Additive ↥(tateProfiniteProfiniteGrp SA.X₃ (2 - n) hjn)
        ≃+ ↥(tateProfinite SA.X₃ (2 - n)))
    (hTAn : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp SA.X₃ (2 - n) hjn)),
        (tateProfiniteπ SA.X₃ (2 - n) hjn U) (eAn (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram SA.X₃ (2 - n) hjn ⋙ forget₂ FiniteGrp ProfiniteGrp)
                U a)
    (wn : Additive ↥(tateProfiniteProfiniteGrp SA.X₃ (2 - n) hjn))
    (hTAdeg : tateProfinite (homRep SA.X₃ C) ((i - 1) + 1)
        = tateProfinite (homRep SA.X₃ C) n)
    (hδn : tateProfinite SA.X₁ ((2 - n) + 1) = tateProfinite SA.X₁ (2 - (i - 1))) :
    thetaGeTwoCts SA.X₃ C fmC hCd n hn2 hjn eAn hTAn
        ((TateDisc.equiv (homRep SA.X₃ C) n).symm
          ((eqToHom hTAdeg).hom
            ((tateProfiniteδPosDisc (groupCohomology.dualSC SA C) hSD
                hLCd₁.isDiscrete hLCd₂.isDiscrete hLCd₃.isDiscrete (i - 1) (by omega)).hom
              (TateDisc.equiv (homRep SA.X₁ C) (i - 1) u.val)))) wn
      + ((-1 : ℤ) ^ (i - 1).natAbs) •
          thetaGeTwoCts SA.X₁ C fmC hCd (i - 1) (by omega) (by omega)
            Vim1.eTgtR Vim1.hTgtπR u.val
            (Vim1.eTgtR.symm ((eqToHom hδn).hom
              ((tateProfiniteδ SA hSA U₀ hFixR hFixF hFixA (2 - n)).hom (eAn wn))))
      = 0 := by
  subst hn
  exact thetaGeTwoDeltaLadderRung SA hSA C fmC hCd hSD hX₁free hX₁fin hX₂free hX₂fin
    hX₃fin hClc hDiv hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj U₀ hFixR hFixF hFixA (i - 1)
    (by omega) hjn
    (by omega) eAn hTAn Vim1.eTgtR Vim1.hTgtπR
    (by rw [show ((i - 1) + 1) + (2 - ((i - 1) + 1)) = (2 : ℤ) from by ring])
    (by rw [show (i - 1) + (2 - (i - 1)) = (2 : ℤ) from by ring])
    hδn u.val wn

/-! ## Bundled raised-degree dual transport (`dual-5-2-2-4-2`)

The `i ≥ 3` FiveLemmaLadder assembly of `dual-5-2-2-4` reads the two left-hand
lower nodes `L₁ = D(F, 3-i)`, `L₂ = D(R, 3-i)` at the **raised** degree `3-i`,
while the degree-`(i-1)` θ-verticals `Vim1.ladderThetaFPos`/`ladderThetaRPos`
produce their values at the spelling `2-(i-1)`.  These integers are equal
(`2-(i-1) = 3-i`) but not definitionally so; the transport `dualRaised` (above)
fixes each element, but the ladder needs it as a **bundled `AddMonoidHom`** (and,
for bijectivity, an `≃+`) so that the composites `dualRaisedHom ∘ ladderThetaFPos`
and `dualRaisedHom ∘ ladderThetaRPos` are the `AddMonoidHom` verticals `θ₁`, `θ₂`.
-/

/-- **Bundled raised-degree dual transport as an `≃+`** (`dual-5-2-2-4-2`).  The
additive-equivalence incarnation of `dualRaised`: transports the whole
`ℚ/ℤ`-dual group `D(M, a)(p)` across the degree equality `a = b` to `D(M, b)(p)`
(read through the transported target incarnation `eTgtRaised`).  Being an `≃+`,
its underlying map is bijective for free (deliverable 2). -/
-- blueprint.tex dual:abstract (ii) Step 3 (raised-degree dual transport, L₁/L₂ node bridge)
noncomputable def dualRaisedEquiv (M : Rep ℤ G) [Module.Finite ℤ M] {a b : ℤ}
    (hab : a = b) (ha : a ≤ 0) (p : ℕ)
    (e : Additive ↥(tateProfiniteProfiniteGrp M a ha) ≃+ ↥(tateProfinite M a)) :
    (↥((abelianProfinitePSylow p ↥(tateProfinite M a)).comap e.toAddMonoidHom) →ₜ+ QModZd) ≃+
      (↥((abelianProfinitePSylow p ↥(tateProfinite M b)).comap
          (eTgtRaised M hab ha e).toAddMonoidHom) →ₜ+ QModZd) := by
  subst hab; exact AddEquiv.refl _

/-- **Bundled raised-degree dual transport as an `AddMonoidHom`**
(`dual-5-2-2-4-2`).  The `AddMonoidHom` incarnation of `dualRaised`, used as the
ladder verticals `θ₁ := dualRaisedHom … ∘ Vim1.ladderThetaFPos` and
`θ₂ := dualRaisedHom … ∘ Vim1.ladderThetaRPos` into the raised nodes `L₁`, `L₂`.
Definitionally the underlying map of `dualRaisedEquiv`; agrees with `dualRaised`
pointwise (`dualRaisedHom_apply`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (raised-degree dual transport hom, L₁/L₂ node bridge)
-- Transparent wrapper (`.toAddMonoidHom` of `dualRaisedEquiv`), tagged so consumers see through it.
@[implicit_reducible]
noncomputable def dualRaisedHom (M : Rep ℤ G) [Module.Finite ℤ M] {a b : ℤ}
    (hab : a = b) (ha : a ≤ 0) (p : ℕ)
    (e : Additive ↥(tateProfiniteProfiniteGrp M a ha) ≃+ ↥(tateProfinite M a)) :
    (↥((abelianProfinitePSylow p ↥(tateProfinite M a)).comap e.toAddMonoidHom) →ₜ+ QModZd) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite M b)).comap
          (eTgtRaised M hab ha e).toAddMonoidHom) →ₜ+ QModZd) :=
  (dualRaisedEquiv M hab ha p e).toAddMonoidHom

-- Declared seam: the two sides live over `eTgtRaised M rfl ha e` vs `e` (an `Eq.rec` cast; verdict
-- `dashboard/definitions/TateCohomology.eTgtRaised.json`).
set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] in
/-- `dualRaisedHom` agrees pointwise with the element-level transport `dualRaised`
(`dual-5-2-2-4-2`).  This lets the δ-square `ladderSquare2Pos` (stated with
`dualRaised`) supply `sq₂` for the assembly's `θ₂ = dualRaisedHom ∘ ladderThetaRPos`. -/
theorem dualRaisedHom_apply (M : Rep ℤ G) [Module.Finite ℤ M] {a b : ℤ}
    (hab : a = b) (ha : a ≤ 0) (p : ℕ)
    (e : Additive ↥(tateProfiniteProfiniteGrp M a ha) ≃+ ↥(tateProfinite M a))
    (φ : ↥((abelianProfinitePSylow p ↥(tateProfinite M a)).comap e.toAddMonoidHom) →ₜ+ QModZd) :
    dualRaisedHom M hab ha p e φ = dualRaised M hab ha p e φ := by
  subst hab; rw [dualRaisedHom, dualRaisedEquiv, dualRaised]; rfl

omit [TotallyDisconnectedSpace G] in
/-- `dualRaisedHom` is bijective (a transport across a degree equality)
(`dual-5-2-2-4-2`, deliverable 2).  Hence the ladder outer bijectivities `bij₁`,
`bij₂` at the raised `L₁`, `L₂` nodes reduce to the degree-`(i-1)` primary-corner
bijectivities of `Vim1.ladderThetaFPos`/`ladderThetaRPos` (`dual-5-2-2-4-1`),
since `θ₁ = dualRaisedHom ∘ ladderThetaFPos` and `θ₂ = dualRaisedHom ∘
ladderThetaRPos` and a composite of bijections is bijective. -/
theorem dualRaisedHom_bijective (M : Rep ℤ G) [Module.Finite ℤ M] {a b : ℤ}
    (hab : a = b) (ha : a ≤ 0) (p : ℕ)
    (e : Additive ↥(tateProfiniteProfiniteGrp M a ha) ≃+ ↥(tateProfinite M a)) :
    Function.Bijective (dualRaisedHom M hab ha p e) :=
  (dualRaisedEquiv M hab ha p e).bijective

namespace ThetaResolutionVerticalsPos

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ} {m : ℤ} {hi : 2 ≤ m} {hj : (2 - m : ℤ) ≤ 0}
  {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsPos C fmC hCd p m hi hj A F R)

/-- **Raised ρ-rung lower map `g₁`** (`dual-5-2-2-4-2`, deliverable 3).  The
`ρ`-dual `D(F, b)(p) → D(R, b)(p)` at the raised degree `b` (`= 2-m` propositionally,
typically `b = 3-i` with `m = i-1`), built from `V`'s degree-`(2-m)` incarnations
transported by `eTgtRaised`.  This is the `g₁` the FiveLemmaLadder assembly places
at the raised `L₁ → L₂` node; it is `V.ladderMapGrhoPos` read across the degree
equality. -/
-- blueprint.tex dual:abstract (ii) Step 3 (raised ρ-rung lower map g₁ on p-Sylow)
-- Transparent wrapper (`compLeft` of the known `pSylowComapCtsMap`), tagged so consumers see
-- through it at `.implicit`.
@[implicit_reducible]
noncomputable def ladderMapGrhoRaised {b : ℤ} (hab : (2 - m : ℤ) = b) :
    (↥((abelianProfinitePSylow p ↥(tateProfinite F b)).comap
        (eTgtRaised F hab hj V.eTgtF).toAddMonoidHom) →ₜ+ QModZd) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite R b)).comap
        (eTgtRaised R hab hj V.eTgtR).toAddMonoidHom) →ₜ+ QModZd) :=
  (ContinuousAddMonoidHom.compLeft QModZd
    (pSylowComapCtsMap V.ρ p b (hab ▸ hj)
      (eTgtRaised R hab hj V.eTgtR) (hTgtRaised R hab hj V.eTgtR V.hTgtπR)
      (eTgtRaised F hab hj V.eTgtF) (hTgtRaised F hab hj V.eTgtF V.hTgtπF))).toAddMonoidHom

-- Declared seam: the two sides live over `eTgtRaised M rfl ha e` vs `e` (an `Eq.rec` cast; verdict
-- `dashboard/definitions/TateCohomology.eTgtRaised.json`).
set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the raised dual transport against the ρ-rung**
(`dual-5-2-2-4-2`, deliverable 3): the raised ρ-dual `g₁` intertwines the raised
transports `dualRaisedHom_F` / `dualRaisedHom_R` with the degree-`(2-m)` ρ-rung
`V.ladderMapGrhoPos`, i.e. `g₁ ∘ dualRaisedHom_F = dualRaisedHom_R ∘
V.ladderMapGrhoPos`.  Consequently the raised functoriality square
`sq₁ : g₁ (θ₁ u) = θ₂ (f₁ u)` (with `θ₁ = dualRaisedHom_F ∘ ladderThetaFPos`,
`θ₂ = dualRaisedHom_R ∘ ladderThetaRPos`, `f₁ = ladderMapF4Pos … (i-1) =
ladderMapF1Pos`) reduces to `ladderSquareJPos V`.  A `subst`-transport identity. -/
-- blueprint.tex dual:abstract (ii) Step 3 (raised ρ-rung naturality; L₂ node bridge)
theorem ladderMapGrhoRaised_dualRaisedHom {b : ℤ} (hab : (2 - m : ℤ) = b)
    (φ : ↥((abelianProfinitePSylow p ↥(tateProfinite F (2 - m))).comap
        V.eTgtF.toAddMonoidHom) →ₜ+ QModZd) :
    V.ladderMapGrhoRaised hab (dualRaisedHom F hab hj p V.eTgtF φ)
      = dualRaisedHom R hab hj p V.eTgtR (V.ladderMapGrhoPos φ) := by
  subst hab; rw [dualRaisedHom, dualRaisedHom, dualRaisedEquiv, dualRaisedEquiv]; rfl

end ThetaResolutionVerticalsPos

/-- **Pos `p`-primary δ-rung connecting square `sq₂`** (`dual:abstract`(ii) Step 3;
`prop:profinite-cup-compat`(v'-α),(v'-β)).  For the free presentation
`SA : 0 → R → F → A → 0` (`SA.X₁ = R`, `SA.X₃ = A`) and its dual sequence packaged
abstractly as `dS : LevelCompactSES (Hom(A,C)) (Hom(F,C)) (Hom(R,C))`, the δ-rung
square commutes:

    `g₂ (θ₂ u) = θ₃ (f₂ u)`,

where `θ₂ = ladderThetaRPos Vim1` (degree `i-1`), `θ₃ = ladderThetaAPos Vi`
(degree `i`), `f₂ = ladderMapF2Pos dS … i` (the upper snake connecting map, recast
across `(i-1)+1 = i`), and `g₂ = ladderMapG2Pos …` (the lower connecting rung).  The
`R`-corner incarnation that `g₂` reads at degree `3-i` is `Vim1`'s incarnation at
`2-(i-1)`, transported across the degree equality by `eTgtRaised`/`hTgtRaised`, and
the θ-vertical value is transported by `dualRaised`.  Mirror of `ladderSquare2`
(the `i ≤ 0` branch).  Faithful to the blueprint (no hypothesis added/dropped/
weakened). -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (δ-rung sq₂)
-- blueprint.tex prop:profinite-cup-compat (v'-α),(v'-β)
theorem ladderSquare2Pos
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁]
    [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂]
    [Module.Finite ℤ SA.X₃]
    (p : ℕ) (i : ℤ) (hi3 : 3 ≤ i)
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hX₃fin : Module.Finite ℤ SA.X₃.V)
    (hClc : IsLevelCompact C) (hDiv : LayerUniversalNormsDivisible C)
    (hLCd₁ : IsLevelCompact (groupCohomology.dualSC SA C).X₁)
    (hLCd₂ : IsLevelCompact (groupCohomology.dualSC SA C).X₂)
    (hLCd₃ : IsLevelCompact (groupCohomology.dualSC SA C).X₃)
    (hcfd : IsContinuousFixedMap hLCd₁ hLCd₂ (groupCohomology.dualSC SA C).f)
    (hcgd : IsContinuousFixedMap hLCd₂ hLCd₃ (groupCohomology.dualSC SA C).g)
    (hLCsurj : UNSurjHyp (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
        (groupCohomology.dualSC SA C).g)
    (dS : LevelCompactSES (homRep SA.X₃ C) (homRep SA.X₂ C) (homRep SA.X₁ C))
    (hSEdS : (ShortComplex.mk dS.i dS.j dS.hij).ShortExact)
    (hdSi : dS.i = (groupCohomology.dualSC SA C).f) (hdSj : dS.j = (groupCohomology.dualSC SA C).g)
    (U₀ : OpenNormalSubgroup G)
    (Vi : ThetaResolutionVerticalsPos C fmC hCd p i (by omega) (by omega)
      SA.X₃ SA.X₂ SA.X₁)
    (Vim1 : ThetaResolutionVerticalsPos C fmC hCd p (i - 1) (by omega) (by omega)
      SA.X₃ SA.X₂ SA.X₁)
    (hFixR : IsFixedBy SA.X₁ (U₀ : Subgroup G)) (hFixF : IsFixedBy SA.X₂ (U₀ : Subgroup G))
    (hFixA : IsFixedBy SA.X₃ (U₀ : Subgroup G))
    -- The presentation packaged in the degree-`i` bundle `Vi` is the given free
    -- presentation `SA` itself; this compatibility identifies the `A`-side connecting
    -- map `ladderMapG2Pos` dualises (`tateProfiniteδ (mk Vi.ρ Vi.π …)`) with the engine's
    -- `tateProfiniteδ SA …`.  It is not a strengthening of the blueprint claim but the
    -- statement that `Vi` resolves `SA` (which the five-lemma assembly supplies by `rfl`).
    (hViSA : ShortComplex.mk Vi.ρ Vi.π Vi.hρπ = SA)
    (u : ↥(AddCommGroup.primaryComponent (TateDisc (homRep SA.X₁ C) (i - 1)) p)) :
    Vi.ladderMapG2Pos hi3 U₀ hFixR hFixF hFixA
        (eTgtRaised SA.X₁ (show (2 : ℤ) - (i - 1) = 3 - i by ring) (by omega) Vim1.eTgtR)
        (hTgtRaised SA.X₁ (show (2 : ℤ) - (i - 1) = 3 - i by ring) (by omega)
          Vim1.eTgtR Vim1.hTgtπR)
        (dualRaised SA.X₁ (show (2 : ℤ) - (i - 1) = 3 - i by ring) (by omega) p
          Vim1.eTgtR (Vim1.ladderThetaRPos u))
      = Vi.ladderThetaAPos (ladderMapF2Pos dS p hSEdS i u) := by
  -- Reduce to the pos δ-rung engine `thetaGeTwoDeltaLadderRung` (`m = i-1`) via the two
  -- transport-identification bridges (`dual-5-2-2-3-3-1` upper snake `f₂ = δ̂`,
  -- `dual-5-2-2-3-3-2` lower connecting `g₂`-dual + sign = engine `TR` term) together with
  -- the degree recast of the engine (`deltaLadderRungAtN`).
  classical
  -- Extensionality in the `A`-corner target `p`-Sylow comap argument `w`.
  apply ContinuousAddMonoidHom.ext
  intro w
  -- Rewrite both connecting-rung compositions to their engine summands via the bridges.
  rw [ladderMapG2Pos_apply_eq_neg_engineTR SA C fmC hCd p i hi3 U₀ Vi Vim1
      hFixR hFixF hFixA u w,
    ladderThetaAPos_ladderMapF2Pos_apply SA C fmC hCd p i (by omega : (2:ℤ) ≤ i) hSD dS hSEdS
      hdSi hdSj hLCd₁ hLCd₂ hLCd₃ Vi u w]
  -- Identify the LHS bridge's presentation δ (`mk Vi.ρ Vi.π …`) with `SA`'s δ.
  have hδeq : tateProfiniteδ (ShortComplex.mk Vi.ρ Vi.π Vi.hρπ) Vi.hSE
        U₀ hFixR hFixF hFixA (2 - i)
      = tateProfiniteδ SA hSA U₀ hFixR hFixF hFixA (2 - i) :=
    eq_of_heq (tateProfiniteδ_heq hViSA Vi.hSE hSA U₀ hFixR hFixF hFixA
      hFixR hFixF hFixA (2 - i))
  rw [hδeq]
  -- Close with the degree-recast engine identity `TA + (-1)^{|i-1|}•TR = 0`
  -- (fed at `n := i`, `eAn := Vi.eTgtA`, `wn := ↑w`).
  exact neg_eq_of_add_eq_zero_left
    (deltaLadderRungAtN SA hSA C fmC hCd p i hi3 hSD hX₁free hX₁fin hX₂free hX₂fin
      hX₃fin hClc hDiv hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj U₀ hFixR hFixF hFixA Vim1 u i (by ring)
      (by omega) (by omega) Vi.eTgtA Vi.hTgtπA w.val
      (by rw [show (i - 1) + 1 = i from by ring])
      (by rw [show (2 - i) + 1 = 2 - (i - 1) from by ring]))

end TateCohomology
