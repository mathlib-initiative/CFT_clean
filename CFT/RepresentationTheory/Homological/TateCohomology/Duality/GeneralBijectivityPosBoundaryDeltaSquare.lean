/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosBoundary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimaryDeltaF2

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.SeamZeroDeltaLadderRung


/-!
# The `i = 2` boundary δ-rung connecting square `sq₂` (`dual-5-2-2-5-3-2`)

Task `dual-5-2-2-5-3-2` — the connecting (δ-rung) square (`FiveLemmaLadder.sq₂`) of
the `i = 2` boundary five-lemma ladder (`dual-5-2-2-5-3`).

This is the `pos`, `p`-primary analog of `ladderSquare2Pos`
(`CFT/Duality/GeneralBijectivityPosPrimaryDeltaSquare.lean`, `dual-5-2-2-3-3`),
specialized to the `i = 2` boundary.  Because the connecting corner is now the
**discrete degree-`1`** group `D(R,1)(p)` on the source side and the profinite
degree-`0` comap dual `D(A,0)(p)` on the target side (not the raised `≤ 0` corner of
the `i ≥ 3` ladder), the δ-square uses the **degree-`0 → 1` discrete seam δ
compatibility** (`seamZeroDeltaLadderRung`, `dual-5-2-2-5-3-2-2`), NOT
`ladderSquare2Pos`.

## Deliverable

`ladderSquare2Boundary`: for the presentation `S : 0 → R → F → A → 0`
(`S.X₁ = R`, `S.X₃ = A`) and its dual sequence packaged as
`dS : LevelCompactSES (Hom(A,C)) (Hom(F,C)) (Hom(R,C))`,

    ladderMapG2Boundary S hS U₀ h₁ h₂ h₃ p hp Vi.eTgtA Vi.hTgtπA
        (thetaOnePrimaryMap S.X₁ C fmC hCd p x)
      = Vi.ladderThetaAPos (ladderMapF2Pos dS p hSEdS 2 x),

where `θ₂ = thetaOnePrimaryMap R` (degree `1`), `θ₃ = Vi.ladderThetaAPos` (the
degree-`2` bundle `Vi`), `f₂ = ladderMapF2Pos dS p hSEdS 2` is the upper connecting
map `Θ¹(R̃)(p) → Θ²(Ã)(p)`, and `g₂ = ladderMapG2Boundary` is the boundary lower
connecting rung (`dual-5-2-2-5-1`).  Threading `eTgtA = Vi.eTgtA`,
`hTgtπA = Vi.hTgtπA` makes `g₂`'s codomain equal `Vi.ladderThetaAPos`'s codomain
(`(2:ℤ) - 2` is defeq `0`).

## Engine

Assembly (like `ladderSquare2Pos`) of three landed pieces after
`ContinuousAddMonoidHom.ext; intro w`:

* the LHS unfolds definitionally via `ladderMapG2Boundary_apply_apply` (boundary
  δ-move sign `(-1)^{|2-1|+1} = +1`) and `thetaOnePrimaryMap_apply_apply` to the
  `TR` summand `thetaOneCts R … ↑x ↑(seamZeroPSylowComapCtsMap … w)`;
* the RHS unfolds via `ladderThetaAPos_ladderMapF2Pos_apply` (the `i = 2` case of
  the pos RHS bridge, `dual-5-2-2-5-3-2-1`) to the `TA` summand
  `thetaGeTwoCts A … 2 … (δ̂ x) w`;
* the coupled seam δ-rung engine `seamZeroDeltaLadderRung`
  (`dual-5-2-2-5-3-2-2`) supplies `TA + (-1)^{|1|}·TR = 0`, i.e. `TA = TR`, closing
  `TR = TA`.  Its content is the divisible cup–δ compatibilities
  `ContinuousCohomology.Compat.profiniteCup_compat_evalDelta_divisiblePos` (`(v'-β)`)
  and `…_divisible_neg` (`(v'-α)`) specialized to the `0 → 1` seam.

Both this square and the seam engine `seamZeroDeltaLadderRung` are **UD-free**
(`dual-5-2-2-5-3-2-udfree`): they consume the DUAL-side level-compact bundle
`hLCd₁/hLCd₂/hLCd₃ / hcfd / hcgd / hLCsurj` (via the UD-free pos bridge
`deltaRung_bridge_cup_identityPos`) and carry no un-instantiable global dual
trivializing subgroup `UD`/`hD` and no blanket `hExt` — exactly the data the
`dual-5-2-2-5-4` caller has to hand.

Faithful to `blueprint.tex` `dual:abstract`(ii) Step 3 /
`prop:profinite-cup-compat-divisible-pos`(v'-β).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Generic scalar cleanup: a `ℤ`-scalar equal to `1` acts trivially.  Stated on an
opaque `AddCommGroup` so that the assembly can consume it without the `(2:ℤ) - 2 = 0`
degree cast surfacing under `rw`'s `instances`-transparency motive check. -/
private lemma smul_one_of_eq {M : Type*} [AddCommGroup M] {c : ℤ} (hc : c = 1)
    (q : M) : c • q = q := by subst hc; exact one_zsmul q

/-- Generic solve of the coupled ladder identity `a + (-1)^{|1|}·b = 0` for `b = a`.
Stated on an opaque `AddCommGroup` so the seam engine's `b`-summand (which carries the
`(2:ℤ) - 2 = 0` degree cast) never surfaces under `rw`'s motive check. -/
private lemma eq_of_coupled_neg {M : Type*} [AddCommGroup M] {a b : M}
    (h : a + ((-1 : ℤ) ^ (1 : ℤ).natAbs) • b = 0) : b = a := by
  rw [show ((-1 : ℤ) ^ (1 : ℤ).natAbs) = -1 from by norm_num, neg_one_zsmul] at h
  exact (add_neg_eq_zero.mp h).symm

/-- **`i = 2` boundary `p`-primary δ-rung connecting square `sq₂`**
(`dual:abstract`(ii) Step 3; `prop:profinite-cup-compat-divisible-pos`(v'-β);
`dual-5-2-2-5-3-2`).  For the free presentation `S : 0 → R → F → A → 0`
(`S.X₁ = R`, `S.X₃ = A`) and its dual sequence packaged abstractly as
`dS : LevelCompactSES (Hom(A,C)) (Hom(F,C)) (Hom(R,C))`, the boundary δ-rung square
commutes:

    `g₂ (θ₂ x) = θ₃ (f₂ x)`,

where `θ₂ = thetaOnePrimaryMap R` (discrete degree `1`),
`θ₃ = Vi.ladderThetaAPos` (degree `2`), `f₂ = ladderMapF2Pos dS p hSEdS 2` (the
upper snake connecting map `Θ¹(R̃)(p) → Θ²(Ã)(p)`), and `g₂ = ladderMapG2Boundary`
(the boundary lower connecting rung, `dual-5-2-2-5-1`, carrying the δ-move sign
`(-1)^{|2-1|+1} = +1`).  Threading `eTgtA = Vi.eTgtA`, `hTgtπA = Vi.hTgtπA` aligns
`g₂`'s codomain with `Vi.ladderThetaAPos`'s codomain (`(2:ℤ) - 2` is defeq `0`).

Unlike the `i ≥ 3` `ladderSquare2Pos`, the connecting corner here is the discrete
degree-`1` corner (source) and the profinite degree-`0` comap dual (target), so the
δ-move uses the degree-`0 → 1` discrete seam engine `seamZeroDeltaLadderRung`
(`dual-5-2-2-5-3-2-2`), NOT the `≤ 0`/`≤ 0` regime of `ladderSquare2Pos`.  Faithful
to the blueprint (no hypothesis added/dropped/weakened). -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (i = 2 boundary δ-rung sq₂)
-- blueprint.tex prop:profinite-cup-compat-divisible-pos (v'-β) (seam boundary)
theorem ladderSquare2Boundary
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ S.X₁] [Module.Free ℤ S.X₁]
    [Module.Finite ℤ S.X₂] [Module.Free ℤ S.X₂]
    [Module.Finite ℤ S.X₃]
    (p : ℕ) (hp : p.Prime)
    (hSD : (groupCohomology.dualSC S C).ShortExact)
    (hX₁free : Module.Free ℤ S.X₁.V) (hX₁fin : Module.Finite ℤ S.X₁.V)
    (hX₂free : Module.Free ℤ S.X₂.V) (hX₂fin : Module.Finite ℤ S.X₂.V)
    (hX₃fin : Module.Finite ℤ S.X₃.V)
    (hClc : IsLevelCompact C) (hDiv : LayerUniversalNormsDivisible C)
    (hLCd₁ : IsLevelCompact (groupCohomology.dualSC S C).X₁)
    (hLCd₂ : IsLevelCompact (groupCohomology.dualSC S C).X₂)
    (hLCd₃ : IsLevelCompact (groupCohomology.dualSC S C).X₃)
    (hcfd : IsContinuousFixedMap hLCd₁ hLCd₂ (groupCohomology.dualSC S C).f)
    (hcgd : IsContinuousFixedMap hLCd₂ hLCd₃ (groupCohomology.dualSC S C).g)
    (hLCsurj : UNSurjHyp (groupCohomology.dualSC S C).X₂ (groupCohomology.dualSC S C).X₃
      (groupCohomology.dualSC S C).g)
    (dS : LevelCompactSES (homRep S.X₃ C) (homRep S.X₂ C) (homRep S.X₁ C))
    (hSEdS : (ShortComplex.mk dS.i dS.j dS.hij).ShortExact)
    (hdSi : dS.i = (groupCohomology.dualSC S C).f) (hdSj : dS.j = (groupCohomology.dualSC S C).g)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (Vi : ThetaResolutionVerticalsPos C fmC hCd p 2 (by omega) (by omega)
      S.X₃ S.X₂ S.X₁)
    (x : ↥(AddCommGroup.primaryComponent (TateDisc (homRep S.X₁ C) 1) p)) :
    ladderMapG2Boundary S hS U₀ h₁ h₂ h₃ p hp Vi.eTgtA Vi.hTgtπA
        (thetaOnePrimaryMap S.X₁ C fmC hCd p x)
      = Vi.ladderThetaAPos (ladderMapF2Pos dS p hSEdS 2 x) := by
  classical
  -- Extensionality in the `A`-corner target `p`-Sylow comap argument `w`.
  refine ContinuousAddMonoidHom.ext (fun w => ?_)
  -- The three landed pieces, instantiated in term mode (default transparency, so the
  -- `(2:ℤ) - 2 = 0` cast of `Vi.eTgtA` fed into the degree-`0` boundary maps is fine).
  -- Because that cast makes `g₂`'s subterm ill-typed at `instances` transparency, the
  -- whole assembly avoids `rw` on the goal and combines the pieces purely as a `calc`
  -- of term-mode equalities (see `smul_one_of_eq`/`eq_of_coupled_neg`).
  --
  -- LHS apply lemma: `g₂` with boundary sign `(-1)^{|2-1|+1} = +1`.
  have e1 := ladderMapG2Boundary_apply_apply S hS U₀ h₁ h₂ h₃ p hp Vi.eTgtA Vi.hTgtπA
    (thetaOnePrimaryMap S.X₁ C fmC hCd p x) w
  -- `θ₂ = thetaOnePrimaryMap R` value = `thetaOneCts R …` (the `TR` summand).
  have e3 := thetaOnePrimaryMap_apply_apply S.X₁ C fmC hCd p x
    (seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp Vi.eTgtA Vi.hTgtπA w)
  -- RHS bridge: `θ₃ ∘ f₂` = the `TA` summand (`dual-5-2-2-5-3-2-1`, `i = 2` case).
  have hRHS := ladderThetaAPos_ladderMapF2Pos_apply S C fmC hCd p 2 (by omega) hSD dS
    hSEdS hdSi hdSj hLCd₁ hLCd₂ hLCd₃ Vi x w
  -- Coupled seam δ-rung engine `TA + (-1)^{|1|}·TR = 0` (`dual-5-2-2-5-3-2-2`).
  have hEng := seamZeroDeltaLadderRung S hS C fmC hCd hSD hX₁free hX₁fin hX₂free hX₂fin
    hX₃fin hClc hDiv hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj U₀ h₁ h₂ h₃ p hp
    Vi.eTgtA Vi.hTgtπA x w
  -- `LHS(w) = (+1)·θ₂(x)(seam w) = TR = TA = RHS(w)`.
  calc (ladderMapG2Boundary S hS U₀ h₁ h₂ h₃ p hp Vi.eTgtA Vi.hTgtπA
            (thetaOnePrimaryMap S.X₁ C fmC hCd p x)) w
      = ((-1 : ℤ) ^ (((2 : ℤ) - 1).natAbs + 1)) •
          (thetaOnePrimaryMap S.X₁ C fmC hCd p x)
            (seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp Vi.eTgtA Vi.hTgtπA w) := e1
    _ = thetaOneCts S.X₁ C fmC hCd (↑x)
          (↑(seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp Vi.eTgtA Vi.hTgtπA w)) :=
        (smul_one_of_eq (by norm_num) _).trans e3
    _ = (Vi.ladderThetaAPos (ladderMapF2Pos dS p hSEdS 2 x)) w :=
        (eq_of_coupled_neg hEng).trans hRHS.symm

end TateCohomology
