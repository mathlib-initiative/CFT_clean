/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TateLESDeltaRungOneSquare

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOnePrimaryLowerRow

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOnePrimaryRows

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentOneIso

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentPackaging


/-!
# The `i = 1` seam, `p`-primary δ-rung connecting square `sq₂` (`dual-5-3-1-1-3-3`)

Seam (`i = 1`), `p`-primary analog of `ladderSquare2`
(`CFT/Duality/GeneralBijectivityLadder.lean`) and the pos δ-rung square
`ladderSquare2Pos` (`CFT/Duality/GeneralBijectivityPosPrimaryDeltaSquare.lean`,
`dual-5-2-2-3-3`): the connecting rung carrying the genuine analytic content, for
the `i = 1` five-lemma ladder of `thetaOnePrimaryMap`.

For the free presentation `SA : 0 → R → F → A → 0` (`SA.X₁ = R`, `SA.X₃ = A`) and
its dual SES packaged as `dS : LevelCompactSES (homRep A C) (homRep F C) (homRep
R C)`, the load-bearing seam δ-rung square commutes:

    `g₂ (θ₂ u) = θ₃ (f₂ u)`,

where

* `θ₂ = thetaLeZeroPrimaryMap SA.X₁ C … 0` — the degree-`0` (profinite `p`-Sylow
  source) `R`-corner vertical into the discrete `Ĥ²(G,R)(p)` target;
* `θ₃ = thetaOnePrimaryMap SA.X₃ C` — the degree-`1` (both-discrete) `A`-corner
  vertical;
* `f₂ = ladderMapF2One dS p hSEdS eSrc` — the upper seam connecting map crossing
  `Ĥ⁰ → Ĥ¹` (profinite degree-`0` `p`-Sylow comap source into discrete degree-`1`
  `primaryComponent`);
* `g₂ = ladderMapG2OneDisc SA hSA UA …` — the lower connecting rung, the discrete
  `ℚ/ℤ`-dual `D(R,2)(p) → D(A,1)(p)` of the `A`-side connecting map
  `δ_A : Ĥ¹(G,A) → Ĥ²(G,R)` scaled by the connecting-rung sign `(-1)^{|i-1|+1}`
  (`i = 1`).

## Why this is not `ladderSquare2Pos` at `i = 1`

The seam lower row is **all discrete** (module degrees `1,2`: `D(A,1)`, `D(R,2)`
flank the rung), so — unlike the pos square, whose degree spelling `2-(i-1) ≠ 3-i`
forced the `dualRaised`/`eTgtRaised` degree transport — no degree transport is
needed here: `2-0 = 2` on the nose, so `θ₂`'s codomain `D(R,2)(p)` is `g₂`'s
source exactly.  Only the **upper** connecting map `f₂` crosses the seam, from a
profinite degree-`0` `p`-Sylow source (hence the profinite incarnation `eSrc`).

## Proof route (mirror `ladderSquare2Pos`)

The square reduces, by `ContinuousAddMonoidHom.ext` in the target `A`-class `w`,
to the landed seam δ-rung engine `thetaOneDeltaLadderRung`
(`CFT/Duality/TateLESDeltaRungOneSquare.lean`), whose clean identity is
`TA + (-1)^{|0|}•TR = 0`, via two transport-identification bridges:

* the **RHS bridge** `ladderThetaOne_ladderMapF2One_apply` (`dual-5-3-1-1-3-3-1`):
  identifies `θ₃ (f₂ u) w` with the engine's `TA` character
  (`thetaOneCts` on `δ̂ = tateProfiniteδ (groupCohomology.dualSC SA C) … 0`), the seam upper
  connecting map `f₂ = δ̂` identification; and
* the **LHS bridge** `ladderMapG2OneDisc_apply_eq_neg_engineTR`
  (`dual-5-3-1-1-3-3-2`): identifies `g₂ (θ₂ u) w` with `−((-1)^{|0|}•TR)`, the
  engine's `TR` character, peeling the absorbed connecting-rung sign
  `(-1)^{|i-1|+1} = -(-1)^{|i-1|}` (all-discrete regime, so no `dualRaised` core).

The glue then closes with `neg_eq_of_add_eq_zero_left` on the engine identity.

## Boundary-square continuity remarks (`dual:abstract`(ii))

The two boundary-square continuity remarks of `dual:abstract`(ii) are the analytic
inputs already threaded into `sq₂`, recorded here for provenance (no extra content):

* the seam boundary `Ĥ⁰(G,Hom(R,C))(p) → Ĥ¹(G,Hom(A,C))(p)` uses the surjectivity
  of `H⁰(G,Hom(R,C)) → Ĥ⁰(G,Hom(R,C))` (`Hom(R,C)` level-compact,
  `cf:universal-norms`), packaged by `hlc` via the profinite incarnation
  `eSrc = homRepProfiniteGrp` of the degree-`0` source;
* the square through `Ĥ⁰(G,A)(p) ≅ H⁰(G,A) ⊗ ℤ_p` (`profinite-cohom:topology`)
  uses the degree-`0` Tate topology, packaged by `eSrc` / `tateHomRepPSylow … 0`.

## Faithfulness

Every hypothesis is exactly the union of the hypotheses of the seam engine
`thetaOneDeltaLadderRung` and of the seam upper connecting map `ladderMapF2One`
(`[Fact p.Prime]`, `dS`, `hSEdS`, `hdSi`, `hdSj`).  No hypothesis is weakened,
dropped, or added.  Faithful to `blueprint.tex` `dual:abstract`(ii) Step 3 (seam
δ-rung `sq₂` + boundary remarks; `prop:profinite-cup-compat`(v'-α),(v'-β)).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology Representation

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Transport of `tateProfiniteδ` across an equality of short complexes.**  Two
propositionally-equal short complexes (with defeq objects, so the source and target
Tate groups agree) have heterogeneously-equal connecting maps; the `IsFixedBy`
witnesses are proof-irrelevant.  (Local copy of the pos-bridge helper, which is
`private` in `GeneralBijectivityPosPrimaryDeltaF2.lean`.) -/
-- blueprint.tex cf:tate-les-lc (ii) (δ transport along a ShortComplex equality)
private lemma tateProfiniteδ_congr' {S T : ShortComplex (Rep ℤ G)} (hST : S = T)
    (hS : S.ShortExact) (hT : T.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (h₁' : IsFixedBy T.X₁ (U₀ : Subgroup G)) (h₂' : IsFixedBy T.X₂ (U₀ : Subgroup G))
    (h₃' : IsFixedBy T.X₃ (U₀ : Subgroup G)) (n : ℤ) :
    HEq (tateProfiniteδ S hS U₀ h₁ h₂ h₃ n) (tateProfiniteδ T hT U₀ h₁' h₂' h₃' n) := by
  subst hST; rfl

section

-- Long proof (42 lines, a third comments): necessary — peel the layer-colimit boundary to the
-- common layer `W = U₀ ⊓ U`, refine the concrete class to `W`, match through the finite-layer key
-- identity; each step is a cited lemma (`tateProfiniteδSeam_peel`,
-- `layerInfl_seamLayerClass_refine`, `seamLayerClass_eq_layerTateConnecting`), the rest is layer
-- bookkeeping (`W ≤ U₀`, `W ≤ U`). Nothing further to extract; the strategy is direct.
omit [TotallyDisconnectedSpace G] in
/-- **Per-representative seam-layer value of the layer-colimit seam boundary**
(the residual finite-layer content of `tateδUnbounded_zero_eq_tateProfiniteδ`).
The layer-colimit integral seam connecting map `tateProfiniteδSeam`, evaluated on
the concrete compact rep-layer projection `seamCompactProjGen S.j U a`
(`= q₀(j a)`), equals the inflation of the finite-layer seam class
`seamCompactRho` — exactly the value the concrete `seamGlobal`-descent boundary
`tateδ0Gen` takes there (`tateδ0Gen_seamCompactProj`).  This is the genuine
finite-layer reconciliation of the two degree-`0` seam presentations: it matches
the layer-colimit `tateProfiniteπ … 0 ≫ tateδ_W 0 ≫ (Ĥ¹ ≅ H¹) ≫ colimit.ι …`
(peelable to any finer layer via `tateProfiniteδSeam_peel`) against the concrete
inflated seam cocycle `σ ↦ σ•m − m` at the common finite layer `U`. -/
-- blueprint.tex cf:tate-les-lc (ii) (layer-colimit seam boundary = concrete infl seam class)
-- blueprint.tex profinite-cohom:tate-les (integral δ, seam i = 0)
theorem tateProfiniteδSeam_seamCompactProj
    {A' A A'' : Rep ℤ G} (S : LevelCompactSES A' A A'')
    (hSE : (ShortComplex.mk S.i S.j S.hij).ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy A' (U₀ : Subgroup G)) (h₂ : IsFixedBy A (U₀ : Subgroup G))
    (h₃ : IsFixedBy A'' (U₀ : Subgroup G))
    (U : OpenNormalSubgroup G) (a : seamCompactLayer S.j U) :
    (tateProfiniteδSeam (ShortComplex.mk S.i S.j S.hij) hSE U₀ h₁ h₂ h₃).hom
        (seamCompactProjGen S.j U a)
      = layerInfl A' U (seamCompactRho S.i S.j S.hexact S.hmono U a) := by
  -- Peel the layer-colimit seam boundary to the common finer layer `W = U₀ ⊓ U`,
  -- and refine the concrete inflated seam class to the same layer `W`.
  set W : OpenNormalSubgroup G := U₀ ⊓ U with hWdef
  have hWU₀ : (W : Subgroup G) ≤ (U₀ : Subgroup G) := fun x hx => (inf_le_left : W ≤ U₀) hx
  have hWU : W ≤ U := inf_le_right
  have hWUsub : (W : Subgroup G) ≤ (U : Subgroup G) := fun x hx => hWU hx
  -- `seamCompactVal a` is `W`-invariant (it is `U`-invariant and `W ≤ U`).
  have hmW : seamCompactVal a ∈ invariants (A.ρ.comp (W : Subgroup G).subtype) :=
    fun g => seamCompactVal_mem_invariants a ⟨g.1, hWUsub g.2⟩
  -- Key finite-layer identity: the finite-group Tate seam boundary `tateδ … 0`
  -- of the `W`-layer sequence reads off the concrete seam class on the `W`-layer
  -- projection of `seamCompactProjGen`.
  have hkey : seamLayerClass S.i S.j S.hexact S.hmono W (seamCompactVal a) hmW
        (seamCompactVal_fix a)
      = (TateCohomology.δ
            (layerShortExact (ShortComplex.mk S.i S.j S.hij) hSE U₀ h₁ h₂ h₃ W hWU₀) 0).hom
          ((tateProfiniteπ A'' 0 le_rfl W).hom (seamCompactProjGen S.j U a)) := by
    rw [seamLayerClass_eq_layerTateConnecting S.i S.j S.hij S.hexact S.hmono hSE U₀
        h₁ h₂ h₃ W hWU₀ (seamCompactVal a) hmW (seamCompactVal_fix a)
        (seamCompactInvariant S.j U a) (seamCompactInvariant_val a)]
    -- `layerTateConnecting` is by definition `tateδ … 0` (as an additive hom).
    change (TateCohomology.δ
          (layerShortExact (ShortComplex.mk S.i S.j S.hij) hSE U₀ h₁ h₂ h₃ W hWU₀) 0).hom
          (layerProjZero A'' W (tateZeroFromInvariants A'' (seamCompactInvariant S.j U a)))
        = (TateCohomology.δ
            (layerShortExact (ShortComplex.mk S.i S.j S.hij) hSE U₀ h₁ h₂ h₃ W hWU₀) 0).hom
          ((tateProfiniteπ A'' 0 le_rfl W).hom (seamCompactProjGen S.j U a))
    congr 1
    -- Both layer projections equal `tateH0ToTateZero (H0Iso.inv (layerInvariant …))`.
    rw [layerProjZero_tateZeroFromInvariants A'' W (seamCompactInvariant S.j U a),
      ← layerProjZero_apply, seamCompactProjGen_apply,
      layerProjZero_tateZeroFromInvariantsGen A'' W (seamCompactInvariant S.j U a)]
  -- Assemble: peel the LHS, refine the RHS, and match through `hkey`.
  rw [ContinuousCohomology.tateProfiniteδSeam_peel (ShortComplex.mk S.i S.j S.hij) hSE U₀
      h₁ h₂ h₃ W hWU₀, seamCompactRho_apply,
    layerInfl_seamLayerClass_refine S.i S.j S.hexact S.hmono hWU (seamCompactVal a)
      (seamCompactVal_mem_invariants a) hmW (seamCompactVal_fix a),
    hkey, layerInfl]
  -- BUMP (Mathlib v4.36): the `simp only` now closes the goal; the former explicit `rfl` is
  -- redundant.
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]

end

/-- **The seam (`n = 0`) unbounded connecting map is the level-compact Tate LES
connecting map.**  Seam analog of `tateδUnbounded_pos_eq_tateProfiniteδ`
(`GeneralBijectivityPosPrimaryDeltaF2.lean`): for the seam degree `0`, the
abstractly-packaged unbounded connecting map `tateδUnbounded` of a level-compact
SES bundle `S` agrees with the integral profinite Tate LES connecting map
`tateProfiniteδ` on the short complex `ShortComplex.mk S.i S.j S.hij`.  Both are the
same seam colimit connecting homomorphism presented differently: the seam branch of
`tateδUnbounded` is `tateδ0Gen` (the concrete `seamGlobal`-descent presentation),
while `tateProfiniteδ … 0` reduces (`tateProfiniteδ_seam`) to the layer-colimit
presentation `tateProfiniteδSeam`.  Their reconciliation reduces, on the surjective
compact rep-layer projections `seamCompactProjGen`, to the finite-layer bridge
`tateProfiniteδSeam_seamCompactProj` (the seam counterpart of the pos
`tateProfiniteδPosDisc_eq_δPos` foundational bridge). -/
-- blueprint.tex cf:tate-les-lc (ii) (seam connecting map = level-compact δ)
theorem tateδUnbounded_zero_eq_tateProfiniteδ
    {A' A A'' : Rep ℤ G} (S : LevelCompactSES A' A A'')
    (hSE : (ShortComplex.mk S.i S.j S.hij).ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy A' (U₀ : Subgroup G)) (h₂ : IsFixedBy A (U₀ : Subgroup G))
    (h₃ : IsFixedBy A'' (U₀ : Subgroup G)) :
    tateδUnbounded S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA'' S.hi S.hj S.hUN hSE 0
      = tateProfiniteδ (ShortComplex.mk S.i S.j S.hij) hSE U₀ h₁ h₂ h₃ 0 := by
  -- RHS reduces to the layer-colimit seam `tateProfiniteδSeam`; the LHS seam branch
  -- of `tateδUnbounded` at `0` is `tateδ0Gen` recast by the trivial `eqToHom`s.
  rw [tateProfiniteδ_seam, tateδUnbounded, dite_eq_right (by norm_num : ¬ (0 : ℤ) ≤ -1),
    dite_eq_left rfl]
  -- Both morphisms agree on every element: the compact rep-layer projections
  -- `seamCompactProjGen` are onto `Θ⁰(G,A'')` (`exists_seamCompactProjGen_eq`), and
  -- there `tateδ0Gen` reads off `layerInfl … (seamCompactRho …)`
  -- (`tateδ0Gen_seamCompactProj`), matched by the finite-layer bridge
  -- `tateProfiniteδSeam_seamCompactProj`.
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨U, a, rfl⟩ := exists_seamCompactProjGen_eq S.i S.j S.hij S.hA hSE S.hA'' x
  -- BUMP (A.1): the two seam-reindex `eqToHom`s (`0 = 0`, `0 + 1 = 1`) are identities on
  -- the nose; `simp only [eqToHom_refl, Category.id_comp]` now turns the trailing one into
  -- `𝟙 (tateProfinite A' 1)` at the mismatched degree `0 + 1`, so `comp_eqToHom_iff` no
  -- longer matches.  Collapse them by `change` instead (`eqToHom_refl`/`hom_comp` are `rfl`).
  change (tateδ0Gen S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA'' S.hi S.hj S.hUN hSE).hom
      (seamCompactProjGen S.j U a) = _
  rw [tateδ0Gen_seamCompactProj S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
        S.hi S.hj S.hUN hSE U a]
  rw [tateProfiniteδSeam_seamCompactProj S hSE U₀ h₁ h₂ h₃ U a]

/-- **RHS bridge of the seam δ-rung square** (`dual-5-3-1-1-3-3-1`).

The value of the degree-`1` `A`-corner vertical `θ₃ = thetaOnePrimaryMap SA.X₃ C`
on the seam upper connecting map `f₂ = ladderMapF2One dS …` applied to a
degree-`0` `p`-Sylow class `u`, evaluated at a target `A`-class `w`, equals the
seam δ-rung engine's `TA` character: `thetaOneCts` on the integral seam boundary
`δ̂ = tateProfiniteδ (groupCohomology.dualSC SA C) … 0`.  This is the seam `f₂ = δ̂`
identification — the analog of the pos `ladderThetaAPos_ladderMapF2Pos_apply`, but
the connecting map is the SEAM branch `tateδUnbounded … 0`, not the positive
branch.  The `dS ↔ groupCohomology.dualSC SA C` reconciliation (`hdSi`, `hdSj`) is discharged
inside this bridge. -/
-- blueprint.tex dual:abstract (ii) Step 3 (seam RHS bridge; f₂ = δ̂ identification)
-- blueprint.tex prop:profinite-cup-compat (v'-β)
theorem ladderThetaOne_ladderMapF2One_apply
    (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ SA.X₁] [Module.Finite ℤ SA.X₃]
    (p : ℕ) [Fact p.Prime]
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    (UD : OpenNormalSubgroup G)
    (hD₁ : IsFixedBy (groupCohomology.dualSC SA C).X₁ (UD : Subgroup G))
    (hD₂ : IsFixedBy (groupCohomology.dualSC SA C).X₂ (UD : Subgroup G))
    (hD₃ : IsFixedBy (groupCohomology.dualSC SA C).X₃ (UD : Subgroup G))
    (hlc : ClassFieldTheory.IsLevelCompact (homRep SA.X₁ C))
    (eSrc : Additive ↥(homRepProfiniteGrp SA.X₁ C hlc 0 (by omega))
        ≃+ ↥(tateProfinite (homRep SA.X₁ C) 0))
    (dS : LevelCompactSES (homRep SA.X₃ C) (homRep SA.X₂ C) (homRep SA.X₁ C))
    (hSEdS : (ShortComplex.mk dS.i dS.j dS.hij).ShortExact)
    (hdSi : dS.i = (groupCohomology.dualSC SA C).f) (hdSj : dS.j = (groupCohomology.dualSC SA C).g)
    (u : ↥((abelianProfinitePSylow p ↥(tateProfinite (homRep SA.X₁ C) 0)).comap
        eSrc.toAddMonoidHom))
    (w : ↥(AddCommGroup.primaryComponent (TateDisc SA.X₃ 1) p)) :
    thetaOnePrimaryMap SA.X₃ C fmC hCd p (ladderMapF2One dS p hSEdS eSrc u) w
      = thetaOneCts SA.X₃ C fmC hCd
          ((TateDisc.equiv (homRep SA.X₃ C) 1).symm
            ((tateProfiniteδ (groupCohomology.dualSC SA C) hSD UD hD₁ hD₂ hD₃ 0).hom
              (eSrc ↑u))) ↑w := by
  -- Coercion of `ladderMapF2One`: the underlying element is the seam unbounded
  -- connecting map (recast along `0 + 1 = 1`) applied to `eSrc ↑u`.
  have hcoe : (↑(ladderMapF2One dS p hSEdS eSrc u) : tateProfinite (homRep SA.X₃ C) 1)
      = (tateδUnbounded dS.i dS.j dS.hij dS.hexact dS.hmono dS.hA' dS.hA dS.hA''
            dS.hi dS.hj dS.hUN hSEdS 0 ≫ eqToHom (by norm_num)).hom (eSrc (↑u : _)) := by
    simp only [ladderMapF2One, AddMonoidHom.codRestrict_apply, AddMonoidHom.coe_comp,
      Function.comp_apply, AddSubgroup.coe_subtype, AddEquiv.coe_toAddMonoidHom,
      LinearMap.toAddMonoidHom_coe]
  -- The abstract bundle's short complex is the concrete internal-Hom dual SES.
  have hΔeq : ShortComplex.mk dS.i dS.j dS.hij = groupCohomology.dualSC SA C := by
    cases dS with
    | mk i j hij => simp only at hdSi hdSj; subst hdSi hdSj; rfl
  -- `f₂ = δ̂`: the seam unbounded connecting map is the level-compact Tate LES
  -- connecting map `tateProfiniteδ (dualSC) … 0`.  Reconcile via the seam
  -- foundational bridge and transport `dS ↝ groupCohomology.dualSC SA C` across `hΔeq`.
  have hbridge : tateδUnbounded dS.i dS.j dS.hij dS.hexact dS.hmono dS.hA' dS.hA dS.hA''
          dS.hi dS.hj dS.hUN hSEdS 0
      = tateProfiniteδ (groupCohomology.dualSC SA C) hSD UD hD₁ hD₂ hD₃ 0 := by
    rw [tateδUnbounded_zero_eq_tateProfiniteδ dS hSEdS UD hD₁ hD₂ hD₃]
    exact eq_of_heq (tateProfiniteδ_congr' hΔeq hSEdS hSD UD hD₁ hD₂ hD₃ hD₁ hD₂ hD₃ 0)
  -- Unfold the θ-vertical to `thetaOneCts` and reduce to the source argument
  -- identity `f₂ u = δ̂ u`.
  rw [thetaOnePrimaryMap_apply_apply]
  refine congrArg (fun t => thetaOneCts SA.X₃ C fmC hCd t (↑w)) ?_
  change (↑(ladderMapF2One dS p hSEdS eSrc u) : tateProfinite (homRep SA.X₃ C) 1)
      = (TateDisc.equiv (homRep SA.X₃ C) 1).symm
          ((tateProfiniteδ (groupCohomology.dualSC SA C) hSD UD hD₁ hD₂ hD₃ 0).hom (eSrc ↑u))
  rw [hcoe, hbridge]
  rfl

section CongrLC

/-- **Independence of the seam degree-`0` connecting map `tateδ0Gen` from the
level-compact witnesses.**  The map's value on `q₀ m''` is `seamGlobal … hA.isDiscrete …`
(`tateδ0Gen_tateZeroFromInvariantsGen`), which depends on the level-compact data
only through the discreteness `Prop` `hA.isDiscrete`; since `q₀` is surjective
(level compactness of `A''`) the map is fully determined and hence independent of
the `IsLevelCompact` topology witnesses (and of the proof-irrelevant
`IsContinuousFixedMap`/`UNSurjHyp`/`ShortExact` hypotheses). -/
-- blueprint.tex cf:tate-les-lc (ii) (seam connecting map independent of level-compact witnesses)
private theorem tateδ0Gen_congr {A' A A'' : Rep ℤ G}
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hA'₁ : IsLevelCompact A') (hA₁ : IsLevelCompact A) (hA''₁ : IsLevelCompact A'')
    (hi₁ : IsContinuousFixedMap hA'₁ hA₁ i) (hj₁ : IsContinuousFixedMap hA₁ hA''₁ j)
    (hUN₁ : UNSurjHyp A A'' j)
    (hA'₂ : IsLevelCompact A') (hA₂ : IsLevelCompact A) (hA''₂ : IsLevelCompact A'')
    (hi₂ : IsContinuousFixedMap hA'₂ hA₂ i) (hj₂ : IsContinuousFixedMap hA₂ hA''₂ j)
    (hUN₂ : UNSurjHyp A A'' j) :
    tateδ0Gen i j hij hexact hmono hA'₁ hA₁ hA''₁ hi₁ hj₁ hUN₁ hSE
      = tateδ0Gen i j hij hexact hmono hA'₂ hA₂ hA''₂ hi₂ hj₂ hUN₂ hSE := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨m'', rfl⟩ := tateZeroFromInvariantsGen_surjective A'' hA''₁ x
  simp only [tateδ0Gen_tateZeroFromInvariantsGen]

/-- **Independence of the seam (`n = 0`) unbounded connecting map from the
level-compact witnesses.**  Reduces (`tateδUnbounded` seam branch) to `tateδ0Gen_congr`. -/
-- blueprint.tex cf:tate-les-lc (ii) (seam n=0 unbounded map independent of level-compact witnesses)
private theorem tateδUnbounded_zero_congr {A' A A'' : Rep ℤ G}
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hA'₁ : IsLevelCompact A') (hA₁ : IsLevelCompact A) (hA''₁ : IsLevelCompact A'')
    (hi₁ : IsContinuousFixedMap hA'₁ hA₁ i) (hj₁ : IsContinuousFixedMap hA₁ hA''₁ j)
    (hUN₁ : UNSurjHyp A A'' j)
    (hA'₂ : IsLevelCompact A') (hA₂ : IsLevelCompact A) (hA''₂ : IsLevelCompact A'')
    (hi₂ : IsContinuousFixedMap hA'₂ hA₂ i) (hj₂ : IsContinuousFixedMap hA₂ hA''₂ j)
    (hUN₂ : UNSurjHyp A A'' j) :
    tateδUnbounded i j hij hexact hmono hA'₁ hA₁ hA''₁ hi₁ hj₁ hUN₁ hSE 0
      = tateδUnbounded i j hij hexact hmono hA'₂ hA₂ hA''₂ hi₂ hj₂ hUN₂ hSE 0 := by
  rw [tateδUnbounded, dite_eq_right (by norm_num), dite_eq_left rfl]
  rw [tateδUnbounded, dite_eq_right (by norm_num), dite_eq_left rfl]
  rw [tateδ0Gen_congr i j hij hexact hmono hSE hA'₁ hA₁ hA''₁ hi₁ hj₁ hUN₁
    hA'₂ hA₂ hA''₂ hi₂ hj₂ hUN₂]

end CongrLC

open scoped TensorProduct in
/-- **UD-free (`_lc`) RHS bridge of the seam δ-rung square** (UD-free variant of
`ladderThetaOne_ladderMapF2One_apply`).  The value of `θ₃ = thetaOnePrimaryMap SA.X₃ C`
on the seam upper connecting map `f₂ = ladderMapF2One dS …` applied to a degree-`0`
`p`-Sylow class `u`, evaluated at a target `A`-class `w`, equals the UD-free seam
δ-rung engine's `TA` character: `thetaOneCts` on the **level-compact seam boundary**
`tateδUnbounded (groupCohomology.dualSC SA C).f … 0` — exactly the spelling of
`thetaOneDeltaLadderRung_lc`'s `θ(A)`-slot argument, so the two match line-for-line.

Unlike `ladderThetaOne_ladderMapF2One_apply` (which reconciles `f₂` against
`tateProfiniteδ … UD … 0` through the unsatisfiable global `UD`), the target is
kept on the UD-free seam map `ladderMapF2One` already coerces to; the only
reconciliation is the `dS ↝ groupCohomology.dualSC SA C` map identification (`hdSi`, `hdSj`)
and the level-compact-witness independence `tateδUnbounded_zero_congr`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (seam RHS bridge, UD-free; f₂ = δ̂ level-compact seam)
-- blueprint.tex prop:profinite-cup-compat (v'-β)
theorem ladderThetaOne_ladderMapF2One_apply_lc
    (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ SA.X₁] [Module.Finite ℤ SA.X₃]
    (p : ℕ) [Fact p.Prime]
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    (hLCd₁ : IsLevelCompact (groupCohomology.dualSC SA C).X₁)
    (hLCd₂ : IsLevelCompact (groupCohomology.dualSC SA C).X₂)
    (hLCd₃ : IsLevelCompact (groupCohomology.dualSC SA C).X₃)
    (hcfd : IsContinuousFixedMap hLCd₁ hLCd₂ (groupCohomology.dualSC SA C).f)
    (hcgd : IsContinuousFixedMap hLCd₂ hLCd₃ (groupCohomology.dualSC SA C).g)
    (hLCsurj : UNSurjHyp (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
      (groupCohomology.dualSC SA C).g)
    (hlc : ClassFieldTheory.IsLevelCompact (homRep SA.X₁ C))
    (eSrc : Additive ↥(homRepProfiniteGrp SA.X₁ C hlc 0 (by omega))
        ≃+ ↥(tateProfinite (homRep SA.X₁ C) 0))
    (dS : LevelCompactSES (homRep SA.X₃ C) (homRep SA.X₂ C) (homRep SA.X₁ C))
    (hSEdS : (ShortComplex.mk dS.i dS.j dS.hij).ShortExact)
    (hdSi : dS.i = (groupCohomology.dualSC SA C).f) (hdSj : dS.j = (groupCohomology.dualSC SA C).g)
    (u : ↥((abelianProfinitePSylow p ↥(tateProfinite (homRep SA.X₁ C) 0)).comap
        eSrc.toAddMonoidHom))
    (w : ↥(AddCommGroup.primaryComponent (TateDisc SA.X₃ 1) p)) :
    thetaOnePrimaryMap SA.X₃ C fmC hCd p (ladderMapF2One dS p hSEdS eSrc u) w
      = thetaOneCts SA.X₃ C fmC hCd
          ((TateDisc.equiv (homRep SA.X₃ C) 1).symm
            ((ClassFieldTheory.tateδUnbounded (groupCohomology.dualSC SA C).f
                (groupCohomology.dualSC SA C).g
                (groupCohomology.dualSC SA C).zero (TateCohomology.shortExact_function_exact hSD)
                ((Rep.mono_iff_injective _).1 hSD.mono_f)
                hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj hSD 0).hom (eSrc ↑u))) ↑w := by
  have hcoe : (↑(ladderMapF2One dS p hSEdS eSrc u) : tateProfinite (homRep SA.X₃ C) 1)
      = (tateδUnbounded dS.i dS.j dS.hij dS.hexact dS.hmono dS.hA' dS.hA dS.hA''
            dS.hi dS.hj dS.hUN hSEdS 0 ≫ eqToHom (by norm_num)).hom (eSrc (↑u : _)) := by
    simp only [ladderMapF2One, AddMonoidHom.codRestrict_apply, AddMonoidHom.coe_comp,
      Function.comp_apply, AddSubgroup.coe_subtype, AddEquiv.coe_toAddMonoidHom,
      LinearMap.toAddMonoidHom_coe]
  -- `f₂ = δ̂`: the seam unbounded connecting map of `dS` is the UD-free seam map on
  -- `groupCohomology.dualSC SA C` (`dS ↝ dualSC` map reconciliation +
  -- level-compact-witness independence).
  have hbridge : tateδUnbounded dS.i dS.j dS.hij dS.hexact dS.hmono dS.hA' dS.hA dS.hA''
          dS.hi dS.hj dS.hUN hSEdS 0
      = tateδUnbounded (groupCohomology.dualSC SA C).f (groupCohomology.dualSC SA C).g
          (groupCohomology.dualSC SA C).zero
          (TateCohomology.shortExact_function_exact hSD)
          ((Rep.mono_iff_injective _).1 hSD.mono_f)
          hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj hSD 0 := by
    cases dS with
    | mk di dj dhij dhexact dhmono dhA' dhA dhA'' dhi dhj dhUN =>
      simp only at hdSi hdSj
      subst hdSi hdSj
      exact tateδUnbounded_zero_congr (groupCohomology.dualSC SA C).f
        (groupCohomology.dualSC SA C).g
        dhij dhexact dhmono hSEdS dhA' dhA dhA'' dhi dhj dhUN
        hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj
  rw [thetaOnePrimaryMap_apply_apply]
  refine congrArg (fun t => thetaOneCts SA.X₃ C fmC hCd t (↑w)) ?_
  change (↑(ladderMapF2One dS p hSEdS eSrc u) : tateProfinite (homRep SA.X₃ C) 1)
      = (TateDisc.equiv (homRep SA.X₃ C) 1).symm
          ((ClassFieldTheory.tateδUnbounded (groupCohomology.dualSC SA C).f
              (groupCohomology.dualSC SA C).g
              (groupCohomology.dualSC SA C).zero (TateCohomology.shortExact_function_exact hSD)
              ((Rep.mono_iff_injective _).1 hSD.mono_f)
              hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj hSD 0).hom (eSrc ↑u))
  rw [hcoe, hbridge]
  rfl

-- Long proof (43 lines): necessary — unfold the rung, peel the absorbed ℤ-scalar through two
-- evaluation homs (`hGsmul`/`hψsmul`: Mathlib has no `zsmul_apply` for `→+` valued in `→ₜ+`;
-- the pos twin `ladderMapG2Pos_apply_eq_neg_engineTR` carries the same pair, so a shared lemma
-- belongs in an earlier module, not here), then split the sign. Direct, not circular.
/-- **LHS bridge of the seam δ-rung square** (`dual-5-3-1-1-3-3-2`).

The value of the lower connecting rung `g₂ = ladderMapG2OneDisc SA hSA UA …` on the
degree-`0` `R`-corner vertical `θ₂ u = thetaLeZeroPrimaryMap SA.X₁ C … 0 eSrc u`,
evaluated at a target `A`-class `w`, equals `−((-1)^{|0|}•TR)`, where `TR` is the
second summand of the seam δ-rung engine `thetaOneDeltaLadderRung`
(`thetaLeZeroCts` on the `A`-side connecting map `δ_A = tateProfiniteδ SA … 1`).

Mirror of the pos `ladderMapG2Pos_apply_eq_neg_engineTR` — but since both flanking
lower nodes are DISCRETE (`2-0 = 2` on the nose), there is NO `dualRaised`/
`eTgtRaised` degree-transport core: only the sign peel/split of the absorbed
connecting-rung sign `(-1)^{|i-1|+1} = -(-1)^{|i-1|}` (`i = 1`) and the `δ_A`-dual
identification. -/
-- blueprint.tex dual:abstract (ii) Step 3 (seam LHS bridge; g₂-dual + sign = engine TR)
-- blueprint.tex prop:profinite-cup-compat (v'-α)
theorem ladderMapG2OneDisc_apply_eq_neg_engineTR
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ SA.X₁]
    (p : ℕ)
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (hlc : ClassFieldTheory.IsLevelCompact (homRep SA.X₁ C))
    (eSrc : Additive ↥(homRepProfiniteGrp SA.X₁ C hlc 0 (by omega))
        ≃+ ↥(tateProfinite (homRep SA.X₁ C) 0))
    (hδ : tateProfinite SA.X₁ ((2 - (0 + 1)) + 1) = tateProfinite SA.X₁ (2 - 0))
    (u : ↥((abelianProfinitePSylow p ↥(tateProfinite (homRep SA.X₁ C) 0)).comap
        eSrc.toAddMonoidHom))
    (w : ↥(AddCommGroup.primaryComponent (TateDisc SA.X₃ 1) p)) :
    ladderMapG2OneDisc SA hSA UA hA₁ hA₂ hA₃ p
        (thetaLeZeroPrimaryMap SA.X₁ C fmC hCd p 0 (by omega) hlc eSrc u) w
      = -(((-1 : ℤ) ^ (0 : ℤ).natAbs) •
          thetaLeZeroCts SA.X₁ C fmC hCd 0 (by omega) hlc eSrc ↑u
            ((TateDisc.equiv SA.X₁ (2 - 0)).symm ((eqToHom hδ).hom
              ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (2 - (0 + 1))).hom
                (TateDisc.equiv SA.X₃ 1 ↑w))))) := by
  classical
  -- Unfold the discrete lower connecting rung to the sign-scaled dual of the
  -- `p`-primary restriction `φ` of the `A`-side connecting map `δ_A = tateProfiniteδ … 1`.
  rw [ladderMapG2OneDisc]
  -- Fold the degree-`0` `R`-corner vertical `θ₂ u` and the `δ_A`-dual `φ`.
  set θ₂u := thetaLeZeroPrimaryMap SA.X₁ C fmC hCd p 0 (by omega) hlc eSrc u with hθdef
  set φ : ↥(AddCommGroup.primaryComponent (TateDisc SA.X₃ 1) p)
        →ₜ+ ↥(AddCommGroup.primaryComponent (TateDisc SA.X₁ 2) p) :=
    ⟨primaryComponentMap (tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ 1).hom.toAddMonoidHom p,
      continuous_of_discreteTopology⟩ with hφdef
  -- Peel the absorbed connecting-rung ℤ-scalar through both evaluation `AddMonoidHom`s
  -- (exactly as the pos `hGsmul`/`hψsmul`).
  have hGsmul : ∀ (n : ℤ)
      (H : (↥(AddCommGroup.primaryComponent (TateDisc SA.X₁ 2) p) →ₜ+ QModZd)
          →+ (↥(AddCommGroup.primaryComponent (TateDisc SA.X₃ 1) p) →ₜ+ QModZd)),
      (n • H) θ₂u = n • (H θ₂u) := by
    intro n H
    let ev : ((↥(AddCommGroup.primaryComponent (TateDisc SA.X₁ 2) p) →ₜ+ QModZd)
          →+ (↥(AddCommGroup.primaryComponent (TateDisc SA.X₃ 1) p) →ₜ+ QModZd))
        →+ (↥(AddCommGroup.primaryComponent (TateDisc SA.X₃ 1) p) →ₜ+ QModZd) :=
      { toFun := fun H => H θ₂u, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact map_zsmul ev n H
  have hψsmul : ∀ (n : ℤ)
      (ψ : ↥(AddCommGroup.primaryComponent (TateDisc SA.X₃ 1) p) →ₜ+ QModZd),
      (n • ψ) w = n • (ψ w) := by
    intro n ψ
    let ev : (↥(AddCommGroup.primaryComponent (TateDisc SA.X₃ 1) p) →ₜ+ QModZd) →+ QModZd :=
      { toFun := fun ψ => ψ w, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact map_zsmul ev n ψ
  rw [hGsmul, hψsmul]
  -- Split the connecting-rung sign `(-1)^{|i-1|+1} = -(-1)^{|i-1|}` (`i = 1`) and pull neg out.
  have hsign : ((-1 : ℤ) ^ (((1 : ℤ) - 1).natAbs + 1)) = -((-1 : ℤ) ^ ((0 : ℤ).natAbs)) := by
    rw [show (((1 : ℤ) - 1).natAbs) = 0 from rfl, show ((0 : ℤ).natAbs) = 0 from rfl,
      zero_add, pow_one, pow_zero]
  rw [hsign, neg_smul]
  -- Peel the negation; the remaining `((-1)^{|0|} • –)` scalar and the carrier `δ_A`-dual
  -- identification then agree definitionally:
  -- `(compLeft QModZd φ).toAddMonoidHom θ₂u w = θ₂u (φ w)` unfolds to
  -- `thetaLeZeroCts … ↑u ↑(φ w)` (`thetaLeZeroPrimaryMap_apply_apply`), and the carrier
  -- `↑(φ w) = primaryComponentMap δ_A p w` reads off as `δ_A ↑w` (`primaryComponentMap_coe`);
  -- all-discrete regime, so the `TateDisc.equiv` are the identity (`refl`) and `eqToHom hδ`
  -- is the identity on the defeq object `tateProfinite SA.X₁ 2` (`(2-(0+1))+1 = 2-0 = 2`).
  congr 1

/-- **Seam (`i = 1`) `p`-primary δ-rung connecting square `sq₂`** (`dual-5-3-1-1-3-3`;
`dual:abstract`(ii) Step 3; `prop:profinite-cup-compat`(v'-α),(v'-β)).  The
load-bearing connecting rung of the `i = 1` five-lemma ladder of
`thetaOnePrimaryMap`:

    `g₂ (θ₂ u) = θ₃ (f₂ u)`,

with `θ₂ = thetaLeZeroPrimaryMap SA.X₁ C … 0`, `θ₃ = thetaOnePrimaryMap SA.X₃ C`,
`f₂ = ladderMapF2One dS …`, `g₂ = ladderMapG2OneDisc SA hSA UA …`.  Mirror of the
pos `ladderSquare2Pos`; the all-discrete seam lower row needs NO degree transport.
Proved by reducing, via the RHS/LHS bridges, to the seam δ-rung engine
`thetaOneDeltaLadderRung`.  Faithful to the blueprint (no hypothesis added/
dropped/weakened). -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 1 seam δ-rung sq₂)
-- blueprint.tex prop:profinite-cup-compat (v'-α),(v'-β)
theorem ladderSquare2One
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ SA.X₁] [Module.Finite ℤ SA.X₃]
    (p : ℕ) [Fact p.Prime]
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hX₃fin : Module.Finite ℤ SA.X₃.V)
    (hClc : ClassFieldTheory.IsLevelCompact C)
    (hDiv : ClassFieldTheory.LayerUniversalNormsDivisible C)
    (hExt : ∀ a : SA.X₃.V, 0 < addOrderOf a →
        Function.Surjective (fun c : C.V => (addOrderOf a) • c))
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (UD : OpenNormalSubgroup G)
    (hD₁ : IsFixedBy (groupCohomology.dualSC SA C).X₁ (UD : Subgroup G))
    (hD₂ : IsFixedBy (groupCohomology.dualSC SA C).X₂ (UD : Subgroup G))
    (hD₃ : IsFixedBy (groupCohomology.dualSC SA C).X₃ (UD : Subgroup G))
    (hlc : ClassFieldTheory.IsLevelCompact (homRep SA.X₁ C))
    (eSrc : Additive ↥(homRepProfiniteGrp SA.X₁ C hlc 0 (by omega))
        ≃+ ↥(tateProfinite (homRep SA.X₁ C) 0))
    (hHat : tateProfinite C ((0 + 1) + (2 - (0 + 1))) = tateProfinite C 2)
    (hAl : tateProfinite C (0 + (2 - 0)) = tateProfinite C 2)
    (hδ : tateProfinite SA.X₁ ((2 - (0 + 1)) + 1) = tateProfinite SA.X₁ (2 - 0))
    (dS : LevelCompactSES (homRep SA.X₃ C) (homRep SA.X₂ C) (homRep SA.X₁ C))
    (hSEdS : (ShortComplex.mk dS.i dS.j dS.hij).ShortExact)
    (hdSi : dS.i = (groupCohomology.dualSC SA C).f) (hdSj : dS.j = (groupCohomology.dualSC SA C).g)
    (u : ↥((abelianProfinitePSylow p ↥(tateProfinite (homRep SA.X₁ C) 0)).comap
        eSrc.toAddMonoidHom)) :
    ladderMapG2OneDisc SA hSA UA hA₁ hA₂ hA₃ p
        (thetaLeZeroPrimaryMap SA.X₁ C fmC hCd p 0 (by omega) hlc eSrc u)
      = thetaOnePrimaryMap SA.X₃ C fmC hCd p (ladderMapF2One dS p hSEdS eSrc u) := by
  classical
  apply ContinuousAddMonoidHom.ext
  intro w
  rw [ladderMapG2OneDisc_apply_eq_neg_engineTR SA hSA C fmC hCd p UA hA₁ hA₂ hA₃ hlc eSrc hδ u w,
    ladderThetaOne_ladderMapF2One_apply SA C fmC hCd p hSD UD hD₁ hD₂ hD₃ hlc eSrc dS hSEdS
      hdSi hdSj u w]
  exact neg_eq_of_add_eq_zero_left
    (thetaOneDeltaLadderRung SA hSA C fmC hCd hSD hX₁free hX₁fin hX₂free hX₂fin hX₃fin
      hClc hDiv hExt UA hA₁ hA₂ hA₃ UD hD₁ hD₂ hD₃ hlc eSrc hHat hAl hδ (↑u) (↑w))

/-- **UD-free (`_lc`) seam (`i = 1`) `p`-primary δ-rung connecting square `sq₂`**
(`dual-5-3-1-1-6-3`; `dual:abstract`(ii) Step 3; `prop:profinite-cup-compat`(v'-α),
(v'-β)).  UD-free variant of `ladderSquare2One`, mirroring the pos boundary
`ladderSquare2Boundary` (`CFT/Duality/GeneralBijectivityPosBoundaryDeltaSquare.lean`):
the **unsatisfiable** global dual trivializing subgroup datum
`(UD : OpenNormalSubgroup G) (hD₁ hD₂ hD₃ : IsFixedBy (groupCohomology.dualSC SA C).Xᵢ UD)` is
replaced by the level-compact witnesses `hLCd₁/hLCd₂/hLCd₃ + hcfd + hcgd + hLCsurj`,
and the blanket `hExt` is dropped (never consumed — see `deltaRung_bridge_cup_identityOne_lc`).
The seam upper connecting map `f₂ = ladderMapF2One dS …` is stated against the UD-free
level-compact seam boundary via `ladderThetaOne_ladderMapF2One_apply_lc`, so `sq₂`
is instantiable from the level-compact data present in the `i = 1` assembly
(`GeneralBijectivityOnePrimaryAssembly.lean`).

Same reduction as `ladderSquare2One` (`LHS bridge → engine → RHS bridge`), but with
the UD-free engine `thetaOneDeltaLadderRung_lc` and the UD-free RHS bridge; the
LHS bridge `ladderMapG2OneDisc_apply_eq_neg_engineTR` is already UD-free (only `UA`).
Faithful to the blueprint (no hypothesis weakened, dropped, or added). -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 1 seam δ-rung sq₂, UD-free)
-- blueprint.tex prop:profinite-cup-compat (v'-α),(v'-β)
theorem ladderSquare2One_lc
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ SA.X₁] [Module.Finite ℤ SA.X₃]
    (p : ℕ) [Fact p.Prime]
    (hSD : (groupCohomology.dualSC SA C).ShortExact)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hX₃fin : Module.Finite ℤ SA.X₃.V)
    (hClc : ClassFieldTheory.IsLevelCompact C)
    (hDiv : ClassFieldTheory.LayerUniversalNormsDivisible C)
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (hLCd₁ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₁)
    (hLCd₂ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₂)
    (hLCd₃ : ClassFieldTheory.IsLevelCompact (groupCohomology.dualSC SA C).X₃)
    (hcfd : ClassFieldTheory.IsContinuousFixedMap hLCd₁ hLCd₂ (groupCohomology.dualSC SA C).f)
    (hcgd : ClassFieldTheory.IsContinuousFixedMap hLCd₂ hLCd₃ (groupCohomology.dualSC SA C).g)
    (hLCsurj : ClassFieldTheory.UNSurjHyp
        (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
        (groupCohomology.dualSC SA C).g)
    (hlc : ClassFieldTheory.IsLevelCompact (homRep SA.X₁ C))
    (eSrc : Additive ↥(homRepProfiniteGrp SA.X₁ C hlc 0 (by omega))
        ≃+ ↥(tateProfinite (homRep SA.X₁ C) 0))
    (hHat : tateProfinite C ((0 + 1) + (2 - (0 + 1))) = tateProfinite C 2)
    (hAl : tateProfinite C (0 + (2 - 0)) = tateProfinite C 2)
    (hδ : tateProfinite SA.X₁ ((2 - (0 + 1)) + 1) = tateProfinite SA.X₁ (2 - 0))
    (dS : LevelCompactSES (homRep SA.X₃ C) (homRep SA.X₂ C) (homRep SA.X₁ C))
    (hSEdS : (ShortComplex.mk dS.i dS.j dS.hij).ShortExact)
    (hdSi : dS.i = (groupCohomology.dualSC SA C).f) (hdSj : dS.j = (groupCohomology.dualSC SA C).g)
    (u : ↥((abelianProfinitePSylow p ↥(tateProfinite (homRep SA.X₁ C) 0)).comap
        eSrc.toAddMonoidHom)) :
    ladderMapG2OneDisc SA hSA UA hA₁ hA₂ hA₃ p
        (thetaLeZeroPrimaryMap SA.X₁ C fmC hCd p 0 (by omega) hlc eSrc u)
      = thetaOnePrimaryMap SA.X₃ C fmC hCd p (ladderMapF2One dS p hSEdS eSrc u) := by
  classical
  apply ContinuousAddMonoidHom.ext
  intro w
  rw [ladderMapG2OneDisc_apply_eq_neg_engineTR SA hSA C fmC hCd p UA hA₁ hA₂ hA₃ hlc eSrc hδ u w,
    ladderThetaOne_ladderMapF2One_apply_lc SA C fmC hCd p hSD hLCd₁ hLCd₂ hLCd₃ hcfd hcgd
      hLCsurj hlc eSrc dS hSEdS hdSi hdSj u w]
  exact neg_eq_of_add_eq_zero_left
    (thetaOneDeltaLadderRung_lc SA hSA C fmC hCd hSD hX₁free hX₁fin hX₂free hX₂fin hX₃fin
      hClc hDiv UA hA₁ hA₂ hA₃ hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj hlc eSrc hHat hAl hδ (↑u) (↑w))

end TateCohomology
