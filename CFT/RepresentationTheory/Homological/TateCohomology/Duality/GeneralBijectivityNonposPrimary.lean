/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityLadder

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentPackaging

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreeBijectivityNonpos

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentExtension

public import CFT.Topology.Algebra.ContinuousMonoidHom

/-!
# Budget-safe ladder maps for the `i ≤ 0` `p`-primary bijectivity `θᵢ(p)` (`dual-5-1-3-1`)

Task `dual-5-1-3-1` (DEFINITIONS only).  The `i ≤ 0`, `p`-primary analogue of the
non-primary `i ≤ 0` ladder `GeneralBijectivityLadder` (`dual-4-4-ladder-defs`) and
mirror of the pos `p`-primary ladder `GeneralBijectivityPosPrimary`
(`dual-5-2-2-1`).  The pieces are defined as **top-level** declarations so the
eventual `dual-5-1-3-5` assembly references them by *name* and never
`whnf`-unfolds the whole map/ladder stack in one shot (`ELABORATION.md`).

## Blueprint

Blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3 (`i ≤ 0`).  The five
lemma runs over a `ℤ`-free presentation `0 → R → F → A → 0` of the discrete module
`A`, restricted to the `p`-parts.  The diagram (source degrees `i-1 ≤ -1`, `i ≤ 0`
on the `Hom(-,C)`-side; target degrees `2-i ≥ 2`, `3-i ≥ 3` on the `A`-side):

```
 Θ^{i-1}(F̃)(p) ─f₁→ Θ^{i-1}(R̃)(p) ─f₂→ Θ^i(Ã)(p) ─f₃→ Θ^i(F̃)(p) ─f₄→ Θ^i(R̃)(p)  (upper)
   │θ₁               │θ₂             │θ₃           │θ₄           │θ₅
 D(F,3-i)(p) ─g₁→ D(R,3-i)(p) ─g₂→ D(A,2-i)(p)→ D(F,2-i)(p)→ D(R,2-i)(p)          (lower)
```

where `F̃ = Hom(F,C)`, `R̃ = Hom(R,C)`, `Ã = Hom(A,C)`, and `D(M,j)(p)` is the
`ℚ/ℤ`-dual of the target `p`-part.

**The role-swap versus the pos case** (`PrimaryComponentPackaging.lean`).  Here the
*source* degrees `i-1, i ≤ 0` are COMPACT profinite, so the source `p`-part is the
profinite `p`-Sylow comap subgroup `(tateHomRepPSylow M C p ·).comap eSrc.toAddMonoidHom`
(NOT `AddCommGroup.primaryComponent`); and the *target* degrees `2-i, 3-i ≥ 2` are
DISCRETE, so the A-side `p`-part is the discrete `AddCommGroup.primaryComponent`
(NOT `abelianProfinitePSylow`).  This is exactly the mirror image of the pos ladder,
where the source is discrete and the target is profinite.

## This module (`dual-5-1-3-1`, defs)

* **`ThetaResolutionVerticalsNonposPrimary`** — the incarnation-data bundle
  (analogue of `ThetaResolutionVerticals`), carrying the presentation, the
  level-compactness and the source incarnations `eSrcA/eSrcF/eSrcR` at degree `i`.
* **`sylowComapUpperRestrict`** — the generic restriction of an additive map between
  the compact profinite source Tate groups to the `p`-Sylow comap subgroups (the
  well-definedness fact `map_mem_abelianProfinitePSylow`).
* **`ladderMapF1..F4NonposPrimary`** — the four upper row maps, the `p`-Sylow-comap
  restrictions of the level-compact Tate LES functoriality/connecting maps
  (`S.mapj`, `S.delta`, `S.mapι` of a `LevelCompactSES`).
* **`ladderMapGrho/Gpi/G2NonposPrimary`** — the three lower row maps, the
  `ℚ/ℤ`-duals of the discrete `primaryComponentMap` restrictions of the A-side
  positive-degree Tate LES of `0 → R → F → A → 0` (`g₂` carries the connecting-rung
  sign `(-1)^{|i-1|+1}`, exactly as `ladderMapG2`).
* **`ladderThetaA/F/RNonposPrimary`** — the three `θ`-verticals, definitionally
  the restricted `p`-primary pairing maps `thetaLeZeroPrimaryMap` at A/F/R.

All declarations carry a `-- blueprint.tex dual:abstract (ii) Step 3` anchor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## The incarnation-data bundle `ThetaResolutionVerticalsNonposPrimary`

Analogue of `ThetaResolutionVerticals` (the `i ≤ 0` non-primary bundle), extended
with the prime `p`.  The source degrees `i-1, i ≤ 0` are profinite, so — as in the
non-primary bundle — the incarnation data is a **source** projection-compatible
profinite incarnation `eSrcM`/`hSrcπM` (as consumed by `thetaLeZeroCts` /
`thetaLeZeroPrimaryMap`), one per corner `M ∈ {A, F, R}`, at degree `i`. -/

-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (θ-vertical incarnation data, i ≤ 0)
structure ThetaResolutionVerticalsNonposPrimary (C : Rep ℤ G) (fmC : FormationModule C)
    (hCd : IsDiscrete C) (p : ℕ) (i : ℤ) (hi : i ≤ 0)
    (A F R : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Finite ℤ F] [Module.Free ℤ F]
    [Module.Finite ℤ R] [Module.Free ℤ R] where
  /-- `A` is a discrete `G`-module. -/
  hAd : IsDiscrete A
  /-- `F` is a discrete `G`-module. -/
  hFd : IsDiscrete F
  /-- `R` is a discrete `G`-module. -/
  hRd : IsDiscrete R
  /-- The inclusion `R → F`. -/
  ρ : R ⟶ F
  /-- The projection `F → A`. -/
  π : F ⟶ A
  /-- The composite `ρ ≫ π` is zero. -/
  hρπ : ρ ≫ π = 0
  /-- The presentation `0 → R → F → A → 0` is short exact. -/
  hSE : (ShortComplex.mk ρ π hρπ).ShortExact
  /-- `Hom(A,C)` is level-compact. -/
  hlcA : IsLevelCompact (homRep A C)
  /-- `Hom(F,C)` is level-compact. -/
  hlcF : IsLevelCompact (homRep F C)
  /-- `Hom(R,C)` is level-compact. -/
  hlcR : IsLevelCompact (homRep R C)
  /-- Projection-compatible profinite incarnation of the `A`-corner source. -/
  eSrcA : Additive ↥(homRepProfiniteGrp A C hlcA i hi) ≃+ ↥(tateProfinite (homRep A C) i)
  /-- Cone-leg law of `eSrcA`. -/
  hSrcπA : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlcA i hi)),
      (tateProfiniteπ (homRep A C) i hi U) (eSrcA (Additive.ofMul a))
        = limit.π (homRepProfiniteGrpDiagram A C hlcA i hi) U a
  /-- Projection-compatible profinite incarnation of the `F`-corner source. -/
  eSrcF : Additive ↥(homRepProfiniteGrp F C hlcF i hi) ≃+ ↥(tateProfinite (homRep F C) i)
  /-- Cone-leg law of `eSrcF`. -/
  hSrcπF : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp F C hlcF i hi)),
      (tateProfiniteπ (homRep F C) i hi U) (eSrcF (Additive.ofMul a))
        = limit.π (homRepProfiniteGrpDiagram F C hlcF i hi) U a
  /-- Projection-compatible profinite incarnation of the `R`-corner source. -/
  eSrcR : Additive ↥(homRepProfiniteGrp R C hlcR i hi) ≃+ ↥(tateProfinite (homRep R C) i)
  /-- Cone-leg law of `eSrcR`. -/
  hSrcπR : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp R C hlcR i hi)),
      (tateProfiniteπ (homRep R C) i hi U) (eSrcR (Additive.ofMul a))
        = limit.π (homRepProfiniteGrpDiagram R C hlcR i hi) U a

/-! ## The generic source-side `p`-Sylow comap restriction

The upper (source) row objects are the `p`-Sylow comap subgroups
`(tateHomRepPSylow M C p ·).comap eSrc.toAddMonoidHom`, exactly the source of
`thetaLeZeroPrimaryMap`.  An additive map `φ` between the compact profinite source
Tate groups `tateProfinite (homRep M C) iM → tateProfinite (homRep N C) iN`
restricts to a map between these comaps, read through the incarnations `eM`/`eN`;
well-definedness is `map_mem_abelianProfinitePSylow` (any additive hom sends the
`p`-Sylow into the `p`-Sylow). -/

variable {C : Rep ℤ G}

-- blueprint.tex dual:abstract (ii) Step 3 (source p-Sylow-comap restriction of a Tate map)
noncomputable def sylowComapUpperRestrict {M N : Rep ℤ G}
    [Module.Finite ℤ M] [Module.Finite ℤ N]
    (p : ℕ) (iM iN : ℤ) (hiM : iM ≤ 0) (hiN : iN ≤ 0)
    (hlcM : IsLevelCompact (homRep M C)) (hlcN : IsLevelCompact (homRep N C))
    (eM : Additive ↥(homRepProfiniteGrp M C hlcM iM hiM) ≃+ ↥(tateProfinite (homRep M C) iM))
    (eN : Additive ↥(homRepProfiniteGrp N C hlcN iN hiN) ≃+ ↥(tateProfinite (homRep N C) iN))
    (φ : ↥(tateProfinite (homRep M C) iM) →+ ↥(tateProfinite (homRep N C) iN)) :
    ↥((tateHomRepPSylow M C p iM).comap eM.toAddMonoidHom) →+
      ↥((tateHomRepPSylow N C p iN).comap eN.toAddMonoidHom) :=
  ((eN.symm.toAddMonoidHom.comp (φ.comp eM.toAddMonoidHom)).comp
      ((tateHomRepPSylow M C p iM).comap eM.toAddMonoidHom).subtype).codRestrict
    ((tateHomRepPSylow N C p iN).comap eN.toAddMonoidHom)
    (fun x => by
      rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom]
      have hmemM : eM (x : Additive ↥(homRepProfiniteGrp M C hlcM iM hiM))
          ∈ tateHomRepPSylow M C p iM := by
        have hx := x.property
        rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom] at hx
        exact hx
      have hmemN : φ (eM (x : Additive ↥(homRepProfiniteGrp M C hlcM iM hiM)))
          ∈ tateHomRepPSylow N C p iN :=
        map_mem_abelianProfinitePSylow φ p hmemM
      simpa only [AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
        AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply] using hmemN)

omit [TotallyDisconnectedSpace G] in
@[simp] theorem sylowComapUpperRestrict_coe {M N : Rep ℤ G}
    [Module.Finite ℤ M] [Module.Finite ℤ N]
    (p : ℕ) (iM iN : ℤ) (hiM : iM ≤ 0) (hiN : iN ≤ 0)
    (hlcM : IsLevelCompact (homRep M C)) (hlcN : IsLevelCompact (homRep N C))
    (eM : Additive ↥(homRepProfiniteGrp M C hlcM iM hiM) ≃+ ↥(tateProfinite (homRep M C) iM))
    (eN : Additive ↥(homRepProfiniteGrp N C hlcN iN hiN) ≃+ ↥(tateProfinite (homRep N C) iN))
    (φ : ↥(tateProfinite (homRep M C) iM) →+ ↥(tateProfinite (homRep N C) iN))
    (x : ↥((tateHomRepPSylow M C p iM).comap eM.toAddMonoidHom)) :
    (sylowComapUpperRestrict p iM iN hiM hiN hlcM hlcN eM eN φ x : _)
      = eN.symm (φ (eM (x : Additive ↥(homRepProfiniteGrp M C hlcM iM hiM)))) := rfl

/-! ## Upper maps (`p`-Sylow-comap restrictions of the level-compact Tate LES)

The functoriality/connecting upper maps of the dual sequence's level-compact Tate
LES, exposed over a `LevelCompactSES` on the `Hom(-,C)`-corners `A' = Hom(A,C)`,
`A = Hom(F,C)`, `A'' = Hom(R,C)` and restricted to the source `p`-Sylow comaps.
The `dual-5-1-3-5` assembly instantiates the bundle `S := hSES` at `groupCohomology.dualSC SA C`
(as in the non-primary `i ≤ 0` branch) and supplies the two-degree incarnations from
the two bundle instances `Vim1` (degree `i-1`) and `Vi` (degree `i`). -/

section Upper

variable {A F R : Rep ℤ G} [Module.Finite ℤ A] [Module.Finite ℤ F] [Module.Finite ℤ R]
  (S : LevelCompactSES (homRep A C) (homRep F C) (homRep R C)) (p : ℕ)

/-- **Ladder upper map `f₁`** (`dual:abstract`(ii) Step 3): the same-degree map
`Θ^{i-1}(F̃)(p) → Θ^{i-1}(R̃)(p)`, the `p`-Sylow-comap restriction of `S.mapj (i-1)`
(`= ladderMapF4NonposPrimary` at degree `i-1`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (upper map f₁ = (mapj (i-1))(p))
noncomputable def ladderMapF1NonposPrimary (i : ℤ) (hi : i - 1 ≤ 0)
    (hlcF : IsLevelCompact (homRep F C)) (hlcR : IsLevelCompact (homRep R C))
    (eF : Additive ↥(homRepProfiniteGrp F C hlcF (i - 1) hi) ≃+
      ↥(tateProfinite (homRep F C) (i - 1)))
    (eR : Additive ↥(homRepProfiniteGrp R C hlcR (i - 1) hi) ≃+
      ↥(tateProfinite (homRep R C) (i - 1))) :
    ↥((tateHomRepPSylow F C p (i - 1)).comap eF.toAddMonoidHom) →+
      ↥((tateHomRepPSylow R C p (i - 1)).comap eR.toAddMonoidHom) :=
  sylowComapUpperRestrict p (i - 1) (i - 1) hi hi hlcF hlcR eF eR
    (S.mapj (i - 1)).hom.toAddMonoidHom

/-- **Ladder upper map `f₂`** (`dual:abstract`(ii) Step 3): the connecting map
`Θ^{i-1}(R̃)(p) → Θ^i(Ã)(p)`, the `p`-Sylow-comap restriction of the connecting map
`S.delta (i-1)` recast along `(i-1)+1 = i`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (upper connecting map f₂ = δ^{i-1}(p), degree i)
noncomputable def ladderMapF2NonposPrimary (i : ℤ) (hi : i ≤ 0) (him1 : i - 1 ≤ 0)
    (hd : i - 1 ≤ -1)
    (hlcR : IsLevelCompact (homRep R C)) (hlcA : IsLevelCompact (homRep A C))
    (eR : Additive ↥(homRepProfiniteGrp R C hlcR (i - 1) him1) ≃+
      ↥(tateProfinite (homRep R C) (i - 1)))
    (eA : Additive ↥(homRepProfiniteGrp A C hlcA i hi) ≃+ ↥(tateProfinite (homRep A C) i)) :
    ↥((tateHomRepPSylow R C p (i - 1)).comap eR.toAddMonoidHom) →+
      ↥((tateHomRepPSylow A C p i).comap eA.toAddMonoidHom) :=
  sylowComapUpperRestrict p (i - 1) i him1 hi hlcR hlcA eR eA
    ((S.delta (i - 1) hd ≫
      eqToHom (by rw [show (i - 1) + 1 = i from by ring])).hom.toAddMonoidHom)

/-- **Ladder upper map `f₃`** (`dual:abstract`(ii) Step 3): the same-degree map
`Θ^i(Ã)(p) → Θ^i(F̃)(p)`, the `p`-Sylow-comap restriction of `S.mapι i`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (upper map f₃ = (mapι i)(p))
noncomputable def ladderMapF3NonposPrimary (i : ℤ) (hi : i ≤ 0)
    (hlcA : IsLevelCompact (homRep A C)) (hlcF : IsLevelCompact (homRep F C))
    (eA : Additive ↥(homRepProfiniteGrp A C hlcA i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (eF : Additive ↥(homRepProfiniteGrp F C hlcF i hi) ≃+ ↥(tateProfinite (homRep F C) i)) :
    ↥((tateHomRepPSylow A C p i).comap eA.toAddMonoidHom) →+
      ↥((tateHomRepPSylow F C p i).comap eF.toAddMonoidHom) :=
  sylowComapUpperRestrict p i i hi hi hlcA hlcF eA eF
    (S.mapι i).hom.toAddMonoidHom

/-- **Ladder upper map `f₄`** (`dual:abstract`(ii) Step 3): the same-degree map
`Θ^i(F̃)(p) → Θ^i(R̃)(p)`, the `p`-Sylow-comap restriction of `S.mapj i`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (upper map f₄ = (mapj i)(p))
noncomputable def ladderMapF4NonposPrimary (i : ℤ) (hi : i ≤ 0)
    (hlcF : IsLevelCompact (homRep F C)) (hlcR : IsLevelCompact (homRep R C))
    (eF : Additive ↥(homRepProfiniteGrp F C hlcF i hi) ≃+ ↥(tateProfinite (homRep F C) i))
    (eR : Additive ↥(homRepProfiniteGrp R C hlcR i hi) ≃+ ↥(tateProfinite (homRep R C) i)) :
    ↥((tateHomRepPSylow F C p i).comap eF.toAddMonoidHom) →+
      ↥((tateHomRepPSylow R C p i).comap eR.toAddMonoidHom) :=
  sylowComapUpperRestrict p i i hi hi hlcF hlcR eF eR
    (S.mapj i).hom.toAddMonoidHom

omit [Module.Finite ℤ F] in
/-- Evaluation of `ladderMapF2NonposPrimary` on the `p`-Sylow-comap coercion. -/
theorem ladderMapF2NonposPrimary_coe (i : ℤ) (hi : i ≤ 0) (him1 : i - 1 ≤ 0)
    (hd : i - 1 ≤ -1)
    (hlcR : IsLevelCompact (homRep R C)) (hlcA : IsLevelCompact (homRep A C))
    (eR : Additive ↥(homRepProfiniteGrp R C hlcR (i - 1) him1) ≃+
      ↥(tateProfinite (homRep R C) (i - 1)))
    (eA : Additive ↥(homRepProfiniteGrp A C hlcA i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (u : ↥((tateHomRepPSylow R C p (i - 1)).comap eR.toAddMonoidHom)) :
    (ladderMapF2NonposPrimary S p i hi him1 hd hlcR hlcA eR eA u : _)
      = eA.symm ((eqToHom (show tateProfinite (homRep A C) ((i - 1) + 1)
            = tateProfinite (homRep A C) i from by rw [show (i - 1) + 1 = i from by ring])).hom
          ((S.delta (i - 1) hd).hom
            (eR (u : Additive ↥(homRepProfiniteGrp R C hlcR (i - 1) him1))))) := rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ R] in
/-- Evaluation of `ladderMapF3NonposPrimary` on the `p`-Sylow-comap coercion. -/
theorem ladderMapF3NonposPrimary_coe (i : ℤ) (hi : i ≤ 0)
    (hlcA : IsLevelCompact (homRep A C)) (hlcF : IsLevelCompact (homRep F C))
    (eA : Additive ↥(homRepProfiniteGrp A C hlcA i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (eF : Additive ↥(homRepProfiniteGrp F C hlcF i hi) ≃+ ↥(tateProfinite (homRep F C) i))
    (u : ↥((tateHomRepPSylow A C p i).comap eA.toAddMonoidHom)) :
    (ladderMapF3NonposPrimary S p i hi hlcA hlcF eA eF u : _)
      = eF.symm ((S.mapι i).hom.toAddMonoidHom
          (eA (u : Additive ↥(homRepProfiniteGrp A C hlcA i hi)))) := rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- Evaluation of `ladderMapF4NonposPrimary` on the `p`-Sylow-comap coercion. -/
theorem ladderMapF4NonposPrimary_coe (i : ℤ) (hi : i ≤ 0)
    (hlcF : IsLevelCompact (homRep F C)) (hlcR : IsLevelCompact (homRep R C))
    (eF : Additive ↥(homRepProfiniteGrp F C hlcF i hi) ≃+ ↥(tateProfinite (homRep F C) i))
    (eR : Additive ↥(homRepProfiniteGrp R C hlcR i hi) ≃+ ↥(tateProfinite (homRep R C) i))
    (u : ↥((tateHomRepPSylow F C p i).comap eF.toAddMonoidHom)) :
    (ladderMapF4NonposPrimary S p i hi hlcF hlcR eF eR u : _)
      = eR.symm ((S.mapj i).hom.toAddMonoidHom
          (eF (u : Additive ↥(homRepProfiniteGrp F C hlcF i hi)))) := rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- `ladderMapF1NonposPrimary` at degree `i` is `ladderMapF4NonposPrimary` at degree
`i - 1` (both are the `p`-Sylow-comap restriction of `S.mapj (i - 1)`).  Definitional;
the consumer API identifying the ladder's `f₁` with the degree-`(i-1)` `f₄`. -/
theorem ladderMapF1NonposPrimary_eq_ladderMapF4NonposPrimary (i : ℤ) (hi : i - 1 ≤ 0)
    (hlcF : IsLevelCompact (homRep F C)) (hlcR : IsLevelCompact (homRep R C))
    (eF : Additive ↥(homRepProfiniteGrp F C hlcF (i - 1) hi) ≃+
      ↥(tateProfinite (homRep F C) (i - 1)))
    (eR : Additive ↥(homRepProfiniteGrp R C hlcR (i - 1) hi) ≃+
      ↥(tateProfinite (homRep R C) (i - 1))) :
    ladderMapF1NonposPrimary S p i hi hlcF hlcR eF eR
      = ladderMapF4NonposPrimary S p (i - 1) hi hlcF hlcR eF eR := rfl

end Upper

/-! ## Lower maps (`ℚ/ℤ`-dual of the A-side positive Tate LES, `2-i ≥ 2` DISCRETE)

The two functoriality lower maps `ladderMapGrhoNonposPrimary` (`ρ`-rung) and
`ladderMapGpiNonposPrimary` (`π`-rung), and the connecting rung
`ladderMapG2NonposPrimary`.  Unlike the pos case (`ladderMapGrhoPos`, etc.), the
target degrees `2-i, 3-i ≥ 2` are DISCRETE, so the A-side `p`-part is the discrete
`AddCommGroup.primaryComponent` and each lower map is the topological `ℚ/ℤ`-dual
`ContinuousAddMonoidHom.compLeft QModZd φ` of the `primaryComponentMap` restriction
`φ` of the underlying A-side row/connecting map (continuous automatically since
`TateDisc` is discrete).  This is the mirror image of the non-primary `i ≤ 0` lower
maps `ladderMapGrho`/`Gpi`/`G2` (`GeneralBijectivityLadder`), taken on primary
components. -/

section Lower

/-- **Ladder lower functoriality map along `ρ`** (`dual:abstract`(ii) Step 3): the
topological `ℚ/ℤ`-dual `D(F,n)(p) → D(R,n)(p)` of the `primaryComponentMap`
restriction of the A-side row map `ρ_* = tateProfiniteMap R F ρ n`.  Instantiated as
`g₄ = ladderMapGrhoNonposPrimary ρ (2-i) p` and `g₁ = ladderMapGrhoNonposPrimary ρ (3-i) p`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower map g₄/g₁ = dual of ρ_* on primaryComponent)
noncomputable def ladderMapGrhoNonposPrimary {R F : Rep ℤ G} (ρ : R ⟶ F) (n : ℤ) (p : ℕ) :
    (↥(AddCommGroup.primaryComponent (TateDisc F n) p) →ₜ+ QModZd) →+
      (↥(AddCommGroup.primaryComponent (TateDisc R n) p) →ₜ+ QModZd) :=
  (ContinuousAddMonoidHom.compLeft QModZd
    ⟨primaryComponentMap
        (show TateDisc R n →+ TateDisc F n from (tateProfiniteMap R F ρ n).hom.toAddMonoidHom) p,
      continuous_of_discreteTopology⟩).toAddMonoidHom

/-- **Ladder lower functoriality map along `π`** (`dual:abstract`(ii) Step 3): the
topological `ℚ/ℤ`-dual `D(A,n)(p) → D(F,n)(p)` of the `primaryComponentMap`
restriction of the A-side row map `π_* = tateProfiniteMap F A π n`.  Instantiated as
`g₃ = ladderMapGpiNonposPrimary π (2-i) p`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower map g₃ = dual of π_* on primaryComponent)
noncomputable def ladderMapGpiNonposPrimary {F A : Rep ℤ G} (π : F ⟶ A) (n : ℤ) (p : ℕ) :
    (↥(AddCommGroup.primaryComponent (TateDisc A n) p) →ₜ+ QModZd) →+
      (↥(AddCommGroup.primaryComponent (TateDisc F n) p) →ₜ+ QModZd) :=
  (ContinuousAddMonoidHom.compLeft QModZd
    ⟨primaryComponentMap
        (show TateDisc F n →+ TateDisc A n from (tateProfiniteMap F A π n).hom.toAddMonoidHom) p,
      continuous_of_discreteTopology⟩).toAddMonoidHom

/-- **Ladder lower connecting map `g₂`** (`dual:abstract`(ii) Step 3): the
topological `ℚ/ℤ`-dual `D(R,3-i)(p) → D(A,2-i)(p)` of the `primaryComponentMap`
restriction of the A-side connecting map `δ_A = tateProfiniteδPosDisc … (2-i)`
recast along `(2-i)+1 = 3-i`, scaled by the connecting-rung sign
`(-1)^{|i-1|+1}` (absorbed here exactly as `ladderMapG2` at `m = i-1`, so the δ-rung
square reads `g₂ ∘ θ₂ = θ₃ ∘ f₂`; blueprint `cup:delta-both-tate` δ-move sign
`(-1)^{p+1}` at `p = i-1`, and `prop:profinite-cup-compat` (v'-α)).  `S.X₁ = R`,
`S.X₃ = A`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower connecting map g₂ = sign • dual δ_A, primary)
-- blueprint.tex prop:profinite-cup-compat (v'-α) sign; cup:delta-both-tate
noncomputable def ladderMapG2NonposPrimary (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    (p : ℕ) (i : ℤ) (hi : i ≤ 0) :
    (↥(AddCommGroup.primaryComponent (TateDisc S.X₁ (2 - (i - 1))) p) →ₜ+ QModZd) →+
      (↥(AddCommGroup.primaryComponent (TateDisc S.X₃ (2 - i)) p) →ₜ+ QModZd) :=
  ((-1 : ℤ) ^ ((i - 1).natAbs + 1)) •
    (ContinuousAddMonoidHom.compLeft QModZd
      ⟨primaryComponentMap
          (show TateDisc S.X₃ (2 - i) →+ TateDisc S.X₁ (2 - (i - 1)) from
            (tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ (2 - i) (by omega) ≫
              eqToHom (show tateProfinite S.X₁ ((2 - i) + 1) = tateProfinite S.X₁ (2 - (i - 1))
                from by rw [show (2 - i) + 1 = 2 - (i - 1) from by ring])).hom.toAddMonoidHom) p,
        continuous_of_discreteTopology⟩).toAddMonoidHom

omit [TotallyDisconnectedSpace G] in
/-- Evaluation of `ladderMapGrhoNonposPrimary`: precomposition with the
`primaryComponentMap` restriction of `ρ_*`. -/
theorem ladderMapGrhoNonposPrimary_apply_apply {R F : Rep ℤ G} (ρ : R ⟶ F) (n : ℤ) (p : ℕ)
    (φ : ↥(AddCommGroup.primaryComponent (TateDisc F n) p) →ₜ+ QModZd)
    (y : ↥(AddCommGroup.primaryComponent (TateDisc R n) p)) :
    ladderMapGrhoNonposPrimary ρ n p φ y
      = φ (primaryComponentMap
          ((tateProfiniteMap R F ρ n).hom.toAddMonoidHom : TateDisc R n →+ TateDisc F n)
            p y) := rfl

omit [TotallyDisconnectedSpace G] in
/-- Evaluation of `ladderMapGpiNonposPrimary`: precomposition with the
`primaryComponentMap` restriction of `π_*`. -/
theorem ladderMapGpiNonposPrimary_apply_apply {F A : Rep ℤ G} (π : F ⟶ A) (n : ℤ) (p : ℕ)
    (φ : ↥(AddCommGroup.primaryComponent (TateDisc A n) p) →ₜ+ QModZd)
    (y : ↥(AddCommGroup.primaryComponent (TateDisc F n) p)) :
    ladderMapGpiNonposPrimary π n p φ y
      = φ (primaryComponentMap
          ((tateProfiniteMap F A π n).hom.toAddMonoidHom : TateDisc F n →+ TateDisc A n)
            p y) := rfl

/-- Evaluation of `ladderMapG2NonposPrimary`: the connecting sign times the value of `φ` on
the `primaryComponentMap` restriction of the recast `δ_A`. -/
theorem ladderMapG2NonposPrimary_apply_apply (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    (p : ℕ) (i : ℤ) (hi : i ≤ 0)
    (φ : ↥(AddCommGroup.primaryComponent (TateDisc S.X₁ (2 - (i - 1))) p) →ₜ+ QModZd)
    (y : ↥(AddCommGroup.primaryComponent (TateDisc S.X₃ (2 - i)) p)) :
    ladderMapG2NonposPrimary S hSE hd₁ hd₂ hd₃ p i hi φ y
      = ((-1 : ℤ) ^ ((i - 1).natAbs + 1)) • φ (primaryComponentMap
          ((tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ (2 - i) (by omega) ≫
            eqToHom (show tateProfinite S.X₁ ((2 - i) + 1) = tateProfinite S.X₁ (2 - (i - 1))
              from by rw [show (2 - i) + 1 = 2 - (i - 1) from by ring])).hom.toAddMonoidHom :
            TateDisc S.X₃ (2 - i) →+ TateDisc S.X₁ (2 - (i - 1))) p y) := by
  rw [ladderMapG2NonposPrimary, AddMonoidHom.zsmul_apply]
  exact map_zsmul
    ({ toFun := fun ψ => ψ y, map_zero' := rfl, map_add' := fun _ _ => rfl } :
      (↥(AddCommGroup.primaryComponent (TateDisc S.X₃ (2 - i)) p) →ₜ+ QModZd) →+ QModZd) _ _

end Lower

/-! ## The `ℤ`-free `p`-part restriction bridge (`dual:abstract`(ii) Step 3, `i ≤ 0`)

The already-proved re-export `thetaLeZeroCts_bijective_free` (`dual-4-3-1`,
`FreeBijectivityNonpos.lean`) gives bijectivity of the **full** continuous adjoint
map `thetaLeZeroCts A C … eSrc` — a perfect duality between the whole COMPACT
profinite source `Ĥⁱ(G,Hom(A,C))` (`i ≤ 0`) and the continuous `ℚ/ℤ`-dual of the
whole DISCRETE torsion target `Ĥ²⁻ⁱ(G,A)`.  The five-lemma assembly of
`dual-5-1-3-5`, however, consumes the four outer corners as bijectivity of the
**`p`-primary restriction** `thetaLeZeroPrimaryMap A C … eSrc`, from the source
`p`-Sylow comap subgroup `(tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom`
onto the continuous dual of the target `p`-primary component
`AddCommGroup.primaryComponent (TateDisc A (2-i)) p`.

`thetaLeZeroPrimaryMap_bijective_free` bridges the two for a `ℤ`-free `A`: the
full-map bijection restricts to the `p`-parts because `thetaLeZeroCts` is a
perfect duality and the `p`-Sylow (source, profinite) / `p`-primary (target,
discrete) decomposition is functorial — the exact mirror (role-swapped) of the
pos-primary bridge `thetaGeTwoPrimaryMap_bijective_free`
(`GeneralBijectivityPosPrimary.lean`).  The two directions are genuinely distinct
arguments and are isolated as separate, strictly-smaller obligations, exactly as
in the pos case (where the injectivity/surjectivity cores were the independent
tasks `dual-5-2-2-4-1-1` / `dual-5-2-2-4-1-2`). -/

/-- **`p`-primary character extension with prime-to-`p` divisibility** (pure algebra;
the target-side extension step of the `i ≤ 0` `p`-primary surjectivity core).  For a
(discrete) torsion abelian group `Z`, a prime `p`, and a `ℚ/ℤ`-character `ψ` of the
`p`-primary component `Z(p) = AddCommGroup.primaryComponent Z p`, there is a
`ℚ/ℤ`-character `χ` of the whole `Z` that (a) restricts to `ψ` on `Z(p)`, and (b) is
`m`-divisible in the character group for every `m` coprime to `p` (`∃ χ', m • χ' = χ`).
Concretely `χ = ψ ∘ π_{Z(p)}` for the retraction `π_{Z(p)}` of a torsion group onto its
`p`-primary component (the complement being the prime-to-`p` torsion), so `χ` vanishes
on the prime-to-`p` primary components, and multiplication by `m` (coprime to `p`) is
an automorphism of the `p`-power-torsion group `Z(p)`.  This is the discrete-target
mirror of the profinite Pontryagin extension `qmodzd_extend_closed_subgroup` used in the
pos-primary surjectivity core.  Proved (`dual-5-1-3-4-2-1`) via the pure-algebra lemma
`PrimaryComponentExtension.exists_extension_pdivisible`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i≤0 p-primary target character extension, divisible)
theorem exists_qmodzd_extension_pdivisible {Z : Type*} [AddCommGroup Z]
    (htor : IsAddTorsion Z) {p : ℕ} (hp : p.Prime)
    (ψ : ↥(AddCommGroup.primaryComponent Z p) →+ QModZd) :
    ∃ χ : Z →+ QModZd,
      (∀ y : ↥(AddCommGroup.primaryComponent Z p), χ (y : Z) = ψ y) ∧
      ∀ m : ℕ, 0 < m → ¬ p ∣ m → ∃ χ' : Z →+ QModZd, m • χ' = χ :=
  PrimaryComponentExtension.exists_extension_pdivisible htor hp ψ

/-- **A character of a torsion group is determined off its `p`-primary part by
prime-to-`p` torsion.**  An additive map `χ` out of a torsion abelian group `Z` that
kills the `p`-primary component and kills every `m`-torsion element for each `m`
prime to `p` is zero: write the order `n = pᵃ·m` of `z`, then Bézout splits
`z = zp + zp'` with `pᵃ • zp = 0` and `m • zp' = 0`.  Extracted from
`thetaLeZeroPrimaryMap_injective_free` (the torsion splitting is pure algebra). -/
theorem apply_eq_zero_of_primaryComponent_of_coprime {Z Q F : Type*} [AddCommGroup Z]
    [AddCommGroup Q] [FunLike F Z Q] [AddMonoidHomClass F Z Q]
    (htor : IsAddTorsion Z) {p : ℕ} (hp : p.Prime) (χ : F)
    (hprim : ∀ z ∈ AddCommGroup.primaryComponent Z p, χ z = 0)
    (hcop : ∀ m : ℕ, 0 < m → ¬ p ∣ m → ∀ z : Z, m • z = 0 → χ z = 0) (z : Z) :
    χ z = 0 := by
  -- `z` is torsion; split its order into the `p`-part and the prime-to-`p` part.
  have hfin : IsOfFinAddOrder z := htor z
  set n := addOrderOf z with hndef
  have hn0 : n ≠ 0 := hfin.addOrderOf_pos.ne'
  have hn : n • z = 0 := addOrderOf_nsmul_eq_zero z
  set a := n.factorization p with hadef
  set m := ordCompl[p] n with hmdef
  have hmn : p ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm_pos : 0 < m := Nat.ordCompl_pos p hn0
  have hm_ndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hPM : (p : ℤ) ^ a * (m : ℤ) = (n : ℤ) := by exact_mod_cast hmn
  -- `p ^ a` and `m` are coprime (over `ℤ`), so Bézout writes `1 = s·pᵃ + t·m`.
  have hIC : IsCoprime ((p : ℤ) ^ a) (m : ℤ) := by
    have h := (Nat.isCoprime_iff_coprime).mpr
      (((hp.coprime_iff_not_dvd).mpr hm_ndvd).pow_left a)
    simpa using h
  obtain ⟨s, t, hst⟩ := hIC
  -- `z = zp + zp'` with `zp` `p`-power torsion and `zp'` prime-to-`p` torsion.
  have hnZ : (n : ℤ) • z = 0 := by rw [natCast_zsmul]; exact hn
  have hzsum : z = (t * (m : ℤ)) • z + (s * ((p : ℤ) ^ a)) • z := by
    rw [← add_zsmul,
      show t * (m : ℤ) + s * ((p : ℤ) ^ a) = 1 from by linear_combination hst, one_zsmul]
  have hzp_kill : ((p : ℤ) ^ a) • ((t * (m : ℤ)) • z) = 0 := by
    rw [smul_smul, show ((p : ℤ) ^ a) * (t * (m : ℤ)) = t * (n : ℤ) from by rw [← hPM]; ring,
      mul_zsmul, hnZ, smul_zero]
  have hzp'_kill : (m : ℤ) • ((s * ((p : ℤ) ^ a)) • z) = 0 := by
    rw [smul_smul, show (m : ℤ) * (s * ((p : ℤ) ^ a)) = s * (n : ℤ) from by rw [← hPM]; ring,
      mul_zsmul, hnZ, smul_zero]
  have hzp_mem : (t * (m : ℤ)) • z ∈ AddCommGroup.primaryComponent Z p := by
    rw [AddCommGroup.mem_primaryComponent]
    exact ⟨a, by rw [← natCast_zsmul, Nat.cast_pow]; exact hzp_kill⟩
  rw [hzsum, map_add, hprim _ hzp_mem,
    hcop m hm_pos hm_ndvd _ (by rw [← natCast_zsmul]; exact hzp'_kill), add_zero]

/-- **Injectivity core of the `ℤ`-free `p`-part restriction bridge**
(`dual:abstract`(ii) Step 3, `i ≤ 0`): the `p`-primary restriction
`thetaLeZeroPrimaryMap A C … eSrc` is injective for finitely generated `ℤ`-free
discrete `A`.  If a source class `x` in the profinite `p`-Sylow comap subgroup has
`thetaLeZeroPrimaryMap x = 0`, the full continuous character `Φ(↑x) =
thetaLeZeroCts(↑x)` vanishes on the discrete `p`-primary component of the target;
since `↑x` is pro-`p` (in the `p`-Sylow) it also annihilates the prime-to-`p`
primary components, so `Φ(↑x) = 0`, and injectivity of the full iso
`thetaLeZeroCts_bijective_free` forces `x = 0`.  Mirror (role-swapped) of
`thetaGeTwoPrimaryMap_injective_free`.  Proof deferred to `dual-5-1-3-4-1`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i≤0 ℤ-free p-part restriction bridge, injectivity core)
theorem thetaLeZeroPrimaryMap_injective_free (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (p : ℕ) (hp : p.Prime) (i : ℤ) (hi : i ≤ 0) (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hSrcπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlc i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eSrc (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlc i hi) U a) :
    Function.Injective (thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc) := by
  -- Length (~45 lines): the generic torsion splitting (order `pᵃ·m`, Bézout) is extracted
  -- to `apply_eq_zero_of_primaryComponent_of_coprime`; what remains is the Sylow
  -- divisibility transfer through `eSrc` and the final appeal to the full iso. No
  -- construction is at fault and the strategy is direct (not circular).
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  -- The discrete torsion target `Ĥ²⁻ⁱ(G,A)` is torsion (`2 - i ≥ 2 ≥ 1`).
  have htor : IsAddTorsion (TateDisc A (2 - i)) :=
    isTorsion_tateProfinite_general A (by omega : (1 : ℤ) ≤ 2 - i)
  -- The source `p`-Sylow divisibility of `↑x`: for every `m` coprime to `p`,
  -- `↑x = m • w` for some `w`.
  have hxdiv : ∀ m : ℕ, 0 < m → ¬ p ∣ m →
      ∃ w : Additive ↥(homRepProfiniteGrp A C hlc i hi),
        (↑x : Additive ↥(homRepProfiniteGrp A C hlc i hi)) = m • w := by
    intro m hm_pos hm_ndvd
    have hxmem : eSrc (↑x : Additive ↥(homRepProfiniteGrp A C hlc i hi))
        ∈ abelianProfinitePSylow p ↥(tateProfinite (homRep A C) i) := by
      have h := x.property
      rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom] at h
      exact h
    rw [mem_abelianProfinitePSylow] at hxmem
    obtain ⟨y, hy⟩ := hxmem m hm_pos hm_ndvd
    refine ⟨eSrc.symm y, ?_⟩
    apply eSrc.injective
    rw [map_nsmul, AddEquiv.apply_symm_apply, hy]
  -- The full continuous character `χ = θᵢ(↑x)` vanishes identically: it kills the
  -- `p`-primary component (`hx`) and, `↑x` being `m`-divisible, every `m`-torsion
  -- element for `m` prime to `p`.
  have hzero_all : ∀ z : TateDisc A (2 - i),
      thetaLeZeroCts A C fmC hCd i hi hlc eSrc (↑x) z = 0 := by
    refine apply_eq_zero_of_primaryComponent_of_coprime htor hp _ (fun zp hzp_mem => ?_)
      (fun m hm_pos hm_ndvd zp' hmzp' => ?_)
    · have h := DFunLike.congr_fun hx ⟨zp, hzp_mem⟩
      rw [thetaLeZeroPrimaryMap_apply_apply] at h
      simpa using h
    · obtain ⟨w, hw⟩ := hxdiv m hm_pos hm_ndvd
      have hχdiv : thetaLeZeroCts A C fmC hCd i hi hlc eSrc (↑x)
          = m • thetaLeZeroCts A C fmC hCd i hi hlc eSrc w := by
        rw [← thetaLeZeroCtsHom_apply, hw, map_nsmul, thetaLeZeroCtsHom_apply]
      rw [hχdiv, ContinuousAddMonoidHom.nsmul_apply, ← map_nsmul, hmzp', map_zero]
  -- `χ = 0`, so injectivity of the full iso `thetaLeZeroCts` forces `↑x = 0`.
  have hχ0 : thetaLeZeroCts A C fmC hCd i hi hlc eSrc (↑x) = 0 := by
    ext z; simpa using hzero_all z
  have hinj : Function.Injective (thetaLeZeroCts A C fmC hCd i hi hlc eSrc) :=
    (thetaLeZeroCts_bijective_free A C hA fmC hCd i hi hlc eSrc hSrcπ).1
  have hx0 : (↑x : Additive ↥(homRepProfiniteGrp A C hlc i hi)) = 0 := by
    apply hinj
    rw [hχ0, thetaLeZeroCts_map_zero]
  exact Subtype.ext (by simpa using hx0)

/-- **Surjectivity core of the `ℤ`-free `p`-part restriction bridge**
(`dual:abstract`(ii) Step 3, `i ≤ 0`): the `p`-primary restriction
`thetaLeZeroPrimaryMap A C … eSrc` is surjective for finitely generated `ℤ`-free
discrete `A`.  Every continuous character of the discrete `p`-primary component of
the target extends (by zero on the prime-to-`p` primary components) to a
continuous character of the whole discrete torsion target; its preimage under the
full iso `thetaLeZeroCts` lies in the source `p`-Sylow comap subgroup and
restricts back to the given character.  Mirror (role-swapped) of
`thetaGeTwoPrimaryMap_surjective_free`.  Proof deferred to `dual-5-1-3-4-2`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i≤0 ℤ-free p-part restriction bridge, surjectivity core)
theorem thetaLeZeroPrimaryMap_surjective_free (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (p : ℕ) (hp : p.Prime) (i : ℤ) (hi : i ≤ 0) (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hSrcπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlc i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eSrc (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlc i hi) U a) :
    Function.Surjective (thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc) := by
  -- Length (~45 lines): is it necessary? Yes — four short linear steps: extend `ψ`
  -- (already extracted: `exists_qmodzd_extension_pdivisible`), pull back along the full
  -- iso, check Sylow membership, restrict. Pointwise `nsmul` uses Mathlib's
  -- `ContinuousAddMonoidHom.nsmul_apply` / `AddMonoidHom.nsmul_apply`; no further general
  -- lemma to extract, constructions are the right ones, strategy not circular.
  classical
  intro ψ
  -- (1) The discrete target `TateDisc A (2-i)` (degree `2-i ≥ 2`) is torsion.
  have htor : IsAddTorsion (TateDisc A (2 - i)) :=
    isTorsion_tateProfinite_general (A := A) (by omega)
  -- (2) Extend `ψ` to a character `χ` of the whole discrete target, `m`-divisible for
  -- every `m` coprime to `p` (target-side mirror of the Pontryagin extension).
  obtain ⟨χ, hχres, hχdiv⟩ :=
    exists_qmodzd_extension_pdivisible htor hp ψ.toAddMonoidHom
  set χt : TateDisc A (2 - i) →ₜ+ QModZd := ⟨χ, continuous_of_discreteTopology⟩ with hχt
  -- (3) The full ℤ-free adjoint iso as an `AddEquiv`; pull `χt` back to a source class.
  have hbij : Function.Bijective ⇑(thetaLeZeroCtsHom A C fmC hCd i hi hlc eSrc) :=
    thetaLeZeroCts_bijective_free A C hA fmC hCd i hi hlc eSrc hSrcπ
  set e := AddEquiv.ofBijective (thetaLeZeroCtsHom A C fmC hCd i hi hlc eSrc) hbij with he
  set x' : Additive ↥(homRepProfiniteGrp A C hlc i hi) := e.symm χt with hx'
  -- (4) `x'` lies in the source `p`-Sylow comap subgroup: for `m` coprime to `p`,
  -- `χt = m • χ't` (from `hχdiv`), so `x' = e.symm χt = m • e.symm χ't` is `m`-divisible;
  -- pushed to the `Y`-side via `eSrc`, `m • (eSrc y) = eSrc x' ∈ tateHomRepPSylow`.
  have hmem : x' ∈ (tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom := by
    rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom]
    refine mem_abelianProfinitePSylow.mpr ?_
    intro m hm hpm
    obtain ⟨χ', hχ'⟩ := hχdiv m hm hpm
    set yy : Additive ↥(homRepProfiniteGrp A C hlc i hi) :=
      e.symm ⟨χ', continuous_of_discreteTopology⟩ with hyy
    have hmeq : (m • (⟨χ', continuous_of_discreteTopology⟩ : TateDisc A (2 - i) →ₜ+ QModZd))
        = χt := by
      ext z
      rw [ContinuousAddMonoidHom.nsmul_apply, hχt, ContinuousAddMonoidHom.coe_mk,
        ContinuousAddMonoidHom.coe_mk, ← AddMonoidHom.nsmul_apply, hχ']
    have hy : m • yy = x' := by
      calc m • yy
          = e.symm (m • (⟨χ', continuous_of_discreteTopology⟩ : TateDisc A (2 - i) →ₜ+ QModZd)) :=
            (map_nsmul e.symm m _).symm
        _ = e.symm χt := by rw [hmeq]
        _ = x' := hx'.symm
    exact ⟨eSrc yy, by rw [← map_nsmul eSrc m yy, hy]⟩
  -- (5) `x := ⟨x', hmem⟩` restricts back to `ψ`.
  refine ⟨⟨x', hmem⟩, ?_⟩
  ext y'
  rw [thetaLeZeroPrimaryMap_apply_apply]
  -- `thetaLeZeroCts … x' = e x' = χt`.
  have hex : thetaLeZeroCts A C fmC hCd i hi hlc eSrc x' = χt := by
    rw [← thetaLeZeroCtsHom_apply, ← AddEquiv.ofBijective_apply _ hbij, ← he, hx',
      e.apply_symm_apply]
  rw [hex, hχt, ContinuousAddMonoidHom.coe_mk, hχres, ContinuousAddMonoidHom.coe_toAddMonoidHom,
    AddMonoidHom.coe_ofClass]

/-- **`ℤ`-free `p`-part restriction bridge** (`dual:abstract`(ii) Step 3, `i ≤ 0`):
for a finitely generated `ℤ`-free discrete `A` the `p`-primary restriction
`thetaLeZeroPrimaryMap A C … eSrc` is bijective.  Combines the injectivity core
(`thetaLeZeroPrimaryMap_injective_free`) and the surjectivity core
(`thetaLeZeroPrimaryMap_surjective_free`) via `Function.Bijective = Injective ∧
Surjective`.  Mirror (role-swapped) of `thetaGeTwoPrimaryMap_bijective_free`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i≤0 ℤ-free p-part restriction bridge)
theorem thetaLeZeroPrimaryMap_bijective_free (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (p : ℕ) (hp : p.Prime) (i : ℤ) (hi : i ≤ 0) (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hSrcπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlc i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eSrc (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlc i hi) U a) :
    Function.Bijective (thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc) :=
  ⟨thetaLeZeroPrimaryMap_injective_free A C hA fmC hCd p hp i hi hlc eSrc hSrcπ,
    thetaLeZeroPrimaryMap_surjective_free A C hA fmC hCd p hp i hi hlc eSrc hSrcπ⟩

/-! ## Vertical maps (restricted `p`-primary pairing maps `thetaLeZeroPrimaryMap`) -/

namespace ThetaResolutionVerticalsNonposPrimary

variable {C : Rep ℤ G} {fmC : FormationModule C} {hCd : IsDiscrete C}
  {p : ℕ} {i : ℤ} {hi : i ≤ 0} {A F R : Rep ℤ G} [Module.Finite ℤ A]
  [Module.Finite ℤ F] [Module.Free ℤ F] [Module.Finite ℤ R] [Module.Free ℤ R]
  (V : ThetaResolutionVerticalsNonposPrimary C fmC hCd p i hi A F R)

/-- **Middle vertical `θ₃ = θ(A)(p)`** (`dual:abstract`(ii) Step 3): the restricted
`p`-primary pairing map `Θ^i(Hom(A,C))(p) → D(A,2-i)(p)`, DEFINITIONALLY equal to
`thetaLeZeroPrimaryMap A C fmC hCd p i hi V.hlcA V.eSrcA` (so the final
`middle_bijective` of the assembly transfers to `dual-5-1`'s target). -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (middle vertical θ(A)(p))
noncomputable def ladderThetaANonposPrimary :
    ↥((tateHomRepPSylow A C p i).comap V.eSrcA.toAddMonoidHom) →+
      (↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p) →ₜ+ QModZd) :=
  thetaLeZeroPrimaryMap A C fmC hCd p i hi V.hlcA V.eSrcA

/-- **Outer vertical `θ(F)(p)`** (`dual:abstract`(ii) Step 3, `ℤ`-free corner): the
restricted `p`-primary pairing map `Θ^i(Hom(F,C))(p) → D(F,2-i)(p)`, read through
the incarnation `eSrcF`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (outer vertical θ(F)(p))
noncomputable def ladderThetaFNonposPrimary :
    ↥((tateHomRepPSylow F C p i).comap V.eSrcF.toAddMonoidHom) →+
      (↥(AddCommGroup.primaryComponent (TateDisc F (2 - i)) p) →ₜ+ QModZd) :=
  thetaLeZeroPrimaryMap F C fmC hCd p i hi V.hlcF V.eSrcF

/-- **Outer vertical `θ(R)(p)`** (`dual:abstract`(ii) Step 3, `ℤ`-free corner): the
restricted `p`-primary pairing map `Θ^i(Hom(R,C))(p) → D(R,2-i)(p)`, read through
the incarnation `eSrcR`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3 (outer vertical θ(R)(p))
noncomputable def ladderThetaRNonposPrimary :
    ↥((tateHomRepPSylow R C p i).comap V.eSrcR.toAddMonoidHom) →+
      (↥(AddCommGroup.primaryComponent (TateDisc R (2 - i)) p) →ₜ+ QModZd) :=
  thetaLeZeroPrimaryMap R C fmC hCd p i hi V.hlcR V.eSrcR

/-- Evaluation of `ladderThetaANonposPrimary`: `thetaLeZeroCts` on the coercions. -/
theorem ladderThetaANonposPrimary_apply_apply
    (u : ↥((tateHomRepPSylow A C p i).comap V.eSrcA.toAddMonoidHom))
    (y : ↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p)) :
    V.ladderThetaANonposPrimary u y
      = thetaLeZeroCts A C fmC hCd i hi V.hlcA V.eSrcA (↑u) (↑y) := rfl

/-- Evaluation of `ladderThetaFNonposPrimary`: `thetaLeZeroCts` on the coercions. -/
theorem ladderThetaFNonposPrimary_apply_apply
    (u : ↥((tateHomRepPSylow F C p i).comap V.eSrcF.toAddMonoidHom))
    (y : ↥(AddCommGroup.primaryComponent (TateDisc F (2 - i)) p)) :
    V.ladderThetaFNonposPrimary u y
      = thetaLeZeroCts F C fmC hCd i hi V.hlcF V.eSrcF (↑u) (↑y) := rfl

/-- Evaluation of `ladderThetaRNonposPrimary`: `thetaLeZeroCts` on the coercions. -/
theorem ladderThetaRNonposPrimary_apply_apply
    (u : ↥((tateHomRepPSylow R C p i).comap V.eSrcR.toAddMonoidHom))
    (y : ↥(AddCommGroup.primaryComponent (TateDisc R (2 - i)) p)) :
    V.ladderThetaRNonposPrimary u y
      = thetaLeZeroCts R C fmC hCd i hi V.hlcR V.eSrcR (↑u) (↑y) := rfl

/-! ## The corner-bijectivity facts (`ℤ`-free corner iso, `p`-primary restriction)

The two outer verticals `θ(F)(p)`, `θ(R)(p)` over the `ℤ`-free corners `F`, `R`
are bijective by the `ℤ`-free `p`-part restriction bridge
`thetaLeZeroPrimaryMap_bijective_free` applied at the `ℤ`-free `F`/`R`-corner
(`Module.Free ℤ F`/`R`, `V.hFd`/`V.hRd`).  The `dual-5-1-3-5` FiveLemmaLadder
assembly instantiates the bundle at degree `i` (for `θ₄`, `θ₅`) and at degree
`i-1` (for `θ₁`, `θ₂`), giving the four corner bijectivities `bij₁/bij₂/bij₄/bij₅`.
Mirror (role-swapped) of the pos-primary `ladderThetaFPos_bijective_primary` /
`ladderThetaRPos_bijective_primary`. -/

/-- **The `F`-corner `p`-primary vertical is bijective** (`dual:abstract`(ii)
Step 3, `ℤ`-free corner, `i ≤ 0`): the restricted map `V.ladderThetaFNonposPrimary`
(`= thetaLeZeroPrimaryMap F C … V.eSrcF`) is bijective.  This is the `p`-part
restriction bridge `thetaLeZeroPrimaryMap_bijective_free` applied at the `ℤ`-free
`F`-corner.  Consumed by the `dual-5-1-3-5` FiveLemmaLadder as the corner
bijectivities `bij₄` (degree `i`, θ₄) and `bij₁` (degree `i-1`, θ₁). -/
-- blueprint.tex dual:abstract (ii) Step 3 (i≤0 F-corner p-primary vertical bijective)
theorem ladderThetaFNonposPrimary_bijective (hp : p.Prime) :
    Function.Bijective (V.ladderThetaFNonposPrimary) :=
  thetaLeZeroPrimaryMap_bijective_free F C V.hFd fmC hCd p hp i hi V.hlcF V.eSrcF V.hSrcπF

/-- **The `R`-corner `p`-primary vertical is bijective** (`dual:abstract`(ii)
Step 3, `ℤ`-free corner, `i ≤ 0`): the restricted map `V.ladderThetaRNonposPrimary`
(`= thetaLeZeroPrimaryMap R C … V.eSrcR`) is bijective.  This is the `p`-part
restriction bridge `thetaLeZeroPrimaryMap_bijective_free` applied at the `ℤ`-free
`R`-corner.  Consumed by the `dual-5-1-3-5` FiveLemmaLadder as the corner
bijectivities `bij₅` (degree `i`, θ₅) and `bij₂` (degree `i-1`, θ₂). -/
-- blueprint.tex dual:abstract (ii) Step 3 (i≤0 R-corner p-primary vertical bijective)
theorem ladderThetaRNonposPrimary_bijective (hp : p.Prime) :
    Function.Bijective (V.ladderThetaRNonposPrimary) :=
  thetaLeZeroPrimaryMap_bijective_free R C V.hRd fmC hCd p hp i hi V.hlcR V.eSrcR V.hSrcπR

end ThetaResolutionVerticalsNonposPrimary

end TateCohomology
