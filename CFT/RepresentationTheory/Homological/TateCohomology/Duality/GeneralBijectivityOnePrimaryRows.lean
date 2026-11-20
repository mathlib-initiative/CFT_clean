/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimary


/-!
# Upper-row ladder maps of the `i = 1` seam `p`-primary five lemma (`dual-5-3-1-1-1-2`)

Task `dual-5-3-1-1-1-2` — child 2/3 of the `i = 1` seam `p`-primary ladder-defs
task `dual-5-3-1-1-1`.  The **upper-row** maps of the seam (`i = 1`) `p`-primary
five-lemma ladder (blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3,
degree `i = 1`): the `p`-part level-compact Tate LES (`cf:tate-les-lc`(iii),
`CFT/ClassFormations/TateLESStatementPPart.lean`) of the dual sequence
`groupCohomology.dualSC SA C`, restricted to the `p`-primary components at the seam degrees
`0`, `1`.  Analog of `GeneralBijectivityPosPrimary`'s
`ladderMapF1Pos/F3Pos/F4Pos` (same-degree) and `ladderMapF2Pos` (connecting), but
at the seam.

Everything here is over a **generic** `LevelCompactSES` `S` (as in the free
ladder `GeneralBijectivityLadder`), so this module is independent of child 1's
`θ`-vertical bundle `ThetaResolutionVerticalsOne`; the seam degree-`0`
incarnations are threaded as explicit parameters (as `pSylowComapCtsMap` and
`ladderMapF2Pos` do).

## The seam subtlety (why this is not `…Pos` at `i = 1`)

The five columns of the middle-degree-`1` five lemma straddle the seam
`Ĥ⁰ → Ĥ¹`: the two outer `θ`-verticals `θ₁`, `θ₂` sit at degree `0` — the
`i ≤ 0` regime, where the **source** `Ĥ⁰(G, Hom(-,C))` is **profinite**
(`thetaLeZeroPrimaryMap`, `CFT/Duality/PrimaryComponentPackaging.lean`), so its
`p`-part is the `p`-Sylow closed subgroup
`(abelianProfinitePSylow p …).comap eSrc.toAddMonoidHom`, *not* the discrete
`AddCommGroup.primaryComponent`.  The three inner verticals `θ₃`, `θ₄`, `θ₅` sit
at degree `1` — discrete torsion (`thetaOnePrimaryMap`,
`CFT/Duality/PrimaryComponentOneIso.lean`), so their `p`-part is
`AddCommGroup.primaryComponent`.  Hence the upper row genuinely *mixes* a
profinite `p`-Sylow node (degree `0`) with discrete `primaryComponent` nodes
(degree `1`), and the connecting rung `f₂` crosses that seam.

Because `C` is `p`-divisible and — via the `dual-5-1-2` reduction — the torsion of
`A` is confined to `p`-torsion, `Ext¹_ℤ(A,C) = 0`, so the global dual sequence
`0 → Hom(A,C) → Hom(F,C) → Hom(R,C) → 0` is SHORT EXACT; that short-exactness
(threaded as the parameter `hSE`) is exactly what makes the degree-`0 → 1`
connecting map `f₂` well-defined at the seam.

## This module (`dual-5-3-1-1-1-2`, defs)

* **`ladderMapF1One`** — the degree-`0` same-degree upper map
  `Θ⁰(B₂)(p) → Θ⁰(B₃)(p)` on the profinite `p`-Sylow comap subgroups, the
  restriction of `S.mapj 0` (`= tateProfiniteProfiniteGrpMap S.j 0`), reusing
  `pSylowComapCtsMap` (`GeneralBijectivityPosPrimary`).  Sorry-free.
* **`ladderMapF2One`** — the connecting upper map
  `Θ⁰(B₃)(p) → Θ¹(B₁)(p)` that extends across the seam `Ĥ⁰ → Ĥ¹`: the
  `p`-primary restriction of the unbounded seam connecting map
  `tateδUnbounded … 0` recast along `0 + 1 = 1`, from the profinite degree-`0`
  `p`-Sylow comap subgroup into the discrete degree-`1`
  `AddCommGroup.primaryComponent`.  The well-definedness membership fact (`p`
  prime) is discharged (`dual-5-3-1-1-1-2-1`) via the general-`k` seam crux
  `tateδ0Gen_pSylow_mem_primaryComponent` (`cf:tate-les-lc`(iii)): at a
  prime-to-`p` finite layer the image of `δ⁰` is an inflation annihilated by a
  `p`-power, upgrading `p`-Sylow divisibility to genuine `p`-power torsion.
* **`ladderMapF3One`/`ladderMapF4One`** — the degree-`1` same-degree upper maps
  `Θ¹(B₁)(p) → Θ¹(B₂)(p)` and `Θ¹(B₂)(p) → Θ¹(B₃)(p)`, the discrete
  `AddCommGroup.primaryComponent` `primaryComponentMap` restrictions of
  `S.mapι 1` / `S.mapj 1`.  These seam degree-`1` same-degree nodes coincide with
  the generic-`i` pos maps `ladderMapF3Pos`/`ladderMapF4Pos` at `i = 1` and are
  named re-exports of them (reuse, not redefinition).

Blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3 (`p`-primary five lemma,
`i = 1` seam; upper row); `cf:tate-les-lc`(iii) (`p`-part level-compact Tate LES).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

section Upper

variable {B₁ B₂ B₃ : Rep ℤ G} (S : LevelCompactSES B₁ B₂ B₃) (p : ℕ)

/-! ## Degree-`0` same-degree upper map on the profinite `p`-Sylow comaps -/

-- blueprint.tex dual:abstract (ii) Step 3 (seam upper map f₁ = (mapj 0)(p) on p-Sylow, i = 1)
-- blueprint.tex cf:tate-les-lc (iii) (p-part level-compact Tate LES)
/-- **Seam ladder upper map `f₁`** (`dual:abstract`(ii) Step 3, `i = 1`): the
degree-`0` same-degree map `Θ⁰(B₂)(p) → Θ⁰(B₃)(p)` of the `p`-part level-compact
Tate LES.  Because degree `0` sits in the `i ≤ 0` regime the source `Ĥ⁰` is
profinite, so the `p`-part is the `p`-Sylow comap subgroup; the underlying
five-lemma map is the restriction of the coefficient functoriality map
`S.mapj 0 = tateProfiniteMap B₂ B₃ S.j 0`, well-defined on `p`-Sylow parts by
`map_mem_pSylow`.  (No profinite/`Module.Finite` structure is needed: the source
incarnations `eSrc₂`/`eSrc₃` — which for the dual sequence are the
`homRepProfiniteGrp` incarnations that `thetaLeZeroPrimaryMap` consumes — are
threaded as arbitrary group equivalences onto the degree-`0` profinite Tate
groups, so this stays independent of the child-1 bundle.) -/
-- The `eSrc` incarnations are required only to be `AddGroup`s (not `AddCommGroup`s):
-- the seam `ThetaResolutionVerticalsOne` bundle fields `eSrc0F`/`eSrc0R`
-- (`GeneralBijectivityOnePrimary.lean`) have domain `Additive ↥(homRepProfiniteGrp · C …)`,
-- whose profinite carrier is registered only as a (non-commutative) `Group`, so
-- `Additive` of it carries only an `AddGroup` instance — no `AddCommGroup` is
-- synthesizable.  `AddGroup` is all this definition needs (`AddSubgroup.comap`,
-- `AddEquiv.toAddMonoidHom`), and `AddCommGroup` consumers (e.g. the exact-row
-- lemmas of `GeneralBijectivityOnePrimaryExactRows.lean`) still pass since
-- `AddCommGroup` extends `AddGroup`.  Requiring `AddCommGroup` here was an
-- instance over-constraint that blocked accepting the bundle fields (task
-- `dual-5-3-1-1-3-2-2`).
noncomputable def ladderMapF1One {H₂ H₃ : Type} [AddGroup H₂] [AddGroup H₃]
    (eSrc₂ : H₂ ≃+ ↥(tateProfinite B₂ 0)) (eSrc₃ : H₃ ≃+ ↥(tateProfinite B₃ 0)) :
    ↥((abelianProfinitePSylow p ↥(tateProfinite B₂ 0)).comap eSrc₂.toAddMonoidHom) →+
      ↥((abelianProfinitePSylow p ↥(tateProfinite B₃ 0)).comap eSrc₃.toAddMonoidHom) :=
  (eSrc₃.symm.toAddMonoidHom.comp
      ((S.mapj 0).hom.toAddMonoidHom.comp
        (eSrc₂.toAddMonoidHom.comp
          ((abelianProfinitePSylow p ↥(tateProfinite B₂ 0)).comap
            eSrc₂.toAddMonoidHom).subtype))).codRestrict
    ((abelianProfinitePSylow p ↥(tateProfinite B₃ 0)).comap eSrc₃.toAddMonoidHom)
    (fun x => by
      rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.coe_comp,
        AddMonoidHom.coe_comp, AddMonoidHom.coe_comp, Function.comp_apply, Function.comp_apply,
        Function.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.apply_symm_apply, AddSubgroup.coe_subtype]
      exact map_mem_pSylow (S.mapj 0) p (AddSubgroup.mem_comap.mp x.property))

omit [TotallyDisconnectedSpace G] in
/-- **Value of `ladderMapF1One`** (definitional; the consumer API for the
`codRestrict`): `↑(f₁ x) = eSrc₃⁻¹ ((S.mapj 0) (eSrc₂ ↑x))`. -/
theorem ladderMapF1One_coe {H₂ H₃ : Type} [AddGroup H₂] [AddGroup H₃]
    (eSrc₂ : H₂ ≃+ ↥(tateProfinite B₂ 0)) (eSrc₃ : H₃ ≃+ ↥(tateProfinite B₃ 0))
    (x : ↥((abelianProfinitePSylow p ↥(tateProfinite B₂ 0)).comap eSrc₂.toAddMonoidHom)) :
    (ladderMapF1One S p eSrc₂ eSrc₃ x : H₃) = eSrc₃.symm ((S.mapj 0).hom (eSrc₂ (x : H₂))) :=
  rfl

/-! ## Seam connecting upper map `Ĥ⁰ → Ĥ¹` -/

-- blueprint.tex dual:abstract (ii) Step 3 (seam connecting map f₂ = δ⁰(p) recast to degree 1)
-- blueprint.tex cf:tate-les-lc (iii) (p-part level-compact Tate LES, connecting map)
/-- **Seam ladder upper map `f₂` (connecting)** (`dual:abstract`(ii) Step 3,
`i = 1`): the connecting map `Θ⁰(B₃)(p) → Θ¹(B₁)(p)` of the `p`-part
level-compact Tate LES that extends **across the seam** `Ĥ⁰ → Ĥ¹`.  It is the
`p`-primary restriction of the unbounded seam connecting map
`tateδUnbounded … 0` (recast along `0 + 1 = 1`), from the profinite degree-`0`
`p`-Sylow comap subgroup into the discrete degree-`1`
`AddCommGroup.primaryComponent`.  Because `LevelCompactSES` does not store the
short-exactness datum, `hSE` is threaded as a parameter (as in `ladderMapF2Pos`);
this is exactly the `Ext¹ = 0` short-exactness of the divisible dual sequence that
makes the seam connecting map well-defined.

The membership obligation — that the image of a `p`-Sylow class under the
connecting map lies in the `p`-primary component — is discharged
(`dual-5-3-1-1-1-2-1`) by the general-`k` seam crux
`tateδ0Gen_pSylow_mem_primaryComponent`: at a prime-to-`p` finite layer `U`,
`δ⁰(x)` is the inflation of an `N`-multiple of a layer class annihilated by
`#(G/U) = N·pᵏ`, so `pᵏ · δ⁰(x) = 0`.  This finite-layer torsion step (needs `p`
prime) avoids the Prüfer pathology separating the profinite `p`-Sylow from
`AddCommGroup.primaryComponent`. -/
-- `AddGroup H₃` (not `AddCommGroup`) for the same reason as `ladderMapF1One`:
-- the bundle field `eSrc0R` domain `Additive ↥(homRepProfiniteGrp R C …)` only
-- carries `AddGroup` (task `dual-5-3-1-1-3-2-2`).
-- Transparent wrapper (`codRestrict` of the known recast connecting composite; the membership
-- argument is a proof), tagged so consumers see through it at `.implicit` (as `ladderMapF2Pos`).
@[implicit_reducible]
noncomputable def ladderMapF2One {H₃ : Type} [AddGroup H₃] [Fact p.Prime]
    (hSE : (ShortComplex.mk S.i S.j S.hij).ShortExact)
    (eSrc₃ : H₃ ≃+ ↥(tateProfinite B₃ 0)) :
    ↥((abelianProfinitePSylow p ↥(tateProfinite B₃ 0)).comap eSrc₃.toAddMonoidHom) →+
      AddCommGroup.primaryComponent (↥(tateProfinite B₁ 1)) p :=
  (((tateδUnbounded S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA'' S.hi S.hj S.hUN hSE 0 ≫
        eqToHom (by norm_num)).hom.toAddMonoidHom).comp
      (eSrc₃.toAddMonoidHom.comp
        ((abelianProfinitePSylow p ↥(tateProfinite B₃ 0)).comap
          eSrc₃.toAddMonoidHom).subtype)).codRestrict
    (AddCommGroup.primaryComponent (↥(tateProfinite B₁ 1)) p)
    (fun x => by
      have hp : p.Prime := Fact.out
      -- `eSrc₃ x` lies in the degree-`0` profinite `p`-Sylow.
      have hmem : eSrc₃ (x : H₃) ∈
          abelianProfinitePSylow p (↥(tateProfinite B₃ 0)) :=
        AddSubgroup.mem_comap.mp x.property
      -- The `n = 0` component of `tateδUnbounded`, recast along `0 + 1 = 1`, is the
      -- degree-`0` seam connecting map `tateδ0Gen` (the leading/trailing `eqToHom`
      -- casts cancel).
      have hmap : (tateδUnbounded S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
            S.hi S.hj S.hUN hSE 0 ≫ eqToHom (by norm_num))
          = tateδ0Gen S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
              S.hi S.hj S.hUN hSE := by
        rw [tateδUnbounded, dite_eq_right (by norm_num), dite_eq_left rfl]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      -- The seam-map well-definedness crux (`tateδ0Gen_pSylow_mem_primaryComponent`,
      -- `cf:tate-les-lc`(iii)): the finite-layer torsion argument that upgrades the
      -- `p`-Sylow divisibility of `eSrc₃ x` to genuine `p`-power torsion of its image.
      have hkey := tateδ0Gen_pSylow_mem_primaryComponent S.i S.j S.hij S.hexact
        S.hmono S.hA' S.hA S.hA'' S.hi S.hj S.hUN hSE p hp
        (eSrc₃ (x : H₃)) hmem
      simpa only [AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
        AddEquiv.coe_toAddMonoidHom, LinearMap.toAddMonoidHom_coe, hmap] using hkey)

/-- **Value of `ladderMapF2One`** (definitional; the consumer API for the
`codRestrict`): `↑(f₂ x)` is the recast seam connecting map applied to `eSrc₃ ↑x`. -/
theorem ladderMapF2One_coe {H₃ : Type} [AddGroup H₃] [Fact p.Prime]
    (hSE : (ShortComplex.mk S.i S.j S.hij).ShortExact)
    (eSrc₃ : H₃ ≃+ ↥(tateProfinite B₃ 0))
    (x : ↥((abelianProfinitePSylow p ↥(tateProfinite B₃ 0)).comap eSrc₃.toAddMonoidHom)) :
    (ladderMapF2One S p hSE eSrc₃ x : ↥(tateProfinite B₁ 1))
      = (tateδUnbounded S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA'' S.hi S.hj S.hUN hSE 0 ≫
          eqToHom (by norm_num)).hom (eSrc₃ (x : H₃)) :=
  rfl

/-- **Value of `ladderMapF2One`, through `tateδ0Gen`**: the recast degree-`0`
component of `tateδUnbounded` is the seam connecting map `tateδ0Gen`. -/
theorem ladderMapF2One_coe_eq_tateδ0Gen {H₃ : Type} [AddGroup H₃] [Fact p.Prime]
    (hSE : (ShortComplex.mk S.i S.j S.hij).ShortExact)
    (eSrc₃ : H₃ ≃+ ↥(tateProfinite B₃ 0))
    (x : ↥((abelianProfinitePSylow p ↥(tateProfinite B₃ 0)).comap eSrc₃.toAddMonoidHom)) :
    (ladderMapF2One S p hSE eSrc₃ x : ↥(tateProfinite B₁ 1))
      = (tateδ0Gen S.i S.j S.hij S.hexact S.hmono S.hA' S.hA S.hA''
          S.hi S.hj S.hUN hSE).hom (eSrc₃ (x : H₃)) := by
  rw [ladderMapF2One_coe, tateδUnbounded_zero, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-! ## Degree-`1` same-degree upper maps (discrete `p`-primary components)

The seam degree-`1` same-degree nodes are discrete torsion, so their `p`-part is
`AddCommGroup.primaryComponent` and the maps are `primaryComponentMap`
restrictions of `S.mapι 1` / `S.mapj 1`.  These coincide with the generic-`i` pos
maps `ladderMapF3Pos`/`ladderMapF4Pos` instantiated at `i = 1`; we name them here
as seam re-exports (reuse, not redefinition). -/

-- blueprint.tex dual:abstract (ii) Step 3 (seam upper map f₃ = (mapι 1)(p), i = 1)
/-- **Seam ladder upper map `f₃`** (`dual:abstract`(ii) Step 3, `i = 1`): the
degree-`1` same-degree map `Θ¹(B₁)(p) → Θ¹(B₂)(p)`, the discrete
`AddCommGroup.primaryComponent` restriction of `S.mapι 1`.  Seam re-export of the
generic pos map `ladderMapF3Pos S p 1`. -/
@[implicit_reducible]
noncomputable def ladderMapF3One :
    AddCommGroup.primaryComponent (↥(tateProfinite B₁ 1)) p →+
      AddCommGroup.primaryComponent (↥(tateProfinite B₂ 1)) p :=
  ladderMapF3Pos S p 1

-- blueprint.tex dual:abstract (ii) Step 3 (seam upper map f₄ = (mapj 1)(p), i = 1)
/-- **Seam ladder upper map `f₄`** (`dual:abstract`(ii) Step 3, `i = 1`): the
degree-`1` same-degree map `Θ¹(B₂)(p) → Θ¹(B₃)(p)`, the discrete
`AddCommGroup.primaryComponent` restriction of `S.mapj 1`.  Seam re-export of the
generic pos map `ladderMapF4Pos S p 1`. -/
@[implicit_reducible]
noncomputable def ladderMapF4One :
    AddCommGroup.primaryComponent (↥(tateProfinite B₂ 1)) p →+
      AddCommGroup.primaryComponent (↥(tateProfinite B₃ 1)) p :=
  ladderMapF4Pos S p 1

end Upper

end TateCohomology
