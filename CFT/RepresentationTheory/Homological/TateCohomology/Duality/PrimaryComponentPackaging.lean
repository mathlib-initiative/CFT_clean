/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponent

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalIsoPackaging

public import Mathlib.Topology.Algebra.Group.CompactOpen

/-!
# Part 10: `p`-primary topological-iso packaging for `θᵢ`, `i ≤ 0` (`dual:abstract` (ii))

This module is the **topology-plumbing half** of the reduction of
`thetaLeZeroPrimary_topological_iso` (`dual-5-1`, now assembled in
`CFT/Duality/GeneralBijectivityNonposPrimaryAssembly.lean`), the `i ≤ 0`
(compact → compact) `p`-primary regime of
`dual:abstract`(ii) / `dual:ii-content`.  It is the `p`-primary analogue of the
part-(i) packaging `thetaLeZero_iso_of_continuous_bijective`
(`CFT/Duality/TopologicalIsoPackaging.lean`), restricted to `p`-primary components.
The algebraic (five-lemma) half is `dual-5-1-3`; the parent `dual-5-1` glues the two.

## Contents

1. `compactSpace_comap_tateHomRepPSylow` — the source `p`-part
   `↥((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom)` is a `CompactSpace`.
   It is a **closed** subgroup of the compact profinite source
   `Additive ↥(homRepProfiniteGrp A C hlc i hi)`
   (`isClosed_comap_tateHomRepPSylow`).  Crucially `eSrc` is a **bare** `≃+` (the
   `ProfiniteGrp` incarnation carries only `AddGroup`, per the dual-2-4 GOTCHA), so
   closedness is *not* transported through continuity of `eSrc`.  Instead the comap
   is identified *intrinsically* on the source with the intersection
   `⋂_{p ∤ m} m • (source)` of the closed images of the continuous
   multiplication-by-`m` maps — using only that `eSrc` is an additive bijection
   (`abelianProfinitePSylow p X = ⋂_{p∤m} m•X` pulls back along any `≃+`).

2. `thetaLeZeroPrimaryMap` — the restricted continuous pairing map
   `f : ↥((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom) →+
      (↥(primaryComponent (TateDisc A (2-i)) p) →ₜ+ QModZd)`,
   `f x = (thetaLeZeroCts … ↑x).comp ι` with `ι` the subtype-inclusion continuous
   hom of the `p`-primary component.  Additivity is free (it is a composite of
   `AddMonoidHom`s); its continuity `thetaLeZeroPrimaryMap_continuous` follows from
   forward continuity of `θᵢ` (`dual-1-3-1`, taken as the hypothesis `hcont`, exactly
   as in the part-(i) packaging) composed with continuity of precomposition
   `g ↦ g.comp ι` (`ContinuousAddMonoidHom.compLeft`).

3. `thetaLeZeroPrimary_iso_of_bijective` — given `Function.Bijective f`, produce the
   `≃ₜ+` with the pairing-compatibility conjunct, via
   `exists_continuousAddEquiv_of_continuous_bijective` (CompactSpace source from (1),
   `T2Space` target).

## Reuse (do not redefine)

* `exists_continuousAddEquiv_of_continuous_bijective` : `TateCohomology`
  (`TopologicalIsoPackaging.lean`, the compact → Hausdorff packaging core).
* `thetaLeZeroCts` / `thetaLeZeroCtsHom` and their additivity/continuity API :
  `TateCohomology.TopologicalDual`.
* `tateHomRepPSylow`, `abelianProfinitePSylow`, `mem_abelianProfinitePSylow` :
  `TateCohomology.PrimaryComponent` / `ClassFieldTheory.ProfinitePSylow`.
* `ContinuousAddMonoidHom.compLeft` / `.comp` : Mathlib.
-/

@[expose] public section

open ClassFieldTheory ContinuousCohomology
open CategoryTheory CategoryTheory.Limits

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]

/-! ### The source `p`-part is compact -/

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] in
/-- **The source `p`-Sylow comap subgroup is closed** (`dual:ii-content`, `i ≤ 0`).
`(tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom` — the pullback along the bare
incarnation `≃+` `eSrc` of the `p`-Sylow subgroup `X(p) = ⋂_{p∤m} m•X` of the
compact profinite target `Ĥⁱ(G,Hom(A,C))` — is a **closed** subgroup of the compact
profinite source `Additive ↥(homRepProfiniteGrp A C hlc i hi)`.

Because `eSrc` is only a bare `≃+` (the `ProfiniteGrp` incarnation carries no
`AddCommGroup`, dual-2-4 GOTCHA), closedness cannot be transported through continuity
of `eSrc`.  Instead we identify the comap *intrinsically* on the source: for an
additive bijection `eSrc`, `a ∈ (⋂_{p∤m} m•X).comap eSrc ↔ ∀ p∤m, a ∈ m•(source)`,
i.e. the comap set equals `⋂_{p∤m} range (a ↦ m • a)`.  Each `range (a ↦ m•a)` is the
image of the compact source under the continuous multiplication-by-`m` map, hence
closed (source Hausdorff); an intersection of closed sets is closed. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (source p-part closed, i ≤ 0)
theorem isClosed_comap_tateHomRepPSylow (p : ℕ) (i : ℤ) (hi : i ≤ 0)
    (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i)) :
    IsClosed (((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom :
      AddSubgroup (Additive ↥(homRepProfiniteGrp A C hlc i hi))) :
      Set (Additive ↥(homRepProfiniteGrp A C hlc i hi))) := by
  have hset : (((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom :
        AddSubgroup (Additive ↥(homRepProfiniteGrp A C hlc i hi))) :
        Set (Additive ↥(homRepProfiniteGrp A C hlc i hi)))
      = ⋂ m : {m : ℕ // 0 < m ∧ ¬ p ∣ m},
          Set.range (fun z : Additive ↥(homRepProfiniteGrp A C hlc i hi) => m.val • z) := by
    ext a
    simp only [SetLike.mem_coe, AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom,
      tateHomRepPSylow, mem_abelianProfinitePSylow, Set.mem_iInter, Set.mem_range]
    constructor
    · intro h m
      obtain ⟨y, hy⟩ := h m.val m.property.1 m.property.2
      refine ⟨eSrc.symm y, ?_⟩
      rw [← map_nsmul, hy, AddEquiv.symm_apply_apply]
    · intro h m hm hpm
      obtain ⟨z, hz⟩ := h ⟨m, hm, hpm⟩
      exact ⟨eSrc z, by rw [← map_nsmul, hz]⟩
  rw [hset]
  refine isClosed_iInter (fun m => ?_)
  exact (isCompact_range (continuous_nsmul m.val)).isClosed

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] in
/-- **The source `p`-part is a `CompactSpace`** (`dual:ii-content`, `i ≤ 0`): a closed
subgroup (`isClosed_comap_tateHomRepPSylow`) of the compact profinite source. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (source p-part compact, i ≤ 0)
theorem compactSpace_comap_tateHomRepPSylow (p : ℕ) (i : ℤ) (hi : i ≤ 0)
    (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i)) :
    CompactSpace ↥((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom) :=
  isCompact_iff_compactSpace.mp
    (isClosed_comap_tateHomRepPSylow A C p i hi hlc eSrc).isCompact

/-! ### The restricted continuous pairing map -/

/-- **Subtype inclusion of the `p`-primary component as a continuous hom.**  The
inclusion `↥(primaryComponent (TateDisc A (2-i)) p) →ₜ+ TateDisc A (2-i)`, used to
precompose the value characters `θᵢ x` onto the `p`-primary characters. -/
-- blueprint.tex dual:ii-content (p-primary characters inclusion)
@[implicit_reducible] noncomputable def primaryComponentInclusion (A : Rep ℤ G) (p : ℕ) (i : ℤ) :
    ↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p) →ₜ+ TateDisc A (2 - i) :=
  ⟨(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p).subtype, continuous_subtypeVal⟩

omit [TotallyDisconnectedSpace G] in
@[simp] theorem primaryComponentInclusion_apply (A : Rep ℤ G) (p : ℕ) (i : ℤ)
    (y : ↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p)) :
    primaryComponentInclusion A p i y = (y : TateDisc A (2 - i)) := rfl

/-- **The restricted `p`-primary pairing map** `f` (`dual:ii-content`, `i ≤ 0`).  The
adjoint pairing map `θᵢ = thetaLeZeroCts` restricted on the source to the `p`-Sylow
comap subgroup and precomposed on the target with the `p`-primary inclusion `ι`:
`f x = (thetaLeZeroCts … ↑x).comp ι`.  Additivity in `x` is free — `f` is the
composite of the bundled precomposition `compLeft ι`, the bundled adjoint
`thetaLeZeroCtsHom`, and the subgroup inclusion. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (restricted p-primary pairing map, i ≤ 0)
@[implicit_reducible] noncomputable def thetaLeZeroPrimaryMap (fmC : FormationModule C)
    (hCd : IsDiscrete C)
    (p : ℕ) (i : ℤ) (hi : i ≤ 0) (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i)) :
    ↥((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom) →+
      (↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p) →ₜ+ QModZd) :=
  ((ContinuousAddMonoidHom.compLeft QModZd (primaryComponentInclusion A p i)).toAddMonoidHom.comp
      (thetaLeZeroCtsHom A C fmC hCd i hi hlc eSrc)).comp
    ((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom).subtype

@[simp] theorem thetaLeZeroPrimaryMap_apply_apply (fmC : FormationModule C) (hCd : IsDiscrete C)
    (p : ℕ) (i : ℤ) (hi : i ≤ 0) (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (x : ↥((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom))
    (y : ↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p)) :
    thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc x y
      = thetaLeZeroCts A C fmC hCd i hi hlc eSrc (↑x) (↑y) := rfl

/-- **Continuity of the restricted `p`-primary pairing map** `f` (`dual:ii-content`,
`i ≤ 0`).  Given forward continuity of `θᵢ` (`dual-1-3-1`, the hypothesis `hcont`,
exactly as in the part-(i) packaging), `f` is continuous: it is the composite of the
continuous precomposition `compLeft ι`, `θᵢ`, and the continuous subgroup inclusion. -/
-- blueprint.tex dual:ii-content (restricted p-primary pairing map continuous, i ≤ 0)
theorem thetaLeZeroPrimaryMap_continuous (fmC : FormationModule C) (hCd : IsDiscrete C)
    (p : ℕ) (i : ℤ) (hi : i ≤ 0) (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hcont : Continuous (thetaLeZeroCts A C fmC hCd i hi hlc eSrc)) :
    Continuous (thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc) := by
  have hcompLeft : Continuous
      ⇑(ContinuousAddMonoidHom.compLeft QModZd (primaryComponentInclusion A p i)) :=
    map_continuous _
  simp only [thetaLeZeroPrimaryMap, AddMonoidHom.coe_comp,
    ContinuousAddMonoidHom.coe_toAddMonoidHom, AddSubgroup.coe_subtype]
  exact hcompLeft.comp (hcont.comp continuous_subtypeVal)

/-! ### Packaging into a `≃ₜ+` -/

/-- **`p`-primary topological-iso packaging for `θᵢ`, `i ≤ 0`** (`dual:abstract`(ii),
`dual:ii-content`, compact → compact).  Given forward continuity of `θᵢ`
(`dual-1-3-1`) and *bijectivity* of the restricted `p`-primary pairing map `f`
(`dual-5-1-3`), produce a `ContinuousAddEquiv`
`Ĥⁱ(G,Hom(A,C))(p) ≃ₜ+ Ĥ²⁻ⁱ(G,A)(p)^∨` whose underlying function is `f`, together
with the pairing-compatibility conjunct `(e x) y = thetaLeZeroCts … (↑x) (↑y)`.  The
inverse continuity is automatic: the source `p`-part is a `CompactSpace`
(`compactSpace_comap_tateHomRepPSylow`) and the target dual is `T2Space`.  This is the
packaging half glued by `dual-5-1` onto `dual-5-1-3`'s bijectivity. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (θᵢ(p) topological iso, i ≤ 0, packaging)
theorem thetaLeZeroPrimary_iso_of_bijective (fmC : FormationModule C) (hCd : IsDiscrete C)
    (p : ℕ) (i : ℤ) (hi : i ≤ 0) (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hcont : Continuous (thetaLeZeroCts A C fmC hCd i hi hlc eSrc))
    (hbij : Function.Bijective (thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc)) :
    ∃ e : ↥((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom)
        ≃ₜ+ (↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p) →ₜ+ QModZd),
      ∀ (x : ↥((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom))
        (y : ↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p)),
        (e x) y = thetaLeZeroCts A C fmC hCd i hi hlc eSrc (↑x) (↑y) := by
  have : CompactSpace ↥((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom) :=
    compactSpace_comap_tateHomRepPSylow A C p i hi hlc eSrc
  obtain ⟨e, he⟩ := exists_continuousAddEquiv_of_continuous_bijective
    (thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc)
    (thetaLeZeroPrimaryMap_continuous A C fmC hCd p i hi hlc eSrc hcont) hbij
  refine ⟨e, fun x y => ?_⟩
  have hex : e x = thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc x := congrFun he x
  rw [hex]
  rfl

end TateCohomology
