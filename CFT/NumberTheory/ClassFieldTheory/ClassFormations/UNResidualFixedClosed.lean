/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompactMap

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.WeakImageDatum


/-!
# Part 9: closedness of `unResidualFixed A A'' j U = A'(U) ⊆ A^U`

For a left-exact sequence `0 → A' →ⁱ A →ʲ A''` of level-compact `G`-modules with
continuous maps (blueprint `\label{cf:tate-les-lc}`(i) / `\label{cf:universal-norms-lc}`),
the residual fixed submodule

  `unResidualFixed A A'' j U = layerUniversalNorms A U ⊓ ker (fixedRepMap j)`

(characterised by `mem_unResidualFixed`) is closed in the level topology on `A^U`.
This is the coefficient-side closedness feeding the `sub_isClosed` field of
`unResidualFamily`/`flexibleFamilyResidual`: `unResidualSub A' A A'' i j U` is the
comap of `unResidualFixed` under the continuous `fixedRepMap i`
(`isClosed_comap_fixedRepMap`), hence closed.

## Main results

* `ClassFieldTheory.isClosed_ker_fixedRepMap` — `ker (fixedRepMap A A'' j U)` is
  closed in `A^U` (preimage of the closed singleton `{0} ⊆ A''^U` under the
  continuous `fixedRepMap j`).
  -- blueprint.tex cf:tate-les-lc(i)
* `ClassFieldTheory.unResidualFixed_isClosed` — `unResidualFixed A A'' j U` is
  closed in `A^U` (`layerUniversalNorms_isClosed ⊓ isClosed_ker_fixedRepMap`).
  -- blueprint.tex cf:universal-norms-lc / cf:tate-les-lc(i)

## Reuse

We reuse `layerUniversalNorms_isClosed` (Part 9/10,
`CFT/ClassFormations/LayerUniversalNorms.lean`), the continuity API
`IsContinuousFixedMap` / `isClosed_comap_fixedRepMap`
(`CFT/ClassFormations/LevelCompactMap.lean`), and the membership
characterisation `mem_unResidualFixed` with `fixedRepMap_val`
(`CFT/ClassFormations/UNFlexibleFamilyResidual.lean`).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **`ker (fixedRepMap A A'' j U)` is closed in `A^U`, from the weak image
datum.**  It is the preimage of the zero submodule `⊥ ⊆ A''^U` — whose carrier is
the singleton `{0}`, closed in the Hausdorff `wd.topology U` — under the
continuous layer coefficient map `fixedRepMap j` (`wd.continuous_fixedRepMap U`).

This is the `WeakLevelT2ContMap`-consuming variant: it needs **only** the T2 +
continuity content of the image datum (`wd.t2Space`/`wd.continuous_fixedRepMap`),
*not* image-term level-compactness (`hlcA''`), which is refuted for abstract
level-compact formation modules.  The historical `hj`-based
`isClosed_ker_fixedRepMap` is the thin wrapper below. -/
-- blueprint.tex cf:tate-les-lc(i) (`ker N_U(j)` closed in `A^U`, weak image datum)
theorem isClosed_ker_fixedRepMap_weakImage {A A'' : Rep k G} {hlcA : IsLevelCompact A}
    {j : A ⟶ A''} (wd : WeakLevelT2ContMap hlcA j) (U : OpenNormalSubgroup G) :
    @IsClosed _ (hlcA.topology U.toOpenSubgroup)
      (SetLike.coe (LinearMap.ker (fixedRepMap A A'' j U.toSubgroup).hom.toLinearMap)) := by
  have h0 : @IsClosed _ (wd.topology U)
      (SetLike.coe (⊥ : Submodule k (Rep.quotientToInvariants A'' U.toSubgroup))) := by
    let := wd.topology U
    have : T2Space (Rep.quotientToInvariants A'' U.toSubgroup) := wd.t2Space U
    rw [Submodule.bot_coe]
    exact isClosed_singleton
  -- The comap of `⊥` under the continuous `fixedRepMap j` is closed
  -- (identical structure to `isClosed_comap_fixedRepMap`, with `wd` continuity).
  have h : @IsClosed _ (hlcA.topology U.toOpenSubgroup)
      (SetLike.coe ((⊥ : Submodule k (Rep.quotientToInvariants A'' U.toSubgroup)).comap
        (fixedRepMap A A'' j U.toSubgroup).hom.toLinearMap)) := by
    have hpre : (SetLike.coe ((⊥ : Submodule k (Rep.quotientToInvariants A'' U.toSubgroup)).comap
        (fixedRepMap A A'' j U.toSubgroup).hom.toLinearMap))
        = (fixedRepMap A A'' j U.toSubgroup).hom.toLinearMap ⁻¹'
          (SetLike.coe (⊥ : Submodule k (Rep.quotientToInvariants A'' U.toSubgroup))) := rfl
    let := hlcA.topology U.toOpenSubgroup
    let := wd.topology U
    rw [hpre]
    exact h0.preimage (wd.continuous_fixedRepMap U)
  rwa [Submodule.comap_bot] at h

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- **`ker (fixedRepMap A A'' j U)` is closed in `A^U`.**  It is the comap of the
zero submodule `⊥ ⊆ A''^U` — whose carrier is the singleton `{0}`, closed in the
Hausdorff level topology — under the continuous layer coefficient map
`fixedRepMap j` (`isClosed_comap_fixedRepMap`).

The historical `hlcA''`-based interface, kept so every existing consumer stays
green; mathematically it is the special case
`isClosed_ker_fixedRepMap_weakImage (WeakLevelT2ContMap.of_isLevelCompact hj) U`,
but delegating through the forgetful constructor makes the kernel `whnf`-reduce
the packed structure and blows the elaboration budget, so we retain the direct
proof (identical to `isClosed_ker_fixedRepMap_weakImage` specialised to
`hlcA''.topology`). -/
-- blueprint.tex cf:tate-les-lc(i) (`ker N_U(j)` closed in `A^U`)
theorem isClosed_ker_fixedRepMap {A A'' : Rep k G} {hlcA : IsLevelCompact A}
    {hlcA'' : IsLevelCompact A''} {j : A ⟶ A''}
    (hj : IsContinuousFixedMap hlcA hlcA'' j) (U : OpenNormalSubgroup G) :
    @IsClosed _ (hlcA.topology U.toOpenSubgroup)
      (SetLike.coe (LinearMap.ker (fixedRepMap A A'' j U.toSubgroup).hom.toLinearMap)) := by
  have h0 : @IsClosed _ (hlcA''.topology U.toOpenSubgroup)
      (SetLike.coe (⊥ : Submodule k (Rep.quotientToInvariants A'' U.toSubgroup))) := by
    let := hlcA''.topology U.toOpenSubgroup
    have : T2Space (Rep.quotientToInvariants A'' U.toSubgroup) := hlcA''.t2Space U.toOpenSubgroup
    rw [Submodule.bot_coe]
    exact isClosed_singleton
  have h :=
    isClosed_comap_fixedRepMap hj U (⊥ : Submodule k (A''.quotientToInvariants U.toSubgroup)) h0
  rwa [Submodule.comap_bot] at h

/-- **`unResidualFixed A A'' j U = A'(U) ⊆ A^U` is closed** in the level topology
on `A^U`.  By `mem_unResidualFixed` it is the intersection of the closed
universal norms `layerUniversalNorms A U` (`layerUniversalNorms_isClosed`) with the
closed kernel `ker (fixedRepMap j)` (`isClosed_ker_fixedRepMap`), so it is closed
by `IsClosed.inter`.  This is the coefficient-side closedness that, composed with
`isClosed_comap_fixedRepMap`, discharges the `sub_isClosed` field for
`unResidualSub`. -/
-- blueprint.tex cf:universal-norms-lc / cf:tate-les-lc(i) (`A'(U)` closed in `A^U`)
theorem unResidualFixed_isClosed {A A'' : Rep k G} {hlcA : IsLevelCompact A}
    {hlcA'' : IsLevelCompact A''} {j : A ⟶ A''}
    (hj : IsContinuousFixedMap hlcA hlcA'' j) (U : OpenNormalSubgroup G) :
    @IsClosed _ (hlcA.topology U.toOpenSubgroup)
      (SetLike.coe (unResidualFixed A A'' j U)) := by
  let := hlcA.topology U.toOpenSubgroup
  -- Membership in `ker (fixedRepMap j)` is exactly `j.hom (z : A) = 0`.
  have hker : ∀ z : Rep.quotientToInvariants A U.toSubgroup,
      z ∈ LinearMap.ker (fixedRepMap A A'' j U.toSubgroup).hom.toLinearMap
        ↔ j.hom (z : A) = 0 := by
    intro z
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      have h2 : ((fixedRepMap A A'' j U.toSubgroup).hom z :
          A''.quotientToInvariants U.toSubgroup) = 0 := h
      have h3 := congrArg (Subtype.val) h2
      rw [fixedRepMap_val] at h3
      simpa using h3
    · intro h
      have h2 : ((fixedRepMap A A'' j U.toSubgroup).hom z :
          A''.quotientToInvariants U.toSubgroup) = 0 := by
        apply Subtype.ext
        rw [fixedRepMap_val]
        simpa using h
      exact h2
  have hset : (SetLike.coe (unResidualFixed A A'' j U) : Set (A.quotientToInvariants U.toSubgroup))
      = SetLike.coe (layerUniversalNorms A U) ∩
        SetLike.coe (LinearMap.ker (fixedRepMap A A'' j U.toSubgroup).hom.toLinearMap) := by
    ext z
    simp only [SetLike.mem_coe, Set.mem_inter_iff]
    rw [mem_unResidualFixed, hker z]
  rw [hset]
  exact (layerUniversalNorms_isClosed hlcA U).inter (isClosed_ker_fixedRepMap hj U)

end ClassFieldTheory
