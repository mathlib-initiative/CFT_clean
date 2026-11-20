/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.CategoryTheory.CofilteredSystem
public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NegOneFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjective

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactNormSideExact

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactResidualFibreSystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactNormSideExactFibre

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate


/-!
# The norm-kernel inverse system and its Mittag-Leffler substrate

This module builds — from the clean substrate only (no import from the seven
forbidden reroute modules; see the strict import firewall recorded on task
`step2core-cleanslate-ml-lemma`) — the **plain norm-kernel inverse system**
`{ {}_{N_{G/W}} C^W }` of a level-compact discrete `G`-module `A`, packaged both
as a covariant functor into `TopCat` (carrying the norm transitions
`normKerTransition N_{U/V}`) and, by post-composition with the forgetful functor,
as a `Type`-valued cofiltered system on which Mathlib's Mittag-Leffler
apparatus (`CategoryTheory/CofilteredSystem.lean`) applies.

This is **STEP 1** of the clean-slate route (b) recorded on the task
(`notes` (H)): the honest `lim¹`-vanishing / Mittag-Leffler content that
discharges `negOneNormImageDescent_step2core`
(`NegOneNormPreimageASubStep2.lean:109`) must live on an inverse system whose
objects are *unconditionally nonempty* (each `normKer A W` contains `0`), so
that any König/section extraction on the stabilized subsystem does not
presuppose the descent goal (`c₀ ∈ universalNorms A'`). That rules out the
A-source fibre system (whose per-object nonemptiness *is* the goal — refuted in
`notes` (A)/(G)); the correct carrier is exactly the plain norm-kernel tower
built here.

## Contents

* `normKerTowerObj hlc U := ↥(normKer A U)` with the norm-kernel subspace
  topology (`negOneKerTopology`), a compact Hausdorff space
  (`negOneKer_compactSpace`, `negOneKer_t2Space`).
* `normKerTowerFunctor hlc : OpenNormalSubgroup G ⥤ TopCat` — the norm-kernel
  inverse system, morphism `V ⟶ U` ↦ `normKerTransition N_{U/V}`.  It is the
  fibre-condition-free analogue of `negOneFibreFunctor`
  (`NegOneFibreSystem.lean`).
* `normKerTowerTypeFunctor hlc := normKerTowerFunctor hlc ⋙ forget TopCat` — the
  `Type u`-valued cofiltered system on which `Functor.IsMittagLeffler` is
  stated.
* Per-object König inputs (`_obj_nonempty`, `_obj_compactSpace`, `_obj_t2Space`).

STEP 1 (the tower substrate) and the `hdiv`-free carrier bridge
`normKerTowerSectionsEquiv` (`Sections ≃ 𝔫_G C`, the translation that STEP 3's
König output is handed back through) are complete here.  The two genuinely
remaining pieces — the Mittag-Leffler property from the divisibility hypothesis
(**STEP 2**, the sole place `hdiv` is consumed) and the reduction of the
coherent norm-kernel lift to it through the exact SES of norm limits (**STEP
3**) — are still open on task `step2core-cleanslate-ml-lemma` (see its `notes`
for the precise remaining formulation, including the divisibility-module
caveat).
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep.{u} k G}

/-! ## The norm-kernel tower object -/

/-- The norm-kernel `{}_{N_{G/U}}C^U = normKer A U` as a bundled topological
space, with the subspace topology (`negOneKerTopology`) induced from the
level-compact layer `C^U`.  This is the `z`-free analogue of
`negOneFibreObj` (`NegOneFibreSystem.lean`): the whole norm kernel, not a
coset of the augmentation submodule inside it. -/
-- blueprint.tex cf:universal-norms-lc (norm-kernel layer object `{}_{N_{G/U}}C^U`)
noncomputable def normKerTowerObj (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    TopCat.{u} :=
  letI : TopologicalSpace (normKer A U) := negOneKerTopology hlc U
  TopCat.of (normKer A U)

-- `normKerTowerObj` is a transparent `TopCat.of` wrapper; consumers see its carrier.
attribute [implicit_reducible] normKerTowerObj

/-! ## The norm-kernel tower functor -/

/-- The **norm-kernel inverse system** `F : OpenNormalSubgroup G ⥤ TopCat`,
sending `U ↦ ↥(normKer A U)` and a morphism `V ⟶ U` (`V ≤ U`) to the norm
transition `normKerTransition N_{U/V}`.  It is continuous through the induced
topologies (`continuous_layerNormTransition`, `normKerTransition_coe`) and
functorial by `layerNormTransition_self`/`layerNormTransition_comp`.  The index
category is `OpenNormalSubgroup G` with the order structure, whose `V ≤ U`
morphism maps `fibre_V → fibre_U` covariantly in the norm direction; as a
`SemilatticeInf` it is `IsCofilteredOrEmpty`, all the König lemma needs.  This
is the fibre-condition-free analogue of `negOneFibreFunctor`. -/
-- blueprint.tex cf:universal-norms-lc (norm-kernel inverse system, `i = -1`)
noncomputable def normKerTowerFunctor (hlc : IsLevelCompact A) :
    OpenNormalSubgroup G ⥤ TopCat.{u} where
  obj U := normKerTowerObj hlc U
  map {V U} f :=
    letI tV : TopologicalSpace (normKer A V) := negOneKerTopology hlc V
    letI tU : TopologicalSpace (normKer A U) := negOneKerTopology hlc U
    letI tVc : TopologicalSpace (Rep.quotientToInvariants A V.toSubgroup) :=
      flexFactorTopology hlc V
    letI tUc : TopologicalSpace (Rep.quotientToInvariants A U.toSubgroup) :=
      flexFactorTopology hlc U
    TopCat.ofHom
      { toFun := fun y => normKerTransition (A := A) (leOfHom f) y
        continuous_toFun := by
          -- continuity checked on underlying `C^U`-values through the induced topologies
          have hfin : Continuous (fun y : normKer A V =>
              ((normKerTransition (A := A) (leOfHom f) y : normKer A U)
                : Rep.quotientToInvariants A U.toSubgroup)) := by
            have hcomp : (fun y : normKer A V =>
                  ((normKerTransition (A := A) (leOfHom f) y : normKer A U)
                    : Rep.quotientToInvariants A U.toSubgroup))
                = (fun a : Rep.quotientToInvariants A V.toSubgroup =>
                    layerNormTransition (A := A) (leOfHom f) a)
                  ∘ (fun y : normKer A V => (y : Rep.quotientToInvariants A V.toSubgroup)) := by
              funext y; rw [Function.comp_apply, normKerTransition_coe]
            rw [hcomp]
            exact (continuous_layerNormTransition hlc (leOfHom f)).comp continuous_induced_dom
          exact continuous_induced_rng.2 hfin }
  map_id U := by
    apply TopCat.ext
    intro y
    exact Subtype.ext
      (layerNormTransition_self (A := A) (y : Rep.quotientToInvariants A U.toSubgroup))
  map_comp {V₁ V₂ V₃} f g := by
    apply TopCat.ext
    intro y
    exact Subtype.ext
      (layerNormTransition_comp (leOfHom f) (leOfHom g)
        (y : Rep.quotientToInvariants A V₁.toSubgroup)).symm

/-- The objects of the norm-kernel tower functor are the norm-kernel tower
objects (the intended unfolding point of `normKerTowerFunctor` on objects). -/
-- blueprint.tex cf:universal-norms-lc (norm-kernel inverse system, objects)
theorem normKerTowerFunctor_obj (hlc : IsLevelCompact A) (U : OpenNormalSubgroup G) :
    (normKerTowerFunctor hlc).obj U = normKerTowerObj hlc U :=
  rfl

/-- The `Type u`-valued cofiltered system underlying the norm-kernel tower, on
which `Functor.IsMittagLeffler` is stated (STEP 2). -/
-- blueprint.tex cf:universal-norms-lc (norm-kernel inverse system, forgetful)
noncomputable def normKerTowerTypeFunctor (hlc : IsLevelCompact A) :
    OpenNormalSubgroup G ⥤ Type u :=
  normKerTowerFunctor hlc ⋙ forget TopCat

-- `normKerTowerTypeFunctor` is a functor composite (`normKerTowerFunctor hlc ⋙ forget TopCat`).
attribute [implicit_reducible] normKerTowerTypeFunctor

/-! ## Per-object König inputs -/

/-- Each norm-kernel object is **nonempty**: `0 ∈ normKer A U`.  Crucially this
holds *unconditionally* (no reference to any descent target), which is exactly
why the Mittag-Leffler/section extraction on this tower is non-circular. -/
-- blueprint.tex cf:universal-norms-lc (norm kernel contains 0)
theorem normKerTowerFunctor_obj_nonempty (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    Nonempty ((normKerTowerFunctor hlc).obj U) := by
  rw [normKerTowerFunctor_obj]
  exact ⟨(0 : normKer A U)⟩

/-- Each norm-kernel object is a **compact space** (`negOneKer_compactSpace`). -/
-- blueprint.tex cf:universal-norms-lc (norm kernel compact)
theorem normKerTowerFunctor_obj_compactSpace (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    CompactSpace ((normKerTowerFunctor hlc).obj U) :=
  negOneKer_compactSpace hlc U

/-- Each norm-kernel object is **Hausdorff** (`negOneKer_t2Space`). -/
-- blueprint.tex cf:universal-norms-lc (norm kernel Hausdorff)
theorem normKerTowerFunctor_obj_t2Space (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) :
    T2Space ((normKerTowerFunctor hlc).obj U) :=
  negOneKer_t2Space hlc U

/-! ## The tower sections are the degree-`(-1)` limit `𝔫_G C`

A section of the `Type u`-valued norm-kernel tower is exactly a coherent
norm-kernel family, i.e. an element of `negOneLimit A`.  This is the
`hdiv`-FREE, firewall-clean bridge that lets the König / Mittag-Leffler section
extraction on the (stabilized) tower (STEP 3) be handed back to the existing
degree-`(-1)` limit machinery — it converts the categorical `Functor.sections`
datum into a `negOneLimit A` element and back.  It is *non-circular*: the
equivalence never refers to any descent target, only to the abstract inverse
limit. -/

/-- The underlying map of the `Type`-valued norm-kernel tower functor is the
norm-kernel transition (definitional unfolding of the forgetful post-composite). -/
-- blueprint.tex cf:universal-norms-lc (tower functor map = `N_{U/V}` on norm kernels)
@[simp]
theorem normKerTowerTypeFunctor_map (hlc : IsLevelCompact A)
    {V U : OpenNormalSubgroup G} (f : V ⟶ U)
    (x : (normKerTowerTypeFunctor hlc).obj V) :
    (normKerTowerTypeFunctor hlc).map f x
      = normKerTransition (A := A) (leOfHom f) x :=
  rfl

-- Declared seam (cause: construction, `normKerTowerFunctor`): a section's components live in
-- `(normKerTowerTypeFunctor hlc).obj U`, which is `normKer A U` only after unfolding the functor
-- structure `normKerTowerFunctor` (not a wrapper; see
-- `dashboard/definitions/ClassFieldTheory.normKerTowerFunctor.json`).
set_option backward.isDefEq.respectTransparency.types false in
/-- **The sections of the norm-kernel tower are the degree-`(-1)` limit
`𝔫_G C = negOneLimit A`.**  A `Functor.sections` datum of
`normKerTowerTypeFunctor` (a coherent family over `OpenNormalSubgroup G`
respecting the norm transitions) corresponds bijectively to a coherent
norm-kernel family in `negOneLimit A` (indexed over the dual order).  This is
the `hdiv`-free carrier translation that STEP 3's König output feeds into. -/
-- blueprint.tex cf:universal-norms-lc (`Sections {}_{N_{G/U}}C^U ≃ 𝔫_G C`)
noncomputable def normKerTowerSectionsEquiv (hlc : IsLevelCompact A) :
    (normKerTowerTypeFunctor hlc).sections ≃ negOneLimit A where
  toFun s :=
    ⟨fun p => ((show normKer A (OrderDual.ofDual p) from s.val (OrderDual.ofDual p))
        : Rep.quotientToInvariants A (OrderDual.ofDual p).toSubgroup),
      by
        refine ⟨?_, ?_⟩
        · rw [layerNormLimit, mem_AddInvLim]
          intro i j h
          have hle : (OrderDual.ofDual j : OpenNormalSubgroup G) ≤ OrderDual.ofDual i :=
            OrderDual.ofDual_le_ofDual.mpr h
          have hsec := s.property (homOfLE hle)
          have hc := congrArg
            (fun w : normKer A (OrderDual.ofDual i) =>
              (w : Rep.quotientToInvariants A (OrderDual.ofDual i).toSubgroup)) hsec
          rw [normKerTowerTypeFunctor_map, normKerTransition_coe] at hc
          rw [LinearMap.toAddMonoidHom_coe]
          exact hc
        · intro p
          exact (show normKer A (OrderDual.ofDual p) from s.val (OrderDual.ofDual p)).property⟩
  invFun x :=
    ⟨fun U => (show normKer A U from
        ⟨x.val (OrderDual.toDual U), x.property.2 (OrderDual.toDual U)⟩),
      by
        intro V U f
        rw [normKerTowerTypeFunctor_map]
        apply Subtype.ext
        rw [normKerTransition_coe]
        have h : (OrderDual.toDual U : (OpenNormalSubgroup G)ᵒᵈ)
            ≤ OrderDual.toDual V := OrderDual.toDual_le_toDual.mpr (leOfHom f)
        have hx := (mem_AddInvLim.mp x.property.1) h
        rw [LinearMap.toAddMonoidHom_coe] at hx
        exact hx⟩
  left_inv s := by
    apply Subtype.ext
    funext U
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    funext p
    rfl

end ClassFieldTheory
