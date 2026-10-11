/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FunctorLimit

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
# A fixed finite group's cohomology commutes with filtered colimits of coefficients

For a **finite** group `Q` and a **filtered** index category `J`, the coefficient
functor `groupCohomology.functor k Q p : Rep k Q ⥤ ModuleCat k` preserves colimits
of shape `J`.

This is reusable infrastructure prerequisite for the finite-error colimit-vanishing
fact of the profinite reciprocity development (commuting a fixed finite quotient's
cohomology `Hᵖ(G/U, -)` past a filtered colimit of coefficient modules).

## Strategy (faithful to the blueprint guidance)

The inhomogeneous cochain complex computing `groupCohomology` is levelwise a
function module `(Fin n → Q) → A`, i.e. a finite product of copies of the
coefficient module when `Q` is finite. Concretely `groupCohomology.functor`
factors — up to a *definitional* natural isomorphism — as

    groupCohomology.functor k Q p
      ≅ groupCohomology.cochainsFunctor k Q ⋙
          HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) p.

The homology functor preserves filtered colimits by the already-landed
`CofilteredSystem.preservesColimitsOfShape_homologyFunctor` (`FunctorLimit.lean`),
which is the `AB5` input for `ModuleCat k`. It therefore remains to show that the
inhomogeneous cochains functor `groupCohomology.cochainsFunctor k Q` preserves
filtered colimits when `Q` is finite — this is where finiteness is used: each
degree `(Fin n → Q) → A` is a **finite** product of the coefficient module, and
finite products commute with filtered colimits in `ModuleCat k`.

## Main results

* `groupCohomologyFunctorNatIso` — the factorization natural isomorphism above
  (a componentwise identity, since the two functors agree definitionally).
* `preservesColimitsOfShape_cochainsFunctor` — for finite `Q`, the inhomogeneous
  cochains functor preserves filtered colimits (finiteness core; proof deferred).
* `preservesColimitsOfShape_groupCohomologyFunctor` — the main result: for finite
  `Q` and filtered `J`, `PreservesColimitsOfShape J (groupCohomology.functor k Q p)`.

-- blueprint.tex profinite-cohom:functor-limit / profinite-cohom:colim-mathlib
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

universe u

-- Route P (p15-finite-refactor-6-2): hypothesis binders [Fintype _] -> [Finite _];
-- enumerations are supplied inside the proofs that need them via `Fintype.ofFinite`
-- (the source's file-level `attribute [local instance] Fintype.ofFinite` is gone, rule 1).
variable {k : Type u} [CommRing k] (Q : Type u) [Group Q]

/-- The coefficient functor `Hᵖ(Q, -)` factors as the inhomogeneous cochains
functor followed by the `p`-th homology functor on cochain complexes over
`ModuleCat k`.

Both functors send `A : Rep k Q` to `(inhomogeneousCochains A).homology p` and a
morphism `φ` to `HomologicalComplex.homologyMap (cochainsMap (MonoidHom.id _) φ) p`,
so they agree definitionally; the natural isomorphism is componentwise the
identity. -/
-- blueprint.tex profinite-cohom:colim-mathlib (functor = cochains ⋙ homology)
noncomputable def groupCohomologyFunctorNatIso (p : ℕ) :
    groupCohomology.functor k Q p ≅
      groupCohomology.cochainsFunctor k Q ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) p :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B φ
    simp only [Iso.refl_hom, Functor.comp_map,
      groupCohomology.functor_map, groupCohomology.cochainsFunctor_map]
    rfl)

/-- The `ι`-fold power endofunctor of `ModuleCat k`, `M ↦ ModuleCat.of k (ι → M)`, with
morphisms acting by postcomposition (`LinearMap.compLeft`). For a `Fintype ι` this is a
finite product of copies of the identity. -/
noncomputable def powFunctor (ι : Type u) : ModuleCat.{u} k ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k (ι → M)
  map f := ModuleCat.ofHom (f.hom.compLeft ι)
  map_id M := by ext; rfl
  map_comp f g := by ext; rfl

/-- The type-level `ι`-fold power functor `X ↦ (ι → X)` on `Type u`, with morphisms acting by
postcomposition. For finite `ι` this is a finite product functor. -/
def powTypeFunctor (ι : Type u) : Type u ⥤ Type u where
  obj X := ι → X
  map {X Y} f := TypeCat.ofHom (fun (g : ι → X) (i : ι) => f (g i))
  map_id X := by ext g i; rfl
  map_comp f h := by ext g i; rfl

/-- An element of `(powTypeFunctor ι).obj X` is an `ι`-indexed family in `X`. This is the
unfolding point of `powTypeFunctor`: proofs read elements through it instead of unfolding the
functor. -/
def powTypeFunctorObjEquiv (ι X : Type u) : (powTypeFunctor ι).obj X ≃ (ι → X) :=
  Equiv.refl _

@[simp]
theorem powTypeFunctor_map_apply {ι X Y : Type u} (f : X ⟶ Y) (g : (powTypeFunctor ι).obj X)
    (i : ι) :
    powTypeFunctorObjEquiv ι Y ((powTypeFunctor ι).map f g) i =
      f (powTypeFunctorObjEquiv ι X g i) :=
  rfl

/-- **Finite-family combination of coequalizers.** In a filtered category `J`, if for each `i`
in a finite type `ι` the pair `(a i, b i)` in `K.obj j` is coequalized by some map out of `j`,
then a *single* map `f : j ⟶ k` coequalizes all of them simultaneously. This is the finiteness
input to injectivity below. -/
private theorem exists_forall_map_eq
    {J : Type u} [SmallCategory J] [IsFiltered J] {K : J ⥤ Type u}
    {ι : Type u} [Finite ι] {j : J} (a b : ι → K.obj j)
    (h : ∀ i, ∃ (k : J) (f : j ⟶ k), K.map f (a i) = K.map f (b i)) :
    ∃ (k : J) (f : j ⟶ k), ∀ i, K.map f (a i) = K.map f (b i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose k f hf using h
  suffices H : ∀ s : Finset ι, ∃ (m : J) (t : j ⟶ m),
      ∀ i ∈ s, K.map t (a i) = K.map t (b i) by
    obtain ⟨m, t, ht⟩ := H Finset.univ
    exact ⟨m, t, fun i => ht i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨j, 𝟙 j, by simp⟩
  | insert i s _ ih =>
    obtain ⟨m, t, ht⟩ := ih
    refine ⟨IsFiltered.coeq (t ≫ IsFiltered.leftToMax m (k i))
        (f i ≫ IsFiltered.rightToMax m (k i)),
      t ≫ IsFiltered.leftToMax m (k i) ≫
        IsFiltered.coeqHom (t ≫ IsFiltered.leftToMax m (k i))
          (f i ≫ IsFiltered.rightToMax m (k i)), ?_⟩
    intro i0 hi0
    rcases Finset.mem_insert.1 hi0 with rfl | hs
    · have hc : t ≫ IsFiltered.leftToMax m (k i0) ≫
          IsFiltered.coeqHom (t ≫ IsFiltered.leftToMax m (k i0))
            (f i0 ≫ IsFiltered.rightToMax m (k i0)) =
          f i0 ≫ IsFiltered.rightToMax m (k i0) ≫
            IsFiltered.coeqHom (t ≫ IsFiltered.leftToMax m (k i0))
              (f i0 ≫ IsFiltered.rightToMax m (k i0)) := by
        have := IsFiltered.coeq_condition (t ≫ IsFiltered.leftToMax m (k i0))
          (f i0 ≫ IsFiltered.rightToMax m (k i0))
        simpa only [Category.assoc] using this
      rw [hc]
      simp only [Functor.map_comp_apply, hf i0]
    · have := ht i0 hs
      simp only [Functor.map_comp_apply, this]

-- blueprint.tex profinite-cohom:colim-mathlib (finite products commute with filtered colimits)
theorem preservesColimitsOfShape_powTypeFunctor
    {J : Type u} [SmallCategory J] [IsFiltered J] (ι : Type u) [Finite ι] :
    PreservesColimitsOfShape J (powTypeFunctor.{u} ι) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  constructor
  intro K
  constructor
  intro c hc
  let e := powTypeFunctorObjEquiv ι
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ ?_ ?_⟩
  · -- surjectivity: a finite tuple `x : ι → c.pt` lifts to a common stage `S`.
    intro x
    have hlift : ∀ i, ∃ (j : J) (y : K.obj j), c.ι.app j y = e c.pt x i :=
      fun i => Types.jointly_surjective_of_isColimit hc (e c.pt x i)
    choose jj yy hyy using hlift
    obtain ⟨S, hS⟩ := IsFiltered.sup_objs_exists (Finset.image jj Finset.univ)
    let m : ∀ i, jj i ⟶ S := fun i =>
      (hS (Finset.mem_image_of_mem jj (Finset.mem_univ i))).some
    refine ⟨S, (e (K.obj S)).symm fun i => K.map (m i) (yy i), ?_⟩
    apply (e c.pt).injective
    funext i
    rw [Functor.mapCocone_ι_app, powTypeFunctor_map_apply, ← hyy i,
      ← ConcreteCategory.congr_hom (c.w (m i)) (yy i), ConcreteCategory.comp_apply]
    simp only [e, Equiv.apply_symm_apply]
  · -- injectivity: use `isColimit_eq_iff'` pointwise, then combine over finite `ι`.
    intro j x y hxy
    have hpt : ∀ i, c.ι.app j (e _ x i) = c.ι.app j (e _ y i) := by
      intro i
      have := congr_fun (congrArg (e c.pt) hxy) i
      rwa [Functor.mapCocone_ι_app, powTypeFunctor_map_apply, powTypeFunctor_map_apply] at this
    have hpt' : ∀ i, ∃ (k : J) (f : j ⟶ k), K.map f (e _ x i) = K.map f (e _ y i) := by
      intro i
      exact (Types.FilteredColimit.isColimit_eq_iff' hc (e _ x i) (e _ y i)).1 (hpt i)
    obtain ⟨k, f, hf⟩ := exists_forall_map_eq (e _ x) (e _ y) hpt'
    refine ⟨k, f, ?_⟩
    apply (e _).injective
    funext i
    rw [Functor.comp_map, powTypeFunctor_map_apply, powTypeFunctor_map_apply]
    exact hf i

/-- The module power functor lies over the type-level power functor along the forgetful functor:
`powFunctor ι ⋙ forget ≅ forget ⋙ powTypeFunctor ι`. Both send `M` to the type `ι → M`.

The component isos are built explicitly rather than as `Iso.refl`, because the object-level defeq
through the `ConcreteCategory` forgetful functor is not accepted by
`NatIso.ofComponents (fun _ => Iso.refl _)`. -/
noncomputable def powFunctorForgetIso (ι : Type u) :
    powFunctor (k := k) ι ⋙ forget (ModuleCat.{u} k) ≅
      forget (ModuleCat.{u} k) ⋙ powTypeFunctor.{u} ι :=
  NatIso.ofComponents
    (fun M => (Equiv.toIso (Equiv.refl (ι → (M : Type u))) :
      (powFunctor (k := k) ι ⋙ forget (ModuleCat.{u} k)).obj M ≅
        (forget (ModuleCat.{u} k) ⋙ powTypeFunctor.{u} ι).obj M))
    (by
      intro A B f
      ext g
      rfl)

/-- The forgetful functor `forget (ModuleCat k)` reflects colimits of shape `J` for filtered `J`:
it reflects isomorphisms, `ModuleCat k` has colimits of shape `J`, and `forget` preserves
filtered colimits. -/
instance reflectsColimitsOfShape_forget
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    ReflectsColimitsOfShape J (forget (ModuleCat.{u} k)) :=
  reflectsColimitsOfShape_of_reflectsIsomorphisms

/-- **Core.** For a finite index type `ι`, the module power functor
`M ↦ ModuleCat.of k (ι → M)` preserves filtered colimits: finite products commute with
filtered colimits in `ModuleCat k`. Reduced (through the forgetful functor, which reflects
colimits of shape `J` and preserves filtered colimits) to the type-level statement
`preservesColimitsOfShape_powTypeFunctor`. -/
theorem preservesColimitsOfShape_powFunctor
    {J : Type u} [SmallCategory J] [IsFiltered J] (ι : Type u) [Finite ι] :
    PreservesColimitsOfShape J (powFunctor (k := k) ι) := by
  have : PreservesColimitsOfShape J (powTypeFunctor.{u} ι) :=
    preservesColimitsOfShape_powTypeFunctor (J := J) ι
  have : PreservesColimitsOfShape J
      (forget (ModuleCat.{u} k) ⋙ powTypeFunctor.{u} ι) :=
    comp_preservesColimitsOfShape _ _
  have : PreservesColimitsOfShape J
      (powFunctor (k := k) ι ⋙ forget (ModuleCat.{u} k)) :=
    preservesColimitsOfShape_of_natIso (powFunctorForgetIso (k := k) ι).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (powFunctor (k := k) ι) (forget (ModuleCat.{u} k))

/-- The `n`-th level of the inhomogeneous cochains functor factors as the underlying-module
functor `Rep k Q ⥤ ModuleCat k` followed by the `(Fin n → Q)`-fold power functor. -/
noncomputable def cochainsFunctorEvalIso (n : ℕ) :
    groupCohomology.cochainsFunctor k Q ⋙
        HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n ≅
      forget₂ (Rep.{u} k Q) (ModuleCat.{u} k) ⋙ powFunctor (Fin n → Q) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B φ
    ext x
    rfl)

/-- **Finiteness core.** For a finite group `Q`, the inhomogeneous cochains functor
`groupCohomology.cochainsFunctor k Q : Rep k Q ⥤ CochainComplex (ModuleCat k) ℕ`
preserves filtered colimits.

Route: colimits of homological complexes are computed degreewise
(`HomologicalComplex.preservesColimitsOfShape_of_eval`), so it suffices to preserve
colimits after composing with each `HomologicalComplex.eval` — and in degree `n`
the resulting functor `A ↦ ModuleCat.of k ((Fin n → Q) → A)` is a finite product
(`Fin n → Q` is a `Fintype` because `Q` is) of the underlying-module functor
`Rep k Q ⥤ ModuleCat k`, which commutes with filtered colimits in `ModuleCat k`. -/
-- blueprint.tex profinite-cohom:colim-mathlib (finite cochains preserve filtered colimits)
theorem preservesColimitsOfShape_cochainsFunctor
    {J : Type u} [SmallCategory J] [IsFiltered J] [Finite Q] :
    PreservesColimitsOfShape J (groupCohomology.cochainsFunctor k Q) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  have := preservesColimitsOfShape_powFunctor (k := k) (J := J) (Fin n → Q)
  have : PreservesColimitsOfShape J
      (forget₂ (Rep.{u} k Q) (ModuleCat.{u} k) ⋙ powFunctor (Fin n → Q)) :=
    comp_preservesColimitsOfShape _ _
  exact preservesColimitsOfShape_of_natIso (cochainsFunctorEvalIso Q n).symm

/-- **Main result.** For a finite group `Q` and a filtered index category `J`, the
coefficient functor `groupCohomology.functor k Q p : Rep k Q ⥤ ModuleCat k`
preserves colimits of shape `J`; equivalently a fixed finite group's cohomology
commutes with filtered colimits of coefficient modules.

Assembled from the factorization `groupCohomologyFunctorNatIso`, the landed
homology-functor preservation
`CofilteredSystem.preservesColimitsOfShape_homologyFunctor`, and the finite
cochains preservation `preservesColimitsOfShape_cochainsFunctor`. -/
-- blueprint.tex profinite-cohom:functor-limit (fixed finite Q commutes with filtered colimits)
theorem preservesColimitsOfShape_groupCohomologyFunctor
    {J : Type u} [SmallCategory J] [IsFiltered J] [Finite Q] (p : ℕ) :
    PreservesColimitsOfShape J (groupCohomology.functor k Q p) := by
  have := preservesColimitsOfShape_cochainsFunctor (k := k) Q (J := J)
  have := CofilteredSystem.preservesColimitsOfShape_homologyFunctor
    (k := k) (J := J) (ComplexShape.up ℕ) p
  have : PreservesColimitsOfShape J
      (groupCohomology.cochainsFunctor k Q ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) p) :=
    comp_preservesColimitsOfShape _ _
  exact preservesColimitsOfShape_of_natIso (groupCohomologyFunctorNatIso Q p).symm

end ContinuousCohomology
