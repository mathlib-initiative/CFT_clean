/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCochain

public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.Limits

/-!
# Part 7: the abstract cofiltered system for `profinite-cohom:functor-limit`

This module sets up the *general-case* data of the blueprint proposition
`\label{profinite-cohom:functor-limit}` ("Functoriality and passage to the
limit"): a cofiltered system of profinite groups `(Gᵢ)ᵢ` with continuous
surjections `φᵢ : G ↠ Gᵢ` whose kernels are **cofinal in the open-normal
filtration of `G`**, together with a compatible filtered system of discrete
`Gᵢ`-modules `(Aᵢ)ᵢ` presenting a discrete `G`-module `A = varinjlim_i Aᵢ`.

The load-bearing hypotheses of the blueprint are carried **exactly**:

* the cofinality hypothesis `CofilteredSystem.cofinal` says only that for every
  open normal `U ⊴ G` some `ker φⱼ ⊆ U` — it does **not** force the `Gᵢ` finite
  (blueprint: "it does *not* force the `Gᵢ` to be finite");
* each coefficient module `Aᵢ` is required to be discrete via the project's
  `ContinuousCohomology.IsDiscrete`, and so is `A`.

## Main definitions

* `ContinuousCohomology.CofilteredSystem k G` — the bundled abstract data:
  the index preorder `I` (a directed, nonempty preorder, the standard model of a
  filtered/cofiltered index), the profinite groups `grp i`, the continuous
  surjections `proj i : G ↠ grp i`, the inverse-system transitions
  `grpTrans`, the **cofinality hypothesis**, the discrete `grp i`-modules
  `mod i` with their transition maps `modTrans`, and the discrete `G`-module `A`
  with the coefficient maps `coeff i : res φᵢ Aᵢ ⟶ A`.

* `CofilteredSystem.inflTrans` — the inflated transition map
  `res φᵢ Aᵢ ⟶ res φⱼ Aⱼ` in `Rep k G` (for `i ≤ j`), the underlying linear map
  being that of `modTrans`, `G`-equivariant because `φⱼ` factors `φᵢ` through
  `Gⱼ ↠ Gᵢ`.

* `CofilteredSystem.inflatedFunctor` — the direct system `I ⥤ Rep k G`,
  `i ↦ res φᵢ Aᵢ`, along the inflated transitions; and
  `CofilteredSystem.inflatedCocone`, its cocone with apex `A` given by the
  coefficient maps.

* `CofilteredSystem.IsFunctorLimit` — the predicate exhibiting `A` as the
  filtered colimit `varinjlim_i Aᵢ` in `Rep k G`, i.e. that `inflatedCocone` is
  a colimit cocone. This is the "`A = varinjlim_i Aᵢ`" datum the general-case
  argument consumes.

## Modelling notes

The blueprint's index is a cofiltered category; we model it by a **directed,
nonempty preorder** `I`, the standard cofinal/filtered index. The *groups* form
the inverse system (transition maps `grp j ⟶ grp i` for `i ≤ j`, `j` finer),
the *modules* the direct system (`mod i` maps into `mod j` after inflation). The
finite-layer specialization `Gᵢ = G/U`, `Aᵢ = A^U` (indexed by the open normal
subgroups `U`) recovers `profinite-cohom:colim`
(`isColimit_finiteLayerCocone`, clause (a)); this structure is instantiable by
that system (a sanity check, not carried out here).

## Reuse

`ProfiniteGrp` (`Topology.Algebra.Category.ProfiniteGrp.Basic`) for the profinite
groups; `Rep.res` / `Rep.resFunctor` (`RepresentationTheory.Rep.Res`) for
inflation of coefficients; `ContinuousCohomology.IsDiscrete`
(`FiniteLayers.lean`) for discreteness; `OpenNormalSubgroup`
(`Topology.Algebra.OpenSubgroup`) for the open-normal filtration.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Representation

namespace ContinuousCohomology

universe u

variable (k : Type u) [CommRing k]
  (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The abstract **cofiltered system** underlying the general case of
`blueprint.tex \label{profinite-cohom:functor-limit}`: a cofiltered system of
profinite groups `(grp i)` with continuous surjections `proj i : G ↠ grp i`
(cofinal kernels) and a compatible filtered system of discrete modules `(mod i)`
with `A = varinjlim_i mod i`. -/
-- blueprint.tex profinite-cohom:functor-limit (Prop; general-case data)
structure CofilteredSystem : Type (u + 1) where
  /-- The index of the (co)filtered system, modelled as a preorder. -/
  I : Type u
  /-- The index is a preorder. -/
  [preorder : Preorder I]
  /-- The index is upward directed (filtered). -/
  [directed : IsDirected I (· ≤ ·)]
  /-- The index is nonempty. -/
  [nonempty : Nonempty I]
  /-- The profinite groups `Gᵢ` of the inverse system. -/
  grp : I → ProfiniteGrp.{u}
  /-- The continuous projections `φᵢ : G ↠ Gᵢ`. -/
  proj : (i : I) → ContinuousMonoidHom G (grp i)
  /-- Each `φᵢ` is surjective (`G = varprojlim Gᵢ`). -/
  proj_surjective : ∀ i, Function.Surjective (proj i)
  /-- The inverse-system transition maps `Gⱼ ↠ Gᵢ` for `i ≤ j`. -/
  grpTrans : ⦃i j : I⦄ → i ≤ j → (grp j ⟶ grp i)
  /-- Compatibility of the transitions with the projections:
  `φᵢ = (Gⱼ ↠ Gᵢ) ∘ φⱼ`. -/
  grpTrans_proj : ∀ ⦃i j : I⦄ (h : i ≤ j),
    (grpTrans h).hom.comp (proj j) = proj i
  /-- Functoriality of the inverse system: identity transition is the identity. -/
  grpTrans_id : ∀ i : I, grpTrans (le_refl i) = 𝟙 (grp i)
  /-- Functoriality of the inverse system: composition of transitions. -/
  grpTrans_comp : ∀ ⦃i j l : I⦄ (h₁ : i ≤ j) (h₂ : j ≤ l),
    grpTrans h₂ ≫ grpTrans h₁ = grpTrans (h₁.trans h₂)
  /-- **Cofinality hypothesis** (load-bearing, carried exactly): for every open
  normal `U ⊴ G` there is an index `j` with `ker φⱼ ⊆ U`. It does *not* force the
  `Gᵢ` to be finite. -/
  cofinal : ∀ U : OpenNormalSubgroup G, ∃ j : I, (proj j).toMonoidHom.ker ≤ (U : Subgroup G)
  /-- The discrete `Gᵢ`-modules `Aᵢ` of the filtered system. -/
  mod : (i : I) → Rep k (grp i)
  /-- Each coefficient module `Aᵢ` is discrete. -/
  mod_discrete : ∀ i : I, IsDiscrete (mod i)
  /-- The transition maps `Aᵢ → Aⱼ` of the direct system: a `Gⱼ`-equivariant map
  from `Aᵢ` (inflated to `Gⱼ` along `Gⱼ ↠ Gᵢ`) to `Aⱼ`. -/
  modTrans : ⦃i j : I⦄ → (h : i ≤ j) →
    (Rep.res (grpTrans h).hom.toMonoidHom (mod i) ⟶ mod j)
  /-- Functoriality of the direct system (identity), at the underlying-map level. -/
  modTrans_id : ∀ i : I, (modTrans (le_refl i)).hom.toLinearMap = LinearMap.id
  /-- Functoriality of the direct system (composition), at the underlying-map
  level. -/
  modTrans_comp : ∀ ⦃i j l : I⦄ (h₁ : i ≤ j) (h₂ : j ≤ l),
    (modTrans (h₁.trans h₂)).hom.toLinearMap
      = (modTrans h₂).hom.toLinearMap.comp (modTrans h₁).hom.toLinearMap
  /-- The colimit module `A = varinjlim_i Aᵢ` as a `G`-representation. -/
  A : Rep k G
  /-- `A` is a discrete `G`-module. -/
  A_discrete : IsDiscrete A
  /-- The coefficient maps `res φᵢ Aᵢ ⟶ A` (each `Aᵢ` inflated to `G` along
  `φᵢ`), the coprojections of the direct system into `A`. -/
  coeff : (i : I) → (Rep.res (proj i).toMonoidHom (mod i) ⟶ A)
  /-- Compatibility of the coefficient maps with the transitions, at the
  underlying-map level: `coeff j ∘ Aᵢ→Aⱼ = coeff i`. -/
  coeff_naturality : ∀ ⦃i j : I⦄ (h : i ≤ j),
    (coeff j).hom.toLinearMap.comp (modTrans h).hom.toLinearMap = (coeff i).hom.toLinearMap

namespace CofilteredSystem

variable {k G}
variable (S : CofilteredSystem k G)

instance : Preorder S.I := S.preorder
instance : IsDirected S.I (· ≤ ·) := S.directed
instance : Nonempty S.I := S.nonempty

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Pointwise form of `grpTrans_proj`: `(Gⱼ ↠ Gᵢ)(φⱼ g) = φᵢ g`. -/
-- blueprint.tex profinite-cohom:functor-limit (φᵢ factors through Gⱼ)
theorem grpTrans_proj_apply ⦃i j : S.I⦄ (h : i ≤ j) (g : G) :
    (S.grpTrans h).hom (S.proj j g) = S.proj i g := by
  have := DFunLike.congr_fun (S.grpTrans_proj h) g
  simpa [ContinuousMonoidHom.coe_comp] using this

/-- The **inflated transition map** `res φᵢ Aᵢ ⟶ res φⱼ Aⱼ` in `Rep k G`
(for `i ≤ j`): the same underlying linear map as `modTrans h`, which is
`G`-equivariant because `φⱼ` factors `φᵢ` through `Gⱼ ↠ Gᵢ`. -/
-- blueprint.tex profinite-cohom:functor-limit (Aᵢ inflated along φᵢ)
@[implicit_reducible]
noncomputable def inflTrans ⦃i j : S.I⦄ (h : i ≤ j) :
    Rep.res (S.proj i).toMonoidHom (S.mod i) ⟶ Rep.res (S.proj j).toMonoidHom (S.mod j) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((S.modTrans h).hom.toLinearMap) (fun g v => by
      have hc := Rep.hom_comm_apply (S.modTrans h) (S.proj j g) v
      rw [Rep.coe_res_obj_ρ',
        show (S.grpTrans h).hom.toMonoidHom (S.proj j g) = S.proj i g
          from S.grpTrans_proj_apply h g] at hc
      rw [Rep.coe_res_obj_ρ']
      exact hc)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem inflTrans_hom_toLinearMap ⦃i j : S.I⦄ (h : i ≤ j) :
    (S.inflTrans h).hom.toLinearMap = (S.modTrans h).hom.toLinearMap := rfl

/-- The **inflated direct system** `I ⥤ Rep k G`, `i ↦ res φᵢ Aᵢ`, with the
inflated transition maps. Its filtered colimit is `A` (see `IsFunctorLimit`). -/
-- blueprint.tex profinite-cohom:functor-limit (the direct system `res φᵢ Aᵢ`)
noncomputable def inflatedFunctor : S.I ⥤ Rep k G where
  obj i := Rep.res (S.proj i).toMonoidHom (S.mod i)
  map {i j} f := S.inflTrans (leOfHom f)
  map_id i := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
    rw [inflTrans_hom_toLinearMap, Rep.hom_id, Representation.IntertwiningMap.toLinearMap_id]
    exact S.modTrans_id i
  map_comp {i j l} f g := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
    rw [inflTrans_hom_toLinearMap, Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
      inflTrans_hom_toLinearMap, inflTrans_hom_toLinearMap]
    exact S.modTrans_comp (leOfHom f) (leOfHom g)

-- The `attribute [implicit_reducible]` commands in this file tag transparent wrappers —
-- functor/cocone/natural-transformation literals and one-line composites — so that the
-- proofs about them typecheck at `.implicit` transparency (PORT_STANDARD.md rules 2-3;
-- verdicts in `dashboard/definitions/<definition>.json`). They are separate commands rather than
-- `@[implicit_reducible]` attributes on the declarations because rule 5 diffs the
-- declaration lines against `port-source`.
attribute [implicit_reducible] inflatedFunctor


omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem inflatedFunctor_obj (i : S.I) :
    S.inflatedFunctor.obj i = Rep.res (S.proj i).toMonoidHom (S.mod i) := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem inflatedFunctor_map ⦃i j : S.I⦄ (f : i ⟶ j) :
    S.inflatedFunctor.map f = S.inflTrans (leOfHom f) := rfl

/-- The **inflated cocone** with apex `A`: the direct system `inflatedFunctor`
maps to `A` via the coefficient morphisms `coeff i`. -/
-- blueprint.tex profinite-cohom:functor-limit (coprojections `res φᵢ Aᵢ ⟶ A`)
noncomputable def inflatedCocone : Cocone S.inflatedFunctor where
  pt := S.A
  ι :=
    { app := fun i => S.coeff i
      naturality := fun i j f => by
        change S.inflTrans (leOfHom f) ≫ S.coeff j = S.coeff i ≫ 𝟙 S.A
        rw [Category.comp_id]
        refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
        rw [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
          inflTrans_hom_toLinearMap]
        exact S.coeff_naturality (leOfHom f) }

-- (tag, see the note above)
attribute [implicit_reducible] inflatedCocone


omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem inflatedCocone_pt : S.inflatedCocone.pt = S.A := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem inflatedCocone_ι_app (i : S.I) : S.inflatedCocone.ι.app i = S.coeff i := rfl

/-- The predicate that the abstract system genuinely presents
`A = varinjlim_i Aᵢ`: the inflated cocone `inflatedCocone` is a colimit cocone in
`Rep k G`. This is the "`A = varinjlim_i Aᵢ`" datum consumed by the general-case
argument of `profinite-cohom:functor-limit`. -/
-- blueprint.tex profinite-cohom:functor-limit (`A = varinjlim_i Aᵢ`)
def IsFunctorLimit : Prop := Nonempty (IsColimit S.inflatedCocone)

-- (tag, see the note above)
attribute [implicit_reducible] IsFunctorLimit


/-!
## The cochain map `κ`

Building on `foundations:cochain-complex` naturality
(`groupCohomology.cochainsMap`), we assemble the cochain map
`κ : colim_i C•(Gᵢ, Aᵢ) → C•(G, A)` and state that it is a degreewise
isomorphism of complexes. -/

open groupCohomology

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Pointwise form of `coeff_naturality`: `coeff j (Aᵢ→Aⱼ v) = coeff i v`. -/
-- blueprint.tex profinite-cohom:functor-limit (compatibility of coefficient maps)
theorem coeff_naturality_apply ⦃i j : S.I⦄ (h : i ≤ j)
    (v : S.mod i) :
    (S.coeff j).hom ((S.modTrans h).hom v) = (S.coeff i).hom v := by
  have := congr($(S.coeff_naturality h) v)
  simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply] at this
  exact this

/-- The **cochain map component** `κᵢ : C•(Gᵢ, Aᵢ) → C•(G, A)` induced by the
compatible pair `(φᵢ : G ↠ Gᵢ, coeff i : Aᵢ → A)` via the pull-back
functoriality of **continuous** cochains along the continuous surjection `φᵢ`
(`contCochainsMap`). This is faithful to the blueprint's `C^n(G,A)` being the
continuous inhomogeneous cochains. -/
-- blueprint.tex profinite-cohom:functor-limit (the map κᵢ, on continuous cochains)
noncomputable def kappaComponent (i : S.I) :
    contCochainComplex (S.mod i) ⟶ contCochainComplex S.A :=
  contCochainsMap (S.proj i).toMonoidHom (S.proj i).continuous_toFun (S.coeff i)

-- (tag, see the note above)
attribute [implicit_reducible] kappaComponent


/-- The **transition cochain map** `C•(Gᵢ, Aᵢ) → C•(Gⱼ, Aⱼ)` (for `i ≤ j`)
induced by the pair `(Gⱼ ↠ Gᵢ, Aᵢ → Aⱼ)`, on continuous cochains. -/
-- blueprint.tex profinite-cohom:functor-limit (transition maps of the direct system)
noncomputable def cochainTrans ⦃i j : S.I⦄ (h : i ≤ j) :
    contCochainComplex (S.mod i) ⟶ contCochainComplex (S.mod j) :=
  contCochainsMap (S.grpTrans h).hom.toMonoidHom (S.grpTrans h).hom.continuous_toFun
    (S.modTrans h)

-- (tag, see the note above)
attribute [implicit_reducible] cochainTrans


omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
-- blueprint.tex profinite-cohom:functor-limit (κᵢ compatible with transitions)
-- The elementwise steps compare the two spellings of the carrier ↑(contCochain _ n); that used to
-- be a declared seam on `contCochain`/`contCochainComplex`, and is none since those wrappers are
-- `@[implicit_reducible]` at their definitions (CFT/ProfiniteCohomology/ContinuousCochain.lean).
/-- **Compatibility of the `κᵢ` with the transition maps**: the `κᵢ` form a
cocone over the cochain direct system, i.e. `cochainTrans h ≫ κⱼ = κᵢ`. -/
theorem cochainTrans_comp_kappaComponent ⦃i j : S.I⦄ (h : i ≤ j) :
    S.cochainTrans h ≫ S.kappaComponent j = S.kappaComponent i := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun g => ?_))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [cochainTrans, kappaComponent, kappaComponent]
  rw [contCochainsMap_f_hom_apply, contCochainsMap_f_hom_apply, contCochainsMap_f_hom_apply,
    S.coeff_naturality_apply h]
  refine congrArg (S.coeff i).hom (congrArg x.val (funext fun t => ?_))
  exact S.grpTrans_proj_apply h (g t)

/-- The **cochain direct system** `I ⥤ CochainComplex (ModuleCat k) ℕ`,
`i ↦ C•(Gᵢ, Aᵢ)`, with the transition cochain maps `cochainTrans`. Its filtered
colimit is `colim_i C•(Gᵢ, Aᵢ)`. -/
-- blueprint.tex profinite-cohom:functor-limit (the direct system C•(Gᵢ,Aᵢ))
noncomputable def cochainSystem : S.I ⥤ CochainComplex (ModuleCat.{u} k) ℕ where
  obj i := contCochainComplex (S.mod i)
  map {i j} f := S.cochainTrans (leOfHom f)
  map_id i := by
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun g => ?_))
    rw [cochainTrans, contCochainsMap_f_hom_apply]
    simp only [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_coe, id_eq]
    have hg : (fun t => (S.grpTrans (le_refl i)).hom.toMonoidHom (g t)) = g := by
      funext t
      rw [S.grpTrans_id i]
      rfl
    rw [hg]
    simp only [← Representation.IntertwiningMap.toLinearMap_apply]
    rw [S.modTrans_id i]
    rfl
  map_comp {i j l} f g := by
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun gg => ?_))
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [cochainTrans, contCochainsMap_f_hom_apply, cochainTrans, cochainTrans,
      contCochainsMap_f_hom_apply, contCochainsMap_f_hom_apply]
    simp only [← Representation.IntertwiningMap.toLinearMap_apply]
    have hgt : (fun t => (S.grpTrans ((leOfHom f).trans (leOfHom g))).hom.toMonoidHom (gg t))
        = (fun t => (S.grpTrans (leOfHom f)).hom.toMonoidHom
            ((S.grpTrans (leOfHom g)).hom.toMonoidHom (gg t))) := by
      funext t
      rw [← S.grpTrans_comp (leOfHom f) (leOfHom g)]
      rfl
    rw [hgt, S.modTrans_comp (leOfHom f) (leOfHom g), LinearMap.comp_apply]

-- (tag, see the note above)
attribute [implicit_reducible] cochainSystem


omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem cochainSystem_obj (i : S.I) :
    S.cochainSystem.obj i = contCochainComplex (S.mod i) := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem cochainSystem_map ⦃i j : S.I⦄ (f : i ⟶ j) :
    S.cochainSystem.map f = S.cochainTrans (leOfHom f) := rfl

/-- The cocone over the cochain direct system with apex `C•(G, A)` and structure
maps the components `κᵢ`. Cocone compatibility is
`cochainTrans_comp_kappaComponent`. -/
-- blueprint.tex profinite-cohom:functor-limit (the κᵢ into C•(G,A))
noncomputable def kappaCocone : Cocone S.cochainSystem where
  pt := contCochainComplex S.A
  ι :=
    { app := fun i => S.kappaComponent i
      naturality := fun i j f => by
        change S.cochainTrans (leOfHom f) ≫ S.kappaComponent j
          = S.kappaComponent i ≫ 𝟙 _
        rw [Category.comp_id]
        exact S.cochainTrans_comp_kappaComponent (leOfHom f) }

-- (tag, see the note above)
attribute [implicit_reducible] kappaCocone


omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem kappaCocone_pt : S.kappaCocone.pt = contCochainComplex S.A := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem kappaCocone_ι_app (i : S.I) :
    S.kappaCocone.ι.app i = S.kappaComponent i := rfl

/-- The cochain map **`κ : colim_i C•(Gᵢ, Aᵢ) → C•(G, A)`** of the general case
of `profinite-cohom:functor-limit`, the canonical map out of the filtered colimit
of the cochain direct system induced by the compatible components `κᵢ`. -/
-- blueprint.tex profinite-cohom:functor-limit (the cochain map κ)
noncomputable def kappa :
    colimit S.cochainSystem ⟶ contCochainComplex S.A :=
  colimit.desc S.cochainSystem S.kappaCocone

-- (tag, see the note above)
attribute [implicit_reducible] kappa


omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Finite joint surjectivity of the coefficient maps** (general case of
`profinite-cohom:functor-limit`, *Surjectivity*): since `A = varinjlim_i Aᵢ`
(`hlim`) is a *filtered* colimit and `Rep k G` is a concrete category, any
*finite* family of elements of `A` is simultaneously in the image of a single
coefficient map `coeff j`, with `j` above any prescribed base index `k`. This is
the step "its finitely many values lie in a single `Aᵢ`" of the blueprint. -/
-- blueprint.tex profinite-cohom:functor-limit (finitely many values lie in one Aᵢ)
theorem exists_common_lift (hlim : S.IsFunctorLimit) {ι : Type u} [Finite ι]
    (v : ι → S.A) (k₀ : S.I) :
    ∃ (j : S.I) (_ : k₀ ≤ j) (w : ι → S.mod j), ∀ a, (S.coeff j).hom (w a) = v a := by
  classical
  have : IsFiltered S.I := inferInstance
  have : Fintype ι := Fintype.ofFinite ι
  have : PreservesColimitsOfShape S.I (forget (ModuleCat.{u} k)) := inferInstance
  have : PreservesColimit (S.inflatedFunctor ⋙ forget₂ (Rep.{u} k G) (ModuleCat.{u} k))
      (forget (ModuleCat.{u} k)) := inferInstance
  have : PreservesColimit S.inflatedFunctor (forget (Rep.{u} k G)) := by
    rw [show forget (Rep.{u} k G)
        = forget₂ (Rep.{u} k G) (ModuleCat.{u} k) ⋙ forget (ModuleCat.{u} k) from
        (HasForget₂.forget_comp).symm]
    infer_instance
  obtain ⟨hc⟩ := hlim
  have H : ∀ a, ∃ (j : S.I) (yv : S.mod j), (S.coeff j).hom yv = v a := by
    intro a
    obtain ⟨jj, yv, hyv⟩ :=
      Concrete.isColimit_exists_rep S.inflatedFunctor hc (v a)
    rw [inflatedCocone_ι_app] at hyv
    exact ⟨jj, yv, hyv⟩
  choose Jf yf hyf using H
  obtain ⟨M, hM⟩ := Finset.exists_le (insert k₀ (Finset.image Jf Finset.univ))
  have hkM : k₀ ≤ M := hM k₀ (Finset.mem_insert_self _ _)
  have hJfM : ∀ a, Jf a ≤ M := fun a =>
    hM (Jf a) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  refine ⟨M, hkM, fun a => (S.modTrans (hJfM a)).hom (yf a), fun a => ?_⟩
  rw [S.coeff_naturality_apply (hJfM a) (yf a)]
  exact hyf a

omit [TotallyDisconnectedSpace G] in
/-- **The factoring heart of surjectivity** (general case of
`profinite-cohom:functor-limit`, *Surjectivity* paragraph): every continuous
`n`-cochain `y : Gⁿ → A` factors, up to the coefficient map, through some
component — there is an index `i` and a continuous cochain `x ∈ Cⁿ(Gᵢ, Aᵢ)`
with `κᵢ(x) = y`. Proof: `y` is locally constant with finite image on the
compact `Gⁿ` (`A` discrete), so factors through `(G/U)ⁿ`; its finitely many
values lie in some `Aᵢ` (`A = varinjlim Aᵢ` via `hlim`, `exists_common_lift`);
the cofinality hypothesis gives `j ≥ i` with `ker φⱼ ≤ U`, so `G ↠ G/U` factors
through `φⱼ : G ↠ Gⱼ` (surjective), yielding the preimage `x = yⱼ ∈ Cⁿ(Gⱼ, Aⱼ)`. -/
-- blueprint.tex profinite-cohom:functor-limit (κ surjective: the factoring heart)
-- Long proof (98 lines), PORT_STANDARD.md rule 7. (1) Is the length necessary? Yes: this is the
-- one genuinely constructive step of the blueprint argument and each of its five stages feeds the
-- next — the open normal `U` from continuity of `y`, the finite value family on `(G/U)ⁿ`, the
-- common lift `w`, the factoring map `ψ : Gⱼ → G/U` with `ψ ∘ φⱼ = mk` and its continuity, and
-- the open normal `V ≤ P` witnessing continuity of the assembled cochain `fx`.
-- (2) A general lemma to extract, or a construction to fix? The mathematical content that *is*
-- reusable is already extracted: `exists_common_lift` (the "finitely many values lie in one Aᵢ"
-- step) is its own lemma above, and the factoring map itself is Mathlib's
-- `MonoidHom.liftOfRightInverse`. What is left mentions the record `S` (`grp`, `proj`, `mod`,
-- `coeff`) and the local `U`, `j`, `w` throughout, so hoisting it would need five hypotheses and
-- have exactly one user. No construction looks wrong: the `Cⁿ` carrier being a `Submodule` of a
-- function space is what forces the `Subtype.ext`/`change` steps, and tagging its wrappers
-- removes them (done: `contCochain`, `contCochainComplex`, `contCochainSubmodule`,
-- `IsContinuousCochain`, `IsDiscrete` are `@[implicit_reducible]`, so this proof has no `ours`
-- seam left and needs no marker).
-- (3) Suboptimal or circular strategy? Not circular (`exists_common_lift` is proved from the
-- colimit hypothesis, never from this theorem). The alternative route — locally constant maps on
-- the profinite `Gⁿ` via `LocallyConstant` — needs API for locally constant functions on a
-- profinite group that Mathlib does not have at this commit, so the coset-tuple route is kept.
theorem exists_kappaComponent_preimage (hlim : S.IsFunctorLimit) (n : ℕ)
    (y : (contCochainComplex S.A).X n) :
    ∃ (i : S.I) (x : (contCochainComplex (S.mod i)).X n),
      (S.kappaComponent i).f n x = y := by
  classical
  obtain ⟨U, hcst, hfix⟩ := y.property
  have : (U : Subgroup G).Normal := U.isNormal'
  have hQfin : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  -- the finite value family on the coset tuples `(G/U)ⁿ`
  set v : (Fin n → G ⧸ (U : Subgroup G)) → S.A :=
    fun c => y.val (fun i => (c i).out) with hv
  -- cofinality: some `j₀` with `ker φⱼ₀ ≤ U`
  obtain ⟨j0, hj0⟩ := S.cofinal U
  -- a single index `j ≥ j₀` carrying preimages of all (finitely many) values
  obtain ⟨j, hj0j, w, hw⟩ := S.exists_common_lift hlim v j0
  -- `ker φⱼ ≤ ker φⱼ₀ ≤ U`
  have hker : (S.proj j).toMonoidHom.ker ≤ (U : Subgroup G) := by
    intro g hg
    have hg1 : S.proj j g = 1 := MonoidHom.mem_ker.mp hg
    apply hj0
    rw [MonoidHom.mem_ker]
    have h3 := S.grpTrans_proj_apply hj0j g
    rw [hg1, map_one] at h3
    exact h3.symm
  -- factor `G ↠ G/U` through `φⱼ : G ↠ Gⱼ`
  have hsurj : Function.Surjective ⇑(S.proj j).toMonoidHom := S.proj_surjective j
  set finv := Function.surjInv hsurj with hfinv
  have hrinv : Function.RightInverse finv ⇑(S.proj j).toMonoidHom :=
    Function.rightInverse_surjInv hsurj
  have hgker : (S.proj j).toMonoidHom.ker ≤ (QuotientGroup.mk' (U : Subgroup G)).ker := by
    rw [QuotientGroup.ker_mk']; exact hker
  set ψ : (S.grp j : Type u) →* G ⧸ (U : Subgroup G) :=
    (S.proj j).toMonoidHom.liftOfRightInverseAux finv hrinv
      (QuotientGroup.mk' (U : Subgroup G)) hgker with hψdef
  have hψ : ∀ g : G, ψ (S.proj j g) = QuotientGroup.mk g := by
    intro g
    have h := (S.proj j).toMonoidHom.liftOfRightInverseAux_comp_apply finv hrinv
      (QuotientGroup.mk' (U : Subgroup G)) hgker g
    rw [hψdef]
    exact h
  -- `ψ` is continuous (compact-to-Hausdorff quotient map `φⱼ`), so `ker ψ` is open
  have : DiscreteTopology (G ⧸ (U : Subgroup G)) := QuotientGroup.discreteTopology U.isOpen
  have hq : Topology.IsQuotientMap ⇑(S.proj j) :=
    Topology.IsQuotientMap.of_surjective_continuous (S.proj_surjective j)
      (S.proj j).continuous_toFun
  have hψcont : Continuous ψ := by
    rw [hq.continuous_iff]
    have hcomp : ψ ∘ ⇑(S.proj j) = ⇑(QuotientGroup.mk' (U : Subgroup G)) := by
      funext g; simpa using hψ g
    rw [hcomp]; exact QuotientGroup.continuous_mk
  have hkerψ_open : IsOpen {t : (S.grp j : Type u) | ψ t = 1} :=
    (isOpen_discrete {(1 : G ⧸ (U : Subgroup G))}).preimage hψcont
  -- the common stabiliser of the finitely many values `w c`, open since `Aⱼ` discrete
  set P : Set (S.grp j : Type u) := {t | ψ t = 1} ∩
      ⋂ c : (Fin n → G ⧸ (U : Subgroup G)), {t | (S.mod j).ρ t (w c) = w c} with hP
  have hPopen : IsOpen P :=
    hkerψ_open.inter (isOpen_iInter_of_finite fun c => S.mod_discrete j (w c))
  have hP1 : (1 : (S.grp j : Type u)) ∈ P := by
    refine ⟨by simp, ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, map_one, one_apply_eq_self, imp_true_iff]
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hPopen hP1
  -- the continuous cochain `x` on `Gⱼ`
  set fx : (Fin n → (S.grp j : Type u)) → S.mod j :=
    fun τ => w (fun i => ψ (τ i)) with hfx
  have hxmem : fx ∈ contCochainSubmodule (S.mod j) n := by
    refine ⟨V, ?_, ?_⟩
    · intro τ u hu
      change w (fun i => ψ ((τ * u) i)) = w (fun i => ψ (τ i))
      congr 1
      funext i
      have hu1 : ψ (u i) = 1 := (hV (SetLike.mem_coe.mpr (hu i))).1
      rw [Pi.mul_apply, map_mul, hu1, mul_one]
    · intro τ g hg
      have h2 := (hV (SetLike.mem_coe.mpr hg)).2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h2
      exact h2 (fun i => ψ (τ i))
  refine ⟨j, ⟨fx, hxmem⟩, ?_⟩
  apply Subtype.ext
  funext g'
  change (((S.kappaComponent j).f n).hom ⟨fx, hxmem⟩).val g' = y.val g'
  rw [kappaComponent, contCochainsMap_f_hom_apply]
  change (S.coeff j).hom (fx (fun t => (S.proj j).toMonoidHom (g' t))) = y.val g'
  have hfxval : fx (fun t => (S.proj j).toMonoidHom (g' t))
      = w (fun i => (QuotientGroup.mk (g' i) : G ⧸ (U : Subgroup G))) := by
    simp only [hfx]
    congr 1
    funext i
    exact hψ (g' i)
  rw [hfxval, hw]
  change y.val (fun i => (QuotientGroup.mk (g' i) : G ⧸ (U : Subgroup G)).out) = y.val g'
  have hmem : ∀ i, (g' i)⁻¹ * (QuotientGroup.mk (g' i) : G ⧸ (U : Subgroup G)).out ∈ U :=
    fun i => QuotientGroup.eq.mp (Quotient.out_eq' _).symm
  have harg : (g' * fun i => (g' i)⁻¹ * (QuotientGroup.mk (g' i) :
      G ⧸ (U : Subgroup G)).out) = fun i => (QuotientGroup.mk (g' i) :
      G ⧸ (U : Subgroup G)).out := by
    funext i; simp [Pi.mul_apply, mul_inv_cancel_left]
  have hval := hcst g' (fun i => (g' i)⁻¹ * (QuotientGroup.mk (g' i) :
    G ⧸ (U : Subgroup G)).out) hmem
  rw [harg] at hval
  exact hval

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex profinite-cohom:functor-limit (κ surjective, degreewise)
theorem kappa_f_surjective (hlim : S.IsFunctorLimit) (n : ℕ) :
    Function.Surjective ⇑((S.kappa).f n) := by
  intro y
  obtain ⟨i, x, hx⟩ := S.exists_kappaComponent_preimage hlim n y
  -- the colimit coprojection `ι_i` in degree `n` provides the preimage, since
  -- `ι_i ≫ κ = κᵢ` (`colimit.ι_desc`) and `(-).f n` is functorial.
  refine ⟨(colimit.ι S.cochainSystem i).f n x, ?_⟩
  have hmor : colimit.ι S.cochainSystem i ≫ S.kappa = S.kappaComponent i :=
    colimit.ι_desc S.kappaCocone i
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, hmor]
  exact hx

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Finite-image vanishing in the module colimit `A = varinjlim_j Aⱼ`**
(general case of `profinite-cohom:functor-limit`, *Injectivity* paragraph): if a
value `v ∈ Aᵢ` maps to `0` under the coprojection `coeff i : Aᵢ → A`, then some
transition map `Aᵢ → Aⱼ` (`j ≥ i`) already annihilates it.

This is the standard filtered-colimit vanishing fact
(`Concrete.isColimit_exists_of_rep_eq`), applied to the module direct system
`inflatedFunctor` whose colimit is `A` (via `hlim`), transported to `ModuleCat k`
along the (colimit-preserving) forgetful functor `forget₂ (Rep k G) (ModuleCat k)`. -/
-- blueprint.tex profinite-cohom:functor-limit (finite image dies in the colimit)
theorem exists_modTrans_eq_zero (hlim : S.IsFunctorLimit) {i : S.I} (v : S.mod i)
    (hv : (S.coeff i).hom v = 0) :
    ∃ (j : S.I) (h : i ≤ j), (S.modTrans h).hom v = 0 := by
  have : IsFiltered S.I := inferInstance
  have : PreservesColimitsOfShape S.I (forget (ModuleCat.{u} k)) := inferInstance
  have hD' : IsColimit ((forget₂ (Rep k G) (ModuleCat.{u} k)).mapCocone S.inflatedCocone) :=
    isColimitOfPreserves (forget₂ (Rep k G) (ModuleCat.{u} k)) (Classical.choice hlim)
  have h : ((forget₂ (Rep k G) (ModuleCat.{u} k)).mapCocone S.inflatedCocone).ι.app i v
         = ((forget₂ (Rep k G) (ModuleCat.{u} k)).mapCocone S.inflatedCocone).ι.app i 0 := by
    simp only [Functor.mapCocone_ι_app, inflatedCocone_ι_app,
      map_zero]
    exact hv
  obtain ⟨kk, f, gg, heqn⟩ :=
    Concrete.isColimit_exists_of_rep_eq
      (S.inflatedFunctor ⋙ forget₂ (Rep k G) (ModuleCat.{u} k)) hD' v 0 h
  refine ⟨kk, leOfHom f, ?_⟩
  have hthis : ((S.inflatedFunctor ⋙ forget₂ (Rep k G) (ModuleCat.{u} k)).map f) v
      = ((S.inflatedFunctor ⋙ forget₂ (Rep k G) (ModuleCat.{u} k)).map gg) 0 := heqn
  simp only [Functor.comp_map, inflatedFunctor_map,
    map_zero] at hthis
  exact hthis

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Uniform annihilation of the finitely many values of a continuous cochain**
(general case of `profinite-cohom:functor-limit`, *Injectivity* paragraph): given
`ξ ∈ Cⁿ(Gᵢ, Aᵢ)` all of whose values `ξ(σ)` are killed by `coeff i : Aᵢ → A`,
there is a single transition index `j ≥ i` whose transition `Aᵢ → Aⱼ`
annihilates *every* value `ξ(σ)`.

Since `ξ` factors through the finite quotient `(Gᵢ/U)ⁿ`, its values are indexed
by the finite type `Fin n → Gᵢ/U`; each is annihilated by some `Aᵢ → Aⱼᵥ`
(`exists_modTrans_eq_zero`), and a common upper bound `j` of the finitely many
`jᵥ` (`Finset.exists_le`, directedness) works for all of them. -/
-- blueprint.tex profinite-cohom:functor-limit (a common transition kills the finite image)
theorem exists_common_modTrans_eq_zero (hlim : S.IsFunctorLimit) {i : S.I} {n : ℕ}
    (ξ : contCochainSubmodule (S.mod i) n)
    (hξ : ∀ σ : Fin n → S.grp i, (S.coeff i).hom (ξ.val σ) = 0) :
    ∃ (j : S.I) (h : i ≤ j), ∀ σ : Fin n → S.grp i, (S.modTrans h).hom (ξ.val σ) = 0 := by
  classical
  obtain ⟨U, hc, _hv⟩ := ξ.property
  have hQfin : Finite (S.grp i ⧸ (U : Subgroup (S.grp i))) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup (S.grp i)) U.isOpen
  have : Fintype (Fin n → S.grp i ⧸ (U : Subgroup (S.grp i))) := Fintype.ofFinite _
  -- `ξ` is constant on the coset of `σ`, so it agrees with its coset representative.
  have hcell : ∀ σ : Fin n → S.grp i,
      ξ.val (fun t => (QuotientGroup.mk (σ t) : S.grp i ⧸ (U : Subgroup (S.grp i))).out)
        = ξ.val σ := by
    intro σ
    have hmem : ∀ t, (σ t)⁻¹ *
        (QuotientGroup.mk (σ t) : S.grp i ⧸ (U : Subgroup (S.grp i))).out ∈ U :=
      fun t => QuotientGroup.eq.mp (Quotient.out_eq' _).symm
    have harg : (σ * fun t => (σ t)⁻¹ *
          (QuotientGroup.mk (σ t) : S.grp i ⧸ (U : Subgroup (S.grp i))).out)
        = fun t => (QuotientGroup.mk (σ t) : S.grp i ⧸ (U : Subgroup (S.grp i))).out := by
      funext t; simp [Pi.mul_apply, mul_inv_cancel_left]
    have := hc σ (fun t => (σ t)⁻¹ *
      (QuotientGroup.mk (σ t) : S.grp i ⧸ (U : Subgroup (S.grp i))).out) hmem
    rw [harg] at this
    exact this
  -- choose, for each coset tuple, an index killing the corresponding value
  choose jf hle hz0 using fun c : Fin n → S.grp i ⧸ (U : Subgroup (S.grp i)) =>
    S.exists_modTrans_eq_zero hlim (ξ.val (fun t => (c t).out)) (hξ (fun t => (c t).out))
  obtain ⟨m, hm⟩ := Finset.exists_le (insert i (Finset.univ.image jf))
  refine ⟨m, hm i (Finset.mem_insert_self _ _), fun σ => ?_⟩
  set c : Fin n → S.grp i ⧸ (U : Subgroup (S.grp i)) := fun t => QuotientGroup.mk (σ t) with hcdef
  have hjfm : jf c ≤ m :=
    hm _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ c)))
  have hσ : ξ.val σ = ξ.val (fun t => (c t).out) := (hcell σ).symm
  rw [hσ]
  change (S.modTrans ((hle c).trans hjfm)).hom (ξ.val (fun t => (c t).out)) = 0
  rw [← Representation.IntertwiningMap.toLinearMap_apply, S.modTrans_comp (hle c) hjfm,
    LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply, hz0 c, map_zero]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Injectivity of `κ` in each degree** (general case of
`profinite-cohom:functor-limit`, *Injectivity* paragraph): if `ξᵢ ∈ Cⁿ(Gᵢ, Aᵢ)`
has `κᵢ(ξᵢ) = 0` in `Cⁿ(G, A)`, its associated cochain has finite image and
`Gⁿ → Aᵢ → A` is zero; since the image is finite and `A = varinjlim_j Aⱼ`, some
transition map `Aᵢ → Aⱼ` already annihilates it, so `ξᵢ` dies in the colimit. -/
-- blueprint.tex profinite-cohom:functor-limit (κ injective, degreewise)
-- Long proof (66 lines), PORT_STANDARD.md rule 7. (1) Is the length necessary? Mostly: the
-- mathematical content is already two lemmas above (`exists_modTrans_eq_zero` and
-- `exists_common_modTrans_eq_zero`); what remains is transport — a colimit representative for
-- `a`, the degreewise colimit through `eval n`, the cocone-leg identity `colimit.ι ≫ κ = κᵢ`,
-- and the passage from "the cochain dies in `Aⱼ`" to "the class is zero in the colimit".
-- (2) A general lemma to extract? The only candidate is the degreewise leg identity
-- `(colimit.ι F i).f n ≫ (colimit.desc F c).f n = (c.ι.app i).f n`; it is three lines here
-- (`HomologicalComplex.comp_f` + `colimit.ι_desc`) and has one other user in this file
-- (`kappa_f_surjective`), which is below the bar for a new public lemma; it belongs upstream in
-- `Algebra.Homology` if anywhere.
-- (3) Suboptimal or circular? Not circular — both extracted lemmas are proved from `hlim` and
-- Mathlib's `Concrete.isColimit_exists_of_rep_eq`, not from injectivity. The strategy is the
-- standard one for a filtered colimit of concrete categories.
theorem kappa_f_injective (hlim : S.IsFunctorLimit) (n : ℕ) :
    Function.Injective ⇑((S.kappa).f n) := by
  classical
  have : IsFiltered S.I := inferInstance
  have : PreservesColimitsOfShape S.I (forget (ModuleCat.{u} k)) := inferInstance
  -- The cochain colimit computed after `eval n`: `eval n` preserves the colimit.
  have hcolim : IsColimit
      ((HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n).mapCocone
      (colimit.cocone S.cochainSystem)) :=
    isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n)
      (colimit.isColimit S.cochainSystem)
  rw [show ⇑((S.kappa).f n) = ⇑((S.kappa).f n).hom from rfl, injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨i, ξ, rfl⟩ := Concrete.isColimit_exists_rep
    (S.cochainSystem ⋙ HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n) hcolim a
  -- Identify the colimit leg after `eval n`.
  have hleg : ((HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n).mapCocone
        (colimit.cocone S.cochainSystem)).ι.app i
      = (colimit.ι S.cochainSystem i).f n := by
    simp [Functor.mapCocone_ι_app]
  rw [hleg] at ha ⊢
  -- Reduce `ξ` to the definitionally-equal continuous-cochain type.
  set ξ' : ↑((contCochainComplex (S.mod i)).X n) := ξ with hξ'def
  -- The composite `colimit.ι ≫ κ` is the cocone leg `κᵢ`, degreewise.
  have hcompose : (colimit.ι S.cochainSystem i).f n ≫ (S.kappa).f n = (S.kappaComponent i).f n := by
    rw [← HomologicalComplex.comp_f]
    congr 1
    rw [show S.kappa = colimit.desc S.cochainSystem S.kappaCocone from rfl]
    simp [kappaCocone_ι_app]
  -- `κᵢ(ξ) = 0` as a continuous cochain on `G`.
  have hz2 : ((S.kappaComponent i).f n).hom ξ' = 0 := by
    have hcong := ConcreteCategory.congr_hom hcompose ξ'
    rw [ModuleCat.comp_apply] at hcong
    exact hcong.symm.trans ha
  -- Hence `coeff i` kills every value `ξ(σ)` (using surjectivity of `φᵢ`).
  have hzero : ∀ σ : Fin n → S.grp i, (S.coeff i).hom (ξ'.val σ) = 0 := by
    intro σ
    have hgσ : ∀ t, (S.proj i).toMonoidHom
        (Function.surjInv (S.proj_surjective i) (σ t)) = σ t :=
      fun t => Function.surjInv_eq (S.proj_surjective i) (σ t)
    have hval : (((S.kappaComponent i).f n).hom ξ').val
        (fun t => Function.surjInv (S.proj_surjective i) (σ t)) = 0 := by
      rw [hz2]; rfl
    rw [show S.kappaComponent i = contCochainsMap (S.proj i).toMonoidHom
        (S.proj i).continuous_toFun (S.coeff i) from rfl,
      contCochainsMap_f_hom_apply] at hval
    rw [show (fun t => (S.proj i).toMonoidHom
        (Function.surjInv (S.proj_surjective i) (σ t))) = σ from funext hgσ] at hval
    exact hval
  -- A single transition `Aᵢ → Aⱼ` annihilates the finite image, so `ξ` dies.
  obtain ⟨j, hij, hj⟩ := S.exists_common_modTrans_eq_zero hlim ξ' hzero
  have hcochain : ((S.cochainTrans hij).f n).hom ξ' = 0 := by
    refine Subtype.ext (funext fun g => ?_)
    change (((S.cochainTrans hij).f n).hom ξ').val g = 0
    rw [cochainTrans, contCochainsMap_f_hom_apply]
    exact hj (fun t => (S.grpTrans hij).hom.toMonoidHom (g t))
  have hw : (colimit.ι S.cochainSystem i).f n
      = (S.cochainTrans hij).f n ≫ (colimit.ι S.cochainSystem j).f n := by
    rw [← HomologicalComplex.comp_f]
    congr 1
    exact (colimit.w S.cochainSystem (homOfLE hij)).symm
  have hcongw := ConcreteCategory.congr_hom hw ξ'
  have e1 := CategoryTheory.comp_apply ((S.cochainTrans hij).f n)
    ((colimit.ι S.cochainSystem j).f n) ξ'
  refine hcongw.trans (e1.trans ?_)
  rw [show ((S.cochainTrans hij).f n) ξ' = 0 from hcochain]
  exact map_zero _

omit [TotallyDisconnectedSpace G] in
/-- **`κ` is a degreewise isomorphism of complexes** (general case of
`profinite-cohom:functor-limit`): in each degree `n`, `κ.f n` is an isomorphism
of `k`-modules. Surjectivity comes from a continuous cochain on the compact `G`
being locally constant with finite image (so it factors through a finite
quotient, and cofinality provides an index `j`); injectivity from a finite image
dying in the colimit `A = varinjlim Aⱼ`. -/
-- blueprint.tex profinite-cohom:functor-limit (κ is a degreewise iso)
theorem isIso_kappa_f (hlim : S.IsFunctorLimit) (n : ℕ) :
    IsIso ((S.kappa).f n) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨S.kappa_f_injective hlim n, S.kappa_f_surjective hlim n⟩

omit [TotallyDisconnectedSpace G] in
/-- **`κ` is an isomorphism of cochain complexes** (general case of
`profinite-cohom:functor-limit`): degreewise-iso (`isIso_kappa_f`) upgrades to an
isomorphism of the underlying complexes via `HomologicalComplex.isIso_of_components`. -/
-- blueprint.tex profinite-cohom:functor-limit (κ is an iso of complexes)
theorem isIso_kappa (hlim : S.IsFunctorLimit) : IsIso S.kappa := by
  have : ∀ n : ℕ, IsIso ((S.kappa).f n) := fun n => S.isIso_kappa_f hlim n
  exact HomologicalComplex.Hom.isIso_of_components S.kappa

/-!
## Passage to cohomology

From the degreewise iso `κ` we conclude the blueprint proposition
`varinjlim_i Hⁿ(Gᵢ, Aᵢ) ≅ Hⁿ(G, A)` (`profinite-cohom:functor-limit`, final
step). We model `Hⁿ_cont(Gᵢ, Aᵢ) = contCohomology (mod i) n` (the homology of the
continuous cochain complex, **not** abstract `groupCohomology`) and
`varinjlim_i Hⁿ = colimit` of the induced direct system of cohomology modules;
the conclusion is the composite of

* `colimHomologyIso`: filtered colimits commute with cohomology, i.e.
  `varinjlim_i Hⁿ(Gᵢ,Aᵢ) ≅ Hⁿ(colim_i C•(Gᵢ,Aᵢ))` (exactness of filtered
  colimits in `ModuleCat k`, `AB5`), and
* the homology of the iso `κ`, `Hⁿ(colim_i C•(Gᵢ,Aᵢ)) ≅ Hⁿ(G, A)`.
-/

/-- The **cohomology direct system** `I ⥤ ModuleCat k`, `i ↦ Hⁿ(Gᵢ, Aᵢ)`,
obtained by post-composing the cochain direct system with the `n`th homology
functor. Its filtered colimit is `varinjlim_i Hⁿ(Gᵢ, Aᵢ)`. -/
-- blueprint.tex profinite-cohom:functor-limit (the system Hⁿ(Gᵢ,Aᵢ))
noncomputable def cohomologyFunctor (n : ℕ) : S.I ⥤ ModuleCat.{u} k :=
  S.cochainSystem ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) n

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem cohomologyFunctor_obj (n : ℕ) (i : S.I) :
    (S.cohomologyFunctor n).obj i = (contCochainComplex (S.mod i)).homology n := rfl

/-- Identification of the value `(cohomologyFunctor n).obj i` with the profinite
continuous cohomology `Hⁿ_cont(Gᵢ, Aᵢ) = contCohomology (mod i) n`. This holds
definitionally, since `contCohomology M n := (contCochainComplex M).homology n`
(`ContinuousCochain.lean`) and `cohomologyFunctor_obj` is `rfl`.

The apex is the **continuous** cohomology, *not* the abstract
`groupCohomology (mod i) n`, which is strictly larger for profinite `Gᵢ`. -/
-- blueprint.tex profinite-cohom:colim (Hⁿ(C^•(Gᵢ,Aᵢ)) = Hⁿ_cont(Gᵢ,Aᵢ))
noncomputable def cohomologyFunctorObjIso (n : ℕ) (i : S.I) :
    (S.cohomologyFunctor n).obj i ≅ contCohomology (S.mod i) n :=
  Iso.refl _

-- blueprint.tex profinite-cohom:colim-mathlib (AB5: filtered colimits commute with homology)

/-- Pointwise computation of homology in a functor category: for a short complex `T` of functors
`J ⥤ ModuleCat k`, the diagram `j ↦ Hⁿ(T at j)` (i.e. `functorEquivalence.functor.obj T` followed
by the homology functor) is naturally isomorphic to the pointwise homology `T.homology`.

Each component is `T.mapHomologyIso (evaluation j)`, using that evaluation functors preserve
homology; naturality is `ShortComplex.homologyMap_mapNatTrans`. -/
noncomputable def functorEquivalenceHomologyIso {J : Type u} [SmallCategory J]
    (T : ShortComplex (J ⥤ ModuleCat.{u} k)) :
    (ShortComplex.functorEquivalence J (ModuleCat.{u} k)).functor.obj T ⋙
        ShortComplex.homologyFunctor (ModuleCat.{u} k)
      ≅ (ShortComplex.homologyFunctor (J ⥤ ModuleCat.{u} k)).obj T :=
  NatIso.ofComponents
    (fun j => T.mapHomologyIso ((evaluation J (ModuleCat.{u} k)).obj j))
    (by
      intro i j f
      change ShortComplex.homologyMap (T.mapNatTrans ((evaluation J (ModuleCat.{u} k)).map f)) ≫
          (T.mapHomologyIso ((evaluation J (ModuleCat.{u} k)).obj j)).hom = _
      rw [ShortComplex.homologyMap_mapNatTrans]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, evaluation_map_app]
      rfl)

-- (tag, see the note above)
attribute [implicit_reducible] functorEquivalenceHomologyIso


/-- The natural transformation `evaluation j ⟶ colim` (on `(J ⥤ ModuleCat k) ⥤ ModuleCat k`) whose
component at a functor `F` is the colimit inclusion `colimit.ι F j`. -/
noncomputable def colimIotaNatTrans {J : Type u} [SmallCategory J] (j : J) :
    (evaluation J (ModuleCat.{u} k)).obj j ⟶ colim :=
  { app := fun F => colimit.ι F j
    naturality := fun _ _ φ => (ι_colimMap φ j).symm }

-- (tag, see the note above)
attribute [implicit_reducible] colimIotaNatTrans


/-- The homology functor preserves the colimit of a diagram of the form
`functorEquivalence.functor.obj T` (a short complex of functors `J ⥤ ModuleCat k`, viewed as a
diagram of short complexes). The explicit `ShortComplex.colimitCocone` has apex
`colim.mapShortComplex.obj T`, so its image under homology is identified — via
`functorEquivalenceHomologyIso`, the colimit inclusions, and `T.mapHomologyIso colim`
(colim preserves homology, AB5) — with the colimit of the pointwise homologies. -/
lemma preservesColimit_homologyFunctor_functorEquivalence
    {J : Type u} [SmallCategory J] [IsFiltered J] (T : ShortComplex (J ⥤ ModuleCat.{u} k)) :
    PreservesColimit ((ShortComplex.functorEquivalence J (ModuleCat.{u} k)).functor.obj T)
      (ShortComplex.homologyFunctor (ModuleCat.{u} k)) := by
  set K := (ShortComplex.functorEquivalence J (ModuleCat.{u} k)).functor.obj T with hK
  set H := ShortComplex.homologyFunctor (ModuleCat.{u} k) with hH
  refine preservesColimit_of_preserves_colimit_cocone (ShortComplex.isColimitColimitCocone K) ?_
  set c := ShortComplex.colimitCocone K with hc
  refine IsColimit.ofIsoColimit (colimit.isColimit (K ⋙ H)) ?_
  refine Cocone.ext
    (HasColimit.isoOfNatIso (functorEquivalenceHomologyIso T) ≪≫
      (T.mapHomologyIso colim).symm) ?_
  intro j
  simp only [Functor.mapCocone_ι_app]
  change colimit.ι (K ⋙ H) j ≫ _ ≫ _ = H.map (c.ι.app j)
  rw [← Category.assoc, HasColimit.ι_isoOfNatIso_hom]
  have hc2 : c.ι.app j = T.mapNatTrans (colimIotaNatTrans j) := by
    apply ShortComplex.hom_ext <;> rfl
  rw [hc2]
  change _ = ShortComplex.homologyMap (T.mapNatTrans (colimIotaNatTrans j))
  rw [ShortComplex.homologyMap_mapNatTrans]
  rfl

/-- **Filtered colimits commute with homology of short complexes in `ModuleCat k`**
(`profinite-cohom:colim-mathlib`): the homology functor
`ShortComplex.homologyFunctor (ModuleCat k)` preserves filtered colimits.

This is the load-bearing exactness input: `ModuleCat k` satisfies `AB5`
(`Mathlib.Algebra.Category.ModuleCat.AB`), i.e. filtered colimits preserve finite
limits; being a left adjoint the colimit functor also preserves finite colimits,
hence preserves homology, whence the homology functor commutes with filtered
colimits. -/
theorem preservesColimitsOfShape_shortComplexHomologyFunctor
    {J : Type u} [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (ShortComplex.homologyFunctor (ModuleCat.{u} k)) where
  preservesColimit {K} := by
    have : PreservesColimit
        (((ShortComplex.functorEquivalence J (ModuleCat.{u} k)).inverse ⋙
          (ShortComplex.functorEquivalence J (ModuleCat.{u} k)).functor).obj K)
        (ShortComplex.homologyFunctor (ModuleCat.{u} k)) :=
      preservesColimit_homologyFunctor_functorEquivalence
        ((ShortComplex.functorEquivalence J (ModuleCat.{u} k)).inverse.obj K)
    exact preservesColimit_of_iso_diagram _
      ((ShortComplex.functorEquivalence J (ModuleCat.{u} k)).counitIso.app K)

/-- The `HomologicalComplex.shortComplexFunctor` over `ModuleCat k` preserves
colimits of any shape `J` for which `ModuleCat k` has colimits: colimits of
short complexes are computed componentwise, and each component `πₜ ∘ shortComplexFunctor`
is an `eval` functor, which preserves colimits. -/
-- blueprint.tex profinite-cohom:colim-mathlib (shortComplexFunctor preserves colimits)
noncomputable instance preservesColimitsOfShape_shortComplexFunctor
    {J : Type u} [SmallCategory J] {ι : Type} (c : ComplexShape ι) (i : ι)
    [HasColimitsOfShape J (ModuleCat.{u} k)] :
    PreservesColimitsOfShape J
      (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} k) c i) where
  preservesColimit := { preserves := fun {K} hc => ⟨by
    apply ShortComplex.isColimitOfIsColimitπ
    · exact isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{u} k) c (c.prev i)) hc
    · exact isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{u} k) c i) hc
    · exact isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{u} k) c (c.next i)) hc ⟩ }

/-- The `n`th homology functor on homological complexes over `ModuleCat k`
preserves filtered colimits, obtained by factoring
`homologyFunctor = shortComplexFunctor ⋙ ShortComplex.homologyFunctor` and
combining the two preservation facts. -/
-- blueprint.tex profinite-cohom:colim-mathlib (homologyFunctor preserves filtered colimits)
theorem preservesColimitsOfShape_homologyFunctor
    {J : Type u} [SmallCategory J] [IsFiltered J] {ι : Type} (c : ComplexShape ι) (n : ι) :
    PreservesColimitsOfShape J
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) c n) := by
  have := preservesColimitsOfShape_shortComplexHomologyFunctor (k := k) (J := J)
  have : PreservesColimitsOfShape J
      (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} k) c n ⋙
        ShortComplex.homologyFunctor (ModuleCat.{u} k)) := comp_preservesColimitsOfShape _ _
  exact preservesColimitsOfShape_of_natIso
    (HomologicalComplex.homologyFunctorIso (ModuleCat.{u} k) c n).symm

/-- **Filtered colimits commute with cohomology** (`profinite-cohom:colim-mathlib`):
`varinjlim_i Hⁿ(Gᵢ,Aᵢ) ≅ Hⁿ(colim_i C•(Gᵢ,Aᵢ))`. This is the exactness of
filtered colimits in `ModuleCat k` (`AB5`) together with their commutation with
homology (`preservesColimitsOfShape_homologyFunctor`), applied to the cochain
direct system `cochainSystem`; the iso is the canonical
`preservesColimitIso`. -/
-- blueprint.tex profinite-cohom:functor-limit (filtered colimits commute with cohomology)
noncomputable def colimHomologyIso (n : ℕ) :
    colimit (S.cohomologyFunctor n) ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) n).obj
        (colimit S.cochainSystem) :=
  haveI : IsFiltered S.I := inferInstance
  haveI := preservesColimitsOfShape_homologyFunctor (k := k) (J := S.I) (ComplexShape.up ℕ) n
  (preservesColimitIso
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) n)
    S.cochainSystem).symm

/-- **General case of `profinite-cohom:functor-limit`**: for every `n`, the
compatible maps `Hⁿ(Gᵢ, Aᵢ) → Hⁿ(G, A)` assemble into an isomorphism
`varinjlim_i Hⁿ(Gᵢ, Aᵢ) ≅ Hⁿ(G, A)`.

Proof: filtered colimits commute with cohomology (`colimHomologyIso`), then the
cochain map `κ`, being a degreewise isomorphism (`isIso_kappa`), induces an
isomorphism on the `n`th homology `Hⁿ(colim_i C•(Gᵢ,Aᵢ)) ≅ Hⁿ(G, A)`.

The finite-layer specialization `Gᵢ = G/U`, `Aᵢ = A^U` (indexed by open normal
`U ⊴ G`) recovers `profinite-cohom:colim` (`isColimit_finiteLayerCocone`),
clause (a) of the proposition. -/
-- blueprint.tex profinite-cohom:functor-limit (varinjlim Hⁿ_cont(Gᵢ,Aᵢ) ≅ Hⁿ_cont(G,A))
noncomputable def functorLimitCohomologyIso (hlim : S.IsFunctorLimit) (n : ℕ) :
    colimit (S.cohomologyFunctor n) ≅ contCohomology S.A n :=
  haveI := S.isIso_kappa hlim
  S.colimHomologyIso n ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) n).mapIso
      (asIso S.kappa)

end CofilteredSystem

end ContinuousCohomology
