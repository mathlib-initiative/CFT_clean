/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCochain

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflation

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayerCocone

public import CFT.RepresentationTheory.Homological.ContCohomology.DiscreteContinuousComparison

public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Part 7: forgetful bridge `TopModuleCat → ModuleCat` for continuous cochains

Foundation layer of the colimit bridge for `profinite-cohom:colim`.

Mathlib's `continuousCohomology n X` is valued in `TopModuleCat k` and built
from `TopRep.homogeneousCochains X`, the invariants of the inductive homogeneous model
`TopRep.resolutionX X` (`X → C(G, X) → C(G, C(G, X)) → ⋯`). The inhomogeneous continuous
cochain complex `contCochainComplex` (`ContinuousCochain.lean`) is instead valued in
`ModuleCat k`. Reconciling the two requires moving everything into `ModuleCat k` via the
forgetful functor `forget₂ (TopModuleCat k) (ModuleCat k)` and identifying the *discrete*
coefficient objects (`discreteModel A`, and the finite layers
`(relInvariantsFunctor k U).obj (discreteModel A)`) with the plain representations
(`A`, `Rep.quotientToInvariants A U`) they model.

This module is stated on Mathlib's `TopRep` / object-level `continuousCohomology` API
(Mathlib #41144; Edison's ruling of 2026-09-30, `tasks/sources/CONTCOHOM_TOPREP.md` §2):
`(MultiInd.functor k G n).obj X` of `port-source` is `TopRep.resolutionX X n`,
`(homogeneousCochains k G).obj X` is `TopRep.homogeneousCochains X`,
`(continuousCohomology k G n).obj X` is `continuousCohomology n X`, `fixedRepTop A U` is
`(relInvariantsFunctor k U).obj (discreteModel A)`, and the group-pullback
`continuousGroupPullbackCochains φ` followed by a coefficient map `(homogeneousCochains k H).map f`
is the single upstream `ContinuousCohomology.cochainsMap φ f` (whose tower is
`ContinuousCohomology.resolutionMap φ f`). Declaration names, hypotheses and content are
unchanged. The finite layer is no longer *definitionally* a `discreteModel`, so it is identified
with `discreteModel (Rep.quotientToInvariants A U)` by the iso `relInvariantsDiscreteModelIso`.

## Main definitions

* `forgetTopModuleCat k`, `forgetCochainComplex k` — the forgetful functors.
* `discreteModelForgetIso A`, `fixedRepTopForgetIso A U` — the forgotten discrete models are
  the plain representations.
* `nestedUncurry`, `genUncurry` — uncurrying the nested model `C(G, C(G, …))` into `n`-ary
  functions; `nestedUncurryEquiv` — its image is the continuous cochains.
* `homogInhomogCochainIso A hA` — the homogeneous ↔ inhomogeneous cochain complex iso.
* `bridgeG`, `bridgeU` — the homology-level bridges, compatible with inflation
  (`bridgeU_comp_contCochainInflation`, `continuousInflationMap_comp_bridgeV`).

-- blueprint.tex profinite-cohom:colim (forgetful identification of the discrete model)
-/

@[expose] public section

open CategoryTheory Rep Representation ContinuousCohomology groupCohomology TopRep

namespace ContinuousCohomology

universe u

variable (k : Type u) [CommRing k] [TopologicalSpace k] [DiscreteTopology k]

/-- The forgetful functor `TopModuleCat k ⥤ ModuleCat k`, exposed under a stable
name for the colimit bridge. -/
-- blueprint.tex profinite-cohom:colim (forgetful functor)
noncomputable abbrev forgetTopModuleCat : TopModuleCat k ⥤ ModuleCat k :=
  forget₂ (TopModuleCat k) (ModuleCat k)

/-- The induced forgetful functor on cochain complexes
`CochainComplex (TopModuleCat k) ℕ ⥤ CochainComplex (ModuleCat k) ℕ`, obtained by
applying `forgetTopModuleCat k` degreewise. -/
-- blueprint.tex profinite-cohom:colim (forgetful functor on cochain complexes)
noncomputable abbrev forgetCochainComplex :
    CochainComplex (TopModuleCat k) ℕ ⥤ CochainComplex (ModuleCat k) ℕ :=
  (forgetTopModuleCat k).mapHomologicalComplex (ComplexShape.up ℕ)

variable {k}

section DiscreteModel

variable {G : Type u} [Monoid G]

/-- The `G`-equivariant `k`-linear isomorphism identifying the `ModuleCat k`
object underlying the topological model `discreteModel A` (moved into
`Action (TopModuleCat k) G` by `TopRep.toActionTopModFunc` and then into
`Action (ModuleCat k) G` via `(forgetTopModuleCat k).mapAction G`) with the representation `A`
itself. On underlying modules both sides are literally `A`, so the isomorphism is
the identity; equivariance is the definitional equality of the two `G`-actions
`A.ρ g`. -/
-- blueprint.tex profinite-cohom:colim (discreteModel A ≅ A after forgetting the topology)
noncomputable def discreteModelForgetIso (A : Rep k G) :
    ((forgetTopModuleCat k).mapAction G).obj (toActionTopModFunc.obj (discreteModel A)) ≅
      (RepToAction k G).obj A :=
  Action.mkIso (Iso.refl _) (fun g => by
    ext x
    rfl)

@[simp]
theorem discreteModelForgetIso_hom_hom (A : Rep k G) :
    (discreteModelForgetIso A).hom.hom = 𝟙 _ := rfl

@[simp]
theorem discreteModelForgetIso_inv_hom (A : Rep k G) :
    (discreteModelForgetIso A).inv.hom = 𝟙 _ := rfl

end DiscreteModel

section FixedLayers

variable {G : Type u} [Group G]

/-- The finite layer `(relInvariantsFunctor k U).obj (discreteModel A)` (the `U`-invariants of
the discrete model, with the subspace topology, as a `G ⧸ U`-representation) is the discrete
model of `Rep.quotientToInvariants A U`. The two carriers are different subtypes of `A` (the
`U`-invariants written `∀ n ∈ U, …` resp. `∀ n : U, …`), so this is a genuine iso; on
underlying vectors it is the identity of `A`. This replaces `port-source`'s definitional
equality `fixedRepTop A U = discreteModel (fixedRep A U)`.

`@[implicit_reducible]`: an iso relabel — both components are `ofHom` of the identity on
underlying vectors of `A` (only the subtype proofs are repackaged), the other fields being
`Prop`s, so consumers compare the two carriers elementwise without a transparency seam. -/
-- blueprint.tex profinite-cohom:colim (the finite layer A^U is the discrete model of A^U)
@[implicit_reducible]
noncomputable def relInvariantsDiscreteModelIso (A : Rep k G) (U : Subgroup G) [U.Normal] :
    (relInvariantsFunctor k U).obj (discreteModel A) ≅
      discreteModel (Rep.quotientToInvariants A U) where
  hom := ConcreteCategory.ofHom
    ⟨{ toFun := fun x => ⟨x.val, fun u => x.property u u.property⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       cont := continuous_def.2 fun _ _ => isOpen_discrete _ },
      fun g => QuotientGroup.induction_on g fun _ => rfl⟩
  inv := ConcreteCategory.ofHom
    ⟨{ toFun := fun x => ⟨x.val, fun n hn => x.property ⟨n, hn⟩⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       cont := continuous_def.2 fun _ _ =>
         @isOpen_discrete _ _ (discreteModel_discreteTopology _) _ },
      fun g => QuotientGroup.induction_on g fun _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- On underlying vectors, `relInvariantsDiscreteModelIso` is the identity of `A`. -/
@[simp]
theorem relInvariantsDiscreteModelIso_hom_apply (A : Rep k G) (U : Subgroup G) [U.Normal]
    (x : (relInvariantsFunctor k U).obj (discreteModel A)) :
    ((relInvariantsDiscreteModelIso A U).hom.hom x : Rep.quotientToInvariants A U).val =
      x.val := rfl

/-- On underlying vectors, the inverse of `relInvariantsDiscreteModelIso` is the identity of
`A`. -/
@[simp]
theorem relInvariantsDiscreteModelIso_inv_apply (A : Rep k G) (U : Subgroup G) [U.Normal]
    (x : Rep.quotientToInvariants A U) :
    ((relInvariantsDiscreteModelIso A U).inv.hom x).val = x.val := rfl

variable [TopologicalSpace G]

/-- The `G/U`-equivariant `k`-linear isomorphism identifying the `ModuleCat k`
object underlying the finite layer `(relInvariantsFunctor k U).obj (discreteModel A)`
(transported into `Action (ModuleCat k) (G ⧸ U)`) with the finite-layer representation
`Rep.quotientToInvariants A U`: `relInvariantsDiscreteModelIso` followed by
`discreteModelForgetIso` over the finite quotient `G ⧸ U`. -/
-- blueprint.tex profinite-cohom:colim (fixedRepTop A U ≅ fixedRep A U after forgetting)
noncomputable def fixedRepTopForgetIso (A : Rep k G) (U : OpenNormalSubgroup G) :
    ((forgetTopModuleCat k).mapAction (G ⧸ (U : Subgroup G))).obj
        (toActionTopModFunc.obj ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A))) ≅
      (RepToAction k (G ⧸ (U : Subgroup G))).obj (Rep.quotientToInvariants A (U : Subgroup G)) :=
  ((forgetTopModuleCat k).mapAction _).mapIso
      (toActionTopModFunc.mapIso (relInvariantsDiscreteModelIso A (U : Subgroup G))) ≪≫
    discreteModelForgetIso (Rep.quotientToInvariants A (U : Subgroup G))

/-- On underlying vectors, `fixedRepTopForgetIso` is the identity of `A` (at `port-source` the
two objects were definitionally equal and this was `= 𝟙 _`; the carriers now differ, see
`relInvariantsDiscreteModelIso`). -/
@[simp]
theorem fixedRepTopForgetIso_hom_hom (A : Rep k G) (U : OpenNormalSubgroup G)
    (x : (relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A)) :
    ((fixedRepTopForgetIso A U).hom.hom x : Rep.quotientToInvariants A (U : Subgroup G)).val =
      x.val := rfl

/-- On underlying vectors, the inverse of `fixedRepTopForgetIso` is the identity of `A`. -/
@[simp]
theorem fixedRepTopForgetIso_inv_hom (A : Rep k G) (U : OpenNormalSubgroup G)
    (x : Rep.quotientToInvariants A (U : Subgroup G)) :
    ((fixedRepTopForgetIso A U).inv.hom x :
        (relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A)).val = x.val := rfl

end FixedLayers

section NestedModel

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The nested homogeneous model object `C(G, C(G, …, C(G, A)))` (`n` copies of
`G`) as an object of `TopRep k G`: Mathlib's `TopRep.resolutionX` of the discrete model
`discreteModel A`. -/
-- blueprint.tex profinite-cohom:colim (nested homogeneous model object)
noncomputable abbrev nestedObj (A : Rep k G) (n : ℕ) : TopRep k G :=
  resolutionX (discreteModel A) n

/-- Base unfolding: the degree-`0` nested model is the discrete model itself
(`resolutionX X 0 = X`). -/
-- blueprint.tex profinite-cohom:colim (nested model, base)
theorem nestedObj_zero (A : Rep k G) : nestedObj A 0 = discreteModel A := rfl

/-- Step unfolding: the degree-`(n+1)` nested model is `C(G, -)` (Mathlib's
`TopRep.coind₁Functor`) applied to the degree-`n` one
(`resolutionX X (n+1) = (resolutionX X n).coind₁`). -/
-- blueprint.tex profinite-cohom:colim (nested model, step)
theorem nestedObj_succ (A : Rep k G) (n : ℕ) :
    nestedObj A (n + 1) = (coind₁Functor k G).obj (nestedObj A n) := rfl

/-- Underlying-module unfolding at degree `0`: the `k`-module underlying
`nestedObj A 0` is `A` itself. Both sides are literally `A`, so the equivalence
is the identity. -/
-- blueprint.tex profinite-cohom:colim (underlying module, base)
@[implicit_reducible]
noncomputable def nestedCarrierZero (A : Rep k G) :
    (nestedObj A 0).V ≃ₗ[k] A :=
  LinearEquiv.refl k _

/-- Underlying-module unfolding at degree `n+1`: the `k`-module underlying
`nestedObj A (n+1)` is `C(G, -)` of the degree-`n` underlying module. Since
`X.coind₁` has `.V = C(G, X.V)`, both sides are definitionally
equal and the equivalence is the identity. -/
-- blueprint.tex profinite-cohom:colim (underlying module, step)
@[implicit_reducible]
noncomputable def nestedCarrierSucc (A : Rep k G) (n : ℕ) :
    (nestedObj A (n + 1)).V ≃ₗ[k] C(G, (nestedObj A n).V) :=
  LinearEquiv.refl k _

/-- **Inductive `k`-linear uncurry map of the nested homogeneous model.**

For a discrete `A : Rep k G`, `nestedUncurry A n` is the `k`-linear map from the
module underlying the degree-`(n+1)` nested model `C(G, …, C(G, A))` into the
module of `(n+1)`-ary functions `(Fin (n+1) → G) → A`, defined by induction on
`n`: the outer `C(G, -)` is uncurried into one extra `G` argument, `Fin (n+1)`
being split head/tail via `Fin.cons`/`Fin.tail`. The image is *not* all
functions — the nested continuous-map model is a proper submodule (surjectivity
onto the continuous cochains is the sibling task `-2`). -/
-- blueprint.tex profinite-cohom:colim (inductive uncurry of the nested model)
noncomputable def nestedUncurry (A : Rep k G) :
    (n : ℕ) → (nestedObj A (n + 1)).V →ₗ[k] ((Fin (n + 1) → G) → A)
  | 0 =>
    { toFun := fun f x => nestedCarrierZero A (nestedCarrierSucc A 0 f (x 0))
      map_add' := by intro f g; ext x; simp
      map_smul' := by intro r f; ext x; simp }
  | (n + 1) =>
    { toFun := fun f x =>
        nestedUncurry A n (nestedCarrierSucc A (n + 1) f (x 0)) (Fin.tail x)
      map_add' := by intro f g; ext x; simp
      map_smul' := by intro r f; ext x; simp }

@[simp]
theorem nestedUncurry_zero_apply (A : Rep k G) (f : (nestedObj A 1).V)
    (x : Fin 1 → G) :
    nestedUncurry A 0 f x = nestedCarrierZero A (nestedCarrierSucc A 0 f (x 0)) :=
  rfl

@[simp]
theorem nestedUncurry_succ_apply (A : Rep k G) (n : ℕ)
    (f : (nestedObj A (n + 2)).V) (x : Fin (n + 2) → G) :
    nestedUncurry A (n + 1) f x =
      nestedUncurry A n (nestedCarrierSucc A (n + 1) f (x 0)) (Fin.tail x) :=
  rfl

/-- **Generic inductive uncurry map** of the nested homogeneous model over an
arbitrary `TopRep k G` coefficient `X` (not necessarily a
`discreteModel`). It is the exact analogue of `nestedUncurry`, but stated for a
general coefficient so it can be applied to the intermediate coefficient
`TopRep.res f B` appearing in the group-pullback `ContinuousCohomology.resolutionMap`. -/
-- blueprint.tex profinite-cohom:colim (underlying module unfolding, generic coefficient)
@[implicit_reducible]
noncomputable def genCarrierSucc (X : TopRep k G) (n : ℕ) :
    (resolutionX X (n + 1)).V ≃ₗ[k] C(G, (resolutionX X n).V) :=
  LinearEquiv.refl k _

-- blueprint.tex profinite-cohom:colim (generic inductive uncurry of the nested model)
noncomputable def genUncurry (X : TopRep k G) :
    (n : ℕ) → (resolutionX X (n + 1)).V →ₗ[k] ((Fin (n + 1) → G) → X.V)
  | 0 =>
    { toFun := fun f x => genCarrierSucc X 0 f (x 0)
      map_add' := by intro f g; funext x; rw [map_add]; rfl
      map_smul' := by intro r f; funext x; rw [map_smul]; rfl }
  | (n + 1) =>
    { toFun := fun f x =>
        genUncurry X n (genCarrierSucc X (n + 1) f (x 0)) (Fin.tail x)
      map_add' := by
        intro f g; funext x
        rw [map_add, ContinuousMap.add_apply, map_add]; rfl
      map_smul' := by
        intro r f; funext x
        rw [map_smul, ContinuousMap.smul_apply, map_smul]; rfl }

omit [DiscreteTopology k] in
@[simp]
theorem genUncurry_zero_apply (X : TopRep k G)
    (f : (resolutionX X 1).V) (x : Fin 1 → G) :
    genUncurry X 0 f x = genCarrierSucc X 0 f (x 0) := rfl

omit [DiscreteTopology k] in
@[simp]
theorem genUncurry_succ_apply (X : TopRep k G) (n : ℕ)
    (f : (resolutionX X (n + 2)).V)
    (x : Fin (n + 2) → G) :
    genUncurry X (n + 1) f x =
      genUncurry X n (genCarrierSucc X (n + 1) f (x 0)) (Fin.tail x) := rfl

omit [DiscreteTopology k] in
/-- One layer of Mathlib's group-pullback tower read through `genCarrierSucc`:
`resolutionMap φ f (n+1)` sends `F` to `resolutionMap φ f n ∘ F ∘ φ`. -/
theorem genCarrierSucc_resolutionMap {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) {X : TopRep k G} {Y : TopRep k H}
    (f : TopRep.res (φ : H →* G) X ⟶ Y) (n : ℕ) (x : (resolutionX X (n + 1)).V) (t : H) :
    genCarrierSucc Y n ((resolutionMap φ f (n + 1)).hom x) t =
      (resolutionMap φ f n).hom (genCarrierSucc X n x (φ t)) := by
  rw [resolutionMap_succ]
  rfl

omit [DiscreteTopology k] in
/-- **Compatibility of `genUncurry` with Mathlib's group-pullback tower.** For a continuous
group homomorphism `φ : H →ₜ* G` and a coefficient morphism `f : res φ X ⟶ Y`, reading off an
`(n+1)`-ary slot of `ContinuousCohomology.resolutionMap φ f (n+1)` applied to `x` at `g` is `f`
of the slot of `x` at `φ ∘ g`: `resolutionMap` sends `F` to `f ∘ F ∘ φ` layer by layer. This is
the single upstream-API statement that `port-source`'s `genUncurry_map` (coefficient naturality)
and `genUncurry_pull` (group pullback) specialise. -/
-- blueprint.tex profinite-cohom:colim (genUncurry commutes with the group-pullback)
theorem genUncurry_resolutionMap {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) {X : TopRep k G} {Y : TopRep k H}
    (f : TopRep.res (φ : H →* G) X ⟶ Y) (n : ℕ) (x : (resolutionX X (n + 1)).V)
    (g : Fin (n + 1) → H) :
    genUncurry Y n ((resolutionMap φ f (n + 1)).hom x) g =
      f.hom (genUncurry X n x (fun i => φ (g i))) := by
  induction n with
  | zero =>
    rw [genUncurry_zero_apply, genUncurry_zero_apply, genCarrierSucc_resolutionMap,
      resolutionMap_zero]
  | succ n ih =>
    rw [genUncurry_succ_apply, genUncurry_succ_apply, genCarrierSucc_resolutionMap, ih]
    rfl

omit [DiscreteTopology k] in
/-- **Naturality of `genUncurry` in the coefficient.** For a morphism
`φ : X ⟶ Y` of topological representations, the degreewise image
`resolutionMap (ContinuousMonoidHom.id G) φ (n+1)` (Mathlib's functoriality of the tower
`resolutionX` in the coefficient) intertwines the two uncurry maps: reading a
slot off after applying `φ` degreewise equals applying `φ` on the value after
reading the slot. The special case `φ = id` of the group of
`genUncurry_resolutionMap`. -/
-- blueprint.tex profinite-cohom:colim (naturality of the generic uncurry)
theorem genUncurry_map {X Y : TopRep k G} (φ : X ⟶ Y) (n : ℕ)
    (f : (resolutionX X (n + 1)).V) (g : Fin (n + 1) → G) :
    genUncurry Y n ((resolutionMap (ContinuousMonoidHom.id G) φ (n + 1)).hom f) g
      = φ.hom (genUncurry X n f g) :=
  genUncurry_resolutionMap (ContinuousMonoidHom.id G) φ n f g

/-- The generic uncurry over `discreteModel A` is the specialised `nestedUncurry A`. -/
theorem nestedUncurry_eq_genUncurry (A : Rep k G) : ∀ (n : ℕ)
    (y : (nestedObj A (n + 1)).V) (g : Fin (n + 1) → G),
    nestedUncurry A n y g = genUncurry (discreteModel A) n y g
  | 0, y, g => rfl
  | (n + 1), y, g => by
    rw [nestedUncurry_succ_apply, nestedUncurry_eq_genUncurry A n]
    rfl

/-- **`Fin.partialProd` commutes with a monoid homomorphism.**
`partialProd (φ ∘ s) j = φ (partialProd s j)`. This is the arithmetic core of the
inflation change of variables `(1, h₁, h₁h₂, …) ↦ (⟦1⟧, ⟦h₁⟧, ⟦h₁h₂⟧, …)`. -/
-- blueprint.tex profinite-cohom:colim (partialProd commutes with the quotient map)
theorem partialProd_monoidHom {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N)
    {m : ℕ} (s : Fin m → M) (j : Fin (m + 1)) :
    Fin.partialProd (fun i => φ (s i)) j = φ (Fin.partialProd s j) := by
  induction j using Fin.induction with
  | zero => simp [Fin.partialProd_zero]
  | succ i ih =>
    rw [Fin.partialProd_succ, Fin.partialProd_succ, ih, map_mul]

/-- Function-level form of `partialProd_monoidHom`, for rewriting under a binder. -/
theorem partialProd_comp_monoidHom {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N)
    {m : ℕ} (s : Fin m → M) :
    Fin.partialProd (fun i => φ (s i)) = fun j => φ (Fin.partialProd s j) :=
  funext (partialProd_monoidHom φ s)

/-- **The inductive uncurry map is injective**: a nested continuous function is
determined by its values. By induction on `n`, splitting the argument as
`Fin.cons` head/tail and using injectivity of the underlying-module unfoldings
and `ContinuousMap` extensionality. -/
-- blueprint.tex profinite-cohom:colim (nested model injects into n-ary functions)
theorem nestedUncurry_injective (A : Rep k G) (n : ℕ) :
    Function.Injective (nestedUncurry A n) := by
  induction n with
  | zero =>
    intro f g h
    apply (nestedCarrierSucc A 0).injective
    ext p
    have hp := congrFun h (fun _ => p)
    rw [nestedUncurry_zero_apply, nestedUncurry_zero_apply] at hp
    exact (nestedCarrierZero A).injective hp
  | succ n ih =>
    intro f g h
    apply (nestedCarrierSucc A (n + 1)).injective
    refine ContinuousMap.ext fun p => ?_
    apply ih
    funext y
    have hp := congrFun h (Fin.cons p y)
    rw [nestedUncurry_succ_apply, nestedUncurry_succ_apply, Fin.cons_zero, Fin.tail_cons] at hp
    exact hp

/-- The degree-`(n+1)` underlying-module unfolding `nestedCarrierSucc A n` (a
`LinearEquiv.refl`, hence the identity into the definitionally equal
compact-open mapping space `C(G, (nestedObj A n).V)`) is continuous. -/
theorem continuous_nestedCarrierSucc (A : Rep k G) (n : ℕ) :
    Continuous (nestedCarrierSucc A n) :=
  continuous_id

section Image

variable [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TopologicalSpace k] in
/-- **Continuous map into a discrete module ⇒ continuous inhomogeneous cochain**
(general arity). A continuous function `φ : (Fin n → G) → A` from the compact
power of a profinite group into a discrete module `A` (open stabilisers,
`IsDiscrete`) is a continuous inhomogeneous `n`-cochain: there is a single open
normal `U` making `φ` constant on `Uⁿ`-cosets with all (finitely many) values
fixed by `U`. This is the general-arity form of the degree ≤ 2 continuity
bridges in `TateCohomology.ContinuousExtensionClass`. -/
-- blueprint.tex profinite-cohom:colim (continuous cochains factor through `(G/U)^n`)
-- Length (≈90 lines): necessary — this is the compactness argument itself (pointwise local
-- constancy on an open box around each point, a finite subcover of the compact `Gⁿ`, and one
-- open normal subgroup inside the finitely many witnesses and stabilisers); the chart lookup
-- shared by the two conclusions is hoisted into the single `cover` step.  No general lemma to
-- extract: Mathlib has no uniform-open-normal-subgroup form of `IsLocallyConstant` for maps out of
-- a profinite power, and the three steps share their local data.  Direct strategy, not circular;
-- no construction is at fault.
theorem isContinuousCochain_of_continuous {A : Rep k G} [TopologicalSpace A]
    [DiscreteTopology A] (hA : IsDiscrete A) {n : ℕ} (φ : (Fin n → G) → A)
    (hφ : Continuous φ) : IsContinuousCochain A φ := by
  classical
  -- Pointwise local constancy: near each `p` there is an open normal `U p` with
  -- `φ` constant on `p · (U p)ⁿ`.
  have pointwise : ∀ p : Fin n → G, ∃ U : OpenNormalSubgroup G,
      ∀ u : Fin n → G, (∀ i, u i ∈ U) → φ (p * u) = φ p := by
    intro p
    have hop : IsOpen (φ ⁻¹' {φ p}) := hφ.isOpen_preimage _ (isOpen_discrete _)
    have hT : Continuous (fun u : Fin n → G => p * u) :=
      continuous_const.mul continuous_id
    have hopT : IsOpen ((fun u : Fin n → G => p * u) ⁻¹' (φ ⁻¹' {φ p})) :=
      hop.preimage hT
    have h1 : (1 : Fin n → G) ∈ (fun u : Fin n → G => p * u) ⁻¹' (φ ⁻¹' {φ p}) := by
      simp only [Set.mem_preimage, mul_one, Set.mem_singleton_iff]
    obtain ⟨I, V, hV, hVsub⟩ := isOpen_pi_iff.mp hopT 1 h1
    -- A single open nbhd of `1` inside every relevant box coordinate.
    set Ω : Set G := ⋂ i ∈ I, V i with hΩ
    have hΩopen : IsOpen Ω := isOpen_biInter_finset fun i hi => (hV i hi).1
    have hΩ1 : (1 : G) ∈ Ω := by
      simp only [hΩ, Set.mem_iInter]
      intro i hi
      simpa using (hV i hi).2
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hΩopen hΩ1
    refine ⟨U, fun u hu => ?_⟩
    have hubox : u ∈ Set.pi (↑I) V := by
      intro i hi
      have hui := hU (SetLike.mem_coe.mpr (hu i))
      exact (Set.mem_iInter₂.mp hui) i hi
    have hres := hVsub hubox
    simpa [Set.mem_preimage, Set.mem_singleton_iff] using hres
  choose U hU using pointwise
  -- The open cover `O p = p · (U p)ⁿ`.
  set O : (Fin n → G) → Set (Fin n → G) := fun p =>
    {q | ∀ i, (p i)⁻¹ * q i ∈ U p} with hO
  have hOopen : ∀ p, IsOpen (O p) := by
    intro p
    have hrw : O p =
        (fun q : Fin n → G => fun i => (p i)⁻¹ * q i) ⁻¹'
          (Set.univ.pi fun _ => (U p : Set G)) := by
      ext q
      simp only [hO, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
        forall_true_left, SetLike.mem_coe]
    rw [hrw]
    exact (continuous_pi fun i => continuous_const.mul (continuous_apply i)).isOpen_preimage _
      (isOpen_set_pi Set.finite_univ fun _ _ => (U p).isOpen)
  have hOmem : ∀ p, p ∈ O p := by
    intro p i; simp only [inv_mul_cancel]; exact one_mem _
  have hcover : (Set.univ : Set (Fin n → G)) ⊆ ⋃ p, O p :=
    fun q _ => Set.mem_iUnion.2 ⟨q, hOmem q⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hOopen hcover
  -- A single open normal `V` inside all the `U p` and all stabilisers of `φ p`.
  set P : Set G := (⋂ p ∈ s, (U p : Set G)) ∩ (⋂ p ∈ s, {g : G | A.ρ g (φ p) = φ p})
    with hP
  have hPopen : IsOpen P :=
    (isOpen_biInter_finset fun p _ => (U p).isOpen).inter
      (isOpen_biInter_finset fun p _ => hA (φ p))
  have hP1 : (1 : G) ∈ P := by
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_iInter]; intro p _; exact SetLike.mem_coe.mpr (one_mem _)
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro p _; simp
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hPopen hP1
  have hVU : ∀ (p : Fin n → G), p ∈ s → ∀ g ∈ V, g ∈ U p := by
    intro p hps g hg
    have h := (hV (SetLike.mem_coe.mpr hg)).1
    rw [Set.mem_iInter₂] at h
    exact SetLike.mem_coe.mp (h p hps)
  -- Every `σ` lies in some chart `O p` of the subcover, and `φ σ = φ p` there.
  have cover : ∀ σ : Fin n → G, ∃ p ∈ s, (∀ i, (p i)⁻¹ * σ i ∈ U p) ∧ φ σ = φ p := by
    intro σ
    have hmemq : σ ∈ ⋃ p ∈ s, O p := hs (Set.mem_univ _)
    rw [Set.mem_iUnion₂] at hmemq
    obtain ⟨p, hps, hp⟩ := hmemq
    have hσ : σ = p * (fun i => (p i)⁻¹ * σ i) := by
      funext i; simp only [Pi.mul_apply]; group
    refine ⟨p, hps, hp, ?_⟩
    conv_lhs => rw [hσ]
    exact hU p _ hp
  refine ⟨V, ?_, ?_⟩
  · -- constancy on `Vⁿ`-cosets
    intro σ u hu
    obtain ⟨p, hps, hp, key1⟩ := cover σ
    have hσu : σ * u = p * (fun i => (p i)⁻¹ * σ i * u i) := by
      funext i; simp only [Pi.mul_apply]; group
    have key2 : φ (σ * u) = φ p := by
      rw [hσu]
      exact hU p _ fun i => mul_mem (hp i) (hVU p hps (u i) (hu i))
    rw [key2, key1]
  · -- values fixed by `V`
    intro σ g hg
    obtain ⟨p, hps, -, key1⟩ := cover σ
    rw [key1]
    have h := (hV (SetLike.mem_coe.mpr hg)).2
    rw [Set.mem_iInter₂] at h
    exact h p hps

omit [TotallyDisconnectedSpace G] in
/-- **Joint continuity of the uncurry map.** `(f, x) ↦ nestedUncurry A n f x` is
continuous from the (compact-open) nested model and `Fin (n+1) → G` into the
discretely-topologised module `(nestedObj A 0).V = A`. Proved by induction on
`n` using evaluation continuity of `C(G, -)` (`G` compact `T2`, hence locally
compact) and the discrete topology on `A`. -/
-- blueprint.tex profinite-cohom:colim (joint continuity of the nested uncurry)
theorem nestedUncurry_continuous (A : Rep k G) (n : ℕ) :
    Continuous (fun p : (nestedObj A (n + 1)).V × (Fin (n + 1) → G) =>
      (nestedCarrierZero A).symm (nestedUncurry A n p.1 p.2)) := by
  -- We phrase the codomain via `(nestedCarrierZero A).symm`, landing the value
  -- genuinely in `(nestedObj A 0).V` (so the bundled `TopModuleCat` topology is
  -- available), rather than ascribing the raw `A`-valued term (which over-reduces
  -- the codomain to `↑A`, a type carrying no ambient topology).
  induction n with
  | zero =>
    -- The value is definitionally `p.1 (p.2 0)` (the carrier equivs are `refl`);
    -- close by evaluation continuity of `C(G, -)`.
    have e : (fun p : (nestedObj A (0 + 1)).V × (Fin (0 + 1) → G) =>
        (nestedCarrierZero A).symm (nestedUncurry A 0 p.1 p.2)) =
          fun p => nestedCarrierSucc A 0 p.1 (p.2 0) := by
      funext p
      rw [nestedUncurry_zero_apply, LinearEquiv.symm_apply_apply]
    rw [e]
    exact Continuous.eval ((continuous_nestedCarrierSucc A 0).comp continuous_fst)
      ((continuous_apply 0).comp continuous_snd)
  | succ n ih =>
    have e : (fun p : (nestedObj A (n + 1 + 1)).V × (Fin (n + 1 + 1) → G) =>
        (nestedCarrierZero A).symm (nestedUncurry A (n + 1) p.1 p.2)) =
          fun p => (nestedCarrierZero A).symm
            (nestedUncurry A n (nestedCarrierSucc A (n + 1) p.1 (p.2 0)) (Fin.tail p.2)) := by
      funext p
      rw [nestedUncurry_succ_apply]
    rw [e]
    refine ih.comp (Continuous.prodMk ?_ ?_)
    · exact Continuous.eval ((continuous_nestedCarrierSucc A (n + 1)).comp continuous_fst)
        ((continuous_apply 0).comp continuous_snd)
    · exact (continuous_pi fun i : Fin (n + 1) => continuous_apply i.succ).comp continuous_snd

/-- **Continuity side lemma.** For a *discrete* `A : Rep k G` over a profinite
group `G`, every uncurried nested continuous function is a continuous
inhomogeneous cochain. -/
-- blueprint.tex profinite-cohom:colim (image of the uncurry map lands in continuous cochains)
theorem nestedUncurry_isContinuousCochain (A : Rep k G) (hA : IsDiscrete A) (n : ℕ)
    (f : (nestedObj A (n + 1)).V) :
    IsContinuousCochain A (nestedUncurry A n f) := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  refine isContinuousCochain_of_continuous hA (nestedUncurry A n f) ?_
  exact (nestedUncurry_continuous A n).comp (continuous_const.prodMk continuous_id)

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Continuity criterion: a map out of the topological group `G` that is constant
on the right cosets of an open normal subgroup `U` is continuous. Since the
cosets `g • U` are open, every preimage is a union of cosets, hence open, so the
map is locally constant — for an arbitrary topological codomain. -/
-- blueprint.tex profinite-cohom:colim (coset-locally-constant maps are continuous)
private theorem continuous_of_cosetConst {X : Type*} [TopologicalSpace X]
    (U : OpenNormalSubgroup G) (h : G → X)
    (hconst : ∀ (g u : G), u ∈ U → h (g * u) = h g) : Continuous h := by
  apply IsLocallyConstant.continuous
  intro s
  rw [isOpen_iff_mem_nhds]
  intro g hg
  refine Filter.mem_of_superset ((U.isOpen.leftCoset g).mem_nhds ⟨1, one_mem _, by simp⟩) ?_
  rintro y ⟨u, hu, rfl⟩
  change h (g * u) ∈ s
  rw [hconst g u hu]
  exact hg

omit [TopologicalSpace G] in
/-- Componentwise multiplication commutes with `Fin.cons`. -/
-- blueprint.tex profinite-cohom:colim (cons distributes over pointwise multiplication)
private theorem fin_cons_mul {m : ℕ} (a b : G) (s t : Fin m → G) :
    Fin.cons (a * b) (s * t) = (Fin.cons a s * Fin.cons b t : Fin (m + 1) → G) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [Fin.cons_zero, Fin.cons_succ, Pi.mul_apply]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Surjectivity onto continuous cochains.** Every continuous inhomogeneous
`(n+1)`-cochain arises from a nested continuous map. -/
-- blueprint.tex profinite-cohom:colim (continuous cochains lie in the image of the uncurry map)
-- Length (≈70 lines): necessary — induction on the arity, currying the first argument; the two
-- coset-constancy computations already share the extracted `fin_cons_mul` and
-- `continuous_of_cosetConst`.  Direct strategy, not circular; no construction is at fault.
theorem contCochainSubmodule_le_range (A : Rep k G) (_hA : IsDiscrete A) (n : ℕ) :
    contCochainSubmodule A (n + 1) ≤ LinearMap.range (nestedUncurry A n) := by
  induction n with
  | zero =>
    -- Base case: a continuous `1`-cochain `F` is the uncurrying of the
    -- continuous map `g ↦ F (fun _ => g)`.
    intro F hF
    obtain ⟨U, hc, hv⟩ := hF
    rw [LinearMap.mem_range]
    refine ⟨⟨fun g => F (fun _ => g), ?_⟩, ?_⟩
    · apply continuous_of_cosetConst U
      intro g u hu
      exact hc (fun _ => g) (fun _ => u) (fun _ => hu)
    funext x
    rw [nestedUncurry_zero_apply]
    change F (fun _ => x 0) = F x
    congr 1
    funext i
    exact congrArg x (Fin.fin_one_eq_zero i).symm
  | succ n ih =>
    -- Inductive step: curry `F` in its first argument. Each section
    -- `F_g = fun y => F (cons g y)` is a continuous `(n+1)`-cochain, so by `ih`
    -- it is the uncurrying of some `ψ g` in the degree-`(n+1)` nested model.
    -- Constancy of `F_g` (hence of `ψ g`) on the cosets of `U` makes
    -- `g ↦ ψ g` continuous, i.e. an element of the degree-`(n+2)` model.
    intro F hF
    obtain ⟨U, hc, hv⟩ := hF
    have hFg : ∀ g, (fun y => F (Fin.cons g y)) ∈ contCochainSubmodule A (n + 1) := by
      intro g
      refine ⟨U, ?_, ?_⟩
      · intro σ u hu
        change F (Fin.cons g (σ * u)) = F (Fin.cons g σ)
        have hcm : (Fin.cons g (σ * u) : Fin (n + 2) → G) =
            Fin.cons g σ * (Fin.cons (1 : G) u : Fin (n + 2) → G) := by
          have := fin_cons_mul (G := G) g 1 σ u
          simpa using this
        rw [hcm]
        refine hc _ _ ?_
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa using hu j
      · intro σ g' hg'
        change A.ρ g' (F (Fin.cons g σ)) = F (Fin.cons g σ)
        exact hv (Fin.cons g σ) g' hg'
    choose ψ hψ using fun g => LinearMap.mem_range.mp (ih (hFg g))
    have hψconst : ∀ (g u : G), u ∈ U → ψ (g * u) = ψ g := by
      intro g u hu
      apply nestedUncurry_injective A n
      rw [hψ (g * u), hψ g]
      funext y
      show F (Fin.cons (g * u) y) = F (Fin.cons g y)
      have hcm : (Fin.cons (g * u) y : Fin (n + 2) → G) =
          Fin.cons g y * (Fin.cons u (1 : Fin (n + 1) → G) : Fin (n + 2) → G) := by
        have := fin_cons_mul (G := G) g u y 1
        simpa using this
      rw [hcm]
      refine hc _ _ ?_
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hu
      · simp
    have hψcont : Continuous ψ := continuous_of_cosetConst U ψ hψconst
    rw [LinearMap.mem_range]
    refine ⟨(⟨ψ, hψcont⟩ : C(G, (nestedObj A (n + 1)).V)), ?_⟩
    funext x
    rw [nestedUncurry_succ_apply]
    change nestedUncurry A n (ψ (x 0)) (Fin.tail x) = F x
    rw [hψ (x 0)]
    change F (Fin.cons (x 0) (Fin.tail x)) = F x
    rw [Fin.cons_self_tail]

/-- **Image characterization of the uncurry map.** The image of `nestedUncurry A n`
is exactly the submodule of continuous `(n+1)`-ary functions. -/
-- blueprint.tex profinite-cohom:colim (image of the uncurry map = continuous n-ary functions)
theorem nestedUncurry_range (A : Rep k G) (hA : IsDiscrete A) (n : ℕ) :
    LinearMap.range (nestedUncurry A n) = contCochainSubmodule A (n + 1) := by
  refine le_antisymm ?_ (contCochainSubmodule_le_range A hA n)
  rintro _ ⟨f, rfl⟩
  exact nestedUncurry_isContinuousCochain A hA n f

/-- **The uncurry equivalence `nestedUncurryEquiv A n`.** The `k`-linear
equivalence between the module underlying the degree-`(n+1)` nested homogeneous
model and the submodule of continuous `(n+1)`-ary functions. -/
-- blueprint.tex profinite-cohom:colim (the k-linear uncurry equivalence)
noncomputable def nestedUncurryEquiv (A : Rep k G) (hA : IsDiscrete A) (n : ℕ) :
    (nestedObj A (n + 1)).V ≃ₗ[k] ↥(contCochainSubmodule A (n + 1)) :=
  (LinearEquiv.ofInjective (nestedUncurry A n) (nestedUncurry_injective A n)).trans
    (LinearEquiv.ofEq _ _ (nestedUncurry_range A hA n))

@[simp]
theorem nestedUncurryEquiv_apply_coe (A : Rep k G) (hA : IsDiscrete A) (n : ℕ)
    (f : (nestedObj A (n + 1)).V) :
    ((nestedUncurryEquiv A hA n f : ↥(contCochainSubmodule A (n + 1))) :
        (Fin (n + 1) → G) → A) = nestedUncurry A n f :=
  rfl

end Image

/-- The `C(G, -)` action read through `nestedCarrierSucc`:
`(g • f)(t) = g • f(g⁻¹ t)` (`ContRepresentation.coind₁_apply_apply`). -/
theorem nestedCarrierSucc_ρ (A : Rep k G) (n : ℕ) (g : G) (f : (nestedObj A (n + 1)).V)
    (t : G) :
    nestedCarrierSucc A n ((nestedObj A (n + 1)).ρ g f) t =
      (nestedObj A n).ρ g (nestedCarrierSucc A n f (g⁻¹ * t)) :=
  ContRepresentation.coind₁_apply_apply _ g f t

/-- The action of the degree-`0` nested model read through `nestedCarrierZero` is the action
of `A` (`discreteModel_ρ_apply`). -/
theorem nestedCarrierZero_ρ (A : Rep k G) (g : G) (x : (nestedObj A 0).V) :
    nestedCarrierZero A ((nestedObj A 0).ρ g x) = A.ρ g (nestedCarrierZero A x) :=
  discreteModel_ρ_apply A g x

/-- **Action-transport lemma for the uncurry equivalence.**

For a discrete `A : Rep k G`, the homogeneous `G`-action on the nested model
(`(resolutionX (discreteModel A) (n+1)).ρ g`) is carried by
`nestedUncurry A n`, across the uncurry map, to the diagonal left-translation
action `(g · F)(g₀,…,gₙ) = g · F(g⁻¹ g₀, …, g⁻¹ gₙ)` on `(Fin (n+1) → G) → A`.

Proved by induction on `n` from `ContRepresentation.coind₁_apply_apply`
(`π.coind₁ g f x = π g (f (g⁻¹ * x))`): each inductive step
strips one outer `C(G, -)`, converting a `coind₁` action into a shift of the head
argument together with an inner action to which the induction hypothesis
applies. -/
-- blueprint.tex profinite-cohom:colim (action transport across the uncurry map)
theorem nestedUncurry_ρ (A : Rep k G) (n : ℕ) (g : G)
    (f : (nestedObj A (n + 1)).V) (x : Fin (n + 1) → G) :
    nestedUncurry A n ((nestedObj A (n + 1)).ρ g f) x =
      A.ρ g (nestedUncurry A n f (fun i => g⁻¹ * x i)) := by
  induction n with
  | zero =>
    rw [nestedUncurry_zero_apply, nestedUncurry_zero_apply, nestedCarrierSucc_ρ,
      nestedCarrierZero_ρ]
  | succ n ih =>
    -- Strip the outer `C(G, -)` action (`coind₁_apply_apply`), then apply the IH to the
    -- inner degree-`n` model on the head-shifted argument.
    rw [nestedUncurry_succ_apply, nestedUncurry_succ_apply, nestedCarrierSucc_ρ, ih]
    rfl

/-- **Uncurry at every degree** (including the base). For `m = 0` this is the
identification `(nestedObj A 0).V = A ≃ (Fin 0 → G) → A` (the constant function);
for `m = p+1` it is `nestedUncurry A p`. This uniform packaging lets the
alternating-sum formula for the homogeneous differential (`nestedUncurry_d_alt`)
be stated and proved by a single induction, mirroring the discrete
`multiIndDiscreteModuleEquiv`. -/
-- blueprint.tex profinite-cohom:colim (uncurry at every degree)
noncomputable def nestedUncurryAt (A : Rep k G) :
    (m : ℕ) → (nestedObj A m).V → (Fin m → G) → A
  | 0 => fun x _ => nestedCarrierZero A x
  | (m + 1) => nestedUncurry A m

theorem nestedUncurryAt_succ (A : Rep k G) (m : ℕ) :
    nestedUncurryAt A (m + 1) = nestedUncurry A m := rfl

/-- Degree-`0` value of `nestedUncurryAt`: the constant function at `nestedCarrierZero A x`. -/
theorem nestedUncurryAt_zero (A : Rep k G) (x : (nestedObj A 0).V) (t : Fin 0 → G) :
    nestedUncurryAt A 0 x t = nestedCarrierZero A x := rfl

theorem nestedUncurryAt_cons (A : Rep k G) (m : ℕ) (f : (nestedObj A (m + 1)).V)
    (a : G) (tl : Fin m → G) :
    nestedUncurryAt A (m + 1) f (Fin.cons a tl)
      = nestedUncurryAt A m (nestedCarrierSucc A m f a) tl := by
  cases m with
  | zero =>
    rw [nestedUncurryAt_succ, nestedUncurry_zero_apply, Fin.cons_zero, nestedUncurryAt_zero]
  | succ p =>
    rw [nestedUncurryAt_succ, nestedUncurry_succ_apply, nestedUncurryAt_succ,
      Fin.cons_zero, Fin.tail_cons]

/-- The degree-`0` homogeneous differential `TopRep.d _ 0 = coind₁ι` read through
`nestedCarrierSucc`: the constant function. -/
theorem nestedCarrierSucc_d_zero (A : Rep k G) (x : (nestedObj A 0).V) (g : G) :
    nestedCarrierSucc A 0 ((TopRep.d (discreteModel A) 0).hom x) g = x := by
  rw [nestedCarrierSucc, LinearEquiv.refl_apply]
  exact resolution_d_zero_apply k G (discreteModel A) x g

/-- The degree-`(n+1)` homogeneous differential `TopRep.d _ (n+1) = coind₁ι - coind₁Map (d n)`
read through `nestedCarrierSucc`. -/
theorem nestedCarrierSucc_d_succ (A : Rep k G) (n : ℕ) (x : (nestedObj A (n + 1)).V) (g : G) :
    nestedCarrierSucc A (n + 1) ((TopRep.d (discreteModel A) (n + 1)).hom x) g =
      x - (TopRep.d (discreteModel A) n).hom (nestedCarrierSucc A n x g) := by
  rw [nestedCarrierSucc, LinearEquiv.refl_apply, nestedCarrierSucc, LinearEquiv.refl_apply]
  exact resolution_d_succ_apply k G (discreteModel A) n x g

/-- **Alternating-sum formula for the transported homogeneous differential.**

For `x` in the underlying module of `resolutionX (discreteModel A) m`
and `y : Fin (m+1) → G`, the value at `y` of Mathlib's inductive homogeneous
coboundary `TopRep.d _ m` (pushed through the uncurry map) is the classical
homogeneous coboundary `∑_{i=0}^{m} (-1)^i · (delete coordinate i)`. This is the
profinite analogue of `multiIndDiscreteModuleEquiv_d_app`, proved by the same
induction peeling one `TopRep.d` layer at a time
(`d 0 = coind₁ι`, `d (n+1) = coind₁ι − coind₁Map (d n)`: `resolution_d_zero_apply`,
`resolution_d_succ_apply`), reusing the uncurry unfoldings `nestedUncurryAt_cons`
in place of `multiIndDiscreteModuleEquiv_succ_apply`. -/
-- blueprint.tex profinite-cohom:colim (alternating-sum formula for the homogeneous differential)
-- Length (≈45 lines): the same face-by-face induction as `multiIndDiscreteModuleEquiv_d_app`
-- (`DiscreteContinuousComparison`); the two towers read the layers through different carriers
-- (`C(G, -)` here, plain functions there), so a common lemma would need an abstraction over the
-- carrier identification that is longer than the proof.  Not circular.
theorem nestedUncurry_d_alt (A : Rep k G) :
    ∀ (m : ℕ) (x : (resolutionX (discreteModel A) m).V) (y : Fin (m + 1) → G),
      nestedUncurryAt A (m + 1) ((TopRep.d (discreteModel A) m).hom x) y
        = ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) •
            nestedUncurryAt A m x (fun j => y (i.succAbove j)) := by
  intro m
  induction m with
  | zero =>
    intro x y
    rw [nestedUncurryAt_succ, nestedUncurry_zero_apply, nestedCarrierSucc_d_zero,
      Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, nestedUncurryAt_zero]
  | succ n ih =>
    intro x y
    rw [nestedUncurryAt_succ, nestedUncurry_succ_apply, nestedCarrierSucc_d_succ, map_sub,
      Pi.sub_apply]
    have ihx := ih (nestedCarrierSucc A n x (y 0)) (Fin.tail y)
    rw [nestedUncurryAt_succ] at ihx
    rw [ihx]
    -- rewrite the recursive (`coind₁Map (d n)`) sum via the `Fin.cons`/`succAbove` identity
    have hrec : ∀ i : Fin (n + 1),
        nestedUncurryAt A n (nestedCarrierSucc A n x (y 0))
            (fun j => (Fin.tail y) (i.succAbove j))
        = nestedUncurryAt A (n + 1) x (fun j' => y ((i.succ).succAbove j')) := by
      intro i
      have harg : (fun j' => y ((i.succ).succAbove j'))
          = Fin.cons (y 0) (fun j => (Fin.tail y) (i.succAbove j)) := by
        funext j'
        refine Fin.cases ?_ (fun j => ?_) j'
        · simp
        · simp [Fin.succ_succAbove_succ, Fin.tail]
      rw [harg, nestedUncurryAt_cons]
    simp only [hrec]
    conv_rhs => rw [Fin.sum_univ_succ]
    have e0 : (-1 : k) ^ ((0 : Fin (n + 2)) : ℕ) • nestedUncurryAt A (n + 1) x
        (fun j => y ((0 : Fin (n + 2)).succAbove j))
        = nestedUncurry A n x (Fin.tail y) := by
      have htail : (fun j => y ((0 : Fin (n + 2)).succAbove j)) = Fin.tail y := by
        funext j
        rw [Fin.succAbove_zero, Fin.tail]
      rw [Fin.val_zero, pow_zero, one_smul, htail, nestedUncurryAt_succ]
    have esucc : (∑ i : Fin (n + 1), (-1 : k) ^ ((i.succ : Fin (n + 2)) : ℕ) •
          nestedUncurryAt A (n + 1) x (fun j => y ((i.succ).succAbove j)))
        = - ∑ i : Fin (n + 1), (-1 : k) ^ ((i : ℕ)) •
          nestedUncurryAt A (n + 1) x (fun j' => y ((i.succ).succAbove j')) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.val_succ, pow_succ, mul_comm, neg_one_mul, neg_smul]
    rw [e0, esucc, ← sub_eq_add_neg]

/-!
### Forward / backward degreewise cochain maps and the change of variables

We now build the two `k`-linear maps that turn the homogeneous invariants at
degree `n` into inhomogeneous continuous `n`-cochains and back, via the classical
change of variables `f_inh(h₁,…,hₙ) = f_hom(1, h₁, h₁h₂, …, h₁⋯hₙ)` (forward) and
`f_hom(g₀,…,gₙ) = g₀ · f_inh(g₀⁻¹g₁, …, g_{n-1}⁻¹gₙ)` (backward). The forward
change of variables is precomposition with `Fin.partialProd`; the backward one
carries the extra head twist `A.ρ (g 0)`.
-/

/-- The `G`-invariant submodule of the underlying module of the degree-`(n+1)`
nested homogeneous model — i.e. the submodule carried by `TopRep.invariants` in the
definition of `TopRep.homogeneousCochains`. Definitionally,
`↥(homogInvSub A n)` is the underlying module of
`((forgetCochainComplex k).obj (homogeneousCochains (discreteModel A))).X n`
(the shifted resolution `resolution'` sends degree `n` to degree `n+1`).

`@[implicit_reducible]`: a transparent wrapper — it is Mathlib's
`ContRepresentation.invariants` of the degree-`(n+1)` nested model, so the homogeneous cochains
of the discrete model are seen to be `homogInvSub` without a transparency seam. -/
-- blueprint.tex profinite-cohom:colim (homogeneous G-invariants at degree n)
@[implicit_reducible]
noncomputable def homogInvSub (A : Rep k G) (n : ℕ) :
    Submodule k (nestedObj A (n + 1)).V :=
  (nestedObj A (n + 1)).ρ.invariants

/-- Membership in `homogInvSub` (API lemma: consumers use it instead of unfolding). -/
theorem mem_homogInvSub (A : Rep k G) (n : ℕ) (x : (nestedObj A (n + 1)).V) :
    x ∈ homogInvSub A n ↔ ∀ g : G, (nestedObj A (n + 1)).ρ g x = x :=
  ContRepresentation.mem_invariants x

/-- The degree-`n` term of the forgotten homogeneous cochain complex is exactly
`homogInvSub A n` — true by definitional unfolding of `homogeneousCochains`
(`invariantsFunctor` applied to the shifted resolution `resolution'`, `f n = n + 1`). -/
-- blueprint.tex profinite-cohom:colim (degree-n homogeneous cochains = nested-model invariants)
theorem homogCochainDeg_eq (A : Rep k G) (n : ℕ) :
    ((forgetCochainComplex k).obj (homogeneousCochains (discreteModel A))).X n
      = ModuleCat.of k ↥(homogInvSub A n) := rfl

/-- The forgotten homogeneous differential, on underlying module elements, is the
`TopRep.d (n+1)` layer map. The profinite analogue of
`forget₂_homogeneousCochains_d_val`; the proof is Mathlib's
`TopRep.homogeneousCochains.d_apply` and does not use discreteness of `G`. -/
-- blueprint.tex profinite-cohom:colim (forgotten homogeneous differential = TopRep.d)
theorem homogCochainDeg_d_val (A : Rep k G) (n : ℕ)
    (g : (((forgetCochainComplex k).obj
        (homogeneousCochains (discreteModel A))).X n : Type u)) :
    (((((forgetCochainComplex k).obj
        (homogeneousCochains (discreteModel A))).d n (n + 1)).hom g)).val
      = (TopRep.d (discreteModel A) (n + 1)).hom g.val :=
  homogeneousCochains.d_apply (discreteModel A) n g

/-- **Backward change of variables (function level).**
`covBackLin A n φ (g₀,…,gₙ) = g₀ · φ(g₀⁻¹g₁, …, g_{n-1}⁻¹gₙ)`, as a `k`-linear
map on all cochains. It is `k`-linear because `A.ρ (g 0)` is `k`-linear and
function evaluation is `k`-linear. -/
-- blueprint.tex profinite-cohom:colim (inhomogeneous → homogeneous change of variables)
noncomputable def covBackLin (A : Rep k G) (n : ℕ) :
    ((Fin n → G) → A) →ₗ[k] ((Fin (n + 1) → G) → A) where
  toFun φ g := A.ρ (g 0) (φ fun i => (g i.castSucc)⁻¹ * g i.succ)
  map_add' φ ψ := by funext g; simp only [Pi.add_apply, map_add]
  map_smul' r φ := by funext g; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

omit [TopologicalSpace k] [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem covBackLin_apply (A : Rep k G) (n : ℕ) (φ : (Fin n → G) → A)
    (g : Fin (n + 1) → G) :
    covBackLin A n φ g = A.ρ (g 0) (φ fun i => (g i.castSucc)⁻¹ * g i.succ) := rfl

omit [TopologicalSpace k] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **Homogeneous invariance of the backward change of variables.** For every
`g`, `g · (covBackLin φ)(g⁻¹ • x) = (covBackLin φ)(x)`: the inner inhomogeneous
argument is invariant under diagonal left-translation, and the head twists cancel
(`g · (g⁻¹ x₀) · - = x₀ · -`). This is the identity witnessing that the image of
`covBackLin` is `G`-invariant across the uncurry map (`nestedUncurry_ρ`). -/
-- blueprint.tex profinite-cohom:colim (homogeneity ↔ well-definedness of the change of variables)
theorem covBackLin_ρ (A : Rep k G) (n : ℕ) (φ : (Fin n → G) → A) (g : G)
    (x : Fin (n + 1) → G) :
    A.ρ g (covBackLin A n φ (fun i => g⁻¹ * x i)) = covBackLin A n φ x := by
  rw [covBackLin_apply, covBackLin_apply]
  have harg : (fun i : Fin n => (g⁻¹ * x i.castSucc)⁻¹ * (g⁻¹ * x i.succ))
      = (fun i : Fin n => (x i.castSucc)⁻¹ * x i.succ) := by
    funext i; group
  rw [harg, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

section Bridge

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Forward degreewise map `homogToInhomogDeg A n`.** From the homogeneous
`G`-invariants at degree `n` to the continuous inhomogeneous `n`-cochains, via
`f_inh(h₁,…,hₙ) = f_hom(1, h₁, h₁h₂, …, h₁⋯hₙ)`. Concretely: uncurry the nested
model (`nestedUncurry`), then precompose with `Fin.partialProd` (the partial
products `(1, h₁, h₁h₂, …)`). The produced function is a continuous cochain: the
continuity is transported from `nestedUncurry_isContinuousCochain` across the
`Fin.partialProd` change of variables using normality of the witnessing open
normal `U` (`profinite-cohom-1-2-1-1-2-2`). -/
-- blueprint.tex profinite-cohom:colim (forward degreewise cochain map)
-- Length (≈45 lines, the continuity side goal): necessary — the partial products of `σ * u`
-- differ from those of `σ` by factors in `U` (an induction using normality).  Direct, not
-- circular; the construction is the classical change of variables.
noncomputable def homogToInhomogDeg (A : Rep k G) (hA : IsDiscrete A) (n : ℕ) :
    ↥(homogInvSub A n) →ₗ[k] ↥(contCochainSubmodule A n) :=
  LinearMap.codRestrict (contCochainSubmodule A n)
    ((LinearMap.funLeft k A Fin.partialProd).comp
      ((nestedUncurry A n).comp (homogInvSub A n).subtype))
    (fun f => by
      -- The uncurried nested function `F := nestedUncurry f` is already a
      -- continuous `(n+1)`-cochain (`profinite-cohom-1-2-1-1-2-1-1-1-2-1`); we
      -- transport that continuity across the change of variables
      -- `h ↦ f_hom(partialProd h)`. Both witnesses use the *same* open normal
      -- `U`: local constancy because `partialProd (σ * u)` differs from
      -- `partialProd σ` by a factor in `Uⁿ⁺¹` (normality of `U`), and the
      -- value condition is inherited unchanged.
      obtain ⟨U, hcoset, hval⟩ :=
        nestedUncurry_isContinuousCochain A hA n ((homogInvSub A n).subtype f)
      have hnormal : (U : Subgroup G).Normal := inferInstance
      refine ⟨U, ?_, ?_⟩
      · intro σ u hu
        simp only [LinearMap.comp_apply, LinearMap.funLeft_apply]
        -- `partialProd (σ * u) = partialProd σ * v` with `v j ∈ U`.
        have hvmem : ∀ j : Fin (n + 1),
            (Fin.partialProd σ j)⁻¹ * Fin.partialProd (σ * u) j ∈ U := by
          intro j
          induction j using Fin.induction with
          | zero => simp [Fin.partialProd_zero]
          | succ i ih =>
            have key : (Fin.partialProd σ i.succ)⁻¹ * Fin.partialProd (σ * u) i.succ
                = (σ i)⁻¹ *
                    ((Fin.partialProd σ i.castSucc)⁻¹
                      * Fin.partialProd (σ * u) i.castSucc)
                    * σ i * u i := by
              simp only [Fin.partialProd_succ, Pi.mul_apply]; group
            rw [key]
            refine mul_mem ?_ (hu i)
            have hc := hnormal.conj_mem
                ((Fin.partialProd σ i.castSucc)⁻¹
                  * Fin.partialProd (σ * u) i.castSucc) ih (σ i)⁻¹
            rw [inv_inv] at hc
            exact hc
        have hpp : Fin.partialProd (σ * u)
            = Fin.partialProd σ
              * (fun j => (Fin.partialProd σ j)⁻¹ * Fin.partialProd (σ * u) j) := by
          funext j; simp only [Pi.mul_apply]; group
        rw [hpp]
        exact hcoset (Fin.partialProd σ) _ hvmem
      · intro σ g hg
        simp only [LinearMap.comp_apply, LinearMap.funLeft_apply]
        exact hval (Fin.partialProd σ) g hg)

/-- The backward change of variables lands in the continuous `(n+1)`-cochains:
the same open normal `U` that witnesses continuity of `φ = ↑c` witnesses
continuity of `covBackLin φ`, the inner argument differing by a factor in `Uⁿ`
(normality) and the head twist absorbed by `U`-invariance of the values
(`profinite-cohom-1-2-1-1-2-2`). -/
-- blueprint.tex profinite-cohom:colim (backward change of variables preserves continuity)
-- Length (≈45 lines, the continuity side goal): necessary — the mirror image of the forward
-- continuity transport (normality moves the coset factor past `γ`, `U`-invariance absorbs the
-- head twist).  Direct, not circular.
noncomputable def covBack (A : Rep k G) (_hA : IsDiscrete A) (n : ℕ) :
    ↥(contCochainSubmodule A n) →ₗ[k] ↥(contCochainSubmodule A (n + 1)) :=
  LinearMap.codRestrict (contCochainSubmodule A (n + 1))
    ((covBackLin A n).comp (contCochainSubmodule A n).subtype)
    (fun c => by
      -- Continuity transport for the backward change of variables
      -- `f_hom(g₀,…,gₙ) = g₀ · f_inh(g₀⁻¹g₁, …)`. The same open normal `U` that
      -- witnesses continuity of `φ = ↑c` witnesses continuity of `covBackLin φ`:
      -- the inner inhomogeneous argument `δ = g₀⁻¹g₁,…` differs from the
      -- untwisted one by a factor in `Uⁿ` (normality of `U`), and the extra head
      -- twist `A.ρ (g 0)` is absorbed using `U`-invariance of the values.
      obtain ⟨U, hcoset, hval⟩ := c.property
      have hnormal : (U : Subgroup G).Normal := inferInstance
      refine ⟨U, ?_, ?_⟩
      · intro σ u hu
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, covBackLin_apply]
        set δ : Fin n → G := fun i => ((σ * u) i.castSucc)⁻¹ * (σ * u) i.succ with hδ
        set γ : Fin n → G := fun i => (σ i.castSucc)⁻¹ * σ i.succ with hγ
        set v : Fin n → G := fun i => (γ i)⁻¹ * δ i with hv
        have hδγv : δ = γ * v := by
          funext i; simp only [hv, Pi.mul_apply, mul_inv_cancel_left]
        have hvmem : ∀ i, v i ∈ U := by
          intro i
          have key : v i = ((γ i)⁻¹ * (u i.castSucc)⁻¹ * γ i) * u i.succ := by
            simp only [hv, hδ, hγ, Pi.mul_apply]; group
          rw [key]
          refine mul_mem ?_ (hu i.succ)
          have hc := hnormal.conj_mem (u i.castSucc)⁻¹ (inv_mem (hu i.castSucc)) (γ i)⁻¹
          rw [inv_inv] at hc
          exact hc
        rw [hδγv, hcoset γ v hvmem]
        -- Absorb the head twist `A.ρ ((σ * u) 0)` using `U`-invariance of `↑c γ`.
        have h0 : (σ * u) 0 = σ 0 * u 0 := rfl
        rw [h0, map_mul, mul_apply_eq_comp, hval γ (u 0) (hu 0)]
      · intro σ g hg
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, covBackLin_apply]
        set γ : Fin n → G := fun i => (σ i.castSucc)⁻¹ * σ i.succ with hγ
        rw [← mul_apply_eq_comp, ← map_mul]
        have hconj : (σ 0)⁻¹ * g * σ 0 ∈ U := by
          have hc := hnormal.conj_mem g hg (σ 0)⁻¹
          rw [inv_inv] at hc
          exact hc
        rw [show g * σ 0 = σ 0 * ((σ 0)⁻¹ * g * σ 0) by group,
          map_mul, mul_apply_eq_comp, hval γ _ hconj])

omit [TopologicalSpace k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
@[simp]
theorem covBack_coe (A : Rep k G) (hA : IsDiscrete A) (n : ℕ)
    (φ : ↥(contCochainSubmodule A n)) :
    ((covBack A hA n φ : ↥(contCochainSubmodule A (n + 1))) : (Fin (n + 1) → G) → A)
      = covBackLin A n (φ : (Fin n → G) → A) := rfl

/-- **Backward degreewise map `inhomogToHomogDeg A n`.** From the continuous
inhomogeneous `n`-cochains to the homogeneous `G`-invariants at degree `n`, via
`f_hom(g₀,…,gₙ) = g₀ · f_inh(g₀⁻¹g₁, …, g_{n-1}⁻¹gₙ)`. Concretely: apply the
backward change of variables `covBack`, then invert the uncurry equivalence
`nestedUncurryEquiv`. The result lands in the invariants submodule: the
homogeneous `G`-invariance of the image matches exactly the well-definedness of
the change of variables (`covBackLin_ρ`, transported across the uncurry map by
`nestedUncurry_ρ`). -/
-- blueprint.tex profinite-cohom:colim (backward degreewise cochain map)
noncomputable def inhomogToHomogDeg (A : Rep k G) (hA : IsDiscrete A) (n : ℕ) :
    ↥(contCochainSubmodule A n) →ₗ[k] ↥(homogInvSub A n) :=
  LinearMap.codRestrict (homogInvSub A n)
    ((nestedUncurryEquiv A hA n).symm.toLinearMap.comp (covBack A hA n))
    (fun φ g => by
      -- `G`-invariance of the preimage: by injectivity of `nestedUncurry`, reduce
      -- to a function identity, then use `nestedUncurry_ρ` and `covBackLin_ρ`.
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      apply nestedUncurry_injective A n
      funext x
      rw [nestedUncurry_ρ]
      have hcoe : nestedUncurry A n
            ((nestedUncurryEquiv A hA n).symm (covBack A hA n φ))
          = ((covBack A hA n φ : ↥(contCochainSubmodule A (n + 1))) :
              (Fin (n + 1) → G) → A) := by
        rw [← nestedUncurryEquiv_apply_coe A hA n, LinearEquiv.apply_symm_apply]
      rw [hcoe, covBack_coe]
      exact covBackLin_ρ A n (φ : (Fin n → G) → A) g x)

/-- Coe of the forward degreewise map: `homogToInhomogDeg A n x` evaluated at
`h : Fin n → G` is `f_hom(1, h₁, h₁h₂, …) = f_hom(partialProd h)`. True by
definitional unfolding of `codRestrict`/`funLeft`/`nestedUncurry`. -/
-- blueprint.tex profinite-cohom:colim (coe of the forward change of variables)
theorem homogToInhomogDeg_coe (A : Rep k G) (hA : IsDiscrete A) (n : ℕ)
    (x : ↥(homogInvSub A n)) (h : Fin n → G) :
    ((homogToInhomogDeg A hA n x : ↥(contCochainSubmodule A n)) : (Fin n → G) → A) h
      = nestedUncurry A n (x : (nestedObj A (n + 1)).V) (Fin.partialProd h) := rfl

/-- `homogToInhomogDeg_coe` for an element of the forgotten homogeneous cochain complex (the
same module as `↥(homogInvSub A n)`, see `homogCochainDeg_eq`), in the form produced by
`homogInhomogCochainIso_hom_f`. -/
theorem homogToInhomogDeg_coe_forget (A : Rep k G) (hA : IsDiscrete A) (n : ℕ)
    (x : ((forgetCochainComplex k).obj (homogeneousCochains (discreteModel A))).X n)
    (h : Fin n → G) :
    ((homogToInhomogDeg A hA n x : ↥(contCochainSubmodule A n)) : (Fin n → G) → A) h
      = nestedUncurry A n x.val (Fin.partialProd h) := rfl

/-- Coe of the backward degreewise map into the nested model: `inhomogToHomogDeg
A n φ`, pushed into `nestedObj A (n+1)`, is `(nestedUncurryEquiv).symm (covBack φ)`.
True by definitional unfolding of `codRestrict`. -/
-- blueprint.tex profinite-cohom:colim (coe of the backward change of variables)
theorem inhomogToHomogDeg_coe (A : Rep k G) (hA : IsDiscrete A) (n : ℕ)
    (φ : ↥(contCochainSubmodule A n)) :
    ((inhomogToHomogDeg A hA n φ : ↥(homogInvSub A n)) : (nestedObj A (n + 1)).V)
      = (nestedUncurryEquiv A hA n).symm (covBack A hA n φ) := rfl

/-- **Round-trip identity `forward ∘ backward = id`.** Starting from a continuous
inhomogeneous `n`-cochain `φ`, the backward change of variables followed by the
forward one recovers `φ`: with `g = partialProd h` we have `g 0 = 1` and
`g_{i-1}⁻¹ g_i = h i` (`Fin.partialProd_right_inv`), so
`f_hom(partialProd h) = 1 · φ(h) = φ(h)`. -/
-- blueprint.tex profinite-cohom:colim (forward ∘ backward = id)
theorem homogToInhomogDeg_inhomogToHomogDeg (A : Rep k G) (hA : IsDiscrete A) (n : ℕ)
    (φ : ↥(contCochainSubmodule A n)) :
    homogToInhomogDeg A hA n (inhomogToHomogDeg A hA n φ) = φ := by
  apply Subtype.ext
  funext h
  rw [homogToInhomogDeg_coe, inhomogToHomogDeg_coe, ← nestedUncurryEquiv_apply_coe A hA n,
    LinearEquiv.apply_symm_apply, covBack_coe, covBackLin_apply, Fin.partialProd_zero,
    map_one]
  have harg : (fun i : Fin n =>
        (Fin.partialProd h (Fin.castSucc i))⁻¹ * Fin.partialProd h i.succ) = h :=
    funext fun i => Fin.partialProd_right_inv h i
  rw [harg]
  rfl

/-- **Round-trip identity `backward ∘ forward = id`.** Starting from a
homogeneous invariant `x`, the forward change of variables followed by the
backward one recovers `x`. By injectivity of `nestedUncurry` it suffices to check
the underlying `(n+1)`-ary functions; the change of variables telescopes
(`Fin.partialProd_left_inv`, giving `partialProd(g_{i-1}⁻¹ g_i)_k = g_0⁻¹ g_k`)
and the homogeneous `G`-invariance of `x` (`nestedUncurry_ρ` with `x.2`) absorbs
the head twist `A.ρ (g 0)`. -/
-- blueprint.tex profinite-cohom:colim (backward ∘ forward = id)
theorem inhomogToHomogDeg_homogToInhomogDeg (A : Rep k G) (hA : IsDiscrete A) (n : ℕ)
    (x : ↥(homogInvSub A n)) :
    inhomogToHomogDeg A hA n (homogToInhomogDeg A hA n x) = x := by
  apply Subtype.ext
  apply nestedUncurry_injective A n
  funext g
  rw [inhomogToHomogDeg_coe, ← nestedUncurryEquiv_apply_coe A hA n, LinearEquiv.apply_symm_apply,
    covBack_coe, covBackLin_apply, homogToInhomogDeg_coe]
  have hpp : (Fin.partialProd fun i : Fin n =>
        (g (Fin.castSucc i))⁻¹ * g i.succ) = fun k => (g 0)⁻¹ * g k := by
    funext k
    have hk := congrFun (Fin.partialProd_left_inv g) k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    rw [← hk, inv_mul_cancel_left]
  rw [hpp]
  have hru := nestedUncurry_ρ A n (g 0) (x : (nestedObj A (n + 1)).V) g
  rw [x.property (g 0)] at hru
  rw [hru]

end Bridge
end NestedModel

section PartialProdHom

/-- **A monoid homomorphism commutes with `Fin.partialProd`.**
`φ (partialProd h i) = partialProd (φ ∘ h) i`. This is the algebraic identity
behind the change-of-variables step in the general naturality of
`homogInhomogCochainIso`: the homogeneous↔inhomogeneous dictionary evaluates a
cochain at the partial products `(1, h₁, h₁h₂, …)`, so pulling back along a
continuous group homomorphism `φ` on the argument tuple `h` matches pulling back
after forming partial products. -/
-- blueprint.tex profinite-cohom:colim (change of variables for the general Ψ naturality)
theorem MonoidHom.map_partialProd {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N)
    {m : ℕ} (h : Fin m → M) (i : Fin (m + 1)) :
    φ (Fin.partialProd h i) = Fin.partialProd (fun j => φ (h j)) i := by
  induction i using Fin.induction with
  | zero => simp [Fin.partialProd_zero]
  | succ j ih => rw [Fin.partialProd_succ, Fin.partialProd_succ, map_mul, ih]

end PartialProdHom

section GenUncurryPull

variable {G₁ G₂ : Type u}
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]

omit [DiscreteTopology k] in
/-- **Compatibility of `genUncurry` with the group-pullback.** Reading off
an `(n+1)`-ary slot of the inflated cochain (Mathlib's group-pullback tower
`ContinuousCohomology.resolutionMap ⟨f, hf⟩ (𝟙 _)`) at `g` equals reading
off the original cochain at `f ∘ g`. The group-pullback precomposes each
continuous-map slot by `f`, so the change is exactly the change of variables
`g ↦ f ∘ g`: the special case `f = 𝟙` of the coefficient of
`genUncurry_resolutionMap`. -/
-- blueprint.tex profinite-cohom:colim (genUncurry commutes with the group-pullback)
theorem genUncurry_pull (f : G₁ →* G₂) (hf : Continuous f)
    (B : TopRep k G₂) (n : ℕ)
    (x : (resolutionX B (n + 1)).V)
    (g : Fin (n + 1) → G₁) :
    genUncurry (TopRep.res f B) n
        ((resolutionMap (⟨f, hf⟩ : G₁ →ₜ* G₂) (𝟙 (TopRep.res f B)) (n + 1)).hom x) g
      = genUncurry B n x (fun i => f (g i)) :=
  genUncurry_resolutionMap (⟨f, hf⟩ : G₁ →ₜ* G₂) (𝟙 (TopRep.res f B)) n x g

end GenUncurryPull

section DegIso

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Degreewise homogeneous ↔ inhomogeneous continuous cochain isomorphism.**

For a discrete `A : Rep k G` over a profinite group `G` and a degree `n`, this
is the classical `k`-linear identification, in `ModuleCat k`, between:

* the degree-`n` term of
  `(forgetCochainComplex k).obj ((homogeneousCochains k G).obj (discreteModel A))`,
  i.e. the `G`-invariant submodule of the underlying module of the inductive
  homogeneous model `C(G, C(G, …, C(G, A)))` (with `n+1` copies of `G`, coming
  from `MultiInd.functor k G (n+1)` restricted by `embeddingUp'Add 1 1`), and
* the degree-`n` term `contCochain A n` of `contCochainComplex A`, i.e. the
  continuous inhomogeneous `n`-cochains `Gⁿ → A` (`contCochainSubmodule A n`).

The correspondence is the standard
`f_hom(g₀,…,gₙ) = g₀ · f_inh(g₀⁻¹g₁, g₁⁻¹g₂, …, g_{n-1}⁻¹gₙ)` (`inhomogToHomogDeg`)
with inverse `f_inh(h₁,…,hₙ) = f_hom(1, h₁, h₁h₂, …, h₁⋯hₙ)` (`homogToInhomogDeg`),
under which the homogeneous `G`-invariance of `f_hom` matches exactly the
well-definedness of `f_inh`. The two maps are mutually inverse
(`homogToInhomogDeg_inhomogToHomogDeg` / `inhomogToHomogDeg_homogToInhomogDeg`),
so they assemble into a `ModuleCat k` isomorphism via `LinearEquiv.ofLinear` and
`LinearEquiv.toModuleIso`. It is the degreewise input to
`homogInhomogCochainIso`; the differential compatibility (that these isos commute
with the coboundaries, giving a chain isomorphism) is
`profinite-cohom-1-2-1-1-2-3`. -/
-- blueprint.tex profinite-cohom:colim (degreewise homogeneous ↔ inhomogeneous cochains)
noncomputable def homogInhomogCochainDegIso (A : Rep k G) (hA : IsDiscrete A) (n : ℕ) :
    ((forgetCochainComplex k).obj (homogeneousCochains (discreteModel A))).X n ≅
      contCochain A n :=
  (LinearEquiv.ofLinearMap
      (homogToInhomogDeg A hA n) (inhomogToHomogDeg A hA n)
      (LinearMap.ext fun φ => by
        rw [LinearMap.comp_apply, LinearMap.id_apply]
        exact homogToInhomogDeg_inhomogToHomogDeg A hA n φ)
      (LinearMap.ext fun x => by
        rw [LinearMap.comp_apply, LinearMap.id_apply]
        exact inhomogToHomogDeg_homogToInhomogDeg A hA n x)).toModuleIso

/-- The forward map of `homogInhomogCochainDegIso` is the forward change of variables
(API lemma). -/
theorem homogInhomogCochainDegIso_hom (A : Rep k G) (hA : IsDiscrete A) (n : ℕ) :
    (homogInhomogCochainDegIso A hA n).hom = ModuleCat.ofHom (homogToInhomogDeg A hA n) := rfl

end DegIso
section HomogeneousInhomogeneous

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Degreewise differential compatibility.** The degreewise isos
`homogInhomogCochainDegIso` commute with the two coboundaries: the inhomogeneous
alternating-sum coboundary `contCoboundary A` (= restriction of
`inhomogeneousCochains.d`) and Mathlib's inductive homogeneous coboundary (pushed to
invariants and forgotten into `ModuleCat k`), under the `f_hom ↔ f_inh` change of
variables. This is the classical comparison computation. -/
-- blueprint.tex profinite-cohom:colim (degreewise differential compatibility)
-- Length (≈55 lines): the classical face-by-face comparison, as in
-- `homogeneousCochainsDiscreteModelEquiv_comm`: peel the `0`-th face (invariance) and match each
-- remaining face with a `contractNth` merge; the alternating-sum engine is the separate
-- `nestedUncurry_d_alt`.  No further lemma to extract; not circular.
theorem homogInhomogCochainDeg_comm (A : Rep k G) (hA : IsDiscrete A) (n : ℕ) :
    (homogInhomogCochainDegIso A hA n).hom ≫ (contCochainComplex A).d n (n + 1)
      = ((forgetCochainComplex k).obj
            (homogeneousCochains (discreteModel A))).d
            n (n + 1)
          ≫ (homogInhomogCochainDegIso A hA (n + 1)).hom := by
  rw [homogInhomogCochainDegIso_hom, homogInhomogCochainDegIso_hom]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun g => ?_
  -- Reduce the continuous coboundary `(contCochainComplex A).d` to `contCoboundary A n`
  -- (and normalise `.X`) *before* splitting, so the two composites have aligned middle
  -- objects and `ModuleCat.hom_comp` can split them without a type error.
  simp only [contCochainComplex, CochainComplex.of_d, CochainComplex.of_X]
  apply Subtype.ext
  funext h
  -- `g` lies in the homogeneous invariants; record its `G`-invariance.
  have hmem : ∀ γ : G, (nestedObj A (n + 1)).ρ γ g.val = g.val := (mem_homogInvSub A n g.val).1
      g.property
  -- the transported homogeneous source cochain `F` and its `G`-invariance `hinv`
  set F : (Fin (n + 1) → G) → A := nestedUncurry A n g.val with hF
  have hinv : ∀ (γ : G) (z : Fin (n + 1) → G),
      A.ρ γ (F (fun i => γ⁻¹ * z i)) = F z := by
    intro γ z
    have hru := nestedUncurry_ρ A n γ g.val z
    rw [hmem γ] at hru
    exact hru.symm
  -- Express both sides with named functions, then rewrite the differentials.
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, contCoboundary]
  rw [contCoboundaryMap, LinearMap.coe_restrict_apply, inhomogeneousCochains.d_hom_apply]
  rw [homogToInhomogDeg_coe_forget, homogToInhomogDeg_coe_forget]
  rw [homogCochainDeg_d_val,
    ← nestedUncurryAt_succ A (n + 1),
    nestedUncurry_d_alt A (n + 1)]
  rw [nestedUncurryAt_succ A n, ← hF]
  -- Compare the two alternating sums term by term (mirrors
  -- `homogeneousCochainsDiscreteModelComplexIso`).
  conv_rhs => rw [Fin.sum_univ_succ]
  have e0 : (-1 : k) ^ ((0 : Fin (n + 2)) : ℕ) •
        F (fun j => Fin.partialProd h ((0 : Fin (n + 2)).succAbove j))
      = A.ρ (h 0) (F (Fin.partialProd (fun i => h i.succ))) := by
    rw [Fin.val_zero, pow_zero, one_smul]
    have harg : (fun j => Fin.partialProd h ((0 : Fin (n + 2)).succAbove j))
        = (fun j => h 0 * Fin.partialProd (Fin.tail h) j) := by
      funext j
      rw [Fin.succAbove_zero, Fin.partialProd_succ']
    rw [harg]
    have hi := hinv (h 0) (fun j => h 0 * Fin.partialProd (Fin.tail h) j)
    simp only [inv_mul_cancel_left] at hi
    rw [← hi]
    rfl
  have esucc : ∀ l : Fin (n + 1),
      (-1 : k) ^ ((l.succ : Fin (n + 2)) : ℕ) •
          F (fun j => Fin.partialProd h ((l.succ).succAbove j))
        = (-1 : k) ^ ((l : ℕ) + 1) • ((homogToInhomogDeg A hA n g : ↥(contCochainSubmodule A n)) :
            (Fin n → G) → A) (Fin.contractNth l (· * ·) h) := by
    intro l
    have hc : (fun j => Fin.partialProd h ((l.succ).succAbove j))
        = Fin.partialProd (Fin.contractNth l (· * ·) h) :=
      (Fin.partialProd_contractNth h l).symm
    rw [Fin.val_succ, hc, homogToInhomogDeg_coe_forget]
  rw [e0]
  congr 1
  exact (Finset.sum_congr rfl (fun l _ => esucc l)).symm

/-- **The homogeneous ↔ inhomogeneous continuous cochain complex isomorphism.**

For a discrete `A : Rep k G` over a topological group `G`, Mathlib's
`TopRep.homogeneousCochains` (built from the inductive homogeneous model
`C(G, C(G, …, C(G, M)))` of `TopRep k G`) applied to the
topological model `discreteModel A`, then pushed into `ModuleCat k` by the
forgetful functor `forgetCochainComplex k`, is isomorphic **as a cochain complex
in `ModuleCat k`** to the inhomogeneous continuous cochain complex
`contCochainComplex A` of `ContinuousCochain.lean`.

This is the standard homogeneous↔inhomogeneous correspondence
`f_hom(g₀,…,gₙ) = g₀ · f_inh(g₀⁻¹g₁, …)` (and its inverse), which Mathlib itself
lists as a TODO for its `homogeneousCochains`. The construction assembles the
degreewise `k`-linear equivalence, the continuity transport (`G` (quasi-)compact,
`A` discrete), and the differential-compatibility squares.

It is assembled from the degreewise isomorphisms `homogInhomogCochainDegIso`
(`profinite-cohom-1-2-1-1-2-1` / `profinite-cohom-1-2-1-1-2-2`) together with the
differential-compatibility square `homogInhomogCochainDeg_comm`, via
`HomologicalComplex.Hom.isoOfComponents`. -/
-- blueprint.tex profinite-cohom:colim (homogeneous ↔ inhomogeneous continuous cochains)
-- The profinite (`CompactSpace`/`T2Space`/`TotallyDisconnectedSpace`) and discreteness
-- (`hA`) hypotheses are genuinely required: the degreewise input
-- `homogInhomogCochainDegIso` needs them for the continuity transport, and the
-- homogeneous↔inhomogeneous continuous-cochain identification is only true in that
-- setting (this matches what `profinite-cohom:colim` claims).
noncomputable def homogInhomogCochainIso (A : Rep k G) (hA : IsDiscrete A) :
    (forgetCochainComplex k).obj
        (homogeneousCochains (discreteModel A)) ≅
      contCochainComplex A :=
  HomologicalComplex.Hom.isoOfComponents (fun n => homogInhomogCochainDegIso A hA n)
    (fun i j hij => by
      subst hij
      exact homogInhomogCochainDeg_comm A hA i)

/-- **Degreewise formula for `Ψ_A = homogInhomogCochainIso`.** The degree-`n`
component of the forward direction is exactly the forward change-of-variables
linear map `homogToInhomogDeg A hA n`
(`f_inh(h₁,…,hₙ) = f_hom(1, h₁, h₁h₂, …, h₁⋯hₙ)`), packaged into `ModuleCat k`. -/
-- blueprint.tex profinite-cohom:colim (degreewise formula for Ψ_A, forward)
@[simp]
theorem homogInhomogCochainIso_hom_f (A : Rep k G) (hA : IsDiscrete A) (n : ℕ) :
    (homogInhomogCochainIso A hA).hom.f n
      = ModuleCat.ofHom (homogToInhomogDeg A hA n) := rfl

/-- The degree-`n` component of `Ψ_A` is the degreewise iso `homogInhomogCochainDegIso`
(API lemma). -/
theorem homogInhomogCochainIso_hom_f_eq (A : Rep k G) (hA : IsDiscrete A) (n : ℕ) :
    (homogInhomogCochainIso A hA).hom.f n = (homogInhomogCochainDegIso A hA n).hom := rfl

/-- **Degreewise formula for `Ψ_A⁻¹`.** The degree-`n` component of the inverse
direction is the backward change-of-variables linear map `inhomogToHomogDeg A hA n`
(`f_hom(g₀,…,gₙ) = g₀ · f_inh(g₀⁻¹g₁, …)`), packaged into `ModuleCat k`. -/
-- blueprint.tex profinite-cohom:colim (degreewise formula for Ψ_A, backward)
@[simp]
theorem homogInhomogCochainIso_inv_f (A : Rep k G) (hA : IsDiscrete A) (n : ℕ) :
    (homogInhomogCochainIso A hA).inv.f n
      = ModuleCat.ofHom (inhomogToHomogDeg A hA n) := rfl

/-- **Degreewise value of `Ψ_A`** (API lemma): the forward change of variables evaluates the
nested homogeneous cochain on the partial products `(1, h₁, h₁h₂, …)`. -/
-- blueprint.tex profinite-cohom:colim (degreewise formula for Ψ_A, forward)
theorem homogInhomogCochainDegIso_hom_apply (A : Rep k G) (hA : IsDiscrete A) (n : ℕ)
    (c : ((forgetCochainComplex k).obj (homogeneousCochains (discreteModel A))).X n)
    (h : Fin n → G) :
    ((homogInhomogCochainDegIso A hA n).hom.hom c).val h =
      genUncurry (discreteModel A) n c.val (Fin.partialProd h) :=
  nestedUncurry_eq_genUncurry A n c.val (Fin.partialProd h)

/-- **Degreewise value of `Ψ_A`** (API lemma), chain-level spelling. -/
-- blueprint.tex profinite-cohom:colim (degreewise formula for Ψ_A, forward)
theorem homogInhomogCochainIso_hom_f_apply (A : Rep k G) (hA : IsDiscrete A) (n : ℕ)
    (c : ((forgetCochainComplex k).obj (homogeneousCochains (discreteModel A))).X n)
    (h : Fin n → G) :
    (((homogInhomogCochainIso A hA).hom.f n).hom c).val h =
      genUncurry (discreteModel A) n c.val (Fin.partialProd h) :=
  nestedUncurry_eq_genUncurry A n c.val (Fin.partialProd h)

end HomogeneousInhomogeneous

section CoefficientChange

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [DiscreteTopology k] in
/-- **Degreewise value of Mathlib's group-pullback on forgotten homogeneous cochains**
(API lemma): the underlying element of `(cochainsMap φ f).f n` applied to `c` is the degree-`(n+1)`
layer `resolutionMap φ f (n+1)` of the underlying element of `c`. -/
-- blueprint.tex profinite-cohom:colim (group-pullback of homogeneous cochains)
theorem forget_cochainsMap_f_val {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) {X : TopRep k G} {Y : TopRep k H}
    (f : TopRep.res (φ : H →* G) X ⟶ Y) (n : ℕ)
    (c : ((forgetCochainComplex k).obj (homogeneousCochains X)).X n) :
    ((((forgetCochainComplex k).map (ContinuousCohomology.cochainsMap φ f)).f n).hom c).val =
      (resolutionMap φ f (n + 1)).hom c.val := rfl

omit [DiscreteTopology k] in
/-- `forget_cochainsMap_f_val` for a coefficient morphism `f : X ⟶ Y` along the identity of `G`
(the spelling in which a plain morphism is passed to `cochainsMap`). -/
theorem forget_cochainsMap_id_f_val {X Y : TopRep k G} (f : X ⟶ Y) (n : ℕ)
    (c : ((forgetCochainComplex k).obj (homogeneousCochains X)).X n) :
    ((((forgetCochainComplex k).map
          (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) f)).f n).hom c).val =
      (resolutionMap (ContinuousMonoidHom.id G) f (n + 1)).hom c.val := rfl

/-- A coefficient isomorphism `e : X ≅ Y` of topological `G`-representations induces an
isomorphism of the homogeneous cochain complexes; both directions are Mathlib's
`ContinuousCohomology.cochainsMap` along the identity of `G`, and the two inverse laws are
`cochainsMap_comp` followed by `cochainsMap_congr`. Replaces `port-source`'s
`(homogeneousCochains k G).mapIso e` (the homogeneous cochains are object-level upstream).

`@[implicit_reducible]`: an iso relabel of two `cochainsMap`s, so consumers see the underlying
group-pullback without a transparency seam. -/
-- blueprint.tex profinite-cohom:colim (homogeneous cochains are functorial in the coefficient)
@[implicit_reducible]
noncomputable def homogeneousCochainsCoeffIso {X Y : TopRep.{u} k G} (e : X ≅ Y) :
    homogeneousCochains X ≅ homogeneousCochains Y where
  hom := ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) e.hom
  inv := ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) e.inv
  hom_inv_id := by
    refine (ContinuousCohomology.cochainsMap_comp (ContinuousMonoidHom.id G)
      (ContinuousMonoidHom.id G) e.hom e.inv).symm.trans ?_
    rw [← ContinuousCohomology.cochainsMap_id X]
    refine ContinuousCohomology.cochainsMap_congr (ContinuousMonoidHom.ext fun _ => rfl) ?_
    ext x
    exact congrArg (fun f : X ⟶ X => TopRep.Hom.hom f x) e.hom_inv_id
  inv_hom_id := by
    refine (ContinuousCohomology.cochainsMap_comp (ContinuousMonoidHom.id G)
      (ContinuousMonoidHom.id G) e.inv e.hom).symm.trans ?_
    rw [← ContinuousCohomology.cochainsMap_id Y]
    refine ContinuousCohomology.cochainsMap_congr (ContinuousMonoidHom.ext fun _ => rfl) ?_
    ext x
    exact congrArg (fun f : Y ⟶ Y => TopRep.Hom.hom f x) e.inv_hom_id

omit [DiscreteTopology k] in
/-- The forward map of `homogeneousCochainsCoeffIso e` is the group-pullback along the identity
with coefficient `e.hom`. -/
theorem homogeneousCochainsCoeffIso_hom {X Y : TopRep.{u} k G} (e : X ≅ Y) :
    (homogeneousCochainsCoeffIso e).hom =
      ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) e.hom := rfl

end CoefficientChange

section FixedLayerIso

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The analogous homogeneous ↔ inhomogeneous continuous cochain isomorphism for
each finite layer: `(relInvariantsFunctor k U).obj (discreteModel A)` over `G ⧸ U` versus
`Rep.quotientToInvariants A U`. The finite layer is the discrete model of
`Rep.quotientToInvariants A U` up to the iso `relInvariantsDiscreteModelIso`, so this is that
coefficient iso on homogeneous cochains followed by `homogInhomogCochainIso` applied to
`Rep.quotientToInvariants A U` over the finite quotient `G ⧸ U`. -/
-- blueprint.tex profinite-cohom:colim (homogeneous ↔ inhomogeneous, finite layers)
noncomputable def fixedLayerHomogInhomogCochainIso
    (A : Rep k G) (U : OpenNormalSubgroup G) :
    (forgetCochainComplex k).obj
        (homogeneousCochains ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A))) ≅
      contCochainComplex (Rep.quotientToInvariants A (U : Subgroup G)) :=
  -- The finite quotient `G ⧸ U` is finite and discrete for open normal `U`, so it is
  -- (compact) profinite and every representation over it is discrete; supply those
  -- instances/witness before instantiating `homogInhomogCochainIso`.
  haveI : DiscreteTopology (G ⧸ (U : Subgroup G)) :=
    QuotientGroup.discreteTopology U.isOpen
  haveI : Finite (G ⧸ (U : Subgroup G)) := inferInstance
  (forgetCochainComplex k).mapIso
      (homogeneousCochainsCoeffIso (relInvariantsDiscreteModelIso A (U : Subgroup G))) ≪≫
    homogInhomogCochainIso (Rep.quotientToInvariants A (U : Subgroup G))
      (fun _ => isOpen_discrete _)

omit [TotallyDisconnectedSpace G] in
/-- **Degreewise value of the finite-layer iso** (API lemma): the forward change of variables
evaluates the nested homogeneous cochain on partial products, read in `A`. -/
-- blueprint.tex profinite-cohom:colim (homogeneous ↔ inhomogeneous, finite layers)
theorem fixedLayerHomogInhomogCochainIso_hom_f_apply (A : Rep k G) (U : OpenNormalSubgroup G)
    (n : ℕ) (c : ((forgetCochainComplex k).obj (homogeneousCochains
      ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A)))).X n)
    (h : Fin n → G ⧸ (U : Subgroup G)) :
    ((((fixedLayerHomogInhomogCochainIso A U).hom.f n).hom c).val h).val =
      (genUncurry ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A)) n c.val
        (Fin.partialProd h)).val := by
  rw [fixedLayerHomogInhomogCochainIso, Iso.trans_hom, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply, homogInhomogCochainIso_hom_f_apply,
    Functor.mapIso_hom, homogeneousCochainsCoeffIso_hom, forget_cochainsMap_id_f_val,
    genUncurry_map, relInvariantsDiscreteModelIso_hom_apply]

end FixedLayerIso

section HomologyBridge

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The forgetful functor commutes with homology.**

The forgetful functor `forget2 (TopModuleCat k) (ModuleCat k)` is (additive and)
exact, so it preserves the homology of a cochain complex: applying
`forgetCochainComplex k` degreewise and then taking `ModuleCat`-homology agrees,
naturally in the complex, with taking `TopModuleCat`-homology and then
forgetting the topology.

Proof: `forget₂ (TopModuleCat k) (ModuleCat k)` is simultaneously a left adjoint
(`indiscreteAdj`) and a right adjoint (`withModuleTopologyAdj`), hence preserves
all finite limits and colimits, so it has `Functor.PreservesHomology`. The natural
isomorphism is then assembled from Mathlib's `ShortComplex.homologyFunctorIso`
(which expresses homology-preservation at the level of short complexes) and the
tautological identifications `HomologicalComplex.homologyFunctorIso`
(`homology n = (sc n).homology`); the middle `sccompatForget` iso is the
definitional identification of the degree-`n` short complex of the forgotten
cochain complex with the forgetful image of the degree-`n` short complex.

`@[implicit_reducible]` (`sccompatForget`): a transparent wrapper — `Iso.refl _`, retyped;
(`forgetHomologyNatIso`): a transparent wrapper — a composite of whiskerings of Mathlib's
homology-functor isos and `sccompatForget`, so consumers see its components without a
transparency seam. -/
-- blueprint.tex profinite-cohom:colim (forget2 TopModuleCat->ModuleCat commutes with homology)
@[implicit_reducible]
noncomputable def sccompatForget (n : ℕ) :
    forgetCochainComplex k ⋙
        HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℕ) n ≅
      HomologicalComplex.shortComplexFunctor (TopModuleCat k) (ComplexShape.up ℕ) n
        ⋙ (forgetTopModuleCat k).mapShortComplex :=
  Iso.refl _

-- blueprint.tex profinite-cohom:colim (forget2 TopModuleCat->ModuleCat commutes with homology)
@[implicit_reducible]
noncomputable def forgetHomologyNatIso (n : ℕ) :
    forgetCochainComplex k ⋙
        HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n ≅
      HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) n ⋙
        forgetTopModuleCat k :=
  Functor.isoWhiskerLeft (forgetCochainComplex k)
      (HomologicalComplex.homologyFunctorIso (ModuleCat k) (ComplexShape.up ℕ) n) ≪≫
    Functor.isoWhiskerRight (sccompatForget (k := k) n)
      (ShortComplex.homologyFunctor (ModuleCat k)) ≪≫
    Functor.isoWhiskerLeft
      (HomologicalComplex.shortComplexFunctor (TopModuleCat k) (ComplexShape.up ℕ) n)
      (ShortComplex.homologyFunctorIso (forgetTopModuleCat k)) ≪≫
    Functor.isoWhiskerRight
      (HomologicalComplex.homologyFunctorIso (TopModuleCat k) (ComplexShape.up ℕ) n).symm
      (forgetTopModuleCat k)

/-- **The finite-layer identification `C_cont(G/U, A^U) = inhomogeneousCochains(A^U)`.**

For an open normal `U`, the quotient `G / U` is finite (hence discrete), so every
cochain is continuous: `contCochainComplex (Rep.quotientToInvariants A U)` (built over the
discrete group `G / U`) coincides with `inhomogeneousCochains (Rep.quotientToInvariants A U)`
used by `finiteLayerCochainSystem` / `finiteLayerCochainCocone`. -/
-- blueprint.tex profinite-cohom:colim (continuous = all cochains over a finite quotient)
noncomputable def finiteLayerContCochainIso (A : Rep k G) (U : OpenNormalSubgroup G) :
    contCochainComplex (Rep.quotientToInvariants A (U : Subgroup G)) ≅
      inhomogeneousCochains (Rep.quotientToInvariants A (U : Subgroup G)) := by
  haveI : DiscreteTopology (G ⧸ (U : Subgroup G)) :=
    QuotientGroup.discreteTopology U.isOpen
  haveI : ∀ n,
      IsIso ((contCochainInclusion (Rep.quotientToInvariants A (U : Subgroup G))).f n) := by
    intro n
    rw [contCochainInclusion_f, ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun x y hxy => Subtype.ext hxy, fun x => ?_⟩
    have hx : x ∈ contCochainSubmodule (Rep.quotientToInvariants A (U : Subgroup G)) n := by
      rw [contCochainSubmodule_eq_top]; exact Submodule.mem_top
    exact ⟨⟨x, hx⟩, rfl⟩
  haveI : IsIso (contCochainInclusion (Rep.quotientToInvariants A (U : Subgroup G))) :=
    HomologicalComplex.Hom.isIso_of_components _
  exact asIso (contCochainInclusion (Rep.quotientToInvariants A (U : Subgroup G)))

omit [TopologicalSpace k] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The forward map of `finiteLayerContCochainIso` is the inclusion of continuous cochains
(API lemma). -/
theorem finiteLayerContCochainIso_hom (A : Rep k G) (U : OpenNormalSubgroup G) :
    (finiteLayerContCochainIso A U).hom =
      contCochainInclusion (Rep.quotientToInvariants A (U : Subgroup G)) := rfl

omit [TopologicalSpace k] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Degreewise value of `finiteLayerContCochainIso` (API lemma): the underlying cochain. -/
theorem finiteLayerContCochainIso_hom_f_apply (A : Rep k G) (U : OpenNormalSubgroup G) (n : ℕ)
    (y : (contCochainComplex (Rep.quotientToInvariants A (U : Subgroup G))).X n) :
    ((finiteLayerContCochainIso A U).hom.f n).hom y = y.val := rfl

omit [TopologicalSpace k] in
/-- Degreewise value of `contCochainInclusion` (API lemma): the underlying cochain. -/
theorem contCochainInclusion_f_apply {H : Type u} [Group H] [TopologicalSpace H] (M : Rep k H)
    (n : ℕ) (y : (contCochainComplex M).X n) :
    ((contCochainInclusion M).f n).hom y = y.val := rfl

/-- **`bridgeG` (Phi_G) - the homology-level bridge isomorphism at the whole group.**

Passing `homogInhomogCochainIso A` through the degree-`n` homology functor, and
using that the forgetful functor commutes with homology (`forgetHomologyNatIso`),
identifies `continuousCohomology n (discreteModel A)` - moved into
`ModuleCat k` via `forgetTopModuleCat k` - with the homology of
`contCochainComplex A`. Recall
`continuousCohomology n X = (homogeneousCochains X).homology n`. -/
-- blueprint.tex profinite-cohom:colim (homology-level bridge Phi_G)
noncomputable def bridgeG (A : Rep k G) (hA : IsDiscrete A) (n : ℕ) :
    (forgetTopModuleCat k).obj (continuousCohomology n (discreteModel A)) ≅
      (contCochainComplex A).homology n :=
  ((forgetHomologyNatIso n).app (homogeneousCochains (discreteModel A))).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
      (homogInhomogCochainIso A hA)

/-- **`bridgeU` (Phi_U) - the homology-level bridge isomorphism at a finite layer.**

The same construction as `bridgeG` applied to the finite quotient `G / U` and the
finite layer `(relInvariantsFunctor k U).obj (discreteModel A)`, transported through
`finiteLayerContCochainIso` so the target is the homology of
`inhomogeneousCochains (Rep.quotientToInvariants A U)` - exactly the
object appearing in `finiteLayerCochainCocone`, on whose homology the legs
`contCochainInflation U` and transitions `cochainInflationMap` land. -/
-- blueprint.tex profinite-cohom:colim (homology-level bridge Phi_U at a finite layer)
@[implicit_reducible]
noncomputable def bridgeU (A : Rep k G) (U : OpenNormalSubgroup G) (n : ℕ) :
    (forgetTopModuleCat k).obj
        (continuousCohomology n
          ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A))) ≅
      (inhomogeneousCochains (Rep.quotientToInvariants A (U : Subgroup G))).homology n :=
  ((forgetHomologyNatIso n).app
        (homogeneousCochains
          ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A)))).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
      (fixedLayerHomogInhomogCochainIso A U ≪≫ finiteLayerContCochainIso A U)

/-- The forward map of `bridgeG` (API lemma). -/
theorem bridgeG_hom (A : Rep k G) (hA : IsDiscrete A) (n : ℕ) :
    (bridgeG A hA n).hom =
      (forgetHomologyNatIso n).inv.app (homogeneousCochains (discreteModel A)) ≫
        (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).map
          (homogInhomogCochainIso A hA).hom := rfl

omit [TotallyDisconnectedSpace G] in
/-- The forward map of `bridgeU` (API lemma). -/
theorem bridgeU_hom (A : Rep k G) (U : OpenNormalSubgroup G) (n : ℕ) :
    (bridgeU A U n).hom =
      (forgetHomologyNatIso n).inv.app
          (homogeneousCochains ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A))) ≫
        (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).map
          (fixedLayerHomogInhomogCochainIso A U ≪≫ finiteLayerContCochainIso A U).hom := rfl

/-- **Chain-level inflation map** underlying `continuousInf`.

This is the morphism of homogeneous continuous-cochain complexes whose
`homologyFunctor`-image is `continuousInf (discreteModel A) n U`: Mathlib's group-pullback
`ContinuousCohomology.cochainsMap` along the quotient `G ↠ G ⧸ U` with the coefficient inclusion
`A^U ↪ A` (`coeffInf`). Exposing it by name lets the homology-level square
`bridgeU_comp_contCochainInflation` be reduced to a chain-level square via
`forgetHomologyNatIso` naturality.

`@[implicit_reducible]`: a transparent wrapper — literally the `cochainsMap` inside
`continuousInf`, so `continuousInf = homologyMap (continuousInfCochainMap)` holds without a
transparency seam. -/
-- blueprint.tex profinite-cohom:colim (chain-level inflation map for `continuousInf`)
@[implicit_reducible]
noncomputable def continuousInfCochainMap (A : Rep k G) (U : OpenNormalSubgroup G) :
    homogeneousCochains ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A)) ⟶
      homogeneousCochains (discreteModel A) :=
  ContinuousCohomology.cochainsMap (QuotientTopGroup.mk (U : Subgroup G))
    (coeffInf (discreteModel A) (U : Subgroup G))

omit [TopologicalSpace k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- Degreewise value of the inflation leg `contCochainInflation U` (API lemma): a finite-layer
cochain `y` is pulled back along `G ↠ G ⧸ U` and read in `A`. -/
-- blueprint.tex profinite-cohom:colim (cocone leg `C^•(G/U,M^U) → C^•(G,M)`)
theorem contCochainInflation_f_apply (A : Rep k G) (U : OpenNormalSubgroup G) (n : ℕ)
    (y : (inhomogeneousCochains (Rep.quotientToInvariants A (U : Subgroup G))).X n)
    (σ : Fin n → G) :
    (((contCochainInflation (M := A) U).f n).hom y).val σ =
      (y (fun i => QuotientGroup.mk (σ i))).val :=
  cochainsMap_f_hom_apply (QuotientGroup.mk' (U : Subgroup G)) _ n y σ

/-- **Chain-level inflation square** for the bridge isos.

The finite-layer chain isos `fixedLayerHomogInhomogCochainIso ≪≫
finiteLayerContCochainIso` and the whole-group chain iso `homogInhomogCochainIso`
intertwine the forgotten chain-level inflation `continuousInfCochainMap A U`
with the inhomogeneous continuous-cochain inflation leg
`contCochainInflation U` (`ContinuousCochain.lean`). Degreewise the identity reduces to the
fact that `Fin.partialProd` commutes with the quotient homomorphism `G ↠ G ⧸ U` (both sides
evaluate a homogeneous cochain `c` at `(⟦1⟧, ⟦h₁⟧, ⟦h₁h₂⟧, …)`). -/
-- blueprint.tex profinite-cohom:colim (inflation-cocone compatibility, chain-level square)
theorem homogInhomogCochainIso_inflation (A : Rep k G) (hA : IsDiscrete A)
    (U : OpenNormalSubgroup G) :
    (forgetCochainComplex k).map (continuousInfCochainMap A U) ≫
        (homogInhomogCochainIso A hA).hom =
      (fixedLayerHomogInhomogCochainIso A U ≪≫ finiteLayerContCochainIso A U).hom ≫
        contCochainInflation U := by
  rw [Iso.trans_hom, finiteLayerContCochainIso_hom]
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  funext h
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [homogInhomogCochainIso_hom_f_apply, continuousInfCochainMap, forget_cochainsMap_f_val,
    genUncurry_resolutionMap, contCochainInflation_f_apply, contCochainInclusion_f_apply,
    fixedLayerHomogInhomogCochainIso_hom_f_apply]
  have key : (Fin.partialProd fun i => (h i : G ⧸ (U : Subgroup G))) =
      fun i => QuotientTopGroup.mk (U : Subgroup G) (Fin.partialProd h i) := by
    have hmk (g : G) : QuotientTopGroup.mk (U : Subgroup G) g = (g : G ⧸ (U : Subgroup G)) := by
      rw [← MonoidHom.coe_ofClass, QuotientTopGroup.coe_mk, QuotientGroup.mk'_apply]
    simpa only [MonoidHom.coe_ofClass, hmk] using partialProd_comp_monoidHom
      (QuotientTopGroup.mk (U : Subgroup G) : G →* G ⧸ (U : Subgroup G)) h
  rw [key]
  exact TopRep.inflιapp_apply _

/-- **Inflation-leg compatibility square.**

The homology-level bridge isos intertwine the Mathlib continuous inflation leg
`continuousInf (discreteModel A) n U` (forgotten into `ModuleCat k`) with
`contCochainInflation U` (passed to homology). This is the apex-leg naturality
`profinite-cohom-1-2-1-3` uses. -/
-- blueprint.tex profinite-cohom:colim (inflation-cocone compatibility, leg square)
theorem bridgeU_comp_contCochainInflation (A : Rep k G) (hA : IsDiscrete A)
    (U : OpenNormalSubgroup G) (n : ℕ) :
    (bridgeU A U n).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).map
          (contCochainInflation U) =
      (forgetTopModuleCat k).map (continuousInf (discreteModel A) n (U : Subgroup G)) ≫
        (bridgeG A hA n).hom := by
  set Hm := HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n with hHm
  set α := forgetHomologyNatIso (k := k) n with hα
  have hstep := α.inv.naturality (continuousInfCochainMap A U)
  have hcore : Hm.map (fixedLayerHomogInhomogCochainIso A U ≪≫ finiteLayerContCochainIso A U).hom ≫
        Hm.map (contCochainInflation U) =
      Hm.map ((forgetCochainComplex k).map (continuousInfCochainMap A U)) ≫
        Hm.map (homogInhomogCochainIso A hA).hom := by
    rw [← Functor.map_comp, ← homogInhomogCochainIso_inflation A hA U, Functor.map_comp]
  rw [bridgeU_hom, bridgeG_hom]
  -- Term-mode reassociation: `rw` cannot see through the composite functor
  -- `forgetCochainComplex ⋙ Hm` in the objects of the composites.
  exact (Category.assoc _ _ _).trans <|
    (congrArg (α.inv.app _ ≫ ·) hcore).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ Hm.map (homogInhomogCochainIso A hA).hom) hstep.symm).trans
    (Category.assoc _ _ _)

/-- **Chain-level transition map** underlying `continuousInflationMap`.

This is the morphism of homogeneous continuous-cochain complexes whose
`homologyFunctor`-image is `continuousInflationMap (discreteModel A) n h`: Mathlib's
group-pullback along `G ⧸ V ↠ G ⧸ U` with the coefficient inclusion `A^U ↪ A^V`.

`@[implicit_reducible]`: a transparent wrapper — literally the `cochainsMap` inside
`continuousInflationMap`. -/
-- blueprint.tex profinite-cohom:colim (chain-level transition map for `continuousInflationMap`)
@[implicit_reducible]
noncomputable def continuousInflationCochainMap (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    homogeneousCochains ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A)) ⟶
      homogeneousCochains ((relInvariantsFunctor k (V : Subgroup G)).obj (discreteModel A)) :=
  ContinuousCohomology.cochainsMap
    (QuotientTopGroup.map (V : Subgroup G) (U : Subgroup G) (.id G) h)
    (coeffInfl (discreteModel A) h)

omit [TotallyDisconnectedSpace G] in
/-- **Chain-level transition square** for the finite-layer bridge isos.

The finite-layer chain isos `fixedLayerHomogInhomogCochainIso ≪≫
finiteLayerContCochainIso` intertwine the forgotten chain-level continuous
transition `continuousInflationCochainMap A h` with the inhomogeneous transition
`cochainInflationMap A h`; degreewise, `Fin.partialProd` commutes with `G ⧸ V ↠ G ⧸ U`. -/
-- blueprint.tex profinite-cohom:colim (chain-level transition square, finite layers)
theorem continuousInflationCochainMap_comp_bridgeV_chain (A : Rep k G)
    {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (forgetCochainComplex k).map (continuousInflationCochainMap A h) ≫
        (fixedLayerHomogInhomogCochainIso A V ≪≫ finiteLayerContCochainIso A V).hom =
      (fixedLayerHomogInhomogCochainIso A U ≪≫ finiteLayerContCochainIso A U).hom ≫
        cochainInflationMap A h := by
  rw [Iso.trans_hom, Iso.trans_hom, finiteLayerContCochainIso_hom, finiteLayerContCochainIso_hom]
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  funext x
  apply Subtype.ext
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [contCochainInclusion_f_apply, contCochainInclusion_f_apply,
    fixedLayerHomogInhomogCochainIso_hom_f_apply, continuousInflationCochainMap,
    forget_cochainsMap_f_val, genUncurry_resolutionMap, cochainInflationMap,
    cochainsMap_f_hom_apply]
  refine Eq.trans ?_ (fixedLayerHomogInhomogCochainIso_hom_f_apply A U n c _).symm
  rw [partialProd_comp_monoidHom]
  have hq (y : G ⧸ (V : Subgroup G)) :
      QuotientTopGroup.map (V : Subgroup G) (U : Subgroup G) (.id G) h y =
        QuotientGroup.map (V : Subgroup G) (U : Subgroup G) (MonoidHom.id G) h y := by
    rw [← MonoidHom.coe_ofClass]
    exact DFunLike.congr_fun
      (QuotientTopGroup.coe_map (V : Subgroup G) (U : Subgroup G) (.id G) h) y
  simp only [hq]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Transition-map compatibility square.**

For `V <= U` open normal, the bridge isos intertwine the Mathlib transition map
`continuousInflationMap (discreteModel A) n h` (forgotten into `ModuleCat k`) with
`cochainInflationMap h` (passed to homology). This is the leg-leg naturality over
the filtered index category: by the naturality of `forgetHomologyNatIso` applied to the chain
map `continuousInflationCochainMap A h`, it reduces to the chain-level square
`continuousInflationCochainMap_comp_bridgeV_chain`. -/
-- blueprint.tex profinite-cohom:colim (inflation-cocone compatibility, transition square)
theorem continuousInflationMap_comp_bridgeV (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ) :
    (forgetTopModuleCat k).map (continuousInflationMap (discreteModel A) n h) ≫
        (bridgeU A V n).hom =
      (bridgeU A U n).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).map
          (cochainInflationMap A h) := by
  set Hm := HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n with hHm
  set α := forgetHomologyNatIso (k := k) n with hα
  have hstep := α.inv.naturality (continuousInflationCochainMap A h)
  have hcore :
      Hm.map ((forgetCochainComplex k).map (continuousInflationCochainMap A h)) ≫
          Hm.map (fixedLayerHomogInhomogCochainIso A V ≪≫ finiteLayerContCochainIso A V).hom
        = Hm.map (fixedLayerHomogInhomogCochainIso A U ≪≫ finiteLayerContCochainIso A U).hom ≫
          Hm.map (cochainInflationMap A h) := by
    rw [← Functor.map_comp, continuousInflationCochainMap_comp_bridgeV_chain A h,
      Functor.map_comp]
  rw [bridgeU_hom, bridgeU_hom]
  -- Term-mode reassociation: `rw` cannot see through the composite functor
  -- `forgetCochainComplex ⋙ Hm` in the objects of the composites.
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ Hm.map (fixedLayerHomogInhomogCochainIso A V ≪≫
      finiteLayerContCochainIso A V).hom) hstep).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (α.inv.app _ ≫ ·) hcore).trans
    (Category.assoc _ _ _).symm

end HomologyBridge

section GeneralNaturality

variable {G₀ G₁ : Type u}
  [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
  [CompactSpace G₀] [TotallyDisconnectedSpace G₀]
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [CompactSpace G₁] [TotallyDisconnectedSpace G₁]

/-- **Degreewise general naturality of `Ψ = homogInhomogCochainDegIso`.**

For a continuous group hom `φ : G₁ →* G₀` between profinite groups, discrete
reps `A₀ : Rep k G₀`, `A₁ : Rep k G₁`, and a coefficient morphism given both on
the homogeneous (`TopRep`) side as
`cfHom : TopRep.res φ (discreteModel A₀) ⟶ discreteModel A₁` and on the
inhomogeneous (`Rep`) side as `cf : Rep.res φ A₀ ⟶ A₁`, whose underlying maps
agree pointwise (`hcf`), the degreewise homogeneous↔inhomogeneous iso
`homogInhomogCochainDegIso` intertwines Mathlib's group-pullback
`ContinuousCohomology.cochainsMap ⟨φ, hφ⟩ cfHom` (`port-source`: the pullback
`continuousGroupPullbackCochains φ` followed by `(homogeneousCochains k G₁).map cfHom`) with
the inhomogeneous-side general pushforward `contCochainComplexMap φ hφ cf`.

Proof: reduce to element level; both sides read the homogeneous cochain at
`φ ∘ Fin.partialProd h = Fin.partialProd (φ ∘ h)` (`genUncurry_resolutionMap`,
`partialProd_monoidHom`), and `hcf` identifies the two coefficient legs. -/
-- blueprint.tex profinite-cohom:colim (general degreewise naturality of Ψ)
theorem homogInhomogCochainDeg_naturality
    (A₀ : Rep k G₀) (hA₀ : IsDiscrete A₀) (A₁ : Rep k G₁) (hA₁ : IsDiscrete A₁)
    (φ : G₁ →* G₀) (hφ : Continuous φ)
    (cfHom : TopRep.res φ (discreteModel A₀) ⟶ discreteModel A₁)
    (cf : Rep.res φ A₀ ⟶ A₁)
    (hcf : ∀ a : A₀, cf.hom a = cfHom.hom a) (n : ℕ) :
    ((forgetCochainComplex k).map
        (ContinuousCohomology.cochainsMap (⟨φ, hφ⟩ : G₁ →ₜ* G₀) cfHom)).f n ≫
        (homogInhomogCochainDegIso A₁ hA₁ n).hom
      = (homogInhomogCochainDegIso A₀ hA₀ n).hom ≫
        (contCochainComplexMap φ hφ cf).f n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  funext h
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    contCochainComplexMap_f_apply, homogInhomogCochainDegIso_hom_apply,
    homogInhomogCochainDegIso_hom_apply, forget_cochainsMap_f_val, genUncurry_resolutionMap,
    hcf, partialProd_comp_monoidHom φ]
  rfl

/-- **Chain-level general naturality of `Ψ = homogInhomogCochainIso`.**

Assembling the degreewise square `homogInhomogCochainDeg_naturality` over all
degrees (via `HomologicalComplex.hom_ext`), the chain-level homogeneous↔inhomogeneous iso
`homogInhomogCochainIso` intertwines Mathlib's group-pullback
`ContinuousCohomology.cochainsMap ⟨φ, hφ⟩ cfHom` with the inhomogeneous-side general
pushforward `contCochainComplexMap φ hφ cf`.

Named `..._general_naturality` to avoid clashing with the coefficient-only
downstream lemma `homogInhomogCochainIso_naturality` in FiniteGroupCohomology. -/
-- blueprint.tex profinite-cohom:colim (general chain-level naturality of Ψ)
theorem homogInhomogCochainIso_general_naturality
    (A₀ : Rep k G₀) (hA₀ : IsDiscrete A₀) (A₁ : Rep k G₁) (hA₁ : IsDiscrete A₁)
    (φ : G₁ →* G₀) (hφ : Continuous φ)
    (cfHom : TopRep.res φ (discreteModel A₀) ⟶ discreteModel A₁)
    (cf : Rep.res φ A₀ ⟶ A₁)
    (hcf : ∀ a : A₀, cf.hom a = cfHom.hom a) :
    (forgetCochainComplex k).map (ContinuousCohomology.cochainsMap (⟨φ, hφ⟩ : G₁ →ₜ* G₀) cfHom) ≫
        (homogInhomogCochainIso A₁ hA₁).hom
      = (homogInhomogCochainIso A₀ hA₀).hom ≫
        contCochainComplexMap φ hφ cf := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, homogInhomogCochainIso_hom_f_eq,
    homogInhomogCochainIso_hom_f_eq]
  exact homogInhomogCochainDeg_naturality A₀ hA₀ A₁ hA₁ φ hφ cfHom cf hcf n

end GeneralNaturality

end ContinuousCohomology
