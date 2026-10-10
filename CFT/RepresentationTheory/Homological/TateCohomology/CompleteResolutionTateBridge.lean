/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-1-3): migrating this
-- statement-level file cascades OUT of Foundations into ProfiniteCohomology consumers
-- (TateNegOneShapiroReadOff/Crux via CompleteResolutionTateBridgeCoindNegOne); kept
-- [Fintype] per operator STANDING generalization (commit 2343add70, 2026-07-25):
-- auto-justify measured cross-part defeq breaks, no per-batch gate.
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.Homological.Resolution
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import CFT.RepresentationTheory.Homological.TateCohomology.DualStandardComplex

public import CFT.RepresentationTheory.Homological.TateCohomology.DualStandardComplexDifferential

public import CFT.RepresentationTheory.Homological.TateCohomology.DiagonalHomEquivComp

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionInstances

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionUniqueness

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionSeamNorm


/-!
# Foundations: positive-degree half of the tate/complete-standard bridge

blueprint.tex `foundations:tate-def` (Def. 1.11).

This module supplies the **positive-degree** half of the chain-level bridge
between Mathlib's Tate cohomology complex `tateComplex B` and the project's
two-sided complete standard resolution `completeStandardComplex k H`.  The
`n ≥ 0` part of `tateComplex B` is defeq to Mathlib's inhomogeneous cochains
`groupCohomology.inhomogeneousCochains B`, and the `n ≥ 0` part of the Hom-complex
over `completeStandardComplex k H` is `(Rep.standardComplex k H).linearYonedaObj k B`.

We produce the chain isomorphism

  `inhomogeneousCochainsStandardHomIso B :`
  `    groupCohomology.inhomogeneousCochains B ≅`
  `      (Rep.standardComplex k H).linearYonedaObj k B`

by composing Mathlib's `groupCohomology.inhomogeneousCochainsIso` (which lands in
the Hom-complex over the *bar* resolution `barComplex k H`) with the transport of
`Rep.barComplex.isoStandardComplex : barComplex k H ≅ standardComplex k H` through
the contravariant functor `X ↦ X.linearYonedaObj k B`.

## Main definitions

* `TateCohomology.linYonedaObjMapIso` — transports an isomorphism of chain
  complexes `e : X ≅ Y` (of representations) through the contravariant functor
  `Z ↦ Z.linearYonedaObj k B`, giving `Y.linearYonedaObj k B ≅ X.linearYonedaObj k B`.
* `TateCohomology.inhomogeneousCochainsStandardHomIso` — the positive-degree
  bridge isomorphism.

Consumed by `foundations-10-1-3-1-1-2-1-3` (the full ℤ-graded assembly).
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace HomologicalComplex

/-- **Shape reshaping.**  Transport a homological complex along a *definitional*
equality of `ComplexShape`s, producing a genuine `HomologicalComplex … c₂`
structure (rather than a type-ascription cast).  This is used to normalise the
`(ComplexShape.down ℤ).symm` shape produced by `HomologicalComplex.op` to the
`ComplexShape.up ℤ` shape carried by `tateComplex`.

Unlike `h ▸ X` (which leaves the underlying term over `c₁`, so `X.op`-style
subterms remain ill-typed under the `instances` transparency level), this builds
a fresh structure literal whose result type is syntactically over `c₂`; hence
`homologyFunctor … c₂` and friends apply to it without unfolding.  By structure
eta it is definitionally equal to `X`, so any API stated for `X` still applies.

Tagged `implicit_reducible` (with `reshapeMap`, `reshapeFunctor`): a field-for-field relabel is a
transparent wrapper, and without the tag every proof that sees through it is a seam on *our*
definition (dashboard/definitions/HomologicalComplex.reshape.json). -/
@[implicit_reducible]
def reshape {ι : Type*} {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {c₁ c₂ : ComplexShape ι} (h : c₁ = c₂) (X : HomologicalComplex C c₁) :
    HomologicalComplex C c₂ where
  X := X.X
  d := X.d
  shape i j hij := X.shape i j (by rw [h]; exact hij)
  d_comp_d' i j l hij hjl := X.d_comp_d' i j l (by rw [h]; exact hij) (by rw [h]; exact hjl)

/-- **Morphism reshaping.**  Transport a chain map `f : X ⟶ Y` (over shape `c₁`)
to a chain map `reshape h X ⟶ reshape h Y` (over the definitionally-equal shape
`c₂`), keeping the degreewise components unchanged.  Companion to `reshape`,
needed to state `homologyMap`s between reshaped complexes syntactically over the
target shape `c₂` (so `kabstract` at `instances` transparency can see them). -/
@[implicit_reducible]
def reshapeMap {ι : Type*} {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {c₁ c₂ : ComplexShape ι} (h : c₁ = c₂) {X Y : HomologicalComplex C c₁}
    (f : X ⟶ Y) : reshape h X ⟶ reshape h Y where
  f i := f.f i
  comm' i j hij := f.comm' i j (by rw [h]; exact hij)

@[simp] lemma reshapeMap_f {ι : Type*} {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] {c₁ c₂ : ComplexShape ι} (h : c₁ = c₂)
    {X Y : HomologicalComplex C c₁} (f : X ⟶ Y) (i : ι) :
    (reshapeMap h f).f i = f.f i := rfl

@[simp] lemma reshapeMap_id {ι : Type*} {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] {c₁ c₂ : ComplexShape ι} (h : c₁ = c₂)
    (X : HomologicalComplex C c₁) :
    reshapeMap h (𝟙 X) = 𝟙 (reshape h X) := rfl

@[simp] lemma reshapeMap_comp {ι : Type*} {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] {c₁ c₂ : ComplexShape ι} (h : c₁ = c₂)
    {X Y Z : HomologicalComplex C c₁} (f : X ⟶ Y) (g : Y ⟶ Z) :
    reshapeMap h (f ≫ g) = reshapeMap h f ≫ reshapeMap h g := rfl

/-- **Homology is invariant under `reshapeMap`.**  Since `reshape`/`reshapeMap`
change only the *shape index* (leaving the objects `X.X`, the differentials
`X.d` and every degreewise component `f.f i` untouched), the homology map of a
reshaped chain map is *definitionally* the homology map of the original.  This
is the load-bearing bridge for WALL 1 of the CRUX2-core cancellation
(`tateSh_hom_comp_iso`): it lets a `homologyMap` stated over the reshaped
`ComplexShape.up ℤ` complexes be identified with the `(ComplexShape.down ℤ).symm`
form (e.g. the `barCmpLift`/`homologyIsoOp` factor) by `rfl`.  Verified for the
concrete `h := (rfl : (ComplexShape.down ℤ).symm = ComplexShape.up ℤ)` used in
the bridge as well as for a general definitional shape equality `h`. -/
lemma homologyMap_reshapeMap {ι : Type*} {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] [CategoryWithHomology C]
    {c₁ c₂ : ComplexShape ι} (h : c₁ = c₂) {X Y : HomologicalComplex C c₁}
    (f : X ⟶ Y) (i : ι) :
    HEq (homologyMap (reshapeMap h f) i) (homologyMap f i) := by
  subst h; rfl

/-- Specialisation of `homologyMap_reshapeMap` to the concrete definitional
shape equality `(ComplexShape.down ℤ).symm = ComplexShape.up ℤ` used by the
Tate/complete-standard bridge.  Here the two sides live over shapes that are
*definitionally* (not just propositionally) equal, so the identity holds as a
plain `Eq` by `rfl` — the key fact that collapses WALL 1 to a one-line rewrite. -/
@[simp] lemma homologyMap_reshapeMap_downSymm_up {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] [CategoryWithHomology C]
    {X Y : HomologicalComplex C (ComplexShape.down ℤ).symm} (f : X ⟶ Y) (i : ℤ) :
    homologyMap (reshapeMap (rfl : (ComplexShape.down ℤ).symm = ComplexShape.up ℤ) f) i
      = homologyMap f i :=
  rfl

/-- `reshape`/`reshapeMap` assembled as a functor between the (definitionally
equal) shape categories.  Since `c₁ = c₂`, this is an isomorphism of categories
in disguise; packaging it as a functor lets the homology API be transported
along it. -/
@[simps, implicit_reducible]
def reshapeFunctor {ι : Type*} {C : Type*} [Category C]
    [Limits.HasZeroMorphisms C] {c₁ c₂ : ComplexShape ι} (h : c₁ = c₂) :
    HomologicalComplex C c₁ ⥤ HomologicalComplex C c₂ where
  obj X := reshape h X
  map f := reshapeMap h f

end HomologicalComplex

namespace TateCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- Transport of an isomorphism of chain complexes `e : X ≅ Y` (valued in
`Rep k G`) through the contravariant functor `Z ↦ Z.linearYonedaObj k B`.  Since
`ChainComplex.linearYonedaObj` is contravariant in the complex variable, this
lands as `Y.linearYonedaObj k B ≅ X.linearYonedaObj k B`. -/
@[implicit_reducible]
noncomputable def linYonedaObjMapIso {X Y : ChainComplex (Rep k G) ℕ}
    (e : X ≅ Y) (B : Rep k G) :
    Y.linearYonedaObj k B ≅ X.linearYonedaObj k B :=
  (HomologicalComplex.unopFunctor _ _).mapIso
    ((((linearYoneda k (Rep k G)).obj B).rightOp.mapHomologicalComplex
      (ComplexShape.down ℕ)).mapIso e).op

/-- Degreewise-component characterization of the inverse (`.symm.hom = .inv`) of
`linYonedaObjMapIso`.  In degree `n`, the map `X.linearYonedaObj k B ⟶
Y.linearYonedaObj k B` is precomposition (`Linear.leftComp`) by `e.inv.f n :
Y.X n ⟶ X.X n`.  Precomputing this named component avoids fighting the
`op`/`unop` coercions when unfolding `linYonedaObjMapIso` inline.
-- blueprint.tex foundations:tate-def (Def. 1.11) — bridge transport helper -/
@[simp]
lemma linYonedaObjMapIso_symm_hom_f {X Y : ChainComplex (Rep k G) ℕ}
    (e : X ≅ Y) (B : Rep k G) (n : ℕ) :
    ((linYonedaObjMapIso e B).symm.hom.f n)
      = ModuleCat.ofHom (Linear.leftComp k B (e.inv.f n)) := by
  rfl

/-- **Positive-degree half of the Tate/complete-standard bridge.** The complex of
inhomogeneous cochains of `B : Rep k G` is isomorphic to the contravariant
Hom-complex over the project's positive half `Rep.standardComplex k G`.

This is Mathlib's `groupCohomology.inhomogeneousCochainsIso` (over the bar
resolution) composed with the transport of `Rep.barComplex.isoStandardComplex`
through `linearYonedaObj`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — nonneg-degree bridge data -/
@[implicit_reducible]
noncomputable def inhomogeneousCochainsStandardHomIso (B : Rep k G) :
    groupCohomology.inhomogeneousCochains B ≅
      (Rep.standardComplex k G).linearYonedaObj k B :=
  groupCohomology.inhomogeneousCochainsIso B ≪≫
    (linYonedaObjMapIso (Rep.barComplex.isoStandardComplex k G) B).symm

/-- **Coefficient naturality of the free-module lift.**  Postcomposing the values
of a family `x : α → M` with `ψ : M ⟶ N` and taking the free lift equals taking
the free lift of `x` and postcomposing the resulting `Rep`-map with `ψ`.  (Local
copy of `TateCohomology.Shapiro.freeLiftLEquiv_symm_naturality`, reproved here to
avoid an import cycle: `Shapiro` transitively imports this file.)
-- blueprint.tex foundations:tate-def (Def. 1.11) — free-lift coefficient naturality -/
private lemma freeLift_hom_comp' {α : Type u} {M N : Rep k G} (ψ : M ⟶ N) (x : α → M) :
    ψ.hom.toLinearMap ∘ₗ (Representation.freeLift M.ρ x).toLinearMap =
      (Representation.freeLift N.ρ (fun j => ψ.hom (x j))).toLinearMap := by
  apply LinearMap.ext
  intro c
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, LinearMap.comp_apply] at hu hv ⊢; rw [hu, hv]
  | single a b =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp only [Finsupp.single_zero, map_zero]
    | add u v hu hv =>
      simp only [Finsupp.single_add, map_add, LinearMap.comp_apply] at hu hv ⊢; rw [hu, hv]
    | single g r =>
      simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
        Representation.freeLift_single_single, map_smul, ← Rep.hom_comm_apply]

private lemma freeLiftLEquiv_symm_naturality' {α : Type u} {M N : Rep k G}
    (ψ : M ⟶ N) (x : α → M) :
    (Rep.freeLiftLEquiv k G α N).symm (fun j => ψ.hom (x j))
      = (Rep.freeLiftLEquiv k G α M).symm x ≫ ψ := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  exact (freeLift_hom_comp' ψ x).symm

/-- **Degree-`n` component of the positive bridge.**  On a degree-`n` inhomogeneous
cochain `h : (Fin n → H) → B`, the bridge iso is precomposition with the
bar↔standard comparison of the free-module lift of `h`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — positive bridge component -/
lemma inhomogeneousCochainsStandardHomIso_hom_f {B : Rep k G} (n : ℕ)
    (h : (Fin n → G) → B) :
    ((inhomogeneousCochainsStandardHomIso B).hom.f n).hom h
      = (Rep.barComplex.isoStandardComplex k G).inv.f n ≫
          (Rep.freeLiftLEquiv k G (Fin n → G) B).symm h := rfl

/-!
## Negative-degree half: the degreewise Tate duality iso

This is the degreewise mathematical heart of the negative-degree Tate bridge
(`foundations-10-1-3-1-1-2-1-2-1`).  For each `n : ℕ` and `B : Rep k H` (with `H`
finite) we identify the `H`-equivariant Hom out of the dual permutation module
`X_{-1-n} = Hom_k(X_n, k)` with the `n`-th group-homology chains object:

  `Hom_H( (dualStandardComplex k H).X n , B )  ≅  (inhomogeneousChains B).X n`,

i.e. `Hom_H(Hom_k(X_n,k), B) ≅ ((Fin n → H) →₀ B)`.

The construction reuses the finite-permutation-module self-duality
`dualStandardComplex_xIso` (`Hom_k(X_n,k) ≅ X_n = k[H^{n+1}]`, from
`DualStandardComplex.lean`), the free/diagonal Hom adjunction
`Rep.diagonalHomEquiv` (`(k[H^{n+1}] ⟶ B) ≃ₗ (H^n → B)`, Mathlib), and the
finite-support/function equivalence `Finsupp.linearEquivFunOnFinite`.

The classical double-dual step `Hom_H(X_n^*, B) ≅ (B ⊗_k X_n)_H` is realized here
concretely: the permutation module is self-dual (`dualStandardComplex_xIso`), and
the finite-free Hom adjunction lands directly in the finitely-supported functions
`(Fin n → H) →₀ B`, which is *definitionally* `(inhomogeneousChains B).X n`
(Mathlib builds those chains from the same finsupp objects, whose `k`-linear
identification with `(B ⊗_k X_n)_H` is `Rep.coinvariantsTensorFreeLEquiv`).
Consumed by `foundations-10-1-3-1-1-2-1-2-2`.
-/

section Negative

variable {H : Type u} [Group H] [Fintype H]

set_option backward.isDefEq.respectTransparency false in
-- maxHeartbeats override retired (hygiene-heartbeats-27-3): the former
-- `set_option maxHeartbeats 800000` was unnecessary -- this degree-0 `single`
-- computation builds green at the 200000 default (measured by full-module
-- rebuild).  The `synthInstance.maxHeartbeats 400000` override is out of scope.
omit [Fintype H] in
/-- Degree-0 `single`-computation for `Rep.diagonalSuccIsoFree`.  For `g : Fin 1 → H`
and `a : k`, the forward map of the isomorphism `k[H¹] ≅ (Fin 0 → H) →₀ k[H]` sends
`single g a ↦ single default (single (g 0) a)`.  This is the `n = 0` instance of the
Mathlib-documented behaviour `single (g₀,…,gₙ) a ↦ single (g₀⁻¹g₁,…) (single g₀ a)`;
there is no `_apply` simp lemma for it in this Mathlib, so we unfold through
`Rep.leftRegularTensorTrivialIsoFree` and
`Rep.diagonalSuccIsoTensorTrivial`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — helper for the negative bridge -/
lemma diagonalSuccIsoFree_hom_single (g : Fin 1 → H) (a : k) :
    (Rep.diagonalSuccIsoFree k H 0).hom.hom (MonoidAlgebra.single g a)
      = Finsupp.single (default : Fin 0 → H) (MonoidAlgebra.single (g 0) a) := by
  rw [show (MonoidAlgebra.single g a : MonoidAlgebra k (Fin 1 → H))
        = a • MonoidAlgebra.single g (1 : k) by simp]
  rw [Rep.diagonalSuccIsoFree]
  simp only [Iso.trans_hom, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Rep.mkIso_hom_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    Rep.δ_def, MonoidalCategory.tensorIso_hom, Rep.hom_ofHom, Rep.hom_tensorHom,
    map_smul]
  change a • (Representation.leftRegularTensorTrivialIsoFree (Fin 0 → H))
      (((Representation.linearizeOfMulActionIso k H H).toIntertwiningMap.tensor
          (Representation.linearizeTrivialIso k H (Fin 0 → H)).toIntertwiningMap)
        ((Representation.LinearizeMonoidal.δ (Action.leftRegular H) (Action.trivial H (Fin 0 → H)))
          ((Representation.linearizeMap (Action.diagonalSuccIsoTensorTrivial H 0).hom)
            (MonoidAlgebra.single g (1 : k))))) =
      Finsupp.single (default : Fin 0 → H) (MonoidAlgebra.single (g 0) a)
  simp only [Representation.linearizeMap_single,
    Representation.LinearizeMonoidal.δ_apply_single,
    Representation.IntertwiningMap.tensor_apply]
  -- `linearizeOfMulActionIso`/`linearizeTrivialIso` are `refl`-based identities, and the first
  -- component of `diagonalSuccIsoTensorTrivial.hom.hom g` is defeq `g 0`; replace by `show`.
  change a • (Representation.leftRegularTensorTrivialIsoFree (Fin 0 → H))
      (MonoidAlgebra.single (g 0) (1 : k) ⊗ₜ[k]
        MonoidAlgebra.single
          ((ConcreteCategory.hom (Action.diagonalSuccIsoTensorTrivial H 0).hom.hom) g).2 (1 : k))
      = Finsupp.single (default : Fin 0 → H) (MonoidAlgebra.single (g 0) a)
  rw [Representation.leftRegularTensorTrivialIsoFree_apply_single_tmul_single]
  have h2 : ((ConcreteCategory.hom (Action.diagonalSuccIsoTensorTrivial H 0).hom.hom) g).2
      = (default : Fin 0 → H) := funext (fun i => i.elim0)
  rw [h2]
  simp

/-- **Degreewise Tate duality equivalence (linear form).**  The `k`-module of
`H`-equivariant maps out of the dual permutation module `Hom_k(X_n, k) =
(dualStandardComplex k H).X n` into `B` is `k`-linearly equivalent to the finitely
supported functions `(Fin n → H) →₀ B` — the `n`-th group-homology chains module.

Assembled from `dualStandardComplex_xIso` (self-duality `Hom_k(X_n,k) ≅ X_n`),
`Rep.diagonalHomEquiv` (finite-free Hom adjunction `(k[H^{n+1}] ⟶ B) ≃ₗ H^n → B`),
and `Finsupp.linearEquivFunOnFinite` (finite support ↔ functions).
-- blueprint.tex foundations:tate-def (Def. 1.11) — degreewise negative bridge -/
@[implicit_reducible]
noncomputable def dualHomChainsXEquiv [DecidableEq H] (B : Rep k H) (n : ℕ) :
    ((dualStandardComplex k H).X n ⟶ B) ≃ₗ[k] ((Fin n → H) →₀ B) :=
  Linear.homCongr k (dualStandardComplex_xIso k H n) (Iso.refl B) ≪≫ₗ
    Rep.diagonalHomEquiv k H n B ≪≫ₗ
    (Finsupp.linearEquivFunOnFinite k B (Fin n → H)).symm

/-- **Degreewise Tate duality isomorphism.**  As a `ModuleCat k` isomorphism, the
`H`-Hom out of the dual permutation module `(dualStandardComplex k H).X n =
Hom_k(X_n, k)` into `B` is identified with the `n`-th inhomogeneous chains object
`(groupHomology.inhomogeneousChains B).X n = (Fin n → H) →₀ B`:

  `Hom_H(Hom_k(X_n,k), B) ≅ (inhomogeneousChains B).X n`.

This is the degreewise heart of the negative-degree Tate bridge; the chain-level
assembly (naturality with the differentials) is
`foundations-10-1-3-1-1-2-1-2-2`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — degreewise negative bridge -/
@[implicit_reducible]
noncomputable def dualHomChainsXIso [DecidableEq H] (B : Rep k H) (n : ℕ) :
    ((linearYoneda k (Rep k H)).obj B).obj (Opposite.op ((dualStandardComplex k H).X n)) ≅
      (groupHomology.inhomogeneousChains B).X n :=
  (dualHomChainsXEquiv B n).toModuleIso

/-- The contravariant `H`-Hom-complex of the negative (dual) half
`dualStandardComplex k H` into `B`, as a `ChainComplex (ModuleCat k) ℕ`.

This is the **cochain analogue** of Mathlib's `ChainComplex.linearYonedaObj`
(`CategoryTheory/Abelian/Ext.lean`): the latter turns a `ChainComplex C α` into a
`CochainComplex (ModuleCat A) α`, but `dualStandardComplex k H` is already a
`CochainComplex (Rep k H) ℕ`, so the contravariant Hom `Z ↦ (Z ⟶ B)` sends it back
to a `ChainComplex (ModuleCat k) ℕ`.  It is built with exactly the
`rightOp.mapHomologicalComplex` + `unop` pattern used by
`ChainComplex.linearYonedaObj` and by `linYonedaPrecomp`
(`CFT/Foundations/ExtResolutionComparison.lean`), only over `ComplexShape.up ℕ`
(since `(up ℕ).symm = down ℕ`).  In degree `n` it is
`Hom_H((dualStandardComplex k H).X n, B) = Hom_H(Hom_k(X_n, k), B)`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — negative bridge target -/
@[implicit_reducible]
noncomputable def dualStandardComplexHomComplex (B : Rep k H) :
    ChainComplex (ModuleCat k) ℕ :=
  (((((linearYoneda k (Rep k H)).obj B).rightOp.mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (dualStandardComplex k H))).unop

omit [Fintype H] in
/-- Degree `n` of `dualStandardComplexHomComplex B` is defeq to the source of the
degreewise iso `dualHomChainsXIso B n`, namely `Hom_H(Hom_k(X_n,k), B)`. -/
lemma dualStandardComplexHomComplex_X (B : Rep k H) (n : ℕ) :
    (dualStandardComplexHomComplex B).X n =
      ((linearYoneda k (Rep k H)).obj B).obj
        (Opposite.op ((dualStandardComplex k H).X n)) := rfl

/-- The underlying linear map of `(dualHomChainsXIso B n).symm.hom` is the inverse
tate duality equivalence `(dualHomChainsXEquiv B n).symm`. -/
lemma dualHomChainsXIso_symm_hom_apply [DecidableEq H] (B : Rep k H) (n : ℕ) (F) :
    (ModuleCat.Hom.hom (dualHomChainsXIso B n).symm.hom) F
      = (dualHomChainsXEquiv B n).symm F := rfl

/-- Explicit description of the inverse degreewise Tate duality equivalence: it is
the self-duality `dualStandardComplex_xIso` (as `X_n ⟶ dualX_n`) followed by the
inverse finite-free Hom adjunction applied to the underlying function `⇑F`. -/
lemma dualHomChainsXEquiv_symm_apply [DecidableEq H] (B : Rep k H) (n : ℕ) (F : (Fin n → H) →₀ B) :
    (dualHomChainsXEquiv B n).symm F =
      (dualStandardComplex_xIso k H n).hom ≫
        (Rep.diagonalHomEquiv k H n B).symm (fun x => F x) := by
  simp only [dualHomChainsXEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, Linear.homCongr_symm_apply,
    Iso.refl_inv, Category.comp_id]
  rfl

omit [Fintype H] in
/-- The differential of the contravariant Hom-complex `dualStandardComplexHomComplex B`
is precomposition by the (cochain) differential `dualStandardComplex.d n (n+1)`. -/
lemma dualStandardComplexHomComplex_d_apply (B : Rep k H) (n : ℕ)
    (φ : (dualStandardComplex k H).X (n + 1) ⟶ B) :
    (ModuleCat.Hom.hom ((dualStandardComplexHomComplex B).d (n + 1) n)) φ
      = (dualStandardComplex k H).d n (n + 1) ≫ φ := rfl

/-- **Combinatorial core of the negative-bridge naturality.** After transporting
through the self-duality (`dualStandardComplex_xIso_conj_d`), the finite-free Hom
adjunction (`diagonalHomEquiv_symm_apply`) and the homogeneous→inhomogeneous
change of coordinates (`Fin.partialProd`), the differential-commutation of the
degreewise Tate duality iso reduces to this pure group-combinatorial identity:
the alternating sum of the *coface* maps (insert an arbitrary `h ∈ H` at position
`p`, evaluated after the change of coordinates) equals the inhomogeneous
group-homology chains differential of `single g a`, evaluated at `y`.

The left side ranges over positions `p : Fin (n+2)` and inserted values `h : H`
of `Fin.insertNth p h (Fin.partialProd y)`; the nonzero terms are exactly those
where the resulting homogeneous tuple's successive quotients equal `g`, matching
the `Fin.contractNth` faces on the right with the same alternating signs. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — negative bridge combinatorial core
lemma dualHomChainsXIso_symm_comm_combinatorial (B : Rep k H) (n : ℕ)
    (g : Fin (n + 1) → H) (y : Fin n → H) (a : B) :
    (∑ p : Fin (n + 1 + 1), ∑ h : H,
        (-1 : k) ^ (p : ℕ) •
          (B.ρ ((Fin.insertNth p h (Fin.partialProd y) : Fin (n + 1 + 1) → H) 0))
            ((Finsupp.single g a) fun i : Fin (n + 1) =>
              ((Fin.insertNth p h (Fin.partialProd y) : Fin (n + 1 + 1) → H) (Fin.castSucc i))⁻¹ *
                (Fin.insertNth p h (Fin.partialProd y) : Fin (n + 1 + 1) → H) (Fin.succ i)))
      = (Finsupp.single (fun i : Fin n => g (Fin.succ i)) ((B.ρ (g 0)⁻¹) a) +
          ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) •
            Finsupp.single (Fin.contractNth j (· * ·) g) a) y := by
  classical
  set c : Fin (n + 1) → H := Fin.partialProd y with hc
  have hc0 : c 0 = 1 := Fin.partialProd_zero y
  -- `partialProd` is injective (recover the tuple via successive quotients).
  have hinj : Function.Injective
      (Fin.partialProd : (Fin n → H) → (Fin (n + 1) → H)) := by
    intro u v huv
    funext i
    have := congrArg (fun P : Fin (n + 1) → H =>
      (P (Fin.castSucc i))⁻¹ * P (Fin.succ i)) huv
    simpa only [Fin.partialProd_right_inv] using this
  -- General change-of-coordinates equivalence: the successive quotients of `f`
  -- equal `g` iff `f` is the left translate of `partialProd g` by `f 0`.
  have hquot_iff : ∀ f : Fin (n + 1 + 1) → H,
      (fun i : Fin (n + 1) => (f (Fin.castSucc i))⁻¹ * f (Fin.succ i)) = g
        ↔ f = f 0 • Fin.partialProd g := by
    intro f
    constructor
    · intro hf
      have hlinv := Fin.partialProd_left_inv f
      rw [hf] at hlinv
      exact hlinv.symm
    · intro hf
      funext i
      rw [hf]
      simp only [Pi.smul_apply, smul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact Fin.partialProd_right_inv g i
  -- For inserted positions `p = j.succ ≥ 1`, the `0`-th coordinate is untouched.
  have hins0 : ∀ (j : Fin (n + 1)) (h : H),
      ((Fin.insertNth (Fin.succ j) h c : Fin (n + 1 + 1) → H)) 0 = 1 := by
    intro j h
    have h0 : (0 : Fin (n + 1 + 1)) = (Fin.succ j).succAbove 0 :=
      (Fin.succ_succAbove_zero j).symm
    have hsa : ((Fin.insertNth (Fin.succ j) h c : Fin (n + 1 + 1) → H))
        ((Fin.succ j).succAbove 0) = c 0 := by
      simp only [Fin.insertNth_apply_succAbove]
    rw [h0, hsa, hc0]
  -- Quotient tuple of the `p = 0` face is `cons h⁻¹ y`.
  have hq0 : ∀ h : H,
      (fun i : Fin (n + 1) =>
          ((Fin.cons h c : Fin (n + 1 + 1) → H) (Fin.castSucc i))⁻¹ *
            (Fin.cons h c : Fin (n + 1 + 1) → H) (Fin.succ i))
        = Fin.cons h⁻¹ y := by
    intro h
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [Fin.castSucc_zero, hc0]
    · intro i'
      simp only [Fin.castSucc_succ, Fin.cons_succ]
      rw [hc]
      exact Fin.partialProd_right_inv y i'
  -- Condition characterising the nonzero terms of the `p = j.succ` faces.
  have hcond : ∀ (j : Fin (n + 1)) (b : H),
      (fun i : Fin (n + 1) =>
          ((Fin.insertNth (Fin.succ j) b c : Fin (n + 1 + 1) → H) (Fin.castSucc i))⁻¹ *
            (Fin.insertNth (Fin.succ j) b c : Fin (n + 1 + 1) → H) (Fin.succ i)) = g
        ↔ (b = Fin.partialProd g (Fin.succ j) ∧ y = Fin.contractNth j (· * ·) g) := by
    intro j b
    rw [hquot_iff (Fin.insertNth (Fin.succ j) b c), hins0 j b, one_smul,
      Fin.insertNth_eq_iff]
    refine and_congr_right' ?_
    have hrn : Fin.removeNth (Fin.succ j) (Fin.partialProd g)
        = Fin.partialProd (Fin.contractNth j (· * ·) g) := by
      rw [Fin.partialProd_contractNth]; rfl
    rw [hrn, hc]
    exact ⟨fun h => hinj h, fun h => by rw [h]⟩
  -- Split the outer sum over positions into `p = 0` and `p = j.succ`.
  rw [Fin.sum_univ_succ, Finsupp.add_apply, Finsupp.finsetSum_apply]
  congr 1
  · -- `p = 0` face matches the `ρ (g 0)⁻¹` term.
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.insertNth_zero']
    have hterm : ∀ h : H,
        (B.ρ ((Fin.cons h c : Fin (n + 1 + 1) → H) 0))
            ((Finsupp.single g a) (fun i : Fin (n + 1) =>
              ((Fin.cons h c : Fin (n + 1 + 1) → H) (Fin.castSucc i))⁻¹ *
                (Fin.cons h c : Fin (n + 1 + 1) → H) (Fin.succ i)))
          = (B.ρ h) ((Finsupp.single g a) (Fin.cons h⁻¹ y)) := by
      intro h; rw [hq0 h, Fin.cons_zero]
    rw [Finset.sum_congr rfl (fun h _ => hterm h)]
    rw [Fintype.sum_eq_single ((g 0)⁻¹)]
    · -- value at `h = (g 0)⁻¹`
      rw [inv_inv]
      have hval : (g = Fin.cons (g 0) y) ↔ (fun i : Fin n => g (Fin.succ i)) = y := by
        constructor
        · intro h; rw [h]; exact funext fun i => Fin.cons_succ _ _ _
        · intro h; subst h; exact (Fin.cons_self_tail g).symm
      by_cases hy : (fun i : Fin n => g (Fin.succ i)) = y
      · rw [Finsupp.single_apply, Finsupp.single_apply, ite_eq_left (hval.2 hy), ite_eq_left hy]
      · rw [Finsupp.single_apply, Finsupp.single_apply, ite_eq_right (fun h => hy (hval.1 h)),
          ite_eq_right hy, map_zero]
    · -- other `h` give zero
      intro b hb
      have hne : ¬ (g = Fin.cons b⁻¹ y) := by
        intro hg
        exact hb (by rw [hg, Fin.cons_zero, inv_inv])
      rw [Finsupp.single_apply, ite_eq_right hne, map_zero]
  · -- `p = j.succ` faces match the `contractNth` faces.
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finsupp.smul_apply]
    simp only [Fin.val_succ]
    rw [← Finset.smul_sum]
    congr 1
    rw [Fintype.sum_eq_single (Fin.partialProd g (Fin.succ j))]
    · -- value at the forced `h`
      rw [hins0 j _, map_one, Module.End.one_apply]
      have hkey : (g = fun i : Fin (n + 1) =>
          ((Fin.insertNth (Fin.succ j) (Fin.partialProd g (Fin.succ j)) c :
              Fin (n + 1 + 1) → H) (Fin.castSucc i))⁻¹ *
            (Fin.insertNth (Fin.succ j) (Fin.partialProd g (Fin.succ j)) c :
              Fin (n + 1 + 1) → H) (Fin.succ i))
          ↔ (Fin.contractNth j (· * ·) g = y) := by
        rw [eq_comm, hcond j _, and_iff_right rfl]
        exact eq_comm
      by_cases hy : Fin.contractNth j (· * ·) g = y
      · rw [Finsupp.single_apply, Finsupp.single_apply, ite_eq_left (hkey.2 hy), ite_eq_left hy]
      · rw [Finsupp.single_apply, Finsupp.single_apply, ite_eq_right (fun h => hy (hkey.1 h)),
          ite_eq_right hy]
    · -- other `h` give zero
      intro b hb
      rw [hins0 j _, map_one, Module.End.one_apply, Finsupp.single_apply, ite_eq_right]
      intro hg
      exact hb ((hcond j b).1 hg.symm).1

/-- **Differential-commutation of the degreewise Tate duality iso.** The
degreewise isomorphisms `(dualHomChainsXIso B n).symm` intertwine the
group-homology chains differential `(inhomogeneousChains B).d (n+1) n` with the
contravariant-Hom differential `(dualStandardComplexHomComplex B).d (n+1) n`
(the transpose `dualStandardComplex.d n (n+1)` Hom'd into `B`).

This naturality is the substantive content of the negative bridge assembly; the
proof (unfolding `inhomogeneousChains.d_eq`/`d_def`, `dualStandardComplex_d`, and
the `diagonalHomEquiv`/`ofMulActionDualIso` transport in `dualHomChainsXEquiv`)
is deferred to its own proof task.
-- blueprint.tex foundations:tate-def (Def. 1.11) — negative bridge naturality -/
lemma dualHomChainsXIso_symm_comm [DecidableEq H] (B : Rep k H) (n : ℕ) :
    (dualHomChainsXIso B (n + 1)).symm.hom ≫
        (dualStandardComplexHomComplex B).d (n + 1) n =
      (groupHomology.inhomogeneousChains B).d (n + 1) n ≫
        (dualHomChainsXIso B n).symm.hom := by
  apply groupHomology.inhomogeneousChains.ext
  intro g
  rw [groupHomology.inhomogeneousChains.d_def]
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, Finsupp.lsingle_apply]
  change (dualStandardComplex k H).d n (n + 1) ≫
        (dualHomChainsXEquiv B (n + 1)).symm (Finsupp.single g a)
      = (dualHomChainsXEquiv B n).symm
          ((ModuleCat.Hom.hom (groupHomology.inhomogeneousChains.d B n)) (Finsupp.single g a))
  rw [dualHomChainsXEquiv_symm_apply, dualHomChainsXEquiv_symm_apply,
    groupHomology.inhomogeneousChains.d_single]
  refine (Iso.cancel_iso_inv_left (dualStandardComplex_xIso k H n) _ _).mp ?_
  rw [Iso.inv_hom_id_assoc]
  apply (Rep.diagonalHomEquiv k H n B).injective
  rw [LinearEquiv.apply_symm_apply]
  funext y
  rw [diagonalHomEquiv_apply]
  have hc := dualStandardComplex_xIso_conj_d (k := k) (H := H) n (Fin.partialProd y)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hc ⊢
  rw [hc]
  have hD : ∀ (z : Fin (n + 1 + 1) → H) (r : k),
      (Rep.Hom.hom ((Rep.diagonalHomEquiv k H (n + 1) B).symm (fun x => (Finsupp.single g a) x)))
          (MonoidAlgebra.single z r)
        = r • (B.ρ (z 0)) ((Finsupp.single g a) (fun i => (z i.castSucc)⁻¹ * z i.succ)) := by
    intro z r
    rw [show MonoidAlgebra.single z r = r • MonoidAlgebra.single z (1 : k) by
          rw [MonoidAlgebra.smul_single', mul_one], map_smul,
      diagonalHomEquiv_symm_apply]
  simp only [map_sum, hD]
  exact dualHomChainsXIso_symm_comm_combinatorial (k := k) (H := H) B n g y a

/-- **Negative-degree half of the Tate/complete-standard bridge (chain iso).**
The complex of group-homology chains `groupHomology.inhomogeneousChains B` is
isomorphic, as a `ChainComplex (ModuleCat k) ℕ`, to the contravariant `H`-Hom
complex of the negative (dual) half `dualStandardComplex k H` into `B`.

Degreewise this is the Tate duality iso `dualHomChainsXIso B n`
(`Hom_H(Hom_k(X_n,k), B) ≅ (Fin n → H) →₀ B`); the differentials commute by
`dualHomChainsXIso_symm_comm`.  Consumed by `foundations-10-1-3-1-1-2-1-3` (the
full ℤ-graded seam assembly).
-- blueprint.tex foundations:tate-def (Def. 1.11) — negative bridge chain iso -/
@[implicit_reducible]
noncomputable def inhomogeneousChainsDualHomIso [DecidableEq H] (B : Rep k H) :
    groupHomology.inhomogeneousChains B ≅ dualStandardComplexHomComplex B :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (dualHomChainsXIso B n).symm)
    (fun i j hij => by
      rw [ComplexShape.down_Rel] at hij
      obtain rfl := hij
      exact dualHomChainsXIso_symm_comm B j)

end Negative

/-!
## Full ℤ-graded assembly: the Tate/complete-standard chain isomorphism

We now glue the positive half (`inhomogeneousCochainsStandardHomIso`) and the
negative half (`inhomogeneousChainsDualHomIso`) across the whole `ℤ`-grading into
a single degreewise chain isomorphism between Mathlib's Tate complex
`tateComplex B` and the contravariant `Hom_H(-, B)` complex over the complete
standard resolution `(completeStandardResolution k H).complex`, stated in exactly
the shape consumed by `CompleteResolution.homologyIsoOp`.

The grading splits into three pieces:
* non-negative degrees `n : ℕ` — `tateComplex B` is defeq to
  `inhomogeneousCochains B` (`tateComplex.evalNonneg`) and
  `completeStandardComplex.X (n:ℤ) = standardComplex.X n`
  (`completeStandardComplex.X_ofNat`), so the positive bridge applies;
* strictly-negative degrees `-1-n` — `tateComplex B` is defeq to
  `inhomogeneousChains B` (`tateComplex.evalNeg`) and
  `completeStandardComplex.X (negSucc n) = dualStandardComplex.X n`
  (`completeStandardComplex.X_negSucc`), so the negative bridge applies;
* the norm seam `d (-1) 0` — `tateComplex_d_neg_one = Rep.tateNorm B` must match
  `Hom_H(ε ≫ μ, B)` (`completeStandardComplex.d_zero_negOne`).
-/

section Assembly

variable {H : Type u} [Group H] [Fintype H]

/-- The contravariant `Hom_H(-, B)` complex over the complete standard
resolution, in the exact shape consumed by `CompleteResolution.homologyIsoOp`:
`(G.mapHomologicalComplex _).obj ((completeStandardResolution k H).complex.op)`
with `G = Hom_H(-, B) = (linearYoneda k (Rep k H)).obj B`.

In degree `i : ℤ` it is `Hom_H((completeStandardComplex k H).X i, B)`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — assembly target -/
@[implicit_reducible]
noncomputable def completeStandardHomComplex (B : Rep k H) :
    CochainComplex (ModuleCat k) ℤ :=
  HomologicalComplex.reshape
    (show (ComplexShape.down ℤ).symm = ComplexShape.up ℤ from rfl)
    ((((linearYoneda k (Rep k H)).obj B).mapHomologicalComplex (ComplexShape.down ℤ).symm).obj
      ((completeStandardResolution k H).complex.op))

/-- **Degreewise Tate/complete-standard component isomorphism.**  For each
`i : ℤ`, the `i`-th object of `tateComplex B` is identified with the `i`-th
object of the Hom-complex `completeStandardHomComplex B`.

Non-negative degrees `i = n` use the positive bridge
`inhomogeneousCochainsStandardHomIso` (recall `tateComplex B` is defeq to
`inhomogeneousCochains B` there, and `completeStandardComplex.X n = standardComplex.X n`);
strictly-negative degrees `i = -[n+1]` use the negative bridge
`inhomogeneousChainsDualHomIso` (`tateComplex B` defeq `inhomogeneousChains B`,
`completeStandardComplex.X (negSucc n) = dualStandardComplex.X n`).
-- blueprint.tex foundations:tate-def (Def. 1.11) — degreewise assembly -/
@[implicit_reducible]
noncomputable def tateComplexStandardXIso [DecidableEq H] (B : Rep k H) : (i : ℤ) →
    (tateComplex B).X i ≅ (completeStandardHomComplex B).X i
  | (n : ℕ) =>
      (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
        (inhomogeneousCochainsStandardHomIso B)
  | Int.negSucc n =>
      (HomologicalComplex.eval (ModuleCat k) (ComplexShape.down ℕ) n).mapIso
        (inhomogeneousChainsDualHomIso B)

/-- **Commutation square in non-negative degrees.**  The component isos
intertwine the (co)chain differential of `tateComplex B` with the Hom
differential of `completeStandardHomComplex B` for `n ⟶ n+1`.  This is the
differential-commutation of `inhomogeneousCochainsStandardHomIso`, transported
across the defeqs `tateComplex.evalNonneg` and `completeStandardComplex.X_ofNat`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — nonneg commutation -/
lemma tateComplexStandardXIso_comm_nonneg [DecidableEq H] (B : Rep k H) (n : ℕ) :
    (tateComplexStandardXIso B (n : ℤ)).hom ≫
        (completeStandardHomComplex B).d (n : ℤ) ((n : ℤ) + 1) =
      (tateComplex B).d (n : ℤ) ((n : ℤ) + 1) ≫
        (tateComplexStandardXIso B ((n : ℤ) + 1)).hom := by
  exact (inhomogeneousCochainsStandardHomIso B).hom.comm n (n + 1)

/-- **Commutation square in strictly-negative degrees.**  The component isos
intertwine the chain differential of `tateComplex B` (= `inhomogeneousChains B`)
with the Hom differential of `completeStandardHomComplex B` across the negative
half.  This is the differential-commutation of `inhomogeneousChainsDualHomIso`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — negative commutation -/
lemma tateComplexStandardXIso_comm_neg [DecidableEq H] (B : Rep k H) (n : ℕ) :
    (tateComplexStandardXIso B (Int.negSucc (n + 1))).hom ≫
        (completeStandardHomComplex B).d (Int.negSucc (n + 1)) (Int.negSucc n) =
      (tateComplex B).d (Int.negSucc (n + 1)) (Int.negSucc n) ≫
        (tateComplexStandardXIso B (Int.negSucc n)).hom := by
  exact (inhomogeneousChainsDualHomIso B).hom.comm (n + 1) n

set_option backward.isDefEq.respectTransparency false in
omit [Fintype H] in
/-- Degree-0 evaluation of the positive bridge on a `single`.  For a 0-cochain
`φ : (Fin 0 → H) → B` and basis vector `single g a ∈ X₀`, the transported map
`(inhomogeneousCochainsStandardHomIso B).hom.f 0 φ` (an `H`-map `X₀ ⟶ B`) sends
`single g a` to `a • B.ρ (g 0) (φ default)`.

This is the RHS half of the norm-seam square, isolated as a clean-typed lemma so
the `op`/`unop`/`≫` coercions reduce without the `tateComplex` ℤ-graded ambient.
-- blueprint.tex foundations:tate-def (Def. 1.11) — positive-bridge degree-0 eval -/
lemma inhomogeneousCochainsStandardHomIso_hom_f_zero_single (B : Rep k H)
    (φ : (groupCohomology.inhomogeneousCochains B).X 0) (g : Fin 1 → H) (a : k) :
    (Rep.Hom.hom ((inhomogeneousCochainsStandardHomIso B).hom.f 0 φ)).toLinearMap
        (MonoidAlgebra.single g a) = a • B.ρ (g 0) (φ (default : Fin 0 → H)) := by
  -- Reduce the positive bridge to `isoStandardComplex.inv.f 0 ≫ freeLiftLEquiv.symm φ` by its
  -- stated component lemma, then evaluate on `single g a`.
  rw [inhomogeneousCochainsStandardHomIso_hom_f, Rep.hom_comp,
    Representation.IntertwiningMap.toLinearMap_apply, Representation.IntertwiningMap.comp_apply]
  have hs : (Rep.Hom.hom ((Rep.barComplex.isoStandardComplex k H).inv.f 0)) (MonoidAlgebra.single g
    a)
      = Finsupp.single (default : Fin 0 → H) (MonoidAlgebra.single (g 0) a) := by
    have hinv : (Rep.barComplex.isoStandardComplex k H).inv.f 0
        = (Rep.diagonalSuccIsoFree k H 0).hom := by
      simp [Rep.barComplex.isoStandardComplex]
    rw [hinv]
    exact diagonalSuccIsoFree_hom_single g a
  rw [hs]
  -- `(Rep.freeLiftLEquiv …).symm φ` is definitionally `Rep.freeLift φ`, so this is
  -- `Representation.freeLift_single_single` up to defeq.  The flag stays: the statement
  -- evaluates at `single g a` with `g : Fin 1 → H`, which is `(standardComplex k H).X 0` only
  -- through Mathlib's `classifyingSpaceUniversalCover`, so the goal is not type-correct at
  -- `.implicit` (measured: an API-lemma closer fails `rw` with exactly that diagnosis).
  exact Representation.freeLift_single_single B.ρ (default : Fin 0 → H) (g 0) a
    (fun j : Fin 0 → H => φ j)

set_option backward.isDefEq.respectTransparency false in
/-- Degree-0 evaluation of the negative bridge composed with the norm seam on a
`single`.  For `F : (Fin 0 → H) →₀ B` (a group-homology 0-chain) and basis vector
`single g a ∈ X₀`, precomposing the transported map `(dualHomChainsXIso B 0).symm F`
(an `H`-map `X₋₁ ⟶ B`) by the norm seam `completeSeam = ε ≫ μ` and evaluating at
`single g a` gives `a • B.ρ.norm (F default)`.

This is the LHS half of the norm-seam square.  It uses
`completeSeam_comp_dualXIso_eq_norm` (the seam-equals-norm identity), the
generator formula `diagonalHomEquiv_symm_apply`, and reindexing the norm sum by
`Equiv.mulRight (g 0)`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — negative-bridge seam degree-0 eval -/
lemma dualHomChainsXIso_symm_hom_seam_single [DecidableEq H] (B : Rep k H) (F : (Fin 0 → H) →₀ B)
    (g : Fin 1 → H) (a : k) :
    (Rep.Hom.hom (completeSeam k H ≫
        (ModuleCat.Hom.hom (dualHomChainsXIso B 0).symm.hom) F)).toLinearMap
        (MonoidAlgebra.single g a) = a • B.ρ.norm (F default) := by
  rw [dualHomChainsXIso_symm_hom_apply, dualHomChainsXEquiv_symm_apply,
    ← Category.assoc, completeSeam_comp_dualXIso_eq_norm k H,
    Rep.hom_comp, Rep.hom_comp,
    Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply]
  have hD : ∀ z : Fin 1 → H,
      (Rep.Hom.hom ((Rep.diagonalHomEquiv k H 0 B).symm (fun j : Fin 0 → H => F j)))
        (MonoidAlgebra.single z a) = a • B.ρ (z 0) (F default) := by
    intro z
    rw [show MonoidAlgebra.single z a = a • MonoidAlgebra.single z (1 : k) by
          rw [MonoidAlgebra.smul_single', mul_one], map_smul,
      diagonalHomEquiv_symm_apply]
    have harg : (fun i : Fin 0 => (z i.castSucc)⁻¹ * z i.succ) = (default : Fin 0 → H) :=
      funext (fun i => i.elim0)
    rw [harg]
  rw [show (Rep.Hom.hom (Rep.standardComplex.xIso k H 0).hom) (MonoidAlgebra.single g a)
      = MonoidAlgebra.single g a from rfl, Rep.norm_apply, Representation.norm,
    LinearMap.coe_sum, Finset.sum_apply, map_sum]
  simp only [Representation.ofMulAction_single, hD]
  rw [← Finset.smul_sum]
  congr 1
  rw [Representation.norm, LinearMap.coe_sum, Finset.sum_apply]
  exact Equiv.sum_comp (Equiv.mulRight (g 0)) (fun t : H => B.ρ t (F default))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 8000 in
/-- **Norm-seam commutation square.**  At the seam `d (-1) 0`, the Mathlib norm
`tateComplex_d_neg_one = Rep.tateNorm B` matches `Hom_H(ε ≫ μ, B)`, where
`completeStandardComplex.d 0 (-1) = ε ≫ μ` is the norm seam
(`completeStandardComplex.d_zero_negOne`).  This is the single nontrivial
compatibility square of the assembly.
-- blueprint.tex foundations:tate-def (Def. 1.11) — norm seam commutation -/
lemma tateComplexStandardXIso_comm_seam [DecidableEq H] (B : Rep k H) :
    (tateComplexStandardXIso B (-1)).hom ≫
        (completeStandardHomComplex B).d (-1) 0 =
      (tateComplex B).d (-1) 0 ≫ (tateComplexStandardXIso B 0).hom := by
  -- Reduce the ℤ-graded component isos to their degree-0 pieces and the Tate norm.
  have hneg : (tateComplexStandardXIso B (-1)).hom = (dualHomChainsXIso B 0).symm.hom := rfl
  have hpos : (tateComplexStandardXIso B (0 : ℤ)).hom
      = (inhomogeneousCochainsStandardHomIso B).hom.f 0 := rfl
  rw [hneg, hpos, tateComplex_d_neg_one]
  -- Compare the two `H`-equivariant maps `X₀ ⟶ B` on a basis vector `single g a`.
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (MonoidAlgebra.lhom_ext' fun g =>
    LinearMap.ext_ring ?_))
  set v : B := (show (Fin 0 → H) →₀ B from x) default with hv
  trans ((1 : k) • (Representation.norm B.ρ) v)
  · -- LHS (negative bridge + seam)
    change (Rep.Hom.hom (completeSeam k H ≫
        (ModuleCat.Hom.hom (dualHomChainsXIso B 0).symm.hom) x)).toLinearMap
        (MonoidAlgebra.single g (1 : k)) = (1 : k) • B.ρ.norm v
    exact dualHomChainsXIso_symm_hom_seam_single B x g (1 : k)
  · -- RHS (positive bridge)
    symm
    change (Rep.Hom.hom ((inhomogeneousCochainsStandardHomIso B).hom.f 0
        (B.tateNorm x))).toLinearMap (MonoidAlgebra.single g (1 : k))
      = (1 : k) • B.ρ.norm v
    rw [inhomogeneousCochainsStandardHomIso_hom_f_zero_single]
    have htn : (B.tateNorm x) (default : Fin 0 → H) = B.ρ.norm v := by
      rw [Rep.tateNorm_eq]
      have hx : (show (Fin 0 → H) →₀ B from x) = Finsupp.single default v :=
        Finsupp.unique_single _
      simp only [ModuleCat.hom_ofHom]
      rw [show ((Finsupp.lsum k fun _ : Fin 0 → H => LinearMap.pi fun _ : Fin 0 → H => B.ρ.norm) x)
        = ((Finsupp.lsum k fun _ : Fin 0 → H => LinearMap.pi fun _ : Fin 0 → H => B.ρ.norm)
            (Finsupp.single default v)) from by rw [hx]]
      simp [Finsupp.lsum_single]
    rw [htn, Representation.self_norm_apply]

/-- **Full ℤ-graded Tate/complete-standard chain isomorphism.**  Mathlib's Tate
complex `tateComplex B` is isomorphic, as a `ℤ`-graded chain complex, to the
contravariant `Hom_H(-, B)` complex over the complete standard resolution,
stated in exactly the shape consumed by `CompleteResolution.homologyIsoOp`.

Assembled degreewise from `tateComplexStandardXIso` with commutation supplied by
`tateComplexStandardXIso_comm_nonneg`, `tateComplexStandardXIso_comm_neg`, and
the norm-seam square `tateComplexStandardXIso_comm_seam`.  Closes
`foundations-10-1-3-1-1-2-1`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — full assembly -/
@[implicit_reducible]
noncomputable def tateComplexStandardHomIso [DecidableEq H] (B : Rep k H) :
    tateComplex B ≅ completeStandardHomComplex B :=
  HomologicalComplex.Hom.isoOfComponents (tateComplexStandardXIso B)
    (fun i j hij => by
      rw [ComplexShape.up_Rel] at hij
      subst hij
      match i with
      | (n : ℕ) => exact tateComplexStandardXIso_comm_nonneg B n
      | Int.negSucc 0 => exact tateComplexStandardXIso_comm_seam B
      | Int.negSucc (n + 1) => exact tateComplexStandardXIso_comm_neg B n)

/-- The codomain of `tateComplexStandardHomIso` is (syntactically) a
`HomologicalComplex … (ComplexShape.up ℤ)`: it is a `HomologicalComplex.reshape`
literal over `ComplexShape.up ℤ`, so `homologyFunctor … (up ℤ)` applies to it
directly and the middle-pair cancellation `Iso.inv_hom_id` on
`(homologyFunctor … (up ℤ) n).mapIso (tateComplexStandardHomIso B)` succeeds
(the goal is type-correct under the `instances` transparency level).  This is the
normalisation demanded by the CRUX2-core discharge in `tateSh_hom_comp_iso`. -/
example [DecidableEq H] (B : Rep k H) (n : ℤ) :
    ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) n).mapIso
        (tateComplexStandardHomIso B)).inv ≫
      ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) n).mapIso
        (tateComplexStandardHomIso B)).hom = 𝟙 _ := by
  rw [Iso.inv_hom_id]

variable [DecidableEq H]

set_option backward.isDefEq.respectTransparency false in
/-- **Degreewise naturality square (non-negative degrees).**  The naturality of
`tateComplexStandardHomIso` in the coefficient `H`-module at degree `n : ℕ`.
Here both `tateComplex` and the Hom-complex over the complete standard resolution
are defeq to the positive (inhomogeneous-cochains / `standardComplex`) half, so
this is the degreewise coefficient-naturality of the positive bridge
`inhomogeneousCochainsStandardHomIso`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — nonneg naturality -/
lemma tateComplexStandardHomIso_naturality_f_ofNat {B C : Rep k H} (f : B ⟶ C) (n : ℕ) :
    ((tateComplexFunctor k H).map f).f (n : ℤ) ≫ (tateComplexStandardHomIso C).hom.f (n : ℤ) =
      (tateComplexStandardHomIso B).hom.f (n : ℤ) ≫
        ((NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k H)).map f)
              (ComplexShape.down ℤ).symm).app
            (HomologicalComplex.op (completeStandardResolution k H).complex)).f (n : ℤ) := by
  -- Both `tateComplex` and the Hom-complex are defeq to the positive
  -- (inhomogeneous-cochains / `standardComplex`) half at degree `n : ℕ`:
  -- `(tateComplexFunctor.map f).f n = cochainsMap (.id H) f .f n` (postcompose
  -- values by `f`), `(tateComplexStandardHomIso _).hom.f (n:ℤ) =`
  -- `(inhomogeneousCochainsStandardHomIso _).hom.f n`, and the RHS map component
  -- is postcomposition by `f`.
  refine ModuleCat.hom_ext (LinearMap.ext fun g => ?_)
  change ((inhomogeneousCochainsStandardHomIso C).hom.f n).hom (fun x => f.hom (g x))
      = ((inhomogeneousCochainsStandardHomIso B).hom.f n).hom g ≫ f
  rw [inhomogeneousCochainsStandardHomIso_hom_f, inhomogeneousCochainsStandardHomIso_hom_f,
    freeLiftLEquiv_symm_naturality', Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- **Degreewise naturality square (strictly-negative degrees).**  The naturality
of `tateComplexStandardHomIso` in the coefficient `H`-module at degree
`Int.negSucc n = -1-n`, where both complexes are defeq to the negative
(inhomogeneous-chains / `dualStandardComplex`) half; this is the degreewise
coefficient-naturality of the negative bridge `inhomogeneousChainsDualHomIso`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — negative naturality -/
lemma tateComplexStandardHomIso_naturality_f_negSucc {B C : Rep k H} (f : B ⟶ C) (n : ℕ) :
    ((tateComplexFunctor k H).map f).f (Int.negSucc n) ≫
        (tateComplexStandardHomIso C).hom.f (Int.negSucc n) =
      (tateComplexStandardHomIso B).hom.f (Int.negSucc n) ≫
        ((NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k H)).map f)
              (ComplexShape.down ℤ).symm).app
            (HomologicalComplex.op (completeStandardResolution k H).complex)).f
              (Int.negSucc n) := by
  -- At strictly-negative degree the isos reduce to the degreewise negative bridge
  -- `(dualHomChainsXIso _ n).symm`, `(tateComplexFunctor).map f` to `chainsMap (.id H) f`,
  -- and the Hom-complex map to postcomposition by `f`.
  have hB : (tateComplexStandardHomIso B).hom.f (Int.negSucc n)
      = (dualHomChainsXIso B n).symm.hom := rfl
  have hC : (tateComplexStandardHomIso C).hom.f (Int.negSucc n)
      = (dualHomChainsXIso C n).symm.hom := rfl
  have hf : ((tateComplexFunctor k H).map f).f (Int.negSucc n)
      = (groupHomology.chainsMap (MonoidHom.id H) f).f n := rfl
  rw [hB, hC, hf]
  -- Reduce to the degreewise coefficient-naturality of the negative bridge.
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  -- The right-hand `Hom`-complex map is postcomposition by `f`.
  change (dualHomChainsXEquiv C n).symm
        (((groupHomology.chainsMap (MonoidHom.id H) f).f n).hom x)
      = (dualHomChainsXEquiv B n).symm x ≫ f
  rw [dualHomChainsXEquiv_symm_apply, dualHomChainsXEquiv_symm_apply, Category.assoc]
  congr 1
  refine (Rep.diagonalHomEquiv k H n C).injective ?_
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [diagonalHomEquiv_comp_apply, LinearEquiv.apply_symm_apply]
  simp [groupHomology.chainsMap_id_f_hom_eq_mapRange]

/-- **Naturality of `tateComplexStandardHomIso` in the coefficient module.**
Packages the Tate/complete-standard chain isomorphism as natural in the
coefficient `H`-module `B`.  For `f : B ⟶ C` the square commutes at the level of
chain complexes; assembled degreewise from
`tateComplexStandardHomIso_naturality_f_ofNat` and
`tateComplexStandardHomIso_naturality_f_negSucc`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — coefficient naturality -/
theorem tateComplexStandardHomIso_naturality {B C : Rep k H} (f : B ⟶ C) :
    (tateComplexFunctor k H).map f ≫ (tateComplexStandardHomIso C).hom =
      (tateComplexStandardHomIso B).hom ≫
        (NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k H)).map f) _).app
          ((completeStandardResolution k H).complex.op) := by
  apply HomologicalComplex.hom_ext
  intro i
  refine (HomologicalComplex.comp_f _ _ i).trans
    (Eq.trans ?_ (HomologicalComplex.comp_f _ _ i).symm)
  match i with
  | (n : ℕ) => exact tateComplexStandardHomIso_naturality_f_ofNat f n
  | Int.negSucc n => exact tateComplexStandardHomIso_naturality_f_negSucc f n

/-! ### Degree-0 evaluation isomorphism `Hom_H(X₀, B) ≅ B`

The degree-0 slice of the standard Hom-complex is the evaluation `Hom_H(X₀, B)`,
where `X₀ = (completeStandardComplex k H).X 0 = (standardComplex k H).X 0 = k[H¹]`
(`completeStandardComplex.X_zero` / `X_ofNat`).  Via the finite-free Hom adjunction
`Rep.diagonalHomEquiv k H 0 B : (k[H^{0+1}] ⟶ B) ≃ₗ[k] (Fin 0 → H) → B` and the
unique-point evaluation `((Fin 0 → H) → B) ≃ₗ[k] B` (`Fin 0 → H` is a singleton),
this Hom-space is `k`-linearly `B`.  Compare `NakayamaMap.lean`'s `evalZC` /
`tateZeroEvalIso`; here we work directly at the level of the standard resolution
instead of the monoidal-closed unit iso. -/

/-- **Degree-0 evaluation equivalence (linear form).**  The `k`-module of
`H`-equivariant maps out of the degree-0 object `X₀ = (completeStandardComplex k H).X 0`
into `B` is `k`-linearly equivalent to `B`.  Assembled from the finite-free Hom
adjunction `Rep.diagonalHomEquiv k H 0 B` (`(k[H^{0+1}] ⟶ B) ≃ₗ (Fin 0 → H) → B`)
and the unique-point evaluation `LinearEquiv.funUnique` (`Fin 0 → H` is a singleton).
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-0 evaluation -/
noncomputable def standardHomEvalZeroEquiv (B : Rep k H) :
    ((completeStandardComplex k H).X 0 ⟶ B) ≃ₗ[k] B :=
  Rep.diagonalHomEquiv k H 0 B ≪≫ₗ LinearEquiv.funUnique (Fin 0 → H) k B

omit [DecidableEq H] [Fintype H] in
/-- The forward evaluation equivalence on a map `φ` is its value at the unique
point of `Fin 0 → H`, i.e. `Rep.diagonalHomEquiv k H 0 B φ default`. -/
lemma standardHomEvalZeroEquiv_apply (B : Rep k H)
    (φ : (completeStandardComplex k H).X 0 ⟶ B) :
    standardHomEvalZeroEquiv B φ = Rep.diagonalHomEquiv k H 0 B φ default := rfl

omit [DecidableEq H] [Fintype H] in
/-- The inverse evaluation equivalence on `b : B` is the finite-free adjunction
inverse applied to the constant function at `b`. -/
lemma standardHomEvalZeroEquiv_symm_apply (B : Rep k H) (b : B) :
    (standardHomEvalZeroEquiv B).symm b
      = (Rep.diagonalHomEquiv k H 0 B).symm (fun _ : Fin 0 → H => b) := by
  rfl

/-- **Degree-0 evaluation isomorphism** `Hom_H(X₀, B) ≅ B` as a `ModuleCat k`
isomorphism, where `X₀ = (completeStandardComplex k H).X 0`.  This is the
degree-0 base layer of the invariants-level presentation of the standard
Hom-complex; compare `NakayamaMap.lean`'s `tateZeroEvalIso`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — degree-0 evaluation iso -/
noncomputable def standardHomEvalZeroIso (B : Rep k H) :
    ((linearYoneda k (Rep k H)).obj B).obj
        (Opposite.op ((completeStandardComplex k H).X 0)) ≅ ModuleCat.of k B.V :=
  (standardHomEvalZeroEquiv B).toModuleIso

omit [DecidableEq H] [Fintype H] in
@[simp] lemma standardHomEvalZeroIso_hom_apply (B : Rep k H)
    (φ : (completeStandardComplex k H).X 0 ⟶ B) :
    (ModuleCat.Hom.hom (standardHomEvalZeroIso B).hom) φ
      = Rep.diagonalHomEquiv k H 0 B φ default := rfl

omit [DecidableEq H] [Fintype H] in
@[simp] lemma standardHomEvalZeroIso_inv_apply (B : Rep k H) (b : B) :
    (ModuleCat.Hom.hom (standardHomEvalZeroIso B).inv) b
      = (Rep.diagonalHomEquiv k H 0 B).symm (fun _ : Fin 0 → H => b) := rfl

/-- **Coefficient action of the complete-standard Hom complex.**  For a morphism
`f : B ⟶ C` of `H`-modules, the induced chain map
`Hom_H(X_•, B) ⟶ Hom_H(X_•, C)` between the contravariant Hom complexes over the
complete standard resolution.  This is exactly the map on the right-hand side of
`tateComplexStandardHomIso_naturality`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — coefficient action -/
noncomputable def completeStandardHomComplexMap {B C : Rep k H} (f : B ⟶ C) :
    completeStandardHomComplex B ⟶ completeStandardHomComplex C :=
  (NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k H)).map f) _).app
    ((completeStandardResolution k H).complex.op)

omit [DecidableEq H] in
lemma completeStandardHomComplexMap_comp {B C D : Rep k H} (f : B ⟶ C) (g : C ⟶ D) :
    completeStandardHomComplexMap (f ≫ g) =
      completeStandardHomComplexMap f ≫ completeStandardHomComplexMap g := by
  rw [completeStandardHomComplexMap, completeStandardHomComplexMap,
    completeStandardHomComplexMap, CategoryTheory.Functor.map_comp,
    NatTrans.mapHomologicalComplex_comp]
  rfl

omit [DecidableEq H] in
lemma completeStandardHomComplexMap_zero {B C : Rep k H} :
    completeStandardHomComplexMap (0 : B ⟶ C) = 0 := by
  rw [completeStandardHomComplexMap, CategoryTheory.Functor.map_zero]
  ext n : 2
  rfl

/-- **The complete-standard Hom short complex** attached to a short complex `S`
of `H`-modules: `Hom_H(X_•, S.X₁) → Hom_H(X_•, S.X₂) → Hom_H(X_•, S.X₃)`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12) — Hom-side short complex
noncomputable def completeStandardHomShortComplex (S : ShortComplex (Rep k H)) :
    ShortComplex (CochainComplex (ModuleCat k) ℤ) :=
  ShortComplex.mk (completeStandardHomComplexMap S.f) (completeStandardHomComplexMap S.g)
    (by rw [← completeStandardHomComplexMap_comp, S.zero, completeStandardHomComplexMap_zero])

-- PORT (PORT_STANDARD.md §3 rule 3 / §5, task port-profinitecohomology-l01-6-1-1): transparent
-- wrapper — `ShortComplex.mk` of the two known chain maps `completeStandardHomComplexMap S.f/g`.
attribute [implicit_reducible] completeStandardHomShortComplex

/-- The bridge isomorphisms assemble `S.map (tateComplexFunctor k H)` into the
Hom-side short complex `completeStandardHomShortComplex S`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12) — SES bridge iso
noncomputable def completeStandardHomShortComplexIso (S : ShortComplex (Rep k H)) :
    S.map (tateComplexFunctor k H) ≅ completeStandardHomShortComplex S :=
  ShortComplex.isoMk (tateComplexStandardHomIso S.X₁) (tateComplexStandardHomIso S.X₂)
    (tateComplexStandardHomIso S.X₃)
    (by exact (tateComplexStandardHomIso_naturality S.f).symm)
    (by exact (tateComplexStandardHomIso_naturality S.g).symm)

omit [DecidableEq H]  in
/-- **The Hom-side short complex of a short exact sequence is short exact.**
Transported from the Tate short exact sequence
`TateCohomology.map_tateComplexFunctor_shortExact` across the bridge iso. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12) — Hom-side SES exactness
lemma completeStandardHomShortComplex_shortExact {S : ShortComplex (Rep k H)}
    (hS : S.ShortExact) : (completeStandardHomShortComplex S).ShortExact :=
  open scoped Classical in
  ShortComplex.shortExact_of_iso (completeStandardHomShortComplexIso S)
    (TateCohomology.map_tateComplexFunctor_shortExact hS)

/-- **δ-naturality of the standard Tate/complete-standard Hom bridge.**  For a
short exact sequence `S : 0 → A → B → C → 0` of `H`-modules, the chain
isomorphism `tateComplexStandardHomIso` commutes with the homology connecting
map `δ`: the bridge assembles into a morphism of short exact sequences of
complexes, so `HomologicalComplex.HomologySequence.δ_naturality` gives

  `homologyMap (tateComplexStandardHomIso S.X₃).hom n ≫ δ_Hom n`
    `= δ_Tate n ≫ homologyMap (tateComplexStandardHomIso S.X₁).hom (n+1)`.

Consumed by `foundations-10-1-3-1-1-3-3`.
-- blueprint.tex foundations:tate-les (Thm. 1.12) — bridge δ-naturality -/
theorem tateComplexStandardHomIso_comp_δ {S : ShortComplex (Rep k H)} (hS : S.ShortExact)
    (n : ℤ) :
    HomologicalComplex.homologyMap (tateComplexStandardHomIso S.X₃).hom n ≫
        (completeStandardHomShortComplex_shortExact hS).δ n (n + 1) rfl =
      (TateCohomology.map_tateComplexFunctor_shortExact hS).δ n (n + 1) rfl ≫
        HomologicalComplex.homologyMap (tateComplexStandardHomIso S.X₁).hom (n + 1) := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (completeStandardHomShortComplexIso S).hom
    (TateCohomology.map_tateComplexFunctor_shortExact hS)
    (completeStandardHomShortComplex_shortExact hS) n (n + 1) rfl
  exact h.symm

/-- **Homology-level (split) naturality of the standard Tate/complete-standard
Hom bridge in the coefficient module.**  Applying `HomologicalComplex.homologyMap`
to the chain-level `tateComplexStandardHomIso_naturality` square and splitting the
two composites with `HomologicalComplex.homologyMap_comp`.

The split is discharged here, inside the bridge file, where the defeq between the
`ComplexShape.up ℤ` shape of `tateComplex` and the `(ComplexShape.down ℤ).symm`
shape of the Hom-complex is local (both `tateComplexStandardHomIso` isos type-check
against it); at the `tateCohomologyCoindIso_naturality` call site the same split
fails the `instances`-transparency type-correctness check.
-- blueprint.tex foundations:tate-def (Def. 1.11) — homology-level coefficient naturality -/
theorem tateComplexStandardHomIso_homologyMap_naturality {B C : Rep k H}
    (f : B ⟶ C) (n : ℤ) :
    HomologicalComplex.homologyMap ((tateComplexFunctor k H).map f) n
        ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso C).hom n
      = HomologicalComplex.homologyMap (tateComplexStandardHomIso B).hom n
        ≫ HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k H)).map f)
                (ComplexShape.down ℤ).symm).app
              ((completeStandardResolution k H).complex.op)) n := by
  have hL : HomologicalComplex.homologyMap ((tateComplexFunctor k H).map f) n
        ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso C).hom n
      = HomologicalComplex.homologyMap
          ((tateComplexFunctor k H).map f ≫ (tateComplexStandardHomIso C).hom) n :=
    (HomologicalComplex.homologyMap_comp _ _ n).symm
  have hR : HomologicalComplex.homologyMap (tateComplexStandardHomIso B).hom n
        ≫ HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k H)).map f)
                (ComplexShape.down ℤ).symm).app
              ((completeStandardResolution k H).complex.op)) n
      = HomologicalComplex.homologyMap
          ((tateComplexStandardHomIso B).hom ≫
            (NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k H)).map f)
                (ComplexShape.down ℤ).symm).app
              ((completeStandardResolution k H).complex.op)) n :=
    (HomologicalComplex.homologyMap_comp _ _ n).symm
  exact hL.trans ((congrArg (fun m => HomologicalComplex.homologyMap m n)
    (tateComplexStandardHomIso_naturality f)).trans hR.symm)

/-! ### Reshape-normalised coefficient naturality (up-ℤ form)

The Hom-complex functorial map produced by `tateComplexStandardHomIso_naturality`
is the *un-reshaped* `(NatTrans.mapHomologicalComplex …).app …`, typed over
`(ComplexShape.down ℤ).symm` and only *definitionally* equal to a morphism of the
reshaped (`ComplexShape.up ℤ`) complexes `completeStandardHomComplex`.  Consumers
that need to compose its `homologyMap` with the `homologyMap` of the
`tateComplexStandardHomIso` factors (which live over `ComplexShape.up ℤ`) get
stuck on this reshape seam: the two homology objects are defeq but not
syntactically equal, so `homologyMap_comp` / `Category.assoc` do not fire.

The fix is to route through the up-ℤ-typed functorial map
`completeStandardHomComplexMap` (defined above with codomain
`completeStandardHomComplex B ⟶ completeStandardHomComplex C` over
`ComplexShape.up ℤ`).  Its `homologyMap` is `rfl`-equal to that of the un-reshaped
map but lives syntactically over `ComplexShape.up ℤ`, so it composes cleanly with
the bridge factors. -/

omit [DecidableEq H] in
/-- The `homologyMap` of the up-ℤ-typed functorial map `completeStandardHomComplexMap`
(defined above with codomain `completeStandardHomComplex B ⟶ completeStandardHomComplex C`
over `ComplexShape.up ℤ`) equals the `homologyMap` of the un-reshaped
`(down ℤ).symm`-typed map appearing on the right-hand side of
`tateComplexStandardHomIso_naturality`.  The two morphisms are definitionally the
same term (only their ascribed `ComplexShape` differs), so the identity is `rfl`;
the point is that the LHS lives syntactically over `ComplexShape.up ℤ` and so
composes with the `tateComplexStandardHomIso` homology factors, while the RHS is
the form produced by the naturality lemma.
-- blueprint.tex foundations:tate-def (Def. 1.11) — reshape homology identity -/
lemma homologyMap_completeStandardHomComplexMap {B C : Rep k H} (f : B ⟶ C) (i : ℤ) :
    HomologicalComplex.homologyMap (completeStandardHomComplexMap f) i
      = HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k H)).map f)
              (ComplexShape.down ℤ).symm).app
            ((completeStandardResolution k H).complex.op)) i :=
  rfl

/-- **Up-ℤ homology-level coefficient naturality.**  The reshape-normalised form of
`tateComplexStandardHomIso_homologyMap_naturality`: the Hom-complex functorial
map is now the genuine `ComplexShape.up ℤ` morphism
`completeStandardHomComplexMap f`, so its `homologyMap` composes syntactically
with the `tateComplexStandardHomIso` homology factors.
-- blueprint.tex foundations:tate-def (Def. 1.11) — up-ℤ homology coeff naturality -/
theorem completeStandardHomComplexMap_homologyMap_naturality {B C : Rep k H}
    (f : B ⟶ C) (n : ℤ) :
    HomologicalComplex.homologyMap (tateComplex.map f) n
        ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso C).hom n
      = HomologicalComplex.homologyMap (tateComplexStandardHomIso B).hom n
        ≫ HomologicalComplex.homologyMap (completeStandardHomComplexMap f) n := by
  rw [homologyMap_completeStandardHomComplexMap]
  exact tateComplexStandardHomIso_homologyMap_naturality f n

/-- **Inverse-square homology naturality (the `key` lever).**  Conjugating
`completeStandardHomComplexMap_homologyMap_naturality` by the (invertible)
homology maps of `tateComplexStandardHomIso` gives the inverse-square identity
consumed by the csC coefficient-naturality assembly.  Since both the Hom-complex
map `completeStandardHomComplexMap f` and the `tateComplexStandardHomIso` factors
now live over `ComplexShape.up ℤ`, `homologyMap_comp` and `Category.assoc` fire
without reshape-seam obstructions.
-- blueprint.tex foundations:tate-def (Def. 1.11) — inverse-square homology naturality -/
theorem completeStandardHomComplexMap_homologyMap_naturality_inv {B C : Rep k H}
    (f : B ⟶ C) (n : ℤ) :
    HomologicalComplex.homologyMap (completeStandardHomComplexMap f) n
        ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n
      = HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv n
        ≫ HomologicalComplex.homologyMap (tateComplex.map f) n := by
  have hnat := completeStandardHomComplexMap_homologyMap_naturality f n
  -- The four mutually-inverse homology identities (all over `ComplexShape.up ℤ`).
  have hMih : HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv n
        ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso B).hom n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
      HomologicalComplex.homologyMap_id]
  have hNhi : HomologicalComplex.homologyMap (tateComplexStandardHomIso C).hom n
        ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
      HomologicalComplex.homologyMap_id]
  calc
    HomologicalComplex.homologyMap (completeStandardHomComplexMap f) n
          ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n
        = (HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv n
            ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso B).hom n)
          ≫ HomologicalComplex.homologyMap (completeStandardHomComplexMap f) n
          ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n := by
            rw [hMih, Category.id_comp]
      _ = HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv n
          ≫ (HomologicalComplex.homologyMap (tateComplexStandardHomIso B).hom n
              ≫ HomologicalComplex.homologyMap (completeStandardHomComplexMap f) n)
            ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n := by
            simp only [Category.assoc]
      _ = HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv n
          ≫ (HomologicalComplex.homologyMap (tateComplex.map f) n
              ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso C).hom n)
            ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n := by
            rw [← hnat]
      _ = HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv n
          ≫ HomologicalComplex.homologyMap (tateComplex.map f) n
          ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso C).hom n
            ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n := by
            simp only [Category.assoc]
      _ = HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv n
          ≫ HomologicalComplex.homologyMap (tateComplex.map f) n := by
            rw [hNhi, Category.comp_id]

end Assembly

end TateCohomology

-- Port note (task port-foundations-p15-payload, PORT_STANDARD.md §3 rules 2-3): transparency tag
-- for the transparent wrapper `completeStandardHomComplexMap` (the `NatTrans.mapHomologicalComplex`
-- image of `(linearYoneda k (Rep k H)).map f`, applied at the known complex
-- `(completeStandardResolution k H).complex.op`).  Written as a separate `attribute` command so the
-- declaration signature stays byte-identical (rule 5).  Verdict:
-- dashboard/definitions/TateCohomology.completeStandardHomComplexMap.json.
attribute [implicit_reducible] TateCohomology.completeStandardHomComplexMap
