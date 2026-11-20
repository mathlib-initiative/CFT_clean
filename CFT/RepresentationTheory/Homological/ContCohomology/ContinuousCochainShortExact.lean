/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ColimitBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteGroupCohomology

public import CFT.RepresentationTheory.Homological.ContCohomology.RepForgetExact

public import CFT.RepresentationTheory.Homological.ContCohomology.DiscreteContinuousMap

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInvariantsEv1

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

-- `preservesFiniteLimits_of_preservesKernels` (used only in the `I_preservesFiniteLimits`
-- proof body) is no longer re-exported transitively after Mathlib PR #43918 demoted the
-- `public import` of `LimitsOfProductsAndEqualizers` in `LeftExact.lean`; import it directly.
import Mathlib.CategoryTheory.Preadditive.LeftExact
-- The `PreservesFiniteLimits` instances for `HomologicalComplex.eval`
-- (`HomologicalComplexLimits`) and `Functor.mapHomologicalComplex`
-- (`HomologicalComplexAbelian`, which `public import`s the former) — needed in the
-- `forgottenContCochainFunctor_preservesFiniteLimits` proof body — lost transitive
-- public visibility after Mathlib PR #43918/#44512 demoted the `public import` of
-- `Limits.Shapes.FiniteLimits` in `HomologicalComplexLimits.lean`; import directly.
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Degreewise short-exactness of the forgotten continuous homogeneous cochains

For a **compact** topological group `H` (satisfied by every closed subgroup of a
profinite group) and a short exact sequence `X : ShortComplex (Rep k H)` of
`k`-linear `H`-representations whose terms are viewed as **discrete** `H`-modules
via `discreteModel`, this module proves that applying, in each cohomological
degree `n`, the composite

  `discreteModelFunctor ⋙ homogeneousCochainsFunctor k H ⋙ forgetCochainComplex k ⋙
    HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) n`

to `X` yields a `ShortComplex (ModuleCat k)` that is `ShortComplex.ShortExact`.
Concretely, for every `n` the sequence of underlying `k`-modules

  `0 → C^n_cont(H, discreteModel X.X₁) → C^n_cont(H, discreteModel X.X₂)
        → C^n_cont(H, discreteModel X.X₃) → 0`

is short exact.

This is the native, compactness-driven ingredient behind the continuous-cohomology
long exact sequence (blueprint `foundations:les`): the continuous-cochain functor
is *exact* on discrete modules over a compact group, so a short exact sequence of
discrete modules gives a degreewise short exact sequence of continuous homogeneous
cochain complexes; the homology (snake) sequence then yields the LES with
connecting `δ`.

## Main definitions / results

* `ContinuousCohomology.forgottenContCochainFunctor n` — the degree-`n`
  forgotten continuous-homogeneous-cochain functor `Rep k H ⥤ ModuleCat k`.
* `ContinuousCohomology.forgottenContCochain_shortExact` — for `X.ShortExact`
  and every `n`, `(X.map (forgottenContCochainFunctor n)).ShortExact`.

## Proof structure

`ShortComplex.ShortExact` splits into three independent obligations, discharged as
separate lemmas (and separate proof tasks):

* `forgottenContCochain_mono` — the left map is mono (injective on underlying
  modules): `X.f` is mono in `Rep k H` ⇒ injective on underlying modules, and
  continuous cochains act by post-composition, which preserves injectivity;
* `forgottenContCochain_exact` — exactness in the middle (`range = ker`), from
  exactness of `X` on underlying modules (`repForget_exact`) applied pointwise to
  continuous cochains;
* `forgottenContCochain_epi` — the right map is epi (surjective): the only
  non-formal point (blueprint `foundations:les` proof). Requires the SOURCE module
  to be discrete (`IsDiscrete X.X₂`); this is a genuine hypothesis, not a proof
  convenience — without it the invariants of the continuous cochains no longer
  recover the base and the statement is false (see the counterexample in the
  docstring of `forgottenContCochain_epi`). Given discreteness, the continuous-
  cochain map is surjective because `H^{n+1}` is COMPACT and the target DISCRETE,
  so any continuous cochain has finite range and clopen fibres; lift each of the
  finitely many values through the surjection `X.g` and glue locally-constantly,
  the identification `(Ind M)^H ≅ M` turning the invariant lift into a plain lift.

-- blueprint.tex foundations:les (long exact cohomology sequence; exactness of the
-- continuous-cochain functor on discrete modules over a compact group)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ContinuousCohomology TopRep

namespace ContinuousCohomology

universe u w

section Layers

variable (k : Type u) [CommRing k] [TopologicalSpace k]
  (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The degree-`i` layer `X ↦ resolutionX X i = C(H, C(H, …, C(H, X)))` of the continuous
standard resolution, as a functor `TopRep k H ⥤ TopRep k H`: on morphisms it is Mathlib's
`resolutionMap` along the identity of `H`. (Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2:
`port-source`'s functor `MultiInd.functor k H i` is the object-level `TopRep.resolutionX X i`
upstream; this packages it with its coefficient functoriality.)

`@[implicit_reducible]`: a transparent wrapper — `Functor.mk` of `resolutionX` on objects and
`resolutionMap (ContinuousMonoidHom.id H)` on morphisms, so consumers read
`(resolutionXFunctor k H i).map f` as `resolutionMap _ f i` without a transparency seam. -/
-- blueprint.tex foundations:les (the layers `C(H, …, C(H, -))` of the cochain complex)
@[implicit_reducible]
noncomputable def resolutionXFunctor (i : ℕ) : TopRep.{u} k H ⥤ TopRep.{u} k H where
  obj X := resolutionX X i
  map f := resolutionMap (ContinuousMonoidHom.id H) f i
  map_id X := resolutionMap_id X i
  map_comp f g := resolutionMap_comp (ContinuousMonoidHom.id H) (ContinuousMonoidHom.id H) f g i

/-- The homogeneous continuous cochains `X ↦ homogeneousCochains X` as a functor
`TopRep k H ⥤ CochainComplex (TopModuleCat k) ℕ`: on morphisms it is Mathlib's `cochainsMap`
along the identity of `H`. (Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: `port-source`'s
functor `homogeneousCochains k H` is object-level upstream, `TopRep.homogeneousCochains X`;
its coefficient functoriality is `cochainsMap (ContinuousMonoidHom.id H)`, as in the landed
`FiniteGroupCohomology.homogInhomogCochainIso_naturality`.)

`@[implicit_reducible]`: a transparent wrapper — `Functor.mk` of `homogeneousCochains` and
`cochainsMap (ContinuousMonoidHom.id H)`, with the functor laws Mathlib's `cochainsMap_id` /
`cochainsMap_comp`. -/
-- blueprint.tex foundations:les (the complex `C^•_cont(H, -)`, functorial in the coefficient)
@[implicit_reducible]
noncomputable def homogeneousCochainsFunctor :
    TopRep.{u} k H ⥤ CochainComplex (TopModuleCat.{u} k) ℕ where
  obj X := homogeneousCochains X
  map f := cochainsMap (ContinuousMonoidHom.id H) f
  map_id X := cochainsMap_id X
  map_comp f g := cochainsMap_comp (ContinuousMonoidHom.id H) (ContinuousMonoidHom.id H) f g

/-- Every layer functor `resolutionXFunctor k H i` (`= C(H, C(H, …, C(H, -)))`, reshaping
`port-source`'s `MultiInd.functor k H i`) is additive: `resolutionMap` is additive in the
coefficient (`ContinuousCohomology.resolutionMap_add`). -/
-- blueprint.tex foundations:les (the cochain functor is additive)
instance multiIndFunctor_additive (i : ℕ) : (resolutionXFunctor k H i).Additive where
  map_add {_ _ f g} := resolutionMap_add (ContinuousMonoidHom.id H) f g i

/-- The homogeneous-cochain functor is additive: `cochainsMap` is additive in the coefficient
(`ContinuousCohomology.cochainsMap_add`). -/
instance homogeneousCochainsFunctor_additive : (homogeneousCochainsFunctor k H).Additive where
  map_add {_ _ f g} := cochainsMap_add (ContinuousMonoidHom.id H) f g

end Layers

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]

/-- `TopModuleCat k` has a zero object (its initial object is also terminal). This
instance is needed to form the restriction functor appearing in
`homogeneousCochains`; Mathlib provides only the deriving lemma
`hasZeroObject_of_hasInitial_object`, not the instance. -/
noncomputable instance : Limits.HasZeroObject (TopModuleCat k) :=
  Limits.hasZeroObject_of_hasInitial_object

/-- The discrete-model functor preserves zero morphisms (its action on morphisms
is the underlying `k`-linear map, and the zero map is underlain by the zero linear
map). -/
instance discreteModelFunctor_preservesZeroMorphisms :
    (discreteModelFunctor (k := k) (H := H)).PreservesZeroMorphisms where
  map_zero M N := by
    ext a
    exact discreteModelFunctor_map_hom_apply (0 : M ⟶ N) a

/-- The homogeneous-cochain functor preserves zero morphisms (it is additive,
`homogeneousCochainsFunctor_additive`). -/
instance homogeneousCochains_preservesZeroMorphisms :
    (homogeneousCochainsFunctor k H).PreservesZeroMorphisms :=
  inferInstance

/-- The degree-`n` **forgotten continuous homogeneous cochain functor**
`Rep k H ⥤ ModuleCat k`: view a representation as a discrete `H`-module
(`discreteModelFunctor`), form its continuous homogeneous cochain complex
(`homogeneousCochainsFunctor k H`), forget the topology degreewise
(`forgetCochainComplex k`), and evaluate at degree `n`.

`@[implicit_reducible]`: a transparent wrapper — a composite of four functors. -/
-- blueprint.tex foundations:les (the complex `C^•_cont(H, -)` on discrete modules)
@[implicit_reducible]
noncomputable def forgottenContCochainFunctor (n : ℕ) : Rep k H ⥤ ModuleCat k :=
  discreteModelFunctor ⋙ homogeneousCochainsFunctor k H ⋙ forgetCochainComplex k ⋙
    HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) n

instance forgottenContCochainFunctor_preservesZeroMorphisms (n : ℕ) :
    (forgottenContCochainFunctor (k := k) (H := H) n).PreservesZeroMorphisms :=
  inferInstanceAs (discreteModelFunctor ⋙ homogeneousCochainsFunctor k H ⋙
    forgetCochainComplex k ⋙
      HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) n).PreservesZeroMorphisms

/-!
## Left-exactness of the continuous-cochain functor (kernel preservation)

The middle exactness of `forgottenContCochain_exact` is exactly the statement that
the forgotten continuous-cochain functor is *left exact* on the short exact
sequence `X`: it preserves the kernel of `X.g`. In an abelian (balanced) category,
for an exact short complex `X` with `X.f` a mono, `X.X₁` *is* the kernel of `X.g`
(`ShortComplex.Exact.fIsKernel`); a functor preserving that kernel therefore sends
`X` to a short complex which is exact in the middle
(`ShortComplex.Exact.map_of_mono_of_preservesKernel`).

We assemble `PreservesFiniteLimits (forgottenContCochainFunctor n)` from the
limit-preservation of each factor of the composite
`discreteModelFunctor ⋙ homogeneousCochainsFunctor k H ⋙ forgetCochainComplex k ⋙ eval n`.
The formal plumbing (evaluation of complexes, `mapHomologicalComplex`, the layers
`resolutionXFunctor k H i`, and the composite structure) is discharged here. It rests on
three genuinely topological base facts: the continuous-function functor
`coind₁Functor k H = C(H, -)`, the `H`-invariants functor, and the discrete-model functor
each preserve finite limits.

## Reshape (`tasks/sources/CONTCOHOM_TOPREP.md` §2)

At `port-source` this module was stated on `Action (TopModuleCat k) H` with the functors
`I k H`, `MultiInd.functor k H i`, `invariants k H` and the functor-level
`homogeneousCochains k H`. Mathlib #41144 upstreamed that API as `TopRep k H`,
`coind₁Functor k H`, the object-level `resolutionX X i`, `invariantsFunctor k H` and the
object-level `homogeneousCochains X`. The functor-level objects the statements need are
packaged here as `resolutionXFunctor k H i` and `homogeneousCochainsFunctor k H` (Mathlib's
`resolutionMap` / `cochainsMap` along the identity of `H`); limits in `TopRep k H` are
transported along the equivalence `toActionTopModFunc`.
-/

/-- The degree-reindexing `restrictionFunctor` for the shift `embeddingUp'Add 1 1`
preserves finite limits: degreewise it is (naturally isomorphic to) an evaluation
functor on the source complex, and evaluation preserves finite limits
(`TopModuleCat k` has finite limits). -/
-- blueprint.tex foundations:les (cochain reindexing is left exact)
instance restrictionFunctor_preservesFiniteLimits :
    PreservesFiniteLimits
      ((ComplexShape.embeddingUp'Add (1 : ℕ) 1).restrictionFunctor (TopModuleCat k)) := by
  constructor
  intro J _ _
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro i
  refine preservesLimitsOfShape_of_natIso
    (F := HomologicalComplex.eval (TopModuleCat k) (ComplexShape.up ℕ)
      ((ComplexShape.embeddingUp'Add (1 : ℕ) 1).f i))
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y f; rfl)).symm

/-- The postcomposition functor `C(H, -)` on `TopModuleCat k`: it sends a topological
`k`-module `M` to `C(H, M)` (compact-open topology) and a continuous linear map `phi` to
`ContinuousLinearMap.compLeftContinuous` (post-composition). This is `coind₁Functor k H`
followed by the forgetful functor, but presented directly on `TopModuleCat k` so that
its kernel-preservation can be established without the `H`-action layer (and without the
circular route through `I_preservesKernel`).

`@[implicit_reducible]`: a transparent wrapper — `Functor.mk` of `TopModuleCat.of k C(H, M)` and
`TopModuleCat.ofHom` of `ContinuousLinearMap.compLeftContinuous`, the functor laws being
pointwise `rfl`; consumers read `(contMapFunctor.map φ).hom f` as `φ ∘ f` without a seam. -/
-- blueprint.tex foundations:les (underlying continuous-function functor `C(H,-)`)
@[implicit_reducible]
noncomputable def contMapFunctor : TopModuleCat k ⥤ TopModuleCat k where
  obj M := .of k C(H, M)
  map {M N} phi := TopModuleCat.ofHom (ContinuousLinearMap.compLeftContinuous k H phi.hom)
  map_id M := by
    apply ConcreteCategory.ext
    apply ContinuousLinearMap.ext; intro f
    apply ContinuousMap.ext; intro h; rfl
  map_comp {M N P} phi psi := by
    apply ConcreteCategory.ext
    apply ContinuousLinearMap.ext; intro f
    apply ContinuousMap.ext; intro h; rfl

/-- `contMapFunctor` preserves zero morphisms: post-composition by the zero map is zero. -/
instance contMapFunctor_preservesZeroMorphisms :
    (contMapFunctor (k := k) (H := H)).PreservesZeroMorphisms where
  map_zero M N := by
    apply ConcreteCategory.ext
    apply ContinuousLinearMap.ext; intro f
    apply ContinuousMap.ext; intro h; rfl

/-- The forgetful functor `TopRep k H ⥤ TopModuleCat k`, through Mathlib's equivalence
`TopRep.TopRepEquivActionTop` with `Action (TopModuleCat k) H` followed by `Action.forget`.
(Reshaping aid, `tasks/sources/CONTCOHOM_TOPREP.md` §2: `port-source` used `Action.forget`
directly on its coefficient category `Action (TopModuleCat k) H`.) -/
abbrev topRepForget : TopRep.{w} k H ⥤ TopModuleCat.{w} k :=
  toActionTopModFunc ⋙ Action.forget (TopModuleCat k) H

/-- The natural isomorphism `coind₁Functor k H ⋙ forget ≅ forget ⋙ contMapFunctor`.
Both composites send `X` to `C(H, X.V)` and a morphism to post-composition, so the
components are identities. Presenting the composite the second way lets us reduce
kernel-preservation of `coind₁Functor k H ⋙ forget` to kernel-preservation of
`contMapFunctor` on `TopModuleCat k` via the forgetful functor (which creates limits).
(Reshaped: `I k H ⋙ Action.forget` at `port-source`.) -/
-- blueprint.tex foundations:les
noncomputable def IForgetIsoForgetContMap :
    coind₁Functor k H ⋙ topRepForget (k := k) (H := H) ≅
      topRepForget (k := k) (H := H) ⋙ contMapFunctor (k := k) (H := H) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y phi; rfl)

omit [DiscreteTopology k] in
/-- **The postcomposition functor `C(H,-)` preserves kernels on `TopModuleCat k`.** This
is the genuinely topological base fact. The kernel of `g` is the module kernel with the
subspace topology; its inclusion is a topological embedding, so post-composition
`C(H, ker g) → C(H, M)` is a topological embedding (`ContinuousMap.isInducing_postcomp`).
The lift of a competitor fork lands in the kernel pointwise, and its continuity into the
compact-open topology of `C(H, ker g)` follows from the inducing property
(`IsInducing.continuous_iff`), since post-composing it with the inclusion recovers the
(continuous) competitor map. -/
-- blueprint.tex foundations:les (the continuous-cochain layer preserves kernels)
-- Length (≈60 lines): necessary — the lift into `C(H, ker g)` must be built by hand (pointwise
-- corestriction, continuity through `ContinuousMap.isInducing_postcomp`) and `fac`/`uniq` are
-- pointwise. Extracted: the concrete kernel limit is Mathlib's `TopModuleCat.isLimitKer` (the
-- `port-source` proof rebuilt it inline, ≈25 lines). No construction at fault; direct, not
-- circular. What is left is Mathlib material (`C(H, -)` preserves kernels in `TopModuleCat`).
theorem contMapFunctor_preservesKernel {M N : TopModuleCat k} (g : M ⟶ N) :
    PreservesLimit (parallelPair g 0) (contMapFunctor (k := k) (H := H)) := by
  -- Mathlib's concrete kernel of `g` in `TopModuleCat k`: the module kernel with subspace
  -- topology (`TopModuleCat.isLimitKer`).
  set Ksub : Submodule k M := g.hom.ker with hKsub
  have w : TopModuleCat.kerι g ≫ g = 0 := TopModuleCat.kerι_comp g
  have hc : IsLimit (KernelFork.ofι (TopModuleCat.kerι g) w) := TopModuleCat.isLimitKer g
  -- Transport the limit through `contMapFunctor`.
  refine preservesLimit_of_preserves_limit_cone hc ?_
  refine (isLimitMapConeForkEquiv' (contMapFunctor (k := k) (H := H)) w).symm ?_
  -- the kernel inclusion as a continuous map, and post-composition is inducing / injective
  let ιc : C(↥Ksub, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hind : Topology.IsInducing
      (ContinuousMap.comp ιc : C(H, ↥Ksub) → C(H, M)) :=
    ContinuousMap.isInducing_postcomp ιc Topology.IsInducing.subtypeVal
  refine KernelFork.IsLimit.ofι _ _ ?_ ?_ ?_
  · -- lift: corestrict a competitor cochain into the kernel.
    intro W' g' hg'
    -- present the competitor map with its (defeq) `C(H, M)`-valued type
    let g'c : W' →L[k] C(H, M) := g'.hom
    let gcm : C(H, M) →L[k] C(H, N) := ((contMapFunctor (k := k) (H := H)).map g).hom
    have hcomp : gcm.comp g'c = 0 := congrArg TopModuleCat.Hom.hom hg'
    have hmem : ∀ (p : W') (h : H), (g'c p) h ∈ Ksub := by
      intro p h
      have h1 : gcm (g'c p) = 0 := by
        rw [← ContinuousLinearMap.comp_apply, hcomp]; rfl
      have h2 := DFunLike.congr_fun h1 h
      rw [hKsub, LinearMap.mem_ker]
      exact h2
    let L : W' →ₗ[k] C(H, ↥Ksub) :=
      { toFun := fun p => ⟨fun h => ⟨(g'c p) h, hmem p h⟩,
          Continuous.subtype_mk (g'c p).continuous _⟩
        map_add' := by
          intro p q; apply ContinuousMap.ext; intro h; apply Subtype.ext
          simp [map_add]
        map_smul' := by
          intro c p; apply ContinuousMap.ext; intro h; apply Subtype.ext
          simp [map_smul] }
    have hpost : (ContinuousMap.comp ιc) ∘ (L : W' → C(H, ↥Ksub)) = fun p => (g'c p) := by
      funext p; apply ContinuousMap.ext; intro h; rfl
    have hcont : Continuous (L : W' → C(H, ↥Ksub)) := by
      rw [hind.continuous_iff, hpost]
      exact g'c.continuous
    exact TopModuleCat.ofHom { toLinearMap := L, cont := hcont }
  · -- fac: post-composing the lift with `C(H, inclusion)` recovers the competitor map.
    intro W' g' hg'
    apply ConcreteCategory.ext
    apply ContinuousLinearMap.ext; intro p
    apply ContinuousMap.ext; intro h; rfl
  · -- uniq: post-composition with `C(H, inclusion)` recovers the competitor map on both sides.
    intro W' g' hg' m hm
    apply ConcreteCategory.ext
    apply ContinuousLinearMap.ext; intro p
    apply ContinuousMap.ext; intro h
    apply Subtype.ext
    have e1 : ((m ≫ (contMapFunctor (k := k) (H := H)).map (TopModuleCat.kerι g)).hom p : C(H, M))
        = (g'.hom p : C(H, M)) :=
      DFunLike.congr_fun (congrArg TopModuleCat.Hom.hom hm) p
    exact congrFun (congrArg (fun φ : C(H, M) => (φ : H → M)) e1) h

omit [DiscreteTopology k] in
/-- **The underlying-object continuous-function functor preserves kernels.** After
forgetting the `H`-action, the functor `coind₁Functor k H ⋙ forget = C(H, -)` on
`TopModuleCat k` sends the kernel of `f` to the kernel of `C(H, f)`. This reduces, via the
natural isomorphism `IForgetIsoForgetContMap` and the fact that the forgetful functor
preserves limits, to `contMapFunctor_preservesKernel`. -/
-- blueprint.tex foundations:les (the continuous-cochain layer preserves kernels)
theorem I_forget_preservesKernel {X Y : TopRep.{u} k H} (f : X ⟶ Y) :
    PreservesLimit (parallelPair f 0)
      (coind₁Functor k H ⋙ topRepForget (k := k) (H := H)) := by
  have hcore : PreservesLimit
      (parallelPair ((topRepForget (k := k) (H := H)).map f) 0)
      (contMapFunctor (k := k) (H := H)) := contMapFunctor_preservesKernel _
  let e : parallelPair ((topRepForget (k := k) (H := H)).map f) 0 ≅
      parallelPair f 0 ⋙ topRepForget (k := k) (H := H) :=
    parallelPair.ext (Iso.refl _) (Iso.refl _)
  have hJ : PreservesLimit (parallelPair f 0 ⋙ topRepForget (k := k) (H := H))
      (contMapFunctor (k := k) (H := H)) :=
    preservesLimit_of_iso_diagram _ e
  exact preservesLimit_of_natIso _ (IForgetIsoForgetContMap (k := k) (H := H)).symm

omit [DiscreteTopology k] in
/-- `coind₁Functor k H` preserves the kernel of any morphism. Limits in `TopRep k H` are
reflected along the equivalence `toActionTopModFunc` and, in `Action (TopModuleCat k) H`,
from the underlying `TopModuleCat k` (`Action.preservesLimit_of_preserves`), so this follows
from `I_forget_preservesKernel`. (Reshaped: `I k H` at `port-source`.) -/
-- blueprint.tex foundations:les
theorem I_preservesKernel {X Y : TopRep.{u} k H} (f : X ⟶ Y) :
    PreservesLimit (parallelPair f 0) (coind₁Functor k H) := by
  have : PreservesLimit (parallelPair f 0) (coind₁Functor k H ⋙ toActionTopModFunc) :=
    Action.preservesLimit_of_preserves _ _ (I_forget_preservesKernel f)
  exact preservesLimit_of_reflects_of_preserves _ toActionTopModFunc

/-- `TopRep k H` has all limits, transported along the equivalence `toActionTopModFunc` with
`Action (TopModuleCat k) H`. -/
instance : HasLimits (TopRep.{u} k H) :=
  Adjunction.has_limits_of_equivalence toActionTopModFunc

/-- `TopRep k H` has all colimits, transported along the equivalence `toActionTopModFunc` with
`Action (TopModuleCat k) H`. -/
instance : HasColimits (TopRep.{u} k H) :=
  Adjunction.has_colimits_of_equivalence toActionTopModFunc

/-- `TopRep k H` has binary biproducts: it is preadditive and has
binary products. (Reshaped: `Action (TopModuleCat k) H` at `port-source`.) -/
noncomputable instance : HasBinaryBiproducts (TopRep.{u} k H) :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-- `TopRep k H` has a zero object: it has an initial object in a preadditive category.
(Reshaped: `Action (TopModuleCat k) H` at `port-source`.) -/
noncomputable instance : HasZeroObject (TopRep.{u} k H) :=
  Limits.hasZeroObject_of_hasInitial_object

instance I_preservesFiniteLimits :
    PreservesFiniteLimits (coind₁Functor k H : TopRep.{u} k H ⥤ TopRep.{u} k H) := by
  have hker : ∀ {X Y : TopRep.{u} k H} (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0) (coind₁Functor k H) := fun {X Y} f => I_preservesKernel f
  apply Functor.preservesFiniteLimits_of_preservesKernels

/-- The trivial-action functor `TopModuleCat k ⥤ TopRep k H`, sending a topological module to
itself equipped with the trivial `H`-action. It is left adjoint to `invariantsFunctor k H`
(`invariantsAdjunction`). (Reshaped: codomain `Action (TopModuleCat k) H` at `port-source`.)

`@[implicit_reducible]`: a transparent wrapper — `Functor.mk` of `TopRep.of` of
`ContRepresentation.trivial` and of the identity-carrier `TopRep.ofHom`. -/
-- blueprint.tex foundations:les (trivial-action functor, left adjoint to invariants)
@[implicit_reducible]
def trivialActionFunctor : TopModuleCat.{u} k ⥤ TopRep.{u} k H where
  obj M := TopRep.of (ContRepresentation.trivial k H M)
  map f := TopRep.ofHom ⟨f.hom, fun _ => rfl⟩

/-- **`invariantsFunctor k H` is right adjoint to the trivial-action functor.** An
equivariant continuous-linear map out of a trivially-acted module `X` into `Y` is
exactly a continuous-linear map from `X` into the invariant submodule `Yᴴ`: the
unit lands in the invariants because the source has trivial action, and the counit
is the inclusion of the invariant submodule. -/
-- blueprint.tex foundations:les (invariants is a right adjoint, hence left exact)
noncomputable def invariantsAdjunction :
    trivialActionFunctor (k := k) (H := H) ⊣ invariantsFunctor k H :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun φ => TopModuleCat.ofHom
            (φ.hom.toContinuousLinearMap.codRestrict Y.ρ.invariants
              (fun x g => (TopRep.hom_comm_apply φ g x).symm))
          invFun := fun ψ => TopRep.ofHom
            ⟨(Submodule.subtypeL _).comp ψ.hom, fun g => by
              ext x
              exact ((ψ.hom x).property g).symm⟩
          left_inv := fun φ => rfl
          right_inv := fun ψ => rfl } }

/-- **The `H`-invariants functor preserves finite limits.** `invariantsFunctor k H` is a
left-exact submodule functor `A ↦ A^H`; it preserves kernels and finite products.
This holds because `invariantsFunctor k H` is a right adjoint (`invariantsAdjunction`),
and right adjoints preserve all limits. -/
-- blueprint.tex foundations:les (taking `H`-invariants is left exact)
noncomputable instance invariants_isRightAdjoint :
    (invariantsFunctor k H : TopRep.{u} k H ⥤ TopModuleCat.{u} k).IsRightAdjoint :=
  invariantsAdjunction.isRightAdjoint

instance invariants_preservesFiniteLimits :
    PreservesFiniteLimits (invariantsFunctor k H : TopRep.{u} k H ⥤ TopModuleCat.{u} k) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- **The discrete-model functor preserves finite limits.** A finite limit
(kernel/product) of discrete models is again discrete (a subspace/product of
discrete spaces is discrete), so `discreteModelFunctor` preserves finite limits. -/
-- blueprint.tex foundations:les (viewing a representation as a discrete module is left exact)
-- Length (≈55 lines): necessary — the limit is computed in `ModuleCat k` and re-topologised
-- (`TopModuleCat.isLimit`), and the discreteness of the induced topology on a finite limit of
-- discrete spaces is proved inline (embedding into the finite product). A general lemma
-- ("a finite limit of discrete spaces in `TopModuleCat` is discrete") would be the extraction,
-- but it has no second consumer in the tree. Two reductions (along `toActionTopModFunc`, then
-- `Action.preservesLimitsOfShape_of_preserves`) are forced by `TopRep` having no direct
-- limit-creation API upstream. Direct, not circular; no construction at fault.
instance discreteModelFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (discreteModelFunctor : Rep.{w} k H ⥤ TopRep.{w} k H) := by
  refine ⟨fun J _ _ => ?_⟩
  have : PreservesLimitsOfShape J
      ((discreteModelFunctor : Rep.{w} k H ⥤ TopRep.{w} k H) ⋙ toActionTopModFunc) := by
    apply Action.preservesLimitsOfShape_of_preserves
    refine ⟨fun {K} => ?_⟩
    refine preservesLimit_of_preserves_limit_cone (limit.isLimit K) ?_
    set c := limit.cone K with hcdef
    set F := (discreteModelFunctor : Rep.{w} k H ⥤ TopRep.{w} k H) ⋙
      topRepForget (k := k) (H := H) with hFdef
    -- The composite `F ⋙ forget₂` is definitionally the underlying-module functor
    -- `forget₂ (Rep k H) (ModuleCat k)`, which preserves finite limits; so the cone
    -- obtained by forgetting the topology is a limit in `ModuleCat k`.
    have hlim : IsLimit ((forget₂ (TopModuleCat k) (ModuleCat k)).mapCone (F.mapCone c)) :=
      isLimitOfPreserves (forget₂ (Rep k H) (ModuleCat k)) (limit.isLimit K)
    -- The induced topology on the limit is discrete (finite limit of discrete models):
    -- the canonical map into the finite product of the (discrete) diagram objects is an
    -- embedding (jointly injective, and the topology is by definition the initial one),
    -- and a finite product of discrete spaces is discrete.
    have hdisc : DiscreteTopology (TopModuleCat.ofCone
        ((forget₂ (TopModuleCat k) (ModuleCat k)).mapCone (F.mapCone c))).pt := by
      set d := (forget₂ (TopModuleCat k) (ModuleCat k)).mapCone (F.mapCone c) with hd
      have hfac : ∀ j, DiscreteTopology ((K ⋙ F).obj j : Type _) := fun j => ⟨rfl⟩
      let p : ((TopModuleCat.ofCone d).pt : Type _) → ((j : J) → ((K ⋙ F).obj j : Type _)) :=
        fun x j => d.π.app j x
      have hinj : Function.Injective p :=
        Concrete.to_product_injective_of_isLimit _ hlim
      have hind : Topology.IsInducing p := by
        rw [Topology.isInducing_iff]
        simp only [p, Pi.topologicalSpace, induced_iInf, induced_compose, Function.comp_def]
        rfl
      exact (Topology.IsEmbedding.mk hind hinj).discreteTopology
    have : DiscreteTopology ((F.mapCone c).pt : Type _) := ⟨rfl⟩
    refine (TopModuleCat.isLimit hlim).ofIsoLimit (Limits.Cone.ext ?_ ?_)
    · -- both cone points carry the same underlying module; the induced topology is
      -- discrete (`hdisc`) and so is the discrete-model topology, so the identity is
      -- a homeomorphism.
      exact TopModuleCat.ofIso
        ({ toFun := fun x => x
           invFun := fun x => x
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           continuous_toFun := continuous_of_discreteTopology
           continuous_invFun := continuous_of_discreteTopology } :
          ((TopModuleCat.ofCone
              ((forget₂ (TopModuleCat k) (ModuleCat k)).mapCone (F.mapCone c))).pt : Type _) ≃L[k]
            ((F.mapCone c).pt : Type _))
    · intro j
      apply ConcreteCategory.ext
      refine ContinuousLinearMap.ext fun x => ?_
      rfl
  have h2 : ReflectsLimitsOfShape J (toActionTopModFunc (k := k) (G := H)) := inferInstance
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (toActionTopModFunc (k := k) (G := H))

/-- The successor layer is the previous layer followed by `coind₁Functor k H`: both send `X` to
`C(H, resolutionX X i)`, and `resolutionMap` in degree `i + 1` is post-composition with the
degree-`i` map (`resolutionMap_succ`), so the components are identities. -/
noncomputable def resolutionXFunctorSuccIso (i : ℕ) :
    resolutionXFunctor k H (i + 1) ≅ resolutionXFunctor k H i ⋙ coind₁Functor k H :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y f; rfl)

/-- Every layer functor `resolutionXFunctor k H i` (`= C(H, C(H, …, C(H, -)))`) preserves
finite limits, by induction on `i` from `I_preservesFiniteLimits` and the identity functor.
(Reshaped: `MultiInd.functor k H i` at `port-source`.) -/
-- blueprint.tex foundations:les (each cochain layer is left exact)
instance multiIndFunctor_preservesFiniteLimits :
    ∀ i, PreservesFiniteLimits (resolutionXFunctor k H i)
  | 0 => preservesFiniteLimits_of_natIso (F := 𝟭 (TopRep.{u} k H))
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y f; rfl))
  | (n + 1) =>
      have := multiIndFunctor_preservesFiniteLimits n
      preservesFiniteLimits_of_natIso (resolutionXFunctorSuccIso n).symm

/-- The homogeneous-cochain functor preserves finite limits. We argue degreewise via
`preservesLimitsOfShape_of_eval`: in cohomological degree `i` the functor
`homogeneousCochainsFunctor k H ⋙ eval i` is (naturally isomorphic, with identity
components, to) the composite `resolutionXFunctor k H (i + 1) ⋙ invariantsFunctor k H`
(the homogeneous cochains are the invariants of the shifted resolution); both factors
preserve finite limits (`multiIndFunctor_preservesFiniteLimits`,
`invariants_preservesFiniteLimits`). -/
-- blueprint.tex foundations:les (the continuous-cochain complex functor is left exact)
instance homogeneousCochains_preservesFiniteLimits :
    PreservesFiniteLimits (homogeneousCochainsFunctor k H) := by
  constructor
  intro J _ _
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro i
  exact preservesLimitsOfShape_of_natIso
    (F := resolutionXFunctor k H (i + 1) ⋙ invariantsFunctor k H)
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y f; rfl))

/-- The degree-`n` forgotten continuous-cochain functor preserves finite limits:
it is the composite of `discreteModelFunctor`, `homogeneousCochains k H`,
`forgetCochainComplex k`, and the degree-`n` evaluation, each preserving finite
limits. This is the left-exactness that drives middle exactness of
`forgottenContCochain_exact`. -/
-- blueprint.tex foundations:les (the forgotten continuous-cochain functor is left exact)
instance forgottenContCochainFunctor_preservesFiniteLimits (n : ℕ) :
    PreservesFiniteLimits (forgottenContCochainFunctor (k := k) (H := H) n) := by
  constructor
  intro J _ _
  unfold forgottenContCochainFunctor
  infer_instance

omit [DiscreteTopology k] [CompactSpace H] in
/-- **Post-composition preserves injectivity.** The continuous-induction functor
`coind₁Functor k H = C(H, -)` acts on a morphism `ψ` by post-composing the underlying
continuous-linear map `ψ.hom`; if that map is injective as a function, so is
the induced map `C(H, M) → C(H, N)` (two continuous maps agreeing after
post-composition by an injection agree pointwise). -/
-- blueprint.tex foundations:les
theorem injective_I_map {M N : TopRep.{u} k H} (ψ : M ⟶ N)
    (hψ : Function.Injective ⇑ψ.hom) :
    Function.Injective ⇑((coind₁Functor k H).map ψ).hom := by
  intro f g hfg
  apply ContinuousMap.ext
  intro x
  exact hψ (ContinuousMap.congr_fun hfg x)

omit [DiscreteTopology k] [CompactSpace H] in
/-- **The iterated continuous-induction functor preserves injectivity.**
`resolutionMap (ContinuousMonoidHom.id H) ψ i` is post-composition with `ψ` in each of the `i`
layers `C(H, C(H, …, C(H, -)))`, so injectivity of the underlying map is preserved at every
degree, by induction on `i`. (Reshaped: `(MultiInd.functor k H i).map ψ` at `port-source`.) -/
-- blueprint.tex foundations:les
theorem injective_multiIndFunctor_map (i : ℕ) {M N : TopRep.{u} k H}
    (ψ : M ⟶ N) (hψ : Function.Injective ⇑ψ.hom) :
    Function.Injective ⇑(resolutionMap (ContinuousMonoidHom.id H) ψ i).hom := by
  induction i with
  | zero => rwa [resolutionMap_zero (ContinuousMonoidHom.id H) ψ]
  | succ i ih =>
    rw [resolutionMap_succ (ContinuousMonoidHom.id H) ψ i, hom_ofHom]
    intro f g hfg
    apply ContinuousMap.ext
    intro x
    have h := ContinuousMap.congr_fun hfg x
    rw [ContRepresentation.coind₁ResMap_apply, ContRepresentation.coind₁ResMap_apply] at h
    exact ih h

omit [DiscreteTopology k] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] in
/-- **The `H`-invariants functor preserves injectivity.** `invariantsFunctor k H` sends a
morphism to the restriction of its underlying map to the invariant submodules;
the restriction of an injective map is injective. -/
-- blueprint.tex foundations:les
theorem injective_invariants_map {M N : TopRep.{u} k H} (g : M ⟶ N)
    (hg : Function.Injective ⇑g.hom) :
    Function.Injective ⇑((invariantsFunctor k H).map g).hom := by
  intro x y hxy
  exact Subtype.ext (hg (congr_arg Subtype.val hxy))

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] in
/-- **The discrete-model functor preserves injectivity.** On underlying modules
`discreteModelFunctor.map φ` is the very same `k`-linear map `φ.hom` (made
continuous for the discrete topology), so injectivity is unchanged. -/
-- blueprint.tex foundations:les
theorem injective_discreteModelFunctor_map {A B : Rep.{u} k H} (φ : A ⟶ B)
    (hφ : Function.Injective ⇑φ.hom) :
    Function.Injective ⇑(discreteModelFunctor.map φ).hom := fun a b hab => by
  rw [discreteModelFunctor_map_hom_apply, discreteModelFunctor_map_hom_apply] at hab
  exact hφ hab

omit [DiscreteTopology k] in
/-- **Forgetting the topology preserves injectivity.** `forgetTopModuleCat k` is
the forgetful functor `TopModuleCat k ⥤ ModuleCat k`; it leaves the underlying
function unchanged. -/
-- blueprint.tex foundations:les
theorem injective_forgetTopModuleCat_map {M N : TopModuleCat k} (ψ : M ⟶ N)
    (hψ : Function.Injective ⇑ψ.hom) :
    Function.Injective ⇑((forgetTopModuleCat k).map ψ) := hψ

omit [DiscreteTopology k] in
/-- **Forgetting the topology preserves surjectivity.** `forgetTopModuleCat k` leaves
the underlying function unchanged, so surjectivity is preserved. -/
-- blueprint.tex foundations:les
theorem surjective_forgetTopModuleCat_map {M N : TopModuleCat k} (ψ : M ⟶ N)
    (hψ : Function.Surjective ⇑ψ.hom) :
    Function.Surjective ⇑((forgetTopModuleCat k).map ψ) := hψ

omit [CompactSpace H] in
/-- **Left map is mono.** The `X.f`-induced continuous-cochain map is injective
because `X.f` is mono in `Rep k H` (hence injective on underlying modules) and
continuous cochains act by post-composition. -/
-- blueprint.tex foundations:les
theorem forgottenContCochain_mono (X : ShortComplex (Rep.{u} k H))
    (hX : X.ShortExact) (n : ℕ) :
    Mono (X.map (forgottenContCochainFunctor n)).f := by
  have hφ : Function.Injective ⇑X.f.hom := (Rep.mono_iff_injective X.f).1 hX.mono_f
  have key : Function.Injective ⇑((forgottenContCochainFunctor n).map X.f) :=
    injective_forgetTopModuleCat_map _
      (injective_invariants_map _
        (injective_multiIndFunctor_map (n + 1) _
          (injective_discreteModelFunctor_map X.f hφ)))
  exact ConcreteCategory.mono_of_injective _ key

/-- **Exactness in the middle.** `range = ker` for the forgotten continuous
cochains, from exactness of `X` on underlying modules applied pointwise. -/
-- blueprint.tex foundations:les
theorem forgottenContCochain_exact (X : ShortComplex (Rep.{u} k H))
    (hX : X.ShortExact) (n : ℕ) :
    (X.map (forgottenContCochainFunctor n)).Exact := by
  -- `X.f` is a mono in `Rep k H`, so `X.X₁` is the kernel of `X.g`
  -- (`ShortComplex.Exact.fIsKernel`); the forgotten continuous-cochain functor
  -- preserves that kernel (left-exactness), hence sends `X` to a short complex
  -- exact in the middle (`map_of_mono_of_preservesKernel`).
  have := hX.mono_f
  refine hX.exact.map_of_mono_of_preservesKernel _ inferInstance ?_
  exact ((forgottenContCochainFunctor_preservesFiniteLimits
      (k := k) (H := H) n).preservesFiniteLimits WalkingParallelPair).preservesLimit

/-- **Right map is epi (surjective).** The continuous-cochain map
`C^n_cont(H, discreteModel X.X₂) → C^n_cont(H, discreteModel X.X₃)` is surjective.

The blueprint (`foundations:les`) proves this via the *induced-module* description
`C^n_cont(H, A) = Map(H^{n+1}, A)^H`, using that the invariants of an induced module
recover its base, `(Ind M)^H ≅ M`, so the cochain functor is identified with the
*exact* functor `A ↦ Map(H^n, A)` and surjectivity is the locally-constant lift of a
compact-domain / discrete-target continuous map.

**Discreteness hypothesis `hX₂ : IsDiscrete X.X₂` is mathematically required and is
not a proof convenience.** The identification `(Ind M)^H ≅ M` (equivalently: the map
restricted to invariants is surjective) fails for a non-smooth module. Concretely, an
`H`-invariant continuous cochain is forced to be the orbit map `x ↦ ρ(x)·(value at 1)`
of its value at `1`, so an invariant lift of a target cochain exists iff the target's
base value lifts to a vector of `X.X₂` with *open stabiliser*; if `X.X₂` is not
discrete such a smooth lift can fail to exist. (Counterexample: `H = ∏_ℕ 𝔽₂`,
`k = 𝔽₂`, `C = 𝔽₂` trivial, `B = 𝔽₂²` with `ρ(g) = [[1, φ(g)],[0,1]]` for a
*discontinuous* homomorphism `φ : H → 𝔽₂`, `p (x,y) = y`; the class `1 ∈ C` is
smooth but every preimage `(x,1)` has stabiliser `ker φ`, which is not open, so
`p : B^{sm} → C^{sm}` is not surjective and `forgottenContCochain_epi` fails at
`n = 0`.) With `IsDiscrete X.X₂`, every vector of every `resolutionX` layer of
`discreteModel X.X₂` is smooth (`isDiscrete_contInd` iterated), the invariants recover
the full base, and the compactness-driven locally-constant lift finishes the proof. -/
-- blueprint.tex foundations:les (the sole non-formal point of the exactness proof;
-- discreteness of the source module is required — see counterexample above)
theorem forgottenContCochain_epi (X : ShortComplex (Rep.{u} k H))
    (hX : X.ShortExact) (hX₂ : IsDiscrete X.X₂) (n : ℕ) :
    Epi (X.map (forgottenContCochainFunctor n)).g := by
  -- `X.g` is epi in `Rep k H`, hence surjective on underlying modules; the
  -- discrete-model functor leaves the underlying map unchanged.
  have hg : Function.Surjective ⇑X.g.hom := (Rep.epi_iff_surjective X.g).1 hX.epi_g
  have hχsurj : Function.Surjective ⇑(discreteModelFunctor.map X.g).hom := fun y => by
    obtain ⟨x, hx⟩ := hg y
    exact ⟨x, (discreteModelFunctor_map_hom_apply X.g x).trans hx⟩
  -- `discreteModel X.X₂` is all-smooth because `X.X₂` is a discrete `H`-module.
  have : DiscreteTopology (discreteModelFunctor.obj X.X₂).V := discreteModel_discreteTopology X.X₂
  have : DiscreteTopology (discreteModelFunctor.obj X.X₃).V := discreteModel_discreteTopology X.X₃
  have hsm2 : AllSmooth (discreteModelFunctor.obj X.X₂) :=
    (allSmooth_discreteModel_iff X.X₂).2 hX₂
  -- The `n`-fold continuous-induction layer of `discreteModel X.X₂` is all-smooth.
  have hM : AllSmooth (resolutionX (discreteModelFunctor.obj X.X₂) n) :=
    allSmooth_multiIndFunctor hsm2 n
  -- The `n`-fold layer map is surjective on underlying vectors (compactness lift).
  have hψ : Function.Surjective
      ⇑(resolutionMap (ContinuousMonoidHom.id H) (discreteModelFunctor.map X.g) n).hom :=
    surjective_multiIndFunctor_map n _ hsm2 hχsurj
  -- Assemble the underlying surjectivity of the degree-`n` forgotten cochain map.
  -- `(forgottenContCochainFunctor n).map X.g` is the forgetful image of
  -- `invariantsResMap _ (resolutionMap _ χ (n + 1))` (the homogeneous cochains are the invariants
  -- of the shifted resolution), and `resolutionMap _ χ (n + 1)` is `coind₁` of
  -- `resolutionMap _ χ n` (`resolutionMap_succ`). The payoff lemma
  -- (`invariants_map_I_surjective`, via the ev1 identification) makes it surjective from
  -- all-smoothness of the source and surjectivity of the `n`-fold layer map.
  have step1 := invariants_map_I_surjective _ hM hψ
  have key : Function.Surjective ⇑((forgottenContCochainFunctor n).map X.g) :=
    surjective_forgetTopModuleCat_map _ step1
  exact ConcreteCategory.epi_of_surjective _ key

/-- **Degreewise short-exactness of the forgotten continuous homogeneous
cochains.** For a compact topological group `H` and a short exact sequence
`X : ShortComplex (Rep k H)`, the degree-`n` forgotten continuous-cochain short
complex is short exact:
`0 → C^n_cont(H, discreteModel X.X₁) → C^n_cont(H, discreteModel X.X₂)
      → C^n_cont(H, discreteModel X.X₃) → 0`. -/
-- blueprint.tex foundations:les
-- The discreteness hypothesis `hX₂ : IsDiscrete X.X₂` is required for `epi_g`
-- (see `forgottenContCochain_epi`); `mono_f`/`exact` hold with no smoothness
-- assumption. In the intended use (LES for a SES of discrete `H`-modules, task
-- `-4-1`) all three terms are discrete, so supplying `hX₂` is immediate.
theorem forgottenContCochain_shortExact (X : ShortComplex (Rep.{u} k H))
    (hX : X.ShortExact) (hX₂ : IsDiscrete X.X₂) (n : ℕ) :
    (X.map (forgottenContCochainFunctor n)).ShortExact where
  exact := forgottenContCochain_exact X hX n
  mono_f := forgottenContCochain_mono X hX n
  epi_g := forgottenContCochain_epi X hX hX₂ n

end ContinuousCohomology
