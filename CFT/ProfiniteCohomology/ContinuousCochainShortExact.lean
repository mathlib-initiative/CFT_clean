/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.ColimitBridge
import CFT.ProfiniteCohomology.FiniteGroupCohomology
import CFT.ProfiniteCohomology.RepForgetExact
import CFT.ProfiniteCohomology.DiscreteContinuousMap
import CFT.ProfiniteCohomology.ContinuousInvariantsEv1
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Degreewise short-exactness of the forgotten continuous homogeneous cochains

For a **compact** topological group `H` (satisfied by every closed subgroup of a
profinite group) and a short exact sequence `X : ShortComplex (Rep k H)` of
`k`-linear `H`-representations whose terms are viewed as **discrete** `H`-modules
via `discreteModel`, this module proves that applying, in each cohomological
degree `n`, the composite

  `discreteModelFunctor ⋙ homogeneousCochains k H ⋙ forgetCochainComplex k ⋙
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

* `CFT.ProfiniteCohomology.forgottenContCochainFunctor n` — the degree-`n`
  forgotten continuous-homogeneous-cochain functor `Rep k H ⥤ ModuleCat k`.
* `CFT.ProfiniteCohomology.forgottenContCochain_shortExact` — for `X.ShortExact`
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

open CategoryTheory CategoryTheory.Limits ContinuousCohomology

namespace CFT.ProfiniteCohomology

universe u

/-- Every iterated continuous-induction functor `C(H, C(H, …, C(H, -)))`
(`MultiInd.functor k H i`) is additive: it is a composite of the additive functor
`I k H` (`= C(H, -)`) with the identity. Established by induction on `i` so it is
available for a general degree, which is what lets the homogeneous-cochain functor
preserve zero morphisms. -/
-- blueprint.tex foundations:les (the cochain functor is additive)
instance multiIndFunctor_additive {k : Type u} [CommRing k] [TopologicalSpace k]
    [DiscreteTopology k] {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] :
    ∀ i, (MultiInd.functor k H i).Additive
  | 0 => inferInstanceAs (𝟭 (Action (TopModuleCat k) H)).Additive
  | (n + 1) =>
      haveI := multiIndFunctor_additive (k := k) (H := H) n
      inferInstanceAs (MultiInd.functor k H n ⋙ I k H).Additive

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]

/-- `TopModuleCat k` has a zero object (its initial object is also terminal). This
instance is needed to form the restriction functor appearing in
`homogeneousCochains`; Mathlib provides only the deriving lemma
`hasZeroObject_of_hasInitial_object`, not the instance. -/
noncomputable instance : Limits.HasZeroObject (TopModuleCat k) :=
  Limits.hasZeroObject_of_hasInitial_object

/-- The functorialised complex `(MultiInd.complex k H).asFunctor` preserves zero
morphisms: degreewise it is the additive functor `MultiInd.functor k H i`. -/
instance asFunctor_preservesZeroMorphisms :
    ((MultiInd.complex k H).asFunctor).PreservesZeroMorphisms where
  map_zero X Y := by
    apply HomologicalComplex.hom_ext
    intro i
    exact (MultiInd.functor k H i).map_zero X Y

/-- The discrete-model functor preserves zero morphisms (its action on morphisms
is the underlying `k`-linear map, and the zero map is underlain by the zero linear
map). -/
instance discreteModelFunctor_preservesZeroMorphisms :
    (discreteModelFunctor (k := k) (H := H)).PreservesZeroMorphisms where
  map_zero M N := by
    apply Action.hom_ext
    apply ConcreteCategory.ext
    refine ContinuousLinearMap.ext fun a => ?_
    rfl

/-- Mathlib's homogeneous-cochain functor preserves zero morphisms. Proved by
peeling the three composed functors (`asFunctor`, `invariants.mapHomologicalComplex`,
`restrictionFunctor`), each of which preserves zero morphisms; done via `map_zero`
directly to avoid a fragile composite `PreservesZeroMorphisms` instance search
across the `up ℕ` / `up' 1` complex-shape identification. -/
instance homogeneousCochains_preservesZeroMorphisms :
    (homogeneousCochains k H).PreservesZeroMorphisms where
  map_zero X Y := by
    change ((ComplexShape.embeddingUp'Add (1 : ℕ) 1).restrictionFunctor (TopModuleCat k)).map
      (((invariants k H).mapHomologicalComplex (ComplexShape.up ℕ)).map
        ((MultiInd.complex k H).asFunctor.map (0 : X ⟶ Y))) = 0
    rw [Functor.map_zero, Functor.map_zero]
    exact ((ComplexShape.embeddingUp'Add (1 : ℕ) 1).restrictionFunctor
      (TopModuleCat k)).map_zero _ _

/-- The degree-`n` **forgotten continuous homogeneous cochain functor**
`Rep k H ⥤ ModuleCat k`: view a representation as a discrete `H`-module
(`discreteModelFunctor`), form its continuous homogeneous cochain complex
(`homogeneousCochains k H`), forget the topology degreewise
(`forgetCochainComplex k`), and evaluate at degree `n`. -/
-- blueprint.tex foundations:les (the complex `C^•_cont(H, -)` on discrete modules)
noncomputable def forgottenContCochainFunctor (n : ℕ) : Rep k H ⥤ ModuleCat k :=
  discreteModelFunctor ⋙ homogeneousCochains k H ⋙ forgetCochainComplex k ⋙
    HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) n

instance forgottenContCochainFunctor_preservesZeroMorphisms (n : ℕ) :
    (forgottenContCochainFunctor (k := k) (H := H) n).PreservesZeroMorphisms := by
  unfold forgottenContCochainFunctor
  infer_instance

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
`discreteModelFunctor ⋙ homogeneousCochains k H ⋙ forgetCochainComplex k ⋙ eval n`.
The formal plumbing (evaluation of complexes, `mapHomologicalComplex`, the
degree-reindexing `restrictionFunctor`, the functorial complex `asFunctor`, and
the composite structure) is discharged here. It rests on three genuinely
topological base facts — each an independent follow-up task — that the
iterated continuous-function functor `I k H = C(H, -)`, the `H`-invariants functor,
and the discrete-model functor each preserve finite limits.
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
`ContinuousLinearMap.compLeftContinuous` (post-composition). This is `I k H` followed by
the forgetful functor `Action.forget`, but presented directly on `TopModuleCat k` so that
its kernel-preservation can be established without the `H`-action layer (and without the
circular route through `I_preservesKernel`). -/
-- blueprint.tex foundations:les (underlying continuous-function functor `C(H,-)`)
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

/-- The natural isomorphism `I k H ⋙ Action.forget ≅ Action.forget ⋙ contMapFunctor`.
Both composites send `X` to `C(H, X.V)` and a morphism to post-composition, so the
components are identities. Presenting the composite the second way lets us reduce
kernel-preservation of `I k H ⋙ Action.forget` to kernel-preservation of `contMapFunctor`
on `TopModuleCat k` via `Action.forget` (which creates limits). -/
-- blueprint.tex foundations:les
noncomputable def IForgetIsoForgetContMap :
    I k H ⋙ Action.forget (TopModuleCat k) H ≅
      Action.forget (TopModuleCat k) H ⋙ contMapFunctor (k := k) (H := H) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y phi; rfl)

/-- **The postcomposition functor `C(H,-)` preserves kernels on `TopModuleCat k`.** This
is the genuinely topological base fact. The kernel of `g` is the module kernel with the
subspace topology; its inclusion is a topological embedding, so post-composition
`C(H, ker g) → C(H, M)` is a topological embedding (`ContinuousMap.isInducing_postcomp`).
The lift of a competitor fork lands in the kernel pointwise, and its continuity into the
compact-open topology of `C(H, ker g)` follows from the inducing property
(`IsInducing.continuous_iff`), since post-composing it with the inclusion recovers the
(continuous) competitor map. -/
-- blueprint.tex foundations:les (the continuous-cochain layer preserves kernels)
theorem contMapFunctor_preservesKernel {M N : TopModuleCat k} (g : M ⟶ N) :
    PreservesLimit (parallelPair g 0) (contMapFunctor (k := k) (H := H)) := by
  -- Concrete kernel of `g` in `TopModuleCat k`: the module kernel with subspace topology.
  set Ksub : Submodule k M := LinearMap.ker g.hom.toLinearMap with hKsub
  let ι : TopModuleCat.of k Ksub ⟶ M := TopModuleCat.ofHom Ksub.subtypeL
  have w : ι ≫ g = 0 := by
    apply ConcreteCategory.ext
    apply ContinuousLinearMap.ext
    rintro ⟨x, hx⟩
    rw [hKsub, LinearMap.mem_ker] at hx
    simpa [ι] using hx
  -- The concrete kernel fork is a limit.
  have hc : IsLimit (KernelFork.ofι ι w) := by
    refine KernelFork.IsLimit.ofι _ _ ?_ ?_ ?_
    · intro W' g' hg'
      have hmem : ∀ x, g'.hom x ∈ Ksub := by
        intro x
        have hx : (g' ≫ g).hom x = 0 := by rw [hg']; rfl
        rw [hKsub, LinearMap.mem_ker]
        simpa using hx
      exact TopModuleCat.ofHom (g'.hom.codRestrict Ksub hmem)
    · intro W' g' hg'
      apply ConcreteCategory.ext
      apply ContinuousLinearMap.ext; intro x; rfl
    · intro W' g' hg' m hm
      apply ConcreteCategory.ext
      apply ContinuousLinearMap.ext; intro x
      apply Subtype.ext
      have := DFunLike.congr_fun (congrArg TopModuleCat.Hom.hom hm) x
      simpa [ι] using this
  -- Transport the limit through `contMapFunctor`.
  refine preservesLimit_of_preserves_limit_cone hc ?_
  refine (isLimitMapConeForkEquiv' (contMapFunctor (k := k) (H := H)) w).symm ?_
  -- the kernel inclusion as a continuous map, and post-composition is inducing / injective
  let ιc : C(↥Ksub, M) := ⟨Subtype.val, continuous_subtype_val⟩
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
    have e1 : ((m ≫ (contMapFunctor (k := k) (H := H)).map ι).hom p : C(H, M))
        = (g'.hom p : C(H, M)) :=
      DFunLike.congr_fun (congrArg TopModuleCat.Hom.hom hm) p
    exact congrFun (congrArg (fun φ : C(H, M) => (φ : H → M)) e1) h

/-- **The underlying-object continuous-function functor preserves kernels.** After
forgetting the `H`-action, the functor `I k H ⋙ Action.forget = C(H, -)` on
`TopModuleCat k` sends the kernel of `f` to the kernel of `C(H, f)`. This reduces, via the
natural isomorphism `IForgetIsoForgetContMap` and the fact that `Action.forget` preserves
limits, to `contMapFunctor_preservesKernel`. -/
-- blueprint.tex foundations:les (the continuous-cochain layer preserves kernels)
theorem I_forget_preservesKernel {X Y : Action (TopModuleCat k) H} (f : X ⟶ Y) :
    PreservesLimit (parallelPair f 0)
      (I k H ⋙ Action.forget (TopModuleCat k) H) := by
  haveI hforget : PreservesLimit (parallelPair f 0) (Action.forget (TopModuleCat k) H) :=
    inferInstance
  haveI hcore : PreservesLimit
      (parallelPair ((Action.forget (TopModuleCat k) H).map f) 0)
      (contMapFunctor (k := k) (H := H)) := contMapFunctor_preservesKernel _
  let e : parallelPair ((Action.forget (TopModuleCat k) H).map f) 0 ≅
      parallelPair f 0 ⋙ Action.forget (TopModuleCat k) H :=
    parallelPair.ext (Iso.refl _) (Iso.refl _)
  haveI hJ : PreservesLimit (parallelPair f 0 ⋙ Action.forget (TopModuleCat k) H)
      (contMapFunctor (k := k) (H := H)) :=
    preservesLimit_of_iso_diagram _ e
  exact preservesLimit_of_natIso _ (IForgetIsoForgetContMap (k := k) (H := H)).symm

/-- `I k H` preserves the kernel of any morphism. Limits in
`Action (TopModuleCat k) H` are reflected from the underlying `TopModuleCat k`
(`Action.preservesLimit_of_preserves`), so this follows from
`I_forget_preservesKernel`. -/
-- blueprint.tex foundations:les
theorem I_preservesKernel {X Y : Action (TopModuleCat k) H} (f : X ⟶ Y) :
    PreservesLimit (parallelPair f 0) (I k H) :=
  Action.preservesLimit_of_preserves (I k H) _ (I_forget_preservesKernel f)

/-- `Action (TopModuleCat k) H` has binary biproducts: it is preadditive and has
binary products (limits are created from `TopModuleCat k`). -/
noncomputable instance : HasBinaryBiproducts (Action (TopModuleCat k) H) :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-- `Action (TopModuleCat k) H` has a zero object: it has an initial object
(colimits are created from `TopModuleCat k`) in a preadditive category. -/
noncomputable instance : HasZeroObject (Action (TopModuleCat k) H) :=
  Limits.hasZeroObject_of_hasInitial_object

instance I_preservesFiniteLimits :
    PreservesFiniteLimits (I k H) := by
  haveI hker : ∀ {X Y : Action (TopModuleCat k) H} (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0) (I k H) := fun {X Y} f => I_preservesKernel f
  apply Functor.preservesFiniteLimits_of_preservesKernels

/-- The trivial-action functor `TopModuleCat k ⥤ Action (TopModuleCat k) H`,
sending a topological module to itself equipped with the trivial `H`-action. It is
left adjoint to `invariants k H` (`invariantsAdjunction`). -/
-- blueprint.tex foundations:les (trivial-action functor, left adjoint to invariants)
def trivialActionFunctor : TopModuleCat k ⥤ Action (TopModuleCat k) H where
  obj M := Action.trivial H M
  map f := { hom := f
             comm := fun g => by
               show (1 : H →* End _) g ≫ f = f ≫ (1 : H →* End _) g
               simp only [MonoidHom.one_apply, End.one_def, Category.id_comp,
                 Category.comp_id] }

/-- **`invariants k H` is right adjoint to the trivial-action functor.** An
equivariant continuous-linear map out of a trivially-acted module `X` into `Y` is
exactly a continuous-linear map from `X` into the invariant submodule `Yᴴ`: the
unit lands in the invariants because the source has trivial action, and the counit
is the inclusion of the invariant submodule. -/
-- blueprint.tex foundations:les (invariants is a right adjoint, hence left exact)
noncomputable def invariantsAdjunction :
    trivialActionFunctor (k := k) (H := H) ⊣ invariants k H :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun φ => (ConcreteCategory.ofHom
            (φ.hom.hom.codRestrict
              ({ carrier := { x | ∀ g : H, (Y.ρ g).hom x = x }
                 add_mem' := fun hx hy g => by simp [hx g, hy g]
                 zero_mem' := by simp
                 smul_mem' := fun r x hx g => by simp [hx g] } : Submodule k Y.V)
              (fun x g => by
                have h := congr(ConcreteCategory.hom $(φ.comm g) x)
                simp only [MonoidHom.one_apply,
                  Category.id_comp, TopModuleCat.hom_comp,
                  ContinuousLinearMap.coe_comp, Function.comp_apply] at h
                exact h.symm)) : X ⟶ (invariants k H).obj Y)
          invFun := fun ψ =>
            { hom := ConcreteCategory.ofHom ((Submodule.subtypeL _).comp ψ.hom)
              comm := fun g => by
                ext x
                exact ((ψ.hom x).2 g).symm }
          left_inv := fun φ => by
            apply Action.hom_ext
            ext x
            rfl
          right_inv := fun ψ => by
            ext x
            rfl } }

/-- **The `H`-invariants functor preserves finite limits.** `invariants k H` is a
left-exact submodule functor `A ↦ A^H`; it preserves kernels and finite products.
This holds because `invariants k H` is a right adjoint (`invariantsAdjunction`),
and right adjoints preserve all limits. -/
-- blueprint.tex foundations:les (taking `H`-invariants is left exact)
noncomputable instance invariants_isRightAdjoint :
    (invariants k H).IsRightAdjoint :=
  invariantsAdjunction.isRightAdjoint

instance invariants_preservesFiniteLimits :
    PreservesFiniteLimits (invariants k H) :=
  ⟨fun _ _ _ => inferInstance⟩

/-- **The discrete-model functor preserves finite limits.** A finite limit
(kernel/product) of discrete models is again discrete (a subspace/product of
discrete spaces is discrete), so `discreteModelFunctor` preserves finite limits.
This base fact is deferred to a follow-up task. -/
-- blueprint.tex foundations:les (viewing a representation as a discrete module is left exact)
instance discreteModelFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (discreteModelFunctor (k := k) (H := H)) := by
  refine ⟨fun J _ _ => ?_⟩
  apply Action.preservesLimitsOfShape_of_preserves
  refine ⟨fun {K} => ?_⟩
  refine preservesLimit_of_preserves_limit_cone (limit.isLimit K) ?_
  set c := limit.cone K with hcdef
  set F := discreteModelFunctor (k := k) (H := H) ⋙ Action.forget (TopModuleCat k) H with hFdef
  -- The composite `F ⋙ forget₂` is definitionally the underlying-module functor
  -- `forget₂ (Rep k H) (ModuleCat k)`, which preserves finite limits; so the cone
  -- obtained by forgetting the topology is a limit in `ModuleCat k`.
  have hlim : IsLimit ((forget₂ (TopModuleCat k) (ModuleCat k)).mapCone (F.mapCone c)) :=
    isLimitOfPreserves (forget₂ (Rep k H) (ModuleCat k)) (limit.isLimit K)
  -- The induced topology on the limit is discrete (finite limit of discrete models):
  -- the canonical map into the finite product of the (discrete) diagram objects is an
  -- embedding (jointly injective, and the topology is by definition the initial one),
  -- and a finite product of discrete spaces is discrete.
  haveI hdisc : DiscreteTopology (TopModuleCat.ofCone
      ((forget₂ (TopModuleCat k) (ModuleCat k)).mapCone (F.mapCone c))).pt := by
    set d := (forget₂ (TopModuleCat k) (ModuleCat k)).mapCone (F.mapCone c) with hd
    haveI : Finite J := inferInstance
    haveI hfac : ∀ j, DiscreteTopology ((K ⋙ F).obj j : Type _) := fun j => ⟨rfl⟩
    let p : ((TopModuleCat.ofCone d).pt : Type _) → ((j : J) → ((K ⋙ F).obj j : Type _)) :=
      fun x j => d.π.app j x
    have hinj : Function.Injective p :=
      Concrete.to_product_injective_of_isLimit _ hlim
    have hind : Topology.IsInducing p := by
      rw [Topology.isInducing_iff]
      simp only [p, Pi.topologicalSpace, induced_iInf, induced_compose, Function.comp_def]
      rfl
    exact (Topology.IsEmbedding.mk hind hinj).discreteTopology
  haveI : DiscreteTopology ((F.mapCone c).pt : Type _) := ⟨rfl⟩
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

/-- Every iterated continuous-function functor `MultiInd.functor k H i`
(`= C(H, C(H, …, C(H, -)))`) preserves finite limits, by induction on `i` from
`I_preservesFiniteLimits` and the identity functor. -/
-- blueprint.tex foundations:les (each cochain layer is left exact)
instance multiIndFunctor_preservesFiniteLimits :
    ∀ i, PreservesFiniteLimits (MultiInd.functor k H i)
  | 0 => inferInstanceAs (PreservesFiniteLimits (𝟭 (Action (TopModuleCat k) H)))
  | (n + 1) =>
      haveI := multiIndFunctor_preservesFiniteLimits n
      comp_preservesFiniteLimits (MultiInd.functor k H n) (I k H)

/-- The functorialised complex `(MultiInd.complex k H).asFunctor` preserves finite
limits: degreewise it is (naturally isomorphic to) `MultiInd.functor k H i`, which
preserves finite limits. -/
-- blueprint.tex foundations:les (the cochain complex functor is degreewise left exact)
instance asFunctor_preservesFiniteLimits :
    PreservesFiniteLimits ((MultiInd.complex k H).asFunctor) := by
  constructor
  intro J _ _
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro i
  haveI : PreservesFiniteLimits (MultiInd.functor k H i) :=
    multiIndFunctor_preservesFiniteLimits i
  refine preservesLimitsOfShape_of_natIso (F := MultiInd.functor k H i)
    (NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y f; rfl))

/-- Mathlib's homogeneous-cochain functor preserves finite limits. Rather than
assembling the composite `asFunctor ⋙ invariants.mapHomologicalComplex ⋙
restrictionFunctor` through `comp_preservesFiniteLimits` (which stalls universe
unification on the reindexing factor), we argue degreewise via
`preservesLimitsOfShape_of_eval`: in cohomological degree `i` the functor
`homogeneousCochains k H ⋙ eval i` is *definitionally* the composite
`MultiInd.functor k H (e.f i) ⋙ invariants k H`, where `e = embeddingUp'Add 1 1`
is the degree shift; both factors preserve finite limits
(`multiIndFunctor_preservesFiniteLimits`, `invariants_preservesFiniteLimits`). -/
-- blueprint.tex foundations:les (the continuous-cochain complex functor is left exact)
instance homogeneousCochains_preservesFiniteLimits :
    PreservesFiniteLimits (homogeneousCochains k H) := by
  constructor
  intro J _ _
  apply HomologicalComplex.preservesLimitsOfShape_of_eval
  intro i
  haveI : PreservesFiniteLimits
      (MultiInd.functor k H ((ComplexShape.embeddingUp'Add (1 : ℕ) 1).f i)) :=
    multiIndFunctor_preservesFiniteLimits _
  exact preservesLimitsOfShape_of_natIso
    (F := MultiInd.functor k H ((ComplexShape.embeddingUp'Add (1 : ℕ) 1).f i) ⋙
      invariants k H)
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

/-- **Post-composition preserves injectivity.** The continuous-induction functor
`I k H = C(H, -)` acts on a morphism `ψ` by post-composing the underlying
continuous-linear map `ψ.hom.hom`; if that map is injective as a function, so is
the induced map `C(H, M) → C(H, N)` (two continuous maps agreeing after
post-composition by an injection agree pointwise). -/
-- blueprint.tex foundations:les
theorem injective_I_map {M N : Action (TopModuleCat k) H} (ψ : M ⟶ N)
    (hψ : Function.Injective ⇑ψ.hom.hom) :
    Function.Injective ⇑((I k H).map ψ).hom.hom := by
  intro f g hfg
  apply ContinuousMap.ext
  intro x
  exact hψ (ContinuousMap.congr_fun hfg x)

/-- **The iterated continuous-induction functor preserves injectivity.**
`MultiInd.functor k H i = C(H, C(H, …, C(H, -)))` (with `i` copies of `H`) is a
composite of `I k H`, so injectivity of the underlying map is preserved at every
degree, by induction on `i`. -/
-- blueprint.tex foundations:les
theorem injective_multiIndFunctor_map (i : ℕ) {M N : Action (TopModuleCat k) H}
    (ψ : M ⟶ N) (hψ : Function.Injective ⇑ψ.hom.hom) :
    Function.Injective ⇑((MultiInd.functor k H i).map ψ).hom.hom := by
  induction i generalizing M N with
  | zero => exact hψ
  | succ i ih => exact injective_I_map _ (ih ψ hψ)

/-- **The `H`-invariants functor preserves injectivity.** `invariants k H` sends a
morphism to the restriction of its underlying map to the invariant submodules;
the restriction of an injective map is injective. -/
-- blueprint.tex foundations:les
theorem injective_invariants_map {M N : Action (TopModuleCat k) H} (g : M ⟶ N)
    (hg : Function.Injective ⇑g.hom.hom) :
    Function.Injective ⇑((invariants k H).map g).hom := by
  intro x y hxy
  exact Subtype.ext (hg (congr_arg Subtype.val hxy))

/-- **The discrete-model functor preserves injectivity.** On underlying modules
`discreteModelFunctor.map φ` is the very same `k`-linear map `φ.hom` (made
continuous for the discrete topology), so injectivity is unchanged. -/
-- blueprint.tex foundations:les
theorem injective_discreteModelFunctor_map {A B : Rep.{u} k H} (φ : A ⟶ B)
    (hφ : Function.Injective ⇑φ.hom) :
    Function.Injective ⇑(discreteModelFunctor.map φ).hom.hom := hφ

/-- **Forgetting the topology preserves injectivity.** `forgetTopModuleCat k` is
the forgetful functor `TopModuleCat k ⥤ ModuleCat k`; it leaves the underlying
function unchanged. -/
-- blueprint.tex foundations:les
theorem injective_forgetTopModuleCat_map {M N : TopModuleCat k} (ψ : M ⟶ N)
    (hψ : Function.Injective ⇑ψ.hom) :
    Function.Injective ⇑((forgetTopModuleCat k).map ψ) := hψ

/-- **Forgetting the topology preserves surjectivity.** `forgetTopModuleCat k` leaves
the underlying function unchanged, so surjectivity is preserved. -/
-- blueprint.tex foundations:les
theorem surjective_forgetTopModuleCat_map {M N : TopModuleCat k} (ψ : M ⟶ N)
    (hψ : Function.Surjective ⇑ψ.hom) :
    Function.Surjective ⇑((forgetTopModuleCat k).map ψ) := hψ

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
  change Mono ((forgottenContCochainFunctor n).map X.f)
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
  haveI := hX.mono_f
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
`n = 0`.) With `IsDiscrete X.X₂`, every vector of every `MultiInd.functor` layer of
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
  set χ : discreteModelFunctor.obj X.X₂ ⟶ discreteModelFunctor.obj X.X₃ :=
    discreteModelFunctor.map X.g with hχ
  have hχsurj : Function.Surjective ⇑χ.hom.hom := hg
  -- Underlying spaces of the discrete models carry the discrete topology.
  haveI hd2 : DiscreteTopology ((discreteModelFunctor.obj X.X₂).V) := ⟨rfl⟩
  haveI hd3 : DiscreteTopology ((discreteModelFunctor.obj X.X₃).V) := ⟨rfl⟩
  -- `discreteModel X.X₂` is all-smooth because `X.X₂` is a discrete `H`-module.
  have hsm2 : AllSmooth (discreteModelFunctor.obj X.X₂) :=
    (allSmooth_discreteModel_iff X.X₂).2 hX₂
  -- The `n`-fold continuous-induction layer of `discreteModel X.X₂` is all-smooth.
  have hM : AllSmooth ((MultiInd.functor k H n).obj (discreteModelFunctor.obj X.X₂)) :=
    allSmooth_multiIndFunctor hsm2 n
  -- The `n`-fold layer map is surjective on underlying vectors (compactness lift).
  have hψ : Function.Surjective
      ⇑((MultiInd.functor k H n).map χ).hom.hom :=
    surjective_multiIndFunctor_map n χ hsm2 hχsurj
  -- Assemble the underlying surjectivity of the degree-`n` forgotten cochain map.
  -- `(forgottenContCochainFunctor n).map X.g` is (defeq to) the forgetful image of
  -- `(invariants k H).map ((MultiInd.functor k H (n+1)).map χ)` (the `restrictionFunctor`
  -- shifts the index by one), and `MultiInd.functor k H (n+1) = MultiInd.functor k H n ⋙ I`,
  -- so the invariants map is `(invariants k H).map ((I k H).map ((MultiInd.functor k H n).map χ))`.
  -- The payoff lemma (`invariants_map_I_surjective`, via the ev1 identification) makes it
  -- surjective from all-smoothness of the source and surjectivity of the `n`-fold layer map.
  have step1 : Function.Surjective
      ⇑((invariants k H).map ((MultiInd.functor k H (n + 1)).map χ)).hom :=
    invariants_map_I_surjective _ hM hψ
  have key : Function.Surjective ⇑((forgottenContCochainFunctor n).map X.g) :=
    surjective_forgetTopModuleCat_map
      ((invariants k H).map ((MultiInd.functor k H (n + 1)).map χ)) step1
  change Epi ((forgottenContCochainFunctor n).map X.g)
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

end CFT.ProfiniteCohomology
