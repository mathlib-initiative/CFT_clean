/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.StandardResolution

public import CFT.RepresentationTheory.Homological.TateCohomology.Corestriction

public import CFT.RepresentationTheory.Homological.TateCohomology.AcyclicResolution

public import CFT.RepresentationTheory.Homological.TateCohomology.Induced

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift

public import CFT.RepresentationTheory.Homological.TateCohomology.CorestrictionDimensionShift

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Projective.Internal

/-!
# Foundations: the norm-induced chain map `N_{G/H}` on the fixed-point complex of `X^•`

For an open (finite-index) subgroup `H ⊆ G` and a `G`-module `A`, this file builds
the **norm-induced map on the fixed-point (invariants) complexes** of the standard
resolution `X^•(G, A)` (built in `CFT/Foundations/StandardResolution.lean`):

* the termwise norm `N_{G/H} : (X^n)^H → (X^n)^G`, induced on each term
  `X^n = Map(G^{n+1}, A)` by `x ↦ Σ_{c ∈ H \ G} c̄⁻¹ · x` (`corNorm` of
  `CFT/Foundations/Corestriction.lean`, applied to the `Rep k G`-object `X^n`);
* its naturality in the `Rep k G`-object, packaged as a natural transformation
  `Rep.resFunctor H.subtype ⋙ Rep.invariantsFunctor k H ⟶ Rep.invariantsFunctor k G`
  (`corNormNat`);
* the assembled **chain map** `(X^•)^H → (X^•)^G` (`standardNormChainMap`), obtained
  for free as `NatTrans.mapHomologicalComplex` applied to `standardCochain A` — the
  `commutes with d` condition is *proved* (not deferred) because `corNorm` is
  natural;
* the induced **map on homology** `H^n((X^•)^H) → H^n((X^•)^G)`
  (`standardNormHomologyMap`), the map compared to `cor` by the agreement statement
  (child `foundations-8-3-4-1-2`).

-- blueprint.tex foundations:cor ("Build" remark: the norm map `N_{G/H} : (X^n)^H → (X^n)^G`)

## Reuse

* `TateCohomology.standardCochain` (child `foundations-8-3-4-1-1-1`) — `X^•(G, A)`.
* `TateCohomology.corNorm` / `corNormRaw` / `corRep` (`Corestriction.lean`) — the
  norm `N_{G/H} : Aᴴ → Aᴳ` over the coset transversal, reused termwise.
* `Rep.invariantsFunctor`, `Rep.resFunctor`, `Functor.mapHomologicalComplex`,
  `NatTrans.mapHomologicalComplex`, `HomologicalComplex.homologyMap` (Mathlib).
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary.

open CategoryTheory

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

section

variable (H : Subgroup G) [Finite (G ⧸ H)]

/-! ## Naturality of the norm `corNorm` in the `Rep k G`-object -/

attribute [local instance] Fintype.ofFinite in
-- blueprint.tex foundations:cor ("Build" remark) — naturality of the norm `N_{G/H}`.
/-- **Naturality of the norm `N_{G/H}` in the coefficient object.** A morphism
`φ : A ⟶ B` of `G`-modules commutes with the norm `corNorm`:
`invH.map (res φ) ≫ corNorm B = corNorm A ≫ invG.map φ`, where `invH`/`invG` are
the invariants functors over `H`/`G` and `res` is restriction along `H.subtype`.
Termwise this is the `G`-equivariance of `φ` (`hom_comm_apply`): `φ` intertwines
`A.ρ (corRep q)⁻¹` and `B.ρ (corRep q)⁻¹`, summed over the coset transversal. -/
theorem corNorm_naturality {A B : Rep k G} (φ : A ⟶ B) :
    (Rep.invariantsFunctor k H).map ((Rep.resFunctor H.subtype).map φ)
        ≫ ModuleCat.ofHom (corNorm B H)
      = ModuleCat.ofHom (corNorm A H)
        ≫ (Rep.invariantsFunctor k G).map φ := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun a => ?_
  apply Subtype.ext
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Both sides, forgetting invariants, are `Σ_c ρ(c̄)⁻¹` applied to `φ a` resp. `φ` of the sum.
  change corNormRaw B H (φ.hom a.val) = φ.hom (corNormRaw A H a.val)
  simp only [corNormRaw, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact (Rep.hom_comm_apply φ (corRep H q)⁻¹ _).symm

attribute [local instance] Fintype.ofFinite in
/-- The norm `N_{G/H}` as a **natural transformation**
`Rep.resFunctor H.subtype ⋙ Rep.invariantsFunctor k H ⟶ Rep.invariantsFunctor k G`,
with component the norm `corNorm A H : Aᴴ → Aᴳ` at each `G`-module `A`.  Naturality
is `corNorm_naturality`. -/
-- blueprint.tex foundations:cor ("Build" remark: the norm `N_{G/H} : (-)^H → (-)^G`)
noncomputable def corNormNat :
    Rep.resFunctor (k := k) H.subtype ⋙ Rep.invariantsFunctor k H
      ⟶ Rep.invariantsFunctor k G where
  app A := ModuleCat.ofHom (corNorm A H)
  naturality _ _ φ := corNorm_naturality H φ

variable (A : Rep k G)


end

/-! ## Coefficient functoriality of the standard resolution

The standard cochain complex `standardCochain A = ((ihomInto A).mapHomologicalComplex
_).obj (Rep.standardComplex k G).op` is functorial in the coefficient module `A`
(covariantly, through the internal-hom bifunctor `internalHom.flip`).  A coefficient
map `φ : A ⟶ B` induces the natural transformation `internalHom.flip.map φ :
ihomInto A ⟶ ihomInto B`, and `NatTrans.mapHomologicalComplex` turns it into a chain
map `standardCochain A ⟶ standardCochain B` termwise.  This is the raw ingredient the
two `AcyclicResolutionSES` instances (children `-3` / `-4`) need. -/

section CoefficientFunctoriality

-- blueprint.tex foundations:cor ("Build" remark) — coefficient functoriality of `X^•`.
/-- **Coefficient functoriality of the standard resolution.**  A coefficient map
`φ : A ⟶ B` in `Rep k G` induces the chain map `standardCochain A ⟶ standardCochain B`
obtained by whiskering `internalHom.flip.map φ : ihomInto A ⟶ ihomInto B` through
`NatTrans.mapHomologicalComplex` and evaluating at `(Rep.standardComplex k G).op`. -/
noncomputable def standardCochainMap {A B : Rep k G} (φ : A ⟶ B) :
    standardCochain A ⟶ standardCochain B :=
  (NatTrans.mapHomologicalComplex
      ((MonoidalClosed.internalHom (C := Rep k G)).flip.map φ) (ComplexShape.up ℕ)).app
    (Rep.standardComplex k G).op

-- blueprint.tex foundations:cor ("Build" remark)
/-- The degree-`n` component of `standardCochainMap φ` is the internal-hom action of
`φ` on the coefficient, `(ihom (X_n)).map φ`. -/
theorem standardCochainMap_f {A B : Rep k G} (φ : A ⟶ B) (n : ℕ) :
    (standardCochainMap φ).f n
      = ((MonoidalClosed.internalHom (C := Rep k G)).flip.map φ).app
          ((Rep.standardComplex k G).op.X n) := rfl

-- blueprint.tex foundations:cor ("Build" remark) — functoriality: identities.
/-- `standardCochainMap` preserves identities. -/
@[simp] theorem standardCochainMap_id (A : Rep k G) :
    standardCochainMap (𝟙 A) = 𝟙 (standardCochain A) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [standardCochainMap_f, Functor.flip_map_app]
  exact CategoryTheory.Functor.map_id _ _

-- blueprint.tex foundations:cor ("Build" remark) — functoriality: composition.
/-- `standardCochainMap` preserves composition. -/
theorem standardCochainMap_comp {A B C : Rep k G} (φ : A ⟶ B) (ψ : B ⟶ C) :
    standardCochainMap (φ ≫ ψ) = standardCochainMap φ ≫ standardCochainMap ψ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [HomologicalComplex.comp_f, standardCochainMap_f, standardCochainMap_f,
    standardCochainMap_f, Functor.flip_map_app, Functor.flip_map_app, Functor.flip_map_app]
  exact ((MonoidalClosed.internalHom (C := Rep k G)).obj
    ((Rep.standardComplex k G).op.X n)).map_comp φ ψ

-- blueprint.tex foundations:cor ("Build" remark) — functoriality: zero.
/-- `standardCochainMap` sends the zero coefficient map to the zero chain map. -/
@[simp] theorem standardCochainMap_zero (A B : Rep k G) :
    standardCochainMap (0 : A ⟶ B) = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [standardCochainMap_f, HomologicalComplex.zero_f, Functor.flip_map_app]
  have : ((MonoidalClosed.internalHom (C := Rep k G)).obj
      ((Rep.standardComplex k G).op.X n)).Additive :=
    Adjunction.right_adjoint_additive (CategoryTheory.ihom.adjunction _)
  exact Functor.map_zero _ _ _

-- blueprint.tex foundations:cor ("Build" remark) — augmentation naturality.
set_option backward.isDefEq.respectTransparency false in
/-- **Augmentation compatibility of `standardCochainMap`.**  The augmentation
`standardAug` is natural in the coefficient module: `standardAug A ≫
(standardCochainMap φ).f 0 = φ ≫ standardAug B`.  This is naturality of
`MonoidalClosed.unitNatIso` (used to define `standardAug` via `unitIsoSelf`) combined
with naturality of the internal-hom natural transformation `internalHom.flip.map φ`
against the standard augmentation `ε`. -/
theorem standardAug_naturality {A B : Rep k G} (φ : A ⟶ B) :
    standardAug A ≫ (standardCochainMap φ).f 0 = φ ≫ standardAug B := by
  -- Naturality of `internalHom.flip.map φ` against `ε.op`, stated at the goal's spelling
  -- `(Rep.standardComplex k G).op.X 0` of the source object so that `rw` fires.
  have hnat : (MonoidalClosed.internalHom.flip.obj A).map (Rep.standardComplex.ε k G).op ≫
        ((MonoidalClosed.internalHom (C := Rep k G)).flip.map φ).app
          ((Rep.standardComplex k G).op.X 0)
      = ((MonoidalClosed.internalHom (C := Rep k G)).flip.map φ).app
          (Opposite.op (Rep.trivial k G k)) ≫
        (MonoidalClosed.internalHom.flip.obj B).map (Rep.standardComplex.ε k G).op :=
    ((MonoidalClosed.internalHom (C := Rep k G)).flip.map φ).naturality
      (Rep.standardComplex.ε k G).op
  have hunit := (MonoidalClosed.unitNatIso (C := Rep k G)).hom.naturality φ
  -- Naturality of the unit iso against `φ` (defeq: `unitIsoSelf.inv = unitNatIso.hom.app`).
  have hkey : (MonoidalClosed.unitIsoSelf A).inv ≫
        ((MonoidalClosed.internalHom (C := Rep k G)).flip.map φ).app
          (Opposite.op (Rep.trivial k G k))
      = φ ≫ (MonoidalClosed.unitIsoSelf B).inv := by
    rw [Functor.flip_map_app]
    exact hunit.symm
  rw [standardCochainMap_f, standardAug, standardAug, Category.assoc]
  simp only [ihomInto]
  rw [hnat, ← Category.assoc, hkey, Category.assoc]

/-! ### `H`-side (restricted) coefficient functoriality

The restricted resolution is `((Rep.resFunctor H.subtype).mapHomologicalComplex _).obj
(standardCochain A)`.  Coefficient functoriality on the `H`-side is obtained by
applying the functor `(Rep.resFunctor H.subtype).mapHomologicalComplex _` to the
G-side chain map `standardCochainMap φ`; its augmentation-compatibility square is the
`resFunctor`-image of the G-side square `standardAug_naturality`. -/

variable (H : Subgroup G)

-- blueprint.tex foundations:cor ("Build" remark) — restricted coefficient functoriality.
/-- **`H`-side coefficient functoriality of the standard resolution.**  The
`resFunctor H.subtype`-image of `standardCochainMap φ`, a chain map between the
restricted standard resolutions of `A` and `B`. -/
noncomputable def standardCochainMapRes {A B : Rep k G} (φ : A ⟶ B) :
    ((Rep.resFunctor H.subtype).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (standardCochain A) ⟶
      ((Rep.resFunctor H.subtype).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (standardCochain B) :=
  ((Rep.resFunctor H.subtype).mapHomologicalComplex (ComplexShape.up ℕ)).map
    (standardCochainMap φ)

-- blueprint.tex foundations:cor ("Build" remark)
/-- The degree-`n` component of `standardCochainMapRes` is the `resFunctor`-image of
the G-side component. -/
theorem standardCochainMapRes_f {A B : Rep k G} (φ : A ⟶ B) (n : ℕ) :
    (standardCochainMapRes H φ).f n
      = (Rep.resFunctor H.subtype).map ((standardCochainMap φ).f n) := rfl

-- blueprint.tex foundations:cor ("Build" remark) — H-side functoriality: identities.
/-- `standardCochainMapRes` preserves identities. -/
@[simp] theorem standardCochainMapRes_id (A : Rep k G) :
    standardCochainMapRes H (𝟙 A) = 𝟙 _ := by
  rw [standardCochainMapRes, standardCochainMap_id, CategoryTheory.Functor.map_id]

-- blueprint.tex foundations:cor ("Build" remark) — H-side functoriality: composition.
/-- `standardCochainMapRes` preserves composition. -/
theorem standardCochainMapRes_comp {A B C : Rep k G} (φ : A ⟶ B) (ψ : B ⟶ C) :
    standardCochainMapRes H (φ ≫ ψ)
      = standardCochainMapRes H φ ≫ standardCochainMapRes H ψ := by
  rw [standardCochainMapRes, standardCochainMapRes, standardCochainMapRes,
    standardCochainMap_comp, CategoryTheory.Functor.map_comp]

-- blueprint.tex foundations:cor ("Build" remark) — H-side functoriality: zero.
/-- `standardCochainMapRes` sends the zero coefficient map to the zero chain map. -/
@[simp] theorem standardCochainMapRes_zero (A B : Rep k G) :
    standardCochainMapRes H (0 : A ⟶ B) = 0 := by
  rw [standardCochainMapRes, standardCochainMap_zero,
    ((Rep.resFunctor H.subtype).mapHomologicalComplex (ComplexShape.up ℕ)).map_zero]

-- blueprint.tex foundations:cor ("Build" remark) — restricted augmentation naturality.
/-- **`H`-side augmentation compatibility.**  The `resFunctor`-image of the
augmentation is natural in the coefficient module: transporting
`standardAug_naturality` along `Rep.resFunctor H.subtype`,
`resFunctor.map (standardAug A) ≫ (standardCochainMapRes H φ).f 0
 = resFunctor.map φ ≫ resFunctor.map (standardAug B)`. -/
theorem standardAug_naturality_res {A B : Rep k G} (φ : A ⟶ B) :
    (Rep.resFunctor H.subtype).map (standardAug A) ≫ (standardCochainMapRes H φ).f 0
      = (Rep.resFunctor H.subtype).map φ
        ≫ (Rep.resFunctor H.subtype).map (standardAug B) := by
  have h := congrArg (Rep.resFunctor H.subtype).map (standardAug_naturality φ)
  rw [(Rep.resFunctor H.subtype).map_comp, (Rep.resFunctor H.subtype).map_comp] at h
  exact h

end CoefficientFunctoriality

/-! ## Termwise short-exactness of the standard resolution on a coefficient SES

For a short exact sequence of coefficients `T : 0 → A → B → C → 0` in `Rep k G`, the
degree-`m` standard-resolution terms form a short exact sequence
`0 → Xᵐ(A) → Xᵐ(B) → Xᵐ(C) → 0`, where the maps are the degree-`m` components of
`standardCochainMap` (the `CoefficientFunctoriality` section) applied to `T.f` and
`T.g`.  Mathematically `Xᵐ(-) = (Rep.ihom (k[G^{m+1}])).obj (-) = Map(G^{m+1}, -)`,
the diagonal-action internal hom out of the free object
`k[G^{m+1}] = Rep.ofMulAction k G (Fin (m+1) → G)`.  Since that object is
free/projective it is internally projective, so `Rep.ihom (k[G^{m+1}])` is an exact
functor (right adjoint, hence left exact / mono-preserving; internally projective,
hence epi-preserving) and sends the SES `T` to a termwise SES.  On the `H`-side the
restricted resolution is the image of the `G`-side under the exact functor
`Rep.resFunctor H.subtype`, so termwise short-exactness transports along it. -/

section TermwiseShortExact

open CategoryTheory.Limits

variable {T : ShortComplex (Rep k G)}

-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic (Prop. 1.10)
/-- **Internal projectivity via a projective underlying module.**  If the underlying
`k`-module of `P : Rep k G` is projective, then `P` is internally projective: the
internal-hom functor `Rep.ihom P = Homₖ(P, -)` preserves epimorphisms.  Indeed, an
epimorphism in `Rep k G` is a surjection on underlying modules (`Rep.epi_iff_surjective`),
and for projective `P.V` the postcomposition map `(P.V →ₗ B.V) → (P.V →ₗ C.V)`,
`h ↦ f ∘ h`, is surjective by the projective lifting property
(`Module.projective_lifting_property`); that postcomposition is exactly the underlying
map of `(Rep.ihom P).map f`. -/
lemma internallyProjective_of_projective (P : Rep k G)
    [Module.Projective k P.V] : CategoryTheory.InternallyProjective P :=
  ⟨{ preserves := fun {X Y} f hf => by
      have hsurj : Function.Surjective f.hom.toLinearMap :=
        (Rep.epi_iff_surjective f).1 hf
      rw [Rep.epi_iff_surjective]
      intro g
      obtain ⟨h, hh⟩ := Module.projective_lifting_property f.hom.toLinearMap g hsurj
      exact ⟨h, hh⟩ }⟩

-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic (Prop. 1.10)
/-- **Termwise short-exactness (G-side).**  Applying the degree-`m` standard-resolution
term functor `Xᵐ(-) = (Rep.ihom (k[G^{m+1}])).obj (-)` to a coefficient short exact
sequence `T : 0 → A → B → C → 0` gives a short exact sequence
`0 → Xᵐ(A) → Xᵐ(B) → Xᵐ(C) → 0`.  The three maps are the degree-`m` components of
`standardCochainMap` on `T.f` / `T.g` and the compatibility `f ≫ g = 0` follows from
functoriality of `standardCochainMap` (`standardCochainMap_comp`,
`standardCochainMap_zero`).  The exactness holds because the degree-`m` bar-resolution
term `k[G^{m+1}] = Rep.ofMulAction k G (Fin (m+1) → G)` is free (projective), hence
internally projective, so `Rep.ihom (k[G^{m+1}])` is an exact functor.  The proof is
deferred to `foundations-8-3-4-1-3-3-1-5-1-2-1`, which supplies the
`InternallyProjective (k[G^{m+1}])` / exactness ingredient. -/
theorem standardCochain_termwise_shortExact (hT : T.ShortExact) (m : ℕ) :
    (ShortComplex.mk ((standardCochainMap T.f).f m) ((standardCochainMap T.g).f m)
      (by rw [← HomologicalComplex.comp_f, ← standardCochainMap_comp, T.zero,
            standardCochainMap_zero, HomologicalComplex.zero_f])).ShortExact := by
  -- The degree-`m` term `X = k[G^{m+1}]` of the bar resolution.
  set X : Rep k G := (Rep.standardComplex k G).X m with hX
  -- `X.V ≅ (Fin (m+1) → G) →₀ k` (via `Rep.standardComplex.xIso`) is free, hence projective.
  have : Module.Projective k X.V :=
    Module.Projective.of_equiv'
      (((forget₂ (Rep k G) (ModuleCat k)).mapIso
        (Rep.standardComplex.xIso k G m)).toLinearEquiv.symm)
  -- so `X` is internally projective.
  have : CategoryTheory.InternallyProjective X := internallyProjective_of_projective X
  -- `Rep.ihom X` is a right adjoint, so it preserves all limits (hence monos and kernels)…
  have : PreservesLimitsOfSize.{u, u} (Rep.ihom X) :=
    (CategoryTheory.ihom.adjunction X).rightAdjoint_preservesLimits
  -- …is additive (preserves zero morphisms)…
  have : (Rep.ihom X).Additive :=
    Adjunction.right_adjoint_additive (CategoryTheory.ihom.adjunction X)
  -- …and preserves epimorphisms by internal projectivity, hence preserves homology.
  have : (Rep.ihom X).PreservesEpimorphisms :=
    CategoryTheory.InternallyProjective.preserves_epi X
  have : (Rep.ihom X).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  have := hT.mono_f
  have := hT.epi_g
  -- The given short complex is defeq to `T.map (Rep.ihom X)`, closed by `ShortExact.map`.
  exact hT.map (Rep.ihom X)

variable (H : Subgroup G)

-- blueprint.tex foundations:cor ("Build" remark) / foundations:acyclic-resolution
/-- **Termwise short-exactness (H-side, restricted).**  Applying the exact functor
`Rep.resFunctor H.subtype` to the `G`-side termwise short exact sequence
`standardCochain_termwise_shortExact` gives the termwise short-exactness for the
restricted resolution used by the `H`-side `AcyclicResolutionSES`.  The maps are the
degree-`m` components of `standardCochainMapRes H` on `T.f` / `T.g`.  Restriction is
exact (Mathlib's `Rep.instPreservesLimitsResFunctor` / `Rep.instPreservesColimitsResFunctor`),
so `ShortComplex.ShortExact.map_of_exact` applies. -/
theorem standardCochain_termwise_shortExact_res (hT : T.ShortExact) (m : ℕ) :
    (ShortComplex.mk ((standardCochainMapRes H T.f).f m) ((standardCochainMapRes H T.g).f m)
      (by rw [← HomologicalComplex.comp_f, ← standardCochainMapRes_comp, T.zero,
            standardCochainMapRes_zero, HomologicalComplex.zero_f])).ShortExact :=
  (standardCochain_termwise_shortExact hT m).map_of_exact (Rep.resFunctor H.subtype)

end TermwiseShortExact

/-! ## The standard resolution `X^•(G, A)` as an acyclic resolution of `A` over `G`

This packages the standard resolution `0 → A → X^0 → X^1 → ⋯` (from
`StandardResolution.lean`) as an `AcyclicResolution A` in the sense of
`AcyclicResolution.lean`, then specialises the acyclic-resolution isomorphism
`Hⁿ(G, A) ≅ Hⁿ((X^•)^G)`.  The exactness fields are the honest exactness theorems
`standardAug_comp_d`, `standardAug_mono`, `standardAugShortComplex_exact` and
`standardCochain_exactAt` of `StandardResolution.lean`; the acyclicity field is the
`G`-acyclicity of each term `X^n = Map(G^{n+1}, A)` (an induced module). -/

-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic (Prop. 1.10)
/-- **The standard-resolution terms are induced.** The degree-`m` term
`X^m = (Rep.ihom (k[G^{m+1}])).obj A = Map(G^{m+1}, A)` (with `k[G^{m+1}] =
Rep.ofMulAction k G (Fin (m+1) → G)`, `X^m` defeq the internal hom into `A`) is an
induced `G`-module, `X^m ≅ Ind_G(W)` with `W = Map(G^m, A)` carrying the
pointwise `A`-action (trivial on the `G^m`-argument).

Concretely, the free (diagonal) `G`-set `G^{m+1}` splits `G`-equivariantly as
`G × G^m`, `v ↦ (v 0, i ↦ (v 0)⁻¹ · v i.succ)` with inverse
`(σ, w) ↦ Fin.cons σ (i ↦ σ · w i)`; currying `Map(G × G^m, A) ≅ Map(G, Map(G^m, A))`
turns the (untwisted) diagonal action into the `Ind_G` action, exhibiting
`Map(G^{m+1}, A) ≅ Ind_G(Map(G^m, A))`. The underlying `k`-module identification
`Hom_k(k[G^{m+1}], A) ≅ Map(G^{m+1}, A)` is `Finsupp.llift` (the free basis).
-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic (Prop. 1.10) -/
theorem isInduced_ihom_standardX (A : Rep.{u} k G) (m : ℕ) :
    IsInduced ((Rep.ihom (Rep.ofMulAction k G (Fin (m + 1) → G))).obj A) := by
  classical
  set X : Rep k G := Rep.ofMulAction k G (Fin (m + 1) → G) with hX
  -- `W = Map(G^m, A)` with the pointwise `A`-action (trivial on the `G^m`-argument).
  let Wρ : Representation k G ((Fin m → G) → A.V) :=
    { toFun := fun g =>
        { toFun := fun φ i => A.ρ g (φ i)
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp }
      map_one' := by ext φ i; simp
      map_mul' := fun g h => by ext φ i; simp }
  let W : Rep k G := Rep.of Wρ
  refine ⟨W, ⟨?_⟩⟩
  -- The packing/unpacking `G`-set bijection `G × G^m ≅ G^{m+1}`.
  set pk : G → (Fin m → G) → (Fin (m + 1) → G) :=
    fun σ w => Fin.cons σ (fun i => σ * w i) with hpk
  -- Forward `k`-linear map `Hom_k(k[G^{m+1}], A) → Map(G, Map(G^m, A))`.
  let toF : (X.V →ₗ[k] A.V) →ₗ[k] (G → (Fin m → G) → A.V) :=
    { toFun := fun φ σ w => φ (MonoidAlgebra.single (pk σ w) 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Backward map, via `Finsupp.llift` (evaluate a hom on the free basis).
  let Ymap : (G → (Fin m → G) → A.V) →ₗ[k] ((Fin (m + 1) → G) → A.V) :=
    { toFun := fun y v => y (v 0) (fun i => (v 0)⁻¹ * v i.succ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let invF : (G → (Fin m → G) → A.V) →ₗ[k] (X.V →ₗ[k] A.V) :=
    LinearMap.lcomp k A.V (MonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ
      (Finsupp.llift A.V k k (Fin (m + 1) → G)).toLinearMap ∘ₗ Ymap
  -- The underlying `k`-linear equivalence.
  let E : (X.V →ₗ[k] A.V) ≃ₗ[k] (G → (Fin m → G) → A.V) :=
    LinearEquiv.ofLinearMap toF invF
      (by
        refine LinearMap.ext fun y => ?_
        funext σ w
        rw [LinearMap.comp_apply]
        simp only [invF, LinearMap.comp_apply, LinearMap.lcomp_apply']
        change (Finsupp.llift A.V k k (Fin (m + 1) → G) (Ymap y))
              (Finsupp.single (pk σ w) 1) = y σ w
        rw [Finsupp.llift_apply, Finsupp.lift_apply,
          Finsupp.sum_single_index (by simp), one_smul]
        change y ((pk σ w) 0) (fun i => ((pk σ w) 0)⁻¹ * (pk σ w) i.succ) = y σ w
        rw [hpk]
        simp only [Fin.cons_zero, Fin.cons_succ, inv_mul_cancel_left])
      (by
        refine LinearMap.ext fun φ => ?_
        have hY : Ymap (toF φ) = fun v => φ (MonoidAlgebra.single v 1) := by
          funext v
          change φ (MonoidAlgebra.single (pk (v 0) (fun i => (v 0)⁻¹ * v i.succ)) 1)
              = φ (MonoidAlgebra.single v 1)
          congr 2
          funext j
          refine Fin.cases ?_ (fun i => ?_) j
          · rw [hpk]; simp [Fin.cons_zero]
          · rw [hpk]; simp [Fin.cons_succ, mul_inv_cancel_left]
        rw [LinearMap.comp_apply]
        simp only [invF, LinearMap.comp_apply, LinearMap.lcomp_apply']
        change ((Finsupp.llift A.V k k (Fin (m + 1) → G)) (Ymap (toF φ))).comp
            (MonoidAlgebra.coeffLinearEquiv k).toLinearMap = φ
        rw [hY]
        have hsymm : (fun v => φ (MonoidAlgebra.single v 1))
            = (Finsupp.llift A.V k k (Fin (m + 1) → G)).symm
                (φ.comp (MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap) := by
          funext v; rw [Finsupp.llift_symm_apply]; rfl
        rw [hsymm, LinearEquiv.apply_symm_apply]
        exact LinearMap.ext fun a => rfl)
  refine Rep.mkIso (Representation.Equiv.mk E ?_)
  intro g
  refine LinearMap.ext fun φ => ?_
  funext σ w
  -- Reduce both sides to `A.ρ g (φ (single (pk (g⁻¹σ) w) 1))`.
  have hE : ∀ (x : X.V →ₗ[k] A.V) (s : G) (u : Fin m → G),
      E x s u = x (MonoidAlgebra.single (pk s u) 1) := fun _ _ _ => rfl
  -- The `G`-set identity `g⁻¹ • pk σ w = pk (g⁻¹σ) w`.
  have hidx : (g⁻¹ • pk σ w : Fin (m + 1) → G) = pk (g⁻¹ * σ) w := by
    funext j
    change g⁻¹ • (pk σ w j) = pk (g⁻¹ * σ) w j
    rw [smul_eq_mul, hpk]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [Fin.cons_zero]
    · simp [Fin.cons_succ, mul_assoc]
  change (E (((Rep.ihom X).obj A).ρ g φ)) σ w = (indRep W g (E φ)) σ w
  refine (hE _ σ w).trans ?_
  change A.ρ g (φ (X.ρ g⁻¹ (MonoidAlgebra.single (pk σ w) 1))) = _
  have hXρ : X.ρ g⁻¹ (MonoidAlgebra.single (pk σ w) 1)
      = MonoidAlgebra.single (pk (g⁻¹ * σ) w) 1 := by
    rw [Representation.ofMulAction_single, hidx]
  rw [hXρ]
  -- RHS: `indRep W g (E φ) σ w = A.ρ g ((E φ) (g⁻¹σ) w) = A.ρ g (φ (single (pk (g⁻¹σ) w) 1))`.
  rw [indRep_apply]
  change A.ρ g (φ (MonoidAlgebra.single (pk (g⁻¹ * σ) w) 1)) = A.ρ g ((E φ) (g⁻¹ * σ) w)
  rw [hE]

-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic (Prop. 1.10)
/-- **`G`-acyclicity of the standard-resolution terms.** Each `X^n = Map(G^{n+1}, A)`
is a (co)induced `G`-module, hence cohomologically trivial: `Hⁿ⁺¹(G, X^n) = 0`.
Proved by identifying `X^n` as an induced module (`isInduced_ihom_standardX`) and
applying `isZero_groupCohomology_of_isInduced` (`CFT/Foundations/Induced.lean`). -/
theorem isZero_groupCohomology_standardCochain (A : Rep.{u} k G) (m n : ℕ) :
    Limits.IsZero (groupCohomology ((standardCochain A).X m) (n + 1)) := by
  rw [standardCochain_X]
  exact isZero_groupCohomology_of_isInduced (isInduced_ihom_standardX A m) n

-- blueprint.tex foundations:cor ("Build" remark) / foundations:ind-acyclic (Prop. 1.10)
/-- **`H`-acyclicity of the standard-resolution terms** (subgroup form). For every
subgroup `H ⊆ G`, the restriction `Res^G_H X^m` of each induced term is
`H`-cohomologically trivial: `Hⁿ⁺¹(H, Res^G_H X^m) = 0`. Consumed by the
`resHAcyclicResolution` datum (child `foundations-8-3-4-1-1-2-2`). Proof: `X^m` is
induced (`isInduced_ihom_standardX`); apply `isZero_groupCohomology_res_of_isInduced`
(subgroup-stability of induced modules, `CFT/Foundations/Induced.lean`). -/
theorem isZero_groupCohomology_res_standardCochain (A : Rep.{u} k G) (H : Subgroup G)
    (m n : ℕ) :
    Limits.IsZero (groupCohomology (Rep.res H.subtype ((standardCochain A).X m)) (n + 1)) := by
  rw [standardCochain_X]
  exact isZero_groupCohomology_res_of_isInduced (isInduced_ihom_standardX A m) H n

-- blueprint.tex foundations:cor ("Build" remark) / foundations:acyclic-resolution
/-- The standard resolution `X^•(G, A)` regarded as an **acyclic resolution of `A`
over `G`**.  Its underlying complex is `standardCochain A`, its augmentation is
`standardAug A`, its exactness fields are the honest exactness theorems of
`StandardResolution.lean`, and its acyclicity field is
`isZero_groupCohomology_standardCochain`. -/
@[implicit_reducible]
noncomputable def stdAcyclicResolution (A : Rep k G) : AcyclicResolution A where
  Y := standardCochain A
  aug := standardAug A
  aug_comp := standardAug_comp_d A
  aug_mono := standardAug_mono A
  exact_zero := standardAugShortComplex_exact A
  exact_succ := fun m => standardCochain_exactAt A (m + 1) (by omega)
  acyclic := fun m n => isZero_groupCohomology_standardCochain A m n

/-- The augmentation of `stdAcyclicResolution A` is `standardAug A`. -/
@[simp] theorem stdAcyclicResolution_aug (A : Rep k G) :
    (stdAcyclicResolution A).aug = standardAug A := rfl

-- blueprint.tex foundations:cor ("Build" remark) / foundations:acyclic-resolution
/-- The **`G`-side acyclic-resolution isomorphism** `Hⁿ(G, A) ≅ Hⁿ((X^•)^G)`,
obtained by specialising `AcyclicResolution.acyclicResolutionCohomologyIso` to
`stdAcyclicResolution A`.  The right-hand fixed-point complex
`(stdAcyclicResolution A).fixedPoints` is `(X^•)^G` (`Rep.invariantsFunctor k G`
applied termwise). -/
noncomputable def stdAcyclicResolutionCohomologyIso (A : Rep k G) (n : ℕ) :
    groupCohomology A n ≅ (stdAcyclicResolution A).fixedPoints.homology n :=
  acyclicResolutionCohomologyIso (stdAcyclicResolution A) n

-- blueprint.tex foundations:cor ("Build" remark) / foundations:dim-shift (Prop.)
/-- The composite of `standardCochainMap` on the two maps of the dimension-shift SES
vanishes, by functoriality (`standardCochainMap_comp`), the SES's `f ≫ g = 0`
(`(shiftUpShortComplex A).zero`) and `standardCochainMap_zero`. -/
theorem stdShiftUp_standardCochainMap_comp (A : Rep k G) :
    standardCochainMap (shiftUpShortComplex A).f
        ≫ standardCochainMap (shiftUpShortComplex A).g = 0 :=
  calc standardCochainMap (shiftUpShortComplex A).f ≫ standardCochainMap (shiftUpShortComplex A).g
      = standardCochainMap ((shiftUpShortComplex A).f ≫ (shiftUpShortComplex A).g) :=
        (standardCochainMap_comp _ _).symm
    _ = standardCochainMap 0 := by rw [(shiftUpShortComplex A).zero]
    _ = 0 := standardCochainMap_zero _ _

-- blueprint.tex foundations:cor ("Build" remark) / foundations:dim-shift (Prop.)
/-- **The `G`-side `AcyclicResolutionSES` for the dimension-shift SES.**  The
coefficient short exact sequence `0 → A → Ind_G(A) → A₁ → 0`
(`shiftUpShortComplex A` / `shiftUpShortComplex_shortExact A`) is resolved termwise
by the standard resolution: `R₁ = stdAcyclicResolution A`,
`R₂ = stdAcyclicResolution (Ind_G A)`, `R₃ = stdAcyclicResolution A₁`, with chain
maps `standardCochainMap (shiftUpShortComplex A).f` / `.g`.  The `f ≫ g = 0` field
is functoriality (`standardCochainMap_comp`, `.zero`, `standardCochainMap_zero`);
termwise short-exactness is `standardCochain_termwise_shortExact`; augmentation
compatibility is `standardAug_naturality`.  By construction `R₁ = stdAcyclicResolution A`
and `R₃ = stdAcyclicResolution (shiftUp A)`, so the corresponding
`acyclicResolutionCohomologyIso` are definitionally `stdAcyclicResolutionCohomologyIso`. -/
@[implicit_reducible]
noncomputable def stdShiftUpAcyclicResolutionSES (A : Rep k G) :
    AcyclicResolutionSES (k := k) (G := G) where
  X := shiftUpShortComplex A
  hX := shiftUpShortComplex_shortExact A
  -- Use the SES's own object projections `X.X₁/X.X₂/X.X₃` so that the field types
  -- match the chain maps `standardCochainMap X.f/X.g` syntactically (avoiding a heavy
  -- `whnf` unification through the `standardCochain` functor).  These are
  -- definitionally `stdAcyclicResolution A`, `... (Ind_G A)`, `... (shiftUp A)`
  -- (`X.X₁ ≡ A`, `X.X₃ ≡ shiftUp A`), as child `-5` requires.
  R₁ := stdAcyclicResolution (shiftUpShortComplex A).X₁
  R₂ := stdAcyclicResolution (shiftUpShortComplex A).X₂
  R₃ := stdAcyclicResolution (shiftUpShortComplex A).X₃
  f := standardCochainMap (shiftUpShortComplex A).f
  g := standardCochainMap (shiftUpShortComplex A).g
  fg := stdShiftUp_standardCochainMap_comp A
  termwise_shortExact := fun m =>
    standardCochain_termwise_shortExact (shiftUpShortComplex_shortExact A) m
  aug_compat_f := standardAug_naturality (shiftUpShortComplex A).f
  aug_compat_g := standardAug_naturality (shiftUpShortComplex A).g

/-! ## The `H`-side: `Res^G_H` of `X^•(G, A)` as an acyclic resolution over `H`

Mirrors the `G`-side above over an open (finite-index) subgroup `H ⊆ G`.  The
underlying complex is `X^•(G, A)` restricted along `H.subtype` via the exact
functor `Rep.resFunctor H.subtype`, whose honest `G`-exactness data are
transported along that functor: restriction preserves `Mono`,
`ShortComplex.Exact` and `ExactAt` because it preserves finite limits and
colimits (Mathlib's `Rep.instPreservesLimitsResFunctor`,
`Rep.instPreservesColimitsResFunctor`), hence homology
(`Functor.preservesHomologyOfExact`). -/

-- Transport of `ExactAt` along a homology-preserving functor.
/-- If a functor `F` preserves homology, it sends `ExactAt` points of a
homological complex to `ExactAt` points of the image complex.  This is the
termwise exactness transport used to build the `H`-side resolution: applying
`Rep.resFunctor H.subtype` to the exact standard resolution keeps it exact. -/
lemma exactAt_mapHomologicalComplex {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] {ι : Type*} {c : ComplexShape ι}
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    {K : HomologicalComplex C c} {i j l : ι}
    (hi : c.prev j = i) (hl : c.next j = l) (h : K.ExactAt j) :
    ((F.mapHomologicalComplex c).obj K).ExactAt j := by
  rw [K.exactAt_iff' i j l hi hl] at h
  rw [((F.mapHomologicalComplex c).obj K).exactAt_iff' i j l hi hl]
  exact h.map F

section ResH

variable (A : Rep k G) (H : Subgroup G)

-- blueprint.tex foundations:cor ("Build" remark) / foundations:acyclic-resolution
/-- The restriction `Res^G_H X^•(G, A)` of the standard resolution, regarded as an
**acyclic resolution of `Res^G_H A` over `H`**.  Its underlying complex is
`X^•(G, A)` restricted along `H.subtype`, i.e.
`((Rep.resFunctor H.subtype).mapHomologicalComplex _).obj (standardCochain A)`.
All exactness data are honest: the augmentation, its `Mono`ness, the
augmentation-seam exactness and every interior exactness are transported from the
`G`-exactness theorems of `StandardResolution.lean` along the exact functor
`Rep.resFunctor H.subtype` (which preserves `Mono`, `ShortComplex.Exact` and
`ExactAt`).  The acyclicity field is `isZero_groupCohomology_res_standardCochain`
(child `foundations-8-3-4-1-1-2-1`). -/
@[implicit_reducible]
noncomputable def resHAcyclicResolution : AcyclicResolution (Rep.res H.subtype A) where
  Y := ((Rep.resFunctor H.subtype).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (standardCochain A)
  aug := (Rep.resFunctor H.subtype).map (standardAug A)
  aug_comp := ((standardAugShortComplex A).map (Rep.resFunctor H.subtype)).zero
  aug_mono := by
    have := standardAug_mono A
    exact (Rep.resFunctor H.subtype).map_mono (standardAug A)
  exact_zero := standardAugShortComplex_exact A |>.map (Rep.resFunctor H.subtype)
  exact_succ := fun m =>
    exactAt_mapHomologicalComplex (Rep.resFunctor H.subtype)
      (i := m) (j := m + 1) (l := m + 2) (by simp) (by simp)
      (standardCochain_exactAt A (m + 1) (by omega))
  acyclic := fun m n => isZero_groupCohomology_res_standardCochain A H m n

/-- The augmentation of `resHAcyclicResolution A H` is the restriction of
`standardAug A`. -/
@[simp] theorem resHAcyclicResolution_aug :
    (resHAcyclicResolution A H).aug = (Rep.resFunctor H.subtype).map (standardAug A) := rfl

-- blueprint.tex foundations:cor ("Build" remark) / foundations:acyclic-resolution
/-- The **`H`-side acyclic-resolution isomorphism** `Hⁿ(H, Res^G_H A) ≅
Hⁿ((X^•)^H)`, obtained by specialising
`AcyclicResolution.acyclicResolutionCohomologyIso` to `resHAcyclicResolution A H`.
The right-hand fixed-point complex `(resHAcyclicResolution A H).fixedPoints` is
`(X^•)^H` (`Rep.invariantsFunctor k H` applied termwise to the restriction). -/
noncomputable def resHAcyclicResolutionCohomologyIso (n : ℕ) :
    groupCohomology (Rep.res H.subtype A) n ≅
      (resHAcyclicResolution A H).fixedPoints.homology n :=
  acyclicResolutionCohomologyIso (resHAcyclicResolution A H) n

end ResH

section NormMaps
variable (H : Subgroup G) [Finite (G ⧸ H)] (A : Rep k G)

/-! ## The fixed-point (invariants) complexes of `X^•` -/

-- blueprint.tex foundations:cor ("Build" remark: `(X^•)^H`)
/-- The **`H`-fixed-point complex** `(X^•)^H` of the standard resolution, obtained
by applying the `H`-invariants of the restriction, `Rep.resFunctor H.subtype ⋙
Rep.invariantsFunctor k H`, termwise to `X^•(G, A) = standardCochain A`.

Defined **directly** as `(resHAcyclicResolution A H).fixedPoints` (the invariants of
the restricted standard resolution) rather than as a free-standing composite-functor
complex.  This makes it *definitionally identical* (by a structure projection of
`resHAcyclicResolution`) to the resolution fixed points appearing as the (co)domain of
the connecting maps `AcyclicResolutionSES.δ_fp`, so with `resHAcyclicResolution` marked
locally irreducible every `δ_fp ≫ standardNormHomologyMap` junction in the δ-square
paste of `standardNormCohomologyMap_comm_δ` reduces by cheap congruence on the
coefficient argument instead of the multi-million-heartbeat
`mapHomologicalComplex (F ⋙ G) ≡ F.mapHC ⋙ G.mapHC` `whnf`. -/
@[implicit_reducible]
noncomputable def standardFixedPointsH : CochainComplex (ModuleCat k) ℕ :=
  (resHAcyclicResolution A H).fixedPoints

-- blueprint.tex foundations:cor ("Build" remark: `(X^•)^G`)
/-- The **`G`-fixed-point complex** `(X^•)^G` of the standard resolution, obtained
by applying `Rep.invariantsFunctor k G` termwise to `X^•(G, A) = standardCochain A`.
-/
@[implicit_reducible]
noncomputable def standardFixedPointsG : CochainComplex (ModuleCat k) ℕ :=
  (stdAcyclicResolution A).fixedPoints

/-! ## The termwise norm and the assembled chain map -/

attribute [local instance] Fintype.ofFinite in
-- blueprint.tex foundations:cor ("Build" remark: termwise `N_{G/H} : (X^n)^H → (X^n)^G`)
/-- The **termwise norm** `N_{G/H} : (X^n)^H → (X^n)^G` on the degree-`n` term
`X^n = Map(G^{n+1}, A)` of the standard resolution, induced by
`x ↦ Σ_{c ∈ H \ G} c̄⁻¹ · x` via `corNorm` applied to the `Rep k G`-object
`(standardCochain A).X n`. -/
noncomputable def standardNorm (n : ℕ) :
    (standardFixedPointsH H A).X n ⟶ (standardFixedPointsG A).X n :=
  ModuleCat.ofHom (corNorm ((standardCochain A).X n) H)

-- blueprint.tex foundations:cor ("Build" remark: the chain map `(X^•)^H → (X^•)^G`)
/-- The **norm chain map** `N_{G/H} : (X^•)^H → (X^•)^G` on the fixed-point
complexes, assembled from the termwise norms `standardNorm`.  It is obtained from
the natural transformation `corNormNat` by `NatTrans.mapHomologicalComplex`, so the
`commutes with d` condition holds by naturality of the norm (`corNorm_naturality`)
— no deferral is needed. -/
noncomputable def standardNormChainMap :
    standardFixedPointsH H A ⟶ standardFixedPointsG A :=
  -- `standardFixedPointsH/G` are the resolution fixed points; the body is the composite
  -- functor `(resFunctor ⋙ invariantsFunctor).mapHC`, so its (co)domain is bridged to the
  -- nested form by `mapHomologicalComplex_comp` — one heavier defeq check, isolated here.
  (NatTrans.mapHomologicalComplex (corNormNat H) (ComplexShape.up ℕ)).app
    (standardCochain A)

/-- The degree-`n` component of `standardNormChainMap` is the termwise norm
`standardNorm`. -/
@[simp]
theorem standardNormChainMap_f (n : ℕ) :
    (standardNormChainMap H A).f n = standardNorm H A n :=
  rfl

attribute [local instance] Fintype.ofFinite in
/-- The termwise norm `standardNorm` is `corNorm` on the degree-`n` term. -/
theorem standardNorm_eq (n : ℕ) :
    standardNorm H A n = ModuleCat.ofHom (corNorm ((standardCochain A).X n) H) :=
  rfl

/-! ## The induced map on homology -/

-- blueprint.tex foundations:cor ("Build" remark: induced map `H^n((X^•)^H) → H^n((X^•)^G)`)
/-- The **map on homology** `H^n((X^•)^H) → H^n((X^•)^G)` induced by the norm
chain map `standardNormChainMap`.  This is the map the corestriction agreement
statement (child `foundations-8-3-4-1-2`) compares to `cor` through the
acyclic-resolution isomorphisms of child `foundations-8-3-4-1-1-2`. -/
noncomputable def standardNormHomologyMap (n : ℕ) :
    (standardFixedPointsH H A).homology n ⟶ (standardFixedPointsG A).homology n :=
  HomologicalComplex.homologyMap (standardNormChainMap H A) n

end NormMaps

section AuxAgreement
open CategoryTheory.Limits

variable {A : Rep k G} (R : AcyclicResolution A)

-- blueprint.tex foundations:acyclic-resolution (degree-0 base iso through the augmentation)
/-- **Key degree-0 identity for `fixedPointsHomologyZeroIso`.** Post-composing the
degree-0 base isomorphism `fixedPointsHomologyZeroIso` with the invariants image of
the augmentation `F(aug) : F(A) → F(Y⁰)` (`F = Rep.invariantsFunctor k G`) recovers
the canonical inclusion `iCycles 0 : cycles → F(Y⁰)`.  Concretely: through the base
iso the degree-0 cycles are `F(ker d⁰)`, and the augmentation identifies `ker d⁰ ≅ A`
(`augKernelIso`), so `augKernelIso.hom ≫ aug = kernel.ι d⁰`.  This is the heart of
the naturality of `fixedPointsHomologyZeroIso` through any degree-0 map that commutes
with the augmentation.  It is the same statement as
`AcyclicResolution.homologyπ_fixedPointsHomologyZeroIso_hom_aug`, which proves it. -/
private lemma homologyπ_fixedPointsHomologyZeroIso_hom_aug :
    R.fixedPoints.homologyπ 0 ≫ R.fixedPointsHomologyZeroIso.hom ≫
      (Rep.invariantsFunctor k G).map R.aug = R.fixedPoints.iCycles 0 :=
  AcyclicResolution.homologyπ_fixedPointsHomologyZeroIso_hom_aug R

end AuxAgreement

/-! ## The corestriction agreement (`foundations:cor`, "Build" remark)

The explicit coset corestriction `cor A H n` and the norm-on-standard-resolution
map `standardNormHomologyMap H A n` agree once both are transported through the
acyclic-resolution isomorphisms `resHAcyclicResolutionCohomologyIso` (H-side) and
`stdAcyclicResolutionCohomologyIso` (G-side).  Here the fixed-point complexes
`(resHAcyclicResolution A H).fixedPoints` / `(stdAcyclicResolution A).fixedPoints`
are definitionally `(X^•)^H = standardFixedPointsH H A` / `(X^•)^G =
standardFixedPointsG A`, so the norm homology map has the right (co)domain for the
square below. -/

section Agreement

variable (A : Rep k G) (H : Subgroup G) [Finite (G ⧸ H)]

attribute [local instance] Fintype.ofFinite in
-- blueprint.tex foundations:cor ("Build" remark: degree-0 value of the norm homology map)
/-- **Degree-0 norm homology map is the norm.** Transported through the degree-0
acyclic-resolution base isomorphisms `fixedPointsHomologyZeroIso` (which identify
the degree-0 homology of the fixed-point complexes `(X^•)^H`, `(X^•)^G` with the
invariants `(Res^G_H A)^H`, `Aᴳ`), the homology map `standardNormHomologyMap H A 0`
induced by the termwise norm coincides with the norm `N_{G/H} : (Res^G_H A)^H → Aᴳ`
(`corNorm`).  This is the degree-0 heart of the agreement square below: the norm
chain map is termwise `corNorm`, and `corNorm` is natural in the coefficient object
(`corNorm_naturality`), so it commutes with the augmentation/kernel identifications
used to build `fixedPointsHomologyZeroIso`.  The naturality proof of
`fixedPointsHomologyZeroIso` through the norm chain map is deferred to child
`foundations-8-3-4-1-3-1-1`. -/
theorem standardNormHomologyMap_zero_eq_corNorm :
    (resHAcyclicResolution A H).fixedPointsHomologyZeroIso.inv ≫
        standardNormHomologyMap H A 0 ≫
        (stdAcyclicResolution A).fixedPointsHomologyZeroIso.hom
      = ModuleCat.ofHom (corNorm A H) := by
  classical
  -- The norm chain map, re-typed as a morphism between the (definitionally equal)
  -- resolution fixed-point complexes, so that homology naturality and the base-iso
  -- identities `keyG`/`keyH` all live over the same complexes.
  let ψ : (resHAcyclicResolution A H).fixedPoints ⟶ (stdAcyclicResolution A).fixedPoints :=
    standardNormChainMap H A
  -- The invariants image of the `G`-augmentation `standardAug A`; it is a mono
  -- because `standardAug A` is mono and `invariantsFunctor k G` preserves limits.
  have : Mono (stdAcyclicResolution A).aug := by
    rw [stdAcyclicResolution_aug]; exact standardAug_mono A
  set m := (Rep.invariantsFunctor k G).map (stdAcyclicResolution A).aug with hm
  have : Mono m := by
    rw [hm]; exact (Rep.invariantsFunctor k G).map_mono _
  -- Degree-0 base-iso identities for the two resolutions.
  have keyG := homologyπ_fixedPointsHomologyZeroIso_hom_aug (stdAcyclicResolution A)
  rw [← hm] at keyG
  have keyH := homologyπ_fixedPointsHomologyZeroIso_hom_aug (resHAcyclicResolution A H)
  -- Naturality of the norm through the augmentation `standardAug A`.
  have hcompat := corNorm_naturality H (standardAug A)
  have hf0 : ψ.f 0 = ModuleCat.ofHom (corNorm ((standardCochain A).X 0) H) :=
    (standardNormChainMap_f H A 0).trans (standardNorm_eq H A 0)
  have hmeq : (Rep.invariantsFunctor k G).map (standardAug A) = m := by
    rw [hm, stdAcyclicResolution_aug]
  have hRHaug := resHAcyclicResolution_aug A H
  -- The key naturality square through the two base isos.
  have hE : HomologicalComplex.homologyMap ψ 0 ≫
        (stdAcyclicResolution A).fixedPointsHomologyZeroIso.hom
      = (resHAcyclicResolution A H).fixedPointsHomologyZeroIso.hom
          ≫ ModuleCat.ofHom (corNorm A H) := by
    apply (cancel_mono m).1
    apply (cancel_epi ((resHAcyclicResolution A H).fixedPoints.homologyπ 0)).1
    -- Left-hand side: through `keyG` and `cyclesMap`.
    have hLHS : (resHAcyclicResolution A H).fixedPoints.homologyπ 0 ≫
        (HomologicalComplex.homologyMap ψ 0 ≫
          (stdAcyclicResolution A).fixedPointsHomologyZeroIso.hom) ≫ m
        = (resHAcyclicResolution A H).fixedPoints.iCycles 0 ≫ ψ.f 0 := by
      rw [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc, keyG]
      exact HomologicalComplex.cyclesMap_i _ 0
    -- Right-hand side: through `keyH` and the norm naturality `hcompat`.
    -- `ofHom (corNorm A H) ≫ m` computed away from the base-iso codomain to avoid a
    -- motive-typing gap between `(invariantsFunctor k H).obj (Res A)` and
    -- `ModuleCat.of k (Res A).invariants`.
    have hcomp : ModuleCat.ofHom (corNorm A H) ≫ m
        = (Rep.invariantsFunctor k H).map (resHAcyclicResolution A H).aug ≫ ψ.f 0 := by
      rw [hf0, hRHaug, ← hmeq]; exact hcompat.symm
    have hRHS : (resHAcyclicResolution A H).fixedPoints.homologyπ 0 ≫
        ((resHAcyclicResolution A H).fixedPointsHomologyZeroIso.hom
            ≫ ModuleCat.ofHom (corNorm A H)) ≫ m
        = (resHAcyclicResolution A H).fixedPoints.iCycles 0 ≫ ψ.f 0 :=
      calc (resHAcyclicResolution A H).fixedPoints.homologyπ 0 ≫
            ((resHAcyclicResolution A H).fixedPointsHomologyZeroIso.hom
              ≫ ModuleCat.ofHom (corNorm A H)) ≫ m
          = (resHAcyclicResolution A H).fixedPoints.homologyπ 0 ≫
              (resHAcyclicResolution A H).fixedPointsHomologyZeroIso.hom ≫
                (ModuleCat.ofHom (corNorm A H) ≫ m) := by
            simp only [Category.assoc]
        _ = (resHAcyclicResolution A H).fixedPoints.homologyπ 0 ≫
              (resHAcyclicResolution A H).fixedPointsHomologyZeroIso.hom ≫
                ((Rep.invariantsFunctor k H).map (resHAcyclicResolution A H).aug ≫ ψ.f 0) :=
            congrArg (fun x => (resHAcyclicResolution A H).fixedPoints.homologyπ 0 ≫
              (resHAcyclicResolution A H).fixedPointsHomologyZeroIso.hom ≫ x) hcomp
        _ = (resHAcyclicResolution A H).fixedPoints.iCycles 0 ≫ ψ.f 0 :=
            congrArg (· ≫ ψ.f 0) keyH
    rw [hLHS]
    exact hRHS.symm
  -- Assemble the final identity from `hE`.
  have hfin := congrArg
    (fun x => (resHAcyclicResolution A H).fixedPointsHomologyZeroIso.inv ≫ x) hE
  exact hfin.trans (Iso.inv_hom_id_assoc _ _)

omit [Finite (G ⧸ H)] in
/-- The degree-`0` `H`-side acyclic-resolution isomorphism factors as
`groupCohomology.H0Iso ≪≫ fixedPointsHomologyZeroIso.symm` (the `0` branch of
`acyclicResolutionCohomologyIso`). -/
theorem resHAcyclicResolutionCohomologyIso_zero_hom :
    (resHAcyclicResolutionCohomologyIso A H 0).hom
      = (groupCohomology.H0Iso (Rep.res H.subtype A)).hom ≫
          (resHAcyclicResolution A H).fixedPointsHomologyZeroIso.inv := rfl

/-- The degree-`0` `G`-side acyclic-resolution isomorphism factors as
`groupCohomology.H0Iso ≪≫ fixedPointsHomologyZeroIso.symm` (the `0` branch of
`acyclicResolutionCohomologyIso`). -/
theorem stdAcyclicResolutionCohomologyIso_zero_hom :
    (stdAcyclicResolutionCohomologyIso A 0).hom
      = (groupCohomology.H0Iso A).hom ≫
          (stdAcyclicResolution A).fixedPointsHomologyZeroIso.inv := rfl

attribute [local instance] Fintype.ofFinite in
-- blueprint.tex foundations:cor ("Build" remark: agreement in degree 0, both sides = N_{G/H})
/-- **Corestriction agreement in degree 0.** The `n = 0` instance of the agreement
square `cor_eq_standardNormHomologyMap`: both sides equal the norm
`N_{G/H} : (Res^G_H A)^H → Aᴳ` (`corNorm`).  The degree-0 acyclic-resolution isos
factor as `groupCohomology.H0Iso ≪≫ fixedPointsHomologyZeroIso.symm`
(`acyclicResolutionCohomologyIso` at `0`); combining `cor_zero` (`cor A H 0` is the
norm through `H0Iso`) with `standardNormHomologyMap_zero_eq_corNorm` (the norm
homology map is the norm through `fixedPointsHomologyZeroIso`) closes the square. -/
theorem cor_eq_standardNormHomologyMap_zero :
    (resHAcyclicResolutionCohomologyIso A H 0).hom ≫ standardNormHomologyMap H A 0
      = cor A H 0 ≫ (stdAcyclicResolutionCohomologyIso A 0).hom := by
  have keyA := standardNormHomologyMap_zero_eq_corNorm A H
  have hcz := cor_zero A H
  have hR := resHAcyclicResolutionCohomologyIso_zero_hom A H
  have hG := stdAcyclicResolutionCohomologyIso_zero_hom A
  -- From `keyA`, cancelling the iso `fixedPointsHomologyZeroIso.hom`.
  have step1 : (resHAcyclicResolution A H).fixedPointsHomologyZeroIso.inv ≫
        standardNormHomologyMap H A 0
      = ModuleCat.ofHom (corNorm A H) ≫
          (stdAcyclicResolution A).fixedPointsHomologyZeroIso.inv := by
    exact (Iso.eq_comp_inv _).mpr ((Category.assoc _ _ _).trans keyA)
  -- From `cor_zero`, cancelling the iso `H0Iso.inv`.
  have step2 : cor A H 0 ≫ (groupCohomology.H0Iso A).hom
      = (groupCohomology.H0Iso (Rep.res H.subtype A)).hom ≫ ModuleCat.ofHom (corNorm A H) := by
    rw [← hcz, ← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have step2' : (groupCohomology.H0Iso (Rep.res H.subtype A)).hom ≫ ModuleCat.ofHom (corNorm A H)
      = cor A H 0 ≫ (groupCohomology.H0Iso A).hom := step2.symm
  -- Assemble with `congrArg` (avoids `rw` motive elaboration across the defeq between
  -- `(invariantsFunctor k H).obj (Res A)` and `ModuleCat.of k (Res A).ρ.invariants`).
  calc (resHAcyclicResolutionCohomologyIso A H 0).hom ≫ standardNormHomologyMap H A 0
      = ((groupCohomology.H0Iso (Rep.res H.subtype A)).hom ≫
          (resHAcyclicResolution A H).fixedPointsHomologyZeroIso.inv) ≫
          standardNormHomologyMap H A 0 := by rw [hR]
    _ = (groupCohomology.H0Iso (Rep.res H.subtype A)).hom ≫
          ((resHAcyclicResolution A H).fixedPointsHomologyZeroIso.inv ≫
            standardNormHomologyMap H A 0) := Category.assoc _ _ _
    _ = (groupCohomology.H0Iso (Rep.res H.subtype A)).hom ≫
          (ModuleCat.ofHom (corNorm A H) ≫
            (stdAcyclicResolution A).fixedPointsHomologyZeroIso.inv) :=
        congrArg (fun x => (groupCohomology.H0Iso (Rep.res H.subtype A)).hom ≫ x) step1
    _ = ((groupCohomology.H0Iso (Rep.res H.subtype A)).hom ≫ ModuleCat.ofHom (corNorm A H)) ≫
          (stdAcyclicResolution A).fixedPointsHomologyZeroIso.inv :=
        (Category.assoc _ _ _).symm
    _ = (cor A H 0 ≫ (groupCohomology.H0Iso A).hom) ≫
          (stdAcyclicResolution A).fixedPointsHomologyZeroIso.inv :=
        congrArg (fun x => x ≫ (stdAcyclicResolution A).fixedPointsHomologyZeroIso.inv) step2'
    _ = cor A H 0 ≫ ((groupCohomology.H0Iso A).hom ≫
          (stdAcyclicResolution A).fixedPointsHomologyZeroIso.inv) := Category.assoc _ _ _
    _ = cor A H 0 ≫ (stdAcyclicResolutionCohomologyIso A 0).hom := by rw [hG]

/-! ## δ-compatibility of the norm-induced map (`foundations:cor`, "Build" remark)

The norm-side map on group cohomology obtained by transporting
`standardNormHomologyMap` through the two acyclic-resolution isomorphisms
(`resHAcyclicResolutionCohomologyIso` on the `H`-side and
`stdAcyclicResolutionCohomologyIso` on the `G`-side) is a morphism of δ-functors:
it commutes with the connecting homomorphisms `δ = groupCohomology.δ` of the dimension-shift
SES `0 → A → Ind_G(A) → A₁ → 0` (`shiftUpShortComplex`).  This is the norm-side
counterpart of the corestriction δ-compatibility (`foundations-8-3-4-1-3-2`) and,
together with the degree-0 agreement (`foundations-8-3-4-1-3-1`), it feeds the
dimension-shifting proof of `cor_eq_standardNormHomologyMap`
(`foundations-8-3-4-1-3-4`). -/

-- blueprint.tex foundations:cor ("Build" remark: the norm-induced map on cohomology)
/-- The **norm-induced map on group cohomology**
`Hⁿ(H, Res^G_H A) → Hⁿ(G, A)`, obtained by transporting the norm homology map
`standardNormHomologyMap H A n` (on the fixed-point complexes) through the two
acyclic-resolution isomorphisms: `resHAcyclicResolutionCohomologyIso` identifies
`Hⁿ(H, Res^G_H A)` with `Hⁿ((X^•)^H)` and `stdAcyclicResolutionCohomologyIso`
identifies `Hⁿ(G, A)` with `Hⁿ((X^•)^G)`.  By the agreement statement
`cor_eq_standardNormHomologyMap` this equals `cor A H n`, but it is stated
intrinsically here so that its δ-compatibility can be proved on the
resolution/norm side. -/
@[implicit_reducible]
noncomputable def standardNormCohomologyMap (n : ℕ) :
    groupCohomology (Rep.res H.subtype A) n ⟶ groupCohomology A n :=
  (resHAcyclicResolutionCohomologyIso A H n).hom ≫ standardNormHomologyMap H A n
    ≫ (stdAcyclicResolutionCohomologyIso A n).inv

-- (δ-compatibility of `standardNormCohomologyMap` — `standardNormCohomologyMap_comm_δ`
-- — is stated and proved below, after the two `AcyclicResolutionSES` instances
-- `stdShiftUpAcyclicResolutionSES` / `resHShiftUpAcyclicResolutionSES` it consumes.)

-- blueprint.tex foundations:cor ("Build" remark) / foundations:acyclic-resolution
-- maxHeartbeats override retired (hygiene-heartbeats-27-3): builds green at the
-- 200000 default (measured by full-module rebuild); the former
-- `set_option maxHeartbeats 800000` for the `resFunctor`∘invariants tower is no
-- longer needed.
/-- **The `H`-side short exact sequence of acyclic resolutions for the
dimension-shift SES.**  Packages the restricted coefficient SES
`0 → Res^G_H A → Res^G_H Ind_G(A) → Res^G_H A₁ → 0`
(`shiftUpShortComplex_res_shortExact A H`, the image of `shiftUpShortComplex A`
under `Rep.resFunctor H.subtype`) together with the three restricted standard
resolutions `resHAcyclicResolution` of its terms into an `AcyclicResolutionSES`
over `↥H`.

The chain maps `f`, `g` are the `resFunctor`-images of `standardCochainMap` on
`(shiftUpShortComplex A).f` / `.g` (`standardCochainMapRes`, child `-1`); `fg`
follows from functoriality (`standardCochainMapRes_comp`/`_zero`) and
`(shiftUpShortComplex A).zero`; `termwise_shortExact` is
`standardCochain_termwise_shortExact_res` (child `-2`); and the two augmentation
compatibility squares are `standardAug_naturality_res` (child `-1`).

By construction `R₁ = resHAcyclicResolution A H` and
`R₃ = resHAcyclicResolution (shiftUp A) H`, so the associated
`AcyclicResolution.acyclicResolutionCohomologyIso`s of `R₁` / `R₃` are
definitionally `resHAcyclicResolutionCohomologyIso A H` /
`resHAcyclicResolutionCohomologyIso (shiftUp A) H`. -/
@[implicit_reducible]
noncomputable def resHShiftUpAcyclicResolutionSES :
    AcyclicResolutionSES (k := k) (G := (H : Subgroup G)) where
  X := (shiftUpShortComplex A).map (Rep.resFunctor H.subtype)
  hX := shiftUpShortComplex_res_shortExact A H
  -- The three resolutions are phrased on the `Xᵢ` *projections* of the coefficient
  -- SES so that each `Rᵢ.Y` is *syntactically* the (co)domain of `f`/`g` and each
  -- `Rᵢ`'s type is `AcyclicResolution X.Xᵢ` after unfolding the reducible `Rep.res`
  -- abbrev, avoiding expensive `whnf` defeq checks.  Since
  -- `(shiftUpShortComplex A).X₁ ≡ A`, `.X₂ ≡ Ind_G(A)` and
  -- `.X₃ ≡ shiftUp A` (all definitional), `acyclicResolutionCohomologyIso R₁`
  -- and `... R₃` are still definitionally `resHAcyclicResolutionCohomologyIso A H`
  -- and `resHAcyclicResolutionCohomologyIso (shiftUp A) H`.
  R₁ := resHAcyclicResolution (shiftUpShortComplex A).X₁ H
  R₂ := resHAcyclicResolution (shiftUpShortComplex A).X₂ H
  R₃ := resHAcyclicResolution (shiftUpShortComplex A).X₃ H
  f := standardCochainMapRes H (shiftUpShortComplex A).f
  g := standardCochainMapRes H (shiftUpShortComplex A).g
  fg := by
    -- Prove the equation on a freshly-stated goal (type-correct at `instances`
    -- transparency) and transport it back with `exact`, so `rw` never has to
    -- re-check the structure-field goal (whose `Rᵢ`/`X.map` mismatch is only
    -- resolvable at default transparency).
    have h : standardCochainMapRes H (shiftUpShortComplex A).f
          ≫ standardCochainMapRes H (shiftUpShortComplex A).g = 0 := by
      rw [← standardCochainMapRes_comp, (shiftUpShortComplex A).zero,
        standardCochainMapRes_zero]
    exact h
  termwise_shortExact := fun m =>
    standardCochain_termwise_shortExact_res H (shiftUpShortComplex_shortExact A) m
  aug_compat_f := standardAug_naturality_res H (shiftUpShortComplex A).f
  aug_compat_g := standardAug_naturality_res H (shiftUpShortComplex A).g

/-! ## δ-naturality of the two `AcyclicResolutionSES` instances and the closing
compatibility square for `standardNormCohomologyMap_comm_δ`. -/

-- blueprint.tex foundations:cor ("Build" remark) / foundations:acyclic-resolution
/-- **G-side δ-naturality corollary.**  Instantiation of
`AcyclicResolutionSES.δ_naturality` at `stdShiftUpAcyclicResolutionSES A`, with the
branch isos rewritten as `stdAcyclicResolutionCohomologyIso` (definitionally the
`acyclicResolutionCohomologyIso` of the SES's `R₁ = stdAcyclicResolution A` /
`R₃ = stdAcyclicResolution (shiftUp A)`, per child `-3`). -/
theorem stdShiftUp_δ_naturality (n : ℕ) :
    groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl
        ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).hom
      = (stdAcyclicResolutionCohomologyIso (shiftUp A) n).hom
        ≫ (stdShiftUpAcyclicResolutionSES A).δ_fp n (n + 1) rfl :=
  (stdShiftUpAcyclicResolutionSES A).δ_naturality n

-- blueprint.tex foundations:cor ("Build" remark) / foundations:acyclic-resolution
omit [Finite (G ⧸ H)] in
/-- **H-side δ-naturality corollary.**  Instantiation of
`AcyclicResolutionSES.δ_naturality` at `resHShiftUpAcyclicResolutionSES A H`.

Stated in the SES-*native* iso form `acyclicResolutionCohomologyIso
(resHShiftUpAcyclicResolutionSES A H).R₁ / .R₃`, which are **definitionally**
`resHAcyclicResolutionCohomologyIso A H` / `resHAcyclicResolutionCohomologyIso
(shiftUp A) H` (per child `-4`: `R₁ = resHAcyclicResolution A H`,
`R₃ = resHAcyclicResolution (shiftUp A) H`).  The native form is used so the
statement type-checks cheaply: restating it directly against
`resHAcyclicResolutionCohomologyIso` forces an extremely expensive `whnf` through
the `resFunctor`∘invariants tower (unfolding `resHShiftUpAcyclicResolutionSES`
to extract `R₁`), which exceeds even 4×10⁶ heartbeats.  The definitional bridge to
`resHAcyclicResolutionCohomologyIso` is left to the consumer (child `-5-1`). -/
theorem resHShiftUp_δ_naturality (n : ℕ) :
    groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) n (n + 1) rfl
        ≫ (acyclicResolutionCohomologyIso (resHShiftUpAcyclicResolutionSES A H).R₁
              (n + 1)).hom
      = (acyclicResolutionCohomologyIso (resHShiftUpAcyclicResolutionSES A H).R₃ n).hom
        ≫ (resHShiftUpAcyclicResolutionSES A H).δ_fp n (n + 1) rfl :=
  (resHShiftUpAcyclicResolutionSES A H).δ_naturality n

-- blueprint.tex foundations:cor ("Build" remark: norm-side fixed-point δ-square)
/-- **Fixed-point-side δ-compatibility of the norm homology map.**  The termwise
norm chain map `standardNormChainMap` is a morphism of the two fixed-point short
exact sequences of resolutions (the `resFunctor`/invariants image of the
dimension-shift SES on the `H`-side and its invariants image on the `G`-side).
By naturality of the fixed-point connecting map `δ_fp`
(`HomologicalComplex.HomologySequence.δ_naturality`) applied to that morphism, the
induced homology map `standardNormHomologyMap` intertwines the two `δ_fp`s:

    δ_fp (H-side) ≫ N_{G/H}(A) = N_{G/H}(A₁) ≫ δ_fp (G-side).

The underlying morphism of short complexes has components the norm chain maps
`standardNormChainMap H A / H (Ind_G A) / H (shiftUp A)`; its `comm` squares are the
naturality of `corNorm` against the coefficient maps of `shiftUpShortComplex`.  Proof
deferred to child `foundations-8-3-4-1-3-3-1-5-1-5-1`. -/
theorem standardNorm_δ_fp_naturality (n : ℕ) :
    (resHShiftUpAcyclicResolutionSES A H).δ_fp n (n + 1) rfl
        ≫ standardNormHomologyMap H A (n + 1)
      = standardNormHomologyMap H (shiftUp A) n
        ≫ (stdShiftUpAcyclicResolutionSES A).δ_fp n (n + 1) rfl := by
  -- The termwise norm chain map is a morphism of the two fixed-point short exact
  -- sequences of resolutions.  Its components are the norm chain maps on the three
  -- terms of `shiftUpShortComplex`; the `comm` squares are the naturality of
  -- `corNormNat` (assembled by `NatTrans.mapHomologicalComplex`) against the
  -- coefficient chain maps `standardCochainMap (shiftUpShortComplex A).f / .g`.
  let φ : (resHShiftUpAcyclicResolutionSES A H).fixedPointsShortComplex ⟶
      (stdShiftUpAcyclicResolutionSES A).fixedPointsShortComplex :=
    { τ₁ := standardNormChainMap H (shiftUpShortComplex A).X₁
      τ₂ := standardNormChainMap H (shiftUpShortComplex A).X₂
      τ₃ := standardNormChainMap H (shiftUpShortComplex A).X₃
      comm₁₂ := by
        refine HomologicalComplex.hom_ext _ _ (fun m => ?_)
        exact (corNorm_naturality H ((standardCochainMap (shiftUpShortComplex A).f).f m)).symm
      comm₂₃ := by
        refine HomologicalComplex.hom_ext _ _ (fun m => ?_)
        exact (corNorm_naturality H ((standardCochainMap (shiftUpShortComplex A).g).f m)).symm }
  -- Naturality of the fixed-point connecting map `δ_fp = ShortComplex.ShortExact.δ`
  -- under `φ` (`HomologicalComplex.HomologySequence.δ_naturality`); `δ_fp` is exactly
  -- that `δ`, and `standardNormHomologyMap = homologyMap ∘ standardNormChainMap`.
  exact HomologicalComplex.HomologySequence.δ_naturality φ
    (resHShiftUpAcyclicResolutionSES A H).fixedPointsShortComplex_shortExact
    (stdShiftUpAcyclicResolutionSES A).fixedPointsShortComplex_shortExact n (n + 1) rfl

/-! ### Native-vs-`resH` cohomology-iso bridges

The `H`-side δ-naturality corollary `resHShiftUp_δ_naturality` is phrased with the
SES-native branch isos `acyclicResolutionCohomologyIso (resHShiftUpAcyclicResolutionSES
A H).R₁/.R₃`, which are *definitionally* `resHAcyclicResolutionCohomologyIso A H` /
`resHAcyclicResolutionCohomologyIso (shiftUp A) H` (since `R₁ = resHAcyclicResolution
A H`, `R₃ = resHAcyclicResolution (shiftUp A) H`).  The bridge `rfl`s below are proved
with `resHAcyclicResolution` *locally irreducible*, forcing the defeq to run by
*congruence* on the coefficient argument (`(shiftUpShortComplex A).X₁ ≡ A`, `.X₃ ≡
shiftUp A`) instead of unfolding the full `AcyclicResolution` structure (with all its
exactness proofs), which otherwise blows the heartbeat budget.  They are isolated in
their own section so the irreducibility does *not* leak into the assembly proof of
`standardNormCohomologyMap_comm_δ`, which needs `resHAcyclicResolution` /
`stdAcyclicResolution` reducible to reassociate the connecting maps. -/
section CohomologyIsoBridge
attribute [local irreducible] resHAcyclicResolution

-- blueprint.tex foundations:cor ("Build" remark) / foundations:acyclic-resolution
omit [Finite (G ⧸ H)] in
/-- Bridge: the `R₁`-branch native iso of `resHShiftUpAcyclicResolutionSES` equals
`resHAcyclicResolutionCohomologyIso A H`. -/
theorem resHShiftUpAcyclicResolutionSES_R₁_cohomologyIso_hom (m : ℕ) :
    (acyclicResolutionCohomologyIso (resHShiftUpAcyclicResolutionSES A H).R₁ m).hom
      = (resHAcyclicResolutionCohomologyIso A H m).hom := rfl

-- blueprint.tex foundations:cor ("Build" remark) / foundations:acyclic-resolution
omit [Finite (G ⧸ H)] in
/-- Bridge: the `R₃`-branch native iso of `resHShiftUpAcyclicResolutionSES` equals
`resHAcyclicResolutionCohomologyIso (shiftUp A) H`. -/
theorem resHShiftUpAcyclicResolutionSES_R₃_cohomologyIso_hom (m : ℕ) :
    (acyclicResolutionCohomologyIso (resHShiftUpAcyclicResolutionSES A H).R₃ m).hom
      = (resHAcyclicResolutionCohomologyIso (shiftUp A) H m).hom := rfl

end CohomologyIsoBridge

-- blueprint.tex foundations:cor ("Build" remark: δ-compatibility of the norm map)
-- Two whnf-cheap bridge inputs for `standardNormCohomologyMap_comm_δ`, proved with
-- `resHAcyclicResolution` / `stdAcyclicResolution` locally irreducible so the
-- `(shiftUpShortComplex A).X₁ ≡ A` / `.X₃ ≡ shiftUp A` (co)domain congruences run by
-- congruence-on-coefficient (a `ShortComplex.mk` projection, cheap) rather than by
-- unfolding the full `AcyclicResolution` structure.  They are extracted as lemmas so
-- the main paste can keep the resolutions *reducible*, which it needs to identify
-- `δ_fp`'s codomain (`Rᵢ.fixedPoints`) with `standardFixedPointsH`/`G`.
omit [Finite (G ⧸ H)] in
attribute [local irreducible] resHAcyclicResolution in
/-- H-side δ-naturality (`resHShiftUp_δ_naturality`), with the native SES branch isos
bridged to `resHAcyclicResolutionCohomologyIso`. -/
theorem standardNormCohomologyMap_comm_δ_hH (n : ℕ) :
    groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) n (n + 1) rfl
        ≫ (resHAcyclicResolutionCohomologyIso A H (n + 1)).hom
      = (resHAcyclicResolutionCohomologyIso (shiftUp A) H n).hom
        ≫ (resHShiftUpAcyclicResolutionSES A H).δ_fp n (n + 1) rfl := by
  have h := resHShiftUp_δ_naturality A H n
  rw [resHShiftUpAcyclicResolutionSES_R₁_cohomologyIso_hom,
    resHShiftUpAcyclicResolutionSES_R₃_cohomologyIso_hom] at h
  exact h

/-- G-side δ-naturality (`stdShiftUp_δ_naturality`), rearranged to move the G-side
connecting map `δ_fp_G` past `stdAcyclicResolutionCohomologyIso`.  The `G`-side
`(shiftUpShortComplex A).Xᵢ ≡ A / shiftUp A` congruences are cheap enough at the
default transparency (no `resFunctor`∘invariants tower), so no irreducibility trick
is needed here. -/
theorem standardNormCohomologyMap_comm_δ_hG (n : ℕ) :
    (stdShiftUpAcyclicResolutionSES A).δ_fp n (n + 1) rfl
        ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv
      = (stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv
        ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl := by
  have hG := stdShiftUp_δ_naturality A n
  -- Term-mode only where `δ_fp _ _ rfl` / `groupCohomology.δ _ _ _ rfl` occur (`kabstract` cannot
  -- see the `rfl : Rel` proof): whisker `hG` by the isos with `≫=` / `=≫` (`congrArg`,
  -- no `kabstract`).  The final `tail` step is `δ_fp`-free, so plain `simp` is safe there.
  have e := (stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv ≫= hG.symm
  rw [Iso.inv_hom_id_assoc] at e
  have e2 := e =≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv
  have tail : ((stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv
        ≫ (groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl
            ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).hom))
        ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv
      = (stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv
        ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl :=
    -- `δ_fp`/`groupCohomology.δ`-carrying, so term mode only (`congrArg`, no `kabstract`).
    calc ((stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv
            ≫ (groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl
                ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).hom))
            ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv
        = (stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv
            ≫ ((groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl
                ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).hom)
                ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv) :=
          Category.assoc _ _ _
      _ = (stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv
            ≫ (groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl
                ≫ ((stdAcyclicResolutionCohomologyIso A (n + 1)).hom
                    ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv)) :=
          congrArg (fun t => (stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv ≫ t)
            (Category.assoc _ _ _)
      _ = (stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv
            ≫ (groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl
                ≫ 𝟙 _) :=
          congrArg (fun t => (stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv
            ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl ≫ t)
            (Iso.hom_inv_id _)
      _ = (stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv
            ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl :=
          congrArg (fun t => (stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv ≫ t)
            (Category.comp_id _)
  exact e2.trans tail

-- The term-mode assembly pastes three bridge lemmas across the H/mid/G
-- acyclic-resolution isos whose defeq closure (`resFunctor`∘invariants tower) is
-- expensive; `local irreducible` on the two resolutions bounds `whnf`.
attribute [local irreducible] resHAcyclicResolution stdAcyclicResolution in
set_option backward.isDefEq.respectTransparency false in
/-- **δ-compatibility of the norm-induced map.** The norm-side map
`standardNormCohomologyMap` commutes with the connecting homomorphisms `δ = groupCohomology.δ`
of the dimension-shift SES `0 → A → Ind_G(A) → A₁ → 0` (`shiftUpShortComplex`),
restricted along `H.subtype` on the `H`-side and unrestricted on the `G`-side:

    δ_H (restricted SES) ≫ N_{G/H}(A) at degree n+1
      = N_{G/H}(A₁) at degree n ≫ δ_G (unrestricted SES).

Assembly: unfold `standardNormCohomologyMap` and paste the H-side δ-naturality bridge
`standardNormCohomologyMap_comm_δ_hH`, the fixed-point δ-square
`standardNorm_δ_fp_naturality`, and the G-side bridge `standardNormCohomologyMap_comm_δ_hG`.
`standardFixedPointsH/G` are now defined directly as the resolution fixed points, so
with the resolutions locally irreducible every `δ_fp ≫ standardNormHomologyMap` junction
is a cheap coefficient-congruence.

The assembly body below carries NO `sorry`, and the lemma is now transitively
sorry-free: the upstream acyclic-resolution quasi-iso obligations
(`fixedPointsToTotal_quasiIso`, `fixedPointsAugCol_quasiIsoAt_zero`,
`δ_fp_zero_comparison` in `CFT/Foundations/AcyclicResolution.lean`) have all been
discharged, so `#print axioms standardNormCohomologyMap_comm_δ` reports only
`[propext, Classical.choice, Quot.sound]` — no `sorryAx`. -/
theorem standardNormCohomologyMap_comm_δ (n : ℕ) :
    groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) n (n + 1) rfl
        ≫ standardNormCohomologyMap A H (n + 1)
      = standardNormCohomologyMap (shiftUp A) H n
        ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl := by
  -- ASSEMBLY (child `foundations-8-3-4-1-3-3-1-5-1-5-2-1-1`).  Unfold
  -- `standardNormCohomologyMap` on both sides and paste the three proven bridges
  -- purely in term mode (`congrArg` motives + `Category.assoc`), NEVER `rw`/`simp` on a
  -- subterm carrying a `groupCohomology.δ _ _ _ rfl` / `δ_fp _ _ rfl` leaf (`kabstract` cannot see
  -- the `rfl : Rel` proof).  The `N' ≫ δ_fp_G` junction is only ever introduced through
  -- `hsq`'s already-elaborated RHS (step 5 below), never written fresh, so the postponed
  -- `shiftUp A ≡ (shiftUpShortComplex A).X₃` unification and the universe wall of a
  -- standalone retyping are both avoided — no SES refactor / wrapper needed.
  have hH  := standardNormCohomologyMap_comm_δ_hH A H n
  have hsq := standardNorm_δ_fp_naturality A H n
  have hG  := standardNormCohomologyMap_comm_δ_hG A n
  -- G-side tail: from `r0 ≫ ((N' ≫ δ_fp_G) ≫ sA)` to `(r0 ≫ (N' ≫ s0)) ≫ δ_G`, applying
  -- `hG` under `N' ≫ _` with the binder codomain ascribed to the syntactic
  -- `standardFixedPointsG (shiftUp A)` (concrete `ModuleCat k`, no universe metavar).
  have htail :
      (resHAcyclicResolutionCohomologyIso (shiftUp A) H n).hom
          ≫ ((standardNormHomologyMap H (shiftUp A) n
                ≫ (stdShiftUpAcyclicResolutionSES A).δ_fp n (n + 1) rfl)
              ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv)
        = ((resHAcyclicResolutionCohomologyIso (shiftUp A) H n).hom
              ≫ (standardNormHomologyMap H (shiftUp A) n
                  ≫ (stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv))
            ≫ groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl := by
    conv_lhs => rw [Category.assoc]
    refine Eq.trans (congrArg (fun t : (standardFixedPointsG (shiftUp A)).homology n ⟶
          groupCohomology A (n + 1) =>
        (resHAcyclicResolutionCohomologyIso (shiftUp A) H n).hom
          ≫ (standardNormHomologyMap H (shiftUp A) n ≫ t)) hG) ?_
    exact (congrArg (fun t => (resHAcyclicResolutionCohomologyIso (shiftUp A) H n).hom ≫ t)
        (Category.assoc (standardNormHomologyMap H (shiftUp A) n)
          (stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv
          (groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl)).symm).trans
      (Category.assoc (resHAcyclicResolutionCohomologyIso (shiftUp A) H n).hom
        (standardNormHomologyMap H (shiftUp A) n
          ≫ (stdAcyclicResolutionCohomologyIso (shiftUp A) n).inv)
        (groupCohomology.δ (shiftUpShortComplex_shortExact A) n (n + 1) rfl)).symm
  -- H-side head: `δ_res ≫ (r1 ≫ N_A ≫ sA)` reassociated and rewritten by `hH` to
  -- `r0 ≫ ((d_H ≫ N_A) ≫ sA)`.  All morphisms here are on the H-side, whose resolution
  -- `R₁ = resHAcyclicResolution A H` is *syntactic*, so no coefficient unification is
  -- postponed and the plain `congrArg`/`Category.assoc` steps elaborate directly.
  have hhead :
      groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) n (n + 1) rfl
          ≫ ((resHAcyclicResolutionCohomologyIso A H (n + 1)).hom
              ≫ (standardNormHomologyMap H A (n + 1)
                  ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv))
        = (resHAcyclicResolutionCohomologyIso (shiftUp A) H n).hom
            ≫ (((resHShiftUpAcyclicResolutionSES A H).δ_fp n (n + 1) rfl
                  ≫ standardNormHomologyMap H A (n + 1))
                ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv) :=
    calc groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) n (n + 1) rfl
            ≫ ((resHAcyclicResolutionCohomologyIso A H (n + 1)).hom
                ≫ (standardNormHomologyMap H A (n + 1)
                    ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv))
        = (groupCohomology.δ (shiftUpShortComplex_res_shortExact A H) n (n + 1) rfl
              ≫ (resHAcyclicResolutionCohomologyIso A H (n + 1)).hom)
            ≫ (standardNormHomologyMap H A (n + 1)
                ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv) :=
          (Category.assoc _ _ _).symm
      _ = ((resHAcyclicResolutionCohomologyIso (shiftUp A) H n).hom
              ≫ (resHShiftUpAcyclicResolutionSES A H).δ_fp n (n + 1) rfl)
            ≫ (standardNormHomologyMap H A (n + 1)
                ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv) :=
          congrArg (fun t => t ≫ (standardNormHomologyMap H A (n + 1)
              ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv)) hH
      _ = (resHAcyclicResolutionCohomologyIso (shiftUp A) H n).hom
            ≫ ((resHShiftUpAcyclicResolutionSES A H).δ_fp n (n + 1) rfl
                ≫ (standardNormHomologyMap H A (n + 1)
                    ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv)) :=
          Category.assoc _ _ _
      _ = (resHAcyclicResolutionCohomologyIso (shiftUp A) H n).hom
            ≫ (((resHShiftUpAcyclicResolutionSES A H).δ_fp n (n + 1) rfl
                  ≫ standardNormHomologyMap H A (n + 1))
                ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv) :=
          congrArg (fun t => (resHAcyclicResolutionCohomologyIso (shiftUp A) H n).hom ≫ t)
            (Category.assoc _ _ _).symm
  -- Middle: rewrite `d_H ≫ N_A` to `N' ≫ δ_fp_G` by `hsq`, ascribing the binder codomain
  -- to the syntactic `standardFixedPointsG A` so the G-side `X₁ ≡ A` composability is
  -- solved eagerly rather than postponed in the `congrArg` binder.
  have hmid :
      (resHAcyclicResolutionCohomologyIso (shiftUp A) H n).hom
          ≫ (((resHShiftUpAcyclicResolutionSES A H).δ_fp n (n + 1) rfl
                ≫ standardNormHomologyMap H A (n + 1))
              ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv)
        = (resHAcyclicResolutionCohomologyIso (shiftUp A) H n).hom
            ≫ ((standardNormHomologyMap H (shiftUp A) n
                  ≫ (stdShiftUpAcyclicResolutionSES A).δ_fp n (n + 1) rfl)
                ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv) :=
    congrArg (fun t : _ ⟶ (standardFixedPointsG A).homology (n + 1) =>
        (resHAcyclicResolutionCohomologyIso (shiftUp A) H n).hom
          ≫ (t ≫ (stdAcyclicResolutionCohomologyIso A (n + 1)).inv)) hsq
  exact hhead.trans (hmid.trans htail)

attribute [local instance] Fintype.ofFinite in
-- blueprint.tex foundations:cor ("Build" remark: agreement of the two descriptions)
/-- **Corestriction agreement.** The explicit coset corestriction `cor A H n`
(foundations-8-3-2, via `corCochainMap`) and the map `standardNormHomologyMap H A n`
induced on homology by the termwise norm `N_{G/H} : (X^•)^H → (X^•)^G`
(foundations-8-3-4-1-1) are intertwined by the acyclic-resolution isomorphisms
`groupCohomology (Res^G_H A) n ≅ H^n((X^•)^H)` (`resHAcyclicResolutionCohomologyIso`)
and `groupCohomology A n ≅ H^n((X^•)^G)` (`stdAcyclicResolutionCohomologyIso`);
equivalently the following square commutes.  Both maps are morphisms of
δ-functors equal to `N_{G/H}` in degree `0` (`cor_eq_standardNormHomologyMap_zero`),
so by dimension shifting they agree in all degrees: the induction step transports
agreement for `A₁ = shiftUp B` in degree `m` to agreement for `B` in degree `m + 1`
through the connecting map `δ` (`shiftUp_δ_surjective` / `shiftUp_δ_iso`, an
epimorphism at every degree), using the δ-compatibility of both sides
(`standardNormCohomologyMap_comm_δ`, `cor_les_δ_shiftUp`). -/
theorem cor_eq_standardNormHomologyMap (n : ℕ) :
    (resHAcyclicResolutionCohomologyIso A H n).hom ≫ standardNormHomologyMap H A n
      = cor A H n ≫ (stdAcyclicResolutionCohomologyIso A n).hom := by
  -- It suffices to prove the transported identity `standardNormCohomologyMap = cor`
  -- at every degree and coefficient module; the stated square is recovered by
  -- whiskering with `(stdAcyclicResolutionCohomologyIso A n).hom` and cancelling the
  -- iso (`inv ≫ hom = 𝟙`).
  suffices key : ∀ (m : ℕ) (B : Rep k G),
      standardNormCohomologyMap B H m = cor B H m by
    -- Term-mode assembly (no `rw`/`simp`): the composition `(resHIso).hom ≫ N`
    -- only type-checks through the defeq bridge `(resHAcyclicResolution A H).fixedPoints
    -- ≡ standardFixedPointsH H A`, which `rw` cannot see at `instances` transparency.
    exact (Iso.comp_inv_eq (stdAcyclicResolutionCohomologyIso A n)).mp
      ((Category.assoc _ _ _).trans (key n A))
  -- Induction on the degree, generalising the coefficient module `B`: the inductive
  -- step transports agreement for `A₁ = shiftUp B` in degree `m` to agreement for `B`
  -- in degree `m + 1` through the dimension-shift connecting map `δ`, which is
  -- surjective at `m = 0` (`shiftUp_δ_surjective`) and iso for `m > 0`
  -- (`shiftUp_δ_iso`) — in either case an epimorphism.
  intro m
  induction m with
  | zero =>
    intro B
    -- Degree 0 is `cor_eq_standardNormHomologyMap_zero`, whiskered by the `G`-side
    -- iso inverse.
    exact (Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq (stdAcyclicResolutionCohomologyIso B 0)).mpr
        (cor_eq_standardNormHomologyMap_zero B H))
  | succ m ih =>
    intro B
    -- δ-compatibility of both maps (`standardNormCohomologyMap_comm_δ`,
    -- `cor_les_δ_shiftUp`) plus the induction hypothesis at `shiftUp B` in degree `m`.
    have : Epi (groupCohomology.δ (shiftUpShortComplex_res_shortExact B H) m (m + 1) rfl) := by
      rcases m with _ | m
      · exact shiftUp_δ_surjective B H
      · have := shiftUp_δ_iso B H (m + 1) (Nat.succ_pos m); infer_instance
    apply (cancel_epi (groupCohomology.δ (shiftUpShortComplex_res_shortExact B H) m (m + 1) rfl)).1
    rw [standardNormCohomologyMap_comm_δ B H m, cor_les_δ_shiftUp B H m, ih (shiftUp B)]
end Agreement

end TateCohomology
