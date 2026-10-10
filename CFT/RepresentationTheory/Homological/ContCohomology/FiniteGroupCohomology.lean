/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ColimitBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.TopologicalModels

public import CFT.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Part 7: continuous cohomology of a finite discrete group = ordinary group cohomology

This module supplies the **layer-level identification** required by clause (d) of
`blueprint.tex \label{profinite-cohom:functor-limit}` /
`\label{profinite-cohom:colim}`: for a **finite** group `H` carrying the discrete
topology (the case of interest is `H = G ⧸ U` for `U` open normal in a profinite
`G`, so `G ⧸ U` is finite and discrete) and a **discrete** coefficient module
`M : Rep k H` viewed topologically through `discreteModel M`, Mathlib's continuous
cohomology `continuousCohomology k H n` coincides — after forgetting the topology
through `forget₂ (TopModuleCat k) (ModuleCat k)` — with the ordinary
`groupCohomology M n`.

Mathlib flags exactly this as a TODO in
`Mathlib/Algebra/Category/ContinuousCohomology/Basic.lean`
("Show that it coincides with `groupCohomology` for discrete groups"), so it is
genuine prerequisite theory, not a stub.

## Strategy (faithful to the blueprint guidance)

Continuous cohomology is the homology of the homogeneous continuous cochain
complex `ContinuousCohomology.homogeneousCochains k H`. For a discrete `H` every
function `H → _` is continuous, so `C(H, -)` is the full function module and the
homogeneous continuous cochain complex agrees with the ordinary homogeneous
cochain complex computing `groupCohomology M n`. Rather than re-establish the
homogeneous↔inhomogeneous correspondence a second time, we reuse the already
scaffolded `homogInhomogCochainIso` (`ColimitBridge.lean`), which identifies

    (forgetCochainComplex k).obj ((homogeneousCochains k H).obj (discreteModel M))
      ≅ contCochainComplex M

the inhomogeneous **continuous** cochain complex of `ContinuousCochain.lean`, and
add the genuinely-new finite-group input:

* `finiteContCochainComplexIso` — for **finite** `H`, *every* inhomogeneous
  cochain `Hⁿ → M` is continuous (finite domain ⇒ locally constant with values
  in the whole module `= M^{⊤}`), so the chain-level inclusion
  `contCochainInclusion : contCochainComplex M ⟶ inhomogeneousCochains M` is an
  isomorphism.  This is where finiteness is used.

Composing (forget preserves homology) ∘ (homogInhomogCochainIso) ∘
(finiteContCochainComplexIso) and taking homology yields the identification.

## Main definitions

* `discreteModelFunctor` — `discreteModel` packaged as a functor
  `Rep k H ⥤ Action (TopModuleCat k) H`, so the identification can be stated as a
  natural isomorphism.
* `finiteContCochainComplexIso` — for finite `H`, `contCochainComplex M ≅
  inhomogeneousCochains M`.
* `finiteGroupCohomologyIso` — the pointwise identification
  `(forgetTopModuleCat k).obj ((continuousCohomology k H n).obj (discreteModel M))
   ≅ groupCohomology M n`.
* `finiteGroupCohomologyNatIso` — the identification packaged as a natural
  isomorphism of functors `Rep k H ⥤ ModuleCat k`, compatible with the forgetful
  `TopModuleCat k ⥤ ModuleCat k`. This is what the sibling
  `profinite-cohom-1-3-4-2-2-1-2-2` consumes to transport the layer cups.

-- blueprint.tex profinite-cohom:functor-limit (d) / profinite-cohom:colim
-/

@[expose] public section

open CategoryTheory Rep Representation ContinuousCohomology groupCohomology

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]

section DiscreteModelFunctor

variable {H : Type u} [Monoid H]

/-- `discreteModel` packaged as a functor `Rep k H ⥤ TopRep k H`.

On objects it is `discreteModel`; on a morphism `φ : M ⟶ N` of representations it
is the underlying `k`-linear map `φ.hom.toLinearMap`, which is automatically continuous
because both sides carry the discrete topology (a map out of a discrete space is
continuous). This functoriality is what lets the continuous/discrete
identification below be stated as a *natural* isomorphism. (Reshaped onto Mathlib's
`TopRep` API, `tasks/sources/CONTCOHOM_TOPREP.md` §2: the codomain was
`Action (TopModuleCat k) H` at `port-source`.)

`@[implicit_reducible]`: a transparent wrapper — `Functor.mk` of `discreteModel` on objects and
of the identity-carrier `ConcreteCategory.ofHom` of `φ.hom.toLinearMap` on morphisms, so
consumers see `discreteModelFunctor.obj M = discreteModel M` without a transparency seam. -/
-- blueprint.tex profinite-cohom:colim (discrete `G`-modules, functorial in the coefficient)
@[implicit_reducible]
noncomputable def discreteModelFunctor : Rep k H ⥤ TopRep k H where
  obj M := discreteModel M
  map {M N} φ := ConcreteCategory.ofHom
    ⟨{ toLinearMap := φ.hom.toLinearMap
       cont := continuous_def.2 fun _ _ => isOpen_discrete _ },
      fun g => by
        ext a
        exact congr($(φ.hom.isIntertwining' g) a)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem discreteModelFunctor_obj (M : Rep k H) :
    (discreteModelFunctor (k := k) (H := H)).obj M = discreteModel M := rfl

/-- On underlying vectors, `discreteModelFunctor.map φ` is `φ` (API lemma: consumers rewrite
with it instead of unfolding `discreteModelFunctor`). -/
@[simp]
theorem discreteModelFunctor_map_hom_apply {M N : Rep k H} (φ : M ⟶ N) (a : M) :
    (discreteModelFunctor.map φ).hom a = φ.hom a := rfl

end DiscreteModelFunctor

section CoefficientChainMap

variable {H : Type u} [Group H] [TopologicalSpace H] {M N : Rep k H}

/-- **Coefficient-direction chain map on continuous cochains.**

A `G`-module map `f : M ⟶ N` induces a chain map `contCochainComplex M ⟶
contCochainComplex N`, degreewise the coefficient postcomposition
`contCochainPost f n` (`ContinuousCochain.lean`). This is the functoriality of
the inhomogeneous *continuous* cochain complex in the coefficient module.

The coboundary-commutation square reduces, on underlying cochains, to Mathlib's
chain-map square for `cochainsMap (MonoidHom.id H) f`, because the underlying
`k`-linear map of `contCochainPost f n` is exactly
`((cochainsMap (MonoidHom.id H) f).f n).hom`
(`cochainsMap_id_f_hom_eq_compLeft`) restricted to continuous cochains.

Greenfield (`build`): `contCochainComplex` is chapter-local, so there is no
Mathlib analog. -/
-- blueprint.tex profinite-cohom:functor-limit (d) / profinite-cohom:colim
noncomputable def contCochainComplexPost (f : M ⟶ N) :
    contCochainComplex M ⟶ contCochainComplex N where
  f n := ModuleCat.ofHom (contCochainPost f n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have hdM : (contCochainComplex M).d i (i + 1) = contCoboundary M i :=
      CochainComplex.of_d _ _ i
    have hdN : (contCochainComplex N).d i (i + 1) = contCoboundary N i :=
      CochainComplex.of_d _ _ i
    rw [hdM, hdN]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    -- Both sides reduce to the discrete chain-map square for `cochainsMap id f`.
    have key := (groupCohomology.cochainsMap (MonoidHom.id H) f).comm i (i + 1)
    rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def] at key
    have hkey := congrArg (fun ψ => (ModuleCat.Hom.hom ψ) x.val) key
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      cochainsMap_id_f_hom_eq_compLeft] at hkey
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      contCoboundary, contCoboundaryMap, contCochainPost]
    exact hkey

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- Degreewise formula for the coefficient chain map: on continuous cochains it
is `contCochainPost f n`. -/
-- blueprint.tex profinite-cohom:functor-limit (d)
@[simp]
theorem contCochainComplexPost_f (f : M ⟶ N) (n : ℕ) :
    (contCochainComplexPost f).f n = ModuleCat.ofHom (contCochainPost f n) := rfl

end CoefficientChainMap

section FiniteIso

variable {H : Type u} [Group H] [TopologicalSpace H]

/-- For a **finite** group `H`, every inhomogeneous cochain `Hⁿ → M` is
continuous: the domain `Hⁿ` is finite, so any function is locally constant, and
its (finite) set of values automatically lies in the whole module `M = M^{⊤}`.
Hence the chain-level inclusion
`contCochainInclusion : contCochainComplex M ⟶ inhomogeneousCochains M` is a
degreewise isomorphism, giving an isomorphism of cochain complexes.

This is the sole place finiteness of `H` enters the identification of continuous
cohomology with ordinary group cohomology. -/
-- blueprint.tex profinite-cohom:colim (finite layers: continuous = all cochains)
-- blueprint.tex profinite-cohom:functor-limit (d)
noncomputable def finiteContCochainComplexIso [DiscreteTopology H] [Finite H]
    (M : Rep k H) :
    contCochainComplex M ≅ inhomogeneousCochains M := by
  -- For a finite **discrete** group `H` the trivial subgroup `⊥` is open (every
  -- set is open in the discrete topology) and normal, so it witnesses that
  -- *every* cochain `Hⁿ → M` is continuous: constancy on `⊥ⁿ`-cosets is
  -- automatic (`u i ∈ ⊥ ⇒ u i = 1`) and every value is fixed by `⊥` (`g = 1`).
  let U : OpenNormalSubgroup H :=
    { toOpenSubgroup := { toSubgroup := ⊥, isOpen' := isOpen_discrete _ }
      isNormal' := (inferInstance : (⊥ : Subgroup H).Normal) }
  have hmem : ∀ (n : ℕ) (f : (Fin n → H) → M), f ∈ contCochainSubmodule M n := by
    intro n f
    refine ⟨U, ?_, ?_⟩
    · intro σ u hu
      have hu1 : u = 1 := by
        funext i
        have hb : u i ∈ (⊥ : Subgroup H) := hu i
        simpa using Subgroup.mem_bot.mp hb
      subst hu1; simp
    · intro σ g hg
      have hb : g ∈ (⊥ : Subgroup H) := hg
      have hg1 : g = 1 := Subgroup.mem_bot.mp hb
      subst hg1; simp
  -- Degreewise the inclusion of continuous cochains into all cochains is an
  -- isomorphism (the submodule of continuous cochains is everything).
  let e : ∀ n : ℕ,
      (contCochainComplex M).X n ≅ (inhomogeneousCochains M).X n := fun n =>
    LinearEquiv.toModuleIso
      { (contCochainSubmodule M n).subtype with
        invFun := fun f => ⟨f, hmem n f⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun _ => rfl }
  -- Assemble into an isomorphism of complexes, reusing the commutation squares of
  -- `contCochainInclusion` (its degree-`n` component is exactly `e n` as a map).
  exact HomologicalComplex.Hom.isoOfComponents e
    (fun i j _ => (contCochainInclusion M).comm i j)

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- The degree-`n` component of `(finiteContCochainComplexIso M).hom` is the
submodule inclusion of continuous `n`-cochains into all `n`-cochains — the same
map as `(contCochainInclusion M).f n`. -/
-- blueprint.tex profinite-cohom:functor-limit (d)
@[simp]
theorem finiteContCochainComplexIso_hom_f [DiscreteTopology H] [Finite H]
    (M : Rep k H) (n : ℕ) :
    (finiteContCochainComplexIso M).hom.f n
      = ModuleCat.ofHom (contCochainSubmodule M n).subtype := rfl

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **Naturality of `finiteContCochainComplexIso` in the coefficient module.**

For a finite discrete group `H` and a `G`-module map `f : M ⟶ N`, the
subtype-inclusion iso intertwines the continuous coefficient chain map
`contCochainComplexPost f` with Mathlib's `cochainsMap (MonoidHom.id H) f` on the
inhomogeneous cochains. Degreewise this is exactly the identity
`subtype ∘ contCochainPost f n = ((cochainsMap (id) f).f n).hom ∘ subtype`, both
underlying `f.hom.toLinearMap.compLeft _`
(`cochainsMap_id_f_hom_eq_compLeft`). -/
-- blueprint.tex profinite-cohom:functor-limit (d) / profinite-cohom:colim
theorem finiteContCochainComplexIso_naturality [DiscreteTopology H] [Finite H]
    {M N : Rep k H} (f : M ⟶ N) :
    contCochainComplexPost f ≫ (finiteContCochainComplexIso N).hom
      = (finiteContCochainComplexIso M).hom ≫
          groupCohomology.cochainsMap (MonoidHom.id H) f := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, contCochainComplexPost_f,
    finiteContCochainComplexIso_hom_f, finiteContCochainComplexIso_hom_f]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  -- Both sides are `f.hom.toLinearMap.compLeft _` applied to `x.val`.
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    Submodule.subtype_apply, contCochainPost_val, cochainsMap_id_f_hom_eq_compLeft]
  rfl

end FiniteIso

section Bridge

variable {H : Type u} [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]

/-- **Naturality of `homogInhomogCochainIso` in the coefficient module.**

For a finite discrete group `H` and a `G`-module map `f : M ⟶ N`, the forgotten
homogeneous coefficient chain map `cochainsMap (ContinuousMonoidHom.id H)
(discreteModelFunctor.map f)` intertwines the homogeneous↔inhomogeneous change of
variables `homogInhomogCochainIso` with the continuous coefficient chain map
`contCochainComplexPost f`. (Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: at
`port-source` the coefficient chain map was `(homogeneousCochains k H).map
(discreteModelFunctor.map f)`; the homogeneous cochains are object-level upstream and their
functoriality in the coefficient is Mathlib's `cochainsMap` along the identity.)

Degreewise the forward map evaluates on partial products
(`homogInhomogCochainIso_hom_f_apply`); the forgotten coefficient map is degreewise
`resolutionMap (ContinuousMonoidHom.id H) (discreteModelFunctor.map f) (n+1)`
(`forget_cochainsMap_id_f_val`), and naturality of the generic uncurry in the coefficient
(`genUncurry_map`) closes the square. -/
-- blueprint.tex profinite-cohom:functor-limit (d) / profinite-cohom:colim
theorem homogInhomogCochainIso_naturality {M N : Rep k H} (f : M ⟶ N) :
    (forgetCochainComplex k).map
        (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id H)
          (discreteModelFunctor.map f)) ≫
        (homogInhomogCochainIso N (fun _ => isOpen_discrete _)).hom
      = (homogInhomogCochainIso M (fun _ => isOpen_discrete _)).hom ≫
          contCochainComplexPost f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext h
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    homogInhomogCochainIso_hom_f_apply,
    forget_cochainsMap_id_f_val (X := discreteModel M) (Y := discreteModel N)
      (discreteModelFunctor.map f),
    genUncurry_map (X := discreteModel M) (Y := discreteModel N) (discreteModelFunctor.map f),
    contCochainComplexPost_f, ModuleCat.hom_ofHom, contCochainPost_val, Function.comp_apply,
    homogInhomogCochainIso_hom_f_apply]
  rfl

/-- **Continuous cohomology of a finite discrete group = ordinary group
cohomology** (pointwise).

For a finite discrete group `H` and a discrete coefficient module `M : Rep k H`,
the continuous cohomology `Hⁿ_cont(H, discreteModel M)`, viewed in `ModuleCat k`
through the forgetful functor `forget₂ (TopModuleCat k) (ModuleCat k)`, is
isomorphic to `groupCohomology M n`.

The identification is assembled from:
* forgetting topology preserves the homology defining `continuousCohomology`;
* `homogInhomogCochainIso` (`ColimitBridge.lean`), the homogeneous↔inhomogeneous
  continuous cochain comparison;
* `finiteContCochainComplexIso`, using that for finite `H` every cochain is
  continuous, so `contCochainComplex M ≅ inhomogeneousCochains M`;
* and `groupCohomology M n = (inhomogeneousCochains M).homology n` by definition.

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: `port-source` stated the source as
`(continuousCohomology k H n).obj (discreteModel M)`.) -/
-- blueprint.tex profinite-cohom:functor-limit (d) / profinite-cohom:colim
noncomputable def finiteGroupCohomologyIso (M : Rep k H) (n : ℕ) :
    (forgetTopModuleCat k).obj (continuousCohomology n (discreteModel M)) ≅
      groupCohomology M n :=
  -- A finite discrete group is (compact) profinite, so the `HomologyBridge`
  -- machinery of `ColimitBridge.lean` applies; and every `Rep k H` over it is
  -- discrete (every stabiliser is open in the discrete topology).
  letI X := TopRep.homogeneousCochains (discreteModel M)
  -- `continuousCohomology n (discreteModel M) = X.homology n` by
  -- definition of `continuousCohomology`; forgetting topology preserves that
  -- homology (`forgetHomologyNatIso`), landing on the forgotten inhomogeneous
  -- continuous cochain complex, which for finite `H` is all cochains, i.e.
  -- `inhomogeneousCochains M`, whose `n`-homology is `groupCohomology M n`.
  ((forgetHomologyNatIso (k := k) n).app X).symm ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
      (homogInhomogCochainIso M (fun _ => isOpen_discrete _)) ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).mapIso
      (finiteContCochainComplexIso M)

/-- The forward map of `finiteGroupCohomologyIso` as a composite: the inverse of the
forget-homology comparison, then the homology maps of the two chain-level isos (API lemma:
consumers rewrite with it instead of unfolding `finiteGroupCohomologyIso`). -/
theorem finiteGroupCohomologyIso_hom (M : Rep k H) (n : ℕ) :
    (finiteGroupCohomologyIso M n).hom =
      (forgetHomologyNatIso (k := k) n).inv.app (TopRep.homogeneousCochains (discreteModel M)) ≫
        HomologicalComplex.homologyMap
          (homogInhomogCochainIso M (fun _ => isOpen_discrete _)).hom n ≫
        HomologicalComplex.homologyMap (finiteContCochainComplexIso M).hom n :=
  rfl

/-- **Naturality in the coefficient module.**

The pointwise identifications `finiteGroupCohomologyIso` assemble into a natural
isomorphism of functors `Rep k H ⥤ ModuleCat k`

    discreteModelFunctor ⋙ ContinuousCohomology.functor k H n ⋙ forgetTopModuleCat k
      ≅ groupCohomology.functor k H n

i.e. the continuous cohomology of a finite discrete group, computed through the
forgetful `TopModuleCat k ⥤ ModuleCat k`, is naturally the ordinary group
cohomology functor. This is the form the layer-cup transport
(`profinite-cohom-1-3-4-2-2-1-2-2`) consumes: naturality lets it carry bilinear
maps (cups) and their naturality across the identification.

The component maps are `finiteGroupCohomologyIso`; the naturality squares are
assembled from the chain-level squares (task -3-1) via `forgetHomologyNatIso`
naturality. (Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: the functor-level
`continuousCohomology k H n` of `port-source` is `ContinuousCohomology.functor k H n`, the
object-level `continuousCohomology n` with Mathlib's `ContinuousCohomology.map` along the
identity on morphisms.) -/
-- blueprint.tex profinite-cohom:functor-limit (d) / profinite-cohom:colim
noncomputable def finiteGroupCohomologyNatIso (n : ℕ) :
    discreteModelFunctor ⋙ ContinuousCohomology.functor k H n ⋙ forgetTopModuleCat k ≅
      groupCohomology.functor k H n :=
  NatIso.ofComponents (fun M => finiteGroupCohomologyIso M n) fun {M N} f => by
    -- The square is three squares pasted: inverse naturality of `forgetHomologyNatIso` on
    -- the coefficient cochain map `g`, then the two chain-level naturality squares
    -- (`homogInhomogCochainIso_naturality`, `finiteContCochainComplexIso_naturality`)
    -- pushed through the homology functor `Hm`.
    have h₁ := (forgetHomologyNatIso (k := k) n).inv.naturality
      (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id H)
        (X := discreteModel M) (Y := discreteModel N) (discreteModelFunctor.map f))
    rw [Functor.comp_map, Functor.comp_map, HomologicalComplex.homologyFunctor_map,
      HomologicalComplex.homologyFunctor_map] at h₁
    have h₂ := congrArg (HomologicalComplex.homologyMap · n) (homogInhomogCochainIso_naturality f)
    have h₃ := congrArg (HomologicalComplex.homologyMap · n)
      (finiteContCochainComplexIso_naturality f)
    simp only [HomologicalComplex.homologyMap_comp] at h₂ h₃
    rw [Functor.comp_map, Functor.comp_map, ContinuousCohomology.functor_map,
      groupCohomology.functor_map, finiteGroupCohomologyIso_hom, finiteGroupCohomologyIso_hom]
    refine ((reassoc_of% h₁) _).trans ?_
    refine (congrArg (_ ≫ ·) ((reassoc_of% h₂) _)).trans ?_
    refine (congrArg (fun x => _ ≫ _ ≫ x) h₃).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end Bridge

section GroupHomBridge

/-!
## Group-hom naturality of `finiteGroupCohomologyIso`

Whereas `finiteGroupCohomologyNatIso` is naturality in the *coefficient module*
(one fixed group `H`), the restriction-compatibility square of the res-Sylow
bridge needs naturality in the **group homomorphism** between two *different*
finite discrete groups. This section supplies exactly that, reusing the
chain-level general naturality `homogInhomogCochainIso_general_naturality`
(`ColimitBridge.lean`) and a finite-group compatibility of
`finiteContCochainComplexIso` with `groupCohomology.cochainsMap`.
-/

variable {H₀ H₁ : Type u}
  [Group H₀] [TopologicalSpace H₀] [DiscreteTopology H₀] [Finite H₀]
  [Group H₁] [TopologicalSpace H₁] [DiscreteTopology H₁] [Finite H₁]

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **Finite-group compatibility of `finiteContCochainComplexIso` with
`groupCohomology.cochainsMap` along a group hom.**

For finite discrete groups `H₁`, `H₀`, a continuous group hom `φ : H₁ →* H₀`,
and a coefficient morphism `cf : Rep.res φ M₀ ⟶ M₁`, the subtype-inclusion isos
intertwine the general continuous cochain pushforward `contCochainComplexMap φ
hφ cf` with Mathlib's `groupCohomology.cochainsMap φ cf` on the inhomogeneous
cochains. Degreewise both sides send `x` to `(cochainsMap φ cf).f n x.val`,
since `contCochainComplexMap` is the `codRestrict` of exactly that map. -/
-- blueprint.tex profinite-cohom:colim (general φ finite-group cochain compat)
theorem finiteContCochainComplexIso_groupHom_naturality
    {M₀ : Rep k H₀} {M₁ : Rep k H₁}
    (φ : H₁ →* H₀) (hφ : Continuous φ) (cf : Rep.res φ M₀ ⟶ M₁) :
    contCochainComplexMap φ hφ cf ≫ (finiteContCochainComplexIso M₁).hom
      = (finiteContCochainComplexIso M₀).hom ≫
          groupCohomology.cochainsMap φ cf := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, finiteContCochainComplexIso_hom_f,
    finiteContCochainComplexIso_hom_f]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext g
  -- Both legs evaluate to `cf (x (φ ∘ g))`: on the left by `contCochainComplexMap_f_apply`
  -- (the iso is the subtype inclusion), on the right by Mathlib's `cochainsMap_f_hom`.
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.subtype_apply,
    contCochainComplexMap_f_apply, groupCohomology.cochainsMap_f_hom, LinearMap.comp_apply,
    LinearMap.compLeft_apply]
  rfl

/-- **Group-hom naturality of `finiteGroupCohomologyIso`.**

Under `finiteGroupCohomologyIso` on both sides, the map on continuous cohomology
induced by the homogeneous group-pullback `ContinuousCohomology.map ⟨φ, hφ⟩ cfHom`
corresponds to the abstract change-of-group map `groupCohomology.map φ cf`,
for a continuous hom `φ : H₁ →* H₀` between finite discrete groups and a
coefficient morphism given on both the homogeneous (`cfHom`) and inhomogeneous
(`cf`) sides with `hcf` witnessing that the underlying maps agree.

Route (mirror of the coefficient-only `finiteGroupCohomologyNatIso`): use
`forgetHomologyNatIso` inverse naturality to move the top-level homology map to
the forgotten cochain level, then combine the chain-level general naturality
`homogInhomogCochainIso_general_naturality` with the finite-group compat
`finiteContCochainComplexIso_groupHom_naturality`, push through the homology
functor, and close via `groupCohomology.map φ cf n = homologyMap (cochainsMap φ
cf) n`. (Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: `port-source`'s homology of
`continuousGroupPullbackCochains φ hφ (discreteModel M₀) ≫ (homogeneousCochains k H₁).map cfHom`
is Mathlib's `ContinuousCohomology.map ⟨φ, hφ⟩ cfHom n`, with
`cfHom : TopRep.res φ (discreteModel M₀) ⟶ discreteModel M₁` in place of the
`Action.res`-valued coefficient morphism.) -/
-- blueprint.tex profinite-cohom:colim (group-hom naturality of finiteGroupCohomologyIso)
theorem finiteGroupCohomologyIso_groupHom_naturality
    (M₀ : Rep k H₀) (M₁ : Rep k H₁)
    (φ : H₁ →* H₀) (hφ : Continuous φ)
    (cfHom : TopRep.res φ (discreteModel M₀) ⟶ discreteModel M₁)
    (cf : Rep.res φ M₀ ⟶ M₁)
    (hcf : ∀ a : M₀, cf.hom a = cfHom.hom a) (n : ℕ) :
    (forgetTopModuleCat k).map
        (ContinuousCohomology.map (⟨φ, hφ⟩ : H₁ →ₜ* H₀) cfHom n)
      ≫ (finiteGroupCohomologyIso M₁ n).hom
      = (finiteGroupCohomologyIso M₀ n).hom
        ≫ groupCohomology.map φ cf n := by
  -- Mirror of `finiteGroupCohomologyNatIso`: inverse naturality of `forgetHomologyNatIso`
  -- on the cochain-level pullback `P`, then the general chain-level naturality of the
  -- homogeneous↔inhomogeneous iso and the finite-group compatibility, pushed through `Hm`.
  have h₁ := (forgetHomologyNatIso (k := k) n).inv.naturality
    (ContinuousCohomology.cochainsMap (⟨φ, hφ⟩ : H₁ →ₜ* H₀) cfHom)
  rw [Functor.comp_map, Functor.comp_map, HomologicalComplex.homologyFunctor_map,
    HomologicalComplex.homologyFunctor_map] at h₁
  have h₂ := congrArg (HomologicalComplex.homologyMap · n)
    (homogInhomogCochainIso_general_naturality M₀ (fun _ => isOpen_discrete _)
      M₁ (fun _ => isOpen_discrete _) φ hφ cfHom cf hcf)
  have h₃ := congrArg (HomologicalComplex.homologyMap · n)
    (finiteContCochainComplexIso_groupHom_naturality φ hφ cf)
  simp only [HomologicalComplex.homologyMap_comp] at h₂ h₃
  rw [finiteGroupCohomologyIso_hom, finiteGroupCohomologyIso_hom]
  refine ((reassoc_of% h₁) _).trans ?_
  refine (congrArg (_ ≫ ·) ((reassoc_of% h₂) _)).trans ?_
  refine (congrArg (fun x => _ ≫ _ ≫ x) h₃).trans ?_
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end GroupHomBridge

end ContinuousCohomology
