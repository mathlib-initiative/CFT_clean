/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TopologicalModels
import Mathlib.Algebra.Category.ContinuousCohomology.Basic
import Mathlib.CategoryTheory.Action.Basic

/-!
# Part 7: group-pullback (inflation) of homogeneous cochains

Mathlib's continuous cohomology
(`Mathlib/Algebra/Category/ContinuousCohomology/Basic.lean`) provides
`continuousCohomology R G n : Action (TopModuleCat R) G ⥤ TopModuleCat R`, which
is a functor only in the *coefficient* for a **fixed** group `G`. Part 7's
profinite-cohomology colimit (`profinite-cohom:colim`) needs the missing piece:
functoriality in the **group** — the inflation / group-pullback maps.

This module builds that construction as *data* (the degreewise continuous linear
maps and their equivariance / invariance). The chain-map property (that the
pullback commutes with the differential `MultiInd.d`) is the only thing deferred,
to `profinite-cohom-1-2-2-2-2`.

Given a continuous group hom `f : G₁ →* G₂`, precomposition by `f` in each
`C(Gᵢ, -)` slot sends a homogeneous cochain over `G₂` to one over `G₁`, and it is
equivariant along `f`, hence carries `G₂`-invariants into `G₁`-invariants. We
assemble these into a morphism of homogeneous-cochain complexes

  `continuousGroupPullbackCochains f hf B :`
  `(homogeneousCochains k G₂).obj B ⟶`
  `(homogeneousCochains k G₁).obj ((Action.res _ f).obj B)`

where the coefficient is the restriction of `B` along `f` (`Action.res`). The
extra coefficient inclusion `A^U ↪ A` is composed downstream in
`profinite-cohom-1-2-2-2-3`.

-- blueprint.tex profinite-cohom:colim (group-pullback / inflation of cochains)
-/

open CategoryTheory Functor ContinuousMap ContinuousCohomology

namespace CFT.ProfiniteCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k]
variable {G₁ G₂ : Type u}
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
variable (f : G₁ →* G₂) (hf : Continuous f)

/-- `f`, packaged as a continuous map, for use in `ContinuousMap.comp`. -/
@[reducible] def fCM : C(G₁, G₂) := ⟨f, hf⟩

/-- Precomposition by `f` in the single `C(G, -)` slot: the group-pullback of
`Iobj`. For a coefficient `X : Action (TopModuleCat k) G₂` it sends a continuous
cochain `C(G₂, X) → C(G₁, X)`, `φ ↦ φ ∘ f`, and this is equivariant along `f`
(so it is a morphism in `Action (TopModuleCat k) G₁` from the restriction of
`Iobj X` to `Iobj` of the restriction of `X`). -/
-- blueprint.tex profinite-cohom:colim (one-slot inflation)
noncomputable def Ipull (X : Action (TopModuleCat k) G₂) :
    (Action.res (TopModuleCat k) f).obj ((I k G₂).obj X) ⟶
      (I k G₁).obj ((Action.res (TopModuleCat k) f).obj X) where
  hom := TopModuleCat.ofHom
    { toFun := fun φ => φ.comp (fCM f hf)
      map_add' := fun φ ψ => by ext y; rfl
      map_smul' := fun c φ => by ext y; rfl
      cont := continuous_precomp (fCM f hf) }
  comm := fun g => by
    apply ConcreteCategory.ext
    apply ContinuousLinearMap.ext
    intro φ
    apply ContinuousMap.ext
    intro y
    change (X.ρ (f g)).hom (DFunLike.coe (F := C(G₂, _)) φ ((f g)⁻¹ * f y))
        = (X.ρ (f g)).hom (DFunLike.coe (F := C(G₂, _)) φ (f (g⁻¹ * y)))
    rw [map_mul f, map_inv f]

/-- The group-pullback of the `n`-fold `MultiInd.functor`, built by iterating
`Ipull`: for a coefficient `B : Action (TopModuleCat k) G₂` it is a morphism
(in `Action (TopModuleCat k) G₁`)

  `(res f).obj ((functor k G₂ n).obj B) ⟶ (functor k G₁ n).obj ((res f).obj B)`.

At `n = 0` both sides are `(res f).obj B` and the map is the identity; the step
composes `Ipull` with `I` applied to the previous stage. -/
-- blueprint.tex profinite-cohom:colim (degreewise inflation of homogeneous cochains)
noncomputable def pull (B : Action (TopModuleCat k) G₂) :
    ∀ n : ℕ,
      (Action.res (TopModuleCat k) f).obj ((MultiInd.functor k G₂ n).obj B) ⟶
        (MultiInd.functor k G₁ n).obj ((Action.res (TopModuleCat k) f).obj B)
  | 0 => 𝟙 _
  | n + 1 =>
      Ipull f hf ((MultiInd.functor k G₂ n).obj B) ≫ (I k G₁).map (pull B n)

/-- The group-pullback on `G`-invariants: a `G₂`-invariant vector (for the action
`X.ρ`) is in particular invariant under all `f g` (`g : G₁`), i.e. `G₁`-invariant
for the restricted action, so there is a canonical continuous linear inclusion
`(invariants k G₂).obj X ⟶ (invariants k G₁).obj ((res f).obj X)`. -/
-- blueprint.tex profinite-cohom:colim (invariants are inflated along f)
noncomputable def invRes (X : Action (TopModuleCat k) G₂) :
    (invariants k G₂).obj X ⟶ (invariants k G₁).obj ((Action.res (TopModuleCat k) f).obj X) :=
  TopModuleCat.ofHom
    { toLinearMap := Submodule.inclusion (fun _ hx g => hx (f g))
      cont := continuous_subtype_val.subtype_mk _ }

/-- The differential of `MultiInd.complex` is `MultiInd.d`. -/
lemma complex_d (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (i : ℕ) :
    (MultiInd.complex k G).d i (i + 1) = MultiInd.d k G i := by
  simp [MultiInd.complex]

/-- Pointwise unfolding of the differential `MultiInd.d` at a successor index:
`d = const - whiskerRight (d n) I`, evaluated at `X`. The `by exact` coerces the
second summand to the common hom type, matching `MultiInd.d`'s own definition. -/
lemma d_succ_app (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (n : ℕ) (X : Action (TopModuleCat k) G) :
    (MultiInd.d k G (n + 1)).app X =
      (by exact (const k G).app ((MultiInd.functor k G (n + 1)).obj X))
        - (by exact (I k G).map ((MultiInd.d k G n).app X)) := by
  rw [MultiInd.d_succ]; rfl

/-- Unfolding equation for `pull` at index `0`. -/
lemma pull_zero (B : Action (TopModuleCat k) G₂) :
    pull f hf B 0 = 𝟙 ((Action.res (TopModuleCat k) f).obj B) := rfl

/-- Unfolding equation for `pull` at a successor index. -/
lemma pull_succ (B : Action (TopModuleCat k) G₂) (n : ℕ) :
    pull f hf B (n + 1) =
      Ipull f hf ((MultiInd.functor k G₂ n).obj B) ≫ (I k G₁).map (pull f hf B n) := rfl

/-- Precomposition by `f` is compatible with the constant-cochain natural
transformation `const`: inflating along `f` a constant `G₂`-cochain gives the
constant `G₁`-cochain. -/
-- blueprint.tex profinite-cohom:colim (naturality of `const` under group-pullback)
lemma const_pull (X : Action (TopModuleCat k) G₂) :
    (Action.res (TopModuleCat k) f).map ((const k G₂).app X) ≫ Ipull f hf X =
      (const k G₁).app ((Action.res (TopModuleCat k) f).obj X) := by
  apply Action.hom_ext
  apply ConcreteCategory.ext
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousMap.ext
  intro y
  rfl

/-- Naturality of the one-slot group-pullback `Ipull` in the coefficient: it is a
natural transformation `I_{G₂} ⋙ res ⟶ res ⋙ I_{G₁}`. -/
-- blueprint.tex profinite-cohom:colim (naturality of `Ipull`)
@[reassoc]
lemma Ipull_naturality {X Y : Action (TopModuleCat k) G₂} (ψ : X ⟶ Y) :
    (Action.res (TopModuleCat k) f).map ((I k G₂).map ψ) ≫ Ipull f hf Y =
      Ipull f hf X ≫ (I k G₁).map ((Action.res (TopModuleCat k) f).map ψ) := by
  apply Action.hom_ext
  apply ConcreteCategory.ext
  apply ContinuousLinearMap.ext
  intro φ
  apply ContinuousMap.ext
  intro y
  rfl

omit [TopologicalSpace G₁] [IsTopologicalGroup G₁] [TopologicalSpace G₂]
  [IsTopologicalGroup G₂] in
/-- Naturality of the invariants-inflation `invRes` in the coefficient: it is a
natural transformation `invariants k G₂ ⟶ res f ⋙ invariants k G₁`. -/
-- blueprint.tex profinite-cohom:colim (naturality of `invRes`)
@[reassoc]
lemma invRes_naturality {X Y : Action (TopModuleCat k) G₂} (ψ : X ⟶ Y) :
    invRes f X ≫ (invariants k G₁).map ((Action.res (TopModuleCat k) f).map ψ) =
      (invariants k G₂).map ψ ≫ invRes f Y := by
  apply ConcreteCategory.ext
  apply ContinuousLinearMap.ext
  intro x
  rfl

-- blueprint.tex profinite-cohom:colim (inflation is a chain map)
set_option backward.isDefEq.respectTransparency false in
/-- **Chain-map property of the degreewise group-pullback.** The degreewise
pullbacks `pull` commute with the homogeneous-cochain differential
`MultiInd.d`, i.e. `pull` is a morphism of complexes of `Action`-objects.

Proved by induction on `n`, using that `d = const - whiskerRight (d n) I` is
natural in the group argument, so the square splits into the `const` part
(`const_pull` + naturality of `const`) and the whiskered part
(`Ipull_naturality` + the inductive hypothesis). -/
lemma pull_chain (B : Action (TopModuleCat k) G₂) : ∀ n : ℕ,
    pull f hf B n ≫ (MultiInd.d k G₁ n).app ((Action.res (TopModuleCat k) f).obj B) =
      (Action.res (TopModuleCat k) f).map ((MultiInd.d k G₂ n).app B) ≫ pull f hf B (n + 1)
  | 0 => by
      rw [MultiInd.d_zero, MultiInd.d_zero]
      change 𝟙 ((Action.res (TopModuleCat k) f).obj B) ≫
          (const k G₁).app ((Action.res (TopModuleCat k) f).obj B) =
        (Action.res (TopModuleCat k) f).map ((const k G₂).app B) ≫
          (Ipull f hf B ≫ (I k G₁).map (𝟙 ((Action.res (TopModuleCat k) f).obj B)))
      simp only [Category.id_comp]
      exact (const_pull f hf B).symm
  | n + 1 => by
      have ih := pull_chain B n
      rw [d_succ_app, d_succ_app, Functor.map_sub, Preadditive.comp_sub, Preadditive.sub_comp]
      -- The `const` part of the square holds definitionally (both `const`'s
      -- naturality and `const_pull` are `rfl`), so `congr 1` discharges it and
      -- leaves only the whiskered (`I`-applied) part.
      congr 1
      change pull f hf B (n + 1) ≫
          (I k G₁).map ((MultiInd.d k G₁ n).app ((Action.res (TopModuleCat k) f).obj B)) =
        (Action.res (TopModuleCat k) f).map ((I k G₂).map ((MultiInd.d k G₂ n).app B)) ≫
          pull f hf B (n + 1 + 1)
      rw [pull_succ f hf B n, pull_succ f hf B (n + 1), ← Category.assoc, Ipull_naturality,
        Category.assoc, ← Functor.map_comp, ih, Functor.map_comp, ← Category.assoc]

/-- The chain-map square at the level of `G`-invariants: the degreewise
invariants-pullback `invRes ≫ (invariants).map (pull)` commutes with the
differential `(invariants).map ((MultiInd.d _).app _)`. Combines the
Action-level chain-map property `pull_chain` with naturality of `invRes`. -/
-- blueprint.tex profinite-cohom:colim (inflation is a chain map, invariants level)
lemma invariants_square (B : Action (TopModuleCat k) G₂) (n : ℕ) :
    (invRes f ((MultiInd.functor k G₂ n).obj B) ≫ (invariants k G₁).map (pull f hf B n)) ≫
        (invariants k G₁).map ((MultiInd.d k G₁ n).app ((Action.res (TopModuleCat k) f).obj B)) =
      (invariants k G₂).map ((MultiInd.d k G₂ n).app B) ≫
        (invRes f ((MultiInd.functor k G₂ (n + 1)).obj B) ≫
          (invariants k G₁).map (pull f hf B (n + 1))) := by
  rw [Category.assoc, ← Functor.map_comp, pull_chain, Functor.map_comp, ← Category.assoc,
    invRes_naturality, Category.assoc]

/-- The morphism of `invariants`-valued cochain complexes underlying the
group-pullback, before the index-shifting restriction. Degreewise it is the
`G₂→G₁` invariants inclusion followed by `invariants` of the degreewise pullback.

The chain-map (commutativity with the differential) obligation is deferred to
`profinite-cohom-1-2-2-2-2`: the differential `MultiInd.d` is `const` minus a
whiskering of `d`, both natural in the group argument, so the square reduces to
naturality of `const` along `f`. -/
-- blueprint.tex profinite-cohom:colim (inflation is a chain map)
noncomputable def invariantsComplexPullback (B : Action (TopModuleCat k) G₂) :
    ((invariants k G₂).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((MultiInd.complex k G₂).asFunctor.obj B) ⟶
      ((invariants k G₁).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((MultiInd.complex k G₁).asFunctor.obj ((Action.res (TopModuleCat k) f).obj B)) where
  f n := invRes f ((MultiInd.functor k G₂ n).obj B) ≫ (invariants k G₁).map (pull f hf B n)
  comm' := by
    rintro i j hij
    obtain rfl : j = i + 1 := hij.symm
    simp only [Functor.mapHomologicalComplex_obj_d, HomologicalComplex.asFunctor_obj_d,
      complex_d]
    exact invariants_square f hf B i

/-- **Group-pullback (inflation) of homogeneous cochains.** For a continuous
group hom `f : G₁ →* G₂` and coefficient `B : Action (TopModuleCat k) G₂`, the
morphism of homogeneous-cochain complexes

  `(homogeneousCochains k G₂).obj B ⟶`
  `(homogeneousCochains k G₁).obj ((Action.res _ f).obj B)`

obtained by precomposing every cochain slot by `f` and inflating invariants along
`f`. The coefficient here is the canonical restriction of `B` along `f`; the
coefficient inclusion `A^U ↪ A` is composed downstream (`-1-2-2-2-3`). -/
-- blueprint.tex profinite-cohom:colim (group-pullback / inflation of cochains)
noncomputable def continuousGroupPullbackCochains (B : Action (TopModuleCat k) G₂) :
    (homogeneousCochains k G₂).obj B ⟶
      (homogeneousCochains k G₁).obj ((Action.res (TopModuleCat k) f).obj B) :=
  ((ComplexShape.embeddingUp'Add 1 1).restrictionFunctor (TopModuleCat k)).map
    (invariantsComplexPullback f hf B)

/-- **Congruence for the group-pullback composite along a propositional equality of
the group homomorphism** (fully general in the groups, unlike `cgpc_comp_congr`
which is specialised to `G`-quotients). Used to reconcile two group-hom composites
that are propositionally but not definitionally equal, intertwining the coefficient
maps via a `HEq`. Shared low-level home consumed by both `ContinuousRestriction`
and `ContinuousCohomologyTransport`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coherence for the group-pullback)
lemma cgpc_congr {φ ψ : G₁ →* G₂} (hφ : Continuous φ) (hψ : Continuous ψ) (e : φ = ψ)
    {B : Action (TopModuleCat k) G₂} {T : Action (TopModuleCat k) G₁}
    (cφ : (Action.res (TopModuleCat k) φ).obj B ⟶ T)
    (cψ : (Action.res (TopModuleCat k) ψ).obj B ⟶ T)
    (hc : HEq cφ cψ) :
    continuousGroupPullbackCochains φ hφ B ≫ (homogeneousCochains k G₁).map cφ
      = continuousGroupPullbackCochains ψ hψ B ≫ (homogeneousCochains k G₁).map cψ := by
  subst e
  obtain rfl : cφ = cψ := eq_of_heq hc
  rfl

/-!
## Functoriality of the group-pullback in the group homomorphism

The group-pullback `continuousGroupPullbackCochains` (and each of its building
blocks `Ipull`, `pull`, `invRes`, `invariantsComplexPullback`) is a
contravariant functor in the continuous group homomorphism: it turns a
composite `f.comp g` into the composite of the pullbacks (in the opposite order),
and the identity homomorphism into the identity morphism. These are the shared
engine consumed by the inflation-tower proofs (`profinite-cohom-1-2-2-2-4-*`).

All equalities hold up to the definitional identification
`(res g).obj ((res f).obj B) = (res (f.comp g)).obj B` (`Action.resComp` is
componentwise `Iso.refl`, so this is `rfl`).
-/

section Functoriality

variable {G₀ : Type u} [Group G₀] [TopologicalSpace G₀] [IsTopologicalGroup G₀]
variable (g : G₀ →* G₁) (hg : Continuous g)

/-- **Composition law for the one-slot pullback `Ipull`.** Pulling back along
`f.comp g` is pulling back along `f` then along `g`. -/
-- blueprint.tex profinite-cohom:colim (functoriality of the group-pullback)
lemma Ipull_comp (X : Action (TopModuleCat k) G₂) :
    Ipull (f.comp g) (hf.comp hg) X =
      (Action.res (TopModuleCat k) g).map (Ipull f hf X) ≫
        Ipull g hg ((Action.res (TopModuleCat k) f).obj X) := by
  apply Action.hom_ext
  apply ConcreteCategory.ext
  apply ContinuousLinearMap.ext
  intro φ
  apply ContinuousMap.ext
  intro y
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Composition law for the degreewise pullback `pull`.** Proved by induction
on the degree `n`, using naturality of `Ipull` to bridge the two coefficient
layers.

-- blueprint.tex profinite-cohom:colim (functoriality of the group-pullback) -/
lemma pull_comp (B : Action (TopModuleCat k) G₂) : ∀ n : ℕ,
    pull (f.comp g) (hf.comp hg) B n =
      (Action.res (TopModuleCat k) g).map (pull f hf B n) ≫
        pull g hg ((Action.res (TopModuleCat k) f).obj B) n
  | 0 => rfl
  | n + 1 => by
      have ih := pull_comp B n
      change
          ((Action.res (TopModuleCat k) g).map
                (Ipull f hf ((MultiInd.functor k G₂ n).obj B)) ≫
              Ipull g hg
                ((Action.res (TopModuleCat k) f).obj ((MultiInd.functor k G₂ n).obj B))) ≫
            (I k G₀).map (pull (f.comp g) (hf.comp hg) B n) =
          (Action.res (TopModuleCat k) g).map
              (Ipull f hf ((MultiInd.functor k G₂ n).obj B) ≫
                (I k G₁).map (pull f hf B n)) ≫
            Ipull g hg ((MultiInd.functor k G₁ n).obj ((Action.res (TopModuleCat k) f).obj B)) ≫
              (I k G₀).map (pull g hg ((Action.res (TopModuleCat k) f).obj B) n)
      rw [ih, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        Category.assoc, Category.assoc, Ipull_naturality_assoc]

omit [TopologicalSpace G₁] [IsTopologicalGroup G₁] [TopologicalSpace G₂]
  [IsTopologicalGroup G₂] [TopologicalSpace G₀] [IsTopologicalGroup G₀] in
/-- **Composition law for the invariants-inflation `invRes`.** -/
-- blueprint.tex profinite-cohom:colim (functoriality of the group-pullback)
lemma invRes_comp (X : Action (TopModuleCat k) G₂) :
    invRes (f.comp g) X =
      invRes f X ≫ invRes g ((Action.res (TopModuleCat k) f).obj X) := by
  apply ConcreteCategory.ext
  apply ContinuousLinearMap.ext
  intro x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Composition law for the invariants-complex pullback.** -/
lemma invariantsComplexPullback_comp (B : Action (TopModuleCat k) G₂) :
    invariantsComplexPullback (f.comp g) (hf.comp hg) B =
      invariantsComplexPullback f hf B ≫
        invariantsComplexPullback g hg ((Action.res (TopModuleCat k) f).obj B) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [invariantsComplexPullback, HomologicalComplex.comp_f, invRes_comp]
  rw [pull_comp, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
    invRes_naturality_assoc]

/-- **Composition law for the group-pullback of homogeneous cochains.** This is
the reusable functoriality engine consumed by the inflation-tower proofs. -/
-- blueprint.tex profinite-cohom:colim (functoriality of the group-pullback)
@[reassoc]
lemma continuousGroupPullbackCochains_comp (B : Action (TopModuleCat k) G₂) :
    continuousGroupPullbackCochains (f.comp g) (hf.comp hg) B =
      continuousGroupPullbackCochains f hf B ≫
        continuousGroupPullbackCochains g hg ((Action.res (TopModuleCat k) f).obj B) := by
  rw [continuousGroupPullbackCochains, continuousGroupPullbackCochains,
    continuousGroupPullbackCochains, invariantsComplexPullback_comp]
  exact CategoryTheory.Functor.map_comp _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- **Naturality of the degreewise pullback `pull` in the coefficient.** -/
-- blueprint.tex profinite-cohom:colim (naturality of the group-pullback)
lemma pull_naturality {X Y : Action (TopModuleCat k) G₂} (ψ : X ⟶ Y) : ∀ m : ℕ,
    (Action.res (TopModuleCat k) f).map ((MultiInd.functor k G₂ m).map ψ) ≫ pull f hf Y m =
      pull f hf X m ≫
        (MultiInd.functor k G₁ m).map ((Action.res (TopModuleCat k) f).map ψ)
  | 0 => by
      change (Action.res (TopModuleCat k) f).map ψ ≫ 𝟙 _ =
        𝟙 _ ≫ (Action.res (TopModuleCat k) f).map ψ
      rw [Category.comp_id, Category.id_comp]
  | m + 1 => by
      have ih := pull_naturality ψ m
      change
          (Action.res (TopModuleCat k) f).map
              ((I k G₂).map ((MultiInd.functor k G₂ m).map ψ)) ≫
            (Ipull f hf ((MultiInd.functor k G₂ m).obj Y) ≫ (I k G₁).map (pull f hf Y m)) =
          (Ipull f hf ((MultiInd.functor k G₂ m).obj X) ≫ (I k G₁).map (pull f hf X m)) ≫
            (I k G₁).map
              ((MultiInd.functor k G₁ m).map ((Action.res (TopModuleCat k) f).map ψ))
      rw [← Category.assoc, Ipull_naturality, Category.assoc, ← Functor.map_comp, ih,
        Functor.map_comp, ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- **Naturality of the invariants-complex pullback in the coefficient.** -/
-- blueprint.tex profinite-cohom:colim (naturality of the group-pullback)
lemma invariantsComplexPullback_naturality {X Y : Action (TopModuleCat k) G₂} (ψ : X ⟶ Y) :
    invariantsComplexPullback f hf X ≫
        ((invariants k G₁).mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((MultiInd.complex k G₁).asFunctor.map ((Action.res (TopModuleCat k) f).map ψ)) =
      ((invariants k G₂).mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((MultiInd.complex k G₂).asFunctor.map ψ) ≫
        invariantsComplexPullback f hf Y := by
  apply HomologicalComplex.hom_ext
  intro m
  change
    (invRes f ((MultiInd.functor k G₂ m).obj X) ≫ (invariants k G₁).map (pull f hf X m)) ≫
        (invariants k G₁).map
          ((MultiInd.functor k G₁ m).map ((Action.res (TopModuleCat k) f).map ψ)) =
      (invariants k G₂).map ((MultiInd.functor k G₂ m).map ψ) ≫
        (invRes f ((MultiInd.functor k G₂ m).obj Y) ≫ (invariants k G₁).map (pull f hf Y m))
  rw [Category.assoc, ← Functor.map_comp, ← pull_naturality, Functor.map_comp,
    ← Category.assoc, invRes_naturality, Category.assoc]

/-- **Naturality of the group-pullback of homogeneous cochains in the
coefficient.** -/
-- blueprint.tex profinite-cohom:colim (naturality of the group-pullback)
@[reassoc]
lemma continuousGroupPullbackCochains_naturality {X Y : Action (TopModuleCat k) G₂}
    (ψ : X ⟶ Y) :
    continuousGroupPullbackCochains f hf X ≫
        (homogeneousCochains k G₁).map ((Action.res (TopModuleCat k) f).map ψ) =
      (homogeneousCochains k G₂).map ψ ≫ continuousGroupPullbackCochains f hf Y := by
  set R := ((ComplexShape.embeddingUp'Add 1 1).restrictionFunctor (TopModuleCat k)) with hR
  change
    R.map (invariantsComplexPullback f hf X) ≫
        R.map (((invariants k G₁).mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((MultiInd.complex k G₁).asFunctor.map ((Action.res (TopModuleCat k) f).map ψ))) =
      R.map (((invariants k G₂).mapHomologicalComplex (ComplexShape.up ℕ)).map
          ((MultiInd.complex k G₂).asFunctor.map ψ)) ≫
        R.map (invariantsComplexPullback f hf Y)
  rw [← R.map_comp, ← R.map_comp]
  exact congrArg R.map (invariantsComplexPullback_naturality f hf ψ)

section Identity

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Identity law for the one-slot pullback `Ipull`.** -/
-- blueprint.tex profinite-cohom:colim (functoriality of the group-pullback)
lemma Ipull_id (X : Action (TopModuleCat k) G) :
    Ipull (MonoidHom.id G) continuous_id X = 𝟙 ((I k G).obj X) := by
  apply Action.hom_ext
  apply ConcreteCategory.ext
  apply ContinuousLinearMap.ext
  intro φ
  apply ContinuousMap.ext
  intro y
  rfl

/-- **Identity law for the degreewise pullback `pull`.** -/
-- blueprint.tex profinite-cohom:colim (functoriality of the group-pullback)
lemma pull_id (B : Action (TopModuleCat k) G) : ∀ n : ℕ,
    pull (MonoidHom.id G) continuous_id B n = 𝟙 ((MultiInd.functor k G n).obj B)
  | 0 => rfl
  | n + 1 => by
      have ih := pull_id B n
      rw [pull_succ, Ipull_id, ih]
      rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **Identity law for the invariants-inflation `invRes`.** -/
-- blueprint.tex profinite-cohom:colim (functoriality of the group-pullback)
lemma invRes_id (X : Action (TopModuleCat k) G) :
    invRes (MonoidHom.id G) X = 𝟙 ((invariants k G).obj X) := by
  apply ConcreteCategory.ext
  apply ContinuousLinearMap.ext
  intro x
  rfl

/-- **Identity law for the invariants-complex pullback.** -/
-- blueprint.tex profinite-cohom:colim (functoriality of the group-pullback)
lemma invariantsComplexPullback_id (B : Action (TopModuleCat k) G) :
    invariantsComplexPullback (MonoidHom.id G) continuous_id B = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [invariantsComplexPullback, HomologicalComplex.id_f, invRes_id, pull_id]
  rfl

/-- **Identity law for the group-pullback of homogeneous cochains.** -/
-- blueprint.tex profinite-cohom:colim (functoriality of the group-pullback)
lemma continuousGroupPullbackCochains_id (B : Action (TopModuleCat k) G) :
    continuousGroupPullbackCochains (MonoidHom.id G) continuous_id B = 𝟙 _ := by
  rw [continuousGroupPullbackCochains, invariantsComplexPullback_id]
  exact CategoryTheory.Functor.map_id _ _

end Identity

end Functoriality

/-!
## Specialisation to the inflation maps `continuousInf` / `continuousInflationMap`

We now specialise the reusable group-pullback `continuousGroupPullbackCochains` to
the quotient maps `G ↠ G ⧸ U` (resp. `G ⧸ V ↠ G ⧸ U`) with the coefficient
inclusions `A^U ↪ A` (resp. `A^U ↪ A^V`), obtaining the continuous-cohomology
inflation morphisms.
-/

section Specialisation

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open scoped Classical in
/-- The `G`-equivariant coefficient inclusion `A^U ↪ A` used by `continuousInf`:
as a morphism in `Action (TopModuleCat k) G` from the restriction of `A^U` along
`G ↠ G ⧸ U` to the discrete model of `A`. Its underlying map is the submodule
inclusion of the fixed points; equivariance is the intertwining property of
`Representation.quotientToInvariants_lift`. -/
-- blueprint.tex profinite-cohom:colim (coefficient inclusion `A^U ↪ A`)
noncomputable def coeffInf (A : Rep k G) (U : OpenNormalSubgroup G) :
    (Action.res (TopModuleCat k) (QuotientGroup.mk' (U : Subgroup G))).obj
        (fixedRepTop A U) ⟶ discreteModel A where
  hom :=
    letI : TopologicalSpace (fixedRep A (U : Subgroup G)) := ⊥
    letI : TopologicalSpace A := ⊥
    haveI : DiscreteTopology (fixedRep A (U : Subgroup G)) := ⟨rfl⟩
    haveI : DiscreteTopology A := ⟨rfl⟩
    haveI : ContinuousAdd (fixedRep A (U : Subgroup G)) := ⟨continuous_of_discreteTopology⟩
    haveI : ContinuousSMul k (fixedRep A (U : Subgroup G)) := ⟨continuous_of_discreteTopology⟩
    haveI : ContinuousAdd A := ⟨continuous_of_discreteTopology⟩
    haveI : ContinuousSMul k A := ⟨continuous_of_discreteTopology⟩
    TopModuleCat.ofHom
    { toLinearMap := Submodule.subtype _
      cont := continuous_of_discreteTopology }
  comm := fun g => by
    apply ConcreteCategory.ext
    apply ContinuousLinearMap.ext
    intro x
    rfl

/-- The quotient projection `G ⧸ V ↠ G ⧸ U` for `V ≤ U` (both normal), as a
group homomorphism. -/
@[reducible] noncomputable def quotQuotMap {V U : Subgroup G} [V.Normal] [U.Normal]
    (h : V ≤ U) : G ⧸ V →* G ⧸ U :=
  QuotientGroup.map V U (MonoidHom.id G) (by simpa using h)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Transitivity of the quotient projections: for `W ≤ V ≤ U` (all normal),
`quotQuotMap (h₂.trans h₁) = (quotQuotMap h₁).comp (quotQuotMap h₂)`. -/
-- blueprint.tex profinite-cohom:colim (the quotient projections compose)
lemma quotQuotMap_comp {W V U : Subgroup G} [W.Normal] [V.Normal] [U.Normal]
    (h₁ : V ≤ U) (h₂ : W ≤ V) :
    quotQuotMap (h₂.trans h₁) = (quotQuotMap h₁).comp (quotQuotMap h₂) := by
  refine MonoidHom.ext fun x => ?_
  induction x using QuotientGroup.induction_on with
  | _ g => rfl

/-- The `G ⧸ V`-equivariant coefficient inclusion `A^U ↪ A^V` used by
`continuousInflationMap`: as a morphism in `Action (TopModuleCat k) (G ⧸ V)` from
the restriction of `A^U` along `G ⧸ V ↠ G ⧸ U` to `A^V`. Its underlying map is
the monotone inclusion of fixed submodules (`fixedIncl`). -/
-- blueprint.tex profinite-cohom:colim (coefficient inclusion `A^U ↪ A^V`)
noncomputable def coeffInfl (A : Rep k G) {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (Action.res (TopModuleCat k) (quotQuotMap h)).obj (fixedRepTop A U) ⟶
      fixedRepTop A V where
  hom :=
    letI : TopologicalSpace (fixedRep A (U : Subgroup G)) := ⊥
    letI : TopologicalSpace (fixedRep A (V : Subgroup G)) := ⊥
    haveI : DiscreteTopology (fixedRep A (U : Subgroup G)) := ⟨rfl⟩
    haveI : DiscreteTopology (fixedRep A (V : Subgroup G)) := ⟨rfl⟩
    haveI : ContinuousAdd (fixedRep A (U : Subgroup G)) := ⟨continuous_of_discreteTopology⟩
    haveI : ContinuousSMul k (fixedRep A (U : Subgroup G)) := ⟨continuous_of_discreteTopology⟩
    haveI : ContinuousAdd (fixedRep A (V : Subgroup G)) := ⟨continuous_of_discreteTopology⟩
    haveI : ContinuousSMul k (fixedRep A (V : Subgroup G)) := ⟨continuous_of_discreteTopology⟩
    TopModuleCat.ofHom
    { toLinearMap := Submodule.inclusion (invariants_comp_subtype_mono (A := A) h)
      cont := continuous_of_discreteTopology }
  comm := fun g => by
    apply ConcreteCategory.ext
    apply ContinuousLinearMap.ext
    intro x
    refine QuotientGroup.induction_on g fun g => ?_
    rfl

-- blueprint.tex profinite-cohom:colim (coefficient inclusions compose)
omit [IsTopologicalGroup G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Transitivity of the coefficient inclusions.** For `W ≤ V ≤ U` open normal,
the pullback along `G ⧸ W ↠ G ⧸ V` of the inclusion `A^U ↪ A^V`, followed by
`A^V ↪ A^W`, equals the inclusion `A^U ↪ A^W`. Both underlying maps are the
monotone `Submodule.inclusion` of fixed submodules. -/
lemma coeffInfl_comp_heq (A : Rep k G) {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) :
    HEq ((Action.res (TopModuleCat k) (quotQuotMap h₂)).map (coeffInfl A h₁) ≫ coeffInfl A h₂)
        (coeffInfl A (h₂.trans h₁)) := by
  have hobj :
      (Action.res (TopModuleCat k) ((quotQuotMap h₁).comp (quotQuotMap h₂))).obj
          (fixedRepTop A U)
        = (Action.res (TopModuleCat k) (quotQuotMap (h₂.trans h₁))).obj (fixedRepTop A U) :=
    congrArg (fun φ => (Action.res (TopModuleCat k) φ).obj (fixedRepTop A U))
      (quotQuotMap_comp h₁ h₂).symm
  have hforget : (eqToHom hobj).hom
      = eqToHom (congrArg
          (Action.forget (TopModuleCat k) (G ⧸ (W : Subgroup G))).obj hobj) :=
    eqToHom_map (Action.forget (TopModuleCat k) (G ⧸ (W : Subgroup G))) hobj
  refine (conj_eqToHom_iff_heq _ _ hobj rfl).mp ?_
  simp only [eqToHom_refl, Category.comp_id]
  apply Action.hom_ext
  simp only [Action.comp_hom, hforget]
  apply ConcreteCategory.ext
  apply ContinuousLinearMap.ext
  intro x
  rfl

/-- Congruence for the group-pullback composite along a *propositional* equality
of the group homomorphism (used to reconcile `quotQuotMap (h₂.trans h₁)` with
`(quotQuotMap h₁).comp (quotQuotMap h₂)`, which are equal but not defeq). -/
lemma cgpc_comp_congr (A : Rep k G) {W U : OpenNormalSubgroup G}
    {φ ψ : (G ⧸ (W : Subgroup G)) →* (G ⧸ (U : Subgroup G))}
    (hφ : Continuous φ) (hψ : Continuous ψ) (e : φ = ψ)
    (cφ : (Action.res (TopModuleCat k) φ).obj (fixedRepTop A U) ⟶ fixedRepTop A W)
    (cψ : (Action.res (TopModuleCat k) ψ).obj (fixedRepTop A U) ⟶ fixedRepTop A W)
    (hc : HEq cφ cψ) :
    continuousGroupPullbackCochains φ hφ (fixedRepTop A U) ≫
        (homogeneousCochains k (G ⧸ (W : Subgroup G))).map cφ
      = continuousGroupPullbackCochains ψ hψ (fixedRepTop A U) ≫
        (homogeneousCochains k (G ⧸ (W : Subgroup G))).map cψ := by
  subst e
  obtain rfl : cφ = cψ := eq_of_heq hc
  rfl

variable (A : Rep k G) (n : ℕ)

/-- **Continuous inflation** `Hⁿ_cont(G ⧸ U, A^U) ⟶ Hⁿ_cont(G, A)** (canonical
cocone map). For `U : OpenNormalSubgroup G` it is the group-pullback along the
quotient `G ↠ G ⧸ U`, followed by the coefficient inclusion `A^U ↪ A`, passed to
homology. -/
-- blueprint.tex foundations:inf / profinite-cohom:colim (canonical map to Hⁿ(G,A))
noncomputable def continuousInf (U : OpenNormalSubgroup G) :
    (continuousCohomology k (G ⧸ (U : Subgroup G)) n).obj (fixedRepTop A U) ⟶
      (continuousCohomology k G n).obj (discreteModel A) :=
  (HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) n).map
    (continuousGroupPullbackCochains (QuotientGroup.mk' (U : Subgroup G))
        QuotientGroup.continuous_mk (fixedRepTop A U) ≫
      (homogeneousCochains k G).map (coeffInf A U))

/-- **Finite-layer continuous inflation** `Hⁿ_cont(G ⧸ U, A^U) ⟶ Hⁿ_cont(G ⧸ V, A^V)`
for `V ≤ U` (both open normal). It is the group-pullback along the quotient
`G ⧸ V ↠ G ⧸ U`, followed by the coefficient inclusion `A^U ↪ A^V`, passed to
homology. -/
-- blueprint.tex profinite-cohom:colim (inflation Hⁿ(G/U,A^U) → Hⁿ(G/V,A^V))
noncomputable def continuousInflationMap {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (continuousCohomology k (G ⧸ (U : Subgroup G)) n).obj (fixedRepTop A U) ⟶
      (continuousCohomology k (G ⧸ (V : Subgroup G)) n).obj (fixedRepTop A V) :=
  (HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) n).map
    (continuousGroupPullbackCochains (quotQuotMap h)
        (by haveI : DiscreteTopology (G ⧸ (V : Subgroup G)) :=
              QuotientGroup.discreteTopology_iff.mpr V.toOpenSubgroup.isOpen'
            exact continuous_of_discreteTopology)
        (fixedRepTop A U) ≫
      (homogeneousCochains k (G ⧸ (V : Subgroup G))).map (coeffInfl A h))

omit [IsTopologicalGroup G] in
/-- **Compatibility of the coefficient inclusions.** The composite
`A^U ↪ A^V ↪ A` (the finite-layer inclusion `coeffInfl` restricted along
`G ↠ G ⧸ V`, then `coeffInf A V`) equals the direct inclusion `A^U ↪ A`
(`coeffInf A U`). Both underlying maps are the submodule inclusion of the
`U`-fixed points into `A`, so the equality is definitional at the element
level. -/
-- blueprint.tex profinite-cohom:colim (coefficient inclusions compose)
lemma coeffInfl_res_comp_coeffInf {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (Action.res (TopModuleCat k) (QuotientGroup.mk' (V : Subgroup G))).map (coeffInfl A h) ≫
        coeffInf A V = coeffInf A U := by
  apply Action.hom_ext
  apply ConcreteCategory.ext
  apply ContinuousLinearMap.ext
  intro x
  rfl

/-- **Cocone compatibility** of the continuous inflation tower: for `V ≤ U`
(both open normal), inflating from the `U`-layer to the `V`-layer then applying
the canonical map to `Hⁿ_cont(G, A)` recovers the canonical `U`-layer map. -/
-- blueprint.tex profinite-cohom:colim (the continuousInf maps form a cocone)
theorem continuousInflationMap_comp_continuousInf {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    continuousInflationMap A n h ≫ continuousInf A n V = continuousInf A n U := by
  -- Reduce to the cochain-complex level: both composites are `homologyFunctor.map`
  -- of a morphism of homogeneous-cochain complexes, and those two morphisms agree.
  have key :
      (continuousGroupPullbackCochains (quotQuotMap h)
          (by haveI : DiscreteTopology (G ⧸ (V : Subgroup G)) :=
                QuotientGroup.discreteTopology_iff.mpr V.toOpenSubgroup.isOpen'
              exact continuous_of_discreteTopology)
          (fixedRepTop A U) ≫
        (homogeneousCochains k (G ⧸ (V : Subgroup G))).map (coeffInfl A h)) ≫
        (continuousGroupPullbackCochains (QuotientGroup.mk' (V : Subgroup G))
            QuotientGroup.continuous_mk (fixedRepTop A V) ≫
          (homogeneousCochains k G).map (coeffInf A V)) =
      continuousGroupPullbackCochains (QuotientGroup.mk' (U : Subgroup G))
          QuotientGroup.continuous_mk (fixedRepTop A U) ≫
        (homogeneousCochains k G).map (coeffInf A U) := by
    simp only [Category.assoc]
    rw [← continuousGroupPullbackCochains_naturality_assoc, ← Functor.map_comp,
      coeffInfl_res_comp_coeffInf, ← Category.assoc,
      ← continuousGroupPullbackCochains_comp]
    -- `(quotQuotMap h).comp (mk' V) = mk' U` definitionally on `G`, so both
    -- group-pullbacks agree.
    rfl
  have key2 := congrArg
    (HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) n).map key
  rw [Functor.map_comp] at key2
  exact key2

/-- The underlying morphism of an `eqToHom` in `Action V G` is the `eqToHom` of
the underlying object equality. -/
lemma action_eqToHom_hom {V : Type*} [CategoryTheory.Category V] {Grp : Type*} [Monoid Grp]
    {M N : Action V Grp} (h : M = N) :
    (eqToHom h).hom = eqToHom (congrArg (fun X : Action V Grp => X.V) h) := by
  subst h; rfl

omit [DiscreteTopology k] in
/-- The group-pullback of homogeneous cochains along a group hom equal to the
identity is the coherence isomorphism `eqToHom`. Proved by substituting the
equality with the identity and invoking `continuousGroupPullbackCochains_id`. -/
-- blueprint.tex profinite-cohom:colim (functoriality of the group-pullback)
lemma continuousGroupPullbackCochains_refl_eqToHom
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {f : H →* H} (hf : Continuous ⇑f) (B : Action (TopModuleCat k) H)
    (hfid : f = MonoidHom.id H)
    (hobj : (Action.res (TopModuleCat k) f).obj B = B) :
    continuousGroupPullbackCochains f hf B
      = eqToHom (congrArg (homogeneousCochains k H).obj hobj).symm := by
  subst hfid
  rw [show continuousGroupPullbackCochains (MonoidHom.id H) hf B = 𝟙 _ from
    continuousGroupPullbackCochains_id B]
  exact (eqToHom_refl _ _).symm

omit [IsTopologicalGroup G] in
/-- The coefficient inclusion `A^U ↪ A^U` used by the identity inflation is the
coherence isomorphism `eqToHom`: its underlying map is the identity inclusion of
`A^U` into itself. -/
-- blueprint.tex profinite-cohom:colim (coefficient inclusion, identity case)
lemma coeffInfl_refl_eqToHom (U : OpenNormalSubgroup G)
    (hobj : (Action.res (TopModuleCat k) (quotQuotMap (le_refl (U : Subgroup G)))).obj
        (fixedRepTop A U) = fixedRepTop A U) :
    coeffInfl A (le_refl (U : Subgroup G)) = eqToHom hobj := by
  apply Action.hom_ext
  rw [action_eqToHom_hom]
  change (coeffInfl A (le_refl (U : Subgroup G))).hom
      = eqToHom (rfl : (fixedRepTop A U).V = (fixedRepTop A U).V)
  rw [eqToHom_refl]
  apply ConcreteCategory.ext
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- Functoriality of the continuous inflation tower: the identity inflation is
the identity map. -/
-- blueprint.tex profinite-cohom:colim (functoriality of the transition maps)
theorem continuousInflationMap_refl (U : OpenNormalSubgroup G) :
    continuousInflationMap A n (le_refl (U : Subgroup G)) = 𝟙 _ := by
  rw [continuousInflationMap]
  -- Reduce to the cochain level; the cochain composite is the identity.
  refine Eq.trans (congrArg _ ?_) (CategoryTheory.Functor.map_id
    (HomologicalComplex.homologyFunctor (TopModuleCat k) (ComplexShape.up ℕ) n) _)
  -- The restricted coefficient object equals the coefficient itself
  -- (no continuity data enters `res.obj`, so the `hq` rewrite is motive-safe).
  have hq : quotQuotMap (le_refl (U : Subgroup G)) = MonoidHom.id _ :=
    QuotientGroup.map_id _
  have hobj : (Action.res (TopModuleCat k) (quotQuotMap (le_refl (U : Subgroup G)))).obj
      (fixedRepTop A U) = fixedRepTop A U := by rw [hq]; rfl
  -- The group-pullback along the identity group hom is the coherence iso.
  rw [continuousGroupPullbackCochains_refl_eqToHom (hfid := hq) (hobj := hobj),
    coeffInfl_refl_eqToHom (hobj := hobj), eqToHom_map, eqToHom_trans, eqToHom_refl]

-- blueprint.tex profinite-cohom:colim (functoriality of the transition maps)
set_option backward.isDefEq.respectTransparency false in
/-- Functoriality of the continuous inflation tower: transitivity for
`W ≤ V ≤ U`. -/
theorem continuousInflationMap_comp {W V U : OpenNormalSubgroup G}
    (h₁ : (V : Subgroup G) ≤ (U : Subgroup G))
    (h₂ : (W : Subgroup G) ≤ (V : Subgroup G)) :
    continuousInflationMap A n h₁ ≫ continuousInflationMap A n h₂
      = continuousInflationMap A n (h₂.trans h₁) := by
  rw [continuousInflationMap, continuousInflationMap, continuousInflationMap,
    ← Functor.map_comp]
  congr 1
  -- Work at the level of cochain-complex morphisms: commute the coefficient
  -- inclusion past the second group-pullback (naturality), merge the two
  -- coefficient inclusions (`coeffInfl_comp_heq`), and merge the two
  -- group-pullbacks (composition law), reconciling `quotQuotMap (h₂.trans h₁)`
  -- with `(quotQuotMap h₁).comp (quotQuotMap h₂)` via `cgpc_comp_congr`.
  rw [Category.assoc, ← continuousGroupPullbackCochains_naturality_assoc,
    ← Functor.map_comp, ← Category.assoc,
    ← continuousGroupPullbackCochains_comp]
  exact cgpc_comp_congr A _ _ (quotQuotMap_comp h₁ h₂).symm _ _
    (coeffInfl_comp_heq A h₁ h₂)

end Specialisation

end CFT.ProfiniteCohomology
