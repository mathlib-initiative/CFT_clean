/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.Cochain
import CFT.Foundations.CompleteStandardComplexRelabelIso
import CFT.ProfiniteCohomology.Deflation
import CFT.ProfiniteCup.CompatPosDiscBothHeart
import CFT.ProfiniteCup.CompatLeibnizCore

/-!
# ⊥-layer / group-relabel transport of a diagonal approximation

blueprint.tex `prop:profinite-cup-compat` (v'-β) / `profinite-cup:cts-delta`.

This module builds the reusable **group-relabel transport primitive** for the
diagonal approximation `CFT.Cup.DiagonalApprox`, and instantiates it at the
`⊥`-layer collapse `quotientBot : (G ⧸ W) ⧸ ⊥ ≃* G ⧸ W`.

The profinite compatibility proof `deflLayer_chainLeibniz_both`
(`CompatPosDiscBothHeart.lean`) is stated over a **finite discrete** ambient.
Its intended profinite instantiation takes ambient `H := G ⧸ W` (finite) and
subgroup `V := (⊥ : Subgroup H)`; the complete standard resolution then lives
over `H ⧸ ⊥ = (G ⧸ W) ⧸ ⊥`, which is *not* definitionally `G ⧸ W`.  To move a
`DiagonalApprox ℤ (G ⧸ W)` cup datum into that model we transport it along the
group isomorphism `e := QuotientGroup.quotientBot`.

## Main definitions

* `CFT.Cup.DiagonalApprox.relabel e D` — for a finite-group isomorphism
  `e : G₁ ≃* G₂` and `D : DiagonalApprox k G₂`, the transported diagonal
  approximation `DiagonalApprox k G₁`, whose maps are `D.φ` conjugated by the
  chain iso `completeStandardComplexRelabelIso e` (using that `Rep.resFunctor` is
  strictly monoidal on the tensor of morphisms, `resFunctor_map_tensorHom`).

## Main results

* `CFT.Cup.DiagonalApprox.relabel_φ` — the defining commutation identity for the
  relabelled maps `(D.relabel e).φ p q`.

## Reuse

* `completeStandardComplexRelabelIso`
  (`Foundations/CompleteStandardComplexRelabelIso.lean`) — the assembled
  two-sided group-relabel chain iso, with `@[simp]` degreewise components.
* `Rep.resFunctor` monoidality on morphisms (`resFunctor_map_tensorHom`, proved
  here as `Rep.resFunctor` does not change carriers).
* `CFT.Cup.DiagonalApprox` (`Cup/Diagonal.lean`) — the structure being
  transported; `CFT.Cup.cochainCup` (`Cup/Cochain.lean`) consumes the result.
-/

open CategoryTheory MonoidalCategory

namespace CFT.Cup

-- `port-source` pinned `attribute [local instance] Fintype.ofFinite` file-wide; the port standard
-- (rule 1) forbids file-level `attribute [local instance]`, so a named local instance supplies the
-- same `Fintype.ofFinite` datum (idiom of `CFT/ProfiniteCup/DeflationFiberSum.lean`).
private noncomputable local instance instFintypeOfFiniteCDLBR (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

open CFT.Foundations

section Relabel

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]
variable [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂]

/-- **Strict monoidality on morphisms of `Rep.resFunctor`** for a general monoid
homomorphism: `res` does not change underlying carriers, so the restriction of a
tensor of morphisms is the tensor of the restrictions.  (Generalises the
subgroup-restriction lemma `resFunctor_map_tensorHom` of
`Cup/FunctorialTate.lean` to an arbitrary `f : H →* G`.) -/
lemma resFunctor_map_tensorHom {H G : Type u} [Group H] [Group G] (f : H →* G)
    {A A' B B' : Rep k G} (a : A ⟶ A') (b : B ⟶ B') :
    (Rep.resFunctor f).map (MonoidalCategory.tensorHom a b)
      = MonoidalCategory.tensorHom ((Rep.resFunctor f).map a)
          ((Rep.resFunctor f).map b) := by
  apply Rep.hom_ext
  rfl

local notation3 "X₁" => completeStandardComplex k G₁
local notation3 "X₂" => completeStandardComplex k G₂

/-- **Strict monoidality on objects of `Rep.resFunctor`**, packaged as the
identity isomorphism `res (A ⊗ B) ≅ res A ⊗ res B`.  Restriction does not change
underlying carriers, so the two objects are definitionally equal; stating it with
*abstract* `A`, `B` keeps the `whnf` check cheap (it never unfolds the huge
`completeStandardComplex.X` objects that arise on instantiation). -/
noncomputable def resTensorIso {H G : Type u} [Group H] [Group G] (f : H →* G)
    (A B : Rep k G) :
    (Rep.resFunctor f).obj (A ⊗ B) ≅
      (Rep.resFunctor f).obj A ⊗ (Rep.resFunctor f).obj B :=
  Iso.refl _

/-- The transported diagonal maps: `D.φ p q` conjugated by the group-relabel
chain iso `completeStandardComplexRelabelIso e`.  The map
`(Rep.resFunctor e).map (D.φ p q)` has target `res (X₂_p ⊗ X₂_q)`; the identity
comparison `resTensorIso` rewrites it as `res X₂_p ⊗ res X₂_q` so that
post-composing with `inv.f p ⊗ inv.f q` lands in `X₁_p ⊗ X₁_q`. -/
noncomputable def relabelφ (e : G₁ ≃* G₂) (D : DiagonalApprox k G₂) (p q : ℤ) :
    (X₁).X (p + q) ⟶ (X₁).X p ⊗ (X₁).X q :=
  (completeStandardComplexRelabelIso e).hom.f (p + q) ≫
    (Rep.resFunctor e.toMonoidHom).map (D.φ p q) ≫
      (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom ≫
      MonoidalCategory.tensorHom
        ((completeStandardComplexRelabelIso e).inv.f p)
        ((completeStandardComplexRelabelIso e).inv.f q)

@[simp] lemma resTensorIso_hom {H G : Type u} [Group H] [Group G] (f : H →* G)
    (A B : Rep k G) :
    (resTensorIso (k := k) f A B).hom = 𝟙 _ := rfl

@[simp] lemma resTensorIso_inv {H G : Type u} [Group H] [Group G] (f : H →* G)
    (A B : Rep k G) :
    (resTensorIso (k := k) f A B).inv = 𝟙 _ := rfl

/-- **Restriction fixes the left unitor.**  `Rep.res` does not change carriers, so
it carries the left unitor of `Rep k G` to the left unitor of `Rep k H`
(definitional equality of the underlying `TensorProduct.lid` maps).  Stated with
*abstract* `X` to keep the `whnf` cheap. -/
lemma res_leftUnitor_hom {H G : Type u} [Group H] [Group G] (f : H →* G)
    (X : Rep k G) :
    (Rep.resFunctor f).map (λ_ X).hom = (λ_ ((Rep.resFunctor f).obj X)).hom := by
  apply Rep.hom_ext
  rfl

/-- Absorbing the identity comparison `resTensorIso` into a tensor of restricted
morphisms: `τ ≫ (R a ⊗ R b) = R (a ⊗ b)`.  Stated with *abstract* `A`, `B` so the
`whnf`/`rw` object matching stays cheap (never unfolding `completeStandardComplex`
objects on instantiation). -/
lemma resTensorIso_hom_comp_map_tensorHom {H G : Type u} [Group H] [Group G]
    (f : H →* G) {A B A' B' : Rep k G} (a : A ⟶ A') (b : B ⟶ B') :
    (resTensorIso f A B).hom ≫ MonoidalCategory.tensorHom
        ((Rep.resFunctor f).map a) ((Rep.resFunctor f).map b)
      = (Rep.resFunctor f).map (MonoidalCategory.tensorHom a b) := by
  apply Rep.hom_ext
  rfl

/-- Associated form of `resTensorIso_hom_comp_map_tensorHom` (with a trailing
morphism `rest`), for rewriting inside a longer composite. -/
lemma resTensorIso_hom_comp_map_tensorHom_assoc {H G : Type u} [Group H] [Group G]
    (f : H →* G) {A B A' B' Z : Rep k G} (a : A ⟶ A') (b : B ⟶ B')
    (rest : (A' ⊗ B') ⟶ Z) :
    (resTensorIso f A B).hom ≫ MonoidalCategory.tensorHom
        ((Rep.resFunctor f).map a) ((Rep.resFunctor f).map b) ≫ (Rep.resFunctor f).map rest
      = (Rep.resFunctor f).map (MonoidalCategory.tensorHom a b ≫ rest) := by
  apply Rep.hom_ext
  rfl

/-- **Naturality of the identity comparison `resTensorIso` in the right tensor
slot.**  `res (𝟙_A ⊗ b) ≫ τ = τ ≫ (𝟙 ⊗ res b)`; both sides are the underlying
`id ⊗ b` map since `res` never changes carriers.  Used to slide the right
differential summand `𝟙 ⊗ X₂.d` of `eq:cup-diag-chain` past the `resTensorIso`
comparison in the group-relabel transport. -/
lemma resTensorIso_hom_naturality_left {H G : Type u} [Group H] [Group G]
    (f : H →* G) {A B B' : Rep k G} (b : B ⟶ B') :
    (Rep.resFunctor f).map (MonoidalCategory.tensorHom (𝟙 A) b)
        ≫ (resTensorIso f A B').hom
      = (resTensorIso f A B).hom
        ≫ MonoidalCategory.tensorHom (𝟙 ((Rep.resFunctor f).obj A))
            ((Rep.resFunctor f).map b) := by
  apply Rep.hom_ext
  rfl

/-- **Naturality of the identity comparison `resTensorIso` in the left tensor
slot.**  `res (a ⊗ 𝟙_B) ≫ τ = τ ≫ (res a ⊗ 𝟙)`; both sides are the underlying
`a ⊗ id` map since `res` never changes carriers.  Used to slide the left
differential summand `X₂.d ⊗ 𝟙` of `eq:cup-diag-chain` past the `resTensorIso`
comparison in the group-relabel transport. -/
lemma resTensorIso_hom_naturality_right {H G : Type u} [Group H] [Group G]
    (f : H →* G) {A A' B : Rep k G} (a : A ⟶ A') :
    (Rep.resFunctor f).map (MonoidalCategory.tensorHom a (𝟙 B))
        ≫ (resTensorIso f A' B).hom
      = (resTensorIso f A B).hom
        ≫ MonoidalCategory.tensorHom ((Rep.resFunctor f).map a)
            (𝟙 ((Rep.resFunctor f).obj B)) := by
  apply Rep.hom_ext
  rfl

/-- **`eqToHom`/degree-reindexing commutes with a chain-map component.**  For a
morphism of homological complexes `f : C ⟶ D` and an index equality `h : i = j`,
the reindexing `eqToHom` commutes past the degreewise component `f.f`.  Used to
pull the `eqToHom` degree bookkeeping of the diagonal chain identity through the
relabel chain iso. -/
private lemma eqToHom_comp_homf {V : Type*} [CategoryTheory.Category V]
    [CategoryTheory.Limits.HasZeroMorphisms V]
    {c : ComplexShape ℤ} {C D : HomologicalComplex V c} (f : C ⟶ D) {i j : ℤ}
    (h : i = j) :
    eqToHom (congrArg C.X h) ≫ f.f j = f.f i ≫ eqToHom (congrArg D.X h) := by
  subst h; simp

/-- **Per-term transport of the left diagonal summand `(∂ ⊗ 1) φ_{p+1,q}`.**
This is the `A1 = T1` obligation isolated by the term-mode assembly of
`DiagonalApprox.relabel`'s `chain` field: the group-relabel chain iso conjugates
the `p`-differential summand of `eq:cup-diag-chain`.  Poison-free per-term
identity (no LHS differential, no `D.chain`, no sum), pushing `ι.inv`'s chain-map
property and the `eqToHom` degree bookkeeping through a single tensor slot. -/
private lemma relabelφ_chain_termL (e : G₁ ≃* G₂) (D : DiagonalApprox k G₂)
    (p q : ℤ) :
    (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
        ≫ ((Rep.resFunctor e.toMonoidHom).map
            ((eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ D.φ (p + 1) q)
              ≫ MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q)))
            ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
            ≫ MonoidalCategory.tensorHom
                ((completeStandardComplexRelabelIso e).inv.f p)
                ((completeStandardComplexRelabelIso e).inv.f q))
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ relabelφ e D (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X₁).d (p + 1) p) (𝟙 ((X₁).X q)) := by
  have h₀ : (p + q + 1 : ℤ) = (p + 1) + q := by ring
  -- Chain-map property of `ι.inv` at `(p+1, p)`: push `ι.inv` past the
  -- `p`-differential.  `((resFunctor e).mapHomologicalComplex _).obj X₂` has
  -- differential `(resFunctor e).map (X₂.d _ _)`, so `inv.comm` reads:
  --   `R.map (X₂.d (p+1) p) ≫ ι.inv.f p = ι.inv.f (p+1) ≫ X₁.d (p+1) p`.
  have hinv : (Rep.resFunctor e.toMonoidHom).map ((X₂).d (p + 1) p)
        ≫ (completeStandardComplexRelabelIso e).inv.f p
      = (completeStandardComplexRelabelIso e).inv.f (p + 1) ≫ (X₁).d (p + 1) p := by
    have hc := ((completeStandardComplexRelabelIso (k := k) e).inv.comm (p + 1) p)
    rw [Functor.mapHomologicalComplex_obj_d] at hc
    exact hc.symm
  -- Pull the `eqToHom` degree bookkeeping through `ι.hom.f`
  -- (`eqToHom_comp_homf`, `eqToHom_map`), landing on `X₁` side.
  have heq : (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
        ≫ (Rep.resFunctor e.toMonoidHom).map (eqToHom (congrArg (X₂).X h₀))
      = eqToHom (congrArg (X₁).X h₀)
        ≫ (completeStandardComplexRelabelIso e).hom.f ((p + 1) + q) := by
    rw [eqToHom_map]
    exact (eqToHom_comp_homf (completeStandardComplexRelabelIso e).hom h₀).symm
  -- Tail transport: slide the left differential summand `X₂.d ⊗ 𝟙` past the
  -- `resTensorIso` comparison (`resTensorIso_hom_naturality_right`), merge tensor
  -- slots (`tensorHom_comp_tensorHom`), and push `ι.inv` past the differential.
  have hsub : (Rep.resFunctor e.toMonoidHom).map
          (MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q)))
        ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
        ≫ MonoidalCategory.tensorHom
            ((completeStandardComplexRelabelIso e).inv.f p)
            ((completeStandardComplexRelabelIso e).inv.f q)
      = (resTensorIso e.toMonoidHom ((X₂).X (p + 1)) ((X₂).X q)).hom
        ≫ MonoidalCategory.tensorHom
            ((completeStandardComplexRelabelIso e).inv.f (p + 1))
            ((completeStandardComplexRelabelIso e).inv.f q)
          ≫ MonoidalCategory.tensorHom ((X₁).d (p + 1) p) (𝟙 ((X₁).X q)) := by
    rw [← Category.assoc, resTensorIso_hom_naturality_right, Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hinv,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  -- Composite-level form of `heq`: pull `eqToHom` out of `R.map (eₓ ≫ g)`.  Stated
  -- in `.map` form; the internal `Functor.map_comp` reduction is contained here.
  have heq' : ∀ {Z : Rep k G₂} (g : (X₂).X ((p + 1) + q) ⟶ Z),
      (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
          ≫ (Rep.resFunctor e.toMonoidHom).map (eqToHom (congrArg (X₂).X h₀) ≫ g)
        = eqToHom (congrArg (X₁).X h₀)
          ≫ (completeStandardComplexRelabelIso e).hom.f ((p + 1) + q)
            ≫ (Rep.resFunctor e.toMonoidHom).map g := by
    intro Z g
    calc (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
            ≫ (Rep.resFunctor e.toMonoidHom).map (eqToHom (congrArg (X₂).X h₀) ≫ g)
        = (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
            ≫ (Rep.resFunctor e.toMonoidHom).map (eqToHom (congrArg (X₂).X h₀))
              ≫ (Rep.resFunctor e.toMonoidHom).map g :=
          congrArg ((completeStandardComplexRelabelIso e).hom.f (p + q + 1) ≫ ·)
            (Functor.map_comp (Rep.resFunctor e.toMonoidHom) (eqToHom (congrArg (X₂).X h₀)) g)
      _ = ((completeStandardComplexRelabelIso e).hom.f (p + q + 1)
            ≫ (Rep.resFunctor e.toMonoidHom).map (eqToHom (congrArg (X₂).X h₀)))
              ≫ (Rep.resFunctor e.toMonoidHom).map g := (Category.assoc _ _ _).symm
      _ = (eqToHom (congrArg (X₁).X h₀)
            ≫ (completeStandardComplexRelabelIso e).hom.f ((p + 1) + q))
              ≫ (Rep.resFunctor e.toMonoidHom).map g :=
          congrArg (· ≫ (Rep.resFunctor e.toMonoidHom).map g) heq
      _ = eqToHom (congrArg (X₁).X h₀)
            ≫ (completeStandardComplexRelabelIso e).hom.f ((p + 1) + q)
              ≫ (Rep.resFunctor e.toMonoidHom).map g := Category.assoc _ _ _
  -- Core tail identity, incorporating the `p`-differential summand `φ ≫ (d₂ ⊗ 𝟙)`.
  have hcore : (Rep.resFunctor e.toMonoidHom).map
          (D.φ (p + 1) q ≫ MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q)))
        ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
        ≫ MonoidalCategory.tensorHom
            ((completeStandardComplexRelabelIso e).inv.f p)
            ((completeStandardComplexRelabelIso e).inv.f q)
      = (Rep.resFunctor e.toMonoidHom).map (D.φ (p + 1) q)
        ≫ (resTensorIso e.toMonoidHom ((X₂).X (p + 1)) ((X₂).X q)).hom
          ≫ MonoidalCategory.tensorHom
              ((completeStandardComplexRelabelIso e).inv.f (p + 1))
              ((completeStandardComplexRelabelIso e).inv.f q)
            ≫ MonoidalCategory.tensorHom ((X₁).d (p + 1) p) (𝟙 ((X₁).X q)) := by
    calc (Rep.resFunctor e.toMonoidHom).map
            (D.φ (p + 1) q ≫ MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q)))
          ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
          ≫ MonoidalCategory.tensorHom
              ((completeStandardComplexRelabelIso e).inv.f p)
              ((completeStandardComplexRelabelIso e).inv.f q)
        = ((Rep.resFunctor e.toMonoidHom).map (D.φ (p + 1) q)
            ≫ (Rep.resFunctor e.toMonoidHom).map
                (MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q))))
          ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
          ≫ MonoidalCategory.tensorHom
              ((completeStandardComplexRelabelIso e).inv.f p)
              ((completeStandardComplexRelabelIso e).inv.f q) :=
          congrArg (· ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q))
            (Functor.map_comp (Rep.resFunctor e.toMonoidHom) (D.φ (p + 1) q)
              (MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q))))
      _ = (Rep.resFunctor e.toMonoidHom).map (D.φ (p + 1) q)
          ≫ (Rep.resFunctor e.toMonoidHom).map
                (MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q)))
            ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
            ≫ MonoidalCategory.tensorHom
                ((completeStandardComplexRelabelIso e).inv.f p)
                ((completeStandardComplexRelabelIso e).inv.f q) := Category.assoc _ _ _
      _ = (Rep.resFunctor e.toMonoidHom).map (D.φ (p + 1) q)
          ≫ (resTensorIso e.toMonoidHom ((X₂).X (p + 1)) ((X₂).X q)).hom
            ≫ MonoidalCategory.tensorHom
                ((completeStandardComplexRelabelIso e).inv.f (p + 1))
                ((completeStandardComplexRelabelIso e).inv.f q)
              ≫ MonoidalCategory.tensorHom ((X₁).d (p + 1) p) (𝟙 ((X₁).X q)) :=
          congrArg ((Rep.resFunctor e.toMonoidHom).map (D.φ (p + 1) q) ≫ ·) hsub
  -- Unfolding of `relabelφ` (definitional).
  have hrel : relabelφ e D (p + 1) q
      = (completeStandardComplexRelabelIso e).hom.f ((p + 1) + q)
        ≫ (Rep.resFunctor e.toMonoidHom).map (D.φ (p + 1) q)
          ≫ (resTensorIso e.toMonoidHom ((X₂).X (p + 1)) ((X₂).X q)).hom
            ≫ MonoidalCategory.tensorHom
                ((completeStandardComplexRelabelIso e).inv.f (p + 1))
                ((completeStandardComplexRelabelIso e).inv.f q) := rfl
  -- Normalise the goal's `eqToHom`s to the explicit `congrArg _ h₀` form (defeq),
  -- then assemble both sides to the common right-associated normal form.
  change (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
        ≫ ((Rep.resFunctor e.toMonoidHom).map
            ((eqToHom (congrArg (X₂).X h₀) ≫ D.φ (p + 1) q)
              ≫ MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q)))
            ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
            ≫ MonoidalCategory.tensorHom
                ((completeStandardComplexRelabelIso e).inv.f p)
                ((completeStandardComplexRelabelIso e).inv.f q))
      = (eqToHom (congrArg (X₁).X h₀) ≫ relabelφ e D (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X₁).d (p + 1) p) (𝟙 ((X₁).X q))
  -- RHS unfolds (via `hrel`) to the common right-associated normal form; the
  -- junction `ι.hom.f ≫ R.map` is only defeq, so this stays away from the LHS.
  have hR : (eqToHom (congrArg (X₁).X h₀) ≫ relabelφ e D (p + 1) q)
        ≫ MonoidalCategory.tensorHom ((X₁).d (p + 1) p) (𝟙 ((X₁).X q))
      = eqToHom (congrArg (X₁).X h₀)
        ≫ (completeStandardComplexRelabelIso e).hom.f ((p + 1) + q)
          ≫ (Rep.resFunctor e.toMonoidHom).map (D.φ (p + 1) q)
            ≫ (resTensorIso e.toMonoidHom ((X₂).X (p + 1)) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f (p + 1))
                  ((completeStandardComplexRelabelIso e).inv.f q)
                ≫ MonoidalCategory.tensorHom ((X₁).d (p + 1) p) (𝟙 ((X₁).X q)) := by
    rw [hrel]; simp only [Category.assoc]
  -- LHS → common normal form, entirely in term mode (`congrArg`/`Category.assoc`),
  -- never `rw`-ing across the junction; `heq'` and `hcore` are the isolated moves.
  calc (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
          ≫ ((Rep.resFunctor e.toMonoidHom).map
              ((eqToHom (congrArg (X₂).X h₀) ≫ D.φ (p + 1) q)
                ≫ MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q)))
              ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q))
      = (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
          ≫ ((Rep.resFunctor e.toMonoidHom).map
              (eqToHom (congrArg (X₂).X h₀)
                ≫ (D.φ (p + 1) q ≫ MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q))))
              ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q)) :=
        congrArg (fun m => (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
            ≫ ((Rep.resFunctor e.toMonoidHom).map m
              ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q)))
          (Category.assoc _ _ _)
    _ = ((completeStandardComplexRelabelIso e).hom.f (p + q + 1)
            ≫ (Rep.resFunctor e.toMonoidHom).map
                (eqToHom (congrArg (X₂).X h₀)
                  ≫ (D.φ (p + 1) q ≫ MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q)))))
          ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
            ≫ MonoidalCategory.tensorHom
                ((completeStandardComplexRelabelIso e).inv.f p)
                ((completeStandardComplexRelabelIso e).inv.f q) :=
        (Category.assoc _ _ _).symm
    _ = (eqToHom (congrArg (X₁).X h₀)
            ≫ (completeStandardComplexRelabelIso e).hom.f ((p + 1) + q)
              ≫ (Rep.resFunctor e.toMonoidHom).map
                  (D.φ (p + 1) q ≫ MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q))))
          ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
            ≫ MonoidalCategory.tensorHom
                ((completeStandardComplexRelabelIso e).inv.f p)
                ((completeStandardComplexRelabelIso e).inv.f q) :=
        congrArg (· ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q))
          (heq' (D.φ (p + 1) q ≫ MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q))))
    _ = eqToHom (congrArg (X₁).X h₀)
          ≫ (((completeStandardComplexRelabelIso e).hom.f ((p + 1) + q)
              ≫ (Rep.resFunctor e.toMonoidHom).map
                  (D.φ (p + 1) q ≫ MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q))))
            ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q)) :=
        Category.assoc _ _ _
    _ = eqToHom (congrArg (X₁).X h₀)
          ≫ ((completeStandardComplexRelabelIso e).hom.f ((p + 1) + q)
            ≫ ((Rep.resFunctor e.toMonoidHom).map
                  (D.φ (p + 1) q ≫ MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q)))
                ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
                  ≫ MonoidalCategory.tensorHom
                      ((completeStandardComplexRelabelIso e).inv.f p)
                      ((completeStandardComplexRelabelIso e).inv.f q))) :=
        congrArg (eqToHom (congrArg (X₁).X h₀) ≫ ·) (Category.assoc _ _ _)
    _ = eqToHom (congrArg (X₁).X h₀)
          ≫ ((completeStandardComplexRelabelIso e).hom.f ((p + 1) + q)
            ≫ ((Rep.resFunctor e.toMonoidHom).map (D.φ (p + 1) q)
                ≫ (resTensorIso e.toMonoidHom ((X₂).X (p + 1)) ((X₂).X q)).hom
                  ≫ MonoidalCategory.tensorHom
                      ((completeStandardComplexRelabelIso e).inv.f (p + 1))
                      ((completeStandardComplexRelabelIso e).inv.f q)
                    ≫ MonoidalCategory.tensorHom ((X₁).d (p + 1) p) (𝟙 ((X₁).X q)))) :=
        congrArg (fun m => eqToHom (congrArg (X₁).X h₀)
            ≫ ((completeStandardComplexRelabelIso e).hom.f ((p + 1) + q) ≫ m)) hcore
    _ = (eqToHom (congrArg (X₁).X h₀) ≫ relabelφ e D (p + 1) q)
          ≫ MonoidalCategory.tensorHom ((X₁).d (p + 1) p) (𝟙 ((X₁).X q)) := hR.symm

/-- **Per-term transport of the right diagonal summand `(1 ⊗ ∂) φ_{p,q+1}`.**
The `A2 = T2` obligation isolated by the term-mode assembly of
`DiagonalApprox.relabel`'s `chain` field (the `q`-differential summand of
`eq:cup-diag-chain`); dual to `relabelφ_chain_termL`. -/
private lemma relabelφ_chain_termR (e : G₁ ≃* G₂) (D : DiagonalApprox k G₂)
    (p q : ℤ) :
    (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
        ≫ ((Rep.resFunctor e.toMonoidHom).map
            ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ D.φ p (q + 1))
              ≫ MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q))
            ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
            ≫ MonoidalCategory.tensorHom
                ((completeStandardComplexRelabelIso e).inv.f p)
                ((completeStandardComplexRelabelIso e).inv.f q))
      = (eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ relabelφ e D p (q + 1))
          ≫ MonoidalCategory.tensorHom (𝟙 ((X₁).X p)) ((X₁).d (q + 1) q) := by
  have h₀ : (p + q + 1 : ℤ) = p + (q + 1) := by ring
  -- Chain-map property of `ι.inv` at `(q+1, q)`: push `ι.inv` past the
  -- `q`-differential.  `((resFunctor e).mapHomologicalComplex _).obj X₂` has
  -- differential `(resFunctor e).map (X₂.d _ _)`, so `inv.comm` reads:
  --   `R.map (X₂.d (q+1) q) ≫ ι.inv.f q = ι.inv.f (q+1) ≫ X₁.d (q+1) q`.
  have hinv : (Rep.resFunctor e.toMonoidHom).map ((X₂).d (q + 1) q)
        ≫ (completeStandardComplexRelabelIso e).inv.f q
      = (completeStandardComplexRelabelIso e).inv.f (q + 1) ≫ (X₁).d (q + 1) q := by
    have hc := ((completeStandardComplexRelabelIso (k := k) e).inv.comm (q + 1) q)
    rw [Functor.mapHomologicalComplex_obj_d] at hc
    exact hc.symm
  -- Pull the `eqToHom` degree bookkeeping through `ι.hom.f`
  -- (`eqToHom_comp_homf`, `eqToHom_map`), landing on `X₁` side.
  have heq : (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
        ≫ (Rep.resFunctor e.toMonoidHom).map (eqToHom (congrArg (X₂).X h₀))
      = eqToHom (congrArg (X₁).X h₀)
        ≫ (completeStandardComplexRelabelIso e).hom.f (p + (q + 1)) := by
    rw [eqToHom_map]
    exact (eqToHom_comp_homf (completeStandardComplexRelabelIso e).hom h₀).symm
  -- Tail transport: slide the right differential summand `𝟙 ⊗ X₂.d` past the
  -- `resTensorIso` comparison (`resTensorIso_hom_naturality_left`), merge tensor
  -- slots (`tensorHom_comp_tensorHom`), and push `ι.inv` past the differential.
  have hsub : (Rep.resFunctor e.toMonoidHom).map
          (MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q))
        ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
        ≫ MonoidalCategory.tensorHom
            ((completeStandardComplexRelabelIso e).inv.f p)
            ((completeStandardComplexRelabelIso e).inv.f q)
      = (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X (q + 1))).hom
        ≫ MonoidalCategory.tensorHom
            ((completeStandardComplexRelabelIso e).inv.f p)
            ((completeStandardComplexRelabelIso e).inv.f (q + 1))
          ≫ MonoidalCategory.tensorHom (𝟙 ((X₁).X p)) ((X₁).d (q + 1) q) := by
    rw [← Category.assoc, resTensorIso_hom_naturality_left, Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hinv,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  -- Composite-level form of `heq`: pull `eqToHom` out of `R.map (eₓ ≫ g)`.  Stated
  -- in `.map` form; the internal `Functor.map_comp` reduction is contained here.
  have heq' : ∀ {Z : Rep k G₂} (g : (X₂).X (p + (q + 1)) ⟶ Z),
      (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
          ≫ (Rep.resFunctor e.toMonoidHom).map (eqToHom (congrArg (X₂).X h₀) ≫ g)
        = eqToHom (congrArg (X₁).X h₀)
          ≫ (completeStandardComplexRelabelIso e).hom.f (p + (q + 1))
            ≫ (Rep.resFunctor e.toMonoidHom).map g := by
    intro Z g
    calc (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
            ≫ (Rep.resFunctor e.toMonoidHom).map (eqToHom (congrArg (X₂).X h₀) ≫ g)
        = (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
            ≫ (Rep.resFunctor e.toMonoidHom).map (eqToHom (congrArg (X₂).X h₀))
              ≫ (Rep.resFunctor e.toMonoidHom).map g :=
          congrArg ((completeStandardComplexRelabelIso e).hom.f (p + q + 1) ≫ ·)
            (Functor.map_comp (Rep.resFunctor e.toMonoidHom) (eqToHom (congrArg (X₂).X h₀)) g)
      _ = ((completeStandardComplexRelabelIso e).hom.f (p + q + 1)
            ≫ (Rep.resFunctor e.toMonoidHom).map (eqToHom (congrArg (X₂).X h₀)))
              ≫ (Rep.resFunctor e.toMonoidHom).map g := (Category.assoc _ _ _).symm
      _ = (eqToHom (congrArg (X₁).X h₀)
            ≫ (completeStandardComplexRelabelIso e).hom.f (p + (q + 1)))
              ≫ (Rep.resFunctor e.toMonoidHom).map g :=
          congrArg (· ≫ (Rep.resFunctor e.toMonoidHom).map g) heq
      _ = eqToHom (congrArg (X₁).X h₀)
            ≫ (completeStandardComplexRelabelIso e).hom.f (p + (q + 1))
              ≫ (Rep.resFunctor e.toMonoidHom).map g := Category.assoc _ _ _
  -- Core tail identity, incorporating the `q`-differential summand `φ ≫ (𝟙 ⊗ d₂)`.
  have hcore : (Rep.resFunctor e.toMonoidHom).map
          (D.φ p (q + 1) ≫ MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q))
        ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
        ≫ MonoidalCategory.tensorHom
            ((completeStandardComplexRelabelIso e).inv.f p)
            ((completeStandardComplexRelabelIso e).inv.f q)
      = (Rep.resFunctor e.toMonoidHom).map (D.φ p (q + 1))
        ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X (q + 1))).hom
          ≫ MonoidalCategory.tensorHom
              ((completeStandardComplexRelabelIso e).inv.f p)
              ((completeStandardComplexRelabelIso e).inv.f (q + 1))
            ≫ MonoidalCategory.tensorHom (𝟙 ((X₁).X p)) ((X₁).d (q + 1) q) := by
    calc (Rep.resFunctor e.toMonoidHom).map
            (D.φ p (q + 1) ≫ MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q))
          ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
          ≫ MonoidalCategory.tensorHom
              ((completeStandardComplexRelabelIso e).inv.f p)
              ((completeStandardComplexRelabelIso e).inv.f q)
        = ((Rep.resFunctor e.toMonoidHom).map (D.φ p (q + 1))
            ≫ (Rep.resFunctor e.toMonoidHom).map
                (MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q)))
          ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
          ≫ MonoidalCategory.tensorHom
              ((completeStandardComplexRelabelIso e).inv.f p)
              ((completeStandardComplexRelabelIso e).inv.f q) :=
          congrArg (· ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q))
            (Functor.map_comp (Rep.resFunctor e.toMonoidHom) (D.φ p (q + 1))
              (MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q)))
      _ = (Rep.resFunctor e.toMonoidHom).map (D.φ p (q + 1))
          ≫ (Rep.resFunctor e.toMonoidHom).map
                (MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q))
            ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
            ≫ MonoidalCategory.tensorHom
                ((completeStandardComplexRelabelIso e).inv.f p)
                ((completeStandardComplexRelabelIso e).inv.f q) := Category.assoc _ _ _
      _ = (Rep.resFunctor e.toMonoidHom).map (D.φ p (q + 1))
          ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X (q + 1))).hom
            ≫ MonoidalCategory.tensorHom
                ((completeStandardComplexRelabelIso e).inv.f p)
                ((completeStandardComplexRelabelIso e).inv.f (q + 1))
              ≫ MonoidalCategory.tensorHom (𝟙 ((X₁).X p)) ((X₁).d (q + 1) q) :=
          congrArg ((Rep.resFunctor e.toMonoidHom).map (D.φ p (q + 1)) ≫ ·) hsub
  -- Unfolding of `relabelφ` (definitional).
  have hrel : relabelφ e D p (q + 1)
      = (completeStandardComplexRelabelIso e).hom.f (p + (q + 1))
        ≫ (Rep.resFunctor e.toMonoidHom).map (D.φ p (q + 1))
          ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X (q + 1))).hom
            ≫ MonoidalCategory.tensorHom
                ((completeStandardComplexRelabelIso e).inv.f p)
                ((completeStandardComplexRelabelIso e).inv.f (q + 1)) := rfl
  -- Normalise the goal's `eqToHom`s to the explicit `congrArg _ h₀` form (defeq),
  -- then assemble both sides to the common right-associated normal form.
  change (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
        ≫ ((Rep.resFunctor e.toMonoidHom).map
            ((eqToHom (congrArg (X₂).X h₀) ≫ D.φ p (q + 1))
              ≫ MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q))
            ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
            ≫ MonoidalCategory.tensorHom
                ((completeStandardComplexRelabelIso e).inv.f p)
                ((completeStandardComplexRelabelIso e).inv.f q))
      = (eqToHom (congrArg (X₁).X h₀) ≫ relabelφ e D p (q + 1))
          ≫ MonoidalCategory.tensorHom (𝟙 ((X₁).X p)) ((X₁).d (q + 1) q)
  -- RHS unfolds (via `hrel`) to the common right-associated normal form; the
  -- junction `ι.hom.f ≫ R.map` is only defeq, so this stays away from the LHS.
  have hR : (eqToHom (congrArg (X₁).X h₀) ≫ relabelφ e D p (q + 1))
        ≫ MonoidalCategory.tensorHom (𝟙 ((X₁).X p)) ((X₁).d (q + 1) q)
      = eqToHom (congrArg (X₁).X h₀)
        ≫ (completeStandardComplexRelabelIso e).hom.f (p + (q + 1))
          ≫ (Rep.resFunctor e.toMonoidHom).map (D.φ p (q + 1))
            ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X (q + 1))).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f (q + 1))
                ≫ MonoidalCategory.tensorHom (𝟙 ((X₁).X p)) ((X₁).d (q + 1) q) := by
    rw [hrel]; simp only [Category.assoc]
  -- LHS → common normal form, entirely in term mode (`congrArg`/`Category.assoc`),
  -- never `rw`-ing across the junction; `heq'` and `hcore` are the isolated moves.
  calc (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
          ≫ ((Rep.resFunctor e.toMonoidHom).map
              ((eqToHom (congrArg (X₂).X h₀) ≫ D.φ p (q + 1))
                ≫ MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q))
              ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q))
      = (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
          ≫ ((Rep.resFunctor e.toMonoidHom).map
              (eqToHom (congrArg (X₂).X h₀)
                ≫ (D.φ p (q + 1) ≫ MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q)))
              ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q)) :=
        congrArg (fun m => (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
            ≫ ((Rep.resFunctor e.toMonoidHom).map m
              ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q)))
          (Category.assoc _ _ _)
    _ = ((completeStandardComplexRelabelIso e).hom.f (p + q + 1)
            ≫ (Rep.resFunctor e.toMonoidHom).map
                (eqToHom (congrArg (X₂).X h₀)
                  ≫ (D.φ p (q + 1) ≫ MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q))))
          ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
            ≫ MonoidalCategory.tensorHom
                ((completeStandardComplexRelabelIso e).inv.f p)
                ((completeStandardComplexRelabelIso e).inv.f q) :=
        (Category.assoc _ _ _).symm
    _ = (eqToHom (congrArg (X₁).X h₀)
            ≫ (completeStandardComplexRelabelIso e).hom.f (p + (q + 1))
              ≫ (Rep.resFunctor e.toMonoidHom).map
                  (D.φ p (q + 1) ≫ MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q)))
          ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
            ≫ MonoidalCategory.tensorHom
                ((completeStandardComplexRelabelIso e).inv.f p)
                ((completeStandardComplexRelabelIso e).inv.f q) :=
        congrArg (· ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q))
          (heq' (D.φ p (q + 1) ≫ MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q)))
    _ = eqToHom (congrArg (X₁).X h₀)
          ≫ (((completeStandardComplexRelabelIso e).hom.f (p + (q + 1))
              ≫ (Rep.resFunctor e.toMonoidHom).map
                  (D.φ p (q + 1) ≫ MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q)))
            ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q)) :=
        Category.assoc _ _ _
    _ = eqToHom (congrArg (X₁).X h₀)
          ≫ ((completeStandardComplexRelabelIso e).hom.f (p + (q + 1))
            ≫ ((Rep.resFunctor e.toMonoidHom).map
                  (D.φ p (q + 1) ≫ MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q))
                ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
                  ≫ MonoidalCategory.tensorHom
                      ((completeStandardComplexRelabelIso e).inv.f p)
                      ((completeStandardComplexRelabelIso e).inv.f q))) :=
        congrArg (eqToHom (congrArg (X₁).X h₀) ≫ ·) (Category.assoc _ _ _)
    _ = eqToHom (congrArg (X₁).X h₀)
          ≫ ((completeStandardComplexRelabelIso e).hom.f (p + (q + 1))
            ≫ ((Rep.resFunctor e.toMonoidHom).map (D.φ p (q + 1))
                ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X (q + 1))).hom
                  ≫ MonoidalCategory.tensorHom
                      ((completeStandardComplexRelabelIso e).inv.f p)
                      ((completeStandardComplexRelabelIso e).inv.f (q + 1))
                    ≫ MonoidalCategory.tensorHom (𝟙 ((X₁).X p)) ((X₁).d (q + 1) q))) :=
        congrArg (fun m => eqToHom (congrArg (X₁).X h₀)
            ≫ ((completeStandardComplexRelabelIso e).hom.f (p + (q + 1)) ≫ m)) hcore
    _ = (eqToHom (congrArg (X₁).X h₀) ≫ relabelφ e D p (q + 1))
          ≫ MonoidalCategory.tensorHom (𝟙 ((X₁).X p)) ((X₁).d (q + 1) q) := hR.symm

set_option backward.isDefEq.respectTransparency.types false in
/-- **Group-relabel transport of a diagonal approximation.** For a finite-group
isomorphism `e : G₁ ≃* G₂` and a diagonal approximation `D` on the complete
standard resolution of `G₂`, the family `relabelφ e D` — `D.φ` conjugated by the
group-relabel chain iso `completeStandardComplexRelabelIso e` — is a diagonal
approximation on the complete standard resolution of `G₁`.

blueprint.tex `prop:profinite-cup-compat` (v'-β): the group-relabel side of the
⊥-layer transport (used with `e := QuotientGroup.quotientBot`). -/
noncomputable def DiagonalApprox.relabel (e : G₁ ≃* G₂) (D : DiagonalApprox k G₂) :
    DiagonalApprox k G₁ where
  φ := relabelφ e D
  chain p q := by
    -- Transport of the chain identity `eq:cup-diag-chain` along the group-relabel
    -- chain iso `ι := completeStandardComplexRelabelIso e`, `R := resFunctor e`.
    -- The LHS differential is moved through `ι.hom` by the chain-map property
    -- (`hcomm`), then `D.chain p q` is applied and its `+`/`•` structure is
    -- distributed through `R.map` (additive/linear) and composition (preadditive);
    -- this reduces the goal to the two per-term transport identities `A1 = T1`,
    -- `A2 = T2` handled below.
    have hcomm : (X₁).d (p + q + 1) (p + q) ≫
          (completeStandardComplexRelabelIso e).hom.f (p + q)
        = (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
            ≫ (Rep.resFunctor e.toMonoidHom).map ((X₂).d (p + q + 1) (p + q)) :=
      ((completeStandardComplexRelabelIso e).hom.comm (p + q + 1) (p + q)).symm
    have hA : (X₁).d (p + q + 1) (p + q) ≫ relabelφ e D p q
        = (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
            ≫ (Rep.resFunctor e.toMonoidHom).map
                ((X₂).d (p + q + 1) (p + q) ≫ D.φ p q)
              ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q) := by
      -- Term-mode reassociation + chain-map move: never `rw` across the
      -- `Y.X _` / `R.obj (X₂.X _)` junction, only term-level `Category.assoc`,
      -- whiskering (`=≫`, `≫=`) and `Functor.map_comp_assoc`.
      calc (X₁).d (p + q + 1) (p + q) ≫ relabelφ e D p q
          = ((X₁).d (p + q + 1) (p + q)
                ≫ (completeStandardComplexRelabelIso e).hom.f (p + q))
              ≫ ((Rep.resFunctor e.toMonoidHom).map (D.φ p q)
                ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
                ≫ MonoidalCategory.tensorHom
                    ((completeStandardComplexRelabelIso e).inv.f p)
                    ((completeStandardComplexRelabelIso e).inv.f q)) :=
            (Category.assoc _ _ _).symm
        _ = ((completeStandardComplexRelabelIso e).hom.f (p + q + 1)
                ≫ (Rep.resFunctor e.toMonoidHom).map ((X₂).d (p + q + 1) (p + q)))
              ≫ ((Rep.resFunctor e.toMonoidHom).map (D.φ p q)
                ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
                ≫ MonoidalCategory.tensorHom
                    ((completeStandardComplexRelabelIso e).inv.f p)
                    ((completeStandardComplexRelabelIso e).inv.f q)) :=
            hcomm =≫ _
        _ = (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
              ≫ ((Rep.resFunctor e.toMonoidHom).map ((X₂).d (p + q + 1) (p + q))
                ≫ (Rep.resFunctor e.toMonoidHom).map (D.φ p q)
                ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
                ≫ MonoidalCategory.tensorHom
                    ((completeStandardComplexRelabelIso e).inv.f p)
                    ((completeStandardComplexRelabelIso e).inv.f q)) :=
            Category.assoc _ _ _
        _ = _ :=
            (completeStandardComplexRelabelIso e).hom.f (p + q + 1)
              ≫= (Functor.map_comp_assoc _ _ _ _).symm
    -- Poison-free `+`/`•` decomposition of the interior (domain `R.obj (X₂.X _)`,
    -- so no `resFunctor.mapHomologicalComplex` junction): apply `D.chain p q` and
    -- distribute through the additive/linear `R.map` and preadditive composition.
    have hmid : (Rep.resFunctor e.toMonoidHom).map
            ((X₂).d (p + q + 1) (p + q) ≫ D.φ p q)
          ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
          ≫ MonoidalCategory.tensorHom
              ((completeStandardComplexRelabelIso e).inv.f p)
              ((completeStandardComplexRelabelIso e).inv.f q)
        = ((Rep.resFunctor e.toMonoidHom).map
              ((eqToHom (by rw [show (p + q + 1 : ℤ) = (p + 1) + q by ring]) ≫ D.φ (p + 1) q)
                ≫ MonoidalCategory.tensorHom ((X₂).d (p + 1) p) (𝟙 ((X₂).X q)))
              ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q))
          + (p.negOnePow : ℤ) •
            ((Rep.resFunctor e.toMonoidHom).map
              ((eqToHom (by rw [show (p + q + 1 : ℤ) = p + (q + 1) by ring]) ≫ D.φ p (q + 1))
                ≫ MonoidalCategory.tensorHom (𝟙 ((X₂).X p)) ((X₂).d (q + 1) q))
              ≫ (resTensorIso e.toMonoidHom ((X₂).X p) ((X₂).X q)).hom
              ≫ MonoidalCategory.tensorHom
                  ((completeStandardComplexRelabelIso e).inv.f p)
                  ((completeStandardComplexRelabelIso e).inv.f q)) := by
      rw [D.chain p q, Functor.map_add, Functor.map_zsmul, Preadditive.add_comp,
        Preadditive.zsmul_comp]
    -- The two per-term transport identities (`A1 = T1`, `A2 = T2`), isolated as
    -- top-level lemmas (children of this task).
    have hB := relabelφ_chain_termL e D p q
    have hC := relabelφ_chain_termR e D p q
    -- Assemble in term mode (`congrArg`/preadditive lemmas), never rewriting a goal
    -- across the `R.obj (X₂.X _)` / `Y.X _` junction.
    exact hA.trans
      ((congrArg ((completeStandardComplexRelabelIso e).hom.f (p + q + 1) ≫ ·) hmid).trans
        ((Preadditive.comp_add _ _ _ _ _ _).trans
          (congr_arg₂ (· + ·) hB
            ((Preadditive.comp_zsmul _ _ _).trans (congrArg ((p.negOnePow : ℤ) • ·) hC)))))
  aug := by
    -- Transport of the augmentation normalisation `eq:cup-diag-aug`.  Reduces to
    -- `D.aug` + the augmentation covering square
    -- `completeStandardComplexRelabelIso_hom_f_zero_comp_augmentation` (`hcov`).
    -- The `ι.hom.f ≫ (resFunctor e).map` junction is only defeq at `default`
    -- transparency, so the argument is assembled term-mode via `congrArg`/`Eq.trans`
    -- through explicit intermediates, never `rw`-ing across the junction.
    -- blueprint.tex cup:tate (eq. cup-diag-aug), transported along the group-relabel
    -- chain iso; foundations:tate-cor-res (Prop. 1.20) for the covering square.
    set ι := completeStandardComplexRelabelIso (k := k) e with hι
    set R := Rep.resFunctor (k := k) e.toMonoidHom with hR
    set ε₁ := completeStandardComplex.augmentation k G₁ with hε₁
    set ε₂ := completeStandardComplex.augmentation k G₂ with hε₂
    -- Augmentation covering square.
    have hcov : ι.hom.f 0 ≫ R.map ε₂ = ε₁ :=
      completeStandardComplexRelabelIso_hom_f_zero_comp_augmentation (k := k) e
    -- Reverse covering square: `ι.inv.f 0 ≫ ε₁ = R.map ε₂`.
    have hstar : ι.inv.f 0 ≫ ε₁ = R.map ε₂ := by
      have h1 : ι.inv.f 0 ≫ ι.hom.f 0 ≫ R.map ε₂ = R.map ε₂ := by
        rw [← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
            HomologicalComplex.id_f, Category.id_comp]
      rw [hcov] at h1; exact h1
    -- Poison-free target obtained from `D.aug` post-composed with the covering square.
    have key : ι.hom.f 0 ≫ R.map (D.φ 0 0 ≫
          MonoidalCategory.tensorHom ε₂ ε₂ ≫ (λ_ (𝟙_ (Rep k G₂))).hom) = ε₁ :=
      (congrArg (fun m => ι.hom.f 0 ≫ R.map m) D.aug).trans hcov
    -- The tail identity, entirely inside the image of `R` after applying `hstar`.
    have htail :
        (resTensorIso e.toMonoidHom ((X₂).X 0) ((X₂).X 0)).hom ≫
          MonoidalCategory.tensorHom (ι.inv.f 0) (ι.inv.f 0) ≫
            MonoidalCategory.tensorHom ε₁ ε₁ ≫ (λ_ (𝟙_ (Rep k G₁))).hom
        = R.map (MonoidalCategory.tensorHom ε₂ ε₂ ≫ (λ_ (𝟙_ (Rep k G₂))).hom) := by
      -- `res` fixes the left unitor (`res_leftUnitor_hom`); the two unit objects are
      -- defeq, so this `have` typechecks against the `G₁` unitor on the left.
      have hleft : (λ_ (𝟙_ (Rep k G₁))).hom = R.map (λ_ (𝟙_ (Rep k G₂))).hom :=
        (res_leftUnitor_hom e.toMonoidHom (𝟙_ (Rep k G₂))).symm
      rw [hleft, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
      -- `erw` bridges the `mapHomologicalComplex`/`resFunctor.obj` head-symbol gap at
      -- the `ι.inv.f 0 ≫ ε₁` junction that plain `rw`/`simp` cannot key-match.
      erw [hstar]
      -- Close with the `resTensorIso` absorption lemma; `exact` unifies the residual
      -- index gap at `default` transparency.
      exact resTensorIso_hom_comp_map_tensorHom_assoc e.toMonoidHom ε₂ ε₂
        (λ_ (𝟙_ (Rep k G₂))).hom
    -- Bridge the unfolded `relabelφ` composite to the `ι.hom.f 0 ≫ R.map (…)` shape:
    -- `0 + 0 = 0` and associativity are definitional in `Rep`.
    have hbridge : relabelφ e D 0 0 ≫ MonoidalCategory.tensorHom ε₁ ε₁ ≫
          (λ_ (𝟙_ (Rep k G₁))).hom
        = ι.hom.f 0 ≫ R.map (D.φ 0 0) ≫
            ((resTensorIso e.toMonoidHom ((X₂).X 0) ((X₂).X 0)).hom ≫
              MonoidalCategory.tensorHom (ι.inv.f 0) (ι.inv.f 0) ≫
                MonoidalCategory.tensorHom ε₁ ε₁ ≫ (λ_ (𝟙_ (Rep k G₁))).hom) := rfl
    rw [hbridge, htail]
    exact key

/-- The defining commutation identity of the relabelled diagonal maps. -/
@[simp] lemma DiagonalApprox.relabel_φ (e : G₁ ≃* G₂) (D : DiagonalApprox k G₂)
    (p q : ℤ) :
    (D.relabel e).φ p q = relabelφ e D p q := rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- **The load-bearing cup relabel-commutation lemma.** For a finite-group
isomorphism `e : G₁ ≃* G₂`, a diagonal approximation `D` on the complete standard
resolution of `G₂`, a pairing `pairing : A ⊗ B ⟶ C` of `G₂`-modules and cochain
factors `a : X₂_p ⟶ A`, `b : X₂_q ⟶ B`, the cup product computed in the *relabelled*
`G₁`-model — over the transported diagonal `D.relabel e`, with the forward-transported
factors `a' := ι.hom.f p ≫ (res e).map a`, `b' := ι.hom.f q ≫ (res e).map b`, and
the transported pairing `pairing' := (res e).map pairing` (whose source
`res e (A ⊗ B)` is definitionally `res e A ⊗ res e B`, so it is a valid pairing for
the restricted factors; here `ι := completeStandardComplexRelabelIso e`, `res e :=
Rep.resFunctor e.toMonoidHom`) — is carried by the degree-`(p+q)` relabel-iso component onto the
`res e`-image of the `G₂`-model cup:

  `cochainCup (D.relabel e) pairing' p q a' b'`
  `  = ι.hom.f (p + q) ≫ (res e).map (cochainCup D pairing p q a b)`.

This is the group-relabel side of the ⊥-layer transport: the coefficient
identification (`botLayerSourceCoeffIso`, and its `res e`/`Rep.quotientToInvariants` bridges) is a
further post/precomposition applied by the reconciliation wrapper via the
coefficient-naturality lemmas `cochainCup_comp_left/right/target`.

blueprint.tex `prop:profinite-cup-compat` (v'-β) / `profinite-cup:cts-delta`. -/
theorem cochainCup_relabel (e : G₁ ≃* G₂) (D : DiagonalApprox k G₂)
    {A B C : Rep k G₂} (pairing : A ⊗ B ⟶ C) (p q : ℤ)
    (a : (X₂).X p ⟶ A) (b : (X₂).X q ⟶ B) :
    cochainCup (D.relabel e)
        ((Rep.resFunctor e.toMonoidHom).map pairing) p q
        ((completeStandardComplexRelabelIso e).hom.f p
          ≫ (Rep.resFunctor e.toMonoidHom).map a)
        ((completeStandardComplexRelabelIso e).hom.f q
          ≫ (Rep.resFunctor e.toMonoidHom).map b)
      = (completeStandardComplexRelabelIso e).hom.f (p + q)
          ≫ (Rep.resFunctor e.toMonoidHom).map (cochainCup D pairing p q a b) := by
  -- Unfold the cup on both sides and distribute the tensor product of the two
  -- `ι.inv.f`/coefficient composites.
  simp only [cochainCup_def, DiagonalApprox.relabel_φ, relabelφ, Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  -- Each coefficient factor is now `ι.inv.f r ≫ ι.hom.f r ≫ (res e).map ·`.  We cancel
  -- `ι.inv.f r ≫ ι.hom.f r` at the *abstract* iso level via `Iso.inv_hom_id` (the identity
  -- `𝟙 (((res e).mapHomologicalComplex _).obj X₂).X r`), stating the cancellation `hcancel`
  -- with the continuation `g` typed on `(res e).obj (X₂.X r)` so its conclusion is exactly
  -- `(res e).map ·`.
  --
  -- The junction is delicate: `ι.hom.f r`'s codomain `(((res e).mapHC _).obj X₂).X r` is only
  -- *default*-defeq — not `instances`-reducibly equal — to `(res e).obj (X₂.X r)` (unfolding
  -- `Functor.mapHomologicalComplex.obj.X` is a semireducible delta step), so plain `rw`/`simp`/
  -- `conv` cannot even *match* the pattern `ι.inv.f r ≫ ι.hom.f r ≫ g` here: they type-check
  -- the continuation `g` against `ι.hom.f r`'s codomain at `instances` transparency and fail.
  -- `erw` performs the match up to `default` transparency, which crosses precisely this gap.
  have hcancel : ∀ (r : ℤ) {Z : Rep k G₁}
      (g : (Rep.resFunctor e.toMonoidHom).obj ((completeStandardComplex k G₂).X r) ⟶ Z),
      (completeStandardComplexRelabelIso e).inv.f r
          ≫ (completeStandardComplexRelabelIso e).hom.f r ≫ g = g := by
    intro r Z g
    rw [← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f,
      Category.id_comp]
  erw [hcancel, hcancel]
  -- Both sides are now `ι.hom.f (p+q) ≫ (res e).map (D.φ) ≫ resTensorIso.hom ≫
  -- ((res e).map a ⊗ₘ (res e).map b) ≫ (res e).map pairing` resp. `≫ (res e).map (…cup…)`;
  -- `resTensorIso.hom` absorbs the tensor of restricted morphisms into a restriction of a
  -- tensor (`resTensorIso_hom_comp_map_tensorHom_assoc`), then `res e` functoriality finishes.
  rw [resTensorIso_hom_comp_map_tensorHom_assoc]
  rfl

end Relabel

section BotLayer

variable {k : Type u} [CommRing k] {H : Type u} [Group H] [Finite H] [DecidableEq H]

-- `H ⧸ ⊥` is finite because `H` is; pin `Fintype.ofFinite`/`Classical.decEq` so the
-- complete standard resolution over `H ⧸ ⊥` (needed by the group-relabel iso) has
-- the required `Fintype`/`DecidableEq` instances.  blueprint.tex `profinite-cup:cts-delta`.
noncomputable instance : Fintype (H ⧸ (⊥ : Subgroup H)) := Fintype.ofFinite _
noncomputable instance : DecidableEq (H ⧸ (⊥ : Subgroup H)) := Classical.decEq _
-- `deflNegCochain A ⊥ N y` requires `DecidablePred (· ∈ ⊥)` (transversal fibre sum).
noncomputable instance : DecidablePred (· ∈ (⊥ : Subgroup H)) := Classical.decPred _

/-- The `⊥`-layer collapse `(H ⧸ ⊥) ≃* H` (`QuotientGroup.quotientBot`), the group
isomorphism along which a cup datum on the ambient `H := G ⧸ W` is transported into
the `H ⧸ ⊥ = (G ⧸ W) ⧸ ⊥` model used by `deflLayer_chainLeibniz_both`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β)
noncomputable abbrev botQuotientEquiv : (H ⧸ (⊥ : Subgroup H)) ≃* H :=
  QuotientGroup.quotientBot

/-- **`⊥`-layer transport of a diagonal approximation.** Carries a diagonal
approximation on `H` to one on the `⊥`-layer model `H ⧸ ⊥`, by transporting along
`botQuotientEquiv`.  This is the concrete instantiation of
`DiagonalApprox.relabel` used at the profinite `⊥`-layer collapse
`e := QuotientGroup.quotientBot`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
noncomputable def DiagonalApprox.botRelabel (D : DiagonalApprox k H) :
    DiagonalApprox k (H ⧸ (⊥ : Subgroup H)) :=
  D.relabel botQuotientEquiv

/-- The defining commutation identity for the `⊥`-layer transported maps. -/
@[simp] lemma DiagonalApprox.botRelabel_φ (D : DiagonalApprox k H) (p q : ℤ) :
    (D.botRelabel).φ p q = relabelφ botQuotientEquiv D p q := rfl

open CFT.Foundations CFT.ProfiniteCohomology

/-- **Reconciled `⊥`-layer deflation negative cochain.** Transports the concrete
deflation negative cochain `deflNegCochain A ⊥ N y` — a morphism of the complete
standard resolution over the collapsed model `(H ⧸ ⊥)` into `Rep.quotientToInvariants A ⊥` — back
to a negative-degree cochain of the complete standard resolution over `H` valued
in `A`.

The group side is relabelled by the `negSucc` component of the group-relabel
chain iso `completeStandardComplexRelabelIso botQuotientEquiv.symm`
(`botQuotientEquiv.symm : H ≃* (H ⧸ ⊥)`), and the coefficient side is reconciled
by the source identification `botLayerSourceCoeffIso A`
(`Rep.res quotientBot.symm (Rep.quotientToInvariants A ⊥) ≅ A`, the identity on underlying
vectors).  This is item (3) of the `⊥`-layer relabel transport. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
noncomputable def botRelabelNegCochain (A : Rep k H) (N : ℕ) [NeZero N]
    (y : Rep.EquivariantValueFun A (Fin (N + 1) → H)) :
    (completeStandardComplex k H).X (Int.negSucc N) ⟶ A :=
  (completeStandardComplexRelabelIso botQuotientEquiv.symm).hom.f (Int.negSucc N) ≫
    (Rep.resFunctor botQuotientEquiv.symm.toMonoidHom).map
        (deflNegCochain A (⊥ : Subgroup H) N y) ≫
      (botLayerSourceCoeffIso A).hom

/-- **The reconciled `⊥`-layer negative cochain is a cocycle.** `∂ = 0` is
preserved from `deflNegCochain_comp_d`: the relabel iso
`completeStandardComplexRelabelIso botQuotientEquiv.symm` is a chain map, so the
incoming differential over `H` is carried to the incoming differential over
`(H ⧸ ⊥)`, which annihilates `deflNegCochain A ⊥ N y`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
theorem botRelabelNegCochain_comp_d (A : Rep k H) (N : ℕ) [NeZero N]
    (y : Rep.EquivariantValueFun A (Fin (N + 1) → H))
    (hy : IsCompleteResolutionCocycle A N y) :
    (completeStandardComplex k H).d (Int.negSucc N + 1) (Int.negSucc N) ≫
        botRelabelNegCochain A N y = 0 := by
  have hcomm :=
    (completeStandardComplexRelabelIso (k := k) (botQuotientEquiv (H := H)).symm).hom.comm
      (Int.negSucc N + 1) (Int.negSucc N)
  -- The relabel iso is a chain map, so `∂` over `H` is carried to `∂` over `H ⧸ ⊥`,
  -- which kills `deflNegCochain` by `deflNegCochain_comp_d`.  We work on the
  -- `R.hom.f ≫ F.map c` prefix (staying clear of the `botLayerSourceCoeffIso`
  -- coefficient junction, which `rw` cannot cross at `instances` transparency).
  -- The differential of the transported complex is `F.map` of the source
  -- differential *definitionally* (`mapHomologicalComplex` sets `d := F.map (C.d)`),
  -- so `Functor.mapHomologicalComplex_obj_d` puts it in `F.map` form and we combine via
  -- `Functor.map_comp`.
  have hinner :
      (((Rep.resFunctor (botQuotientEquiv (H := H)).symm.toMonoidHom).mapHomologicalComplex
              (ComplexShape.down ℤ)).obj (completeStandardComplex k (H ⧸ (⊥ : Subgroup H)))).d
            (Int.negSucc N + 1) (Int.negSucc N) ≫
          (Rep.resFunctor (botQuotientEquiv (H := H)).symm.toMonoidHom).map
            (deflNegCochain A (⊥ : Subgroup H) N y) = 0 := by
    rw [Functor.mapHomologicalComplex_obj_d, ← Functor.map_comp,
      deflNegCochain_comp_d A (⊥ : Subgroup H) N y hy, Functor.map_zero]
  have hpre :
      ((completeStandardComplex k H).d (Int.negSucc N + 1) (Int.negSucc N) ≫
          (completeStandardComplexRelabelIso (k := k)
            (botQuotientEquiv (H := H)).symm).hom.f (Int.negSucc N)) ≫
        (Rep.resFunctor (botQuotientEquiv (H := H)).symm.toMonoidHom).map
          (deflNegCochain A (⊥ : Subgroup H) N y) = 0 := by
    rw [← hcomm, Category.assoc, hinner, Limits.comp_zero]
  rw [botRelabelNegCochain, ← Category.assoc, ← Category.assoc, hpre,
    Limits.zero_comp]

end BotLayer

section BotLayerCoeff

open CFT.ProfiniteCohomology

variable {k : Type u} [CommRing k] {H : Type u} [Group H] [Finite H] [DecidableEq H]

/-- **Forward ⊥-layer coefficient identification.** `res_{quotientBot} A ≅ A^⊥`
over `H ⧸ ⊥`, the identity on underlying vectors of `A`.  This is the inverse
packaging of `botLayerSourceCoeffIso` (`Deflation.lean`), in the direction needed
to push a `G⧸W`-model coefficient `Rep.quotientToInvariants S.Xᵢ W` into the `(G⧸W)⧸⊥`
model (`Rep.quotientToInvariants (Rep.quotientToInvariants S.Xᵢ W) ⊥`) consumed by
`deflLayer_chainLeibniz_both`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cohom:def-comp-def
noncomputable def botLayerCoeffFwdIso (A : Rep k H) :
    (Rep.resFunctor (botQuotientEquiv (H := H)).toMonoidHom).obj A ≅
      Rep.quotientToInvariants A (⊥ : Subgroup H) :=
  (Rep.mkIso <| Representation.Equiv.mk (botLayerSourceCoeffLinearEquiv A) <| by
    intro τ
    induction τ using QuotientGroup.induction_on with
    | _ g =>
      ext x
      change (((Rep.quotientToInvariants A (⊥ : Subgroup H)).ρ (QuotientGroup.mk g)) x : A.V)
        = A.ρ g (x : A.V)
      rw [fixedRep_rho_coe]).symm

omit [Finite H] [DecidableEq H] in
@[simp] lemma botLayerCoeffFwdIso_hom_hom_apply (A : Rep k H) (v : A.V) :
    (((botLayerCoeffFwdIso (k := k) A).hom.hom v) : A.V) = v := rfl

omit [Finite H] [DecidableEq H] in
@[simp] lemma botLayerCoeffFwdIso_inv_hom_apply (A : Rep k H)
    (v : (Rep.quotientToInvariants A (⊥ : Subgroup H)).V) :
    (botLayerCoeffFwdIso (k := k) A).inv.hom v = (v : A.V) := rfl

end BotLayerCoeff

section BotLayerCoeffTransport

open CFT.ProfiniteCohomology CFT.Foundations

-- The ambient group of the profinite ⊥-layer instantiation is `H = G ⧸ W`, a
-- *finite discrete* group; it carries the profinite instances (needed to state
-- `fixedRepMap` at subgroup `⊥`) as well as `Fintype`/`DecidableEq`.
variable {k : Type u} [CommRing k] {H : Type u} [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
  [Finite H] [DecidableEq H]

/-- **Forward ⊥-layer transport of a coefficient morphism.** Carries a level-`H`
coefficient representative `a : (completeStandardComplex k H).X n ⟶ A` into the
`H ⧸ ⊥` model `(completeStandardComplex k (H ⧸ ⊥)).X n ⟶ A^⊥` that
`deflLayer_chainLeibniz_both` (at ambient `H`, subgroup `⊥`) consumes: conjugate
by the group-relabel chain iso `completeStandardComplexRelabelIso quotientBot`
(resolution side) and the coefficient identification `botLayerCoeffFwdIso`
(`res_{quotientBot} A ≅ A^⊥`). -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
@[implicit_reducible]
noncomputable def botFwdCoeff {A : Rep k H} {n : ℤ}
    (a : (completeStandardComplex k H).X n ⟶ A) :
    (completeStandardComplex k (H ⧸ (⊥ : Subgroup H))).X n ⟶
      Rep.quotientToInvariants A (⊥ : Subgroup H) :=
  (completeStandardComplexRelabelIso (botQuotientEquiv (H := H))).hom.f n ≫
    (Rep.resFunctor (botQuotientEquiv (H := H)).toMonoidHom).map a ≫
      (botLayerCoeffFwdIso A).hom

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [Finite H] [DecidableEq H] in
/-- **Coefficient naturality of `botLayerCoeffFwdIso`.** Restriction of a morphism
followed by the forward ⊥-layer identification equals the identification followed
by the coefficient functoriality `fixedRepMap _ _ _ ⊥`.  Both sides act as `φ` on
underlying vectors (all comparison maps are the identity on carriers). -/
lemma botLayerCoeffFwdIso_hom_naturality {A B : Rep k H} (φ : A ⟶ B) :
    (Rep.resFunctor (botQuotientEquiv (H := H)).toMonoidHom).map φ ≫
        (botLayerCoeffFwdIso B).hom
      = (botLayerCoeffFwdIso A).hom ≫ fixedRepMap A B φ (⊥ : Subgroup H) := by
  apply Rep.hom_ext
  rfl

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] in
/-- **Compatibility of `botFwdCoeff` with post-composition** by a coefficient
morphism `φ : A ⟶ B` (transported to `fixedRepMap A B φ ⊥`). -/
lemma botFwdCoeff_comp {A B : Rep k H} {n : ℤ}
    (a : (completeStandardComplex k H).X n ⟶ A) (φ : A ⟶ B) :
    botFwdCoeff (a ≫ φ) = botFwdCoeff a ≫ fixedRepMap A B φ (⊥ : Subgroup H) := by
  apply Rep.hom_ext
  rfl

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] in
/-- **Compatibility of `botFwdCoeff` with the differential** of the complete
standard resolution.  Free because `completeStandardComplexRelabelIso quotientBot`
is a chain map (`HomologicalComplex.Hom.comm`). -/
lemma botFwdCoeff_d_comp {A : Rep k H} (i j : ℤ)
    (a : (completeStandardComplex k H).X j ⟶ A) :
    botFwdCoeff ((completeStandardComplex k H).d i j ≫ a)
      = (completeStandardComplex k (H ⧸ (⊥ : Subgroup H))).d i j ≫ botFwdCoeff a := by
  have key :
      (completeStandardComplexRelabelIso (k := k) (botQuotientEquiv (H := H))).hom.f i ≫
        (Rep.resFunctor (botQuotientEquiv (H := H)).toMonoidHom).map
          ((completeStandardComplex k H).d i j)
        = (completeStandardComplex k (H ⧸ (⊥ : Subgroup H))).d i j ≫
          (completeStandardComplexRelabelIso (k := k) (botQuotientEquiv (H := H))).hom.f j := by
    have h := (completeStandardComplexRelabelIso (k := k) (botQuotientEquiv (H := H))).hom.comm i j
    rwa [Functor.mapHomologicalComplex_obj_d] at h
  rw [botFwdCoeff, botFwdCoeff, Functor.map_comp, Category.assoc, reassoc_of% key]

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] in
/-- **Transported positive connecting square (hga).** The lift/quotient square
`a_lift ≫ φ = a''` at level `H` transports to the `H ⧸ ⊥` model in the exact
shape `deflLayer_chainLeibniz_both` consumes as its `hga`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
lemma botFwdCoeff_sq_hga {A B : Rep k H} {m : ℤ} (φ : A ⟶ B)
    (a_lift : (completeStandardComplex k H).X m ⟶ A)
    (a'' : (completeStandardComplex k H).X m ⟶ B)
    (hga : a_lift ≫ φ = a'') :
    botFwdCoeff a_lift ≫ fixedRepMap A B φ (⊥ : Subgroup H) = botFwdCoeff a'' := by
  rw [← botFwdCoeff_comp, hga]

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] in
/-- **Transported positive connecting square (hfa).** The connecting square
`a_conn ≫ φ = d ≫ a_lift` at level `H` transports to the `H ⧸ ⊥` model in the
exact shape `deflLayer_chainLeibniz_both` consumes as its `hfa`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
lemma botFwdCoeff_sq_hfa {A B : Rep k H} {m : ℤ} (φ : A ⟶ B)
    (a_conn : (completeStandardComplex k H).X (m + 1) ⟶ A)
    (a_lift : (completeStandardComplex k H).X m ⟶ B)
    (hfa : a_conn ≫ φ = (completeStandardComplex k H).d (m + 1) m ≫ a_lift) :
    botFwdCoeff a_conn ≫ fixedRepMap A B φ (⊥ : Subgroup H)
      = (completeStandardComplex k (H ⧸ (⊥ : Subgroup H))).d (m + 1) m ≫ botFwdCoeff a_lift := by
  rw [← botFwdCoeff_comp, hfa, botFwdCoeff_d_comp]

end BotLayerCoeffTransport

end CFT.Cup
