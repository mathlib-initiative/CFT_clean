/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup


/-!
# Foundations: module-naturality of the Tate corestriction (`foundations:tate-cor-res`)

This module records the **naturality in the coefficient module** of the Tate
corestriction `cor^H_G = tateCor · H n` of `foundations:tate-cor-res` (Prop.
1.20).  It is the source-end input for the corestriction/norm naturality square
of the finite-reciprocity Nakayama map (`rem:finrec-naturality-lean`,
`CFT/FiniteReciprocity/Naturality.lean`).

The two lemmas are:

* `coindResTrace_naturality` — the finite-index coset-sum trace
  `coindResTrace : Coind(Res A) ⟶ A` is a natural transformation `Coind ∘ Res ⟹ id`;
* `tateCor_naturality` — for `ψ : A ⟶ B` the square of `tateCor · H n` against
  `Ĥⁿ(ψ)` commutes, obtained from `coindResTrace_naturality` together with
  naturality of the Tate–Shapiro core `tateCohomologyCoindIso`.
-/

@[expose] public section

-- Priority 10000 so the canonical `Fintype.ofFinite _` wins instance
-- resolution at every signature/ascription in this file, beating the
-- decidable-pred subgroup Fintype `H.instFintypeSubtypeMemOfDecidablePred`
-- (which otherwise outranks a plain local instance and reintroduces the
-- `Fintype ↥H` data-diamond against `tateCohomologyCoindIso`'s baked
-- `Fintype.ofFinite ↥H`).  See ELABORATION.md technique 12.

open CategoryTheory Rep Representation

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

attribute [local instance 10000] Fintype.ofFinite in
/-- **Module-naturality of the Tate corestriction `tateCor`**
(`foundations:tate-cor-res`, Prop. 1.20).  For `ψ : A ⟶ B` in `Rep k G` the
square of `cor^H_G = tateCor · H n` against the coefficient morphism `ψ`
commutes: `tateCor A H n ≫ Ĥⁿ(ψ) = Ĥⁿ_H(Res ψ) ≫ tateCor B H n`.  `tateCor` is
`coindResTrace` passed to homology through the resolution-independence iso, so
this is `coindResTrace_naturality` plus naturality of the Tate–Shapiro core
`tateCohomologyCoindIso` (`tateCohomologyCoindIso_naturality`). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — naturality of cor^H_G in A
lemma tateCor_naturality {A B : Rep k G} (ψ : A ⟶ B) (H : Subgroup G) [Finite ↥H]
    (n : ℤ) :
    -- Both sides are ascribed to the *same* explicit hom-type
    -- `Ĥⁿ_H(A↓H) ⟶ Ĥⁿ(B)`.  Pinning the `Eq`'s type on BOTH ends stops the
    -- `whnf` loop that a free (unascribed) side triggers when the elaborator
    -- tries to unify the two composites' morphism spaces through the
    -- change-of-group `_root_.tateCohomologyFunctor (G := ↥H)`
    -- (each side elaborates cheaply against this pinned target; it is only
    -- their mutual unification that diverged). Ascribing ONE side is not
    -- enough — the other side then unifies against a metavariable and loops.
    (tateCor A H n ≫ (_root_.tateCohomologyFunctor (R := k) (G := G) n).map ψ :
        _root_.tateCohomology (Rep.res H.subtype A) n ⟶ _root_.tateCohomology B n)
      = ((_root_.tateCohomologyFunctor (R := k) (G := ↥H) n).map
            ((Rep.resFunctor H.subtype).map ψ) ≫ tateCor B H n :
        _root_.tateCohomology (Rep.res H.subtype A) n ⟶ _root_.tateCohomology B n) := by
  -- Route (`rem:finrec-naturality-lean`): `tateCor` is `coindResTrace` passed to
  -- homology through `restrictedTateComplexHomologyIso`, so the square reduces to
  -- `coindResTrace_naturality` (proved above) together with naturality of the
  -- Tate–Shapiro core iso `tateCohomologyCoindIso_naturality`.  We work throughout
  -- with the coefficient-functorial map `Ĥⁿ(-) = (tateCohomologyFunctor n).map`,
  -- using the definitional identities
  --   tateCor A H n = (tateCohomologyCoindIso (Res A) n).inv ≫ Ĥⁿ(coindResTrace A H),
  --   homologyMap (restrictedCor A H) n = Ĥⁿ(coindResTrace A H),
  --   restrictedTateComplexHomologyIso A H n = tateCohomologyCoindIso (Res A) n,
  -- all `rfl`, so the two `Rep.coind`/`coindFunctor.obj` forms of the intermediate
  -- object are made syntactically equal by the `show` below.
  classical
  -- Name the coinduced restriction map with its codomain *literally* in `Rep.coind`
  -- form (rather than `(coindFunctor ..).obj ..`), so it composes syntactically
  -- with `coindResTrace _ H` (whose domain is written that way).  This defuses the
  -- object-form mismatch flagged in the task note.
  obtain ⟨rψ, hrψ⟩ : ∃ r : (Rep.res H.subtype A ⟶ Rep.res H.subtype B),
      r = (Rep.resFunctor H.subtype).map ψ := ⟨_, rfl⟩
  obtain ⟨cψ, hcψ⟩ : ∃ c : (Rep.coind H.subtype (Rep.res H.subtype A) ⟶
        Rep.coind H.subtype (Rep.res H.subtype B)),
      c = (Rep.coindFunctor k H.subtype).map rψ :=
    ⟨_, rfl⟩
  -- Naturality of the coset-sum trace, pushed to `Ĥⁿ`.
  have htr : (_root_.tateCohomologyFunctor (R := k) (G := G) n).map cψ
        ≫ (_root_.tateCohomologyFunctor (R := k) (G := G) n).map (coindResTrace B H)
      = (_root_.tateCohomologyFunctor (R := k) (G := G) n).map (coindResTrace A H)
        ≫ (_root_.tateCohomologyFunctor (R := k) (G := G) n).map ψ := by
    have hnt : cψ ≫ coindResTrace B H = coindResTrace A H ≫ ψ := by
      rw [hcψ, hrψ]; exact coindResTrace_naturality ψ H
    rw [← Functor.map_comp, ← Functor.map_comp, hnt]
  -- Naturality of the Tate–Shapiro core iso at `f = Res ψ`.  State it with the
  -- ascribed `cψ` (clean `Rep.coind` object indices), proving it from the lemma by
  -- `exact` (defeq, since `hcψ` is `rfl`); this avoids the `coindFunctor.obj`
  -- object indices that a `rw [← hcψ]` would leave frozen in the composition.
  -- Both sides of this square are ascribed to the same explicit hom-type
  -- (`Ĥⁿ(Coind(A↓H)) ⟶ Ĥⁿ_H(B↓H)`).  As with the main statement, pinning the
  -- `Eq`'s type on BOTH ends prevents the `whnf` divergence that a free hom-space
  -- triggers when unifying the change-of-group `.map` composites; each side is
  -- cheap against the pinned target.
  have hnat : ((_root_.tateCohomologyFunctor (R := k) (G := G) n).map cψ
        ≫ (tateCohomologyCoindIso (Rep.res H.subtype B) n).hom :
        _root_.tateCohomology (Rep.coind H.subtype (Rep.res H.subtype A)) n ⟶
          _root_.tateCohomology (Rep.res H.subtype B) n)
      = ((tateCohomologyCoindIso (Rep.res H.subtype A) n).hom
        ≫ (_root_.tateCohomologyFunctor (R := k) (G := ↥H) n).map rψ :
        _root_.tateCohomology (Rep.coind H.subtype (Rep.res H.subtype A)) n ⟶
          _root_.tateCohomology (Rep.res H.subtype B) n) := by
    rw [hcψ]; exact tateCohomologyCoindIso_naturality (H := H) rψ n
  -- Inverse form of that naturality square (assembled step-by-step with explicitly
  -- typed intermediates to avoid `rw` motives that are ill-typed at `instances`
  -- transparency for the `Rep.coind` intermediate object).
  have hinv : ((tateCohomologyCoindIso (Rep.res H.subtype A) n).inv ≫
        (_root_.tateCohomologyFunctor (R := k) (G := G) n).map cψ :
        _root_.tateCohomology (Rep.res H.subtype A) n ⟶
          _root_.tateCohomology (Rep.coind H.subtype (Rep.res H.subtype B)) n)
      = ((_root_.tateCohomologyFunctor (R := k) (G := ↥H) n).map rψ
        ≫ (tateCohomologyCoindIso (Rep.res H.subtype B) n).inv :
        _root_.tateCohomology (Rep.res H.subtype A) n ⟶
          _root_.tateCohomology (Rep.coind H.subtype (Rep.res H.subtype B)) n) := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  -- Unfold both `tateCor`s into functorial form (both identities are `rfl`).
  have hcorA : tateCor A H n = (tateCohomologyCoindIso (Rep.res H.subtype A) n).inv
      ≫ (_root_.tateCohomologyFunctor (R := k) (G := G) n).map (coindResTrace A H) := rfl
  have hcorB : tateCor B H n = (tateCohomologyCoindIso (Rep.res H.subtype B) n).inv
      ≫ (_root_.tateCohomologyFunctor (R := k) (G := G) n).map (coindResTrace B H) := rfl
  have hN : (_root_.tateCohomologyFunctor (R := k) (G := ↥H) n).map
        ((Rep.resFunctor H.subtype).map ψ)
      = (_root_.tateCohomologyFunctor (R := k) (G := ↥H) n).map rψ := by rw [hrψ]
  rw [hcorA, hcorB, hN]
  calc ((tateCohomologyCoindIso (Rep.res H.subtype A) n).inv
          ≫ (_root_.tateCohomologyFunctor (R := k) (G := G) n).map (coindResTrace A H))
          ≫ (_root_.tateCohomologyFunctor (R := k) (G := G) n).map ψ
      = (tateCohomologyCoindIso (Rep.res H.subtype A) n).inv
          ≫ ((_root_.tateCohomologyFunctor (R := k) (G := G) n).map (coindResTrace A H)
            ≫ (_root_.tateCohomologyFunctor (R := k) (G := G) n).map ψ) := by
        rw [Category.assoc]
    _ = (tateCohomologyCoindIso (Rep.res H.subtype A) n).inv
          ≫ ((_root_.tateCohomologyFunctor (R := k) (G := G) n).map cψ
            ≫ (_root_.tateCohomologyFunctor (R := k) (G := G) n).map (coindResTrace B H)) := by
        rw [← htr]
    _ = ((tateCohomologyCoindIso (Rep.res H.subtype A) n).inv
          ≫ (_root_.tateCohomologyFunctor (R := k) (G := G) n).map cψ)
          ≫ (_root_.tateCohomologyFunctor (R := k) (G := G) n).map (coindResTrace B H) := by
        rw [Category.assoc]
    _ = ((_root_.tateCohomologyFunctor (R := k) (G := ↥H) n).map rψ
          ≫ (tateCohomologyCoindIso (Rep.res H.subtype B) n).inv)
          ≫ (_root_.tateCohomologyFunctor (R := k) (G := G) n).map (coindResTrace B H) := by
        rw [hinv]
    _ = (_root_.tateCohomologyFunctor (R := k) (G := ↥H) n).map rψ
          ≫ ((tateCohomologyCoindIso (Rep.res H.subtype B) n).inv
            ≫ (_root_.tateCohomologyFunctor (R := k) (G := G) n).map (coindResTrace B H)) := by
        rw [Category.assoc]

end TateCohomology
