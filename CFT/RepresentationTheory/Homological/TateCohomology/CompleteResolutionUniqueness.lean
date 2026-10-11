/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionComparison

public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Foundations: uniqueness of complete `k[H]`-resolutions up to homotopy

This module assembles the comparison theorem of
`TateCohomology.CompleteResolutionComparison` (`CompleteResolution.lift` /
`CompleteResolution.liftHomotopy`) into the **abstract uniqueness lemma** of
`foundations-10-1-3-1-1-1` (blueprint `foundations:restr-complete`, Lemma 1.19):

* Any two complete `k[H]`-resolutions `P`, `Q` of the trivial module `k` are
  `k[H]`-linearly **chain-homotopy-equivalent** (`CompleteResolution.homotopyEquiv`,
  a `HomotopyEquiv P.complex Q.complex`).
* Consequently, for any additive functor `F` out of `Rep k H` (covariantly) or
  out of `(Rep k H)ᵒᵖ` (contravariantly — the shape of `Hom_H(-, B)`), the two
  resolutions have **isomorphic homology in every degree** `n : ℤ`
  (`CompleteResolution.homologyIso`, `CompleteResolution.homologyIsoOp`).

The contravariant statement is exactly the resolution-independence of Tate
cohomology: applying `Hom_H(-, B)` (a contravariant additive functor to
`ModuleCat k`, valued in cochain complexes) to two complete resolutions yields
complexes with the same homology in every degree, so Tate cohomology may be
computed from *any* complete resolution.  This is what
`foundations-10-1-3-1-1-2` consumes when filling `tateCohomologyCoindIso`.

## Main results

* `CompleteResolution.homotopyEquiv` — the homotopy equivalence of the two
  underlying complexes, built from the two comparison lifts.
* `CompleteResolution.homologyIso` — degreewise homology isomorphism after any
  covariant additive functor.
* `CompleteResolution.homologyIsoOp` — degreewise homology isomorphism after any
  contravariant additive functor (the `Hom_H(-, B)` direction).
-/

@[expose] public section

open CategoryTheory

namespace TateCohomology

universe u v

variable {k : Type u} [CommRing k] {H : Type u} [Group H] [Fintype H]

omit [Fintype H] in
/-- `Covers` is compatible with composition: covering `φ` and `ψ` composes to a
map covering `φ ≫ ψ`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.Covers.comp {P Q R : CompleteResolution k H}
    {φ ψ : Rep.trivial k H k ⟶ Rep.trivial k H k} {f : P.complex ⟶ Q.complex}
    {g : Q.complex ⟶ R.complex} (hf : P.Covers Q φ f) (hg : Q.Covers R ψ g) :
    P.Covers R (φ ≫ ψ) (f ≫ g) := by
  obtain ⟨hf₀, hf₁⟩ := hf
  obtain ⟨hg₀, hg₁⟩ := hg
  refine ⟨?_, ?_⟩
  · -- augmentation square
    have : (f ≫ g).f 0 = f.f 0 ≫ g.f 0 := rfl
    rw [this, Category.assoc, hg₀, ← Category.assoc, hf₀, Category.assoc]
  · -- coaugmentation square
    have : (f ≫ g).f (-1) = f.f (-1) ≫ g.f (-1) := rfl
    rw [this, ← Category.assoc, hf₁, Category.assoc, hg₁, ← Category.assoc]

omit [Fintype H] in
/-- The identity chain map covers the identity augmentation. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.Covers.id (P : CompleteResolution k H) :
    P.Covers P (𝟙 (Rep.trivial k H k)) (𝟙 P.complex) := by
  refine ⟨?_, ?_⟩ <;> simp

/-- **Abstract uniqueness (homotopy equivalence).**  Any two complete
`k[H]`-resolutions `P`, `Q` of the trivial module `k` are `k[H]`-linearly
chain-homotopy-equivalent.

The forward and backward maps are the comparison lifts of the identity
augmentation (`CompleteResolution.lift`); homotopy-uniqueness
(`CompleteResolution.liftHomotopy`) shows that both round trips are homotopic to
the respective identities.  Two-sided analogue of
`ProjectiveResolution.homotopyEquiv`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
noncomputable def CompleteResolution.homotopyEquiv (P Q : CompleteResolution k H) :
    HomotopyEquiv P.complex Q.complex :=
  let f := (P.lift Q (𝟙 _)).choose
  let hf := (P.lift Q (𝟙 _)).choose_spec
  let g := (Q.lift P (𝟙 _)).choose
  let hg := (Q.lift P (𝟙 _)).choose_spec
  have hfg : P.Covers P (𝟙 _) (f ≫ g) := by
    have := hf.comp hg; simpa using this
  have hgf : Q.Covers Q (𝟙 _) (g ≫ f) := by
    have := hg.comp hf; simpa using this
  { hom := f
    inv := g
    homotopyHomInvId :=
      (P.liftHomotopy P (𝟙 _) (f ≫ g) (𝟙 _) hfg (CompleteResolution.Covers.id P)).some
    homotopyInvHomId :=
      (Q.liftHomotopy Q (𝟙 _) (g ≫ f) (𝟙 _) hgf (CompleteResolution.Covers.id Q)).some }

/-- **Homology transport (covariant).**  For any additive functor `F` out of
`Rep k H` and any degree `n : ℤ`, two complete `k[H]`-resolutions have
isomorphic homology after applying `F` degreewise.

This is the abstract engine behind resolution-independence: apply it with the
covariant functor obtained from `Hom_H(-, B)` on the opposite category (see
`homologyIsoOp`). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
noncomputable def CompleteResolution.homologyIso {V : Type*} [Category V] [Preadditive V]
    [CategoryWithHomology V]
    (F : Rep k H ⥤ V) [F.Additive]
    (P Q : CompleteResolution k H) (n : ℤ) :
    (((F.mapHomologicalComplex _).obj P.complex).homology n) ≅
      (((F.mapHomologicalComplex _).obj Q.complex).homology n) :=
  (F.mapHomotopyEquiv (P.homotopyEquiv Q)).toHomologyIso n

/-- The opposite of a homotopy equivalence of homological complexes: a
`HomotopyEquiv C D` in `HomologicalComplex V c` yields a `HomotopyEquiv C.op D.op`
in `HomologicalComplex Vᵒᵖ c.symm`.  This lets contravariant additive functors
(`Hom_H(-, B)`) transport a homotopy equivalence to the cochain direction. -/
noncomputable def _root_.HomotopyEquiv.op {V : Type*} [Category V] [Preadditive V]
    {c : ComplexShape ℤ} {C D : HomologicalComplex V c}
    (e : HomotopyEquiv C D) : HomotopyEquiv C.op D.op where
  hom := (HomologicalComplex.opFunctor V c).map e.inv.op
  inv := (HomologicalComplex.opFunctor V c).map e.hom.op
  homotopyHomInvId := by
    have h := Homotopy.op e.homotopyHomInvId
    simp only [op_comp, Functor.map_comp, op_id] at h
    exact h
  homotopyInvHomId := by
    have h := Homotopy.op e.homotopyInvHomId
    simp only [op_comp, Functor.map_comp, op_id] at h
    exact h

/-- **Homology transport (contravariant / `Hom_H(-, B)` direction).**  For any
additive functor `G` out of `(Rep k H)ᵒᵖ` — the shape of `Hom_H(-, B)` — and any
degree `n : ℤ`, two complete `k[H]`-resolutions have isomorphic homology after
applying `G` degreewise to the opposite complexes.

Instantiated at `G = Hom_H(-, B)` this is the resolution-independence of Tate
cohomology consumed by `foundations-10-1-3-1-1-2`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
noncomputable def CompleteResolution.homologyIsoOp {V : Type*} [Category V] [Preadditive V]
    [CategoryWithHomology V]
    (G : (Rep k H)ᵒᵖ ⥤ V) [G.Additive]
    (P Q : CompleteResolution k H) (n : ℤ) :
    (((G.mapHomologicalComplex _).obj (P.complex.op)).homology n) ≅
      (((G.mapHomologicalComplex _).obj (Q.complex.op)).homology n) :=
  (G.mapHomotopyEquiv (P.homotopyEquiv Q).op).toHomologyIso n

/-- **Homology transport, stated over `ComplexShape.up ℤ`.**  This is the same
transport isomorphism as `CompleteResolution.homologyIsoOp` — its body is
definitionally identical — but its endpoint homology objects are *written* with
the applied opposite complexes taken over `ComplexShape.up ℤ` rather than the
definitionally-equal `(ComplexShape.down ℤ).symm` that `P.complex.op` naturally
carries (`P.complex` is a chain complex over `ComplexShape.down ℤ`, so
`P.complex.op` lives over `(ComplexShape.down ℤ).symm`, and
`(ComplexShape.down ℤ).symm = ComplexShape.up ℤ` by `rfl`, the equality being on
the `Rel` field `fun i j => i + 1 = j` with the remaining fields propositions).

The reason this sibling exists is a performance/shape seam, not a mathematical
distinction.  Both Tate chain bridges consumed alongside this transport iso
(`tateComplexCoindHomIso`, `tateComplexStandardHomIso`) produce homology objects
syntactically over `ComplexShape.up ℤ`.  Composing them with
`homologyIsoOp` — whose endpoints print as `(down ℤ).symm` — forces the
elaborator to reconcile the two shapes by `whnf` on the full homology term, which
blows up (deterministic `whnf` timeout).  Stating the transport iso's endpoints
directly over `up ℤ` here makes those seams *syntactically* the same shape, so
the surrounding factorisation (`tateCohomologyCoindIso_hom_factors`) can close by
a cheap `rfl` once the coinduced bridge is also stated over `up ℤ`.

The defining term is unchanged from `homologyIsoOp`; only the ascribed return
type is written over `up ℤ`, which the elaborator accepts because the shape
equality `(down ℤ).symm = up ℤ` is checked once, cheaply, on the `ComplexShape`
alone (not on the homology term). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
noncomputable def CompleteResolution.homologyIsoOpUp {V : Type*} [Category V]
    [Preadditive V] [CategoryWithHomology V]
    (G : (Rep k H)ᵒᵖ ⥤ V) [G.Additive]
    (P Q : CompleteResolution k H) (n : ℤ) :
    (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (P.complex.op)).homology n) ≅
      (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Q.complex.op)).homology n) :=
  (G.mapHomotopyEquiv (P.homotopyEquiv Q).op).toHomologyIso n

/-- `homologyIsoOpUp` and `homologyIsoOp` are the *same* isomorphism: their
defining terms are identical and their (defeq) types agree, so this is `rfl`.
Use this to move a factor between the `up ℤ`-stated form and the
`(down ℤ).symm`-stated form when a downstream lemma is phrased in the other
shape. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.homologyIsoOpUp_eq {V : Type*} [Category V]
    [Preadditive V] [CategoryWithHomology V]
    (G : (Rep k H)ᵒᵖ ⥤ V) [G.Additive]
    (P Q : CompleteResolution k H) (n : ℤ) :
    (CompleteResolution.homologyIsoOpUp G P Q n).hom
      = (CompleteResolution.homologyIsoOp G P Q n).hom :=
  rfl

/-- **Lift-independence of the degree-`n` transported homology map.**

The abstract transport iso `homologyIsoOp G P Q n` is built (via
`P.homotopyEquiv Q`) from a *chosen* comparison lift `Q.complex ⟶ P.complex`
covering the identity augmentation.  On homology, however, the induced map does
not depend on that choice: *any* chain map `g : Q.complex ⟶ P.complex` that
covers the identity augmentation induces, after `Hom_H(-, B)`-style transport,
exactly the same degree-`n` homology map.

This is the load-bearing handle for reading off `homologyIsoOp` at degree `0`
(task `profinite-cohom-18-5-2-1-1-2-1-1-1-2`): once the map is pinned to *any*
identity-covering lift, one can pick a convenient explicit lift instead of the
opaque `.choose`n one.  The proof is the standard homotopy argument: two lifts
covering the same augmentation are chain-homotopic
(`CompleteResolution.liftHomotopy`), homotopies survive `.op`
(`Homotopy.op`) and any additive functor (`Functor.mapHomotopy`), and homotopic
maps induce equal homology maps (`Homotopy.homologyMap_eq`). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.homologyIsoOp_hom_eq_of_covers {V : Type*} [Category V]
    [Preadditive V] [CategoryWithHomology V]
    (G : (Rep k H)ᵒᵖ ⥤ V) [G.Additive]
    (P Q : CompleteResolution k H) (n : ℤ)
    (g : Q.complex ⟶ P.complex) (hg : Q.Covers P (𝟙 _) g) :
    (CompleteResolution.homologyIsoOp G P Q n).hom =
      HomologicalComplex.homologyMap
        ((G.mapHomologicalComplex _).map
          ((HomologicalComplex.opFunctor (Rep k H) (ComplexShape.down ℤ)).map g.op)) n := by
  -- The transported homology map is independent of the identity-covering lift.
  have key : ∀ g₁ g₂ : Q.complex ⟶ P.complex, Q.Covers P (𝟙 _) g₁ → Q.Covers P (𝟙 _) g₂ →
      HomologicalComplex.homologyMap
          ((G.mapHomologicalComplex _).map
            ((HomologicalComplex.opFunctor (Rep k H) (ComplexShape.down ℤ)).map g₁.op)) n =
        HomologicalComplex.homologyMap
          ((G.mapHomologicalComplex _).map
            ((HomologicalComplex.opFunctor (Rep k H) (ComplexShape.down ℤ)).map g₂.op)) n := by
    intro g₁ g₂ h₁ h₂
    obtain ⟨ho⟩ := Q.liftHomotopy P (𝟙 _) g₁ g₂ h₁ h₂
    exact (G.mapHomotopy ho.op).homologyMap_eq n
  -- `homologyIsoOp.hom` is definitionally the transported homology map of the
  -- chosen inverse lift `(P.homotopyEquiv Q).inv = (Q.lift P (𝟙 _)).choose`.
  have hbase : (CompleteResolution.homologyIsoOp G P Q n).hom =
      HomologicalComplex.homologyMap
        ((G.mapHomologicalComplex _).map
          ((HomologicalComplex.opFunctor (Rep k H) (ComplexShape.down ℤ)).map
            (Q.lift P (𝟙 _)).choose.op)) n := rfl
  rw [hbase]
  exact (key g (Q.lift P (𝟙 _)).choose hg (Q.lift P (𝟙 _)).choose_spec).symm

/-- **Naturality of `homologyIsoOp` in the coefficient functor.**  A natural
transformation `α : G₁ ⟶ G₂` of additive functors `(Rep k H)ᵒᵖ ⥤ V` induces
maps on the homology of the applied opposite complexes, and the transport iso
`homologyIsoOp` commutes with these maps.

Proof: `homologyIsoOp G P Q n = (G.mapHomotopyEquiv e).toHomologyIso n` with
`e = (P.homotopyEquiv Q).op`, whose `.hom` is
`homologyMap ((G.mapHomologicalComplex _).map e.hom) n`.
After unfolding, `← homologyMap_comp` reduces the goal to the naturality square
of `NatTrans.mapHomologicalComplex α _` at `e.hom`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.homologyIsoOp_naturality {V : Type*} [Category V]
    [Preadditive V] [CategoryWithHomology V]
    {G₁ G₂ : (Rep k H)ᵒᵖ ⥤ V} [G₁.Additive] [G₂.Additive] (α : G₁ ⟶ G₂)
    (P Q : CompleteResolution k H) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α _).app (P.complex.op)) n ≫
      (CompleteResolution.homologyIsoOp G₂ P Q n).hom =
    (CompleteResolution.homologyIsoOp G₁ P Q n).hom ≫
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex α _).app (Q.complex.op)) n := by
  rw [show (CompleteResolution.homologyIsoOp G₂ P Q n).hom
        = HomologicalComplex.homologyMap
            (G₂.mapHomotopyEquiv (P.homotopyEquiv Q).op).hom n from rfl,
    show (CompleteResolution.homologyIsoOp G₁ P Q n).hom
        = HomologicalComplex.homologyMap
            (G₁.mapHomotopyEquiv (P.homotopyEquiv Q).op).hom n from rfl,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
  exact ((NatTrans.mapHomologicalComplex α _).naturality (P.homotopyEquiv Q).op.hom).symm

/-- **Uniqueness handle for `homologyIsoOp` (contravariant).**  The induced
homology map of the `homologyIsoOp` transport iso is computed by *any* explicit
`k[H]`-linear chain map covering the identity augmentation — not just the
non-explicit `(P.homotopyEquiv Q).hom = (P.lift Q (𝟙 _)).choose`.

Precisely: for any chain map `f : P.complex ⟶ Q.complex` with
`P.Covers Q (𝟙 _) f`, the homology map obtained by applying `G` to the opposite
of `f` equals `(homologyIsoOp G P Q n).inv`.

Proof: `(P.homotopyEquiv Q).hom = (P.lift Q (𝟙 _)).choose` also covers the
identity, so it is chain-homotopic to `f` by `liftHomotopy`.  Push that homotopy
through `.op` (`Homotopy.op`) and the additive functor `G.mapHomologicalComplex`
(`Functor.mapHomotopy`); homotopic maps induce equal homology maps
(`Homotopy.homologyMap_eq`).  Unfolding `homologyIsoOp _ _ _ _ |>.inv` to the
same `G`-mapped, `.op`-ped `.choose` map finishes.  This removes the `.choose`
non-explicitness: the homology map is now readable from any concrete comparison
chain map. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.homologyIsoOp_inv_eq_of_covers {V : Type*} [Category V]
    [Preadditive V] [CategoryWithHomology V]
    (G : (Rep k H)ᵒᵖ ⥤ V) [G.Additive]
    (P Q : CompleteResolution k H) (n : ℤ)
    (f : P.complex ⟶ Q.complex) (hf : P.Covers Q (𝟙 _) f) :
    HomologicalComplex.homologyMap
        ((G.mapHomologicalComplex _).map
          ((HomologicalComplex.opFunctor _ _).map f.op)) n
      = (CompleteResolution.homologyIsoOp G P Q n).inv := by
  -- `(P.homotopyEquiv Q).hom = (P.lift Q (𝟙 _)).choose` also covers the identity.
  have hf₀ : P.Covers Q (𝟙 _) (P.lift Q (𝟙 _)).choose := (P.lift Q (𝟙 _)).choose_spec
  obtain ⟨ht⟩ := P.liftHomotopy Q (𝟙 _) f (P.lift Q (𝟙 _)).choose hf hf₀
  -- Push the homotopy through `.op` and the additive functor `G`.
  have hopt : Homotopy
      ((G.mapHomologicalComplex _).map ((HomologicalComplex.opFunctor _ _).map f.op))
      ((G.mapHomologicalComplex _).map
        ((HomologicalComplex.opFunctor _ _).map (P.lift Q (𝟙 _)).choose.op)) :=
    Functor.mapHomotopy _ (Homotopy.op ht)
  rw [show (CompleteResolution.homologyIsoOp G P Q n).inv
        = HomologicalComplex.homologyMap
            ((G.mapHomologicalComplex _).map
              ((HomologicalComplex.opFunctor _ _).map (P.lift Q (𝟙 _)).choose.op)) n from rfl]
  exact hopt.homologyMap_eq n

/-- **Uniqueness handle for `homologyIso` (covariant).**  Companion to
`homologyIsoOp_inv_eq_of_covers`: the induced homology map of the covariant
transport iso `homologyIso` is computed by *any* explicit chain map covering the
identity augmentation.  Here no `.op` is involved, and the covering map produces
the `.hom` direction. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.homologyIso_hom_eq_of_covers {V : Type*} [Category V]
    [Preadditive V] [CategoryWithHomology V]
    (F : Rep k H ⥤ V) [F.Additive]
    (P Q : CompleteResolution k H) (n : ℤ)
    (f : P.complex ⟶ Q.complex) (hf : P.Covers Q (𝟙 _) f) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map f) n
      = (CompleteResolution.homologyIso F P Q n).hom := by
  have hf₀ : P.Covers Q (𝟙 _) (P.lift Q (𝟙 _)).choose := (P.lift Q (𝟙 _)).choose_spec
  obtain ⟨ht⟩ := P.liftHomotopy Q (𝟙 _) f (P.lift Q (𝟙 _)).choose hf hf₀
  have hopt : Homotopy ((F.mapHomologicalComplex _).map f)
      ((F.mapHomologicalComplex _).map (P.lift Q (𝟙 _)).choose) :=
    Functor.mapHomotopy _ ht
  rw [show (CompleteResolution.homologyIso F P Q n).hom
        = HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex _).map (P.lift Q (𝟙 _)).choose) n from rfl]
  exact hopt.homologyMap_eq n

/-- **Coefficient short complex.**  Apply a short complex of additive functors
`𝒢 : ShortComplex ((Rep k H)ᵒᵖ ⥤ V)` degreewise to a fixed complex `D`,
producing a short complex of homological complexes.  This is the shape of the
Hom-complexes `Hom_H(D, -)` as the coefficient module varies along a short exact
sequence `0 → A → B → C → 0`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
noncomputable def CompleteResolution.coeffShortComplex {V : Type*} [Category V]
    [Preadditive V] {c' : ComplexShape ℤ}
    (𝒢 : ShortComplex ((Rep k H)ᵒᵖ ⥤ V))
    [𝒢.X₁.Additive] [𝒢.X₂.Additive] [𝒢.X₃.Additive]
    (D : HomologicalComplex (Rep k H)ᵒᵖ c') :
    ShortComplex (HomologicalComplex V c') :=
  ShortComplex.mk ((NatTrans.mapHomologicalComplex 𝒢.f c').app D)
    ((NatTrans.mapHomologicalComplex 𝒢.g c').app D) (by
      rw [← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp, 𝒢.zero]
      ext i
      rfl)

-- PORT (PORT_STANDARD.md §3 rule 3 / §5, task port-profinitecohomology-l01-6-1-1): transparent
-- wrapper — `ShortComplex.mk` of the two known chain maps
-- `(NatTrans.mapHomologicalComplex 𝒢.f c').app D`, `(… 𝒢.g …).app D` (the third field is a proof).
attribute [implicit_reducible] CompleteResolution.coeffShortComplex

/-- The morphism of coefficient short complexes induced by the fixed homotopy
equivalence `(P.homotopyEquiv Q).op` of two complete `k[H]`-resolutions.  Each
component is the chain map `(𝒢.Xᵢ).mapHomologicalComplex.map e.hom`; the
commuting squares are the naturality of `NatTrans.mapHomologicalComplex`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
noncomputable def CompleteResolution.coeffShortComplexMap {V : Type*} [Category V]
    [Preadditive V]
    (𝒢 : ShortComplex ((Rep k H)ᵒᵖ ⥤ V))
    [𝒢.X₁.Additive] [𝒢.X₂.Additive] [𝒢.X₃.Additive]
    (P Q : CompleteResolution k H) :
    CompleteResolution.coeffShortComplex 𝒢 P.complex.op ⟶
      CompleteResolution.coeffShortComplex 𝒢 Q.complex.op where
  τ₁ := (𝒢.X₁.mapHomologicalComplex _).map (P.homotopyEquiv Q).op.hom
  τ₂ := (𝒢.X₂.mapHomologicalComplex _).map (P.homotopyEquiv Q).op.hom
  τ₃ := (𝒢.X₃.mapHomologicalComplex _).map (P.homotopyEquiv Q).op.hom
  comm₁₂ := NatTrans.mapHomologicalComplex_naturality 𝒢.f (P.homotopyEquiv Q).op.hom
  comm₂₃ := NatTrans.mapHomologicalComplex_naturality 𝒢.g (P.homotopyEquiv Q).op.hom

/-- **δ-naturality of the homology-transport iso in the coefficient direction.**
For a short complex `𝒢` of additive functors `(Rep k H)ᵒᵖ ⥤ V` whose induced
short complexes of Hom-complexes over `P` and over `Q` are short exact, the
homology-transport isomorphism `CompleteResolution.homologyIsoOp` commutes with
the homology connecting map `δ`:

  δ_P n ≫ (homologyIsoOp 𝒢.X₁ P Q (n+1)).hom
    = (homologyIsoOp 𝒢.X₃ P Q n).hom ≫ δ_Q n.

Proof: `homologyIsoOp Gᵢ P Q` is the homology map of `(Gᵢ.mapHomotopyEquiv e).hom
= (Gᵢ.mapHomologicalComplex _).map e.hom` (`e = (P.homotopyEquiv Q).op`), which
is exactly the component `τᵢ` of `coeffShortComplexMap`.  So the claim is the
standard homology connecting-map naturality
(`HomologicalComplex.HomologySequence.δ_naturality`) for that morphism of short
exact sequences of complexes. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem CompleteResolution.homologyIsoOp_comp_δ {V : Type*} [Category V] [Abelian V]
    (𝒢 : ShortComplex ((Rep k H)ᵒᵖ ⥤ V))
    [𝒢.X₁.Additive] [𝒢.X₂.Additive] [𝒢.X₃.Additive]
    (P Q : CompleteResolution k H)
    (hP : (CompleteResolution.coeffShortComplex 𝒢 P.complex.op).ShortExact)
    (hQ : (CompleteResolution.coeffShortComplex 𝒢 Q.complex.op).ShortExact)
    (n : ℤ) :
    hP.δ n (n + 1) (by simp [ComplexShape.down_Rel]) ≫
        (CompleteResolution.homologyIsoOp 𝒢.X₁ P Q (n + 1)).hom =
      (CompleteResolution.homologyIsoOp 𝒢.X₃ P Q n).hom ≫
        hQ.δ n (n + 1) (by simp [ComplexShape.down_Rel]) :=
  HomologicalComplex.HomologySequence.δ_naturality
    (CompleteResolution.coeffShortComplexMap 𝒢 P Q) hP hQ n (n + 1)
    (by simp [ComplexShape.down_Rel])

end TateCohomology
