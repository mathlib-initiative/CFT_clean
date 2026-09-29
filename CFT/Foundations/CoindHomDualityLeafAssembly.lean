/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.CompleteStandardHomCrossConnectData
import CFT.Foundations.CoindHomTensorIndDuality
import CFT.Foundations.DualHomChainsFreeDuality
import CFT.Foundations.ResBarComparisonTranspose
import CFT.Foundations.ShapiroNaturalityCoreComplete

/-!
# Foundations: assembly of the degree-`n` coind Hom-duality leaf

blueprint.tex `foundations:shapiro` (Prop. 1.13), `foundations:restr-complete` (Lemma 1.19).

Let `K ≤ G` be a subgroup of a finite group, `A : Rep k G` and `C := res K.subtype A`.  The
intertwiner residual
`completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda_residual`
(`CompleteStandardHomIntertwiner.lean`) reduces — by homology-well-definedness of the resolution
comparison and `HomologicalComplex.hom_ext` — to a **degreewise closed-form identity** between two
maps `Hom_G((std_G n)^∨, Coind C) ⟶ (Fin n → K) →₀ C`:

* the coind Hom-duality transport, carried by the negative leg `crossConnectFK` of the cross-group
  `ConnectData.map` (i.e. the packaged bridge `crossConnectCochainMap` in degree `-(n+1)`),
  followed by the degreewise Tate duality `dualHomChainsXIso C n`;
* the ind/tensor-coinvariants Shapiro transport: `dualHomChainsXIso (Coind C) n`, the chains map of
  `indCoindIso⁻¹`, `coinvariantsTensorIndHom`, the transposed comparison `resBarToBarComponent K n`
  and the free-module coinvariants read-offs `coinvariantsTensorFreeLEquiv`.

This module discharges that leaf (`coindHomDualityLeaf`):

* `crossConnectCochainMap_f_negSucc` — the packaged bridge in negative degrees is definitionally
  `(resCoindYonedaIso C).inv.app _ ≫ Hom(g_{-(n+1)}, C)`, `g = barCmpLift K` (the reshape isos
  `csHomComplexIso` are `Iso.refl` there);
* the assembly: both `dualHomChainsXIso`s are opened through the finite free tensor–Hom duality
  (`dualHomChainsXIso_hom_eq_freeTensorHomDuality`); the transposed comparison is pushed through
  the duality by `freeTensorHomDuality_naturality` + `kLinearDualFunctor_map_freeDualTranspose`,
  which exposes `Hom(resBarDualComparison K n, C)`; the eight-factor ind/tensor chain on the free
  module `free_G (Fin n → G)` is the coind Hom-duality component by
  `coindHomDuality_eq_tensorIndTransport`; naturality of `resCoindYonedaIso` in the `G`-module
  (at the dual of the bar/standard component) moves that component to `(std_G n)^∨`, after which
  the two bar/standard conjugations cancel and both sides are literally
  `(resCoindYonedaIso C).inv.app _ ≫ Hom(g_{-(n+1)}, C) ≫ Hom((isoStandardComplex⁻¹)^∨, C)`.

Elaboration notes.  The leaf, as produced by `HomologicalComplex.hom_ext` + `comp_f`, is riddled
with definitional seams between the presentations of the same object (`(csHomConnectData C)
.cochainComplex.X (-(n+1))` vs `Hom_K((std_K n)^∨, C)`; `res (X^∨)` vs `(res X)^∨`;
`(barResolution k G).complex.X n` vs `free_G (Fin n → G)`).  Under the default
`backward.isDefEq.respectTransparency` these seams make `rw`/`simp` fail even on syntactically
present patterns (the target is not type-correct at `instances` transparency); the proof therefore
runs with `backward.isDefEq.respectTransparency false` (as the residual theorem itself does) and
crosses the two remaining seams with `erw`.  Hand-typed morphisms mentioning `Rep k ↥K` can pick a
different `Monoid ↥K` instance path than the goal's; every cancellation is therefore done with `_`
(unified from the goal) rather than with a retyped term.

This is the last step of `p15-degree-one-anchor-1-4-1-4-1` (see that task's notes S24–S26).
-/

open CategoryTheory Opposite Rep

namespace CFT.Foundations

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
variable (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

-- The complete standard complexes and the Tate dualities need `Fintype` on `G` and on `↥K`
-- (in the statements below, not only in their proofs).  The source module got it from a
-- file-level `attribute [local instance] Fintype.ofFinite`, which the port standard forbids
-- (rule 1); pin the same canonical instance term as named local instances (they are
-- `instance`s, hence reducible, so they introduce no transparency seam).
noncomputable local instance instFintypeOfFiniteLeafAssembly {α : Type*} [Finite α] :
    Fintype α := Fintype.ofFinite α

omit [DecidableEq G] [DecidableEq ↥K] in
/-- **`g_{-(n+1)} = (barCmpLift K).f (Int.negSucc n)`, retyped as an `op`-morphism** from the
restricted `G`-object `(resFunctor K.subtype).op.obj (op (cs_G.X (-(n+1))))` (the codomain
presentation of the coind Hom-duality component `(resCoindYonedaIso C).inv.app _`) to
`op (cs_K.X (-(n+1)))`.  Definitional retyping (`completeStandardResolutionRestricted.X` is
`res (cs_G.X _)`); it makes the composite in `crossConnectCochainMap_f_negSucc` syntactically
well-typed so that `rw` can operate on it. -/
noncomputable def barCmpLiftNegOp (n : ℕ) :
    (Rep.resFunctor K.subtype).op.obj (op ((completeStandardComplex k G).X (Int.negSucc n))) ⟶
      op ((completeStandardResolution k ↥K).complex.X (Int.negSucc n)) :=
  ((barCmpLift K).f (Int.negSucc n)).op

omit [DecidableEq G] [DecidableEq ↥K] in
/-- **Read-off of the packaged bridge in negative degrees.**  The degree-`-(n+1)` component of
`crossConnectCochainMap A K` is the coind Hom-duality component `(resCoindYonedaIso C).inv` at
`cs_G.X (-(n+1))` followed by precomposition with the comparison component `g_{-(n+1)}`.
Definitional: the reshape isos `csHomComplexIso` are `Iso.refl` in negative degrees, and
`crossResolutionBridge = resCompletionRcyInvG ≫ Hom(completeStdComparisonOpMapRev, C)`
is degreewise `rcy.app _ ≫ Hom(g.f _, C)`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — negative-degree bridge component
lemma crossConnectCochainMap_f_negSucc (n : ℕ) :
    (crossConnectCochainMap A K).f (Int.negSucc n)
      = (resCoindYonedaIso (Rep.res K.subtype A)).inv.app
          (op ((completeStandardComplex k G).X (Int.negSucc n)))
        ≫ ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).map (barCmpLiftNegOp K n) := by
  simp only [crossConnectCochainMap, HomologicalComplex.comp_f, csHomComplexIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f, HomologicalComplex.Hom.isoOfComponents_inv_f,
    Iso.refl_hom, Iso.refl_inv]
  rfl

-- Length (PORT_STANDARD.md §3 rule 7, ~67 lines): necessary — the leaf crosses four
-- presentations (Tate dual Hom, free tensor-Hom duality, ind/tensor chains, coind Yoneda) and
-- each crossing is one rewrite; the reusable content was already extracted into
-- `FreeTensorHomDualityNaturality`, `DualHomChainsFreeDuality`, `CoindHomTensorIndDuality` and
-- `ResBarComparisonTranspose` (this file is the assembly of those four lemmas).  Strategy is not
-- circular: every lemma used is proved upstream of this module, and the consumer
-- (`CompleteStandardHomIntertwiner`) is downstream.
set_option maxHeartbeats 800000 in
-- `maxHeartbeats 800000`: the leaf composes ~15 closed-form factors across the definitional seams
-- described in the module docstring (each `erw`/`rfl` seam crossing is a genuine defeq cost, not a
-- loop); the `backward.*` options match the residual theorem that consumes it.
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
/-- **The degree-`n` coind Hom-duality leaf.**  The negative-degree component of the coind
Hom-duality bridge, read through the Tate duality `dualHomChainsXIso C n`, equals the
ind/tensor-coinvariants Shapiro transport through `dualHomChainsXIso (Coind C) n`, the chains map
of `indCoindIso⁻¹`, `coinvariantsTensorIndHom` and the transposed comparison
`resBarToBarComponent K n`.  This is exactly the degree-`n` obligation left by
`HomologicalComplex.hom_ext` in the intertwiner residual
(`completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda_residual`). -/
-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:restr-complete (Lemma 1.19)
theorem coindHomDualityLeaf (n : ℕ) :
    (crossConnectCochainMap A K).f (Int.negSucc n)
        ≫ (dualHomChainsXIso (Rep.res K.subtype A) n).hom
      = (((((dualHomChainsXIso (coind K.subtype (Rep.res K.subtype A)) n).hom ≫
              (groupHomology.chainsMap (MonoidHom.id G)
                (Rep.res K.subtype A).indCoindIso.inv).f n) ≫
            ((Rep.ind K.subtype (Rep.res K.subtype A)).coinvariantsTensorFreeLEquiv
              (Fin n → G)).toModuleIso.inv) ≫
          coinvariantsTensorIndHom K.subtype (Rep.res K.subtype A)
            ((barResolution k G).complex.X n)) ≫
        ((coinvariantsTensor k ↥K).obj (Rep.res K.subtype A)).map (resBarToBarComponent K n)) ≫
      ((Rep.res K.subtype A).coinvariantsTensorFreeLEquiv (Fin n → ↥K)).toModuleIso.hom := by
  -- (1) open the closed-form factors: the chains map of `indCoindIso⁻¹` is `mapRange`, the
  -- transposed comparison is `resFreeIso ≫ freeDualTranspose (resBarDualComparison)`, and both
  -- Tate dualities go through the finite free tensor–Hom duality.
  have hcm : (groupHomology.chainsMap (MonoidHom.id G)
        (Rep.res K.subtype A).indCoindIso.inv).f n
      = ModuleCat.ofHom (Finsupp.mapRange.linearMap
          (Rep.res K.subtype A).indCoindIso.inv.hom.toLinearMap) :=
    ModuleCat.hom_ext (groupHomology.chainsMap_id_f_hom_eq_mapRange n _)
  rw [resBarToBarComponent]
  -- `erw`: the composite inside `resBarToBarComponent` is typed through `P.complex.X n`
  erw [Functor.map_comp ((coinvariantsTensor k ↥K).obj (Rep.res K.subtype A))]
  rw [hcm, dualHomChainsXIso_hom_eq_freeTensorHomDuality,
    dualHomChainsXIso_hom_eq_freeTensorHomDuality]
  -- (2) cancel the shared trailing `coinvariantsTensorFreeLEquiv`, move the `K`-side duality to
  -- the right, and push `freeDualTranspose` through the duality: `(freeDualTranspose h)^∨ = h`.
  simp only [← Category.assoc]
  refine (cancel_mono _).mpr ?_
  refine (Iso.comp_inv_eq _).mpr ?_
  simp only [Category.assoc]
  rw [crossConnectCochainMap_f_negSucc]
  rw [← freeTensorHomDuality_naturality (Rep.res K.subtype A)
    (freeDualTranspose (resBarDualComparison K n)), kLinearDualFunctor_map_freeDualTranspose]
  simp only [resBarDualComparison, op_comp, Functor.map_comp, Category.assoc]
  -- (3) the eight-factor ind/tensor chain on `free_G (Fin n → G)` is the coind Hom-duality
  -- component there (`coindHomDuality_eq_tensorIndTransport`); `erw` crosses the
  -- `(barResolution k G).complex.X n` / `free k G (Fin n → G)` seam.
  have h3 := coindHomDuality_eq_tensorIndTransport K (Rep.res K.subtype A) (Fin n → G)
  rw [tensorIndTransport] at h3
  erw [← reassoc_of% h3]
  -- (4) naturality of `resCoindYonedaIso` in the `G`-module moves the component to
  -- `(std_G n)^∨`; the two bar/standard conjugations then cancel.
  rw [NatTrans.naturality_assoc, Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op,
    Rep.res_kLinearDualFunctor_map]
  have hid : (kLinearDualFunctor k ↥K).map
        ((Rep.resFunctor K.subtype).map ((barComplex.isoStandardComplex k G).hom.f n)).op
      ≫ (kLinearDualFunctor k ↥K).map
        ((Rep.resFunctor K.subtype).map ((barComplex.isoStandardComplex k G).inv.f n)).op
      = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← HomologicalComplex.comp_f,
      Iso.inv_hom_id, HomologicalComplex.id_f, CategoryTheory.Functor.map_id, op_id,
      CategoryTheory.Functor.map_id]
  slice_rhs 2 3 =>
    rw [← Functor.map_comp, ← op_comp, hid, op_id]
    erw [CategoryTheory.Functor.map_id]
  simp only [Category.assoc]
  -- both sides are now `rcy.app _ ≫ Hom(g_{-(n+1)}, C) ≫ Hom((isoStandardComplex⁻¹)^∨, C)` up to
  -- the definitional retypings `barCmpLiftNegOp`/`barCmpLiftNeg` and
  -- `cs_G.X (-(n+1)) = (std_G n)^∨`
  rfl

end CFT.Foundations

-- Port note (task port-foundations-p15-payload, PORT_STANDARD.md §3 rules 2-3): transparency
-- tags for the transparent wrapper definitions above (functor/iso composites, `ConnectData`
-- and structure literals).  They are written as a separate `attribute` command so that the
-- declaration signatures stay byte-identical to `port-source` (rule 5, `sigdiff`).
attribute [implicit_reducible] CFT.Foundations.barCmpLiftNegOp
