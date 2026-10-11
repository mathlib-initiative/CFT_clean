/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardHomCrossConnectData

public import CFT.RepresentationTheory.Homological.TateCohomology.CoindHomTensorIndDuality

public import CFT.RepresentationTheory.Homological.TateCohomology.DualHomChainsFreeDuality

public import CFT.RepresentationTheory.Homological.TateCohomology.ResBarComparisonTranspose

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroNaturalityCoreComplete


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
runs with `backward.isDefEq.respectTransparency false` (as the residual theorem itself does).  The
two seams the source crossed with default-transparency rewrites are now crossed by plain `rw`
with lemmas stated at the goal's own spelling:
`coindHomDuality_eq_tensorIndTransport_barResolution` (the coind Hom-duality
component with its `coinvariantsTensorIndHom` factor at `(barResolution k G).complex.X n`) and the
`linearYoneda`-level cancellation `hid'` (whose identity lands at the object spelling the goal
already uses, so no `Functor.map_id` has to cross `res (X^∨)` vs `(res X)^∨`).  Hand-typed
morphisms mentioning `Rep k ↥K` can pick a different `Monoid ↥K` instance path than the goal's;
every cancellation is therefore done with `_` (unified from the goal) rather than with a retyped
term.

This is the last step of `p15-degree-one-anchor-1-4-1-4-1` (see that task's notes S24–S26).
-/

@[expose] public section

open CategoryTheory Opposite Rep

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
variable (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

-- The complete standard complexes and the coinduced/induced comparison need `Fintype`; as
-- everywhere in this stack, the canonical `Fintype.ofFinite` instance is used (proof-irrelevance
-- defeq).  PORT_STANDARD.md rule 1 forbids the source's file-level
-- `attribute [local instance] Fintype.ofFinite`, so the one instance it supplied here
-- (`Fintype G`) is declared directly, with the same value.
noncomputable local instance : Fintype G := Fintype.ofFinite _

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
        ≫ ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).map (barCmpLiftNegOp K n) :=
  rfl

open scoped Classical in
/-- **`coindHomDuality_eq_tensorIndTransport` at the bar-resolution spelling.**  The coind
Hom-duality component on `(free_G (Fin n → G))^∨` is the eight-factor ind/tensor transport
`tensorIndTransport K C (Fin n → G)`, unfolded, with its `coinvariantsTensorIndHom` factor written
at `(barResolution k G).complex.X n` — the spelling of that object in the degree-`n` leaf
`coindHomDualityLeaf` (the two spellings agree only by unfolding Mathlib's `Rep.barResolution`), so
that the leaf can rewrite with it by plain `rw`. -/
theorem coindHomDuality_eq_tensorIndTransport_barResolution (C : Rep.{u} k ↥K) (n : ℕ) :
    (resCoindYonedaIso C).inv.app
        (op ((kLinearDualFunctor k G).obj (op (Rep.free k G (Fin n → G)))))
      = (freeTensorHomDualityIso (Rep.coind K.subtype C) (Fin n → G)).inv
        ≫ ((Rep.coind K.subtype C).coinvariantsTensorFreeLEquiv (Fin n → G)).toModuleIso.hom
        ≫ ModuleCat.ofHom (Finsupp.mapRange.linearMap C.indCoindIso.inv.hom.toLinearMap)
        ≫ ((Rep.ind K.subtype C).coinvariantsTensorFreeLEquiv (Fin n → G)).toModuleIso.inv
        ≫ Rep.coinvariantsTensorIndHom K.subtype C ((barResolution k G).complex.X n)
        ≫ ((coinvariantsTensor k ↥K).obj C).map
            (resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) (Fin n → G)).hom
        ≫ (freeTensorHomDualityIso C ((Fin n → G) × Quotient (QuotientGroup.rightRel K))).hom
        ≫ ((linearYoneda k (Rep k ↥K)).obj C).map
            ((kLinearDualFunctor k ↥K).map
              (resFreeIso k K Quotient.out (fun q => Quotient.out_eq q)
                (Fin n → G)).inv.op).op := by
  rw [coindHomDuality_eq_tensorIndTransport, tensorIndTransport]
  rfl

-- PORT: the source's `set_option maxHeartbeats 800000 in` and
-- `set_option backward.defeqAttrib.useBackward true in` are both dropped — the proof elaborates
-- within the default heartbeat budget without them (verified by rebuilding this module).  The
-- remaining `backward.isDefEq.respectTransparency false` IS load-bearing: without it the
-- `rw [Functor.map_comp …]` right after `rw [resBarToBarComponent]` fails ("Did not find an
-- occurrence of the pattern"), because `map`'s implicit object is
-- `(mapProjectiveResolution (barResolution k G)).complex.X n` while the composite inside is typed
-- at `res (free k G (Fin n → G))`; the closing `rfl` also unfolds `barCmpLift`.  Annotated as
-- `TateCohomology.CoindHomDualityLeafAssembly::
--   backward.isDefEq.respectTransparency=false::coindHomDualityLeaf`.
--
-- Long proof (52 lines), the three questions.  (a) Is the length necessary?  Yes: the identity is
-- an equality of two ~15-factor closed-form composites and the proof is one linear pass — open
-- the closed forms (1), cancel the shared outer factors (2), replace the eight-factor ind/tensor
-- chain by the packaged coind Hom-duality component (3), move that component along naturality and
-- cancel the bar/standard conjugation (4).  There is no repetition to compress.  (b) A general
-- lemma to extract, or a construction to fix?  Every reusable step is already a named lemma of an
-- earlier module (`dualHomChainsXIso_hom_eq_freeTensorHomDuality`,
-- `freeTensorHomDuality_naturality`, `kLinearDualFunctor_map_freeDualTranspose`,
-- `coindHomDuality_eq_tensorIndTransport`); what is
-- left here is the assembly itself, which is the leaf's content.  The one piece that was extracted
-- during the port is the bridge read-off `crossConnectCochainMap_f_negSucc` above, now a plain
-- `rfl` API lemma.  (c) Suboptimal or circular strategy?  Not circular (all four inputs are proved
-- upstream of this module, none from this leaf); the strategy is the cheapest available — the
-- alternative, rewriting on the packaged `crossConnectMap`, would re-derive `crossConnectFK`.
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
  -- PORT: the source used a default-transparency rewrite here; plain `rw` succeeds under
  -- the scoped `backward.isDefEq.respectTransparency false`.
  rw [Functor.map_comp ((coinvariantsTensor k ↥K).obj (Rep.res K.subtype A))]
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
  -- component there.  The goal writes the `coinvariantsTensorIndHom` factor at
  -- `(barResolution k G).complex.X n`, so the lemma is used in the form stated at that spelling
  -- (`coindHomDuality_eq_tensorIndTransport_barResolution`); with the `free k G (Fin n → G)`
  -- form plain `rw` finds no occurrence (the source crossed it with a default-transparency
  -- rewrite).
  rw [← reassoc_of% coindHomDuality_eq_tensorIndTransport_barResolution K (Rep.res K.subtype A) n]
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
  have hid' : ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).map
        ((kLinearDualFunctor k ↥K).map
          ((Rep.resFunctor K.subtype).map ((barComplex.isoStandardComplex k G).inv.f n)).op).op
      ≫ ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A)).map
        ((kLinearDualFunctor k ↥K).map
          ((Rep.resFunctor K.subtype).map ((barComplex.isoStandardComplex k G).hom.f n)).op).op
      = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, hid, op_id, CategoryTheory.Functor.map_id]
  -- `hid'` is `hid` pushed through `Hom(-, C)`: its identity is elaborated at the object
  -- spelling of its own left side, so the plain `rw` below needs no `Functor.map_id` at the
  -- `res (X^∨)` spelling (the source's `slice_rhs` + default-transparency `Functor.map_id`).
  rw [reassoc_of% hid']
  -- both sides are now `rcy.app _ ≫ Hom(g_{-(n+1)}, C) ≫ Hom((isoStandardComplex⁻¹)^∨, C)` up to
  -- the definitional retypings `barCmpLiftNegOp`/`barCmpLiftNeg` and
  -- `cs_G.X (-(n+1)) = (std_G n)^∨`
  rfl

end TateCohomology
