/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnLayerIso

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedNormCycleLiftSurj

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNormsSurj

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RestrictedDeflation


/-!
# Part 9: transporting the whole-group-`\UN` König endpoint onto the SES `X₁` term

The generic norm-cycle lift `normCycle_lift_of_normSurjWithin`
(`RestrictedNormCycleLiftSurj.lean`) consumes a `NormSurjOnInvariantsWithin X₁ P`
endpoint where, in the abstract-flexibility engine,
`X₁ = (unSurjColumn A A'' j W).X₁ = unResidualRep A A'' j W` — the residual
`A'(W) = ker(N_W(j)) ⊆ \UN_W(A)` term of the surjectivity SES.

The whole-group-`\UN` König endpoint (`normSurjOnInvariantsWithin_unResidualSub_general`,
`cf:universal-norms-lc`) is supplied over the residual layer `(A')^W` of the source
object `A'` itself.  This module bridges the two in two steps:

1. `normSurjOnInvariantsWithin_unResidualRepFaithful` — the König endpoint restricts
   from `(A')^W` onto the residual *subrepresentation* `unResidualRepFaithful`
   (`= A'(W) ⊆ (A')^W`).  The König preimage `w ∈ \UN_W(A')` automatically lands in
   the residual submodule: its image `i(w)` is a `W`-universal norm of `A`
   (`fhom_mem_layerUniversalNorms`) killed by `N_W(j)` (because `i ≫ j = 0`), i.e.
   `i(w) ∈ unResidualFixed`, so `w ∈ unResidualSub`.  No lossy adjustment is needed.

2. `normSurjOnInvariantsWithin_unResidualRep_general` — transport that endpoint
   across the layer iso `unSurjColumnResidualLayerRepIso` (via the general
   `normSurjOnInvariantsWithin_of_repIso`) onto the SES term
   `X₁ = unResidualRep A A'' j W`, with the auxiliary locus pulled back through the
   iso inverse.

## Reuse

`unSurjColumnResidualLayerRepIso`, `unResidualRepFaithful`, `unResidualSub`,
`unResidualSub_le_comap` (`UNSurjectivityColumnLayerIso.lean`);
`NormSurjOnInvariantsWithin`, `normSurjOnInvariantsWithin_of_repIso`
(`RestrictedNormCycleLiftSurj.lean`); `exists_layerUniversalNorms_preimage`
(`LayerUniversalNormsSurj.lean`); `norm_subrepresentation_coe`
(`RestrictedDeflation.lean`); `unResidualFixed`, `mem_unResidualFixed`,
`fhom_mem_layerUniversalNorms`, `fixedRepMap_val`, `unResidualRep`, `unSurjColumn`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **The whole-group-`\UN` König endpoint over the residual subrepresentation
`A'(W) ⊆ (A')^W`** (`cf:universal-norms-lc`).  On the finite `G/W`-module
`unResidualRepFaithful A' A A'' i j W = A'(W)`, every `G/W`-invariant `z` whose
underlying `A'`-value is a *whole-group* universal norm `↑z ∈ N_G(A')` is a
finite-layer norm value `N_{G/W}(w) = z` for some `w` already in the residual
subrepresentation.

The König supply `exists_layerUniversalNorms_preimage` produces a preimage
`w ∈ \UN_W(A')`; that `w` automatically lies in the residual submodule
`unResidualSub`, because `i(w) ∈ \UN_W(A)` (`fhom_mem_layerUniversalNorms`) is
killed by `N_W(j)` (as `i ≫ j = 0`), i.e. `i(w) ∈ unResidualFixed`.  So the
endpoint restricts to the subrepresentation with no lossy correction. -/
-- blueprint.tex cf:universal-norms-lc
--   (whole-group König endpoint restricted to the residual subrepresentation A'(W))
theorem normSurjOnInvariantsWithin_unResidualRepFaithful
    (A' A A'' : Rep.{u} k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hlcA' : IsLevelCompact A')
    (W : OpenNormalSubgroup G) :
    NormSurjOnInvariantsWithin (unResidualRepFaithful A' A A'' i j W)
      (fun v => ((v.val : Rep.quotientToInvariants A' W.toSubgroup) : A') ∈ universalNorms A') := by
  intro z _ hzUN
  obtain ⟨w, hwUN, hwval⟩ := exists_layerUniversalNorms_preimage hlcA' W hzUN
  -- The König preimage `w` already lies in the residual submodule `unResidualSub`.
  have h0 : j.hom (i.hom (w : A')) = 0 := by
    have := congrArg (fun t : A' ⟶ A'' => t.hom (w : A')) hij
    simpa using this
  have hfix : (fixedRepMap A' A i W.toSubgroup).hom w ∈ unResidualFixed A A'' j W := by
    rw [mem_unResidualFixed]
    refine ⟨fhom_mem_layerUniversalNorms A' A i W hwUN, ?_⟩
    rw [fixedRepMap_val]
    exact h0
  have hmem : w ∈ unResidualSub A' A A'' i j W :=
    show w ∈ (unResidualFixed A A'' j W).comap
        (fixedRepMap A' A i W.toSubgroup).hom.toLinearMap from
      Submodule.mem_comap.mpr hfix
  refine ⟨⟨w, hmem⟩, ?_⟩
  -- The subrepresentation norm is the ambient `(A')^W`-norm, which by König equals `z`.
  apply Subtype.ext
  rw [norm_subrepresentation_coe (Rep.quotientToInvariants A' W.toSubgroup)
    (unResidualSub A' A A'' i j W) (unResidualSub_le_comap A' A A'' i j W) ⟨w, hmem⟩]
  apply Subtype.ext
  exact hwval

/-- **The whole-group-`\UN` König endpoint transported onto the SES `X₁` term**
(`cf:universal-norms-lc`).  Carries the residual-subrepresentation endpoint
`normSurjOnInvariantsWithin_unResidualRepFaithful` across the layer iso
`unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono W`
(`unResidualRepFaithful ≅ (unSurjColumn A A'' j W).X₁`) onto the SES term
`X₁ = unResidualRep A A'' j W`, the object the generic norm-cycle lift
`normCycle_lift_of_normSurjWithin` consumes.

The auxiliary locus on `X₁` is the pullback of the whole-group-`\UN` locus
`↑z ∈ N_G(A')` through the iso inverse: `Q z ↔ ` "the `A'`-preimage of the residual
element `z`, extracted via `e.inv`, is a whole-group universal norm of `A'`".  The
transport is the general `normSurjOnInvariantsWithin_of_repIso`. -/
-- blueprint.tex cf:universal-norms-lc
--   (whole-group König endpoint on X₁ = unResidualRep, via the layer iso)
theorem normSurjOnInvariantsWithin_unResidualRep_general
    (A' A A'' : Rep.{u} k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hlcA' : IsLevelCompact A')
    (W : OpenNormalSubgroup G) :
    NormSurjOnInvariantsWithin (unResidualRep A A'' j W)
      (fun z => (((((unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono W).inv.hom
          z).val : Rep.quotientToInvariants A' W.toSubgroup)) : A') ∈ universalNorms A') :=
  normSurjOnInvariantsWithin_of_repIso
    (unSurjColumnResidualLayerRepIso A' A A'' i j hij hexact hmono W)
    (fun _ hn => hn)
    (normSurjOnInvariantsWithin_unResidualRepFaithful A' A A'' i j hij hlcA' W)

end ClassFieldTheory
