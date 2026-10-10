/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.CodomainDualBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyDualityFunctor


/-!
# The contravariant `ℚ/ℤ`-dual sends exact `A`-side Tate rows to exact rows

This module supplies the **analytic content** of the Pontryagin-dual target row
of the `dual-4-4` five-lemma ladder (`dual:abstract`(i) Step 2, blueprint.tex
~8455-8469): exactness is preserved (contravariantly) by the `ℚ/ℤ`-dual functor
on the discrete-torsion `A`-side Tate groups.

Two ingredients:

1. `ContinuousCohomology.characterModule_dual_exact` — the abstract fact that
   the `ℚ/ℤ`-character functor `Hom(-, ℚ/ℤ)` (Mathlib's `CharacterModule.dual`)
   turns a `Function.Exact` of `ℤ`-modules into a `Function.Exact` of character
   modules (exactness of the contravariant `Hom(-, ℚ/ℤ)`, using that `ℚ/ℤ` is
   injective).  This is already proved in
   `CFT/ProfiniteCohomology/HomologyDualityFunctor.lean`; we **reuse** it here
   rather than re-proving it (single source of truth).

2. `tateDual` / `tateDual_exact` — the contravariant dual **action** on maps of
   the discrete `A`-side Tate incarnations `TateDisc M j` landing in the
   topological dual `TateDisc M j →ₜ+ QModZd`, and the exactness-preservation
   lemma for it.  Since `TateDisc M j` is discrete and `QModZd` is discrete, the
   topological dual coincides with the algebraic character module through the
   codomain bridge `ctsHomCharacterEquiv` (`CodomainDualBridge.lean`); we
   transport `characterModule_dual_exact` across that `AddEquiv` with
   `Function.Exact.iff_of_ladder_addEquiv`.

## Reuse

* `CharacterModule.dual` (`Mathlib/Algebra/Module/CharacterModule.lean`).
* `ContinuousCohomology.characterModule_dual_exact`
  (`CFT/ProfiniteCohomology/HomologyDualityFunctor.lean`) — the abstract
  contravariant exactness of `Hom(-, ℚ/ℤ)`, reused not re-proved.
* `TateDisc`, `QModZd`, `→ₜ+`, `ctsHomCharacterEquiv`
  (`CFT/Duality/{TopologicalDual,CodomainDualBridge}.lean`).  We do **not**
  reintroduce a local dual notion.
-/

@[expose] public section

open Function
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

-- The abstract fact that `Hom(-, ℚ/ℤ)` (`CharacterModule.dual`) turns a
-- `Function.Exact` of `ℤ`-modules into a `Function.Exact` of character modules is
-- already proved once as `ContinuousCohomology.characterModule_dual_exact`
-- (CFT/ProfiniteCohomology/HomologyDualityFunctor.lean).  It is in scope via the
-- `open ContinuousCohomology` above and consumed directly in `tateDual_exact`
-- below; we do **not** re-prove it here (single source of truth).

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The contravariant `ℚ/ℤ`-dual action on maps** (`dual:abstract`(i) Step 2).
For an additive map `f : TateDisc M j →+ TateDisc M' j` of discrete `A`-side Tate
incarnations, precomposition sends a continuous `ℚ/ℤ`-character of the target to
one of the source: `χ ↦ χ ∘ f`.  Continuity of the composite is automatic
(`TateDisc M j` is discrete), and the action is additive in `χ`. -/
-- blueprint.tex dual:abstract (i) Step 2 (contravariant ℚ/ℤ-dual on the A-side Tate maps)
noncomputable def tateDual {M M' : Rep ℤ G} {j j' : ℤ}
    (f : TateDisc M j →+ TateDisc M' j') :
    (TateDisc M' j' →ₜ+ QModZd) →+ (TateDisc M j →ₜ+ QModZd) where
  toFun χ := χ.comp ⟨f, continuous_of_discreteTopology⟩
  map_zero' := by
    apply ContinuousAddMonoidHom.ext; intro x; rfl
  map_add' χ ψ := by
    apply ContinuousAddMonoidHom.ext; intro x; rfl

omit [TotallyDisconnectedSpace G] in
@[simp] theorem tateDual_apply {M M' : Rep ℤ G} {j j' : ℤ}
    (f : TateDisc M j →+ TateDisc M' j') (χ : TateDisc M' j' →ₜ+ QModZd)
    (x : TateDisc M j) :
    tateDual f χ x = χ (f x) := rfl

omit [TotallyDisconnectedSpace G] in
/-- **Contravariant exactness preservation for the topological `ℚ/ℤ`-dual**
(`dual:abstract`(i) Step 2, blueprint.tex ~8455-8469).  If `f`, `g` are an exact
pair of the discrete `A`-side Tate incarnations, then their topological
`ℚ/ℤ`-duals `tateDual g`, `tateDual f` are an exact pair (in reverse order).  The
proof transports `characterModule_dual_exact` across the codomain bridge
`ctsHomCharacterEquiv`, which identifies the topological dual `- →ₜ+ QModZd` of
the discrete `A`-side group with its algebraic character module. -/
-- blueprint.tex dual:abstract (i) Step 2 (dual of the exact A-side Tate row is exact)
theorem tateDual_exact {M M' M'' : Rep ℤ G} {j j' j'' : ℤ}
    (f : TateDisc M j →+ TateDisc M' j') (g : TateDisc M' j' →+ TateDisc M'' j'')
    (h : Function.Exact f g) :
    Function.Exact (tateDual g) (tateDual f) := by
  -- the character-module dual of the same maps is exact
  have hCM : Function.Exact
      (CharacterModule.dual g.toIntLinearMap) (CharacterModule.dual f.toIntLinearMap) :=
    ContinuousCohomology.characterModule_dual_exact
      (f := f.toIntLinearMap) (g := g.toIntLinearMap)
      (by rw [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_toIntLinearMap]; exact h)
  -- naturality squares: `tateDual _` conjugates to `CharacterModule.dual _`
  -- via the codomain bridge `ctsHomCharacterEquiv⁻¹`
  have comm₁₂ : (tateDual g).comp (ctsHomCharacterEquiv M'' j'').symm.toAddMonoidHom
      = (ctsHomCharacterEquiv M' j').symm.toAddMonoidHom.comp
          (CharacterModule.dual g.toIntLinearMap).toAddMonoidHom := by
    ext c x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.coe_toAddMonoidHom, tateDual_apply, ctsHomCharacterEquiv_symm_apply,
      ctsHomCharacterEquiv_symm_apply, LinearMap.toAddMonoidHom_coe, TateDisc.equiv_apply,
      TateDisc.equiv_apply, CharacterModule.dual_apply]
    rfl
  have comm₂₃ : (tateDual f).comp (ctsHomCharacterEquiv M' j').symm.toAddMonoidHom
      = (ctsHomCharacterEquiv M j).symm.toAddMonoidHom.comp
          (CharacterModule.dual f.toIntLinearMap).toAddMonoidHom := by
    ext c x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.coe_toAddMonoidHom, tateDual_apply, ctsHomCharacterEquiv_symm_apply,
      ctsHomCharacterEquiv_symm_apply, LinearMap.toAddMonoidHom_coe, TateDisc.equiv_apply,
      TateDisc.equiv_apply, CharacterModule.dual_apply]
    rfl
  exact (Function.Exact.iff_of_ladder_addEquiv
    (ctsHomCharacterEquiv M'' j'').symm (ctsHomCharacterEquiv M' j').symm
    (ctsHomCharacterEquiv M j).symm comm₁₂ comm₂₃).mpr
    (by simpa only [LinearMap.toAddMonoidHom_coe] using hCM)

end TateCohomology
