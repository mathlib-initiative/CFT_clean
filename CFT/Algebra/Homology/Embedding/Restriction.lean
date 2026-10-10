/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# For Mathlib: a morphism of restricted complexes preserves cocycles of the ambient complex

Staged for a Mathlib PR (not yet opened).  Target:
`Mathlib/Algebra/Homology/Embedding/Restriction.lean`, after `restriction_d_eq`.

For an embedding `e : c.Embedding c'` and complexes `K L : HomologicalComplex (ModuleCat R) c'`,
a morphism `φ : K.restriction e ⟶ L.restriction e` only lives on the image of `e`.  Read in
the ambient degrees `i' = e.f i`, `j' = e.f j` (via `restrictionXIso`), its degree-`i`
component still carries `K.d i' j'`-cocycles to `L.d i' j'`-cocycles whenever `c.Rel i j`
(`restrictionXIso_map_mem_ker`).  In CFT this is the cocycle step of every term-level lift
of a transition map that is a chain map on the negative (`embeddingUpIntLE (-1)`) part of a
Tate complex only.

**Delete this file when the bump containing the PR lands.**
-/

@[expose] public section

universe v u

open CategoryTheory

namespace HomologicalComplex

variable {R : Type u} [Ring R] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c') [e.IsRelIff]

/-- A morphism of restricted complexes, transported to the ambient degree `i' = e.f i` along
`restrictionXIso`, carries `K.d i' j'`-cocycles to `L.d i' j'`-cocycles (`j' = e.f j`). -/
lemma restrictionXIso_map_mem_ker {K L : HomologicalComplex (ModuleCat.{v} R) c'}
    (φ : K.restriction e ⟶ L.restriction e) {i j : ι} {i' j' : ι'}
    (hi : e.f i = i') (hj : e.f j = j') {x : K.X i'} (hx : (K.d i' j').hom x = 0) :
    (L.d i' j').hom ((L.restrictionXIso e hi).hom.hom
      ((φ.f i).hom ((K.restrictionXIso e hi).inv.hom x))) = 0 := by
  have hcomm := φ.comm i j
  rw [K.restriction_d_eq e hi hj, L.restriction_d_eq e hi hj] at hcomm
  have happ := congrArg (fun f => (L.restrictionXIso e hj).hom.hom
    (f.hom ((K.restrictionXIso e hi).inv.hom x))) hcomm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [← ModuleCat.comp_apply (K.restrictionXIso e hi).inv (K.restrictionXIso e hi).hom,
    Iso.inv_hom_id, ModuleCat.id_apply, hx, map_zero, map_zero, map_zero,
    ← ModuleCat.comp_apply (L.restrictionXIso e hj).inv (L.restrictionXIso e hj).hom,
    Iso.inv_hom_id, ModuleCat.id_apply] at happ
  exact happ

end HomologicalComplex
