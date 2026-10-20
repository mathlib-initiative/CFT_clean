/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.TateNegModel


/-!
# Foundations: negative-degree complete-resolution homology object

blueprint.tex `foundations:tate-def` (Def. 1.11).

This module names the **negative-degree homology object** of the contravariant
`H`-Hom complex over the negative (dual) half of the complete standard
resolution, and supplies its degreewise chain-level anchor onto Mathlib's Tate
complex.  It is the negative-degree analogue of the positive-degree bridge
`inhomogeneousCochainsStandardHomIso`; it is the concrete chain-level input
consumed by the abstract homology iso (point 2, `profinite-cup-1-1-1-1-1-1-1-3-1-2`).

The relevant complex is `TateCohomology.dualStandardComplexHomComplex A`
(built in `CompleteResolutionTateBridge.lean`): the contravariant Hom complex
`Hom_H(X_{-•}, A)` on the negative half `dualStandardComplex k H`, valued in
`ChainComplex (ModuleCat k) ℕ`, whose degree-`n` term is
`Hom_H((dualStandardComplex k H).X n, A) = Hom_H(Hom_k(X_n, k), A)`.

## Main definitions

* `TateCohomology.completeNegHomology A n` — the degree-`n` homology of
  `dualStandardComplexHomComplex A`, i.e. the completeStandardComplex-based
  negative homology in Tate degree `Int.negSucc n = -1-n`.
* `TateCohomology.completeNegXIso A n` — the degreewise identification of its
  underlying term `(dualStandardComplexHomComplex A).X n` with
  `(tateComplex A).X (Int.negSucc n) = (inhomogeneousChains A).X n`
  (Mathlib `tateComplex.evalNeg` / `tateComplex_d_neg`), the concrete chain-level
  anchor for the point-2 homology iso.
-/

@[expose] public section

open CategoryTheory

namespace TateCohomology

universe u

variable {k H : Type u} [CommRing k] [Group H] [Finite H] [DecidableEq H]

/-- **completeStandardComplex-based negative homology.**  The degree-`n` homology
of the contravariant `H`-Hom complex `Hom_H(X_{-•}, A)` over the negative (dual)
half of the complete standard resolution, i.e. the homology sitting in Tate
degree `Int.negSucc n = -1-n`.

The complex `dualStandardComplexHomComplex A` (from `CompleteResolutionTateBridge`)
is `Hom_H(-, A)` applied to `dualStandardComplex k H`; its degree-`n` object is
`Hom_H((dualStandardComplex k H).X n, A)`.  This is the negative-degree analogue
of the positive bridge's `inhomogeneousCochainsStandardHomIso` homology, and the
chain-level source object identified with `(tateComplex A).homology (Int.negSucc n)`
in point 2 (`profinite-cup-1-1-1-1-1-1-1-3-1-2`).
-- blueprint.tex foundations:tate-def (Def. 1.11) — negative homology object -/
noncomputable def completeNegHomology (A : Rep k H) (n : ℕ) : ModuleCat k :=
  (dualStandardComplexHomComplex A).homology n

omit [DecidableEq H] in
attribute [local instance] Fintype.ofFinite in
/-- The Tate complex in strictly-negative degree `Int.negSucc n` is *definitionally*
the `n`-th inhomogeneous chains object (Mathlib `tateComplex.evalNeg`). -/
lemma tateComplex_X_negSucc (A : Rep k H) (n : ℕ) :
    (tateComplex A).X (Int.negSucc n) = (groupHomology.inhomogeneousChains A).X n := rfl

attribute [local instance] Fintype.ofFinite in
/-- **Chain-level anchor of the negative homology object.**  The degree-`n` term of
the negative Hom complex `dualStandardComplexHomComplex A` (=
`Hom_H(Hom_k(X_n, k), A)`) is identified with the underlying term of Mathlib's
Tate complex in degree `Int.negSucc n`:

  `(dualStandardComplexHomComplex A).X n ≅ (tateComplex A).X (Int.negSucc n)`,

recalling `(tateComplex A).X (Int.negSucc n) = (inhomogeneousChains A).X n`
(`tateComplex_X_negSucc`).  This is the degreewise Tate duality iso
`dualHomChainsXIso A n` retyped across those defeqs; it is the negative-degree
analogue of the positive-degree chain anchor `inhomogeneousCochainsStandardHomIso`
and the concrete input consumed by the point-2 homology iso.
-- blueprint.tex foundations:tate-def (Def. 1.11) — negative chain anchor -/
noncomputable def completeNegXIso (A : Rep k H) (n : ℕ) :
    (dualStandardComplexHomComplex A).X n ≅ (tateComplex A).X (Int.negSucc n) :=
  dualHomChainsXIso A n

attribute [local instance] Fintype.ofFinite in
/-- The underlying term of `completeNegXIso` is exactly the degreewise Tate duality
iso `dualHomChainsXIso A n` (source `Hom_H(Hom_k(X_n,k), A)`, target
`(inhomogeneousChains A).X n = (tateComplex A).X (Int.negSucc n)`). -/
lemma completeNegXIso_eq (A : Rep k H) (n : ℕ) :
    completeNegXIso A n = dualHomChainsXIso A n := rfl

attribute [local instance] Fintype.ofFinite in
/-- **Resolution-independence homology iso (negative degrees).**  For `n ≥ 1`,
the completeStandardComplex-based negative homology `completeNegHomology A n`
(the degree-`n` homology of the contravariant Hom complex `Hom_H(X_{-•}, A)` over
the dual half) is isomorphic to Mathlib's Tate-complex homology in Tate degree
`Int.negSucc n = -1-n`:

  `completeNegHomology A n ≅ (tateComplex A).homology (Int.negSucc n)`.

Construction.  The whole-complex chain iso `inhomogeneousChainsDualHomIso A`
(`CompleteResolutionTateBridge.lean`) identifies the group-homology chains
complex with `dualStandardComplexHomComplex A`; `HomologicalComplex.homologyMapIso`
of its inverse gives
`completeNegHomology A n ≅ (inhomogeneousChains A).homology n = groupHomology A n`.
The anchor `tateCohomologyIsoGroupHomology`
(Mathlib `TateCohomology.isoGroupHomology`, `Ĥ⁻ⁿ⁻¹(G,A) ≅ Hₙ(G,A)`) then ties
`groupHomology A n` back to `(tateComplex A).homology (Int.negSucc n)`.

The hypothesis `[NeZero n]` (equivalently `n ≥ 1`) is essential and faithful: at
`n = 0` the target `(tateComplex A).homology (-1) = Ĥ⁻¹(G,A)` is `ker(norm)`,
sitting on the norm seam `d (-1) 0 = tateNorm`, whereas the negative-half
homology `completeNegHomology A 0 = groupHomology A 0 = H₀` does not see that
seam; the two disagree exactly there.  The Tate iso `Ĥ⁻ⁿ⁻¹ ≅ Hₙ` likewise holds
only for `n ≥ 1`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — negative resolution-independence iso -/
noncomputable def completeNegHomologyIso (A : Rep k H) (n : ℕ) [NeZero n] :
    completeNegHomology A n ≅ (tateComplex A).homology (Int.negSucc n) :=
  HomologicalComplex.homologyMapIso (inhomogeneousChainsDualHomIso A).symm n ≪≫
    (tateCohomologyIsoGroupHomology A (Int.negSucc n) n
      (by exact_mod_cast Int.negSucc_eq n)).symm

/-! ### Compatibility with the chain-level `reduce` / `reduceCycle` / `tateNegClass`

Final compatibility step (`profinite-cup-1-1-1-1-1-1-1-3-1-3`): the abstract
homology iso `completeNegHomologyIso` computes the *same* Tate class that the
already-delivered chain-level machinery in `TateNegModel.lean` produces.  Given a
complete-resolution cocycle value function `x`, `reduceCycle A n x hx` is a cycle
of Mathlib's `inhomogeneousChains`; its homology class lives in
`groupHomology A n`.  Transporting that class into `completeNegHomology A n`
along the negative bridge and then through `completeNegHomologyIso` recovers
`tateNegClass A n x hx`. -/

attribute [local instance] Fintype.ofFinite in
/-- **The `completeNegHomology`-class of a `reduceCycle`.**  Transport of the
group-homology class `groupHomology.π A n (reduceCycle A n x hx)` into the
completeStandardComplex-based negative homology `completeNegHomology A n`, along
the inverse of the negative bridge homology iso
`homologyMapIso (inhomogeneousChainsDualHomIso A).symm n :
completeNegHomology A n ≅ groupHomology A n`.  This is the `completeNegHomology`
cycle-class corresponding to `reduceCycle`, the object fed through
`completeNegHomologyIso` in the compatibility statement below.
-- blueprint.tex foundations:tate-def (Def. 1.11) — reduce class in negative homology -/
noncomputable def completeNegReduceClass (A : Rep k H) (n : ℕ)
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → H))
    (hx : IsCompleteResolutionCocycle A n x) :
    completeNegHomology A n :=
  (HomologicalComplex.homologyMapIso (inhomogeneousChainsDualHomIso A).symm n).inv.hom
    ((groupHomology.π A n).hom (reduceCycle A n x hx))

set_option backward.isDefEq.respectTransparency false in
/-- **Compatibility of the abstract homology iso with `tateNegClass`.**  For
`n ≥ 1`, applying the resolution-independence iso `completeNegHomologyIso` to the
`completeNegHomology`-class of a `reduceCycle` yields exactly the Tate class the
chain-level builder `tateNegClass` produces:

  `(completeNegHomologyIso A n).hom (completeNegReduceClass A n x hx) =
     tateNegClass A n x hx`.

This closes the negative-degree bridge: the abstract
`completeNegHomology ≅ (tateComplex A).homology (Int.negSucc n)` computes the
same class as the already-delivered `reduce` / `reduceCycle` / `tateNegClass`
machinery of `TateNegModel.lean`.  The proof is a direct cancellation: the
`.hom` of the trans-iso pre-composes the very bridge homology iso whose `.inv`
defines `completeNegReduceClass`, so those cancel and the remaining factor
`(tateCohomologyIsoGroupHomology ...).symm.hom = (...).inv.hom` is exactly the
final step of `tateNegClass`.
-- blueprint.tex foundations:tate-def (Def. 1.11) — homology iso ↔ tateNegClass compatibility -/
lemma completeNegHomologyIso_completeNegReduceClass (A : Rep k H) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → H))
    (hx : IsCompleteResolutionCocycle A n x) :
    (completeNegHomologyIso A n).hom.hom (completeNegReduceClass A n x hx)
      = tateNegClass A n x hx := by
  rw [completeNegReduceClass, completeNegHomologyIso, tateNegClass]
  simp only [Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
  congr 1
  exact Iso.inv_hom_id_apply _ _

end TateCohomology
