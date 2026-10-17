/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplex

public import CFT.RepresentationTheory.Homological.TateCohomology.RestrictedStandardComplex


/-!
# Foundations: completeness fact 1 — degreewise finitely generated `k[H]`-free

blueprint.tex `foundations:tate-def` (Def. 1.11) and `foundations:restr-complete`
(Lemma 1.19).

This module discharges **ingredient 1** of `TateCohomology.CompleteResolution`
(the `free` field) for the two-sided complete standard resolution object
`TateCohomology.completeStandardComplex k H : ChainComplex (Rep k H) ℤ`: every
term is finitely generated free over `k[H] = MonoidAlgebra k H`.

The proof is by the tautological case split on `n : ℤ`:

* **Positive part** `n = (m : ℕ)`.  The glued complex is the positive half
  `Rep.standardComplex k H` there (`completeStandardComplex.X_ofNat`), whose
  `m`-th term is `Rep.standardComplex.xIso`-isomorphic to the permutation module
  `k[H^{m+1}] = Rep.ofMulAction k H (Fin (m+1) → H)`.  Since `Fin (m+1) → H` is a
  free `H`-set and `H` is finite, that module is finitely generated free over
  `k[H]` (`ofMulAction_asModule_free_finite`, the same fact used for the
  restricted resolution in `restrictedStandardComplex_free`).

* **Negative part** `n = Int.negSucc m` (i.e. `-1-m`).  The glued complex is the
  negative half `dualStandardComplex k H` there
  (`completeStandardComplex.X_negSucc`), and `dualStandardComplex_xIso`
  identifies its `m`-th term *again* with the permutation module
  `k[H^{m+1}]` — realizing the blueprint self-duality `X_{-1-m} = k[H^{m+1}]` —
  so the same freeness applies.  (This is cleaner than the linear-dual route: the
  finite permutation module is self-dual, so the negative terms are literally
  permutation modules, not abstract duals.)

Freeness/finiteness transfers along a `Rep k H`-isomorphism via
`Rep.toModuleMonoidAlgebra` (`free_finite_of_iso`).

## Main results

* `TateCohomology.completeStandardComplex.free_finite` — for every `n : ℤ`, the
  term `(completeStandardComplex k H).X n` is finitely generated free over
  `k[H]`, packaged exactly as the `free` field of
  `TateCohomology.CompleteResolution` demands.
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-6-1): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary.

open CategoryTheory

universe u

namespace TateCohomology

variable {k : Type u} [CommRing k] {H : Type u} [Group H] [Finite H]

omit [Finite H] in
/-- Free-and-finitely-generated over `k[H]` transfers along a `Rep k H`-iso, via
the equivalence `Rep.toModuleMonoidAlgebra`. -/
lemma free_finite_of_iso {A B : Rep k H} (e : A ≅ B)
    (h : Module.Free (MonoidAlgebra k H) B.ρ.asModule ∧
      Module.Finite (MonoidAlgebra k H) B.ρ.asModule) :
    Module.Free (MonoidAlgebra k H) A.ρ.asModule ∧
      Module.Finite (MonoidAlgebra k H) A.ρ.asModule := by
  obtain ⟨hfree, hfin⟩ := h
  -- `k[H]`-linear equivalence `A.ρ.asModule ≃ₗ B.ρ.asModule` from the iso.
  let LE : A.ρ.asModule ≃ₗ[MonoidAlgebra k H] B.ρ.asModule :=
    (Rep.toModuleMonoidAlgebra.mapIso e).toLinearEquiv
  exact ⟨Module.Free.of_equiv LE.symm, Module.Finite.equiv LE.symm⟩

/-- The permutation module `k[H^{m+1}] = Rep.ofMulAction k H (Fin (m+1) → H)` is
finitely generated free over `k[H]`: `Fin (m+1) → H` is a free `H`-set (only the
identity has a fixed point, since translation on the first coordinate is free)
and `H` is finite.

blueprint.tex `foundations:restr-complete` (Lemma 1.19) — free `H`-set gives free
`k[H]`-module. -/
lemma ofMulAction_pow_free_finite (m : ℕ) :
    Module.Free (MonoidAlgebra k H)
        ((Rep.ofMulAction k H (Fin (m + 1) → H)).ρ.asModule) ∧
      Module.Finite (MonoidAlgebra k H)
        ((Rep.ofMulAction k H (Fin (m + 1) → H)).ρ.asModule) := by
  have hfree : ∀ (g : H) (y : Fin (m + 1) → H), g • y = y → g = 1 := by
    intro g y hy
    have h0 : g * y 0 = y 0 := congrFun hy 0
    exact mul_right_cancel (b := y 0) (h0.trans (one_mul (y 0)).symm)
  exact ofMulAction_asModule_free_finite (k := k)
    (Γ := H) (Y := Fin (m + 1) → H) hfree

attribute [local instance] Fintype.ofFinite in
/-- **Completeness ingredient 1** (`free` field of
`TateCohomology.CompleteResolution`): every term of the complete standard
resolution `X_•(H)` is finitely generated free over `k[H]`.

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:restr-complete`
(Lemma 1.19). -/
theorem completeStandardComplex.free_finite (k : Type u) [CommRing k]
    (H : Type u) [Group H] [Finite H] (n : ℤ) :
    Module.Free (MonoidAlgebra k H)
        (((completeStandardComplex k H).X n).ρ.asModule) ∧
      Module.Finite (MonoidAlgebra k H)
        (((completeStandardComplex k H).X n).ρ.asModule) := by
  classical
  rcases n with m | m
  · -- positive part: `n = (m : ℕ)`, glued complex is `Rep.standardComplex`.
    -- `X (m:ℤ) = (Rep.standardComplex k H).X m ≅ k[H^{m+1}]`.
    have hX : ((completeStandardComplex k H).X (Int.ofNat m)) =
        (Rep.standardComplex k H).X m := completeStandardComplex.X_ofNat k H m
    rw [hX]
    exact free_finite_of_iso (Rep.standardComplex.xIso k H m)
      (ofMulAction_pow_free_finite m)
  · -- negative part: `n = Int.negSucc m`, glued complex is `dualStandardComplex`.
    -- `X (negSucc m) = (dualStandardComplex k H).X m ≅ k[H^{m+1}]` (self-dual).
    have hX : ((completeStandardComplex k H).X (Int.negSucc m)) =
        (dualStandardComplex k H).X m := completeStandardComplex.X_negSucc k H m
    rw [hX]
    exact free_finite_of_iso (dualStandardComplex_xIso k H m)
      (ofMulAction_pow_free_finite m)

end TateCohomology
