/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.DiagonalBasis


/-!
# Basis-level differential of the complete standard complex: positive part

blueprint.tex `\label{cup:tate}` (proof); `foundations:tate-def` (Def. 1.11).

For strictly positive degrees `p = n + 1 ≥ 1` this file records the differential
of the complete standard resolution `X := TateCohomology.completeStandardComplex k H`
(finite `H`), transported through the term identifications `groupCohomology.termIso`, as
the explicit alternating **face-map deletion sum** on the permutation modules.

## Main declarations

* `groupCohomology.termIso_conj_d_pos` — the `termIso`-conjugated differential
  `(termIso ↑(n+1)).inv ≫ X.d ↑(n+1) ↑n ≫ (termIso ↑n).hom` has underlying
  `k`-linear map `Rep.standardComplex.d k H (n+1)`, i.e. the alternating face-map
  sum `(g₀,…,g_{n+1}) ↦ ∑ᵢ (-1)ⁱ • (g₀,…,ĝᵢ,…,g_{n+1})`.

The pointwise action on a basis element `Finsupp.single c 1` is already recorded,
in single-source-of-truth form, by `groupCohomology.termIso_conj_d_single` in
`CFT/Cup/DiagonalBasis.lean` (sibling task `cup-12-1-2-1-1-1`); this file only
adds the strictly stronger `k`-linear-map-level equality.

## Reuse

`cup:tate` is a `build` node.  The proof is a thin transport: on non-negative
degrees `completeStandardComplex.X_ofNat` is `rfl` and `Rep.standardComplex.xIso`
is `Iso.refl`, so `termIso` is the identity up to `eqToHom`;
`completeStandardComplex.d_ofNat` reduces `X.d ↑(n+1) ↑n` to
`Rep.standardComplex.d (n+1) n`, whose underlying map is `Rep.standardComplex.d`
by `Rep.standardComplex.d_eq`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

-- Route P (p15-finite-refactor-2): hypothesis binder [Fintype _] -> [Finite _];
-- enumerations required by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).
-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/DiagonalBasis.lean` does.

variable (k : Type u) [CommRing k] (H : Type u) [Group H] [hfinH : Finite H] [DecidableEq H]

include hfinH in
noncomputable local instance fintypeOfFiniteDiffPos : Fintype H := Fintype.ofFinite H

open TateCohomology

local notation3 "X" => completeStandardComplex k H

-- PORT: declared seam (PORT_STANDARD.md rule 2). The statement transports the differential
-- `X.d (n+1) n` of the *glued* complex through `termIso`, so the proof needs the type-level
-- identification `X.X ↑n = (Rep.standardComplex k H).X n` (`completeStandardComplex.X_ofNat`),
-- i.e. an unfolding of `TateCohomology.completeStandardComplex`.  That definition already has a
-- `difficult` verdict (dashboard/definitions/TateCohomology.completeStandardComplex.json): the
-- `@[implicit_reducible]` tag is verified to clear the seam but is blocked on cleaning
-- CFT/Foundations/TateCorRestrictedRelabel.lean first (task port-cup-l01-1-1).  Same seam and
-- same citation as the already-landed `groupCohomology.DiagonalBasis.termIso_conj_d_single`.
--
-- The body of the source docstring is reproduced here, above the marker, because
-- `dashboard/tools/seamcheck.py` only recognises a declaration's marker in the three lines
-- directly above it: with the full docstring in between, the declared seam would be counted as
-- hidden.  Docstring text (unchanged):
--
--   **Positive-part basis differential.** For `p = n + 1 ≥ 1`, the `termIso`-conjugated
--   differential of the complete standard resolution has underlying `k`-linear map the
--   alternating face-map deletion sum `Rep.standardComplex.d k H (n+1)`, i.e.
--   `(g₀,…,g_{n+1}) ↦ ∑ᵢ (-1)ⁱ • (g₀,…,ĝᵢ,…,g_{n+1})`.
set_option backward.isDefEq.respectTransparency false in
/-- **Positive-part basis differential** (`p = n + 1 ≥ 1`): the alternating face-map deletion sum.
blueprint.tex `cup:tate` (proof); `foundations:tate-def` (Def. 1.11). -/
lemma termIso_conj_d_pos (n : ℕ) :
    ((termIso k H (↑(n + 1)) ).inv ≫ (X).d (↑(n + 1)) (↑n) ≫ (termIso k H (↑n)).hom).hom.toLinearMap
      = Rep.standardComplex.d k H (n + 1) := by
  simp only [termIso, Rep.standardComplex.xIso, completeStandardComplex.d_ofNat]
  rw [← Rep.standardComplex.d_eq]
  rfl

end groupCohomology
