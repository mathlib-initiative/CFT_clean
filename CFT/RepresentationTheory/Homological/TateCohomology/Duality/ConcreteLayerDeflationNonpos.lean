/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DeflationLayerPreservation


/-!
# Duality — the concrete layer deflation as the nonpositive Tate truncation

This module packages the *concrete layer deflation* on the Tate complex as the
**nonpositive-degree truncation** only, with **no positive-degree term map** and
**no full-ℤ `HomologicalComplex.Hom`** (`concreteLayerCochainMap`).

## Why the nonpositive truncation (design determination)

The crux design task `dual-3-2-2-2-1-1-2-2-2-1-3-1-1` DETERMINED (recorded in its
`notes:`) that a full-ℤ deflation chain map on `tateComplex` cannot be faithful:

* For the positive-degree terms to vanish (`f n = 0`, `n ≥ 1`) and still give a
  genuine chain map, the degree-`0` term would have to carry the WHOLE module
  `coeffM V` into `ker (d_U 0 1) = (coeffM U)^{G/U}` — not just the
  `G/V`-invariants. No natural ℤ-equivariant map `coeffM V → coeffM U` does this
  while also restricting to `invariantsInclToFixed` on `Ĥ⁰`; the norm candidate
  `N_{U/V}` fails both the `0→1` and (by a `|U/V|` factor) the `-1→0` seam.
* Group **cohomology** is contravariant in the group, so the only functorial
  cochain map along `π : G⧸V ↠ G⧸U` is inflation `Hⁿ(G/U) → Hⁿ(G/V)` (the
  OPPOSITE direction).  There is no natural positive-degree deflation cochain map
  (the coset-fiber-sum transfer double-counts by `|U/V|`; see the RESOLUTION doc
  block in `CFT/Duality/DeflationChainMapPos.lean`).

This is exactly consistent with `blueprint.tex \label{profinite-cohom:deflation}`,
which defines `deflation` only for degrees `i ≤ 0`.  Hence the concrete layer
deflation is assembled on the nonpositive truncation only.

## The faithful nonpositive pieces (all already landed — reused here)

* **degrees `i ≤ -2`** (`i = -(n+2)`, `n : ℕ`): the chains-side term maps
  `TateCohomology.deflNegTermMap A C hVU (n+1)`, with chain-map property
  `deflNegTermMap_comm_d_neg` (`DeflationChainMapAssembly.lean`);
* **degree `-1`** (the `tateNorm` seam `-1 → 0`): the kernel-preservation
  `deflNegTermMap_seam_mapsTo_ker` (blueprint clause (iii)), i.e.
  `N_{U/V}` carries `ker N_{G/V}` into `ker N_{G/U}`; on Tate cohomology this is
  `ContinuousCohomology.deflationTateNegOne` (layer form
  `A := coeffM V`, `U := U/V`);
* **degree `0`** (blueprint clause (ii)): the layer coefficient map
  `invariantsInclToFixed` (identity on `A^G`), packaged here as
  `concreteLayerDeflZeroInvMap`;
* **degrees `i ≤ -1` on Tate cohomology**: `deflationTateNeg` /
  `deflationHomology`.

The consumed cocycle/coboundary preservation of the negative term maps
(`deflNegTermMap_mapsTo_cycles` / `deflNegTermMap_mapsTo_boundaries`) lives in
`CFT/Duality/DeflationLayerPreservation.lean`; the per-degree `Submodule.mapQ`
assembly on the `Zⁱ/Bⁱ` model (`finiteLayerQuot`, `i ≤ 0`) is
`concreteLayerTransition` (`dual-3-2-2-2-1-2`).  This module records the Tate-side
truncation packaging and the degree-`0` coefficient map, and bundles the
nonpositive chain-map obligations into a single named statement.

No new `axiom`; no positive-degree term; no full-ℤ `concreteLayerCochainMap`.
-/

@[expose] public section

open CategoryTheory Rep Representation ContinuousCohomology TateCohomology

namespace TateCohomology

/-- Module-local `Fintype` from `Finite` (replaces the source's blanket
`attribute [local instance] Fintype.ofFinite`, which PORT_STANDARD.md rule 1 forbids;
same idiom as `CFT/Duality/DeflationLayerPreservation.lean`). -/
noncomputable local instance instFintypeOfFiniteConcreteLayerDeflationNonpos (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {G : Type} [Group G] (A C : Rep ℤ G) {V U : Subgroup G}
  [V.Normal] [U.Normal] (hVU : V ≤ U)

section ZeroTerm

variable [Finite (G ⧸ V)]

noncomputable instance : Fintype (G ⧸ V) := Fintype.ofFinite _
noncomputable instance : Fintype ↥(quotOfQuot V U) := Fintype.ofFinite _

/-- **Degree-`0` layer coefficient map of the concrete layer deflation**
(`blueprint.tex \label{profinite-cohom:deflation}` clause (ii), general layer
form).  The identity on `(coeffM V)^{G/V}` viewed as a map

  `(coeffM V)^{G⧸V} → ((coeffM V)^{U/V})^{(G⧸V)/(U/V)}`,

i.e. the layer instance of `invariantsInclToFixed` at group `G⧸V`,
representation `A := coeffM V = Rep.quotientToInvariants (homRep A C) V`, and finite subgroup
`U := U/V = quotOfQuot V U`.  On underlying vectors it is the identity, using
`A^{G/V} ⊆ A^{U/V}` and `(A^{U/V})^{(G/V)/(U/V)} = A^{G/V}`.  Under the layer
identification `((A^V)^{U/V})^{(G/V)/(U/V)} = (A^U)^{G/U} = A^G`
(`TateCohomology.infTransCoeffIso`, `ContinuousCohomology.deflCoeffIso`) this
is the deflation on `Ĥ⁰` (blueprint clause (ii)); it is the coefficient input the
`i = 0` clause of the concrete layer deflation consumes. -/
-- blueprint.tex profinite-cohom:deflation (ii) (degree-0 layer coefficient map)
noncomputable def concreteLayerDeflZeroInvMap :=
  invariantsInclToFixed (Rep.quotientToInvariants (homRep A C) V) (quotOfQuot V U)

end ZeroTerm

section ChainMapObligations

variable [Finite (G ⧸ V)] [Finite (G ⧸ U)]

/-- **The nonpositive-truncation chain-map obligations of the concrete layer
deflation**, bundled.  Reusing the negative-degree term maps
`deflNegTermMap A C hVU`, this records the two facts that make them a chain map
on the whole nonpositive truncation (there is NO positive-degree term and NO
full-ℤ `HomologicalComplex.Hom`):

* the **interior** commutation on every chain seam `-(n+2) → -(n+1)` (`i ≤ -2`),
  `deflNegTermMap_comm_d_neg`; and
* the **`-1 → 0` `tateNorm` seam** kernel-preservation
  `deflNegTermMap_seam_mapsTo_ker` (blueprint clause (iii)): the degree-`0`
  chains term carries `ker N_{G/V}` into `ker N_{G/U}`.

These are exactly the obligations the downstream `Zⁱ/Bⁱ` assembly
(`deflNegTermMap_mapsTo_cycles` / `deflNegTermMap_mapsTo_boundaries`,
`concreteLayerTransition`) consumes for degrees `i ≤ -1`; the degree-`0` clause
is supplied separately by `concreteLayerDeflZeroInvMap` (clause (ii)). -/
-- blueprint.tex profinite-cohom:deflation (nonpositive-truncation chain-map obligations)
theorem concreteLayerDefl_nonpos_chainMap :
    (∀ n : ℕ,
        deflNegTermMap A C hVU (n + 1) ≫
            (tateComplex (Rep.quotientToInvariants (homRep A C) U)).d (-(n + 2 : ℤ)) (-(n + 1 : ℤ))
          = (tateComplex (Rep.quotientToInvariants (homRep A C) V)).d
                (-(n + 2 : ℤ)) (-(n + 1 : ℤ)) ≫
              deflNegTermMap A C hVU n)
      ∧ (∀ x : (groupHomology.inhomogeneousChains (Rep.quotientToInvariants (homRep A C) V)).X 0,
          (Rep.tateNorm (Rep.quotientToInvariants (homRep A C) V)).hom x = 0 →
            (Rep.tateNorm (Rep.quotientToInvariants (homRep A C) U)).hom
                ((deflNegTermMap A C hVU 0).hom x) = 0) :=
  ⟨fun n => deflNegTermMap_comm_d_neg A C hVU n,
   fun x hx => deflNegTermMap_seam_mapsTo_ker A C hVU x hx⟩

end ChainMapObligations

end TateCohomology
