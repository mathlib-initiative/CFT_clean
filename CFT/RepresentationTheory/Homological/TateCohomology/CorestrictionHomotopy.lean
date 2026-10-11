/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual: see gate p15-finite-refactor-1-2-gate (2026-07-25).
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CorestrictionResolutionMap


/-!
# Foundations: transversal-independence homotopy for corestriction

Downstream assembly of the transversal-independence homotopy for the coset-transfer
cochain map (blueprint.tex `\label{foundations:cor}`, remark: independence of the
choice of coset representatives).

This module lives **downstream** of the route-B substrate
(`CorestrictionResolutionMap`, which transitively pulls in `Corestriction`,
`CorestrictionBar`, `CorestrictionTransfer`).  The homotopy
`corCochainMap'_homotopy` cannot be assembled inside `Corestriction.lean` itself:
the substrate modules all `import Corestriction`, so referencing
`corResolutionMap` from `Corestriction` would be a circular import.  Hence
`corCochainMap'_homotopy` (and everything transitively depending on it —
`homologyMap_corCochainMap'`, `corResCompHomotopy`, `cor_comp_cor`) is collected
here instead.

## Route B fill of `corCochainMap'_homotopy`

For a section `rep` and the fixed transversal `corRep H`:

* `corResolutionMap_eq_corCochainMap'` transports `corResolutionMap` across
  `groupCohomology.inhomogeneousCochainsIso` on both ends to `corCochainMap'`;
* `corResolutionMap = corBarTauPrecomp ≫ corHomNormComplex` by definition, and
  `corHomNormComplex_section_indep` (`foundations-9-1-4-3-1-2-1-2-1`) makes the
  norm factor a common `N`;
* `corBarTauPrecomp_homotopy` (`foundations-9-1-4-3-1-2-1-2-2`), whiskered on the
  right by `N`, gives `Homotopy (corResolutionMap rep) (corResolutionMap (corRep H))`;
* whiskering by `iso.hom` / `iso.inv` and rewriting both ends by the identification
  yields `Homotopy (corCochainMap' rep) (corCochainMap' (corRep H))`, and
  `corCochainMap_eq_corCochainMap'` reconciles the fixed transversal with
  `corCochainMap A H`.

-- blueprint.tex foundations:cor (remark: independence of the choice of coset representatives)

## Reuse

* `TateCohomology.corResolutionMap` / `corResolutionMap_eq_corCochainMap'` /
  `corBarTauPrecomp_homotopy` (`CorestrictionResolutionMap.lean`).
* `TateCohomology.corHomNormComplex_section_indep` (`CorestrictionTransfer.lean`).
* `TateCohomology.corCochainMap'` / `corCochainMap A H` /
  `corCochainMap_eq_corCochainMap'` / `corResComp_eq_corCochainMap'` /
  `corResCompIso` / `corResCompCohomIso` / `cor` (`Corestriction.lean`).
* `Homotopy.compLeft` / `Homotopy.compRight` / `Homotopy.trans` / `Homotopy.ofEq`,
  `groupCohomology.inhomogeneousCochainsIso` (Mathlib).
-/

@[expose] public section

open CategoryTheory QuotientGroup

namespace TateCohomology

universe u

variable {G : Type u} [Group G]

section Prime

open groupCohomology

variable {k : Type u} [CommRing k]
variable (A : Rep k G) {H : Subgroup G} [Fintype (G ⧸ H)]
  (rep : Quotient (QuotientGroup.rightRel H) → G)
  (hrep : ∀ q, Quotient.mk _ (rep q) = q)

-- blueprint.tex foundations:cor (remark: independence of the choice of coset representatives)
/-- **The transversal-independence homotopy for the coset-transfer cochain map.**
The coset-transfer cochain map `corCochainMap' A rep hrep` for an arbitrary
right-coset section `rep` is chain-homotopic to the fixed-transversal corestriction
`corCochainMap A H`.  Two sections differ by `rep' q = h q * rep q` with
`h q ∈ H`, so the corresponding coset-transfer cochain maps agree up to chain
homotopy; `corRep H` is itself such a section (`corRep_spec`), giving the target.

Route B: `corResolutionMap = corBarTauPrecomp ≫ corHomNormComplex` recovers
`corCochainMap'` across `inhomogeneousCochainsIso` (`corResolutionMap_eq_corCochainMap'`).
The norm factor is section-independent (`corHomNormComplex_section_indep`), so the
resolution-level homotopy `corBarTauPrecomp_homotopy` whiskered by the common norm
descends, after whiskering by the two isomorphisms and reconciling the fixed
transversal via `corCochainMap_eq_corCochainMap'`, to the claimed homotopy. -/
noncomputable def corCochainMap'_homotopy :
    Homotopy (corCochainMap' A rep hrep) (corCochainMap A H) := by
  -- common transfer norm `N := corHomNormComplex A H rep hrep`; the `corRep H`
  -- norm coincides with it by section-independence.
  have hN : corHomNormComplex A H (corRep H) (corRep_spec H)
      = corHomNormComplex A H rep hrep :=
    corHomNormComplex_section_indep A H (corRep H) (corRep_spec H) rep hrep
  -- resolution-level homotopy: whisker the barTau homotopy by the common norm `N`.
  have hbar := (corBarTauPrecomp_homotopy A H rep hrep (corRep H) (corRep_spec H)).compRight
      (corHomNormComplex A H rep hrep)
  -- `corResolutionMap (corRep H) = corBarTauPrecomp (corRep H) ≫ N` using `hN`.
  have hresEq : corResolutionMap A H (corRep H) (corRep_spec H)
      = corBarTauPrecomp A H (corRep H) (corRep_spec H) ≫ corHomNormComplex A H rep hrep := by
    rw [corResolutionMap, hN]
  have hR : Homotopy (corResolutionMap A H rep hrep)
      (corResolutionMap A H (corRep H) (corRep_spec H)) :=
    hbar.trans (Homotopy.ofEq hresEq.symm)
  -- whisker by `inhomogeneousCochainsIso.hom` on the left and `.inv` on the right.
  have hW := (hR.compLeft
      (groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype A)).hom).compRight
      (groupCohomology.inhomogeneousCochainsIso A).inv
  have eL : ((groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype A)).hom
        ≫ corResolutionMap A H rep hrep)
        ≫ (groupCohomology.inhomogeneousCochainsIso A).inv
      = corCochainMap' A rep hrep := by
    rw [Category.assoc]; exact corResolutionMap_eq_corCochainMap' A H rep hrep
  have eR : ((groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype A)).hom
        ≫ corResolutionMap A H (corRep H) (corRep_spec H))
        ≫ (groupCohomology.inhomogeneousCochainsIso A).inv
      = corCochainMap' A (corRep H) (corRep_spec H) := by
    rw [Category.assoc]; exact corResolutionMap_eq_corCochainMap' A H (corRep H) (corRep_spec H)
  have hC : Homotopy (corCochainMap' A rep hrep)
      (corCochainMap' A (corRep H) (corRep_spec H)) :=
    (Homotopy.ofEq eL.symm).trans (hW.trans (Homotopy.ofEq eR))
  exact hC.trans (Homotopy.ofEq (corCochainMap_eq_corCochainMap' A).symm)

-- blueprint.tex foundations:cor (remark: independence of the choice of representatives)
/-- **Transversal independence of corestriction on cohomology.**  For any
right-coset section `rep` of `H \ G` (`hrep : ∀ q, Quotient.mk _ (rep q) = q`), the
coset-transfer cochain map `corCochainMap' A rep hrep` induces on cohomology the
same map as the fixed transversal `corRep H`, namely the corestriction
`cor A H n : Hⁿ(H, A) ⟶ Hⁿ(G, A)`.  On *cochains* the construction depends on the
choice of representatives; on *cohomology* it does not, because two sections
differ by `rep' q = h q * rep q` with `h q ∈ H`, and the corresponding
coset-transfer cochain maps are chain-homotopic.  This is exactly the
transversal-independence needed by `conj_cor` (blueprint.tex `foundations:cor`,
remark: the coset formula is stated for "a family of representatives", the
independence of the choice being implicit / standard). -/
theorem homologyMap_corCochainMap' (n : ℕ) :
    HomologicalComplex.homologyMap (corCochainMap' A rep hrep) n = cor A H n :=
  (corCochainMap'_homotopy A rep hrep).homologyMap_eq n

end Prime

/-! ## Transitivity of corestriction: iterated transfer on cochains -/

section TransCochain

open groupCohomology

variable {k : Type u} [CommRing k]
variable (A : Rep k G) {F H : Subgroup G} (hFH : F ≤ H)
  [Fintype (G ⧸ H)] [Fintype (H ⧸ F.subgroupOf H)] [Fintype (G ⧸ F)]

-- blueprint.tex foundations:cor (transitivity: cochain-level chain homotopy)
/-- **The chain homotopy underlying transitivity of corestriction.**  The two
composite cochain maps
`corCochainMap (A ↓ H) (F.subgroupOf H) ≫ corCochainMap A H` and
`corResCompIso A hFH ≫ corCochainMap A F` are *not* equal as cochain maps: the
first is the coset-transfer along the *product* transversal
`{ corRep H q · corRep (F.subgroupOf H) p }` of `F \ G`, the second along the
canonical transversal `corRep F`, and the two transversals differ coset-by-coset
(the degree-0 counterexample `G = ℤ/8`, `H = {0,2,4,6}`, `F = {0,4}` shows the
norm operators disagree on all of `A.V`).  They agree only *up to chain
homotopy*: both are transfer maps for the same family of cosets `F \ G`, and two
transversals of the same cosets differ by elements of `F`, which are annihilated
on `F`-cohomology.  This homotopy is what makes the cohomology-level identity
`cor_comp_cor` true while the raw cochain equality is false.

Construction: `corResComp_eq_corCochainMap'` rewrites the iterated transfer as
the product-transversal transfer `corResCompIso ≫ corCochainMap' A
(corResProdSection hFH) …`; `corCochainMap'_homotopy` supplies the
transversal-difference homotopy `Homotopy (corCochainMap' A (corResProdSection
hFH) …) (corCochainMap A F)`, whiskered on the left by `corResCompIso` via
`Homotopy.compLeft`; the two are spliced with `Homotopy.ofEq … |>.trans …`. -/
noncomputable def corResCompHomotopy :
    Homotopy
      (corCochainMap (Rep.res H.subtype A) (F.subgroupOf H) ≫ corCochainMap A H)
      (corResCompIso A hFH ≫ corCochainMap A F) :=
  (Homotopy.ofEq (corResComp_eq_corCochainMap' A hFH)).trans
    ((corCochainMap'_homotopy A (corResProdSection hFH) (corResProdSection_spec hFH)).compLeft
      (corResCompIso A hFH))

-- blueprint.tex foundations:cor (transitivity: `cor^H_G ∘ cor^F_H = cor^F_G`)
/-- **Transitivity of corestriction on cohomology.**  For open subgroups
`F ⊆ H ⊆ G` and a `G`-module `A`, the corestriction maps compose, up to the
canonical identification `corResCompCohomIso` of the two descriptions of
`Hⁿ(F, A)`, to the corestriction of `F`:
`cor^H_G ∘ cor^F_H = cor^F_G : Hⁿ(F, A) → Hⁿ(G, A)`.

This is the faithful, cohomology-level transitivity of the blueprint. The
underlying content is the norm identity `N_{G/H} ∘ N_{H/F} = N_{G/F}` together
with the transversal-product reindexing; on cochains the two composites agree
only up to chain homotopy (the raw cochain equality is false — see
`corResCompCohomIso`), so the identity holds precisely on `Hⁿ`.

Proof: the composite `homologyMap`s coincide because the underlying composite
cochain maps are chain homotopic (`corResCompHomotopy`), and chain-homotopic maps
induce equal maps on homology (`Homotopy.homologyMap_eq`). -/
theorem cor_comp_cor (n : ℕ) :
    cor (Rep.res H.subtype A) (F.subgroupOf H) n ≫ cor A H n
      = corResCompCohomIso A hFH n ≫ cor A F n := by
  change HomologicalComplex.homologyMap (corCochainMap (Rep.res H.subtype A) (F.subgroupOf H)) n
        ≫ HomologicalComplex.homologyMap (corCochainMap A H) n
      = HomologicalComplex.homologyMap (corResCompIso A hFH) n
        ≫ HomologicalComplex.homologyMap (corCochainMap A F) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact (corResCompHomotopy A hFH).homologyMap_eq n

end TransCochain

end TateCohomology
