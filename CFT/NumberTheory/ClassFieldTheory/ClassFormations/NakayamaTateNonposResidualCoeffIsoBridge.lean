/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualNTRecon


/-!
# Bridge: the two nonpos residual coefficient reconciliation isos coincide

The nonpos residual clause `-3-2` mixes two *distinct* `Rep.mkIso` presentations of
the SAME reconciliation
`Rep.res q̄ (Rep.quotientToInvariants (Rep.quotientToInvariants M V) N_V) ≅
  Rep.quotientToInvariants (Rep.quotientToInvariants M W) N_W`
over `q̄ = cofinalNonposReducedQuot V W hWV = homReducedQuot V W V W hWV hWV`:

* `cofinalNonposResCoeffIso` (`NakayamaTateNonposResidualNTRecon.lean`) — used by the
  landed A-side leg `cofinalNonposASideLeg` and the natural (B)/(A) transports; and
* `residualCoeffReconIso` (`CofinalLayerHomTNPosResidualNTRecon.lean`) — used to
  build the coefficient transport iso `cofinalNonposCoeffTransport` (hence `T_V`).

Both are the identity on underlying `M`-vectors (`cofinalNonposResCoeffIso_hom_apply_coe`,
`residualCoeffReconIso_hom_coe`, both `@[simp]`), so they are EQUAL isos.  This file
records that equality once, so the final residual assembly
`cofinalNonposLayerResidualNTEquiv_naturality` (`-3-2-3-2`) can `rw` between the
`T_V`/recon side (STEP 3) and the `cofinalNonposResCoeffIso`/A-side-leg side (STEP 4)
without fighting the iso mismatch (the KEY GOTCHA of the route notes).

## Main result

* `ClassFieldTheory.cofinalNonposResCoeffIso_eq_residualCoeffReconIso` — the two
  reconciliation isos are equal (same arguments, since both take the larger subgroup
  first).
-/

@[expose] public section

open CategoryTheory Rep
open ContinuousCohomology (IsFixedBy)

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Bridge lemma** (KEY GOTCHA of the nonpos residual assembly `-3-2`).  The
nonpos residual coefficient reconciliation iso `cofinalNonposResCoeffIso M V W hWV
hfix` (used by `cofinalNonposASideLeg` and the (B)/(A) transports) equals the
residual coefficient reconciliation iso `residualCoeffReconIso M V W hWV hfix`
(used to build `cofinalNonposCoeffTransport`, hence `T_V`).  Both take the *larger*
subgroup first (`hWV : W ≤ V`), sit over the same reduced quotient
`q̄ = cofinalNonposReducedQuot V W hWV`, have the same source/target, and are the
identity on underlying `M`-vectors, so they coincide. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (dual form)
-- reconciliation-iso bridge (i ≤ 0 cofinal residual clause)
theorem cofinalNonposResCoeffIso_eq_residualCoeffReconIso {k : Type} [CommRing k]
    (M : Rep k G) (V W : OpenNormalSubgroup G)
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfix : IsFixedBy M (V : Subgroup G)) :
    cofinalNonposResCoeffIso M V W hWV hfix = residualCoeffReconIso M V W hWV hfix := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
  apply Iso.ext
  apply Rep.hom_ext
  ext x
  exact (cofinalNonposResCoeffIso_hom_apply_coe M V W hWV hfix x).trans
    (residualCoeffReconIso_hom_coe M V W hWV hfix x).symm

end ClassFieldTheory
