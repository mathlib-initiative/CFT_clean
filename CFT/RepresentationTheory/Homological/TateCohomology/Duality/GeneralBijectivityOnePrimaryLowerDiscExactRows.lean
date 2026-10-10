/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOnePrimaryLowerRow

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityNonposPrimaryRows

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.TatePosDeltaReconcile


/-!
# The **all-discrete** lower exact row of the `i = 1` seam `p`-primary five-lemma
(`dual-5-3-1-1-2-2-3`)

Task `dual-5-3-1-1-2-2-3` (cascade from the seam δ-rung fix
`dual-5-3-1-1-3-3-pre1`).  The **correct** lower row of the `thetaOnePrimaryMap`
(`i = 1`) seam, `p`-primary five-lemma ladder (blueprint `dual:abstract`(ii) /
`dual:ii-content` Step 3, degree `i = 1`) is the **all-discrete** row at module
degrees `1, 2`:

    D(F,2)(p) →[ρ*₂] D(R,2)(p) →[g₂] D(A,1)(p) →[π*₁] D(F,1)(p) →[ρ*₁] D(R,1)(p)

(every node `↥(primaryComponent (TateDisc · ·) p) →ₜ+ QModZd`, discrete torsion),
with the seam crossed only on the **upper** row (`f₂ = ladderMapF2One :
Θ⁰(R) → Θ¹(A)`).  This is the `ℚ/ℤ`-Pontryagin dual of the `A`-side positive Tate
LES of the presentation `0 → R → F → A → 0` (`foundations:les`) around degrees
`1, 2` — the **discrete-torsion** regime, so it uses `exact_primaryComponentMap`
(`CFT/ClassFormations/ProfinitePSylow.lean`) + `compLeftQModZd_exact_disc`
(`CFT/Duality/GeneralBijectivityNonposPrimaryRows.lean`), **not** the
profinite/p-Sylow machinery of the wrong-degree
`GeneralBijectivityOnePrimaryLowerExactRows` (which built the lower row for the
`thetaGeTwoPrimaryMap` (`i = 2`) five-lemma at degrees
`D(F,1),D(R,1),D(A,0),D(F,0),D(R,0)`).

## The connecting rung

The lower connecting rung is the **discrete** `ladderMapG2OneDisc`
(`CFT/Duality/GeneralBijectivityOnePrimaryLowerRow.lean`, `dual-5-3-1-1-3-3-pre1`):
`D(R,2)(p) → D(A,1)(p)`, the `ℚ/ℤ`-dual of the `A`-side seam connecting map
`δ_A : Ĥ¹(A) → Ĥ²(R)` (`= tateProfiniteδ … 1`), scaled by the connecting-rung sign
`(-1)^{|i-1|+1}` (`i = 1`), restricted to the `p`-primary components.  It is
**not** the mis-degreed `ladderMapG2One` (`D(R,1)(p) → D(A,0)(p)`, seam-crossing),
which remains the correct connecting rung for the `thetaGeTwoPrimaryMap` (`i = 2`)
five-lemma and is untouched here.

Because both degrees `1, 2 ≥ 1`, the `A`-side connecting map `tateProfiniteδ … 1`
lands at the positive branch `tateProfiniteδPos`, which coincides with the
discrete positive branch `tateProfiniteδPosDisc` used by
`aSidePositiveTateLES_functionExact_rows` (via `tateProfiniteδ_pos` +
`tateProfiniteδPosDisc_eq_δPos`); no seam-crossing δ machinery is needed and — unlike
the shifted-degree nonpos analog — no degree cast appears (the row sits at the
concrete degrees `1, 2`).

Blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3 (five-lemma ladder rows,
`i = 1` seam; correct all-discrete lower row).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

namespace OnePrimaryLowerDisc

variable {A F R : Rep ℤ G}
  (ρ : R ⟶ F) (π : F ⟶ A) (hρπ : ρ ≫ π = 0)
  (hSE : (ShortComplex.mk ρ π hρπ).ShortExact)
  (hRd : IsDiscrete R) (hFd : IsDiscrete F) (hAd : IsDiscrete A)
  (U₀ : OpenNormalSubgroup G)
  (h₁ : IsFixedBy R (U₀ : Subgroup G)) (h₂ : IsFixedBy F (U₀ : Subgroup G))
  (h₃ : IsFixedBy A (U₀ : Subgroup G))
  (p : ℕ)

include hρπ hSE hRd hFd hAd

/-- **Reconciliation of the two positive-degree presentations of `δ_A` at degree
`1`.**  The discrete positive branch `tateProfiniteδPosDisc … 1` (the connecting
family produced by `aSidePositiveTateLES_functionExact_rows`) coincides with the
unified integral connecting map `tateProfiniteδ … 1` used by `ladderMapG2OneDisc`.
Both reduce to the finite-layer / universal-norm positive branch `tateProfiniteδPos`
(`tateProfiniteδ_pos` on `i ≥ 1`, `tateProfiniteδPosDisc_eq_δPos`). -/
-- blueprint.tex profinite-cohom:tate-les (i ≥ 1) (δ presentations agree at deg 1)
theorem tateProfiniteδPosDisc_one_eq_δ :
    tateProfiniteδPosDisc (ShortComplex.mk ρ π hρπ) hSE hRd hFd hAd 1 (le_refl 1)
      = tateProfiniteδ (ShortComplex.mk ρ π hρπ) hSE U₀ h₁ h₂ h₃ 1 := by
  rw [ContinuousCohomology.tateProfiniteδ_pos (ShortComplex.mk ρ π hρπ) hSE U₀ h₁ h₂ h₃ 1
      (le_refl 1),
    ContinuousCohomology.tateProfiniteδPosDisc_eq_δPos (ShortComplex.mk ρ π hρπ) hSE hRd hFd hAd
      U₀ h₁ h₂ h₃ 1 (le_refl 1)]

/-- **`exactL₄OneDisc`** (`dual:abstract`(ii) Step 3, `i = 1` seam, dual node
`D(F,1)(p)`): `Function.Exact (ladderMapGpiOnePrimaryDisc π 1 p)
(ladderMapGrhoOnePrimaryDisc ρ 1 p)`, exactness at the `D(F,1)`-node of the
all-discrete lower row.  Purely functorial (both discrete degree-`1` duals; no
connecting rung, no sign).  The underlying exactness is the `p`-primary restriction
(`exact_primaryComponentMap`) of the `A`-side positive Tate LES exactness at `F`
(`aSidePositiveTateLES_functionExact_rows`, `n = 1`), dualised by
`compLeftQModZd_exact_disc`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 1 discrete lower row, node D(F,1)(p))
theorem exactL₄OneDisc (hp : p.Prime) :
    Function.Exact
      (ladderMapGpiOnePrimaryDisc π 1 p)
      (ladderMapGrhoOnePrimaryDisc ρ 1 p) := by
  obtain ⟨δ, _hagree, hF, _hA, _hR⟩ :=
    aSidePositiveTateLES_functionExact_rows A F R ρ π hρπ hSE hRd hFd hAd
  have hex := hF 1 (le_refl 1)
  have hpc := exact_primaryComponentMap
    (isTorsion_tateProfinite_general R (show (1 : ℤ) ≤ 1 by norm_num)) hp
    (tateProfiniteMap R F ρ 1).hom.toAddMonoidHom
    (tateProfiniteMap F A π 1).hom.toAddMonoidHom hex
  rw [ladderMapGpiOnePrimaryDisc, ladderMapGrhoOnePrimaryDisc]
  exact compLeftQModZd_exact_disc
    (primaryComponentMap
      (show TateDisc R 1 →+ TateDisc F 1 from
        (tateProfiniteMap R F ρ 1).hom.toAddMonoidHom) p)
    (primaryComponentMap
      (show TateDisc F 1 →+ TateDisc A 1 from
        (tateProfiniteMap F A π 1).hom.toAddMonoidHom) p)
    hpc

/-- **`exactL₃OneDisc`** (`dual:abstract`(ii) Step 3, `i = 1` seam, dual node
`D(A,1)(p)`): `Function.Exact (ladderMapG2OneDisc …) (ladderMapGpiOnePrimaryDisc π
1 p)`, exactness at the `D(A,1)`-node where the connecting rung
`g₂ = ladderMapG2OneDisc` meets the discrete degree-`1` `π`-dual.  The connecting
rung carries the connecting-rung sign `(-1)^{|i-1|+1}` (`i = 1`), peeled by
`exact_zsmul_left`; its inner δ-dual is reconciled to `tateProfiniteδPosDisc … 1`
(`tateProfiniteδPosDisc_one_eq_δ`).  The underlying exactness is the `p`-primary
restriction (`exact_primaryComponentMap`) of the `A`-side positive Tate LES
exactness at `A` (`aSidePositiveTateLES_functionExact_rows`, `n = 1`:
`Ĥ¹(F) →[π*] Ĥ¹(A) →[δ] Ĥ²(R)`), dualised by `compLeftQModZd_exact_disc`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 1 discrete lower row, node D(A,1)(p))
theorem exactL₃OneDisc (hp : p.Prime) :
    Function.Exact
      (ladderMapG2OneDisc (ShortComplex.mk ρ π hρπ) hSE U₀ h₁ h₂ h₃ p)
      (ladderMapGpiOnePrimaryDisc π 1 p) := by
  obtain ⟨δ, hagree, _hF, hA, _hR⟩ :=
    aSidePositiveTateLES_functionExact_rows A F R ρ π hρπ hSE hRd hFd hAd
  have hex : Function.Exact (tateProfiniteMap F A π 1) (δ 1 (le_refl 1)) := hA 1 (le_refl 1)
  rw [hagree 1 (le_refl 1), tateProfiniteδPosDisc_one_eq_δ ρ π hρπ hSE hRd hFd hAd U₀ h₁ h₂ h₃]
    at hex
  have hpc := exact_primaryComponentMap
    (isTorsion_tateProfinite_general F (show (1 : ℤ) ≤ 1 by norm_num)) hp
    (tateProfiniteMap F A π 1).hom.toAddMonoidHom
    (tateProfiniteδ (ShortComplex.mk ρ π hρπ) hSE U₀ h₁ h₂ h₃ 1).hom.toAddMonoidHom hex
  have hdual := compLeftQModZd_exact_disc
    (primaryComponentMap
      (show TateDisc F 1 →+ TateDisc A 1 from
        (tateProfiniteMap F A π 1).hom.toAddMonoidHom) p)
    (primaryComponentMap
      (show TateDisc A 1 →+ TateDisc R 2 from
        (tateProfiniteδ (ShortComplex.mk ρ π hρπ) hSE U₀ h₁ h₂ h₃ 1).hom.toAddMonoidHom) p)
    hpc
  rw [ladderMapG2OneDisc, ladderMapGpiOnePrimaryDisc]
  refine exact_zsmul_left ((isUnit_one.neg).pow _) ?_
  exact hdual

/-- **`exactL₂OneDisc`** (`dual:abstract`(ii) Step 3, `i = 1` seam, dual node
`D(R,2)(p)`): `Function.Exact (ladderMapGrhoOnePrimaryDisc ρ 2 p) (ladderMapG2OneDisc
…)`, exactness at the `D(R,2)`-node where the discrete degree-`2` `ρ`-dual meets the
connecting rung `g₂ = ladderMapG2OneDisc`.  The connecting rung carries the
connecting-rung sign `(-1)^{|i-1|+1}` (`i = 1`), peeled by `exact_zsmul_right`; its
inner δ-dual is reconciled to `tateProfiniteδPosDisc … 1`
(`tateProfiniteδPosDisc_one_eq_δ`).  The underlying exactness is the `p`-primary
restriction (`exact_primaryComponentMap`) of the `A`-side positive Tate LES
exactness at `R²` (`aSidePositiveTateLES_functionExact_rows`, `n = 1`:
`Ĥ¹(A) →[δ] Ĥ²(R) →[ρ*] Ĥ²(F)`), dualised by `compLeftQModZd_exact_disc`.  Because
the row sits at the concrete degrees `1, 2` (`δ`-target `1 + 1 = 2` is exactly the
`ρ`-dual source degree `2`), no degree cast is needed. -/
-- blueprint.tex dual:abstract (ii) Step 3 (i = 1 discrete lower row, node D(R,2)(p))
theorem exactL₂OneDisc (hp : p.Prime) :
    Function.Exact
      (ladderMapGrhoOnePrimaryDisc ρ 2 p)
      (ladderMapG2OneDisc (ShortComplex.mk ρ π hρπ) hSE U₀ h₁ h₂ h₃ p) := by
  obtain ⟨δ, hagree, _hF, _hA, hR⟩ :=
    aSidePositiveTateLES_functionExact_rows A F R ρ π hρπ hSE hRd hFd hAd
  have hex : Function.Exact (δ 1 (le_refl 1)) (tateProfiniteMap R F ρ (1 + 1)) :=
    hR 1 (le_refl 1)
  rw [hagree 1 (le_refl 1), tateProfiniteδPosDisc_one_eq_δ ρ π hρπ hSE hRd hFd hAd U₀ h₁ h₂ h₃]
    at hex
  have hpc := exact_primaryComponentMap
    (isTorsion_tateProfinite_general A (show (1 : ℤ) ≤ 1 by norm_num)) hp
    (tateProfiniteδ (ShortComplex.mk ρ π hρπ) hSE U₀ h₁ h₂ h₃ 1).hom.toAddMonoidHom
    (tateProfiniteMap R F ρ 2).hom.toAddMonoidHom hex
  have hdual := compLeftQModZd_exact_disc
    (primaryComponentMap
      (show TateDisc A 1 →+ TateDisc R 2 from
        (tateProfiniteδ (ShortComplex.mk ρ π hρπ) hSE U₀ h₁ h₂ h₃ 1).hom.toAddMonoidHom) p)
    (primaryComponentMap
      (show TateDisc R 2 →+ TateDisc F 2 from
        (tateProfiniteMap R F ρ 2).hom.toAddMonoidHom) p)
    hpc
  rw [ladderMapG2OneDisc, ladderMapGrhoOnePrimaryDisc]
  refine exact_zsmul_right ((isUnit_one.neg).pow _) ?_
  exact hdual

end OnePrimaryLowerDisc

end TateCohomology
