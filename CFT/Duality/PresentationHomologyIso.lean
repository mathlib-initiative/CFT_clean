/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.DeflationLayerPreservation
import CFT.Duality.DeflNegHomologyMap
import CFT.Duality.DeflationCompatPairBridge
import CFT.Duality.TateNegHomologyIsoSc
import CFT.Duality.ThirdIsoReconcile
import CFT.ProfiniteCohomology.HomologyDualityChainIso

/-!
# Duality — presentation homology iso: `tateComplex Zⁱ/Bⁱ` model ≅ `truncHomComplex` model

This module builds the *presentation homology isomorphism* that reconciles the
two chain presentations of the negative-degree Tate cohomology of a finite layer
used downstream in `dual-3-2-2-2-1-3-3-2-1` (the deep deflation reconciliation):

* the concrete `tateComplex (coeffM …)` `Zⁱ/Bⁱ` short-complex model
  `finiteLayerQuot = finiteLayerSc.homology`, identified with the abstract layer
  `(tateCohomologyFunctor i).obj (coeffM …)` by
  `finiteLayerHomologyEquiv` (`CFT/Duality/FiniteLayerCompact.lean`); and
* the `truncHomComplex`-model homology, identified with the same abstract layer
  by `truncHomHomologyIso` (`CFT/ProfiniteCohomology/HomologyDualityChainIso.lean`),
  which is the presentation consumed by
  `deflCochain_homologyMap_eq_deflationTateNeg`.

Both presentations identify the *same* abstract object
`(tateCohomologyFunctor i).obj (Rep.quotientToInvariants (homRep A C) W)`, so the presentation
iso is their composite through that common object — this is a genuine reuse of
the two existing bridges, packaged as a single `AddEquiv` at the layer level so
that downstream naturality (`dual-3-2-2-2-1-3-3-2-1-2`) can transport chain-map
homology maps along it without motive failures.

## Degree bookkeeping

`deflCochain_homologyMap_eq_deflationTateNeg m` relates
`homologyMap (deflCochain) (m + 1)` to `deflationTateNeg (-(m + 3)) (m + 2)`, and
`truncHomHomologyIso W m` lives at homology degree `m + 1 ≥ 1` ↔ Tate degree
`-(m + 3)`.  To land on Tate degree `i = -(n + 1)` we need `-(m + 3) = -(n + 1)`,
i.e. `n = m + 2` (equivalently `m = n - 2`).  Hence the iso below, parametrised
directly by `m : ℕ`, covers exactly the honest range `n = m + 2 ≥ 2`
(`i = -(n+1) ≤ -3`... wait `i = -(m+3)`, so `i ≤ -3`).

**Edge case `n = 1` (`i = -2`).** For `n = 1` we would need `m + 1 = 0`, but the
`truncHomComplex` bridge `truncHomHomologyIso` is only defined/true in homology
degrees `≥ 1` (the naive `homology 0 ≅ Θ^{-2}` is *false* — the truncation
discards the boundary differential `X(1) → X(0)`, see
`truncHomHomologyToHomology`).  So the `i = -2` reconciliation cannot go through
this presentation iso and is handled separately; see the follow-up child task
`dual-3-2-2-2-1-3-3-2-1-1-1`.

Faithful to blueprint `profinite-cohom:homology-duality` /
`profinite-cohom:deflation-chain`.
-/

open CategoryTheory CFT.ProfiniteCohomology CFT.Foundations Rep

namespace CFT.Duality

universe u

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]

noncomputable instance instFintypeQuotONS (W : OpenNormalSubgroup G) :
    Fintype (G ⧸ (W : Subgroup G)) :=
  Fintype.ofFinite _

/-- **Presentation homology iso** (`dual-3-2-2-2-1-3-3-2-1-1`, first sublemma of
the deep deflation reconciliation).

For an open normal subgroup `W` and `m : ℕ` (Tate degree `i = -(m + 3)`,
homology degree `m + 1 ≥ 1`, i.e. `n = m + 2 ≥ 2`), the concrete `Zⁱ/Bⁱ`
short-complex model `finiteLayerQuot A C W (-(m + 3))` of the finite Tate layer
is additively equivalent to the `truncHomComplex`-model homology
`(truncHomComplex (Rep.quotientToInvariants (homRep A C) W)).homology (m + 1)`.

Both models identify the same abstract layer
`(tateCohomologyFunctor (-(m + 3))).obj (Rep.quotientToInvariants (homRep A C) W)`
(`coeffM A C W`), so the equivalence is the composite

  `finiteLayerHomologyEquiv⁻¹`  (`Zⁱ/Bⁱ → Θ^{-(m+3)}`)
    then `truncHomHomologyIso⁻¹`  (`Θ^{-(m+3)} → truncHom.homology (m+1)`),

a genuine reuse of the two existing presentation bridges. -/
-- blueprint.tex profinite-cohom:homology-duality + profinite-cohom:deflation-chain
-- (reconcile the tateComplex Zⁱ/Bⁱ layer model with the truncHomComplex model,
--  Tate degree -(m+3) = -(n+1), n = m+2 ≥ 2)
noncomputable def finiteLayerTruncHomIso (W : OpenNormalSubgroup G) (m : ℕ) :
    finiteLayerQuot A C W (-(m + 3 : ℤ))
      ≃+ (truncHomComplex
          (Rep.quotientToInvariants (homRep A C) (W : Subgroup G))).homology (m + 1) :=
  (finiteLayerHomologyEquiv A C W (-(m + 3 : ℤ))).symm.trans
    ((truncHomHomologyIso (Rep.quotientToInvariants (homRep A C) (W : Subgroup G))
      m).symm.toLinearEquiv.toAddEquiv)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] in
/-- Unfolding of `finiteLayerTruncHomIso` as the composite of the two
presentation bridges, for use in the downstream naturality transport
(`dual-3-2-2-2-1-3-3-2-1-2`). -/
theorem finiteLayerTruncHomIso_apply (W : OpenNormalSubgroup G) (m : ℕ)
    (x : finiteLayerQuot A C W (-(m + 3 : ℤ))) :
    finiteLayerTruncHomIso A C W m x
      = (truncHomHomologyIso (Rep.quotientToInvariants (homRep A C) (W : Subgroup G)) m).inv
          ((finiteLayerHomologyEquiv A C W (-(m + 3 : ℤ))).symm x) :=
  rfl

/-- **Degree-1 homology presentation bridge for the `i = -2` edge case**
(`dual-3-2-2-2-1-3-3-2-1-1-1-1`, first sublemma of the `i = -2` reconciliation).

The parent `finiteLayerTruncHomIso` goes through the `truncHomComplex` model,
which is only defined/true in homology degrees `≥ 1` (Tate degree `≤ -3`, i.e.
`n ≥ 2`).  For the edge case `i = -2` (`n = 1`) that bridge is unavailable, so we
land directly in `groupHomology` degree `1` via the modified-homology iso
`tateNegIsoHomology (-2) 1` (`Ĥ⁻² ≅ H₁`), bypassing `truncHomComplex` entirely.

Both the concrete `Zⁱ/Bⁱ` model `finiteLayerQuot A C W (-2)` and
`groupHomology (Rep.quotientToInvariants (homRep A C) W) 1` identify the same abstract finite
Tate layer `(tateCohomologyFunctor (-2)).obj (Rep.quotientToInvariants (homRep A C) W)`, so the
equivalence is the composite

  `finiteLayerHomologyEquiv⁻¹`  (`Z⁻²/B⁻² → Θ⁻²`)
    then `tateNegIsoHomology (-2) 1`  (`Θ⁻² ≅ H₁`),

a genuine reuse of the two existing bridges. -/
-- blueprint.tex profinite-cohom:homology-duality + profinite-cohom:homology
-- (i = -2 / n = 1 edge case: Zⁱ/Bⁱ layer model ≅ groupHomology degree 1 via Ĥ⁻² ≅ H₁)
noncomputable def finiteLayerNegTwoHomologyIso (W : OpenNormalSubgroup G) :
    finiteLayerQuot A C W (-2 : ℤ)
      ≃+ groupHomology (Rep.quotientToInvariants (homRep A C) (W : Subgroup G)) 1 :=
  (finiteLayerHomologyEquiv A C W (-2 : ℤ)).symm.trans
    ((tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) (W : Subgroup G)) (-2 : ℤ) 1
        (by norm_num)).toLinearEquiv.toAddEquiv)

section DeflNegScHomologyMap

variable {V U : OpenNormalSubgroup G}
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))

-- Membership in the double quotient `quotOfQuot V U` is decidable (finite group);
-- needed to state `deflCochain` over that subgroup. Classical instance suffices.
noncomputable instance instDecidablePredQuotOfQuot :
    DecidablePred (· ∈ Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G)) :=
  Classical.decPred _

/-- The homology map of a short-complex morphism depends only on its middle
component `τ₂`.  Local copy of the (private) generic helper in
`HomologyDualityChainIso`, reused here for the middle-`homMk` reindexing. -/
private lemma shortComplex_homologyMap_eq_of_τ₂
    {D : Type*} [Category D] [Limits.HasZeroMorphisms D]
    {S T : ShortComplex D} [S.HasHomology] [T.HasHomology] {φ ψ : S ⟶ T}
    (h : φ.τ₂ = ψ.τ₂) :
    ShortComplex.homologyMap φ = ShortComplex.homologyMap ψ := by
  have hc : ShortComplex.cyclesMap φ = ShortComplex.cyclesMap ψ := by
    rw [← cancel_mono T.iCycles, ShortComplex.cyclesMap_i, ShortComplex.cyclesMap_i, h]
  rw [← cancel_epi S.homologyπ, ShortComplex.homologyπ_naturality,
    ShortComplex.homologyπ_naturality, hc]

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] in
/-- **Step 1a: chainsMap reindexing** (`dual-3-2-2-2-1-3-3-2-1-2-1-1`).

The homology map of the middle `ShortComplex.homMk` appearing inside `deflNegSc`
(built from the negative-degree deflation term maps at Tate degrees
`-(m+3), -(m+2), -(m+1)`, between the `.sc'` short complexes of `tateComplex`)
equals the `homologyIsoSc'`-conjugation of `HomologicalComplex.homologyMap` of
`groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)` at degree `m+1`
on the `inhomogeneousChains` presentation.

Proof: `deflNegTermMap A C hVU (m+1) = (chainsMap …).f (m+1)` by definition, so the
middle `τ₂` of the `homMk` equals the `τ₂` of `(shortComplexFunctor' (down ℕ)
(m+2) (m+1) m).map (chainsMap …)`; with `shortComplex_homologyMap_eq_of_τ₂` this
identifies the two homology maps (the two `.sc'` short complexes coincide
definitionally because `tateComplex_d_neg` is `rfl`).  Then
`homologyIsoSc'_inv_comp_homologyMap` rewrites the short-complex homology map as
the `HomologicalComplex.homologyMap` of `chainsMap` conjugated by `homologyIsoSc'`. -/
-- blueprint.tex profinite-cohom:deflation-chain (middle homMk homology map =
-- chainsMap homology map, negative-degree reindexing via isoSc' naturality)
theorem deflNegSc_middle_homMk_homologyMap_eq (m : ℕ) :
    ShortComplex.homologyMap
        (ShortComplex.homMk
          (deflNegTermMap A C hVU (m + 1 + 1))
          (deflNegTermMap A C hVU (m + 1))
          (deflNegTermMap A C hVU m)
          (deflNegTermMap_comm_d_neg A C hVU (m + 1))
          (deflNegTermMap_comm_d_neg A C hVU m) :
            (tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).sc'
                (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1))
              ⟶ (tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).sc'
                (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1)))
      = ((groupHomology.inhomogeneousChains
              (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).homologyIsoSc'
            (m + 2) (m + 1) m (ChainComplex.prev ℕ (m + 1)) (ChainComplex.next_nat_succ m)).inv
          ≫ HomologicalComplex.homologyMap
              (groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)) (m + 1)
          ≫ ((groupHomology.inhomogeneousChains
                (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).homologyIsoSc'
            (m + 2) (m + 1) m (ChainComplex.prev ℕ (m + 1))
              (ChainComplex.next_nat_succ m)).hom := by
  have key :
      ShortComplex.homologyMap
        (ShortComplex.homMk
          (deflNegTermMap A C hVU (m + 1 + 1))
          (deflNegTermMap A C hVU (m + 1))
          (deflNegTermMap A C hVU m)
          (deflNegTermMap_comm_d_neg A C hVU (m + 1))
          (deflNegTermMap_comm_d_neg A C hVU m) :
            (tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).sc'
                (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1))
              ⟶ (tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).sc'
                (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1)))
        = ShortComplex.homologyMap
            ((HomologicalComplex.shortComplexFunctor' (ModuleCat ℤ) (ComplexShape.down ℕ)
              (m + 2) (m + 1) m).map
              (groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU))) :=
    shortComplex_homologyMap_eq_of_τ₂ rfl
  rw [key, ← Category.assoc,
    CFT.HomologicalAlgebra.homologyIsoSc'_inv_comp_homologyMap
      (groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU))
      (m + 2) (m + 1) m (ChainComplex.prev ℕ (m + 1)) (ChainComplex.next_nat_succ m),
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] in
/-- **Step 1b (packaged iso form): `tateNegIsoHomology` as the `homologyIsoSc'`
trans bridge** (`dual-3-2-2-2-1-3-3-2-1-2-1-3-1`).

For `W : OpenNormalSubgroup G` and `m : ℕ` (so `n = m + 1 ≥ 1`, Tate degree
`-(n+1) = -(m+2)`), the modified-homology iso
`tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) W) (-(m+2)) (m+1) _`
(`Ĥ⁻ᵐ⁻² ≅ H_{m+1}`) equals the composite of the two `homologyIsoSc'`
reindexing isos identifying `(tateComplex M).homology (-(m+2))` with
`(inhomogeneousChains M).homology (m+1) = groupHomology M (m+1)` through the
shared `.sc'` short complex (which coincide *definitionally* on the
negative-degree window `[-(m+3), -(m+2), -(m+1)] ↔ [m+2, m+1, m]`, cf.
`deflNegSc_middle_homMk_homologyMap_eq`).

Unlike the fully-symbolic form flagged as ill-typed in the parent notes of
`dual-3-2-2-2-1-3-3-2-1-2-1-2`, the `.succ`-decomposed statement here *does*
typecheck: with `n = m + 1` the two `sc'` short complexes are definitionally
equal, so the `≪≫` composite of the two `homologyIsoSc'` isos elaborates.  The
proof is the content of step 1b (relating this composite to
`ConnectData.homologyIsoNeg` via `restrictionHomologyIso`/`restrictionLEIso`);
it is deferred to the child task. -/
-- blueprint.tex profinite-cohom:homology (modified homology `Ĥₙ ≅ Θ^{-n-1}`;
--  ConnectData `homologyIsoNeg` = the two `homologyIsoSc'` reindexing isos)
theorem tateNegIsoHomology_eq_homologyIsoSc'_trans (W : OpenNormalSubgroup G) (m : ℕ) :
    tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) (W : Subgroup G))
        (-((↑(m + 1) : ℤ) + 1)) (m + 1) (by push_cast; ring)
      = (HomologicalComplex.homologyIsoSc'
            (tateComplex (Rep.quotientToInvariants (homRep A C) (W : Subgroup G)))
            (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1))
            (by rw [CochainComplex.prev]; push_cast; ring)
            (by rw [CochainComplex.next]; push_cast; ring))
        ≪≫ ((groupHomology.inhomogeneousChains
              (Rep.quotientToInvariants (homRep A C) (W : Subgroup G))).homologyIsoSc'
            (m + 2) (m + 1) m (ChainComplex.prev ℕ (m + 1))
              (ChainComplex.next_nat_succ m)).symm :=
  by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom]
  exact tateNegIsoHomology_hom_eq_homologyIsoSc'_comp'
    (Rep.quotientToInvariants (homRep A C) (W : Subgroup G)) m

-- The negative-degree, `OpenNormalSubgroup`-coerced `homologyIsoSc'`/`tateNegIsoHomology`
-- terms are large, and the final associativity normalisation crosses the
-- (definitional) `tateComplex.sc'` ↔ `inhomogeneousChains.sc'` object boundary, so
-- the closing `simp` needs relaxed transparency.
-- (maxHeartbeats override retired 2026-07: builds green at the 200000 default,
-- measured to pass even at 100000; hygiene-heartbeats-27-5.)
set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] in
/-- **Step 1 of the chainsMap-naturality identity** (`dual-3-2-2-2-1-3-3-2-1-2-1`).

The homology map induced by the concrete short-complex deflation morphism
`deflNegSc A C hVU n` (`n ≥ 1`, homology at Tate degree `-(n+1)`) equals—once the
source/target Tate-layer homologies are identified with the group-homology
objects via `tateNegIsoHomology` (`Ĥ⁻ⁿ⁻¹ ≅ Hₙ`)—the `HomologicalComplex.homologyMap`
of the underlying `groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)`
on the inhomogeneous chains, at homology degree `n`.

This is the term/chain-level reindexing identity: `deflNegSc` is
`isoSc'.hom ≫ ShortComplex.homMk (deflNegTermMap …) ≫ isoSc'.inv`
(`DeflationLayerPreservation.deflNegSc`), whose middle `.τ₂ = deflNegTermMap A C hVU n`
(`deflNegSc_τ₂`) is *definitionally* `(chainsMap …).f n` reindexed onto `tateComplex`
via `tateComplex.evalNeg` (`DeflationChainMapNeg.deflNegTermMap`).  The proof uses
`isoSc'` homology naturality (`homologyMap_comp_homologyIsoSc'_hom`) together with
`shortComplex_homologyMap_eq_of_τ₂` to pass from the `.sc`-model homology map to
the `HomologicalComplex.homologyMap` of the chain map, absorbing the negative-degree
reindexing `tateComplex.X (-(n+1)) = inhomogeneousChains.X n` and the
`homology degree n ↔ Tate degree -(n+1)` bookkeeping through the `ConnectData` bridge
`tateNegIsoHomology`. -/
-- blueprint.tex profinite-cohom:deflation-chain (deflNegSc homology map = chainsMap
-- homology map on tateComplex, negative-degree reindexing, n ≥ 1)
theorem deflNegSc_homologyMap_eq (n : ℕ) [NeZero n] :
    ShortComplex.homologyMap (deflNegSc A C hVU n)
      = (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
            (-(n + 1 : ℤ)) n (by ring)).hom
          ≫ HomologicalComplex.homologyMap
              (groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)) n
          ≫ (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))
            (-(n + 1 : ℤ)) n (by ring)).inv := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  -- Step: isoSc' functoriality split of `deflNegSc = isoSc'.hom ≫ homMk ≫ isoSc'.inv`.
  have hsplit :
      ShortComplex.homologyMap (deflNegSc A C hVU (m + 1))
        = ShortComplex.homologyMap
              (HomologicalComplex.isoSc'
                (tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)))
                (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1))
                (by rw [CochainComplex.prev]; push_cast; ring)
                (by rw [CochainComplex.next]; push_cast; ring)).hom
          ≫ ShortComplex.homologyMap
              (ShortComplex.homMk
                (deflNegTermMap A C hVU (m + 1 + 1))
                (deflNegTermMap A C hVU (m + 1))
                (deflNegTermMap A C hVU m)
                (deflNegTermMap_comm_d_neg A C hVU (m + 1))
                (deflNegTermMap_comm_d_neg A C hVU m) :
                  (tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).sc'
                      (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1))
                    ⟶ (tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).sc'
                      (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1)))
          ≫ ShortComplex.homologyMap
              (HomologicalComplex.isoSc'
                (tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)))
                (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1))
                (by rw [CochainComplex.prev]; push_cast; ring)
                (by rw [CochainComplex.next]; push_cast; ring)).inv := by
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    rfl
  rw [hsplit, deflNegSc_middle_homMk_homologyMap_eq A C hVU m,
    show ShortComplex.homologyMap
          (HomologicalComplex.isoSc'
            (tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)))
            (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1))
            (by rw [CochainComplex.prev]; push_cast; ring)
            (by rw [CochainComplex.next]; push_cast; ring)).hom
        = (HomologicalComplex.homologyIsoSc'
            (tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)))
            (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1))
            (by rw [CochainComplex.prev]; push_cast; ring)
            (by rw [CochainComplex.next]; push_cast; ring)).hom from rfl,
    show ShortComplex.homologyMap
          (HomologicalComplex.isoSc'
            (tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)))
            (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1))
            (by rw [CochainComplex.prev]; push_cast; ring)
            (by rw [CochainComplex.next]; push_cast; ring)).inv
        = (HomologicalComplex.homologyIsoSc'
            (tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)))
            (-((↑(m + 1) : ℤ) + 2)) (-((↑(m + 1) : ℤ) + 1)) (-((↑m : ℤ) + 1))
            (by rw [CochainComplex.prev]; push_cast; ring)
            (by rw [CochainComplex.next]; push_cast; ring)).inv from rfl,
    tateNegIsoHomology_eq_homologyIsoSc'_trans A C V m,
    tateNegIsoHomology_eq_homologyIsoSc'_trans A C U m]
  simp only [Nat.succ_eq_add_one, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
  simp only [Category.assoc]

-- The `tateNegIsoHomology` / `deflNegSc` homology terms in this negative-degree,
-- `OpenNormalSubgroup`-coerced context are large; the leg-cancellation `simp`
-- and the `deflNegSc_homologyMap_eq` rewrite use relaxed transparency.
-- (maxHeartbeats override retired 2026-07: builds green at the 200000 default,
-- measured to pass even at 100000; hygiene-heartbeats-27-5.)
set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] in
/-- **Degree-`n` naturality identity for the negative-degree deflation, landing
in `groupHomology`** (`dual-3-2-2-2-1-3-3-2-1-1-1-2-1`, the content-bearing
sub-lemma of the `i = -2` / `n = 1` assembly; stated for general `n ≥ 1`).

This is the `n = 1` analogue of the chainsMap-naturality identity
`dual-3-2-2-2-1-3-3-2-1-2`, but landing directly in `groupHomology` degree `n`
(bypassing `truncHomComplex`, which is undefined at homology degree `0`).

Transporting the concrete short-complex homology map
`ShortComplex.homologyMap (deflNegSc A C hVU n)` across the modified-homology
bridge `tateNegIsoHomology (-(n+1)) n` (`Ĥ⁻ⁿ⁻¹ ≅ Hₙ`) on source (`V`) and target
(`U`) yields exactly the induced map on group homology of the underlying
deflation chain map `groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)`
at homology degree `n` (`deflNegTermMap n = chainsMap.f n`).

Composing this with the already-established coefficient fold
`homologyMap_chainsMap_deflCoeffNeg` (`CFT/Duality/DeflNegHomologyMap.lean`),
which identifies that `chainsMap` homology map with
`deflationHomology (Rep.quotientToInvariants (homRep A C) V) (quotOfQuot V U) n` followed by the
third-isomorphism coefficient transport `groupHomology.map (infTransEquiv …)
(deflCoeffThird …) n`, gives the full deflation-on-homology identification the
`i = -2` assembly needs.

The `tateNegIsoHomology` legs here (`(-(n+1)) n`) are exactly the ones baked into
`finiteLayerNegTwoHomologyIso` at `n = 1` (`= finiteLayerHomologyEquiv⁻¹` then
`tateNegIsoHomology (-2) 1`), so once the `finiteLayerHomologyEquiv` naturality
leg is folded in by the assembly, this plugs directly into the `i = -2`
reconciliation.

Proof: `deflNegSc_homologyMap_eq n` rewrites the homology map as the
`tateNegIsoHomology`-conjugate of the underlying `chainsMap` homology map; the
outer conjugating `tateNegIsoHomology` legs then cancel (`Iso.inv_hom_id`).

We deliberately stop at the `chainsMap` homology map rather than folding in the
`deflationHomology` / `deflCoeffThird` transport in the *statement*: in this
`OpenNormalSubgroup`-coerced context, elaborating
`groupHomology.map (infTransEquiv …) (deflCoeffThird …)` diverges (`isDefEq`
blow-up), so that fold is supplied at the use site by the already-proven
`homologyMap_chainsMap_deflCoeffNeg`. -/
-- blueprint.tex profinite-cohom:deflation-chain + profinite-cohom:homology-duality
-- (deflNegSc homology map transported by tateNegIsoHomology onto groupHomology
--  degree n = the chainsMap homology map; deflationHomology fold via
--  homologyMap_chainsMap_deflCoeffNeg)
theorem deflNegSc_homologyMap_groupHomology_eq (n : ℕ) [NeZero n] :
    (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
          (-(n + 1 : ℤ)) n (by ring)).inv
        ≫ ShortComplex.homologyMap (deflNegSc A C hVU n)
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))
          (-(n + 1 : ℤ)) n (by ring)).hom
      = HomologicalComplex.homologyMap
          (groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)) n := by
  rw [deflNegSc_homologyMap_eq A C hVU n]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

-- The negative-degree `tateNegIsoHomology` / `deflNegSc` conjugation and the
-- `finiteLayerSc.homology ≡ tateCohomologyFunctor.obj` defeq are elaboration-heavy
-- here, so we relax transparency (as elsewhere in this module).
-- (maxHeartbeats override retired 2026-07: builds green at the 200000 default,
-- measured to pass even at 100000; hygiene-heartbeats-27-5.)
set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] in
/-- **Final glue of the `i = -2` (`n = 1`) deflation reconciliation**
(`dual-3-2-2-2-1-3-3-2-1-1-1-2-2`, the glue sublemma of the assembly
`dual-3-2-2-2-1-3-3-2-1-1-1-2`).

With `B := Rep.quotientToInvariants (homRep A C) V`, `P := quotOfQuot V U`, the concrete
short-complex homology map `ShortComplex.homologyMap (deflNegSc A C hVU 1)`
(a map `Ĥ⁻²(V) ⟶ Ĥ⁻²(U)`, definitionally the same objects as
`tateCohomologyFunctor (-2)`) equals the abstract negative-degree deflation
`deflationTateNeg B P (-2) 1` followed by the compatible-pair coefficient
transport `tateCohomologyIsoOfCompatiblePair (infTransEquiv …).symm
(infTransCoeffIso …) (-2)`.

Proof (the mechanical reduction ladder of the parent assembly): unfold
`deflationTateNeg` via `deflationTateNeg_eq`; the residual coefficient bridge
`deflCoeffThird_compatiblePair_bridge` (`…-2-2-1`) turns the
`tateNegIsoHomology (Rep.quotientToInvariants B P)`-leg + transport into
`groupHomology.map … (deflCoeffThird …) 1 ≫ tateNegIsoHomology D .inv`;
`homologyMap_chainsMap_deflCoeffNeg` folds `deflationHomology B P 1 ≫
groupHomology.map …` back into the underlying `chainsMap` homology map; and
`deflNegSc_homologyMap_groupHomology_eq` (`…-2-1`) identifies the
`tateNegIsoHomology B/D`-conjugate of that `chainsMap` map with
`homologyMap (deflNegSc A C hVU 1)`, so the two outer `tateNegIsoHomology` legs
cancel. -/
-- blueprint.tex profinite-cohom:deflation + profinite-cohom:homology-duality
-- (deflNegSc homology map = deflationTateNeg (-2) 1 ≫ compatible-pair transport, n = 1)
theorem deflNegSc_homologyMap_eq_deflationTateNeg :
    ShortComplex.homologyMap (deflNegSc A C hVU 1)
      = deflationTateNeg (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
            (Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G)) (-2 : ℤ) 1 (by norm_num)
          ≫ (Foundations.tateCohomologyIsoOfCompatiblePair
              (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G)
                hVU).symm
              (Foundations.infTransCoeffIso (homRep A C) (V : Subgroup G) (U : Subgroup G) hVU)
              (-2 : ℤ)).hom := by
  have : Fintype (Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G)) :=
    Fintype.ofFinite _
  -- The three landed ingredients, specialised to `n = 1`.
  have h1 : (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) (-2 : ℤ) 1
            (by norm_num)).inv
        ≫ ShortComplex.homologyMap (deflNegSc A C hVU 1)
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) (-2 : ℤ) 1
            (by norm_num)).hom
      = HomologicalComplex.homologyMap
          (groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)) 1 :=
    deflNegSc_homologyMap_groupHomology_eq A C hVU 1
  have h2 := homologyMap_chainsMap_deflCoeffNeg A C hVU 1
  have h4 := deflCoeffThird_compatiblePair_bridge A C hVU
  -- Solve for the concrete homology map: cancel the outer `tateNegIsoHomology` legs
  -- in `h1` (`Iso.hom_inv_id_assoc`).
  have key : ShortComplex.homologyMap (deflNegSc A C hVU 1)
      = (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) (-2 : ℤ) 1
            (by norm_num)).hom
        ≫ HomologicalComplex.homologyMap
            (groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)) 1
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) (-2 : ℤ) 1
            (by norm_num)).inv := by
    rw [← h1]
    simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- Run the reduction ladder: unfold `deflationTateNeg`, fold in `chainsMap`
  -- (`h2`), and close the coefficient bookkeeping with the bridge `h4`.
  rw [key, deflationTateNeg_eq, h2]
  simp only [Category.assoc]
  rw [h4]

-- Large negative-degree conjugation as elsewhere in this module; the
-- `-(↑m+3)` vs `-(↑(m+2)+1)` negative-int defeq needs relaxed transparency.
set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] in
/-- **Degree-general deflNegSc-side reduction** (`dual-3-2-2-2-1-3-3-2-1-2-3`,
general-degree analogue of `deflNegSc_homologyMap_eq_deflationTateNeg`).

For `n = m + 2 ≥ 2` (Tate degree `-(m+3)`), with `B := Rep.quotientToInvariants (homRep A C) V`,
`P := quotOfQuot V U`, the concrete short-complex homology map
`ShortComplex.homologyMap (deflNegSc A C hVU (m+2))` (a map
`Ĥ⁻ᵐ⁻³(V) ⟶ Ĥ⁻ᵐ⁻³(U)`) equals the abstract negative-degree deflation
`deflationTateNeg B P (-(m+3)) (m+2)` followed by the change-of-group Tate-layer
iso `deflThirdCompatIso A C hVU (m+2)` (the compatible-pair transport
`Ĥ⁻ᵐ⁻³((G/V)/(U/V)) ≅ Ĥ⁻ᵐ⁻³(G/U)`).

Same reduction ladder as the `n = 1` case, but with the general-degree
compatible-pair bridge `deflThirdCompatIso_hom_bridge`:
`deflNegSc_homologyMap_groupHomology_eq` cancels the outer `tateNegIsoHomology`
legs to expose the underlying `chainsMap` homology map;
`homologyMap_chainsMap_deflCoeffNeg` folds it into `deflationHomology B P (m+2)`
followed by the `deflCoeffThird` transport; and the compatible-pair bridge turns
that transport, conjugated by the `tateNegIsoHomology` legs, into
`deflThirdCompatIso`. -/
-- blueprint.tex profinite-cohom:deflation + profinite-cohom:homology-duality
-- (deflNegSc homology map = deflationTateNeg (-(m+3)) (m+2) ≫ compatible-pair transport)
theorem deflNegSc_homologyMap_eq_deflationTateNeg' (m : ℕ) :
    ShortComplex.homologyMap (deflNegSc A C hVU (m + 2))
      = deflationTateNeg (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
            (Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G))
            (-((m + 2 : ℕ) + 1 : ℤ)) (m + 2) rfl
          ≫ (deflThirdCompatIso A C hVU (m + 2)).hom := by
  have : Fintype (Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G)) :=
    Fintype.ofFinite _
  have : NeZero (m + 2) := ⟨by omega⟩
  have h1 := deflNegSc_homologyMap_groupHomology_eq A C hVU (m + 2)
  have h2 := homologyMap_chainsMap_deflCoeffNeg A C hVU (m + 2)
  have h4 := deflThirdCompatIso_hom_bridge A C hVU (m + 2)
  -- Solve `h1` for the concrete homology map (cancel the outer `tateNegIsoHomology`).
  have key : ShortComplex.homologyMap (deflNegSc A C hVU (m + 2))
      = (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
            (-((m + 2 : ℕ) + 1 : ℤ)) (m + 2) (by push_cast; ring)).hom
        ≫ HomologicalComplex.homologyMap
            (groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)) (m + 2)
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))
            (-((m + 2 : ℕ) + 1 : ℤ)) (m + 2) (by push_cast; ring)).inv := by
    rw [← h1]
    simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- Rearrange the general-degree compatible-pair bridge into the transport form.
  have h4' :
      groupHomology.map
        (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G)
          hVU).toMonoidHom
            (deflCoeffThird A C hVU) (m + 2)
          ≫ (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))
              (-((m + 2 : ℕ) + 1 : ℤ)) (m + 2) (by push_cast; ring)).inv
        = (tateNegIsoHomology
              ((Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).quotientToInvariants
                (Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G)))
              (-((m + 2 : ℕ) + 1 : ℤ)) (m + 2) (by push_cast; ring)).inv
            ≫ (deflThirdCompatIso A C hVU (m + 2)).hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact h4.symm
  rw [key, deflationTateNeg_eq, h2]
  simp only [Category.assoc]
  rw [h4']

-- Transparency relaxed for the cross-degree Tate defeq
-- (`-(↑(m+2)+1)` vs `-(↑m+3)`), as elsewhere in this module.
set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] in
/-- **Final assembly link** (`dual-3-2-2-2-1-3-3-2-1-2-3-2`): the concrete
`deflNegSc` short-complex homology map equals the `deflCochain`/`truncHomComplex`
presentation of the deflation, transported to `G/U` by the compatible-pair iso.

With `B := Rep.quotientToInvariants (homRep A C) V`, `P := quotOfQuot V U`, this connects the
degree-general `deflNegSc`-side reduction
`deflNegSc_homologyMap_eq_deflationTateNeg'` (deflation at Tate degree
`-(↑(m+2)+1)`) to the chain-level deflation cochain map read through the
homology–duality bridge `truncHomHomologyIso`
(`deflCochain_homologyMap_eq_deflationTateNeg`, at Tate degree `-(↑m+3)`). The
two Tate-degree spellings are only propositionally equal; they are
reconciled by the ambient relaxed-transparency defeq, applied once in term mode
(via `.trans`) so no `rw` motive re-checks the cross-degree junction. -/
-- blueprint.tex profinite-cohom:deflation-chain + profinite-cohom:homology-duality
-- (deflNegSc homology map = truncHom-presented deflation ≫ compatible-pair transport)
theorem deflNegSc_homologyMap_eq_deflCochain_transport (m : ℕ) :
    ShortComplex.homologyMap (deflNegSc A C hVU (m + 2))
      = ((truncHomHomologyIso (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) m).inv
            ≫ HomologicalComplex.homologyMap
                (deflCochain (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
                  (Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G))) (m + 1)
            ≫ (truncHomHomologyIso
                  (Rep.quotientToInvariants (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
                    (Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G))) m).hom)
          ≫ (deflThirdCompatIso A C hVU (m + 2)).hom := by
  have : NeZero (m + 2) := ⟨by omega⟩
  -- Apply the deflNegSc-side reduction in *term mode* via `.trans`, so the
  -- cross-degree defeq relating the concrete `finiteLayerSc.homology` typing to
  -- the `tateCohomology` typing is checked once here (by the elaborator, under
  -- the relaxed transparency set above) and is never re-checked by a `rw` motive
  -- (which would fail under `instances` transparency).
  refine (deflNegSc_homologyMap_eq_deflationTateNeg' A C hVU m).trans ?_
  -- Remaining goal: `deflationTateNeg (-(↑(m+2)+1)) ≫ compat = (three-term) ≫ compat`.
  -- The three-term composite equals `deflationTateNeg (-(↑m+3))` by the chain-level
  -- agreement lemma; post-composing with the compatible-pair transport and using
  -- the cross-degree defeq `-(↑(m+2)+1) = -(↑m+3)` closes the goal in term mode.
  exact (congrArg (· ≫ (deflThirdCompatIso A C hVU (m + 2)).hom)
    (deflCochain_homologyMap_eq_deflationTateNeg
      (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
      (Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G)) m)).symm

-- Transparency relaxed: the `m + 2` branch unfolds
-- `deflThirdCompatIso` and re-checks the heavy negative-int Tate-degree defeq
-- (`-(↑(m+2)+1)` vs `-(↑m+3)`) also present in the sublemmas consumed here.
set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] in
/-- **Final reconciliation** (`dual-3-2-2-2-1-3-3-2-1-3`, deliverable of parent
`dual-3-2-2-2-1-3-3-2-1`).

For every `n` with `NeZero n` (Tate degree `i = -(n+1) ≤ -2`), with
`B := Rep.quotientToInvariants (homRep A C) V`, `P := quotOfQuot V U`, the concrete short-complex
homology map `ShortComplex.homologyMap (deflNegSc A C hVU n)` equals the abstract
negative-degree deflation `deflationTateNeg B P (-(n+1)) n` followed by the
compatible-pair change-of-group Tate-layer iso
`tateCohomologyIsoOfCompatiblePair (infTransEquiv V U hVU).symm
(infTransCoeffIso (homRep A C) V U hVU) (-(n+1))`.

This unifies the two landed sublemmas: `deflNegSc_homologyMap_eq_deflationTateNeg`
(the `n = 1` case, whose target is already phrased with
`tateCohomologyIsoOfCompatiblePair`) and
`deflNegSc_homologyMap_eq_deflationTateNeg'` (the general `n = m + 2 ≥ 2` case,
whose target `deflThirdCompatIso A C hVU (m+2)` unfolds *definitionally* to the
same `tateCohomologyIsoOfCompatiblePair`).  This is exactly the statement the
parent `dual-3-2-2-2-1-3-3-2` consumes. -/
-- blueprint.tex profinite-cohom:deflation + profinite-cohom:homology-duality
-- (deflNegSc homology map = deflationTateNeg (-(n+1)) n ≫ compatible-pair transport, all n ≥ 1)
theorem deflNegSc_homologyMap_eq_deflationTateNeg_compatiblePair (n : ℕ) [NeZero n] :
    ShortComplex.homologyMap (deflNegSc A C hVU n)
      = deflationTateNeg (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
            (Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G))
            (-(n + 1 : ℤ)) n rfl
          ≫ (Foundations.tateCohomologyIsoOfCompatiblePair
              (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G)
                hVU).symm
              (Foundations.infTransCoeffIso (homRep A C) (V : Subgroup G)
                (U : Subgroup G) hVU)
              (-(n + 1 : ℤ))).hom := by
  obtain _ | _ | m := n
  · exact absurd rfl (NeZero.ne 0)
  · exact deflNegSc_homologyMap_eq_deflationTateNeg A C hVU
  · -- The general-degree side reduction, with `deflThirdCompatIso` unfolded to
    -- the underlying `tateCohomologyIsoOfCompatiblePair`.
    rw [deflNegSc_homologyMap_eq_deflationTateNeg' A C hVU m, deflThirdCompatIso]

end DeflNegScHomologyMap

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑A] in
/-- Unfolding of `finiteLayerNegTwoHomologyIso` as the composite of the two
bridges, for use in downstream naturality transport. -/
theorem finiteLayerNegTwoHomologyIso_apply (W : OpenNormalSubgroup G)
    (x : finiteLayerQuot A C W (-2 : ℤ)) :
    finiteLayerNegTwoHomologyIso A C W x
      = (tateNegIsoHomology (Rep.quotientToInvariants (homRep A C) (W : Subgroup G)) (-2 : ℤ) 1
            (by norm_num)).hom
          ((finiteLayerHomologyEquiv A C W (-2 : ℤ)).symm x) :=
  rfl

end CFT.Duality
