/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.CorLayerCoeffTransport
import CFT.ProfiniteCohomology.DeflationCompatiblePair
import CFT.ProfiniteCohomology.TateDeflationRestrictionFinite
import CFT.ProfiniteCohomology.Homology

/-!
# ℤ-Tate mirror of the coinvariants-side coefficient transport across `L`

This module builds the **ℤ-Tate level** analogue of the ℕ-graded coinvariants-side
coefficient transport `corLayerCoeffHomologyTransport`
(`CorLayerCoeffTransport.lean`), which is part (a) of the Route-D core
decomposition (task
`profinite-cohom-18-2-4-1-1-1-3-2-1-2-2-2-1-1-1-3-2-1-2-1-1-2-2-3-1-1`).

Fix `A : Rep k G`, `U ⊴ G` normal, `K ≤ G`, and write `C := Rep.res K.subtype A`,
`U' := U.subgroupOf K`, `Q := K ⧸ U'`, `L := corLayerSubgroup K U`,
`e := corLayerEquiv K U : Q ≃* L`.

The ℕ-graded transport (`corLayerCoeffHomologyTransport`) is the composite
`Hₙ(L, corLayerCoinvCoeff) → Hₙ(Q, C_{U'}) → Hₙ(Q, C^{U'})` built from the
`corLayerEquiv` relabel iso `groupHomologyIsoOfCompatiblePair` and the coefficient
norm `coeffNorm C U'`.  Its `.inv` and `.map` factors carry the coefficient-side
transport of the coefficient norm across `L`.

Here we mirror it degreewise at negative Tate degree `m = -(n+1)` (`n ≥ 1`):

* `tateCorLayerCoeffTransport A U K m` — the ℤ-Tate transport
  `Ĥᵐ(L, corLayerCoinvCoeff) → Ĥᵐ(Q, C^{U'})`, built from the ℤ-Tate relabel iso
  `tateCohomologyIsoOfCompatiblePair` and the ℤ-Tate coefficient map
  `(tateCohomologyFunctor m).map (coeffNorm C U')`.

* `tateCorLayerCoeffTransport_conj` — the reusable **ℕ↔ℤ conjugation identity**:
  the ℤ-Tate transport is the conjugate of the ℕ transport
  `corLayerCoeffHomologyTransport` by the degree-alignment iso
  `tateNegIsoHomology` (`Θᵐ ≅ Hₙ`, `TateCohomology.isoGroupHomology`), on both the
  source `L`-carrier and the target `Q`-carrier.

This is the load-bearing ℕ↔ℤ bridge for the coefficient-norm-plus-relabel factor.

The Shapiro *one-step-up* onto the induced module `(Ind_K C)_U` is then assembled:

* `tateIndIso` — the ℤ-Tate Shapiro iso (mirror of `groupHomology.indIso`),
  obtained by conjugating the ℕ Shapiro iso through `tateNegIsoHomology`.

* `tate_corLayerCoeff_transport_tail` — the reusable deliverable: the full
  ℤ-Tate chain `tateTransportTailPrefix ≫ tateIndIso.hom ≫
  tateCorLayerCoeffTransport` equals the ℕ↔ℤ conjugate of the proven ℕ Shapiro
  normal form `transportTailNormalForm` (i.e. of
  `corLayerCoeff_transport_tail_rhs_eq_normalForm`), landing `coeffNorm C U'` one
  Shapiro step up onto the induced module `(Ind_K C)_U`.

## Reuse

* `corLayerCoeffHomologyTransport` (`CorLayerCoeffTransport.lean`) — the ℕ transport.
* `corLayerCoinvCoeff` / `corLayerCoinvCompatIso` (`CoinvariantsIndCorLayer.lean`,
  `HomologyIndIsoCoinf.lean`).
* `coeffNorm` (`Deflation.lean`); `corLayerEquiv` (`CorestrictionLimit.lean`).
* `tateCohomologyIsoOfCompatiblePair` (`Foundations/TateGroupIso.lean`),
  `tateNegIsoHomology` / `groupHomology_map_eq_tateNegIsoHomology_conj`
  (`Homology.lean`), `tateNegIsoHomology_compatiblePair_naturality`
  (`DeflationCompatiblePair.lean`),
  `groupHomologyIsoOfCompatiblePair_inv_eq_map` (`TateDeflationRestrictionFinite.lean`).

-- blueprint.tex profinite-cohom:functor-limit (b)
-- (Route D, part (a): reusable ℤ-Tate one-step-up transport of coeffNorm)
-/

open CategoryTheory Rep CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so the statements below stay
-- defeq-interchangeable with the `Fintype.ofFinite _` spelling of the neighbouring modules.
private noncomputable local instance instFintypeOfFiniteTateCorLayerCoeffTransport (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite U] [DecidableEq (G ⧸ U)]
  (K : Subgroup G) [Finite K]

/-- **The ℤ-Tate coinvariants-side coefficient transport across `L`.**  The
negative-Tate-degree (`m = -(n+1)`) mirror of the ℕ-graded transport
`corLayerCoeffHomologyTransport`: from the `L`-Tate cohomology of the corLayer
coinvariants coefficient `corLayerCoinvCoeff A U K` to the `Q`-Tate cohomology of
the invariants coefficient `C^{U'} = Rep.quotientToInvariants C U'`, built from:

* the ℤ-Tate `corLayerEquiv` relabel iso
  `tateCohomologyIsoOfCompatiblePair (corLayerEquiv K U) (corLayerCoinvCompatIso A U K) m`,
  landing on `Ĥᵐ(Q, C_{U'})`;
* the ℤ-Tate coefficient map `(tateCohomologyFunctor m).map (coeffNorm C U')`.

The assertion that the composite (one Shapiro step up) is an isomorphism is the
homological Tate-acyclicity content deferred to part (b) (`…-2-2-3-1-2`); here we
only *build* the transport and identify it with the ℕ transport. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (ℤ-Tate coinvariants-side coefficient transport)
noncomputable def tateCorLayerCoeffTransport
    (m : ℤ) [Finite ↥(corLayerSubgroup K U)] [Finite (K ⧸ U.subgroupOf K)] :
    _root_.tateCohomology (corLayerCoinvCoeff A U K) m ⟶
      _root_.tateCohomology (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)) m :=
  (tateCohomologyIsoOfCompatiblePair (corLayerEquiv K U)
      (corLayerCoinvCompatIso A U K) m).hom
    ≫ (_root_.tateCohomologyFunctor m).map
        (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K))

omit [DecidableEq G] [Finite ↥U] [DecidableEq (G ⧸ U)] in
/-- **ℕ↔ℤ conjugation identity for the coinvariants-side coefficient transport.**
The ℤ-Tate transport `tateCorLayerCoeffTransport` is the conjugate, by the
degree-alignment homology-duality iso `tateNegIsoHomology` (`Θᵐ ≅ Hₙ`,
`m = -(n+1)`, `n ≥ 1`), of the ℕ-graded coinvariants-side transport, written here
in its primitive `groupHomology.map` normal form

    (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U) (corLayerCoinvCompatIso A U K) n).inv
      ≫ groupHomology.map (𝟙 (K ⧸ U')) (coeffNorm C U') n .

This ℕ factor is *definitionally* `corLayerCoeffHomologyTransport A U K n`
(whose body is `…inv ≫ (groupHomology.functor _).map (coeffNorm C U')`, and
`(functor).map = groupHomology.map (𝟙 _)`); it is stated in the primitive form
here so the lemma is self-contained and reusable without unfolding the def past
the `functor.map`/`groupHomology` coefficient-carrier seam.

Proof: the ℤ-Tate coefficient map descends to the ℕ coefficient map via
`groupHomology_map_eq_tateNegIsoHomology_conj`, and the ℤ-Tate relabel iso
descends to the ℕ compatible-pair relabel via
`tateNegIsoHomology_compatiblePair_naturality` together with
`groupHomologyIsoOfCompatiblePair_inv_eq_map`; assembling the two and cancelling
the intermediate `tateNegIsoHomology` inv–hom pair yields the identity. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (ℕ↔ℤ transport conjugation)
theorem tateCorLayerCoeffTransport_conj (n : ℕ) [NeZero n] (m : ℤ)
    (hmn : m = -((n : ℤ) + 1)) [Finite ↥(corLayerSubgroup K U)]
    [Finite (K ⧸ U.subgroupOf K)] :
    tateCorLayerCoeffTransport A U K m
      = (tateNegIsoHomology (corLayerCoinvCoeff A U K) m n hmn).hom
        ≫ ((groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
              (corLayerCoinvCompatIso A U K) n).inv
            ≫ groupHomology.map (MonoidHom.id (K ⧸ U.subgroupOf K))
                (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)) n)
        ≫ (tateNegIsoHomology
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)) m n hmn).inv := by
  -- Descend the ℕ coefficient map across `tateNegIsoHomology`.
  have hcoeff :
      groupHomology.map (MonoidHom.id (K ⧸ U.subgroupOf K))
          (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)) n
        = (tateNegIsoHomology
              (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K)) m n hmn).inv
          ≫ (_root_.tateCohomologyFunctor m).map
              (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K))
          ≫ (tateNegIsoHomology
              (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)) m n hmn).hom :=
    groupHomology_map_eq_tateNegIsoHomology_conj
      (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)) m n hmn
  -- The ℤ-Tate relabel iso descends to the compatible-pair `.inv` on ℕ homology.
  have hrel :
      (tateCohomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (corLayerCoinvCompatIso A U K) m).hom
          ≫ (tateNegIsoHomology
              (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K)) m n hmn).hom
        = (tateNegIsoHomology (corLayerCoinvCoeff A U K) m n hmn).hom
          ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
              (corLayerCoinvCompatIso A U K) n).inv := by
    rw [tateNegIsoHomology_compatiblePair_naturality (corLayerEquiv K U)
        (corLayerCoinvCompatIso A U K) m n hmn,
      groupHomologyIsoOfCompatiblePair_inv_eq_map]
  -- Assemble.
  rw [tateCorLayerCoeffTransport]
  rw [hcoeff]
  -- RHS: tnh_B.hom ≫ (gHIso.inv ≫ tnh_A.inv ≫ Θ.map ≫ tnh_fixed.hom) ≫ tnh_fixed.inv
  simp only [Category.assoc]
  rw [Iso.hom_inv_id, Category.comp_id]
  -- Now match the leading relabel factors via `hrel`.
  rw [← Category.assoc (tateNegIsoHomology (corLayerCoinvCoeff A U K) m n hmn).hom,
    ← hrel, Category.assoc, Iso.hom_inv_id_assoc]

set_option maxHeartbeats 400000 in
-- The (co)domain elaboration over the large induced/coinvariants objects is
-- expensive: the `quotientToCoinvariantsIndCorLayerIso.hom` codomain must be
-- `whnf`'d through the Tate complex of the induced module.  This is the ℤ-Tate
-- mirror of the ℕ `transportTailPrefix` (which itself carries a 400000 override);
-- the transport API does not package this `Rep`-level base-change seam.
/-- **The ℤ-Tate mirror of the shared coinvariants-side transport-tail prefix**
`transportTailPrefix`.  At negative Tate degree `m = -(n+1)` (`n ≥ 1`), the two
leading corestriction factors — the `U`-coinvariants image of the adjunction unit
`indUnitCoeff A K` followed by the cross-quotient base change
`quotientToCoinvariantsIndCorLayerIso` — transported to the ℤ-Tate level via the
coefficient functoriality of `tateCohomologyFunctor m`.

This is a pure coefficient-transport composite (no Shapiro `indIso`/Ind↔Coind
seam), so — like `tateCorLayerCoeffTransport` — it conjugates cleanly to the ℕ
prefix via `tateNegIsoHomology`; see `tateTransportTailPrefix_conj`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (ℤ-Tate transport-tail prefix)
noncomputable def tateTransportTailPrefix (m : ℤ) [Finite (G ⧸ U)] :
    _root_.tateCohomology ((Rep.quotientToCoinvariantsFunctor (k := k) U).obj A) m ⟶
      -- Codomain sealed to `corLayerShapiroCoeff A U K` (rfl-equal to the literal
      -- `Rep.ind …`), matching the sealed `transportTailPrefix` ℕ-level prefix so the
      -- ℤ↔ℕ conjugation cancellations fire structurally on the sealed core.
      _root_.tateCohomology (corLayerShapiroCoeff A U K) m :=
  (_root_.tateCohomologyFunctor m).map
      ((Rep.quotientToCoinvariantsFunctor (k := k) U).map (indUnitCoeff A K)
        ≫ (quotientToCoinvariantsIndCorLayerShapiroIsoSealed A U K).hom)

set_option maxHeartbeats 800000 in
-- The `htp` step (term-mode `Functor.map_comp` collapsing the ℕ prefix) forces a
-- `whnf` of the composite coefficient morphism's (co)domain over the large
-- induced/coinvariants objects — the same `Rep`-level base-change seam that costs
-- the def its 400000 override, paid again here on top of the two conj/naturality
-- rewrites.  The transport API does not package this base-change seam; measured
-- green at 800000 (400000 is insufficient: `whnf` timeout at the `map_comp` step).
omit [DecidableEq G] [Finite ↥U] [DecidableEq (G ⧸ U)] [Finite ↥K] in
/-- **ℕ↔ℤ conjugation identity for the transport-tail prefix.**  The ℤ-Tate
prefix `tateTransportTailPrefix` is the conjugate, by the degree-alignment
homology-duality iso `tateNegIsoHomology` (`Θᵐ ≅ Hₙ`, `m = -(n+1)`, `n ≥ 1`), of
the ℕ-graded prefix `transportTailPrefix` on both the source and target carriers.

Proof: collapse both `functor.map` composites into a single functorial image
(`Functor.map_comp`), so only ONE `tateNegIsoHomology` intermediate has to be
cancelled (avoiding the `functor.obj`/`quotientToCoinvariants` carrier-seam that
would appear if the two factors were conjugated separately); descend the ℕ
coefficient map via `groupHomology_map_eq_tateNegIsoHomology_conj`; cancel the
leading/trailing inv–hom pairs. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (ℕ↔ℤ prefix conjugation)
theorem tateTransportTailPrefix_conj (n : ℕ) [NeZero n] (m : ℤ)
    (hmn : m = -((n : ℤ) + 1)) [Finite (G ⧸ U)] :
    tateTransportTailPrefix A U K m
      = (tateNegIsoHomology
            ((Rep.quotientToCoinvariantsFunctor (k := k) U).obj A) m n hmn).hom
        ≫ transportTailPrefix A U K n
        ≫ (tateNegIsoHomology (corLayerShapiroCoeff A U K) m n hmn).inv := by
  -- Work with the single composite coefficient morphism `ψ := f ≫ g` (formed at
  -- the `Rep` level, where the `functor.obj`/`quotientToCoinvariants` intermediate
  -- carrier is resolved by defeq) so no intermediate `tateNegIsoHomology` seam
  -- appears.  The ℕ prefix `transportTailPrefix = F.map f ≫ F.map g` equals
  -- `F.map ψ` by functoriality: first unseal the base-change iso through its `rfl`-API
  -- lemmas (`…ShapiroIsoSealed_eq`, `…IsoSealed_eq`), then `map_comp` in term mode, so
  -- defeq resolves the Mathlib `functor.obj`/`quotientToCoinvariants` middle object.  The
  -- remaining declared seam is one delta of the deliberate seal `corLayerIndCoeff`.
  have htp : transportTailPrefix A U K n
      = (groupHomology.functor k (G ⧸ U) n).map
          ((Rep.quotientToCoinvariantsFunctor (k := k) U).map (indUnitCoeff A K)
            ≫ (quotientToCoinvariantsIndCorLayerShapiroIsoSealed A U K).hom) := by
    rw [quotientToCoinvariantsIndCorLayerShapiroIsoSealed_eq,
      quotientToCoinvariantsIndCorLayerIsoSealed_eq, transportTailPrefix]
    exact (Functor.map_comp _ _ _).symm
  rw [tateTransportTailPrefix, htp, groupHomology.functor_map,
    groupHomology_map_eq_tateNegIsoHomology_conj _ m n hmn]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The ℤ-Tate Shapiro isomorphism for the corLayer coinvariants coefficient.**
The negative-Tate-degree (`m = -(n+1)`, `n ≥ 1`) mirror of the ℕ-graded Shapiro
iso `groupHomology.indIso`, obtained by conjugating it through the
degree-alignment homology-duality iso `tateNegIsoHomology` (`Θᵐ ≅ Hₙ`) on both
the induced (`G⧸U`) carrier and the `L`-carrier.  Identifies the `G⧸U`-Tate
cohomology of the induced module `ind L.subtype (corLayerCoinvCoeff)` with the
`L`-Tate cohomology of `corLayerCoinvCoeff` one Shapiro step down.  This is the
one genuinely new ℤ-Tate factor (no ℕ-verbatim analogue): the ℕ stack applies
Shapiro on the IND side, so we transport `groupHomology.indIso` itself rather
than re-deriving it from the COIND-side `tateCohomologyCoindIso`. -/
-- blueprint.tex foundations:shapiro (Prop 1.13) (ℤ-Tate Shapiro iso via degree alignment)
noncomputable def tateIndIso (n : ℕ) [NeZero n] (m : ℤ) (hmn : m = -((n : ℤ) + 1))
    [Finite (G ⧸ U)] [Finite ↥(corLayerSubgroup K U)] :
    _root_.tateCohomology (corLayerShapiroCoeff A U K) m ≅
      _root_.tateCohomology (corLayerCoinvCoeff A U K) m :=
  tateNegIsoHomology (corLayerShapiroCoeff A U K) m n hmn
    ≪≫ groupHomology.indIso (corLayerSubgroup K U) (corLayerCoinvCoeff A U K) n
    ≪≫ (tateNegIsoHomology (corLayerCoinvCoeff A U K) m n hmn).symm

omit [DecidableEq G] [Finite ↥U] in
/-- **The reusable ℤ-Tate one-step-up transport of `coeffNorm`.**  At negative
Tate degree `m = -(n+1)` (`n ≥ 1`), the full ℤ-Tate Shapiro chain

    tateTransportTailPrefix ≫ tateIndIso.hom ≫ tateCorLayerCoeffTransport

(from `Ĥᵐ(G⧸U, A_U)` to `Ĥᵐ(Q, C^{U'})`, landing `coeffNorm C U'` one Shapiro
step up onto the induced module `(Ind_K C)_U`) equals the ℕ↔ℤ conjugate of the
already-proven ℕ Shapiro normal form `transportTailNormalForm`, i.e. of
`corLayerCoeff_transport_tail_rhs_eq_normalForm`.

This is the ℤ-Tate MIRROR of the ℕ identity
`transportTailPrefix ≫ (groupHomology.indIso …).hom ≫ corLayerCoeffHomologyTransport
= transportTailNormalForm` (`CorLayerCoeffTransport.lean`), conjugated up through
`tateNegIsoHomology`.  All three ℤ-Tate factors have ℕ↔ℤ conjugation identities
(`tateTransportTailPrefix_conj`, `tateIndIso` by construction,
`tateCorLayerCoeffTransport_conj`); the intermediate `tateNegIsoHomology` pairs
cancel and the middle ℕ chain closes by the proven ℕ normal form. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (reusable ℤ-Tate one-step-up transport)
theorem tate_corLayerCoeff_transport_tail (n : ℕ) [NeZero n] (m : ℤ)
    (hmn : m = -((n : ℤ) + 1)) [Finite (G ⧸ U)]
    [Finite ↥(corLayerSubgroup K U)] [Finite (K ⧸ U.subgroupOf K)] :
    tateTransportTailPrefix A U K m
        ≫ (tateIndIso A U K n m hmn).hom
        ≫ tateCorLayerCoeffTransport A U K m
      = (tateNegIsoHomology
            ((Rep.quotientToCoinvariantsFunctor (k := k) U).obj A) m n hmn).hom
        ≫ transportTailNormalForm A U K n
        ≫ (tateNegIsoHomology
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)) m n hmn).inv := by
  -- The middle ℕ chain, in the primitive `groupHomology.map` form produced by
  -- `tateCorLayerCoeffTransport_conj`, equals `transportTailNormalForm` by the
  -- proven ℕ normal form (bridging the primitive tail to
  -- `corLayerCoeffHomologyTransport` via `groupHomology.functor_map` and the
  -- subsingleton `Fintype` instances).
  have hmid :
      transportTailPrefix A U K n
          ≫ (groupHomology.indIso (corLayerSubgroup K U)
              (corLayerCoinvCoeff A U K) n).hom
          ≫ ((groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
                (corLayerCoinvCompatIso A U K) n).inv
              ≫ groupHomology.map (MonoidHom.id (K ⧸ U.subgroupOf K))
                  (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)) n)
        = transportTailNormalForm A U K n := by
    have hT := corLayerCoeff_transport_tail_rhs_eq_normalForm A U K n
    -- The primitive tail is `corLayerCoeffHomologyTransport` (defeq: its body is
    -- `gHIso.inv ≫ (functor).map coeffNorm`, and `functor.map = map (id)`).
    have htail :
        (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
              (corLayerCoinvCompatIso A U K) n).inv
            ≫ groupHomology.map (MonoidHom.id (K ⧸ U.subgroupOf K))
                (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)) n
          = corLayerCoeffHomologyTransport A U K n := by
      rw [corLayerCoeffHomologyTransport, groupHomology.functor_map]
    rw [htail]
    exact hT
  -- Assemble: conjugate each ℤ-Tate factor down to ℕ, cancel the intermediate
  -- `tateNegIsoHomology` inv–hom pairs, and close with `hmid`.
  rw [tateTransportTailPrefix_conj A U K n m hmn,
    tateCorLayerCoeffTransport_conj A U K n m hmn, tateIndIso, ← hmid]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

end CFT.ProfiniteCohomology
