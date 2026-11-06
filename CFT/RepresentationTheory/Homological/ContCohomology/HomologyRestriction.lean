/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Induced


/-!
# Homology-level restriction map and the homology Shapiro isomorphism

This file provides the *definitions-only* substrate for the degree `i ≤ -2`
homology-restriction bridge (`profinite-cohom-18-2-4-1-1-1-3-1`).  It mirrors, on
group *homology*, the Tate-Shapiro factorisation of the Tate restriction
`TateCohomology.tateRes` established in `CFT/Foundations/Shapiro.lean`
(`tateRes_eq_tateSh_comp`).

* `homologyCoindIso A K n` is the group-homology Shapiro isomorphism for the
  coinduced coefficients `Coind_K^G (Res^G_K A)`.  It is the homology analogue of
  the Tate Shapiro iso `TateCohomology.tateSh K (Rep.res K.subtype A) n`
  (`= tateCohomologyCoindIso`).
* `homologyRes A K n` is the homology-level restriction map
  `Hₙ(G, A) ⟶ Hₙ(K, A|_K)`, defined exactly as the homology analogue of the Tate
  factorisation `tateRes A K i = η_A ≫ (tateSh …).hom`.

No bridge/naturality proof is proved here (that is
`profinite-cohom-18-2-4-1-1-1-3-1-2`).

-- blueprint.tex foundations:shapiro (Prop 1.13) / foundations:tate-cor-res (Prop 1.20)
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

-- Route P (p15-finite-refactor-6-1): hypothesis binder [Fintype _] -> [Finite _].
-- The file-level `attribute [local instance] Fintype.ofFinite` of the source is not needed here:
-- every Mathlib API used below (`Rep.indCoindIso`, `groupHomology.indIso`) takes `[Finite _]` /
-- `[K.FiniteIndex]` hypotheses, which are synthesised from `[Finite G]` directly.

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (K : Subgroup G) (n : ℕ)

/-- **Homology Shapiro isomorphism for the coinduced restriction coefficients.**

For a finite group `G`, `A : Rep k G` and a subgroup `K ≤ G`, this is the
group-homology isomorphism
`Hₙ(G, Coind_K^G (Res^G_K A)) ≅ Hₙ(K, Res^G_K A)`.

It is the exact homology analogue of the Tate Shapiro iso
`TateCohomology.tateSh K (Rep.res K.subtype A) n` (`= tateCohomologyCoindIso`,
`restrictedTateComplexHomologyIso`; see `CFT/Foundations/Shapiro.lean`).

Reuse route (as in `TateCohomology.isZero_groupHomology_ind_top`): for finite `G`
the subgroup `K` has finite index, so Mathlib's `Rep.indCoindIso` identifies
`Coind_K^G` with `Ind_K^G`; then Mathlib's `groupHomology.indIso` (Shapiro's lemma
for group homology) gives `Hₙ(G, Ind_K^G(Res A)) ≅ Hₙ(K, Res A)`.

-- blueprint.tex foundations:shapiro (Prop 1.13) -/
noncomputable def homologyCoindIso :
    groupHomology (Rep.coind K.subtype (Rep.res K.subtype A)) n ≅
      groupHomology (Rep.res K.subtype A) n := by
  classical
  exact (groupHomology.functor k G n).mapIso
      (Rep.indCoindIso (Rep.res K.subtype A)).symm ≪≫
    groupHomology.indIso K (Rep.res K.subtype A) n

open Classical in
/-- **The inverse of `homologyCoindIso`** is the classical Shapiro leg: the inverse of
`groupHomology.indIso` followed by the change-of-coefficients map along
`Rep.indCoindIso : ind ≅ coind`.  This is the API consumers should use instead of unfolding
`homologyCoindIso` (whose composite is typed through `groupHomology.functor`). -/
lemma homologyCoindIso_inv :
    (homologyCoindIso A K n).inv
      = (groupHomology.indIso K (Rep.res K.subtype A) n).inv
        ≫ groupHomology.map (MonoidHom.id G) (Rep.indCoindIso (Rep.res K.subtype A)).hom n :=
  rfl

/-- **Homology-level restriction map** `Hₙ(G, A) ⟶ Hₙ(K, A|_K)`.

This is the exact homology analogue of the Tate factorisation
`tateRes A K i = (tateCohomologyFunctor i).map η_A ≫ (tateSh K (Res A) i).hom`
established by `TateCohomology.tateRes_eq_tateSh_comp` (Shapiro.lean), where
`η_A = (resCoindAdjunction k K.subtype).unit.app A : A ⟶ Coind_K^G (Res^G_K A)` is
the unit of the `Res ⊣ Coind` adjunction.  Here the coefficient map is realised on
group homology by `groupHomology.map (MonoidHom.id G) η_A n`, followed by the
homology Shapiro iso `homologyCoindIso`.

-- blueprint.tex foundations:tate-cor-res (Prop 1.20) -/
noncomputable def homologyRes :
    groupHomology A n ⟶ groupHomology (Rep.res K.subtype A) n :=
  groupHomology.map (MonoidHom.id G)
      ((Rep.resCoindAdjunction k K.subtype).unit.app A) n ≫
    (homologyCoindIso A K n).hom

-- A transparent composite of known maps
-- (`groupHomology.map id η_A n ≫ (homologyCoindIso A K n).hom`, no new data): tagged so
-- consumers' δ-squares do not need it unfolded at `.implicit` (seamcheck
-- `--assume` what-if on HomologyRestrictionDelta, `.lake/whatif1.json`: the `needs_ours` of
-- `homologyMackeyInvariantsSide_δ_naturality_tail_residual` loses `homologyRes`).  Standalone
-- `attribute` line so the `def`'s recorded signature stays byte-identical to the port source.
attribute [implicit_reducible] homologyRes

open Classical in
-- BUMP: Lean v4.35 flipped `backward.isDefEq.respectTransparency.types` to `true`; this proof
-- only unifies under the v4.31 default (see tasks/sources/bump-notes/bump-recon-homology-api.md).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Normal-form (Shapiro) factorisation of `homologyRes`.**

Rewrites `homologyRes` as "the `Res ⊣ Coind` unit transported to `Ind` via
`indCoindIso.inv`, applied on homology" followed by the Shapiro isomorphism
`groupHomology.indIso`.  This is the invariants-side reduction step consumed by
`corLayerCoeff_homology_transport_tail`.

-- The Shapiro `groupHomology.indIso` in the RHS and the one baked into
-- `homologyCoindIso` (compiled under the `classical` tactic) must synthesise the
-- SAME `DecidableEq G` / `DecidableRel (rightRel K)` instances, or the residual
-- `rfl` forces a kernel `whnf` of the enormous induced objects and times out.
-- Stating the lemma under `open Classical` makes both occurrences use the
-- `Classical.propDecidable`-derived instances, matching `homologyCoindIso`.
-- blueprint.tex foundations:tate-cor-res (Prop 1.20) -/
lemma homologyRes_eq_map_unit_indIso :
    homologyRes A K n
      = groupHomology.map (MonoidHom.id G)
          ((Rep.resCoindAdjunction k K.subtype).unit.app A
            ≫ (Rep.indCoindIso (Rep.res K.subtype A)).inv
            : A ⟶ Rep.ind K.subtype (Rep.res K.subtype A)) n
        ≫ (groupHomology.indIso K (Rep.res K.subtype A) n).hom := by
  classical
  rw [homologyRes, homologyCoindIso, groupHomology.map_id_comp, Category.assoc]
  -- Mathlib v4.36: the `simp only` now closes the goal; the former terminal `rfl` is redundant.
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
             groupHomology.functor_map]

end ContinuousCohomology
