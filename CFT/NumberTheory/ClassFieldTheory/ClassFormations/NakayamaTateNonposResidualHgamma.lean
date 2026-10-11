/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualCSideOrdinarySquare

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposResidualCollapse

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonpos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosResidualNTReconSpec

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatch


/-!
# Nonpos residual fundamental-class inflation compatibility `hgamma` at `q̄`

This module supplies deliverable
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-2-3-1`: the `i ≤ 0` **deflation**
fundamental-class compatibility hypothesis `hgamma` of the landed nonpos deflation
tool `nakayamaTatePontryaginEquiv_deflation_naturality`
(`FiniteNakayamaTatePontryaginNatDefl.lean`), specialised to `π = q̄ =
cofinalNonposReducedQuot V W hWV` and the CANONICAL residual layer cocycles used by
`residualNakayamaTatePontryaginEquiv`.

For the class module `C_V = Rep.quotientToInvariants (Rep.quotientToInvariants C V) N_V` over `Q_V`
with the
canonical residual fundamental cocycle `cofinalResidualCocycleLayer fm V`, and the
`(C)`-transported W-side canonical residual cocycle
`c' = classIsoCocycle (cofinalNonposResCCoeffIso C V W hWV hfix).symm
  (cofinalResidualCocycleLayer fm W)` on `Rep.res q̄ C_V`,

  `(tateSurjInflation q̄ C_V 2 (le_refl 2)).hom (tateClassOfCocycle C_V (…layer V))`
    `= (Nat.card ↥q̄.ker) • tateClassOfCocycle (Rep.res q̄ C_V) c'`.

## Structure (machine-checked reduction)

`cofinalNonposResidualHgamma` (the deliverable) is proved by a **lossy** reduction
to the strictly smaller ordinary-group-cohomology identity
`cofinalNonposResidualHgammaCore`:

  `(map q̄ (𝟙 (res q̄ C_V)) 2).hom (H2π C_V (…layer V))`
    `= (Nat.card ↥q̄.ker) • (H2π (res q̄ C_V)).hom c'`.

The reduction discharges — machine-checked — the entire Tate↔group comparison
layer: it unfolds `tateSurjInflation` into `groupCohomology.map` sandwiched by the
comparison isos `tateCohomologyIsoGroupCohomology`, cancels the source-end
comparison against `tateClassOfCocycle`, substitutes `CORE`, and pushes the
`Nat.card`-scalar back through the (`ℤ`-linear) target-end comparison iso.  What
remains (`CORE`) is the genuine mathematical content — the residual inflation of a
fundamental class equals `#ker q̄` times a fundamental class — deferred to the child
task `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-2-3-1-1`, which discharges it via
`cofinalNonposResOrdinarySquare` (step (3), landed) + `reciprocityLayer_inflGammaRel`
+ `classIsoCocycle_hcompat`.

CONSTRAINTS.  `ClassFormations`-local (no `CFT/Duality/` import).  No new axioms
(modulo the single child `sorry`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology
open ContinuousCohomology (IsFixedBy)

namespace ClassFieldTheory
-- Route P (p15-finite-refactor-8-5): Fintype hypothesis binders generalized to [Finite _];
-- enumerations needed by definition bodies / Mathlib APIs supplied locally via Fintype.ofFinite
-- (proof-irrelevance defeq).
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteNakayamaTateNonposResidualHgamma
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **Generic `H2π`-fold for a transported cocycle.**  For an iso `φ : C₁ ≅ C₂` of
`Γ`-representations and a `2`-cocycle `c` on `C₂`, pushing the transported cocycle
`classIsoCocycle φ.symm c` (a cocycle on `C₁`) forward along the coefficient iso
`φ` at the `H2π` level recovers `[c]`.  Stated abstractly (over opaque `C₁, C₂`) so
that the residual core never forces the whnf of the concrete `Rep.res q̄ C_V`. -/
-- blueprint.tex tn:splitting-module — H2π fold of a φ-transported cocycle
theorem H2π_map_classIsoCocycle {Γ : Type} [Group Γ] {C₁ C₂ : Rep ℤ Γ}
    (φ : C₁ ≅ C₂) (c : groupCohomology.cocycles₂ C₂) :
    (groupCohomology.map (MonoidHom.id Γ) φ.hom 2).hom
        ((groupCohomology.H2π C₁).hom (classIsoCocycle φ.symm c))
      = (groupCohomology.H2π C₂).hom c := by
  have hcls : (groupCohomology.H2π C₁).hom (classIsoCocycle φ.symm c)
      = (groupCohomology.map (MonoidHom.id Γ) φ.symm.hom 2).hom
          ((groupCohomology.H2π C₂).hom c) :=
    (groupCohomology.H2π_comp_map_apply (MonoidHom.id Γ) φ.symm.hom c).symm
  have hmor : groupCohomology.map (MonoidHom.id Γ) φ.symm.hom 2
        ≫ groupCohomology.map (MonoidHom.id Γ) φ.hom 2 = 𝟙 (groupCohomology C₂ 2) := by
    rw [← groupCohomology.map_id_comp, show (φ.symm.hom ≫ φ.hom) = 𝟙 C₂ from by simp,
      groupCohomology.map_id]
  rw [hcls, ← ModuleCat.comp_apply, hmor, ModuleCat.id_apply]

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Ordinary group-cohomology core of the nonpos residual `hgamma`** (child
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-2-3-1-1`).  The residual
quotient-of-quotient inflation `map q̄` carries the (`H2π`-representative of the)
canonical residual fundamental class of
`C_V = Rep.quotientToInvariants (Rep.quotientToInvariants C V) N_V` over
`Q_V` to `#ker q̄` times the (`H2π`-representative of the) `(C)`-transported W-side
canonical residual fundamental class on `Rep.res q̄ C_V`.

This is the genuine content of `cofinalNonposResidualHgamma`, stripped of every
Tate↔group comparison iso: proof route (child task) is
`cofinalNonposResOrdinarySquare` (step (3)) to identify `map q̄` with the honest
finite-layer `inflationMap hWV`, then `reciprocityLayer_inflGammaRel`
(`inf(γ) = #Δ·γ`) with the canonical reciprocity cocycles, and
`classIsoCocycle_hcompat` for the transported W-side class. -/
-- blueprint.tex eq:finrec-infl-gamma; cf:nakayama-tate-profinite (i ≤ 0)
-- (ordinary group-cohomology core of the residual hgamma)
-- Long proof (≈75 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  ≈15 lines re-enter the statement's instance context; the rest is
--   the six numbered steps of the docstring, each one application of a landed lemma
--   (`cofinalResidualLayer_collapse`, `cofinalNonposResOrdinarySquare`,
--   `infTransRelabel_injective`, `H2π_map_classIsoCocycle`) plus the finite index count (6a).
-- * Extract / fix a construction?  The index count `[V:W] = #ker q̄` (≈15 lines) is specific to
--   `cofinalNonposReducedQuot`; the general content (`relIndex_ker`, `comap_equiv_eq_map_symm'`)
--   is already Mathlib's.  No construction is wrong.
-- * Suboptimal or circular?  No; the injectivity of the two relabels reduces the goal directly.
theorem cofinalNonposResidualHgammaCore
    (C : Rep ℤ G) (fm : FormationModule C) (V W : OpenNormalSubgroup G)
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hfix : IsFixedBy C (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
    (groupCohomology.map (cofinalNonposReducedQuot V W hWV)
          (𝟙 (Rep.res (cofinalNonposReducedQuot V W hWV)
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))) 2).hom
        ((groupCohomology.H2π (Rep.quotientToInvariants (Rep.quotientToInvariants C
            (V : Subgroup G))
            ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).hom
          (cofinalResidualCocycleLayer fm V))
      = (Nat.card ↥(cofinalNonposReducedQuot V W hWV).ker)
          • (groupCohomology.H2π (Rep.res (cofinalNonposReducedQuot V W hWV)
              (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))).hom
              (classIsoCocycle (cofinalNonposResCCoeffIso C V W hWV hfix).symm
                (cofinalResidualCocycleLayer fm W)) := by
  classical
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
  have : Finite (G ⧸ (V : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (V : Subgroup G) V.isOpen
  let : Fintype (G ⧸ (V : Subgroup G)) := Fintype.ofFinite _
  have : Finite (G ⧸ (W : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (W : Subgroup G) W.isOpen
  let : Fintype (G ⧸ (W : Subgroup G)) := Fintype.ofFinite _
  set q := cofinalNonposReducedQuot V W hWV with hq
  set CV := Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
    ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))) with hCV
  set CW := Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
    ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))) with hCW
  set cV := cofinalResidualCocycleLayer fm V with hcV
  set cW := cofinalResidualCocycleLayer fm W with hcW
  set phi := cofinalNonposResCoeffIso C V W hWV hfix with hphi
  -- Step (1): the two Noether-III collapses (already proven, `Collapse.lean`).
  have hJVa := cofinalResidualLayer_collapse C fm V
  have hJWb := cofinalResidualLayer_collapse C fm W
  -- Step (2): the residual inflation square (step (3), landed).
  have hsq := cofinalNonposResOrdinarySquare C V W hWV hfix 2
  -- Step (3): `JW` is injective (`infTransRelabel_injective`, its own child).
  have hJW := infTransRelabel_injective C W 2
  -- Step (4): `P = map id φ.hom 2` is injective (iso on ordinary cohomology).
  have hP : Function.Injective
      ((groupCohomology.map (MonoidHom.id _) phi.hom 2 :
        groupCohomology (Rep.res q CV) 2 ⟶ groupCohomology CW 2)).hom := by
    have hcomp : (groupCohomology.map (MonoidHom.id _) phi.hom 2 :
          groupCohomology (Rep.res q CV) 2 ⟶ groupCohomology CW 2)
          ≫ (groupCohomology.map (MonoidHom.id _) phi.inv 2 :
            groupCohomology CW 2 ⟶ groupCohomology (Rep.res q CV) 2) = 𝟙 _ := by
      rw [← groupCohomology.map_id_comp, phi.hom_inv_id, groupCohomology.map_id]
    exact Function.LeftInverse.injective
      (g := (groupCohomology.map (MonoidHom.id _) phi.inv 2 :
        groupCohomology CW 2 ⟶ groupCohomology (Rep.res q CV) 2).hom)
      (fun x => by rw [← ModuleCat.comp_apply, hcomp, ModuleCat.id_apply])
  -- Step (5): the transported-class fold and bridge (via the abstract lemma).
  have hPrhs : (groupCohomology.map (MonoidHom.id _) phi.hom 2).hom
        (Nat.card ↥q.ker • (groupCohomology.H2π (Rep.res q CV)).hom
          (classIsoCocycle phi.symm cW))
      = Nat.card ↥q.ker • (groupCohomology.H2π CW).hom cW := by
    rw [map_nsmul, H2π_map_classIsoCocycle phi cW]
  -- Step (6): the fundamental-class inflation relation `inf(γ_V) = #ker q̄ · γ_W`.
  -- Step (6a): `[V:W] = #ker q̄`, a pure finite-group index computation.
  -- `N_W = N_V = ⊥` collapses `q̄` through `e := cofinalResidualQuotientEquiv W`
  -- to the honest base surjection, so `q̄.ker = (V/W ⊴ G/W).comap e`
  -- (`residualNonposHomKer_eq_comap`); pushing the count across the bijective `e`
  -- (`comap_equiv_eq_map_symm'` + `equivMapOfInjective`) lands on
  -- `Nat.card ↥(V.map (mk' W)) = [V:W]` (`relIndex_ker` + `ker_mk'`).
  have hcard : (W : Subgroup G).relIndex (V : Subgroup G) = Nat.card ↥q.ker := by
    have hkc : Nat.card ↥q.ker
        = Nat.card ↥(TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)) := by
      rw [hq, residualNonposHomKer_eq_comap V W hWV,
        Subgroup.comap_equiv_eq_map_symm' (cofinalResidualQuotientEquiv W)]
      exact (Nat.card_congr (Subgroup.equivMapOfInjective
        (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))
        (cofinalResidualQuotientEquiv W).symm.toMonoidHom
        (cofinalResidualQuotientEquiv W).symm.injective).toEquiv).symm
    rw [hkc]
    -- `quotOfQuot W V = V.map (mk' W)` (defeq); `Nat.card (V.map (mk' W)) = [V:W]`.
    rw [show TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)
          = (V : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)) from rfl,
      ← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  have hWV' : W.toOpenSubgroup ≤ V.toOpenSubgroup := hWV
  have hinfl : (ContinuousCohomology.inflationMap (A := C) hWV 2).hom
        (fundamentalClassLayer fm V.toOpenSubgroup)
      = Nat.card ↥q.ker • fundamentalClassLayer fm W.toOpenSubgroup := by
    rw [← hcard]
    exact inflationMap_fundamentalClassLayer fm V.toOpenSubgroup W.toOpenSubgroup hWV'
  -- Assemble via the generic injective cancellation.
  exact stripCancel _ _ _ _ _ hsq hJW hP _ _ _ _ _ _ hJVa hinfl hJWb hPrhs

omit [TotallyDisconnectedSpace G] in
/-- **Nonpos residual fundamental-class inflation compatibility `hgamma` at `q̄`**
(deliverable `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-2-3-1`).  The exact
`hgamma` hypothesis of `nakayamaTatePontryaginEquiv_deflation_naturality` at
`π = q̄ = cofinalNonposReducedQuot V W hWV`, for the CANONICAL residual layer
cocycles: the Tate inflation of the canonical residual fundamental class of
`C_V = Rep.quotientToInvariants (Rep.quotientToInvariants C V) N_V` equals `#ker q̄` times the
`(C)`-transported
W-side canonical residual fundamental class on `Rep.res q̄ C_V`.

Both cocycles are reciprocity-derived (canonical), so the unit is forced to `1`
(no `Classical.choose` unit to eliminate).  Proved by machine-checked reduction to
the ordinary group-cohomology `cofinalNonposResidualHgammaCore`. -/
-- blueprint.tex eq:finrec-infl-gamma; cf:nakayama-tate-profinite (i ≤ 0, deflation, canonical)
theorem cofinalNonposResidualHgamma
    (C : Rep ℤ G) (fm : FormationModule C) (V W : OpenNormalSubgroup G)
    (hWV : (W : Subgroup G) ≤ (V : Subgroup G)) (hfix : IsFixedBy C (V : Subgroup G))
    [Finite ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))]
    [Finite ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))] :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
    (tateSurjInflation (cofinalNonposReducedQuot V W hWV)
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
            ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) 2 (le_refl 2)).hom
        (tateClassOfCocycle _ (cofinalResidualCocycleLayer fm V))
      = (Nat.card ↥(cofinalNonposReducedQuot V W hWV).ker)
          • tateClassOfCocycle
              (Rep.res (cofinalNonposReducedQuot V W hWV)
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                  ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))
              (classIsoCocycle (cofinalNonposResCCoeffIso C V W hWV hfix).symm
                (cofinalResidualCocycleLayer fm W)) := by
  classical
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map (V).isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map (W).isNormal' _ (QuotientGroup.mk'_surjective _)
  have hcore := cofinalNonposResidualHgammaCore C fm V W hWV hfix
  set q := cofinalNonposReducedQuot V W hWV with hq
  set CV := Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
    ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))) with hCV
  set cV := cofinalResidualCocycleLayer fm V with hcV
  set c' := classIsoCocycle (cofinalNonposResCCoeffIso C V W hWV hfix).symm
    (cofinalResidualCocycleLayer fm W) with hc'
  -- Cancel the source-end comparison iso against `tateClassOfCocycle`.
  have hcancel : (tateCohomologyIsoGroupCohomology CV 2).hom.hom (tateClassOfCocycle CV cV)
      = (groupCohomology.H2π CV).hom cV := by
    rw [tateClassOfCocycle]
    simp
  -- `tateSurjInflation` at degree 2 is `map q̄` sandwiched by the comparison isos
  -- (its API lemma `tateSurjInflation_two`).
  have hdef : (tateSurjInflation q CV 2 (le_refl 2))
      = (tateCohomologyIsoGroupCohomology CV 2).hom
          ≫ groupCohomology.map q (𝟙 (Rep.res q CV)) 2
          ≫ (tateCohomologyIsoGroupCohomology (Rep.res q CV) 2).inv :=
    tateSurjInflation_two q CV
  rw [hdef]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hcancel, hcore, tateClassOfCocycle]
  exact map_nsmul _ _ _

end ClassFieldTheory
