/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroRestrictedResolutionComparisonDegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestriction

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionComparisonExplicit

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroNaturalityCoreComplete

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroGlueHomology

public import CFT.RepresentationTheory.Homological.ContCohomology.CompleteStandardHomIsoGroupHomologyChainRepr

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroCoeffAlignmentDegOneNaturalityPush

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyRestrictionShapiroCoeffAlignmentDegOneNaturalityPushMid

public import CFT.RepresentationTheory.Homological.ContCohomology.RestrictedOpHomDualityDegNegTwoChainRepr

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardHomIntertwiner


/-!
# Degree-1 coefficient-iso alignment: bar `indCoindIso` vs Tate `tateComplexCoindHomIso`/duality

This module is sub-piece **(b)** of the degree-`1` chain-level Shapiro/duality
coefficient alignment (parent
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1-4-1`, task
`profinite-cohom-18-2-4-1-1-1-3-1-2-1-3-1-1-4-1-2`).

Setting: a finite group `G`, a finite subgroup `K ≤ G`, `A : Rep k G`,
`C := Rep.res K.subtype A`.  The two Shapiro routes identify the same
`Ĥ⁻²(G, Coind_K^G C) ≅ H₁(K, C)` but through **different** coefficient
identifications of the degree-`1` term:

* the **bar route** uses Mathlib's `Rep.indCoindIso C` (packaged inside
  `homologyCoindIso`) and Shapiro's `groupHomology.indIso`, landing the class in
  the restricted-bar `coinvariantsTensor` homology
  `(restrictedBarResolution K).complex.coinvariantsTensorObj C).homology 1`;
* the **Tate route** uses the coinduced Tate/restricted-Hom bridge
  `tateComplexCoindHomIso C` followed by the greenfield restricted duality iso
  `restrictedOpHomDualityDegNegTwo A K`, landing the class in the positive-part
  restricted `coinvariantsTensor` homology
  `(completeStandardRestrictedPosResolution K).complex.coinvariantsTensorObj C).homology 1`.

Sub-piece **(a)**
(`HomologyRestrictionShapiroRestrictedResolutionComparisonDegOne.lean`) supplies
the identity-covering comparison map
`restrictedBarCompleteStandardComparisonMapDegOne A K` between these two landing
objects.  This file states the **coefficient-iso alignment** across that
comparison: the bar-side transport (via `homologyCoindIso` and the restricted-bar
`groupHomologyIso` presentation), pushed through the comparison map, agrees with
the raw Tate-side coefficient transport
`homologyMap (tateComplexCoindHomIso C).hom (-2) ≫ (restrictedOpHomDualityDegNegTwo A K).hom`.

This is the genuinely separable, class-independent "coefficient" content: it makes
NO reference to the standard-resolution Tate-Shapiro identification
(`tateCohomologyCoindIso` / `tateCohomologyIsoGroupHomology` of `C`) — that step is
supplied SEPARATELY by sibling `-3`
(`tateShapiro_completeStandard_presentation_deg_one_hom`) and consumed by the
assembly child `-4-1-3`.  Consequently the alignment here is NOT the degree-1
crux `homologyCoindIso_comp_tateNegIsoHomology` restated: the crux's right-hand
side carries the `C`-Tate-Shapiro composite, whereas the alignment's right-hand
side is the bare coefficient transport `tateComplexCoindHomIso ≫ duality`.

The assembly child `-4-1-3` pairs the alignment (b) below with sibling `-3`
(`tateShapiro_completeStandard_presentation_deg_one_hom`, the standard-resolution
Tate-Shapiro identification of `C`) to obtain the degree-1 two-class coincidence.

-- blueprint.tex foundations:shapiro (Prop. 1.13); foundations:restr-complete (Lemma 1.19);
-- foundations:tate-def (Def. 1.11)
-/

@[expose] public section

open CategoryTheory TateCohomology

namespace ContinuousCohomology

universe u

-- FACT-1 (finite-refactor): route every enumeration demand in this file
-- through the single canonical `Fintype.ofFinite` so raw Tate references match
-- the migrated [Finite]-parameterized upstream definitionally.  A named module-local
-- instance replaces `port-source`'s file-level `attribute [local instance] Fintype.ofFinite`
-- (PORT_STANDARD.md rule 1; plain deletion breaks eleven declarations).
noncomputable local instance instFintypeOfFiniteHRShapiroCoeffAlignDegOne (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
    (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

omit [Finite G] [DecidableEq G] in
/-- **Reduction handle for the residual coefficient core (degreewise tensor Shapiro transport).**

The bar-side inverse comparison iso `coinvariantsTensorResProjectiveResolutionIso S A P`
(the `ctrpri` factor inside `groupHomology.indIso`, whose `.inv` occurs in the LHS of the
degree-1 coefficient residual `indCoind_coeff_alignment_pos_deg_one_inner_module`) is, on the
nose, the degreewise Mathlib tensor Shapiro transport `Rep.coinvariantsTensorIndHom`: in each
degree `n` its `.inv` component equals `coinvariantsTensorIndHom S.subtype A (P.complex.X n)`
(true by `rfl`, since `coinvariantsTensorResProjectiveResolutionIso` is by definition
`NatIso.mapHomologicalComplex (coinvariantsTensorIndNatIso S.subtype A).symm _ |>.app _`, whose
inverse components are `(coinvariantsTensorIndNatIso ·).hom.app = coinvariantsTensorIndIso.hom`).

This exposes the LHS residual's coefficient content at the *generator* level via Mathlib
`coinvariantsTensorIndHom_mk_tmul_indVMk` (`⟦IndV.mk φ h x⟧ ⊗ y ↦ ⟦x ⊗ ρ(h) y⟧`,
`RepresentationTheory/Induced.lean`), which is the tensor-side companion to the coind Hom-side
per-term pairing `completeStandardTermHomTensorDualityEquiv_mk_tmul_single`
(`⟦x ⊗ single i (single g r)⟧ ↦ (dualHomChainsXEquiv B n).symm (single i (r • ρ(g⁻¹) x))`,
`CFT/Foundations/CompleteStandardTermHomTensorDuality.lean`).  The two are intertwined by the
canonical, twist-free adjunction bridge `Rep.resIndAdjunction_homEquiv_apply`
(`homEquiv f = resCoindHomEquiv f ≫ indCoindIso.inv`; unit/counit both `rfl`,
`RepresentationTheory/FiniteIndex.lean`).  This is the degreewise heart of the residual
mixed naturality square. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13)
theorem coinvariantsTensorResProjectiveResolutionIso_inv_f
    {S : Subgroup G} (B : Rep.{u} k ↥S) (P : ProjectiveResolution (Rep.trivial k G k)) (n : ℕ) :
    (groupHomology.coinvariantsTensorResProjectiveResolutionIso S B P).inv.f n
      = Rep.coinvariantsTensorIndHom S.subtype B (P.complex.X n) :=
  rfl

omit [DecidableEq G] [Finite ↥K] [DecidableEq ↥K] in
/-- **Reduction handle for the residual coefficient core (degreewise coind Hom transport).**

The RHS-side coind Hom-duality transport `resCompletionRcyInvG C` (the
`resCoindYonedaIso`-based chain map whose homology map `homologyMap (resCompletionRcyInvG C) (-2)`
is the sole `resCoindYonedaIso` input to the RHS of the degree-1 coefficient residual
`indCoind_coeff_alignment_pos_deg_one_inner_module`) acts, in each degree `n`, by the inverse
component of the `Res ⊣ Coind` hom-adjunction natural iso at the (op) degree-`n` term of the
complete standard `G`-resolution (true by `rfl`, since `resCompletionRcyInvG` is by definition
`(NatIso.mapHomologicalComplex (resCoindYonedaIso C) (down ℤ).symm).inv.app (X_G.complex.op)`,
whose degreewise components are the componentwise inverses of `resCoindYonedaIso`).

Paired with the committed tensor-side handle `coinvariantsTensorResProjectiveResolutionIso_inv_f`,
this pins BOTH endpoints of the residual mixed square at the *generator* level: the coind Hom
side is `Rep.resCoindHomEquiv`-transposition (`resCoindYonedaIso` degreewise, def
`CFT/Foundations/CompleteResolutionTateBridgeCoind.lean`), intertwined with the tensor side
`Rep.coinvariantsTensorIndHom` by the canonical twist-free `Rep.resIndAdjunction_homEquiv_apply`
(`homEquiv f = resCoindHomEquiv f ≫ indCoindIso.inv`; unit/counit both `rfl`). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
theorem resCompletionRcyInvG_f (n : ℤ) :
    (TateCohomology.resCompletionRcyInvG (H := K) (Rep.res K.subtype A)).f n
      = (resCoindYonedaIso (Rep.res K.subtype A)).inv.app
          ((HomologicalComplex.op (completeStandardResolution k G).complex).X n) :=
  rfl

/-- **`tateCohomologyIsoGroupHomology` peeled through the complete-standard Hom-complex iso.**

For any finite `Γ` and `M : Rep k Γ`, the Tate→group-homology comparison
`tateCohomologyIsoGroupHomology M (-2) 1` factors as the homology map of the
complete-standard Hom bridge `tateComplexStandardHomIso M` followed by
`completeStandardHomComplexIsoGroupHomology M`.  Proved for a *generic* small `M`
(so no whnf blow-up on the giant coinduced object at the use site), reused below
with `M := Coind_K^G C` to peel the LHS Tate-iso presentation layer.

-- blueprint.tex foundations:tate-def (Def. 1.11) -/
theorem tateCohomologyIsoGroupHomology_hom_eq_homologyMap_csHom
    {Γ : Type u} [Group Γ] [Finite Γ] [DecidableEq Γ] (M : Rep.{u} k Γ) :
    (tateCohomologyIsoGroupHomology M (-2) 1 (by norm_num)).hom
      = HomologicalComplex.homologyMap (tateComplexStandardHomIso M).hom (-2)
        ≫ (completeStandardHomComplexIsoGroupHomology M).hom := by
  rw [tateCohomologyIsoGroupHomology_eq]
  exact tateComplexStandardHomIso_homologyMap_eq_homologyIsoNeg M

open Classical in
/-- **Bar-side `groupHomologyIso` presentation peel (Peel #1), classical-instance form.**

For a subgroup `S ≤ G`, an `↥S`-representation `C`, an arbitrary projective
resolution `Q` of the trivial `↥S`-representation, and a chain map `φ` from the
restricted-bar resolution `(resFunctor S.subtype).mapProjectiveResolution
(barResolution k G)` to `Q` covering the identity augmentation, the restricted-bar
`groupHomologyIso`-inverse presentation of `H₁(↥S, C)` factors through the
`coinvariantsTensor`-image of `φ` followed by the `Q`-presentation inverse.

This is the change-of-resolution handle `groupHomologyIso_comparison_eq_homologyMap`
repackaged in `.inv/.inv` orientation.  It is elaborated under `open Classical`
so the `DecidableEq ↥S` baked into the `groupHomologyIso` factors matches the
`Classical.propDecidable`-derived instance carried by
`indIso_hom_eq_chainMap_comp_groupHomologyIso_inv_classical` inside
`indCoind_coeff_alignment_pos_deg_one_inner_module`; this is exactly the
instance-mismatch that blocks the non-classical form from `rw`-firing on the
bar-side factor there.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem barGroupHomologyIso_inv_peel_classical
    {G : Type u} [Group G] (S : Subgroup G) (C : Rep.{u} k ↥S)
    (Q : ProjectiveResolution (Rep.trivial k ↥S k))
    (φ : ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
          (Rep.barResolution k G)).complex ⟶ Q.complex)
    (comm : φ.f 0 ≫ Q.π.f 0
        = ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
            (Rep.barResolution k G)).π.f 0) :
    (groupHomologyIso C 1
        ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
          (Rep.barResolution k G))).inv
      = HomologicalComplex.homologyMap
          (((((Rep.coinvariantsTensor k ↥S).obj C).mapHomologicalComplex
              (ComplexShape.down ℕ)).map φ)) 1
        ≫ (groupHomologyIso C 1 Q).inv := by
  have hcmp := TateCohomology.groupHomologyIso_comparison_eq_homologyMap C
    ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution (Rep.barResolution k G)) Q φ comm 1
  rw [← hcmp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

open Classical in
/-- **`barGroupHomologyIso_inv_peel_classical`, comparison factor in FOLDED-codomain form
(technique 12 = kill-seam-at-source, task `…-3-1-2-1`).**  Identical to
`barGroupHomologyIso_inv_peel_classical` except the change-of-resolution comparison chain map
has its **codomain type ascribed to the folded abbrev** `Q.complex.coinvariantsTensorObj C`
(and its domain to `barC.coinvariantsTensorObj C`).  The ascription is a single *reducible*
`abbrev` unfold (`HomologicalComplex.coinvariantsTensorObj A P := ((coinvariantsTensor k G).obj
A).mapHomologicalComplex _).obj P`) — the SAME cheap defeq that makes
`have hdir1 : dom d = cod M := rfl` compile — so the whole equation is *defeq* to
`barGroupHomologyIso_inv_peel_classical` and is discharged by it as a term.  The point is purely
syntactic: `HomologicalComplex.homologyMap` reads its codomain object off the ascribed morphism
type, so with the folded ascription the fused factor `M`'s codomain becomes SYNTACTICALLY
`(Q.complex.coinvariantsTensorObj C).homology 1`, which is exactly
`dom (groupHomologyIso C 1 Q).inv`.
This seals the M/d object seam that blocked the outer-`d` cancel in
`indCoind_coeff_alignment_pos_deg_one_inner_module`: with `cod M` syntactically equal to `dom d`,
`congrArg d.hom` fires without a divergent giant-object `whnf`.

-- blueprint.tex foundations:shapiro (Prop. 1.13) -/
theorem barGroupHomologyIso_inv_peel_classical_folded
    {G : Type u} [Group G] (S : Subgroup G) (C : Rep.{u} k ↥S)
    (Q : ProjectiveResolution (Rep.trivial k ↥S k))
    (φ : ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
          (Rep.barResolution k G)).complex ⟶ Q.complex)
    (comm : φ.f 0 ≫ Q.π.f 0
        = ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
            (Rep.barResolution k G)).π.f 0) :
    (groupHomologyIso C 1
        ((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
          (Rep.barResolution k G))).inv
      = HomologicalComplex.homologyMap
          ((((((Rep.coinvariantsTensor k ↥S).obj C).mapHomologicalComplex
              (ComplexShape.down ℕ)).map φ) :
            (((Rep.resFunctor.{u} S.subtype).mapProjectiveResolution
                (Rep.barResolution k G)).complex).coinvariantsTensorObj C
              ⟶ Q.complex.coinvariantsTensorObj C)) 1
        ≫ (groupHomologyIso C 1 Q).inv :=
  barGroupHomologyIso_inv_peel_classical S C Q φ comm

/-- **`groupHomologyIso.inv` is `DecidableEq`-instance-irrelevant.**  Both endpoints of
`groupHomologyIso M n P` (the `P`-coinvariants-tensor homology and the abstract
`groupHomology M n`) are independent of the `DecidableEq Γ` instance, so the inverse iso is
the *same* morphism for any two such instances.  This is the homogeneous instance bridge that
cancels the `Classical.propDecidable`-baked bar-side `groupHomologyIso` factor against the
ambient section-instance one in `indCoind_coeff_alignment_pos_deg_one_inner_module`, avoiding
the documented `whnf` wall of an in-place `Subsingleton.elim` transport on the giant object. -/
theorem groupHomologyIso_inv_decEq_irrel {Γ : Type u} [Group Γ] (i₁ i₂ : DecidableEq Γ)
    (M : Rep.{u} k Γ) (n : ℕ) (P : ProjectiveResolution (Rep.trivial k Γ k)) :
    (@groupHomologyIso k Γ _ _ i₁ M n P).inv = (@groupHomologyIso k Γ _ _ i₂ M n P).inv := by
  rw [Subsingleton.elim i₁ i₂]

/-- **Element-level `ModuleCat` composition unfold (rfl helper).**
`(f ≫ g).hom x = g.hom (f.hom x)`
for `ModuleCat` morphisms.  Head-keyed `rw` target used to peel the leading/outer factors of the
degree-1 coefficient composite in `indCoind_coeff_alignment_pos_deg_one_inner_module` without a
divergent `whnf` of the giant coinduced homology object. -/
theorem moduleCat_comp_hom_apply {X Y Z : ModuleCat k} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).hom x = g.hom (f.hom x) := rfl

/-- Element-level `cyclesMap`/`iCycles` compatibility: `iCycles L i (cyclesMap f i w)
    = f.f i (iCycles K i w)`. -/
theorem cyclesMap_i_apply {ι : Type} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat.{u} k) c} (f : K ⟶ L) (i : ι) (w : (K.cycles i)) :
    (L.iCycles i).hom ((HomologicalComplex.cyclesMap f i).hom w)
      = (f.f i).hom ((K.iCycles i).hom w) := by
  have h := congrArg (fun m => (ModuleCat.Hom.hom m) w) (HomologicalComplex.cyclesMap_i f i)
  simpa only [moduleCat_comp_hom_apply] using h

-- BUMP: A.1 — `tateComplex`/`negTateCyclesIso` and `ProjectiveResolution.π.f 0` target seams
-- `[DecidableEq G']` is bound by `port-source`'s statement (sigdiff forbids dropping it), so the
-- `unusedDecidableInType` linter is silenced on this declaration only (TechDebt.md §12).
set_option linter.unusedDecidableInType false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Negative Tate cycles seam is trivial on the cycles inclusion.**
The cycles-level analogue of `TateCohomology.tateCyclesIsoPosOne_inv_iCycles`: since the
`tateComplex` agrees with the inhomogeneous *chains* in degrees `≤ -1` (they differ only at
the norm seam `d (-1) 0`), the general negative cycles iso `groupCohomology.negTateCyclesIso A n`
(`= restrictionCyclesIso.symm ≪≫ cyclesMapIso restrictionLEIso`) composed with the
inhomogeneous-chains cycles inclusion `iCycles n` is exactly the `tateComplex` cycles inclusion
`iCycles (Int.negSucc n)`.  This lets us push the outer `iCycles` past the `negTateCyclesIso`
Tate seam on BOTH sides of the degree-1 coefficient equality without a giant-object `whnf`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥ⁻ⁿ⁻¹ ≅ Hₙ`, cycles inclusion.
theorem negTateCyclesIso_hom_iCycles {G' : Type u} [Group G'] [Finite G'] [DecidableEq G']
    (A : Rep k G') (n : ℕ) [NeZero n] :
    (groupCohomology.negTateCyclesIso A n).hom ≫ (groupHomology.inhomogeneousChains A).iCycles n
      = (tateComplex A).iCycles (Int.negSucc n) := by
  rw [groupCohomology.negTateCyclesIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    HomologicalComplex.cyclesMapIso_hom, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.restrictionCyclesIso_inv_iCycles_assoc,
    CochainComplex.ConnectData.restrictionLEIso_hom_f]
  refine Eq.trans ?_ (Category.comp_id _)
  congr 1
  exact Iso.inv_hom_id _

-- `[DecidableEq G']` is bound by `port-source`'s statement: linter silenced here only (§12).
set_option linter.unusedDecidableInType false in
/-- Element form of `negTateCyclesIso_hom_iCycles`. -/
theorem negTateCyclesIso_hom_iCycles_apply {G' : Type u} [Group G'] [Finite G'] [DecidableEq G']
    (A : Rep k G') (n : ℕ) [NeZero n]
    (w : (tateComplex A).cycles (Int.negSucc n)) :
    ((groupHomology.inhomogeneousChains A).iCycles n).hom
        ((groupCohomology.negTateCyclesIso A n).hom.hom w)
      = ((tateComplex A).iCycles (Int.negSucc n)).hom w := by
  rw [← moduleCat_comp_hom_apply]
  exact congrArg (fun m => (ModuleCat.Hom.hom m) w) (negTateCyclesIso_hom_iCycles A n)

/-- **`groupHomology.map` in `homologyMap`-normal form (rfl helper, technique 12).**
`groupHomology.map f φ n = HomologicalComplex.homologyMap (groupHomology.chainsMap f φ) n`.
Since `groupHomology.map` is a Mathlib `abbrev` for exactly its right-hand side this is `rfl`,
but the two sides carry DIFFERENT syntactic types: the left is
`groupHomology A n ⟶ groupHomology B n` (the abbrev's ascribed type), the right is
`(inhomogeneousChains A).homology n ⟶ (inhomogeneousChains B).homology n`.  A head-keyed
`rw` with this lemma therefore reshapes a `groupHomology.map` factor so its endpoints become
SYNTACTICALLY `(inhomogeneousChains _).homology _`, sealing the `a/M` seam in
`indCoind_coeff_alignment_pos_deg_one_inner_module` without a divergent `whnf` of the giant
(co)induced object (the defeq is a single semireducible `δ` on `groupHomology`, never touching
`inhomogeneousChains`'s guts). -/
theorem groupHomology_map_eq_homologyMap_chainsMap
    {G' H' : Type u} [Group G'] [Group H']
    {A' : Rep k G'} {B' : Rep k H'} (f : G' →* H') (φ : A' ⟶ Rep.res f B') (n : ℕ) :
    groupHomology.map f φ n
      = HomologicalComplex.homologyMap (groupHomology.chainsMap f φ) n := rfl

omit [Finite G] [DecidableEq G] [Finite ↥K] in
/-- **RHS cycles-level descent of the positive-part `groupHomologyIso` presentation.**

The RHS trailing composite `groupHomology.π C 1 ≫ (groupHomologyIso C 1 pos).hom` of the
degree-1 coefficient residual (`C := Rep.res K.subtype A`, `pos :=
completeStandardRestrictedPosResolution K`) is pushed to the pure cycles level: it equals the
cycles map of the two-step comparison chain map
`(inhomogeneousChainsIso C).hom ≫ coinvariantsTensor.map ψ` (with `ψ` the canonical
`ProjectiveResolution.lift` comparison from the `↥K`-bar resolution to `pos`) followed by the
`homologyπ` of the positive-part restricted `coinvariantsTensor` complex.

Proof: `groupHomologyIso_comparison_eq_homologyMap` factors `(groupHomologyIso C 1 pos).hom` as
`(groupHomologyIso C 1 bar).hom ≫ homologyMap (coinvariantsTensor.map ψ) 1`; the bar factor is
`homologyMap (inhomogeneousChainsIso C).hom 1` (`groupHomologyIso_barResolution_hom`); fusing the
two `homologyMap`s and applying `homologyπ_naturality` lands both at cycles level.  This ELIMINATES
the `groupHomologyIso`/`groupHomology.π` homology-presentation layer from the residual RHS,
reducing the homology-level coefficient equation to a pure cycles-level (generator) equality. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13)
theorem groupHomologyπ_comp_groupHomologyIso_pos_hom_cyclesLevel :
    groupHomology.π (Rep.res K.subtype A) 1
        ≫ (groupHomologyIso (Rep.res K.subtype A) 1
            (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom
      = HomologicalComplex.cyclesMap
            ((groupHomology.inhomogeneousChainsIso (Rep.res K.subtype A)).hom
              ≫ (((Rep.coinvariantsTensor k ↥K).obj (Rep.res K.subtype A)).mapHomologicalComplex
                  (ComplexShape.down ℕ)).map
                (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k)) (Rep.barResolution k ↥K)
                  (completeStandardRestrictedPosResolution (k := k) (G := G) K))) 1
          ≫ ((completeStandardRestrictedPosResolution (k := k)
                (G := G) K).complex.coinvariantsTensorObj
              (Rep.res K.subtype A)).homologyπ 1 := by
  classical
  set C := Rep.res K.subtype A with hC
  set pos := completeStandardRestrictedPosResolution (k := k) (G := G) K with hpos
  set ψ := ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k)) (Rep.barResolution k ↥K) pos with hψ
  have commψ : ψ.f 0 ≫ pos.π.f 0 = (Rep.barResolution k ↥K).π.f 0 :=
    (ProjectiveResolution.lift_commutes_zero _ _ _).trans (Category.comp_id _)
  have h1 : (groupHomologyIso C 1 pos).hom
      = (groupHomologyIso C 1 (Rep.barResolution k ↥K)).hom
        ≫ HomologicalComplex.homologyMap
            ((((Rep.coinvariantsTensor k ↥K).obj C).mapHomologicalComplex
                (ComplexShape.down ℕ)).map ψ) 1 := by
    rw [← TateCohomology.groupHomologyIso_comparison_eq_homologyMap C (Rep.barResolution k ↥K)
        pos ψ commψ 1, Iso.hom_inv_id_assoc]
  rw [h1, TateCohomology.groupHomologyIso_barResolution_hom]
  change (groupHomology.inhomogeneousChains C).homologyπ 1
      ≫ HomologicalComplex.homologyMap (groupHomology.inhomogeneousChainsIso C).hom 1
      ≫ HomologicalComplex.homologyMap
          ((((Rep.coinvariantsTensor k ↥K).obj C).mapHomologicalComplex
            (ComplexShape.down ℕ)).map ψ) 1
    = _
  -- `erw` kept for the fold only: `rw` finds no `homologyMap _ ≫ homologyMap _` because its
  -- motive is ill-typed at `instances` (`ψ` is typed over `(Rep.barResolution k ↥K).complex`,
  -- the slot over Mathlib's bar-complex spelling); the naturality step is a plain `rw`.
  -- Re-tried (port-debt-…-alignmentdegone-1): `rw`, `rw` with both factors explicit, and
  -- naturality on each side separately all fail at this junction ("did not find an
  -- occurrence"); the statement itself composes the two spellings, so a crossing is intrinsic.
  erw [← HomologicalComplex.homologyMap_comp]
  rw [HomologicalComplex.homologyπ_naturality]
  rfl

omit [Finite G] [DecidableEq G] [Finite ↥K] in
/-- **STEP 2 recognition (lift-independent).**  The homology map of the fused RHS comparison
chain map `(inhomogeneousChainsIso C).hom ≫ coinvariantsTensor.map ψ` (with `ψ` the
`Classical.choice`-based `ProjectiveResolution.lift` from the `↥K`-bar resolution to the
positive-part restricted complete-standard resolution `pos`) equals the CANONICAL positive-part
presentation iso `(groupHomologyIso C 1 pos).hom` — a lift-INDEPENDENT identity (comparison-map
uniqueness up to homotopy is exactly what makes `homologyMap (coinvariantsTensor.map ψ) 1`
independent of ψ).  Proved at MORPHISM level (no giant-object element whnf) from the same
`groupHomologyIso_comparison_eq_homologyMap` / `groupHomologyIso_barResolution_hom`
factorisation used in `groupHomologyπ_comp_groupHomologyIso_pos_hom_cyclesLevel`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13)
theorem homologyMap_fused_eq_groupHomologyIso_pos :
    HomologicalComplex.homologyMap
        ((groupHomology.inhomogeneousChainsIso (Rep.res K.subtype A)).hom
          ≫ (((Rep.coinvariantsTensor k ↥K).obj (Rep.res K.subtype A)).mapHomologicalComplex
              (ComplexShape.down ℕ)).map
            (ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k)) (Rep.barResolution k ↥K)
              (completeStandardRestrictedPosResolution (k := k) (G := G) K))) 1
      = (groupHomologyIso (Rep.res K.subtype A) 1
          (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom := by
  classical
  set C := Rep.res K.subtype A with hC
  set pos := completeStandardRestrictedPosResolution (k := k) (G := G) K with hpos
  set ψ := ProjectiveResolution.lift (𝟙 (Rep.trivial k ↥K k)) (Rep.barResolution k ↥K) pos with hψ
  have commψ : ψ.f 0 ≫ pos.π.f 0 = (Rep.barResolution k ↥K).π.f 0 :=
    (ProjectiveResolution.lift_commutes_zero _ _ _).trans (Category.comp_id _)
  have h1 : (groupHomologyIso C 1 pos).hom
      = (groupHomologyIso C 1 (Rep.barResolution k ↥K)).hom
        ≫ HomologicalComplex.homologyMap
            ((((Rep.coinvariantsTensor k ↥K).obj C).mapHomologicalComplex
                (ComplexShape.down ℕ)).map ψ) 1 := by
    rw [← TateCohomology.groupHomologyIso_comparison_eq_homologyMap C (Rep.barResolution k ↥K)
        pos ψ commψ 1, Iso.hom_inv_id_assoc]
  rw [h1, TateCohomology.groupHomologyIso_barResolution_hom]
  -- `erw`: `rw` finds no `homologyMap _ ≫ homologyMap _` (motive ill-typed at `instances`:
  -- `ψ` is typed over `(Rep.barResolution k ↥K).complex`, the slot over Mathlib's bar complex).
  -- Same intrinsic junction as in `groupHomologyπ_comp_groupHomologyIso_pos_hom_cyclesLevel`.
  erw [← HomologicalComplex.homologyMap_comp]
  rfl

/-- **Inner Tate-Hom / bar-Shapiro coefficient compatibility (strictly-smaller residual).**

The strictly-smaller residual of `indCoind_coeff_alignment_pos_deg_one` after the
positive-part `groupHomologyIso` presentation layer + comparison iso are stripped
from both sides via the landed peel factorisation
`restrictedOpHomDualityDegNegTwo_hom_eq_peel_composite`.  It is the genuine
chain/module compatibility of the coinduced bar coefficient iso
(`homologyCoindIso`/`Rep.indCoindIso`, packaged with the Tate→group-homology
comparison `tateCohomologyIsoGroupHomology` of `Coind C`) with the coinduced
Tate/restricted-Hom bridge (`tateComplexCoindHomIso`) transported through
`homologyIsoOp` and the complete-standard Hom→group-homology iso
`completeStandardHomComplexIsoGroupHomology` of `C := Rep.res K.subtype A`.

CRITICAL — NON-CIRCULARITY: the RHS here is expressed via `homologyIsoOp ≫
completeStandardHomComplexIsoGroupHomology`, NOT via the seam factorisation
(`homologyMap tateComplexStandardHomIso.inv ≫ tateCohomologyIsoGroupHomology C`).
Do NOT close it by rewriting `completeStandardHomComplexIsoGroupHomology`/`homologyIsoOp`
into the seam and then applying `tateCohomologyCoindIso_hom_factors`: that
reintroduces the `C`-side Tate–Shapiro composite and collapses to the degree-1
crux `homologyCoindIso_comp_tateNegIsoHomology` (CIRCULAR, forbidden — our task
descends transitively from that crux).  This must be proved at the chain/module
level, exploiting the `Res ⊣ Coind`/`Ind` coefficient bridge
`Rep.resIndAdjunction_homEquiv_apply` linking `resCoindHomEquiv` (Tate coefficient
duality, in `tateComplexCoindHomIso`) with `indCoindIso` (bar coefficient iso, in
`homologyCoindIso`).

-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:restr-complete (Lemma 1.19) -/
theorem indCoind_coeff_alignment_pos_deg_one_inner_module
    (v : (completeStandardHomComplex
        (Rep.coind K.subtype (Rep.res K.subtype A))).homology (-2 : ℤ)) :
    (homologyCoindIso A K 1).hom.hom
        ((completeStandardHomComplexIsoGroupHomology
            (Rep.coind K.subtype (Rep.res K.subtype A))).hom.hom v)
      = (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom.hom
          ((CompleteResolution.homologyIsoOp
              ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
              (completeStandardResolutionRestricted (k := k) K)
              (completeStandardResolution k ↥K) (-2)).hom.hom
            ((HomologicalComplex.homologyMap
                ((NatIso.mapHomologicalComplex (resCoindYonedaIso (Rep.res K.subtype A))
                    (ComplexShape.down ℤ).symm).app
                  ((completeStandardResolution k G).complex.op)).inv (-2)).hom v)) := by
  -- Length (rule 7): ~30 tactic lines, the rest commentary.  Necessary: every step must keep
  -- the giant coind `Hom`-complex out of `whnf` (hence the hypothesis-side peel and the
  -- `convert`).  Extraction: `hii` (indIso does not depend on the `DecidableEq` instance) is
  -- general but one line; the real fix is a construction one — `homologyCoindIso` bakes the
  -- classical instance (`open Classical`) — out of scope for a port.  Strategy: morphism-level
  -- splice of the Foundations intertwiner; not circular (the crux is never used).
  -- **Morphism-level intertwiner splice (operator route, `p15-degree-one-anchor-1-4-1`).**
  -- The revived Foundations morphism-level naturality theorem
  -- `completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda` (a machine-checked
  -- lossy reduction bottoming out in the generator duality `p15-degree-one-anchor-1-4-1-4`)
  -- states this alignment at MORPHISM level.  The only GIANT object (the coind `Hom`-complex
  -- over `completeStandardResolution k G`) sits inside `homologyMap (resCompletionRcyInvG C) (-2)`,
  -- which occurs in the goal ONLY as the atomic innermost subterm `(homologyMap … (-2)).hom v`.
  -- We rearrange the intertwiner at MORPHISM level (all other factors — `csC`, `indIso`,
  -- `homologyIsoOp` — are MODERATE homology objects), `rw` the resulting formula into that atom,
  -- and cancel the moderate iso pairs; the ℤ giant-object `whnf` wall is never triggered.
  have hint :=
    TateCohomology.completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda A K
  -- hint : csC(Coind).hom ≫ groupHomology.map (id) indCoindIso.inv 1 ≫ (indIso K C 1).hom
  --          = homologyMap (resCompletionRcyInvG C) (-2) ≫ homologyIsoOp.hom ≫ csC(C).hom
  -- Align transport-map spelling on the goal (`.app.inv` → `.inv.app`, definitional `Iso.app_inv`).
  rw [Iso.app_inv]
  -- Rewrite `hint`'s giant `homologyMap (resCompletionRcyInvG C) (-2)` into the same `.inv.app`
  -- spelling the (already `Iso.app_inv`-aligned) goal now carries.
  unfold TateCohomology.resCompletionRcyInvG at hint
  set f := HomologicalComplex.homologyMap
      ((NatIso.mapHomologicalComplex (resCoindYonedaIso (Rep.res K.subtype A))
            (ComplexShape.down ℤ).symm).inv.app
        (HomologicalComplex.op (completeStandardResolution k G).complex)) (-2) with hf
  -- hint : csC(Coind).hom ≫ gmap ≫ indIso.hom = f ≫ homologyIsoOp.hom ≫ csC(C).hom
  -- Apply `hint` to `v` and unfold the `csC(Coind)`-led LHS ON THE HYPOTHESIS.  Crucially, a
  -- `csC(Coind)`-led (giant-domain) `.hom v` application refuses to unfold IN A GOAL (`kabstract`
  -- reports the abstracted motive as not type-correct at `instances` transparency / stalls `whnf`),
  -- but the very same `rw [moduleCat_comp_hom_apply]` fires cleanly on a hypothesis — so all
  -- giant-object manipulation is kept out of the goal.
  have HIntL := congrArg (fun m => (ModuleCat.Hom.hom m) v) hint
  rw [moduleCat_comp_hom_apply, moduleCat_comp_hom_apply] at HIntL
  -- HIntL : indIso_s.hom (gmap (csC(Coind).hom v)) = (f ≫ homologyIsoOp.hom ≫ csC(C).hom).hom v
  -- Unfold the goal's LHS (the composite there is `gmap`-led — moderate — so it unfolds in the
  -- goal) via `homologyCoindIso_hom` (`open Classical`: bakes the `Classical` `DecidableEq G`
  -- instance in `indIso`), then reconcile that instance with `hint`'s ambient section instance by
  -- `Subsingleton.elim`.
  rw [homologyCoindIso_hom, moduleCat_comp_hom_apply]
  have hii : ∀ i : DecidableEq G,
      (@groupHomology.indIso k G _ _ K i (Rep.res K.subtype A) 1).hom
      = (groupHomology.indIso K (Rep.res K.subtype A) 1).hom := fun i =>
    congrArg (fun j => (@groupHomology.indIso k G _ _ K j (Rep.res K.subtype A) 1).hom)
      (Subsingleton.elim i _)
  rw [hii]
  -- Goal : indIso_s.hom (gmap (csC(Coind).hom v)) = csC(C).hom (homologyIsoOp.hom (f.hom v)).
  -- `HIntL`'s LHS is (syntactically) this goal's LHS.  The terminal step (S25 resolution of the
  -- documented ℤ giant-object `whnf` wall): the wall is NOT the `f`-led composite peel — that peel
  --   (f ≫ homologyIsoOp.hom ≫ csC(C).hom).hom v = csC(C).hom (homologyIsoOp.hom (f.hom v))
  -- is a plain `rfl` (`hpeel` below, machine-checked cheaply).  The wall was the FINAL match of
  -- `HIntL.trans hpeel` against the goal: they are SYNTACTICALLY IDENTICAL in pretty-print but
  -- differ in a hidden `DecidableEq G` instance inside `groupHomology.indIso` (the
  -- `homologyCoindIso` side bakes the `classical` instance; the intertwiner side carries the
  -- ambient section instance).  A term-mode `exact`/`rfl` reconciling that instance re-forces the
  -- giant coind `Hom`-complex-object identification (divergent even at 800000 hb).  `convert …
  -- using 6` descends the identical congruence spine to the instance leaf and closes it by proof
  -- irrelevance WITHOUT the giant `whnf` — the whole theorem then elaborates within the DEFAULT
  -- heartbeat budget.
  have hpeel : (f ≫ (CompleteResolution.homologyIsoOp
              ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
              (completeStandardResolutionRestricted (k := k) K)
              (completeStandardResolution k ↥K) (-2)).hom
            ≫ (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom).hom v
      = (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom.hom
          ((CompleteResolution.homologyIsoOp
              ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
              (completeStandardResolutionRestricted (k := k) K)
              (completeStandardResolution k ↥K) (-2)).hom.hom (f.hom v)) := rfl
  have final := HIntL.trans hpeel
  convert final using 6

-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:restr-complete (Lemma 1.19)
theorem indCoind_coeff_alignment_pos_deg_one_inner
    (w' : _root_.tateCohomology (Rep.coind K.subtype (Rep.res K.subtype A)) (-2)) :
    (homologyCoindIso A K 1).hom.hom
        ((tateCohomologyIsoGroupHomology
            (Rep.coind K.subtype (Rep.res K.subtype A)) (-2) 1 (by norm_num)).hom.hom w')
      = (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom.hom
          ((CompleteResolution.homologyIsoOp
              ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
              (completeStandardResolutionRestricted (k := k) K)
              (completeStandardResolution k ↥K) (-2)).hom.hom
            ((HomologicalComplex.homologyMap
                (tateComplexCoindHomIso (Rep.res K.subtype A)).hom (-2)).hom w')) := by
  -- Length (rule 7): ~30 tactic lines, the rest commentary.  Necessary: both Tate-iso
  -- presentation layers are peeled at element level with small motives (no morphism-level
  -- `kabstract` over the seam objects).  Extraction: `hL` is already a lemma
  -- (`tateCohomologyIsoGroupHomology_hom_eq_homologyMap_csHom`); `hdef`/`hR` are the one-use
  -- unfolding of `tateComplexCoindHomIso`.  Strategy: reduces to `…_inner_module`; not circular.
  -- **Machine-checked lossy reduction (peels both Tate-iso presentation layers).**
  -- LHS: the Tate→group-homology comparison of `Coind C` factors through the
  -- complete-standard Hom-complex iso (sorry-free, via
  -- `tateComplexStandardHomIso_homologyMap_eq_homologyIsoNeg`):
  --   `tateCohomologyIsoGroupHomology (Coind C) (-2) 1`
  --     = homologyMap (tateComplexStandardHomIso (Coind C)).hom (-2)
  --         ≫ (completeStandardHomComplexIsoGroupHomology (Coind C)).hom.
  -- RHS: `tateComplexCoindHomIso C` is by definition
  --   `tateComplexStandardHomIso (Coind C) ≪≫ (resCoindYonedaIso-bridge).symm`,
  -- so its homology map splits as the same leading factor followed by the
  -- `resCoindYonedaIso` bridge homology map.  Both sides then carry the common
  -- leading factor `homologyMap (tateComplexStandardHomIso (Coind C)).hom (-2)`
  -- applied to `w'`; abstracting that image as `v` leaves the strictly-smaller
  -- module-level compatibility `indCoind_coeff_alignment_pos_deg_one_inner_module`,
  -- which no longer mentions `tateCohomologyIsoGroupHomology` or
  -- `tateComplexCoindHomIso`.  This peel does NOT use the seam factorisation
  -- (`homologyMap tateComplexStandardHomIso.inv ≫ tateCohomologyIsoGroupHomology C`),
  -- so the forbidden `C`-side Tate–Shapiro composite is never reintroduced.
  have hL := tateCohomologyIsoGroupHomology_hom_eq_homologyMap_csHom
    (k := k) (Rep.coind K.subtype (Rep.res K.subtype A))
  -- `tateComplexCoindHomIso = tateComplexStandardHomIso (Coind C) ≪≫ (bridge).symm` by
  -- definition, so its `.hom` splits definitionally (`rfl`) as the composite below;
  -- passing through the `rfl` def equation avoids the `rw`-equation-lemma failure that
  -- unfolding `tateComplexCoindHomIso` in place triggers on the seam objects.
  have hdef : (tateComplexCoindHomIso (Rep.res K.subtype A)).hom
      = (tateComplexStandardHomIso
            (Rep.coind K.subtype (Rep.res K.subtype A) : Rep.{u, u, u} k G)).hom
        ≫ ((NatIso.mapHomologicalComplex (resCoindYonedaIso (Rep.res K.subtype A))
              (ComplexShape.down ℤ).symm).app
            ((completeStandardResolution k G).complex.op)).inv := rfl
  have hR : HomologicalComplex.homologyMap
        (tateComplexCoindHomIso (Rep.res K.subtype A)).hom (-2)
      = HomologicalComplex.homologyMap
            (tateComplexStandardHomIso
              (Rep.coind K.subtype (Rep.res K.subtype A) : Rep.{u, u, u} k G)).hom (-2)
          ≫ HomologicalComplex.homologyMap
              ((NatIso.mapHomologicalComplex (resCoindYonedaIso (Rep.res K.subtype A))
                  (ComplexShape.down ℤ).symm).app
                ((completeStandardResolution k G).complex.op)).inv (-2) := by
    rw [hdef]
    exact HomologicalComplex.homologyMap_comp _ _ _
  -- Abstract the common leading factor `homologyMap (tateComplexStandardHomIso (Coind C)).hom`
  -- applied to `w'` as `v`, and rewrite each side by the (scalar-element) images of `hL`/`hR`
  -- (small motives: no morphism-level kabstract over the giant seam objects).
  set v := (HomologicalComplex.homologyMap
      (tateComplexStandardHomIso
          (Rep.coind K.subtype (Rep.res K.subtype A) : Rep.{u, u, u} k G)).hom
      (-2)).hom w' with hv
  have eL : (tateCohomologyIsoGroupHomology
        (Rep.coind K.subtype (Rep.res K.subtype A)) (-2) 1 (by norm_num)).hom.hom w'
      = (completeStandardHomComplexIsoGroupHomology
          (Rep.coind K.subtype (Rep.res K.subtype A))).hom.hom v := by
    rw [hv, hL]; rfl
  have eR : (HomologicalComplex.homologyMap
        (tateComplexCoindHomIso (Rep.res K.subtype A)).hom (-2)).hom w'
      = (HomologicalComplex.homologyMap
          ((NatIso.mapHomologicalComplex (resCoindYonedaIso (Rep.res K.subtype A))
              (ComplexShape.down ℤ).symm).app
            ((completeStandardResolution k G).complex.op)).inv (-2)).hom v := by
    rw [hv, hR]; rfl
  rw [eL, eR]
  exact indCoind_coeff_alignment_pos_deg_one_inner_module A K v

set_option backward.isDefEq.respectTransparency.types false in
/-- **Positive-part restricted coefficient alignment (strictly smaller residual of `-4-1-2`).**

This is the residual left after the parent alignment's (a) restricted-resolution
comparison layer is discharged (via the landed sibling
`restrictedBar_completeStandardPos_sameClass_deg_one`).  It states the SAME
coefficient identity but with the class already presented over the positive-part
restricted complete-standard resolution `completeStandardRestrictedPosResolution K`
(`groupHomologyIso C 1 (completeStandardRestrictedPosResolution K)`), so it makes
NO reference to `restrictedBarCompleteStandardComparisonMapDegOne` or to the
bar-resolution `groupHomologyIso`.  It remains the class-independent chain/module
compatibility of the coinduced bar coefficient iso
(`homologyCoindIso`/`Rep.indCoindIso`) against the Tate coefficient duality
(`tateComplexCoindHomIso` then `restrictedOpHomDualityDegNegTwo`), and does NOT
mention the `C`-side Tate-Shapiro composite `tateCohomologyCoindIso C` /
`tateCohomologyIsoGroupHomology C`, so it is not the degree-1 crux restated.

-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:restr-complete (Lemma 1.19) -/
theorem indCoind_coeff_alignment_pos_deg_one
    (w' : _root_.tateCohomology (Rep.coind K.subtype (Rep.res K.subtype A)) (-2)) :
    (groupHomologyIso (Rep.res K.subtype A) 1
          (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom.hom
        ((homologyCoindIso A K 1).hom.hom
          ((tateCohomologyIsoGroupHomology
              (Rep.coind K.subtype (Rep.res K.subtype A)) (-2) 1 (by norm_num)).hom.hom w'))
      = (restrictedOpHomDualityDegNegTwo A K).hom.hom
          ((HomologicalComplex.homologyMap
              (tateComplexCoindHomIso (Rep.res K.subtype A)).hom (-2)).hom w') := by
  -- **Machine-checked lossy reduction (strips the pos-resolution presentation layer).**
  -- The landed `restrictedOpHomDualityDegNegTwo_hom_eq_peel_composite` factors
  --   `restrictedOpHomDualityDegNegTwo.hom ≫ (groupHomologyIso pos).inv`
  --     = `homologyIsoOp REST STD (-2) ≫ completeStandardHomComplexIsoGroupHomology`,
  -- i.e. the RHS's duality iso is `homologyIsoOp ≫ csHomIso ≫ (groupHomologyIso pos).hom`.
  -- The LHS also ends with `(groupHomologyIso pos).hom`, so cancelling that common
  -- iso (via its `inv_hom_id`) — WITHOUT the `homologyIsoOp_restricted_std_hom_seam`
  -- factorisation (which would reintroduce the `C`-side Tate–Shapiro composite and
  -- collapse to the forbidden crux) — leaves the strictly-smaller Tate-Hom / bar-Shapiro
  -- coefficient compatibility `indCoind_coeff_alignment_pos_deg_one_inner`, which no
  -- longer mentions `restrictedOpHomDualityDegNegTwo`, the pos-resolution
  -- `groupHomologyIso`, or `completeStandardRestrictedComparisonDegOneIso`.
  -- Morphism-level cancellation of the pos-resolution presentation.
  have hmor :
      (CompleteResolution.homologyIsoOp
            ((linearYoneda k (Rep k ↥K)).obj (Rep.res K.subtype A))
            (completeStandardResolutionRestricted (k := k) K)
            (completeStandardResolution k ↥K) (-2)).hom
          ≫ (completeStandardHomComplexIsoGroupHomology (Rep.res K.subtype A)).hom
          ≫ (groupHomologyIso (Rep.res K.subtype A) 1
              (completeStandardRestrictedPosResolution (k := k) (G := G) K)).hom
        = (restrictedOpHomDualityDegNegTwo A K).hom := by
    rw [← Category.assoc, restrictedOpHomDualityDegNegTwo_hom_eq_peel_composite,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [indCoind_coeff_alignment_pos_deg_one_inner A K w']
  exact congrArg (fun m => (ModuleCat.Hom.hom m)
      ((HomologicalComplex.homologyMap
          (tateComplexCoindHomIso (Rep.res K.subtype A)).hom (-2)).hom w')) hmor

-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:restr-complete (Lemma 1.19)
theorem indCoind_tateComplexCoindHom_coeff_alignment_deg_one
    (w' : _root_.tateCohomology (Rep.coind K.subtype (Rep.res K.subtype A)) (-2)) :
    (restrictedBarCompleteStandardComparisonMapDegOne A K).hom
        ((groupHomologyIso (Rep.res K.subtype A) 1
            (restrictedBarResolution K (k := k) (G := G))).hom.hom
          ((homologyCoindIso A K 1).hom.hom
            ((tateCohomologyIsoGroupHomology
                (Rep.coind K.subtype (Rep.res K.subtype A)) (-2) 1 (by norm_num)).hom.hom w')))
      = (restrictedOpHomDualityDegNegTwo A K).hom.hom
          ((HomologicalComplex.homologyMap
              (tateComplexCoindHomIso (Rep.res K.subtype A)).hom (-2)).hom w') := by
  -- Genuine (non-circular) reduction: discharge the (a) restricted-resolution
  -- comparison layer via the landed sibling
  -- `restrictedBar_completeStandardPos_sameClass_deg_one`, which transports the
  -- `H₁(K, C)` class from the bar-resolution `groupHomologyIso` presentation to
  -- the positive-part restricted `groupHomologyIso` presentation.  This removes
  -- `restrictedBarCompleteStandardComparisonMapDegOne` and the bar-resolution
  -- `groupHomologyIso` from the goal; the strictly smaller pos-resolution
  -- coefficient compatibility is handled by the proof child
  -- (`indCoind_coeff_alignment_pos_deg_one`).
  rw [restrictedBar_completeStandardPos_sameClass_deg_one A K]
  exact indCoind_coeff_alignment_pos_deg_one A K w'

end ContinuousCohomology

