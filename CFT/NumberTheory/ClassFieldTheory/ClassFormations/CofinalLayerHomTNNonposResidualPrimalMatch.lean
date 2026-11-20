/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposRecon

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPosResidualASideMatch

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatchMid


/-!
# Nonpos Hom-side morphism-level primal deflation-match core
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-1-1-1`)

This module supplies the morphism-level content prerequisite of the nonpos cofinal
Hom-side reconciliation deliverable D3
(`cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationMul`,
`NakayamaTateNonposLayerNatural.lean`).  It is the `i ≤ 0` Hom-coefficient analogue
of the landed positive-degree A-side core
`ClassFieldTheory.cofinalHomSidePosLayerResidualASidePrimalMatch`.

## The reduction

The task splits D3 into (a) a Multiplicative/AddEquiv/`eL`/`f1`/`T_V` packaging
peel (done in D3's outer proof) and (b) the honest morphism-level deflation
reconciliation (this module).  This module states and reduces (b): a pure
`ModuleCat ℤ` (Tate-cohomology) equality reconciling the honest profinite Hom-layer
deflation `tateProfiniteTransition (ihom A C)` (sandwiched by the two Noether-III
coefficient-reduction isos `homLayerCoeffReductionCohomologyIso`, `f1_W`/`f1_V`)
with the abstract Tate quotient deflation `finiteHeartHomDeflation` over the
reduced quotient surjection `q̄ = cofinalNonposReducedQuot V W hVW`.

Following the pos template, `rw [finiteHeartHomDeflation]; show …;
rw [tateProfiniteTransition_eq]` reduces the goal to a pure `deflation`-transport
equation, closed by
`ContinuousCohomology.deflation_compatiblePair_naturality_general`.

## Helper lemmas

* `residualNonposHomKer_eq_comap` — the `hS : q̄.ker = S.comap e` input, ported
  from the pos A-side `residualASideKer_eq_comap` (`U ↦ V`, `K ↦ W`).

CONSTRAINTS.  Cycle-safe (`ClassFormations`-local, no `CFT/Duality/` import).
Carries `[Module.Finite ℤ A]`, `[Module.Free ℤ A]`.  No new axioms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep ContinuousCohomology

namespace ClassFieldTheory

universe u v w


-- Finite refactor (FACT-1): route every `Fintype` requirement through the single
-- canonical `Fintype.ofFinite` term so raw Tate references stay defeq to the
-- migrated upstream `[Finite G]` objects.

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The nonpos reduced-quotient kernel is the pulled-back layer** (`hS` input to
`deflation_compatiblePair_naturality_general`).  The kernel of the reduced quotient
surjection `q̄ = cofinalNonposReducedQuot V W hVW : Q_W ↠ Q_V` is exactly the comap
of the layer subgroup `S = quotOfQuot W V ⊴ G/W` along the residual group iso
`e = cofinalResidualQuotientEquiv W : Q_W ≃* G/W`.

This is the `i ≤ 0` cofinal analogue of the pos A-side
`residualASideKer_eq_comap`, obtained by the substitution `U ↦ V`, `K ↦ W` (recall
`cofinalNonposReducedQuot V W hVW = homReducedQuot V W V W hVW hVW`).  Element-wise
both sides reduce to `g ∈ V` (using `N_V = V.map(mk' V) = ⊥`,
`QuotientGroup.map_mk'_self`, and `W ≤ V`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — q̄.ker = (quotOfQuot W V).comap e
theorem residualNonposHomKer_eq_comap (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    (cofinalNonposReducedQuot V W hVW).ker
      = (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)).comap
          (cofinalResidualQuotientEquiv W).toMonoidHom := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  ext z
  induction z using QuotientGroup.induction_on with
  | H w =>
  induction w using QuotientGroup.induction_on with
  | H g =>
  rw [MonoidHom.mem_ker, Subgroup.mem_comap]
  have hLHS : cofinalNonposReducedQuot V W hVW
        (QuotientGroup.mk (QuotientGroup.mk g)) = 1
      ↔ g ∈ (V : Subgroup G) := by
    change QuotientGroup.map _ _ (homReducedBase V W hVW)
        (homReduced_N_le V W V W hVW hVW)
        (QuotientGroup.mk (QuotientGroup.mk g)) = 1 ↔ _
    rw [QuotientGroup.map_mk, homReducedBase_mk, QuotientGroup.eq_one_iff,
      QuotientGroup.map_mk'_self, Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  have hRHS : (cofinalResidualQuotientEquiv W).toMonoidHom
        (QuotientGroup.mk (QuotientGroup.mk g))
        ∈ TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)
      ↔ g ∈ (V : Subgroup G) := by
    have he : (cofinalResidualQuotientEquiv W).toMonoidHom
          (QuotientGroup.mk (QuotientGroup.mk g))
        = QuotientGroup.mk g := by
      change cofinalResidualQuotientEquiv W
          (QuotientGroup.mk' _ (QuotientGroup.mk' _ g)) = _
      exact QuotientGroup.quotientQuotientEquivQuotient_apply_mk _ _ _ g
    rw [he]
    constructor
    · rintro ⟨u, hu, huv⟩
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq] at huv
      have hmem : u⁻¹ * g ∈ (V : Subgroup G) := hVW huv
      simpa using (V : Subgroup G).mul_mem hu hmem
    · intro hg
      exact ⟨g, hg, by rw [QuotientGroup.mk'_apply]⟩
  rw [hLHS, hRHS]

-- Pin the coefficient reps to universe `0` (`G : Type`): spurious independent module
-- universes on `A`, `C` otherwise force the internal-hom carrier to `max`, which blocks the
-- same-universe `ihom`/`linHom` helpers (ELABORATION.md technique 6).
variable (A C : Rep.{0, 0, 0} ℤ G)

/-- **Nonpos Hom-side residual quotient-relabel iso** (`eQ` input to the general
deflation transport lemma).  The descent of the residual collapse
`e = cofinalResidualQuotientEquiv W : Q_W ≃* G/W` to the layer quotients:
`(Q_W ⧸ q̄.ker) ≃* ((G/W) ⧸ S)` with `S = quotOfQuot W V` and
`q̄ = cofinalNonposReducedQuot V W hVW : Q_W ↠ Q_V`, built by `QuotientGroup.congr`
along `e` using `q̄.ker.map e = S` (from `residualNonposHomKer_eq_comap` and
`map_comap_eq_self_of_surjective`).  Nonpos Hom analogue of the pos A-side
`residualASideQuotEquiv`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — nonpos residual layer quotient relabel
-- `@[implicit_reducible]`: a transparent wrapper (a `QuotientGroup.congr` relabel along
-- `cofinalResidualQuotientEquiv W`), so consumers see through it at `.implicit`
-- (PORT_STANDARD rule 3).
@[implicit_reducible]
noncomputable def residualNonposHomQuotEquiv (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) ⧸
          (cofinalNonposReducedQuot V W hVW).ker ≃*
      (G ⧸ (W : Subgroup G)) ⧸
        TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G) :=
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  QuotientGroup.congr
    (cofinalNonposReducedQuot V W hVW).ker
    (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))
    (cofinalResidualQuotientEquiv W)
    (by
      rw [residualNonposHomKer_eq_comap V W hVW]
      exact Subgroup.map_comap_eq_self_of_surjective
        (cofinalResidualQuotientEquiv W).surjective _)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `residualNonposHomQuotEquiv` on a triple coset: `⟦⟦⟦g⟧⟧⟧ ↦ ⟦⟦g⟧⟧`.  The API consumers use
instead of unfolding the `QuotientGroup.congr` relabel. -/
lemma residualNonposHomQuotEquiv_mk (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G)) (g : G) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    residualNonposHomQuotEquiv V W hVW
        (QuotientGroup.mk (QuotientGroup.mk (QuotientGroup.mk g)))
      = QuotientGroup.mk (QuotientGroup.mk g) := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  rw [residualNonposHomQuotEquiv, QuotientGroup.congr_mk]
  exact congrArg QuotientGroup.mk (QuotientGroup.quotientQuotientEquivQuotient_apply_mk _ _ _ g)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The inverse of `kerQuotEquiv q̄` (`q̄ = cofinalNonposReducedQuot V W hVW`) on a double coset:
`⟦⟦g⟧⟧ ↦ ⟦⟦⟦g⟧⟧⟧`. -/
lemma kerQuotEquiv_cofinalNonposReducedQuot_symm_mk (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G)) (g : G) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    (kerQuotEquiv (cofinalNonposReducedQuot V W hVW)
        (cofinalNonposReducedQuot_surjective V W hVW)).symm
        (QuotientGroup.mk (QuotientGroup.mk g))
      = QuotientGroup.mk (QuotientGroup.mk (QuotientGroup.mk g)) := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  rw [MulEquiv.symm_apply_eq, kerQuotEquiv_mk, cofinalNonposReducedQuot]
  change QuotientGroup.map _ _ (homReducedBase V W hVW)
      (homReduced_N_le V W V W hVW hVW)
      (QuotientGroup.mk (QuotientGroup.mk g)) = _
  rw [QuotientGroup.map_mk, homReducedBase_mk]

/-- **Nonpos Hom-side residual collapse coefficient iso** (`φ` input to the general
deflation transport lemma).  Under the `N_W = N_V = ⊥` cofinal collapse the domain
internal-hom coefficient `ihom (A^W) (C^W)` on `G/W`, pulled back along the residual
group iso `e = cofinalResidualQuotientEquiv W : Q_W ≃* G/W`, is identified with the
honest reduced Hom-layer `Rep.res q̄ (ihom (A^V-par) (C^V-par))` on `Q_W`, where
`q̄ = cofinalNonposReducedQuot V W hVW : Q_W ↠ Q_V` and `☆-par` denotes the
double-fixed residual layer `fix(fix ☆^V) N_V`.

This is the `i ≤ 0` Hom analogue of the pos A-side `residualASideCollapseCoeffIso`,
conjugated through `ihom`: `resIhomIso` peels `res e` inside the internal hom, the
fixed-layer collapse isos `cofinalResidualLayerCollapseIso` (A-side contravariant
via `ihomPreIso`, C-side covariant via `(ihom _).mapIso`) descend `res e (☆^W)` to
the double-fixed layer, `cofinalNonposCoeffTransport` performs the residual
coefficient reconciliation to `res q̄ (☆^V-par)`, and `(resIhomIso q̄ _ _).symm`
re-assembles the internal hom under `res q̄`.  This is the `φ : Rep.res e A ≅ B`
argument for `deflation_compatiblePair_naturality_general` at `(Γ, Γ') = (G/W, Q_W)`,
`A = ihom (A^W)(C^W)`, `B = Rep.res q̄ (ihom (A^V-par)(C^V-par))`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (dual form)
-- nonpos Hom-side residual collapse coeff iso
-- `@[implicit_reducible]`: a transparent wrapper (a `≪≫` composite of five coefficient isos), so
-- consumers see through it at `.implicit` (PORT_STANDARD rule 3).
@[implicit_reducible]
noncomputable def residualNonposHomCollapseCoeffIso (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) (hfixC : IsFixedBy C (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
        ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
          (Rep.quotientToInvariants C (W : Subgroup G))) ≅
      Rep.res (cofinalNonposReducedQuot V W hVW)
        ((Rep.ihom
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
            ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))) :=
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  -- peel `res e` inside the internal hom
  resIhomIso (cofinalResidualQuotientEquiv W).toMonoidHom
      (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants C (W : Subgroup G)) ≪≫
    -- descend the two `res e (☆^W)` to the double-fixed layers `fix(fix ☆^W) N_W`
    ihomPreIso (cofinalResidualLayerCollapseIso A W)
        (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
          (Rep.quotientToInvariants C (W : Subgroup G))) ≪≫
    (Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))).mapIso
        (cofinalResidualLayerCollapseIso C W).symm ≪≫
    -- residual coefficient reconciliation to `ihom (res q̄ ☆^V-par)`
    cofinalNonposCoeffTransport A C W V hVW hfixA hfixC ≪≫
    -- re-assemble the internal hom under `res q̄`
    (resIhomIso (cofinalNonposReducedQuot V W hVW)
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).symm

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Underlying-vector action of `residualNonposHomCollapseCoeffIso`.**  For an
internal-hom vector `x1 : Hom(A^W, C^W)` and an `A^V`-par vector
`a : (Rep.quotientToInvariants (Rep.quotientToInvariants A V) N_V).V`, the `.hom.hom` of the
collapse coefficient iso, applied to `x1` and evaluated at `a`, is — on underlying `C.V`
vectors — just `x1` applied to the `W`-fixed underlying vector `a.1.1`.

This is the sole crux the nonpos Hom-side POST coefficient clause
(`cofinalNonposHomSideLayerResidualPrimalMatchPOST`) needs.  The proof folds the
`≪≫` chain defining `residualNonposHomCollapseCoeffIso`
(`resIhomIso ≪≫ ihomPreIso ≪≫ (Rep.ihom _).mapIso ≪≫ cofinalNonposCoeffTransport ≪≫
(resIhomIso q̄ _ _).symm`) into its underlying-vector composition: every leg is the
identity on the underlying `A.V`/`C.V` vectors — `resIhomIso` (`LinearEquiv.refl`),
the collapse isos `cofinalResidualLayerCollapseIso = layerQuotientInvariantsIso`, and
the reconciliation isos `residualCoeffReconIsoA/C = residualCoeffReconIso` — so the
whole chain collapses to `x1` on the `W`-fixed vector.  Subtype proof-irrelevance
absorbs the differing `W`-fixing witnesses.  The proof first folds the chain into the
four-leg vector composite (`key`, through the tagged wrappers and Mathlib's internal hom
only), then peels the legs with their apply lemmas (`residualCoeffReconIso_inv_coe`,
`cofinalResidualLayerCollapseIso_symm_hom_apply_coe`, `_hom_apply_coe`,
`residualCoeffReconIso_hom_coe`) instead of unfolding the structure-built isos. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (dual form)
-- underlying-vector action of the nonpos Hom-side residual collapse coeff iso
lemma residualNonposHomCollapseCoeffIso_hom_hom_apply_coe
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) (hfixC : IsFixedBy C (V : Subgroup G))
    (x1 : ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
      (Rep.quotientToInvariants C (W : Subgroup G))).V)
    (a : (letI : (V : Subgroup G).Normal := V.isNormal'
          letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
            Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
            ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants A (W : Subgroup G)) : Type) :=
        (Rep.quotientToInvariants A (W : Subgroup G)).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants C (W : Subgroup G)) : Type) :=
        (Rep.quotientToInvariants C (W : Subgroup G)).hV2
    (((show (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V →ₗ[ℤ]
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V
          from (residualNonposHomCollapseCoeffIso A C V W hVW hfixA hfixC).hom.hom x1) a).val).val
      = ((show (Rep.quotientToInvariants A (W : Subgroup G)).V →ₗ[ℤ]
              (Rep.quotientToInvariants C (W : Subgroup G)).V from x1)
            ⟨a.val.val, fun s => a.val.property ⟨(s : G), hVW s.property⟩⟩).val := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
    (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants A (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants A (W : Subgroup G)).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants C (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants C (W : Subgroup G)).hV2
  have key :
      (show (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V →ₗ[ℤ]
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V
          from (residualNonposHomCollapseCoeffIso A C V W hVW hfixA hfixC).hom.hom x1) a
        = (residualCoeffReconIsoC C V W hVW hfixC).inv.hom
            ((cofinalResidualLayerCollapseIso C W).inv.hom
              ((show (Rep.quotientToInvariants A (W : Subgroup G)).V →ₗ[ℤ]
                  (Rep.quotientToInvariants C (W : Subgroup G)).V from x1)
                ((cofinalResidualLayerCollapseIso A W).hom.hom
                  ((residualCoeffReconIsoA A V W hVW hfixA).hom.hom a)))) := by
    rfl
  rw [key]
  refine (residualCoeffReconIso_inv_coe C V W hVW hfixC _).trans ?_
  refine (cofinalResidualLayerCollapseIso_symm_hom_apply_coe C W _).trans ?_
  refine congrArg (fun y => ((show (Rep.quotientToInvariants A (W : Subgroup G)).V →ₗ[ℤ]
      (Rep.quotientToInvariants C (W : Subgroup G)).V from x1) y).val) (Subtype.ext ?_)
  exact (cofinalResidualLayerCollapseIso_hom_apply_coe A W _).trans
    (residualCoeffReconIso_hom_coe A V W hVW hfixA a)

/-- **Fixed-layer residual triviality (generic `k`).**  If `V` fixes `A`, then the residual
quotient subgroup `quotOfQuot W V = V.map (mk' W) ⊆ G/W` acts as the identity on the fixed
layer `A^W`: for `s ∈ quotOfQuot W V`, `(Rep.quotientToInvariants A W).ρ s = 1`.

Stated over a general `CommRing k` on purpose: the underlying `LinearMap.ext` on the fixed
submodule carrier is then elaborated away from the `k = ℤ`
`AddCommGroup.toIntModule`/`Submodule.module` instance diamond, so the `k = ℤ`
instantiation used below applies the finished term with no diamond obligation
(ELABORATION.md technique 10/12). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — fixed-layer residual triviality
private theorem fixedRep_apply_eq_one_of_fixedBy {k H : Type u} [CommRing k] [Group H]
    (A : Rep k H) {W V : Subgroup H} [W.Normal]
    (hfix : IsFixedBy A V) (s : H ⧸ W) (hs : s ∈ TateCohomology.quotOfQuot W V) :
    (Rep.quotientToInvariants A W).ρ s = 1 := by
  obtain ⟨u, hu, hval⟩ := hs
  refine LinearMap.ext fun x => ?_
  -- `(1 : Module.End) x = x`, then descend to the ambient carrier `A.V`.
  change (Rep.quotientToInvariants A W).ρ s x = x
  apply Subtype.ext
  rw [show s = QuotientGroup.mk' W u from hval.symm]
  -- `(Rep.quotientToInvariants A W).ρ (mk' W u)` acts on `x ∈ A^W` as `A.ρ u`, which fixes `x`
  -- (`u ∈ V`).
  change A.ρ u (x : A.V) = (x : A.V)
  exact hfix (x : A.V) u hu

attribute [local implicit_reducible] Rep.ihom in
/-- **Internal-hom triviality from factor triviality (generic `k`).**  If `g` acts as the
identity on both `X` and `Y`, then it acts as the identity on the internal hom
`ihom X Y = Homₖ(X, Y)`, because the covariant (`Y`) and contravariant (`X⁻¹`) conjugation
factors collapse.

Stated over a general `CommRing k` so that the `linHom` invariants machinery
(`mem_invariants_iff_comm`) is elaborated on the linear-map-space carrier away from the
`k = ℤ` `AddCommGroup.toIntModule`/`LinearMap.module` diamond (ELABORATION.md technique
10/12). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — ihom triviality from factor triviality
private theorem ihom_apply_eq_self_of_apply_eq_one {k : Type u} {H : Type v} [CommRing k]
    [Group H] {X Y : Rep.{w} k H} (g : H) (hX : X.ρ g = 1) (hY : Y.ρ g = 1)
    (v : ((Rep.ihom X).obj Y).V) :
    ((Rep.ihom X).obj Y).ρ g v = v := by
  change (Representation.linHom X.ρ Y.ρ) g v = v
  refine (Representation.linHom.mem_invariants_iff_comm (X := X) (Y := Y) v g).2 ?_
  simp only [hX, hY, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Nonpos Hom-side internal-hom triviality** (`htriv₂` input to
`layerCompatIsoOfTrivial`): the residual quotient `S₂ = quotOfQuot W V` (`= V/W`)
acts trivially on the internal hom `ihom (A^W)(C^W)`, since `A`, `C` are fixed by
`V ⊇ W`, so both the covariant (`C`) and contravariant (`A⁻¹`) conjugation factors
collapse to the identity.

The morphism-level statement `B.ρ s v = v` lives in the internal-hom
(linear-map-space) carrier `↥B.V`, whose `Module ℤ` instance is a diamond
(`AddCommGroup.toIntModule` vs `LinearMap.module`/`Submodule.module`), so a direct
element/coe-descent at `k = ℤ` trips "synthesized instance not defeq".  We route
through the two generic (`CommRing k`) helpers `fixedRep_apply_eq_one_of_fixedBy`
and `ihom_apply_eq_self_of_apply_eq_one` above: `s = mk' W u` (`u ∈ V`) acts as `1`
on `A^W` and `C^W` (both fixed by `V ⊇ W`), and factor triviality collapses the
internal-hom conjugation, all elaborated away from the `k = ℤ` diamond and then
instantiated at `ℤ` (ELABORATION.md technique 10/12). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — nonpos Hom-side ihom triviality
theorem residualNonposHomIhomTrivial (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) (hfixC : IsFixedBy C (V : Subgroup G))
    (v : ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
      (Rep.quotientToInvariants C (W : Subgroup G))).V)
    (s : G ⧸ (W : Subgroup G))
    (hs : s ∈ TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)) :
    ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
      (Rep.quotientToInvariants C (W : Subgroup G))).ρ s v = v := by
  let : (W : Subgroup G).Normal := W.isNormal'
  have _ := hVW
  -- Both `X.ρ s` and `Y.ρ s` are the identity `1 : Module.End ℤ _` (via the trivial residual
  -- action).  Route through the generic (`CommRing k`) helper below so the `LinearMap.ext`
  -- inside it is elaborated away from the `k = ℤ` `AddCommGroup.toIntModule`/`Submodule.module`
  -- diamond (ELABORATION.md technique 10/12).
  have hXid : (Rep.quotientToInvariants A (W : Subgroup G)).ρ s = 1 :=
    fixedRep_apply_eq_one_of_fixedBy A (V := (V : Subgroup G)) hfixA s hs
  have hYid : (Rep.quotientToInvariants C (W : Subgroup G)).ρ s = 1 :=
    fixedRep_apply_eq_one_of_fixedBy C (V := (V : Subgroup G)) hfixC s hs
  -- close the internal-hom triviality via the generic factor-triviality helper
  exact ihom_apply_eq_self_of_apply_eq_one s hXid hYid v

/-- **Nonpos Hom-side residual layer coefficient iso** (`φQ` input to the general
deflation transport lemma): the `k = ℤ` instantiation of the generic
`layerCompatIsoOfTrivial` at the residual collapse `e = cofinalResidualQuotientEquiv W`,
`φ = residualNonposHomCollapseCoeffIso`, `S₂ = quotOfQuot W V` (trivial on
`ihom (A^W)(C^W)` since `A`, `C` are fixed by `V ⊇ W`), `S₁ = q̄.ker` (trivial on
`res q̄ (ihom A^V-par C^V-par)` since it is a kernel), `eQ = residualNonposHomQuotEquiv`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — nonpos Hom-side residual layer coeff iso
-- `@[implicit_reducible]`: a transparent wrapper (one application of `layerCompatIsoOfTrivial`), so
-- consumers see through it at `.implicit` (PORT_STANDARD rule 3).
@[implicit_reducible]
noncomputable def residualNonposHomLayerCompatIso (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) (hfixC : IsFixedBy C (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (residualNonposHomQuotEquiv V W hVW).toMonoidHom
        (Rep.quotientToInvariants
          ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
            (Rep.quotientToInvariants C (W : Subgroup G)))
          (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))) ≅
      Rep.quotientToInvariants
        (Rep.res (cofinalNonposReducedQuot V W hVW)
          ((Rep.ihom
              (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))))
        (cofinalNonposReducedQuot V W hVW).ker :=
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  layerCompatIsoOfTrivial (cofinalResidualQuotientEquiv W)
    (residualNonposHomCollapseCoeffIso A C V W hVW hfixA hfixC)
    (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))
    (cofinalNonposReducedQuot V W hVW).ker
    (residualNonposHomQuotEquiv V W hVW)
    (fun z => rfl)
    (fun v s hs =>
      -- `S₂ = quotOfQuot W V = V/W` acts trivially on `ihom (A^W)(C^W)` because `A`,
      -- `C` are fixed by `V ⊇ W`; see `residualNonposHomIhomTrivial`.
      residualNonposHomIhomTrivial A C V W hVW hfixA hfixC v s hs)
    (fun v s hs => by
      -- `S₁ = q̄.ker` acts trivially on `res q̄ (...)` (kernel)
      have hs1 : (cofinalNonposReducedQuot V W hVW) s = 1 := MonoidHom.mem_ker.mp hs
      change (Rep.res _ _).ρ s v = v
      rw [Rep.res_obj_ρ, MonoidHom.comp_apply, hs1, map_one]
      rfl)

/-- **Nonpos Hom-side residual RHS coefficient reconciliation iso** (`HCR`, the
`<Hom coeff recon>` factor of the primal-match RHS).  Bridges the `f1`-reduced
`W`-native (finer) internal-hom coefficient `ihom (A^W-par) (C^W-par)` over `Q_W`
to the `Rep.res q̄` of the `V`-native (coarser) internal-hom coefficient
`ihom (A^V-par) (C^V-par)` — the source of `finiteHeartHomDeflation` over
`q̄ = cofinalNonposReducedQuot V W hVW : Q_W ↠ Q_V` (`☆-par` = `fix(fix ☆) N`).

This is the Hom-side analogue of the pos A-side `residualCoeffReconIsoA` on the
primal-match RHS: `cofinalNonposCoeffTransport` (= `T`) performs the residual
coefficient reconciliation `ihom (A^W-par)(C^W-par) ≅ ihom (res q̄ A^V-par)(res q̄ C^V-par)`
and `(resIhomIso q̄ _ _).symm` re-assembles the internal hom under `res q̄`.  The
primal-match RHS is `((tateCohomologyFunctor i).mapIso HCR).hom ≫ finiteHeartHomDeflation`
(cf. D3's RHS `(tateCohomologyFunctor i).map (resIhomIso q̄ …).inv ≫ …` composed
with `T_V`). -/
-- blueprint.tex tn:nakayama-tate (dual form) — nonpos Hom-side RHS coefficient recon
-- `@[implicit_reducible]`: a transparent wrapper (a `≪≫` composite of `cofinalNonposCoeffTransport`
-- and `resIhomIso`), so consumers see through it at `.implicit` (PORT_STANDARD rule 3).
@[implicit_reducible]
noncomputable def residualNonposHomCoeffRecon (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) (hfixC : IsFixedBy C (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    (Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
          ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))).obj
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
          ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) ≅
      Rep.res (cofinalNonposReducedQuot V W hVW)
        ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
            ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
            ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))) :=
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  -- `T : ihom (A^W-par)(C^W-par) ≅ ihom (res q̄ A^V-par)(res q̄ C^V-par)`
  cofinalNonposCoeffTransport A C W V hVW hfixA hfixC ≪≫
    -- re-assemble the internal hom under `res q̄`
    (resIhomIso (cofinalNonposReducedQuot V W hVW)
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
          ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).symm

section ELIso

variable {Γ : Type} [Group Γ] [Finite Γ] [DecidableEq Γ]

/-- **Cofinal-layer coefficient iso, `≅` form** (the `eL` factor as a `ModuleCat ℤ`
iso, not merely the `MulEquiv` `cofinalLayerCoeffEquiv`).  For a normal `N ⊴ Γ`
acting trivially on `A` (`htriv`), this is the Tate-layer image
`(tateCohomologyFunctor i).mapIso (homFixedRepIso A D Uof htriv)` of the
trivial-action coefficient iso `Hom(A,D)^N ≅ Hom(A^N,D^N)` over `Q = Γ ⧸ N`.

It is the underlying iso of `cofinalLayerCoeffEquiv` (see
`cofinalLayerCoeffEquiv_eq_mapIso`): the primal-match `eL` conjugator needs the
morphism-level `≅`, which the `MulEquiv` packaging hides.  Body is identical to
`cofinalLayerCoeffEquiv`'s modulo the `AddEquiv.toMultiplicative` wrapper. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal trivial-action coefficient iso `eL`, ≅ form)
-- `@[implicit_reducible]`: a transparent wrapper (`(tateCohomologyFunctor i).mapIso` of
-- `homFixedRepIso`), so consumers see through it at `.implicit` (PORT_STANDARD rule 3).
@[implicit_reducible]
noncomputable def cofinalLayerCoeffRepIso
    (N : Subgroup Γ) [N.Normal]
    [Finite (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)]
    (A D : Rep ℤ Γ)
    (htriv : ∀ (u : (N : Subgroup Γ)) (a : A), A.ρ (u : Γ) a = a)
    (i : ℤ) :
    (_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants ((Rep.ihom A).obj D) (N : Subgroup Γ)) ≅
      (_root_.tateCohomologyFunctor i).obj
        ((Rep.ihom (Rep.quotientToInvariants A (N : Subgroup Γ))).obj
          (Rep.quotientToInvariants D (N : Subgroup Γ))) := by
  classical
  letI : TopologicalSpace Γ := ⊥
  haveI : DiscreteTopology Γ := ⟨rfl⟩
  haveI : IsTopologicalGroup Γ := inferInstance
  haveI : CompactSpace Γ := Finite.compactSpace
  haveI : TotallyDisconnectedSpace Γ := inferInstance
  let Uof : OpenNormalSubgroup Γ :=
    { toOpenSubgroup := { toSubgroup := N, isOpen' := isOpen_discrete _ }
      isNormal' := inferInstance }
  exact (_root_.tateCohomologyFunctor i).mapIso (homFixedRepIso A D Uof htriv)

omit [DecidableEq Γ] in
/-- `cofinalLayerCoeffEquiv` is the `Multiplicative`-packaging of the underlying
`ModuleCat ℤ` iso `cofinalLayerCoeffRepIso` (definitional). -/
theorem cofinalLayerCoeffEquiv_eq_mapIso
    (N : Subgroup Γ) [N.Normal]
    [Finite (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)]
    (A D : Rep ℤ Γ)
    (htriv : ∀ (u : (N : Subgroup Γ)) (a : A), A.ρ (u : Γ) a = a)
    (i : ℤ) :
    cofinalLayerCoeffEquiv N A D htriv i
      = AddEquiv.toMultiplicative
          (cofinalLayerCoeffRepIso N A D htriv i).toLinearEquiv.toAddEquiv :=
  rfl

omit [DecidableEq Γ] in
/-- **`cofinalLayerCoeffRepIso` as an identity-relabel compatible pair.**  The
cofinal-layer coefficient iso is definitionally `(tateCohomologyFunctor i).mapIso lN`
with `lN := homFixedRepIso A D Uof htriv` for the `⊥`-topology packaging `Uof` of
`N`; `tateCohomologyIsoOfCompatiblePair_refl_eq_mapIso` reads this back as the
identity-relabel compatible pair.  This exposes the internal `lN`/`Uof` (built with
the internal `letI : TopologicalSpace Γ := ⊥`) externally, so downstream reconcilers
can feed it to `tateCohomologyIsoOfCompatiblePair_congr_group`. -/
-- blueprint.tex cf:nakayama-tate-profinite (cofinal coefficient iso as CP(refl, lN))
theorem cofinalLayerCoeffRepIso_eq_reflPair
    (N : Subgroup Γ) [N.Normal]
    [Finite (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)]
    (A D : Rep ℤ Γ)
    (htriv : ∀ (u : (N : Subgroup Γ)) (a : A), A.ρ (u : Γ) a = a)
    (i : ℤ) :
    letI : TopologicalSpace Γ := ⊥
    haveI : DiscreteTopology Γ := ⟨rfl⟩
    haveI : CompactSpace Γ := Finite.compactSpace
    letI Uof : OpenNormalSubgroup Γ :=
      { toOpenSubgroup := { toSubgroup := N, isOpen' := isOpen_discrete _ }
        isNormal' := inferInstance }
    cofinalLayerCoeffRepIso N A D htriv i
      = TateCohomology.tateCohomologyIsoOfCompatiblePair (MulEquiv.refl (Γ ⧸ N))
          (homFixedRepIso A D Uof htriv) i := by
  classical
  let : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  have : CompactSpace Γ := Finite.compactSpace
  rw [TateCohomology.tateCohomologyIsoOfCompatiblePair_refl_eq_mapIso]
  rfl

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **PRE clause** (source side) of the STEP-B reduction for
`cofinalNonposHomSideLayerResidualPrimalMatch` (child
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-1-1-1-2-2`).  Folds the two source-side
factors `eL_W` (`cofinalLayerCoeffRepIso`) and `f1_W`
(`homLayerCoeffReductionCohomologyIso`) against the MID identity-relabel compatible
pair `Ce_id`, matching the residual reconciliation `HCR` (`residualNonposHomCoeffRecon`)
against the collapse compatible pair `Ce`
(`residualNonposHomCollapseCoeffIso`). -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — nonpos Hom-side STEP-B PRE clause
-- Long proof (≈120 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Mostly: ≈10 lines re-enter the statement's `letI` instance
--   context, ≈45 lines are the explicit `set` coefficient composites (`P`, `gW`, `psi1`) and the
--   `rfl` unfoldings `heL`/`hf1` that name them; the proof proper is three compatible-pair moves
--   (coefficient naturality, `_trans`, `_congr_group`), each a few lines.
-- * Extract / fix a construction?  Considered: the coefficient-naturality collapse `hCeIso` is
--   specific to `residualNonposHomCollapseCoeffIso`, whose wrappers are now
--   `@[implicit_reducible]`; a general "absorb a coefficient iso into a compatible pair" lemma is
--   `tateCohomologyIsoOfCompatiblePair_naturality` itself.  The remaining length is the
--   bookkeeping of five distinct coefficient isos and is intrinsic to the statement.
-- * Suboptimal or circular?  No; same shape as the landed positive-degree PRE.
theorem cofinalNonposHomSideLayerResidualPrimalMatchPRE (i : ℤ)
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) (hfixC : IsFixedBy C (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
    letI : Fintype ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
    (cofinalLayerCoeffRepIso ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))
          (Rep.quotientToInvariants A (W : Subgroup G))
          (Rep.quotientToInvariants C (W : Subgroup G))
          (fun u a => by
            have h := fixedRep_apply_eq_one_of_fixedBy A (W := (W : Subgroup G))
              (V := (W : Subgroup G)) (hfixA.mono hVW) (u : G ⧸ (W : Subgroup G)) u.property
            rw [h]; rfl) i).inv
        ≫ (homLayerCoeffReductionCohomologyIso A C W W (hfixA.mono hVW) (le_refl _) i).inv
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair (MulEquiv.refl _)
            (nonposHomMidCollapseCoeffIso A C V W hVW hfixA) i).hom
      = ((_root_.tateCohomologyFunctor i).mapIso
            (residualNonposHomCoeffRecon A C V W hVW hfixA hfixC)).hom
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (cofinalResidualQuotientEquiv W)
            (residualNonposHomCollapseCoeffIso A C V W hVW hfixA hfixC) i).inv := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
  let : Fintype ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
  -- Source-side collapse-iso prefix `P : res e (ihom A^W C^W) ≅ ihom(A^W-par)(C^W-par)`,
  -- i.e. the first three factors of `residualNonposHomCollapseCoeffIso` (the last two
  -- being exactly `residualNonposHomCoeffRecon`).
  set P : Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
        ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
          (Rep.quotientToInvariants C (W : Subgroup G))) ≅
      (Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
          ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))).obj
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
          ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) :=
    resIhomIso (cofinalResidualQuotientEquiv W).toMonoidHom
        (Rep.quotientToInvariants A (W : Subgroup G))
        (Rep.quotientToInvariants C (W : Subgroup G)) ≪≫
      ihomPreIso (cofinalResidualLayerCollapseIso A W)
        (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
          (Rep.quotientToInvariants C (W : Subgroup G))) ≪≫
      (Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
          ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))).mapIso
        (cofinalResidualLayerCollapseIso C W).symm with hP
  -- Coefficient-naturality collapse: `Ce = CP(e, P) ≪≫ HCR'`, cancelling the `HCR'`
  -- factor on the RHS of the goal (mirrors STEP 1 of the pos PRE).
  have hcomp :
      (Rep.resFunctor (cofinalResidualQuotientEquiv W).toMonoidHom).map
          (𝟙
            ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
              (Rep.quotientToInvariants C (W : Subgroup G))))
        ≫ (residualNonposHomCollapseCoeffIso A C V W hVW hfixA hfixC).hom
      = P.hom ≫ (residualNonposHomCoeffRecon A C V W hVW hfixA hfixC).hom := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, hP]
    simp only [residualNonposHomCollapseCoeffIso, residualNonposHomCoeffRecon,
      Iso.trans_hom, Category.assoc]
  have hnat := TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality
    (cofinalResidualQuotientEquiv W)
    P (residualNonposHomCollapseCoeffIso A C V W hVW hfixA hfixC)
    (𝟙 _) (residualNonposHomCoeffRecon A C V W hVW hfixA hfixC).hom hcomp i
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  have hCeIso :
      TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W)
          (residualNonposHomCollapseCoeffIso A C V W hVW hfixA hfixC) i
        = TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W) P i
          ≪≫ (_root_.tateCohomologyFunctor i).mapIso
              (residualNonposHomCoeffRecon A C V W hVW hfixA hfixC) := by
    refine Iso.ext ?_
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    exact hnat
  rw [hCeIso, Iso.trans_inv, Iso.hom_inv_id_assoc]
  -- Residual goal (★★): match the source-side `eL_W`/`f1_W`/`Ce_id` sandwich against the
  -- single collapse compatible-pair `CP(e, P)`.
  -- STEP 3 (symm): rewrite the RHS `CP(eW, P).inv` as `CP(eW.symm, reverseCoeff eW P).hom`.
  rw [← tateCP_symm_hom_eq (cofinalResidualQuotientEquiv W) P i]
  -- Reconstruct `eL_W`'s coefficient iso `gW` as an honest `homFixedRepIso` (definitional).
  set gW :=
    (letI : TopologicalSpace (G ⧸ (W : Subgroup G)) := ⊥
     haveI : DiscreteTopology (G ⧸ (W : Subgroup G)) := ⟨rfl⟩
     homFixedRepIso (Rep.quotientToInvariants A (W : Subgroup G))
         (Rep.quotientToInvariants C (W : Subgroup G))
      { toOpenSubgroup :=
          { toSubgroup := (W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))
            isOpen' := isOpen_discrete _ }
        isNormal' := inferInstance }
      (fun u a => by
        have h := fixedRep_apply_eq_one_of_fixedBy A (W := (W : Subgroup G))
          (V := (W : Subgroup G)) (hfixA.mono hVW) (u : G ⧸ (W : Subgroup G)) u.property
        rw [h]; rfl)) with hgW
  have heL :
      cofinalLayerCoeffRepIso ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))
          (Rep.quotientToInvariants A (W : Subgroup G))
          (Rep.quotientToInvariants C (W : Subgroup G))
          (fun u a => by
            have h := fixedRep_apply_eq_one_of_fixedBy A (W := (W : Subgroup G))
              (V := (W : Subgroup G)) (hfixA.mono hVW) (u : G ⧸ (W : Subgroup G)) u.property
            rw [h]; rfl) i
        = (_root_.tateCohomologyFunctor i).mapIso gW := rfl
  rw [heL]
  -- Abbreviations for the source-side reduction / mid-collapse coefficient isos.
  set ebar := (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (W : Subgroup G)
    (le_refl _)).symm with hebar
  set phred := homLayerCoeffReductionIso A C W W (hfixA.mono hVW) (le_refl _) with hphred
  -- `f1_W.inv = CP(ebar, phred.symm).hom` (definitional unfolding of the cohomology iso).
  have hf1 :
      (homLayerCoeffReductionCohomologyIso A C W W (hfixA.mono hVW) (le_refl _) i).inv
        = (TateCohomology.tateCohomologyIsoOfCompatiblePair ebar phred.symm i).hom := rfl
  rw [hf1]
  -- STEP 1 (absorb `eL_W` into `f1_W`) via coefficient naturality.
  set psi1 :=
    (Rep.resFunctor ebar.toMonoidHom).mapIso gW.symm ≪≫ phred.symm with hpsi1
  have hcomp1 :
      (Rep.resFunctor ebar.toMonoidHom).map gW.inv ≫ phred.symm.hom
        = psi1.hom ≫ (𝟙 (Rep.quotientToInvariants ((Rep.ihom A).obj C) (W : Subgroup G))) := by
    rw [hpsi1]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.comp_id]
  have hnat1 := TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality ebar
    psi1 phred.symm gW.inv (𝟙 (Rep.quotientToInvariants ((Rep.ihom A).obj C) (W : Subgroup G)))
        hcomp1 i
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hnat1
  -- Fold `eL_W.inv ≫ f1_W.inv` into `CP(ebar, psi1).hom`.
  set psiW := nonposHomMidCollapseCoeffIso A C V W hVW hfixA with hpsiW
  rw [Functor.mapIso_inv, ← Category.assoc, hnat1]
  -- STEP 2 (absorb `Ce_id`) via `_trans`, then STEP 3 match via `_congr_group`.
  rw [← Iso.trans_hom,
    ← TateCohomology.tateCohomologyIsoOfCompatiblePair_trans
        (MulEquiv.refl (G ⧸ (W : Subgroup G))) ebar psiW psi1 i]
  refine congrArg Iso.hom
    (TateCohomology.tateCohomologyIsoOfCompatiblePair_congr_group _
      (reverseCoeff (cofinalResidualQuotientEquiv W) P) i ?_ ?_)
  · -- group iso equality: `refl.trans ebar = eW.symm`
    ext x; rfl
  · -- underlying linear-map equality (residual source-vs-collapse coefficient match)
    rfl

end ELIso

variable [Module.Finite ℤ A] [Module.Free ℤ A]

omit [TotallyDisconnectedSpace G] in
omit [Module.Finite ℤ ↑A] [Module.Free ℤ ↑A] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **POST clause** of the STEP-B pure compatible-pair composition identity in
`cofinalNonposHomSideLayerResidualPrimalMatch`
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-1-1-1-2-3`).  The target-side iso
equality reconciling the identity-relabel compatible pair `CeQ_id` (MID), the
inflation-transition transport `Cinf`, and the two coefficient-reduction /
trivial-action isos `f1_V`, `eL_V` against the residual quotient pair `CeQ` and
the ker-quotient compatible pair `Cker`, as morphisms
`Ĥⁱ((A^W ↦ C^W)^S) ⟶ Ĥⁱ(Hom(A^V-par, C^V-par))`:

    CeQ_id.inv ≫ Cinf.hom ≫ f1_V.hom ≫ eL_V.hom = CeQ.hom ≫ Cker.inv . -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — nonpos Hom-side STEP-B POST clause
-- Long proof (≈125 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  ≈25 lines re-enter the statement's instance context and name the
--   coefficient iso `φEL`; the group-iso clause is a pointwise computation on `⟦⟦g⟧⟧`, and the
--   coefficient clause an "identity on vectors" computation.
-- * Extract / fix a construction?  Done here: the two coset computations `hKer`/`hRes` became the
--   API lemmas `kerQuotEquiv_cofinalNonposReducedQuot_symm_mk` and
--   `residualNonposHomQuotEquiv_mk` (−20 lines), and the wrappers it unfolds are tagged.  The
--   rest folds five compatible pairs into one and is intrinsic.
-- * Suboptimal or circular?  No.
theorem cofinalNonposHomSideLayerResidualPrimalMatchPOST (i : ℤ) (hi : i ≤ 0)
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) (hfixC : IsFixedBy C (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : DecidableEq (G ⧸ (V : Subgroup G)) := Classical.decEq _
    letI : Fintype ((G ⧸ (V : Subgroup G)) ⧸
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (V : Subgroup G)) ⧸
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Classical.decEq _
    (TateCohomology.tateCohomologyIsoOfCompatiblePair
          (nonposHomMidQuotEquiv V W hVW)
          (nonposHomMidLayerCompatIso A C V W hVW hfixA) i).inv
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (V : Subgroup G)
              hVW).symm
            (TateCohomology.infTransCoeffIso ((Rep.ihom A).obj C)
              (W : Subgroup G) (V : Subgroup G) hVW) i).hom
        ≫ (homLayerCoeffReductionCohomologyIso A C V V hfixA (le_refl _) i).hom
        ≫ (cofinalLayerCoeffRepIso ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))
            (Rep.quotientToInvariants A (V : Subgroup G))
            (Rep.quotientToInvariants C (V : Subgroup G))
            (fun u a => by
              have h := fixedRep_apply_eq_one_of_fixedBy A (W := (V : Subgroup G))
                (V := (V : Subgroup G)) hfixA (u : G ⧸ (V : Subgroup G)) u.property
              rw [h]; rfl) i).hom
      = (TateCohomology.tateCohomologyIsoOfCompatiblePair (residualNonposHomQuotEquiv V W hVW)
            (residualNonposHomLayerCompatIso A C V W hVW hfixA hfixC) i).hom
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (kerQuotEquiv (cofinalNonposReducedQuot V W hVW)
              (cofinalNonposReducedQuot_surjective V W hVW))
            (resFixedTrivIso (cofinalNonposReducedQuot V W hVW)
              (kerQuotEquiv (cofinalNonposReducedQuot V W hVW)
                (cofinalNonposReducedQuot_surjective V W hVW))
              (fun x => by
                simp only [kerQuotEquiv, QuotientGroup.quotientKerEquivOfSurjective,
                  QuotientGroup.quotientKerEquivOfRightInverse, MulEquiv.coe_mk,
                  Equiv.coe_fn_mk, QuotientGroup.kerLift_mk])
              ((Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
                    ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
                (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
                  ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))) i).inv := by
  classical
  have _ := hi
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : DecidableEq (G ⧸ (V : Subgroup G)) := Classical.decEq _
  let : Fintype ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Classical.decEq _
  set qbar := cofinalNonposReducedQuot V W hVW with hqbar
  set hqs := cofinalNonposReducedQuot_surjective V W hVW with hqs_def
  set Cpar := (Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))).obj
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) with hCpar
  -- Convert `eL_V` (a coefficient `mapIso`) into an identity-relabel compatible pair.
  -- Keep the coefficient iso `φEL` *concrete* (a `let`-bound `homFixedRepIso`, via `set`)
  -- rather than an opaque existential witness, so that its underlying-vector action is
  -- reducible in the final POST coefficient clause.
  classical
  let : TopologicalSpace ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := ⊥
  have : DiscreteTopology ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := ⟨rfl⟩
  set φEL := homFixedRepIso (Rep.quotientToInvariants A (V : Subgroup G))
      (Rep.quotientToInvariants C (V : Subgroup G))
      { toOpenSubgroup :=
          { toSubgroup := (V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)),
            isOpen' := isOpen_discrete _ },
        isNormal' := inferInstance }
      (fun u a => by
        have h := fixedRep_apply_eq_one_of_fixedBy A (W := (V : Subgroup G))
          (V := (V : Subgroup G)) hfixA (u : G ⧸ (V : Subgroup G)) u.property
        rw [h]; rfl) with hφEL_def
  have hφEL :
        cofinalLayerCoeffRepIso ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))
            (Rep.quotientToInvariants A (V : Subgroup G))
            (Rep.quotientToInvariants C (V : Subgroup G))
            (fun u a => by
              have h := fixedRep_apply_eq_one_of_fixedBy A (W := (V : Subgroup G))
                (V := (V : Subgroup G)) hfixA (u : G ⧸ (V : Subgroup G)) u.property
              rw [h]; rfl) i
          = TateCohomology.tateCohomologyIsoOfCompatiblePair (MulEquiv.refl _) φEL i := by
    rw [hφEL_def]
    exact (TateCohomology.tateCohomologyIsoOfCompatiblePair_refl_eq_mapIso _ i).symm
  rw [hφEL]
  -- Turn every `.inv` leg into a `.hom` leg of the reversed compatible pair.
  rw [← tateCP_symm_hom_eq (nonposHomMidQuotEquiv V W hVW)
        (nonposHomMidLayerCompatIso A C V W hVW hfixA) i]
  rw [show homLayerCoeffReductionCohomologyIso A C V V hfixA (le_refl _) i
        = (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (V : Subgroup G)
              (le_refl _)).symm
            (homLayerCoeffReductionIso A C V V hfixA (le_refl _)).symm i).symm from rfl,
      Iso.symm_hom,
      ← tateCP_symm_hom_eq
        (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (V : Subgroup G)
          (le_refl _)).symm
        (homLayerCoeffReductionIso A C V V hfixA (le_refl _)).symm i]
  rw [← tateCP_symm_hom_eq (kerQuotEquiv qbar hqs)
        (resFixedTrivIso qbar (kerQuotEquiv qbar hqs) (kerQuotEquiv_mk qbar hqs) Cpar) i]
  -- Fold both sides into a single compatible-pair iso.
  simp only [← Iso.trans_hom, ← TateCohomology.tateCohomologyIsoOfCompatiblePair_trans]
  refine congrArg Iso.hom
    (TateCohomology.tateCohomologyIsoOfCompatiblePair_congr_group _ _ i ?_ ?_)
  · -- Group-iso equality: both folded relabels send `⟦⟦g⟧⟧ ↦ ⟦⟦g⟧⟧`.
    refine MulEquiv.ext fun z => ?_
    induction z using QuotientGroup.induction_on with
    | H w =>
    induction w using QuotientGroup.induction_on with
    | H g =>
    have hMid : (nonposHomMidQuotEquiv V W hVW).symm
        (QuotientGroup.mk (QuotientGroup.mk g))
        = QuotientGroup.mk (QuotientGroup.mk g) := rfl
    have hQQ : QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (V : Subgroup G)
          (le_refl _) (QuotientGroup.mk (QuotientGroup.mk g))
        = QuotientGroup.mk g :=
      quotientQuotientEquivQuotient_mk_mk (V : Subgroup G) (V : Subgroup G) (le_refl _) g
    have hInf : (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (V : Subgroup G)
          hVW).symm (QuotientGroup.mk g) = QuotientGroup.mk (QuotientGroup.mk g) :=
      QuotientGroup.quotientQuotientEquivQuotient_symm_mk _ _ hVW g
    simp only [MulEquiv.trans_apply, MulEquiv.symm_symm, MulEquiv.refl_apply]
    rw [hQQ, hInf, hMid, kerQuotEquiv_cofinalNonposReducedQuot_symm_mk,
      residualNonposHomQuotEquiv_mk]
  · -- Coefficient linear-map equality: every coefficient iso is identity on vectors.
    -- Coefficient underlying-linear-map equality of the two folded compatible pairs.
    -- Every component coefficient iso (`φEL = homFixedRepIso`, `reverseCoeff` of
    -- `nonposHomMidLayerCompatIso` / `homLayerCoeffReductionIso`, `infTransCoeffIso`,
    -- `residualNonposHomLayerCompatIso`, `reverseCoeff` of `resFixedTrivIso`) is the
    -- identity on the underlying `Hom(A,C)` vectors, so both nested composites agree.
    -- Unlike the pos A-side POST (which closes by `rfl`), the extra `eL_V`/`f1_V`
    -- reindexing layers here break reducible defeq, so it is proved below as an
    -- explicit "identity on vectors" computation.
    let : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
    let : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).hV2
    refine DFunLike.ext _ _ fun x => ?_
    refine LinearMap.ext fun a => ?_
    refine Subtype.ext ?_
    refine Subtype.ext ?_
    -- Distribute both folded compatible-pair coefficient isos to their element-level
    -- action on the invariants vector `x` (then on the `A^V`-par vector `a`), collapsing
    -- the `Iso.refl`/`res`-relabel legs.  The two sides are then, respectively, the
    -- `φEL/HCR/infTrans/mid` chain and the `resFixedTriv/residualCompat` chain applied
    -- to `x` at `a` — each identity on the underlying `Hom(A,C)` vectors.
    simp only [Representation.IntertwiningMap.coe_toLinearMap, Iso.trans_hom, Iso.refl_hom,
      Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.id_apply, Rep.hom_id,
      nonposHomMidLayerCompatIso, nonposHomMidCollapseCoeffIso]
    -- Both chains reduce (definitionally, up to the `W`-fixing witness, absorbed by
    -- `Subtype` proof-irrelevance) to `x`'s underlying `Hom(A^W,C^W)` map applied at the
    -- `W`-fixed vector `a.1.1`; the residual `ihom`-collapse coefficient iso's action is
    -- exactly `residualNonposHomCollapseCoeffIso_hom_hom_apply_coe` (child `-2-3-1-1`).
    refine Eq.trans ?_
      (residualNonposHomCollapseCoeffIso_hom_hom_apply_coe A C V W hVW hfixA hfixC x.val a).symm
    rfl

omit [TotallyDisconnectedSpace G] in
omit [Module.Finite ℤ ↑A] [Module.Free ℤ ↑A] in
set_option backward.isDefEq.respectTransparency false in
/-- **Nonpos Hom-side morphism-level primal deflation-match core** (item-2
deliverable of `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-1-1-1`).

The pure `ModuleCat ℤ` (Tate-cohomology) equality reconciling the honest profinite
Hom-layer deflation `tateProfiniteTransition (ihom A C)` — sandwiched by the two
Noether-III coefficient-reduction isos `f1_W`/`f1_V`
(`homLayerCoeffReductionCohomologyIso`) and the two trivial-action coefficient isos
`eL_W`/`eL_V` (`cofinalLayerCoeffRepIso`) — with the abstract Tate quotient Hom
deflation `finiteHeartHomDeflation` over `q̄ = cofinalNonposReducedQuot V W hVW`,
precomposed by the Hom-side residual coefficient reconciliation
`residualNonposHomCoeffRecon` (`HCR`).  This is the `i ≤ 0` Hom-coefficient analogue
of the landed positive-degree A-side core
`cofinalHomSidePosLayerResidualASidePrimalMatch`.

The `eL` (trivial-action `homFixedRepIso`) collapse is INCLUDED here, at the
`ihom (A^V-par) (C^V-par)` (double-fixed residual) endpoints, because
`finiteHeartHomDeflation` lives on that coefficient while the `f1`-reduced layers
live on `Rep.quotientToInvariants (ihom ·) N`; `eL` is the only bridge between the two, so it must
sit inside this primal match for the RHS to be a genuine `finiteHeartHomDeflation`.

STEP A (this session, machine-checked): `rw [finiteHeartHomDeflation,
tateProfiniteTransition_eq]` exposes both honest deflations, and
`deflation_compatiblePair_naturality_general` rewrites the RHS abstract
`deflation (res q̄ …) q̄.ker` into the concrete `deflation (ihom (A^W) (C^W))
(quotOfQuot W V)` on `G/W` sandwiched by the explicit compatible-pair transports
`(cofinalResidualQuotientEquiv W, φ)` / `(eQ, φQ)`.  This discharges all
deflation-transport-under-relabel content.

STEP B (deferred, `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-1-1-1-2`): the
remaining pure iso/coefficient bookkeeping matching the LHS `eL`/`f1`/`compat
(infTrans)` sandwich around the transition deflation `deflation (Rep.quotientToInvariants (ihom A C)
W) (quotOfQuot W V)` against the RHS `HCR`/`compat(e,φ)`/`compat(eQ,φQ)` sandwich
around `deflation (ihom (A^W) (C^W)) (quotOfQuot W V)` — the two central deflations
differ by the Noether-III coefficient reduction `homLayerCoeffReductionIso`, so this
is genuine (non-`rfl`) content, strictly smaller than the original monolith. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0) ; tn:nakayama-tate (dual form)
-- foundations:inf-res (Prop. 1.29) — nonpos Hom-side primal deflation match
-- Long proof (≈64 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  ≈20 lines re-enter the statement's instance context and `set` the
--   residual coefficients; STEP A is one application of
--   `deflation_compatiblePair_naturality_general`, STEP B three rewrites.
-- * Extract / fix a construction?  PRE, POST and the MID recon are already extracted lemmas.
-- * Suboptimal or circular?  No.
theorem cofinalNonposHomSideLayerResidualPrimalMatch (i : ℤ) (hi : i ≤ 0)
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) (hfixC : IsFixedBy C (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
    letI : DecidableEq (G ⧸ (V : Subgroup G)) := Classical.decEq _
    letI : Fintype ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
    letI : Fintype ((G ⧸ (V : Subgroup G)) ⧸
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Fintype.ofFinite _
    letI : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
    letI : DecidableEq ((G ⧸ (V : Subgroup G)) ⧸
        ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Classical.decEq _
    (cofinalLayerCoeffRepIso ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))
          (Rep.quotientToInvariants A (W : Subgroup G))
          (Rep.quotientToInvariants C (W : Subgroup G))
          (fun u a => by
            have h := fixedRep_apply_eq_one_of_fixedBy A (W := (W : Subgroup G))
              (V := (W : Subgroup G)) (hfixA.mono hVW) (u : G ⧸ (W : Subgroup G)) u.property
            rw [h]; rfl) i).inv
        ≫ (homLayerCoeffReductionCohomologyIso A C W W (hfixA.mono hVW) (le_refl _) i).inv
        ≫ tateProfiniteTransition ((Rep.ihom A).obj C) hVW i hi
        ≫ (homLayerCoeffReductionCohomologyIso A C V V hfixA (le_refl _) i).hom
        ≫ (cofinalLayerCoeffRepIso ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))
          (Rep.quotientToInvariants A (V : Subgroup G))
          (Rep.quotientToInvariants C (V : Subgroup G))
          (fun u a => by
            have h := fixedRep_apply_eq_one_of_fixedBy A (W := (V : Subgroup G))
              (V := (V : Subgroup G)) hfixA (u : G ⧸ (V : Subgroup G)) u.property
            rw [h]; rfl) i).hom
      = ((_root_.tateCohomologyFunctor i).mapIso
            (residualNonposHomCoeffRecon A C V W hVW hfixA hfixC)).hom
        ≫ finiteHeartHomDeflation
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
            (cofinalNonposReducedQuot V W hVW)
            (cofinalNonposReducedQuot_surjective V W hVW)
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) i hi := by
  let : (V : Subgroup G).Normal := V.isNormal'
  let : (W : Subgroup G).Normal := W.isNormal'
  let : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  let : DecidableEq (G ⧸ (W : Subgroup G)) := Classical.decEq _
  let : DecidableEq (G ⧸ (V : Subgroup G)) := Classical.decEq _
  let : Fintype ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Fintype.ofFinite _
  let : Fintype ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Fintype.ofFinite _
  let : DecidableEq ((G ⧸ (W : Subgroup G)) ⧸
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) := Classical.decEq _
  let : DecidableEq ((G ⧸ (V : Subgroup G)) ⧸
      ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))) := Classical.decEq _
  set qbar := cofinalNonposReducedQuot V W hVW with hqbardef
  set Apar := Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
    ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))) with hApardef
  set Cpar := Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
    ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))) with hCpardef
  rw [finiteHeartHomDeflation, tateSurjDeflation, tateProfiniteTransition_eq]
  -- STEP A (machine-checked): rewrite the RHS abstract quotient `deflation` on
  -- `res q̄ (ihom Apar Cpar)` via the general deflation compatible-pair transport
  -- lemma, at the `N_V = N_W = ⊥` residual collapse
  --   Γ = G/W, Γ' = Q_W, e = cofinalResidualQuotientEquiv W,
  --   A_gl = ihom (A^W) (C^W), B = res q̄ (ihom Apar Cpar),
  --   S = quotOfQuot W V, S' = q̄.ker,
  --   eQ = residualNonposHomQuotEquiv, φQ = residualNonposHomLayerCompatIso.
  have hgen := deflation_compatiblePair_naturality_general
    (cofinalResidualQuotientEquiv W)
    ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
      (Rep.quotientToInvariants C (W : Subgroup G)))
    (Rep.res qbar ((Rep.ihom Apar).obj Cpar))
    (residualNonposHomCollapseCoeffIso A C V W hVW hfixA hfixC)
    (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))
    qbar.ker
    (residualNonposHomKer_eq_comap V W hVW)
    (residualNonposHomQuotEquiv V W hVW)
    (residualNonposHomLayerCompatIso A C V W hVW hfixA hfixC)
    (by ext g; rfl)
    (fun x => layerCompatIsoOfTrivial_hom_hom_apply_coe _ _ _ _ _ _ _ _ x)
    i hi
  rw [show ContinuousCohomology.deflation (Rep.res qbar ((Rep.ihom Apar).obj Cpar)) qbar.ker i hi
        = (TateCohomology.tateCohomologyIsoOfCompatiblePair
              (cofinalResidualQuotientEquiv W)
              (residualNonposHomCollapseCoeffIso A C V W hVW hfixA hfixC) i).inv
          ≫ ContinuousCohomology.deflation
              ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
              (Rep.quotientToInvariants C (W : Subgroup G)))
              (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)) i hi
          ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
              (residualNonposHomQuotEquiv V W hVW)
              (residualNonposHomLayerCompatIso A C V W hVW hfixA hfixC) i).hom
      from by rw [hgen, Iso.inv_hom_id_assoc]]
  simp only [Category.assoc]
  -- STEP B: pure iso/coefficient bookkeeping matching the two deflation
  -- sandwiches.  MID reconciles the two central deflations `D_L`/`D_R` via the
  -- identity-relabel compatible pair; PRE folds the source-side
  -- `eL_W`/`f1_W`/`Ce_id` prefix into `HCR'.hom ≫ Ce.inv`; POST folds the
  -- target-side `CeQ_id.inv`/`Cinf`/`f1_V`/`eL_V` suffix into `CeQ.hom ≫ Cker.inv`.
  rw [nonposHomMidDeflationRecon A C i hi V W hVW hfixA]
  simp only [Category.assoc]
  rw [reassoc_of% (cofinalNonposHomSideLayerResidualPrimalMatchPRE A C i V W hVW hfixA hfixC),
    cofinalNonposHomSideLayerResidualPrimalMatchPOST A C i hi V W hVW hfixA hfixC]

end ClassFieldTheory
