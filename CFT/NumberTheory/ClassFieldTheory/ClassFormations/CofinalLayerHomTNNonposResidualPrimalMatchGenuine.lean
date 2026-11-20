/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposResidualPrimalMatch

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.GenuineCSlotCollapse

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuine


/-!
# GENUINE nonpos Hom-side morphism-level primal deflation match
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-6-2`)

This module supplies the DEEP morphism-level content of the parent genuine
coefficient clause `-3-3-6`
(`cofinalNonposReducedHomTransition_eq_finiteHeartHomDeflationGenuineMul`): the
GENUINE, `image(ψ)`-escaping analogue of the landed
`cofinalNonposHomSideLayerResidualPrimalMatch`
(`CofinalLayerHomTNNonposResidualPrimalMatch.lean:892`).

## What changes from the landed (coarse) primal match

The landed match reconciles the two `deflation ≫ tateCohomologyIsoOfCompatiblePair`
presentations over `q̄ = cofinalNonposReducedQuot V W hVW : Q_W ↠ Q_V` with the
COARSE pulled-back C coefficient `res q̄ C^W` (via `residualNonposHomCoeffRecon` +
`finiteHeartHomDeflation`, requiring `hfixC : IsFixedBy C V`).  The GENUINE version
reconciles the SAME two presentations but with the HONEST fine coefficient `C^V`
and the class-formation coefficient descent `φ`, so on the RHS it uses
`finiteHeartHomDeflationGenuine … φ`
(`FiniteNakayamaTatePontryaginNatDeflGenuine.lean:107`) fed the reusable descent
`cofinalNonposGenuineCoeffDescent A C W V hVW` (`GenuineCSlotCollapse.lean:285`,
landed by `-3-3-6-1`).  It therefore needs ONLY `hfixA` (no `hfixC`) and NEVER
introduces `ψ = nonposCoeffTransportTateMor` / any `image(ψ)` cap.

Note on the layer convention: this file mirrors the landed primal match's argument
convention (`V` is the **larger** layer, `hVW : (W : Subgroup G) ≤ (V : Subgroup G)`,
so `q̄ = cofinalNonposReducedQuot V W hVW : Q_W ↠ Q_V`).  The reusable descent
`cofinalNonposGenuineCoeffDescent` uses the FLIPPED naming (its first layer arg is
the finer one), so it is fed here as `cofinalNonposGenuineCoeffDescent A C W V hVW`
— then `cofinalNonposReducedQuot W V hVW` inside the descent is DEFEQ to this file's
`q̄ = cofinalNonposReducedQuot V W hVW` (both `homReducedQuot V W V W hVW hVW`).

CONSTRAINTS.  Cycle-safe (`ClassFormations`-local, no `CFT/Duality/` import).
Carries `[Module.Finite ℤ A]`, `[Module.Free ℤ A]`.  No new axioms.

Source anchors: `blueprint.tex cf:nakayama-tate-profinite` (i ≤ 0, dual form),
`foundations:inf-res` (Prop. 1.29), `cf:inv-map` (ii), `tn:nakayama-tate` (dual form).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep ContinuousCohomology

namespace ClassFieldTheory

universe u v w


variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep.{0, 0, 0} ℤ G)

/-- Layer-triviality helper (local copy of the landed file's private lemma): a class
fixed by `V` induces the trivial action of the residual layer `quotOfQuot W V` on
`Rep.quotientToInvariants A W`. -/
private theorem fixedRep_apply_eq_one_of_fixedBy {k H : Type} [CommRing k] [Group H]
    (A : Rep k H) {W V : Subgroup H} [W.Normal]
    (hfix : IsFixedBy A V) (s : H ⧸ W) (hs : s ∈ TateCohomology.quotOfQuot W V) :
    (Rep.quotientToInvariants A W).ρ s = 1 := by
  obtain ⟨u, hu, hval⟩ := hs
  refine LinearMap.ext fun x => ?_
  change (Rep.quotientToInvariants A W).ρ s x = x
  apply Subtype.ext
  rw [show s = QuotientGroup.mk' W u from hval.symm]
  change A.ρ u (x : A.V) = (x : A.V)
  exact hfix (x : A.V) u hu

/-- **Genuine nonpos Hom-side residual coefficient reconciliation** (`HCR_gen`),
the RHS coefficient recon of the genuine primal match.

This is the genuine analogue of `residualNonposHomCoeffRecon` with the C-slot
transport DROPPED: only the A-slot residual reconciliation
`residualCoeffReconIsoA` (which uses only `hfixA`) is kept, and the C-slot stays
the HONEST fine coefficient `C^W-par`
(`Rep.quotientToInvariants (Rep.quotientToInvariants C W) N_W`).  Concretely
it precomposes the internal hom in the A-slot along
`residualCoeffReconIsoA A V W hVW hfixA : res q̄ (A^V-par) ≅ A^W-par`:

  `ihom (A^W-par) (C^W-par) ≅ ihom (res q̄ (A^V-par)) (C^W-par)`.

The RHS `ihom (res q̄ (A^V-par)) (C^W-par)` is exactly the source coefficient of
`finiteHeartHomDeflationGenuine q̄ hq̄ (A^V-par) (C^W-par) (C^V-par) φ` — the native
internal hom of the genuine fine module `D = C^W-par`, with NO `res q̄` wrapping
(contrast the coarse `residualNonposHomCoeffRecon`, whose target is
`res q̄ (ihom (A^V-par) (C^V-par))`). -/
-- blueprint.tex tn:nakayama-tate (dual form) — GENUINE nonpos Hom-side RHS coefficient recon
@[implicit_reducible]
noncomputable def residualNonposHomCoeffReconGenuine (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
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
      (Rep.ihom (Rep.res (cofinalNonposReducedQuot V W hVW)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
            ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))).obj
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
          ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) :=
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  -- A-slot only: precompose `ihom (·) (C^W-par)` along `res q̄ (A^V-par) ≅ A^W-par`.
  ihomPreIso (residualCoeffReconIsoA A V W hVW hfixA)
    (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
      ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))

/-- **GENUINE nonpos Hom-side residual collapse coefficient iso** (`φ` input to the
general deflation transport lemma, honest-C^W variant).  The genuine analogue of
`residualNonposHomCollapseCoeffIso`
(`CofinalLayerHomTNNonposResidualPrimalMatch.lean:171`) with the C-slot kept as the
HONEST fine `C^W-par` (`Rep.quotientToInvariants (Rep.quotientToInvariants C W) N_W`): NO `hfixC`,
NO
`residualCoeffReconIsoC`, NO `cofinalNonposCoeffTransport` C-slot.

Under the `N_W = ⊥` cofinal collapse the domain internal-hom coefficient
`ihom (A^W) (C^W)` on `G/W`, pulled back along the residual group iso
`e = cofinalResidualQuotientEquiv W : Q_W ≃* G/W`, is identified with the NATIVE
genuine reduced Hom coefficient `ihom (res q̄ A^V-par) (C^W-par)` on `Q_W` — exactly
the source coefficient of `finiteHeartHomDeflationGenuine q̄ hq̄ A^V-par C^W-par …`
(`(Rep.ihom (Rep.res q̄ A^V-par)).obj (C^W-par)`, native, NOT `res q̄` of an ihom).

Built by mirroring the landed coarse `residualNonposHomCollapseCoeffIso` `≪≫`-chain
but with the last two legs (the coarse `cofinalNonposCoeffTransport`, needing hfixC,
and the `(resIhomIso q̄ _ _).symm` reassembly) REPLACED by the single honest A-slot
reconciliation `residualNonposHomCoeffReconGenuine` (which uses only `hfixA` and
keeps the C-slot as the honest fine `C^W-par`):
  1. `resIhomIso e (A^W) (C^W)` — peel `res e` inside the internal hom.
  2. `ihomPreIso (cofinalResidualLayerCollapseIso A W) …` — descend `res e (A^W)` to
     the double-fixed layer `A^W-par` (A-slot, contravariant).
  3. `(ihom A^W-par).mapIso (cofinalResidualLayerCollapseIso C W).symm` — descend
     `res e (C^W)` to `C^W-par` (C-slot, covariant).
  4. `residualNonposHomCoeffReconGenuine A C V W hVW hfixA` — A-slot residual
     reconciliation `ihom (A^W-par)(C^W-par) ≅ ihom (res q̄ A^V-par)(C^W-par)`.

This is the `φ : Rep.res e A ≅ B` argument for
`deflation_compatiblePair_naturality_general` at `(Γ, Γ') = (G/W, Q_W)`,
`A = ihom (A^W)(C^W)`, `B = ihom (res q̄ A^V-par)(C^W-par)`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (dual form)
-- GENUINE nonpos Hom-side residual collapse coeff iso (honest C^W, no hfixC)
@[implicit_reducible]
noncomputable def residualNonposHomCollapseCoeffIsoGenuine (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom
        ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj (Rep.quotientToInvariants C
            (W : Subgroup G))) ≅
      (Rep.ihom (Rep.res (cofinalNonposReducedQuot V W hVW)
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
            ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))).obj
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
          ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) :=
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
    -- honest A-slot residual reconciliation (keeps C-slot as honest fine `C^W-par`)
    residualNonposHomCoeffReconGenuine A C V W hVW hfixA

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Underlying-vector action of `residualNonposHomCollapseCoeffIsoGenuine`.**  The
genuine analogue of `residualNonposHomCollapseCoeffIso_hom_hom_apply_coe`
(`CofinalLayerHomTNNonposResidualPrimalMatch.lean:222`): for an internal-hom vector
`x1 : Hom(A^W, C^W)` and an `A^V`-par vector `a`, the `.hom.hom` of the genuine
collapse coefficient iso applied to `x1` and evaluated at `a` is — on underlying `C.V`
vectors — just `x1` applied to the `W`-fixed underlying vector `a.1.1`.

Every leg of the `≪≫`-chain defining `residualNonposHomCollapseCoeffIsoGenuine`
(`resIhomIso ≪≫ ihomPreIso ≪≫ (Rep.ihom _).mapIso ≪≫ residualNonposHomCoeffReconGenuine`)
is the identity on the underlying `A.V`/`C.V` vectors — `resIhomIso`
(`LinearEquiv.refl`), the collapse isos `cofinalResidualLayerCollapseIso =
layerQuotientInvariantsIso`, and the honest A-slot reconciliation
`residualNonposHomCoeffReconGenuine = ihomPreIso (residualCoeffReconIsoA …)` (which
keeps the C-slot as the honest `C^W-par`) — so the chain collapses to `x1` on the
`W`-fixed vector.  Subtype proof-irrelevance absorbs the differing `W`-fixing
witnesses; after `simp only` folding the iso composition the goal closes by `rfl`.
Needed by the genuine POST clause. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29); tn:nakayama-tate (dual form)
-- underlying-vector action of the GENUINE nonpos Hom-side residual collapse coeff iso
lemma residualNonposHomCollapseCoeffIsoGenuine_hom_hom_apply_coe
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G))
    (x1 : ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj (Rep.quotientToInvariants C
        (W : Subgroup G))).V)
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
    letI : Module ℤ (↑(Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) : Type) :=
      (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
        ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants A (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants A (W : Subgroup G)).hV2
    letI : Module ℤ (↑(Rep.quotientToInvariants C (W : Subgroup G)) : Type) :=
      (Rep.quotientToInvariants C (W : Subgroup G)).hV2
    (((show (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))).V →ₗ[ℤ]
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
              ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))).V
          from (residualNonposHomCollapseCoeffIsoGenuine A C V W hVW hfixA).hom.hom x1) a).val).val
      = ((show (Rep.quotientToInvariants A (W : Subgroup G)).V →ₗ[ℤ] (Rep.quotientToInvariants C
          (W : Subgroup G)).V from x1)
            ⟨a.val.val, fun s => a.val.property ⟨(s : G), hVW s.property⟩⟩).val := by
  simp only [residualNonposHomCollapseCoeffIsoGenuine, residualNonposHomCoeffReconGenuine,
    Iso.trans_hom, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  rfl

/-- **Generic layer-collapse coefficient iso from a compatible-pair ISO** (honest
analogue of `layerCompatIsoOfTrivial` that does NOT require trivial action).  For a
group iso `e : H₁ ≃* H₂` with a compatible coefficient ISO `φ : Rep.res e B ≅ D`,
normal subgroups `S₂ ⭋ H₂`, `S₁ ⭋ H₁` with `S₁ = S₂.comap e` (`hS`), and a descended
quotient relabel `eQ : (H₁/S₁) ≃* (H₂/S₂)` compatible with `e` (`hcompat`), `φ`
restricts to an iso of the fixed layers

  `Rep.res eQ (Rep.quotientToInvariants B S₂) ≅ Rep.quotientToInvariants D S₁`.

Unlike `layerCompatIsoOfTrivial` this needs NO `htriv₁`/`htriv₂`: because `φ` is a
full iso of `H₁`-reps, forward/backward invariance of the fixed layers follows from
`φ`'s equivariance together with `S₁ = S₂.comap e` (exactly `fixedRepCompatIso`).  It
is the honest tool for the GENUINE nonpos deflation, where `S₂ = quotOfQuot W V` does
NOT act trivially on `ihom(A^W)(C^W)` (that would need `hfixC`), so
`layerCompatIsoOfTrivial` is not applicable.  Built by pinning `eQ` to the canonical
`quotRelabelEquiv e S₂` (from `hcompat`) and invoking `fixedRepCompatIso`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — generic trivial-free layer collapse coeff iso
noncomputable def layerCompatIsoOfCompat {k : Type} [CommRing k]
    {H₁ H₂ : Type} [Group H₁] [Group H₂] (e : H₁ ≃* H₂)
    {B : Rep k H₂} {D : Rep k H₁} (φ : Rep.res e.toMonoidHom B ≅ D)
    (S₂ : Subgroup H₂) [S₂.Normal] (S₁ : Subgroup H₁) [S₁.Normal]
    (eQ : (H₁ ⧸ S₁) ≃* (H₂ ⧸ S₂))
    (hcompat : ∀ z : H₁, eQ (QuotientGroup.mk z) = QuotientGroup.mk (e z))
    (hS : S₁ = S₂.comap e.toMonoidHom) :
    Rep.res eQ.toMonoidHom (Rep.quotientToInvariants B S₂) ≅ Rep.quotientToInvariants D S₁ :=
  -- Direct construction (NOT via `subst hS; rw [heQ]; exact fixedRepCompatIso`, whose
  -- `Eq.rec`/`Eq.mpr` block the `rfl`-apply the POST coefficient clause needs): the
  -- underlying forward map is EXACTLY `φ.hom` on `.1`, so `(…).hom.hom x .1 = φ.hom.hom
  -- x.1` holds by `rfl`.  Only the (proof-irrelevant) membership witnesses use `hS` (via
  -- `fixedRepCompat_memFwd`/`memBwd`), and the equivariance descends from `φ`'s via
  -- `hcompat` — mirroring `layerCompatIsoOfTrivial` but with `φ`-derived invariance.
  Rep.mkIso <| Representation.Equiv.mk
    { toFun := fun x => ⟨φ.hom.hom x.val, by
        subst hS; exact ContinuousCohomology.fixedRepCompat_memFwd e S₂ φ x⟩
      invFun := fun y => ⟨φ.inv.hom y.val, by
        subst hS; exact ContinuousCohomology.fixedRepCompat_memBwd e S₂ φ y⟩
      map_add' := fun x y => Subtype.ext (map_add φ.hom.hom x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul φ.hom.hom c x.val)
      left_inv := fun x => Subtype.ext (by
        have h := ConcreteCategory.congr_hom φ.hom_inv_id x.val
        simpa only [Rep.hom_comp, Rep.hom_id, Representation.IntertwiningMap.comp_apply,
          Representation.IntertwiningMap.id_apply] using h)
      right_inv := fun y => Subtype.ext (by
        have h := ConcreteCategory.congr_hom φ.inv_hom_id y.val
        simpa only [Rep.hom_comp, Rep.hom_id, Representation.IntertwiningMap.comp_apply,
          Representation.IntertwiningMap.id_apply] using h) }
    (by
      intro g
      refine QuotientGroup.induction_on g fun z => ?_
      refine LinearMap.ext fun x => ?_
      apply Subtype.ext
      have hc := Rep.hom_comm_apply φ.hom z x.val
      change φ.hom.hom ((Rep.quotientToInvariants B S₂).ρ (eQ.toMonoidHom (QuotientGroup.mk z))
          x).val
          = D.ρ z (φ.hom.hom x.val)
      rw [show eQ.toMonoidHom (QuotientGroup.mk z) = QuotientGroup.mk (e z) from hcompat z]
      change φ.hom.hom (B.ρ (e z) x.val) = _
      rw [← hc]
      rfl)

/-- **Underlying-vector action of `layerCompatIsoOfCompat`.**  On underlying vectors the
layer compat iso applies `φ`'s underlying map to `x.1` (the API lemma consumers use instead of
unfolding the structure-built `Rep.mkIso`; mirrors `layerCompatIsoOfTrivial_hom_hom_apply_coe`). -/
lemma layerCompatIsoOfCompat_hom_hom_apply_coe {k : Type} [CommRing k]
    {H₁ H₂ : Type} [Group H₁] [Group H₂] (e : H₁ ≃* H₂)
    {B : Rep k H₂} {D : Rep k H₁} (φ : Rep.res e.toMonoidHom B ≅ D)
    (S₂ : Subgroup H₂) [S₂.Normal] (S₁ : Subgroup H₁) [S₁.Normal]
    (eQ : (H₁ ⧸ S₁) ≃* (H₂ ⧸ S₂))
    (hcompat : ∀ z : H₁, eQ (QuotientGroup.mk z) = QuotientGroup.mk (e z))
    (hS : S₁ = S₂.comap e.toMonoidHom) (x : (Rep.quotientToInvariants B S₂).V) :
    ((layerCompatIsoOfCompat e φ S₂ S₁ eQ hcompat hS).hom.hom x).val = φ.hom.hom x.val := rfl

/-- **GENUINE nonpos Hom-side residual layer coefficient iso** (`φQ` input to the
general deflation transport lemma, honest-C^W variant): the genuine analogue of
`residualNonposHomLayerCompatIso`
(`CofinalLayerHomTNNonposResidualPrimalMatch.lean:355`), the `φQ` on the
`S₂ = quotOfQuot W V`-fixed layer, built from the honest genuine collapse iso
`residualNonposHomCollapseCoeffIsoGenuine` via `layerCompatIsoOfCompat` at
`eQ = residualNonposHomQuotEquiv V W hVW`, `S₁ = q̄.ker` (with
`hS = residualNonposHomKer_eq_comap`).

DELIVERABLE-REALIZATION NOTE.  The child deliverable suggested building this via
`layerCompatIsoOfTrivial` reusing `residualNonposHomIhomTrivial`.  That is NOT
achievable here: `residualNonposHomIhomTrivial` requires `hfixC` (the residual
quotient `quotOfQuot W V` acts trivially on `ihom(A^W)(C^W)` only when `C` is fixed
by `V`, since the `C`-slot conjugation factor `C.ρ u` is the identity only under
`hfixC`).  Without `hfixC` the `S₂`-fixed layer is a PROPER subobject (exactly the
`image(ψ)` cap the genuine route escapes).  The honest realization uses
`layerCompatIsoOfCompat` (needs only that `φ` is an iso plus `S₁ = S₂.comap e`), which
gives the SAME iso `deflation_compatiblePair_naturality_general` consumes as `φQ`
(both are pinned to `fixedRepCompatIso` there), while carrying only `hfixA`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — GENUINE nonpos Hom-side residual layer coeff iso
@[implicit_reducible]
noncomputable def residualNonposHomLayerCompatIsoGenuine (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
    letI : (V : Subgroup G).Normal := V.isNormal'
    letI : (W : Subgroup G).Normal := W.isNormal'
    letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
      Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
      Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
    Rep.res (residualNonposHomQuotEquiv V W hVW).toMonoidHom
        (Rep.quotientToInvariants ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
            (Rep.quotientToInvariants C (W : Subgroup G)))
          (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))) ≅
      Rep.quotientToInvariants
        ((Rep.ihom (Rep.res (cofinalNonposReducedQuot V W hVW)
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))))).obj
          (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
            ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))))
        (cofinalNonposReducedQuot V W hVW).ker :=
  letI : (V : Subgroup G).Normal := V.isNormal'
  letI : (W : Subgroup G).Normal := W.isNormal'
  letI : ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))).Normal :=
    Subgroup.Normal.map V.isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))).Normal :=
    Subgroup.Normal.map W.isNormal' _ (QuotientGroup.mk'_surjective _)
  layerCompatIsoOfCompat (cofinalResidualQuotientEquiv W)
    (residualNonposHomCollapseCoeffIsoGenuine A C V W hVW hfixA)
    (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))
    (cofinalNonposReducedQuot V W hVW).ker
    (residualNonposHomQuotEquiv V W hVW)
    (fun _ => rfl)
    (residualNonposHomKer_eq_comap V W hVW)

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **GENUINE POST clause** of the STEP-B pure compatible-pair composition identity in
`cofinalNonposHomSideLayerResidualPrimalMatchGenuine`
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-6-2-3`).  The genuine analogue of
`cofinalNonposHomSideLayerResidualPrimalMatchPOST`: the target-side iso equality
reconciling the identity-relabel compatible pair `CeQ_id` (MID), the inflation-
transition transport `Cinf`, and the two coefficient-reduction / trivial-action isos
`f1_V`, `eL_V` against the residual quotient pair `CeQ` and the ker-quotient
compatible pair `Cker`, as morphisms:

    CeQ_id.inv ≫ Cinf.hom ≫ f1_V.hom ≫ eL_V.hom = CeQ.hom ≫ Cker.inv .

The LHS `f1_V`/`eL_V` suffix is IDENTICAL to the landed coarse POST; only the RHS
differs: `CeQ` uses the honest genuine layer compat iso
`residualNonposHomLayerCompatIsoGenuine` (no `hfixC`) and `Cker` is the compatible-
pair iso from `finiteHeartHomDeflationGenuine`'s definition, whose coefficient is the
class-formation descent `cofinalNonposGenuineCoeffDescent A C W V hVW` (honest
`C^V`/`C^W` split).  The crux underlying-vector identity is now the genuine collapse
coeff apply lemma `residualNonposHomCollapseCoeffIsoGenuine_hom_hom_apply_coe`. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — GENUINE nonpos Hom-side STEP-B POST clause
-- Long proof (≈125 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  ≈30 lines re-enter the statement's instance context and name the
--   coefficient iso `φEL`; the group-iso clause is a pointwise computation on `⟦⟦g⟧⟧`, and the
--   coefficient clause an "identity on vectors" computation.
-- * Extract / fix a construction?  Done: the two coset computations now use the landed coarse
--   POST's API lemmas `kerQuotEquiv_cofinalNonposReducedQuot_symm_mk` /
--   `residualNonposHomQuotEquiv_mk` (−27 lines, and the default-transparency rewrite they hid is
--   gone).  The rest folds five compatible pairs into one, the same intrinsic bookkeeping as the
--   landed coarse POST (`CofinalLayerHomTNNonposResidualPrimalMatch.lean`).
-- * Suboptimal or circular?  No; it mirrors the landed coarse POST step for step.
theorem cofinalNonposHomSideLayerResidualPrimalMatchPOSTGenuine (i : ℤ) (hi : i ≤ 0)
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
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
            (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (V : Subgroup G) hVW).symm
            (TateCohomology.infTransCoeffIso ((Rep.ihom A).obj C)
              (W : Subgroup G) (V : Subgroup G) hVW) i).hom
        ≫ (homLayerCoeffReductionCohomologyIso A C V V hfixA (le_refl _) i).hom
        ≫ (cofinalLayerCoeffRepIso ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))
            (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants C
                (V : Subgroup G))
            (fun u a => by
              have h := fixedRep_apply_eq_one_of_fixedBy A (W := (V : Subgroup G))
                (V := (V : Subgroup G)) hfixA (u : G ⧸ (V : Subgroup G)) u.property
              rw [h]; rfl) i).hom
      = (TateCohomology.tateCohomologyIsoOfCompatiblePair (residualNonposHomQuotEquiv V W hVW)
            (residualNonposHomLayerCompatIsoGenuine A C V W hVW hfixA) i).hom
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (kerQuotEquiv (cofinalNonposReducedQuot V W hVW)
              (cofinalNonposReducedQuot_surjective V W hVW))
            (cofinalNonposGenuineCoeffDescent A C W V hVW) i).inv := by
  -- `hi` is kept for `port-source`'s signature (rule 5); the match holds in every degree.
  have _ := hi
  classical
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
            (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants C
                (V : Subgroup G))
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
        (cofinalNonposGenuineCoeffDescent A C W V hVW) i]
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
    -- reindexing layers here break reducible defeq, so this is deferred as a
    -- self-contained "identity on vectors" computation.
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
      (residualNonposHomCollapseCoeffIsoGenuine_hom_hom_apply_coe A C V W hVW hfixA x.val a).symm
    rfl

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **GENUINE PRE clause** (source side) of the STEP-B reduction for
`cofinalNonposHomSideLayerResidualPrimalMatchGenuine` (child
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-6-2-2`).  The genuine analogue of the
landed `cofinalNonposHomSideLayerResidualPrimalMatchPRE`
(`CofinalLayerHomTNNonposResidualPrimalMatch.lean:504`).  Folds the two source-side
factors `eL_W` (`cofinalLayerCoeffRepIso`) and `f1_W`
(`homLayerCoeffReductionCohomologyIso`) against the MID identity-relabel compatible
pair `Ce_id`, matching the HONEST residual reconciliation `HCR_gen`
(`residualNonposHomCoeffReconGenuine`, A-slot only, no `hfixC`) against the genuine
collapse compatible pair `Ce`
(`residualNonposHomCollapseCoeffIsoGenuine`).  The LHS `eL_W`/`f1_W`/`Ce_id` prefix
is IDENTICAL to the landed coarse PRE (no `hfixC`); only the RHS coefficient
endpoints differ (honest fine `C^W-par` in place of the coarse pulled-back
`res q̄ C^W`), so it needs ONLY `hfixA`.  The residual `(★★)` match after cancelling
`HCR_gen` is coefficient-agnostic (depends only on the shared prefix `P`), so its
proof carries over verbatim. -/
-- blueprint.tex foundations:inf-res (Prop. 1.29) — GENUINE nonpos Hom-side STEP-B PRE clause
-- Long proof (≈120 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  Mostly: ≈10 lines re-enter the statement's `letI` instance
--   context, ≈45 lines are the explicit `set` coefficient composites (`P`, `gW`, `psi1`) and the
--   unfoldings `heL`/`hf1` that name them; the proof proper is three compatible-pair moves
--   (coefficient naturality, `_trans`, `_congr_group`), each a few lines.
-- * Extract / fix a construction?  Considered, as for the landed coarse PRE: the general
--   "absorb a coefficient iso into a compatible pair" lemma is
--   `tateCohomologyIsoOfCompatiblePair_naturality` itself, and `hCeIso` is specific to
--   `residualNonposHomCollapseCoeffIsoGenuine`.  The remaining length is the bookkeeping of five
--   distinct coefficient isos and is intrinsic to the statement.
-- * Suboptimal or circular?  No; same shape as the landed coarse PRE.
theorem cofinalNonposHomSideLayerResidualPrimalMatchPREGenuine (i : ℤ)
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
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
          (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants C
              (W : Subgroup G))
          (fun u a => by
            have h := fixedRep_apply_eq_one_of_fixedBy A (W := (W : Subgroup G))
              (V := (W : Subgroup G)) (hfixA.mono hVW) (u : G ⧸ (W : Subgroup G)) u.property
            rw [h]; rfl) i).inv
        ≫ (homLayerCoeffReductionCohomologyIso A C W W (hfixA.mono hVW) (le_refl _) i).inv
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair (MulEquiv.refl _)
            (nonposHomMidCollapseCoeffIso A C V W hVW hfixA) i).hom
      = ((_root_.tateCohomologyFunctor i).mapIso
            (residualNonposHomCoeffReconGenuine A C V W hVW hfixA)).hom
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
            (cofinalResidualQuotientEquiv W)
            (residualNonposHomCollapseCoeffIsoGenuine A C V W hVW hfixA) i).inv := by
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
        ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj (Rep.quotientToInvariants C
            (W : Subgroup G))) ≅
      (Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
          ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))).obj
        (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
          ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G)))) :=
    resIhomIso (cofinalResidualQuotientEquiv W).toMonoidHom
        (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants C
            (W : Subgroup G)) ≪≫
      ihomPreIso (cofinalResidualLayerCollapseIso A W)
        (Rep.res (cofinalResidualQuotientEquiv W).toMonoidHom (Rep.quotientToInvariants C
            (W : Subgroup G))) ≪≫
      (Rep.ihom (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G))
          ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))).mapIso
        (cofinalResidualLayerCollapseIso C W).symm with hP
  -- Coefficient-naturality collapse: `Ce = CP(e, P) ≪≫ HCR'`, cancelling the `HCR'`
  -- factor on the RHS of the goal (mirrors STEP 1 of the pos PRE).
  have hcomp :
      (Rep.resFunctor (cofinalResidualQuotientEquiv W).toMonoidHom).map
          (𝟙 ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
              (Rep.quotientToInvariants C (W : Subgroup G))))
        ≫ (residualNonposHomCollapseCoeffIsoGenuine A C V W hVW hfixA).hom
      = P.hom ≫ (residualNonposHomCoeffReconGenuine A C V W hVW hfixA).hom := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp, hP]
    simp only [residualNonposHomCollapseCoeffIsoGenuine, residualNonposHomCoeffReconGenuine,
      Iso.trans_hom, Category.assoc]
  have hnat := TateCohomology.tateCohomologyIsoOfCompatiblePair_naturality
    (cofinalResidualQuotientEquiv W)
    P (residualNonposHomCollapseCoeffIsoGenuine A C V W hVW hfixA)
    (𝟙 _) (residualNonposHomCoeffReconGenuine A C V W hVW hfixA).hom hcomp i
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  have hCeIso :
      TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W)
          (residualNonposHomCollapseCoeffIsoGenuine A C V W hVW hfixA) i
        = TateCohomology.tateCohomologyIsoOfCompatiblePair (cofinalResidualQuotientEquiv W) P i
          ≪≫ (_root_.tateCohomologyFunctor i).mapIso
              (residualNonposHomCoeffReconGenuine A C V W hVW hfixA) := by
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
     homFixedRepIso (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants C
         (W : Subgroup G))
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
          (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants C
              (W : Subgroup G))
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
    psi1 phred.symm gW.inv (𝟙 (Rep.quotientToInvariants ((Rep.ihom A).obj C)
        (W : Subgroup G))) hcomp1 i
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

variable [Module.Finite ℤ A] [Module.Free ℤ A]

omit [Module.Finite ℤ A] [Module.Free ℤ A] [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **GENUINE nonpos Hom-side morphism-level primal deflation match** (deliverable of
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-6-2`).

The genuine, `image(ψ)`-escaping analogue of the landed
`cofinalNonposHomSideLayerResidualPrimalMatch`.  The LHS is IDENTICAL to the landed
match (the honest profinite Hom-layer deflation `tateProfiniteTransition (ihom A C)`
sandwiched by the two Noether-III `f1`-reductions and the two trivial-action `eL`
coefficient isos).  Only the RHS changes: the coefficient recon is the HONEST fine
`residualNonposHomCoeffReconGenuine` (A-slot only, no `hfixC`), and the deflation is
`finiteHeartHomDeflationGenuine … φ` deflating the genuine fine module `D = C^W-par`
over `q̄.ker`, fed the reusable descent `cofinalNonposGenuineCoeffDescent A C W V hVW`.

Proof deferred within this open task `class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-6-2`
(scaffold: def + faithful statement compile; the deep proof is the remaining work) —
the genuine deflation-presentation reconciliation: STEP-A compatible-pair transport of the
abstract `deflation (ihom(res q̄ A^V-par) C^W-par) q̄.ker` to the concrete
`tateProfiniteTransition` deflation on `G/W`, plus the STEP-B MID/PRE/POST peel — the
genuine analogue of the landed `nonposHomMidDeflationRecon`/`…PRE`/`…POST` chain, with
the honest C^V/C^W split replacing the coarse `res q̄ C^W`). -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0) ; tn:nakayama-tate (dual form)
-- foundations:inf-res (Prop. 1.29) — GENUINE nonpos Hom-side primal deflation match
-- Long proof (≈64 lines); three questions (PORT_STANDARD.md §3 rule 6):
-- * Is the length necessary?  ≈20 lines re-enter the statement's instance context and `set` the
--   residual coefficients; STEP A is one application of
--   `deflation_compatiblePair_naturality_general`, STEP B three rewrites.
-- * Extract / fix a construction?  PRE, POST and the MID recon are already extracted lemmas.
-- * Suboptimal or circular?  No; the landed coarse match has the same shape.
theorem cofinalNonposHomSideLayerResidualPrimalMatchGenuine (i : ℤ) (hi : i ≤ 0)
    (V W : OpenNormalSubgroup G)
    (hVW : (W : Subgroup G) ≤ (V : Subgroup G))
    (hfixA : IsFixedBy A (V : Subgroup G)) :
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
          (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants C
              (W : Subgroup G))
          (fun u a => by
            have h := fixedRep_apply_eq_one_of_fixedBy A (W := (W : Subgroup G))
              (V := (W : Subgroup G)) (hfixA.mono hVW) (u : G ⧸ (W : Subgroup G)) u.property
            rw [h]; rfl) i).inv
        ≫ (homLayerCoeffReductionCohomologyIso A C W W (hfixA.mono hVW) (le_refl _) i).inv
        ≫ tateProfiniteTransition ((Rep.ihom A).obj C) hVW i hi
        ≫ (homLayerCoeffReductionCohomologyIso A C V V hfixA (le_refl _) i).hom
        ≫ (cofinalLayerCoeffRepIso ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G)))
          (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants C
              (V : Subgroup G))
          (fun u a => by
            have h := fixedRep_apply_eq_one_of_fixedBy A (W := (V : Subgroup G))
              (V := (V : Subgroup G)) hfixA (u : G ⧸ (V : Subgroup G)) u.property
            rw [h]; rfl) i).hom
      = ((_root_.tateCohomologyFunctor i).mapIso
            (residualNonposHomCoeffReconGenuine A C V W hVW hfixA)).hom
        ≫ finiteHeartHomDeflationGenuine
            (cofinalNonposReducedQuot V W hVW)
            (cofinalNonposReducedQuot_surjective V W hVW)
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
              ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))))
            (Rep.quotientToInvariants (Rep.quotientToInvariants C (V : Subgroup G))
              ((V : Subgroup G).map (QuotientGroup.mk' (V : Subgroup G))))
            (cofinalNonposGenuineCoeffDescent A C W V hVW) i hi := by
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
  set CparW := Rep.quotientToInvariants (Rep.quotientToInvariants C (W : Subgroup G))
    ((W : Subgroup G).map (QuotientGroup.mk' (W : Subgroup G))) with hCparWdef
  rw [finiteHeartHomDeflationGenuine, tateProfiniteTransition_eq]
  -- STEP A (machine-checked): rewrite the RHS abstract quotient `deflation` on the
  -- native genuine coefficient `ihom (res q̄ A^V-par) (C^W-par)` via the general
  -- deflation compatible-pair transport lemma, at the `N_V = N_W = ⊥` residual
  -- collapse: Γ = G/W, Γ' = Q_W, e = cofinalResidualQuotientEquiv W,
  -- A_gl = ihom (A^W) (C^W), B = ihom (res q̄ A^V-par) (C^W-par),
  -- S = quotOfQuot W V, S' = q̄.ker, eQ = residualNonposHomQuotEquiv,
  -- φ = residualNonposHomCollapseCoeffIsoGenuine,
  -- φQ = residualNonposHomLayerCompatIsoGenuine.  (No `hfixC`.)
  have hgen := deflation_compatiblePair_naturality_general
    (cofinalResidualQuotientEquiv W)
    ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj (Rep.quotientToInvariants C
        (W : Subgroup G)))
    ((Rep.ihom (Rep.res qbar Apar)).obj CparW)
    (residualNonposHomCollapseCoeffIsoGenuine A C V W hVW hfixA)
    (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G))
    qbar.ker
    (residualNonposHomKer_eq_comap V W hVW)
    (residualNonposHomQuotEquiv V W hVW)
    (residualNonposHomLayerCompatIsoGenuine A C V W hVW hfixA)
    (by ext g; rfl)
    (fun x => layerCompatIsoOfCompat_hom_hom_apply_coe _ _ _ _ _ _ _ x)
    i hi
  rw [show ContinuousCohomology.deflation ((Rep.ihom (Rep.res qbar Apar)).obj CparW) qbar.ker i hi
        = (TateCohomology.tateCohomologyIsoOfCompatiblePair
              (cofinalResidualQuotientEquiv W)
              (residualNonposHomCollapseCoeffIsoGenuine A C V W hVW hfixA) i).inv
          ≫ ContinuousCohomology.deflation
              ((Rep.ihom (Rep.quotientToInvariants A (W : Subgroup G))).obj
              (Rep.quotientToInvariants C (W : Subgroup G)))
              (TateCohomology.quotOfQuot (W : Subgroup G) (V : Subgroup G)) i hi
          ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair
              (residualNonposHomQuotEquiv V W hVW)
              (residualNonposHomLayerCompatIsoGenuine A C V W hVW hfixA) i).hom
      from by rw [hgen, Iso.inv_hom_id_assoc]]
  simp only [Category.assoc]
  -- STEP B: pure iso/coefficient bookkeeping matching the two deflation sandwiches.
  -- MID (LANDED, reused as-is: needs only hfixA; its central deflation on
  -- `ihom (A^W) (C^W)` matches STEP-A's `A_gl`) reconciles the LHS central deflation;
  -- PRE/POST fold the surrounding source-/target-side prefixes/suffixes.
  rw [nonposHomMidDeflationRecon A C i hi V W hVW hfixA]
  simp only [Category.assoc]
  rw [reassoc_of% (cofinalNonposHomSideLayerResidualPrimalMatchPREGenuine A C i V W hVW hfixA),
    cofinalNonposHomSideLayerResidualPrimalMatchPOSTGenuine A C i hi V W hVW hfixA]

end ClassFieldTheory
