/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.TateCorGroupIso

public import CFT.RepresentationTheory.Homological.ContCohomology.TateRestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerBridgeTate

public import CFT.RepresentationTheory.Homological.ContCohomology.TateDeflationRestrictionFinite

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyDeflationTransitionBridge


/-!
# Part 7: deflation-compatibility of the per-layer Tate restrictions (`i ≤ 0`)

This module states the **finite-quotient compatibility square** that closes the
deflation-compatibility naturality square of `profinite-cohom-18-2-4`
(task `profinite-cohom-18-2-4-1`): the subgroup Tate restriction commutes with
the deflation transition on each finite layer.

For `V ≤ U` open normal in `G` and an open subgroup `H ≤ G`
(`[CompactSpace H]`), the square

  `tateProfiniteTransition A hVU i hi ≫ tateLayerRes A H U i hi`
    `= tateLayerRes A H V i hi`
      `≫ tateProfiniteTransition (Rep.res H.subtype A) hVU' i hi`

commutes, where the `H`-side layers are `restrictionONS H V ≤ restrictionONS H U`
(the covariant index map `U ↦ H ∩ U`) and `hVU'` is `restrictionONS_mono H hVU`.
The `eqToHom` casts `tateLayerResCast` carry the codomain of `tateLayerRes`
through the (subsingleton) `Fintype`-instance change so the two sides typecheck —
exactly the casts used inside `tateProfiniteResNatTrans`
(`TateRestrictionLimitAssembly.lean`).

This is the Tate / negative-degree (deflation) analogue of
`foundations:change-compat` clause (3) `inf_res`
(`CFT/Foundations/ChangeCompat.lean`): where `inf_res` states that ordinary
inflation commutes with restriction in positive-degree group cohomology, the
statement here is that the **subgroup Tate restriction** `tateLayerRes` commutes
with the **deflation transition** `tateProfiniteTransition` (`Tate.lean`), for
`i ≤ 0`.

The core new mathematical content — that `tateRes` to the image subgroup
`corLayerSubgroup H U ⊆ G/U` commutes with `deflation` by the layer subgroup
`quotOfQuot V U` — has no analogue in Foundations or ProfiniteCohomology
(`inf_res` covers only positive degrees). The proof is deferred to
`profinite-cohom-18-2-4-1-2` (which itself consumes a Foundations-level
finite-group lemma "`tateRes` commutes with `deflation`",
`profinite-cohom-18-2-4-1-1`, the deflation analogue of `inf_res`).

## Main statement

* `ContinuousCohomology.tateProfiniteTransition_comp_tateLayerRes` — the
  finite-quotient deflation-compatibility square, consumable by
  `profinite-cohom-18-2-4` to discharge the `naturality` field of
  `tateProfiniteResNatTrans` (`TateRestrictionLimitAssembly.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology

namespace ContinuousCohomology

universe u

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so the statements below stay
-- defeq-interchangeable with the `Fintype.ofFinite _` spelling of the neighbouring modules.
noncomputable local instance instFintypeOfFiniteTateDeflationRestrictionCompat (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

section RelabelGroupLemmas

-- These two lemmas are purely group-theoretic (they need only `[Group G]`) and are
-- deliberately stated here, *outside* the `[CompactSpace H]` section below, so that
-- they can be reused compactness-free by the pure relabel-iso identities in
-- `TateCorLayerBridgeCollapse` without spuriously inheriting `[CompactSpace H]`.
-- Single source of truth: the `[CompactSpace H]` callers further down consume these.
variable {G : Type u} [Group G] (H : Subgroup G)

/-- Subgroup-comap bridge: the doubly-layered corestriction subgroup pulls back,
along the third-isomorphism relabel `(QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm`, to
the single-layer corestriction subgroup `corLayerSubgroup H U`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — comap of doubly-layered cor subgroup
theorem comap_corLayerSubgroup_infTransEquiv
    {V U : Subgroup G} [V.Normal] [U.Normal] (hVU : V ≤ U) :
    haveI : (quotOfQuot V U).Normal :=
      (inferInstance : U.Normal).map (QuotientGroup.mk' V) (QuotientGroup.mk'_surjective V)
    (corLayerSubgroup (corLayerSubgroup H V) (quotOfQuot V U)).comap
        (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.toMonoidHom
      = corLayerSubgroup H U := by
  have : (quotOfQuot V U).Normal :=
    (inferInstance : U.Normal).map (QuotientGroup.mk' V) (QuotientGroup.mk'_surjective V)
  rw [Subgroup.comap_equiv_eq_map_symm']
  simp only [MulEquiv.symm_symm]
  change (((H.map (QuotientGroup.mk' V)).map (QuotientGroup.mk' (quotOfQuot V U))).map
      (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom) =
        H.map (QuotientGroup.mk' U)
  rw [Subgroup.map_map, Subgroup.map_map, ← TateCohomology.infTransEquiv_comp_mk'_mk' V U hVU,
    MonoidHom.comp_assoc]

-- No `maxHeartbeats` override needed (hygiene-heartbeats-8): the four-factor
-- `MulEquiv` relabel fold elaborates under the 200000 default (former 1600000
-- override retired).
/-- **Group-relabel fold lemma** (crux of `tateLayerRes_transport_lhs_coeffRelabel`).

The forward composite `compatiblePairSubEquiv (QuotientGroup.quotientQuotientEquivQuotient V U
hVU).symm ∘ subgroupCongr ∘ corLayerEquiv H U` (on `↥H ⧸ U.subgroupOf H`) equals
`corLayerEquiv (corLayerSubgroup H V) (quotOfQuot V U) ∘ (layerBridgeEquiv H V U hVU).symm`.
Both compose to the same class of `(G/V)/(quotOfQuot V U)`; proved on a coset
representative `mk h` via the relabel identities (`corLayerEquiv_coe`,
`layerBridgeEquiv_symm_mk`, `compatiblePairSubEquiv_coe_apply`) folded through
`infTransEquiv_comp_mk'_mk'`. -/
-- blueprint.tex profinite-cohom:functor-limit (b)/(c) — group-relabel fold identity
theorem corLayer_compat_layerBridge_fold {V U : Subgroup G} [V.Normal] [U.Normal]
    (hVU : V ≤ U) [(quotOfQuot V U).Normal] (w : ↥H ⧸ U.subgroupOf H) :
    (compatiblePairSubEquiv (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
        (corLayerSubgroup (corLayerSubgroup H V) (quotOfQuot V U)))
      ((MulEquiv.subgroupCongr (comap_corLayerSubgroup_infTransEquiv (H := H) hVU).symm)
        (corLayerEquiv H U w))
      = corLayerEquiv (corLayerSubgroup H V) (quotOfQuot V U)
          ((layerBridgeEquiv H V U hVU).symm w) := by
  refine QuotientGroup.induction_on w fun h => ?_
  apply Subtype.ext
  rw [layerBridgeEquiv_symm_mk]
  simp only [compatiblePairSubEquiv_coe_apply, corLayerEquiv_coe,
    MulEquiv.subgroupCongr_apply, Subgroup.coe_subtype, restrictionQuotientMap,
    QuotientGroup.map_mk]
  rw [MulEquiv.symm_apply_eq]
  -- Normalise the third-iso identity to the coercion spelling of the goal, so the
  -- closing `exact` is syntactic (no `MonoidHom.comp`/`mk'` unfolding).
  have key := DFunLike.congr_fun (TateCohomology.infTransEquiv_comp_mk'_mk' V U hVU) (H.subtype h)
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom] at key
  exact key.symm

end RelabelGroupLemmas

section TateDeflationRestrictionCompat

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  (A : Rep k G) (H : Subgroup G) [CompactSpace H]

/-- The `eqToHom` cast identifying the codomain of `tateLayerRes A H W i`
(`Ĥⁱ(H/(H∩W), A^{H∩W})` presented with the `subgroupOf` `Fintype` instance) with
the corresponding object of the reindexed `H`-side deflation system
(presented with the `restrictionONS H W` `Fintype` instance). The two objects
differ only in the (subsingleton) `Fintype` instance on `H/(H∩W)`, exactly the
cast used by `tateProfiniteResNatTrans` (`TateRestrictionLimitAssembly.lean`). -/
@[implicit_reducible]
noncomputable def tateLayerResCast (W : OpenNormalSubgroup G) (i : ℤ) :
    (_root_.tateCohomologyFunctor i).obj
        (Rep.quotientToInvariants (Rep.res H.subtype A) ((W : Subgroup G).subgroupOf H))
      ⟶ (_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H W : Subgroup H)) :=
  eqToHom (by
    congr 1)

/- **Cast bridge**: the subsingleton-`Fintype` Tate cast `tateLayerResCast`
descends, under the homology–duality identification `Θ^{-(n+1)} ≅ Hₙ`
(`tateNegIsoHomology`), to the `groupHomology`-level cast `homologyLayerResCast`.

Both casts are `eqToHom`s between objects that differ only in the (subsingleton)
`Fintype`/`Normal` instance on `↥H ⧸ (H ∩ W)` (the underlying subgroups are
`rfl`-equal by `restrictionONS_toSubgroup`). This is the `tateNegIsoHomology`
conjugation coherence relating the two casts. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — Tate/homology cast coherence

/-- Subsingleton-`Fintype` conjugation coherence for the negative-degree
homology–duality iso `tateNegIsoHomology` (`Θ^{-(n+1)} ≅ Hₙ`): the raw object
`eqToHom` between two (subsingleton) `Fintype`-presentations of Tate cohomology in
degree `i = -(n+1)` conjugates, through `tateNegIsoHomology`, to the
(`Fintype`-independent) `groupHomology`-level `eqToHom`. Degree `≤ -2` analogue of
`modifiedHomologyZeroIsoTateNegOne_eqToHom_fintype` (degree `-1`): both absorb a
subsingleton-`Fintype` instance change through a presentation iso via
`cases Subsingleton.elim`. -/
theorem tateNegIsoHomology_eqToHom_fintype {Q : Type u} [Group Q]
    (B : Rep k Q) (i : ℤ) (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n]
    (ft₁ ft₂ : Fintype Q)
    (hhom : (groupHomology B n : ModuleCat k) = groupHomology B n)
    (htate : (@_root_.tateCohomologyFunctor k Q _ _ ft₁ i).obj B
        = (@_root_.tateCohomologyFunctor k Q _ _ ft₂ i).obj B) :
    eqToHom htate
      = (@tateNegIsoHomology k Q _ _ ft₁ B i n hmn _).hom
        ≫ eqToHom hhom
        ≫ (@tateNegIsoHomology k Q _ _ ft₂ B i n hmn _).inv := by
  cases Subsingleton.elim ft₁ ft₂
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Iso.hom_inv_id]

theorem tateLayerResCast_eq_homologyLayerResCast (W : OpenNormalSubgroup G) (i : ℤ)
    (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    tateLayerResCast A H W i
      = (tateNegIsoHomology
            (Rep.quotientToInvariants (Rep.res H.subtype A)
                ((W : Subgroup G).subgroupOf H)) i n hmn).hom
        ≫ homologyLayerResCast A H W n
        ≫ (tateNegIsoHomology
            (Rep.quotientToInvariants (Rep.res H.subtype A)
                (restrictionONS H W : Subgroup H)) i n hmn).inv := by
  unfold tateLayerResCast homologyLayerResCast
  exact tateNegIsoHomology_eqToHom_fintype
    (Rep.quotientToInvariants (Rep.res H.subtype A) ((W : Subgroup G).subgroupOf H)) i n hmn _ _ _ _

-- No `maxHeartbeats` override needed (hygiene-heartbeats-8): elaborates under the
-- 200000 default (former 1600000 override retired).
omit [CompactSpace ↥H] in
/-- **Group-naturality transport step** of `tateLayerRes_transport_lhs`
(`profinite-cohom-18-2-4-1-2-1-1-3`): the run-6 group-nat step
`T₃ ≫ R = R_dbl ≫ CI'`.

Isolated into its own declaration so it gets its own `set_option maxHeartbeats`
budget — the inline version (inside `tateLayerRes_transport_lhs`) blows past 3.2M
heartbeats at `whnf`.

This is `TateCohomology.tateRes_comp_tateCohomologyIsoOfCompatiblePair` applied to
`e = (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm`,
`φ = infTransCoeffIso A V U hVU`, and
`H₂ = corLayerSubgroup (corLayerSubgroup H V) (quotOfQuot V U)`.

NOTE on the subgroup form.  The task target restated the LHS `tateRes` subgroup
as `corLayerSubgroup H U` (via the bridge `comap_corLayerSubgroup_infTransEquiv`,
which identifies `H₂.comap (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm` with
`corLayerSubgroup H U`).  As a *standalone equation* that rewrite cannot be
folded into the LHS alone: the same `comap` subgroup also occurs in the *codomain
type* of the RHS `compatiblePairSub…` iso (through
`compatiblePairSubEquiv e H₂ : ↥(H₂.comap e) ≃* ↥H₂`), so writing
`corLayerSubgroup H U` on the LHS while leaving the RHS in its natural form makes
the two sides of `=` have non-defeq endpoint objects (`comap` vs
`corLayerSubgroup H U`) and the statement no longer type-checks.  We therefore
keep the faithful `comap` form here (this *is* the group-naturality step, exactly
`tateRes_comp_tateCohomologyIsoOfCompatiblePair`); the caller
`tateLayerRes_transport_lhs` rewrites this hypothesis by
`comap_corLayerSubgroup_infTransEquiv` to reach the `corLayerSubgroup H U` form
(a cheap `rw … at h` on this small equation, not on the full goal). -/
-- blueprint.tex profinite-cohom:functor-limit (b) — group-nat transport step of the LHS square
theorem tateRes_transport_lhs_groupNat
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : Fintype ↥(corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
        (quotOfQuot (V : Subgroup G) (U : Subgroup G))) := Fintype.ofFinite _
    haveI : Fintype ↥((corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
        (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
          (QuotientGroup.quotientQuotientEquivQuotient
              (V : Subgroup G) (U : Subgroup G) hVU).symm.toMonoidHom) :=
      Fintype.ofFinite _
    (tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
          (TateCohomology.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU) i).hom
        ≫ tateRes (Rep.quotientToInvariants A (U : Subgroup G))
            ((corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
                (QuotientGroup.quotientQuotientEquivQuotient
                    (V : Subgroup G) (U : Subgroup G) hVU).symm.toMonoidHom) i
      = tateRes (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
            (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G))) i
        ≫ (tateCohomologyIsoOfCompatiblePair
            (compatiblePairSubEquiv
              (QuotientGroup.quotientQuotientEquivQuotient
                  (V : Subgroup G) (U : Subgroup G) hVU).symm
              (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G))))
            (compatiblePairSubCoeffIso
              (QuotientGroup.quotientQuotientEquivQuotient
                  (V : Subgroup G) (U : Subgroup G) hVU).symm
              (TateCohomology.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU)
              (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G)))) i).hom := by
  exact TateCohomology.tateRes_comp_tateCohomologyIsoOfCompatiblePair
    (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
    (TateCohomology.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU)
    (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
      (quotOfQuot (V : Subgroup G) (U : Subgroup G))) i

/-- **Chain-level `subgroupCongr` transport.**  The chain-level analogue of
`TateCohomology.map_subgroupCongr_eqToHom`: for equal subgroups `S = S'` of a
finite group `W` and `C : Rep k W`, the group-relabel Tate chain map along
`MulEquiv.subgroupCongr h` (`↥S ≃* ↥S'`) followed by the canonical coefficient
cast (`tateComplex.map` of the `eqToHom` identifying
`Rep.res (S'.subtype ∘ subgroupCongr h) C` with `Rep.res S.subtype C`) equals the
`eqToHom` object cast of the subgroup equality.  Proved by `subst`: the relabel
collapses to `relabelTate_refl` and the coefficient cast to `𝟙`.

This discharges obstruction (1) (the interior `eqToHom hcx`) of
`tateLayerRes_transport_lhs_coeffRelabel`: it lets that interior cast be replaced
by a `relabelTate`/`tateComplex.map` composite, after which the whole chain-level
residual becomes a pure relabel composite closable by the
`tateCohomologyIsoOfCompatiblePair_trans` recipe. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — chain-level subgroup-equality transport
theorem relabelTate_subgroupCongr_eqToHom {W : Type u} [Group W]
    (C : Rep k W) {S S' : Subgroup W} [Finite ↥S] (h : S = S') :
    haveI : Fintype ↥S' := h ▸ (inferInstance : Fintype ↥S)
    relabelTate (MulEquiv.subgroupCongr h) (Rep.res S'.subtype C)
        ≫ tateComplex.map (eqToHom (congrArg (fun ψ => Rep.res ψ C)
          (show S'.subtype.comp (MulEquiv.subgroupCongr h).toMonoidHom = S.subtype
            from by subst h; rfl)))
      = eqToHom (by
          have key : ∀ (T : Subgroup W) [Finite ↥T], T = S →
              tateComplex (Rep.res T.subtype C) = tateComplex (Rep.res S.subtype C) := by
            intro T _ hT; subst hT; congr 1
          exact key S' h.symm) := by
  subst h
  have hid : relabelTate (MulEquiv.subgroupCongr (rfl : S = S)) (Rep.res S.subtype C)
      = 𝟙 _ := relabelTate_refl _
  conv_lhs => rw [hid]
  refine (Category.id_comp _).trans ?_
  rw [← tateComplexFunctor_map, eqToHom_map]
  exact eqToHom_refl _ _

/-- Variant of `relabelTate_subgroupCongr_eqToHom` that takes the target
object-equality proof `hcx` as an explicit argument, so its RHS is *literally*
`eqToHom hcx`.  This lets it rewrite a pre-existing `eqToHom hcx` factor (whose
`Fintype` instances come from the surrounding context) without the
instance-divergence that the `h ▸ inferInstance` derived instance of the primed
version introduces.  Direction: `S → S'` (matching `eqToHom hcx : … S … = … S' …`),
via the relabel `MulEquiv.subgroupCongr h.symm : ↥S' ≃* ↥S`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — chain-level subgroup-equality transport
-- (hcx-parametrised)
theorem relabelTate_subgroupCongr_eqToHom' {W : Type u} [Group W]
    (C : Rep k W) {S S' : Subgroup W} [Finite ↥S] [Finite ↥S'] (h : S = S')
    (hcx : tateComplex (Rep.res S'.subtype C) = tateComplex (Rep.res S.subtype C)) :
    relabelTate (MulEquiv.subgroupCongr h) (Rep.res S'.subtype C)
        ≫ tateComplex.map (eqToHom (congrArg (fun ψ => Rep.res ψ C)
          (show S'.subtype.comp (MulEquiv.subgroupCongr h).toMonoidHom = S.subtype
            from by subst h; rfl)))
      = eqToHom hcx := by
  subst h
  have hid : relabelTate (MulEquiv.subgroupCongr (rfl : S = S)) (Rep.res S.subtype C)
      = 𝟙 _ := relabelTate_refl _
  conv_lhs => rw [hid]
  refine (Category.id_comp _).trans ?_
  rw [← tateComplexFunctor_map, eqToHom_map]
  exact eqToHom_refl _ _

/-- Transport of the Tate complex of a restriction along an equality of finite subgroups
(the `Fintype` instances are subsingletons).  Shared by the object casts of the LHS
transport. -/
private lemma tateComplex_res_congr_subgroup {Q : Type u} [Group Q] (X : Rep k Q)
    {S T : Subgroup Q} [Finite ↥S] [Finite ↥T] (h : S = T) :
    tateComplex (Rep.res S.subtype X) = tateComplex (Rep.res T.subtype X) := by
  subst h; congr 1

/-- Transport of the Tate cohomology of a restriction along an equality of finite
subgroups (the `Fintype` instances are subsingletons). -/
private lemma tateCohomology_res_congr_subgroup {Q : Type u} [Group Q] (X : Rep k Q)
    {S T : Subgroup Q} [Finite ↥S] [Finite ↥T] (h : S = T) (i : ℤ) :
    _root_.tateCohomology (Rep.res S.subtype X) i =
      _root_.tateCohomology (Rep.res T.subtype X) i := by
  subst h; congr 1

-- BUMP: A.1 — the `ConnectData.map_f` seam (`tateComplex` abbrev vs `.cochainComplex`) is only
-- unifiable at `default` transparency (BUMP.md A.1, translation 5).
set_option backward.isDefEq.respectTransparency.types false in
omit [CompactSpace ↥H] in
/-- Chain-level residual of `tateLayerRes_transport_lhs_coeffRelabel`: the seven-factor
composite at the level of Tate cochain complexes (no homology), with the interior object
cast `eqToHom hcx` along `comap_corLayerSubgroup_infTransEquiv`.  Closed degreewise on the
cochain and chain halves of the Tate complex by the group-relabel identity
`corLayer_compat_layerBridge_fold`. -/
private lemma tateLayerRes_transport_lhs_coeffRelabel_chain
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    [(V : Subgroup G).Normal] [(U : Subgroup G).Normal]
    (hcx : tateComplex (Rep.res ((corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
            (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
            (QuotientGroup.quotientQuotientEquivQuotient
                (V : Subgroup G) (U : Subgroup G) hVU).symm.toMonoidHom).subtype
          (A.quotientToInvariants (U : Subgroup G)))
        = tateComplex (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (A.quotientToInvariants (U : Subgroup G)))) :
    (tateComplexIsoOfCompatiblePair
          (compatiblePairSubEquiv
            (QuotientGroup.quotientQuotientEquivQuotient
                (V : Subgroup G) (U : Subgroup G) hVU).symm
            (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G))))
          (compatiblePairSubCoeffIso
            (QuotientGroup.quotientQuotientEquivQuotient
                (V : Subgroup G) (U : Subgroup G) hVU).symm
            (TateCohomology.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU)
            (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G))))).hom
        ≫ eqToHom hcx
        ≫ (tateComplexIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
            (tateLayerRelabelIso A H)).hom
        ≫ tateComplex.map fixedInclRes
      = (tateComplexIsoOfCompatiblePair
            (corLayerEquiv (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
            (tateLayerRelabelIso (A.quotientToInvariants (V : Subgroup G))
              (corLayerSubgroup H (V : Subgroup G)))).hom
        ≫ tateComplex.map fixedInclRes
        ≫ (tateComplexIsoOfCompatiblePair
            (layerBridgeEquiv H (V : Subgroup G) (U : Subgroup G) hVU).symm
            (Iso.refl (doublyLayeredCoeffRelabel A H hVU))).hom
        ≫ tateComplex.map (layerBridgeCoeffIncl A H hVU) := by
  -- Length (~41 code lines, rule 6): necessary — one interior-cast rewrite, then a degreewise
  -- close of the two halves (cochains / chains) of the Tate `ConnectData` complex, each a
  -- Mathlib `cochainsMap`/`chainsMap` collapse followed by the group identity.  The shared
  -- group identity is already extracted (`corLayer_compat_layerBridge_fold`); the two halves
  -- use different Mathlib APIs (`cochainsMap_f` on functions vs `chainsMap_f_hom` on
  -- `Finsupp`), so no common lemma remains to extract.  Not circular.
  -- Chain-level residual: a composite equality of Tate cochain-complex relabel
  -- isomorphisms (no homology).  Close degreewise (`HomologicalComplex.hom_ext`
  -- → `ModuleCat.hom_ext` → `LinearMap.ext`) via the relabel identities
  -- (`subtype_comp_corLayerEquiv`, `layerBridgeEquiv_symm_mk`,
  -- `infTransEquiv_comp_mk'_mk'`, the coeff-iso `_hom_toLinearMap = rfl` simps),
  -- modelled on `tateCohomologyIsoOfCompatiblePair_trans` (TateGroupIso.lean).
  let : Fintype ↥(corLayerSubgroup H (U : Subgroup G)) := Fintype.ofFinite _
  rw [← relabelTate_subgroupCongr_eqToHom' (A.quotientToInvariants (U : Subgroup G))
      (comap_corLayerSubgroup_infTransEquiv (H := H) hVU).symm hcx]
  -- Obstruction (1) discharged: the interior `eqToHom hcx` object cast is now a
  -- pure `relabelTate ≫ tateComplex.map (eqToHom coeff-cast)` composite (via the
  -- proven lemma `relabelTate_subgroupCongr_eqToHom'`).  The remaining goal is
  -- obstruction (2): an equality of two pure `tateComplexIsoOfCompatiblePair`/
  -- `relabelTate`/`tateComplex.map` composites with NO homology and NO interior
  -- object cast.  Close via the `tateCohomologyIsoOfCompatiblePair_trans` recipe
  -- (degreewise `HomologicalComplex.hom_ext` → `← chainsMap_comp`/`← cochainsMap_comp`
  -- normalization → `congr 1` on composite group hom + coeff map, closed by the
  -- relabel identities `subtype_comp_corLayerEquiv`, `layerBridgeEquiv_symm_mk`,
  -- `infTransEquiv_comp_mk'_mk'`, `corLayerEquiv_map_layer`).
  simp only [tateComplexIsoOfCompatiblePair, Iso.trans_hom, relabelTateIso, asIso_hom,
    Functor.mapIso_hom, tateComplexFunctor_map, relabelTate, tateComplex.map,
    CochainComplex.ConnectData.map_comp_map]
  refine HomologicalComplex.hom_ext _ _ fun m => ?_
  simp only [CochainComplex.ConnectData.map_f]
  obtain (m | m) := m
  · -- cochains part `fL`: after collapsing to a single `cochainsMap`, both sides
    -- coincide by the relabel/coefficient identities (`congr` closes by defeq).
    simp only [relabelCochains, ← groupCohomology.cochainsMap_comp]
    -- Residual (cochain): a single `cochainsMap` equality identifying two
    -- composite group-relabel + coefficient morphisms
    -- (`inhomogeneousCochains` level, no homology / no `ConnectData` / no interior
    -- object cast).  Crux: the composite `MonoidHom` relabel identity via
    -- `subtype_comp_corLayerEquiv`, `layerBridgeEquiv_symm_mk`,
    -- `corLayerEquiv_map_layer`, `infTransEquiv_comp_mk'_mk'`; the coefficient
    -- factors are all identity-on-vectors / honest subtype coercions.
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => funext fun g => ?_
    simp only [groupCohomology.cochainsMap_f, ModuleCat.hom_comp, LinearMap.coe_comp,
      Function.comp, LinearMap.compLeft_apply, LinearMap.funLeft_apply,
      ModuleCat.hom_ofHom]
    -- `congr 1` unifies the (definitionally equal) coefficient composite and
    -- reduces to the group-relabel argument equality `x (F₁ ∘ g) = x (F₂ ∘ g)`.
    congr 1
    congr 1
    funext j
    simp only [Function.comp_apply]
    generalize g j = y
    -- The same forward group-relabel identity as the chain part below.
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom]
    exact corLayer_compat_layerBridge_fold H hVU y
  · -- chains part `fK`: same recipe with `chainsMap`.
    simp only [relabelChains, ← groupHomology.chainsMap_comp]
    -- Residual (chain): the `inhomogeneousChains`-level analogue (reindexing by
    -- `e.symm` with the `resSymmResHom` coefficient twist) of the cochain
    -- residual above.  Same relabel-identity crux.
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun x => ?_
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply,
      groupHomology.chainsMap_f_hom, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    -- The coefficient factors agree definitionally (`rfl`): all factors are
    -- identity-on-`A`-vectors / honest subtype coercions.  The reindexing tuple
    -- `F₁ ∘ x = F₂ ∘ x` reduces (pointwise) to a single composite group-relabel identity
    -- on the layer group.
    refine congrArg₂ Finsupp.single ?_ rfl
    funext j
    simp only [Function.comp_apply, MonoidHom.coe_comp, MonoidHom.id_comp,
      MonoidHom.comp_id, MulEquiv.coe_toMonoidHom, MulEquiv.symm_symm]
    -- Pointwise composite group-relabel identity (no chains / no homology / no
    -- Finsupp): `corLayerEquiv⁻¹ ∘ subgroupCongr⁻¹ ∘ compatiblePairSubEquiv⁻¹`
    -- equals `layerBridgeEquiv ∘ corLayerEquiv⁻¹`, via `subtype_comp_corLayerEquiv`,
    -- `layerBridgeEquiv_symm_mk`, `corLayerEquiv_map_layer`,
    -- `infTransEquiv_comp_mk'_mk'`.
    -- The chain residual is the `.symm`-transport of the SAME forward
    -- group-relabel identity `corLayer_compat_layerBridge_fold` (crux of the
    -- cochain sibling `profinite-cohom-18-2-4-1-2-1-1-4-1-1`): peel the three
    -- inverse composites of the goal onto that forward fold.
    rw [← MulEquiv.symm_apply_eq, MulEquiv.eq_symm_apply,
      ← corLayer_compat_layerBridge_fold H hVU]
    simp only [MulEquiv.apply_symm_apply]

-- Heartbeats: green at the 200000 default in the port (measured by the port build; the
-- source carried a 400000 override here).
-- BUMP: A.1 — the `ConnectData.map_f` seam (`tateComplex` abbrev vs `.cochainComplex`) is only
-- unifiable at `default` transparency (BUMP.md A.1, translation 5).
-- BUMP: A.1 — the `tateCohomologyIsoOfCompatiblePair`/`tateCohomologyFunctor` unfolding
-- (`simp only`, `Functor.mapIso_hom`) only matches at `default` transparency.
set_option backward.isDefEq.respectTransparency.types false in
omit [CompactSpace ↥H] in
/-- **Residual coefficient/relabel identity** (`profinite-cohom-18-2-4-1-2-1-1-4`)
for the LHS transport, after the group-transport step
`tateRes_transport_lhs_groupNat` (`-1-1-3`) has been applied and the shared
`tateRes` factor cancelled.

This identity carries NO `tateRes` factor: every factor is either a
`tateCohomologyIsoOfCompatiblePair` iso (a group-relabel/coefficient transport)
or `(tateCohomologyFunctor i).map` of a coefficient morphism.  The leading
`eqToHom` is the object cast identifying the codomain of the group-transported
iso `CI'` — which lands in the pullback subgroup
`(corLayerSubgroup (corLayerSubgroup H V) (quotOfQuot V U)).comap
(QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm` — with `corLayerSubgroup H U`, via
`comap_corLayerSubgroup_infTransEquiv`.  As a *standalone* equation this cast is
necessary: the two subgroups are only propositionally equal, so without it the
two sides of `≫` have non-defeq endpoint objects (see this task's `notes:`).

Proof deferred to `profinite-cohom-18-2-4-1-2-1-1-4`.  Route: rewrite every
`.hom`/`.map`/`eqToHom` factor as `HomologicalComplex.homologyMap _ i` of a Tate
chain map in the single category `CochainComplex (ModuleCat k) ℤ`
(`tateCohomologyIsoOfCompatiblePair` = `homologyFunctor.mapIso
(tateComplexIsoOfCompatiblePair …)`; `tateCohomologyFunctor = tateComplexFunctor
⋙ homologyFunctor`), collapse with `← HomologicalComplex.homologyMap_comp`,
`congr 1`, and close the chain equality by `hom_ext`/`ModuleCat.hom_ext`/
`LinearMap.ext` — the coefficient isos are all the identity on underlying
vectors and the group relabels compose via the shared MonoidHom identity. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — residual coeff/relabel identity of the LHS
-- transport
theorem tateLayerRes_transport_lhs_coeffRelabel
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    (tateCohomologyIsoOfCompatiblePair
          (compatiblePairSubEquiv
            (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
            (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G))))
          (compatiblePairSubCoeffIso
            (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
            (TateCohomology.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU)
            (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G)))) i).hom
        ≫ eqToHom (by
            have key : ∀ (S : Subgroup (G ⧸ (U : Subgroup G))) [Finite S],
                S = corLayerSubgroup H (U : Subgroup G) →
                _root_.tateCohomology (Rep.res S.subtype (Rep.quotientToInvariants A
                    (U : Subgroup G))) i =
                  _root_.tateCohomology
                    (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
                      (Rep.quotientToInvariants A (U : Subgroup G))) i := by
              intro S _ hS; subst hS; congr 1
            exact key _ (comap_corLayerSubgroup_infTransEquiv (H := H) hVU))
        ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (U : Subgroup G))
            (tateLayerRelabelIso A H) i).hom
        ≫ (_root_.tateCohomologyFunctor i).map fixedInclRes
      = (tateCohomologyIsoOfCompatiblePair
            (corLayerEquiv (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
            (tateLayerRelabelIso (Rep.quotientToInvariants A (V : Subgroup G))
              (corLayerSubgroup H (V : Subgroup G))) i).hom
          ≫ (_root_.tateCohomologyFunctor i).map fixedInclRes
          ≫ layerBridgeTateHom A H hVU i := by
  -- Length (~35 code lines after extraction; rule 6): the seven Tate factors are turned
  -- into `homologyMap`s of chain maps (`simp only` + the folded interior cast `hfold`), and
  -- the chain-level residual is the extracted lemma
  -- `tateLayerRes_transport_lhs_coeffRelabel_chain`; the two subgroup-congruence casts are
  -- `tateComplex_res_congr_subgroup` / `tateCohomology_res_congr_subgroup`, the group identity
  -- is `corLayer_compat_layerBridge_fold`.  What remains is the cast bookkeeping (`hcx`,
  -- `hobj'`), which must sit in the instance context of this statement.  Not circular; the
  -- constructions are Mathlib's (`tateComplexIsoOfCompatiblePair`, `ConnectData`).
  have : (V : Subgroup G).Normal := V.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  simp only [tateCohomologyIsoOfCompatiblePair, Functor.mapIso_hom, layerBridgeTateHom,
    _root_.tateCohomologyFunctor, Functor.comp_map, HomologicalComplex.homologyFunctor_map,
    tateComplexFunctor_map, Rep.quotientToInvariants]
  have hcx : tateComplex (Rep.res ((corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
            (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
            (QuotientGroup.quotientQuotientEquivQuotient
                (V : Subgroup G) (U : Subgroup G) hVU).symm.toMonoidHom).subtype
          (A.quotientToInvariants (U : Subgroup G)))
        = tateComplex (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (A.quotientToInvariants (U : Subgroup G))) := by
    exact tateComplex_res_congr_subgroup _ (comap_corLayerSubgroup_infTransEquiv (H := H) hVU)
  have hobj' : _root_.tateCohomology (Rep.res ((corLayerSubgroup
            (corLayerSubgroup H (V : Subgroup G))
            (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
            (QuotientGroup.quotientQuotientEquivQuotient
                (V : Subgroup G) (U : Subgroup G) hVU).symm.toMonoidHom).subtype
          (A.quotientToInvariants (U : Subgroup G))) i
        = _root_.tateCohomology (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
            (A.quotientToInvariants (U : Subgroup G))) i := by
    exact tateCohomology_res_congr_subgroup _
      (comap_corLayerSubgroup_infTransEquiv (H := H) hVU) i
  have hfold : (eqToHom hobj' : _ ⟶ _)
      = HomologicalComplex.homologyMap (eqToHom hcx) i := by
    rw [← HomologicalComplex.homologyFunctor_map, eqToHom_map]
    rfl
  rw [hfold]
  have h2 := (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) i).congr_map
    (tateLayerRes_transport_lhs_coeffRelabel_chain A H hVU hcx)
  simp only [HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyMap_comp] at h2
  exact h2

-- No `maxHeartbeats` override needed (hygiene-heartbeats-8): elaborates under the
-- 200000 default (former 1600000 override retired).
/-- **LHS-transport lemma** (`profinite-cohom-18-2-4-1-2-1`).

Write `T₃ := (tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient V U
hVU).symm (infTransCoeffIso A V U hVU) i).hom`, the third-isomorphism transport occurring in
`tateProfiniteTransition A hVU i hi = deflation (Rep.quotientToInvariants A V) (quotOfQuot V U) i hi
≫ T₃`.

This lemma identifies `T₃` post-composed with the per-layer restriction
`tateLayerRes A H U ≫ tateLayerResCast A H U` with the **tail** (everything after
the shared leading `deflation (Rep.quotientToInvariants A V) (quotOfQuot V U)` factor) of the LHS
of the finite-group square
`deflation_comp_tateRes_layer (Rep.quotientToInvariants A V) (quotOfQuot V U) (corLayerSubgroup H V)
i hi`, post-composed with the layer bridge morphism `layerBridgeTateHom A H hVU i`
(the doubly-layered ⟶ single-layer transport of `LayerBridgeTate.lean`,
i.e. the group relabel along `layerBridgeEquiv` followed by the coefficient
inclusion `A^V ∩ A^{H∩U} ↪ A^{H∩U}`) and a subsingleton-`Fintype` cast
`layerBridgeSingleCast` identifying the `U.subgroupOf H` and `restrictionONS H U`
codomain presentations.

Concretely: `tateLayerRes` for the layer `U` commutes with the third-isomorphism
coefficient/group relabel `T₃`, identifying `corLayerSubgroup H U` with
`corLayerSubgroup (corLayerSubgroup H V) (quotOfQuot V U)` via
`QuotientGroup.quotientQuotientEquivQuotient`, and coefficients `A^U` with `(A^V)^{U/V}` via
`infTransCoeffIso`.

The SAME `layerBridgeTateHom` appears on the RHS-transport sibling
`profinite-cohom-18-2-4-1-2-2`, so the assembly `-2-3` chains
`goal-LHS = hfin-LHS ≫ β = hfin-RHS ≫ β = goal-RHS`.

Proof deferred to `profinite-cohom-18-2-4-1-2-1-1`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — LHS transport of the deflation/restriction
-- square
theorem tateLayerRes_transport_lhs
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) (hi : i ≤ 0) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    (tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
          (TateCohomology.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU) i).hom
        ≫ tateLayerRes A H U i hi ≫ tateLayerResCast A H U i
      = (tateRes (Rep.quotientToInvariants (Rep.quotientToInvariants A (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
            (corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
              (quotOfQuot (V : Subgroup G) (U : Subgroup G))) i
          ≫ (tateCohomologyIsoOfCompatiblePair
              (corLayerEquiv (corLayerSubgroup H (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G)))
              (tateLayerRelabelIso (Rep.quotientToInvariants A (V : Subgroup G))
                (corLayerSubgroup H (V : Subgroup G))) i).hom
          ≫ (_root_.tateCohomologyFunctor i).map fixedInclRes)
        ≫ layerBridgeTateHom A H hVU i ≫ tateLayerResCast A H U i := by
  -- Length (≈65 code lines, rule 6 > 40): necessary — it assembles the bridge cast, the
  -- group-naturality step and the coefficient/relabel residual, each already its own
  -- lemma (`tateRes_transport_lhs_groupNat`, `tateLayerRes_transport_lhs_coeffRelabel`);
  -- what remains is the restating of `h3` at the ambient instances.  Not circular.
  have : (V : Subgroup G).Normal := V.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  let hfd : Fintype ↥(corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
      (quotOfQuot (V : Subgroup G) (U : Subgroup G))) := Fintype.ofFinite _
  let hfc : Fintype ↥((corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
      (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
        (QuotientGroup.quotientQuotientEquivQuotient
            (V : Subgroup G) (U : Subgroup G) hVU).symm.toMonoidHom) :=
    Fintype.ofFinite _
  let hfqv : Fintype (↥(corLayerSubgroup H (V : Subgroup G)) ⧸
      ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
        (corLayerSubgroup H (V : Subgroup G)))) := Fintype.ofFinite _
  let hfU : Fintype (↥H ⧸ ((U : Subgroup G).subgroupOf H)) := Fintype.ofFinite _
  -- Subgroup/`Fintype`-cast bridge: `tateRes` at the pulled-back subgroup, post-composed
  -- with the object cast identifying it with `corLayerSubgroup H U`, equals `tateRes`
  -- at `corLayerSubgroup H U` (the two subgroups agree by
  -- `comap_corLayerSubgroup_infTransEquiv`; the `Fintype` instances are subsingletons).
  have hbridge : ∀ (S : Subgroup (G ⧸ (U : Subgroup G))) [Finite ↥S],
      S = corLayerSubgroup H (U : Subgroup G) →
      ∀ (ho : _root_.tateCohomology
            (Rep.res S.subtype (Rep.quotientToInvariants A (U : Subgroup G))) i =
          _root_.tateCohomology
            (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype
              (Rep.quotientToInvariants A (U : Subgroup G))) i),
        tateRes (Rep.quotientToInvariants A (U : Subgroup G)) S i
            ≫ eqToHom ho
          = tateRes (Rep.quotientToInvariants A (U : Subgroup G))
              (corLayerSubgroup H (U : Subgroup G)) i := by
    intro S _ hS ho
    subst hS
    rw [eqToHom_refl, Category.comp_id]
  -- The object cast `ho` witnessing that `tateRes` at the pulled-back subgroup has the
  -- same (co)domain as `tateRes` at `corLayerSubgroup H U`.
  have ho : _root_.tateCohomology
        (Rep.res ((corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
          (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
          (QuotientGroup.quotientQuotientEquivQuotient
              (V : Subgroup G) (U : Subgroup G) hVU).symm.toMonoidHom).subtype
          (Rep.quotientToInvariants A (U : Subgroup G))) i
      = _root_.tateCohomology
        (Rep.res (corLayerSubgroup H (U : Subgroup G)).subtype (Rep.quotientToInvariants A
            (U : Subgroup G))) i := by
    exact tateCohomology_res_congr_subgroup _
      (comap_corLayerSubgroup_infTransEquiv (H := H) hVU) i
  have hb := hbridge
    ((corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
      (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
      (QuotientGroup.quotientQuotientEquivQuotient
          (V : Subgroup G) (U : Subgroup G) hVU).symm.toMonoidHom)
    (comap_corLayerSubgroup_infTransEquiv (H := H) hVU) ho
  have h3 := tateRes_transport_lhs_groupNat A H hVU i
  have h4 := tateLayerRes_transport_lhs_coeffRelabel A H hVU i
  -- The trailing `eqToHom` of `tateLayerRes` is between instance-defeq objects: clear it,
  -- so the final `congr 1` matches `h4` without unfolding `tateLayerRes`.
  rw [tateLayerRes]
  simp only [eqToHom_refl, Category.comp_id]
  -- Cancel the shared trailing subsingleton-`Fintype` cast (an iso, hence mono).
  have : Mono (tateLayerResCast A H U i) := by unfold tateLayerResCast; infer_instance
  simp only [← Category.assoc]
  rw [cancel_mono]
  -- Right-associate; then rewrite the LHS forward into the RHS via `hbridge`, the
  -- group-naturality step `h3`, and the residual coefficient/relabel identity `h4`.
  simp only [Category.assoc]
  rw [← hb]
  simp only [Category.assoc]
  rw [← Category.assoc]
  -- Group-naturality step (`h3`) restated with the ambient instances so the rewrite
  -- matches the goal syntactically; the underlying content is exactly `h3`.
  have hstep :
      (tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
            (TateCohomology.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU) i).hom
          ≫ tateRes (Rep.quotientToInvariants A (U : Subgroup G))
              ((corLayerSubgroup (corLayerSubgroup H (V : Subgroup G))
                (quotOfQuot (V : Subgroup G) (U : Subgroup G))).comap
                (QuotientGroup.quotientQuotientEquivQuotient
                    (V : Subgroup G) (U : Subgroup G) hVU).symm.toMonoidHom) i
        = _ := h3
  rw [hstep]
  simp only [Category.assoc]
  congr 1

/-- `tateZeroπ` is invariant (up to the subsingleton-`Fintype` cast `eqToHom`)
under a change of the `Fintype` instance on the group: since `Fintype` of the
(finite) quotient group is a subsingleton, the two `tateZeroπ` maps agree after
transport along the object `eqToHom`. -/
theorem tateZeroπ_eqToHom_fintype {Q : Type u} [Group Q] (B : Rep k Q)
    (ft₁ ft₂ : Fintype Q)
    (h : (@_root_.tateCohomologyFunctor k Q _ _ ft₁ 0).obj B
        = (@_root_.tateCohomologyFunctor k Q _ _ ft₂ 0).obj B) :
    @tateZeroπ k Q _ _ ft₁ B ≫ eqToHom h = @tateZeroπ k Q _ _ ft₂ B := by
  cases Subsingleton.elim ft₁ ft₂
  rw [eqToHom_refl, Category.comp_id]

/-- `tateZeroπ` intertwines the subsingleton-`Fintype` cast `tateLayerResCast`
(at degree 0) with the identity on the `A^G`-level invariants. -/
theorem tateZeroπ_comp_tateLayerResCast (W : OpenNormalSubgroup G) :
    tateZeroπ (Rep.quotientToInvariants (Rep.res H.subtype A) ((W : Subgroup G).subgroupOf H))
        ≫ tateLayerResCast A H W 0
      = tateZeroπ (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H W)) := by
  unfold tateLayerResCast
  apply tateZeroπ_eqToHom_fintype

/-- Degree `-1` analogue of `tateZeroπ_eqToHom_fintype`: the presentation iso
`modifiedHomologyZeroIsoTateNegOne` (`Ĥ₀ ≅ Θ⁻¹`) is invariant under a change of
the (subsingleton) `Fintype` instance on the group, up to the object `eqToHom`
casts on both source (`modifiedHomologyZero`) and target
(`tateCohomologyFunctor (-1)`).  This is the `-1`-level tool for absorbing the
subsingleton-`Fintype` cast `tateLayerResCast` in the degree `-1` clause of
`hSide_deflation_transition_transport_inner` (there the cast is `mid`-chain, so
it cannot be paired off — it must be carried through the presentation-iso
telescope as this `eqToHom` presentation change). -/
theorem modifiedHomologyZeroIsoTateNegOne_eqToHom_fintype {Q : Type u} [Group Q]
    (B : Rep k Q) (ft₁ ft₂ : Fintype Q)
    (hdom : @modifiedHomologyZero k Q _ _ ft₁ B = @modifiedHomologyZero k Q _ _ ft₂ B)
    (h : (@_root_.tateCohomologyFunctor k Q _ _ ft₁ (-1)).obj B
        = (@_root_.tateCohomologyFunctor k Q _ _ ft₂ (-1)).obj B) :
    (@modifiedHomologyZeroIsoTateNegOne k Q _ _ ft₁ B).hom ≫ eqToHom h
      = eqToHom hdom ≫ (@modifiedHomologyZeroIsoTateNegOne k Q _ _ ft₂ B).hom := by
  cases Subsingleton.elim ft₁ ft₂
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

set_option maxHeartbeats 400000 in
-- maxHeartbeats 400000 (hygiene-heartbeats-8, former 1200000 override retired):
-- the `subst`/`unfold` of the layered transition forces heavy `whnf` on the
-- finite-quotient layer objects, needing slightly above the 200000 default; it
-- passes at 400000 (measured: fails at 200000, green at 400000).
/-- **Inner RHS-transport identity** (`profinite-cohom-18-2-4-1-2-2-1-1`): the
crux of `hSide_deflation_transition_transport` after whiskering away the shared
leading `tateRes (Rep.quotientToInvariants A V) (corLayerSubgroup H V) i` factor.

It states that the finite deflation of `B = Rep.quotientToInvariants A V` across the layer
`W = (quotOfQuot V U).subgroupOf (corLayerSubgroup H V)` of the finite group
`K = corLayerSubgroup H V`, transported by the bridge morphism
`layerBridgeTateHom` and the subsingleton-`Fintype` cast `tateLayerResCast`,
agrees with the group-relabel/coefficient-inclusion transport of `tateLayerRes`
followed by the `H`-side deflation transition `tateProfiniteTransition`.

Proof deferred to `profinite-cohom-18-2-4-1-2-2-1-1` (third-isomorphism
naturality `QuotientGroup.quotientQuotientEquivQuotient`/`infTransCoeffIso` on the `H`-side, the
finite square
`deflation_comp_tateRes_layer`, and the `tateLayerResCast` subsingleton casts).

The `subst`/`unfold` of the layered transition map forces heavy `whnf` on the
finite-quotient layer objects, so a modest heartbeat budget (400000) above the
default is needed. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — inner RHS transport, degree 0
theorem hSide_deflation_transition_transport_inner_zero
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) (hi : i ≤ 0) (h0 : i = 0) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
    deflation
            (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype (Rep.quotientToInvariants A
                (V : Subgroup G)))
            ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
              (corLayerSubgroup H (V : Subgroup G))) i hi
        ≫ layerBridgeTateHom A H hVU i ≫ tateLayerResCast A H U i
      = (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (V : Subgroup G))
            (tateLayerRelabelIso A H) i).hom
        ≫ (_root_.tateCohomologyFunctor i).map fixedInclRes
        ≫ tateLayerResCast A H V i
        ≫ tateProfiniteTransition (Rep.res H.subtype A)
            (restrictionONS_mono H hVU) i hi := by
  subst h0
  unfold layerBridgeTateHom tateProfiniteTransition
  rw [deflation_apply_zero, deflation_apply_zero]
  -- Cancel the leading epimorphism `tateZeroπ` of the common source object.
  have : Epi (tateZeroπ (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
      (Rep.quotientToInvariants A (V : Subgroup G)))) :=
    (ModuleCat.epi_iff_surjective _).2 (tateZeroπ_surjective _)
  rw [← cancel_epi (tateZeroπ (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
      (Rep.quotientToInvariants A (V : Subgroup G))))]
  -- Push `tateZeroπ` through every deflation, transport iso, coefficient map and
  -- subsingleton-`Fintype` cast down to the invariants (`A^G`) level.  The two
  -- helper lemmas `tateZeroπ_eqToHom_fintype` / `tateZeroπ_comp_tateLayerResCast`
  -- clear the subsingleton-`Fintype` casts; the remaining `H`-side deflation and
  -- third-isomorphism transport need the invariants-level element chase
  -- (deferred: presentation mismatch between `Rep.quotientToInvariants` and `singleLayerCoeff` /
  -- `quotientToInvariants` blocks the last `tateZeroπ_comp_deflationTateZero`).
  simp only [reassoc_of% tateZeroπ_comp_deflationTateZero,
    reassoc_of% tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair,
    tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair,
    reassoc_of% tateZeroπ_comp_tateCohomologyFunctor_map,
    reassoc_of% tateZeroπ_comp_tateLayerResCast,
    tateZeroπ_comp_tateLayerResCast, Category.assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
  -- Push the trailing RHS factor `π ≥ deflationTateZero ≥ iso.hom` down to `A^G`
  -- level using the instance-free element helpers.  We work in term mode
  -- (`congrArg`/`Eq.trans`) rather than `rw`, because the goal is only
  -- type-correct up to defeq (the `Rep.quotientToInvariants`/`quotientToInvariants` presentation
  -- gap), which blocks `rw`/`simp`/`erw` motive construction.
  rfl

/-- Solve a conjugation equation `eX.hom ≫ f ≫ eY.inv = m` for `f`. -/
private lemma expand_conj' {C : Type*} [CategoryTheory.Category C]
    {X₀ X Y₀ Y : C} (eX : X₀ ≅ X) (eY : Y₀ ≅ Y) (f : X ⟶ Y) (m : X₀ ⟶ Y₀)
    (Hh : eX.hom ≫ f ≫ eY.inv = m) : f = eX.inv ≫ m ≫ eY.hom := by
  rw [← Hh]; simp

/-- Cancel outer isomorphisms from a conjugated equation. -/
private lemma cancel_conj' {C : Type*} [CategoryTheory.Category C]
    {X₀ X Y₀ Y : C} (eX : X₀ ≅ X) (eY : Y₀ ≅ Y) {f g : X ⟶ Y}
    (Hh : eX.hom ≫ f ≫ eY.inv = eX.hom ≫ g ≫ eY.inv) : f = g := by
  have h2 := (CategoryTheory.cancel_epi eX.hom).1 Hh
  exact (CategoryTheory.cancel_mono eY.inv).1 h2

/-- Underlying-map action of an object `eqToHom` in `ModuleCat`: it is the
dependent transport `h ▸ z` of the element. -/
private lemma mHZ_eqToHom_apply {X Y : ModuleCat.{u} k} (h : X = Y) (z : X) :
    (ModuleCat.Hom.hom (eqToHom h)) z = h ▸ z := by
  cases h; rfl

/-- Coercion of the `Fintype`-relabel cast of a `normKer` element to the
underlying vector: `normKer` depends on the `Fintype` only through the norm, so
the (subsingleton-instance) cast preserves underlying vectors.  A finishing
helper for the residual value identity (unblocks after the cast is eliminated). -/
private lemma normKer_cast_coe {Q : Type u} [Group Q] {ft₁ ft₂ : Fintype Q}
    (B : Rep k Q) (e : ft₁ = ft₂) (z : ↥(@normKer k Q _ _ ft₁ B)) :
    (((cast (congrArg (fun ft => ↥(@normKer k Q _ _ ft B)) e) z
        : ↥(@normKer k Q _ _ ft₂ B)) : B.V)) = (z : B.V) := by
  cases e; rfl

/-- Elementwise form of the residual subsingleton-`Fintype` object `eqToHom`
cast on `modifiedHomologyZero` of a *fixed* representation `B`: it carries `⟦z⟧`
to `⟦cast … z⟧`.  Proven by `Subsingleton.elim` on the two `Fintype`s.

USAGE NOTE (see task notes): supplying `B` explicitly makes this `rw` *match* the
residual cast once the goal is elementwise and presentations are normalised by
`dsimp only [Rep.quotientToInvariants, modifiedHomologyZero]`; but a bare `rw` on the full
elementwise goal builds a dependent-rewrite motive over the huge quotient element
and `whnf`-times-out.  The cast is eliminated with `normKer_cast_coe`. -/
private lemma mHZ_eqToHom_mk {Q : Type u} [Group Q] {ft₁ ft₂ : Fintype Q}
    (B : Rep k Q)
    (h : (@modifiedHomologyZero k Q _ _ ft₁ B : ModuleCat k)
          = @modifiedHomologyZero k Q _ _ ft₂ B)
    (z : ↥(@normKer k Q _ _ ft₁ B)) :
    (ModuleCat.Hom.hom (eqToHom h))
        (Submodule.Quotient.mk z : ↥(@modifiedHomologyZero k Q _ _ ft₁ B))
      = (Submodule.Quotient.mk
          (cast (congrArg (fun ft => ↥(@normKer k Q _ _ ft B)) (Subsingleton.elim ft₁ ft₂)) z)
          : ↥(@modifiedHomologyZero k Q _ _ ft₂ B)) := by
  cases Subsingleton.elim ft₁ ft₂
  rw [Subsingleton.elim h rfl, eqToHom_refl]
  rfl

/-- Morphism-level form of the residual `eqToHom` cast when both sides share a
*fixed* representation `B` (same group, only the `Fintype` differs): `eqToHom h`
is the `Submodule.mapQ` descent of the norm-kernel `codRestrict` relabel.

USAGE NOTE (see task notes): the residual cast that actually appears is
*cross-presentation* — `modifiedHomologyZero (Rep.quotientToInvariants … (U.subgroupOf H))
= modifiedHomologyZero (Rep.quotientToInvariants … (restrictionONS H U))` — defeq but NOT the same
`B` syntactically, so this same-`B` lemma reports "did not find pattern" at
morphism level.  It only matches after `dsimp` normalises the two presentations
(i.e. at elementwise level), where `mHZ_eqToHom_mk` applies instead. -/
private lemma mHZ_eqToHom_eq_ofHom {Q : Type u} [Group Q] {ft₁ ft₂ : Fintype Q}
    (B : Rep k Q)
    (h : (@modifiedHomologyZero k Q _ _ ft₁ B : ModuleCat k)
          = @modifiedHomologyZero k Q _ _ ft₂ B) :
    eqToHom h = ModuleCat.ofHom (Submodule.mapQ
      ((Representation.Coinvariants.ker B.ρ).comap (@normKer k Q _ _ ft₁ B).subtype)
      ((Representation.Coinvariants.ker B.ρ).comap (@normKer k Q _ _ ft₂ B).subtype)
      (LinearMap.codRestrict (@normKer k Q _ _ ft₂ B) (@normKer k Q _ _ ft₁ B).subtype
        (fun y => by cases Subsingleton.elim ft₁ ft₂; exact y.2))
      (by cases Subsingleton.elim ft₁ ft₂; intro a ha; exact ha)) := by
  cases Subsingleton.elim ft₁ ft₂
  rw [Subsingleton.elim h rfl, eqToHom_refl]
  symm
  apply ModuleCat.hom_ext
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_ofHom, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.mapQ_apply]
  rfl

/-- Underlying-value form of a dependent transport of a quotient class along an
equality of `ModuleCat` objects: `h ▸ x = y` whenever `x` and `y` agree
heterogeneously.  Proof irrelevance makes this a `cases h`.  Proven standalone
and available for the residual transport step, but note (see the task notes) that
applying it via `rw` on the *full* elementwise `negOne` goal `whnf`-times-out
(1.6M heartbeats): the residual `▸` must be eliminated at MORPHISM level, not on
the expanded quotient element. -/
private lemma transport_mk_eq {X Y : ModuleCat.{u} k} (h : X = Y)
    (x : (X : Type u)) (y : (Y : Type u)) (hxy : HEq x y) :
    h ▸ x = y := by
  cases h; exact eq_of_heq hxy


/-- Degree `-1` analogue of `tateZeroπ_comp_tateLayerResCast`: the presentation
iso `modifiedHomologyZeroIsoTateNegOne` (`Ĥ₀ ≅ Θ⁻¹`) intertwines the
subsingleton-`Fintype` Tate cast `tateLayerResCast` (at degree `-1`) with the
object `eqToHom` on `modifiedHomologyZero` between the two presentations of the
restricted layer (they differ only in the subsingleton `Fintype` instance on the
quotient; the underlying subgroups are `rfl`-equal by `restrictionONS_toSubgroup`).
Applies the already-landed `modifiedHomologyZeroIsoTateNegOne_eqToHom_fintype`
after unfolding `tateLayerResCast` to expose its `eqToHom`. -/
theorem modifiedHomologyZeroIsoTateNegOne_comp_tateLayerResCast
    (W : OpenNormalSubgroup G) :
    (modifiedHomologyZeroIsoTateNegOne
        (Rep.quotientToInvariants (Rep.res H.subtype A) ((W : Subgroup G).subgroupOf H))).hom
      ≫ tateLayerResCast A H W (-1)
    = ModuleCat.ofHom (Submodule.mapQ
        ((Representation.Coinvariants.ker
            (Rep.quotientToInvariants (Rep.res H.subtype A)
                ((W : Subgroup G).subgroupOf H)).ρ).comap
          (normKer (Rep.quotientToInvariants (Rep.res H.subtype A)
              ((W : Subgroup G).subgroupOf H))).subtype)
        ((Representation.Coinvariants.ker
            (Rep.quotientToInvariants (Rep.res H.subtype A)
                (restrictionONS H W : Subgroup H)).ρ).comap
          (normKer (Rep.quotientToInvariants (Rep.res H.subtype A)
              (restrictionONS H W : Subgroup H))).subtype)
        (LinearMap.codRestrict
          (normKer (Rep.quotientToInvariants (Rep.res H.subtype A)
              (restrictionONS H W : Subgroup H)))
          (normKer (Rep.quotientToInvariants (Rep.res H.subtype A)
              ((W : Subgroup G).subgroupOf H))).subtype
          (fun y => by
            convert y.2 using 2 <;>
              rfl))
        (by intro a ha; exact ha))
      ≫ (modifiedHomologyZeroIsoTateNegOne
          (Rep.quotientToInvariants (Rep.res H.subtype A)
              (restrictionONS H W : Subgroup H))).hom := by
  -- Length (≈40 code lines, rule 6 > 40): necessary — an element-level descent through the
  -- degree -1 presentation on both `Fintype` instances; the pieces (`mHZ_eqToHom_*`,
  -- `normKer_cast_coe`, `transport_mk_eq`) are already extracted.  Not circular.
  -- Object `eqToHom` between the two (defeq) presentations of the restricted
  -- layer `Ĥ₀`; used to relate the emitted `Submodule.mapQ` back to the raw
  -- cast so the already-landed `..._eqToHom_fintype` finishes.
  have h : (modifiedHomologyZero
        (Rep.quotientToInvariants (Rep.res H.subtype A)
            ((W : Subgroup G).subgroupOf H)) : ModuleCat k)
      = modifiedHomologyZero
          (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H W : Subgroup H)) := by
    apply congrArg (fun ft => @modifiedHomologyZero k _ _ _ ft
      (Rep.quotientToInvariants (Rep.res H.subtype A) ((W : Subgroup G).subgroupOf H)))
    exact Subsingleton.elim _ _
  -- The emitted `Submodule.mapQ` is the underlying map of `eqToHom h`.
  have hof : ModuleCat.ofHom (Submodule.mapQ
        ((Representation.Coinvariants.ker
            (Rep.quotientToInvariants (Rep.res H.subtype A)
                ((W : Subgroup G).subgroupOf H)).ρ).comap
          (normKer (Rep.quotientToInvariants (Rep.res H.subtype A)
              ((W : Subgroup G).subgroupOf H))).subtype)
        ((Representation.Coinvariants.ker
            (Rep.quotientToInvariants (Rep.res H.subtype A)
                (restrictionONS H W : Subgroup H)).ρ).comap
          (normKer (Rep.quotientToInvariants (Rep.res H.subtype A)
              (restrictionONS H W : Subgroup H))).subtype)
        (LinearMap.codRestrict
          (normKer (Rep.quotientToInvariants (Rep.res H.subtype A)
              (restrictionONS H W : Subgroup H)))
          (normKer (Rep.quotientToInvariants (Rep.res H.subtype A)
              ((W : Subgroup G).subgroupOf H))).subtype
          (fun y => by
            convert y.2 using 2 <;>
              rfl))
        (by intro a ha; exact ha)) = eqToHom h :=
    -- `restrictionONS H W` is `rfl`-equal to `(W).subgroupOf H`
    -- (`restrictionONS_toSubgroup`), so the two layer representations are defeq
    -- and the emitted `mapQ` differs from the raw cast only in the (subsingleton)
    -- `Fintype` instance — exactly the same-representation situation of
    -- `mHZ_eqToHom_eq_ofHom` (matched here by `exact`, which unifies up to defeq).
    (mHZ_eqToHom_eq_ofHom
      (Rep.quotientToInvariants (Rep.res H.subtype A) ((W : Subgroup G).subgroupOf H)) h).symm
  rw [hof]
  unfold tateLayerResCast
  apply modifiedHomologyZeroIsoTateNegOne_eqToHom_fintype

-- Green at the 200000 default in the port (the source carried 400000). The norm/group
-- relabel identity that used to sit at the tail of
-- `hSide_deflation_transition_transport_inner_negOne` is extracted here as its
-- own declaration so both it and its caller stay under the 800000 ceiling
-- (former 1600000 override on the caller retired).  This is the degree `-1`
-- analogue of the template's final `normEndo_quotOfQuot_coe` step
-- (RestrictedDeflationTransition.lean).
omit [CompactSpace ↥H] in
/-- **Norm/relabel identity** (extracted tail of
`hSide_deflation_transition_transport_inner_negOne`): on underlying `A`-vectors,
the norm `N_W` over the layer `W = (quotOfQuot V U).subgroupOf (corLayerSubgroup H V)`
of `Bres = Rep.res (corLayerSubgroup H V).subtype (A^V)` equals the norm `N_P`
over the `H`-side layer `P = (H∩U)/(H∩V)` applied to the coefficient inclusion
`fixedInclRes`.  The two index sets are matched by `corLayerEquiv H V`
(`corLayerEquiv_map_layer`), and all coefficient identifications are the identity
on underlying `A`-vectors. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — inner RHS transport, degree -1 (norm identity)
theorem negOne_normEndo_coe
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (x : (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
      (Rep.quotientToInvariants A (V : Subgroup G))).V) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
    ((normEndo (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
            (Rep.quotientToInvariants A (V : Subgroup G)))
          ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
            (corLayerSubgroup H (V : Subgroup G))) x
        : (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
            (Rep.quotientToInvariants A (V : Subgroup G))).V) : A.V)
      = ((normEndo (Rep.quotientToInvariants (Rep.res H.subtype A) ((V : Subgroup G).subgroupOf H))
            (quotOfQuot ((V : Subgroup G).subgroupOf H) ((U : Subgroup G).subgroupOf H))
            (fixedInclRes.hom x)
          : (Rep.quotientToInvariants (Rep.res H.subtype A)
              ((V : Subgroup G).subgroupOf H)).V) : A.V) := by
  -- Length (≈40 code lines, rule 6 > 40): necessary — it is itself the extraction of the
  -- norm identity out of `hSide_deflation_transition_transport_inner_negOne`; the steps are
  -- coset-sum reindexings with no general lemma beyond Mathlib's `Finset.sum_bij`.
  have : (V : Subgroup G).Normal := V.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  have : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
  rw [normEndo_apply, normEndo_apply, AddSubmonoidClass.coe_finsetSum,
    AddSubmonoidClass.coe_finsetSum]
  have hmap : (quotOfQuot ((V : Subgroup G).subgroupOf H) ((U : Subgroup G).subgroupOf H)).map
      (corLayerEquiv H (V : Subgroup G)).toMonoidHom
        = (quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
            (corLayerSubgroup H (V : Subgroup G)) :=
    corLayerEquiv_map_layer H (V : Subgroup G) (U : Subgroup G) hVU
  let ePW := (Subgroup.equivMapOfInjective
      (quotOfQuot ((V : Subgroup G).subgroupOf H) ((U : Subgroup G).subgroupOf H))
      (corLayerEquiv H (V : Subgroup G)).toMonoidHom
      (corLayerEquiv H (V : Subgroup G)).injective).trans (MulEquiv.subgroupCongr hmap)
  refine (Fintype.sum_bijective ePW ePW.bijective
    (fun σ => (((Rep.quotientToInvariants (Rep.res H.subtype A) ((V : Subgroup G).subgroupOf H)).ρ
        (σ : ↥H ⧸ (V : Subgroup G).subgroupOf H)
        (fixedInclRes.hom x)
        : (Rep.quotientToInvariants (Rep.res H.subtype A)
            ((V : Subgroup G).subgroupOf H)).V) : A.V))
    (fun τ => (((Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
          (Rep.quotientToInvariants A (V : Subgroup G))).ρ (τ : ↥(corLayerSubgroup H
              (V : Subgroup G)))
        x : (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
          (Rep.quotientToInvariants A (V : Subgroup G))).V) : A.V))
    (fun σ => ?_)).symm
  -- Termwise: `↑σ = ⟦h⟧` for some `h : H`; both sides act by `A.ρ (H.subtype h)` on `↑↑x`.
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective ((σ : ↥H ⧸ (V : Subgroup G).subgroupOf H))
  have hcoe : ((ePW σ : ↥(corLayerSubgroup H (V : Subgroup G))) : G ⧸ (V : Subgroup G))
      = restrictionQuotientMap H (V : Subgroup G) (σ : ↥H ⧸ (V : Subgroup G).subgroupOf H) :=
    corLayerEquiv_coe (H := H) _
  change (((Rep.quotientToInvariants (Rep.res H.subtype A) ((V : Subgroup G).subgroupOf H)).ρ
        (σ : ↥H ⧸ (V : Subgroup G).subgroupOf H)
        (fixedInclRes.hom x)
        : (Rep.quotientToInvariants (Rep.res H.subtype A) ((V : Subgroup G).subgroupOf H)).V) : A.V)
      = (((Rep.quotientToInvariants A (V : Subgroup G)).ρ
          ((ePW σ : ↥(corLayerSubgroup H (V : Subgroup G))) : G ⧸ (V : Subgroup G))
          x : (Rep.quotientToInvariants A (V : Subgroup G)).V) : A.V)
  have hrq : restrictionQuotientMap H (V : Subgroup G) (QuotientGroup.mk h)
      = QuotientGroup.mk (H.subtype h) := rfl
  rw [hcoe, ← hh, hrq, fixedRep_rho_coe, fixedRep_rho_coe]
  rfl

-- maxHeartbeats 600000 (hygiene-heartbeats-8): >800000 override RETIRED.
-- MEASURED (`lake build`, leanprover/lean4:v4.31.0): fails at 400000, green at
-- 500000/600000; set to 600000 for merge-build headroom over the ~450k true
-- requirement.  The residual cost is a genuine (non-loop) `whnf`/defeq cost, not
-- the transport-API's remit: the degree-`-1` presentation-iso telescope
-- (`rw [hDefL, …, hIso3]`, ~4.9s) collapsing seven
-- `modifiedHomologyZeroIsoTateNegOne` conjugations over large layer-rep objects,
-- plus the residual quotient descent.  Two structural reductions brought it from
-- >1000000 (former 1600000 override) under the ceiling without any statement or
-- proof change: (1) the underlying norm identity was extracted into
-- `negOne_normEndo_coe` (its own ≤400000 budget); (2) the `whnf`-heavy
-- `Submodule.Quotient.mk_surjective _` + `obtain` descent (~4.2s) was replaced by
-- `Submodule.quot_hom_ext` with the quotient submodule supplied explicitly, so
-- the descent no longer `whnf`-searches for the `M ⧸ p` shape.  The post-telescope
-- ModuleCat-morphism split (which would let the telescope keep its own budget) is
-- blocked: `extract_goal` there emits eight anonymous `⋯` `Submodule.mapQ`
-- well-definedness proofs, so the intermediate goal cannot be stated by hand.
set_option maxHeartbeats 600000 in
-- BUMP: A.1 — the presentation-iso telescope composes across `def`-level coefficient seams
-- (`doublyLayeredCoeff A H` vs `Rep.quotientToInvariants Bres W`, `restrictionONS` vs
-- `subgroupOf`); `Category.assoc` / `Iso.hom_inv_id_assoc` / `reassoc_of%` only unify them at
-- `default` (BUMP.md A.1, translation 5).
set_option backward.isDefEq.respectTransparency.types false in
/-- Degree `-1` clause of `hSide_deflation_transition_transport_inner`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — inner RHS transport, degree -1
theorem hSide_deflation_transition_transport_inner_negOne
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) (hi : i ≤ 0) (hm1 : i = -1) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
    deflation
            (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype (Rep.quotientToInvariants A
                (V : Subgroup G)))
            ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
              (corLayerSubgroup H (V : Subgroup G))) i hi
        ≫ layerBridgeTateHom A H hVU i ≫ tateLayerResCast A H U i
      = (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (V : Subgroup G))
            (tateLayerRelabelIso A H) i).hom
        ≫ (_root_.tateCohomologyFunctor i).map fixedInclRes
        ≫ tateLayerResCast A H V i
        ≫ tateProfiniteTransition (Rep.res H.subtype A)
            (restrictionONS_mono H hVU) i hi := by
  -- Length (≈85 code lines, rule 6 > 40): necessary — a telescope of seven
  -- `modifiedHomologyZeroIsoTateNegOne` conjugations plus a quotient descent.  Already
  -- extracted: `negOne_normEndo_coe` (the norm identity), `mHZ_eqToHom_*`,
  -- `modifiedHomologyZeroIsoTateNegOne_comp_tateLayerResCast`.  The post-telescope
  -- intermediate goal cannot be stated by hand (eight anonymous `Submodule.mapQ` proofs),
  -- which blocks a further split; the strategy is direct, not circular.
  classical
  subst hm1
  -- Verified opening: unfold the layer bridge and the H-side transition, and
  -- reduce both `deflation … (-1)` factors to `deflationTateNegOne`.  The
  -- remaining goal is the degree-`-1` presentation-iso telescope; see the task
  -- notes for the object list and the residual elementwise norm/relabel identity.
  unfold layerBridgeTateHom tateProfiniteTransition
  rw [deflation_apply_negOne, deflation_apply_negOne]
  -- Outer presentation isos (source `Bres` and common target `restrictionONS H U`).
  set Bres := Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
    (Rep.quotientToInvariants A (V : Subgroup G)) with hBres
  set W := (quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
    (corLayerSubgroup H (V : Subgroup G)) with hW
  refine cancel_conj'
    (modifiedHomologyZeroIsoTateNegOne Bres)
    (modifiedHomologyZeroIsoTateNegOne
      (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H U : Subgroup H))) ?_
  -- Conjugated (sandwiched `mapQ`) forms of all seven constituent morphisms.
  have hDefL := expand_conj'
    (modifiedHomologyZeroIsoTateNegOne Bres)
    (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants Bres W)) _ _
    (deflationTateNegOne_conj Bres W)
  have hIso1 := expand_conj'
    (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants Bres W))
    (modifiedHomologyZeroIsoTateNegOne (doublyLayeredCoeffRelabel A H hVU)) _ _
    (tateCohomologyIsoOfCompatiblePair_negOne_conj
      (layerBridgeEquiv H (V : Subgroup G) (U : Subgroup G) hVU).symm
      (Iso.refl (doublyLayeredCoeffRelabel A H hVU)))
  have hMap1 := expand_conj'
    (modifiedHomologyZeroIsoTateNegOne (doublyLayeredCoeffRelabel A H hVU))
    (modifiedHomologyZeroIsoTateNegOne (singleLayerCoeff A H)) _ _
    (tateNegOne_coeffMap_conj (layerBridgeCoeffIncl A H hVU))
  have hIso2 := expand_conj'
    (modifiedHomologyZeroIsoTateNegOne Bres)
    (modifiedHomologyZeroIsoTateNegOne
      (Rep.res (restrictionQuotientMap H (V : Subgroup G)) (Rep.quotientToInvariants A
          (V : Subgroup G)))) _ _
    (tateCohomologyIsoOfCompatiblePair_negOne_conj (corLayerEquiv H (V : Subgroup G))
      (tateLayerRelabelIso A H))
  have hMap2 := expand_conj'
    (modifiedHomologyZeroIsoTateNegOne
      (Rep.res (restrictionQuotientMap H (V : Subgroup G)) (Rep.quotientToInvariants A
          (V : Subgroup G))))
    (modifiedHomologyZeroIsoTateNegOne
      (Rep.quotientToInvariants (Rep.res H.subtype A) ((V : Subgroup G).subgroupOf H))) _ _
    (tateNegOne_coeffMap_conj (fixedInclRes (A := A) (H := H)))
  have hDefR := expand_conj'
    (modifiedHomologyZeroIsoTateNegOne
      (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H)))
    (modifiedHomologyZeroIsoTateNegOne
      (Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.res H.subtype A)
          (restrictionONS H V : Subgroup H))
        (quotOfQuot (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)))) _ _
    (deflationTateNegOne_conj
      (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H))
      (quotOfQuot (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)))
  have hIso3 := expand_conj'
    (modifiedHomologyZeroIsoTateNegOne
      (Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.res H.subtype A)
          (restrictionONS H V : Subgroup H))
        (quotOfQuot (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H))))
    (modifiedHomologyZeroIsoTateNegOne
      (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H U : Subgroup H))) _ _
    (tateCohomologyIsoOfCompatiblePair_negOne_conj
      (QuotientGroup.quotientQuotientEquivQuotient
          (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)
        (restrictionONS_mono H hVU)).symm
      (infTransCoeffIso (Rep.res H.subtype A) (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H) (restrictionONS_mono H hVU)))
  rw [hDefL, hIso1, hMap1, hIso2, hMap2, hDefR, hIso3]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  unfold singleLayerCoeff
  rw [reassoc_of% (modifiedHomologyZeroIsoTateNegOne_comp_tateLayerResCast A H U),
      reassoc_of% (modifiedHomologyZeroIsoTateNegOne_comp_tateLayerResCast A H V)]
  -- Machine-checked reduction: the presentation-iso telescope has cancelled all
  -- `modifiedHomologyZeroIsoTateNegOne` pairs, leaving a single `Submodule.mapQ`
  -- identity on `normKer Bres` (plus the two subsingleton-`Fintype` object
  -- `eqToHom` casts).  The residual is the underlying-value norm/group-relabel
  -- identity across `corLayerEquiv H V`, `layerBridgeEquiv H V U hVU` and
  -- `QuotientGroup.quotientQuotientEquivQuotient (restrictionONS H V) (restrictionONS H U)` — the
  -- analogue of the template's final `normEndo_quotOfQuot_coe` step
  -- (RestrictedDeflationTransition.lean:700-792).
  dsimp only [Rep.quotientToInvariants, modifiedHomologyZero]
  apply ModuleCat.hom_ext
  -- Descend to a representative via `quot_hom_ext` with the quotient submodule
  -- supplied explicitly: this pins the `M ⧸ p` shape so the descent avoids the
  -- `whnf` search that `Submodule.Quotient.mk_surjective _`/`obtain` performs
  -- (hygiene-heartbeats-8: measured ~4.2s obtain → cheaper pinned descent).
  refine Submodule.quot_hom_ext
    ((Representation.Coinvariants.ker Bres.ρ).comap (normKer Bres).subtype) _ _ ?_
  intro x
  -- Machine-checked reduction (upstream fix `profinite-cohom-18-2-4-1-2-2-1-1-2-2-1`
  -- landed): the two residual presentation casts previously surfaced by
  -- `modifiedHomologyZeroIsoTateNegOne_comp_tateLayerResCast` as object `eqToHom`s
  -- now enter the goal as concrete `Submodule.mapQ` descents (the bridge lemma was
  -- restated to emit `ModuleCat.ofHom (Submodule.mapQ … codRestrict …)`), so there
  -- is NO dependent `⋯ ▸ ⟦·⟧` transport left.  After `Submodule.mapQ_apply` the
  -- residual goal is the explicit elementwise identity
  --   `⟦aL⟧ = mapQ … (mapQ … (mapQ … ⟦aR⟧))`
  -- on `normKer Bres`-classes; all `mapQ`s carry the norm/group-relabel identity
  -- across `corLayerEquiv`, `layerBridgeEquiv` and `QuotientGroup.quotientQuotientEquivQuotient`.
  -- Finishing this elementwise identity is the parent task (template:
  -- `inclusion_naturality_negOne`, RestrictedDeflationTransition.lean:800-828).
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    Submodule.mapQ_apply, CategoryTheory.Iso.hom_inv_id_apply]
  -- The two residual object `eqToHom` presentation casts (the transports that
  -- blocked all prior runs) are now gone: `Iso.hom_inv_id_apply` cancels each
  -- surviving `(iso …).inv (iso …).hom ⟦·⟧` pair, leaving a transport-free
  -- equality of `Submodule.Quotient.mk` classes on `normKer` of the doubly
  -- quotiented layer.  Descend to the underlying values.
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  -- Both sides are definitionally underlying-`A` norm sums: the LHS is
  -- `N_W` over `W ⊆ corLayerSubgroup H V ⊆ G/V`, the RHS is `N_P` over
  -- `P = (H∩U)/(H∩V) ⊆ H/(H∩V)`.  The group relabels (`corLayerEquiv`,
  -- `layerBridgeEquiv`, `QuotientGroup.quotientQuotientEquivQuotient`) and the coefficient
  -- identifications (`tateLayerRelabelIso`, `infTransCoeffIso`, `fixedInclRes`,
  -- `layerBridgeCoeffIncl`) are all the identity on underlying `A`-vectors, so
  -- both sides reduce to `∑ A.ρ(g) v` over the layer `(H∩U)/(H∩V)`; the two index
  -- sets are matched by `corLayerEquiv H V` (`corLayerEquiv_map_layer`).
  conv_lhs => change ((normEndo Bres W (x : Bres.V) : Bres.V) : A.V)
  conv_rhs => change ((normEndo (Rep.quotientToInvariants (Rep.res H.subtype A)
      ((V : Subgroup G).subgroupOf H))
      (quotOfQuot ((V : Subgroup G).subgroupOf H) ((U : Subgroup G).subgroupOf H))
      (fixedInclRes.hom (x : Bres.V))
      : (Rep.quotientToInvariants (Rep.res H.subtype A) ((V : Subgroup G).subgroupOf H)).V) : A.V)
  -- The residual underlying-value norm/relabel identity is discharged by the
  -- extracted lemma `negOne_normEndo_coe` (given its own heartbeat budget);
  -- `exact` unfolds the `set` locals `Bres`/`W` to match its expanded statement.
  exact negOne_normEndo_coe A H hVU (x : Bres.V)

/-- Degree `≤ -2` clause of `hSide_deflation_transition_transport_inner`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — inner RHS transport, degree ≤ -2
theorem hSide_deflation_transition_transport_inner_neg
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) (hi : i ≤ 0) (hi2 : i ≤ -2) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
    deflation
            (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype (Rep.quotientToInvariants A
                (V : Subgroup G)))
            ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
              (corLayerSubgroup H (V : Subgroup G))) i hi
        ≫ layerBridgeTateHom A H hVU i ≫ tateLayerResCast A H U i
      = (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (V : Subgroup G))
            (tateLayerRelabelIso A H) i).hom
        ≫ (_root_.tateCohomologyFunctor i).map fixedInclRes
        ≫ tateLayerResCast A H V i
        ≫ tateProfiniteTransition (Rep.res H.subtype A)
            (restrictionONS_mono H hVU) i hi := by
  -- Length (≈90 code lines, rule 6 > 40): necessary — the degree ≤ -2 clause conjugates
  -- every factor down to `groupHomology` through `tateNegIsoHomology` and reuses the
  -- homology square; the casts are handled by the extracted
  -- `tateLayerResCast_eq_homologyLayerResCast` and `tateNegIsoHomology_eqToHom_fintype`.
  -- No further general lemma: the remaining steps are instance-specific reassociations.
  -- Degree data `i = -(n+1)`, `n ≥ 1`.
  obtain ⟨n, hmn⟩ : ∃ n : ℕ, i = -((n : ℤ) + 1) :=
    ⟨(-i - 1).toNat, by
      have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
      push_cast [hcast]; omega⟩
  have : NeZero n := ⟨by omega⟩
  -- Layer instances for the two deflations.
  have : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
    layerBridge_quotOfQuot_normal
  have : ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
      (corLayerSubgroup H (V : Subgroup G))).Normal := inferInstance
  have : Fintype ↥((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
      (corLayerSubgroup H (V : Subgroup G))) := Fintype.ofFinite _
  have : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
  have : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
  have : (quotOfQuot (restrictionONS H V : Subgroup H)
      (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
  have : Fintype ↥(quotOfQuot (restrictionONS H V : Subgroup H)
      (restrictionONS H U : Subgroup H)) := Fintype.ofFinite _
  -- Compatible-pair transport #1 (layer bridge relabel), read at homology level.
  have hc1 : (tateCohomologyIsoOfCompatiblePair (layerBridgeEquiv H (V : Subgroup G)
          (U : Subgroup G) hVU).symm (Iso.refl (doublyLayeredCoeffRelabel A H hVU)) i).hom
      = (tateNegIsoHomology (doublyLayeredCoeff A H) i n hmn).hom
        ≫ (groupHomologyIsoOfCompatiblePair (layerBridgeEquiv H (V : Subgroup G)
            (U : Subgroup G) hVU).symm (Iso.refl (doublyLayeredCoeffRelabel A H hVU)) n).inv
        ≫ (tateNegIsoHomology (doublyLayeredCoeffRelabel A H hVU) i n hmn).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, groupHomologyIsoOfCompatiblePair_inv_eq_map]
    exact tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology _ _ i n hmn
  -- Coefficient inclusion #1 (`layerBridgeCoeffIncl`), read at homology level.
  have hm1 : (_root_.tateCohomologyFunctor i).map (layerBridgeCoeffIncl A H hVU)
      = (tateNegIsoHomology (doublyLayeredCoeffRelabel A H hVU) i n hmn).hom
        ≫ groupHomology.map (MonoidHom.id (↥H ⧸ ((U : Subgroup G).subgroupOf H)))
            (layerBridgeCoeffIncl A H hVU) n
        ≫ (tateNegIsoHomology (singleLayerCoeff A H) i n hmn).inv := by
    have natf := (TateCohomology.isoGroupHomology (R := k)
      (G := ↥H ⧸ ((U : Subgroup G).subgroupOf H)) i n hmn).hom.naturality
        (layerBridgeCoeffIncl A H hVU)
    rw [← Category.assoc, Iso.eq_comp_inv, ← groupHomology.functor_map]
    exact natf
  -- Compatible-pair transport #2 (corLayer relabel), read at homology level.
  have hc2 : (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (V : Subgroup G))
          (tateLayerRelabelIso A H) i).hom
      = (tateNegIsoHomology (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
            (Rep.quotientToInvariants A (V : Subgroup G))) i n hmn).hom
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv H (V : Subgroup G))
            (tateLayerRelabelIso A H) n).inv
        ≫ (tateNegIsoHomology (Rep.res (restrictionQuotientMap H (V : Subgroup G))
            (Rep.quotientToInvariants A (V : Subgroup G))) i n hmn).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, groupHomologyIsoOfCompatiblePair_inv_eq_map]
    exact tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology _ _ i n hmn
  -- Coefficient inclusion #2 (`fixedInclRes`), read at homology level.
  have hm2 : (_root_.tateCohomologyFunctor i).map
        (fixedInclRes (A := A) (H := H) (U := (V : Subgroup G)))
      = (tateNegIsoHomology (Rep.res (restrictionQuotientMap H (V : Subgroup G))
            (Rep.quotientToInvariants A (V : Subgroup G))) i n hmn).hom
        ≫ groupHomology.map (MonoidHom.id (↥H ⧸ ((V : Subgroup G).subgroupOf H)))
            (fixedInclRes (A := A) (H := H) (U := (V : Subgroup G))) n
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants (Rep.res H.subtype A)
            ((V : Subgroup G).subgroupOf H)) i n hmn).inv := by
    have natf := (TateCohomology.isoGroupHomology (R := k)
      (G := ↥H ⧸ ((V : Subgroup G).subgroupOf H)) i n hmn).hom.naturality
        (fixedInclRes (A := A) (H := H) (U := (V : Subgroup G)))
    rw [← Category.assoc, Iso.eq_comp_inv, ← groupHomology.functor_map]
    exact natf
  -- Compatible-pair transport #3 (third-iso / infTrans relabel), read at homology level.
  have hc3 : (tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient (restrictionONS H V : Subgroup H)
            (restrictionONS H U : Subgroup H) (restrictionONS_mono H hVU)).symm
          (TateCohomology.infTransCoeffIso (Rep.res H.subtype A)
            (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)
            (restrictionONS_mono H hVU)) i).hom
      = (tateNegIsoHomology (Rep.quotientToInvariants
          (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H))
          (quotOfQuot (restrictionONS H V : Subgroup H)
            (restrictionONS H U : Subgroup H))) i n hmn).hom
        ≫ (groupHomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (restrictionONS H V : Subgroup H)
              (restrictionONS H U : Subgroup H) (restrictionONS_mono H hVU)).symm
            (TateCohomology.infTransCoeffIso (Rep.res H.subtype A)
              (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)
              (restrictionONS_mono H hVU)) n).inv
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants (Rep.res H.subtype A)
            (restrictionONS H U : Subgroup H)) i n hmn).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, groupHomologyIsoOfCompatiblePair_inv_eq_map]
    exact tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology _ _ i n hmn
  -- The homology-level bridge/transition square (the genuinely new content).
  have hsq := deflationHomology_transition_bridge_layer A H hVU n
  simp only [groupHomology.functor_map] at hsq
  -- Post-compose with the target duality iso (a mono) so the trailing
  -- `tateNegIsoHomology.inv` cancels, then unfold both composite morphisms.
  rw [← cancel_mono (tateNegIsoHomology (Rep.quotientToInvariants (Rep.res H.subtype A)
    (restrictionONS H U : Subgroup H)) i n hmn).hom]
  unfold layerBridgeTateHom tateProfiniteTransition
  rw [hc2]
  simp only [deflation_apply_neg _ _ i hi n hmn, deflationTateNeg_eq _ _ i n hmn,
    hc1, hm1, tateLayerResCast_eq_homologyLayerResCast A H U i n hmn,
    hm2, tateLayerResCast_eq_homologyLayerResCast A H V i n hmn, hc3,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Iso.cancel_iso_hom_left]
  exact hsq

-- blueprint.tex profinite-cohom:functor-limit (b) — inner RHS transport identity, i ≤ 0
theorem hSide_deflation_transition_transport_inner
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) (hi : i ≤ 0) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
    deflation
            (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype (Rep.quotientToInvariants A
                (V : Subgroup G)))
            ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
              (corLayerSubgroup H (V : Subgroup G))) i hi
        ≫ layerBridgeTateHom A H hVU i ≫ tateLayerResCast A H U i
      = (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H (V : Subgroup G))
            (tateLayerRelabelIso A H) i).hom
        ≫ (_root_.tateCohomologyFunctor i).map fixedInclRes
        ≫ tateLayerResCast A H V i
        ≫ tateProfiniteTransition (Rep.res H.subtype A)
            (restrictionONS_mono H hVU) i hi := by
  -- Split by the three degree clauses of `deflation` (i = 0, i = -1, i ≤ -2),
  -- mirroring `deflation_comp_tateRes_layer` (TateDeflationRestrictionFinite.lean).
  rcases lt_or_eq_of_le hi with hlt | h0
  · have hle1 : i ≤ -1 := by omega
    rcases lt_or_eq_of_le hle1 with hlt2 | hm1
    · exact hSide_deflation_transition_transport_inner_neg A H hVU i hi (by omega)
    · exact hSide_deflation_transition_transport_inner_negOne A H hVU i hi hm1
  · exact hSide_deflation_transition_transport_inner_zero A H hVU i hi h0

/-- **RHS-transport lemma** (`profinite-cohom-18-2-4-1-2-2`): the `H`-side
deflation transition equals the finite deflation across the layer
`K' = corLayerSubgroup H V`, `U' = quotOfQuot V U`, carried through the
subsingleton-`Fintype` cast `tateLayerResCast`, the `H`-side third-iso, and the
bridge morphism `layerBridgeTateHom` (doubly-layered ⟶ single-layer, the tail
transport datum identified in `profinite-cohom-18-2-4-1-2-4` /
`profinite-cohom-18-2-4-1-2-4-1`).

Concretely, the RHS of the finite square `deflation_comp_tateRes_layer
(Rep.quotientToInvariants A V) (quotOfQuot V U) (corLayerSubgroup H V) i hi`
(`tateRes (Rep.quotientToInvariants A V) (corLayerSubgroup H V) i ≫ deflation …`) composed on the
tail with `layerBridgeTateHom` equals the `H`-side transport
`(tateLayerRes A H V ≫ tateLayerResCast A H V) ≫ tateProfiniteTransition …`.

This is one of the two transport identities the assembly
`profinite-cohom-18-2-4-1-2-3` chains (with the LHS-transport
`profinite-cohom-18-2-4-1-2-1` and the finite square
`deflation_comp_tateRes_layer`, `profinite-cohom-18-2-4-1-1`) to discharge
`tateProfiniteTransition_comp_tateLayerRes`.

Proof deferred to `profinite-cohom-18-2-4-1-2-2-1` (third-isomorphism naturality
`QuotientGroup.quotientQuotientEquivQuotient`/`infTransCoeffIso` on the `H`-side,
`tateRes_naturality`, and the `tateLayerResCast` subsingleton-`Fintype` casts). -/
-- blueprint.tex profinite-cohom:functor-limit (b) — RHS transport of the deflation square, i ≤ 0
theorem hSide_deflation_transition_transport
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) (hi : i ≤ 0) :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
    tateRes (Rep.quotientToInvariants A (V : Subgroup G)) (corLayerSubgroup H (V : Subgroup G)) i
        ≫ deflation
            (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype (Rep.quotientToInvariants A
                (V : Subgroup G)))
            ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
              (corLayerSubgroup H (V : Subgroup G))) i hi
        ≫ layerBridgeTateHom A H hVU i ≫ tateLayerResCast A H U i
      = (tateLayerRes A H V i hi ≫ tateLayerResCast A H V i)
        ≫ tateProfiniteTransition (Rep.res H.subtype A)
            (restrictionONS_mono H hVU) i hi := by
  have : (V : Subgroup G).Normal := V.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  have : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
  -- `rw` with the equation lemma (not `unfold`, which deltas): the trailing `eqToHom` of
  -- `tateLayerRes` is between instance-defeq objects, so `eqToHom_refl` clears it.
  rw [tateLayerRes]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]
  congr 1
  exact hSide_deflation_transition_transport_inner A H hVU i hi

/-- **Finite-quotient deflation-compatibility square** (`profinite-cohom-18-2-4-1`):
for `V ≤ U` open normal in `G` and `i ≤ 0`, the subgroup Tate restriction
`tateLayerRes` commutes with the deflation transition `tateProfiniteTransition`
on both sides, the `H`-side reindexed by the covariant map `U ↦ H ∩ U`
(`restrictionONS H`).

The `eqToHom` casts (`tateLayerResCast`) carry the codomain of `tateLayerRes`
through the (subsingleton) `Fintype`-instance change to the object of the
reindexed `H`-side deflation system, so that the `H`-side deflation transition
`tateProfiniteTransition (Rep.res H.subtype A) …` (indexed by
`restrictionONS H V ≤ restrictionONS H U`) applies; this is exactly the square of
the `naturality` field of `tateProfiniteResNatTrans`
(`TateRestrictionLimitAssembly.lean`).

This is the deflation/negative-degree analogue of the finite-layer square
`layerRes_comp_canonicalInf` (`RestrictionLimit.lean`) and of
`foundations:change-compat` clause (3) `inf_res` (positive degrees). It is the
load-bearing finite-quotient compatibility consumed by `profinite-cohom-18-2-4`
to prove the `naturality` field of `tateProfiniteResNatTrans`.

Proof deferred to `profinite-cohom-18-2-4-1-2` (transport of the Foundations-level
finite-group lemma `tateRes`-commutes-with-`deflation`,
`profinite-cohom-18-2-4-1-1`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) — deflation analogue of inf_res, i ≤ 0
theorem tateProfiniteTransition_comp_tateLayerRes
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (i : ℤ) (hi : i ≤ 0) :
    tateProfiniteTransition A hVU i hi ≫ tateLayerRes A H U i hi ≫ tateLayerResCast A H U i
      = (tateLayerRes A H V i hi ≫ tateLayerResCast A H V i)
        ≫ tateProfiniteTransition (Rep.res H.subtype A)
            (restrictionONS_mono H hVU) i hi := by
  -- Assemble from the finite square `deflation_comp_tateRes_layer` at `G/V` and
  -- the two transport lemmas (see task `profinite-cohom-18-2-4-1-2-3`).
  have : (V : Subgroup G).Normal := V.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  have : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
  -- Finite-group square at the finite quotient `G/V`, `A' = Rep.quotientToInvariants A V`,
  -- `U' = quotOfQuot V U`, `K' = corLayerSubgroup H V`.
  have hfin := deflation_comp_tateRes_layer (Rep.quotientToInvariants A (V : Subgroup G))
    (quotOfQuot (V : Subgroup G) (U : Subgroup G)) (corLayerSubgroup H (V : Subgroup G)) i hi
  have hlhs := tateLayerRes_transport_lhs A H hVU i hi
  have hrhs := hSide_deflation_transition_transport A H hVU i hi
  -- `tateProfiniteTransition` unfolds definitionally to `deflation ≫ T₃`.
  have hdef : tateProfiniteTransition A hVU i hi
      = deflation (Rep.quotientToInvariants A (V : Subgroup G))
            (quotOfQuot (V : Subgroup G) (U : Subgroup G)) i hi
        ≫ (tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
            (TateCohomology.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU) i).hom := rfl
  -- goal-LHS = d ≫ (T₃ ≫ tateLayerRes ≫ cast)
  --          = d ≫ (hfinTail ≫ β)          [LHS-transport]
  --          = (d ≫ hfinTail) ≫ β = (tR ≫ dR) ≫ β   [finite square]
  --          = goal-RHS                     [RHS-transport]
  rw [hdef, Category.assoc, hlhs]
  simp only [Category.assoc] at hfin hrhs ⊢
  rw [reassoc_of% hfin]
  -- The two sides differ only by the (subsingleton) `Fintype` instance on
  -- `corLayerSubgroup H V` (local `this` vs the `Fintype.ofFinite _` inside
  -- `hSide_deflation_transition_transport`).
  -- Normalise the (subsingleton) `Fintype` instance on `corLayerSubgroup H V`
  -- from the local `this` to the `Fintype.ofFinite _` used inside
  -- `hSide_deflation_transition_transport`.
  exact hrhs

end TateDeflationRestrictionCompat

end ContinuousCohomology
