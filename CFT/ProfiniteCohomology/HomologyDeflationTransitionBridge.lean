/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.Deflation
import CFT.ProfiniteCohomology.DeflationHomologyRelabel
import CFT.ProfiniteCohomology.HomologyDeflationTransitionBridgeCorLayer
import CFT.ProfiniteCohomology.HomologyDeflationTransitionBridgeInfTrans
import CFT.ProfiniteCohomology.HomologyDeflationRestrictionLayer
import CFT.ProfiniteCohomology.LayerBridgeTate
import CFT.ProfiniteCohomology.Tate
import CFT.ProfiniteCohomology.TateDeflationRestrictionFinite

/-!
# Part 7: homology-level bridge for the deflation / transition compatibility square

This module is the `groupHomology` (`Hₙ`, `n ≥ 1`) counterpart of the negative-degree
(`i ≤ -2`) Tate bridge assembled in `TateDeflationRestrictionCompat.lean`. Under the
homology–duality identification `Θ^{-(n+1)} ≅ Hₙ` (`tateNegIsoHomology`), the
deflation / transition compatibility square of the profinite `H`-side restriction
descends, factor by factor, to a pure `groupHomology`-level square.

The one piece supplied here is the subsingleton-instance cast at homology level.

## Main definition

* `CFT.ProfiniteCohomology.homologyLayerResCast` — the `groupHomology`-level
  analogue of `tateLayerResCast` (`TateDeflationRestrictionCompat.lean`): the
  `eqToHom` identifying the homology of `Rep.quotientToInvariants (Rep.res H.subtype A)` on the
  layer `H ∩ W`, presented with the `subgroupOf` subgroup, with the same homology
  presented with the `restrictionONS H W` subgroup. The two objects differ only in
  the (subsingleton) `Normal`/`Fintype` instance on `↥H ⧸ (H ∩ W)`, exactly as in
  `tateLayerResCast`.

-- blueprint.tex profinite-cohom:functor-limit (b) — homology deflation/transition bridge cast
-/

open CategoryTheory CategoryTheory.Limits Rep CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

section HomologyDeflationTransitionBridge

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) [CompactSpace H]

/-- The homology-level `eqToHom` cast identifying
`groupHomology (Rep.quotientToInvariants (Rep.res H.subtype A) ((W : Subgroup G).subgroupOf H)) n`
(presented with the `subgroupOf` subgroup on `↥H`) with
`groupHomology (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H W : Subgroup H)) n`
(presented with the `restrictionONS H W` subgroup). The two objects differ only in
the (subsingleton) `Normal`/`Fintype` instance on `↥H ⧸ (H ∩ W)`, exactly the
`groupHomology` analogue of `tateLayerResCast`
(`TateDeflationRestrictionCompat.lean`). Consumed by the homology bridge square. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — homology analogue of tateLayerResCast
@[implicit_reducible]
noncomputable def homologyLayerResCast (W : OpenNormalSubgroup G) (n : ℕ) :
    groupHomology (Rep.quotientToInvariants (Rep.res H.subtype A) ((W : Subgroup G).subgroupOf H)) n
      ⟶ groupHomology
          (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H W : Subgroup H)) n :=
  -- Unlike `tateCohomologyFunctor` (which carries an explicit `Fintype (↥H ⧸ …)`
  -- argument, *data*, forcing an explicit `congrArg … ; Subsingleton.elim`),
  -- `groupHomology` takes no `Fintype` argument: the two objects differ only in the
  -- subsingleton `Normal` (Prop) instance on `↥H ⧸ (W.subgroupOf H)`, which `congr 1`
  -- discharges by proof irrelevance (the underlying subgroups are `rfl`-equal by
  -- `restrictionONS_toSubgroup`). This is the `groupHomology` analogue of
  -- `tateLayerResCast`'s `Subsingleton.elim` step.
  eqToHom (by
    congr 1)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [CompactSpace ↥H] in
/-- The `homologyLayerResCast` cast is the identity morphism: the two objects it
connects (`groupHomology` of `fixedRep …` over the `subgroupOf` subgroup vs. over
`restrictionONS H W`) are *definitionally equal* — `restrictionONS_toSubgroup` is
`rfl` — so the underlying `eqToHom` is refl. Consumed by the homology bridge
square to clear the two casts (deliverable step 1). -/
-- blueprint.tex profinite-cohom:functor-limit (b) — homologyLayerResCast is the identity
theorem homologyLayerResCast_eq_id (W : OpenNormalSubgroup G) (n : ℕ) :
    homologyLayerResCast A H W n = 𝟙 _ := by
  unfold homologyLayerResCast
  rfl

/-- The compatible-pair relabel `groupHomology.map` over the *identity* change of
group (`MulEquiv.refl`) with the trivial `resSymmResHom`/`Iso.refl` coefficient is
the identity on `groupHomology`.  This eliminates the residual `N2` factor of the
bridge square (operator route step 1): its group hom `refl.symm` is the identity
and its coefficient's underlying linear map is `id` (`resSymmResHom_hom_toLinearMap`,
`Iso.refl_hom`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) — trivial compatible-pair relabel = id
theorem groupHomology_map_reflSymm_resSymmResHom_id {Q : Type u} [Group Q]
    (X : Rep k Q) (n : ℕ) :
    groupHomology.map (MulEquiv.refl Q).symm.toMonoidHom
        (resSymmResHom (MulEquiv.refl Q) X ≫
          (Rep.resFunctor (MulEquiv.refl Q).symm.toMonoidHom).map
            (Iso.refl (Rep.res (MulEquiv.refl Q).toMonoidHom X)).hom) n
      = 𝟙 (groupHomology X n) := by
  refine (groupHomology.map_congr (g := MonoidHom.id Q) (ψ := 𝟙 X) ?_ ?_ n).trans
    (groupHomology.map_id (A := X) (n := n))
  · rfl
  · simp only [Iso.refl_hom]
    rfl

/-- **General-`n` chain-level primitive for a two-`groupHomology.map` +
`eqToHom`-cast square.**

Stated over *abstract* representations so its own proof never touches the heavy
comap-quotient / nested-`fixedRep` objects that make the concrete
`deflationHomology_transition_bridge_layer` residual wall on `isDefEq`/`whnf`
(runs A–I of `profinite-cohom-18-2-4-1-2-2-1-1-3-1-3-5-1-2`).

The square is exactly the shape produced at the residual after the parent tactic
block fuses the `restrictionONS` chain (LHS: two maps `f₁`/`id`, then a
relabel cast `hU`; RHS: an `id` map, a relabel cast `hV`, then a map `g₁`).  The
two `eqToHom` casts are the `homologyLayerResCast` relabels, presented here as
`groupHomology`-object equalities coming from representation equalities
`hU : C₁ = F₅`, `hV : A₀' = E₄` (concretely `subgroupOf` vs `restrictionONS`,
`rfl`-defeq).

Because everything is abstract, the two `groupHomology.map` legs on each side fuse
cheaply via `groupHomology.map_comp` (no heavy middle object to `whnf`), and the
square reduces to the two "legs" of `groupHomology_map_hom_congr`:
* `hf` — the composite change-of-group homomorphisms agree, and
* `hφ` — the composite coefficient linear maps agree on carriers.

**Application** (verified, no whnf blow-up): `refine … rfl rfl ?_ ?_` at the
residual unifies every heavy object by pattern assignment (they become the values
of the abstract metavariables), leaving exactly the two concrete legs `hf`/`hφ`
as cheap goals — the whole point of stating it abstractly.

`hU`/`hV` are consumed via `congrArg`+`eqToHom`; the `eqToHom`s are defeq to the
concrete `homologyLayerResCast` casts by proof irrelevance of `Eq`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — general-n groupHomology.map + cast square
-- (run-H/I derivation: abstract reps dodge the heavy-object whnf wall; legs via
--  groupHomology_map_hom_congr after cheap abstract map_comp fusion)
theorem groupHomology_map_comp_cast_square {k : Type u} [CommRing k]
    {G₀ G₁ : Type u} [Group G₀] [Group G₁]
    {A₀ A₀' E₄ : Rep k G₀} {B₁ C₁ F₅ : Rep k G₁}
    (f₁ : G₀ →* G₁) (φ₁ : A₀ ⟶ Rep.res f₁ B₁)
    (φ₂ : B₁ ⟶ Rep.res (MonoidHom.id G₁) C₁)
    (ψ₀ : A₀ ⟶ Rep.res (MonoidHom.id G₀) A₀')
    (g₁ : G₀ →* G₁) (ψ₁ : E₄ ⟶ Rep.res g₁ F₅) (n : ℕ)
    (hU : C₁ = F₅) (hV : A₀' = E₄)
    (hf : (MonoidHom.id G₁).comp f₁ = g₁.comp (MonoidHom.id G₀))
    (hφ : (φ₁ ≫ (Rep.resFunctor f₁).map φ₂).hom.toLinearMap
        = hU ▸ ((hV ▸ ψ₀) ≫ (Rep.resFunctor (MonoidHom.id G₀)).map ψ₁).hom.toLinearMap) :
    (groupHomology.map f₁ φ₁ n ≫ groupHomology.map (MonoidHom.id G₁) φ₂ n)
        ≫ eqToHom (congrArg (fun R => groupHomology R n) hU)
      = groupHomology.map (MonoidHom.id G₀) ψ₀ n
        ≫ eqToHom (congrArg (fun R => groupHomology R n) hV)
        ≫ groupHomology.map g₁ ψ₁ n := by
  subst hU
  subst hV
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  exact groupHomology.map_congr hf hφ n

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [CompactSpace ↥H] in
/-- The two presentations of the `normEndo` index subgroup met in the coefficient leg of
`deflationHomology_transition_bridge_layer` agree: the `corLayer` presentation (`quotOfQuot V U`
restricted to `corLayerSubgroup H V`, pulled back along `corLayerEquiv`) and the
`restrictionONS` presentation (`quotOfQuot` of the restricted subgroups, pulled back along the
identity relabel).  Both are `(U.subgroupOf H).map (mk' (V.subgroupOf H))`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — corLayer vs restrictionONS index subgroup
theorem corLayer_quotOfQuot_comap_eq_restrictionONS
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    Subgroup.comap (corLayerEquiv H (V : Subgroup G)).toMonoidHom
        ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
          (corLayerSubgroup H (V : Subgroup G)))
      = Subgroup.comap (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom
          (quotOfQuot (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)) := by
  have hrefl : (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom
      = MonoidHom.id _ := rfl
  rw [← corLayerEquiv_comap_layer H hVU, hrefl, Subgroup.comap_id]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [CompactSpace ↥H] in
/-- Pointwise summand identity for the coefficient leg of
`deflationHomology_transition_bridge_layer`: on the shared quotient `H ⧸ (V ∩ H)`, the
restricted `A^V`-representation and the `(Res_H A)^{V ∩ H}`-representation both act by
`A.ρ (lift c)` on the underlying `A`-vector. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — A^V vs (Res_H A)^{V∩H} action on vectors
theorem quotientToInvariants_res_restrictionQuotientMap_ρ_coe
    (V : Subgroup G) [V.Normal] (c : ↥H ⧸ V.subgroupOf H)
    (x : (Rep.quotientToInvariants A V).V) :
    (((Rep.res (restrictionQuotientMap H V) (Rep.quotientToInvariants A V)).ρ c x :
        (Rep.quotientToInvariants A V).V) : A.V)
      = (((Rep.quotientToInvariants (Rep.res H.subtype A) (V.subgroupOf H)).ρ c
          ⟨(x : A.V), invariants_le_res x.2⟩ :
          (Rep.quotientToInvariants (Rep.res H.subtype A) (V.subgroupOf H)).V) : A.V) := by
  induction c using QuotientGroup.induction_on with
  | H h => rfl

omit [TotallyDisconnectedSpace G] in
/-- **Homology-level bridge / transition deflation naturality square**
(`profinite-cohom-18-2-4-1-2-2-1-1-3-1`).

This is the `groupHomology` (`Hₙ`, `n ≥ 1`) square that the degrees `i ≤ -2` Tate
bridge `hSide_deflation_transition_transport_inner_neg`
(`TateDeflationRestrictionCompat.lean`) descends to after the homology–duality
reduction `Θ^{-(n+1)} ≅ Hₙ` (`tateNegIsoHomology`), specialised at
`n = (-i-1).toNat`.

Each Tate factor descends factor-by-factor to its homology analogue: the finite
deflations `deflation` become `deflationHomology`; each compatible-pair
transport `tateCohomologyIsoOfCompatiblePair _ _ i |>.hom` becomes the homology
compatible-pair `groupHomologyIsoOfCompatiblePair _ _ n |>.inv` — the direction
flip is because homology functoriality is *covariant* along the relabel group
iso (same flip as in `deflationHomology_comp_homologyRes_layer`); the coefficient
inclusions `layerBridgeCoeffIncl` / `fixedInclRes` are applied through the
group-homology functor; and the subsingleton-instance casts `tateLayerResCast`
become `homologyLayerResCast`.

Stated at general `n : ℕ` `[NeZero n]` so that the same helper serves the
`-negOne` / `-zero` sibling clauses of the Tate `inner` reduction. Proof deferred
to `profinite-cohom-18-2-4-1-2-2-1-1-3-1-3`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) — homology bridge/transition deflation square
theorem deflationHomology_transition_bridge_layer
    {V U : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (n : ℕ) [NeZero n] :
    haveI : (V : Subgroup G).Normal := V.isNormal'
    haveI : (U : Subgroup G).Normal := U.isNormal'
    haveI : (quotOfQuot (V : Subgroup G) (U : Subgroup G)).Normal :=
      layerBridge_quotOfQuot_normal
    haveI : Fintype ↥(corLayerSubgroup H (V : Subgroup G)) := Fintype.ofFinite _
    haveI : Fintype ↥((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
        (corLayerSubgroup H (V : Subgroup G))) := Fintype.ofFinite _
    haveI : (restrictionONS H V : Subgroup H).Normal := (restrictionONS H V).isNormal'
    haveI : (restrictionONS H U : Subgroup H).Normal := (restrictionONS H U).isNormal'
    haveI : (quotOfQuot (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H)).Normal := layerBridge_quotOfQuot_normal
    haveI : Fintype ↥(quotOfQuot (restrictionONS H V : Subgroup H)
        (restrictionONS H U : Subgroup H)) := Fintype.ofFinite _
    deflationHomology
            (Rep.res (corLayerSubgroup H (V : Subgroup G)).subtype
              (Rep.quotientToInvariants A (V : Subgroup G)))
            ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
              (corLayerSubgroup H (V : Subgroup G))) n
        ≫ (groupHomologyIsoOfCompatiblePair
            (layerBridgeEquiv H (V : Subgroup G) (U : Subgroup G) hVU).symm
            (Iso.refl (doublyLayeredCoeffRelabel A H hVU)) n).inv
        ≫ (groupHomology.functor k (↥H ⧸ ((U : Subgroup G).subgroupOf H)) n).map
            (layerBridgeCoeffIncl A H hVU)
        ≫ homologyLayerResCast A H U n
      = (groupHomologyIsoOfCompatiblePair (corLayerEquiv H (V : Subgroup G))
            (tateLayerRelabelIso A H) n).inv
        ≫ (groupHomology.functor k (↥H ⧸ ((V : Subgroup G).subgroupOf H)) n).map
            (fixedInclRes (A := A) (H := H) (U := (V : Subgroup G)))
        ≫ homologyLayerResCast A H V n
        ≫ deflationHomology
            (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V : Subgroup H))
            (quotOfQuot (restrictionONS H V : Subgroup H)
              (restrictionONS H U : Subgroup H)) n
        ≫ (groupHomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (restrictionONS H V : Subgroup H)
                (restrictionONS H U : Subgroup H) (restrictionONS_mono H hVU)).symm
            (Foundations.infTransCoeffIso (Rep.res H.subtype A)
                (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)
                (restrictionONS_mono H hVU)) n).inv :=
  by
  rw [← Category.assoc, deflationHomology_transition_bridge_corLayer_factor,
      deflationHomology_transition_bridge_infTrans_factor]
  -- Substitute the two factor-transport corollaries (`-3-1-3-3` corLayer/layerBridge,
  -- `-3-1-3-4` infTrans), then cancel the shared leading
  -- `(groupHomologyIsoOfCompatiblePair (corLayerEquiv …) (tateLayerRelabelIso …) n).inv`
  -- off both sides, leaving the pure coefficient-inclusion + `homologyLayerResCast`
  -- residual square (deferred to `-3-1-3-5`).
  case hVU => exact hVU
  rw [Category.assoc, Category.assoc]
  refine (Iso.cancel_iso_inv_left _ _ _).mpr ?_
  rw [groupHomologyIsoOfCompatiblePair_inv_eq_map,
      groupHomologyIsoOfCompatiblePair_inv_eq_map,
      groupHomologyIsoOfCompatiblePair_inv_eq_map,
      deflationHomology_as_map, deflationHomology_as_map]
  -- Expand the functor `.map`s to plain `groupHomology.map`, but KEEP the two
  -- `homologyLayerResCast` casts as honest `eqToHom` bridges (do NOT collapse them
  -- via `homologyLayerResCast_eq_id`).  This is the decisive structural choice:
  -- collapsing the casts to `𝟙` forces the two defeq presentations
  -- (`(W:Subgroup G).subgroupOf H` vs `restrictionONS H W`) onto a single object,
  -- producing an identity morphism whose `Quotient.group`/`Normal` instance is
  -- defeq-but-syntactically-distinct from its neighbours' — the instance diamond
  -- that blocked `Category.comp_id`/fusion in every cast-clearing attempt.  Keeping
  -- the casts as `eqToHom` instead leaves each side *internally homogeneous*: the
  -- LHS `corLayer` chain is entirely in the `subgroupOf` presentation and the RHS
  -- `infTrans` chain entirely in the `restrictionONS` presentation, so the
  -- `groupHomology.map` boundaries key syntactically and fuse.
  simp only [groupHomology.functor_map]
  -- Fuse the RHS `restrictionONS` chain `N₂ ≫ N₃ ≫ N₄` into a single
  -- `groupHomology.map`: these boundaries are uniform `restrictionONS`, and their
  -- middle change-of-group is the *cheap* `MulEquiv.refl` comap quotient, so the
  -- bare `← groupHomology.map_comp` synthesises instances without trouble.  (The
  -- trailing `homologyLayerResCast A H V` cast interrupts the chain before `N₁`, so
  -- only `N₂ ≫ N₃ ≫ N₄` fuse — leaving `N₁ ≫ cast_V ≫ N_fused`.)
  simp only [← groupHomology.map_comp]
  -- Fuse the LHS `corLayer` boundary `M₁ ≫ M₂`.  Its middle change-of-group is the
  -- *heavy* `corLayerEquiv` comap quotient whose `[Group _]` instance bare
  -- `map_comp` cannot re-synthesise, so we use the explicit-instance repackage
  -- `groupHomology_map_comp_of` (task -3-5-1-1).  Left-associate the LHS first (via
  -- `conv_lhs`, so the right-associated RHS fusion above is preserved) to expose the
  -- `M₁ ≫ M₂` adjacency past the trailing `homologyLayerResCast A H U` cast.
  conv_lhs =>
    rw [← Category.assoc]
    -- BUMP (A.1, translation 6): the second reassociation crosses the
    -- `homologyLayerResCast A H U` seam (`(U : Subgroup G).subgroupOf H` vs
    -- `restrictionONS H U` presentations of the middle object), which the `rw`
    -- motive no longer unifies at `implicit` transparency; `erw` does.
    erw [← Category.assoc]
    simp only [← groupHomology_map_comp_of]
  -- Residual: the strictly-smaller carrier square
  --   `M₁ ≫ M₂ ≫ cast_U  =  N₁ ≫ cast_V ≫ N_fused`
  -- (two `groupHomology.map`s + one `eqToHom` cast per side).  Close it with the
  -- general-`n` abstract primitive `groupHomology_map_comp_cast_square` (task
  -- -3-5-1-2-1): stated over abstract reps, its `refine` unifies every heavy
  -- comap-quotient / nested-`fixedRep` object by pattern assignment (NO
  -- `isDefEq`/`whnf` blow-up — the wall that killed every in-place categorical
  -- fusion in runs A–I), leaving exactly the two concrete legs:
  --   (a) the composite change-of-group homomorphisms agree (`hf`), and
  --   (b) the composite coefficient linear maps agree on carriers (`hφ`).
  -- `rfl rfl` discharge the two `homologyLayerResCast` relabel casts (the
  -- `subgroupOf` vs `restrictionONS` presentations are defeq).  Legs deferred to
  -- the reduction task.
  refine groupHomology_map_comp_cast_square _ _ _ _ _ _ n rfl rfl ?_ ?_
  · -- leg (a): the two composite change-of-group homomorphisms agree.  Both are the
    -- natural projection `mk h ↦ mk h`; discharge by extensionality on a coset
    -- representative, using `corLayerBridgeT_mk`/`infTransBridgeT_mk`.
    refine MonoidHom.ext fun x => ?_
    induction x using QuotientGroup.induction_on with
    | H h =>
      -- Both composites collapse (definitionally, through `MonoidHom.comp`/`mk'`/the
      -- identity relabel `MulEquiv.refl`) to `bridgeT.symm (mk (mk h))`, and each
      -- `bridgeT.symm` sends `mk (mk h) ↦ mk h` by its `_mk` computation lemma.
      have hL : (corLayerBridgeT H hVU).symm
            (QuotientGroup.mk (QuotientGroup.mk h)) = QuotientGroup.mk h := by
        rw [MulEquiv.symm_apply_eq, corLayerBridgeT_mk]
      have hR : (infTransBridgeT H hVU).symm
            (QuotientGroup.mk (QuotientGroup.mk h)) = QuotientGroup.mk h := by
        rw [MulEquiv.symm_apply_eq, infTransBridgeT_mk]
      exact hL.trans hR.symm
  · -- leg (b): the two composite coefficient linear maps agree on carriers.  Both are
    -- coinvariants-projection ≫ `coeffNorm` (norm/trace) ≫ `resSymmResHom` (id on
    -- vectors) ≫ the relabel coeff iso (id on vectors), with the double-`Subtype`
    -- coercion applied via `layerBridgeCoeffIncl` (LHS) / `fixedInclRes` (RHS).  The
    -- residual content is the equality of the two `normEndo` sums, taken over the
    -- *different* index groups `comap(corLayerEquiv)(quotOfQuot.subgroupOf ..)`
    -- (LHS) and `comap(refl)(quotOfQuot ..)` (RHS): closing this needs the
    -- reindexing bijection matching the corLayer and restrictionONS presentations.
    refine LinearMap.ext fun x => ?_
    refine Subtype.ext ?_
    classical
    have : Fintype (↥H ⧸ ((V : Subgroup G).subgroupOf H)) := Fintype.ofFinite _
    -- The two `normEndo` index subgroups of `↥H ⧸ (V:Subgroup G).subgroupOf H`: the `corLayer`
    -- presentation `W_L` and the `restrictionONS` presentation `W_R` are equal.
    have hW := corLayer_quotOfQuot_comap_eq_restrictionONS H hVU
    -- Collapse each side (all wrappers are identity-on-vectors) to a `normEndo` sum, then reindex
    -- along `hW`.
    trans (((normEndo (Rep.res (restrictionQuotientMap H (V : Subgroup G))
          (Rep.quotientToInvariants A (V : Subgroup G)))
        (Subgroup.comap (corLayerEquiv H (V : Subgroup G)).toMonoidHom
          ((quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
            (corLayerSubgroup H (V : Subgroup G)))) x :
        (Rep.quotientToInvariants A (V : Subgroup G)).V) : A.V))
    · -- LHS collapse: the `corLayer` coefficient chain (`layerBridgeCoeffIncl`,
      -- `corLayerBridgeCoeff`, `resSymmResHom`, `coeffNorm`, `toCoinvariantsMkQ`) is the
      -- `W_L`-norm on underlying `A`-vectors; every wrapper is the identity on carriers.
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
        LinearMap.comp_apply, Rep.resMap_hom_toLinearMap, layerBridgeCoeffIncl,
        layerBridgeCoeffLin, corLayerBridgeCoeff]
      rfl
    trans (((normEndo
          (Rep.quotientToInvariants (Rep.res H.subtype A) ((V : Subgroup G).subgroupOf H))
        (Subgroup.comap (MulEquiv.refl (↥H ⧸ (restrictionONS H V : Subgroup H))).toMonoidHom
          (quotOfQuot (restrictionONS H V : Subgroup H) (restrictionONS H U : Subgroup H)))
        ⟨(x : A.V), invariants_le_res x.2⟩ :
        (Rep.quotientToInvariants (Rep.res H.subtype A) ((V : Subgroup G).subgroupOf H)).V) : A.V))
    · rw [normEndo_apply, normEndo_apply, Submodule.coe_sum, Submodule.coe_sum]
      refine Finset.sum_equiv (Equiv.subtypeEquivRight fun a => by rw [hW])
        (fun i => iff_of_true (Finset.mem_univ i) (Finset.mem_univ _)) (fun τ _ => ?_)
      exact quotientToInvariants_res_restrictionQuotientMap_ρ_coe A H _ _ x
    · -- RHS collapse: symmetric, for the `restrictionONS`/`infTrans` chain (`fixedInclRes`,
      -- `infTransBridgeCoeff`, `resSymmResHom`, `coeffNorm`): the `W_R`-norm on vectors.
      simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
        LinearMap.comp_apply, Rep.resMap_hom_toLinearMap, infTransBridgeCoeff]
      rfl

end HomologyDeflationTransitionBridge

end CFT.ProfiniteCohomology
