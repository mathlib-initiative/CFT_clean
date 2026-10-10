/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.CorestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor


/-!
# Part 7: the profinite corestriction morphism on `tateProfinite` (colimit regime, `i > 0`)

This module assembles the **profinite corestriction morphism in the
positive-degree (colimit) regime**

  `ContinuousCohomology.tateProfiniteCor A H i :
      tateProfinite (Rep.res H.subtype A) i ⟶ tateProfinite A i`   (for `i > 0`)

faithful to clause (c) of `blueprint.tex \label{profinite-cohom:functor-limit}`
(and the cor clause of `\label{prop:profinite-cup-compat}` (iii)/(iv)).

For `i > 0`, `tateProfinite A i = colimit (finiteLayerSystem A i.toNat)` over the
open normal subgroups `U ⊴ G`, and `tateProfinite (Rep.res H.subtype A) i` is the
colimit over the open normal subgroups of `H`. The corestriction is assembled from
the finite-layer corestrictions `layerCor A H U hUH n` of `CorestrictionLimit.lean`,
taken over the **cofinal sub-poset of open normal `U ⊴ G` with `U ⊆ H`** (so that
`H/U ⊆ G/U` shares the common coefficient module `A^U` — no coefficient mismatch,
unlike the restriction case).

## Construction

The index category is the sub-poset
`{U : OpenNormalSubgroup G // (U : Subgroup G) ≤ H}` of `OpenNormalSubgroup G`.
It maps into the two finite-layer index systems by two functors:

* `corIndexInclusion H : {U ⊆ H}ᵒᵖ ⥤ (OpenNormalSubgroup G)ᵒᵖ` — the inclusion
  `U ↦ U` into the `G`-side system;
* `corIndexToH H : {U ⊆ H}ᵒᵖ ⥤ (OpenNormalSubgroup H)ᵒᵖ` — the reindexing
  `U ↦ H ∩ U = U.subgroupOf H` into the `H`-side system (`restrictionONS`).

Both are **final**, because the `U ⊆ H` are cofinal among all open normal `U ⊴ G`
and their intersections `H ∩ U` are cofinal among all open normal `V ⊴ H`. The
finite-layer corestrictions assemble into a natural transformation
`layerCorNatTrans` between the two reindexed systems, and the corestriction is

  `Hⁿ(H, A↓H) ≅ colim_{U ⊆ H} Hⁿ(H/(H∩U), A^{H∩U})`
      `--colimMap layerCor-->` `colim_{U ⊆ H} Hⁿ(G/U, A^U) ≅ Hⁿ(G, A)`.

## Reuse

The layer-level corestrictions `layerCor`, the layer subgroup `corLayerSubgroup`,
its `Fintype` witness `corLayerFintype`, and the reindexing `restrictionONS` /
`restrictionONS_mono` are consumed from `CorestrictionLimit.lean` /
`HSideColimit.lean` — none are redefined. The finite-layer colimit substrate
`finiteLayerSystem` and the colimit identification `Functor.Final.colimitIso` are
reused from `FiniteLayers.lean` / Mathlib.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology

namespace ContinuousCohomology

universe u

section

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G)

/-- The inclusion of the cofinal sub-poset `{U ⊴ G open normal : U ⊆ H}` (opposite
category) into the `G`-side finite-layer index `(OpenNormalSubgroup G)ᵒᵖ`. Pulling
`finiteLayerSystem A n` back along it produces the corestriction *target* system,
whose colimit is `Hⁿ(G, A)` by finality.

`@[implicit_reducible]`: a transparent wrapper — the opposite of `Monotone.functor` of the subtype
coercion. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (the cofinal index `{U ⊆ H}`)
@[implicit_reducible]
def corIndexInclusion (H : Subgroup G) :
    ({U : OpenNormalSubgroup G // (U : Subgroup G) ≤ H})ᵒᵖ ⥤ (OpenNormalSubgroup G)ᵒᵖ :=
  (Subtype.mono_coe (fun U : OpenNormalSubgroup G => (U : Subgroup G) ≤ H)).functor.op

/-- The reindexing functor `U ↦ H ∩ U = U.subgroupOf H` from the cofinal sub-poset
`{U ⊴ G open normal : U ⊆ H}` (opposite category) into the `H`-side finite-layer
index `(OpenNormalSubgroup H)ᵒᵖ`. Pulling `finiteLayerSystem (Rep.res H.subtype A) n`
back along it produces the corestriction *source* system, whose colimit is
`Hⁿ(H, A↓H)` by finality. Built from `restrictionONS` / `restrictionONS_mono` of
`HSideColimit.lean`.

`@[implicit_reducible]`: a transparent wrapper — the opposite of `Monotone.functor` of
`restrictionONS H`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (reindexing `U ↦ H∩U`, `U ⊆ H`)
@[implicit_reducible]
def corIndexToH (H : Subgroup G) :
    ({U : OpenNormalSubgroup G // (U : Subgroup G) ≤ H})ᵒᵖ ⥤ (OpenNormalSubgroup H)ᵒᵖ :=
  (show Monotone (fun p : {U : OpenNormalSubgroup G // (U : Subgroup G) ≤ H} =>
      restrictionONS H p.val) from fun _ _ h => restrictionONS_mono H h).functor.op

/-- **Finality of the `H`-side reindexing** (`profinite-cohom:functor-limit` clause
(c)): the functor `U ↦ H ∩ U` from the cofinal sub-poset `{U ⊆ H}` is final. The
intersections `H ∩ U` over open normal `U ⊴ G` with `U ⊆ H` are cofinal among all
open normal `V ⊴ H`: given `V`, `exists_subgroupOf_le` supplies `U ⊴ G` with
`H ∩ U ≤ V`, and shrinking `U` to an open normal subgroup contained in `U ∩ H`
lands it inside `{U ⊆ H}` without enlarging `H ∩ U`.

Requires `H` open (`hH`): shrinking `U` to an open normal subgroup inside `U ∩ H`
is only possible when `U ∩ H` is a neighbourhood of `1`, i.e. `H` is open — and
indeed the sub-poset `{U ⊆ H}` is nonempty only for `H` open. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (`{H∩U : U ⊆ H}` cofinal in `H`)
theorem corIndexToH_final (hH : IsOpen (H : Set G)) : (corIndexToH H).Final := by
  -- The source sub-poset `{U ⊴ G : U ⊆ H}` is codirected by intersection (`U₁ ⊓ U₂`
  -- is again open normal and contained in `H`), so it is cofiltered and its
  -- opposite is filtered — the hypothesis of `final_of_exists_of_isFiltered`.
  have : IsCofilteredOrEmpty {U : OpenNormalSubgroup G // (U : Subgroup G) ≤ H} :=
    { cone_objs := fun X Y =>
        ⟨⟨X.val ⊓ Y.val, le_trans (by exact_mod_cast inf_le_left) X.property⟩,
          homOfLE (Subtype.coe_le_coe.mp inf_le_left),
          homOfLE (Subtype.coe_le_coe.mp inf_le_right), trivial⟩
      cone_maps := fun X Y f g => ⟨X, 𝟙 _, Subsingleton.elim _ _⟩ }
  have : IsFilteredOrEmpty {U : OpenNormalSubgroup G // (U : Subgroup G) ≤ H}ᵒᵖ :=
    isFilteredOrEmpty_op_of_isCofilteredOrEmpty _
  apply Functor.final_of_exists_of_isFiltered
  · rintro ⟨V⟩
    -- `V : OpenNormalSubgroup H`; find `U ⊴ G` with `H ∩ U ≤ V`, then shrink it.
    obtain ⟨U, hUV⟩ := exists_subgroupOf_le H V
    have hopen : IsOpen ((U : Set G) ∩ (H : Set G)) := U.isOpen.inter hH
    have hone : (1 : G) ∈ (U : Set G) ∩ (H : Set G) := ⟨one_mem _, one_mem _⟩
    obtain ⟨U', hU'⟩ :=
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen hone
    -- `U' ⊆ U ∩ H`, so `U' ⊆ H` (lands in the sub-poset) and `U' ≤ U`.
    have hU'H : (U' : Subgroup G) ≤ H := fun x hx => (hU' hx).2
    have hU'U : U' ≤ U := fun x hx => (hU' hx).1
    refine ⟨Opposite.op ⟨U', hU'H⟩, ⟨(homOfLE ?_).op⟩⟩
    -- `restrictionONS H U' ≤ restrictionONS H U ≤ V`.
    exact le_trans (restrictionONS_mono H hU'U) hUV
  · -- coequalizer clause: preorder hom-sets are subsingletons.
    intro d c s s'
    exact ⟨c, 𝟙 c, Subsingleton.elim _ _⟩

/-- **Finality of the sub-poset inclusion** (`profinite-cohom:functor-limit` clause
(c)): the open normal `U ⊴ G` with `U ⊆ H` are cofinal among all open normal
`U ⊴ G`. Given any `U`, the intersection `U ∩ H` is an open neighbourhood of `1`
(H is open), so it contains an open normal `U' ⊴ G`; then `U' ⊆ H` and `U' ≤ U`. Requires `H`
open (`hH`). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (`{U ⊆ H}` cofinal in `G`)
-- The sub-poset inclusion is faithful (the target preorder category is thin) and
-- full (the subtype order reflects `≤` definitionally); needed for the finality
-- criterion `final_of_exists_of_isFiltered_of_fullyFaithful`.
instance corIndexInclusion_faithful : (corIndexInclusion H).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance corIndexInclusion_full : (corIndexInclusion H).Full where
  map_surjective f := ⟨(homOfLE (leOfHom f.unop)).op, rfl⟩

theorem corIndexInclusion_final (hH : IsOpen (H : Set G)) :
    (corIndexInclusion H).Final := by
  -- The inclusion of the sub-poset is fully faithful, and the target
  -- `(OpenNormalSubgroup G)ᵒᵖ` is filtered; so it suffices to prove cofinality of
  -- the object map (`final_of_exists_of_isFiltered_of_fullyFaithful`).
  apply Functor.final_of_exists_of_isFiltered_of_fullyFaithful
  intro d
  -- `d = op U`; the intersection `U ∩ H` is an open nbhd of `1` (`U` and `H` open).
  set U := d.unop with hUdef
  have hUopen : IsOpen ((U : Subgroup G) : Set G) := U.toOpenSubgroup.isOpen
  have hInterOpen : IsOpen (((U : Subgroup G) : Set G) ∩ (H : Set G)) := hUopen.inter hH
  have h1 : (1 : G) ∈ ((U : Subgroup G) : Set G) ∩ (H : Set G) := ⟨one_mem _, one_mem _⟩
  obtain ⟨U', hU'⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hInterOpen h1
  -- `U' ⊆ U ∩ H`, so `U' ⊆ H` (in the sub-poset) and `U' ≤ U` (gives the morphism).
  have hU'H : (U' : Subgroup G) ≤ H := fun x hx => (hU' hx).2
  have hU'U : (U' : Subgroup G) ≤ (U : Subgroup G) := fun x hx => (hU' hx).1
  exact ⟨Opposite.op ⟨U', hU'H⟩, ⟨(homOfLE hU'U).op⟩⟩

/-- **The finite-layer corestriction natural transformation** assembling the
`layerCor A H U hUH n` (`cor^{G/U}_{H/U}`) over the cofinal sub-poset
`{U ⊴ G open normal : U ⊆ H}` into a morphism from the reindexed `H`-side system
`corIndexToH H ⋙ finiteLayerSystem (Rep.res H.subtype A) n` to the reindexed
`G`-side system `corIndexInclusion H ⋙ finiteLayerSystem A n`.

The `U`-component is the finite-layer corestriction
`layerCor A H U hUH n : Hⁿ(H/(H∩U), A^{H∩U}) ⟶ Hⁿ(G/U, A^U)`. Naturality is the
compatibility of the layer corestrictions with the inflation transitions of both
systems — the analogue of `layerResNatTrans`'s naturality for the corestriction
direction, ultimately `cor` commuting with inflation (`cor_comp_inflation`).

`@[implicit_reducible]`: a transparent wrapper — a `NatTrans.mk` whose components are the known maps
`layerCor`, naturality a `Prop` field. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (layerCor as a natural transformation)
@[implicit_reducible]
noncomputable def layerCorNatTrans (n : ℕ) [Finite (G ⧸ H)] :
    (corIndexToH H ⋙ finiteLayerSystem (Rep.res H.subtype A) n) ⟶
      (corIndexInclusion H ⋙ finiteLayerSystem A n) where
  app X :=
    haveI := corLayerFintype H (X.unop.val : Subgroup G) X.unop.property
    layerCor A H (X.unop.val : Subgroup G) X.unop.property n
  naturality := by
    intro X Y f
    have hqp : (Y.unop.val : Subgroup G) ≤ X.unop.val := leOfHom f.unop
    dsimp only [corIndexToH, corIndexInclusion, Functor.comp_map, finiteLayerSystem]
    exact layerCor_comp_inflation A H X.unop.property Y.unop.property hqp n

/-- **The profinite corestriction morphism in the positive-degree (colimit)
regime** (`profinite-cohom:functor-limit` clause (c); consumed by
`prop:profinite-cup-compat` (iii)/(iv)). For an open subgroup `H ≤ G` (finite
index `[Finite (G ⧸ H)]`) of a profinite group `G` and `i > 0`,

  `tateProfiniteCor A H i : tateProfinite (Rep.res H.subtype A) i ⟶ tateProfinite A i`

is `cor^G_H = varinjlim_{U ⊆ H} cor^{G/U}_{H/U}`, assembled as

  `Hⁿ(H, A↓H) = colim_{U ⊆ H} Hⁿ(H/(H∩U), A^{H∩U})`
      `--colimMap layerCor-->` `colim_{U ⊆ H} Hⁿ(G/U, A^U) = Hⁿ(G, A)`,

using the two finality isomorphisms `Functor.Final.colimitIso` (for `corIndexToH`
on the source and `corIndexInclusion` on the target). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (profinite corestriction, `i > 0`)
-- Renamed from `tateProfiniteCor` to `tateProfiniteCorPos`: it is the `i > 0`
-- (inflation-colimit) branch of the final `tateProfiniteCor A H i`, which is
-- assembled (both branches, via `if hi`) in `TateCorestrictionLimitAssembly.lean`.
noncomputable def tateProfiniteCorPos (i : ℤ) [Finite (G ⧸ H)]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    (hH : IsOpen (H : Set G)) (hi : ¬ i ≤ 0) :
    tateProfinite (Rep.res H.subtype A) i ⟶ tateProfinite A i :=
  letI := corIndexToH_final H hH
  letI := corIndexInclusion_final H hH
  eqToHom (tateProfinite_of_pos (Rep.res H.subtype A) i hi)
    ≫ (Functor.Final.colimitIso (corIndexToH H)
          (finiteLayerSystem (Rep.res H.subtype A) i.toNat)).inv
    ≫ colimMap (layerCorNatTrans A H i.toNat)
    ≫ (Functor.Final.colimitIso (corIndexInclusion H) (finiteLayerSystem A i.toNat)).hom
    ≫ eqToHom (tateProfinite_of_pos A i hi).symm

omit [TotallyDisconnectedSpace G] in
/-- **Clause (c) of `profinite-cohom:functor-limit`, colimit characterisation of
corestriction** (hypothesis-guarded core form). For an open subgroup `H ⊆ G`
(finite index `[Finite (G ⧸ H)]`) of a profinite group and any colimit witness
`hcolH` of the reindexed `H`-side finite-layer inflation cocone
`(finiteLayerCoconeDiscrete (Rep.res H.subtype A) n).whisker (corIndexToH H)`
(apex `Hⁿ(H, A↓H) = groupCohomology (Rep.res H.subtype A) n`), the map on
colimits induced by the finite-layer corestriction natural transformation
`layerCorNatTrans A H n` — into the reindexed `G`-side finite-layer cocone whose
apex is `Hⁿ(G, A)` — is exactly `cor^G_H = TateCohomology.cor A H`.

This is the precise assertion of clause (c): `cor^G_H = varinjlim_{U ⊆ H}
cor^{G/U}_{H/U}`. It is the arrow-flipped analogue of clause (b)'s
`isColimitMap_layerResNatTrans_eq_res`: corestriction runs `H → G`, so the
colimit witness is on the *domain* (`H`-side) system. The statement is
hypothesis-guarded and asserts no false colimit — the discrete abstract-group
cocone is **not** a colimit for a profinite `H` (the `ẑ`/`(ℚ/ℤ)`
counterexample), so a colimit witness `hcolH` must be assumed rather than
asserted. The proof (deferred) uses `hcolH.hom_ext` together with the per-layer
squares `layerCor_comp_canonicalInf`, with all cofinality bookkeeping absorbed
into the reindexing functors `corIndexToH` / `corIndexInclusion`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (cor is the colimit of finite-layer cor)
theorem cor_eq_of_layerCor [Finite (G ⧸ H)] (n : ℕ)
    (hcolH : IsColimit
      ((finiteLayerCoconeDiscrete (Rep.res H.subtype A) n).whisker (corIndexToH H))) :
    IsColimit.map hcolH
        ((finiteLayerCoconeDiscrete A n).whisker (corIndexInclusion H))
        (layerCorNatTrans A H n)
      = TateCohomology.cor A H n := by
  -- Jointly-epic coprojections of the (assumed) `H`-side colimit: reduce to the
  -- per-layer square. Arrow-flipped analogue of `isColimitMap_layerResNatTrans_eq_res`.
  refine hcolH.hom_ext (fun X => ?_)
  rw [IsColimit.ι_map]
  simp only [Cocone.whisker_ι]
  -- LHS: `layerCor A H U hUH n ≫ canonicalInf A U n`.
  -- RHS: `canonicalInf (Rep.res H.subtype A) (U.subgroupOf H) n ≫ cor A H n`.
  -- These agree by the load-bearing square `layerCor_comp_canonicalInf`.
  change layerCor A H (X.unop.val : Subgroup G) X.unop.property n
        ≫ canonicalInf A (X.unop.val : Subgroup G) n
      = canonicalInf (Rep.res H.subtype A) ((X.unop.val : Subgroup G).subgroupOf H) n
          ≫ TateCohomology.cor A H n
  exact layerCor_comp_canonicalInf A H (U := (X.unop.val : Subgroup G)) X.unop.property n

end

end ContinuousCohomology
