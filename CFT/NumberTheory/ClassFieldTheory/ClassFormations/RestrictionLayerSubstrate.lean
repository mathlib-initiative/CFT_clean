/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.Axioms


/-!
# Restriction layer substrate: `resOpen` (the `fixedPreimage` analog for restriction)

Foundational infrastructure for restricting a class formation to an open
subgroup `U : OpenSubgroup G`, mirroring the deflation substrate in
`CFT/ClassFormations/FiniteLayerDeflation.lean`.  Where deflation uses the
quotient-map preimage `fixedPreimage K U = U.comap mk'`, restriction uses the
push-forward image of an open subgroup of `↥U` along the open embedding
`↥U ↪ G`.

## Setting

`{G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
[CompactSpace G] [TotallyDisconnectedSpace G]`, `U : OpenSubgroup G`, and we work
over the group `↥(U : Subgroup G)`.

## Main definitions / results (this file)

* Profinite instances on `↥(U : Subgroup G)`:
  `CompactSpace` (built from `U.isOpen ⇒ IsClosed ⇒ IsCompact`).  The
  `TotallyDisconnectedSpace` and `IsTopologicalGroup` instances are inherited
  from the ambient Mathlib subtype/subgroup instances.
* `ClassFieldTheory.resOpen U U' : OpenSubgroup G` — for
  `U' : OpenSubgroup ↥(U : Subgroup G)`, the image subgroup
  `(U'.toSubgroup).map (U : Subgroup G).subtype`, open in `G` because
  `↥U ↪ G` is an open embedding.  With `resOpen_le`, `resOpen_mono`.
* `ClassFieldTheory.resLayerQuotEquiv` — the layer-group `MulEquiv`
  `↥U' ⧸ (V'.subgroupOf U') ≃* ↥(resOpen U') ⧸ ((resOpen V').subgroupOf (resOpen U'))`.
* `ClassFieldTheory.resLayerIndex_eq` — the index equality
  `layerIndex (resOpen U U') (resOpen U V') = layerIndex U' V'`.

Cites blueprint `cf:axioms` (a class formation restricts to open subgroups;
Serre, *Local Fields*).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ClassFieldTheory

universe u

section Restriction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Profinite instance (compactness).** For an open subgroup `U`, the subtype
`↥(U : Subgroup G)` is compact: `U` is open hence closed (`IsTopologicalGroup`),
so closed-in-compact hence compact (`CompactSpace G`). -/
-- blueprint.tex cf:axioms — layers of the profinite `G` restrict to open subgroups
instance instCompactSpaceOpenSubgroupCoe (U : OpenSubgroup G) :
    CompactSpace ↥(U : Subgroup G) :=
  isCompact_iff_compactSpace.mp
    (((U : Subgroup G).isClosed_of_isOpen U.isOpen).isCompact)

-- The `TotallyDisconnectedSpace ↥(U : Subgroup G)` (`Subtype.totallyDisconnectedSpace`)
-- and `IsTopologicalGroup ↥(U : Subgroup G)` (`Subgroup.instIsTopologicalGroup`) instances
-- are inherited from Mathlib; no local declaration is needed.
example (U : OpenSubgroup G) : TotallyDisconnectedSpace ↥(U : Subgroup G) := inferInstance
example (U : OpenSubgroup G) : IsTopologicalGroup ↥(U : Subgroup G) := inferInstance

variable (U : OpenSubgroup G)

-- Tagged (2026-10, port-classformations-l04-1): `resLayerQuotEquiv` and the statement of
-- `resLayerQuotEquiv_symm_mk` feed `↥(resOpen U U')` to `equivMapOfInjective`, whose type is
-- `↥(U'.map U.subtype)`; with the tag the two agree at `.implicit`.
/-- **`resOpen U U'` — the push-forward open subgroup.** For an open subgroup
`U' : OpenSubgroup ↥(U : Subgroup G)`, its image `(U'.toSubgroup).map (U).subtype`
in `G`, which is open because `↥U ↪ G` is an open embedding (`U` is open). This
is the restriction analog of the deflation preimage `fixedPreimage K`. -/
-- blueprint.tex cf:axioms — push-forward of an open subgroup of `↥U` into `G`
@[implicit_reducible]
def resOpen (U' : OpenSubgroup ↥(U : Subgroup G)) : OpenSubgroup G where
  toSubgroup := (U'.toSubgroup).map (U : Subgroup G).subtype
  isOpen' := (U.isOpen.isOpenEmbedding_subtypeVal).isOpenMap _ U'.isOpen

variable (U' V' : OpenSubgroup ↥(U : Subgroup G))

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

@[simp] theorem resOpen_toSubgroup :
    (resOpen U U' : Subgroup G) = (U'.toSubgroup).map (U : Subgroup G).subtype := rfl

/-- The push-forward `resOpen U U'` lands inside `U`. -/
-- blueprint.tex cf:axioms — the image of an open subgroup of `↥U` sits in `U`
theorem resOpen_le : resOpen U U' ≤ U :=
  OpenSubgroup.toSubgroup_le.mp ((resOpen_toSubgroup U U').trans_le (Subgroup.map_subtype_le _))

/-- Monotonicity of the push-forward: `V' ≤ U'` in `↥U` gives
`resOpen U V' ≤ resOpen U U'` in `G`. -/
-- blueprint.tex cf:axioms — monotonicity of the restriction push-forward
theorem resOpen_mono (h : V' ≤ U') : resOpen U V' ≤ resOpen U U' :=
  OpenSubgroup.toSubgroup_le.mp <| (resOpen_toSubgroup U V').trans_le <|
    (Subgroup.map_mono (OpenSubgroup.toSubgroup_le.mpr h)).trans_eq (resOpen_toSubgroup U U').symm

end Restriction

section LayerGroup

/-- **General subgroup identity feeding the layer group iso.** For an injective
group hom `f : A →* B` and subgroups `V' U' : Subgroup A`, the `equivMapOfInjective`
carries the relative subgroup `V'.subgroupOf U'` to `(V'.map f).subgroupOf (U'.map f)`.
This is what makes `QuotientGroup.congr` apply to identify the layer quotients. -/
-- blueprint.tex cf:axioms — `subgroupOf` transport along an injective push-forward
theorem map_subgroupOf_equivMapOfInjective {A B : Type u} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) (U' V' : Subgroup A) :
    (V'.subgroupOf U').map (U'.equivMapOfInjective f hf)
      = (V'.map f).subgroupOf (U'.map f) := by
  ext x
  obtain ⟨b, hb⟩ := x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨y, hy, hyb⟩
    -- `y : ↥U'`, `(y : A) ∈ V'`; its image is `f y ∈ V'.map f` (defeq via `Subtype.val`).
    exact ⟨(y : A), hy, congrArg Subtype.val hyb⟩
  · -- `b ∈ V'.map f`: `b = f a` with `a ∈ V' ⊆ U'`; injectivity pins the preimage.
    rintro ⟨a, ha, hfa⟩
    obtain ⟨a', ha', hfa'⟩ := Subgroup.mem_map.mp hb
    have haa' : a = a' := hf (by rw [hfa, hfa'])
    refine ⟨⟨a', ha'⟩, ?_, ?_⟩
    · change (a' : A) ∈ V'
      rw [← haa']; exact ha
    · -- `equivMap ⟨a',ha'⟩ = ⟨b,hb⟩` holds by `Subtype.ext`, both sides defeq to `f a'`/`b`.
      exact Subtype.ext hfa'

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (U : OpenSubgroup G) (U' V' : OpenSubgroup ↥(U : Subgroup G))

/-- **subgroupOf normality instance** (analog of `fixedPreimage_subgroupOf_normal`):
if `V'.subgroupOf U'` is normal in `↥U`, then `(resOpen V').subgroupOf (resOpen U')`
is normal in `↥(resOpen U')`, since the two are identified by the `MulEquiv`
`equivMapOfInjective`. -/
-- blueprint.tex cf:axioms — normality transports along the injective push-forward
instance resOpen_subgroupOf_normal
    [h : (V'.toSubgroup.subgroupOf U'.toSubgroup).Normal] :
    ((resOpen U V').toSubgroup.subgroupOf (resOpen U U').toSubgroup).Normal := by
  have key :
      ((V'.toSubgroup.map (U : Subgroup G).subtype).subgroupOf
        (U'.toSubgroup.map (U : Subgroup G).subtype)).Normal := by
    rw [← map_subgroupOf_equivMapOfInjective (U : Subgroup G).subtype
      (U : Subgroup G).subtype_injective U'.toSubgroup V'.toSubgroup]
    exact h.map _ (MulEquiv.surjective _)
  exact key

variable [(V'.toSubgroup.subgroupOf U'.toSubgroup).Normal]

/-- **Layer-group `MulEquiv`** (analog of `deflationLayerQuotEquiv`): the layer
quotients `U'/V'` (inside `↥U`) and `(resOpen U')/(resOpen V')` (inside `G`) are
isomorphic as groups, carried by the injective inclusion `↥U ↪ G` restricted to
`U'`. -/
-- blueprint.tex cf:axioms — layer group iso `U'/V' ≅ (resOpen U')/(resOpen V')`
noncomputable def resLayerQuotEquiv :
    (↥U'.toSubgroup ⧸ (V'.toSubgroup.subgroupOf U'.toSubgroup)) ≃*
      (↥(resOpen U U').toSubgroup ⧸
        ((resOpen U V').toSubgroup.subgroupOf (resOpen U U').toSubgroup)) :=
  QuotientGroup.congr _ _
    (U'.toSubgroup.equivMapOfInjective (U : Subgroup G).subtype
      (U : Subgroup G).subtype_injective)
    (map_subgroupOf_equivMapOfInjective (U : Subgroup G).subtype
      (U : Subgroup G).subtype_injective U'.toSubgroup V'.toSubgroup)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [(V'.toSubgroup.subgroupOf U'.toSubgroup).Normal]

/-- **Index equality** (analog of `deflationLayerIndex_eq` / `fixedLayerIndex_eq`):
`layerIndex (resOpen U U') (resOpen U V') = layerIndex U' V'`, both equal
`[U':V'] = #(U'/V')`, under the injective push-forward. -/
-- blueprint.tex cf:axioms — layerIndex (resOpen U') (resOpen V') = layerIndex U' V'
theorem resLayerIndex_eq :
    layerIndex (resOpen U U') (resOpen U V') = layerIndex U' V' :=
  Subgroup.relIndex_map_map_of_injective V'.toSubgroup U'.toSubgroup
    (U : Subgroup G).subtype_injective

end LayerGroup

end ClassFieldTheory
