/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers


/-!
# Transport prerequisites for the `↥W`-layer `\UN`-column divisibility restriction

`\label{cf:tate-les-lc-surj}` — child `dual-5-3-1-1-6-1-1-2-3-2-4-2-2-3-1-2-1` of the
`res`-restriction of `\UN`-column divisibility to a closed subgroup `↥W`.

The `\UN`-column engine consumed over the closed (profinite) subgroup
`↥(W : Subgroup G)` requires two pieces of pure bookkeeping that this module
supplies, so that the downstream statement
`LayerUniversalNormsDivisible (Rep.res (W : Subgroup G).subtype C)` and its
`layerUniversalNorms (Rep.res (W : Subgroup G).subtype C) U'` term elaborate:

1. **Profinite typeclasses on `↥(W : Subgroup G)`.**  `Group`, `TopologicalSpace`,
   `IsTopologicalGroup` and `TotallyDisconnectedSpace` are already inferred from
   the subgroup/subtype instances; the missing one is `CompactSpace`, which holds
   because an open subgroup of a compact topological group is closed, hence
   compact.  We add it as an instance on `↥(H : Subgroup G)` for
   `H : OpenSubgroup G`; this matches the coercion spelling `↥↑W.toOpenSubgroup`
   that the `LayerUniversalNorms` API resolves for `W : OpenNormalSubgroup G`.

2. **`OpenNormalSubgroup ↥W` from whole-`G` data.**  For `V : OpenNormalSubgroup G`
   with `V ≤ W`, the subgroup `V.subgroupOf W` is open (preimage of the open `V`
   under the continuous inclusion `↥W ↪ G`) and normal in `↥W` (since `V ⊴ G`), so
   it packages as an `OpenNormalSubgroup ↥W`.  Monotone in `V`.

3. **`Rep.quotientToInvariants`-`res` carrier identification.**  For `V ≤ W`, the underlying module
   of `Rep.quotientToInvariants (Rep.res W.subtype C) (V.subgroupOf W)` is the `V`-invariants of the
   (unchanged) carrier of `C`, exactly as for `Rep.quotientToInvariants C V`.  We provide the
   identity-on-carriers linear equivalence `≃ₗ[ℤ]` bridging the `↥W`-layer object to
   the whole-`G`-layer object, compatible with the `Subtype.val` maps into `|C|`.

## Reuse

Pure transport: `Rep.quotientToInvariants` (Mathlib), `Rep.res`,
`Subgroup.subgroupOf`, `OpenSubgroup.isClosed`.  No new mathematics.
-/

@[expose] public section

open CategoryTheory Rep Representation ContinuousCohomology

namespace ClassFieldTheory

section CompactOpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- An **open subgroup of a compact topological group is compact**: it is closed
(`OpenSubgroup.isClosed`) inside the compact ambient, hence a compact space.  Stated
on the `Subgroup`-coercion carrier `↥(H : Subgroup G)` so it resolves the
`CompactSpace ↥↑W.toOpenSubgroup` instance goal that arises when the
`LayerUniversalNorms` API is instantiated at the ambient group
`↥(W : Subgroup G)` for `W : OpenNormalSubgroup G`. -/
-- blueprint.tex cf:tate-les-lc-surj (closed subgroup `↥W` is profinite)
instance OpenSubgroup.instCompactSpaceCoeSubgroup (H : OpenSubgroup G) :
    CompactSpace ↥(H : Subgroup G) :=
  isCompact_iff_compactSpace.mp H.isClosed.isCompact

end CompactOpenSubgroup

section ResWLayer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (C : Rep ℤ G) (W V : OpenNormalSubgroup G)

omit [IsTopologicalGroup G] in
/-- `V.subgroupOf W` is open in `↥W`: as a set it is the preimage of the open set
`V` under the continuous subgroup inclusion `↥W ↪ G`. -/
-- blueprint.tex cf:tate-les-lc-surj (open normal subgroups of `↥W` from `G`)
theorem isOpen_subgroupOf_coe :
    IsOpen ((V : Subgroup G).subgroupOf (W : Subgroup G) : Set ↥(W : Subgroup G)) := by
  have hset : ((V : Subgroup G).subgroupOf (W : Subgroup G) : Set ↥(W : Subgroup G)) =
      (W : Subgroup G).subtype ⁻¹' (V : Set G) := rfl
  rw [hset]
  exact V.toOpenSubgroup.isOpen.preimage continuous_subtypeVal

-- `hVW : V ≤ W` is kept for `port-source`'s signature (rule 5): the carrier `V.subgroupOf W`
-- does not need it, but consumers index the family by it.
set_option linter.unusedVariables false in
/-- The **`OpenNormalSubgroup` of `↥W` associated to a whole-`G` open normal
`V ≤ W`**, with carrier `V.subgroupOf W`.  Open by `isOpen_subgroupOf_coe`; normal in
`↥W` because `V ⊴ G` (and `V ≤ W`), inferred from `Subgroup.subgroupOf` normality. -/
-- blueprint.tex cf:tate-les-lc-surj (`OpenNormalSubgroup ↥W` from `V ⊴ G`, `V ≤ W`)
def resOpenNormalSubgroup (hVW : V ≤ W) : OpenNormalSubgroup ↥(W : Subgroup G) where
  toOpenSubgroup :=
    { toSubgroup := (V : Subgroup G).subgroupOf (W : Subgroup G)
      isOpen' := isOpen_subgroupOf_coe W V }
  isNormal' := inferInstance

-- A transparent wrapper: the `OpenNormalSubgroup` bundle of the known subgroup
-- `V.subgroupOf W` (openness and normality are proofs), so consumers may see through it at
-- `.implicit` transparency.  Tagged post hoc so the declaration header stays `port-source`'s.
attribute [implicit_reducible] resOpenNormalSubgroup

omit [IsTopologicalGroup G] in
@[simp]
theorem resOpenNormalSubgroup_toSubgroup (hVW : V ≤ W) :
    ((resOpenNormalSubgroup W V hVW : OpenNormalSubgroup ↥(W : Subgroup G)) : Subgroup _)
      = (V : Subgroup G).subgroupOf (W : Subgroup G) :=
  rfl

omit [IsTopologicalGroup G] in
/-- **Monotonicity of `resOpenNormalSubgroup` in `V`.**  If `V₁ ≤ V₂` (both `≤ W`)
then `V₁.subgroupOf W ≤ V₂.subgroupOf W`, i.e. the associated open-normal subgroups
of `↥W` are ordered accordingly. -/
-- blueprint.tex cf:tate-les-lc-surj (monotone family of `↥W`-layers)
theorem resOpenNormalSubgroup_mono {V₁ V₂ : OpenNormalSubgroup G}
    (h₁ : V₁ ≤ W) (h₂ : V₂ ≤ W) (h : V₁ ≤ V₂) :
    (resOpenNormalSubgroup W V₁ h₁ : OpenNormalSubgroup ↥(W : Subgroup G)) ≤
      resOpenNormalSubgroup W V₂ h₂ :=
  Subgroup.subgroupOf_mono (W : Subgroup G) h

/-- **`Rep.quotientToInvariants`-`res` carrier identification.**  For `V ≤ W`, the
underlying module of `Rep.quotientToInvariants (Rep.res W.subtype C) (V.subgroupOf W)` — the
`(V.subgroupOf W)`-invariants of the `↥W`-restricted carrier of `C` — is the *same* submodule
of `|C|` as the `V`-invariants underlying `Rep.quotientToInvariants C V`, since `Rep.res` does
not change the carrier and `V ≤ W` makes the two invariance conditions coincide.  The
identification is the identity on underlying vectors of `C`. -/
-- blueprint.tex cf:tate-les-lc-surj (`(res C)^{V.subgroupOf W} = C^V` on carriers)
noncomputable def resFixedRepLinearEquiv (hVW : V ≤ W) :
    (Rep.quotientToInvariants (Rep.res (W : Subgroup G).subtype C)
        ((V : Subgroup G).subgroupOf (W : Subgroup G))).V ≃ₗ[ℤ]
      (Rep.quotientToInvariants C (V : Subgroup G)).V where
  toFun x := ⟨x.val, fun v => by
    have hvW : (v : G) ∈ (W : Subgroup G) := hVW v.property
    exact x.property ⟨(⟨(v : G), hvW⟩ : ↥(W : Subgroup G)), by
      simp only [Subgroup.mem_subgroupOf]; exact v.property⟩⟩
  invFun y := ⟨y.val, fun g => by
    have hgV : ((g : ↥(W : Subgroup G)) : G) ∈ (V : Subgroup G) := by
      have := g.property; rwa [Subgroup.mem_subgroupOf] at this
    exact y.property ⟨((g : ↥(W : Subgroup G)) : G), hgV⟩⟩
  map_add' x y := Subtype.ext rfl
  map_smul' c x := Subtype.ext rfl
  left_inv x := Subtype.ext rfl
  right_inv y := Subtype.ext rfl

omit [IsTopologicalGroup G] in
/-- The forward carrier map of `resFixedRepLinearEquiv` is the identity on underlying
`C`-vectors (`Subtype.val`-compatibility into `|C|`). -/
@[simp]
theorem resFixedRepLinearEquiv_apply_val (hVW : V ≤ W)
    (x : (Rep.quotientToInvariants (Rep.res (W : Subgroup G).subtype C)
        ((V : Subgroup G).subgroupOf (W : Subgroup G))).V) :
    (resFixedRepLinearEquiv C W V hVW x).val = x.val :=
  rfl

omit [IsTopologicalGroup G] in
/-- `resFixedRepLinearEquiv x` is `x`'s underlying vector with the transported membership proof:
the form in which consumers rewrite it, so that no proof step has to unfold the equivalence
(only proof irrelevance is used downstream). -/
theorem resFixedRepLinearEquiv_eq_mk (hVW : V ≤ W)
    (x : (Rep.quotientToInvariants (Rep.res (W : Subgroup G).subtype C)
        ((V : Subgroup G).subgroupOf (W : Subgroup G))).V) :
    resFixedRepLinearEquiv C W V hVW x =
      ⟨x.val, resFixedRepLinearEquiv_apply_val C W V hVW x ▸
        (resFixedRepLinearEquiv C W V hVW x).property⟩ :=
  Subtype.ext (resFixedRepLinearEquiv_apply_val C W V hVW x)

omit [IsTopologicalGroup G] in
/-- The inverse carrier map of `resFixedRepLinearEquiv` is the identity on underlying
`C`-vectors (`Subtype.val`-compatibility into `|C|`). -/
@[simp]
theorem resFixedRepLinearEquiv_symm_apply_val (hVW : V ≤ W)
    (y : (Rep.quotientToInvariants C (V : Subgroup G)).V) :
    ((resFixedRepLinearEquiv C W V hVW).symm y).val = y.val :=
  rfl

end ResWLayer

section ResWNormTransition

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (C : Rep ℤ G) (W V U : OpenNormalSubgroup G)

-- `hVU : V ≤ U` is kept for `port-source`'s signature (rule 5): it records the tower, but the
-- isomorphism `QuotientGroup.congr` of the two deck groups does not use it.
set_option linter.unusedVariables false in
/-- **Deck-group identification.**  For whole-`G` open normal `V ≤ U ≤ W`, the finite
deck group of the `↑W`-layer `N_{↑U/↑V}` —
`(U.subgroupOf W) ⧸ ((V.subgroupOf W).subgroupOf (U.subgroupOf W))` — is isomorphic
to the whole-`G` deck group `U ⧸ (V.subgroupOf U)` of `N_{U/V}`.  Built from
`Subgroup.subgroupOfEquivOfLe` (`↑(U.subgroupOf W) ≅ ↑U` since `U ≤ W`) descended to
the quotients by `QuotientGroup.congr`. -/
-- blueprint.tex cf:universal-norms (`↑U/↑V ≅ U/V` for `V,U ⊴ G`, `V ≤ U ≤ W`)
noncomputable def resDeckEquiv (hVW : V ≤ W) (hUW : U ≤ W) (hVU : V ≤ U) :
    (resOpenNormalSubgroup W U hUW).toSubgroup ⧸
        ((resOpenNormalSubgroup W V hVW).toSubgroup.subgroupOf
          (resOpenNormalSubgroup W U hUW).toSubgroup)
      ≃* (U : Subgroup G) ⧸ ((V : Subgroup G).subgroupOf (U : Subgroup G)) :=
  QuotientGroup.congr _ _
    (Subgroup.subgroupOfEquivOfLe (show (U : Subgroup G) ≤ (W : Subgroup G) from hUW))
    (by
      -- `Subgroup.mem_subgroupOf` is `Iff.rfl`, so nested memberships are definitional;
      -- we only unfold `mem_map` and discharge the rest by `exact` up to defeq.
      ext y
      rw [Subgroup.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨(Subgroup.subgroupOfEquivOfLe
            (show (U : Subgroup G) ≤ (W : Subgroup G) from hUW)).symm y, hy,
          (Subgroup.subgroupOfEquivOfLe
            (show (U : Subgroup G) ≤ (W : Subgroup G) from hUW)).apply_symm_apply y⟩)

-- A transparent wrapper: `QuotientGroup.congr` of the known `Subgroup.subgroupOfEquivOfLe`
-- (the last argument is a proof).  Tagged post hoc so the header stays `port-source`'s.
attribute [implicit_reducible] resDeckEquiv

/-- **`layerNormTransition` res-compatibility (carrier commutativity).**  Under the
`Rep.quotientToInvariants`-res carrier identifications `resFixedRepLinearEquiv` at the `V`- and
`U`-layers, the finite `↑W`-layer norm transition `N_{↑U/↑V}(res C)` corresponds to
the whole-`G` norm transition `N_{U/V} C`.  Both are computed as the finite sum of
the residual action on the common invariants carrier inside `|C|`, and the deck
groups `↑U/↑V ≅ U/V` (`resDeckEquiv`) match the summands term by term. -/
-- blueprint.tex cf:universal-norms (`N_{↑U/↑V}(res C)` ≡ `N_{U/V} C` on carriers)
theorem resFixedRepLinearEquiv_layerNormTransition (hVW : V ≤ W) (hUW : U ≤ W)
    (hVU : V ≤ U)
    (a : (Rep.quotientToInvariants (Rep.res (W : Subgroup G).subtype C)
        ((V : Subgroup G).subgroupOf (W : Subgroup G))).V) :
    resFixedRepLinearEquiv C W U hUW
        (layerNormTransition (A := Rep.res (W : Subgroup G).subtype C)
          (resOpenNormalSubgroup_mono W hVW hUW hVU) a)
      = layerNormTransition (A := C) hVU (resFixedRepLinearEquiv C W V hVW a) := by
  apply Subtype.ext
  rw [resFixedRepLinearEquiv_apply_val, layerNormTransition_coe, layerNormTransition_coe,
    resFixedRepLinearEquiv_eq_mk]
  -- Expand both `Representation.norm`s to finite sums of residual actions, and push
  -- `Subtype.val` through the sum; then match summands along `resDeckEquiv`.
  simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply,
    AddSubmonoidClass.coe_finsetSum]
  refine Fintype.sum_equiv (resDeckEquiv W V U hVW hUW hVU).toEquiv _ _ ?_
  intro g
  induction g using QuotientGroup.induction_on with
  | _ gU =>
    -- `resDeckEquiv` sends `mk gU ↦ mk (subgroupOfEquivOfLe _ gU)`; both residual
    -- actions unfold (via `ofQuotient`) to `C.ρ ((gU : ↑W) : G)` on `a.1`.
    rfl

/-- **`layerNormTransition` res-compatibility (range identification).**  As `a`
ranges over the `↑W`-layer `C^{↑V}`, the `U`-layer transport
`resFixedRepLinearEquiv C W U hUW (N_{↑U/↑V}(res C) a)` of the finite `↑W`-layer norm
sweeps out exactly the whole-`G` finite norm image `N_{U/V} C^V = range (N_{U/V} C)`.
Equivalently, the image under the `U`-layer carrier identification
`resFixedRepLinearEquiv` of the finite `↑W`-layer norm range
`N_{↑U/↑V}(res C)^{↑V} = range (N_{↑U/↑V}(res C))` equals the whole-`G` finite norm
range `N_{U/V} C^V`.  Phrased with `Set.range` over `.V`-typed carriers (so both maps
run through the invariants carriers with a *single* fixed `ℤ`-module instance),
avoiding the `.V`-vs-`toIntModule`/CoeSort module diamond that a
`LinearMap.range`/`Submodule.map` phrasing would cross. -/
-- blueprint.tex cf:universal-norms / cf:tate-les-lc-surj (`N_{↑U/↑V}(res C)^{↑V} ≅ N_{U/V}C^V`)
theorem resFixedRepLinearEquiv_range_layerNormTransition
    (hVW : V ≤ W) (hUW : U ≤ W) (hVU : V ≤ U) :
    Set.range (fun a : (Rep.quotientToInvariants (Rep.res (W : Subgroup G).subtype C)
          ((V : Subgroup G).subgroupOf (W : Subgroup G))).V =>
        resFixedRepLinearEquiv C W U hUW
          (layerNormTransition (A := Rep.res (W : Subgroup G).subtype C)
            (resOpenNormalSubgroup_mono W hVW hUW hVU) a))
      = Set.range (fun b : (Rep.quotientToInvariants C (V : Subgroup G)).V =>
          layerNormTransition (A := C) hVU b) := by
  ext c
  simp only [Set.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨resFixedRepLinearEquiv C W V hVW a,
      (resFixedRepLinearEquiv_layerNormTransition C W V U hVW hUW hVU a).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨(resFixedRepLinearEquiv C W V hVW).symm b, ?_⟩
    rw [resFixedRepLinearEquiv_layerNormTransition C W V U hVW hUW hVU
        ((resFixedRepLinearEquiv C W V hVW).symm b),
      LinearEquiv.apply_symm_apply]

end ResWNormTransition

end ClassFieldTheory
