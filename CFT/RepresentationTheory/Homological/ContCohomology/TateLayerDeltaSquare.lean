/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerShortExact

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.ContCohomology.TateDeltaDeflationZeroOne

public import CFT.RepresentationTheory.Homological.ContCohomology.TateSeamH1ChangeOfGroup

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResDiagram

public import Mathlib.CategoryTheory.Whiskering

/-!
# The reusable finite-layer Tate deflate–boundary–inflate square

This module hosts the fully-proven engine of the finite-layer Tate
deflate–boundary–inflate square, relocated out of `TateSeamH1System.lean` so it
becomes importable *upstream* of `TateConnecting.lean` (the home of the
finite-layer `δ` res-naturality lemma). It provides, with no new mathematical
content (all declarations relocated verbatim):

* `tateInflationMapH1` — the finite-layer Tate `Ĥ¹` inflation map
  `Ĥ¹(G/U, A^U) ⟶ Ĥ¹(G/V, A^V)` (plus `tateInflationMapH1_refl/_comp`),
* `restrictedFiniteLayerTateH1System` — the layer Tate `Ĥ¹` inflation system,
* `tateInflationTransport_eq` — the degree-1 Tate-inflation transport identity,
* `doubleLayerShortExact` — double-layer short-exactness of `((S^V)^{U₀/V})`,
* `layerDeflationTateZero` — the degree-0 `Ĥ⁰`-source layer deflation
  `Ĥ⁰(G/V, A''^V) ⟶ Ĥ⁰(G/U₀, A''^{U₀})`,
* `layerδ_eq_deflation_comp` — the degree-0/1 Tate `δ` change-of-group square
  `δ_V = layerDeflationTateZero ≫ (δ_{U₀} ≫ tateInflationMapH1)`.

None of these reference any `TateConnecting` declaration, so this module does not
(directly or transitively) import `TateConnecting`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology

namespace ContinuousCohomology

section

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {A : Rep ℤ G}

/-- **The finite-layer Tate `Ĥ¹` inflation map** `Ĥ¹(G/U, A^U) ⟶ Ĥ¹(G/V, A^V)`
for `V ≤ U` (both normal, finite quotients), defined by transporting the ordinary
group cohomology inflation `inflationMap h 1 : H¹(G/U, A^U) ⟶ H¹(G/V, A^V)` across
the comparison isomorphism `tateCohomologyIsoGroupCohomology _ 1 : Ĥ¹ ≅ H¹`.

This is the covariant-on-`{V ≤ U₀}ᵒᵖ` transition map of the Tate `Ĥ¹` system,
mirroring `inflationMap` (`FiniteLayers.lean`) for ordinary cohomology. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: the Ĥ¹ middle term is H¹)
-- blueprint.tex foundations:tate-les (Ĥ¹ ≅ H¹, n = 1)
-- `@[implicit_reducible]`: a transparent wrapper — the iso relabel
-- `iso.hom ≫ inflationMap h 1 ≫ iso.inv` of the ordinary inflation map.
@[implicit_reducible]
noncomputable def tateInflationMapH1 {V U : Subgroup G} [V.Normal] [U.Normal]
    [Finite (G ⧸ U)] [Finite (G ⧸ V)] (h : V ≤ U) :
    tateCohomology (Rep.quotientToInvariants A U) (1 : ℤ) ⟶
      tateCohomology (Rep.quotientToInvariants A V) (1 : ℤ) :=
  (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A U) 1).hom
    ≫ inflationMap (A := A) h 1
    ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A V) 1).inv

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem tateInflationMapH1_refl {U : Subgroup G} [U.Normal] [Finite (G ⧸ U)] :
    tateInflationMapH1 (A := A) (le_refl U) = 𝟙 _ := by
  rw [tateInflationMapH1, inflationMap_refl, Category.id_comp, Iso.hom_inv_id]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem tateInflationMapH1_comp {W V U : Subgroup G} [W.Normal] [V.Normal] [U.Normal]
    [Finite (G ⧸ U)] [Finite (G ⧸ V)] [Finite (G ⧸ W)]
    (h₁ : V ≤ U) (h₂ : W ≤ V) :
    tateInflationMapH1 (A := A) h₁ ≫ tateInflationMapH1 (A := A) h₂
      = tateInflationMapH1 (A := A) (h₂.trans h₁) := by
  rw [tateInflationMapH1, tateInflationMapH1, tateInflationMapH1]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc _ (inflationMap (A := A) h₂ 1), ← inflationMap_comp h₁ h₂ 1]

variable (A) [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Finite quotients of a compact group by an open normal subgroup. -/
noncomputable instance quotOpenNormalFintype (U : OpenNormalSubgroup G) :
    Fintype (G ⧸ (U : Subgroup G)) :=
  Fintype.ofFinite _

-- Length (port-profinitecohomology-l29-1): the tactic body is ~50 lines.  Necessary?  Mostly
-- type ascriptions: `mid`, `hgmap` and `hk` restate long subgroup/third-iso terms.  `hk` exists
-- only because `rw [tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology]` cannot match
-- its `↑(n : ℕ)` degree against the literal `(1 : ℤ)` ("did not find an occurrence of the
-- pattern", tried here); a variant of that lemma stated at the ℤ-literal would delete it.
-- Extraction / construction?  `mid` is the layer instance of `inf_comp_layerInfResLeftIso_inv`;
-- no wrong construction.  Strategy?  Unfold both inflations, cancel the comparison isos, use the
-- ordinary-cohomology identity; not circular.
omit [TotallyDisconnectedSpace G] in
/-- **Degree-1 Tate-inflation transport identity across the third isomorphism**
`(G⧸V)/(U₀/V) ≅ G⧸U₀`.  The compatible-pair transport
`tateCohomologyIsoOfCompatiblePair e (infTransCoeffIso …) 1` (over
`e = (QuotientGroup.quotientQuotientEquivQuotient V U₀).symm`, `φ = infTransCoeffIso`) followed
by the layer
Tate inflation `tateInflationMapH1 (V ≤ U₀)` equals the general-finite-group Tate
inflation `tateInflationTateOne` of the `V`-layer coefficient `A^V` along its
normal subgroup `U₀/V = quotOfQuot V U₀` of `G ⧸ V`.

Both `tateInflationMapH1` and `tateInflationTateOne` are *defined* as ordinary
group-cohomology inflation conjugated by the comparison iso
`tateCohomologyIsoGroupCohomology _ 1` (`Ĥ¹ ≅ H¹`), so the identity reduces,
after the compatible-pair/comparison compatibility
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology`, to the ordinary
degree-1 inflation-transport identity
`groupCohomology.map e.toMonoidHom φ.hom 1 ≫ inflationMap (V ≤ U₀) 1
  = canonicalInf (A^V) (U₀/V) 1`,
which is `inf_comp_layerInfResLeftIso_inv` together with the agreement of the
two compatible-pair change-of-group maps (`groupCohomologyIsoOfCompatiblePair`,
resp. the Tate one) — both are `groupCohomology.map` along Noether's third
iso with the identity-on-underlying-vectors coefficient map, matched by
`map_hom_congr`. -/
-- blueprint.tex profinite-cohom:tate-les
-- blueprint.tex foundations:inf-res
theorem tateInflationTransport_eq (U₀ : OpenNormalSubgroup G)
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ)
    (hVU₀ : (V.unop.1 : Subgroup G) ≤ (U₀ : Subgroup G)) :
    (tateCohomologyIsoOfCompatiblePair
        (QuotientGroup.quotientQuotientEquivQuotient (V.unop.1 : Subgroup G)
            (U₀ : Subgroup G) hVU₀).symm
        (infTransCoeffIso A (V.unop.1 : Subgroup G) (U₀ : Subgroup G) hVU₀) 1).hom
      ≫ tateInflationMapH1 (A := A) hVU₀
      = tateInflationTateOne (Rep.quotientToInvariants A (V.unop.1 : Subgroup G))
          (quotOfQuot (V.unop.1 : Subgroup G) (U₀ : Subgroup G)) := by
  -- The ordinary (group-cohomology) degree-1 inflation-transport core.
  have mid :
      groupCohomology.map
          (QuotientGroup.quotientQuotientEquivQuotient (V.unop.1 : Subgroup G)
              (U₀ : Subgroup G) hVU₀).symm.toMonoidHom
          (infTransCoeffIso A (V.unop.1 : Subgroup G) (U₀ : Subgroup G) hVU₀).hom 1
        ≫ inflationMap (A := A) hVU₀ 1
      = canonicalInf (Rep.quotientToInvariants A (V.unop.1 : Subgroup G))
          (quotOfQuot (V.unop.1 : Subgroup G) (U₀ : Subgroup G)) 1 := by
    -- The per-layer left iso equals the compatible-pair change-of-group map.
    have hgmap :
        (layerInfResLeftIso (A := A) hVU₀ 1).hom
          = groupCohomology.map
              (QuotientGroup.quotientQuotientEquivQuotient (V.unop.1 : Subgroup G)
                  (U₀ : Subgroup G) hVU₀).symm.toMonoidHom
              (infTransCoeffIso A (V.unop.1 : Subgroup G) (U₀ : Subgroup G) hVU₀).hom 1 := by
      rw [layerInfResLeftIso, groupCohomologyIsoOfCompatiblePair_hom]
      refine groupCohomology.map_congr
        (show (layerQuotQuotEquiv hVU₀).symm.toMonoidHom
            = (QuotientGroup.quotientQuotientEquivQuotient (V.unop.1 : Subgroup G)
                (U₀ : Subgroup G) hVU₀).symm.toMonoidHom
          from rfl) ?_ 1
      rw [compatResSymmHom_hom_toLinearMap]
      rfl
    rw [← hgmap, ← inf_comp_layerInfResLeftIso_inv (A := A) hVU₀ 1,
      ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    -- `canonicalInf` and `TateCohomology.inf` are the same map on the layer `U₀/V`.
    -- Mathlib v4.36: the `rw` now closes the goal; the former terminal `rfl` is redundant.
    rw [canonicalInf, groupCohomology.infNatTrans_app]
  -- Assemble: unfold both Tate inflations, cancel the comparison isos via the
  -- compatible-pair/comparison compatibility, then use `mid`.  `hk` is `key`
  -- with the degree index displayed as the ℤ-literal `1` (defeq to `↑(1 : ℕ)`).
  have hk :
      (tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (V.unop.1 : Subgroup G)
                (U₀ : Subgroup G) hVU₀).symm
            (infTransCoeffIso A (V.unop.1 : Subgroup G) (U₀ : Subgroup G) hVU₀) (1 : ℤ)).hom
        ≫ (tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants A (U₀ : Subgroup G)) 1).hom
      = (tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (V.unop.1 : Subgroup G))
              (quotOfQuot (V.unop.1 : Subgroup G) (U₀ : Subgroup G))) 1).hom
        ≫ groupCohomology.map
            (QuotientGroup.quotientQuotientEquivQuotient (V.unop.1 : Subgroup G)
                (U₀ : Subgroup G) hVU₀).symm.toMonoidHom
            (infTransCoeffIso A (V.unop.1 : Subgroup G) (U₀ : Subgroup G) hVU₀).hom 1 :=
    tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
      (QuotientGroup.quotientQuotientEquivQuotient (V.unop.1 : Subgroup G)
          (U₀ : Subgroup G) hVU₀).symm
      (infTransCoeffIso A (V.unop.1 : Subgroup G) (U₀ : Subgroup G) hVU₀) 1
  rw [tateInflationMapH1, tateInflationTateOne, ← Category.assoc, hk]
  simp only [Category.assoc]
  rw [reassoc_of% mid]

end

section DoubleLayer

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-- **Double-layer short-exactness.** For a short exact sequence `S` of
`G`-modules with `U₀` fixing all three modules and `V ≤ U₀` open normal, the
double fixed-point sequence `((S^V)^{U₀/V})` over `(G ⧸ V) ⧸ (U₀/V)` is short
exact: below `U₀` the action is trivial, so it is isomorphic (identity on
underlying vectors, via `infTransCoeffLinearEquiv`) to the `U₀`-layer sequence
`S^{U₀}`, which is short exact by `layerShortExact` at `U₀`.  This is the
double-quotient SES consumed as `hT'` by the general finite-group
deflate–boundary–inflate square in `layerδ_eq_deflation_comp`. -/
-- blueprint.tex profinite-cohom:tate-les (fixed-point SES is short exact for `V ⊆ U₀`)
theorem doubleLayerShortExact (S : ShortComplex (Rep k G)) (hS : S.ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (V : OpenNormalSubgroup G) (hVU₀ : (V : Subgroup G) ≤ (U₀ : Subgroup G)) :
    (((S.map (Rep.quotientToInvariantsFunctor (k := k) (V : Subgroup G))).map
      (Rep.quotientToInvariantsFunctor (k := k)
        (quotOfQuot (V : Subgroup G) (U₀ : Subgroup G))))).ShortExact := by
    have hU := layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl
    have hUM := hU.map_of_exact (forget₂ (Rep k (G ⧸ (U₀ : Subgroup G))) (ModuleCat k))
    apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
      (forget₂ _ (ModuleCat k))
    refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
      (TateCohomology.infTransCoeffLinearEquiv S.X₁ (V : Subgroup G) (U₀ : Subgroup G)
        hVU₀).symm.toModuleIso
      (TateCohomology.infTransCoeffLinearEquiv S.X₂ (V : Subgroup G) (U₀ : Subgroup G)
        hVU₀).symm.toModuleIso
      (TateCohomology.infTransCoeffLinearEquiv S.X₃ (V : Subgroup G) (U₀ : Subgroup G)
        hVU₀).symm.toModuleIso ?_ ?_) hUM
    · apply ModuleCat.hom_ext; ext x; exact Subtype.ext (Subtype.ext rfl)
    · apply ModuleCat.hom_ext; ext x; exact Subtype.ext (Subtype.ext rfl)

end DoubleLayer

section Seam

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
  (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
  (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))

/-- **The explicit degree-`0` `Ĥ⁰`-source change-of-group deflation** `d` of the
untwisted `A''` layer, `d : Ĥ⁰(G/V, A''^V) ⟶ Ĥ⁰(G/U₀, A''^{U₀})`, for `V ≤ U₀`.

This is precisely the degree-`0` profinite Tate deflation transition
`tateProfiniteTransition S.X₃ hVU₀ 0` (`Tate.lean`), i.e. the modified degree-`0`
deflation `deflationTateZero` of the finite group `G/V` with normal subgroup
`U₀/V`, followed by the third-isomorphism transport onto `G/U₀`. It is the
`Ĥ⁰`-source leg of the degree-`0`/`1` change-of-group `δ`-square across
`G/V ↠ G/U₀`, the degree-`0` analogue of the `restrictedDeflationTransition`
used in the degree ≤ -1 case.

Given explicitly here (no existential wrapper) as leg 1 of discharging
`tateδ_tateInflationMapH1_range_eq_layerδ`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
@[implicit_reducible]
noncomputable def layerDeflationTateZero
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ)
    (hVU₀ : (V.unop.1 : Subgroup G) ≤ (U₀ : Subgroup G)) :
    (_root_.tateCohomologyFunctor (0 : ℤ)).obj
        (Rep.quotientToInvariants S.X₃ (V.unop.1 : Subgroup G)) ⟶
      (_root_.tateCohomologyFunctor (0 : ℤ)).obj
        (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G)) :=
  tateProfiniteTransition S.X₃ hVU₀ 0 (le_refl (0 : ℤ))

-- Length (port-profinitecohomology-l29-1): the tactic body was 69 lines, now ~45 (the restated
-- `hdefl`, `hinfl`, `hδnat` and `RHS_eq` were inlined into one `rw` chain).  Necessary?  What
-- remains is `hA'`, Sublemma A re-spelled with the `Rep.quotientToInvariants` objects and the
-- degree literal `1` so that `rw [← Category.assoc, hA']` finds its pattern.  Extraction?  A
-- degree-`0 → 1` form of `tateCohomologyIsoOfCompatiblePair_δ_naturality` would remove it.
-- Strategy?  Specialise the general finite-group square and transport along the third iso;
-- not circular.
omit [TotallyDisconnectedSpace G] in
-- `rw [← Category.assoc, hA']` must unify across the `Rep.quotientToInvariants …` ≡
-- `(T.map …).Xᵢ` coefficient seam of `TateCohomology.δ hT'` (BUMP.md A.1, translation 5).
set_option backward.isDefEq.respectTransparency.types false in
/-- **The degree-0/1 Tate `δ` change-of-group square as an EQUATION OF
MORPHISMS** (no `∃`, no image quotient). At each layer `V ≤ U₀`, the layer-`V`
Tate boundary `δ_V : Ĥ⁰(G/V, A''^V) ⟶ Ĥ¹(G/V, A'^V)` factors as the `Ĥ⁰`-source
deflation `d = layerDeflationTateZero` (`V → U₀`) followed by the fixed-layer
boundary `δ_{U₀}` and the degree-1 Tate inflation `tateInflationMapH1`
(`U₀ → V`):

  `δ_V = d ≫ (δ_{U₀} ≫ infl_{U₀→V})`.

Proof route: the genuine degree-0/1 core, proved directly (not via
`layerCogTauThree…`, which would be circular) as the specialisation of the
general finite-group deflate–boundary–inflate square
`tateδ_comp_deflationTateZero_inflation`
(`TateDeltaDeflationZeroOne.lean`, prerequisite
`profinite-cohom-tatedelta-deg01-square`, now landed) to the finite group
`G ⧸ V` with normal subgroup `P = U₀/V = quotOfQuot V U₀` and the `V`-layer SES
`T = layerShortExact … V`, together with the third-isomorphism transport
`(G⧸V)/(U₀/V) ≅ G⧸U₀` carried by `tateCohomologyIsoOfCompatiblePair` (the
transport packaged inside `layerDeflationTateZero = tateProfiniteTransition` and
`tateInflationMapH1`). Deferred to the strictly-smaller residual child. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, group-level glue)
-- blueprint.tex foundations:tate-les
theorem layerδ_eq_deflation_comp
    (V : ({V : OpenNormalSubgroup G // V ≤ U₀})ᵒᵖ)
    (hVU₀ : (V.unop.1 : Subgroup G) ≤ (U₀ : Subgroup G)) :
    TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.1 V.unop.2) 0
      = layerDeflationTateZero S U₀ V hVU₀
        ≫ (TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
            ≫ tateInflationMapH1 (A := S.X₁) hVU₀) := by
  -- The double-fixed layer sequence `(S^V)^{U₀/V}` over `(G ⧸ V) ⧸ (U₀/V)` is
  -- short exact: below `U₀` the action of `U₀` is trivial, so it is isomorphic
  -- (identity on underlying vectors, via `infTransCoeffLinearEquiv`) to the
  -- `U₀`-layer sequence `S^{U₀}`, short exact by `layerShortExact` at `U₀`.
  have hT' := doubleLayerShortExact S hS U₀ h₁ h₂ h₃ V.unop.1 hVU₀
  -- The general finite-group deflate–boundary–inflate `0 → 1` square specialised
  -- to the finite group `G ⧸ V` with normal subgroup `P = U₀/V`.
  -- blueprint.tex profinite-cohom:tate-les
  -- blueprint.tex foundations:tate-les
  have key := tateδ_comp_deflationTateZero_inflation
    (hT := layerShortExact S hS U₀ h₁ h₂ h₃ V.unop.1 V.unop.2)
    (P := quotOfQuot (V.unop.1 : Subgroup G) (U₀ : Subgroup G)) (hT' := hT')
  -- Sublemma A: the δ-leg naturality across the third-iso compatible pair, with the degree
  -- index normalised to `1` and the coefficient objects written in the `infTransCoeffIso`
  -- form of Sublemma B (`tateInflationTransport_eq`), so the syntactic rewrites line up.
  have hA' :
      (tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (V.unop.1 : Subgroup G)
                (U₀ : Subgroup G) hVU₀).symm
            (TateCohomology.infTransCoeffIso S.X₃ (V.unop.1 : Subgroup G) (U₀ : Subgroup G)
              hVU₀) 0).hom
          ≫ TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) 0
        = TateCohomology.δ hT' 0
          ≫ (tateCohomologyIsoOfCompatiblePair
              (QuotientGroup.quotientQuotientEquivQuotient (V.unop.1 : Subgroup G)
                  (U₀ : Subgroup G) hVU₀).symm
              (TateCohomology.infTransCoeffIso S.X₁ (V.unop.1 : Subgroup G) (U₀ : Subgroup G)
                hVU₀) 1).hom :=
    TateCohomology.tateCohomologyIsoOfCompatiblePair_δ_naturality
      (QuotientGroup.quotientQuotientEquivQuotient (V.unop.1 : Subgroup G)
          (U₀ : Subgroup G) hVU₀).symm
      (layerShortExact S hS U₀ h₁ h₂ h₃ U₀ le_rfl) hT'
      (TateCohomology.infTransCoeffIso S.X₁ (V.unop.1 : Subgroup G) (U₀ : Subgroup G) hVU₀)
      (TateCohomology.infTransCoeffIso S.X₂ (V.unop.1 : Subgroup G) (U₀ : Subgroup G) hVU₀)
      (TateCohomology.infTransCoeffIso S.X₃ (V.unop.1 : Subgroup G) (U₀ : Subgroup G) hVU₀)
      (infTransCoeffIso_hom_naturality S.X₁ S.X₂ S.f hVU₀)
      (infTransCoeffIso_hom_naturality S.X₂ S.X₃ S.g hVU₀) 0
  -- Rewrite the goal LHS by the general square, unfold `layerDeflationTateZero` into
  -- `deflationTateZero ≫ transport₀`, then match the two transport legs.
  rw [key, layerDeflationTateZero, tateProfiniteTransition_eq, deflation_apply_zero,
    Category.assoc]
  refine congrArg (deflationTateZero (Rep.quotientToInvariants S.X₃ (V.unop.1 : Subgroup G))
      (quotOfQuot (V.unop.1 : Subgroup G) (U₀ : Subgroup G)) ≫ ·) ?_
  rw [← Category.assoc, hA']
  exact ((Category.assoc _ _ _).trans
    (congrArg (TateCohomology.δ hT' 0 ≫ ·) (tateInflationTransport_eq S.X₁ U₀ V hVU₀))).symm

end Seam

end ContinuousCohomology
