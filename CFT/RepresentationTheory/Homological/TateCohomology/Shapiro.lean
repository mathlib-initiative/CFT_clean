/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import CFT.RepresentationTheory.Homological.TateCohomology.Induced

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.Corestriction

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroGlue

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroUnitBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroHomologyIsoOpCancel

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroHomologyIsoOpCancelUp

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardHomBarComparison


/-!
# Foundations: Shapiro's lemma

For a subgroup `H ⊆ G` and an `H`-module `A`, there is a canonical isomorphism
```
sh : Hⁿ(G, Ind^H_G(A)) ≅ Hⁿ(H, A)
```
natural in `A`, where `Ind^H_G(A) = Rep.coind H.subtype A` is the induced
(coinduced) module of `CFT/Foundations/Induced.lean`.
-- blueprint.tex foundations:shapiro (Prop. 1.13)

If `A` is the restriction `Res^G_H B` of a `G`-module `B`, then the unit
`i : B → Ind^H_G(Res^G_H B)` of the restriction/coinduction adjunction induces
restriction: `res^G_H = sh ∘ i_*`, and (for `H` open) the counit induces
corestriction: `cor^H_G ∘ sh = ν_*`.

## Scope of this module

* `TateCohomology.sh` — the ordinary Shapiro isomorphism, a thin wrapper over
  Mathlib's `groupCohomology.coindIso`. Fully proved here.
* `TateCohomology.res_eq_sh_comp` — the restriction correspondence
  `res^G_H = sh ∘ i_*`. Stated here; proofs deferred to `foundations-11-1-1`
  (naturality) and `foundations-11-1-2` (res correspondence).

The **corestriction correspondence** `cor^H_G ∘ sh = ν_*` cannot be *stated*
faithfully until the ordinary corestriction `cor^H_G` (blueprint
`foundations:cor`) exists as a Lean declaration; that operator is being built in
`foundations-8-3`. The **Tate variant** (`Ĥⁿ`, all `n ∈ ℤ`, and the Tate
`res`/`cor` correspondences) likewise needs the Tate `res`/`cor` of
`foundations:tate-cor-res` (built in `foundations-10-1` / `foundations-10-2`).
Both are therefore developed in follow-up children (`foundations-11-2`,
`foundations-11-3`) that `depends_on` those prerequisites, rather than committing
a weak stand-in here.

## Reuse

Per `skeleton.md` the node `foundations:shapiro` is `reuse:
groupCohomology.coindIso` (`.../GroupCohomology/Shapiro.lean`). Mathlib's
`groupCohomology.coindIso A n : Hⁿ(G, coind S.subtype A) ≅ Hⁿ(S, A)` is exactly
the blueprint isomorphism for the induced module `indH H A = coind H.subtype A`;
the `res`/`cor` correspondences are an added construction over it.
-/

@[expose] public section

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (the idiom of `CFT/ProfiniteCohomology/TateShapiroNegDeltaRHS.lean`).
noncomputable local instance instFintypeOfFiniteLocal_RepresentationTheory_Homological_TateCohomology_Shapiro (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

open CategoryTheory Rep

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- **Shapiro's lemma** (ordinary cohomology). For a subgroup `H ⊆ G` and an
`H`-module `A`, the canonical isomorphism
`sh : Hⁿ(G, Ind^H_G(A)) ≅ Hⁿ(H, A)`, natural in `A`.

Thin wrapper over `groupCohomology.coindIso`, using `indH H A = coind H.subtype A`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13)
noncomputable def sh (H : Subgroup G) (A : Rep k H) (n : ℕ) :
    groupCohomology (indH H A) n ≅ groupCohomology A n :=
  groupCohomology.coindIso A n

-- `linYonedaMap` (coefficient-functoriality of `linearYonedaObj`) and `shRes`
-- (restricted bar resolution) live in `CFT/Foundations/ShapiroGlue.lean`, which
-- this file imports.


/-- Unfolding of `sh` in terms of its two constituents: the homology of `shPhi`
followed by the inverse of `groupCohomologyIso` for the restricted bar
resolution. Definitional repackaging of `groupCohomology.coindIso`. -/
theorem sh_hom (H : Subgroup G) (A : Rep k H) (n : ℕ) :
    (sh H A n).hom =
      HomologicalComplex.homologyMap (shPhi H A) n ≫
        (groupCohomologyIso A n (shRes H)).inv :=
  rfl

/-- Naturality of `Representation.freeLift` in the target representation: postcomposing a
family `x : α → M` by an intertwining map `ψ : M ⟶ N` corresponds to postcomposing the
induced `freeLift` map by `ψ`. Used to move the coinduced coefficient map through the
bar-resolution `freeLift` inside Shapiro's `Φ`. -/
lemma freeLift_hom_comp {α : Type u} {M N : Rep k G} (ψ : M ⟶ N) (x : α → M) :
    ψ.hom.toLinearMap ∘ₗ (Representation.freeLift M.ρ x).toLinearMap =
      (Representation.freeLift N.ρ (fun j => ψ.hom (x j))).toLinearMap := by
  apply LinearMap.ext
  intro c
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, LinearMap.comp_apply] at hu hv ⊢; rw [hu, hv]
  | single a b =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp only [Finsupp.single_zero, map_zero]
    | add u v hu hv =>
      simp only [Finsupp.single_add, map_add, LinearMap.comp_apply] at hu hv ⊢; rw [hu, hv]
    | single g r =>
      simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
        Representation.freeLift_single_single, map_smul, ← hom_comm_apply]

/-- Naturality of the `Res ⊣ Coind` hom-equivalence (inverse direction) in the coefficient
`H`-module: precomposing by the coinduced map corresponds to postcomposing by `f`. This is the
adjunction naturality specialised to `resCoindHomEquiv`, proved directly via
`resCoindHomEquiv_symm_apply` and the pointwise description of `coindMap`. -/
lemma resCoindHomEquiv_symm_naturality {H : Subgroup G} {P : Rep k G} {A B : Rep k H}
    (y : P ⟶ (coindFunctor k H.subtype).obj A) (f : A ⟶ B) :
    (Rep.resCoindHomEquiv H.subtype P B).symm (y ≫ (coindFunctor k H.subtype).map f)
      = (Rep.resCoindHomEquiv H.subtype P A).symm y ≫ f := by
  have h := (resCoindAdjunction k H.subtype).homEquiv_naturality_right_symm
    (X := P) (Y := A) (Y' := B) y f
  exact h

/-- Naturality of the free-representation lift in the coefficient: postcomposing the generating
family by `ψ` corresponds to postcomposing the lifted morphism by `ψ`. Rephrasing of
`freeLift_hom_comp` at the level of `Rep` morphisms. -/
lemma freeLiftLEquiv_symm_naturality {α : Type u} {M N : Rep k G} (ψ : M ⟶ N) (x : α → M) :
    (Rep.freeLiftLEquiv k G α N).symm (fun j => ψ.hom (x j))
      = (Rep.freeLiftLEquiv k G α M).symm x ≫ ψ := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  exact (freeLift_hom_comp ψ x).symm

-- Unfolding `shPhi` exposes Mathlib's `linearYonedaObjResProjectiveResolutionIso`, whose
-- components are typed at `(barResolution k G).complex.X i ⟶ coind A` while the iso is stated
-- at `(((resFunctor _).mapProjectiveResolution _).complex.linearYonedaObj k B).X i`; the five
-- Mathlib definitions bridging the two spellings are opened here, scoped to this theorem,
-- instead of switching off `backward.isDefEq.respectTransparency` (each one measured
-- load-bearing).
attribute [local implicit_reducible] Rep.barResolution
  CategoryTheory.Functor.mapProjectiveResolution ChainComplex.linearYonedaObj
  CategoryTheory.linearYoneda in
/-- **Constituent (Φ) naturality.** The cochain-level Shapiro isomorphism `shPhi`
is natural in the coefficient `H`-module `A`: precomposition by
`cochainsMap (id) (Coind f)` corresponds, across `shPhi`, to postcomposition by
`f` on `Hom(Res(H)(bar), -)`. Combines naturality of `inhomogeneousCochainsIso`
and of `linearYonedaObjResProjectiveResolutionIso` (the `Res ⊣ Coind` hom-adjunction).
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Φ naturality -/
theorem shPhi_naturality (H : Subgroup G) {A B : Rep k H} (f : A ⟶ B) :
    groupCohomology.cochainsMap (MonoidHom.id G) ((coindFunctor k H.subtype).map f) ≫
        shPhi H B =
      shPhi H A ≫ linYonedaMap (shRes H).complex f := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [shPhi, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.comp_f,
    groupCohomology.linearYonedaObjResProjectiveResolutionIso,
    groupCohomology.inhomogeneousCochainsIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f,
    HomologicalComplex.Hom.isoOfComponents_inv_f,
    linYonedaMap, ModuleCat.hom_comp, LinearMap.comp_apply,
    groupCohomology.cochainsMap_id_f_hom_eq_compLeft,
    LinearEquiv.toModuleIso_inv]
  rw [ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  -- Both sides are now `Rep.Hom`s (elements of the linear-Yoneda hom-modules). Restate in
  -- clean categorical form and discharge by the two constituent naturalities.
  change (Rep.resCoindHomEquiv H.subtype (free k G (Fin i → G)) B).symm
        ((Rep.freeLiftLEquiv k G (Fin i → G) ((coindFunctor k H.subtype).obj B)).symm
          (fun j => ((coindFunctor k H.subtype).map f).hom (x j)))
      = (Rep.resCoindHomEquiv H.subtype (free k G (Fin i → G)) A).symm
          ((Rep.freeLiftLEquiv k G (Fin i → G) ((coindFunctor k H.subtype).obj A)).symm x) ≫ f
  rw [freeLiftLEquiv_symm_naturality]
  exact resCoindHomEquiv_symm_naturality _ f

/-- **Sub-square (isoExt naturality).** `ProjectiveResolution.isoExt` computing
`Extⁿ(k, -)` from the fixed projective resolution `shRes H` is natural in the
coefficient object: the postcomposition map `linYonedaMap` on
`Hom(Res(H)(bar), -)` corresponds, across the inverse isomorphisms, to the
action of the `Ext`-bifunctor in its second variable
`((Ext k (Rep k H) n).obj (op (trivial k H k))).map f`.
This is `projRes_isoExt_inv_naturality` (`ShapiroGlue.lean`) at `P := shRes H`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Ext-comparison naturality (isoExt square) -/
theorem isoExt_inv_naturality (H : Subgroup G) {A B : Rep k H} (f : A ⟶ B) (n : ℕ) :
    HomologicalComplex.homologyMap (linYonedaMap (shRes H).complex f) n ≫
        ((shRes H).isoExt n B).inv =
      ((shRes H).isoExt n A).inv ≫
        ((Ext k (Rep k H) n).obj (Opposite.op (Rep.trivial k H k))).map f :=
  projRes_isoExt_inv_naturality (shRes H) f n


/-- **Sub-square (groupCohomologyIsoExt naturality).** The comparison
`groupCohomologyIsoExt : Hⁿ(H, -) ≅ Extⁿ(k, -)` is natural in the coefficient
module: the `Ext`-bifunctor action in its second variable corresponds, across
the inverse isomorphisms, to the coefficient-functorial map `cochainsMap (id) f`
on `Hⁿ(H, -)`. Reduces to naturality of `inhomogeneousCochainsIso` and of
`barResolution.extIso` (`Ext` functoriality in the 2nd variable).
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Ext-comparison naturality (isoExt-Ext square) -/
theorem groupCohomologyIsoExt_inv_naturality (H : Subgroup G) {A B : Rep k H}
    (f : A ⟶ B) (n : ℕ) :
    ((Ext k (Rep k H) n).obj (Opposite.op (Rep.trivial k H k))).map f ≫
        (groupCohomologyIsoExt B n).inv =
      (groupCohomologyIsoExt A n).inv ≫
        HomologicalComplex.homologyMap (groupCohomology.cochainsMap (MonoidHom.id _) f) n :=
  groupCohomologyIsoExt_inv_naturality' f n

section δSquares

-- The two δ-squares below compose maps whose (co)domains agree only up to unfolding
-- `groupCohomology` and `groupCohomology.cochainsFunctor` (the type of `groupCohomology.δ`
-- against the homology of `Y.map (cochainsFunctor k H)`), `shResLinYonedaFunctor` and
-- `resLinYonedaFunctor` (`(Y.map F).Xᵢ` against `P.complex.linearYonedaObj k Y.Xᵢ`) and
-- `Rep.barResolution` (its `complex` against `barComplex`); these five seams are opened
-- locally instead of switching off `backward.isDefEq.respectTransparency`.
-- (`resLinYonedaFunctor` and `shResLinYonedaFunctor` are now globally `implicit_reducible`
-- at their definitions in `CFT/Foundations/ShapiroGlue.lean`, so only the three Mathlib
-- definitions are opened here.)
-- `groupCohomology` is `@[implicit_reducible]` upstream (Mathlib v4.36); seal retired here.
attribute [local implicit_reducible] groupCohomology.cochainsFunctor
  Rep.barResolution

/-- **δ-compatibility of `groupCohomologyIso` for the restricted bar resolution.**
The comparison isomorphism `groupCohomologyIso A n (shRes H)` (identifying
`Hⁿ(H, -)` with the homology of `Hom(Res(H)(bar), -)`) intertwines the group-
cohomology connecting map `groupCohomology.δ hY` with the
connecting map `δ^RC` of the restricted-resolution `linearYonedaObj` short exact
sequence `shRes_linearYonedaObj_map_shortExact H hY` (`foundations-11-2-3-2-3-1-1`).

Proof: both connecting maps are compared with the connecting map `δ^bar` of the
bar-resolution `linearYonedaObj` short exact sequence
(`resLinYonedaFunctor_map_shortExact`), by `HomologicalComplex.HomologySequence.δ_naturality`
for two morphisms of short exact sequences of complexes:
(a) `cochainsToBarLinYonedaNatTrans` (the natural isomorphism `inhomogeneousCochainsIso`),
    whose homology is `(groupCohomologyIso · · (barResolution k H)).hom`
    (`groupCohomologyIso_barResolution_hom`); and
(b) `shResToBarLinYonedaNatTrans` (precomposition with `barChangeOfGroupChainMap H`), which
    relates the two resolutions by `groupCohomologyIso_inv_eq_barResolution`.
No `Ext` object occurs, so this square is proved before its `Ext`-level companion
`groupCohomologyIsoExt_inv_extδ`, which is derived from it.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Ext-comparison δ-compatibility -/
theorem groupCohomologyIso_inv_extδ (H : Subgroup G) {Y : ShortComplex (Rep k ↥H)}
    (hY : Y.ShortExact) (n : ℕ) :
    (groupCohomologyIso Y.X₃ n (shRes H)).inv ≫ groupCohomology.δ hY n (n + 1) rfl =
      (shRes_linearYonedaObj_map_shortExact H hY).δ n (n + 1) rfl ≫
        (groupCohomologyIso Y.X₁ (n + 1) (shRes H)).inv := by
  unfold groupCohomology.δ
  -- (b) the restricted-bar square and (a) the cochains square, over the bar `δ^bar`.
  have δnat := HomologicalComplex.HomologySequence.δ_naturality
    (Y.mapNatTrans (shResToBarLinYonedaNatTrans H))
    (shRes_linearYonedaObj_map_shortExact H hY)
    (resLinYonedaFunctor_map_shortExact (Rep.barResolution k ↥H) hY) n (n + 1)
    (ComplexShape.up_mk n (n + 1) rfl)
  have sqa := HomologicalComplex.HomologySequence.δ_naturality
    (Y.mapNatTrans (cochainsToBarLinYonedaNatTrans (↥H)))
    (groupCohomology.map_cochainsFunctor_shortExact hY)
    (resLinYonedaFunctor_map_shortExact (Rep.barResolution k ↥H) hY) n (n + 1)
    (ComplexShape.up_mk n (n + 1) rfl)
  simp only [ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₃] at δnat sqa
  dsimp only [shResToBarLinYonedaNatTrans] at δnat
  dsimp only [cochainsToBarLinYonedaNatTrans] at sqa
  rw [← groupCohomologyIso_barResolution_hom, ← groupCohomologyIso_barResolution_hom] at sqa
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at sqa
  -- `sqa : (groupCohomologyIso Y.X₃ n bar).inv ≫ δ = δ^bar ≫ (groupCohomologyIso Y.X₁ _ bar).inv`
  rw [groupCohomologyIso_inv_eq_barResolution Y.X₃ (shRes H)
      (barChangeOfGroupChainMap H) (barChangeOfGroupChainMap_lifts_id H) n,
    groupCohomologyIso_inv_eq_barResolution Y.X₁ (shRes H)
      (barChangeOfGroupChainMap H) (barChangeOfGroupChainMap_lifts_id H) (n + 1),
    Category.assoc, sqa, reassoc_of% δnat]

/-- **Sub-square (groupCohomologyIsoExt δ-compatibility).** The comparison
`groupCohomologyIsoExt : Hⁿ(H, -) ≅ Extⁿ(k, -)` intertwines the group-cohomology
connecting map `groupCohomology.δ hY` (the connecting map of the
inhomogeneous-cochains long exact sequence, itself the homology `δ` of the
cochains short exact sequence) with the covariant `Ext`-level connecting map
`extδ H hY` of `foundations-11-2-3-2-3-2-4`:
```
(groupCohomologyIsoExt Y.X₃ n).inv ≫ groupCohomology.δ hY n (n+1) rfl =
  extδ H hY n ≫ (groupCohomologyIsoExt Y.X₁ (n+1)).inv.
```
This is the connecting-map analogue of `groupCohomologyIsoExt_inv_naturality`:
the coefficient-functoriality square with `Ext.map f` / `cochainsMap (id) f`
replaced by the two connecting maps.

Proof (child `foundations-11-2-3-2-3-2-1-1`): since
`groupCohomologyIso = groupCohomologyIsoExt ≪≫ (shRes H).isoExt`, the square
`groupCohomologyIso_inv_extδ` reads
`isoExt.inv ≫ gcIsoExt.inv ≫ δ = δ^RC ≫ isoExt.inv ≫ gcIsoExt.inv`;
`isoExt_inv_extδ` (resolution-independence of the connecting map) turns its right-hand side
into `isoExt.inv ≫ extδ ≫ gcIsoExt.inv`, and the common `isoExt.inv` cancels.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Ext-comparison δ-compatibility
-- (isoExt-Ext square) -/
theorem groupCohomologyIsoExt_inv_extδ (H : Subgroup G) {Y : ShortComplex (Rep k ↥H)}
    (hY : Y.ShortExact) (n : ℕ) :
    (groupCohomologyIsoExt Y.X₃ n).inv ≫ groupCohomology.δ hY n (n + 1) rfl =
      extδ H hY n ≫ (groupCohomologyIsoExt Y.X₁ (n + 1)).inv := by
  have h := groupCohomologyIso_inv_extδ H hY n
  simp only [groupCohomologyIso, Iso.trans_inv, Category.assoc] at h
  rw [← isoExt_inv_extδ_assoc H hY n, Iso.cancel_iso_inv_left] at h
  exact h

end δSquares

/-- **Constituent (groupCohomologyIso) naturality.** `groupCohomologyIso` for the
restricted bar resolution is natural in the coefficient `H`-module `A`: the
postcomposition map `linYonedaMap` on `Hom(Res(H)(bar), -)` corresponds, across
the inverse isomorphisms, to the coefficient-functorial map `cochainsMap (id) f`
on `Hⁿ(H, -)`. This is `groupCohomologyIso_inv_naturality_general` (`ShapiroGlue.lean`,
assembled there from the two constituent squares via
`groupCohomologyIso = groupCohomologyIsoExt ≪≫ isoExt`) at `P := shRes H`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Ext-comparison naturality -/
theorem groupCohomologyIso_inv_naturality (H : Subgroup G) {A B : Rep k H}
    (f : A ⟶ B) (n : ℕ) :
    HomologicalComplex.homologyMap (linYonedaMap (shRes H).complex f) n ≫
        (groupCohomologyIso B n (shRes H)).inv =
      (groupCohomologyIso A n (shRes H)).inv ≫
        HomologicalComplex.homologyMap (groupCohomology.cochainsMap (MonoidHom.id _) f) n :=
  groupCohomologyIso_inv_naturality_general (shRes H) f n

/-- Naturality of Shapiro's lemma in the coefficient module `A`: for a morphism
`f : A ⟶ B` of `H`-modules, `sh` intertwines the coinduced map on
`Hⁿ(G, Ind^H_G(-))` with the direct map on `Hⁿ(H, -)`.

Assembled from the two constituent naturality squares `shPhi_naturality` and
`groupCohomologyIso_inv_naturality` via functoriality of `homologyMap`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — naturality
theorem sh_naturality (H : Subgroup G) {A B : Rep k H} (f : A ⟶ B) (n : ℕ) :
    (groupCohomology.functor k G n).map ((coindFunctor k H.subtype).map f) ≫
        (sh H B n).hom =
      (sh H A n).hom ≫ (groupCohomology.functor k H n).map f := by
  have e1 := shPhi_naturality H f
  have e2 := groupCohomologyIso_inv_naturality H f n
  have key : HomologicalComplex.homologyMap
        (groupCohomology.cochainsMap (MonoidHom.id G) ((coindFunctor k H.subtype).map f)) n ≫
        HomologicalComplex.homologyMap (shPhi H B) n =
      HomologicalComplex.homologyMap (shPhi H A) n ≫
        HomologicalComplex.homologyMap (linYonedaMap (shRes H).complex f) n := by
    rw [← HomologicalComplex.homologyMap_comp, e1, HomologicalComplex.homologyMap_comp]
  -- Assemble the two squares, working entirely with `homologyMap` terms so that
  -- the associativity rewrites do not trip over the `functor.obj`/`homology`
  -- definitional gap in the ambient goal.
  have goal2 :
      HomologicalComplex.homologyMap
          (groupCohomology.cochainsMap (MonoidHom.id G) ((coindFunctor k H.subtype).map f)) n ≫
        HomologicalComplex.homologyMap (shPhi H B) n ≫ (groupCohomologyIso B n (shRes H)).inv =
      HomologicalComplex.homologyMap (shPhi H A) n ≫ (groupCohomologyIso A n (shRes H)).inv ≫
        HomologicalComplex.homologyMap (groupCohomology.cochainsMap (MonoidHom.id _) f) n := by
    rw [← Category.assoc, key, Category.assoc]
    exact congrArg (fun t => HomologicalComplex.homologyMap (shPhi H A) n ≫ t) e2
  rw [sh_hom, sh_hom]
  exact goal2

/-- **Restriction under Shapiro** (`foundations:shapiro`). If `A = Res^G_H B` is
the restriction of a `G`-module `B`, the unit
`i : B → Ind^H_G(Res^G_H B) = coind H.subtype (Res^G_H B)` of the
restriction/coinduction adjunction (`Rep.resCoindAdjunction`) induces restriction:
`res^G_H = sh ∘ i_*`.

Here `i_* = (groupCohomology.functor k G n).map i` is the coefficient-functorial
map on `Hⁿ(G, -)`, and `res B H n` is the restriction of
`CFT/Foundations/ChangeOfGroup.lean`.  Since `sh` is a thin wrapper over
`groupCohomology.coindIso`, this is `coindIso_unit_realizes_res`
(`CFT/Foundations/ShapiroUnitBridge.lean`) read backwards. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — res correspondence
theorem res_eq_sh_comp (B : Rep k G) (H : Subgroup G) (n : ℕ) :
    res B H n =
      (groupCohomology.functor k G n).map
          ((resCoindAdjunction k H.subtype).unit.app B) ≫
        (sh H (Rep.res H.subtype B) n).hom :=
  (coindIso_unit_realizes_res B H n).symm

/-! ## Tate-Shapiro isomorphism (finite `G`, all `n ∈ ℤ`)

The finite-`G` variant of `foundations:shapiro` (Prop. 1.13): for finite `G`, a
subgroup `H ⊆ G` (with `↥H` finite) and an `H`-module `B`, the Tate cohomology
`Ĥⁿ(G, Ind^H_G B)` is isomorphic to `Ĥⁿ(H, B)` in **every** degree `n ∈ ℤ`,
naturally in `B`.

Here `Ind^H_G B = indH H B = Rep.coind H.subtype B` and
`Ĥ = tateCohomology`.  The isomorphism is the
resolution-independence / Tate-Shapiro bridge `tateCohomologyCoindIso` built in
`CFT/Foundations/TateChangeOfGroup.lean` (`foundations-10-1-3`): recall
`restrictedTateComplex A H = tateComplex (coind H.subtype (Res A))` and that the
restricted standard resolution `Res^G_H X_•(G)` is a complete `ℤ[H]`-resolution
(`foundations:restr-complete`), so its `Hom_H`-cohomology computes `Ĥ•(H, B)`.
We *consume* that bridge rather than re-deriving a local stand-in. -/

section TateShapiro

variable [Finite G]

/-- **Tate-Shapiro isomorphism** (`foundations:shapiro`, Prop. 1.13, finite-`G`
Tate variant).  For finite `G`, a subgroup `H ⊆ G` (with `↥H` finite) and an
`H`-module `B`, the canonical isomorphism
`tateSh : Ĥⁿ(G, Ind^H_G B) ≅ Ĥⁿ(H, B)` for **all** `n ∈ ℤ`, natural in `B`
(see `tateSh_naturality`).

Defined as the resolution-independence / Tate-Shapiro bridge
`tateCohomologyCoindIso` (`foundations-10-1-3`), which realises the canonical
induction/coinduction adjunction iso
`Hom_G(X_n, Ind^H_G B) ≅ Hom_H(Res^G_H X_n, B)` assembled to a complex
isomorphism and passed to Tate cohomology.  Since `indH H B = coind H.subtype B`
and `tateCohomology = _root_.tateCohomology` definitionally, this is a thin
wrapper, not a new construction. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — finite-G Tate variant, all n ∈ ℤ
noncomputable def tateSh (H : Subgroup G) [Finite ↥H] (B : Rep k H) (n : ℤ) :
    tateCohomology (indH H B) n ≅ tateCohomology B n :=
  tateCohomologyCoindIso B n

-- `tateSh` is a transparent wrapper (its body is literally `tateCohomologyCoindIso B n`), so the
-- tag removes the seams its consumers would otherwise carry (PORT_STANDARD §2/§5; task
-- port-profinitecohomology-l01-7-1); written as an `attribute` line rather than
-- `@[implicit_reducible]` on the `def` so that the signature text compared by
-- `scripts/port_gate_check.py sigdiff` is untouched.
attribute [implicit_reducible] tateSh

/-- **Naturality of the Tate-Shapiro isomorphism** in the coefficient `H`-module
`B` (`foundations:shapiro`, Prop. 1.13).  For a morphism `f : B ⟶ C` of
`H`-modules, `tateSh` intertwines the coinduced map on `Ĥⁿ(G, Ind^H_G(-))` with
the direct map on `Ĥⁿ(H, -)`.

A direct consequence of `tateCohomologyCoindIso_naturality`
(`CFT/Foundations/TateChangeOfGroup.lean`), since `tateSh = tateCohomologyCoindIso`
and `indH H (-) = (coindFunctor k H.subtype).obj (-)` definitionally. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — naturality of the Tate variant
theorem tateSh_naturality (H : Subgroup G) [Finite ↥H] {B C : Rep k H} (f : B ⟶ C)
    (n : ℤ) :
    (tateCohomologyFunctor n).map ((coindFunctor k H.subtype).map f) ≫
        (tateSh H C n).hom =
      (tateSh H B n).hom ≫ (tateCohomologyFunctor n).map f :=
  tateCohomologyCoindIso_naturality f n

/-- **Tate restriction correspondence** (`foundations:shapiro`, Prop. 1.13,
finite-`G` Tate variant, full Tate range).  For `A = Res^G_H B` the restriction
of a `G`-module `B`, the Tate restriction `res^G_H = tateRes` of
`foundations:tate-cor-res` (`TateCohomology.tateRes`, `foundations-10-2`)
factors through the Tate-Shapiro isomorphism: for **all** `n ∈ ℤ` (including the
seam degrees `Ĥ⁰`, `Ĥ⁻¹`),
`tateRes B H n = i_* ≫ (tateSh H (Res^G_H B) n).hom`, where
`i_* = (tateCohomologyFunctor n).map η_B` is the coefficient-functorial map on
`Ĥⁿ(G, -)` induced by the unit `η_B : B → Ind^H_G(Res^G_H B)` of the
`Res ⊣ Coind` adjunction (`Rep.resCoindAdjunction`).

The blueprint notes this `res` identification is immediate on cochains, and it
is here too: by construction
`tateRes B H n = homologyMap (restrictedRes B H) n ≫
(restrictedTateComplexHomologyIso B H n).hom`, where
`restrictedRes B H = tateComplex.map η_B` (so its homology map is exactly `i_*`
since `tateCohomologyFunctor n = tateComplexFunctor ⋙ homologyFunctor n`), and
`restrictedTateComplexHomologyIso B H n = tateCohomologyCoindIso (Res^G_H B) n =
tateSh H (Res^G_H B) n`.  Hence the identity holds by `rfl`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Tate res correspondence, all n ∈ ℤ
theorem tateRes_eq_tateSh_comp (B : Rep k G) (H : Subgroup G) [Finite ↥H] (n : ℤ) :
    tateRes B H n =
      (tateCohomologyFunctor n).map ((resCoindAdjunction k H.subtype).unit.app B) ≫
        (tateSh H (Rep.res H.subtype B) n).hom :=
  rfl

/-- Cancellation of a `mapIso (tateComplexStandardHomIso B)` inverse against a
hom built with a *possibly different* `DecidableEq ↥H` instance.  In the
reduction of `tateSh_hom_comp_iso` the `.inv` factor (from the unfolded `tateSh`)
and the `.hom` factor (produced by the `homologyIsoPos` crux) carry `DecidableEq
↥H` instances that are only propositionally equal, so plain `Iso.inv_hom_id`
cannot fire; this helper unifies them by `Subsingleton.elim` first. -/
private lemma homologyMapIso_tateComplexStandardHomIso_inv_hom_id
    (H : Subgroup G) [Finite ↥H] (B : Rep k ↥H) (n : ℤ)
    (inst inst' : DecidableEq ↥H) :
    ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) n).mapIso
        (@tateComplexStandardHomIso k _ ↥H _ _ inst B)).inv ≫
      ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) n).mapIso
        (@tateComplexStandardHomIso k _ ↥H _ _ inst' B)).hom = 𝟙 _ := by
  rw [Subsingleton.elim inst inst']
  exact Iso.inv_hom_id _

/-- `homologyMap`-form of `homologyMapIso_tateComplexStandardHomIso_inv_hom_id`.
After the CRUX2-core step-1 rewrite `HomologicalComplex.homologyMapIso_inv`, both
the `.inv` (from the unfolded `tateSh`) and `.hom` (from the `homologyIsoPos`
crux) factors appear as bare `HomologicalComplex.homologyMap` of
`tateComplexStandardHomIso`, but carrying only-propositionally-equal
`DecidableEq ↥H` instances; this lemma unifies them by `Subsingleton.elim` and
cancels, so the parent can discharge the middle pair by a plain
`rw [HomologicalComplex.homologyMapIso_inv, reassoc_of% …]`.  It is type-correct
under `instances` transparency because (after `foundations-10-2-5-1-1-2-1-3-1-2`
and `-1-3-1-3`) `tateComplexStandardHomIso`'s codomain is the reshaped
`completeStandardHomComplex` over `ComplexShape.up ℤ`.

Not `private`: consumed by the relocated `tateSh_hom_comp_iso` in
`CFT/Foundations/ShapiroResidual.lean` (task `foundations-10-2-5-1-1-2-1-3-1-6`). -/
lemma homologyMap_tateComplexStandardHomIso_inv_hom_id
    (H : Subgroup G) [Finite ↥H] (B : Rep k ↥H) (n : ℤ)
    (inst inst' : DecidableEq ↥H) :
    HomologicalComplex.homologyMap (@tateComplexStandardHomIso k _ ↥H _ _ inst B).inv n ≫
      HomologicalComplex.homologyMap (@tateComplexStandardHomIso k _ ↥H _ _ inst' B).hom n
      = 𝟙 _ := by
  rw [Subsingleton.elim inst inst', ← HomologicalComplex.homologyMap_comp,
    Iso.inv_hom_id, HomologicalComplex.homologyMap_id]

/-- **The transported direct-side chain map `Theta`.**  The chain map
`completeStandardHomComplex (coind B) ⟶ completeStandardHomComplex B` obtained by
transporting the `Res ⊣ Coind` Hom-adjunction iso `resCoindYonedaIso` (reshaped
onto `ComplexShape.up ℤ`) and then restricting along the `barCmpLift` covering
`H`-lift.  This is exactly `shPhi` transported through `resCoindYonedaIso` then
restricted along `barCmpLiftHomComplexMapUp`.

Concretely: the reshaped `(resCoindYonedaIso B).inv` coefficient transport takes
`completeStandardHomComplex (coind B)` to `completeStandardHomComplexRestrictedUp
H B`, then `barCmpLiftHomComplexMapUp H B` lands in `completeStandardHomComplex
B`.  It is a genuine definition (not a stub): both legs are honest chain maps.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
noncomputable def Theta (H : Subgroup G) [Finite ↥H] [DecidableEq G] [DecidableEq ↥H]
    (B : Rep k ↥H) :
    completeStandardHomComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G) ⟶
      completeStandardHomComplex B :=
  HomologicalComplex.reshapeMap (rfl : (ComplexShape.down ℤ).symm = ComplexShape.up ℤ)
      ((NatIso.mapHomologicalComplex (resCoindYonedaIso B) (ComplexShape.down ℤ).symm).app
        ((completeStandardResolution k G).complex.op)).inv ≫
    barCmpLiftHomComplexMapUp H B

/-- **CRUX2 chain-level identity.**  The coind Tate transport composite
`tateComplexCoindHomComplexMapUp H B ≫ barCmpLiftHomComplexMapUp H B` factors as
the standard Tate/complete-standard bridge at `coind B` followed by the
transported direct-side chain map `Theta H B`.  This peels the Tate complex out
at the chain level: `tateComplexCoindHomIso = tateComplexStandardHomIso (coind B)
≪≫ (NatIso.mapHomologicalComplex (resCoindYonedaIso B) _).symm`, so
`tateComplexCoindHomComplexMapUp` (its `up ℤ` relabel) already factors as
`tateComplexStandardHomIso (coind B)).hom` followed by the reshaped
`resCoindYonedaIso.inv` leg, and `Theta` bundles that leg with
`barCmpLiftHomComplexMapUp`.  The identity is then degreewise `rfl`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:tate-def (Def. 1.11) -/
theorem tateComplexCoindHomComplexMapUp_comp_barCmpLiftHomComplexMapUp
    (H : Subgroup G) [Finite ↥H] [DecidableEq G] [DecidableEq ↥H] (B : Rep k ↥H) :
    tateComplexCoindHomComplexMapUp H B ≫ barCmpLiftHomComplexMapUp H B
      = (tateComplexStandardHomIso (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom
          ≫ Theta H B := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  rfl

/-! **Relocated:** the positive-degree Tate/ordinary Shapiro bridge
`tateSh_hom_comp_iso` (`foundations:shapiro`, Prop. 1.13) now lives in
`CFT/Foundations/ShapiroResidual.lean`.  Its CRUX2 assembly consumes the
homology-level identity
`homologyMap_Theta_comp_completeStandardHomComplexIsoGroupCohomology`, which
necessarily lives downstream of this file, so closing the assembly here would
require a circular import.  See task `foundations-10-2-5-1-1-2-1-3-1-6`. -/

end TateShapiro

/-! ## The counit `ν : Ind^H_G(Res^G_H B) → B` (coset-sum norm map) -/

section Counit

variable (H : Subgroup G) [Finite (G ⧸ H)] (B : Rep k G)

/-- **Coset-sum invariance helper.** If `F : G → M` is constant on the *left*
cosets `gH` (i.e. `F (g * t) = F g` for `t ∈ H`), then summing `F` over a chosen
transversal `Quotient.out` of `G ⧸ H` is unaffected by left-translating the
representatives by any fixed `σ`. This is the well-definedness of the coset sum
underlying the counit `ν` (blueprint `foundations:shapiro`). -/
lemma sum_out_left_translate {M : Type u} [AddCommMonoid M]
    (F : G → M) (hF : ∀ (g : G) (t : H), F (g * (t : G)) = F g) (σ : G) :
    ∑ q : G ⧸ H, F (σ * (q.out : G)) = ∑ q : G ⧸ H, F (q.out : G) := by
  -- `F` is constant on left cosets: equal mk ⇒ equal value.
  have hcoset : ∀ a b : G, (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b → F a = F b := by
    intro a b hab
    have hmem : a⁻¹ * b ∈ H := (QuotientGroup.eq).1 hab
    have := hF a ⟨a⁻¹ * b, hmem⟩
    simpa [mul_assoc] using this.symm
  -- `σ * q.out` and `(σ • q).out` lie in the same coset, so `F` agrees.
  have hstep : ∀ q : G ⧸ H, F (σ * (q.out : G)) = F (((σ • q : G ⧸ H)).out : G) := by
    intro q
    apply hcoset
    have h1 : (QuotientGroup.mk (σ * (q.out : G)) : G ⧸ H) = σ • q := by
      rw [← MulAction.Quotient.mk_smul_out (b := σ) (q := q)]; rfl
    have h2 : (QuotientGroup.mk (((σ • q : G ⧸ H)).out : G) : G ⧸ H) = σ • q :=
      QuotientGroup.out_eq' _
    rw [h1, h2]
  calc ∑ q : G ⧸ H, F (σ * (q.out : G))
      = ∑ q : G ⧸ H, F (((σ • q : G ⧸ H)).out : G) := by
        exact Finset.sum_congr rfl (fun q _ => hstep q)
    _ = ∑ q : G ⧸ H, F ((q.out : G)) :=
        Equiv.sum_comp (MulAction.toPerm σ) (fun q : G ⧸ H => F ((q.out : G)))

/-- The underlying `k`-linear coset-sum map of the counit
`ν : Ind^H_G(Res^G_H B) → B`, `ν(x) = Σ_{σ ∈ G/H} σ · x(σ⁻¹)`, summing over the
`Quotient.out` transversal of the left cosets `G ⧸ H`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — counit ν (linear part)
noncomputable def shCounitLin :
    (coind H.subtype (Rep.res H.subtype B)).V →ₗ[k] B.V where
  toFun x := ∑ q : G ⧸ H, B.ρ (q.out : G) ((x : G → B) (q.out : G)⁻¹)
  map_add' x y := by
    simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

@[simp]
lemma shCounitLin_apply (x : (coind H.subtype (Rep.res H.subtype B)).V) :
    shCounitLin H B x = ∑ q : G ⧸ H, B.ρ (q.out : G) ((x : G → B) (q.out : G)⁻¹) := rfl

/-- **Counit `ν : Ind^H_G(Res^G_H B) → B`** (blueprint `foundations:shapiro`,
Prop. 1.13). As a morphism of `G`-modules, `ν(x) = Σ_{σ ∈ G/H} σ · x(σ⁻¹)`, the
finite sum over the left cosets `G ⧸ H` of the coset-sum norm. This is the counit
direction dual to the unit `resCoindAdjunction.unit` used for the `res`
correspondence. `G`-equivariance is proved by the coset-translation invariance
`sum_out_left_translate`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — counit ν
noncomputable def shCounit :
    coind H.subtype (Rep.res H.subtype B) ⟶ B :=
  Rep.ofHom <| (shCounitLin H B).intertwiningMap_of_isIntertwiningMap
    (coind H.subtype (Rep.res H.subtype B)).ρ B.ρ (by
      intro σ x
      -- Underlying `k`-equivariance function `F g = B.ρ g (x (g⁻¹ σ))`.
      set F : G → B := fun g => B.ρ g ((x : G → B) (g⁻¹ * σ)) with hFdef
      -- `F` is constant on left cosets, using the `H`-equivariance of `x`.
      have hF : ∀ (g : G) (t : H), F (g * (t : G)) = F g := by
        intro g t
        have hx : (x : G → B) ((H.subtype t⁻¹ : G) * (g⁻¹ * σ)) =
            (Rep.res H.subtype B).ρ (t⁻¹) ((x : G → B) (g⁻¹ * σ)) :=
          (Representation.mem_coindV _ _ _).1 x.2 (t⁻¹) (g⁻¹ * σ)
        simp only [hFdef]
        rw [mul_inv_rev]
        have harg : ((t : G)⁻¹ * g⁻¹ * σ) = (H.subtype t⁻¹ : G) * (g⁻¹ * σ) := by
          simp [mul_assoc]
        rw [harg, hx, Rep.coe_res_obj_ρ', ← Module.End.mul_apply, ← map_mul]
        congr 2
        simp [mul_assoc]
      -- Rewrite both sides as coset sums of `F` and apply the invariance lemma.
      rw [shCounitLin_apply, shCounitLin_apply, map_sum]
      have lhs : ∑ q : G ⧸ H,
            B.ρ (q.out : G) (((coind H.subtype (Rep.res H.subtype B)).ρ σ x : G → B)
              (q.out : G)⁻¹) = ∑ q : G ⧸ H, F (q.out : G) := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        simp only [hFdef]
        rfl
      have rhs : ∑ q : G ⧸ H, B.ρ σ (B.ρ (q.out : G) ((x : G → B) (q.out : G)⁻¹))
          = ∑ q : G ⧸ H, F (σ * (q.out : G)) := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        simp only [hFdef]
        rw [← Module.End.mul_apply, ← map_mul]
        congr 2
        simp [mul_assoc]
      rw [lhs, rhs]
      exact (sum_out_left_translate H F hF σ).symm)

@[simp]
lemma shCounit_hom_apply (x : (coind H.subtype (Rep.res H.subtype B)).V) :
    (shCounit H B).hom x = ∑ q : G ⧸ H, B.ρ (q.out : G) ((x : G → B) (q.out : G)⁻¹) := rfl

lemma shCounit_hom_toLinearMap_apply (x : (coind H.subtype (Rep.res H.subtype B)).V) :
    (shCounit H B).hom.toLinearMap x
      = ∑ q : G ⧸ H, B.ρ (q.out : G) ((x : G → B) (q.out : G)⁻¹) := rfl

/-- **Naturality of the counit `ν`** in the coefficient `G`-module
(`foundations:shapiro`, Prop. 1.13). The coset-sum counit `shCounit` is a natural
transformation `Ind^H_G(Res^G_H (-)) ⟶ 𝟭`: for a `G`-morphism `f : B ⟶ C`,
`ν_C ∘ Ind^H_G(Res^G_H f) = f ∘ ν_B`, since `f` is `G`-equivariant and the sum is
taken coefficientwise. This supplies the δ-functor morphism structure used in
`nuStar_comp_tateδ`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — naturality of the counit ν
theorem shCounit_naturality {B C : Rep k G} (f : B ⟶ C) :
    (coindFunctor k H.subtype).map ((Rep.resFunctor H.subtype).map f) ≫ shCounit H C
      = shCounit H B ≫ f := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
  change (shCounit H C).hom (((coindFunctor k H.subtype).map
      ((Rep.resFunctor H.subtype).map f)).hom x) = f.hom ((shCounit H B).hom x)
  rw [shCounit_hom_apply, shCounit_hom_apply, map_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Rep.hom_comm_apply f (q.out : G)]
  rfl

-- The corestriction correspondence `cor^H_G ∘ sh = ν_*` (blueprint
-- `foundations:shapiro`, Prop. 1.13) is stated and proved as `cor_comp_sh_eq`
-- at the end of this file (section `CorCorrespondenceOrdinary`), after its
-- degree-0 base case and the δ-commutation squares that the proof assembles.

end Counit

/-! ## `ν_*` commutes with the connecting map `δ` (counit `δ`-naturality) -/

section CounitDelta

variable (H : Subgroup G) [Finite (G ⧸ H)]

/-- The counit `ν : Ind^H_G(Res^G_H B) → B` (`shCounit`) assembled into a natural
transformation `F ⟶ 𝟭 (Rep k G)`, where `F = Res^G_H ⋙ Coind^H_G` is the
induced-of-restricted functor. Naturality is the direct coset-sum computation
`(F.map φ) ≫ ν = ν ≫ φ`, using the `G`-equivariance of `φ`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — counit ν as a natural transformation
noncomputable def shCounitNatTrans :
    (Rep.resFunctor H.subtype ⋙ Rep.coindFunctor k H.subtype) ⟶ 𝟭 (Rep k G) where
  app B := shCounit H B
  naturality _ _ φ := shCounit_naturality H φ

-- Transparent wrapper: `NatTrans.mk` of the already-defined `shCounit` and its naturality
-- lemma, so consumers may see through it at `.implicit` transparency (PORT_STANDARD §2).
attribute [implicit_reducible] shCounitNatTrans

@[simp]
lemma shCounitNatTrans_app (B : Rep k G) :
    (shCounitNatTrans H).app B = shCounit H B := rfl

/-- **`Coind^H_G` preserves short exactness** (finite index). For a short exact
sequence of `H`-modules `Y`, its image `(Coind^H_G Y)` under
`coindFunctor k H.subtype : Rep k H ⥤ Rep k G` is short exact. At finite index
`Coind^H_G` is exact because it is simultaneously a right adjoint of `Res^G_H`
(`Rep.resCoindAdjunction`, so it preserves finite limits ⇒ monos) and a left
adjoint of `Res^G_H` (`Rep.coindResAdjunction`, valid at finite index, so it
preserves finite colimits ⇒ epis); exactness then follows from
`ShortComplex.ShortExact.map_of_exact`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — Coind^H_G is exact (finite index)
theorem coindFunctor_map_shortExact {Y : ShortComplex (Rep.{u} k H)}
    (hY : Y.ShortExact) :
    (Y.map (Rep.coindFunctor k H.subtype)).ShortExact := by
  classical
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact hY.map_of_exact (Rep.coindFunctor.{u} k H.subtype)

/-- **Chain-level δ-square for the Shapiro map `shPhi`** (blueprint
`foundations:shapiro`, Prop. 1.13). For a short exact sequence of `H`-modules
`Y`, the chain-level Shapiro maps `{shPhi H Y.Xᵢ}` (i = 1,2,3) assemble into a
morphism of short exact sequences of cochain complexes from
`(Y.map Coind^H_G).map (cochainsFunctor k G)` to `Y.map (shResLinYonedaFunctor H)`
— the two commuting squares are exactly `shPhi_naturality H Y.f` and
`shPhi_naturality H Y.g`. Snake-lemma naturality of the connecting map
(`HomologicalComplex.HomologySequence.δ_naturality`) then gives the square
intertwining `homologyMap (shPhi …)` with the two connecting maps: the left `δ`
is the group-cohomology connecting map over `G` of the coinduced SES (`groupCohomology.δ`,
identified degreewise with the cochain-complex `δ` via
`groupCohomology.map_cochainsFunctor_shortExact`) and the right `δ^RC` is the
connecting map of the restricted-resolution `linearYoneda` SES
(`shRes_linearYonedaObj_map_shortExact`).

This is the chain-level input to the δ-naturality of Shapiro's isomorphism `sh`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — chain-level δ-square for shPhi
theorem shPhi_δ {Y : ShortComplex (Rep.{u} k H)} (hY : Y.ShortExact) (n : ℕ) :
    HomologicalComplex.homologyMap (shPhi H Y.X₃) n ≫
        (shRes_linearYonedaObj_map_shortExact H hY).δ n (n + 1) rfl =
      groupCohomology.δ (coindFunctor_map_shortExact H hY) n (n + 1) rfl ≫
        HomologicalComplex.homologyMap (shPhi H Y.X₁) (n + 1) := by
  -- The morphism of short exact sequences of cochain complexes assembled from the
  -- three chain-level Shapiro maps, with commuting squares `shPhi_naturality`.
  let φ : ((Y.map (Rep.coindFunctor k H.subtype)).map (groupCohomology.cochainsFunctor k G)) ⟶
      Y.map (shResLinYonedaFunctor H) :=
    { τ₁ := shPhi H Y.X₁
      τ₂ := shPhi H Y.X₂
      τ₃ := shPhi H Y.X₃
      comm₁₂ := (shPhi_naturality H Y.f).symm
      comm₂₃ := (shPhi_naturality H Y.g).symm }
  -- Snake-lemma naturality of `δ` for this morphism of SES of cochain complexes.
  exact (HomologicalComplex.HomologySequence.δ_naturality φ
    (groupCohomology.map_cochainsFunctor_shortExact (coindFunctor_map_shortExact H hY))
    (shRes_linearYonedaObj_map_shortExact H hY) n (n + 1) rfl).symm

/-- The functor `F = Res^G_H ⋙ Coind^H_G` preserves short exactness (finite index):
`Res` is exact and `Coind^H_G` is exact — it is simultaneously a left adjoint
(`Rep.coindResAdjunction`, finite index) and a right adjoint
(`Rep.resCoindAdjunction`) of `Res`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — F = Res ⋙ Coind is exact
theorem shortExact_map_indResFunctor {X : ShortComplex (Rep.{u} k G)}
    (hX : X.ShortExact) :
    (X.map (Rep.resFunctor H.subtype ⋙ Rep.coindFunctor k H.subtype)).ShortExact := by
  classical
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact hX.map_of_exact (Rep.resFunctor.{u} (k := k) H.subtype ⋙ Rep.coindFunctor k H.subtype)

/-- **`ν_*` commutes with the connecting map `δ`** (blueprint `foundations:shapiro`,
Prop. 1.13). Applying `F = Res^G_H ⋙ Coind^H_G` to a short exact sequence of
`G`-modules `X` and taking the `ShortComplex` morphism `X.map F ⟶ X` whose three
components are the counit `ν = shCounit`, naturality of the connecting map
(`groupCohomology.δ_naturality`) gives the commuting square exhibiting `ν_*` as a morphism of
`δ`-functors. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — ν_* is a morphism of δ-functors
theorem shCounit_δ {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
    (i j : ℕ) (hij : i + 1 = j) :
    groupCohomology.δ (shortExact_map_indResFunctor H hX) i j hij
        ≫ (groupCohomology.functor k G j).map (shCounit H X.X₁)
      = (groupCohomology.functor k G i).map (shCounit H X.X₃)
        ≫ groupCohomology.δ hX i j hij := by
  -- the SES morphism `X.map F ⟶ X` with all three components the counit `ν`
  let Fmor : X.map (Rep.resFunctor H.subtype ⋙ Rep.coindFunctor k H.subtype) ⟶ X :=
    { τ₁ := shCounit H X.X₁
      τ₂ := shCounit H X.X₂
      τ₃ := shCounit H X.X₃
      comm₁₂ := ((shCounitNatTrans H).naturality X.f).symm
      comm₂₃ := ((shCounitNatTrans H).naturality X.g).symm }
  have hnat := groupCohomology.δ_naturality (shortExact_map_indResFunctor H hX) hX Fmor i j hij
  rw [groupCohomology.functor_map, groupCohomology.functor_map]
  exact hnat

-- `sh H Y.Xᵢ n` is typed at `groupCohomology (indH …) n` while `goal2` is assembled from
-- `homologyMap (shPhi …)` on `(inhomogeneousCochains …).homology n`: Mathlib's plain
-- `def groupCohomology` is opened here (as in the `δSquares` section) instead of switching off
-- `backward.isDefEq.respectTransparency`.
-- `groupCohomology` is `@[implicit_reducible]` upstream (Mathlib v4.36); seal retired.
/-- **δ-commutation of Shapiro's isomorphism `sh`** (blueprint `foundations:shapiro`,
Prop. 1.13). For a short exact sequence of `H`-modules `Y` and its
`coindFunctor`-image short exact sequence `hcoind`, the Shapiro isomorphisms
intertwine the two group-cohomology connecting maps: the connecting map over `G`
of the coinduced SES and the connecting map over `H` of `Y`. Together with the
coefficient-naturality `sh_naturality` this exhibits `sh` as an isomorphism of
cohomological `δ`-functors `Hⁿ(G, Ind^H_G(-)) ≅ Hⁿ(H, -)`.

Assembled — exactly as its coefficient-naturality analogue `sh_naturality` — from
the two constituent squares via `sh_hom`:
(a) `shPhi_δ` (`foundations-11-2-3-2-3-1`) — the chain-level δ-square for `shPhi`; and
(b) `groupCohomologyIso_inv_extδ` (`foundations-11-2-3-2-3-2`) — δ-compatibility of
    `groupCohomologyIso` for the restricted bar resolution. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — δ-commutation of Shapiro's `sh`
theorem sh_comm_δ {Y : ShortComplex (Rep.{u} k H)} (hY : Y.ShortExact)
    (hcoind : (Y.map (Rep.coindFunctor k H.subtype)).ShortExact) (n : ℕ) :
    (sh H Y.X₃ n).hom ≫ groupCohomology.δ hY n (n + 1) rfl =
      groupCohomology.δ hcoind n (n + 1) rfl ≫ (sh H Y.X₁ (n + 1)).hom := by
  have e1 := shPhi_δ H hY n
  have e2 := groupCohomologyIso_inv_extδ H hY n
  -- Assemble the two squares working entirely with `homologyMap`/`groupCohomologyIso`
  -- terms, so the associativity rewrites do not trip over the
  -- `groupCohomology (indH …)`/`homology (inhomogeneousCochains …)` definitional gap in
  -- the ambient goal (mirroring the `sh_naturality` assembly).
  have goal2 :
      (HomologicalComplex.homologyMap (shPhi H Y.X₃) n ≫ (groupCohomologyIso Y.X₃ n (shRes H)).inv)
          ≫ groupCohomology.δ hY n (n + 1) rfl =
        groupCohomology.δ hcoind n (n + 1) rfl ≫
          (HomologicalComplex.homologyMap (shPhi H Y.X₁) (n + 1) ≫
            (groupCohomologyIso Y.X₁ (n + 1) (shRes H)).inv) :=
    -- Term-mode `Category.assoc` (rather than `rw`) avoids the connecting-map
    -- `ComplexShape.Rel`-proof mismatch that blocks associativity rewrites here.
    calc (HomologicalComplex.homologyMap (shPhi H Y.X₃) n
              ≫ (groupCohomologyIso Y.X₃ n (shRes H)).inv) ≫ groupCohomology.δ hY n (n + 1) rfl
        = HomologicalComplex.homologyMap (shPhi H Y.X₃) n
              ≫ ((groupCohomologyIso Y.X₃ n (shRes H)).inv ≫ groupCohomology.δ hY n (n + 1) rfl) :=
          Category.assoc _ _ _
      _ = HomologicalComplex.homologyMap (shPhi H Y.X₃) n
              ≫ ((shRes_linearYonedaObj_map_shortExact H hY).δ n (n + 1) rfl
                  ≫ (groupCohomologyIso Y.X₁ (n + 1) (shRes H)).inv) :=
          congrArg (fun t => HomologicalComplex.homologyMap (shPhi H Y.X₃) n ≫ t) e2
      _ = (HomologicalComplex.homologyMap (shPhi H Y.X₃) n
              ≫ (shRes_linearYonedaObj_map_shortExact H hY).δ n (n + 1) rfl)
              ≫ (groupCohomologyIso Y.X₁ (n + 1) (shRes H)).inv :=
          (Category.assoc _ _ _).symm
      _ = (groupCohomology.δ hcoind n (n + 1) rfl ≫
        HomologicalComplex.homologyMap (shPhi H Y.X₁) (n + 1))
              ≫ (groupCohomologyIso Y.X₁ (n + 1) (shRes H)).inv :=
          congrArg (fun t => t ≫ (groupCohomologyIso Y.X₁ (n + 1) (shRes H)).inv) e1
      _ = groupCohomology.δ hcoind n (n + 1) rfl ≫
            (HomologicalComplex.homologyMap (shPhi H Y.X₁) (n + 1) ≫
              (groupCohomologyIso Y.X₁ (n + 1) (shRes H)).inv) := Category.assoc _ _ _
  rw [sh_hom, sh_hom]
  exact goal2

end CounitDelta

/-! ## The corestriction correspondence `cor^H_G ∘ tateSh = ν_*` (full Tate range) -/

section CorCorrespondence

-- [Finite migration] `classical` (below) enables the decidable-pred subgroup/quotient
-- Fintype instances, which compete with `ofFinite` and make the two coset-sum `Finset.univ`
-- carry non-defeq (data) Fintype terms (so `Finset.sum_congr rfl` fails). A priority-10000
-- section-scoped `ofFinite` makes every coset Fintype synthesize the single canonical term.
section
-- Section-scoped, priority-10000 `Fintype` out of `[Finite]` (see the comment above): a named
-- `local instance` rather than `attribute [local instance 10000] Fintype.ofFinite`, which the
-- port standard (rule 1) forbids.
noncomputable local instance (priority := 10000) instFintypeOfFiniteHiPrio
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- **Chain-level corestriction equals the counit** (`foundations:tate-cor-res`,
Prop. 1.20; `foundations:shapiro`, Prop. 1.13). The coset-sum trace map
`coindResTrace` (right cosets `H\G`) and the Shapiro counit `shCounit` (left
cosets `G/H`) are the *same* morphism `Coind (Res B) ⟶ B`, via the inversion
bijection `H\G ≃ G/H` and the `H`-equivariance of coinduced functions. Extracted
as a citable lemma for the strict cochain-level corestriction/Shapiro identity. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — coset-sum trace = counit
theorem coindResTrace_eq_shCounit (B : Rep k G) (H : Subgroup G) [Finite G]
    [Finite (G ⧸ H)] : coindResTrace B H = shCounit H B := by
  classical
  let : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
  set σ := (Rep.res H.subtype B).ρ with hσ
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun w => ?_))
  -- value of `coindResTrace` on `w`
  have hL : (coindResTrace B H).hom.toLinearMap w
      = ∑ p : Quotient (QuotientGroup.rightRel H), B.ρ (p.out)⁻¹ (w.1 p.out) := by
    change (∑ p : Quotient (QuotientGroup.rightRel H),
        B.ρ (p.out)⁻¹ ∘ₗ LinearMap.proj (R := k) p.out ∘ₗ
          (σ.coindV H.subtype).subtype) w = _
    rw [LinearMap.sum_apply]; rfl
  -- inversion bijection `G/H ≃ H\G`, `q ↦ ⟦(q.out)⁻¹⟧`
  set e : G ⧸ H ≃ Quotient (QuotientGroup.rightRel H) :=
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm with he
  have heq : ∀ q : G ⧸ H, e q = Quotient.mk'' ((q.out : G)⁻¹) := by
    intro q
    conv_lhs => rw [← Quotient.out_eq' q]
    rfl
  -- term-by-term identity after reindexing along `e`
  have hterm : ∀ q : G ⧸ H,
      B.ρ ((e q).out)⁻¹ (w.1 (e q).out) = B.ρ (q.out) (w.1 (q.out : G)⁻¹) := by
    intro q
    have hmk : (Quotient.mk'' ((e q).out) : Quotient (QuotientGroup.rightRel H))
        = Quotient.mk'' ((q.out : G)⁻¹) := by
      rw [Quotient.out_eq', heq]
    have hmem : (q.out : G)⁻¹ * ((e q).out)⁻¹ ∈ H := by
      have hrel := Quotient.exact' hmk
      rwa [QuotientGroup.rightRel_apply] at hrel
    set m : H := ⟨(q.out : G)⁻¹ * ((e q).out)⁻¹, hmem⟩ with hm
    -- `(e q).out = ↑m⁻¹ * (q.out)⁻¹`
    have hfac : (e q).out = ((m⁻¹ : H) : G) * (q.out : G)⁻¹ := by
      have hmg : ((m : H) : G) = (q.out : G)⁻¹ * ((e q).out)⁻¹ := rfl
      rw [Subgroup.coe_inv, hmg]
      group
    -- `((e q).out)⁻¹ = q.out * ↑m`
    have hinv : ((e q).out)⁻¹ = (q.out : G) * ((m : H) : G) := by
      have hmg : ((m : H) : G) = (q.out : G)⁻¹ * ((e q).out)⁻¹ := rfl
      rw [hmg]; group
    -- `H`-equivariance of `w`
    have hw : w.1 (e q).out = B.ρ (((m⁻¹ : H) : G)) (w.1 (q.out : G)⁻¹) := by
      have hmem2 := (Representation.mem_coindV H.subtype σ w.1).1 w.2 (m⁻¹) ((q.out : G)⁻¹)
      rw [hfac]
      simpa [hσ, Rep.coe_res_obj_ρ'] using hmem2
    rw [hw, hinv, ← Module.End.mul_apply, ← map_mul]
    congr 2
    rw [Subgroup.coe_inv]
    group
  -- assemble both sides as coset sums
  rw [hL, ← Equiv.sum_comp e (fun p : Quotient (QuotientGroup.rightRel H) =>
      B.ρ (p.out)⁻¹ (w.1 p.out))]
  exact Finset.sum_congr rfl (fun q _ => hterm q)

end

/-- **Corestriction correspondence, degree-0 base case** (blueprint
`foundations:shapiro`, Prop. 1.13). The identity `cor ∘ tateSh = ν_*` at the seam
degree `Ĥ⁰`.  This is the base of the dimension-shifting argument that proves the
full-range statement `tateCor_tateSh_eq`: both `ν_*` and `cor ∘ tateSh` are
morphisms of δ-functors in `B`, so once they agree in degree `0` they agree in
every degree `n ∈ ℤ`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — cor correspondence, degree 0
theorem tateCor_tateSh_eq_zero (B : Rep k G) (H : Subgroup G) [Finite G]
    [Finite ↥H] :
    letI : Fintype (G ⧸ H) := Fintype.ofFinite _
    (tateSh H (Rep.res H.subtype B) 0).hom ≫ tateCor B H 0 =
      (tateCohomologyFunctor 0).map (shCounit H B) := by
  classical
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let : Fintype (Quotient (QuotientGroup.rightRel H)) := Fintype.ofFinite _
  -- **Step A.** The chain-level coset-sum corestriction `coindResTrace` and the
  -- counit `shCounit` are the *same* morphism `Coind (Res B) ⟶ B`: the right-coset
  -- sum `f ↦ Σ_{c ∈ H\G} c̄⁻¹·f(c̄)` and the left-coset sum `x ↦ Σ_{σ ∈ G/H} σ·x(σ⁻¹)`
  -- coincide under the inversion bijection `H\G ≃ G/H` together with the
  -- `H`-equivariance of coinduced functions.
  have hmor := coindResTrace_eq_shCounit B H
  -- **Step B.** Reduce the composite `tateSh.hom ≫ tateCor` to the homology map of
  -- the chain-level corestriction: `tateSh` and the resolution-independence bridge
  -- `restrictedTateComplexHomologyIso` are (definitionally) the same iso, so its
  -- `hom ≫ inv` cancels.
  have key : (tateSh H (Rep.res H.subtype B) 0).hom ≫ tateCor B H 0
      = HomologicalComplex.homologyMap (restrictedCor B H) 0 :=
    Iso.hom_inv_id_assoc (restrictedTateComplexHomologyIso B H 0)
      (HomologicalComplex.homologyMap (restrictedCor B H) 0)
  rw [key]
  -- `restrictedCor B H = tateComplex.map (coindResTrace B H)`, and
  -- `(tateCohomologyFunctor 0).map φ = homologyMap (tateComplex.map φ) 0`.
  change HomologicalComplex.homologyMap (tateComplex.map (coindResTrace B H)) 0 = _
  rw [hmor]
  rfl

/-- **Short-exactness of the coinduced-restricted sequence.** For a short exact
sequence `S : 0 → B₁ → B₂ → B₃ → 0` of `G`-modules, applying
`Ind^H_G(Res^G_H (-))` (i.e. `Rep.resFunctor H.subtype ⋙ coindFunctor k H.subtype`)
term by term again yields a short exact sequence, because both restriction and
(finite-index) coinduction are exact functors. This is the coefficient sequence
whose Tate connecting map is compared against `S`'s in the δ-commutation squares
below. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — the Ind∘Res sequence is short exact
theorem coindRes_shortExact {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (H : Subgroup G) [Finite G] :
    ((restrictedShortComplex S H).map (Rep.coindFunctor k H.subtype)).ShortExact :=
  -- `H.FiniteIndex` is an instance from `Finite G`, so `coindFunctor` is exact.
  ((Rep.shortExact_res H.subtype).2 hS).map_of_exact (Rep.coindFunctor k H.subtype)

/-- **δ-commutation of the Tate-Shapiro isomorphism** on the restricted sequence
(`foundations:shapiro`, Prop. 1.13). Applying `Ind^H_G(Res^G_H (-))` to a short
exact sequence `S` of `G`-modules and identifying via the Tate-Shapiro iso
`tateSh` with the `H`-cohomology of the restricted sequence, the Tate connecting
maps are intertwined:
`TateCohomology.δ (Ind·Res S) ≫ tateSh(X₁) = tateSh(X₃) ≫ TateCohomology.δ (Res S)`.

This is the δ-clause of the Tate-Shapiro isomorphism: `tateSh` (built from the
resolution-independence bridge `tateCohomologyCoindIso`) is an isomorphism of the
two Tate long exact sequences, so it commutes with `δ`. Deferred to
`foundations-11-3-3-1-2-1-1`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — δ-clause of the Shapiro iso
theorem tateSh_comp_tateδ {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (H : Subgroup G) [Finite G] [Finite ↥H] [Finite (G ⧸ H)] (n : ℤ) :
    TateCohomology.δ (coindRes_shortExact hS H) n ≫
      (tateSh H (Rep.res H.subtype S.X₁) (n + 1)).hom =
      (tateSh H (Rep.res H.subtype S.X₃) n).hom ≫
        TateCohomology.δ ((Rep.shortExact_res H.subtype).2 hS) n :=
  -- Thin corollary of the single-source-of-truth bridge δ-lemma
  -- `tateCohomologyCoindIso_naturality_δ` at `T := restrictedShortComplex S H`:
  -- `tateSh H (Res B) = tateCohomologyCoindIso (Res B)` and
  -- `(restrictedShortComplex S H).Xᵢ = Res S.Xᵢ` definitionally, and
  -- `coindRes_shortExact hS H` is the coinduced exactness witness `hcoind`.
  tateCohomologyCoindIso_naturality_δ ((Rep.shortExact_res H.subtype).2 hS)
    (coindRes_shortExact hS H) n

/-- **δ-commutation of `ν_*`** (`foundations:shapiro`, Prop. 1.13). The
coefficient-functorial counit map `ν_* = (tateCohomologyFunctor n).map (shCounit H (-))`
is a morphism of cohomological δ-functors in the `G`-module `B`: it commutes with
the Tate connecting map `TateCohomology.δ`. This is `TateCohomology.δ_naturality` for the morphism
of
short exact sequences `Ind^H_G(Res^G_H S) ⟶ S` given by the natural counit
`shCounit` (`shCounit_naturality`). Used as the δ-clause for the `ν_*` side of the
dimension-shifting proof of `tateCor_tateSh_eq`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — δ-commutation of ν_*
theorem nuStar_comp_tateδ {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (H : Subgroup G) [Finite G] [Finite ↥H] [Finite (G ⧸ H)] (n : ℤ) :
    TateCohomology.δ (coindRes_shortExact hS H) n ≫
        (tateCohomologyFunctor (n + 1)).map (shCounit H S.X₁) =
      (tateCohomologyFunctor n).map (shCounit H S.X₃) ≫ TateCohomology.δ hS n := by
  -- The morphism of short exact sequences `Ind^H_G(Res^G_H S) ⟶ S` given by `ν`.
  let Fν : (restrictedShortComplex S H).map (Rep.coindFunctor k H.subtype) ⟶ S :=
    { τ₁ := shCounit H S.X₁
      τ₂ := shCounit H S.X₂
      τ₃ := shCounit H S.X₃
      comm₁₂ := (shCounit_naturality H S.f).symm
      comm₂₃ := (shCounit_naturality H S.g).symm }
  -- Elaborate the naturality square on its own first, then close the goal with it: fed
  -- the goal as expected type while its arguments are still metavariables, the unifier
  -- unfolds `≫` to compare the two squares, which is far more expensive.
  have h := TateCohomology.δ_naturality (coindRes_shortExact hS H) hS Fν n
  exact h

/-- **δ-commutation of `cor ∘ tateSh`** (`foundations:shapiro`, Prop. 1.13). The
composite `cor ∘ tateSh`, i.e. `(tateSh H (Res B) n).hom ≫ tateCor B H n`, is a
morphism of cohomological δ-functors in the `G`-module `B`: it commutes with the
Tate connecting map `TateCohomology.δ`. Assembled from the δ-commutation of the Tate-Shapiro
iso applied to the restricted sequence (`tateSh_comp_tateδ`) and the
δ-commutation of Tate corestriction (`tateδ_comp_tateCor`, `foundations-10-2-6`).
Together with `nuStar_comp_tateδ` this exhibits both sides of `tateCor_tateSh_eq`
as δ-functor morphisms sharing the same connecting maps. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — δ-commutation of cor∘tateSh
theorem corTateSh_comp_tateδ {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (H : Subgroup G) [Finite G] [Finite ↥H] [Finite (G ⧸ H)] (n : ℤ) :
    TateCohomology.δ (coindRes_shortExact hS H) n ≫
        ((tateSh H (Rep.res H.subtype S.X₁) (n + 1)).hom ≫ tateCor S.X₁ H (n + 1)) =
      ((tateSh H (Rep.res H.subtype S.X₃) n).hom ≫ tateCor S.X₃ H n) ≫ TateCohomology.δ hS n := by
  -- δ-commutation of the Tate-Shapiro iso on the restricted sequence over `H`
  -- (`tateSh_comp_tateδ`, reassociated), then of Tate corestriction (`tateδ_comp_tateCor`,
  -- `foundations-10-2-6`). Rewriting matches each square in place; abbreviating the three
  -- connecting maps with `set` and chaining `congrArg` steps in a `calc` costs several times
  -- more elaboration.
  rw [reassoc_of% (tateSh_comp_tateδ hS H n), tateδ_comp_tateCor hS H n, Category.assoc]

/-- **Tate-acyclicity of `Ind^H_G(Res^G_H(Ind_G B))`** (blueprint
`foundations:shapiro`, Prop. 1.13). The middle term of the coinduced-restricted
shift-up sequence — the `G`-module `Ind^H_G(Res^G_H(ind B))` — is Tate-acyclic in
every degree: `Ĥⁿ(G, Ind^H_G(Res^G_H(ind B))) = 0` for all `n ∈ ℤ`.

Proof: by the Tate-Shapiro isomorphism `tateSh` its Tate cohomology is identified
with `Ĥⁿ(H, Res^G_H(ind B))`, and the restriction of an induced module is again
induced, hence Tate-acyclic over `H` (`isZero_tateCohomology_ind`). This is the
acyclicity carrier for the connecting-map isomorphism in the upward
dimension-shift step `tateCor_tateSh_eq_succ_of`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — acyclicity of the shift-up middle
theorem isZero_tateCohomology_coindRes_ind (B : Rep k G) (H : Subgroup G)
    [Finite G] [Finite ↥H] (m : ℤ) :
    Limits.IsZero (tateCohomology
      (indH (k := k) (G := G) H (Rep.res H.subtype (TateCohomology.ind B))) m) := by
  refine Limits.IsZero.of_iso ?_ (tateSh H (Rep.res H.subtype (TateCohomology.ind B)) m)
  exact isZero_tateCohomology_ind B H m

/-- **The Tate connecting map is epi when the middle term vanishes one degree up.** For a
short exact sequence `S : 0 → X₁ → X₂ → X₃ → 0` of `G`-modules with `Ĥⁿ⁺¹(G, X₂) = 0`, the
connecting map `TateCohomology.δ hS n : Ĥⁿ(X₃) ⟶ Ĥⁿ⁺¹(X₁)` is an epimorphism, by exactness of
`Ĥⁿ(X₃) → Ĥⁿ⁺¹(X₁) → Ĥⁿ⁺¹(X₂)` (`TateCohomology.exact₁`). Tate analogue of Mathlib's
`groupCohomology.epi_δ_of_isZero`. Stated for an abstract `S`, so the unification of the
`ShortComplex.mk` projections with `TateCohomology.δ` is checked once here rather than at each
concrete (heavy) short-exactness witness. -/
theorem epi_tateδ_of_isZero {S : ShortComplex (Rep k G)} (hS : S.ShortExact) [Finite G]
    (n : ℤ) (h : Limits.IsZero (tateCohomology S.X₂ (n + 1))) :
    Epi (TateCohomology.δ hS n) :=
  (TateCohomology.exact₁ hS n).epi_f (h.eq_of_tgt _ _)

/-- **Upward dimension-shift step for the corestriction correspondence**
(blueprint `foundations:shapiro`, Prop. 1.13). If the corestriction correspondence
`cor ∘ tateSh = ν_*` (`tateCor_tateSh_eq`) holds for the shift-up module
`shiftUp B` at degree `n`, then it holds for `B` at degree `n + 1`.

Proof: apply the two δ-commutation squares (`corTateSh_comp_tateδ`,
`nuStar_comp_tateδ`) to the shift-up short exact sequence
`S : 0 → B → ind B → shiftUp B → 0`. Both share the same connecting maps
`d₁ = TateCohomology.δ (Ind·Res S) n` and `d₃ = TateCohomology.δ S n`, and `d₁` is an isomorphism
because the middle term `Ind^H_G(Res^G_H(ind B))` is Tate-acyclic
(`isZero_tateCohomology_coindRes_ind`). The degree-`n` hypothesis for `shiftUp B`
makes the two right-hand sides equal, so `d₁ ≫ (cor ∘ tateSh)_{B, n+1} =
d₁ ≫ ν_*_{B, n+1}`; cancelling the epimorphism `d₁` yields the claim. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — upward dimension-shift step
theorem tateCor_tateSh_eq_succ_of (B : Rep k G) (H : Subgroup G)
    [Finite G] [Finite ↥H] [Finite (G ⧸ H)] (n : ℤ)
    (h : (tateSh H (Rep.res H.subtype (shiftUp B)) n).hom ≫ tateCor (shiftUp B) H n =
        (tateCohomologyFunctor n).map (shCounit H (shiftUp B))) :
    (tateSh H (Rep.res H.subtype B) (n + 1)).hom ≫ tateCor B H (n + 1) =
      (tateCohomologyFunctor (n + 1)).map (shCounit H B) := by
  -- The shift-up short exact sequence `0 → B → ind B → shiftUp B → 0`.
  have hS : (shiftUpShortComplex B).ShortExact := shiftUpShortComplex_shortExact B
  -- The connecting map on the Ind·Res side is epi: the middle term
  -- `Ind^H_G(Res^G_H(ind B))` is Tate-acyclic in every degree
  -- (`isZero_tateCohomology_coindRes_ind`), in particular in degree `n + 1`
  -- (`epi_tateδ_of_isZero`). The final `cancel_epi` needs only this `Epi` instance.
  -- No type ascription: elaborating the lemma against an expected `Epi (δ …)` makes the
  -- unifier unfold the Tate cohomology objects of the heavy witness; the inferred type is
  -- already `Epi (TateCohomology.δ (coindRes_shortExact hS H) n)`.
  -- The middle term is `(shiftUpShortComplex B).X₂ = ind B` once `shiftUpShortComplex` is
  -- unfolded; the rest (`ShortComplex.map`, `coindFunctor`, `resFunctor`) is implicit-reducible.
  have hepi := epi_tateδ_of_isZero (coindRes_shortExact hS H) n (by
    rw [shiftUpShortComplex]
    exact isZero_tateCohomology_coindRes_ind B H (n + 1))
  -- The two δ-squares over `S`; their right-hand sides agree by the degree-`n`
  -- hypothesis `h` for `shiftUp B = (shiftUpShortComplex B).X₃`.
  have hCor := corTateSh_comp_tateδ hS H n
  have hNu := nuStar_comp_tateδ hS H n
  -- Coerce `h` (about `shiftUp B`) into the `X₃`-projection form matching `hCor`.
  have hRHS :
      (tateSh H (Rep.res H.subtype (shiftUpShortComplex B).X₃) n).hom ≫
            tateCor (shiftUpShortComplex B).X₃ H n =
          (tateCohomologyFunctor n).map (shCounit H (shiftUpShortComplex B).X₃) := h
  rw [hRHS] at hCor
  rw [← hNu] at hCor
  -- Abbreviate the (heavy) connecting map by a local fvar so `cancel_epi` and the
  -- `Epi` instance from `hepi` match against `d` rather than re-`whnf`-ing the
  -- short-exactness term (ELABORATION.md technique 1).
  set d := TateCohomology.δ (coindRes_shortExact hS H) n with hd
  exact (cancel_epi d).mp hCor

/-- **Downward dimension-shift step, abstract form** (`foundations:shapiro`,
Prop. 1.13). For a short exact sequence `S : 0 → X₁ → X₂ → X₃ → 0` of `G`-modules
whose middle term is Tate-acyclic at degree `n` (`hmid`), if `cor ∘ tateSh = ν_*`
agrees for `X₁` at degree `n + 1`, then it agrees for `X₃` at degree `n`.

Proof: both sides are δ-functor morphisms sharing the same connecting maps
(`nuStar_comp_tateδ`, `corTateSh_comp_tateδ`); the target-side connecting map
`TateCohomology.δ hS n : Ĥⁿ(X₃) → Ĥⁿ⁺¹(X₁)` is a monomorphism because `Ĥⁿ(X₂) = 0`
(`TateCohomology.exact₃.mono_g`), so the agreement at `X₁, n+1` right-cancels to agreement
at `X₃, n`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — downward dim-shift step, abstract
theorem tateCor_tateSh_eq_pred_aux {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (H : Subgroup G) [Finite G] [Finite ↥H] [Finite (G ⧸ H)] (n : ℤ)
    (hmid : Limits.IsZero (tateCohomology S.X₂ n))
    (hstep :
        (tateSh H (Rep.res H.subtype S.X₁) (n + 1)).hom ≫ tateCor S.X₁ H (n + 1) =
          (tateCohomologyFunctor (n + 1)).map (shCounit H S.X₁)) :
    (tateSh H (Rep.res H.subtype S.X₃) n).hom ≫ tateCor S.X₃ H n =
      (tateCohomologyFunctor n).map (shCounit H S.X₃) := by
  have hnu := nuStar_comp_tateδ hS H n
  have hcor := corTateSh_comp_tateδ hS H n
  -- `TateCohomology.δ hS n` is mono: its left neighbour `Ĥⁿ(X₂) → Ĥⁿ(X₃)` vanishes since
  -- `Ĥⁿ(X₂) = 0`.
  have : Mono (TateCohomology.δ hS n) := (TateCohomology.exact₃ hS n).mono_g (hmid.eq_zero_of_src _)
  -- Right-cancel `TateCohomology.δ hS n`; rewrite the target side by the `cor ∘ tateSh` δ-square
  -- (`hcor`), then `hstep` and the `ν_*` δ-square (`hnu`). Rewriting keeps each match local;
  -- chaining the three equations with `Eq.trans`/`congrArg` instead makes the unifier compare
  -- whole composites across the spellings `indH H (Res S.X₁)` and
  -- `((restrictedShortComplex S H).map coind).X₁` of the same object, unfolding `≫`.
  rw [← cancel_mono (TateCohomology.δ hS n), ← hcor, hstep, hnu]

/-- **Downward dimension-shift step for the corestriction correspondence**
(`foundations:shapiro`, Prop. 1.13). Dual to the upward step
(`foundations-11-3-3-1-2-2`): if `cor ∘ tateSh = ν_*` holds for `shiftDown B` at
degree `n`, then it holds for `B` at degree `n - 1`. The agreement propagates
downward through the shift-down short exact sequence
`0 → shiftDown B → ind B → B → 0` (`shiftDownShortComplex`), whose middle term
`ind B` is Tate-acyclic (`isZero_tateCohomology_ind_full`), so
`TateCohomology.δ : Ĥⁿ⁻¹(B) → Ĥⁿ(shiftDown B)` is a monomorphism. Combined with the
δ-commutation squares (`foundations-11-3-3-1-2-1`), the base agreement
right-cancels to the shifted-down conclusion. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — downward dim-shift step
theorem tateCor_tateSh_eq_pred_of (B : Rep k G) (H : Subgroup G) [Finite G]
    [Finite ↥H] [Finite (G ⧸ H)] (n : ℤ)
    (hstep :
        (tateSh H (Rep.res H.subtype (shiftDown B)) n).hom ≫ tateCor (shiftDown B) H n =
          (tateCohomologyFunctor n).map (shCounit H (shiftDown B))) :
    (tateSh H (Rep.res H.subtype B) (n - 1)).hom ≫ tateCor B H (n - 1) =
      (tateCohomologyFunctor (n - 1)).map (shCounit H B) := by
  -- Apply the abstract step to `S = shiftDownShortComplex B` at degree `n - 1`
  -- (so the base degree `(n-1)+1 = n` matches `hstep`); `S.X₂ = ind B` is
  -- Tate-acyclic, `S.X₁ = shiftDown B`, `S.X₃ = B`.
  refine tateCor_tateSh_eq_pred_aux (shiftDownShortComplex_shortExact B) H (n - 1)
    (isZero_tateCohomology_ind_full B (n - 1)) ?_
  rw [show n - 1 + 1 = n from by ring]
  exact hstep

/-- **Corestriction correspondence** (blueprint `foundations:shapiro`, Prop. 1.13),
full Tate range. For a `G`-module `B` and `A = Res^G_H B`, the Tate Shapiro
isomorphism `tateSh` (`foundations-11-3-1`) followed by the Tate corestriction
`tateCor` (`TateCohomology.tateCor`, `foundations-10-2`) equals the
coefficient-functorial map `ν_*` on `Ĥⁿ(G, -)` induced by the counit
`ν : Ind^H_G(Res^G_H B) → B` (`shCounit`, `ν(x) = Σ_{σ ∈ G/H} σ · x(σ⁻¹)`), for
**all** `n ∈ ℤ`, including the seam degrees `Ĥ⁰`, `Ĥ⁻¹`.

Proof: both `ν_*` and `cor ∘ tateSh` are morphisms of δ-functors in `B` — they agree
in degree `0` (`tateCor_tateSh_eq_zero`), and dimension shifting propagates the
agreement to every degree. Formally this is an integer induction over `n`
(`Int.induction_on`), quantified over the coefficient module `C` so each step can
apply to the shifted module: the upward step `tateCor_tateSh_eq_succ_of` reduces
agreement for `C` at `n+1` to agreement for `shiftUp C` at `n`, and the downward
step `tateCor_tateSh_eq_pred_of` reduces agreement for `C` at `n-1` to agreement
for `shiftDown C` at `n`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — cor correspondence, all n∈ℤ
theorem tateCor_tateSh_eq (B : Rep k G) (H : Subgroup G) [Finite G] [Finite ↥H]
    (n : ℤ) :
    letI : Fintype (G ⧸ H) := Fintype.ofFinite _
    (tateSh H (Rep.res H.subtype B) n).hom ≫ tateCor B H n =
      (tateCohomologyFunctor n).map (shCounit H B) := by
  -- Integer induction over `n`, quantified over the coefficient module `C`, so
  -- the shift steps (which change `C` to `shiftUp C` / `shiftDown C`) can invoke
  -- the inductive hypothesis on the shifted module.
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  suffices h : ∀ (m : ℤ) (C : Rep k G),
      (tateSh H (Rep.res H.subtype C) m).hom ≫ tateCor C H m =
        (tateCohomologyFunctor m).map (shCounit H C) from h n B
  intro m
  induction m using Int.induction_on with
  | zero => intro C; exact tateCor_tateSh_eq_zero C H
  | succ i ih => intro C; exact tateCor_tateSh_eq_succ_of C H i (ih (shiftUp C))
  | pred i ih => intro C; exact tateCor_tateSh_eq_pred_of C H (-i) (ih (shiftDown C))

end CorCorrespondence

/-! ## Degree-0 characterization of Shapiro's isomorphism -/

section DegreeZero

variable (H : Subgroup G) (A : Rep k H)

set_option backward.isDefEq.respectTransparency false in
/-- **A `G`-invariant coinduced function is constant.** For `x ∈ (coind H.subtype A)ᴳ` and
`σ : G`, `x(σ) = x(1)`: evaluate the invariance `(coind H.subtype A).ρ σ x = x` at `1`.

The flag declares an `upstream` seam: Mathlib's `Representation.coind` body is ill-typed at
`.implicit` transparency (its `restrict` proof reads `coindV` membership by unfolding), so
evaluating `(coind φ ρ σ) f` at a point has no implicit route (task
port-debt-foundations-shapiro-1, dashboard/definitions/TateCohomology.shEval1.json). This lemma is
the single place where that evaluation happens; `shEval1` and `cor_comp_sh_eq_zero` consume it. -/
theorem coind_invariants_apply_eq (x : (coind H.subtype A).ρ.invariants) (σ : G) :
    (x.1 : G → A) σ = (x.1 : G → A) 1 := by
  have hinv : ((coind H.subtype A).ρ σ) x.1 = x.1 :=
    (Representation.mem_invariants _ _).1 x.2 σ
  have h2 := congrArg (fun z : A.ρ.coindV H.subtype => (z : G → A) 1) hinv
  simpa [Representation.coind_apply] using h2

/-- **Evaluation-at-1 on invariants.** For a `G`-invariant coinduced function
`x ∈ (coind H.subtype A)ᴳ`, its value `x(1) ∈ A` is `H`-invariant, so evaluation
at `1 : G` defines a `k`-linear map `(coind H.subtype A)ᴳ →ₗ[k] Aᴴ`.

Well-definedness: for `h : H`, the coinduction condition `mem_coindV`
(`x (H.subtype h * g) = A.ρ h (x g)`) at `g = 1` gives `x (H.subtype h) = A.ρ h (x 1)`,
and `G`-invariance of `x` gives `x (H.subtype h) = x 1`; hence `A.ρ h (x 1) = x 1`.

Note the codomain is `A.ρ.invariants` (the `H`-invariants `Aᴴ` of the `H`-module
`A`); when this lemma is consumed with `A := Rep.res H.subtype B` for a
`G`-module `B` (as in `foundations-11-2-3-1`), that is exactly
`(Rep.res H.subtype B).ρ.invariants`.
-- blueprint.tex foundations:shapiro (Prop. 1.13) — degree-0 Shapiro iso is eval-at-1 -/
noncomputable def shEval1 :
    (coind H.subtype A).ρ.invariants →ₗ[k] A.ρ.invariants where
  toFun x := ⟨(x.1 : G → A) 1, by
    rw [Representation.mem_invariants]
    intro h
    -- coinduction condition at `g = 1`
    have hc : (x.1 : G → A) (H.subtype h * 1) = A.ρ h ((x.1 : G → A) 1) :=
      (Representation.mem_coindV H.subtype A.ρ (x.1 : G → A)).1 x.1.2 h 1
    -- `G`-invariance of `x`: it is constant
    rw [mul_one, coind_invariants_apply_eq H A x (H.subtype h)] at hc
    exact hc.symm⟩
  map_add' x y := by
    apply Subtype.ext; rfl
  map_smul' r x := by
    apply Subtype.ext; rfl

-- Transparent wrapper: `shEval1` is the evaluation-at-`1` `LinearMap` on the coinduced module,
-- a `where`-structure with no content beyond its two projections; tagging it lets its consumers
-- (`sh_zero`) typecheck at `.implicit` transparency (PORT_STANDARD.md §5).
attribute [implicit_reducible] shEval1

@[simp]
lemma shEval1_coe_apply (x : (coind H.subtype A).ρ.invariants) :
    (shEval1 H A x : A) = (x.1 : G → A) 1 := rfl

-- `linYonedaPrecomp (barResolution k H) …` is typed at `(barResolution k H).complex` while
-- `inhomogeneousCochainsIso A` is typed at `barComplex k H`, and `shRes H` reaches the bar
-- resolution through `Functor.mapProjectiveResolution`: these two Mathlib definitions are opened
-- here instead of switching off `backward.isDefEq.respectTransparency`.
open groupCohomology in
attribute [local implicit_reducible] Rep.barResolution
  CategoryTheory.Functor.mapProjectiveResolution in
/-- **Degree-0 cochain identity behind `sh_zero`.** In degree `0`, the assembled cochain-level
Shapiro map `Θ = shPhi ≫ linYonedaPrecomp φ ≫ inhomogeneousCochainsIso.inv`
(`φ = barChangeOfGroupChainMap H`), transported through the evaluation isomorphisms
`cochainsIso₀`, is evaluation at `1` on the coinduced module (for all cochains, not only cocycles).
Extracted from `sh_zero` (step (D)). -/
theorem sh_zero_cochain :
    (shPhi H A ≫ linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H)
        (barChangeOfGroupChainMap (k := k) H) A ≫ (inhomogeneousCochainsIso A).inv).f 0 ≫
        (cochainsIso₀ A).hom
      = (cochainsIso₀ (Rep.coind.{u, u, u, u} H.subtype A)).hom ≫
        ModuleCat.ofHom ((LinearMap.proj 1 : (G → A.V) →ₗ[k] A.V) ∘ₗ
          (A.ρ.coindV H.subtype).subtype) := by
  -- Long proof (~80 lines), the three questions. Necessary? Mostly: it reads both sides at the
  -- single degree-0 bar generator through four Mathlib isos (`inhomogeneousCochainsIso` twice,
  -- `resCoindHomEquiv`, `cochainsIso₀`), none of which has a generator-evaluation API lemma, so
  -- the local `hcoev`/`evalG`/`hshphi`/`hsymm` are those lemmas. A general lemma to extract?
  -- `hcoev`/`evalG` are instances of "`inhomogeneousCochainsIso` evaluates at
  -- `single j (single 1 1)`", which belongs upstream next to `inhomogeneousCochainsIso`. Wrong
  -- construction or circular strategy? No: this is the direct computation (it was itself
  -- extracted from `sh_zero`, which is now under 70 lines).
  -- The `Rep.coind.{u, u, u, u}` pins fix the universes that elaborating `Rep.coind` under the
  -- one-universe `cochainsIso₀`/`inhomogeneousCochainsIso` would otherwise leave as postponed
  -- `max ?v u =?= u` constraints (no defeq caching while one is pending).
  set e1 : ↥(A.ρ.coindV H.subtype) →ₗ[k] A.V :=
    (LinearMap.proj 1 : (G → A.V) →ₗ[k] A.V) ∘ₗ (A.ρ.coindV H.subtype).subtype with he1
  set φ := barChangeOfGroupChainMap (k := k) H with hφ
  -- Combined degree-0 evaluation for the target `H`-side: `cochainsIso₀ A ∘ inv.f 0`
  -- reads a hom out of the bar resolution at its degree-0 generator.
  have hcoev : ∀ (w : ((Rep.barResolution k ↥H).complex.linearYonedaObj k A).X 0),
      (groupCohomology.cochainsIso₀ A).hom.hom
          (((groupCohomology.inhomogeneousCochainsIso A).inv.f 0).hom w)
        = (w : (Rep.barResolution k ↥H).complex.X 0 ⟶ A).hom
            (Finsupp.single (default : Fin 0 → ↥H) (MonoidAlgebra.single (1 : ↥H) 1)) := by
    intro w
    -- `hom.f 0 ∘ inv.f 0 = id`, and the forward iso reads a cochain at its generators.
    have hround : ((groupCohomology.inhomogeneousCochainsIso A).hom.f 0).hom
        (((groupCohomology.inhomogeneousCochainsIso A).inv.f 0).hom w) = w := by
      have hid := HomologicalComplex.congr_hom
        (groupCohomology.inhomogeneousCochainsIso A).inv_hom_id 0
      rw [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hid
      have hid' := congrArg ModuleCat.Hom.hom hid
      rw [ModuleCat.hom_comp, ModuleCat.hom_id] at hid'
      exact congrFun (congrArg DFunLike.coe hid') w
    have hevalA :
        (((groupCohomology.inhomogeneousCochainsIso A).hom.f 0).hom
            (((groupCohomology.inhomogeneousCochainsIso A).inv.f 0).hom w)).hom
          (Finsupp.single (default : Fin 0 → ↥H) (MonoidAlgebra.single (1 : ↥H) 1))
        = (((groupCohomology.inhomogeneousCochainsIso A).inv.f 0).hom w) default :=
      congrFun (LinearEquiv.apply_symm_apply
        (Rep.freeLiftLEquiv k ↥H (Fin 0 → ↥H) A)
        (((groupCohomology.inhomogeneousCochainsIso A).inv.f 0).hom w)) default
    rw [hround] at hevalA
    simp only [groupCohomology.cochainsIso₀, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom]
    exact hevalA.symm
  -- `evalG` : the forward `inhomogeneousCochainsIso` reads a cochain at its generators.
  have evalG : ∀ (c : (Fin 0 → G) → (Rep.coind.{u, u, u, u} H.subtype A)) (j : Fin 0 → G),
      (((groupCohomology.inhomogeneousCochainsIso
            (Rep.coind.{u, u, u, u} H.subtype A)).hom.f 0).hom c).hom
          (Finsupp.single j (MonoidAlgebra.single (1 : G) 1)) = c j :=
    fun c j => congrFun (LinearEquiv.apply_symm_apply
      (Rep.freeLiftLEquiv k G (Fin 0 → G) (Rep.coind.{u, u, u, u} H.subtype A)) c) j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  -- Unfold `Θ.f 0` as the composite of its three degree-0 components applied to `c`.
  have hshphi : ((shPhi H A).f 0).hom c
      = (Rep.resCoindHomEquiv H.subtype (Rep.free k G (Fin 0 → G)) A).symm
          (((groupCohomology.inhomogeneousCochainsIso
            (Rep.coind.{u, u, u, u} H.subtype A)).hom.f 0).hom c) := by
    simp only [shPhi, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.comp_f,
      groupCohomology.linearYonedaObjResProjectiveResolutionIso]
    rfl
  -- LHS
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Pointwise formula for `resCoindHomEquiv.symm` (evaluation-at-`1` of the coinduced hom).
  have hsymm : ∀ (u : ((Rep.barComplex k G).linearYonedaObj k
        (Rep.coind.{u, u, u, u} H.subtype A)).X 0) (p : Rep.free k G (Fin 0 → G)),
      ((Rep.resCoindHomEquiv H.subtype (Rep.free k G (Fin 0 → G)) A).symm u).hom p
        = (((u : Rep.free k G (Fin 0 → G) ⟶ Rep.coind.{u, u, u, u} H.subtype A).hom p :
            Rep.coind.{u, u, u, u} H.subtype A) : G → A) 1 := fun _ _ => rfl
  rw [hshphi]
  rw [hcoev]
  rw [linYonedaPrecomp_f_hom_apply]
  -- `(φ.f 0 ≫ g)` at the generator = `g` at `φ.f 0 (generator)`.
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, hφ, barChangeOfGroupChainMap_gen,
    show (H.subtype ∘ (default : Fin 0 → ↥H)) = (default : Fin 0 → G) from
      Subsingleton.elim _ _]
  rw [hsymm, evalG]
  -- RHS: `cochainsIso₀`/`e1` read off `c` at `default`; both sides are `(c default) 1`.
  dsimp only [Rep.coindFunctor_obj]
  unfold groupCohomology.cochainsIso₀
  rw [LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, he1,
    LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
    LinearEquiv.funUnique_apply, Function.eval_apply]

-- `sh_hom` rewrites `sh H A 0` (typed at `groupCohomology`) into `homologyMap (shPhi H A) 0 ≫ …`
-- (typed at `homology`), and `Θ` composes `linYonedaPrecomp (barResolution k H) …` with
-- `inhomogeneousCochainsIso A` (typed at `barComplex`): Mathlib's `groupCohomology` and
-- `Rep.barResolution` are opened here instead of switching off
-- `backward.isDefEq.respectTransparency`.
open groupCohomology in
-- `groupCohomology` is `@[implicit_reducible]` upstream (Mathlib v4.36); seal retired.
attribute [local implicit_reducible] Rep.barResolution in
/-- **Degree-0 Shapiro isomorphism is evaluation at `1`.** Transported through the
identifications `groupCohomology.H0Iso` of `H⁰(G, Ind^H_G A)` with `(Ind^H_G A)ᴳ`
and of `H⁰(H, A)` with `Aᴴ`, the Shapiro isomorphism `sh H A 0` coincides with the
evaluation-at-`1` map `shEval1 H A`.

This is the standard fact that in degree `0` Shapiro's isomorphism
`H⁰(G, Ind^H_G A) ≅ H⁰(H, A)` is the restriction of the `Res ⊣ Coind` adjunction
iso `(Ind^H_G A)ᴳ ≅ Aᴴ` given by evaluation at `1 : G`
(the projection `π : Ind^H_G A → A`, `x ↦ x(1)`).
-- blueprint.tex foundations:shapiro (Prop. 1.13) — degree-0 Shapiro iso is eval-at-1 -/
theorem sh_zero :
    (groupCohomology.H0Iso (coind H.subtype A)).inv ≫ (sh H A 0).hom ≫
        (groupCohomology.H0Iso A).hom
      = ModuleCat.ofHom (shEval1 H A) := by
  -- Long proof (~65 lines), the three questions. Necessary? Yes: three transports (cochains →
  -- cocycles via `cocyclesIso₀`, cocycles → homology via `homologyπ`, and the H-side glue
  -- `homologyπ_comp_groupCohomologyIso_inv_H0Iso`), each a short categorical step. A general
  -- lemma to extract? The cochain-level computation already is (`sh_zero_cochain`); the
  -- cocycle transport mirrors `cor_zero` but over a different map, so no shared lemma. Wrong
  -- construction or circular? No.
  -- Evaluation-at-`1` as a plain `k`-linear map on the coinduced module (no invariance).
  set e1 : ↥(A.ρ.coindV H.subtype) →ₗ[k] A.V :=
    (LinearMap.proj 1 : (G → A.V) →ₗ[k] A.V) ∘ₗ (A.ρ.coindV H.subtype).subtype with he1
  -- The explicit change-of-group chain map `bar_H → shRes H` (lifts the identity) and the
  -- assembled cochain-level Shapiro map `Θ : C(G, Coind A) → C(H, A)`.
  set φ := barChangeOfGroupChainMap (k := k) H with hφ
  set Θ := shPhi H A ≫ linYonedaPrecomp (Rep.barResolution k ↥H) (shRes H) φ A
      ≫ (groupCohomology.inhomogeneousCochainsIso A).inv with hΘ
  -- The `Rep.coind.{u, u, u, u}` pins in this proof fix the universes that elaborating
  -- `Rep.coind` under the one-universe `cochainsIso₀`/`cocyclesIso₀`/`iCocycles`/
  -- `inhomogeneousCochainsIso` would otherwise leave as postponed `max ?v u =?= u`
  -- constraints; while such a constraint is pending no defeq result is cached, and these
  -- `have`s re-run their `Rep`-level comparisons many times over.
  -- (D) Cochain-level identity: in degree 0, `Θ` transported through the evaluation
  -- isomorphisms `cochainsIso₀` is evaluation-at-`1` `e1` (holds for all cochains).
  have hcochain : Θ.f 0 ≫ (groupCohomology.cochainsIso₀ A).hom
      = (groupCohomology.cochainsIso₀ (Rep.coind.{u, u, u, u} H.subtype A)).hom
        ≫ ModuleCat.ofHom e1 := sh_zero_cochain H A
  -- Transport (D) to cocycles via `cocyclesIso₀`, exactly as in `cor_zero`.
  have hfA : (cocyclesIso₀ A).hom ≫ ModuleCat.ofHom A.ρ.invariants.subtype
      = iCocycles A 0 ≫ (cochainsIso₀ A).hom := by
    rw [← shortComplexH0_f]; exact cocyclesIso₀_hom_comp_f A
  have hfM : (cocyclesIso₀ (Rep.coind.{u, u, u, u} H.subtype A)).hom
        ≫ ModuleCat.ofHom (Rep.coind.{u, u, u, u} H.subtype A).ρ.invariants.subtype
      = iCocycles (Rep.coind.{u, u, u, u} H.subtype A) 0
        ≫ (cochainsIso₀ (Rep.coind.{u, u, u, u} H.subtype A)).hom := by
    rw [← shortComplexH0_f]; exact cocyclesIso₀_hom_comp_f (Rep.coind.{u, u, u, u} H.subtype A)
  have hmono : Mono (ModuleCat.ofHom A.ρ.invariants.subtype) :=
    (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
  have hnorm : ModuleCat.ofHom (shEval1 H A) ≫ ModuleCat.ofHom A.ρ.invariants.subtype
      = ModuleCat.ofHom (Rep.coind.{u, u, u, u} H.subtype A).ρ.invariants.subtype
        ≫ ModuleCat.ofHom e1 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  have cyc : HomologicalComplex.cyclesMap Θ 0 ≫ (cocyclesIso₀ A).hom
      = (cocyclesIso₀ (Rep.coind.{u, u, u, u} H.subtype A)).hom
        ≫ ModuleCat.ofHom (shEval1 H A) := by
    have heq : (HomologicalComplex.cyclesMap Θ 0 ≫ (cocyclesIso₀ A).hom)
          ≫ ModuleCat.ofHom A.ρ.invariants.subtype
        = ((cocyclesIso₀ (Rep.coind.{u, u, u, u} H.subtype A)).hom ≫ ModuleCat.ofHom (shEval1 H A))
          ≫ ModuleCat.ofHom A.ρ.invariants.subtype := by
      rw [Category.assoc, Category.assoc, hfA, hnorm,
        ← Category.assoc (cocyclesIso₀ (Rep.coind.{u, u, u, u} H.subtype A)).hom, hfM,
        ← Category.assoc (HomologicalComplex.cyclesMap Θ 0),
        HomologicalComplex.cyclesMap_i, Category.assoc, Category.assoc]
      exact congrArg (fun m => iCocycles (Rep.coind.{u, u, u, u} H.subtype A) 0 ≫ m) hcochain
    exact (cancel_mono (ModuleCat.ofHom A.ρ.invariants.subtype)).mp heq
  -- Assemble to homology: the coind-side `π` transport and the H-side degree-0 glue.
  have hglue := homologyπ_comp_groupCohomologyIso_inv_H0Iso A (shRes H) φ
    (by rw [hφ]; exact barChangeOfGroupChainMap_lifts_id H)
  -- Normalise `coind H.subtype A` to the functor form used by `shPhi`.
  change (groupCohomology.H0Iso ((coindFunctor k H.subtype).obj A)).inv ≫ (sh H A 0).hom ≫
      (groupCohomology.H0Iso A).hom = ModuleCat.ofHom (shEval1 H A)
  rw [Iso.inv_comp_eq, sh_hom]
  have : Epi ((inhomogeneousCochains ((coindFunctor k H.subtype).obj A)).homologyπ 0) :=
    inferInstance
  refine (cancel_epi ((inhomogeneousCochains ((coindFunctor k H.subtype).obj A)).homologyπ 0)).1 ?_
  rw [Category.assoc (HomologicalComplex.homologyMap (shPhi H A) 0)]
  rw [HomologicalComplex.homologyπ_naturality_assoc, hglue]
  rw [groupCohomology.π_comp_H0Iso_hom_assoc]
  rw [hΘ, HomologicalComplex.cyclesMap_comp, HomologicalComplex.cyclesMap_comp,
    Category.assoc, Category.assoc] at cyc
  exact cyc

end DegreeZero

/-! ## Corestriction correspondence in degree 0 -/

section DegreeZeroCounit

-- `groupCohomology.functor k G 0` is opened so that the closing
-- `rw [groupCohomology.functor_map, e3]` sees the `map` of the functor (Mathlib definition).
-- `groupCohomology.functor` is `@[implicit_reducible]` upstream (Mathlib v4.36); seal retired.
/-- **Corestriction correspondence, degree 0** (blueprint `foundations:shapiro`,
Prop. 1.13). The `n = 0` instance of `cor_comp_sh_eq`: the ordinary Shapiro
isomorphism `sh H (Res B) 0` followed by degree-0 corestriction `cor B H 0`
equals the coefficient-functorial counit map `ν_* = (functor k G 0).map ν`
(`ν = shCounit H B`).

Proof: transport through the degree-0 identifications
`groupCohomology.H0Iso` of `H⁰(G, Ind Res B)`, `H⁰(H, Res B)` and `H⁰(G, B)`
with the respective invariants. Under these, `sh H (Res B) 0` is evaluation at
`1` (`sh_zero`), `cor B H 0` is the coset-sum norm (`cor_zero`), and `ν_*` is the
induced map on invariants (`groupCohomology.map_id_comp_H0Iso_hom`). The claim
then reduces to the invariants identity `corNorm ∘ shEval1 = (invariantsFunctor).map ν`,
i.e. for a `G`-invariant coinduced function `x`, `Σ_{c∈H\G} c̄⁻¹·x(1) = Σ_{σ∈G/H} σ·x(σ⁻¹)`.
Since a `G`-invariant coinduced `x` is constant with `H`-invariant value `a = x(1)`,
both sides are `Σ σ·a` after the inversion reindexing `G/H ≃ H\G`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — cor correspondence, degree 0
theorem cor_comp_sh_eq_zero (B : Rep k G) (H : Subgroup G) [Finite (G ⧸ H)] :
    (sh H (Rep.res H.subtype B) 0).hom ≫ cor B H 0 =
      (groupCohomology.functor k G 0).map (shCounit H B) := by
  -- Long proof (~75 lines), the three questions. Necessary? Mostly: the categorical part is the
  -- last four lines; the bulk is the invariants identity `hinv` (a coset-sum reindexing by
  -- inversion `G ⧸ H ≃ H \ G`). A general lemma to extract? `hconst` ("a `G`-invariant coinduced
  -- function is constant") was shared with `shEval1`'s membership proof: extracted as
  -- `coind_invariants_apply_eq`, which also isolates the upstream `Representation.coind` seam.
  -- Wrong construction or circular? No. The `corNorm` value is read through its API lemma
  -- `corNorm_apply_coe` (task port-debt-foundations-shapiro-1-1).
  classical
  set A := Rep.res H.subtype B with hA
  -- A `G`-invariant coinduced function is constant (`coind_invariants_apply_eq`).
  have hconst : ∀ (x : (coind H.subtype A).ρ.invariants) (σ : G),
      (x.1 : G → A) σ = (x.1 : G → A) 1 := coind_invariants_apply_eq H A
  -- Its value at `1` is `H`-invariant.
  have ha : ∀ (x : (coind H.subtype A).ρ.invariants) (h : H),
      A.ρ h ((x.1 : G → A) 1) = (x.1 : G → A) 1 := by
    intro x h
    have hc := (Representation.mem_coindV H.subtype A.ρ (x.1 : G → A)).1 x.1.2 h 1
    rw [mul_one, hconst x (H.subtype h)] at hc
    exact hc.symm
  -- The invariants-level identity `corNorm ∘ shEval1 = (invariantsFunctor).map ν`.
  have hinv : ModuleCat.ofHom (shEval1 H A) ≫ ModuleCat.ofHom (corNorm B H)
      = (invariantsFunctor k G).map (shCounit H B) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    -- Reduce both sides to values: `corNorm` through its API lemma `corNorm_apply_coe`, the
    -- `invariantsFunctor` side through the rfl `hR` (Mathlib's `invariantsFunctor_map_hom`
    -- rewrites it to a term ill-typed at `.implicit`).
    have hR : ∀ y : (coind H.subtype A).ρ.invariants,
        Subtype.val (p := fun b => b ∈ B.ρ.invariants)
            (((invariantsFunctor k G).map (shCounit H B)).hom y)
          = (shCounit H B).hom (y.1 : (coind H.subtype (Rep.res H.subtype B)).V) := fun _ => rfl
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    rw [hR, corNorm_apply_coe, shEval1_coe_apply, shCounit_hom_apply, corNormRaw,
      LinearMap.sum_apply]
    -- Reindex the right-coset sum by inversion `e : G ⧸ H ≃ H \ G`.
    set e : G ⧸ H ≃ Quotient (QuotientGroup.rightRel H) :=
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm with he
    have heq : ∀ q : G ⧸ H, e q = Quotient.mk'' ((q.out : G)⁻¹) := by
      intro q
      change (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm q = _
      conv_lhs => rw [← Quotient.out_eq' q]
      rfl
    rw [← Equiv.sum_comp e (fun p : Quotient (QuotientGroup.rightRel H) =>
      B.ρ (corRep H p)⁻¹ ((x.1 : G → A) 1))]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    -- The right-hand term uses `x (q.out⁻¹) = x 1` (constancy).
    rw [hconst x ((q.out : G)⁻¹)]
    -- `corRep H (e q)` and `(q.out)⁻¹` represent the same right coset.
    have hmem : (q.out : G)⁻¹ * (corRep H (e q))⁻¹ ∈ H := by
      have hmk : (Quotient.mk'' (corRep H (e q)) : Quotient (QuotientGroup.rightRel H))
          = Quotient.mk'' ((q.out : G)⁻¹) := by
        rw [Quotient.mk''_eq_mk, corRep_spec]
        exact heq q
      have hrel := Quotient.exact' hmk
      rwa [QuotientGroup.rightRel_apply] at hrel
    -- Factor the corestriction representative through `q.out` and cancel `H`.
    have hfac : (corRep H (e q))⁻¹
        = (q.out : G) * ((q.out : G)⁻¹ * (corRep H (e q))⁻¹) := by group
    rw [hfac, map_mul, Module.End.mul_apply]
    congr 1
    have hha := ha x ⟨(q.out : G)⁻¹ * (corRep H (e q))⁻¹, hmem⟩
    rwa [Rep.coe_res_obj_ρ'] at hha
  -- Solve the two degree-0 transport squares for `cor` and `sh`.
  -- The iso in `e1'` is read off `sh_zero`'s statement: spelled out as
  -- `H0Iso (coind H.subtype A)` it carries `coind`'s universes as metavariables (see the
  -- universe pins in `sh_zero`), and unifying it with `sh_zero`'s statement then unfolds the
  -- composites, at several times the cost.
  have e1' := (Iso.inv_comp_eq _).1 (sh_zero H A)
  have e2' := (Iso.inv_comp_eq (groupCohomology.H0Iso A)).1 (cor_zero B H)
  have e3 := groupCohomology.map_id_comp_H0Iso_hom (shCounit H B)
  -- Postcompose with the iso `H0Iso B` and rewrite through the three squares.
  rw [← cancel_mono (groupCohomology.H0Iso B).hom, Category.assoc, e2',
    ← Category.assoc, e1', Category.assoc, hinv, groupCohomology.functor_map, e3]

end DegreeZeroCounit

/-! ## The corestriction correspondence `cor^H_G ∘ sh = ν_*` (ordinary range) -/

section CorCorrespondenceOrdinary

/-- **Acyclicity of `Ind^H_G(Res^G_H(Ind_G B))`** in ordinary cohomology
(blueprint `foundations:shapiro`, Prop. 1.13). The middle term of the shift-up
sequence `0 → B → Ind_G B → B₁ → 0` after applying `F = Ind^H_G ∘ Res^G_H` — the
`G`-module `Ind^H_G(Res^G_H(Ind_G B))` — is cohomologically trivial in positive
degrees: `Hⁿ⁺¹(G, Ind^H_G(Res^G_H(Ind_G B))) = 0`.

Proof: by Shapiro's isomorphism `sh` its cohomology is `Hⁿ⁺¹(H, Res^G_H(Ind_G B))`,
and the restriction of an induced module is again induced, hence acyclic over `H`
in positive degrees (`isZero_groupCohomology_ind`). This is the acyclicity carrier
making the connecting map an epimorphism in the upward dimension-shift step. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — acyclicity of the shift-up middle
theorem isZero_groupCohomology_coindRes_ind (B : Rep.{u} k G) (H : Subgroup G)
    (n : ℕ) :
    Limits.IsZero (groupCohomology (indH H (Rep.res H.subtype (ind B))) (n + 1)) := by
  refine Limits.IsZero.of_iso ?_ (sh H (Rep.res H.subtype (ind B)) (n + 1))
  exact isZero_groupCohomology_ind B H (n + 1) n.succ_pos

/-- **δ-commutation of `cor ∘ sh`** (blueprint `foundations:shapiro`, Prop. 1.13).
For a short exact sequence `S : 0 → X₁ → X₂ → X₃ → 0` of `G`-modules, the
composite `cor ∘ sh`, i.e. `(sh H (Res Xᵢ) m).hom ≫ cor Xᵢ H m`, is a morphism of
cohomological δ-functors in the coefficient module: it commutes with the group
cohomology connecting map `groupCohomology.δ`.

Assembled from the δ-commutation of Shapiro's isomorphism `sh` on the restricted
sequence (`sh_comm_δ`, applied to the `H`-side sequence `Res S`) and the
δ-commutation of corestriction (`cor_δ`, `CFT/Foundations/ChangeCompat.lean`).
Together with `shCounit_δ` this exhibits both sides of `cor_comp_sh_eq` as
morphisms of δ-functors sharing the same connecting maps. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — δ-commutation of cor∘sh
theorem corSh_comm_δ {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact)
    (H : Subgroup G) [Finite (G ⧸ H)] (n : ℕ) :
    groupCohomology.δ (shortExact_map_indResFunctor H hS) n (n + 1) rfl ≫
        ((sh H (Rep.res H.subtype S.X₁) (n + 1)).hom ≫ cor S.X₁ H (n + 1)) =
      ((sh H (Rep.res H.subtype S.X₃) n).hom ≫ cor S.X₃ H n) ≫ groupCohomology.δ hS n (n + 1) rfl :=
        by
  -- The `H`-side restricted sequence `Res S` and its `coindFunctor` image.
  have hY := (Rep.shortExact_res H.subtype).2 hS
  -- δ-commutation of Shapiro's `sh` (on `Res S`) and of corestriction `cor`.
  -- Pass `shortExact_map_indResFunctor H hS` as the coinduced-sequence witness so
  -- its connecting map is *syntactically* the same `d₁` used by `shCounit_δ`.
  have hSh0 := sh_comm_δ H hY (shortExact_map_indResFunctor H hS) n
  -- Coerce the module arguments from the functor-object form `(S.map Res).Xᵢ` to
  -- the `Rep.res H.subtype S.Xᵢ` form of the goal (defeq), so that `rw` below finds it.
  have hSh :
      (sh H (Rep.res H.subtype S.X₃) n).hom ≫ groupCohomology.δ hY n (n + 1) rfl =
        groupCohomology.δ (shortExact_map_indResFunctor H hS) n (n + 1) rfl ≫
          (sh H (Rep.res H.subtype S.X₁) (n + 1)).hom := hSh0
  -- Rewrite with the reassociated Shapiro square `hSh`, then the corestriction square
  -- (`cor_δ`). Abbreviating the connecting maps with `set` and chaining `congrArg` steps in a
  -- `calc` instead costs about twice the elaboration.
  rw [← reassoc_of% hSh, cor_δ hS H n (n + 1) rfl, Category.assoc]

/-- **Upward dimension-shift step for the corestriction correspondence**
(blueprint `foundations:shapiro`, Prop. 1.13). If `cor ∘ sh = ν_*` holds for the
shift-up module `shiftUp B` at degree `n`, then it holds for `B` at degree `n + 1`.

Proof: apply the two δ-commutation squares (`corSh_comm_δ`, `shCounit_δ`) to the
shift-up short exact sequence `S : 0 → B → Ind_G B → shiftUp B → 0`. Both share the
same connecting maps; the connecting map on the `F = Ind^H_G ∘ Res^G_H` side is an
epimorphism because the middle term `Ind^H_G(Res^G_H(Ind_G B))` is acyclic in
degree `n + 1` (`isZero_groupCohomology_coindRes_ind`). The degree-`n` hypothesis
for `shiftUp B` makes the two right-hand sides equal, so the composites with the
epi agree, and cancelling it yields the claim. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — upward dimension-shift step
theorem cor_comp_sh_eq_succ_of (B : Rep k G) (H : Subgroup G) [Finite (G ⧸ H)]
    (n : ℕ)
    (h : (sh H (Rep.res H.subtype (shiftUp B)) n).hom ≫ cor (shiftUp B) H n =
        (groupCohomology.functor k G n).map (shCounit H (shiftUp B))) :
    (sh H (Rep.res H.subtype B) (n + 1)).hom ≫ cor B H (n + 1) =
      (groupCohomology.functor k G (n + 1)).map (shCounit H B) := by
  have hS : (shiftUpShortComplex B).ShortExact := shiftUpShortComplex_shortExact B
  -- The `F`-applied connecting map is epi: the middle term `F(Ind_G B)` is acyclic
  -- in degree `n + 1`.
  have hz : Limits.IsZero (groupCohomology
      ((shiftUpShortComplex B).map
        (Rep.resFunctor H.subtype ⋙ Rep.coindFunctor k H.subtype)).X₂ (n + 1)) :=
    isZero_groupCohomology_coindRes_ind B H n
  have hepi : Epi (groupCohomology.δ (shortExact_map_indResFunctor H hS) n (n + 1) rfl) :=
    (groupCohomology.mapShortComplex₁_exact (shortExact_map_indResFunctor H hS) rfl).epi_f
      (hz.eq_of_tgt _ _)
  have hCor := corSh_comm_δ hS H n
  have hNu := shCounit_δ H hS n (n + 1) rfl
  -- Coerce the degree-`n` hypothesis (about `shiftUp B`) into the `X₃`-projection
  -- form matching `hCor`, rewrite it in, then swap in the `ν_*` δ-square `hNu` and
  -- cancel the epimorphism `d₁`.
  have hRHS :
      (sh H (Rep.res H.subtype (shiftUpShortComplex B).X₃) n).hom ≫
            cor (shiftUpShortComplex B).X₃ H n =
          (groupCohomology.functor k G n).map (shCounit H (shiftUpShortComplex B).X₃) := h
  -- Combine the two δ-squares purely with `trans`/`congrArg` (no `rw`, to avoid the
  -- motive-not-type-correct boundary between `indH H (Res Xᵢ)` and
  -- `((shiftUpShortComplex B).map (Res ⋙ Coind)).Xᵢ`), then cancel the epi `d₁`.
  have key := hCor.trans
    ((congrArg (fun m => m ≫ groupCohomology.δ hS n (n + 1) rfl) hRHS).trans hNu.symm)
  exact (cancel_epi (groupCohomology.δ (shortExact_map_indResFunctor H hS) n (n + 1) rfl)).mp key

/-- **Corestriction correspondence** (blueprint `foundations:shapiro`, Prop. 1.13),
ordinary cohomology range. For a `G`-module `B` and `A = Res^G_H B`, Shapiro's
isomorphism `sh` (`foundations:shapiro`) followed by corestriction `cor`
(`TateCohomology.cor`) equals the coefficient-functorial map `ν_*` on `Hⁿ(G, -)`
induced by the counit `ν : Ind^H_G(Res^G_H B) → B` (`shCounit`), for every `n : ℕ`.

Proof: both `ν_*` and `cor ∘ sh` are morphisms of δ-functors in `B` — they agree
in degree `0` (`cor_comp_sh_eq_zero`), and dimension shifting propagates the
agreement upward through the sequence `0 → B → Ind_G B → shiftUp B → 0`
(`cor_comp_sh_eq_succ_of`), the inductive hypothesis being applied to the shifted
module `shiftUp B`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — cor correspondence, all n∈ℕ
theorem cor_comp_sh_eq (B : Rep k G) (H : Subgroup G) [Finite (G ⧸ H)] (n : ℕ) :
    (sh H (Rep.res H.subtype B) n).hom ≫ cor B H n =
      (groupCohomology.functor k G n).map (shCounit H B) := by
  induction n generalizing B with
  | zero => exact cor_comp_sh_eq_zero B H
  | succ m ih => exact cor_comp_sh_eq_succ_of B H m (ih (shiftUp B))

end CorCorrespondenceOrdinary

end TateCohomology
