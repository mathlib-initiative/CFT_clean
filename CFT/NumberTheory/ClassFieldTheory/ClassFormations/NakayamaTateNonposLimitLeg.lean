/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonpos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.PontryaginColimitLimitGeneral

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalTrivializingSubsystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NakayamaTateNonposLayerNatural

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonposRelativeNTNatural


/-!
# Nakayama–Tate layer-duality **limit** leg (`i ≤ 0`), re-indexed over the cofinal subsystem

This module is the `i ≤ 0` (cofiltered-limit) mirror of the positive-degree
colimit leg `NakayamaTatePosColimitLeg.lean`
(`class-formations-8-1-1-1-2-1-3-1-2-1`).  It rebuilds the object iso and the
LIMIT assembly of the `i ≤ 0` regime of `cf:nakayama-tate-profinite`
(blueprint.tex `\label{cf:nakayama-tate-profinite}`) so that the profinite limit
`homTateProfiniteGrp A hA fm i hi ≅ ProfiniteGrp.limit (aLayerPontryaginDualDiagram
A (2 - i).toNat)` is built **entirely from the cofinal trivializing subsystem**
`A^U = A` — hence no longer consumes the refuted all-`U` per-layer natural iso
`layerNakayamaTateNatIso` / the refuted all-`N`
`relativeHomFixedLayerPontryaginEquiv`.

## Structure of the re-index (mirror of the positive leg)

* **`cofinalNonposLayerIsoComponent`** — for an object `V` of the trivializing
  subcategory `(trivializingProperty A).FullSubcategory` (carrying `V.property :
  A^{V.obj} = A`), the `FiniteGrp` isomorphism between the two finite-layer
  functors restricted (precomposed with `(trivializingProperty A).ι`) to the
  cofinal subsystem, built from the per-`U` **cofinal** layer duality
  `cofinalHomSideNonposLayerPontryaginEquiv` (`CofinalLayerHomTNNonpos.lean`,
  part (a), which does *not* consume the refuted all-`N`
  `relativeHomFixedLayerPontryaginEquiv`), packaged into `FiniteGrp` exactly as
  `layerNakayamaTatePosIsoComponent` does.

* **`cofinalNonposLayerNatIso`** — the packaged `NatIso` between the two restricted
  functors.  Its naturality square is stated on the trivializing subsystem (where
  it is genuinely provable — both endpoints trivialize `A`, so no refuted equiv is
  involved) and its proof is deferred to
  `class-formations-8-1-1-1-2-1-3-1-2-2-1-1`, exactly mirroring the positive-degree
  sibling `cofinalPosLayerAddNatIso` (`class-formations-8-1-1-1-2-1-3-1-2-1-1`).

* **`homTateProfiniteGrpCofinalLimitIso`** — the re-indexed limit iso
  `homTateProfiniteGrp A hA fm i hi ≅ ProfiniteGrp.limit (aLayerPontryaginDualDiagram
  A (2 - i).toNat)`.  `homTateProfiniteGrp` is by definition the cofiltered
  `limit` of the Hom-side finite-layer diagram over all `U`; we pull it back to the
  cofinal subsystem via `(Functor.Initial.limitIso (trivializingProperty A).ι
  _).symm` (initiality from `trivializingProperty_ι_initial`), transport across the
  cofinal layer natural iso via `HasLimit.isoOfNatIso`, push forward to the A-side
  limit over all `U` via `Functor.Initial.limitIso`, and reconcile the categorical
  limit with `ProfiniteGrp.limit` via `limit.isoLimitCone`.  This is the drop-in
  replacement for the `iso` in `nakayamaTateProfiniteNonpos` (`Reciprocity.lean`).

CONSTRAINTS.  Additive w.r.t. any false decls; cycle-safe (`ClassFormations`-local,
no `CFT/Duality/` import); carries `[Module.Finite ℤ A]`, `[Module.Free ℤ A]`; no
new axioms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] (hA : IsDiscrete A)
  {C : Rep ℤ G} (fm : FormationModule C)

/-- **Object component of the cofinal `i ≤ 0` layer Nakayama–Tate iso.**  For an
object `V` of the trivializing subcategory `(trivializingProperty A).FullSubcategory`
(so `V.property : A^{V.obj} = A`), the `FiniteGrp` isomorphism between the two
finite-layer functors — the Hom-side `tateProfiniteFiniteDiagramOfFinite` and the
A-side `aSideLayerDualFunctor` — restricted (precomposed with
`(trivializingProperty A).ι`) to the cofinal subsystem, built from the per-`U`
cofinal layer duality `cofinalHomSideNonposLayerPontryaginEquiv`.

Packaged from the underlying `MulEquiv` into `FiniteGrp` exactly as
`layerNakayamaTatePosIsoComponent` (`LayerHomTNPosPerU.lean`) does for the
positive-degree sibling. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, cofinal layer NT object iso, component)
noncomputable def cofinalNonposLayerIsoComponent (i : ℤ) (hi : i ≤ 0)
    (V : (trivializingProperty A).FullSubcategory) :
    haveI := neZero_twoSubToNat hi
    ((trivializingProperty A).ι ⋙
        tateProfiniteFiniteDiagramOfFinite ((Rep.ihom A).obj C) i hi
          (tateProfiniteLayersFinite_homRep A hA fm i hi)).obj V ≅
      ((trivializingProperty A).ι ⋙ aSideLayerDualFunctor A (2 - i).toNat).obj V :=
  haveI := neZero_twoSubToNat hi
  haveI hfinV : Finite ↥((tateProfiniteDiagram ((Rep.ihom A).obj C) i hi).obj
      ((trivializingProperty A).ι.obj V)) :=
    tateProfiniteLayersFinite_homRep A hA fm i hi ((trivializingProperty A).ι.obj V)
  haveI : Finite (Multiplicative ↥((tateProfiniteDiagram ((Rep.ihom A).obj C) i hi).obj
      ((trivializingProperty A).ι.obj V))) := hfinV
  let e := cofinalHomSideNonposLayerPontryaginEquiv A hA fm i hi V.obj V.property
  { hom := FiniteGrp.ofHom e.toMonoidHom
    inv := FiniteGrp.ofHom e.symm.toMonoidHom
    hom_inv_id := by
      apply ConcreteCategory.ext
      ext x
      exact e.symm_apply_apply x
    inv_hom_id := by
      apply ConcreteCategory.ext
      ext x
      exact e.apply_symm_apply x }

/-- The `forget₂`-image of the object component `cofinalNonposLayerIsoComponent … V` is the
per-`U` cofinal layer duality `cofinalHomSideNonposLayerPontryaginEquiv` (the API consumers
use instead of unfolding the `FiniteGrp` packaging). -/
theorem forget₂_map_cofinalNonposLayerIsoComponent_hom_apply (i : ℤ) (hi : i ≤ 0)
    (V : (trivializingProperty A).FullSubcategory)
    (x : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
      (Rep.quotientToInvariants ((Rep.ihom A).obj C) (V.obj : Subgroup G)))) :
    haveI := neZero_twoSubToNat hi
    (forget₂ FiniteGrp ProfiniteGrp).map (cofinalNonposLayerIsoComponent A hA fm i hi V).hom x
      = cofinalHomSideNonposLayerPontryaginEquiv A hA fm i hi V.obj V.property x :=
  rfl

/-- **The cofinal `i ≤ 0` layer Nakayama–Tate natural isomorphism**, between the
Hom-side finite-layer functor and the A-side layer-dual functor **restricted**
(precomposed with `(trivializingProperty A).ι`) to the cofinal trivializing
subsystem `A^U = A`.  Object-wise this is `cofinalNonposLayerIsoComponent`; its
naturality square is stated on the trivializing subsystem (where it is genuinely
provable — both endpoints trivialize `A`, no refuted equiv is involved) and its
proof is deferred to `class-formations-8-1-1-1-2-1-3-1-2-2-1-1`.

This is the cofinal replacement for the all-`U` `layerNakayamaTateNatIso`: it is
the input to the re-indexed limit leg `homTateProfiniteGrpCofinalLimitIso`, which
transfers it to the limit over all `U` via `Functor.Initial.limitIso` and so no
longer consumes the false all-`U` per-layer iso. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, cofinal layer NT natural iso)
noncomputable def cofinalNonposLayerNatIso (i : ℤ) (hi : i ≤ 0) :
    haveI := neZero_twoSubToNat hi
    (trivializingProperty A).ι ⋙
        tateProfiniteFiniteDiagramOfFinite ((Rep.ihom A).obj C) i hi
          (tateProfiniteLayersFinite_homRep A hA fm i hi) ≅
      (trivializingProperty A).ι ⋙ aSideLayerDualFunctor A (2 - i).toNat :=
  haveI := neZero_twoSubToNat hi
  NatIso.ofComponents (cofinalNonposLayerIsoComponent A hA fm i hi)
    (fun {V W} f => by
      -- Naturality on the trivializing subsystem.  Reduce the `FiniteGrp`/`NatIso`
      -- packaging to the underlying pointwise identity `e_W (Fmap f x) = Gmap f (e_V x)`
      -- (`ext x` + component/`FiniteGrp.ofHom`/functor-map simp lemmas), then factor
      -- `e_U = f1_U.trans (f2_U.trans f3_U)`
      -- (`cofinalHomSideNonposLayerPontryaginEquiv_factor`) on both sides and chain
      -- the three per-factor naturality lemmas
      -- (`cofinalNonposReductionFactor_naturality` / `RelativeNTFactor` / `ASideFactor`).
      ext x
      simp only [Functor.comp_map, cofinalNonposLayerIsoComponent]
      -- Underlying-transition reads: `F.map f`/`G.map f` are exactly the endpoint
      -- transitions of `NakayamaTateNonposLayerNatural`; `x` is re-bound at the layer carrier
      -- `Multiplicative Ĥⁱ(G/V, Hom(A,C)^V)` so the factor lemmas' motives typecheck.
      revert x
      change ∀ x : Multiplicative ↥((_root_.tateCohomologyFunctor i).obj
          (Rep.quotientToInvariants ((Rep.ihom A).obj C) (V.obj : Subgroup G))),
        cofinalHomSideNonposLayerPontryaginEquiv A hA fm i hi W.obj W.property
            (cofinalNonposHomTransition A i hi f x)
          = cofinalNonposATransition A i hi f
              (cofinalHomSideNonposLayerPontryaginEquiv A hA fm i hi V.obj V.property x)
      intro x
      simp only [cofinalHomSideNonposLayerPontryaginEquiv_factor, MulEquiv.trans_apply]
      rw [cofinalNonposReductionFactor_naturality,
          cofinalNonposRelativeNTFactor_naturality,
          cofinalNonposASideFactor_naturality])

/-- **Components of `cofinalNonposLayerNatIso`**: the component at `V` is
`cofinalNonposLayerIsoComponent`.  Consumers rewrite with this instead of unfolding
`cofinalNonposLayerNatIso`. -/
theorem cofinalNonposLayerNatIso_hom_app (i : ℤ) (hi : i ≤ 0)
    (V : (trivializingProperty A).FullSubcategory) :
    (cofinalNonposLayerNatIso A hA fm i hi).hom.app V =
      (cofinalNonposLayerIsoComponent A hA fm i hi V).hom :=
  rfl

/-- **The categorical limit of profinite groups is `ProfiniteGrp.limit`.**  `limit.isoLimitCone`
for Mathlib's explicit cone `ProfiniteGrp.limitCone F`, stated at `ProfiniteGrp.limit F` (the
explicit cone point up to Mathlib's relabelling).  Generic in `F`, so the relabelling is
checked once here rather than at every concrete diagram; consumers read coordinates through
`limitIsoProfiniteGrpLimit_hom_val`. -/
noncomputable def limitIsoProfiniteGrpLimit {J : Type} [SmallCategory J]
    (F : J ⥤ ProfiniteGrp.{0}) : limit F ≅ ProfiniteGrp.limit F :=
  limit.isoLimitCone ⟨_, ProfiniteGrp.limitConeIsLimit F⟩

/-- The `j`-coordinate of `limitIsoProfiniteGrpLimit F` is the limit leg `limit.π F j`. -/
theorem limitIsoProfiniteGrpLimit_hom_val {J : Type} [SmallCategory J]
    (F : J ⥤ ProfiniteGrp.{0}) (y : (limit F : ProfiniteGrp.{0})) (j : J) :
    ((limitIsoProfiniteGrpLimit F).hom y).val j = limit.π F j y := by
  rw [limitIsoProfiniteGrpLimit]
  exact ConcreteCategory.congr_hom
    (limit.isoLimitCone_hom_π ⟨_, ProfiniteGrp.limitConeIsLimit F⟩ j) y

/-- **The re-indexed `i ≤ 0` limit iso.**  Identifies the Hom-side profinite group
`homTateProfiniteGrp A hA fm i hi` (`= Ĥⁱ(G, Hom(A,C))`, the cofiltered limit of the
Hom-side finite layers) with the profinite limit
`ProfiniteGrp.limit (aLayerPontryaginDualDiagram A (2 - i).toNat)` of the A-side
layer Pontryagin duals, **assembled over the cofinal trivializing subsystem**.

`homTateProfiniteGrp` is by definition `limit (L ⋙ forget₂ FiniteGrp ProfiniteGrp)`
with `L = tateProfiniteFiniteDiagramOfFinite ((Rep.ihom A).obj C) i hi _`.  We pull
this back to the cofinal subsystem via `(Functor.Initial.limitIso
(trivializingProperty A).ι _).symm` (initiality from `trivializingProperty_ι_initial`),
transport across the cofinal layer natural iso `cofinalNonposLayerNatIso`
(whiskered into `ProfiniteGrp`) via `HasLimit.isoOfNatIso`, push forward to the
A-side limit over all `U` via `Functor.Initial.limitIso`, and reconcile the
categorical `limit` with `ProfiniteGrp.limit` via `limit.isoLimitCone`.

This is the drop-in replacement for the `iso` in `nakayamaTateProfiniteNonpos`
(`Reciprocity.lean`), removing its dependence on the refuted all-`U`
`layerNakayamaTateNatIso`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≤ 0, re-indexed cofinal limit iso)
noncomputable def homTateProfiniteGrpCofinalLimitIso (i : ℤ) (hi : i ≤ 0) :
    haveI := neZero_twoSubToNat hi
    homTateProfiniteGrp A hA fm i hi ≅
      ProfiniteGrp.limit (aLayerPontryaginDualDiagram A (2 - i).toNat) :=
  haveI := neZero_twoSubToNat hi
  -- `trivializingProperty_ι_initial` is stated for `Rep k G`, so its finiteness hypothesis is over
  -- `AddCommGroup.toIntModule`; ours is over `A.hV2` (the default since Mathlib #44219).
  haveI : @Module.Finite ℤ (↑A) _ _ (AddCommGroup.toIntModule _) := by
    convert (inferInstance : Module.Finite ℤ A) using 2
    exact Subsingleton.elim _ _
  haveI := trivializingProperty_ι_initial A hA
  let L := tateProfiniteFiniteDiagramOfFinite ((Rep.ihom A).obj C) i hi
    (tateProfiniteLayersFinite_homRep A hA fm i hi)
  let R := aSideLayerDualFunctor A (2 - i).toNat
  let forg := forget₂ FiniteGrp ProfiniteGrp
  let w : ((trivializingProperty A).ι ⋙ (L ⋙ forg)) ≅
      ((trivializingProperty A).ι ⋙ (R ⋙ forg)) :=
    Functor.isoWhiskerRight (cofinalNonposLayerNatIso A hA fm i hi) forg
  (Functor.Initial.limitIso (trivializingProperty A).ι (L ⋙ forg)).symm ≪≫
    HasLimit.isoOfNatIso w ≪≫
      Functor.Initial.limitIso (trivializingProperty A).ι (R ⋙ forg) ≪≫
        limitIsoProfiniteGrpLimit (aLayerPontryaginDualDiagram A (2 - i).toNat)

end ClassFieldTheory
