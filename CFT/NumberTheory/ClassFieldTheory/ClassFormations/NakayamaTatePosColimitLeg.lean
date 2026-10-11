/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerHomTNPosPerU

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.PontryaginLimitColimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNPos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalTrivializingSubsystem

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalPosLayerTransitionNaturality


/-!
# Nakayama–Tate layer-duality colimit leg (`i ≥ 2`)

This module assembles the **`e1 ∘ e2` half** of the `i ≥ 2` regime of
`cf:nakayama-tate-profinite` (the parent equiv `nakayamaTateProfinitePosAddEquiv`,
`class-formations-8-3-1`, whose dual-of-limit `e3` half is already discharged via
`tateProfiniteLayerPontryaginDualEquiv`).

For a profinite group `G`, coefficients `C` with `fm : FormationModule C`, a
discrete `G`-module `A` finitely generated and `ℤ`-free, and `2 ≤ i`, it produces
the bare additive iso
`↥(tateProfinite (Hom A C) i) ≃+ ↥(colimit (layerPontryaginDualFunctor A (2 - i) _))`,
identifying the internal-hom Tate group `Ĥⁱ(G, Hom(A,C))` with the filtered
colimit of the A-side layer duals `colim_U (Ĥ^{2-i}(G/U, A^U))ᵛ`.

## Structure of the assembly

* **`homTatePosColimitEquiv`** (`e1`, proved here): the definitional identification
  `tateProfinite (Hom A C) i = colimit (finiteLayerSystem (Hom A C) i.toNat)` in
  `ModuleCat ℤ` for `i ≥ 1` (`tateProfinite_of_pos`, `profinite-cohom:colim`),
  read off as an `AddEquiv` of the underlying groups via `eqToIso`.

* **`homLayerColimitDualEquiv`** (`e2` + the category bridge, re-indexed over the
  cofinal `A^U = A` subsystem, `class-formations-8-1-1-1-2-1-3-1-2-1`): the
  **cofinal** layer Nakayama–Tate natural isomorphism `cofinalPosLayerAddNatIso`
  (built from `cofinalHomSidePosLayerPontryaginEquiv`, which does *not* consume the
  refuted all-`N` `relativeHomFixedLayerPontryaginEquiv`) pushed through the
  filtered colimit over the cofinal subsystem (`HasColimit.isoOfNatIso`) and
  transferred to the colimit over the full index via
  `Functor.Final.colimitIso (trivializingProperty A).ι.op _`, reconciled across the
  `ModuleCat ℤ` / `AddCommGrpCat` and additive/multiplicative bridges so the target
  is `colimit (layerPontryaginDualFunctor A (2 - i) _)`.  `aSidePosLayerDualFunctor`
  (FiniteGrp, `PontryaginDual (Multiplicative layer)`) and `layerPontryaginDualFunctor`
  (AddCommGrpCat, `Additive (PontryaginDual (Multiplicative layer))`) are the same
  diagram in different categories with identical transition maps
  (`PontryaginDual.map (layerHomToMulCont …)`).

* **`nakayamaTatePosColimitLeg`** (`e1 ∘ e2`, proved here): the composite `≃+`,
  used to discharge `nakayamaTateProfinitePosColimitAddEquiv` in
  `Reciprocity.lean`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Opposite TateCohomology
open ContinuousCohomology

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] {C : Rep ℤ G}

/-- Extract the underlying `MulEquiv` of an isomorphism in `FiniteGrp`, by mapping
through the induced functor to `GrpCat` and reading off `groupIsoToMulEquiv`. -/
noncomputable def finiteGrpIsoMulEquiv {X Y : FiniteGrp} (e : X ≅ Y) : X ≃* Y :=
  ((inducedFunctor FiniteGrp.toGrp).mapIso e).groupIsoToMulEquiv

theorem finiteGrpIsoMulEquiv_apply {X Y : FiniteGrp} (e : X ≅ Y) (x : X) :
    finiteGrpIsoMulEquiv e x = (ConcreteCategory.hom e.hom) x := rfl

/-- **`e1` — the Hom-side positive-degree colimit identification.**  For `2 ≤ i`
(so `i ≥ 1`), `tateProfinite (Hom A C) i` is *by definition* the filtered inflation
colimit of the finite layers `finiteLayerSystem (Hom A C) i.toNat`
(`tateProfinite_of_pos`, `profinite-cohom:colim`); this reads off that definitional
equality of `ModuleCat ℤ` objects as an `AddEquiv` of the underlying groups. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, e1: Hom-side colimit identification)
noncomputable def homTatePosColimitEquiv (i : ℤ) (hi : 2 ≤ i) :
    ↥(tateProfinite ((Rep.ihom A).obj C) i) ≃+
      ↥(colimit (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat)) :=
  (eqToIso (tateProfinite_of_pos ((Rep.ihom A).obj C) i (by omega))).toLinearEquiv.toAddEquiv

/-- **Source-side colimit reinterpretation (`ModuleCat ℤ → AddCommGrpCat`).**  The
forgetful functor `forget₂ (ModuleCat ℤ) AddCommGrpCat` is an equivalence of
categories (`(forget₂ (ModuleCat ℤ) AddCommGrpCat).asEquivalence`), hence preserves
the filtered colimit of `finiteLayerSystem (Hom A C) i.toNat`.  This packages the
resulting `preservesColimitIso` as a bare `AddEquiv` between the underlying groups,
identifying `colimit (finiteLayerSystem …)` (computed in `ModuleCat ℤ`) with the
colimit of its reinterpretation in `AddCommGrpCat`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, e2 source colimit reinterpretation)
noncomputable def homColimitForgetEquiv (i : ℤ) (_hi : 2 ≤ i) :
    ↥(colimit (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat)) ≃+
      ↥(colimit (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat ⋙
          forget₂ (ModuleCat ℤ) AddCommGrpCat)) :=
  (preservesColimitIso (forget₂ (ModuleCat ℤ) AddCommGrpCat)
    (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat)).addCommGroupIsoToAddEquiv

/-- **Object component of the *cofinal* `AddCommGrpCat` natural iso** (`i ≥ 2`).
For an object `V` of the opposite trivializing subsystem
`((trivializingProperty A).FullSubcategory)ᵒᵖ` — carrying `V.unop.property :
A^{V.unop.obj} = A` — this is the `AddCommGrpCat` isomorphism between the two
restricted functors at `V`, built from the per-`U` **cofinal** layer
Nakayama–Tate `MulEquiv` `cofinalHomSidePosLayerPontryaginEquiv` at
`U := op V.unop.obj` (with the trivializing hypothesis `V.unop.property`).

Unlike the all-`U` `layerNakayamaTatePosNatIso`, this uses
`cofinalHomSidePosLayerPontryaginEquiv`, which does **not** consume the refuted
all-`N` `relativeHomFixedLayerPontryaginEquiv`: on the trivializing subsystem the
reduction group is `W = U.unop` itself, so the induced `N` acts trivially and the
relative NT factor is a direct instance of
`cofinalLayerNakayamaTatePontryaginEquiv`.  The transport into `AddCommGrpCat`
(via `MulEquiv.toAdditiveRight` + `AddEquiv.toAddCommGrpIso`) mirrors the old
`homLayerAddIsoComponent`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, cofinal e2 AddCommGrpCat iso, object component)
noncomputable def cofinalPosLayerAddIsoComponent (hA : IsDiscrete A)
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    (V : ((trivializingProperty A).FullSubcategory)ᵒᵖ) :
    ((trivializingProperty A).ι.op ⋙
        (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat ⋙
          forget₂ (ModuleCat ℤ) AddCommGrpCat)).obj V ≅
      ((trivializingProperty A).ι.op ⋙
        layerPontryaginDualFunctor A (2 - i) (by omega)).obj V :=
  letI e : ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj
        (Opposite.op V.unop.obj)) ≃+
      Additive (PontryaginDual (Multiplicative
        ↥((tateProfiniteDiagram A (2 - i) (by omega)).obj V.unop.obj))) :=
    MulEquiv.toAdditiveRight
      (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi
        (Opposite.op V.unop.obj) V.unop.property)
  AddEquiv.toAddCommGrpIso
    (X := ((trivializingProperty A).ι.op ⋙
        (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat ⋙
          forget₂ (ModuleCat ℤ) AddCommGrpCat)).obj V)
    (Y := ((trivializingProperty A).ι.op ⋙
        layerPontryaginDualFunctor A (2 - i) (by omega)).obj V)
    e

omit [TotallyDisconnectedSpace G] in
/-- **Element form of `cofinalPosLayerAddIsoComponent`**: the component is the transported
cofinal layer Nakayama–Tate equivalence `cofinalHomSidePosLayerPontryaginEquiv` at
`U := op V.unop.obj`.  Consumers rewrite with this instead of unfolding the definition. -/
theorem cofinalPosLayerAddIsoComponent_hom_apply (hA : IsDiscrete A)
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    (V : ((trivializingProperty A).FullSubcategory)ᵒᵖ)
    (y : ↥((finiteLayerSystem ((Rep.ihom A).obj C) i.toNat).obj (op V.unop.obj))) :
    (cofinalPosLayerAddIsoComponent A hA fm i hi V).hom y =
      MulEquiv.toAdditiveRight
        (cofinalHomSidePosLayerPontryaginEquiv A hA fm i hi (op V.unop.obj) V.unop.property) y :=
  rfl

-- The naturality `simp only` unfolds the nested `AddEquiv.toAddCommGrpIso` / cofinal
-- layer-duality carriers past the default `maxRecDepth` (512): load-bearing, measured.
set_option maxRecDepth 4000 in
/-- **The cofinal positive-degree `AddCommGrpCat` natural iso** (`i ≥ 2`), between
the Hom-side finite-layer functor and the A-side layer-dual functor **restricted**
(precomposed with `(trivializingProperty A).ι.op`) to the cofinal trivializing
subsystem `A^U = A`.  Object-wise this is `cofinalPosLayerAddIsoComponent`; its
naturality square is stated on the trivializing subsystem (where it is genuinely
provable — no refuted equiv involved).  Its proof reduces (verified by `simp`) the
categorical/bridge packaging away to the pure per-transition intertwining
`cofinalPosLayerTransitionNaturality`, whose remaining group-theoretic content is
deferred to `class-formations-8-1-1-1-2-1-3-1-2-1-1-1`.

This is the cofinal replacement for `homLayerAddNatIso`: it is the input to the
re-indexed colimit leg, which transfers it to the full index via
`Functor.Final.colimitIso` and so no longer consumes the false all-`U`
`layerNakayamaTatePosNatIso`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, cofinal e2 AddCommGrpCat natural iso)
noncomputable def cofinalPosLayerAddNatIso (hA : IsDiscrete A) (fm : FormationModule C)
    (i : ℤ) (hi : 2 ≤ i) :
    (trivializingProperty A).ι.op ⋙
        (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat ⋙
          forget₂ (ModuleCat ℤ) AddCommGrpCat) ≅
      (trivializingProperty A).ι.op ⋙ layerPontryaginDualFunctor A (2 - i) (by omega) :=
  NatIso.ofComponents (cofinalPosLayerAddIsoComponent A hA fm i hi)
    (fun {V W} f => by
      -- Reduce the `AddCommGrpCat`/`NatIso` naturality square to the pure per-transition
      -- intertwining of the underlying cofinal layer duality `MulEquiv`s: `simp` discharges
      -- the categorical/bridge packaging (composition, component `.hom`,
      -- `AddEquiv`/`Additive` transport), leaving exactly
      -- `cofinalPosLayerTransitionNaturality`.
      ext x
      simp only [Functor.comp_map, CategoryTheory.comp_apply,
        cofinalPosLayerAddIsoComponent, AddEquiv.toAddCommGrpIso_hom, AddCommGrpCat.hom_ofHom,
        AddEquiv.coe_toAddMonoidHom]
      exact cofinalPosLayerTransitionNaturality A hA fm i hi f x)

omit [TotallyDisconnectedSpace G] in
/-- **Components of `cofinalPosLayerAddNatIso`**: the component at `V` is
`cofinalPosLayerAddIsoComponent`.  Consumers rewrite with this instead of unfolding
`cofinalPosLayerAddNatIso`. -/
theorem cofinalPosLayerAddNatIso_hom_app (hA : IsDiscrete A)
    (fm : FormationModule C) (i : ℤ) (hi : 2 ≤ i)
    (V : ((trivializingProperty A).FullSubcategory)ᵒᵖ) :
    (cofinalPosLayerAddNatIso A hA fm i hi).hom.app V =
      (cofinalPosLayerAddIsoComponent A hA fm i hi V).hom :=
  rfl

/-- **`e2` + the cross-category reconciliation, re-indexed over the cofinal
subsystem.**  The cofinal layer Nakayama–Tate natural isomorphism
`cofinalPosLayerAddNatIso` (between the two functors restricted to the cofinal
trivializing subsystem `A^U = A`) is pushed through the filtered colimit over the
cofinal subsystem (`HasColimit.isoOfNatIso`) and transferred to the colimit over
the full index `(OpenNormalSubgroup G)ᵒᵖ` on both sides via
`Functor.Final.colimitIso (trivializingProperty A).ι.op _` (finality from
`trivializingProperty_ι_op_final`).  Precomposed with the source-side colimit
reinterpretation `homColimitForgetEquiv`, this identifies
`colimit (finiteLayerSystem (Hom A C) i.toNat)` (in `ModuleCat ℤ`) with
`colimit (layerPontryaginDualFunctor A (2 - i) _)` (in `AddCommGrpCat`).

This re-index consumes `cofinalHomSidePosLayerPontryaginEquiv` (via
`cofinalPosLayerAddNatIso`) rather than the all-`U` `layerNakayamaTatePosNatIso`,
so the positive-degree colimit leg no longer routes through the refuted all-`N`
`relativeHomFixedLayerPontryaginEquiv`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, e2: cofinal colimit of layer Nakayama–Tate isos)
noncomputable def homLayerColimitDualEquiv (hA : IsDiscrete A) (fm : FormationModule C)
    (i : ℤ) (hi : 2 ≤ i) :
    ↥(colimit (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat)) ≃+
      ↥(colimit (layerPontryaginDualFunctor A (2 - i) (by omega))) :=
  -- `trivializingProperty_ι_op_final` is stated for `Rep k G`, so its finiteness hypothesis is over
  -- `AddCommGroup.toIntModule`; ours is over `A.hV2` (the default since Mathlib #44219).
  haveI : @Module.Finite ℤ (↑A) _ _ (AddCommGroup.toIntModule _) := by
    convert (inferInstance : Module.Finite ℤ A) using 2; exact Subsingleton.elim _ _
  haveI := trivializingProperty_ι_op_final A hA
  (homColimitForgetEquiv A i hi).trans
    (((Functor.Final.colimitIso (trivializingProperty A).ι.op
        (finiteLayerSystem ((Rep.ihom A).obj C) i.toNat ⋙
          forget₂ (ModuleCat ℤ) AddCommGrpCat)).symm.addCommGroupIsoToAddEquiv).trans
      (((HasColimit.isoOfNatIso
          (cofinalPosLayerAddNatIso A hA fm i hi)).addCommGroupIsoToAddEquiv).trans
        (Functor.Final.colimitIso (trivializingProperty A).ι.op
          (layerPontryaginDualFunctor A (2 - i)
            (by omega))).addCommGroupIsoToAddEquiv))

/-- **`e1 ∘ e2` — the Nakayama–Tate layer-duality colimit leg (`i ≥ 2`).**
Identifies the internal-hom Tate group `Ĥⁱ(G, Hom(A,C))` with the filtered colimit
of the A-side layer duals `colim_U (Ĥ^{2-i}(G/U, A^U))ᵛ`, as the composite of the
Hom-side colimit identification `homTatePosColimitEquiv` (`e1`) with the layer
Nakayama–Tate colimit reconciliation `homLayerColimitDualEquiv` (`e2`).  This is
the `e1 ∘ e2` half of `nakayamaTateProfinitePosAddEquiv`
(`class-formations-8-3-1`); the dual-of-limit `e3` half is handled separately via
`tateProfiniteLayerPontryaginDualEquiv`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, colimit/Nakayama–Tate leg)
noncomputable def nakayamaTatePosColimitLeg (hA : IsDiscrete A) (fm : FormationModule C)
    (i : ℤ) (hi : 2 ≤ i) :
    ↥(tateProfinite ((Rep.ihom A).obj C) i) ≃+
      ↥(colimit (layerPontryaginDualFunctor A (2 - i) (by omega))) :=
  (homTatePosColimitEquiv A i hi).trans (homLayerColimitDualEquiv A hA fm i hi)

end ClassFieldTheory
