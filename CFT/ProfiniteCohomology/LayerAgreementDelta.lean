/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.FiniteGroupCohomology
import CFT.ProfiniteCohomology.ContinuousDimensionShiftLES
import CFT.ProfiniteCohomology.ContinuousDimensionShift
import CFT.Foundations.ChangeCompat
import CFT.ProfiniteCohomology.LayerAgreement

/-!
# Natural chain-iso `forgottenContCochainComplex ≅ cochainsFunctor` over finite discrete `Q`

For a group `Q` carrying the profinite-group instances
(`IsTopologicalGroup`, `CompactSpace`, `TotallyDisconnectedSpace`)
together with `DiscreteTopology Q` — the situation of a finite discrete quotient
`Q = G ⧸ U` — this module assembles the two existing chain-level identifications
into a **natural isomorphism of functors** `Rep k Q ⥤ CochainComplex (ModuleCat k) ℕ`

  `forgottenContCochainComplexNatIso :`
    `forgottenContCochainComplex (k := k) (H := Q) ≅ groupCohomology.cochainsFunctor k Q`

where
`forgottenContCochainComplex = discreteModelFunctor ⋙ homogeneousCochainsFunctor k Q ⋙
forgetCochainComplex k` (`ContinuousDimensionShiftLES.lean`) sends `A` to the
forgotten continuous homogeneous cochain complex of the discrete model of `A`,
and `groupCohomology.cochainsFunctor k Q` sends `A` to `inhomogeneousCochains A`.

## Construction

The degree-`n` component on `A : Rep k Q` is the composite of the
change-of-variables chain iso
`homogInhomogCochainIso A hDisc`
(`ColimitBridge.lean`; valid because for `DiscreteTopology Q` every `A` is a
discrete `Q`-module) with the "all cochains are continuous over a finite discrete
group" chain iso `finiteContCochainComplexIso A`
(`FiniteGroupCohomology.lean`; `contCochainComplex A ≅ inhomogeneousCochains A`).

The naturality square is exactly the composition of the two existing
coefficient-naturality lemmas
`homogInhomogCochainIso_naturality` and `finiteContCochainComplexIso_naturality`;
no new mathematical content is required, so the natural iso is fully proved (no
`sorry`).

This module is stated on Mathlib's `TopRep` / object-level continuous-cohomology API
(Mathlib #41144; Edison's ruling of 2026-09-30, `tasks/sources/CONTCOHOM_TOPREP.md` §2):
`fixedRep B U` is Mathlib's `Rep.quotientToInvariants B U`, `fixedRepTop B U` is
`(relInvariantsFunctor k U).obj (discreteModel B)`, identified with
`discreteModel (Rep.quotientToInvariants B U)` by `relInvariantsDiscreteModelIso` (Part (2)).
Declaration names and content are unchanged; the only hypotheses dropped are section instance
binders the proofs no longer use (`[T2Space Q]`, and `omit … in` on single declarations).

-- blueprint.tex foundations:les / profinite-cohom:colim
-/

open CategoryTheory ContinuousCohomology

namespace CFT.ProfiniteCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [CompactSpace Q] [TotallyDisconnectedSpace Q] [DiscreteTopology Q]

/-- A compact discrete space is finite; supplied so the finite-group inputs
(`finiteContCochainComplexIso`, `homogInhomogCochainIso_naturality`) resolve. -/
instance (priority := 100) : Finite Q := finite_of_compact_of_discrete


/-- **Degreewise/complex-level component of the natural iso on `A : Rep k Q`.**

`forgottenContCochainComplex.obj A =
(forgetCochainComplex k).obj (homogeneousCochains (discreteModel A))`
is identified with `inhomogeneousCochains A = (cochainsFunctor k Q).obj A` by
composing the homogeneous↔inhomogeneous change of variables with the
finite-group "all cochains continuous" identification. -/
-- blueprint.tex profinite-cohom:colim (finite discrete: forgotten cont. = inhomog. cochains)
noncomputable def forgottenContCochainComplexIso (A : Rep k Q) :
    (forgottenContCochainComplex (k := k) (H := Q)).obj A ≅
      (groupCohomology.cochainsFunctor k Q).obj A :=
  homogInhomogCochainIso A (fun _ => isOpen_discrete _) ≪≫ finiteContCochainComplexIso A

/-- The `.hom` of `forgottenContCochainComplexIso` spelled out with the literal
discreteness witness `fun _ => isOpen_discrete _`, so it matches the coefficient
naturality lemmas verbatim (avoiding a packed `_proof` term). -/
theorem forgottenContCochainComplexIso_hom (A : Rep k Q) :
    (forgottenContCochainComplexIso A).hom
      = (homogInhomogCochainIso A (fun _ => isOpen_discrete _)).hom ≫
          (finiteContCochainComplexIso A).hom :=
  rfl

/-- **Naturality of `forgottenContCochainComplexIso` in the coefficient.**

The assembled degreewise iso intertwines `forgottenContCochainComplex.map f`
(= the forgotten homogeneous coefficient chain map) with Mathlib's
`cochainsMap (MonoidHom.id Q) f`. This is exactly the composition of the two
existing coefficient-naturality lemmas `homogInhomogCochainIso_naturality` and
`finiteContCochainComplexIso_naturality`; the opening `change` puts the composite
functor `.map` into the literal `(forgetCochainComplex k).map ((homogeneousCochains
k Q).map (discreteModelFunctor.map f))` form those lemmas expect. -/
-- blueprint.tex foundations:les / profinite-cohom:colim
theorem forgottenContCochainComplexIso_naturality {A B : Rep k Q} (f : A ⟶ B) :
    (forgottenContCochainComplex (k := k) (H := Q)).map f ≫
        (forgottenContCochainComplexIso B).hom
      = (forgottenContCochainComplexIso A).hom ≫
          groupCohomology.cochainsMap (MonoidHom.id Q) f := by
  -- `forgottenContCochainComplex.map f` is the forgotten coefficient chain map
  -- `cochainsMap (ContinuousMonoidHom.id Q) (discreteModelFunctor.map f)` (all three factors of
  -- the composite functor are `@[implicit_reducible]`); paste the two coefficient-naturality
  -- squares.
  have h1 := homogInhomogCochainIso_naturality (k := k) f
  have h2 := finiteContCochainComplexIso_naturality (k := k) f
  rw [forgottenContCochainComplexIso_hom, forgottenContCochainComplexIso_hom]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)))

/-- **The natural chain-complex functor isomorphism** identifying the forgotten
continuous cochain complex with `inhomogeneousCochains` over a finite discrete
`Q`.

The naturality square (that the assembled degreewise iso commutes with
`forgottenContCochainComplex.map`/`cochainsMap`) is the composition of the two
existing coefficient-naturality lemmas
`homogInhomogCochainIso_naturality` and `finiteContCochainComplexIso_naturality`. -/
-- blueprint.tex foundations:les / profinite-cohom:colim (natural chain iso over finite discrete Q)
noncomputable def forgottenContCochainComplexNatIso :
    forgottenContCochainComplex (k := k) (H := Q) ≅ groupCohomology.cochainsFunctor k Q :=
  NatIso.ofComponents (fun A => forgottenContCochainComplexIso A)
    (fun f => forgottenContCochainComplexIso_naturality f)

@[simp]
theorem forgottenContCochainComplexNatIso_hom_app (A : Rep k Q) :
    (forgottenContCochainComplexNatIso (k := k) (Q := Q)).hom.app A
      = (forgottenContCochainComplexIso A).hom :=
  rfl

@[simp]
theorem forgottenContCochainComplexNatIso_inv_app (A : Rep k Q) :
    (forgottenContCochainComplexNatIso (k := k) (Q := Q)).inv.app A
      = (forgottenContCochainComplexIso A).inv :=
  rfl

/-! ## Part (1): δ-compatibility over a finite discrete profinite group `Q`

The continuous LES connecting map `CFT.ProfiniteCohomology.δ` (snake δ of
`X.map forgottenContCochainComplex`) and the finite `groupCohomology.δ` (snake δ
of `X.map (cochainsFunctor k Q)`) agree through the degree-`i`/`j` homology
components of the natural chain iso `forgottenContCochainComplexNatIso`.  This is
`HomologicalComplex.HomologySequence.δ_naturality` applied to `X.mapNatTrans` of
that iso — a morphism of short-exact sequences of complexes whose homology
components are exactly the natural iso read at the layer terms `X.X₁`, `X.X₃`.
-/

/-- **General δ-compatibility over a finite discrete profinite group `Q`.**

For a short exact sequence `X : ShortComplex (Rep k Q)` with `IsDiscrete X.X₂`,
the continuous LES connecting map `CFT.ProfiniteCohomology.δ hX hX₂` and the
finite `groupCohomology.δ hX` agree through the degree-`i`/`j` homology
components of `forgottenContCochainComplexNatIso`.

The two connecting maps are the snake δ's of `X.map forgottenContCochainComplex`
resp. `X.map (cochainsFunctor k Q)`, which are identified degreewise/complex-wise
by the natural iso; `X.mapNatTrans` of the natural iso is a morphism of the two
short-exact sequences of complexes, and `HomologySequence.δ_naturality` reads off
the square whose vertical legs are the homology images of the natural iso at the
`X.X₁` / `X.X₃` terms — i.e. the components of `forgottenContCohomologyFunctor i`
vs `groupCohomology.functor k Q i`. -/
-- blueprint.tex foundations:les (naturality of δ) / profinite-cohom:colim
theorem forgottenContCochainComplexNatIso_δ_naturality
    {X : ShortComplex (Rep.{u} k Q)} (hX : X.ShortExact) (hX₂ : IsDiscrete X.X₂)
    (i j : ℕ) (hij : i + 1 = j) :
    δ hX hX₂ i j hij ≫
        HomologicalComplex.homologyMap
          ((forgottenContCochainComplexNatIso (k := k) (Q := Q)).hom.app X.X₁) j
      = HomologicalComplex.homologyMap
          ((forgottenContCochainComplexNatIso (k := k) (Q := Q)).hom.app X.X₃) i ≫
          groupCohomology.δ hX i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    (X.mapNatTrans (forgottenContCochainComplexNatIso (k := k) (Q := Q)).hom)
    (map_forgottenContCochainComplex_shortExact hX hX₂)
    (groupCohomology.map_cochainsFunctor_shortExact hX) i j hij

/-- **Transport of the homology image of the natural chain-iso along an object
equality.**  For `h : R = S` an equality of coefficient representations over the
finite discrete quotient `Q`, conjugating
`homologyMap (forgottenContCochainComplexNatIso.hom.app S) n` by the `eqToHom`
bridges induced by `h` recovers the value at `R`.  A pure `subst` bookkeeping
lemma: used by the concrete instance (`-5-4-1-2-2`) to reconcile the SES-projection
coefficients `X.X₁`/`X.X₃` with the finite-layer `Rep.quotientToInvariants _ U` coefficients
(these are definitionally equal, but the elaborator must not `whnf` the equality
inside `groupCohomology`/`forgottenContCohomologyFunctor`, so it is carried as an
opaque `eqToHom`). -/
theorem homologyMap_forgottenContCochainComplexNatIso_app_eqToHom
    {R S : Rep.{u} k Q} (h : R = S) (n : ℕ) :
    eqToHom (congrArg (fun T => (forgottenContCohomologyFunctor n).obj T) h) ≫
        HomologicalComplex.homologyMap
          ((forgottenContCochainComplexNatIso (k := k) (Q := Q)).hom.app S) n ≫
        eqToHom (congrArg (fun T => groupCohomology T n) h.symm)
      = HomologicalComplex.homologyMap
          ((forgottenContCochainComplexNatIso (k := k) (Q := Q)).hom.app R) n := by
  subst h
  simp only [eqToHom_refl, Category.id_comp]
  rfl

/-! ## Part (2), reconciliation step: `bridgeU` (= `layerContAgreementIso`) is the
homology image of the degreewise natural iso at the finite layer.

The concrete δ instance (`-5-4-1-2-2`) needs to compose the general Part (1)
δ-naturality (`forgottenContCochainComplexNatIso_δ_naturality`, at `Q = G ⧸ U`)
with the finite-layer agreement isos `layerContAgreementIso`.  The bridge is that
`layerContAgreementIso B U n` (definitionally `bridgeU B U n`, `ColimitBridge.lean`)
composed after `forgottenContCohomologyObjIso n (Rep.quotientToInvariants B U)` and the
identification `relInvariantsDiscreteModelIso B U` of the discrete model of `B^U` with the
finite layer (on continuous cohomology) equals `homologyMap` of
`forgottenContCochainComplexNatIso` at the layer term.

`forgottenContCohomologyObjIso` and the leading factor of `bridgeU` are the
homology-preservation iso `forgetHomologyNatIso n` at the homogeneous cochains of the discrete
model resp. of the finite layer; its naturality moves the coefficient iso inside, the iso cancels
against its inverse (`Iso.hom_inv_id_app_assoc`), and what is left is `homologyMap` of the
finite-layer chain iso — which is, degreewise, the coefficient chain iso followed by the natural
iso's component `forgottenContCochainComplexIso` (`finiteLayer_chainIso_hom_eq`).

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: at `port-source` the finite layer
`fixedRepTop B U` was *definitionally* `discreteModel (fixedRep B U)`, so the two factors were
the same iso and the coefficient identification was invisible; on Mathlib's `TopRep` API the
finite layer is `(relInvariantsFunctor k U).obj (discreteModel B)`, only isomorphic to it, and
the δ-compatibility statements below carry the coefficient iso explicitly.)
-/

section Concrete

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- Generic: the degree-`n` homology functor's `map` is `homologyMap`.  Opaque in
the complexes, so no definitional seam is explored. -/
theorem homologyFunctor_map_eq_homologyMap {X Y : CochainComplex (ModuleCat k) ℕ}
    (φ : X ⟶ Y) (n : ℕ) :
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n).map φ
      = HomologicalComplex.homologyMap φ n :=
  rfl

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **The finite-layer chain iso equals the natural-iso component chain iso.**

`fixedLayerHomogInhomogCochainIso B U ≪≫ finiteLayerContCochainIso B U`
(`ColimitBridge.lean`, used inside `bridgeU`) and
`forgottenContCochainComplexIso (Rep.quotientToInvariants B U)` (the degreewise component of
`forgottenContCochainComplexNatIso` over `Q = G ⧸ U`) are the same isomorphism of
cochain complexes: both are `homogInhomogCochainIso (Rep.quotientToInvariants B U) _ ≪≫`
(finite-layer "all cochains continuous" iso), and the latter's two spellings
(`finiteLayerContCochainIso` = `asIso (contCochainInclusion _)` vs
`finiteContCochainComplexIso`) agree degreewise as the submodule inclusion. -/
-- blueprint.tex profinite-cohom:colim (finite-layer chain iso = natIso component)
theorem finiteLayer_chainIso_hom_eq (B : Rep k G) (U : OpenNormalSubgroup G)
    [DiscreteTopology (G ⧸ (U : Subgroup G))] :
    (fixedLayerHomogInhomogCochainIso B U ≪≫ finiteLayerContCochainIso B U).hom
      = (forgetCochainComplex k).map
            (homogeneousCochainsCoeffIso (relInvariantsDiscreteModelIso B (U : Subgroup G))).hom ≫
          (forgottenContCochainComplexIso (k := k) (Q := G ⧸ (U : Subgroup G))
            (Rep.quotientToInvariants B (U : Subgroup G))).hom := by
  rw [Iso.trans_hom, finiteLayerContCochainIso_hom, forgottenContCochainComplexIso_hom,
    fixedLayerHomogInhomogCochainIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  apply HomologicalComplex.hom_ext
  intro n
  rw [contCochainInclusion_f, finiteContCochainComplexIso_hom_f]

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Reconciliation of `layerContAgreementIso` (= `bridgeU`) with the natural
chain iso's homology component.**

Composing `forgottenContCohomologyObjIso n (Rep.quotientToInvariants B U)`, the identification
of the discrete model of `B^U` with the finite layer (`relInvariantsDiscreteModelIso`, on
continuous cohomology) and `layerContAgreementIso B U n` yields `homologyMap` of
`forgottenContCochainComplexNatIso` at the layer coefficient `Rep.quotientToInvariants B U`.
This is the missing bridge the concrete δ instance (`-5-4-1-2-2`) needs to
compose the general Part (1) δ-naturality
(`forgottenContCochainComplexNatIso_δ_naturality`) at `Q = G ⧸ U` with the
finite-layer agreement isos. (Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: at
`port-source` the finite layer `fixedRepTop B U` was definitionally the discrete model
`discreteModel (fixedRep B U)`, so the middle factor was invisible.) -/
-- blueprint.tex foundations:les / profinite-cohom:colim
--   (bridgeU is the homology image of the natural chain iso at the finite layer)
theorem forgottenContCohomologyObjIso_layerContAgreementIso
    (B : Rep k G) (U : OpenNormalSubgroup G)
    [DiscreteTopology (G ⧸ (U : Subgroup G))] (n : ℕ) :
    (forgottenContCohomologyObjIso n (Rep.quotientToInvariants B (U : Subgroup G))).hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ n).map
          (relInvariantsDiscreteModelIso B (U : Subgroup G)).inv) ≫
        (layerContAgreementIso B U n).hom
      = HomologicalComplex.homologyMap
          ((forgottenContCochainComplexNatIso (k := k)
            (Q := G ⧸ (U : Subgroup G))).hom.app
              (Rep.quotientToInvariants B (U : Subgroup G))) n := by
  -- Naturality of the forget-homology iso at the coefficient chain iso of the layer iso.
  have hnat : (forgetHomologyNatIso (k := k) n).hom.app
        (TopRep.homogeneousCochains
          (discreteModel (Rep.quotientToInvariants B (U : Subgroup G)))) ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ n).map
          (relInvariantsDiscreteModelIso B (U : Subgroup G)).inv)
      = HomologicalComplex.homologyMap ((forgetCochainComplex k).map
            (homogeneousCochainsCoeffIso
              (relInvariantsDiscreteModelIso B (U : Subgroup G))).inv) n ≫
          (forgetHomologyNatIso (k := k) n).hom.app
            (TopRep.homogeneousCochains ((TopRep.relInvariantsFunctor k (U : Subgroup G)).obj
              (discreteModel B))) :=
    ((forgetHomologyNatIso (k := k) n).hom.naturality
      (homogeneousCochainsCoeffIso (relInvariantsDiscreteModelIso B (U : Subgroup G))).inv).symm
  -- The identity on cleanly typed terms: cancel the forget-homology iso against its inverse,
  -- then the coefficient chain iso against its inverse (`finiteLayer_chainIso_hom_eq`).
  have key : ((forgetHomologyNatIso (k := k) n).hom.app
        (TopRep.homogeneousCochains
          (discreteModel (Rep.quotientToInvariants B (U : Subgroup G)))) ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ n).map
          (relInvariantsDiscreteModelIso B (U : Subgroup G)).inv)) ≫
        (forgetHomologyNatIso (k := k) n).inv.app
          (TopRep.homogeneousCochains ((TopRep.relInvariantsFunctor k (U : Subgroup G)).obj
            (discreteModel B))) ≫
        HomologicalComplex.homologyMap
          (fixedLayerHomogInhomogCochainIso B U ≪≫ finiteLayerContCochainIso B U).hom n
      = HomologicalComplex.homologyMap (forgottenContCochainComplexIso (k := k)
          (Q := G ⧸ (U : Subgroup G)) (Rep.quotientToInvariants B (U : Subgroup G))).hom n := by
    -- Term-mode reassociation: the composites cross `(F ⋙ G).obj X = G.obj (F.obj X)`, which
    -- `rw` cannot see through (Mathlib's `Functor.comp` is a plain `def`).
    refine (congrArg (· ≫ _) hnat).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Iso.hom_inv_id_app_assoc _ _ _))) |>.trans
      (HomologicalComplex.homologyMap_comp _ _ n).symm |>.trans ?_
    rw [finiteLayer_chainIso_hom_eq]
    exact congrArg (HomologicalComplex.homologyMap · n) (Iso.inv_hom_id_assoc
      ((forgetCochainComplex k).mapIso
        (homogeneousCochainsCoeffIso (relInvariantsDiscreteModelIso B (U : Subgroup G)))) _)
  rw [layerContAgreementIso, bridgeU_hom, forgottenContCochainComplexNatIso_hom_app]
  exact (Category.assoc _ _ _).symm.trans key

omit [TopologicalSpace k] [DiscreteTopology k] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
/-- Object identification: the `X₃` term of the `U`-invariants SES over `G ⧸ U`
(`(contShiftUpShortComplex A).map (quotientToInvariantsFunctor U)`) is the
finite-layer representation `(contShiftUp A)^U`.  A cheap `rfl` (both are
`(Rep.quotientToInvariantsFunctor U).obj (contShiftUp A)`), packaged as a lemma
so downstream `eqToHom` bridges reference it opaquely (avoiding a re-run of the
expensive `isDefEq` when it is buried inside `groupCohomology`/
`forgottenContCohomologyFunctor`). -/
theorem contShiftUpInvariants_X3_eq (A : Rep.{u} k G) (U : OpenNormalSubgroup G)
    [(U : Subgroup G).Normal] :
    ((contShiftUpShortComplex A).map
        (Rep.quotientToInvariantsFunctor (k := k) (U : Subgroup G))).X₃
      = Rep.quotientToInvariants (contShiftUp A : Rep.{u} k G) (U : Subgroup G) := rfl

omit [TopologicalSpace k] [DiscreteTopology k] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] in
/-- Object identification: the `X₁` term of the `U`-invariants SES over `G ⧸ U`
is the finite-layer representation `A^U`.  See `contShiftUpInvariants_X3_eq`. -/
theorem contShiftUpInvariants_X1_eq (A : Rep.{u} k G) (U : OpenNormalSubgroup G)
    [(U : Subgroup G).Normal] :
    ((contShiftUpShortComplex A).map
        (Rep.quotientToInvariantsFunctor (k := k) (U : Subgroup G))).X₁
      = Rep.quotientToInvariants A (U : Subgroup G) := rfl

-- Declared seam (`dashboard/annotations.json`): the composite crosses the object
-- equalities `(S.map _).X₃ = Rep.quotientToInvariants _ U` and the composite-functor objects
-- `(discreteModelFunctor ⋙ ContinuousCohomology.functor ⋙ forget).obj R` of
-- `forgottenContCohomologyObjIso`, which the `reassoc_of%`/`rw`/`simp` steps only cross at
-- default transparency (BUMP.md A.1, translation 5).
set_option backward.isDefEq.respectTransparency false in
omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Concrete δ-compatibility over `Q = G ⧸ U`** — the finite-layer connecting
map `groupCohomology.δ` of the `U`-invariants SES, transported through the
finite-layer agreement isos (`forgottenContCohomologyObjIso ≫
layerContAgreementIso`), equals the continuous connecting map `δ` of the same
SES.  This is the concrete instance consumed by the inf-res dimension-shift
assembler (`continuousInfResShiftStep_comm_left`, `ContinuousInfResExact.lean`,
task `-5-4`): it specializes the general Part (1) δ-naturality
(`forgottenContCochainComplexNatIso_δ_naturality`) and the reconciliation lemma
(`forgottenContCohomologyObjIso_layerContAgreementIso`) to the
`contShiftUpInvariants` SES.

The SES-projection coefficients `X.X₁ = Rep.quotientToInvariants A U` and
`X.X₃ = Rep.quotientToInvariants (contShiftUp A) U` are definitionally equal
(`contShiftUpInvariants_X1_eq`, `contShiftUpInvariants_X3_eq`), but the elaborator
must not `whnf` those equalities inside
`groupCohomology`/`forgottenContCohomologyFunctor` (the `X₃`/cokernel side is a
colimit, so a naive `= δ` boundary diverges); they are therefore carried as
opaque `eqToHom` object bridges along the cheap object `rfl`s. -/
-- blueprint.tex foundations:inf-res / profinite-cohom:colim (finite-layer δ = continuous δ)
theorem layerContAgreementIso_groupCohomologyδ_eq_contδ
    (A : Rep.{u} k G) (U : OpenNormalSubgroup G) (m : ℕ) (_hA : IsDiscrete A)
    [(U : Subgroup G).Normal]
    (hSES : ((contShiftUpShortComplex A).map
        (Rep.quotientToInvariantsFunctor (k := k) (U : Subgroup G))).ShortExact)
    (hX₂ : IsDiscrete ((contShiftUpShortComplex A).map
        (Rep.quotientToInvariantsFunctor (k := k) (U : Subgroup G))).X₂) :
    eqToHom (congrArg (fun R => (forgottenContCohomologyFunctor m).obj R)
          (contShiftUpInvariants_X3_eq A U)) ≫
        (forgottenContCohomologyObjIso m
          (Rep.quotientToInvariants (contShiftUp A : Rep.{u} k G) (U : Subgroup G))).hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ m).map
          (relInvariantsDiscreteModelIso (contShiftUp A : Rep.{u} k G) (U : Subgroup G)).inv) ≫
        (layerContAgreementIso (contShiftUp A : Rep.{u} k G) U m).hom ≫
        eqToHom (congrArg (fun R => groupCohomology R m)
          (contShiftUpInvariants_X3_eq A U).symm) ≫
        groupCohomology.δ hSES m (m + 1) rfl ≫
        eqToHom (congrArg (fun R => groupCohomology R (m + 1))
          (contShiftUpInvariants_X1_eq A U)) ≫
        (layerContAgreementIso A U (m + 1)).symm.hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ (m + 1)).map
          (relInvariantsDiscreteModelIso A (U : Subgroup G)).hom) ≫
        (forgottenContCohomologyObjIso (m + 1) (Rep.quotientToInvariants A (U : Subgroup G))).inv ≫
        eqToHom (congrArg (fun R => (forgottenContCohomologyFunctor (m + 1)).obj R)
          (contShiftUpInvariants_X1_eq A U).symm)
      = δ hSES hX₂ m (m + 1) rfl := by
  -- Long proof (≈90 lines), the three questions: (1) the length is the explicit restatement
  -- of the composites (`comb3`, `part1'`, `comb1fwd`, `comb1expl`, `comb1`): the `eqToHom`
  -- object bridges along `contShiftUpInvariants_X{1,3}_eq` keep the cokernel `contShiftUp A`
  -- from being `whnf`ed, and `rw` cannot reassociate across them, so each step is stated on
  -- the spelled-out composite. (2) The reusable content is already extracted: the two
  -- reconciliation squares (`forgottenContCohomologyObjIso_layerContAgreementIso`) and the
  -- δ-naturality (`forgottenContCochainComplexNatIso_δ_naturality`); the generic-`S` twin
  -- `_gen` needs no bridges and is 15 lines. The bridges are a property of the statement
  -- (`port-source`'s), not of a construction here. (3) Not circular: every ingredient is
  -- proved above without this theorem; the strategy is the `_gen` one plus bridge bookkeeping.
  have recX3 := forgottenContCohomologyObjIso_layerContAgreementIso
    (contShiftUp A : Rep.{u} k G) U m
  have recX1 := forgottenContCohomologyObjIso_layerContAgreementIso A U (m + 1)
  have part1 := forgottenContCochainComplexNatIso_δ_naturality hSES hX₂ m (m + 1) rfl
  -- Front: fold `eqToHom ≫ fCO ≫ layerAgr ≫ eqToHom` into `homologyMap` at `X₃`.
  have comb3 :
      eqToHom (congrArg (fun R => (forgottenContCohomologyFunctor m).obj R)
          (contShiftUpInvariants_X3_eq A U)) ≫
        (forgottenContCohomologyObjIso m
          (Rep.quotientToInvariants (contShiftUp A : Rep.{u} k G) (U : Subgroup G))).hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ m).map
          (relInvariantsDiscreteModelIso (contShiftUp A : Rep.{u} k G) (U : Subgroup G)).inv) ≫
        (layerContAgreementIso (contShiftUp A : Rep.{u} k G) U m).hom ≫
        eqToHom (congrArg (fun R => groupCohomology R m)
          (contShiftUpInvariants_X3_eq A U).symm)
      = HomologicalComplex.homologyMap (forgottenContCochainComplexNatIso.hom.app
          ((contShiftUpShortComplex A).map
            (Rep.quotientToInvariantsFunctor (k := k) (U : Subgroup G))).X₃) m := by
    rw [reassoc_of% recX3]
    exact homologyMap_forgottenContCochainComplexNatIso_app_eqToHom
      (contShiftUpInvariants_X3_eq A U) m
  -- `part1` re-spelled so its `homologyMap` terms match `comb3`/`comb1` verbatim.
  have part1' :
      δ hSES hX₂ m (m + 1) rfl ≫
        HomologicalComplex.homologyMap (forgottenContCochainComplexNatIso.hom.app
          ((contShiftUpShortComplex A).map
            (Rep.quotientToInvariantsFunctor (k := k) (U : Subgroup G))).X₁) (m + 1)
      = HomologicalComplex.homologyMap (forgottenContCochainComplexNatIso.hom.app
          ((contShiftUpShortComplex A).map
            (Rep.quotientToInvariantsFunctor (k := k) (U : Subgroup G))).X₃) m ≫
        groupCohomology.δ hSES m (m + 1) rfl := part1
  -- Tail: the finite-layer bridge for `A` composed with its inverse is the identity.
  have comb1fwd :
      eqToHom (congrArg (fun R => (forgottenContCohomologyFunctor (m + 1)).obj R)
          (contShiftUpInvariants_X1_eq A U)) ≫
        (forgottenContCohomologyObjIso (m + 1) (Rep.quotientToInvariants A (U : Subgroup G))).hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ (m + 1)).map
          (relInvariantsDiscreteModelIso A (U : Subgroup G)).inv) ≫
        (layerContAgreementIso A U (m + 1)).hom ≫
        eqToHom (congrArg (fun R => groupCohomology R (m + 1))
          (contShiftUpInvariants_X1_eq A U).symm)
      = HomologicalComplex.homologyMap (forgottenContCochainComplexNatIso.hom.app
          ((contShiftUpShortComplex A).map
            (Rep.quotientToInvariantsFunctor (k := k) (U : Subgroup G))).X₁) (m + 1) := by
    rw [reassoc_of% recX1]
    exact homologyMap_forgottenContCochainComplexNatIso_app_eqToHom
      (contShiftUpInvariants_X1_eq A U) (m + 1)
  -- The tail cancellation, stated on the *explicit* bridge term (annotation-free,
  -- so `simp` can flatten and cancel the `eqToHom`/iso pairs).
  have comb1expl :
      (eqToHom (congrArg (fun R => (forgottenContCohomologyFunctor (m + 1)).obj R)
          (contShiftUpInvariants_X1_eq A U)) ≫
        (forgottenContCohomologyObjIso (m + 1) (Rep.quotientToInvariants A (U : Subgroup G))).hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ (m + 1)).map
          (relInvariantsDiscreteModelIso A (U : Subgroup G)).inv) ≫
        (layerContAgreementIso A U (m + 1)).hom ≫
        eqToHom (congrArg (fun R => groupCohomology R (m + 1))
          (contShiftUpInvariants_X1_eq A U).symm)) ≫
        eqToHom (congrArg (fun R => groupCohomology R (m + 1))
          (contShiftUpInvariants_X1_eq A U)) ≫
        (layerContAgreementIso A U (m + 1)).symm.hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ (m + 1)).map
          (relInvariantsDiscreteModelIso A (U : Subgroup G)).hom) ≫
        (forgottenContCohomologyObjIso (m + 1) (Rep.quotientToInvariants A (U : Subgroup G))).inv ≫
        eqToHom (congrArg (fun R => (forgottenContCohomologyFunctor (m + 1)).obj R)
          (contShiftUpInvariants_X1_eq A U).symm)
      = 𝟙 _ := by
    simp only [Iso.symm_hom]
    set L := layerContAgreementIso A U (m + 1) with hL
    set F := forgottenContCohomologyObjIso (m + 1)
      (Rep.quotientToInvariants A (U : Subgroup G)) with hF
    simp only [Category.assoc, eqToHom_refl, Category.id_comp]
    rw [Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    simp
  have comb1 :
      HomologicalComplex.homologyMap (forgottenContCochainComplexNatIso.hom.app
          ((contShiftUpShortComplex A).map
            (Rep.quotientToInvariantsFunctor (k := k) (U : Subgroup G))).X₁) (m + 1) ≫
        eqToHom (congrArg (fun R => groupCohomology R (m + 1))
          (contShiftUpInvariants_X1_eq A U)) ≫
        (layerContAgreementIso A U (m + 1)).symm.hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ (m + 1)).map
          (relInvariantsDiscreteModelIso A (U : Subgroup G)).hom) ≫
        (forgottenContCohomologyObjIso (m + 1) (Rep.quotientToInvariants A (U : Subgroup G))).inv ≫
        eqToHom (congrArg (fun R => (forgottenContCohomologyFunctor (m + 1)).obj R)
          (contShiftUpInvariants_X1_eq A U).symm)
      = 𝟙 _ := by
    rw [← comb1fwd]; exact comb1expl
  rw [reassoc_of% comb3, ← Category.assoc]
  rw [part1'.symm, Category.assoc, comb1]
  exact Category.comp_id _

-- Budget: unlike the specialized lemma above, here the coefficients
-- `S.X₁`/`S.X₃` are opaque variables, so the
-- `(S.map _).X{1,3} = Rep.quotientToInvariants S.X{1,3} U` defeqs are cheap `whnf`s (no
-- `cokernel`/colimit to unfold) and no `eqToHom` object bridges are needed.
-- Measured with `#count_heartbeats`: 5137 heartbeats, well under the default
-- 200000 — so no `maxHeartbeats` override is used here.
-- The layer-SES objects `(S.map (quotientToInvariantsFunctor U)).X{1,3}` are
-- only *definitionally* (not syntactically) `Rep.quotientToInvariants S.X{1,3} U` (unfolding
-- `ShortComplex.map` / the functor `.obj`), and the composite-functor objects of
-- `forgottenContCohomologyObjIso` are likewise only definitionally the discrete models.
-- Both make the intermediate `rw`-rewritten composites ill-typed at `instances`
-- transparency; relaxing the backward `isDefEq` transparency (as Mathlib's
-- `quotientToInvariantsFunctor` itself does) lets the seam defeqs be crossed.
omit [T2Space G] [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **General-SES δ-compatibility over `Q = G ⧸ U`.**  For an *arbitrary* short
complex `S : ShortComplex (Rep ℤ G)` whose `U`-invariants layer SES is short
exact (`hSQ`, exactly `layerShortExact S hS U₀ h₁ h₂ h₃ U hU`) with discrete
middle term (`hQ2`), the finite-layer ordinary connecting map
`groupCohomology.δ hSQ m`, transported through the finite-layer agreement isos
(`forgottenContCohomologyObjIso ≫ layerContAgreementIso`) on both the `X₃`
(source) and `X₁` (target) legs, equals the continuous connecting map `δ hSQ hQ2`
of the forgotten-continuous layer SES.

This is the general-`S` analogue of
`layerContAgreementIso_groupCohomologyδ_eq_contδ` (which is the specialization to
the dimension-shift SES `contShiftUpShortComplex A`).  The proof is the same
general ingredients — the Part (1) δ-naturality
(`forgottenContCochainComplexNatIso_δ_naturality`) and the reconciliation lemma
(`forgottenContCohomologyObjIso_layerContAgreementIso`) — but with no
`contShiftUpInvariants_X{1,3}_eq` `eqToHom` bridges: for a generic `S` the layer
SES objects `(S.map (quotientToInvariantsFunctor U)).X{1,3}` are cheaply defeq to
`Rep.quotientToInvariants S.X{1,3} U`, so the composite typechecks and the `homologyMap` terms
of `recX{1,3}` / `part1` reconcile by that same defeq. -/
-- blueprint.tex foundations:les / profinite-cohom:colim
--   (finite-layer δ = continuous δ, general SES)
theorem layerContAgreementIso_groupCohomologyδ_eq_contδ_gen
    (S : ShortComplex (Rep.{u} k G)) (U : OpenNormalSubgroup G) (m : ℕ)
    [(U : Subgroup G).Normal]
    (hSQ : (S.map
        (Rep.quotientToInvariantsFunctor (k := k) (U : Subgroup G))).ShortExact)
    (hQ2 : IsDiscrete (S.map
        (Rep.quotientToInvariantsFunctor (k := k) (U : Subgroup G))).X₂) :
    (forgottenContCohomologyObjIso m (Rep.quotientToInvariants S.X₃ (U : Subgroup G))).hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ m).map
          (relInvariantsDiscreteModelIso S.X₃ (U : Subgroup G)).inv) ≫
        (layerContAgreementIso S.X₃ U m).hom ≫
        groupCohomology.δ hSQ m (m + 1) rfl ≫
        (layerContAgreementIso S.X₁ U (m + 1)).symm.hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ (m + 1)).map
          (relInvariantsDiscreteModelIso S.X₁ (U : Subgroup G)).hom) ≫
        (forgottenContCohomologyObjIso (m + 1) (Rep.quotientToInvariants S.X₁ (U : Subgroup G))).inv
      = δ hSQ hQ2 m (m + 1) rfl := by
  -- Reconciliation of the finite-layer agreement isos with the natural chain
  -- iso's homology components, retyped onto the layer-SES objects `(S.map _).X_`
  -- (defeq to `Rep.quotientToInvariants S.X_ U`), so the `homologyMap` terms match `part1`.
  have recX3 :
      (forgottenContCohomologyObjIso m (Rep.quotientToInvariants S.X₃ (U : Subgroup G))).hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ m).map
          (relInvariantsDiscreteModelIso S.X₃ (U : Subgroup G)).inv) ≫
        (layerContAgreementIso S.X₃ U m).hom
      = HomologicalComplex.homologyMap (forgottenContCochainComplexNatIso.hom.app
          (S.map (Rep.quotientToInvariantsFunctor (k := k)
            (U : Subgroup G))).X₃) m :=
    forgottenContCohomologyObjIso_layerContAgreementIso S.X₃ U m
  have recX1 :
      (forgottenContCohomologyObjIso (m + 1) (Rep.quotientToInvariants S.X₁ (U : Subgroup G))).hom ≫
        (forgetTopModuleCat k).map ((ContinuousCohomology.functor k _ (m + 1)).map
          (relInvariantsDiscreteModelIso S.X₁ (U : Subgroup G)).inv) ≫
        (layerContAgreementIso S.X₁ U (m + 1)).hom
      = HomologicalComplex.homologyMap (forgottenContCochainComplexNatIso.hom.app
          (S.map (Rep.quotientToInvariantsFunctor (k := k)
            (U : Subgroup G))).X₁) (m + 1) :=
    forgottenContCohomologyObjIso_layerContAgreementIso S.X₁ U (m + 1)
  have part1 := forgottenContCochainComplexNatIso_δ_naturality hSQ hQ2 m (m + 1) rfl
  -- Fold the front two legs into `homologyMap` at `X₃`, re-express
  -- `HM_X₃ ≫ groupCohomology.δ` via Part (1) δ-naturality (under the declared transparency
  -- seam, so the cheap `(S.map _).X_ = Rep.quotientToInvariants S.X_ U` defeqs at the layer
  -- seams are crossed at default transparency), unfold the tail `homologyMap(X₁)` back into the
  -- agreement-iso composite (`← recX1`), and cancel the two iso pairs.
  rw [reassoc_of% recX3, ← Category.assoc, part1.symm, Category.assoc, ← recX1]
  simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]
  simp

end Concrete

end CFT.ProfiniteCohomology
