/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-1-3): migrating this
-- statement-level file cascades OUT of Foundations into ProfiniteCohomology consumers
-- (TateNegOneShapiroReadOff/Crux via CompleteResolutionTateBridgeCoindNegOne); kept
-- [Fintype] per operator STANDING generalization (commit 2343add70, 2026-07-25):
-- auto-justify measured cross-part defeq breaks, no per-batch gate.
import CFT.Foundations.CompleteResolutionTateBridge
import CFT.Foundations.CompleteResolutionTateBridgeZero
import CFT.Foundations.CompleteResolutionInstancesRestricted
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.RepresentationTheory.FiniteIndex

/-!
# Foundations: the coinduced Tate/restricted-Hom-complex bridge

blueprint.tex `foundations:tate-def` (Def. 1.11), `foundations:restr-complete`
(Lemma 1.19).

Building on the standard bridge `tateComplexStandardHomIso`
(`CompleteResolutionTateBridge.lean`), this module produces the corresponding
chain isomorphism for the **coinduced** module, identifying the Tate complex over
`G` of `Rep.coind H.subtype B` with the `H`-Hom-complex over the *restricted*
complete standard resolution `Res^G_H X_•(G) =
(completeStandardResolutionRestricted k H).complex`.

The key input is the restriction/coinduction hom-adjunction `Res^G_H ⊣ Coind`
(`Rep.resCoindHomEquiv` / `Rep.resCoindAdjunction k H.subtype`), packaged as a
natural isomorphism of coefficient functors

  `resCoindYonedaIso :`
  `    (Rep.resFunctor H.subtype).op ⋙ (linearYoneda k (Rep k ↥H)).obj B`
  `      ≅ (linearYoneda k (Rep k G)).obj (Rep.coind H.subtype B)`

whose degreewise components are `resCoindHomEquiv H.subtype _ B` and whose
naturality is `Adjunction.homEquiv_naturality_left`.  Applying
`NatIso.mapHomologicalComplex` to this coefficient iso and composing with the
standard bridge at the group `G` and module `coind H.subtype B` yields the result.

## Main definitions

* `CFT.Foundations.resCoindYonedaIso` — the natural iso of coefficient functors
  supplied by the `Res ⊣ Coind` hom-adjunction.
* `CFT.Foundations.tateComplexCoindHomIso` — the coinduced Tate/restricted-Hom
  chain isomorphism.

Consumed by `foundations-10-1-3-1-1-2-3`.
-/

open CategoryTheory Opposite

namespace CFT.Foundations

universe u

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] [DecidableEq G]

/-- **Coefficient-functor natural isomorphism from the `Res ⊣ Coind`
hom-adjunction.**  For a subgroup `H ≤ G` and an `H`-module `B`, the two
contravariant coefficient functors `(Rep k G)ᵒᵖ ⥤ ModuleCat k`

* `P ↦ Hom_H(Res^G_H P, B)`  (i.e. `resFunctor.op ⋙ (linearYoneda k (Rep k ↥H)).obj B`)
* `P ↦ Hom_G(P, Coind^{↥H}_G B)`  (i.e. `(linearYoneda k (Rep k G)).obj (coind H.subtype B)`)

are naturally isomorphic, degreewise via the `k`-linear adjunction equivalence
`resCoindHomEquiv H.subtype P B : (Res P ⟶ B) ≃ₗ[k] (P ⟶ Coind B)`.  Naturality
in `P` is `Adjunction.homEquiv_naturality_left` for `resCoindAdjunction`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — Res ⊣ Coind on Hom -/
noncomputable def resCoindYonedaIso {H : Subgroup G} (B : Rep k ↥H) :
    (Rep.resFunctor H.subtype).op ⋙ (linearYoneda k (Rep k ↥H)).obj B ≅
      (linearYoneda k (Rep k G)).obj (Rep.coind H.subtype B : Rep.{u, u, u} k G) :=
  NatIso.ofComponents
    (fun P => (Rep.resCoindHomEquiv.{u, u, u, u} H.subtype P.unop B).toModuleIso)
    (fun {P P'} f => by
      -- `f : P ⟶ P'` in `(Rep k G)ᵒᵖ`, i.e. `f = g.op` with `g : P'.unop ⟶ P.unop`.
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro φ
      -- Unfold both functor actions and the component equivalence.
      simp only [Functor.comp_map, Functor.op_map, linearYoneda_obj_map,
        LinearEquiv.toModuleIso_hom]
      -- Left side: `resCoindHomEquiv (Res g ≫ φ)`; right side: `g ≫ resCoindHomEquiv φ`.
      exact (Rep.resCoindAdjunction k H.subtype).homEquiv_naturality_left f.unop φ)

/-- **The coinduced Tate/restricted-Hom chain isomorphism.**  Mathlib's Tate
complex over `G` of the coinduced module `coind H.subtype B` is isomorphic, as a
`ℤ`-graded (cochain) complex, to the contravariant `Hom_H(-, B)` complex over the
*restricted* complete standard resolution `Res^G_H X_•(G)`.

Route: `tateComplex (coind B)` --(standard bridge at `G`, module `coind B`)-->
`Hom_G(X_•(G), coind B)` --(`resCoindYonedaIso` degreewise + naturality)-->
`Hom_H(Res^G_H X_•(G), B)`.  The last step uses that
`(resFunctor.op ⋙ Hom_H(-,B)).mapHomologicalComplex` applied to `X_•(G).op` is
definitionally the `Hom_H(-,B)`-complex over `(Res^G_H X_•(G)).op`.
-- blueprint.tex foundations:tate-def (Def. 1.11), foundations:restr-complete (Lemma 1.19) -/
noncomputable def tateComplexCoindHomIso {H : Subgroup G} [Fintype ↥H] (B : Rep k ↥H) :
    tateComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G) ≅
      (((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
          (ComplexShape.down ℤ).symm).obj
        ((completeStandardResolutionRestricted (k := k) H).complex.op) :=
  tateComplexStandardHomIso (Rep.coind H.subtype B : Rep.{u, u, u} k G) ≪≫
    ((NatIso.mapHomologicalComplex (resCoindYonedaIso B) (ComplexShape.down ℤ).symm).app
      ((completeStandardResolution k G).complex.op)).symm

/-!
`resCoindYonedaIso` and `tateComplexCoindHomIso` are transparent wrappers: a
`NatIso.ofComponents` whose components are the known `Rep.resCoindHomEquiv`, and a `≪≫`
relabelling of two known isos
(`tateComplexStandardHomIso` at `coind B` and the `mapHomologicalComplex` image of the
coefficient iso `resCoindYonedaIso`).  Its consumers (the degree-`0` Tate/Shapiro identities
in `CFT.ProfiniteCohomology.TateCohomologyZeroCoind`) have to see through it, so the seam is
removed at the definition (PORT_STANDARD.md §3 rule 2) rather than declared at each consumer.
The attribute is applied post hoc, not as an `@[...]` prefix, so the declaration headers stay
byte-identical to `port-source`.
-/
attribute [implicit_reducible] resCoindYonedaIso tateComplexCoindHomIso

/-- **Coefficient action of the restricted complete-standard Hom complex.**  For a
morphism `f : B ⟶ C` of `H`-modules, the induced chain map
`Hom_H(Res^G_H X_•, B) ⟶ Hom_H(Res^G_H X_•, C)` between the contravariant
Hom-complexes over the *restricted* complete standard resolution.  This is the
right-hand side coefficient map of `tateComplexCoindHomIso_naturality`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — coefficient action -/
noncomputable def completeStandardHomComplexRestrictedMap {H : Subgroup G}
    {B C : Rep k ↥H} (f : B ⟶ C) :
    (((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex _).obj
        ((completeStandardResolutionRestricted (k := k) H).complex.op) ⟶
      (((linearYoneda k (Rep k ↥H)).obj C).mapHomologicalComplex _).obj
        ((completeStandardResolutionRestricted (k := k) H).complex.op) :=
  (NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k ↥H)).map f) _).app
    ((completeStandardResolutionRestricted (k := k) H).complex.op)

-- PORT (PORT_STANDARD.md §3 rule 3 / §5, task port-profinitecohomology-l01-6-1-1): transparent
-- wrapper — `NatTrans.app` of `NatTrans.mapHomologicalComplex` of `linearYoneda.map f` at a
-- named complex.
attribute [implicit_reducible] completeStandardHomComplexRestrictedMap

omit [DecidableEq G] in
lemma completeStandardHomComplexRestrictedMap_comp {H : Subgroup G}
    {B C D : Rep k ↥H} (f : B ⟶ C) (g : C ⟶ D) :
    completeStandardHomComplexRestrictedMap (f ≫ g) =
      completeStandardHomComplexRestrictedMap f ≫
        completeStandardHomComplexRestrictedMap g := by
  rw [completeStandardHomComplexRestrictedMap, completeStandardHomComplexRestrictedMap,
    completeStandardHomComplexRestrictedMap, CategoryTheory.Functor.map_comp,
    NatTrans.mapHomologicalComplex_comp]
  rfl

omit [DecidableEq G] in
lemma completeStandardHomComplexRestrictedMap_zero {H : Subgroup G} {B C : Rep k ↥H} :
    completeStandardHomComplexRestrictedMap (0 : B ⟶ C) = 0 := by
  rw [completeStandardHomComplexRestrictedMap, CategoryTheory.Functor.map_zero]
  ext n : 2
  rfl

omit [Fintype G] [DecidableEq G] in
/-- **Naturality of `resCoindYonedaIso` in the coefficient `H`-module.**  For
`f : B ⟶ C` in `Rep k ↥H`, the coefficient natural isomorphisms
`resCoindYonedaIso B`, `resCoindYonedaIso C` intertwine postcomposition by `f`
(on the restricted `Hom_H(Res -, -)` side) with postcomposition by `coind f`
(on the `Hom_G(-, Coind -)` side).  This is `homEquiv_naturality_right` for the
`Res ⊣ Coind` adjunction, packaged as an equality of natural transformations of
coefficient functors.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — Res ⊣ Coind naturality in the module -/
lemma resCoindYonedaIso_naturality {H : Subgroup G} {B C : Rep k ↥H} (f : B ⟶ C) :
    Functor.whiskerLeft (Rep.resFunctor H.subtype).op ((linearYoneda k (Rep k ↥H)).map f) ≫
        (resCoindYonedaIso C).hom =
      (resCoindYonedaIso B).hom ≫
        (linearYoneda k (Rep k G)).map (Rep.coindFunctor k H.subtype |>.map f) := by
  ext P φ
  -- `φ : Res P.unop ⟶ B`; both sides land in `P.unop ⟶ coind C`.
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, resCoindYonedaIso,
    linearYoneda_map_app,
    ]
  -- Reduce to `homEquiv_naturality_right` of `resCoindAdjunction`.
  exact ((Rep.resCoindAdjunction k H.subtype).homEquiv_naturality_right φ f).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Naturality of `tateComplexCoindHomIso` in the coefficient `H`-module.**
Packages the coinduced Tate/restricted-Hom chain isomorphism as natural in the
coefficient `H`-module `B`.  For `f : B ⟶ C` the chain-level square commutes.

Route: `tateComplexCoindHomIso` is `tateComplexStandardHomIso (coind B)` composed
with `(NatIso.mapHomologicalComplex (resCoindYonedaIso B) _).symm`, so naturality
reduces to (i) naturality of `tateComplexStandardHomIso` in its module argument at
`coind f` and (ii) `resCoindYonedaIso_naturality` at `f`, transported through
`NatTrans.mapHomologicalComplex`.
-- blueprint.tex foundations:tate-def (Def. 1.11), foundations:restr-complete (Lemma 1.19) -/
theorem tateComplexCoindHomIso_naturality {H : Subgroup G} [Fintype ↥H]
    {B C : Rep k ↥H} (f : B ⟶ C) :
    (tateComplexFunctor k G).map ((Rep.coindFunctor k H.subtype).map f) ≫
        (tateComplexCoindHomIso C).hom =
      (tateComplexCoindHomIso B).hom ≫
        (NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k ↥H)).map f)
            (ComplexShape.down ℤ).symm).app
          ((completeStandardResolutionRestricted (k := k) H).complex.op) := by
  -- Structure: `tateComplexCoindHomIso` = `tateComplexStandardHomIso (coind -)`
  -- composed with `(NatIso.mapHomologicalComplex (resCoindYonedaIso -) _).symm`.
  -- Naturality then reduces to `tateComplexStandardHomIso_naturality` at `coind f`
  -- and `resCoindYonedaIso_naturality` (proved above), transported through
  -- `NatTrans.mapHomologicalComplex`.  Assembling these is blocked only by
  -- definitional-equality plumbing (see task notes).
  apply HomologicalComplex.hom_ext
  intro i
  -- Degreewise naturality of the standard bridge at `coind f`.
  have stdi := congrArg (fun t => HomologicalComplex.Hom.f t i)
    (tateComplexStandardHomIso_naturality (Rep.coindFunctor k H.subtype |>.map f))
  simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
    Rep.coindFunctor_map] at stdi
  -- Coefficient-naturality of `resCoindYonedaIso` at the degree-`i` object.
  have keyi := congrArg
    (fun t => NatTrans.app t ((completeStandardResolution k G).complex.op.X i))
    (resCoindYonedaIso_naturality (H := H) f)
  simp only [NatTrans.comp_app, ← Iso.app_hom, Rep.coindFunctor_map] at keyi
  -- Inverse form of `keyi` (keeping the coefficient map in whiskered form so the
  -- middle object matches `(resCoindYonedaIso _).inv`'s codomain).
  have keyinv :
      ((linearYoneda k (Rep k G)).map (Rep.coindMap H.subtype f)).app
            ((completeStandardResolution k G).complex.op.X i)
          ≫ ((resCoindYonedaIso C).app ((completeStandardResolution k G).complex.op.X i)).inv
        = ((resCoindYonedaIso B).app ((completeStandardResolution k G).complex.op.X i)).inv
          ≫ (Functor.whiskerLeft (Rep.resFunctor H.subtype).op
                ((linearYoneda k (Rep k ↥H)).map f)).app
              ((completeStandardResolution k G).complex.op.X i) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact keyi.symm
  simp only [Iso.app_inv] at keyinv
  -- Reduce the degree-`i` goal to a `ModuleCat` identity.
  simp only [tateComplexCoindHomIso, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.comp_f, Iso.app_inv, NatIso.mapHomologicalComplex_inv_app_f,
    NatTrans.mapHomologicalComplex_app_f, Rep.coindFunctor_map]
  -- Term-mode assembly: associativity + `stdi` + `keyinv` (final defeq absorbed).
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) stdi).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) keyinv).trans (Category.assoc _ _ _).symm)))

/-- **Invariants-level degree-`0` handle for the restricted Hom-complex.**  The
canonical map `(coind B)^G → H⁰(Hom_H(Res^G_H X_•(G), B))`, built **independently**
of the circular composite `tateZeroπ (coind B) ≫ homologyMap(tateComplexCoindHomIso)`:
it is the standard-bridge handle `standardHomZeroπ (coind B)` (an honest
invariants presentation of the degree-`0` slice of the *standard* Hom-complex
`Hom_G(X_•(G), coind B)`) transported across the coefficient natural iso
`resCoindYonedaIso B` — whose degree-`0` component is the `Res ⊣ Coind` adjunction
equivalence — via `NatIso.mapHomologicalComplex` in degree `0`.  The transport iso
`(tateComplexStandardHomIso (coind B)).symm ≪≫ tateComplexCoindHomIso B` is exactly
that coefficient transport (since `tateComplexCoindHomIso` is the standard bridge
composed with the `resCoindYonedaIso`-image), written in the standard bridge's
shape so the composite with `standardHomZeroπ` type-checks.
-- blueprint.tex foundations:tate-def (Def. 1.11), foundations:restr-complete (Lemma 1.19) -/
noncomputable def restrictedHomZeroπ {H : Subgroup G} [Fintype ↥H] (B : Rep k ↥H) :
    ModuleCat.of k (Rep.coind H.subtype B : Rep.{u, u, u} k G).ρ.invariants ⟶
      ((((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
          (ComplexShape.down ℤ).symm).obj
        ((completeStandardResolutionRestricted (k := k) H).complex.op)).homology 0 :=
  standardHomZeroπ (Rep.coind H.subtype B : Rep.{u, u, u} k G) ≫
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
      ((tateComplexStandardHomIso (Rep.coind H.subtype B : Rep.{u, u, u} k G)).symm ≪≫
        tateComplexCoindHomIso B).hom

set_option backward.isDefEq.respectTransparency false in
/-- **Degree-`0` coinduced bridge compatibility.**  The Tate degree-`0` handle
`tateZeroπ (coind B)`, pushed through the degree-`0` homology map of the coinduced
chain isomorphism `tateComplexCoindHomIso B`, is exactly the restricted-Hom
degree-`0` handle `restrictedHomZeroπ B`.

Proof: `tateComplexCoindHomIso B` is `tateComplexStandardHomIso (coind B)`
followed by the coefficient natural iso `resCoindYonedaIso B` (in degree `0`), so
the degree-`0` homology map factors, and the leading factor is pinned by the
standard-bridge reading `tateZeroπ_comp_homologyMap_tateComplexStandardHomIso`
(child `-1-1-2`) at `coind B`.  The remaining factor is exactly the transport in
the definition of `restrictedHomZeroπ`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11), foundations:restr-complete (Lemma 1.19)
theorem tateZeroπ_comp_homologyMap_tateComplexCoindHomIso {H : Subgroup G}
    [Fintype ↥H] (B : Rep k ↥H) :
    CFT.ProfiniteCohomology.tateZeroπ (Rep.coind H.subtype B : Rep.{u, u, u} k G) ≫
        (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
          (tateComplexCoindHomIso B).hom
      = restrictedHomZeroπ B := by
  -- Combine the two homology maps: `hF s.hom ≫ hF (s.inv ≫ c.hom) = hF c.hom`.
  -- Kept in term mode so the (defeq) `up ℤ` vs `(down ℤ).symm` shape of the
  -- restricted complex is resolved at default transparency (not `rw`'s stricter
  -- instances-transparency motive check).
  have hbc :
      (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
            (tateComplexStandardHomIso (Rep.coind H.subtype B : Rep.{u, u, u} k G)).hom ≫
          (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
            ((tateComplexStandardHomIso (Rep.coind H.subtype B : Rep.{u, u, u} k G)).inv ≫
              (tateComplexCoindHomIso B).hom)
        = (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
            (tateComplexCoindHomIso B).hom :=
    ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map_comp
        _ _).symm.trans
      (congrArg
        (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) 0).map
        (Iso.hom_inv_id_assoc _ _))
  rw [restrictedHomZeroπ,
    ← CFT.Foundations.tateZeroπ_comp_homologyMap_tateComplexStandardHomIso
      (Rep.coind H.subtype B : Rep.{u, u, u} k G),
    Iso.trans_hom, Iso.symm_hom]
  exact ((Category.assoc _ _ _).trans
    (congrArg
      (fun x => CFT.ProfiniteCohomology.tateZeroπ
        (Rep.coind H.subtype B : Rep.{u, u, u} k G) ≫ x) hbc)).symm

/-- **Homology-level (split) naturality of the coinduced Tate/restricted-Hom
bridge in the coefficient module.**  Applying `HomologicalComplex.homologyMap` to
the chain-level `tateComplexCoindHomIso_naturality` square and splitting the two
composites with `HomologicalComplex.homologyMap_comp`.

As with the standard bridge, the split across the `ComplexShape.up ℤ` vs
`(ComplexShape.down ℤ).symm` shape seam is discharged locally here (where the
defeq is available) rather than at the `tateCohomologyCoindIso_naturality` call
site, where the same split fails the `instances`-transparency type-correctness
check.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — homology-level coefficient naturality -/
theorem tateComplexCoindHomIso_homologyMap_naturality {H : Subgroup G} [Fintype ↥H]
    {B C : Rep k ↥H} (f : B ⟶ C) (n : ℤ) :
    HomologicalComplex.homologyMap
          ((tateComplexFunctor k G).map ((Rep.coindFunctor k H.subtype).map f)) n
        ≫ HomologicalComplex.homologyMap (tateComplexCoindHomIso C).hom n
      = HomologicalComplex.homologyMap (tateComplexCoindHomIso B).hom n
        ≫ HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k ↥H)).map f)
                (ComplexShape.down ℤ).symm).app
              ((completeStandardResolutionRestricted (k := k) H).complex.op)) n := by
  have hL : HomologicalComplex.homologyMap
          ((tateComplexFunctor k G).map ((Rep.coindFunctor k H.subtype).map f)) n
        ≫ HomologicalComplex.homologyMap (tateComplexCoindHomIso C).hom n
      = HomologicalComplex.homologyMap
          ((tateComplexFunctor k G).map ((Rep.coindFunctor k H.subtype).map f)
            ≫ (tateComplexCoindHomIso C).hom) n := by
    set_option backward.isDefEq.respectTransparency false in
    rw [← HomologicalComplex.homologyMap_comp]
  have hR : HomologicalComplex.homologyMap (tateComplexCoindHomIso B).hom n
        ≫ HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k ↥H)).map f)
                (ComplexShape.down ℤ).symm).app
              ((completeStandardResolutionRestricted (k := k) H).complex.op)) n
      = HomologicalComplex.homologyMap
          ((tateComplexCoindHomIso B).hom ≫
            (NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k ↥H)).map f)
                (ComplexShape.down ℤ).symm).app
              ((completeStandardResolutionRestricted (k := k) H).complex.op)) n := by
    set_option backward.isDefEq.respectTransparency false in
    rw [← HomologicalComplex.homologyMap_comp]
  rw [hL, hR]
  exact congrArg (fun m => HomologicalComplex.homologyMap m n)
    (tateComplexCoindHomIso_naturality f)

set_option backward.isDefEq.respectTransparency false in
/-- **Fully-assembled homology-level naturality of the Tate-Shapiro bridge.**
This is the homology-level naturality square of the three-factor composite that
`tateCohomologyCoindIso` unfolds to (coinduced bridge `tateComplexCoindHomIso`,
the abstract complete-resolution transport `CompleteResolution.homologyIsoOp`,
and the standard bridge `tateComplexStandardHomIso`), assembled here in the
bridge file where the `ComplexShape.up ℤ` vs `(ComplexShape.down ℤ).symm` seam is
local and cheap.  It is glued from the three split naturality squares
(`tateComplexCoindHomIso_homologyMap_naturality`,
`CompleteResolution.homologyIsoOp_naturality`,
`tateComplexStandardHomIso_homologyMap_naturality`), the last one conjugated into
its `.inv` slot via the `homologyFunctor`-`mapIso` iso-cancellation (which avoids
a seam-crossing `homologyMap_comp`).  The caller
`tateCohomologyCoindIso_naturality` closes by unfolding `tateCohomologyCoindIso`
and applying this lemma.
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:shapiro (Prop. 1.13) -/
theorem tateCohomologyCoindIso_homologyMap_naturality {H : Subgroup G} [Fintype ↥H]
    {B C : Rep k ↥H} (f : B ⟶ C) (n : ℤ) :
    HomologicalComplex.homologyMap
        ((tateComplexFunctor k G).map ((Rep.coindFunctor k H.subtype).map f)) n ≫
      (HomologicalComplex.homologyMap (tateComplexCoindHomIso C).hom n ≫
        (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj C)
            (completeStandardResolutionRestricted (k := k) H)
            (completeStandardResolution k ↥H) n).hom ≫
        HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n)
      = (HomologicalComplex.homologyMap (tateComplexCoindHomIso B).hom n ≫
        (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
            (completeStandardResolutionRestricted (k := k) H)
            (completeStandardResolution k ↥H) n).hom ≫
        HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv n) ≫
        HomologicalComplex.homologyMap ((tateComplexFunctor k ↥H).map f) n := by
  have sq1 := tateComplexCoindHomIso_homologyMap_naturality (H := H) f n
  have sq2 := CompleteResolution.homologyIsoOp_naturality
      ((linearYoneda k (Rep k ↥H)).map f)
      (completeStandardResolutionRestricted (k := k) H)
      (completeStandardResolution k ↥H) n
  have sq3 := tateComplexStandardHomIso_homologyMap_naturality (H := ↥H) f n
  -- `.inv`-slot conjugation of the standard bridge square, via the honest
  -- `homologyFunctor`-`mapIso` iso (no seam-crossing `homologyMap_comp`).
  have sq3inv :
      HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k ↥H)).map f)
              (ComplexShape.down ℤ).symm).app
            ((completeStandardResolution k ↥H).complex.op)) n ≫
        HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n
      = HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv n ≫
        HomologicalComplex.homologyMap ((tateComplexFunctor k ↥H).map f) n := by
    change _ ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) n).mapIso
          (tateComplexStandardHomIso C)).inv
      = ((HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) n).mapIso
          (tateComplexStandardHomIso B)).inv ≫ _
    rw [Iso.comp_inv_eq]
    set_option backward.isDefEq.respectTransparency false in rw [Category.assoc]
    set_option backward.isDefEq.respectTransparency false in rw [Iso.eq_inv_comp]
    exact sq3.symm
  -- Fuse the middle transport square `sq2` with the conjugated standard square
  -- `sq3inv`, working purely at the level of `ModuleCat`-homology morphisms
  -- (term-mode `congrArg`/`Category.assoc`, so no seam-crossing `rw` motive).
  have mid :
      HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k ↥H)).map f)
              (ComplexShape.down ℤ).symm).app
            ((completeStandardResolutionRestricted (k := k) H).complex.op)) n ≫
        ((CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj C)
              (completeStandardResolutionRestricted (k := k) H)
              (completeStandardResolution k ↥H) n).hom ≫
          HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n)
      = (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
            (completeStandardResolutionRestricted (k := k) H)
            (completeStandardResolution k ↥H) n).hom ≫
          (HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv n ≫
            HomologicalComplex.homologyMap ((tateComplexFunctor k ↥H).map f) n) :=
    calc HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k ↥H)).map f)
                (ComplexShape.down ℤ).symm).app
              ((completeStandardResolutionRestricted (k := k) H).complex.op)) n ≫
          ((CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj C)
                (completeStandardResolutionRestricted (k := k) H)
                (completeStandardResolution k ↥H) n).hom ≫
            HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n)
          = (HomologicalComplex.homologyMap
              ((NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k ↥H)).map f)
                  (ComplexShape.down ℤ).symm).app
                ((completeStandardResolutionRestricted (k := k) H).complex.op)) n ≫
            (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj C)
                (completeStandardResolutionRestricted (k := k) H)
                (completeStandardResolution k ↥H) n).hom) ≫
            HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n :=
          (Category.assoc _ _ _).symm
      _ = ((CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
                (completeStandardResolutionRestricted (k := k) H)
                (completeStandardResolution k ↥H) n).hom ≫
            HomologicalComplex.homologyMap
              ((NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k ↥H)).map f)
                  (ComplexShape.down ℤ).symm).app
                ((completeStandardResolution k ↥H).complex.op)) n) ≫
            HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n :=
          congrArg (· ≫ HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n) sq2
      _ = (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
              (completeStandardResolutionRestricted (k := k) H)
              (completeStandardResolution k ↥H) n).hom ≫
            (HomologicalComplex.homologyMap
                ((NatTrans.mapHomologicalComplex ((linearYoneda k (Rep k ↥H)).map f)
                    (ComplexShape.down ℤ).symm).app
                  ((completeStandardResolution k ↥H).complex.op)) n ≫
              HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n) :=
          Category.assoc _ _ _
      _ = (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
              (completeStandardResolutionRestricted (k := k) H)
              (completeStandardResolution k ↥H) n).hom ≫
            (HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv n ≫
              HomologicalComplex.homologyMap ((tateComplexFunctor k ↥H).map f) n) :=
          congrArg ((CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
              (completeStandardResolutionRestricted (k := k) H)
              (completeStandardResolution k ↥H) n).hom ≫ ·) sq3inv
  -- Glue `sq1` on the left of `mid`, entirely in term mode via `Eq.trans`/
  -- `congrArg` (which elaborate at default transparency), so the `IC ≫ SCi` seam
  -- junction that `rw` cannot re-check under `instances` transparency is never
  -- rebuilt into a rewrite motive.
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫
        ((CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj C)
              (completeStandardResolutionRestricted (k := k) H)
              (completeStandardResolution k ↥H) n).hom ≫
          HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n)) sq1).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun x =>
            HomologicalComplex.homologyMap (tateComplexCoindHomIso B).hom n ≫ x) mid).trans
          ?_)))
  rw [Category.assoc, Category.assoc]

/-- **Caller-typed repackaging of the assembled Tate-Shapiro bridge naturality.**
This is `tateCohomologyCoindIso_homologyMap_naturality` restated with the two
outer factors written as `(_root_.tateCohomologyFunctor n).map` (rather than
`HomologicalComplex.homologyMap ∘ (tateComplexFunctor …).map`) and, consequently,
with the ambient morphism type in the `_root_.tateCohomology` presentation.  The
middle three-factor composite is copied verbatim, so the definitional equality to
the assembled lemma is only the cheap `Functor.comp`/`homologyFunctor` delta on
the outer factors and endpoints — it never re-crosses the `ComplexShape.up ℤ` vs
`(ComplexShape.down ℤ).symm` seam.  This is exactly the shape that the caller
`tateCohomologyCoindIso_naturality` (`CFT/Foundations/TateChangeOfGroup.lean`)
obtains after `simp only [tateCohomologyCoindIso, Iso.trans_hom, …]`, so there it
closes by `exact` with no `whnf` blow-up.
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:shapiro (Prop. 1.13) -/
theorem tateCohomologyCoindIso_naturality_aux {H : Subgroup G} [Fintype ↥H]
    {B C : Rep k ↥H} (f : B ⟶ C) (n : ℤ) :
    (_root_.tateCohomologyFunctor n).map ((Rep.coindFunctor k H.subtype).map f) ≫
      (HomologicalComplex.homologyMap (tateComplexCoindHomIso C).hom n ≫
        (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj C)
            (completeStandardResolutionRestricted (k := k) H)
            (completeStandardResolution k ↥H) n).hom ≫
        HomologicalComplex.homologyMap (tateComplexStandardHomIso C).inv n)
      = (HomologicalComplex.homologyMap (tateComplexCoindHomIso B).hom n ≫
        (CompleteResolution.homologyIsoOp ((linearYoneda k (Rep k ↥H)).obj B)
            (completeStandardResolutionRestricted (k := k) H)
            (completeStandardResolution k ↥H) n).hom ≫
        HomologicalComplex.homologyMap (tateComplexStandardHomIso B).inv n) ≫
        (_root_.tateCohomologyFunctor n).map f :=
  tateCohomologyCoindIso_homologyMap_naturality f n

/-- **The restricted complete-standard Hom short complex** attached to a short
complex `S` of `H`-modules:
`Hom_H(Res^G_H X_•, S.X₁) → Hom_H(Res^G_H X_•, S.X₂) → Hom_H(Res^G_H X_•, S.X₃)`.
Mirror of `completeStandardHomShortComplex` over the *restricted* complete
standard resolution.
-- blueprint.tex foundations:tate-les (Thm. 1.12) — coind Hom-side short complex -/
noncomputable def completeStandardHomShortComplexRestricted {H : Subgroup G}
    (S : ShortComplex (Rep k ↥H)) :
    ShortComplex (HomologicalComplex (ModuleCat k) (ComplexShape.down ℤ).symm) :=
  ShortComplex.mk (completeStandardHomComplexRestrictedMap S.f)
    (completeStandardHomComplexRestrictedMap S.g)
    (by rw [← completeStandardHomComplexRestrictedMap_comp, S.zero,
      completeStandardHomComplexRestrictedMap_zero])

-- PORT (PORT_STANDARD.md §3 rule 3 / §5, task port-profinitecohomology-l01-6-1-1): transparent
-- wrapper — `ShortComplex.mk` of the two known chain maps
-- `completeStandardHomComplexRestrictedMap S.f/g`.
attribute [implicit_reducible] completeStandardHomShortComplexRestricted

/-- The coinduced bridge isomorphisms assemble
`(S.map Coind).map (tateComplexFunctor k G)` into the restricted Hom-side short
complex `completeStandardHomShortComplexRestricted S`.
-- blueprint.tex foundations:tate-les (Thm. 1.12) — coind SES bridge iso -/
noncomputable def completeStandardHomShortComplexRestrictedIso {H : Subgroup G}
    [Fintype ↥H] (S : ShortComplex (Rep k ↥H)) :
    (S.map (Rep.coindFunctor k H.subtype)).map (tateComplexFunctor k G) ≅
      completeStandardHomShortComplexRestricted S :=
  ShortComplex.isoMk (tateComplexCoindHomIso S.X₁) (tateComplexCoindHomIso S.X₂)
    (tateComplexCoindHomIso S.X₃)
    (by exact (tateComplexCoindHomIso_naturality S.f).symm)
    (by exact (tateComplexCoindHomIso_naturality S.g).symm)

omit [DecidableEq G] in
/-- **The coind Hom-side short complex of a short exact sequence is short exact.**
`Coind^{↥H}_G` is exact at finite index (right adjoint of `Res` ⇒ preserves
monos, left adjoint of `Res` ⇒ preserves epis), so `S.map Coind` is short exact;
transport the Tate short exact sequence across the coinduced bridge iso.
-- blueprint.tex foundations:tate-les (Thm. 1.12) — coind Hom-side SES exactness -/
lemma completeStandardHomShortComplexRestricted_shortExact {H : Subgroup G}
    {S : ShortComplex (Rep k ↥H)} (hS : S.ShortExact) :
    (completeStandardHomShortComplexRestricted S).ShortExact := by
  classical
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hcoind : (S.map (Rep.coindFunctor k H.subtype)).ShortExact :=
    hS.map_of_exact (Rep.coindFunctor k H.subtype)
  exact ShortComplex.shortExact_of_iso (completeStandardHomShortComplexRestrictedIso S)
    (TateCohomology.map_tateComplexFunctor_shortExact hcoind)

/-- **δ-naturality of the coinduced Tate/restricted-Hom bridge.**  For a short
exact sequence `S` of `H`-modules and the coinduced short exact sequence
`hcoind : (S.map Coind).ShortExact`, the chain isomorphism
`tateComplexCoindHomIso` commutes with the homology connecting map `δ`.  Proved
from `HomologicalComplex.HomologySequence.δ_naturality` of the coinduced bridge
iso between the Tate and restricted-Hom short exact sequences.
`hcoind` is passed explicitly so the assemble task can supply the desired
instance-independent witness.
-- blueprint.tex foundations:tate-les (Thm. 1.12) — coind bridge δ-naturality -/
theorem tateComplexCoindHomIso_comp_δ {H : Subgroup G} [Fintype ↥H]
    {S : ShortComplex (Rep k ↥H)} (hS : S.ShortExact)
    (hcoind : (S.map (Rep.coindFunctor k H.subtype)).ShortExact) (n : ℤ) :
    HomologicalComplex.homologyMap (tateComplexCoindHomIso S.X₃).hom n ≫
        (completeStandardHomShortComplexRestricted_shortExact hS).δ n (n + 1) rfl =
      (TateCohomology.map_tateComplexFunctor_shortExact hcoind).δ n (n + 1) rfl ≫
        HomologicalComplex.homologyMap (tateComplexCoindHomIso S.X₁).hom (n + 1) := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (completeStandardHomShortComplexRestrictedIso S).hom
    (TateCohomology.map_tateComplexFunctor_shortExact hcoind)
    (completeStandardHomShortComplexRestricted_shortExact hS) n (n + 1) rfl
  exact h.symm

/-- **The coinduced Tate/restricted-Hom chain isomorphism, stated over
`ComplexShape.up ℤ`.**  This is the *same* isomorphism as
`tateComplexCoindHomIso` — its defining term is identical and its (defeq) type
agrees — but its codomain `Hom_H(Res^G_H X_•(G), B)` complex is *written* over
`ComplexShape.up ℤ` rather than the definitionally-equal `(ComplexShape.down ℤ).symm`
that `X_•(G).op` naturally carries.

This mirrors `CompleteResolution.homologyIsoOpUp` (the same shape-seam relabel for
the transport iso).  Both leading factors of the CRUX2 identification composite
(`homologyMapIso (tateComplexCoindHomIso B)` and `homologyIsoOp …`) must be moved
onto `up ℤ` in lockstep before the middle-pair `Iso.inv_hom_id_assoc`
cancellation can fire; this def supplies the coind leg's `up ℤ` form, and
`tateComplexCoindHomIsoUp_eq` is the `rfl` bridge back to the original. -/
-- blueprint.tex foundations:tate-def (Def. 1.11), foundations:restr-complete (Lemma 1.19)
noncomputable def tateComplexCoindHomIsoUp {H : Subgroup G} [Fintype ↥H] (B : Rep k ↥H) :
    tateComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G) ≅
      (((linearYoneda k (Rep k ↥H)).obj B).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        ((completeStandardResolutionRestricted (k := k) H).complex.op) :=
  tateComplexStandardHomIso (Rep.coind H.subtype B : Rep.{u, u, u} k G) ≪≫
    ((NatIso.mapHomologicalComplex (resCoindYonedaIso B) (ComplexShape.down ℤ).symm).app
      ((completeStandardResolution k G).complex.op)).symm

/-- **`homologyMapIso`-level `up ℤ` relabel for the coind leg.**

In the reduced CRUX2 identification goal the coind leading factor appears not as
the bare iso `.hom` but wrapped as `(homologyMapIso (tateComplexCoindHomIso B) n).hom`
— an iso between homology objects whose codomain prints over the
`(ComplexShape.down ℤ).symm` shape carried by `X_•(G).op`.  The bare relabel
`tateComplexCoindHomIsoUp_eq` cannot rewrite that occurrence because its LHS
matches only the unwrapped `.hom`.  This handle supplies the missing
`homologyMapIso`-level equality, moving the wrapped factor onto the
definitionally-equal `up ℤ` form `tateComplexCoindHomIsoUp` so it lines up (in
the same synthesised instance path) with the reshaped `up ℤ` middle pair
`tateComplexStandardHomIso` before the `Iso.inv_hom_id_assoc` cancellation.

Since `tateComplexCoindHomIsoUp B` and `tateComplexCoindHomIso B` have identical
defining terms and defeq codomain shapes, `homologyMapIso` of each has the same
`.hom` up to the `up ℤ` / `(down ℤ).symm` ascription, and the equality holds by
`rfl`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem homologyMapIso_tateComplexCoindHomIsoUp_hom_eq {H : Subgroup G} [Fintype ↥H]
    (B : Rep k ↥H) (n : ℤ) :
    (HomologicalComplex.homologyMapIso (tateComplexCoindHomIsoUp B) n).hom
      = (HomologicalComplex.homologyMapIso (tateComplexCoindHomIso B) n).hom :=
  rfl

/-- `tateComplexCoindHomIsoUp` and `tateComplexCoindHomIso` are the *same*
isomorphism: identical defining term, defeq types, so this is `rfl`.  Use it to
move the coind leg between the `up ℤ`-stated form and the `(down ℤ).symm`-stated
form to match the shape a downstream lemma is phrased in. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem tateComplexCoindHomIsoUp_eq {H : Subgroup G} [Fintype ↥H] (B : Rep k ↥H) :
    (tateComplexCoindHomIsoUp B).hom = (tateComplexCoindHomIso B).hom :=
  rfl

end CFT.Foundations
