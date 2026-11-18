/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNFaithfulPontryagin

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerF2Collapse

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTateReciprocity


/-!
# STEP B factor `f3` — codomain bridge helpers (`class-formations-10-1-2-2-5`)

This module collects the reusable, `sorry`-free algebraic facts needed to identify
the **codomain** of the per-`U` cofinal degree-`0` layer Nakayama–Tate `MulEquiv`
`cofinalHomSideNonposLayerPontryaginEquiv (Rep.trivial ℤ G ℤ) _ fm 0 (le_refl 0) U hAU`
(`CFT/ClassFormations/CofinalLayerHomTNNonpos.lean`) with the blueprint codomain
`Additive (Group.Abelianization (G ⧸ U))` of `recLayerHom fm U`
(`CFT/ClassFormations/Reciprocity.lean`).

The relevant factor is
```
f3 : PD(Multiplicative Ĥ²(Γ/N, (A^U)^N)) ≃* PD(Multiplicative ((finiteLayerSystem A 2).obj
(Opposite.op U)))
```
which is `pontryaginDualLayerCongr e3` for the composite layer iso
`e3 : (finiteLayerSystem A 2).obj (Opposite.op U) ≅ Ĥ²(Γ/N, (A^U)^N)` built from the
Noether-III collapse (`tateCohomologyIsoOfCompatiblePair`), the `Ĥ² ↔ H²`
comparison (`tateCohomologyIsoGroupCohomology`) and a degree relabel.

## Key reusable helper

`pontryaginDualLayerCongr_trans`: the contravariant **composition law** for
`pontryaginDualLayerCongr` (`CFT/ClassFormations/RelativeTNFaithfulPontryagin.lean`),
i.e. `pontryaginDualLayerCongr (e ≪≫ f) = (pontryaginDualLayerCongr f).trans
(pontryaginDualLayerCongr e)`.  This lets the assembled `f3` be split along the
individual isos of `e3`, so the codomain bridge telescopes with the
`characterModulePontryaginDualEquiv` / `tnTargetDual` bridge used by the finite
heart (`nakayamaTatePontryaginEquiv_zrep_zero_eq_reciprocityIso`).

No new axioms.
-/

@[expose] public section

open CategoryTheory Rep TateCohomology TateCohomology ContinuousCohomology

namespace ClassFieldTheory


/-- **Contravariant composition law for `pontryaginDualLayerCongr`.**  Dualising a
composite layer iso `e ≪≫ f : X ≅ Z` equals the (reversed) composite of the
individual dualisations: `PD(Z) ≃* PD(Y) ≃* PD(X)`.  This is a direct consequence
of the contravariant functoriality of `PontryaginDual.map` (`map_apply`) and the
compatibility of `layerHomToMulCont` with composition. -/
-- blueprint.tex foundations:H-2-ab (profinite remark) — dualising a composite layer iso
theorem pontryaginDualLayerCongr_trans {X Y Z : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)]
    [TopologicalSpace (Multiplicative ↥Y)] [DiscreteTopology (Multiplicative ↥Y)]
    [TopologicalSpace (Multiplicative ↥Z)] [DiscreteTopology (Multiplicative ↥Z)]
    (e : X ≅ Y) (f : Y ≅ Z) :
    pontryaginDualLayerCongr (e ≪≫ f)
      = (pontryaginDualLayerCongr f).trans (pontryaginDualLayerCongr e) := by
  refine MulEquiv.ext (fun χ => PontryaginDual.ext (fun p => ?_))
  -- Both sides evaluate `χ` at a `layerHomToMulCont`-image of `p`; the images agree
  -- because `(e ≪≫ f).hom = e.hom ≫ f.hom` and `layerHomToMulCont` is functorial.
  rw [MulEquiv.trans_apply, pontryaginDualLayerCongr_apply, pontryaginDualLayerCongr_apply,
    pontryaginDualLayerCongr_apply]
  simp only [PontryaginDual.map_apply, layerHomToMulCont_apply,
    Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply, toAdd_ofAdd]

/-- `pontryaginDualLayerCongr` respects identities: dualising `Iso.refl X` is the
identity `MulEquiv` on `PD(Multiplicative X)`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark) — dualising the identity layer iso
theorem pontryaginDualLayerCongr_refl {X : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)] :
    pontryaginDualLayerCongr (Iso.refl X) = MulEquiv.refl (PontryaginDual (Multiplicative ↥X)) := by
  refine MulEquiv.ext (fun χ => PontryaginDual.ext (fun p => ?_))
  rw [pontryaginDualLayerCongr_apply]
  simp only [PontryaginDual.map_apply, layerHomToMulCont_apply, Iso.refl_hom,
    ModuleCat.hom_id, LinearMap.id_apply, ofAdd_toAdd, MulEquiv.refl_apply]

/-- `pontryaginDualLayerCongr` respects inverses: dualising `e.symm` equals the
`MulEquiv`-inverse of dualising `e`.  Immediate from the construction of
`pontryaginDualLayerCongr` (its `invFun` is `PontryaginDual.map (layerHomToMulCont
e.inv)`, and `e.symm.hom = e.inv` definitionally). -/
-- blueprint.tex foundations:H-2-ab (profinite remark) — dualising the inverse layer iso
theorem pontryaginDualLayerCongr_symm {X Y : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)]
    [TopologicalSpace (Multiplicative ↥Y)] [DiscreteTopology (Multiplicative ↥Y)]
    (e : X ≅ Y) :
    (pontryaginDualLayerCongr e).symm = pontryaginDualLayerCongr e.symm :=
  rfl

/-- **Telescoping law.**  Composing the dual of `f : Y ≅ Z` with the inverse of the
dual of `e : Y ≅ X` telescopes to the dual of the single composite `e.symm ≪≫ f`.
This is the exact shape that collapses the A-side dualisation factor `f3 =
pontryaginDualLayerCongr e3` against the `cofinalCodomainBridge` dualiser
`(pontryaginDualLayerCongr eCoh).symm` into one `pontryaginDualLayerCongr` of the
A-side collapse iso `eCoh.symm ≪≫ e3`. -/
-- blueprint.tex foundations:H-2-ab (profinite remark) — telescoping two layer dualisers
theorem pontryaginDualLayerCongr_trans_symm {X Y Z : ModuleCat ℤ}
    [TopologicalSpace (Multiplicative ↥X)] [DiscreteTopology (Multiplicative ↥X)]
    [TopologicalSpace (Multiplicative ↥Y)] [DiscreteTopology (Multiplicative ↥Y)]
    [TopologicalSpace (Multiplicative ↥Z)] [DiscreteTopology (Multiplicative ↥Z)]
    (e : Y ≅ X) (f : Y ≅ Z) :
    (pontryaginDualLayerCongr f).trans (pontryaginDualLayerCongr e).symm
      = pontryaginDualLayerCongr (e.symm ≪≫ f) := by
  rw [pontryaginDualLayerCongr_symm, pontryaginDualLayerCongr_trans]

/-- **Telescoping law with a shared tail.**  For layer isos `e3 : L ≅ R` and
`eCoh : L ≅ T` and any `MulEquiv` tail `C : PD(Multiplicative T) ≃* W`, dualising `e3`
then `(pontryaginDualLayerCongr eCoh).symm` then `C` collapses the two dualisers into
a single `pontryaginDualLayerCongr (eCoh.symm ≪≫ e3)` followed by `C`.  This is the
exact shape of the STEP B `f3` codomain square: `f3 = pontryaginDualLayerCongr e3`,
`cofinalCodomainBridge = (pontryaginDualLayerCongr eCoh).symm.trans C` with `C` the
`characterModulePontryaginDualEquiv`/`tnTargetDual` finite codomain bridge. -/
-- blueprint.tex foundations:H-2-ab (profinite remark) — telescoping with a shared tail
theorem pontryaginDualLayerCongr_symm_trans_tail {L R T : ModuleCat ℤ} {W : Type}
    [Group W]
    [TopologicalSpace (Multiplicative ↥L)] [DiscreteTopology (Multiplicative ↥L)]
    [TopologicalSpace (Multiplicative ↥R)] [DiscreteTopology (Multiplicative ↥R)]
    [TopologicalSpace (Multiplicative ↥T)] [DiscreteTopology (Multiplicative ↥T)]
    (e3 : L ≅ R) (eCoh : L ≅ T)
    (C : PontryaginDual (Multiplicative ↥T) ≃* W) :
    (pontryaginDualLayerCongr e3).trans ((pontryaginDualLayerCongr eCoh).symm.trans C)
      = (pontryaginDualLayerCongr (eCoh.symm ≪≫ e3)).trans C := by
  refine MulEquiv.ext (fun χ => ?_)
  rw [pontryaginDualLayerCongr_trans, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.trans_apply, MulEquiv.trans_apply, pontryaginDualLayerCongr_symm]

/-- **The two dualisers agree.**  For a `ModuleCat ℤ` iso `e : X ≅ Y` of finite
discrete layers, the topological Pontryagin-dual congruence `pontryaginDualLayerCongr e`
(`RelativeTNFaithfulPontryagin.lean`) is the `characterModulePontryaginDualEquiv`-conjugate
of the *algebraic* character-module dualiser `CharacterModule.dual e.hom.hom`
(`Mathlib.Algebra.Module.CharacterModule`).

This is the bridge that lets the assembled codomain factor `f3 =
pontryaginDualLayerCongr e3` (built from Noether-III collapse, `Ĥ² ↔ H²` and a
degree relabel) be transported to the finite heart's `charDual`/`tnTargetDual`
codomain bridge, which is phrased with `CharacterModule`.  The proof runs the
hom-level naturality of `characterModulePontryaginDualEquiv` at
`g = e.hom.hom.toAddMonoidHom`, using that `multiplicativeCtsHom g` and
`layerHomToMulCont e.hom` are the *same* continuous monoid hom (both
`AddMonoidHom.toMultiplicative` of the underlying linear map). -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20) — pontryaginDualLayerCongr = charDual-conjugated
-- CharacterModule.dual
theorem pontryaginDualLayerCongr_eq_charDual_congr {X Y : ModuleCat ℤ}
    [TopologicalSpace ↥X] [DiscreteTopology ↥X] [Finite ↥X]
    [TopologicalSpace ↥Y] [DiscreteTopology ↥Y] [Finite ↥Y]
    (e : X ≅ Y) (χ : PontryaginDual (Multiplicative ↥Y)) :
    pontryaginDualLayerCongr e χ
      = ContinuousCohomology.characterModulePontryaginDualEquiv ↥X
          (Multiplicative.ofAdd
            (CharacterModule.dual e.hom.hom
              (Multiplicative.toAdd
                ((ContinuousCohomology.characterModulePontryaginDualEquiv ↥Y).symm χ)))) := by
  classical
  -- Abbreviate the algebraic character on `Y` corresponding to `χ`.
  set cc : CharacterModule ↥Y :=
    Multiplicative.toAdd
      ((ContinuousCohomology.characterModulePontryaginDualEquiv ↥Y).symm χ) with hcc
  -- `dual e.hom.hom cc = cc.comp (e.hom.hom).toAddMonoidHom`.
  rw [CharacterModule.dual_apply, pontryaginDualLayerCongr_apply]
  -- Hom-level naturality of the reconciliation equiv at `g = e.hom.hom.toAddMonoidHom`.
  rw [ContinuousCohomology.characterModulePontryaginDualEquiv_naturality
        (e.hom.hom).toAddMonoidHom cc]
  -- `ofAdd cc` reconciles back to `χ`.
  have hχ : ContinuousCohomology.characterModulePontryaginDualEquiv ↥Y
      (Multiplicative.ofAdd cc) = χ := by
    rw [hcc, ofAdd_toAdd, MulEquiv.apply_symm_apply]
  rw [hχ]
  -- The two continuous monoid homs coincide, so the two `PontryaginDual.map`s agree.
  rfl

section CofinalCodomainBridge

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **STEP B `f3` codomain-object bridge (a).**  For the trivial coefficient module
`A = ℤ` and `i = 0`, the codomain of `cofinalHomSideNonposLayerPontryaginEquiv
(Rep.trivial ℤ G ℤ) _ fm 0 (le_refl 0) U hAU`
(`CFT/ClassFormations/CofinalLayerHomTNNonpos.lean`), namely
`PD(Multiplicative ((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)))`
`= PD(Multiplicative H²(G ⧸ U, Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) U))`
(`FiniteLayers.lean:200`), is identified with the blueprint codomain
`Additive (Group.Abelianization (G ⧸ U))` of `recLayerHom fm U` (`Reciprocity.lean`).

The iso is the explicit composite of the four bridges spelled out in the finite
heart (`nakayamaTatePontryaginEquiv_zrep_zero_eq_reciprocityIso`,
`FiniteNakayamaTateReciprocity.lean`):

1. **Coefficient collapse** `H²(Γ, Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) U) ≅ H²(Γ, Zrep Γ)`
   via `(groupCohomology.functor ℤ Γ 2).mapIso (trivialQuotInvIso (U : Subgroup G))`
   (`CofinalLayerF2Collapse.lean:100`); recall the DEFEQ
   `Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) U = (Rep.trivial ℤ G ℤ).quotientToInvariants U`
   and `Zrep (G := Γ) = Rep.trivial ℤ Γ ℤ`.
2. **`Ĥ² ↔ H²`** in reverse, `(tateCohomologyIsoGroupCohomology (Zrep Γ) 2).symm`,
   landing on `tateCohomology (Zrep Γ) 2` (`Tate.lean:104`).

Steps (1)+(2) form the layer iso `eCoh : X ≅ Ĥ²(Γ,ℤ)`, dualised contravariantly
by `pontryaginDualLayerCongr eCoh` and read backwards (`.symm`) into
`PD(Multiplicative Ĥ²(Γ,ℤ))`.  Then

3. the Pontryagin / `CharacterModule` reconciliation
   `(characterModulePontryaginDualEquiv ↥(Ĥ²(Γ,ℤ))).symm`
   (`LayerPontryaginDual.lean:150`), and
4. `tnTargetDual (G := Γ) : CharacterModule Ĥ²(Γ,ℤ) ≅ Additive (Group.Abelianization Γ)`
   (`FiniteReciprocity/NakayamaMap.lean:344`).

This is deliverable (a) — the object identification only; the commuting-square
compatibility with `f3` and the finite bridge is the sibling task
`class-formations-10-1-2-2-5-2`. -/
-- blueprint.tex tn:nakayama-tate, foundations:H-2-ab, def:finrec-rec
-- (f3 codomain object bridge, A = ℤ, i = 0)
noncomputable def cofinalCodomainBridge (U : OpenNormalSubgroup G)
    (_hAU : IsFixedBy (Rep.trivial ℤ G ℤ) (U : Subgroup G)) :
    PontryaginDual (Multiplicative
        ↥((finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)))
      ≃* Multiplicative (Additive (Group.Abelianization (G ⧸ (U : Subgroup G)))) := by
  classical
  letI : (U : Subgroup G).Normal := U.isNormal'
  haveI : Finite (G ⧸ (U : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen (U : Subgroup G) U.isOpen
  letI : Fintype (G ⧸ (U : Subgroup G)) := Fintype.ofFinite _
  letI : DecidableEq (G ⧸ (U : Subgroup G)) := Classical.decEq _
  haveI : Finite ↥(tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2) :=
    TateCohomology.finite_tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2
  -- (1) A-side coefficient collapse `H²(Γ, (ℤ)^U) ≅ H²(Γ, ℤ)` (single-level, LANDED).
  let c1 : (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)
      ≅ groupCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2 :=
    (groupCohomology.functor ℤ (G ⧸ (U : Subgroup G)) 2).mapIso
      (trivialQuotInvIso (U : Subgroup G))
  -- (1)+(2) the layer iso `X ≅ Ĥ²(Γ,ℤ)` (collapse then `Ĥ² ↔ H²` in reverse).
  let eCoh : (finiteLayerSystem (Rep.trivial ℤ G ℤ) 2).obj (Opposite.op U)
      ≅ tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2 :=
    c1 ≪≫ (TateCohomology.tateCohomologyIsoGroupCohomology
             (Zrep (G := G ⧸ (U : Subgroup G))) 2).symm
  -- Dualise (contravariant) and read backwards, then apply (3) and (4).
  exact (pontryaginDualLayerCongr eCoh).symm.trans
    ((ContinuousCohomology.characterModulePontryaginDualEquiv
        ↥(tateCohomology (Zrep (G := G ⧸ (U : Subgroup G))) 2)).symm.trans
      (AddEquiv.toMultiplicative
        (ClassFieldTheory.tnTargetDual (G := G ⧸ (U : Subgroup G))).toLinearEquiv.toAddEquiv))

-- Transparent wrapper (`PORT_STANDARD.md` §5): the reversed `pontryaginDualLayerCongr` of the
-- known layer iso `eCoh`, composed with the fixed
-- `characterModulePontryaginDualEquiv`/`tnTargetDual` tail.  See
-- `dashboard/definitions/ClassFieldTheory.cofinalCodomainBridge.json`.
attribute [implicit_reducible] cofinalCodomainBridge

end CofinalCodomainBridge

end ClassFieldTheory
