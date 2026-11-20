/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PairingCompatQuotient

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentPackaging

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRepPPartIsoProf

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimeToPTorsionPPartIsoDisc


/-!
# Part 10: the `A/T_{p'}` `p`-primary reduction lemma (capstone), `i ≤ 0`

This module is the terminal assembly step of `dual-5-1-2-4` (blueprint.tex
`\label{dual:abstract}` (ii) Step 3, first half, lines ~8580–8590).  It combines

* the **profinite pairing compatibility square** for the quotient map
  `q : A ⟶ A ⧸ T_{p'}`, `dualityPairing_qStar_compat`
  (`CFT/Duality/PairingCompatQuotient.lean`, `dual-5-1-2-4-2`);
* the **coefficient-side** `p`-primary iso `coeffPPrimaryIsoProf`
  (`CFT/Duality/HomRepPPartIsoProf.lean`, degree `i ≤ 0`, profinite regime);
* the **A-side** `p`-primary iso `aSidePPrimaryIsoDisc`
  (`CFT/Duality/PrimeToPTorsionPPartIsoDisc.lean`, degree `2 - i ≥ 1`, discrete
  torsion regime)

into the commuting square and the reduction lemma that `dual-5-1-3` consumes to
"replace `A` by `A ⧸ T_{p'}`" when proving bijectivity of the restricted
`p`-primary pairing map `f = thetaLeZeroPrimaryMap`.

## Main declarations (namespace `TateCohomology`)

* `coeffPPrimaryIsoComap` — the coefficient iso `coeffPPrimaryIsoProf`,
  transported through the profinite incarnation equivalences `eSrc` / `eSrc'`
  to an `AddEquiv` between the two `thetaLeZeroPrimaryMap` **source** subgroups
  `(tateHomRepPSylow · C p i).comap eSrc.toAddMonoidHom`.
* `thetaLeZeroPrimaryMap_qStar_compat_square` — **deliverable 1**: for a
  `p`-primary source class `φ` (of `A ⧸ T_{p'}`) and a `p`-primary target class
  `y` (of `A`), the pairing map for `A` on `coeffPPrimaryIsoComap φ` paired with
  `y` equals the pairing map for `A ⧸ T_{p'}` on `φ` paired with
  `aSidePPrimaryIsoDisc y`.  Inherited from `dualityPairing_qStar_compat`.
* `pPrimaryTargetDualEquiv` — the Pontryagin dual of `aSidePPrimaryIsoDisc`:
  precomposition with the (continuous) `A`-side iso turns the target dual for
  `A ⧸ T_{p'}` into the target dual for `A`.
* `thetaLeZeroPrimaryMap_bijective_iff` — **deliverable 2**: `θᵢ(p)` for `A` is
  bijective iff `θᵢ(p)` for `A ⧸ T_{p'}` is, matched under the commuting square.
* `thetaLeZeroPrimary_iso_iff` — the topological-iso version: given forward
  continuity of both pairings, an `A`-side `≃ₜ+` exists iff an
  `A ⧸ T_{p'}`-side one does.

## Reuse

* `dualityPairing_qStar_compat` (`CFT/Duality/PairingCompatQuotient.lean`).
* `thetaLeZeroPrimaryMap` / `thetaLeZeroPrimary_iso_of_bijective`
  (`CFT/Duality/PrimaryComponentPackaging.lean`).
* `coeffPPrimaryIsoProf` / `tateProfiniteMapPSylow_coe`
  (`CFT/Duality/HomRepPPartIsoProf.lean`, `CFT/Duality/ProfiniteDeflationLimPass.lean`).
* `aSidePPrimaryIsoDisc` / `aSidePrimaryComponentQMap`
  (`CFT/Duality/PrimeToPTorsionPPartIsoDisc.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

universe u

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ### A generic restriction of an `AddEquiv` to a comap subgroup -/

/-- **Restriction of an ambient `AddEquiv` `e : X ≃+ Y` to the comap of a
subgroup.**  `e` maps `S.comap e.toAddMonoidHom` bijectively onto `S`.  This is
the incarnation-bridge tool: it identifies a `p`-Sylow subgroup pulled back along
a profinite incarnation equivalence with the `p`-Sylow subgroup itself. -/
def restrictComapEquiv {X Y : Type*} [AddGroup X] [AddGroup Y]
    (e : X ≃+ Y) (S : AddSubgroup Y) :
    ↥(S.comap e.toAddMonoidHom) ≃+ ↥S where
  toFun x := ⟨e x, by have := x.property; rwa [AddSubgroup.mem_comap] at this⟩
  invFun y := ⟨e.symm y, by
    rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
    exact y.property⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x x' := Subtype.ext (map_add e _ _)

@[simp] theorem restrictComapEquiv_coe {X Y : Type*} [AddGroup X] [AddGroup Y]
    (e : X ≃+ Y) (S : AddSubgroup Y) (x : ↥(S.comap e.toAddMonoidHom)) :
    (restrictComapEquiv e S x : Y) = e (x : X) := rfl

@[simp] theorem restrictComapEquiv_symm_coe {X Y : Type*} [AddGroup X] [AddGroup Y]
    (e : X ≃+ Y) (S : AddSubgroup Y) (y : ↥S) :
    ((restrictComapEquiv e S).symm y : X) = e.symm (y : Y) := rfl

/-! ### Coercion lemmas for the two `p`-primary isos -/

variable (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

/-- The underlying value of `coeffPPrimaryIsoProf` is the restriction of the
coefficient functoriality `q_* = tateProfiniteMap … (qStar …) i`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (coeffPPrimaryIsoProf is the restriction of q*)
theorem coeffPPrimaryIsoProf_coe [Module.Finite ℤ A] (hA : IsDiscrete A)
    (hC : IsDiscrete C) (i : ℤ) (hi : i ≤ 0)
    (z : abelianProfinitePSylow p
      ↥(tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) i)) :
    (coeffPPrimaryIsoProf p hp A C hA hC i hi z : ↥(tateProfinite (homRep A C) i))
      = (tateProfiniteMap (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
          (qStar p hp A C) i).hom
          (z : ↥(tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) i)) :=
  tateProfiniteMapPSylow_coe (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
    (qStar p hp A C) p i z

/-- The underlying value of `aSidePPrimaryIsoDisc` is the restriction of the
`A`-side functoriality `q_* = tateProfiniteMap … (quotientMap …) (2-i)`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (aSidePPrimaryIsoDisc is the restriction of q_*)
theorem aSidePPrimaryIsoDisc_coe [Module.Finite ℤ A] (hA : IsDiscrete A)
    (j : ℤ) (hj : 1 ≤ j)
    (y : AddCommGroup.primaryComponent (TateDisc A j) p) :
    (@aSidePPrimaryIsoDisc _ _ _ _ _ _ p hp A (homRep_finite_hV2 A) hA j hj y).val
      = (tateProfiniteMap A (quotientByPrimeToPTorsion p hp A)
          (quotientMap p hp A) j).hom ((y : TateDisc A j)) :=
  rfl

section Assembly

variable [Module.Finite ℤ A] [Module.Finite ℤ (quotientByPrimeToPTorsion p hp A)]
  (fmC : FormationModule C) (hCd : IsDiscrete C) (hA : IsDiscrete A) (hC : IsDiscrete C)
  (i : ℤ) (hi : i ≤ 0)
  (hlc : IsLevelCompact (homRep A C))
  (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
  (hlc' : IsLevelCompact (homRep (quotientByPrimeToPTorsion p hp A) C))
  (eSrc' : Additive ↥(homRepProfiniteGrp (quotientByPrimeToPTorsion p hp A) C hlc' i hi)
      ≃+ ↥(tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) i))

/-- **The coefficient `p`-primary iso, transported to the `thetaLeZeroPrimaryMap`
sources** via the profinite incarnation equivalences `eSrc`, `eSrc'`.  Stated on
`abelianProfinitePSylow …` (definitionally `tateHomRepPSylow`, the source of
`thetaLeZeroPrimaryMap`), so that the three-fold `AddEquiv.trans` needs no defeq
unfold.  blueprint.tex dual:abstract (ii) Step 3 (coefficient iso on the f-sources). -/
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]`, an `AddEquiv.trans` composite.
@[implicit_reducible]
noncomputable def coeffPPrimaryIsoComap :
    ↥((abelianProfinitePSylow p
          ↥(tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) i)).comap
        eSrc'.toAddMonoidHom)
      ≃+ ↥((abelianProfinitePSylow p ↥(tateProfinite (homRep A C) i)).comap
          eSrc.toAddMonoidHom) :=
  ((restrictComapEquiv eSrc'
        (abelianProfinitePSylow p
          ↥(tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) i))).trans
      (coeffPPrimaryIsoProf p hp A C hA hC i hi)).trans
    (restrictComapEquiv eSrc (abelianProfinitePSylow p ↥(tateProfinite (homRep A C) i))).symm

omit [Module.Finite ℤ (quotientByPrimeToPTorsion p hp A)] in
/-- The transported coefficient iso, read through `eSrc`, is `q_*` read through
`eSrc'`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (coeffPPrimaryIsoComap eSrc-compatibility)
theorem eSrc_coeffPPrimaryIsoComap
    (x' : ↥((abelianProfinitePSylow p
          ↥(tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) i)).comap
        eSrc'.toAddMonoidHom)) :
    eSrc ((coeffPPrimaryIsoComap p hp A C hA hC i hi hlc eSrc hlc' eSrc' x' :
        ↥((abelianProfinitePSylow p ↥(tateProfinite (homRep A C) i)).comap
          eSrc.toAddMonoidHom)) :
        Additive ↥(homRepProfiniteGrp A C hlc i hi))
      = (tateProfiniteMap (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
          (qStar p hp A C) i).hom
          (eSrc' (x' :
            Additive ↥(homRepProfiniteGrp (quotientByPrimeToPTorsion p hp A) C hlc' i hi))) := by
  simp only [coeffPPrimaryIsoComap, AddEquiv.trans_apply]
  rw [restrictComapEquiv_symm_coe, AddEquiv.apply_symm_apply, coeffPPrimaryIsoProf_coe,
    restrictComapEquiv_coe]

/-- Helper: `QModZd.equiv ∘ thetaLeZeroCts = dualityPairing ∘ (eSrc × TateDisc.equiv)`. -/
theorem qModZd_equiv_thetaLeZeroCts (M : Rep ℤ G) [Module.Finite ℤ M]
    (fmM : FormationModule C) (hMd : IsDiscrete C) (j : ℤ) (hj : j ≤ 0)
    (hlcM : IsLevelCompact (homRep M C))
    (eS : Additive ↥(homRepProfiniteGrp M C hlcM j hj) ≃+ ↥(tateProfinite (homRep M C) j))
    (u : Additive ↥(homRepProfiniteGrp M C hlcM j hj)) (v : TateDisc M (2 - j)) :
    QModZd.equiv (thetaLeZeroCts M C fmM hMd j hj hlcM eS u v)
      = dualityPairing M C fmM hMd j hj (eS u) (TateDisc.equiv M (2 - j) v) := rfl

/-- **The `p`-primary pairing compatibility square** (deliverable 1; blueprint
`dual:abstract` (ii) Step 3).  Inherited from `dualityPairing_qStar_compat`
(`dual-5-1-2-4-2`) via the coercion identities of the two `p`-primary isos. -/
-- blueprint.tex dual:abstract (ii) Step 3 (θᵢ(p) compatibility square for q)
theorem thetaLeZeroPrimaryMap_qStar_compat_square
    (φ : ↥((abelianProfinitePSylow p
          ↥(tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) i)).comap
        eSrc'.toAddMonoidHom))
    (y : ↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p)) :
    thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc
        (coeffPPrimaryIsoComap p hp A C hA hC i hi hlc eSrc hlc' eSrc' φ) y
      = thetaLeZeroPrimaryMap (quotientByPrimeToPTorsion p hp A) C fmC hCd p i hi hlc' eSrc'
          φ (@aSidePPrimaryIsoDisc _ _ _ _ _ _ p hp A (homRep_finite_hV2 A) hA (2 - i)
              (by omega) y) := by
  apply QModZd.equiv.injective
  rw [thetaLeZeroPrimaryMap_apply_apply, thetaLeZeroPrimaryMap_apply_apply,
    qModZd_equiv_thetaLeZeroCts, qModZd_equiv_thetaLeZeroCts]
  rw [eSrc_coeffPPrimaryIsoComap]
  simp only [TateDisc.equiv_apply]
  rw [aSidePPrimaryIsoDisc_coe]
  exact dualityPairing_qStar_compat p hp A C fmC hCd i hi (eSrc' (φ : _)) (y : TateDisc A (2 - i))

/-! ### The Pontryagin dual of the `A`-side iso, and the reduction lemma (deliverable 2) -/

/-- The `A`-side `p`-primary iso as a continuous hom (both components are
discrete, so continuity is automatic). -/
noncomputable def aSideCts :
    ↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p) →ₜ+
      ↥(AddCommGroup.primaryComponent (TateDisc (quotientByPrimeToPTorsion p hp A) (2 - i)) p) :=
  ⟨(@aSidePPrimaryIsoDisc _ _ _ _ _ _ p hp A (homRep_finite_hV2 A) hA (2 - i)
      (by omega)).toAddMonoidHom, continuous_of_discreteTopology⟩

/-- The inverse `A`-side `p`-primary iso as a continuous hom. -/
noncomputable def aSideCtsSymm :
    ↥(AddCommGroup.primaryComponent (TateDisc (quotientByPrimeToPTorsion p hp A) (2 - i)) p) →ₜ+
      ↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p) :=
  ⟨(@aSidePPrimaryIsoDisc _ _ _ _ _ _ p hp A (homRep_finite_hV2 A) hA (2 - i)
      (by omega)).symm.toAddMonoidHom, continuous_of_discreteTopology⟩

omit [Module.Finite ℤ (quotientByPrimeToPTorsion p hp A)] in
@[simp] theorem aSideCts_apply (y : ↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p)) :
    aSideCts p hp A hA i hi y
      = @aSidePPrimaryIsoDisc _ _ _ _ _ _ p hp A (homRep_finite_hV2 A) hA (2 - i) (by omega) y :=
  rfl

omit [Module.Finite ℤ (quotientByPrimeToPTorsion p hp A)] in
@[simp] theorem aSideCtsSymm_apply
    (y : ↥(AddCommGroup.primaryComponent (TateDisc (quotientByPrimeToPTorsion p hp A) (2 - i)) p)) :
    aSideCtsSymm p hp A hA i hi y
      = (@aSidePPrimaryIsoDisc _ _ _ _ _ _ p hp A (homRep_finite_hV2 A) hA (2 - i)
          (by omega)).symm y :=
  rfl

/-- **The Pontryagin dual of the `A`-side `p`-primary iso** (deliverable 2, the
right vertical of the square): precomposition with the `A`-side iso is an
`AddEquiv` from the target dual for `A ⧸ T_{p'}` to the target dual for `A`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (Pontryagin dual of the A-side iso)
noncomputable def pPrimaryTargetDualEquiv :
    (↥(AddCommGroup.primaryComponent (TateDisc (quotientByPrimeToPTorsion p hp A) (2 - i)) p)
        →ₜ+ QModZd)
      ≃+ (↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p) →ₜ+ QModZd) where
  toFun g := g.comp (aSideCts p hp A hA i hi)
  invFun h := h.comp (aSideCtsSymm p hp A hA i hi)
  left_inv g := by
    apply ContinuousAddMonoidHom.ext; intro w
    simp only [ContinuousAddMonoidHom.coe_comp, Function.comp_apply, aSideCts_apply,
      aSideCtsSymm_apply, AddEquiv.apply_symm_apply]
  right_inv h := by
    apply ContinuousAddMonoidHom.ext; intro w
    simp only [ContinuousAddMonoidHom.coe_comp, Function.comp_apply, aSideCts_apply,
      aSideCtsSymm_apply, AddEquiv.symm_apply_apply]
  map_add' g g' := by apply ContinuousAddMonoidHom.ext; intro w; rfl

omit [Module.Finite ℤ (quotientByPrimeToPTorsion p hp A)] in
@[simp] theorem pPrimaryTargetDualEquiv_apply_apply
    (g : ↥(AddCommGroup.primaryComponent
        (TateDisc (quotientByPrimeToPTorsion p hp A) (2 - i)) p) →ₜ+ QModZd)
    (y : ↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p)) :
    pPrimaryTargetDualEquiv p hp A hA i hi g y
      = g (@aSidePPrimaryIsoDisc _ _ _ _ _ _ p hp A (homRep_finite_hV2 A) hA (2 - i)
          (by omega) y) := rfl

include hA hC in
/-- **The `A ⧸ T_{p'}` `p`-primary reduction lemma** (deliverable 2; blueprint
`dual:abstract` (ii) Step 3).  The restricted `p`-primary pairing map
`f = thetaLeZeroPrimaryMap` for `A` is bijective iff the one for `A ⧸ T_{p'}` is,
matched under the commuting compatibility square: the left vertical
`coeffPPrimaryIsoComap` and the right vertical `pPrimaryTargetDualEquiv` are
`AddEquiv`s, so bijectivity of the middle map transfers.  This is the shape
`dual-5-1-3` consumes to "replace `A` by `A ⧸ T_{p'}`" for `i ≤ 0`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (A/T_{p'} bijectivity reduction, i ≤ 0)
theorem thetaLeZeroPrimaryMap_bijective_iff :
    Function.Bijective (thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc)
      ↔ Function.Bijective
          (thetaLeZeroPrimaryMap (quotientByPrimeToPTorsion p hp A) C fmC hCd p i hi hlc'
            eSrc') := by
  have hcomp :
      (⇑(thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc))
          ∘ ⇑(coeffPPrimaryIsoComap p hp A C hA hC i hi hlc eSrc hlc' eSrc')
        = (⇑(pPrimaryTargetDualEquiv p hp A hA i hi))
          ∘ ⇑(thetaLeZeroPrimaryMap (quotientByPrimeToPTorsion p hp A) C fmC hCd p i hi hlc'
              eSrc') := by
    funext φ
    apply ContinuousAddMonoidHom.ext; intro y
    rw [Function.comp_apply, Function.comp_apply,
      thetaLeZeroPrimaryMap_qStar_compat_square, pPrimaryTargetDualEquiv_apply_apply]
  calc Function.Bijective (thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc)
      ↔ Function.Bijective ((⇑(thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc))
          ∘ ⇑(coeffPPrimaryIsoComap p hp A C hA hC i hi hlc eSrc hlc' eSrc')) :=
        (Function.Bijective.of_comp_iff _
          (coeffPPrimaryIsoComap p hp A C hA hC i hi hlc eSrc hlc' eSrc').bijective).symm
    _ ↔ Function.Bijective ((⇑(pPrimaryTargetDualEquiv p hp A hA i hi))
          ∘ ⇑(thetaLeZeroPrimaryMap (quotientByPrimeToPTorsion p hp A) C fmC hCd p i hi hlc'
              eSrc')) := Iff.of_eq (congrArg Function.Bijective hcomp)
    _ ↔ Function.Bijective
          (thetaLeZeroPrimaryMap (quotientByPrimeToPTorsion p hp A) C fmC hCd p i hi hlc'
              eSrc') :=
        Function.Bijective.of_comp_iff' (pPrimaryTargetDualEquiv p hp A hA i hi).bijective _

include hA hC in
/-- **The topological-iso version of the reduction lemma** (deliverable 2, second
half).  Given forward continuity of `θᵢ` on both sides, a `p`-primary
topological iso (with the pairing-compatibility conjunct) exists for `A` iff one
exists for `A ⧸ T_{p'}`.  This is the `≃ₜ+` shape `dual-5-1-3` glues via
`dual-5-1`: the existence of such an iso is equivalent to bijectivity of the
restricted `p`-primary pairing map, and those bijectivities are matched by
`thetaLeZeroPrimaryMap_bijective_iff`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (A/T_{p'} topological-iso reduction, i ≤ 0)
theorem thetaLeZeroPrimary_iso_iff
    (hcont : Continuous (thetaLeZeroCts A C fmC hCd i hi hlc eSrc))
    (hcont' : Continuous
      (thetaLeZeroCts (quotientByPrimeToPTorsion p hp A) C fmC hCd i hi hlc' eSrc')) :
    (∃ e : ↥((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom)
        ≃ₜ+ (↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p) →ₜ+ QModZd),
      ∀ (x : ↥((tateHomRepPSylow A C p i).comap eSrc.toAddMonoidHom))
        (y : ↥(AddCommGroup.primaryComponent (TateDisc A (2 - i)) p)),
        (e x) y = thetaLeZeroCts A C fmC hCd i hi hlc eSrc (↑x) (↑y))
      ↔ (∃ e : ↥((tateHomRepPSylow (quotientByPrimeToPTorsion p hp A) C p i).comap
            eSrc'.toAddMonoidHom)
          ≃ₜ+ (↥(AddCommGroup.primaryComponent
            (TateDisc (quotientByPrimeToPTorsion p hp A) (2 - i)) p) →ₜ+ QModZd),
        ∀ (x : ↥((tateHomRepPSylow (quotientByPrimeToPTorsion p hp A) C p i).comap
            eSrc'.toAddMonoidHom))
          (y : ↥(AddCommGroup.primaryComponent
            (TateDisc (quotientByPrimeToPTorsion p hp A) (2 - i)) p)),
          (e x) y = thetaLeZeroCts (quotientByPrimeToPTorsion p hp A) C fmC hCd i hi hlc' eSrc'
            (↑x) (↑y)) := by
  constructor
  · rintro ⟨e, he⟩
    have hbijA : Function.Bijective (thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc) := by
      have hfun : ⇑(thetaLeZeroPrimaryMap A C fmC hCd p i hi hlc eSrc) = ⇑e := by
        funext x; apply ContinuousAddMonoidHom.ext; intro y
        rw [thetaLeZeroPrimaryMap_apply_apply, he x y]
      rw [hfun]; exact e.bijective
    exact thetaLeZeroPrimary_iso_of_bijective (quotientByPrimeToPTorsion p hp A) C fmC hCd p i hi
      hlc' eSrc' hcont'
      ((thetaLeZeroPrimaryMap_bijective_iff p hp A C fmC hCd hA hC i hi hlc eSrc hlc'
        eSrc').mp hbijA)
  · rintro ⟨e, he⟩
    have hbijQ : Function.Bijective
        (thetaLeZeroPrimaryMap (quotientByPrimeToPTorsion p hp A) C fmC hCd p i hi hlc' eSrc') := by
      have hfun : ⇑(thetaLeZeroPrimaryMap (quotientByPrimeToPTorsion p hp A) C fmC hCd p i hi hlc'
          eSrc') = ⇑e := by
        funext x; apply ContinuousAddMonoidHom.ext; intro y
        rw [thetaLeZeroPrimaryMap_apply_apply, he x y]
      rw [hfun]; exact e.bijective
    exact thetaLeZeroPrimary_iso_of_bijective A C fmC hCd p i hi hlc eSrc hcont
      ((thetaLeZeroPrimaryMap_bijective_iff p hp A C fmC hCd hA hC i hi hlc eSrc hlc'
        eSrc').mpr hbijQ)

end Assembly

end TateCohomology
