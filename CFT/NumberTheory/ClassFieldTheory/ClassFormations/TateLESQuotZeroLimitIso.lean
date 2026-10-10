/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESQuotZeroInput

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnCofinal


/-!
# Part 9: identifying the degree-`0` `layerTateZero` `J`-limit with `A^G/N_G A`

Task `class-formations-6-2-2-2-2-2-2` (transport-identification child of the
degree-`0` middle-node transport `class-formations-6-2-2-2-2-2`).

This module identifies the degree-`0` `layerTateZero`-model `J`-limit middle
short complex (over `J := (unNormImageSurjProperty A A'' j).FullSubcategory`) with
the concrete universal-norm quotient complex
`A'^G/N_G A' → A^G/N_G A → A''^G/N_G A''`.

The identification is built in three steps (parent SUGGESTED ROUTE):

* `layerTateZeroLimitCone` / `layerTateZeroLimitConeIsLimit` — a *direct* limit
  cone for the covariant diagram `layerTateZeroDiagram A` over
  `OpenNormalSubgroup G`, with vertex the concrete `k`-submodule inverse limit
  `tateZeroLimitSub A` and legs the coherent-family evaluations
  `tateZeroLimitSubEval`.  (This is the untwisted analogue of
  `tateZeroLimitConeIsLimit`, whose cone lives over the `ᵒᵈ` diagram
  `tateProfiniteDiagram A 0` through the per-layer twist
  `profiniteLayerTateZeroIso`.)
* `tateLESQuotZeroTermIso` — the term isomorphism
  `limit ((…).ι ⋙ layerTateZeroDiagram B) ≅ B^G/N_G B`, obtained by cofinality of
  `J` (`unNormImageSurjProperty_ι_initial`, `Functor.Initial.limitIso`) followed by
  the concrete limit iso above and the `k`-linear universal-norm identification
  `tateZeroLinearQuotEquiv`.
* `tateLESQuotZeroTermIso_naturality` — under these term isos the limit maps
  `limMap (whiskerLeft ι (layerTateZeroCoeffNatTrans X Y f))` become the concrete
  universal-norm quotient maps `Submodule.mapQ (coeffInvariantsMapG f)`.

`class-formations-6-2-2-2-2-2-2` assembles these into
`tateLESQuotZeroLimitIso` in `TateLESStatement.lean` via `ShortComplex.isoMk`.

-- blueprint.tex cf:tate-les-lc (i) (degree-0 J-limit ≅ universal-norm quotient complex)
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A) ≅ A^G / N_G A`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## The direct limit cone for `layerTateZeroDiagram` -/

section FullLimit

variable (A : Rep k G)

/-- **The direct limit cone for the covariant diagram `layerTateZeroDiagram A`**
over `OpenNormalSubgroup G`, with vertex `tateZeroLimitSub A` and legs the
coherent-family evaluations `tateZeroLimitSubEval A (toDual U)`.  Untwisted
analogue of `tateZeroLimitCone` (which lives over the `ᵒᵈ` diagram
`tateProfiniteDiagram A 0`).

`@[implicit_reducible]`: a transparent wrapper — a `Cone` literal whose point is
`ModuleCat.of k ↥(tateZeroLimitSub A)` and whose legs are `ModuleCat.ofHom` of the named
evaluations (the naturality field is a proof). -/
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A) = varprojlim_U (A^G/N_{G/U}A^U)`)
@[implicit_reducible]
noncomputable def layerTateZeroLimitCone : Cone (layerTateZeroDiagram A) where
  pt := ModuleCat.of k ↥(tateZeroLimitSub A)
  π :=
    { app := fun U => ModuleCat.ofHom (tateZeroLimitSubEval A (OrderDual.toDual U))
      naturality := fun V U f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have hcoh := (mem_AddInvLim.mp x.2)
          (OrderDual.toDual_le_toDual.mpr (leOfHom f))
        rw [LinearMap.toAddMonoidHom_coe] at hcoh
        simp only [Functor.const_obj_obj, Functor.const_obj_map, layerTateZeroDiagram,
          ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
          Category.id_comp]
        exact hcoh.symm }

/-- The direct limit cone `layerTateZeroLimitCone` is a limit cone. -/
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A) = varprojlim_U (A^G/N_{G/U}A^U)`)
noncomputable def layerTateZeroLimitConeIsLimit : IsLimit (layerTateZeroLimitCone A) where
  lift s := ModuleCat.ofHom
    { toFun := fun x => ⟨fun W => (s.π.app (OrderDual.ofDual W)).hom x, by
        -- BUMP: A.1 — `rw [mem_tateZeroLimitSub]` fails on the element typed at the
        -- `(layerTateZeroDiagram A).obj _` carrier; apply the (rfl) iff as a term (translation 1).
        refine (mem_tateZeroLimitSub (A := A)).mpr ?_
        intro i j hij
        have hw := congrArg (fun m => ModuleCat.Hom.hom m x)
          (s.w (homOfLE (OrderDual.ofDual_le_ofDual.mpr hij)))
        rw [LinearMap.toAddMonoidHom_coe]
        simp only [layerTateZeroDiagram, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
          LinearMap.coe_comp, Function.comp_apply] at hw
        exact hw⟩
      map_add' := fun x y => by
        apply Subtype.ext; funext W
        exact map_add (s.π.app (OrderDual.ofDual W)).hom x y
      map_smul' := fun r x => by
        apply Subtype.ext; funext W
        exact (s.π.app (OrderDual.ofDual W)).hom.map_smul r x }
  fac s U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  uniq s m hm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext W
    have h1 := congrArg (fun mm => ModuleCat.Hom.hom mm x)
      (hm (OrderDual.ofDual W))
    exact h1

/-- The concrete limit iso `limit (layerTateZeroDiagram A) ≅ tateZeroLimitSub A`. -/
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,A) = varprojlim_U (A^G/N_{G/U}A^U)`)
-- `@[implicit_reducible]`: a transparent wrapper — `limit.isoLimitCone` of the named limit cone.
@[implicit_reducible]
noncomputable def layerTateZeroFullLimitIso :
    limit (layerTateZeroDiagram A) ≅ ModuleCat.of k ↥(tateZeroLimitSub A) :=
  limit.isoLimitCone ⟨layerTateZeroLimitCone A, layerTateZeroLimitConeIsLimit A⟩

omit [TotallyDisconnectedSpace G] in
theorem layerTateZeroFullLimitIso_inv_π (U : OpenNormalSubgroup G)
    (z : ↥(tateZeroLimitSub A)) :
    (limit.π (layerTateZeroDiagram A) U).hom
        ((layerTateZeroFullLimitIso A).inv.hom z)
      = z.1 (OrderDual.toDual U) := by
  have h := congrArg (fun m => ModuleCat.Hom.hom m z)
    (limit.isoLimitCone_inv_π ⟨layerTateZeroLimitCone A, layerTateZeroLimitConeIsLimit A⟩ U)
  simp only [ModuleCat.hom_comp, layerTateZeroLimitCone] at h
  exact h

omit [TotallyDisconnectedSpace G] in
theorem layerTateZeroFullLimitIso_hom_π (U : OpenNormalSubgroup G)
    (w : ↥(limit (layerTateZeroDiagram A))) :
    ((layerTateZeroFullLimitIso A).hom.hom w).1 (OrderDual.toDual U)
      = (limit.π (layerTateZeroDiagram A) U).hom w := by
  have h := congrArg (fun m => ModuleCat.Hom.hom m w)
    (limit.isoLimitCone_hom_π ⟨layerTateZeroLimitCone A, layerTateZeroLimitConeIsLimit A⟩ U)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, layerTateZeroLimitCone] at h
  exact h

end FullLimit

/-! ## The term isomorphism `limit (ι ⋙ layerTateZeroDiagram B) ≅ B^G/N_G B` -/

section TermIso

variable (A A'' : Rep k G) (j : A ⟶ A'') (h : UNSurjHyp A A'' j)

/-- **The degree-`0` term isomorphism.**  For level-compact `B`, the `J`-restricted
`layerTateZero`-model limit `limit ((…).ι ⋙ layerTateZeroDiagram B)` is the
concrete universal-norm quotient `B^G/N_G B`.  Cofinality of `J`
(`Functor.Initial.limitIso`) followed by the concrete limit iso
`layerTateZeroFullLimitIso` and the `k`-linear identification
`tateZeroLinearQuotEquiv`. -/
-- blueprint.tex cf:universal-norms-lc (`Θ⁰(G,B) ≅ B^G / N_G B`, restricted to J)
-- `@[implicit_reducible]`: a transparent wrapper — an iso composite of named isos
-- (`Functor.Initial.limitIso`, `layerTateZeroFullLimitIso`, `tateZeroLinearQuotEquiv`).
@[implicit_reducible]
noncomputable def tateLESQuotZeroTermIso (B : Rep k G) (hB : IsLevelCompact B) :
    limit ((unNormImageSurjProperty A A'' j).ι ⋙ layerTateZeroDiagram B)
      ≅ ModuleCat.of k
          ((invariants B.ρ) ⧸ (universalNorms B).comap (invariants B.ρ).subtype) :=
  haveI := unNormImageSurjProperty_ι_initial A A'' j h
  (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι (layerTateZeroDiagram B)).trans
    ((layerTateZeroFullLimitIso B).trans (tateZeroLinearQuotEquiv B hB).toModuleIso)

omit [TotallyDisconnectedSpace G] in
/-- Leg law for the term iso, inverse direction: `T_B.inv` on a class `[c]` reads
off `[c]` on every `J`-layer projection. -/
theorem tateLESQuotZeroTermIso_inv_π (B : Rep k G) (hB : IsLevelCompact B)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory) (c : invariants B.ρ) :
    (limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ layerTateZeroDiagram B) V).hom
        ((tateLESQuotZeroTermIso A A'' j h B hB).inv.hom (Submodule.Quotient.mk c))
      = Submodule.Quotient.mk c := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  -- `(Initial.limitIso).inv = limit.pre`, so its composite with the `J`-projection
  -- is the full projection at `V.obj`.
  have hpre : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        (layerTateZeroDiagram B)).inv
        ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ layerTateZeroDiagram B) V
      = limit.π (layerTateZeroDiagram B) V.obj := by
    rw [Functor.Initial.limitIso, Iso.symm_inv, asIso_hom]
    exact limit.pre_π (layerTateZeroDiagram B) (unNormImageSurjProperty A A'' j).ι V
  -- `T_B.symm` on `[c]` is the diagonal family of `c`
  have hz : (tateZeroLinearQuotEquiv B hB).symm (Submodule.Quotient.mk c)
      = tateZeroDiagLinear B c := by
    rw [LinearEquiv.symm_apply_eq, tateZeroLinearQuotEquiv_diag]
  -- reduce `T_B.inv` to the three-step composite acting on `[c]`
  have hTinv : (tateLESQuotZeroTermIso A A'' j h B hB).inv.hom (Submodule.Quotient.mk c)
      = (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            (layerTateZeroDiagram B)).inv.hom
          ((layerTateZeroFullLimitIso B).inv.hom (tateZeroDiagLinear B c)) := by
    simp only [tateLESQuotZeroTermIso, Iso.trans_inv, ModuleCat.hom_comp, LinearMap.comp_apply,
      LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_coe, hz]
  rw [hTinv]
  have e1 := congrArg (fun m => ModuleCat.Hom.hom m
      ((layerTateZeroFullLimitIso B).inv.hom (tateZeroDiagLinear B c))) hpre
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1
  exact (e1.trans (layerTateZeroFullLimitIso_inv_π B V.obj (tateZeroDiagLinear B c))).trans
    (tateZeroDiagLinear_val_apply B c _)

omit [TotallyDisconnectedSpace G] in
/-- Leg law for the cofinality iso, hom direction: the full projection at `V.obj`
factors the `J`-projection through `(Initial.limitIso).hom`. -/
theorem initialLimitIso_hom_π [(unNormImageSurjProperty A A'' j).ι.Initial] (B : Rep k G)
    (V : (unNormImageSurjProperty A A'' j).FullSubcategory)
    (w : ↥(limit ((unNormImageSurjProperty A A'' j).ι ⋙ layerTateZeroDiagram B))) :
    (limit.π (layerTateZeroDiagram B) V.obj).hom
        ((Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
            (layerTateZeroDiagram B)).hom.hom w)
      = (limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ layerTateZeroDiagram B) V).hom w := by
  have hpre : (Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        (layerTateZeroDiagram B)).inv
        ≫ limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ layerTateZeroDiagram B) V
      = limit.π (layerTateZeroDiagram B) V.obj := by
    rw [Functor.Initial.limitIso, Iso.symm_inv, asIso_hom]
    exact limit.pre_π (layerTateZeroDiagram B) (unNormImageSurjProperty A A'' j).ι V
  have hpreElt := congrArg (fun m => ModuleCat.Hom.hom m
    ((Functor.Initial.limitIso (unNormImageSurjProperty A A'' j).ι
        (layerTateZeroDiagram B)).hom.hom w)) hpre
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hpreElt
  rw [ModuleCat.inv_hom_apply] at hpreElt
  exact hpreElt.symm

omit [TotallyDisconnectedSpace G] in
/-- **The map-matching square.**  Under the term isomorphisms, the `J`-limit map
`limMap (whiskerLeft ι (layerTateZeroCoeffNatTrans X Y f))` becomes the concrete
universal-norm quotient map `Submodule.mapQ (coeffInvariantsMapG f)` on `X^G/N_G X
→ Y^G/N_G Y`. -/
-- blueprint.tex cf:universal-norms-lc (degree-`0` coefficient naturality, J-limit level)
theorem tateLESQuotZeroTermIso_naturality (X Y : Rep k G) (f : X ⟶ Y)
    (hX : IsLevelCompact X) (hY : IsLevelCompact Y) :
    (tateLESQuotZeroTermIso A A'' j h X hX).inv
        ≫ limMap (Functor.whiskerLeft (unNormImageSurjProperty A A'' j).ι
            (layerTateZeroCoeffNatTrans X Y f))
        ≫ (tateLESQuotZeroTermIso A A'' j h Y hY).hom
      = ModuleCat.ofHom (Submodule.mapQ
          ((universalNorms X).comap (invariants X.ρ).subtype)
          ((universalNorms Y).comap (invariants Y.ρ).subtype)
          (coeffInvariantsMapG X Y f)
          (coeffInvariantsMapG_universalNorms_comap_le X Y f)) := by
  have := unNormImageSurjProperty_ι_initial A A'' j h
  refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  set L := Functor.whiskerLeft (unNormImageSurjProperty A A'' j).ι
    (layerTateZeroCoeffNatTrans X Y f) with hL
  -- break the LHS composite into nested applications
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Submodule.mapQ_apply]
  -- `u1 := T_X.inv [c]`, `u2 := limMap L u1`
  set u1 := (tateLESQuotZeroTermIso A A'' j h X hX).inv.hom (Submodule.Quotient.mk c) with hu1
  set u2 := (limMap L).hom u1 with hu2
  -- per-layer value of `u2` over `J`
  have hu2π : ∀ V : (unNormImageSurjProperty A A'' j).FullSubcategory,
      (limit.π ((unNormImageSurjProperty A A'' j).ι ⋙ layerTateZeroDiagram Y) V).hom u2
        = Submodule.Quotient.mk (coeffInvariantsMapG X Y f c) := by
    intro V
    have hlim := congrArg (fun m => ModuleCat.Hom.hom m u1) (limMap_π L V)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hlim
    rw [hu2, hlim, hu1, tateLESQuotZeroTermIso_inv_π A A'' j h X hX V c]
    simp only [hL, Functor.whiskerLeft_app]
    rfl
  -- `u2` agrees leg-by-leg over `J` with `T_Y.inv [f c]`; by joint monicity of the
  -- `J`-limit projections they are equal, so `T_Y.hom u2 = [f c]`.
  have key : u2 = (tateLESQuotZeroTermIso A A'' j h Y hY).inv.hom
      (Submodule.Quotient.mk (coeffInvariantsMapG X Y f c)) := by
    apply Limits.Concrete.limit_ext
      ((unNormImageSurjProperty A A'' j).ι ⋙ layerTateZeroDiagram Y)
    intro V
    have e1 := hu2π V
    have e2 := tateLESQuotZeroTermIso_inv_π A A'' j h Y hY V (coeffInvariantsMapG X Y f c)
    -- both projections equal `[f c]`
    exact e1.trans e2.symm
  change (tateLESQuotZeroTermIso A A'' j h Y hY).hom.hom u2
      = Submodule.Quotient.mk (coeffInvariantsMapG X Y f c)
  rw [key]
  exact ModuleCat.hom_inv_apply (tateLESQuotZeroTermIso A A'' j h Y hY) _

end TermIso

end ClassFieldTheory
