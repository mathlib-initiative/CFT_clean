/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardComplexRelabelIso

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionInstancesRestricted

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionComparison

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeGroupIsoRelabel

public import CFT.RepresentationTheory.Homological.TateCohomology.TateCorRestrictedRelabel

public import CFT.RepresentationTheory.Homological.TateCohomology.TateCorHomComplexRelabel


/-!
# Foundations: naturality of the Tate corestriction under group relabeling

This file records the functoriality of the finite Tate corestriction
`TateCohomology.tateCor` with respect to the compatible-pair group-relabeling
isomorphism `TateCohomology.tateCohomologyIsoOfCompatiblePair`.

Setting: finite groups `G₁`, `G₂`, a group isomorphism `e : G₁ ≃* G₂`, a subgroup
`H₂ : Subgroup G₂` with pullback `H₁ := H₂.comap e.toMonoidHom`.  The isomorphism
`e` restricts to a group isomorphism `e' : ↥H₁ ≃* ↥H₂` (`compatiblePairSubEquiv`),
since `e` carries `H₁` bijectively onto `H₂`.  Given a compatible coefficient
isomorphism `φ : Rep.res e.toMonoidHom B ≅ A` (`A : Rep k G₁`, `B : Rep k G₂`), the
*restricted* coefficient isomorphism
`φ' : Rep.res e'.toMonoidHom (Rep.res H₂.subtype B) ≅ Rep.res H₁.subtype A`
(`compatiblePairSubCoeffIso`) is the honest restriction of `φ` — the same
underlying `k`-linear map, whose `H₁`-equivariance is `φ`'s `G₁`-equivariance
restricted to `H₁ = H₂.comap e`.

The main statement (`tateCor_comp_tateCohomologyIsoOfCompatiblePair`) is that the
corestriction square commutes for every `i : ℤ`:

  (tateCohomologyIsoOfCompatiblePair e' φ' i).hom ≫ tateCor A H₁ i
    = tateCor B H₂ i ≫ (tateCohomologyIsoOfCompatiblePair e φ i).hom.

Faithfulness note on the direction: `tateCor A H₁ i : Ĥⁱ(H₁, A) ⟶ Ĥⁱ(G₁, A)`
lands in the *ambient* `G₁`-cohomology, while
`(tateCohomologyIsoOfCompatiblePair e φ i).hom : Ĥⁱ(G₂, B) ⟶ Ĥⁱ(G₁, A)` goes from
the `G₂`-side to the `G₁`-side.  So the well-typed commuting square is the one
above (subgroup relabeling on the left edge `e'`, ambient relabeling on the right
edge `e`); this is the same content as, but the type-correct form of, the square
displayed in the task description.
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]
  [Finite G₁] [Finite G₂]

/-- **Restriction of a compatible coefficient isomorphism to the subgroups.**  For
`e : G₁ ≃* G₂`, `A : Rep k G₁`, `B : Rep k G₂`, `H₂ : Subgroup G₂` with pullback
`H₁ := H₂.comap e.toMonoidHom`, and a compatible coefficient isomorphism
`φ : Rep.res e.toMonoidHom B ≅ A`, the honest restriction of `φ` to the subgroups
`e' : H₁ ≃* H₂`:
`Rep.res e'.toMonoidHom (Rep.res H₂.subtype B) ≅ Rep.res H₁.subtype A`.

Its underlying `k`-linear maps are exactly those of `φ` (both directions); the
`H₁`-equivariance is `φ`'s `G₁`-equivariance evaluated at elements `↑g` of
`H₁ = H₂.comap e` (recall `(res e' (res H₂ B)).ρ g = B.ρ (e ↑g) = (res e B).ρ ↑g`
and `(res H₁ A).ρ g = A.ρ ↑g`, definitionally). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — φ restricted to the subgroups
noncomputable def compatiblePairSubCoeffIso (e : G₁ ≃* G₂) {A : Rep k G₁}
    {B : Rep k G₂} (φ : Rep.res e.toMonoidHom B ≅ A) (H₂ : Subgroup G₂) :
    Rep.res (compatiblePairSubEquiv e H₂).toMonoidHom (Rep.res H₂.subtype B)
      ≅ Rep.res (H₂.comap e.toMonoidHom).subtype A where
  hom := Rep.homEquiv.symm
    { φ.hom.hom.toLinearMap with
      isIntertwining' := fun g => φ.hom.hom.isIntertwining' (↑g) }
  inv := Rep.homEquiv.symm
    { φ.inv.hom.toLinearMap with
      isIntertwining' := fun g => φ.inv.hom.isIntertwining' (↑g) }
  hom_inv_id := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
    rw [Rep.hom_comp_toLinearMap]
    rw [Rep.homEquiv_symm_apply, Rep.homEquiv_symm_apply, Rep.hom_ofHom, Rep.hom_ofHom]
    have h := congrArg
      (fun t : Rep.res e.toMonoidHom B ⟶ Rep.res e.toMonoidHom B => t.hom.toLinearMap)
      φ.hom_inv_id
    rw [Rep.hom_comp_toLinearMap] at h
    exact h
  inv_hom_id := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
    rw [Rep.hom_comp_toLinearMap]
    rw [Rep.homEquiv_symm_apply, Rep.homEquiv_symm_apply, Rep.hom_ofHom, Rep.hom_ofHom]
    have h := congrArg (fun t : A ⟶ A => t.hom.toLinearMap) φ.inv_hom_id
    rw [Rep.hom_comp_toLinearMap] at h
    exact h

omit [Finite G₁] [Finite G₂] in
@[simp] lemma compatiblePairSubCoeffIso_hom_toLinearMap (e : G₁ ≃* G₂) {A : Rep k G₁}
    {B : Rep k G₂} (φ : Rep.res e.toMonoidHom B ≅ A) (H₂ : Subgroup G₂) :
    (compatiblePairSubCoeffIso e φ H₂).hom.hom.toLinearMap = φ.hom.hom.toLinearMap := rfl

/-! ### Chain-level naturality of `restrictedCor` under group relabeling

The genuinely new chain-level content behind
`tateCor_comp_tateCohomologyIsoOfCompatiblePair`: the coset-sum trace
`restrictedCor` (`= tateComplex.map (coindResTrace)`, `= N_{G/H}`) commutes with
the group-relabeling Tate chain isomorphism `relabelTate` /
`tateComplexIsoOfCompatiblePair`.  Concretely, reindexing the coset sum along
`e : G₁ ≃* G₂` sends the `H₂\G₂`-coset sum to the `H₁\G₁`-coset sum, where
`H₁ := H₂.comap e.toMonoidHom` and the coset bijection `⟦x₁⟧ ↦ ⟦e x₁⟧` matches
the fixed transversals up to `H`-invariance twists (the same coset-permutation /
`H`-invariance argument that powers `coindResTrace`'s equivariance). -/

section Relabel

variable (e : G₁ ≃* G₂) {A : Rep k G₁} {B : Rep k G₂}
  (φ : Rep.res e.toMonoidHom B ≅ A) (H₂ : Subgroup G₂)

/-- **The coind-level relabeling coefficient equivalence.**  For `e : G₁ ≃* G₂`,
`H₂ : Subgroup G₂`, `H₁ := H₂.comap e.toMonoidHom` and a compatible coefficient
iso `φ : Rep.res e.toMonoidHom B ≅ A`, the equivalence of `G₁`-representations
`Rep.res e (Coind^{↥H₂}_{G₂} (Res_{H₂} B)) ≅ Coind^{↥H₁}_{G₁} (Res_{H₁} A)` given
by reindexing the domain `G₂ → B` along `e` and applying `φ` pointwise:
`f ↦ (g₁ ↦ φ (f (e g₁)))`.  Well-defined because `e` carries `H₁` into `H₂`, so
the `H₂`-equivariance of `f` transports to `H₁`-equivariance across `φ`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — coind-level relabel iso
noncomputable def coindRelabelEquiv :
    (Rep.res e.toMonoidHom (Rep.coind H₂.subtype (Rep.res H₂.subtype B))).ρ.Equiv
      (Rep.coind (H₂.comap e.toMonoidHom).subtype
        (Rep.res (H₂.comap e.toMonoidHom).subtype A)).ρ :=
  Representation.Equiv.mk
    { toFun := fun x => ⟨fun g₁ => φ.hom.hom (x.1 (e g₁)), by
        intro s g₁
        have hmem : (e (s : G₁)) ∈ H₂ := Subgroup.mem_comap.mp s.2
        have hx := (Representation.mem_coindV H₂.subtype (Rep.res H₂.subtype B).ρ x.1).1 x.2
          ⟨e (s : G₁), hmem⟩ (e g₁)
        have hφ := Rep.hom_comm_apply φ.hom (s : G₁) (x.1 (e g₁))
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype,
          MulEquiv.coe_toMonoidHom] at hx hφ ⊢
        rw [map_mul, hx]
        exact hφ⟩
      invFun := fun y => ⟨fun g₂ => φ.inv.hom (y.1 (e.symm g₂)), by
        intro t g₂
        have hmem : (e.symm (t : G₂)) ∈ H₂.comap e.toMonoidHom := by
          rw [Subgroup.mem_comap]; simp
        have hy := (Representation.mem_coindV (H₂.comap e.toMonoidHom).subtype
          (Rep.res (H₂.comap e.toMonoidHom).subtype A).ρ y.1).1 y.2
          ⟨e.symm (t : G₂), hmem⟩ (e.symm g₂)
        have hφ := Rep.hom_comm_apply φ.inv (e.symm (t : G₂)) (y.1 (e.symm g₂))
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype,
          MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at hy hφ ⊢
        rw [map_mul, hy]
        exact hφ⟩
      map_add' := fun x y => by
        refine Subtype.ext (funext fun g₁ => ?_)
        exact map_add φ.hom.hom (x.1 (e g₁)) (y.1 (e g₁))
      map_smul' := fun c x => by
        refine Subtype.ext (funext fun g₁ => ?_)
        exact map_smul φ.hom.hom c (x.1 (e g₁))
      left_inv := fun x => by
        refine Subtype.ext (funext fun g₂ => ?_)
        simp only [MulEquiv.apply_symm_apply]
        exact Rep.inv_hom_apply (e := φ) (x := x.1 g₂)
      right_inv := fun y => by
        refine Subtype.ext (funext fun g₁ => ?_)
        simp only [MulEquiv.symm_apply_apply]
        exact Rep.hom_inv_apply (e := φ) (x := y.1 g₁) }
    (by
      intro g₁
      refine LinearMap.ext fun x => Subtype.ext (funext fun g₁' => ?_)
      change φ.hom.hom (x.1 (e g₁' * e g₁)) = φ.hom.hom (x.1 (e (g₁' * g₁)))
      rw [map_mul])

/-- **The coind-level relabeling coefficient isomorphism**, packaged as an iso in
`Rep k G₁`.  Its `.hom` is `f ↦ (g₁ ↦ φ (f (e g₁)))`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
noncomputable def coindRelabelIso :
    Rep.res e.toMonoidHom (Rep.coind H₂.subtype (Rep.res H₂.subtype B))
      ≅ Rep.coind (H₂.comap e.toMonoidHom).subtype
          (Rep.res (H₂.comap e.toMonoidHom).subtype A) :=
  Rep.mkIso (coindRelabelEquiv e φ H₂)

-- Transparent wrapper (`PORT_STANDARD.md` §5): an iso relabel, `Rep.mkIso` of the named
-- equivalence `coindRelabelEquiv e φ H₂`; see
-- `dashboard/definitions/TateCohomology.coindRelabelIso.json`.
attribute [implicit_reducible] coindRelabelIso

omit [Finite G₁] [Finite G₂] in
@[simp] lemma coindRelabelIso_hom_apply
    (x : (Rep.coind H₂.subtype (Rep.res H₂.subtype B)).V) (g₁ : G₁) :
    ((coindRelabelIso e φ H₂).hom.hom x).1 g₁ = φ.hom.hom (x.1 (e g₁)) := rfl

/-- **The genuinely new content: the coset-sum trace commutes with relabeling.**
The forward relabeling coefficient map `coindRelabelIso` intertwines the finite
Tate coset-sum trace `coindResTrace A H₁` on the `G₁`-side with
`coindResTrace B H₂` (relabeled along `e`) followed by `φ`, as morphisms of
`G₁`-representations.  This is the coset-bijection / `H`-invariance argument:
reindexing the right-coset sum over `H₂\G₂` along `e` yields the right-coset sum
over `H₁\G₁`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — trace commutes with relabeling
lemma coindResTrace_comp_coindRelabelIso [Finite ↥H₂]
    [Finite ↥(H₂.comap e.toMonoidHom)] :
    (coindRelabelIso e φ H₂).hom ≫ coindResTrace A (H₂.comap e.toMonoidHom)
      = (Rep.resFunctor e.toMonoidHom).map (coindResTrace B H₂) ≫ φ.hom := by
  classical
  set H₁ := H₂.comap e.toMonoidHom with hH₁
  let : Fintype (Quotient (QuotientGroup.rightRel H₁)) := Fintype.ofFinite _
  let : Fintype (Quotient (QuotientGroup.rightRel H₂)) := Fintype.ofFinite _
  -- Underlying coset-sum value of `coindResTrace` on a coinduced element.
  have htraceA : ∀ w : (Rep.coind H₁.subtype (Rep.res H₁.subtype A)).V,
      (coindResTrace A H₁).hom.toLinearMap w
        = ∑ q : Quotient (QuotientGroup.rightRel H₁), A.ρ (q.out)⁻¹ (w.1 q.out) := by
    intro w
    change (∑ q : Quotient (QuotientGroup.rightRel H₁),
        A.ρ (q.out)⁻¹ ∘ₗ LinearMap.proj (R := k) q.out ∘ₗ
          (((Rep.res H₁.subtype A).ρ).coindV H₁.subtype).subtype) w = _
    rw [LinearMap.sum_apply]; rfl
  have htraceB : ∀ w : (Rep.coind H₂.subtype (Rep.res H₂.subtype B)).V,
      (coindResTrace B H₂).hom.toLinearMap w
        = ∑ p : Quotient (QuotientGroup.rightRel H₂), B.ρ (p.out)⁻¹ (w.1 p.out) := by
    intro w
    change (∑ p : Quotient (QuotientGroup.rightRel H₂),
        B.ρ (p.out)⁻¹ ∘ₗ LinearMap.proj (R := k) p.out ∘ₗ
          (((Rep.res H₂.subtype B).ρ).coindV H₂.subtype).subtype) w = _
    rw [LinearMap.sum_apply]; rfl
  -- The right-coset bijection `H₁\G₁ ≃ H₂\G₂`, `⟦x₁⟧ ↦ ⟦e x₁⟧`.
  let δ : Quotient (QuotientGroup.rightRel H₁) ≃ Quotient (QuotientGroup.rightRel H₂) :=
    { toFun := fun q => Quotient.liftOn q (fun x => Quotient.mk _ (e x)) (by
        intro a b hab
        refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
        have hh := QuotientGroup.rightRel_apply.mp hab
        have : e (b * a⁻¹) ∈ H₂ := Subgroup.mem_comap.mp hh
        simpa [map_mul, map_inv] using this)
      invFun := fun q => Quotient.liftOn q (fun x => Quotient.mk _ (e.symm x)) (by
        intro a b hab
        refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
        have hh := QuotientGroup.rightRel_apply.mp hab
        rw [hH₁, Subgroup.mem_comap]
        simpa [map_mul, map_inv, MulEquiv.apply_symm_apply] using hh)
      left_inv := by
        rintro q; induction q using Quotient.inductionOn with | _ a => simp
      right_inv := by
        rintro q; induction q using Quotient.inductionOn with | _ a => simp }
  have hδ : ∀ q : Quotient (QuotientGroup.rightRel H₁),
      δ q = Quotient.mk _ (e q.out) := by
    intro q
    conv_lhs => rw [← q.out_eq]
    rfl
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
  rw [Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap]
  simp only [LinearMap.coe_comp, Function.comp_apply]
  -- LHS: coset sum over `H₁\G₁`; RHS: `φ` of the `H₂\G₂` coset sum.
  rw [htraceA, htraceB, map_sum]
  simp only [Representation.IntertwiningMap.toLinearMap_apply]
  -- Reindex the RHS sum along `δ`.
  rw [← Equiv.sum_comp δ
    (fun p : Quotient (QuotientGroup.rightRel H₂) =>
      φ.hom.hom (B.ρ (p.out)⁻¹ (x.1 p.out)))]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  -- Relate `(δ q).out` to the chosen representative `e q.out` up to `H₂`.
  have hmk : Quotient.mk (QuotientGroup.rightRel H₂) ((δ q).out)
      = Quotient.mk _ (e q.out) := by rw [(δ q).out_eq, hδ]
  have hrel : ((e q.out) * ((δ q).out)⁻¹) ∈ H₂ :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact hmk)
  set hh : H₂ := ⟨(e q.out) * ((δ q).out)⁻¹, hrel⟩ with hhh
  have hfac : (hh : G₂)⁻¹ * (e q.out) = (δ q).out := by
    simp only [hhh]; group
  -- Move the `H₂`-twist across `x` using its `H₂`-equivariance.
  have hxeq : x.1 ((δ q).out) = B.ρ ((hh : G₂)⁻¹) (x.1 (e q.out)) := by
    have := (Representation.mem_coindV H₂.subtype (Rep.res H₂.subtype B).ρ x.1).1 x.2
      (hh⁻¹) (e q.out)
    rw [← hfac]
    simpa [Rep.coe_res_obj_ρ'] using this
  -- The φ-intertwining moves `B.ρ (e ·)` to `A.ρ ·`.
  have hφ := Rep.hom_comm_apply φ.hom ((q.out)⁻¹) (x.1 (e q.out))
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hφ
  rw [hxeq, ← Module.End.mul_apply, ← map_mul]
  have hcoe : ((δ q).out)⁻¹ * (hh : G₂)⁻¹ = (e q.out)⁻¹ := by
    have : (hh : G₂) * (δ q).out = e q.out := by
      simp only [hhh]; group
    rw [← this]; group
  rw [hcoe, ← map_inv e, hφ]
  rfl

omit [Finite G₁] [Finite G₂] in
/-- **The res-analog of `coindResTrace_comp_coindRelabelIso`: the adjunction unit
commutes with relabeling.**  The unit `η_B : B ⟶ Coind^{↥H₂}_{G₂}(Res_{H₂} B)` of
the `Res ⊣ Coind` adjunction, relabeled along `e`, intertwines through the
coind-level relabel coefficient iso `coindRelabelIso e φ H₂` with the unit
`η_A : A ⟶ Coind^{↥H₁}_{G₁}(Res_{H₁} A)` precomposed with `φ`.  Concretely, on
`x : (Res_e B).V` and `g₁ : G₁` both sides evaluate to `A.ρ g₁ (φ x)` on the LHS
and `φ (B.ρ (e g₁) x)` on the RHS, which agree by the `φ`-intertwining
(`(Res_e B).ρ g₁ = B.ρ (e g₁)`).  This is the naturality of the `resCoindAdjunction`
unit under the group relabel, at the (chain-underlying) module level. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — unit commutes with relabeling
lemma unit_comp_coindRelabelIso :
    φ.hom ≫ (Rep.resCoindAdjunction k (H₂.comap e.toMonoidHom).subtype).unit.app A
      = (Rep.resFunctor e.toMonoidHom).map
            ((Rep.resCoindAdjunction k H₂.subtype).unit.app B)
          ≫ (coindRelabelIso e φ H₂).hom := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
  refine Subtype.ext (funext fun g₁ => ?_)
  simp only [Rep.hom_comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply,
    Rep.resCoindAdjunction, Adjunction.mkOfHomEquiv_unit_app]
  -- Goal reduces to `A.ρ g₁ (φ x) = φ (B.ρ (e g₁) x)`, the `φ`-intertwining.
  have hφ := Rep.hom_comm_apply φ.hom g₁ x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hφ
  exact hφ.symm

/-- **Chain-level naturality square for `restrictedRes` under group relabeling.**
The finite Tate restriction chain map `restrictedRes` (`= res^G_H`, the image
of the `Res ⊣ Coind` adjunction unit under `tateComplex`) commutes with the
group-relabeling Tate chain isomorphism `tateComplexIsoOfCompatiblePair`:

  `(tateComplexIsoOfCompatiblePair e φ).hom ≫ restrictedRes A (H₂.comap e)`
  `  = restrictedRes B H₂ ≫ (tateComplexIsoOfCompatiblePair e (coindRelabelIso e φ H₂)).hom`.

This is the restriction analog of
`restrictedCor_comp_tateComplexIsoOfCompatiblePair`; passing it through
`homologyMap` and splicing with the resolution-independence bridge closes
`tateRes_comp_tateCohomologyIsoOfCompatiblePair`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — chain square: res ∘ relabel
theorem restrictedRes_comp_tateComplexIsoOfCompatiblePair [Finite ↥H₂]
    [Finite ↥(H₂.comap e.toMonoidHom)] :
    (tateComplexIsoOfCompatiblePair e φ).hom
        ≫ restrictedRes A (H₂.comap e.toMonoidHom)
      = restrictedRes B H₂
          ≫ (tateComplexIsoOfCompatiblePair e (coindRelabelIso e φ H₂)).hom :=
  -- `restrictedRes X H = tateComplex.map η_X` definitionally, so this is exactly the
  -- coefficient-module naturality of `tateComplexIsoOfCompatiblePair` applied to the
  -- adjunction units `η_B, η_A`, whose compatibility square is `unit_comp_coindRelabelIso`.
  (tateComplexIsoOfCompatiblePair_naturality e φ (coindRelabelIso e φ H₂)
    ((Rep.resCoindAdjunction k H₂.subtype).unit.app B)
    ((Rep.resCoindAdjunction k (H₂.comap e.toMonoidHom).subtype).unit.app A)
    (unit_comp_coindRelabelIso e φ H₂).symm).symm

/-- **Chain-level naturality square for `restrictedCor` under group relabeling.**
The finite Tate corestriction chain map `restrictedCor` (`= N_{G/H}`) commutes
with the group-relabeling Tate chain isomorphism `tateComplexIsoOfCompatiblePair`
(built from `relabelTate`):

  `(tateComplexIsoOfCompatiblePair e (coindRelabelIso e φ H₂)).hom`
    `  ≫ restrictedCor A (H₂.comap e.toMonoidHom)`
  `  = restrictedCor B H₂ ≫ (tateComplexIsoOfCompatiblePair e φ).hom`.

This is the chain-level content of Prop. 1.20's group-naturality; passing it
through `homologyMap` and splicing with the resolution-independence bridge
closes `tateCor_comp_tateCohomologyIsoOfCompatiblePair`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — chain square: cor ∘ relabel
theorem restrictedCor_comp_tateComplexIsoOfCompatiblePair [Finite ↥H₂]
    [Finite ↥(H₂.comap e.toMonoidHom)] :
    (tateComplexIsoOfCompatiblePair e (coindRelabelIso e φ H₂)).hom
        ≫ restrictedCor A (H₂.comap e.toMonoidHom)
      = restrictedCor B H₂ ≫ (tateComplexIsoOfCompatiblePair e φ).hom := by
  -- Read both compatible-pair isos through their `tateComplex`-spelled API lemma (unfolding
  -- `tateComplexIsoOfCompatiblePair` itself exposes Mathlib's `(tateComplexFunctor k G).obj`,
  -- equal to `tateComplex` only by unfolding the functor), then splice the trace square.
  rw [tateComplexIsoOfCompatiblePair_hom, tateComplexIsoOfCompatiblePair_hom, restrictedCor,
    restrictedCor, Category.assoc, ← tateComplex_map_comp,
    coindResTrace_comp_coindRelabelIso e φ H₂, tateComplex_map_comp, ← Category.assoc,
    relabelTate_naturality e (coindResTrace B H₂), Category.assoc]

end Relabel

/-! ### Assembly of `restrictedHomComplexRelabelIso`

The named deliverable of task `profinite-cohom-18-5-2-1-2-2-1-2-1-1-1-1-2`: the
group-relabel chain iso between the two restricted-Hom cochain complexes, built
from the resolution-side relabel iso `completeStandardComplexRestrictedRelabelIso`
and the coefficient iso `φ' = compatiblePairSubCoeffIso e φ H₂`. -/

section HomComplexRelabel

variable [DecidableEq G₁] [DecidableEq G₂]
variable (e : G₁ ≃* G₂) {A : Rep k G₁} {B : Rep k G₂}
  (φ : Rep.res e.toMonoidHom B ≅ A) (H₂ : Subgroup G₂)

/-- **Degreewise coefficient relabel equivalence.**  For an `↥H₂`-representation
`Q`, the `k`-linear equivalence of Hom-spaces

  `(Res_{e'} Q ⟶ Res^{G₁}_{H₁} A) ≃ₗ[k] (Q ⟶ Res^{G₂}_{H₂} B)`

where `e' := compatiblePairSubEquiv e H₂` and `Res` denotes the subgroup
restrictions.  The forward map post-composes with the coefficient iso underlying
map `φ.inv` (`Res A → Res B` on underlying spaces); the inverse post-composes
with `φ.hom`.  Equivariance is the honest transport of `φ`'s `G₁`-equivariance
and `Q`/`g`'s `↥H`-equivariance across `e' t ↦ s`, `↑s = e ↑t`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
noncomputable def coeffRelabelHomEquiv (Q : Rep k ↥H₂) :
    ((Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).obj Q
        ⟶ Rep.res (H₂.comap e.toMonoidHom).subtype A)
      ≃ₗ[k] (Q ⟶ Rep.res H₂.subtype B) where
  toFun g := Rep.ofHom
    { toLinearMap := φ.inv.hom.toLinearMap ∘ₗ g.hom.toLinearMap
      isIntertwining' := fun s => by
        refine LinearMap.ext fun v => ?_
        set t := (compatiblePairSubEquiv e H₂).symm s with ht
        have hs : (compatiblePairSubEquiv e H₂) t = s :=
          (compatiblePairSubEquiv e H₂).apply_symm_apply s
        have hes : e (t : G₁) = (s : G₂) := by
          rw [← compatiblePairSubEquiv_coe_apply e H₂ t, hs]
        have hg := Rep.hom_comm_apply g t v
        have hφ := Rep.hom_comm_apply φ.inv (t : G₁) (g.hom v)
        simp only [MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, hs, hes,
          LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply] at hg hφ ⊢
        rw [hg, hφ] }
  invFun h := Rep.ofHom
    { toLinearMap := φ.hom.hom.toLinearMap ∘ₗ h.hom.toLinearMap
      isIntertwining' := fun t => by
        refine LinearMap.ext fun v => ?_
        have hes : e (t : G₁) = ((compatiblePairSubEquiv e H₂ t : ↥H₂) : G₂) :=
          (compatiblePairSubEquiv_coe_apply e H₂ t).symm
        have hh := Rep.hom_comm_apply h (compatiblePairSubEquiv e H₂ t) v
        have hφ := Rep.hom_comm_apply φ.hom (t : G₁) (h.hom v)
        simp only [MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype, hes,
          LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply] at hh hφ ⊢
        rw [hh, hφ] }
  map_add' g₁ g₂ := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
    change φ.inv.hom (g₁.hom v + g₂.hom v) = φ.inv.hom (g₁.hom v) + φ.inv.hom (g₂.hom v)
    rw [map_add]
  map_smul' r g := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
    change φ.inv.hom (r • g.hom v) = r • φ.inv.hom (g.hom v)
    rw [map_smul]
  left_inv g := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
    exact Rep.hom_inv_apply (e := φ) (x := g.hom v)
  right_inv h := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
    exact Rep.inv_hom_apply (e := φ) (x := h.hom v)

/-- **Coefficient relabel natural iso.**  The natural isomorphism of contravariant
Hom-functors on `(Rep k ↥H₂)ᵒᵖ`

  `(resFunctor e').op ⋙ Hom_{↥H₁}(-, Res A) ≅ Hom_{↥H₂}(-, Res B)`,

assembled degreewise from `coeffRelabelHomEquiv`.  Naturality in `Q` is the
interchange of pre-composition (`resFunctor e'`-transport of a map) with the
fixed post-composition by `φ.inv`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
noncomputable def coeffRelabelYonedaIso :
    (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).op ⋙
        (linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).obj
          (Rep.res (H₂.comap e.toMonoidHom).subtype A) ≅
      (linearYoneda k (Rep k ↥H₂)).obj (Rep.res H₂.subtype B) :=
  NatIso.ofComponents
    (fun Q => (coeffRelabelHomEquiv e φ H₂ Q.unop).toModuleIso)
    (fun {Q Q'} p => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro g
      refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
      rfl)

-- Transparent wrapper (`PORT_STANDARD.md` §5): `NatIso.ofComponents` of the named components
-- `(coeffRelabelHomEquiv e φ H₂ _).toModuleIso`; see
-- `dashboard/definitions/TateCohomology.coeffRelabelYonedaIso.json`.
attribute [implicit_reducible] coeffRelabelYonedaIso

/-- **`restrictedHomComplexRelabelIso`** — the named deliverable.  The
group-relabel chain isomorphism between the two restricted-Hom cochain complexes
over `ModuleCat k`:

  `Hom_{↥H₂}(Res^{G₂}_{H₂} X_•(G₂), Res B) ≅ Hom_{↥H₁}(Res^{G₁}_{H₁} X_•(G₁), Res A)`.

Route: apply `coeffRelabelYonedaIso` degreewise (`NatIso.mapHomologicalComplex`)
to `X_•(H₂).op`, identifying `(resFunctor e').op ⋙ Hom_{↥H₁}(-, Res A)` applied to
`X_•(H₂).op` with `Hom_{↥H₁}(-, Res A)` over `(Res_{e'} X_•(H₂)).op`; then transport
along the op of the resolution relabel iso
`completeStandardComplexRestrictedRelabelIso e H₂ : Res_{e'} X_•(H₂) ≅ X_•(H₁)`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
noncomputable def restrictedHomComplexRelabelIso :
    (((linearYoneda k (Rep k ↥H₂)).obj (Rep.res H₂.subtype B)).mapHomologicalComplex
        (ComplexShape.down ℤ).symm).obj
      ((completeStandardResolutionRestricted (k := k) H₂).complex.op)
    ≅
    (((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).obj
          (Rep.res (H₂.comap e.toMonoidHom).subtype A)).mapHomologicalComplex
        (ComplexShape.down ℤ).symm).obj
      ((completeStandardResolutionRestricted (k := k) (H₂.comap e.toMonoidHom)).complex.op) :=
  ((NatIso.mapHomologicalComplex (coeffRelabelYonedaIso e φ H₂)
      (ComplexShape.down ℤ).symm).app
      ((completeStandardResolutionRestricted (k := k) H₂).complex.op)).symm ≪≫
    (((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).obj
          (Rep.res (H₂.comap e.toMonoidHom).subtype A)).mapHomologicalComplex
        (ComplexShape.down ℤ).symm).mapIso
      ((HomologicalComplex.opFunctor _ _).mapIso
        (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).symm.op)

-- Transparent wrapper (`PORT_STANDARD.md` §5): the `≪≫` composite of two functor images of known
-- isos (`NatIso.mapHomologicalComplex (coeffRelabelYonedaIso e φ H₂)` and the op of the
-- resolution relabel iso); see
-- `dashboard/definitions/TateCohomology.restrictedHomComplexRelabelIso.json`.
attribute [implicit_reducible] restrictedHomComplexRelabelIso

/-- Degreewise action of `restrictedHomComplexRelabelIso` on a cochain.  At
degree `n`, the forward map sends `g : X_n(H₂) ⟶ Res B` to the composite
`X_n(H₁) → Res_{e'} X_n(H₂) → Res A`, i.e. `x ↦ φ' (g (relabel x))`, where the first
arrow is the inverse of the resolution relabel iso at degree `n` and the second
is the coefficient relabel `coeffRelabelHomEquiv.symm` (post-composition by the
underlying map of `φ`).  This is the unfolding the intertwining lemma rewrites
with. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20)
@[simp] lemma restrictedHomComplexRelabelIso_hom_f_apply (n : ℤ)
    (g : (completeStandardComplexRestricted (k := k) H₂).X n ⟶ Rep.res H₂.subtype B) :
    ((restrictedHomComplexRelabelIso e φ H₂).hom.f n).hom g
      = (completeStandardComplexRestrictedRelabelIso (k := k) e H₂).inv.f n
          ≫ (coeffRelabelHomEquiv e φ H₂
              ((completeStandardComplexRestricted (k := k) H₂).X n)).symm g :=
  rfl

omit [Finite G₁] [Finite G₂] [DecidableEq G₁] [DecidableEq G₂] in
/-- **Crux correspondence: `coindRelabelIso` corresponds to the subgroup relabel
`(e', φ')` under the `Res ⊣ Coind` Yoneda iso `resCoindYonedaIso`.**

For every `G₂`-representation `P` and every restricted cochain
`f : Res^{G₂}_{H₂} P ⟶ Res^{G₂}_{H₂} B`, transporting `f` across the `Res ⊣ Coind`
adjunction (`resCoindYonedaIso (Res H₂ B)`), relabelling the resulting
`Hom_{G₂}(P, coind (Res B))` element along `e` and post-composing with the coind
coefficient relabel `coindRelabelIso e φ H₂`, then transporting back across the
adjunction on the `G₁`-side (`resCoindYonedaIso (Res H₁ A)`), equals the direct
subgroup-level coefficient relabel `coeffRelabelHomEquiv e φ H₂` applied to `f`.

Both sides compute, on underlying `k`-linear maps, to `c ↦ φ (f c)`: the
adjunction round-trip evaluates the coinduced function at the group identity
(`P.ρ 1 = id`), and the group-relabel bookkeeping collapses because
`(compatiblePairSubEquiv e H₂ t : G₂) = e t` definitionally, identifying the two
domains `Res^{G₁}_{H₁} (Res_e P) = Res_{e'} (Res^{G₂}_{H₂} P)`.  This is the
coefficient half of the coind Tate/restricted-Hom relabel square consumed by
`tateComplexCoindHomIso_relabel_compat`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
theorem resCoindYonedaIso_coindRelabelIso_app (P : Rep k G₂)
    (f : (Rep.resFunctor H₂.subtype).obj P ⟶ Rep.res H₂.subtype B) :
    (((resCoindYonedaIso (Rep.res (H₂.comap e.toMonoidHom).subtype A)).inv.app
          (Opposite.op ((Rep.resFunctor e.toMonoidHom).obj P))).hom
        ((Rep.resFunctor e.toMonoidHom).map
              (((resCoindYonedaIso (Rep.res H₂.subtype B)).hom.app
                  (Opposite.op P)).hom f)
            ≫ (coindRelabelIso e φ H₂).hom))
      = (coeffRelabelHomEquiv e φ H₂ ((Rep.resFunctor H₂.subtype).obj P)).symm f := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun c => ?_))
  -- Both sides compute to `φ (f c)`: the LHS adjunction round-trip evaluates the
  -- coinduced function at `1 : G₁` (reading the input at `e 1`), and
  -- `coeffRelabelHomEquiv.symm` post-composes `φ`.  All category/`ModuleCat`/`Rep`
  -- wrappers are definitional, so the goal reduces to the underlying value.
  change φ.hom.hom (f.hom (P.ρ (e (1 : G₁)) c)) = φ.hom.hom (f.hom c)
  simp only [map_one, Module.End.one_apply]

attribute [local implicit_reducible] CategoryTheory.Linear.leftComp CategoryTheory.linearYoneda MulEquiv.toMonoidHom Subgroup.subtype in
omit [Finite G₁] [Finite G₂] [DecidableEq G₁] [DecidableEq G₂] in
/-- **Coefficient (Hom-side) square of the coind Tate/restricted-Hom relabel, degreewise.**
For any `G₂`-representation `P`, `G₁`-representation `Q`, resolution-relabel iso
`resΦ : Res_e P ≅ Q`, and restricted cochain `fe : P ⟶ coind_{H₂}(Res B)`: transporting
`fe` through `homRelabelEquiv` and the coind coefficient relabel `coindRelabelIso`, then
back across the `Res ⊣ Coind` Yoneda iso on the `G₁`-side, equals the subgroup-level
coefficient relabel `coeffRelabelHomEquiv` (precomposed with `Res_{H₁} resΦ.inv`) of the
`Res ⊣ Coind` transport of `fe`.  This is the degreewise coefficient half of
`tateComplexCoindHomIso_relabel_compat`; assembled from the `-2-1` crux
`resCoindYonedaIso_coindRelabelIso_app` and the naturality of the `Res ⊣ Coind` Yoneda
iso in the resolution object. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
theorem resCoindYonedaIso_coindRelabelIso_relabelComponent (P : Rep k G₂) (Q : Rep k G₁)
    (resΦ : (Rep.resFunctor e.toMonoidHom).obj P ≅ Q)
    (fe : P ⟶ Rep.coind H₂.subtype (Rep.res H₂.subtype B)) :
    ((resCoindYonedaIso (Rep.res (H₂.comap e.toMonoidHom).subtype A)).inv.app
          (Opposite.op Q)).hom
        ((homRelabelEquiv e resΦ (Rep.coind H₂.subtype (Rep.res H₂.subtype B)) fe)
          ≫ (coindRelabelIso e φ H₂).hom)
      = (Rep.resFunctor (H₂.comap e.toMonoidHom).subtype).map resΦ.inv
        ≫ (coeffRelabelHomEquiv e φ H₂ ((Rep.resFunctor H₂.subtype).obj P)).symm
            (((resCoindYonedaIso (Rep.res H₂.subtype B)).inv.app (Opposite.op P)).hom fe) := by
  -- Round-trip: `hom.app (inv.app fe) = fe`.
  have hround : ((resCoindYonedaIso (Rep.res H₂.subtype B)).hom.app (Opposite.op P)).hom
        (((resCoindYonedaIso (Rep.res H₂.subtype B)).inv.app (Opposite.op P)).hom fe) = fe := by
    have h := congrArg ModuleCat.Hom.hom
      ((resCoindYonedaIso (Rep.res H₂.subtype B)).inv_hom_id_app (Opposite.op P))
    have h2 := LinearMap.congr_fun h fe
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using h2
  -- The crux lemma at `P` and `f := inv.app fe`, simplified by the round-trip.
  have hcrux := resCoindYonedaIso_coindRelabelIso_app e φ H₂ P
    (((resCoindYonedaIso (Rep.res H₂.subtype B)).inv.app (Opposite.op P)).hom fe)
  rw [hround] at hcrux
  -- Naturality of `(resCoindYonedaIso RA).inv` at `resΦ.inv.op`, applied to
  -- `β := res_e fe ≫ coindRelabelIso.hom`.
  have nat := (resCoindYonedaIso (Rep.res (H₂.comap e.toMonoidHom).subtype A)).inv.naturality
    resΦ.inv.op
  have natβ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom nat)
    ((Rep.resFunctor e.toMonoidHom).map fe ≫ (coindRelabelIso e φ H₂).hom)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at natβ
  rw [homRelabelEquiv_apply, Category.assoc]
  rw [show resΦ.inv ≫ ((Rep.resFunctor e.toMonoidHom).map fe ≫ (coindRelabelIso e φ H₂).hom)
        = (((linearYoneda k (Rep k G₁)).obj
              (Rep.coind (H₂.comap e.toMonoidHom).subtype
                (Rep.res (H₂.comap e.toMonoidHom).subtype A))).map resΦ.inv.op).hom
            ((Rep.resFunctor e.toMonoidHom).map fe ≫ (coindRelabelIso e φ H₂).hom) from rfl]
  rw [natβ, hcrux]
  rfl

attribute [local instance] Fintype.ofFinite in
attribute [local implicit_reducible] TateCohomology.relabelStandardHomComplexXIso ComplexShape.down' CategoryTheory.Iso.op LinearEquiv.toModuleIso Subgroup.subtype TateCohomology.relabelStandardHomComplexIso MulAction.toEndHom CategoryTheory.NatIso.mapHomologicalComplex MulEquiv.toMonoidHom CategoryTheory.Linear.rightComp CategoryTheory.Linear.leftComp Representation.ofMulAction classifyingSpaceUniversalCover CategoryTheory.NatTrans.mapHomologicalComplex ComplexShape.up' HomologicalComplex.comp Rep.standardComplex CategoryTheory.linearYoneda MonoidAlgebra.mapDomainLinearMap ComplexShape.down Action.ofMulAction DFunLike.coe Representation.linearize ComplexShape.up TypeCat.endEquiv in
/-- **First-factor chain square of the coind Tate/restricted-Hom bridge under
group relabeling.**  The group-relabel Tate chain iso induced by the compatible
pair `(e, coindRelabelIso e φ H₂)` intertwines, through the coinduced
Tate/restricted-Hom bridge `tateComplexCoindHomIso` on both sides, with the
restricted-Hom relabel chain iso `restrictedHomComplexRelabelIso e φ H₂`:

  `(tateComplexIsoOfCompatiblePair e (coindRelabelIso e φ H₂)).hom`
  `    ≫ (tateComplexCoindHomIso (Res H₁ A)).hom`
  `  = (tateComplexCoindHomIso (Res H₂ B)).hom`
  `    ≫ (restrictedHomComplexRelabelIso e φ H₂).hom`.

Route (see task `-2-2`): `tateComplexCoindHomIso` is the standard bridge
`tateComplexStandardHomIso (coind ·)` composed with
`(NatIso.mapHomologicalComplex (resCoindYonedaIso ·) _).symm`.  The square splits
into (a) the standard-side group+module square, closed by
`tateComplexStandardHomIso_relabel_square` together with
`tateComplexStandardHomIso_naturality` at `coindRelabelIso`, and (b) the
genuinely new content that `coindRelabelIso e φ H₂` corresponds under
`resCoindYonedaIso` (the `Res ⊣ Coind` adjunction) to the subgroup relabel
`(e', φ')` — factored out as the crux lemma of task `-2-1`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
theorem tateComplexCoindHomIso_relabel_compat [Finite ↥H₂]
    [Finite ↥(H₂.comap e.toMonoidHom)] :
    (tateComplexIsoOfCompatiblePair e (coindRelabelIso e φ H₂)).hom
        ≫ (tateComplexCoindHomIso (Rep.res (H₂.comap e.toMonoidHom).subtype A)).hom
      = (tateComplexCoindHomIso (Rep.res H₂.subtype B)).hom
        ≫ (restrictedHomComplexRelabelIso e φ H₂).hom := by
  -- The coefficient correspondence is `resCoindYonedaIso_coindRelabelIso_relabelComponent`
  -- (proved above from the `-2-1` crux + `Res ⊣ Coind` naturality); the standard-side
  -- square is `tateComplexStandardHomIso_compatiblePair_square`.  The remaining obligation
  -- is the degreewise splice of these two.  The `up ℤ` / `(down ℤ).symm` complex-shape
  -- defeq wall (which blocks `rw [Category.assoc]` across the shape boundary and blows up
  -- `whnf` in an elementwise `exact`) is dodged by assembling the reassociation in TERM
  -- mode (`Category.assoc _ _ _` as terms let elaboration absorb the shape defeq), leaving
  -- only the coefficient square `?hcoeff`, proved degreewise elementwise from the crux
  -- `resCoindYonedaIso_coindRelabelIso_relabelComponent` after `simp`-normalising the
  -- framework `.f i` forms into the crux's shape (so no expensive defeq is needed).
  apply HomologicalComplex.hom_ext
  intro i
  have hstd := congrArg (fun t => HomologicalComplex.Hom.f t i)
    (tateComplexStandardHomIso_compatiblePair_square e (coindRelabelIso e φ H₂))
  simp only [HomologicalComplex.comp_f] at hstd
  simp only [tateComplexCoindHomIso, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.comp_f,
    Iso.app_inv, NatIso.mapHomologicalComplex_inv_app_f]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hstd.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ?hcoeff).trans
          (Category.assoc _ _ _).symm)))
  case hcoeff =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro fe
    obtain (n | n) := i
    · simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Int.ofNat_eq_natCast,
        relabelStandardHomComplexIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
        relabelStandardHomComplexXIso, LinearEquiv.toModuleIso_hom,
        NatTrans.mapHomologicalComplex_app_f, linearYoneda_map_app,
        restrictedHomComplexRelabelIso_hom_f_apply,
        completeStandardComplexRestrictedRelabelIso_inv_f_ofNat]
      exact resCoindYonedaIso_coindRelabelIso_relabelComponent e φ H₂ _ _
        (resDiagCongr e (n + 1)) fe
    · simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
        relabelStandardHomComplexIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
        relabelStandardHomComplexXIso, LinearEquiv.toModuleIso_hom,
        NatTrans.mapHomologicalComplex_app_f, linearYoneda_map_app,
        restrictedHomComplexRelabelIso_hom_f_apply,
        completeStandardComplexRestrictedRelabelIso_inv_f_negSucc]
      exact resCoindYonedaIso_coindRelabelIso_relabelComponent e φ H₂ _ _
        (resDualDiagCongr e n) fe

end HomComplexRelabel

/-- **Chain-level factorisation of `restrictedHomComplexRelabelIso`.**  The
restricted-Hom-complex group-relabel iso splits as the intrinsic
resolution-relabel chain iso `relabelStandardHomComplexRestrictedIso` followed by
the coefficient map induced by `φ' := compatiblePairSubCoeffIso e φ H₂`
(postcomposition by `linearYoneda.map φ'.hom`, degreewise).  This is glue step
(E) of the `-4` assembly recipe; provable degreewise via
`HomologicalComplex.hom_ext` from `restrictedHomComplexRelabelIso_hom_f_apply`.
Proof deferred to child `profinite-cohom-18-5-2-1-2-2-1-2-1-1-4-2`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
theorem restrictedHomComplexRelabelIso_factor [DecidableEq G₁] [DecidableEq G₂]
    (e : G₁ ≃* G₂) {A : Rep k G₁} {B : Rep k G₂}
    (φ : Rep.res e.toMonoidHom B ≅ A) (H₂ : Subgroup G₂) :
    (restrictedHomComplexRelabelIso e φ H₂).hom
      = (relabelStandardHomComplexRestrictedIso e H₂ (Rep.res H₂.subtype B)).hom
        ≫ (NatTrans.mapHomologicalComplex
              ((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).map
                (compatiblePairSubCoeffIso e φ H₂).hom) (ComplexShape.down ℤ).symm).app
            ((completeStandardResolutionRestricted (k := k)
              (H₂.comap e.toMonoidHom)).complex.op) := by
  -- Degreewise; the coefficient half `(coeffRelabelHomEquiv).symm g` equals
  -- `(res e').map g ≫ φ'.hom` (both post-compose the underlying `φ.hom`), so the
  -- LHS and RHS agree by associativity, since `restrRelabelResX.inv = comp.inv.f n`.
  have hcoeff : ∀ (Q : Rep k ↥H₂) (g : Q ⟶ Rep.res H₂.subtype B),
      (coeffRelabelHomEquiv e φ H₂ Q).symm g
        = (Rep.resFunctor (compatiblePairSubEquiv e H₂).toMonoidHom).map g
            ≫ (compatiblePairSubCoeffIso e φ H₂).hom := by
    intro Q g
    exact Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => rfl))
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun g => ?_)
  simp only [HomologicalComplex.comp_f,
    NatTrans.mapHomologicalComplex_app_f, relabelStandardHomComplexRestrictedIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f, restrRelabelHomComplexXIso,
    LinearEquiv.toModuleIso_hom, linearYoneda_map_app,
    ]
  -- Both sides are `comp.inv.f n ≫ (res e').map g ≫ φ'.hom`; at the underlying
  -- `k`-linear level composition is associative definitionally and
  -- `restrRelabelResX.inv` is `comp.inv.f n`, so this is `rfl`.
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
  rfl

-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
-- [Finite migration] `ofFinite` must OUTRANK the ambient decidable-pred subgroup Fintype
-- (`Subgroup.instFintypeSubtypeMemOfDecidablePred`), else `tateComplex (Rep.res H₂.subtype B)`
-- synthesizes two non-defeq (data) Fintype terms across the transport splice. Section-scoped.
section
attribute [local instance 10000] Fintype.ofFinite in
attribute [local implicit_reducible] HomologicalComplex.homologyFunctor ComplexShape.down ComplexShape.down' ComplexShape.up ComplexShape.up' tateComplexFunctor tateCohomologyFunctor in
-- The many cross-shape (`up ℤ` / `(down ℤ).symm`) defeq checks in the three-factor
-- transport splice are expensive; raise the heartbeat limit for this assembly.
set_option maxHeartbeats 400000 in
-- large cross-shape defeq checks across the three-factor transport splice
/-- **Group-relabel naturality of the Tate-Shapiro / resolution-independence
bridge `tateCohomologyCoindIso`.**  The homology-level content underlying
`tateCohomologyIsoOfCompatiblePair_bridge`: the coinduced-complex-level
compatible-pair iso built from the coind-level relabel coefficient iso
`coindRelabelIso e φ H₂` intertwines, through the Tate-Shapiro bridge
`tateCohomologyCoindIso`, with the subgroup-level compatible-pair iso built from
the restricted relabel pair `(compatiblePairSubEquiv e H₂,
compatiblePairSubCoeffIso e φ H₂)`.

This is the group-relabeling analogue of the coefficient-module naturality
`tateCohomologyCoindIso_naturality` (which is stated for a *fixed* subgroup and a
morphism of `H`-modules); here the two sides live over the two *different*
subgroups `H₂ ⊆ G₂` and `H₁ = H₂.comap e ⊆ G₁`, related by the group
isomorphism `e`.  Its proof requires unfolding `tateCohomologyCoindIso` into its
complete-resolution transport composite and checking the relabeling commutes with
each factor (`tateComplexCoindHomIso`, `CompleteResolution.homologyIsoOp`,
`tateComplexStandardHomIso`) across the two groups — a substantial chain-level
build deferred to its own child task. -/
theorem tateCohomologyCoindIso_relabel_naturality (e : G₁ ≃* G₂) {A : Rep k G₁}
    {B : Rep k G₂} (φ : Rep.res e.toMonoidHom B ≅ A) (H₂ : Subgroup G₂)
    [Finite ↥H₂] [Finite ↥(H₂.comap e.toMonoidHom)] (i : ℤ) :
    (restrictedTateComplexHomologyIso B H₂ i).hom
        ≫ (tateCohomologyIsoOfCompatiblePair (compatiblePairSubEquiv e H₂)
              (compatiblePairSubCoeffIso e φ H₂) i).hom
      = HomologicalComplex.homologyMap
          (tateComplexIsoOfCompatiblePair e (coindRelabelIso e φ H₂)).hom i
        ≫ (restrictedTateComplexHomologyIso A (H₂.comap e.toMonoidHom) i).hom := by
  classical
  change (tateCohomologyCoindIso (Rep.res H₂.subtype B) i).hom
      ≫ HomologicalComplex.homologyMap
          (tateComplexIsoOfCompatiblePair (compatiblePairSubEquiv e H₂)
            (compatiblePairSubCoeffIso e φ H₂)).hom i
    = HomologicalComplex.homologyMap
        (tateComplexIsoOfCompatiblePair e (coindRelabelIso e φ H₂)).hom i
      ≫ (tateCohomologyCoindIso (Rep.res (H₂.comap e.toMonoidHom).subtype A) i).hom
  rw [tateCohomologyCoindIso_hom_factors (Rep.res H₂.subtype B) i,
      tateCohomologyCoindIso_hom_factors (Rep.res (H₂.comap e.toMonoidHom).subtype A) i]
  -- hI (factor -1): passing the coind-hom relabel square through `homologyMap`.
  have hI := (HomologicalComplex.homologyMap_comp _ _ i).symm.trans
    (((congrArg (fun t => HomologicalComplex.homologyMap t i)
        (tateComplexCoindHomIso_relabel_compat e φ H₂)).trans
      (HomologicalComplex.homologyMap_comp _ _ i)))
  -- hE (glue (E)): factor `restrictedHomComplexRelabelIso` through `homologyMap`.
  have hE := (congrArg (fun t => HomologicalComplex.homologyMap t i)
      (restrictedHomComplexRelabelIso_factor e φ H₂)).trans
    (HomologicalComplex.homologyMap_comp _ _ i)
  -- factor II (-2): homology transport commutes with the resolution relabel.
  have factorII := homologyIsoOp_relabel_compat e H₂ (Rep.res H₂.subtype B) i
  -- hD: coefficient naturality of `homologyIsoOp` along `linearYoneda.map φ'.hom`.
  have hD := CompleteResolution.homologyIsoOp_naturality
    ((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).map
      (compatiblePairSubCoeffIso e φ H₂).hom)
    (completeStandardResolutionRestricted (k := k) (H₂.comap e.toMonoidHom))
    (completeStandardResolution k ↥(H₂.comap e.toMonoidHom)) i
  -- factor III (-3): standard-side compatible-pair square, at homology level.
  have factorIII := tateComplexStandardHomIso_compatiblePair_square
    (compatiblePairSubEquiv e H₂) (compatiblePairSubCoeffIso e φ H₂)
  have factorIII_H := congrArg (fun t => HomologicalComplex.homologyMap t i) factorIII
  simp only [HomologicalComplex.homologyMap_comp] at factorIII_H
  -- hIII: solve factorIII_H for the two inverse standard bridges.
  have hIII : HomologicalComplex.homologyMap
        (tateComplexStandardHomIso (Rep.res H₂.subtype B)).inv i
      ≫ HomologicalComplex.homologyMap
          (tateComplexIsoOfCompatiblePair (compatiblePairSubEquiv e H₂)
            (compatiblePairSubCoeffIso e φ H₂)).hom i
      = HomologicalComplex.homologyMap
          (relabelStandardHomComplexIso (compatiblePairSubEquiv e H₂)
            (Rep.res H₂.subtype B)).hom i
        ≫ HomologicalComplex.homologyMap
            ((NatTrans.mapHomologicalComplex
                ((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).map
                  (compatiblePairSubCoeffIso e φ H₂).hom) _).app
              ((completeStandardResolution k ↥(H₂.comap e.toMonoidHom)).complex.op)) i
          ≫ HomologicalComplex.homologyMap
              (tateComplexStandardHomIso
                (Rep.res (H₂.comap e.toMonoidHom).subtype A)).inv i := by
    -- Term-mode cancellation (rw/simp choke on the standard/functor complex seam;
    -- elaboration under `respectTransparency` absorbs it).
    set p := HomologicalComplex.homologyMap
      (tateComplexStandardHomIso (Rep.res H₂.subtype B)).inv i with hp
    set u := HomologicalComplex.homologyMap
      (tateComplexStandardHomIso (Rep.res H₂.subtype B)).hom i with hu
    set q := HomologicalComplex.homologyMap
      (tateComplexIsoOfCompatiblePair (compatiblePairSubEquiv e H₂)
        (compatiblePairSubCoeffIso e φ H₂)).hom i with hq
    set r := HomologicalComplex.homologyMap
      (relabelStandardHomComplexIso (compatiblePairSubEquiv e H₂)
        (Rep.res H₂.subtype B)).hom i with hr
    set s := HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex
          ((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).map
            (compatiblePairSubCoeffIso e φ H₂).hom) (ComplexShape.down ℤ).symm).app
        ((completeStandardResolution k ↥(H₂.comap e.toMonoidHom)).complex.op)) i with hs
    set v := HomologicalComplex.homologyMap
      (tateComplexStandardHomIso (Rep.res (H₂.comap e.toMonoidHom).subtype A)).hom i with hv
    set t := HomologicalComplex.homologyMap
      (tateComplexStandardHomIso (Rep.res (H₂.comap e.toMonoidHom).subtype A)).inv i with ht
    have idA : v ≫ t = 𝟙 _ := by
      rw [hv, ht, ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
        HomologicalComplex.homologyMap_id]
    have idB : p ≫ u = 𝟙 _ := by
      rw [hp, hu, ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
        HomologicalComplex.homologyMap_id]
    have e1 : q = q ≫ v ≫ t := by rw [idA, Category.comp_id]
    -- `factorIII_H` is already folded into the `set` aliases by the `simp only` above.
    have e2 : q ≫ v = u ≫ r ≫ s := factorIII_H.symm
    calc p ≫ q
        = p ≫ (q ≫ v ≫ t) := congrArg (p ≫ ·) e1
      _ = p ≫ ((q ≫ v) ≫ t) := congrArg (p ≫ ·) (Category.assoc q v t).symm
      _ = p ≫ ((u ≫ r ≫ s) ≫ t) := congrArg (fun w => p ≫ (w ≫ t)) e2
      _ = p ≫ (u ≫ (r ≫ s) ≫ t) := congrArg (p ≫ ·) (Category.assoc u (r ≫ s) t)
      _ = (p ≫ u) ≫ (r ≫ s) ≫ t := (Category.assoc p u ((r ≫ s) ≫ t)).symm
      _ = 𝟙 _ ≫ (r ≫ s) ≫ t := congrArg (· ≫ (r ≫ s) ≫ t) idB
      _ = (r ≫ s) ≫ t := Category.id_comp _
      _ = r ≫ s ≫ t := Category.assoc r s t
  -- Splice the five factor compatibilities across the three-factor transport.
  -- rw/simp choke on the `up ℤ`/`(down ℤ).symm` cross-shape seam, so we reassociate
  -- in term mode (elaboration under `respectTransparency` absorbs the seam).
  set a := HomologicalComplex.homologyMap
    (tateComplexCoindHomIso (Rep.res H₂.subtype B)).hom i with ha
  set o1 := (CompleteResolution.homologyIsoOp
      ((linearYoneda k (Rep k ↥H₂)).obj (Rep.res H₂.subtype B))
      (completeStandardResolutionRestricted (k := k) H₂)
      (completeStandardResolution k ↥H₂) i).hom with ho1
  set c := HomologicalComplex.homologyMap
    (tateComplexStandardHomIso (Rep.res H₂.subtype B)).inv i with hc
  set d := HomologicalComplex.homologyMap
    (tateComplexIsoOfCompatiblePair (compatiblePairSubEquiv e H₂)
      (compatiblePairSubCoeffIso e φ H₂)).hom i with hd
  set Ψh := HomologicalComplex.homologyMap
    (tateComplexIsoOfCompatiblePair e (coindRelabelIso e φ H₂)).hom i with hΨh
  set a' := HomologicalComplex.homologyMap
    (tateComplexCoindHomIso (Rep.res (H₂.comap e.toMonoidHom).subtype A)).hom i with ha'
  set o2 := (CompleteResolution.homologyIsoOp
      ((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).obj
        (Rep.res (H₂.comap e.toMonoidHom).subtype A))
      (completeStandardResolutionRestricted (k := k) (H₂.comap e.toMonoidHom))
      (completeStandardResolution k ↥(H₂.comap e.toMonoidHom)) i).hom with ho2
  set c' := HomologicalComplex.homologyMap
    (tateComplexStandardHomIso (Rep.res (H₂.comap e.toMonoidHom).subtype A)).inv i with hc'
  set Rh := HomologicalComplex.homologyMap
    (restrictedHomComplexRelabelIso e φ H₂).hom i with hRh
  set rel := HomologicalComplex.homologyMap
    (relabelStandardHomComplexIso (compatiblePairSubEquiv e H₂)
      (Rep.res H₂.subtype B)).hom i with hrel
  set cf := HomologicalComplex.homologyMap
    ((NatTrans.mapHomologicalComplex
        ((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).map
          (compatiblePairSubCoeffIso e φ H₂).hom) (ComplexShape.down ℤ).symm).app
      ((completeStandardResolution k ↥(H₂.comap e.toMonoidHom)).complex.op)) i with hcf
  set relR := HomologicalComplex.homologyMap
    (relabelStandardHomComplexRestrictedIso e H₂ (Rep.res H₂.subtype B)).hom i with hrelR
  set ores := (CompleteResolution.homologyIsoOp
      ((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).obj
        (Rep.res (compatiblePairSubEquiv e H₂).toMonoidHom (Rep.res H₂.subtype B)))
      (completeStandardResolutionRestricted (k := k) (H₂.comap e.toMonoidHom))
      (completeStandardResolution k ↥(H₂.comap e.toMonoidHom)) i).hom with hores
  set cfRes := HomologicalComplex.homologyMap
    ((NatTrans.mapHomologicalComplex
        ((linearYoneda k (Rep k ↥(H₂.comap e.toMonoidHom))).map
          (compatiblePairSubCoeffIso e φ H₂).hom) (ComplexShape.down ℤ).symm).app
      ((completeStandardResolutionRestricted (k := k)
        (H₂.comap e.toMonoidHom)).complex.op)) i with hcfRes
  -- Fold the five facts into these abbreviations.
  -- hI : Ψh ≫ a' = a ≫ Rh ;  hIII : c ≫ d = rel ≫ cf ≫ c' ;
  -- factorII : o1 ≫ rel = relR ≫ ores ;  hD : cfRes ≫ o2 = ores ≫ cf ;  hE : Rh = relR ≫ cfRes.
  calc (a ≫ o1 ≫ c) ≫ d
      = a ≫ (o1 ≫ c) ≫ d := Category.assoc a (o1 ≫ c) d
    _ = a ≫ o1 ≫ c ≫ d := congrArg (a ≫ ·) (Category.assoc o1 c d)
    _ = a ≫ o1 ≫ rel ≫ cf ≫ c' := congrArg (fun w => a ≫ o1 ≫ w) hIII
    _ = a ≫ (o1 ≫ rel) ≫ cf ≫ c' :=
        congrArg (a ≫ ·) (Category.assoc o1 rel (cf ≫ c')).symm
    _ = a ≫ (relR ≫ ores) ≫ cf ≫ c' := congrArg (fun w => a ≫ w ≫ cf ≫ c') factorII
    _ = a ≫ relR ≫ ores ≫ cf ≫ c' := congrArg (a ≫ ·) (Category.assoc relR ores (cf ≫ c'))
    _ = a ≫ relR ≫ (ores ≫ cf) ≫ c' :=
        congrArg (fun w => a ≫ relR ≫ w) (Category.assoc ores cf c').symm
    _ = a ≫ relR ≫ (cfRes ≫ o2) ≫ c' :=
        congrArg (fun w => a ≫ relR ≫ w ≫ c') hD.symm
    _ = a ≫ relR ≫ cfRes ≫ o2 ≫ c' :=
        congrArg (fun w => a ≫ relR ≫ w) (Category.assoc cfRes o2 c')
    _ = a ≫ (relR ≫ cfRes) ≫ o2 ≫ c' :=
        congrArg (a ≫ ·) (Category.assoc relR cfRes (o2 ≫ c')).symm
    _ = a ≫ Rh ≫ o2 ≫ c' := congrArg (fun w => a ≫ w ≫ o2 ≫ c') hE.symm
    _ = (a ≫ Rh) ≫ o2 ≫ c' := (Category.assoc a Rh (o2 ≫ c')).symm
    _ = (Ψh ≫ a') ≫ o2 ≫ c' := congrArg (· ≫ o2 ≫ c') hI.symm
    _ = Ψh ≫ a' ≫ o2 ≫ c' := Category.assoc Ψh a' (o2 ≫ c')

end

/-- **Resolution-independence bridge naturality.**  The subgroup-level
compatible-pair Tate isomorphism
`tateCohomologyIsoOfCompatiblePair (compatiblePairSubEquiv e H₂)
  (compatiblePairSubCoeffIso e φ H₂)` on `Ĥⁱ(H₂, B↓H₂) ≅ Ĥⁱ(H₁, A↓H₁)` agrees,
after conjugating by the resolution-independence / Tate-Shapiro isomorphism
`restrictedTateComplexHomologyIso` (`= tateCohomologyCoindIso`), with the
coinduced-complex-level compatible-pair iso built from the coind-level relabel
coefficient iso `coindRelabelIso e φ H₂`.

This is the naturality of the resolution-independence bridge under the
group-relabeling; passing the chain-level square
`restrictedCor_comp_tateComplexIsoOfCompatiblePair` through `homologyMap` and
splicing with this bridge closes
`tateCor_comp_tateCohomologyIsoOfCompatiblePair`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:tate-cor-res (Prop. 1.20)
theorem tateCohomologyIsoOfCompatiblePair_bridge (e : G₁ ≃* G₂) {A : Rep k G₁}
    {B : Rep k G₂} (φ : Rep.res e.toMonoidHom B ≅ A) (H₂ : Subgroup G₂)
    [Finite ↥H₂] [Finite ↥(H₂.comap e.toMonoidHom)] (i : ℤ) :
    (tateCohomologyIsoOfCompatiblePair (compatiblePairSubEquiv e H₂)
        (compatiblePairSubCoeffIso e φ H₂) i).hom
      = (restrictedTateComplexHomologyIso B H₂ i).inv
        ≫ HomologicalComplex.homologyMap
            (tateComplexIsoOfCompatiblePair e (coindRelabelIso e φ H₂)).hom i
        ≫ (restrictedTateComplexHomologyIso A (H₂.comap e.toMonoidHom) i).hom := by
  -- Unfold `restrictedTateComplexHomologyIso = tateCohomologyCoindIso (Res ·)` on both
  -- edges, and `tateCohomologyIsoOfCompatiblePair · .hom = homologyMap (chain iso).hom`,
  -- then close by the group-relabel naturality of the Tate-Shapiro bridge.
  rw [Iso.eq_inv_comp]
  exact tateCohomologyCoindIso_relabel_naturality e φ H₂ i

attribute [local implicit_reducible] HomologicalComplex.homologyFunctor tateCohomologyFunctor tateComplexFunctor in
/-- **Naturality of the finite Tate corestriction under group relabeling.**  For a
group isomorphism `e : G₁ ≃* G₂`, a subgroup `H₂ : Subgroup G₂` with pullback
`H₁ := H₂.comap e.toMonoidHom`, restricted group iso `e' := compatiblePairSubEquiv`,
a compatible coefficient iso `φ : Rep.res e.toMonoidHom B ≅ A` and its restriction
`φ' := compatiblePairSubCoeffIso`, the corestriction square commutes for every
`i : ℤ`:

  `(tateCohomologyIsoOfCompatiblePair e' φ' i).hom ≫ tateCor A H₁ i`
    `= tateCor B H₂ i ≫ (tateCohomologyIsoOfCompatiblePair e φ i).hom`.

This transports `tateCor` across the compatible-pair group-relabeling isomorphism:
the subgroup relabeling `e'` acts on the source `Ĥⁱ(H, ·)` cohomology and the
ambient relabeling `e` on the target `Ĥⁱ(G, ·)` cohomology. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — tateCor is natural in the group
theorem tateCor_comp_tateCohomologyIsoOfCompatiblePair (e : G₁ ≃* G₂) {A : Rep k G₁}
    {B : Rep k G₂} (φ : Rep.res e.toMonoidHom B ≅ A) (H₂ : Subgroup G₂)
    [Finite ↥H₂] [Finite ↥(H₂.comap e.toMonoidHom)] (i : ℤ) :
    (tateCohomologyIsoOfCompatiblePair (compatiblePairSubEquiv e H₂)
        (compatiblePairSubCoeffIso e φ H₂) i).hom ≫ tateCor A (H₂.comap e.toMonoidHom) i
      = tateCor B H₂ i ≫ (tateCohomologyIsoOfCompatiblePair e φ i).hom := by
  -- Rewrite the source iso via the resolution-independence bridge, unfold `tateCor`
  -- and the target compatible-pair iso to `homologyMap`, and normalise all the
  -- homology-object defeqs (`restrictedTateComplex`, `restrictedTateComplexHomologyIso`,
  -- `_root_.tateCohomology`) so the category rewrites see uniform syntactic forms.
  rw [tateCohomologyIsoOfCompatiblePair_bridge e φ H₂ i]
  simp only [tateCor, tateCohomologyIsoOfCompatiblePair, Functor.mapIso_hom,
    restrictedTateComplex, restrictedTateComplexHomologyIso, _root_.tateCohomology,
    Category.assoc, Iso.hom_inv_id_assoc]
  -- Both sides are now `(coindIso).inv ≫ homologyMap _ i ≫ homologyMap _ i`; strip the
  -- common `(coindIso).inv` prefix and close the rest with the chain-level square.
  refine congrArg (fun z => (tateCohomologyCoindIso (Rep.res H₂.subtype B) i).inv ≫ z) ?_
  calc HomologicalComplex.homologyMap
          (tateComplexIsoOfCompatiblePair e (coindRelabelIso e φ H₂)).hom i
        ≫ HomologicalComplex.homologyMap (restrictedCor A (H₂.comap e.toMonoidHom)) i
      = HomologicalComplex.homologyMap
          ((tateComplexIsoOfCompatiblePair e (coindRelabelIso e φ H₂)).hom
            ≫ restrictedCor A (H₂.comap e.toMonoidHom)) i :=
        (HomologicalComplex.homologyMap_comp _ _ i).symm
    _ = HomologicalComplex.homologyMap
          (restrictedCor B H₂ ≫ (tateComplexIsoOfCompatiblePair e φ).hom) i :=
        congrArg (fun t => HomologicalComplex.homologyMap t i)
          (restrictedCor_comp_tateComplexIsoOfCompatiblePair e φ H₂)
    _ = HomologicalComplex.homologyMap (restrictedCor B H₂) i
        ≫ HomologicalComplex.homologyMap (tateComplexIsoOfCompatiblePair e φ).hom i :=
        HomologicalComplex.homologyMap_comp _ _ i

attribute [local implicit_reducible] HomologicalComplex.homologyFunctor tateCohomologyFunctor tateComplexFunctor in
/-- **Naturality of the finite Tate restriction under group relabeling.**  For a
group isomorphism `e : G₁ ≅* G₂`, a subgroup `H₂ : Subgroup G₂` with pullback
`H₁ := H₂.comap e.toMonoidHom`, restricted group iso `e' := compatiblePairSubEquiv`,
a compatible coefficient iso `φ : Rep.res e.toMonoidHom B ≅ A` and its restriction
`φ' := compatiblePairSubCoeffIso`, the restriction square commutes for every
`i : ℤ`:

  `(tateCohomologyIsoOfCompatiblePair e φ i).hom ≫ tateRes A H₁ i`
    `= tateRes B H₂ i ≫ (tateCohomologyIsoOfCompatiblePair e' φ' i).hom`.

This is the restriction analog of
`tateCor_comp_tateCohomologyIsoOfCompatiblePair`: `tateRes` to a subgroup `H₂`
transports across the ambient compatible-pair relabel `e` into `tateRes` to the
pulled-back subgroup `H₁ = H₂.comap e` relabelled by `e'`/`φ'`.  Here the ambient
relabeling `e` acts on the source `Ĥⁱ(G, ·)` cohomology and the subgroup
relabeling `e'` on the target `Ĥⁱ(H, ·)` cohomology (opposite edges to the
corestriction square, since `tateRes` runs `Ĥⁱ(G, ·) ⟶ Ĥⁱ(H, ·)`). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — tateRes is natural in the group
theorem tateRes_comp_tateCohomologyIsoOfCompatiblePair (e : G₁ ≃* G₂) {A : Rep k G₁}
    {B : Rep k G₂} (φ : Rep.res e.toMonoidHom B ≅ A) (H₂ : Subgroup G₂)
    [Finite ↥H₂] [Finite ↥(H₂.comap e.toMonoidHom)] (i : ℤ) :
    (tateCohomologyIsoOfCompatiblePair e φ i).hom ≫ tateRes A (H₂.comap e.toMonoidHom) i
      = tateRes B H₂ i ≫ (tateCohomologyIsoOfCompatiblePair (compatiblePairSubEquiv e H₂)
          (compatiblePairSubCoeffIso e φ H₂) i).hom := by
  -- Rewrite the *target* subgroup iso via the resolution-independence bridge, unfold
  -- `tateRes` and the source compatible-pair iso to `homologyMap`, and cancel the
  -- `(restrictedTateComplexHomologyIso B H₂ i).hom ≫ .inv` pair on the RHS.
  rw [tateCohomologyIsoOfCompatiblePair_bridge e φ H₂ i]
  simp only [tateRes, tateCohomologyIsoOfCompatiblePair, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map, Category.assoc, Iso.hom_inv_id_assoc]
  -- Both sides now end in `≫ (restrictedTateComplexHomologyIso A H₁ i).hom`; strip it
  -- and close the prefix with the chain-level square.
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg
    (· ≫ (restrictedTateComplexHomologyIso A (H₂.comap e.toMonoidHom) i).hom) ?_
  calc HomologicalComplex.homologyMap (tateComplexIsoOfCompatiblePair e φ).hom i
          ≫ HomologicalComplex.homologyMap (restrictedRes A (H₂.comap e.toMonoidHom)) i
      = HomologicalComplex.homologyMap
          ((tateComplexIsoOfCompatiblePair e φ).hom
            ≫ restrictedRes A (H₂.comap e.toMonoidHom)) i :=
        (HomologicalComplex.homologyMap_comp _ _ i).symm
    _ = HomologicalComplex.homologyMap
          (restrictedRes B H₂
            ≫ (tateComplexIsoOfCompatiblePair e (coindRelabelIso e φ H₂)).hom) i :=
        congrArg (fun t => HomologicalComplex.homologyMap t i)
          (restrictedRes_comp_tateComplexIsoOfCompatiblePair e φ H₂)
    _ = HomologicalComplex.homologyMap (restrictedRes B H₂) i
        ≫ HomologicalComplex.homologyMap
            (tateComplexIsoOfCompatiblePair e (coindRelabelIso e φ H₂)).hom i :=
        HomologicalComplex.homologyMap_comp _ _ i

end TateCohomology

