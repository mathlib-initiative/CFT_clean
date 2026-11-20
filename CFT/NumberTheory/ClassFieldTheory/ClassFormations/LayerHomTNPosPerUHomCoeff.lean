/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerHomTNPosPerU

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomLayerCoeffReduction

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN


/-!
# Reduced Hom-layer coefficient morphism `φ` across the two reduction worlds

For a transition `f : U ⟶ K` in `(OpenNormalSubgroup G)ᵒᵖ` (so `K.unop ≤ U.unop`)
this module builds the `Rep ℤ ((G⧸W_K)⧸N_K)`-morphism

```
homSidePosLayerReducedHomCoeff A hA f :
  Rep.res (posLayerRedQ A hA f)
      (Rep.quotientToInvariants
        ((Rep.ihom (Rep.quotientToInvariants A W_U)).obj (Rep.quotientToInvariants C W_U)) N_U)
    ⟶ Rep.quotientToInvariants
        ((Rep.ihom (Rep.quotientToInvariants A W_K)).obj (Rep.quotientToInvariants C W_K)) N_K
```

with `W_U = posLayerRedW A hA U`, `W_K = posLayerRedW A hA K`,
`N_? = ?.unop.map (mk' W_?)`.  This is the coefficient morphism that the Hom-side
reduced inflation `homSidePosLayerReducedHomTransition`
(`class-formations-8-3-1-1-1-1-4-4-3`) consumes and that the reduction-factor
naturality `class-formations-8-3-1-1-1-1-4-1` matches against.

## Construction (honest finite-layer coefficient inclusion, transported)

Because `posLayerRedW` fixes `A` (`posLayerRedW_isFixedBy`), `A^{W_U}` and
`A^{W_K}` both have underlying carrier `A`, and since `W_K ≤ W_U`
(`posLayerRedW_le_of_unop_le`) invariants monotonicity
(`invariants_comp_subtype_mono`) gives `A^{W_U} ⊆ A^{W_K}` and `C^{W_U} ⊆ C^{W_K}`.
The underlying map sends an `N_U`-invariant hom `x.1 : A^{W_U} →ₗ C^{W_U}` to
`inclC ∘ₗ x.1 ∘ₗ retrA : A^{W_K} →ₗ C^{W_K}`, where

* `posLayerRedHomCoeffRetrA` (`retrA : A^{W_K} →ₗ A^{W_U}`) is the trivial-action
  retraction (well-defined since `IsFixedBy A W_U`), and
* `posLayerRedHomCoeffInclC` (`inclC : C^{W_U} →ₗ C^{W_K}`) is
  `Submodule.inclusion (invariants_comp_subtype_mono …)`.

This is the honest finite-layer coefficient inclusion `fixedIncl` transported
through the two `homLayerCoeffReductionIso` worlds; it is **not** the tautological
conjugate of `finiteLayerSystem` inflation.

The underlying `k`-linear construction is isolated as `reducedHomCoeffMorphism`
over an abstract `CommRing k` (which avoids the `AddCommGroup.toIntModule` vs.
`Submodule.module` `ℤ`-module diamond that a directly `ℤ`-elaborated composite of
nested-`fixedRep` internal-hom carriers triggers), then instantiated at `k = ℤ`
with the class-formation reduction data (`posLayerRedQ`, `posLayerRedW`).
-/

@[expose] public section

open CategoryTheory Rep Opposite ContinuousCohomology

open Representation (invariants)

namespace ClassFieldTheory

section General

variable {k : Type} [CommRing k] {H : Type} [Group H]

/-- **Reduced Hom-layer coefficient morphism, abstract form.**  Given reduction
subgroups `WK ≤ WU` of `H` with `WU` acting trivially on `A'` (`hfix`), further
normal subgroups `NU ≤ H⧸WU`, `NK ≤ H⧸WK`, and a descended group hom
`q : (H⧸WK)⧸NK →* (H⧸WU)⧸NU` that (a) is induced by the identity on `H` (`hq`) and
(b) carries `NK` into `NU` on representatives (`hNmap`), this is the `Rep k`
morphism sending an `NU`-invariant hom `A'^{WU} →ₗ C'^{WU}` to
`inclC ∘ₗ x.1 ∘ₗ retrA : A'^{WK} →ₗ C'^{WK}` (honest coefficient inclusion,
transported), landing in the target `NK`-invariants.

Stated over an abstract `CommRing k` to avoid the `ℤ`-module diamond on the
nested internal-hom carriers; instantiated at `k = ℤ` by
`homSidePosLayerReducedHomCoeff`. -/
-- blueprint.tex cf:nakayama-tate-profinite (reduced Hom-layer coefficient morphism, abstract)
noncomputable def reducedHomCoeffMorphism (A' C' : Rep k H)
    (WU WK : Subgroup H) [WU.Normal] [WK.Normal] (hWKU : WK ≤ WU)
    (hfix : IsFixedBy A' WU)
    {NU : Subgroup (H ⧸ WU)} {NK : Subgroup (H ⧸ WK)} [NU.Normal] [NK.Normal]
    (q : (H ⧸ WK) ⧸ NK →* (H ⧸ WU) ⧸ NU)
    (hq : ∀ g : H, q (QuotientGroup.mk (QuotientGroup.mk g : H ⧸ WK))
        = QuotientGroup.mk (QuotientGroup.mk g : H ⧸ WU))
    (hNmap : ∀ t : H ⧸ WK, t ∈ NK →
        ∃ g : H, QuotientGroup.mk g = t ∧ (QuotientGroup.mk g : H ⧸ WU) ∈ NU) :
    Rep.res q (Rep.quotientToInvariants
        ((Rep.ihom (Rep.quotientToInvariants A' WU)).obj (Rep.quotientToInvariants C' WU)) NU)
      ⟶ Rep.quotientToInvariants
          ((Rep.ihom (Rep.quotientToInvariants A' WK)).obj
            (Rep.quotientToInvariants C' WK)) NK := by
  -- trivial-action retraction `A'^{WK} →ₗ A'^{WU}`
  set retrA : (Rep.quotientToInvariants A' WK).V →ₗ[k] (Rep.quotientToInvariants A' WU).V :=
    LinearMap.codRestrict (invariants (A'.ρ.comp WU.subtype))
      (invariants (A'.ρ.comp WK.subtype)).subtype
      (fun a g => hfix a.val (g : H) g.property) with hretr
  refine Rep.ofHom
    ⟨{ toFun := fun x =>
          ⟨Submodule.inclusion (invariants_comp_subtype_mono (A := C') hWKU) ∘ₗ
              (x.val : ↑(Rep.quotientToInvariants A' WU).V →ₗ[k]
                ↑(Rep.quotientToInvariants C' WU).V) ∘ₗ retrA, fun t => by
            -- `NK`-invariance of `a ↦ inclC (x.1 (retrA a))`
            obtain ⟨g, hgt, hgU⟩ := hNmap t.val t.property
            refine LinearMap.ext fun a => Subtype.ext ?_
            have hxlin := LinearMap.congr_fun
              (x.property ⟨QuotientGroup.mk g, hgU⟩) (retrA a)
            have hxa := congrArg (Subtype.val) hxlin
            simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hxa
            simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← hgt,
              LinearMap.comp_apply, Submodule.coe_inclusion]
            -- both sides share the argument of `x.1` up to proof irrelevance
            exact hxa⟩
       map_add' := fun x y => rfl
       map_smul' := fun c x => rfl },
     ?_⟩
  · -- `q`-equivariance
    intro γ
    refine QuotientGroup.induction_on γ fun y => ?_
    refine QuotientGroup.induction_on y fun g => ?_
    refine LinearMap.ext fun x => Subtype.ext (LinearMap.ext fun a => Subtype.ext ?_)
    simp only [MonoidHom.comp_apply, hq g, LinearMap.comp_apply]
    -- both sides equal `C'.ρ g ((x.1 ⟨A'.ρ g⁻¹ a.1, _⟩).1)` up to proof irrelevance
    rfl

/-- **Underlying-map unfolding** of `reducedHomCoeffMorphism`: on a representative
`NU`-invariant hom `x`, the underlying linear map of the reduced hom is the honest
coefficient inclusion composite `inclC ∘ₗ x.1 ∘ₗ retrA : A'^{WK} →ₗ C'^{WK}`.  From
this, values are recovered by `LinearMap.congr_fun`. -/
theorem reducedHomCoeffMorphism_hom (A' C' : Rep k H)
    (WU WK : Subgroup H) [WU.Normal] [WK.Normal] (hWKU : WK ≤ WU)
    (hfix : IsFixedBy A' WU)
    {NU : Subgroup (H ⧸ WU)} {NK : Subgroup (H ⧸ WK)} [NU.Normal] [NK.Normal]
    (q : (H ⧸ WK) ⧸ NK →* (H ⧸ WU) ⧸ NU)
    (hq : ∀ g : H, q (QuotientGroup.mk (QuotientGroup.mk g : H ⧸ WK))
        = QuotientGroup.mk (QuotientGroup.mk g : H ⧸ WU))
    (hNmap : ∀ t : H ⧸ WK, t ∈ NK →
        ∃ g : H, QuotientGroup.mk g = t ∧ (QuotientGroup.mk g : H ⧸ WU) ∈ NU)
    (x : (Rep.quotientToInvariants
      ((Rep.ihom (Rep.quotientToInvariants A' WU)).obj (Rep.quotientToInvariants C' WU)) NU).V) :
    (((reducedHomCoeffMorphism A' C' WU WK hWKU hfix q hq hNmap).hom x).val :
        ↑(Rep.quotientToInvariants A' WK).V →ₗ[k] ↑(Rep.quotientToInvariants C' WK).V)
      = Submodule.inclusion (invariants_comp_subtype_mono (A := C') hWKU) ∘ₗ
          (x.val : ↑(Rep.quotientToInvariants A' WU).V →ₗ[k]
            ↑(Rep.quotientToInvariants C' WU).V) ∘ₗ
          LinearMap.codRestrict (invariants (A'.ρ.comp WU.subtype))
            (invariants (A'.ρ.comp WK.subtype)).subtype
            (fun a g => hfix a.val (g : H) g.property) := rfl

end General

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A] {C : Rep ℤ G}

/-- **Reduced Hom-layer coefficient morphism `φ`** across the two reduction worlds
`W_K ≤ W_U` for a transition `f : U ⟶ K` in `(OpenNormalSubgroup G)ᵒᵖ`.

The underlying map sends an `N_U`-invariant hom `x.1 : A^{W_U} →ₗ C^{W_U}` to
`inclC ∘ₗ x.1 ∘ₗ retrA : A^{W_K} →ₗ C^{W_K}` (the honest finite-layer coefficient
inclusion `fixedIncl` transported through the two `homLayerCoeffReductionIso`
worlds).  Its `N_K`-invariance uses `K.unop ≤ U.unop` (so `x` is invariant under
`mk' W_U k` for `k ∈ K.unop`) and its `posLayerRedQ`-equivariance uses that both
reduced actions descend from the same `g ∈ G` (`posLayerRedInner_mk'`).

The linear content is the abstract `reducedHomCoeffMorphism`; here we supply the
class-formation reduction data. -/
-- blueprint.tex cf:nakayama-tate-profinite (reduced Hom-layer coefficient morphism, `i ≥ 2`)
noncomputable def homSidePosLayerReducedHomCoeff (hA : IsDiscrete A)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K) :
    letI : (posLayerRedW A hA K : Subgroup G).Normal := (posLayerRedW A hA K).isNormal'
    letI : (posLayerRedW A hA U : Subgroup G).Normal := (posLayerRedW A hA U).isNormal'
    letI : ((K.unop : Subgroup G).map
        (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((U.unop : Subgroup G).map
        (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    (Rep.res (posLayerRedQ A hA f)
        (Rep.quotientToInvariants
            ((Rep.ihom (Rep.quotientToInvariants A (posLayerRedW A hA U : Subgroup G))).obj
              (Rep.quotientToInvariants C (posLayerRedW A hA U : Subgroup G)))
            ((U.unop : Subgroup G).map
              (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))))
      ⟶ Rep.quotientToInvariants
            ((Rep.ihom (Rep.quotientToInvariants A (posLayerRedW A hA K : Subgroup G))).obj
              (Rep.quotientToInvariants C (posLayerRedW A hA K : Subgroup G)))
            ((K.unop : Subgroup G).map
              (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G)))) := by
  letI : (posLayerRedW A hA K : Subgroup G).Normal := (posLayerRedW A hA K).isNormal'
  letI : (posLayerRedW A hA U : Subgroup G).Normal := (posLayerRedW A hA U).isNormal'
  letI : ((K.unop : Subgroup G).map
      (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G))).Normal :=
    Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  letI : ((U.unop : Subgroup G).map
      (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))).Normal :=
    Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
  refine reducedHomCoeffMorphism A C
    (posLayerRedW A hA U : Subgroup G) (posLayerRedW A hA K : Subgroup G)
    (posLayerRedW_le_of_unop_le A hA (leOfHom f.unop))
    (posLayerRedW_isFixedBy A hA U) (posLayerRedQ A hA f) (fun g => ?_) (fun t ht => ?_)
  · -- `posLayerRedQ` is induced by the identity on `G`
    simp only [posLayerRedQ, QuotientGroup.map_mk]
    exact congrArg _ (posLayerRedInner_mk' A hA f g)
  · -- `posLayerRedQ` carries `N_K` into `N_U` on representatives
    obtain ⟨g, hgK, hgt⟩ := ht
    exact ⟨g, hgt, Subgroup.mem_map_of_mem _ (leOfHom f.unop hgK)⟩

omit [Module.Free ℤ A] in
/-- **Computational unfolding / defeq bridge** for `homSidePosLayerReducedHomCoeff`:
it *is* the abstract `reducedHomCoeffMorphism` applied to the class-formation
reduction data (`posLayerRedQ`, `posLayerRedW`).  Since the remaining two
arguments are propositions, this holds for any witnesses `hq`, `hNmap` by proof
irrelevance (`rfl`), so downstream consumers (the transition assembly
`class-formations-8-3-1-1-1-1-4-4-3` and the reduction factor
`class-formations-8-3-1-1-1-1-4-1`) may rewrite along it and then apply the
computational unfolding lemma `reducedHomCoeffMorphism_hom`. -/
theorem homSidePosLayerReducedHomCoeff_eq (hA : IsDiscrete A)
    {U K : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ K)
    (hq : ∀ g : G,
        (posLayerRedQ A hA f) (QuotientGroup.mk
            (QuotientGroup.mk g : G ⧸ (posLayerRedW A hA K : Subgroup G)))
          = QuotientGroup.mk (QuotientGroup.mk g : G ⧸ (posLayerRedW A hA U : Subgroup G)))
    (hNmap : ∀ t : G ⧸ (posLayerRedW A hA K : Subgroup G),
        t ∈ (K.unop : Subgroup G).map
            (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G)) →
          ∃ g : G, QuotientGroup.mk g = t ∧ (QuotientGroup.mk g :
            G ⧸ (posLayerRedW A hA U : Subgroup G)) ∈ (U.unop : Subgroup G).map
              (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))) :
    letI : (posLayerRedW A hA K : Subgroup G).Normal := (posLayerRedW A hA K).isNormal'
    letI : (posLayerRedW A hA U : Subgroup G).Normal := (posLayerRedW A hA U).isNormal'
    letI : ((K.unop : Subgroup G).map
        (QuotientGroup.mk' (posLayerRedW A hA K : Subgroup G))).Normal :=
      Subgroup.Normal.map (K.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    letI : ((U.unop : Subgroup G).map
        (QuotientGroup.mk' (posLayerRedW A hA U : Subgroup G))).Normal :=
      Subgroup.Normal.map (U.unop).isNormal' _ (QuotientGroup.mk'_surjective _)
    homSidePosLayerReducedHomCoeff A hA f
      = reducedHomCoeffMorphism A C
          (posLayerRedW A hA U : Subgroup G) (posLayerRedW A hA K : Subgroup G)
          (posLayerRedW_le_of_unop_le A hA (leOfHom f.unop))
          (posLayerRedW_isFixedBy A hA U) (posLayerRedQ A hA f) hq hNmap := rfl

end ClassFieldTheory
