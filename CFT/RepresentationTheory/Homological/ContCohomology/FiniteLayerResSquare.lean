/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ColimitBridge

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteGroupCohomology

public import CFT.RepresentationTheory.Homological.ContCohomology.CorestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousRestriction


/-!
# General chain-level change-of-variables square for `homogInhomogCochainIso`

For profinite groups `G₁, G₂`, a continuous group homomorphism `φ : G₁ →* G₂`, a
discrete `B : Rep k G₂`, a discrete `T : Rep k G₁`, and an equivariant coefficient
map `c : Rep.res φ B ⟶ T`, this module proves the fully general **chain-level
res-intertwining square**: the homogeneous↔inhomogeneous continuous-cochain iso
`homogInhomogCochainIso` intertwines

* the forgotten continuous **group-pullback** of homogeneous cochains along `φ` with the
  coefficient map `c` (Mathlib's `ContinuousCohomology.cochainsMap`), and
* the inhomogeneous continuous-cochain **group-pullback** `contCochainsMap φ hφ c`
  (from `ContinuousCochain.lean`), whose degree-`n` component sends
  `f_inh : G₂ⁿ → B` to `h ↦ c(f_inh(φ∘h))`.

This is the substantive degreewise change-of-variables core of the finite-layer
res square (`foundations-13-3-4-2-4-1-1-1`): it is stated in full generality (any
continuous group hom), hence reusable and self-contained. Its finite-layer
instantiation (at `φ = restrictionQuotientMap Gₚ V`, `c = continuousCoeffLayerRes`)
is assembled by the sibling children `-2`/`-3`.

The proof is degreewise (`HomologicalComplex.Hom.ext`, `ModuleCat.hom_ext`),
using the forward degreewise formula `homogInhomogCochainIso_hom_f =
homogToInhomogDeg`. The forward change of variables evaluates a homogeneous
cochain at the partial products `(1, h₁, h₁h₂, …)`; pulling back along `φ`
precomposes the group tuple by `φ` (`genUncurry_pull`), and `φ` commutes with
`Fin.partialProd` (`MonoidHom.map_partialProd`), so the two sides agree
pointwise after the coefficient map `c`. This mirrors the special case
`homogInhomogCochainIso_inflation` (`φ = G ↠ G ⧸ U`, `c = coeffInf`).

This module is stated on Mathlib's `TopRep` / object-level continuous-cohomology API
(Mathlib #41144; Edison's ruling of 2026-09-30, `tasks/sources/CONTCOHOM_TOPREP.md` §2):
`port-source`'s `continuousGroupPullbackCochains φ hφ X ≫ (homogeneousCochains k _).map f` is
`ContinuousCohomology.cochainsMap ⟨φ, hφ⟩ f`, `fixedRepTop A V` is
`(relInvariantsFunctor k V).obj (discreteModel A)`, and `fixedRep A V` is Mathlib's
`Rep.quotientToInvariants A V`. The finite layer is no longer *definitionally* the discrete
model of `Rep.quotientToInvariants A V`, so the finite-layer squares are stated after the
identifications `relInvariantsDiscreteModelIso` (as `ColimitBridge.lean` does for `bridgeU`).
Declaration names and content are unchanged; the only hypotheses dropped are section instance
binders the proofs no longer use (`omit … in`, e.g. `[T2Space G]`).
-/

@[expose] public section

open CategoryTheory Rep Representation ContinuousCohomology groupCohomology

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G₁ G₂ : Type u}
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]

/-- **Discrete-model image of a restricted coefficient map.** From an equivariant
`Rep`-morphism `c : Rep.res φ B ⟶ T`, the coefficient morphism of topological
`G₁`-representations `TopRep.res φ (discreteModel B) ⟶ discreteModel T` with the *same*
underlying `k`-linear map. Every map out of a discrete space is continuous, and
equivariance is inherited from `c` (the `G₁`-action on the source is
`B.ρ (φ ·)`, matching `(Rep.res φ B).ρ`). This is the general-`φ` analogue of
`continuousCoeffRes`/`coeffInfl`, and provides the coefficient leg of the top of the
change-of-variables square. (Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: `port-source`
stated the source as `(Action.res (TopModuleCat k) φ).obj (discreteModel B)`.)

`@[implicit_reducible]`: a transparent wrapper — `ConcreteCategory.ofHom` of `c`'s linear map
bundled with the `Prop` fields (continuity, intertwining), exactly as
`discreteModelFunctor.map`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coefficient map on discrete models)
@[implicit_reducible]
noncomputable def discreteModelResMap (φ : G₁ →* G₂) {B : Rep k G₂} {T : Rep k G₁}
    (c : Rep.res φ B ⟶ T) :
    TopRep.res φ (discreteModel B) ⟶ discreteModel T :=
  ConcreteCategory.ofHom
    ⟨{ toLinearMap := c.hom.toLinearMap
       cont := continuous_def.2 fun _ _ => isOpen_discrete _ },
      fun g => by
        ext a
        exact Rep.hom_comm_apply c g a⟩

omit [TopologicalSpace G₁] [IsTopologicalGroup G₁] [TopologicalSpace G₂] [IsTopologicalGroup G₂] in
/-- On underlying vectors, `discreteModelResMap φ c` is `c` (API lemma: consumers rewrite
with it instead of unfolding `discreteModelResMap`). -/
@[simp]
theorem discreteModelResMap_hom_apply (φ : G₁ →* G₂) {B : Rep k G₂} {T : Rep k G₁}
    (c : Rep.res φ B ⟶ T) (a : B) :
    (discreteModelResMap φ c).hom a = c.hom a := rfl

variable [CompactSpace G₁] [T2Space G₁] [TotallyDisconnectedSpace G₁]
variable [CompactSpace G₂] [T2Space G₂] [TotallyDisconnectedSpace G₂]

omit [T2Space G₁] [T2Space G₂] in
/-- **General chain-level change-of-variables square.**

For a continuous group hom `φ : G₁ →* G₂`, discrete `B : Rep k G₂`,
discrete `T : Rep k G₁`, and coefficient map `c : Rep.res φ B ⟶ T`, the
homogeneous↔inhomogeneous continuous-cochain isomorphisms
`homogInhomogCochainIso` intertwine the forgotten continuous group-pullback of
homogeneous cochains along `φ` with coefficient `c` with the inhomogeneous
continuous-cochain group-pullback `contCochainsMap φ hφ c`.

This is `homogInhomogCochainIso_general_naturality` (`ColimitBridge.lean`) at the coefficient
morphism `discreteModelResMap φ c`, whose underlying map is `c` on the nose. (Reshaped,
`tasks/sources/CONTCOHOM_TOPREP.md` §2: `port-source`'s
`continuousGroupPullbackCochains φ hφ (discreteModel B) ≫ (homogeneousCochains k G₁).map f` is
Mathlib's single `ContinuousCohomology.cochainsMap ⟨φ, hφ⟩ f`.) -/
-- blueprint.tex profinite-cohom:colim
-- blueprint.tex profinite-cohom:functor-limit (b)
theorem homogInhomogCochainIso_groupPullback
    (φ : G₁ →* G₂) (hφ : Continuous φ) (B : Rep k G₂) (hB : IsDiscrete B)
    (T : Rep k G₁) (hT : IsDiscrete T) (c : Rep.res φ B ⟶ T) :
    (forgetCochainComplex k).map
          (ContinuousCohomology.cochainsMap (⟨φ, hφ⟩ : G₁ →ₜ* G₂) (discreteModelResMap φ c)) ≫
        (homogInhomogCochainIso T hT).hom
      = (homogInhomogCochainIso B hB).hom ≫ contCochainsMap φ hφ c :=
  homogInhomogCochainIso_general_naturality B hB T hT φ hφ (discreteModelResMap φ c) c
    fun _ => rfl

section FiniteIntertwine

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **Part 1 — `finiteContCochainComplexIso` intertwines the continuous
inhomogeneous group-pullback with Mathlib's `groupCohomology.cochainsMap`.**

For *finite discrete* groups `H₁, H₂`, a continuous group hom `φ : H₁ →* H₂`,
discrete modules `A'` over `H₂` and `B'` over `H₁`, and a coefficient map
`c : Rep.res φ A' ⟶ B'`, the finite-layer isomorphism
`finiteContCochainComplexIso` (`FiniteGroupCohomology.lean`, `contCochainComplex
M ≅ inhomogeneousCochains M`; over a finite discrete group *every* cochain is
continuous) intertwines the inhomogeneous **continuous**-cochain group-pullback
`contCochainsMap φ hφ c` (`ContinuousCochain.lean`) with Mathlib's abstract
`groupCohomology.cochainsMap φ c`.

Degreewise `(finiteContCochainComplexIso _).hom.f n` is the subtype inclusion of
continuous cochains into all cochains, and `(contCochainsMap φ hφ c).f n` is
`(cochainsMap φ c).f n` restricted (via `codRestrict`) to that submodule, so the
square commutes degreewise; it is `finiteContCochainComplexIso_groupHom_naturality`
(`FiniteGroupCohomology.lean`), `contCochainComplexMap` being an abbreviation of
`contCochainsMap`. This is the group-argument analogue of the coefficient-only
`finiteContCochainComplexIso_naturality`. -/
-- blueprint.tex foundations:res-sylow (Prop)
-- blueprint.tex profinite-cohom:colim
theorem finiteContCochainComplexIso_groupPullback
    {H₁ H₂ : Type u}
    [Group H₁] [TopologicalSpace H₁] [DiscreteTopology H₁] [Finite H₁]
    [Group H₂] [TopologicalSpace H₂] [DiscreteTopology H₂] [Finite H₂]
    (φ : H₁ →* H₂) (hφ : Continuous φ) {A' : Rep k H₂} {B' : Rep k H₁}
    (c : Rep.res φ A' ⟶ B') :
    contCochainsMap φ hφ c ≫ (finiteContCochainComplexIso B').hom
      = (finiteContCochainComplexIso A').hom ≫ groupCohomology.cochainsMap φ c :=
  finiteContCochainComplexIso_groupHom_naturality φ hφ c

end FiniteIntertwine

/-- Generic transport cancellation: for `h : a = b` and `x : P b`,
transporting `x` backward then forward returns `x`. Used to cancel the pair of
`▸` rewrites produced by `map_restrictionQuotientMap_factor`. -/
theorem eqRecTransportCancel {α : Sort*} {P : α → Sort*} {a b : α} (h : a = b)
    (x : P b) : (h ▸ (h.symm ▸ x : P a) : P b) = x := by
  cases h; rfl

section GroupReconciliation

-- Shadow the file-level `k` (which carries spurious topological instances from the
-- `Assembly`/`FiniteIntertwine` sections) with a plain `CommRing`: the reconciliation
-- theorems below are purely algebraic, so downstream modules (e.g.
-- `FiniteLayerCoeffTrace`) can reuse them for representations over any `CommRing k`.
variable {k : Type u} [CommRing k]
variable {G : Type u} [Group G] {H : Subgroup G}

/-- **Part 2 — chain-level `H⧸(H∩V) ≅ HV/V = S` reconciliation.**

Fix an open normal `V ⊴ G` (here just `[U.Normal]`) and let
`S = corLayerSubgroup H U = H.map (mk' U)` — this is *definitionally* the
`layerImage H U` of `Foundations/Sylow.lean` (both are `H.map (mk' U)`), the
finite-layer image `HV/V ⊆ G⧸V`. The canonical group iso
`e = corLayerEquiv H U : H ⧸ (U.subgroupOf H) ≃* S` (`CorestrictionLimit.lean`,
`restrictionQuotientMap H U` corestricted onto its range) satisfies the
factorisation `restrictionQuotientMap H U = S.subtype.comp e.toMonoidHom`
(`subtype_comp_corLayerEquiv`).

This lemma transports that group factorisation to the abstract inhomogeneous
cochain complex: the pullback along `restrictionQuotientMap H U` equals the
pullback along `S.subtype` (the chain map underlying `TateCohomology.res`
restricting to `S`) followed by the pullback along `e`, via chain-level
functoriality `cochainsMap_comp`. The coefficient map along the composite is the
transport of `(resFunctor e).map φ ≫ ψ`. -/
-- blueprint.tex foundations:res-sylow (Prop)
-- blueprint.tex profinite-cohom:functor-limit (b)
theorem cochainsMap_restrictionQuotientMap_factor {U : Subgroup G} [U.Normal]
    {N : Rep k (G ⧸ U)} {B : Rep k (corLayerSubgroup H U)}
    {C : Rep k (H ⧸ U.subgroupOf H)}
    (φ : Rep.res (corLayerSubgroup H U).subtype N ⟶ B)
    (ψ : Rep.res (corLayerEquiv H U).toMonoidHom B ⟶ C) :
    groupCohomology.cochainsMap (corLayerSubgroup H U).subtype φ ≫
        groupCohomology.cochainsMap (corLayerEquiv H U).toMonoidHom ψ
      = groupCohomology.cochainsMap (restrictionQuotientMap H U)
          (subtype_comp_corLayerEquiv (H := H) (U := U) ▸
            ((Rep.resFunctor (corLayerEquiv H U).toMonoidHom).map φ ≫ ψ)) := by
  rw [← groupCohomology.cochainsMap_comp]
  exact (groupCohomology.congr
    (subtype_comp_corLayerEquiv (H := H) (U := U)) groupCohomology.cochainsMap).symm

/-- **Homology-level `H⧸(H∩V) ≅ HV/V = S` reconciliation.** The degree-`n`
homology image of `cochainsMap_restrictionQuotientMap_factor`: the group-cohomology
pullback along `restrictionQuotientMap H U` factors, through the group iso
`e = corLayerEquiv H U`, as the pullback along `S.subtype` (`S = corLayerSubgroup H U`)
followed by the pullback along `e`. Same statement as the chain-level lemma with
`groupCohomology.cochainsMap` replaced by `groupCohomology.map · · n`. -/
-- blueprint.tex foundations:res-sylow (Prop)
-- blueprint.tex profinite-cohom:functor-limit (b)
theorem map_restrictionQuotientMap_factor {U : Subgroup G} [U.Normal]
    {N : Rep k (G ⧸ U)} {B : Rep k (corLayerSubgroup H U)}
    {C : Rep k (H ⧸ U.subgroupOf H)}
    (φ : Rep.res (corLayerSubgroup H U).subtype N ⟶ B)
    (ψ : Rep.res (corLayerEquiv H U).toMonoidHom B ⟶ C) (n : ℕ) :
    groupCohomology.map (corLayerSubgroup H U).subtype φ n ≫
        groupCohomology.map (corLayerEquiv H U).toMonoidHom ψ n
      = groupCohomology.map (restrictionQuotientMap H U)
          (subtype_comp_corLayerEquiv (H := H) (U := U) ▸
            ((Rep.resFunctor (corLayerEquiv H U).toMonoidHom).map φ ≫ ψ)) n := by
  rw [← groupCohomology.map_comp]
  exact (groupCohomology.congr
    (subtype_comp_corLayerEquiv (H := H) (U := U))
    (fun f φ => groupCohomology.map f φ n)).symm

/-- **The finite-layer pullback factors through `TateCohomology.res` to `S`.**

With `S = corLayerSubgroup H U = layerImage H U` (definitionally `H.map (mk' U)`),
Mathlib's abstract group-cohomology pullback
`groupCohomology.map (restrictionQuotientMap H U) fixedInclRes n` equals
`TateCohomology.res (Rep.quotientToInvariants A U) S n` (restriction to the finite-layer image
subgroup, coefficients `𝟙`) followed by the reconciliation isomorphism-direction
`groupCohomology.map (corLayerEquiv H U) (…) n` induced by the group iso
`e : H⧸(H∩U) ≃* S` (carrying the coefficient inclusion `A^U ↪ A^{H∩U}`). This is
`map_restrictionQuotientMap_factor` at `φ = 𝟙`, cancelling the two `▸` transports. -/
-- blueprint.tex foundations:res-sylow (Prop)
-- blueprint.tex profinite-cohom:functor-limit (b)
theorem map_restrictionQuotientMap_res_factor (A : Rep k G) {U : Subgroup G} [U.Normal]
    (n : ℕ) :
    TateCohomology.res (Rep.quotientToInvariants A U) (corLayerSubgroup H U) n ≫
        groupCohomology.map (corLayerEquiv H U).toMonoidHom
          (((subtype_comp_corLayerEquiv (H := H) (U := U)).symm ▸ fixedInclRes :
            Rep.res ((corLayerSubgroup H U).subtype.comp (corLayerEquiv H U).toMonoidHom)
                (Rep.quotientToInvariants A U) ⟶
              Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H))) n
      = groupCohomology.map (restrictionQuotientMap H U) fixedInclRes n := by
  rw [TateCohomology.res, map_restrictionQuotientMap_factor]
  -- The transported composite coefficient reduces to `fixedInclRes`
  -- (identity coefficient drops out; the two `▸` transports cancel definitionally).
  congr 1

end GroupReconciliation

section Assembly

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **`continuousCoeffLayerRes` is the discrete-model image of `fixedInclRes`.**

The continuous coefficient inclusion `A^V ↪ A^{H∩V}` used by `continuousLayerRes`
is, up to the identifications `relInvariantsDiscreteModelIso` of the two finite layers with
discrete models, the `discreteModelResMap` of the abstract `Rep`-level inclusion
`fixedInclRes` along `restrictionQuotientMap H V`: both are the fixed-submodule inclusion
`A^V ↪ A^{H∩V}` on underlying vectors. This identification lets the general
change-of-variables square `homogInhomogCochainIso_groupPullback` be instantiated at the
finite layer. (Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: at `port-source`
`fixedRepTop A V` was *definitionally* `discreteModel (fixedRep A V)`, so the identification
was `rfl`; the finite layer `(relInvariantsFunctor k V).obj (discreteModel A)` is only
isomorphic to that discrete model, so the two layer isos appear.) -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coefficient identification)
theorem continuousCoeffLayerRes_eq_discreteModelResMap
    (A : Rep k G) (H : Subgroup G) (V : OpenNormalSubgroup G) :
    continuousCoeffLayerRes A H V ≫
        (relInvariantsDiscreteModelIso (Rep.res H.subtype A)
          ((V : Subgroup G).subgroupOf H)).hom
      = (TopRep.resFunctor (restrictionQuotientMap H (V : Subgroup G))).map
            (relInvariantsDiscreteModelIso A (V : Subgroup G)).hom ≫
          discreteModelResMap (restrictionQuotientMap H (V : Subgroup G)) fixedInclRes :=
  rfl

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Assembly: the chain-level finite-layer res-intertwining square.**

For a profinite group `G`, a subgroup `H`, an open normal `V ⊴ G`, and a discrete
coefficient `A`, the side isomorphisms `homogInhomogCochainIso ≫
finiteContCochainComplexIso` (exactly the ones used to build `finiteGroupCohomologyIso`),
preceded by the identifications `relInvariantsDiscreteModelIso` of the finite layers with
discrete models, intertwine

* the forgotten continuous group-pullback of homogeneous cochains along
  `restrictionQuotientMap H V` with the coefficient inclusion
  `continuousCoeffLayerRes A H V` (the chain map underlying `continuousLayerRes`),
  with
* Mathlib's abstract inhomogeneous group-pullback chain map
  `groupCohomology.cochainsMap (restrictionQuotientMap H V) fixedInclRes` (the
  chain map underlying the finite-layer restriction `layerRes`, i.e.
  `TateCohomology.res` to the layer `H⧸(H∩V) ↪ G⧸V`).

Degreewise both sides evaluate a homogeneous cochain at the partial products of the
image of the group tuple, read in `A`; the square is checked pointwise, with the
change of variables `φ ∘ Fin.partialProd = Fin.partialProd ∘ φ`
(`partialProd_comp_monoidHom`). (Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2:
`fixedRepTop A V` is `(relInvariantsFunctor k V).obj (discreteModel A)`, identified with
`discreteModel (Rep.quotientToInvariants A V)` by `relInvariantsDiscreteModelIso`, and
`port-source`'s `continuousGroupPullbackCochains φ _ X ≫ (homogeneousCochains k _).map f` is
Mathlib's single `ContinuousCohomology.cochainsMap φ f`.) -/
-- blueprint.tex foundations:res-sylow (Prop)
-- blueprint.tex profinite-cohom:functor-limit (b)
-- blueprint.tex profinite-cohom:colim
theorem finiteLayerResSquare (A : Rep k G) (H : Subgroup G) (V : OpenNormalSubgroup G)
    [DiscreteTopology (G ⧸ (V : Subgroup G))]
    [DiscreteTopology (H ⧸ ((V : Subgroup G).subgroupOf H))]
    [Finite (G ⧸ (V : Subgroup G))]
    [Finite (H ⧸ ((V : Subgroup G).subgroupOf H))] :
    (forgetCochainComplex k).map
          (ContinuousCohomology.cochainsMap (contRestrictionQuotientMap H V)
              (continuousCoeffLayerRes A H V) ≫
            (homogeneousCochainsCoeffIso (relInvariantsDiscreteModelIso (Rep.res H.subtype A)
              ((V : Subgroup G).subgroupOf H))).hom) ≫
        ((homogInhomogCochainIso (Rep.quotientToInvariants (Rep.res H.subtype A)
              ((V : Subgroup G).subgroupOf H)) (fun _ => isOpen_discrete _)).hom ≫
          (finiteContCochainComplexIso
            (Rep.quotientToInvariants (Rep.res H.subtype A)
              ((V : Subgroup G).subgroupOf H))).hom)
      = ((forgetCochainComplex k).map
              (homogeneousCochainsCoeffIso (relInvariantsDiscreteModelIso A
                (V : Subgroup G))).hom ≫
            (homogInhomogCochainIso (Rep.quotientToInvariants A (V : Subgroup G))
              (fun _ => isOpen_discrete _)).hom ≫
            (finiteContCochainComplexIso (Rep.quotientToInvariants A (V : Subgroup G))).hom) ≫
          groupCohomology.cochainsMap (restrictionQuotientMap H (V : Subgroup G))
            fixedInclRes := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  funext h
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    Functor.map_comp]
  rw [finiteContCochainComplexIso_hom_f, finiteContCochainComplexIso_hom_f,
    ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, Submodule.subtype_apply, Submodule.subtype_apply,
    homogInhomogCochainIso_hom_f_apply, homogeneousCochainsCoeffIso_hom,
    homogeneousCochainsCoeffIso_hom, forget_cochainsMap_id_f_val, genUncurry_map,
    forget_cochainsMap_f_val, genUncurry_resolutionMap, groupCohomology.cochainsMap_f_hom,
    LinearMap.comp_apply, LinearMap.compLeft_apply, Function.comp_apply, LinearMap.funLeft_apply,
    homogInhomogCochainIso_hom_f_apply, forget_cochainsMap_id_f_val, genUncurry_map]
  have key := partialProd_comp_monoidHom (restrictionQuotientMap H (V : Subgroup G)) h
  simp only [Function.comp_def, key]
  rfl

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Homology passage: object-level finite-layer res-intertwining square.**

The two finite-layer identifications `finiteGroupCohomologyIso` (preceded by the
identifications `relInvariantsDiscreteModelIso` of the finite layers with discrete models)
intertwine

* `(forgetTopModuleCat k).map (continuousLayerRes A H n V)` (the forgotten
  continuous finite-layer restriction `Hⁿ_cont(G⧸V, A^V) ⟶ Hⁿ_cont(H⧸(H∩V), A^{H∩V})`),
  with
* Mathlib's abstract group-cohomology pullback
  `groupCohomology.map (restrictionQuotientMap H V) fixedInclRes n`.

The reconciliation of the bottom leg with `TateCohomology.res` restricting to the layer
image `HV/V` is `finiteLayerResSquareFoundations`. Proof: the two layer isos move
`continuousLayerRes` to the continuous pullback along `restrictionQuotientMap H V` with
coefficient `discreteModelResMap _ fixedInclRes` (`map_comp_map_congr`, the coefficients
agreeing on underlying vectors), and that pullback is intertwined with
`groupCohomology.map` by the group-hom naturality of `finiteGroupCohomologyIso`
(`finiteGroupCohomologyIso_groupHom_naturality`). (Reshaped,
`tasks/sources/CONTCOHOM_TOPREP.md` §2, as `finiteLayerResSquare`.) -/
-- blueprint.tex foundations:res-sylow (Prop)
-- blueprint.tex profinite-cohom:functor-limit (b)
-- blueprint.tex profinite-cohom:colim
theorem finiteLayerResSquareHomology (A : Rep k G) (H : Subgroup G)
    (V : OpenNormalSubgroup G) (n : ℕ)
    [DiscreteTopology (G ⧸ (V : Subgroup G))]
    [DiscreteTopology (H ⧸ ((V : Subgroup G).subgroupOf H))]
    [Finite (G ⧸ (V : Subgroup G))]
    [Finite (H ⧸ ((V : Subgroup G).subgroupOf H))] :
    ((forgetTopModuleCat k).map
          ((ContinuousCohomology.functor k _ n).map
            (relInvariantsDiscreteModelIso A (V : Subgroup G)).hom) ≫
        (finiteGroupCohomologyIso (Rep.quotientToInvariants A (V : Subgroup G)) n).hom) ≫
        groupCohomology.map (restrictionQuotientMap H (V : Subgroup G)) fixedInclRes n
      = (forgetTopModuleCat k).map (continuousLayerRes A H n V) ≫
        ((forgetTopModuleCat k).map
            ((ContinuousCohomology.functor k _ n).map
              (relInvariantsDiscreteModelIso (Rep.res H.subtype A)
                ((V : Subgroup G).subgroupOf H)).hom) ≫
          (finiteGroupCohomologyIso
            (Rep.quotientToInvariants (Rep.res H.subtype A)
              ((V : Subgroup G).subgroupOf H)) n).hom) := by
  have hsq := map_comp_map_congr
    (X := (TopRep.relInvariantsFunctor k (V : Subgroup G)).obj (discreteModel A))
    (φ₁ := ContinuousMonoidHom.id _)
    (ψ₁ := ⟨restrictionQuotientMap H (V : Subgroup G), continuous_of_discreteTopology⟩)
    (φ₂ := contRestrictionQuotientMap H V) (ψ₂ := ContinuousMonoidHom.id _)
    (f₁ := (relInvariantsDiscreteModelIso A (V : Subgroup G)).hom)
    (g₁ := discreteModelResMap (restrictionQuotientMap H (V : Subgroup G)) fixedInclRes)
    (f₂ := continuousCoeffLayerRes A H V)
    (g₂ := (relInvariantsDiscreteModelIso (Rep.res H.subtype A)
      ((V : Subgroup G).subgroupOf H)).hom)
    (ContinuousMonoidHom.ext fun _ => rfl) (by ext; rfl) n
  rw [ContinuousCohomology.functor_map, ContinuousCohomology.functor_map, Category.assoc,
    ← finiteGroupCohomologyIso_groupHom_naturality _ _ _
    continuous_of_discreteTopology
    (discreteModelResMap (restrictionQuotientMap H (V : Subgroup G)) fixedInclRes) fixedInclRes
    (fun _ => rfl) n, ← Category.assoc,
    ← Functor.map_comp, hsq, Functor.map_comp, Category.assoc]
  rfl

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **DELIVERABLE — finite-layer res-intertwining square with `TateCohomology.res`.**

The final object-level commuting square: for a profinite `G`, a subgroup
`H = Gₚ.toSubgroup`, an open normal `V`, and discrete coefficient `A`, the
forgotten continuous finite-layer restriction
`(forgetTopModuleCat k).map (continuousLayerRes A H n V)` corresponds, under the
two `finiteGroupCohomologyIso` identifications (preceded by the layer isos
`relInvariantsDiscreteModelIso`), to
`TateCohomology.res (Rep.quotientToInvariants A V) S n` restricting to the finite-layer image
subgroup `S = corLayerSubgroup H V = layerImage H V = HV/V ⊆ G⧸V`, with the
target reconciled through the group iso `corLayerEquiv H V : H⧸(H∩V) ≃* S`
(carrying the coefficient inclusion `A^V ↪ A^{H∩V}`).

Obtained from `finiteLayerResSquareHomology` (whose bottom is Mathlib's abstract
`groupCohomology.map (restrictionQuotientMap H V) fixedInclRes n`) by rewriting
that bottom via `map_restrictionQuotientMap_res_factor`. (Reshaped,
`tasks/sources/CONTCOHOM_TOPREP.md` §2, as `finiteLayerResSquare`.) -/
-- blueprint.tex foundations:res-sylow (Prop)
-- blueprint.tex profinite-cohom:functor-limit (b)
theorem finiteLayerResSquareFoundations (A : Rep k G) (H : Subgroup G)
    (V : OpenNormalSubgroup G) (n : ℕ)
    [DiscreteTopology (G ⧸ (V : Subgroup G))]
    [DiscreteTopology (H ⧸ ((V : Subgroup G).subgroupOf H))]
    [Finite (G ⧸ (V : Subgroup G))]
    [Finite (H ⧸ ((V : Subgroup G).subgroupOf H))] :
    ((forgetTopModuleCat k).map
          ((ContinuousCohomology.functor k _ n).map
            (relInvariantsDiscreteModelIso A (V : Subgroup G)).hom) ≫
        (finiteGroupCohomologyIso (Rep.quotientToInvariants A (V : Subgroup G)) n).hom) ≫
        (TateCohomology.res (Rep.quotientToInvariants A (V : Subgroup G))
            (corLayerSubgroup H (V : Subgroup G)) n ≫
          groupCohomology.map (corLayerEquiv H (V : Subgroup G)).toMonoidHom
            (((subtype_comp_corLayerEquiv (H := H) (U := (V : Subgroup G))).symm ▸
                fixedInclRes :
              Rep.res ((corLayerSubgroup H (V : Subgroup G)).subtype.comp
                    (corLayerEquiv H (V : Subgroup G)).toMonoidHom)
                  (Rep.quotientToInvariants A (V : Subgroup G)) ⟶
                Rep.quotientToInvariants (Rep.res H.subtype A)
                  ((V : Subgroup G).subgroupOf H))) n)
      = (forgetTopModuleCat k).map (continuousLayerRes A H n V) ≫
        ((forgetTopModuleCat k).map
            ((ContinuousCohomology.functor k _ n).map
              (relInvariantsDiscreteModelIso (Rep.res H.subtype A)
                ((V : Subgroup G).subgroupOf H)).hom) ≫
          (finiteGroupCohomologyIso
            (Rep.quotientToInvariants (Rep.res H.subtype A)
              ((V : Subgroup G).subgroupOf H)) n).hom) := by
  rw [map_restrictionQuotientMap_res_factor]
  exact finiteLayerResSquareHomology A H V n

end Assembly

end ContinuousCohomology
