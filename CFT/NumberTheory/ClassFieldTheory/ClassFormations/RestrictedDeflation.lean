/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESDefs


/-!
# Part 9: The restricted (modified) deflation transition, degree `-1` clause

This module builds the **degree `-1` clause** of the restricted (modified)
deflation transition of the flexibility lemma (`\label{cf:flexibility}`,
blueprint.tex ~7358–7405) / `\label{profinite-cohom:deflation}` clause (iii).

For `A : Rep k G` (level-compact), `V ≤ U` open normal, and a pair of invariant
submodules `S_V ⊆ A^V` (`G/V`-invariant), `S_U ⊆ A^U` (`G/U`-invariant) with the
norm-transition compatibility `Norm_{U/V}(S_V) ⊆ S_U`
(`(S_V).map (layerNormTransition h) ≤ S_U`), we corestrict the coefficient norm
to the subrepresentations, giving the honest morphism

  `Θ⁻¹(G/V, S_V) ⟶ Θ⁻¹(G/U, S_U)`,

i.e. `(tateCohomologyFunctor (-1)).obj (Rep.subrepresentation A^V S_V) ⟶
(tateCohomologyFunctor (-1)).obj (Rep.subrepresentation A^U S_U)`.

This mirrors `ContinuousCohomology.deflationTateNegOne` on the layer `G/V`
with subgroup `U/V`, but threaded through the subrepresentations: the norm
transition map `layerNormTransition` (blueprint's `N_{U/V}`) carries `S_V` into
`S_U` (the `hcompat` hypothesis), carries the norm kernel `{}_{N_{G/V}}S_V` into
`{}_{N_{G/U}}S_U` (norm transitivity `N_{G/U} ∘ N_{U/V} = N_{G/V}`,
`layerNorm_comp_normTransition`), and carries the augmentation `I_{G/V}S_V` into
`I_{G/U}S_U` (`layerNormTransition_ρ`), so it descends to the modified-homology
quotients `{}_{N}S_V / I S_V → {}_{N}S_U / I S_U`.

## Main definitions

* `restrictedNormTransition` — the corestriction of `layerNormTransition h` to
  `S_V → S_U` (well defined by `hcompat`), as a map of the subrepresentation
  carriers.
* `restrictedCoeffNormKer` — its restriction to the norm kernels
  `{}_{N_{G/V}}S_V → {}_{N_{G/U}}S_U`.
* `restrictedCoeffNormKer_augmentation_le` — the `Submodule.mapQ`
  well-definedness side condition.
* `restrictedDeflationTateNegOne` — the resulting honest morphism
  `Θ⁻¹(G/V, S_V) ⟶ Θ⁻¹(G/U, S_U)`.

## Reuse

We reuse `ContinuousCohomology.modifiedHomologyZeroIsoTateNegOne` (the
degree-`(-1)` modified-homology presentation `Θ⁻¹ ≅ {}_N A / I A`),
`ContinuousCohomology.normKer`, `Representation.Coinvariants.ker`, the norm
transitivity `ClassFieldTheory.layerNorm_comp_normTransition` and the
equivariance `layerNormTransition_ρ` from `UniversalNormLimits`, and
`Rep.subrepresentation` for the residual representations.  This is the pattern of
`deflationTateNegOne` / `TateNegOneNaturality.compatibleNormKerMap`, threaded
through the norm-transition compatibility instead of a change-of-group iso.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

/-- `Fintype` from `Finite`, module-local: Mathlib's Tate API binds `[Fintype _]`, while this
module binds `[Finite _]` (`port-source`'s signatures; replaces its file-level
`attribute [local instance] Fintype.ofFinite`, PORT_STANDARD.md rule 1). -/
noncomputable local instance instFintypeOfFiniteRestrictedDeflation (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

section NormSubrep

variable {k : Type u} [CommRing k] {H : Type u} [Group H] [Finite H]

omit [Finite H] in
/-- **The action of a subrepresentation on underlying values.**  For a
subrepresentation `W ⊆ C` and `y ∈ W`, `(subrep.ρ g y : C.V) = C.ρ g (y : C.V)`: the
unfolding point of `Rep.subrepresentation`'s action, for consumers to rewrite with. -/
lemma subrepresentation_ρ_coe (C : Rep k H) (W : Submodule k C.V)
    (hW : ∀ g, W ≤ W.comap (C.ρ g)) (g : H) (y : (Rep.subrepresentation C W hW).V) :
    ((Rep.subrepresentation C W hW).ρ g y : C.V) = C.ρ g (y : C.V) :=
  rfl

/-- **The norm of a subrepresentation is the ambient norm.**  For a
subrepresentation `W ⊆ C` and `y ∈ W`, the underlying value of the
`Representation.norm` of the restricted action equals the ambient
`Representation.norm C.ρ` of the underlying value of `y`, because
`(subrep.ρ g y : C.V) = C.ρ g (y : C.V)`. -/
lemma norm_subrepresentation_coe (C : Rep k H) (W : Submodule k C.V)
    (hW : ∀ g, W ≤ W.comap (C.ρ g)) (y : (Rep.subrepresentation C W hW).V) :
    ((Representation.norm (Rep.subrepresentation C W hW).ρ y :
        (Rep.subrepresentation C W hW).V) : C.V)
      = Representation.norm C.ρ (y : C.V) := by
  rw [Representation.norm, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum,
    Representation.norm, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rfl

end NormSubrep

section RestrictedDeflNegOne

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup))
  (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)

/-- **The restricted norm transition** `Norm_{U/V} : S_V → S_U`.  The norm
transition map `layerNormTransition h` (`N_{U/V}`) carries `S_V` into `S_U` by the
compatibility hypothesis `hcompat`, so it corestricts to a `k`-linear map of the
subrepresentation carriers `S_V → S_U`. -/
-- blueprint.tex cf:flexibility (`N_{U/V}` carries `A(V)` into `A(U)`)
noncomputable def restrictedNormTransition :
    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V →ₗ[k]
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).V :=
  ((layerNormTransition (A := A) h).comp SV.subtype).codRestrict SU
    (fun x => hcompat (Submodule.mem_map_of_mem x.2))

attribute [implicit_reducible] restrictedNormTransition

@[simp]
lemma restrictedNormTransition_coe
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    ((restrictedNormTransition h SV SU hV hU hcompat x :
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).V) :
          Rep.quotientToInvariants A U.toSubgroup)
      = layerNormTransition (A := A) h (x : Rep.quotientToInvariants A V.toSubgroup) :=
  rfl

/-- **The restricted norm transition carries the augmentation `I_{G/V}S_V` into
`I_{G/U}S_U`.**  On generators `σ̄·s - s` of `I_{G/V}S_V` the equivariance
`layerNormTransition_ρ` gives `N_{U/V}(σ̄·s - s) = σ̄·N_{U/V}(s) - N_{U/V}(s)`,
which is a generator of `I_{G/U}S_U`. -/
-- blueprint.tex cf:flexibility (`N_{U/V}` carries `I_{G/V}A(V)` into `I_{G/U}A(U)`)
lemma restrictedNormTransition_coinvariantsKer_le :
    Representation.Coinvariants.ker
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ ≤
      (Representation.Coinvariants.ker
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).ρ).comap
        (restrictedNormTransition h SV SU hV hU hcompat) := by
  rw [Representation.Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨g, v⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  obtain ⟨gg, rfl⟩ := QuotientGroup.mk_surjective g
  have key : restrictedNormTransition h SV SU hV hU hcompat
        ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ
          (QuotientGroup.mk gg) v - v)
      = (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).ρ
          (QuotientGroup.mk gg)
            (restrictedNormTransition h SV SU hV hU hcompat v)
          - restrictedNormTransition h SV SU hV hU hcompat v := by
    apply Subtype.ext
    rw [AddSubgroupClass.coe_sub, restrictedNormTransition_coe, restrictedNormTransition_coe,
      subrepresentation_ρ_coe, restrictedNormTransition_coe, AddSubgroupClass.coe_sub,
      subrepresentation_ρ_coe, map_sub, layerNormTransition_ρ]
  rw [key]
  exact Representation.Coinvariants.sub_mem_ker _ _

/-- **The restricted norm transition on coinvariants** `(S_V)_{G/V} → (S_U)_{G/U}`.
The restricted norm transition `restrictedNormTransition h` carries the
augmentation `I_{G/V}S_V` into `I_{G/U}S_U`
(`restrictedNormTransition_coinvariantsKer_le`), so it descends to the
coinvariants. -/
-- blueprint.tex cf:flexibility (`N_{U/V}` descends to coinvariants)
noncomputable def restrictedNormTransitionCoinv :
    (↑((Rep.coinvariantsFunctor k _).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)) : Type u) →ₗ[k]
      (↑((Rep.coinvariantsFunctor k _).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)) : Type u) :=
  Submodule.mapQ _ _ (restrictedNormTransition h SV SU hV hU hcompat)
    (restrictedNormTransition_coinvariantsKer_le h SV SU hV hU hcompat)

@[simp]
lemma restrictedNormTransitionCoinv_mk
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    restrictedNormTransitionCoinv h SV SU hV hU hcompat
        (Representation.Coinvariants.mk _ x)
      = Representation.Coinvariants.mk _
          (restrictedNormTransition h SV SU hV hU hcompat x) :=
  rfl

/-- The coinvariant norm transition `restrictedNormTransitionCoinv` carries the
norm-kernel `ker(N_{G/V} : (S_V)_{G/V} → (S_V)^{G/V})` into
`ker(N_{G/U} : (S_U)_{G/U} → (S_U)^{G/U})`, by norm transitivity
`N_{G/U} ∘ N_{U/V} = N_{G/V}` (`layerNorm_comp_normTransition`). -/
-- blueprint.tex cf:flexibility (`N_{U/V}` carries ker N_{G/V} into ker N_{G/U}, coinvariants)
lemma restrictedNormTransitionCoinv_ker_le :
    LinearMap.ker (normCoinvariantsToInvariants
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom ≤
      (LinearMap.ker (normCoinvariantsToInvariants
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom).comap
        (restrictedNormTransitionCoinv h SV SU hV hU hcompat) := by
  intro c hc
  rw [Submodule.mem_comap, LinearMap.mem_ker]
  obtain ⟨x, rfl⟩ := Representation.Coinvariants.mk_surjective _ c
  rw [LinearMap.mem_ker] at hc
  rw [restrictedNormTransitionCoinv_mk]
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero]
  -- `(N_{G/U} [N_{U/V} x]).val = norm_{S_U}(N_{U/V} x) = 0`
  change Representation.norm
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).ρ
      (restrictedNormTransition h SV SU hV hU hcompat x) = 0
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, norm_subrepresentation_coe]
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, restrictedNormTransition_coe,
    show (Representation.norm (Rep.quotientToInvariants A U.toSubgroup).ρ) = layerNorm A U from rfl,
    layerNorm_comp_normTransition h (x : Rep.quotientToInvariants A V.toSubgroup)]
  -- now `N_{G/V}(x) = 0`, because `[x] ∈ ker N_{G/V}` on coinvariants
  have hc' : Representation.norm
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ x = 0 := by
    have := congrArg (Subtype.val) hc
    rw [ZeroMemClass.coe_zero] at this
    exact this
  have hc'' := congrArg (Subtype.val) hc'
  rw [norm_subrepresentation_coe, ZeroMemClass.coe_zero] at hc''
  rw [show (layerNorm A V) = Representation.norm (Rep.quotientToInvariants A V.toSubgroup).ρ
      from rfl, hc'',
    ZeroMemClass.coe_zero]

/-- **The restricted coefficient norm on norm kernels**
`Norm_{U/V} : {}_{N_{G/V}}S_V → {}_{N_{G/U}}S_U`.  The norm transition carries the
norm kernel of `S_V` into that of `S_U` by norm transitivity
`N_{G/U} ∘ N_{U/V} = N_{G/V}` (`layerNorm_comp_normTransition`): if `N_{G/V}(s) = 0`
then `N_{G/U}(N_{U/V}(s)) = N_{G/V}(s) = 0`. -/
-- blueprint.tex cf:flexibility (`N_{U/V}` carries `{}_{N_{G/V}}A(V)` into `{}_{N_{G/U}}A(U)`)
noncomputable def restrictedCoeffNormKer :
    ContinuousCohomology.normKer
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) →ₗ[k]
      ContinuousCohomology.normKer
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) :=
  ((restrictedNormTransition h SV SU hV hU hcompat).comp
      (ContinuousCohomology.normKer
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).subtype
    ).codRestrict
    (ContinuousCohomology.normKer
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU))
    (fun c => by
      rw [ContinuousCohomology.normKer, LinearMap.mem_ker]
      -- compare underlying value in `A^U`, then in `A`
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero]
      rw [norm_subrepresentation_coe]
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero]
      -- `N_{G/U}(N_{U/V}(c)) = N_{G/V}(c)` on `A`-values
      rw [LinearMap.comp_apply, restrictedNormTransition_coe]
      rw [show (Representation.norm (Rep.quotientToInvariants A U.toSubgroup).ρ)
            = layerNorm A U from rfl]
      rw [layerNorm_comp_normTransition]
      -- now `N_{G/V}(c) = 0` because `c ∈ {}_{N_{G/V}}S_V`
      have hc : Representation.norm
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ
          (((ContinuousCohomology.normKer
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).subtype c))
            = 0 :=
        LinearMap.mem_ker.1 c.2
      have hc' : Representation.norm (Rep.quotientToInvariants A V.toSubgroup).ρ
          (((ContinuousCohomology.normKer
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).subtype c :
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
              Rep.quotientToInvariants A V.toSubgroup)
          = 0 := by
        have h2 := congrArg
          (fun z => ((z : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V)
            : Rep.quotientToInvariants A V.toSubgroup)) hc
        rwa [norm_subrepresentation_coe, ZeroMemClass.coe_zero] at h2
      rw [show (layerNorm A V) = Representation.norm (Rep.quotientToInvariants A V.toSubgroup).ρ
          from rfl, hc',
        ZeroMemClass.coe_zero])

attribute [implicit_reducible] restrictedCoeffNormKer

@[simp]
lemma restrictedCoeffNormKer_coe
    (c : ContinuousCohomology.normKer
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)) :
    ((restrictedCoeffNormKer h SV SU hV hU hcompat c :
        ContinuousCohomology.normKer
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU))
      : (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).V)
      = restrictedNormTransition h SV SU hV hU hcompat
          (c : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :=
  rfl

/-- **`Submodule.mapQ` well-definedness for the restricted degree-`(-1)`
deflation.**  `restrictedCoeffNormKer` carries the augmentation part
`(I_{G/V}S_V).comap {}_{N}S_V` into `(I_{G/U}S_U).comap {}_{N}S_U`, so it descends
to the modified-homology quotients `{}_{N}S_V / I_{G/V}S_V → {}_{N}S_U /
I_{G/U}S_U`. -/
-- blueprint.tex cf:flexibility (restricted mapQ well-definedness, degree -1)
theorem restrictedCoeffNormKer_augmentation_le :
    (Representation.Coinvariants.ker
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ).comap
        (ContinuousCohomology.normKer
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).subtype ≤
      ((Representation.Coinvariants.ker
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).ρ).comap
          (ContinuousCohomology.normKer
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).subtype).comap
        (restrictedCoeffNormKer h SV SU hV hU hcompat) := by
  intro c hc
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hc
  rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
    restrictedCoeffNormKer_coe]
  exact restrictedNormTransition_coinvariantsKer_le h SV SU hV hU hcompat hc

/-- **Restricted deflation on Tate cohomology in degree `-1`**
(`\label{cf:flexibility}` / `\label{profinite-cohom:deflation}` clause (iii)):

  `Θ⁻¹(G/V, S_V) ⟶ Θ⁻¹(G/U, S_U)`.

Through the degree-`(-1)` modified-homology presentation
`Θ⁻¹(G/X, S_X) ≅ {}_{N_{G/X}}S_X / I_{G/X} S_X`
(`modifiedHomologyZeroIsoTateNegOne`), it is the map induced by the restricted
coefficient norm `restrictedCoeffNormKer` (the corestriction of the norm
transition `layerNormTransition h`), which carries `{}_{N_{G/V}}S_V` into
`{}_{N_{G/U}}S_U` and `I_{G/V}S_V` into `I_{G/U}S_U`
(`restrictedCoeffNormKer_augmentation_le`).  This is the corestriction of
`deflationTateNegOne` to the subrepresentations. -/
-- blueprint.tex cf:flexibility (restricted deflation transition, degree -1)
noncomputable def restrictedDeflationTateNegOne :
    (tateCohomologyFunctor (-1)).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) ⟶
      (tateCohomologyFunctor (-1)).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) :=
  (modifiedHomologyZeroIsoTateNegOne
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).inv ≫
    ModuleCat.ofHom
      (Submodule.mapQ _ _ (restrictedCoeffNormKer h SV SU hV hU hcompat)
        (restrictedCoeffNormKer_augmentation_le h SV SU hV hU hcompat)) ≫
    (modifiedHomologyZeroIsoTateNegOne
      (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom

attribute [implicit_reducible] restrictedDeflationTateNegOne

end RestrictedDeflNegOne

section RestrictedDeflNegOneComp

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U W : OpenNormalSubgroup G} (hVU : V ≤ U) (hUW : U ≤ W)
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup))
  (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (SW : Submodule k (Rep.quotientToInvariants A W.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hW : ∀ g, SW ≤ SW.comap ((Rep.quotientToInvariants A W.toSubgroup).ρ g))
  (hcompatVU : SV.map (layerNormTransition (A := A) hVU) ≤ SU)
  (hcompatUW : SU.map (layerNormTransition (A := A) hUW) ≤ SW)
  (hcompatVW : SV.map (layerNormTransition (A := A) (hVU.trans hUW)) ≤ SW)

/-- **Composition law for the restricted norm transition.**  For `V ≤ U ≤ W` the
corestricted norm transitions compose: `Norm_{W/U} ∘ Norm_{U/V} = Norm_{W/V}` on
the subrepresentation carriers, by the general layer norm-transition transitivity
`layerNormTransition_comp`. -/
-- blueprint.tex cf:universal-norms (`N_{W/U} ∘ N_{U/V} = N_{W/V}`, restricted)
lemma restrictedNormTransition_comp :
    (restrictedNormTransition hUW SU SW hU hW hcompatUW).comp
        (restrictedNormTransition hVU SV SU hV hU hcompatVU)
      = restrictedNormTransition (hVU.trans hUW) SV SW hV hW hcompatVW := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [LinearMap.comp_apply, restrictedNormTransition_coe, restrictedNormTransition_coe,
    restrictedNormTransition_coe]
  exact layerNormTransition_comp hVU hUW (x : Rep.quotientToInvariants A V.toSubgroup)

/-- **Composition law for the restricted coefficient norm on norm kernels.**  The
restriction of `restrictedNormTransition_comp` to the norm kernels:
`Norm_{W/U} ∘ Norm_{U/V} = Norm_{W/V}` as maps `{}_{N_{G/V}}S_V → {}_{N_{G/W}}S_W`. -/
-- blueprint.tex cf:universal-norms (restricted norm-kernel composition)
lemma restrictedCoeffNormKer_comp :
    (restrictedCoeffNormKer hUW SU SW hU hW hcompatUW).comp
        (restrictedCoeffNormKer hVU SV SU hV hU hcompatVU)
      = restrictedCoeffNormKer (hVU.trans hUW) SV SW hV hW hcompatVW := by
  refine LinearMap.ext fun c => Subtype.ext ?_
  rw [LinearMap.comp_apply, restrictedCoeffNormKer_coe, restrictedCoeffNormKer_coe,
    restrictedCoeffNormKer_coe]
  exact LinearMap.congr_fun
    (restrictedNormTransition_comp hVU hUW SV SU SW hV hU hW hcompatVU hcompatUW hcompatVW)
    ((c : ContinuousCohomology.normKer
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV))
      : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V)

/-- Category-theoretic skeleton of the composition law: two `inv ≫ _ ≫ hom`
conjugates compose by cancelling the shared middle iso.  Stated abstractly so the
associativity/`Iso.hom_inv_id` bookkeeping does not run into the definitional
unfolding of `modifiedHomologyZero`. -/
private lemma conj_comp_aux {C : Type*} [CategoryTheory.Category C]
    {P₁ Q₁ P₂ Q₂ P₃ Q₃ : C} (e₁ : P₁ ≅ Q₁) (e₂ : P₂ ≅ Q₂) (e₃ : P₃ ≅ Q₃)
    (f : P₁ ⟶ P₂) (g : P₂ ⟶ P₃) :
    (e₁.inv ≫ f ≫ e₂.hom) ≫ (e₂.inv ≫ g ≫ e₃.hom)
      = e₁.inv ≫ (f ≫ g) ≫ e₃.hom := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The middle `Submodule.mapQ` composite of the degree-`(-1)` restricted
deflation collapses: `mapQ_VU ≫ mapQ_UW = mapQ_VW`, via `Submodule.mapQ_comp` and
the norm-kernel composition law `restrictedCoeffNormKer_comp`.  Stated with the
quotient modules named directly (no `modifiedHomologyZero` iso objects) so the
collapse rewrites cleanly. -/
private lemma restrictedDeflMapQ_comp :
    ModuleCat.ofHom (Submodule.mapQ _ _
          (restrictedCoeffNormKer hVU SV SU hV hU hcompatVU)
          (restrictedCoeffNormKer_augmentation_le hVU SV SU hV hU hcompatVU))
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _
          (restrictedCoeffNormKer hUW SU SW hU hW hcompatUW)
          (restrictedCoeffNormKer_augmentation_le hUW SU SW hU hW hcompatUW))
      = ModuleCat.ofHom (Submodule.mapQ _ _
          (restrictedCoeffNormKer (hVU.trans hUW) SV SW hV hW hcompatVW)
          (restrictedCoeffNormKer_augmentation_le (hVU.trans hUW) SV SW hV hW hcompatVW)) := by
  rw [← ModuleCat.ofHom_comp, ← Submodule.mapQ_comp]
  congr 1
  refine Submodule.linearMap_qext _ ?_
  rw [Submodule.mapQ_mkQ, Submodule.mapQ_mkQ,
    restrictedCoeffNormKer_comp hVU hUW SV SU SW hV hU hW hcompatVU hcompatUW hcompatVW]

/-- **Composition (transitivity) law for the degree `-1` restricted deflation.**
(`\label{cf:flexibility}`, composition case, degree `-1` clause): for `V ≤ U ≤ W`
open normal with a compatible triple `S_V, S_U, S_W`, deflating `G/V → G/U → G/W`
equals the one-step deflation `G/V → G/W`.

Through the modified-homology presentation `modifiedHomologyZeroIsoTateNegOne`,
composing the two morphisms cancels the middle `hom_U ≫ inv_U` (`Iso.hom_inv_id`),
leaving `inv_V ≫ mapQ_VU ≫ mapQ_UW ≫ hom_W`; the two `Submodule.mapQ`s collapse
via `Submodule.mapQ_comp` to `mapQ_VW`, using the norm-kernel composition law
`restrictedCoeffNormKer_comp`. -/
-- blueprint.tex cf:flexibility (restricted deflation transition, composition law, degree -1)
theorem restrictedDeflationTateNegOne_comp :
    restrictedDeflationTateNegOne hVU SV SU hV hU hcompatVU
        ≫ restrictedDeflationTateNegOne hUW SU SW hU hW hcompatUW
      = restrictedDeflationTateNegOne (hVU.trans hUW) SV SW hV hW hcompatVW := by
  -- unfold the three morphisms and cancel the shared middle iso `e_U`
  rw [restrictedDeflationTateNegOne, restrictedDeflationTateNegOne,
    restrictedDeflationTateNegOne]
  refine (conj_comp_aux _ _ _ _ _).trans ?_
  -- reduce to the middle `mapQ` composite and collapse it (`restrictedDeflMapQ_comp`)
  congr 2
  exact restrictedDeflMapQ_comp hVU hUW SV SU SW hV hU hW hcompatVU hcompatUW hcompatVW

end RestrictedDeflNegOneComp

end ClassFieldTheory
