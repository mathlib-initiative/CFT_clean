/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.FiniteLayers
import CFT.ProfiniteCohomology.TateCohomologyZero
import CFT.ProfiniteCohomology.Tate
import CFT.ProfiniteCohomology.UniversalNorms
import CFT.ClassFormations.UniversalNormLimits

/-!
# Part 7: the norm filtration `B_V = N_{G/V} A^V ⊆ A^G` (definitions layer)

This module is the definitions layer for step (a) of the blueprint node
`profinite-cohom:topology` (ii) (blueprint.tex lines 5456–5463), which opens the
inverse-limit presentation
```
  Ĥ⁰(G, A) = varprojlim_V  A^G / N_{G/V} A^V .
```
It introduces the objects that later scaffold/proof tasks
(`profinite-cohom-4-2-3-1-2 …-5`) consume:

* `CFT.ProfiniteCohomology.invariantsOfInvariantsEquiv A V` — the
  invariants-of-invariants identification `(A^V)^{G/V} = A^G` for `V` normal in
  `G`, as a `k`-linear equivalence
  `((Rep.quotientToInvariants A V).ρ).invariants ≃ₗ[k] A.ρ.invariants`.

* `CFT.ProfiniteCohomology.normFiltration A V` — the norm filtration
  `B_V := N_{G/V} A^V ⊆ A^G`, an `AddSubgroup` of `A^G = A.ρ.invariants`, obtained
  by transporting the norm submodule `normSubmodule (Rep.quotientToInvariants A V)` of the finite
  quotient `G/V` acting on the layer coefficients `A^V` along
  `invariantsOfInvariantsEquiv`.

* `CFT.ProfiniteCohomology.normFiltration_mono` — monotonicity
  `V ≤ U ⇒ N_{G/V} A^V ⊆ N_{G/U} A^U`, so `normFiltration A` is a valid
  inverse-system filtration `OpenNormalSubgroup G → AddSubgroup A^G` for
  `UniversalNorms.invLim`.

## Reuse

* `Rep.quotientToInvariants`, `invariants_comp_subtype_mono` — `FiniteLayers.lean`.
* `normSubmodule`, `tateNormToInvariants` — `TateCohomologyZero.lean`.
* `Representation.invariants` / `Rep.invariantsFunctor` — Mathlib
  `RepresentationTheory/Invariants.lean`.
* `OpenNormalSubgroup` + finite-quotient instance — `Tate.lean`.

-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex profinite-cohom:tate-profinite
-/

open CategoryTheory Rep Representation groupCohomology

namespace CFT.ProfiniteCohomology

universe u

section InvariantsOfInvariants

variable {k G : Type u} [CommRing k] [Group G]
variable (A : Rep k G) (V : Subgroup G) [V.Normal]

/-- Membership characterisation for the invariants-of-invariants: an element `y`
of `A^V = invariants (A.ρ|_V)` is fixed by the induced `G/V`-action iff its
underlying vector is fixed by *all* of `G`. This is the set-level identity
`(A^V)^{G/V} = A^G`.
-- blueprint.tex profinite-cohom:topology (ii) ((A^V)^{G/V} = A^G) -/
theorem mem_invariants_quotientToInvariants
    (y : invariants (A.ρ.comp V.subtype)) :
    y ∈ (Rep.quotientToInvariants A V).ρ.invariants ↔
      ∀ g : G, A.ρ g (y : A.V) = (y : A.V) := by
  rw [Representation.mem_invariants]
  constructor
  · intro h g
    have hg := h (QuotientGroup.mk g)
    have := congrArg (fun z : invariants (A.ρ.comp V.subtype) => (z : A.V)) hg
    simpa using this
  · intro h q
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply Subtype.ext
      simpa using h g

/-- The invariants-of-invariants identification `(A^V)^{G/V} = A^G` for a normal
subgroup `V ≤ G`, as a `k`-linear equivalence. Both sides are the submodule of
`A` cut out by `ρ g x = x` for all `g`; the map is the underlying-vector map.
-- blueprint.tex profinite-cohom:topology (ii) ((A^V)^{G/V} = A^G) -/
noncomputable def invariantsOfInvariantsEquiv :
    (Rep.quotientToInvariants A V).ρ.invariants ≃ₗ[k] A.ρ.invariants where
  toFun y := ⟨(y.1 : A.V),
    (mem_invariants_quotientToInvariants A V y.1).1 y.2⟩
  invFun x := ⟨⟨(x : A.V), fun v => x.2 v⟩,
    (mem_invariants_quotientToInvariants A V _).2 (fun g => x.2 g)⟩
  left_inv y := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl
  map_add' _ _ := by apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; rfl

@[simp]
theorem invariantsOfInvariantsEquiv_apply_coe
    (y : (Rep.quotientToInvariants A V).ρ.invariants) :
    ((invariantsOfInvariantsEquiv A V y : A.ρ.invariants) : A.V) = (y.1 : A.V) :=
  rfl

/-- The underlying-vector inclusion `(A^V)^{G/V} ↪ A^G` as an additive-group
homomorphism (the `AddMonoidHom` shadow of `invariantsOfInvariantsEquiv`, used to
transport additive subgroups without invoking the `k`-module structure). -/
@[implicit_reducible]
noncomputable def invariantsOfInvariantsAddHom :
    (Rep.quotientToInvariants A V).ρ.invariants →+ A.ρ.invariants where
  toFun y := ⟨(y.1 : A.V),
    (mem_invariants_quotientToInvariants A V y.1).1 y.2⟩
  map_zero' := by apply Subtype.ext; rfl
  map_add' _ _ := by apply Subtype.ext; rfl

/-- The invariants-of-invariants identification `(A^V)^{G/V} = A^G` as an additive
equivalence (the `AddEquiv` shadow of `invariantsOfInvariantsEquiv`). Used to
transport quotients without invoking the `k`-module structure, which for
`k = ℤ` and `A : Rep ℤ G` triggers a genuine `Module ℤ` diamond. -/
@[implicit_reducible]
noncomputable def invariantsOfInvariantsAddEquiv :
    (Rep.quotientToInvariants A V).ρ.invariants ≃+ A.ρ.invariants where
  toFun := invariantsOfInvariantsAddHom A V
  invFun x := ⟨⟨(x : A.V), fun v => x.2 v⟩,
    (mem_invariants_quotientToInvariants A V _).2 (fun g => x.2 g)⟩
  left_inv y := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl
  map_add' _ _ := by apply Subtype.ext; rfl

end InvariantsOfInvariants

section NormFiltration

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep k G)

/-- The **norm filtration** `B_V := N_{G/V} A^V ⊆ A^G`: the image, under the
invariants-of-invariants identification `(A^V)^{G/V} = A^G`, of the norm
submodule `N_{G/V} A^V` of the finite quotient `G/V` acting on the layer
coefficients `A^V = Rep.quotientToInvariants A V`.
-- blueprint.tex profinite-cohom:topology (ii) (B_V = N_{G/V} A^V ⊆ A^G) -/
noncomputable def normFiltration (V : OpenNormalSubgroup G) :
    AddSubgroup A.ρ.invariants :=
  haveI : (V : Subgroup G).Normal := V.isNormal'
  (normSubmodule (Rep.quotientToInvariants A (V : Subgroup G))).toAddSubgroup.map
    (invariantsOfInvariantsAddHom A (V : Subgroup G))

omit [TotallyDisconnectedSpace G] in
/-- **Monotonicity of the norm filtration**: `V ≤ U ⇒ N_{G/V} A^V ⊆ N_{G/U} A^U`,
so `normFiltration A` is a valid inverse-system filtration for
`UniversalNorms.invLim`. This is the filtration-inclusion the blueprint uses; it
follows from norm-multiplicativity along the layer
`N_{G/V} = N_{G/U} ∘ N_{U/V}` (blueprint eq `norm-mult-U0`, and
`profinite-cohom:topology` (ii)), which is established in
`profinite-cohom-4-2-3-2`.
-- blueprint.tex profinite-cohom:topology (ii) (V ≤ U ⇒ B_V ⊆ B_U) -/
theorem normFiltration_mono {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    normFiltration A V ≤ normFiltration A U := by
  -- Norm multiplicativity `N_{G/V} = N_{G/U} ∘ N_{U/V}` (blueprint eq
  -- `norm-mult-U0`) reused from `CFT.ClassFormations.layerNorm_comp_normTransition`:
  -- if `z = N_{G/V} y` with `y ∈ A^V`, take `w := N_{U/V} y ∈ A^U`; then
  -- `N_{G/U} w` and `N_{G/V} y` have the same underlying vector in `A^G`.
  have hle : V ≤ U := hVU
  rintro x hx
  rw [normFiltration, AddSubgroup.mem_map] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [Submodule.mem_toAddSubgroup, normSubmodule, LinearMap.mem_range] at hz
  obtain ⟨y, rfl⟩ := hz
  rw [normFiltration, AddSubgroup.mem_map]
  refine ⟨tateNormToInvariants (Rep.quotientToInvariants A (U : Subgroup G))
        (CFT.ClassFormations.layerNormTransition (A := A) hle y), ?_, ?_⟩
  · rw [Submodule.mem_toAddSubgroup, normSubmodule, LinearMap.mem_range]
    exact ⟨_, rfl⟩
  · apply Subtype.ext
    exact CFT.ClassFormations.layerNorm_comp_normTransition (A := A) hle y

end NormFiltration

section LayerZeroIso

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep ℤ G)

/-- The open normal subgroup `V` is normal as a plain subgroup; declared as an
instance so downstream quotient types resolve without a local `haveI`. -/
instance (V : OpenNormalSubgroup G) : (V : Subgroup G).Normal := V.isNormal'

/-- The quotient transport `((A^V)^{G/V}) / N_{G/V} A^V ≃ A^G / B_V` induced by the
invariants-of-invariants identification `invariantsOfInvariantsEquiv`, as an
additive equivalence. The right-hand quotient is by the norm filtration
`normFiltration A V = B_V`, which is by construction the image of
`normSubmodule (Rep.quotientToInvariants A V)` under `invariantsOfInvariantsAddHom`.

We stay purely additive here to avoid the genuine `Module ℤ` diamond on
`A : Rep ℤ G` (see the module docstring / the sibling defs task notes): the
underlying map is the additive shadow `invariantsOfInvariantsAddHom`.
-- blueprint.tex profinite-cohom:topology (ii) ((A^V)^{G/V}/N ≃ A^G/B_V) -/
noncomputable def tateProfiniteLayerZeroQuotEquiv (V : OpenNormalSubgroup G) :=
  QuotientAddGroup.congr
    (normSubmodule (Rep.quotientToInvariants A (V : Subgroup G))).toAddSubgroup
    (normFiltration A V)
    (invariantsOfInvariantsAddEquiv A (V : Subgroup G))
    rfl

/-- **Per-layer degree-`0` Tate identification** for step (a) of
`profinite-cohom:topology` (ii): for each open normal `V ≤ G`, the degree-`0`
Tate cohomology of the finite quotient `G/V` with coefficients in the layer
`A^V = Rep.quotientToInvariants A V` is `A^G / N_{G/V} A^V = A^G / B_V`.

Built from `tateCohomologyZeroIso (Rep.quotientToInvariants A V)` — which gives
`Ĥ⁰(G/V, A^V) ≅ (A^V)^{G/V} / N_{G/V} A^V` — composed with the quotient transport
`tateProfiniteLayerZeroQuotEquiv` carrying `(A^V)^{G/V}/N_{G/V}A^V` to
`A^G / B_V` along `invariantsOfInvariantsEquiv`.
-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex profinite-cohom:tate-profinite -/
noncomputable def tateProfiniteLayerZeroIso (V : OpenNormalSubgroup G) :
    (tateCohomologyFunctor 0).obj (Rep.quotientToInvariants A (V : Subgroup G)) ≅
      ModuleCat.of ℤ (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A V) :=
  -- Construction: compose
  --   `tateCohomologyZeroIso (Rep.quotientToInvariants A V)`
  --     : Ĥ⁰(G/V, A^V) ≅ ModuleCat.of ℤ ((A^V)^{G/V} ⧸ N_{G/V} A^V)
  -- with the quotient transport `tateProfiniteLayerZeroQuotEquiv A V`
  --     : (A^V)^{G/V} ⧸ N_{G/V} A^V ≃+ A^G ⧸ B_V.
  -- The change-of-`Module ℤ`-instance bridge on the (defeq) carrier
  -- `(A^V)^{G/V} ⧸ N_{G/V} A^V` is handled by `AddEquiv.toIntLinearEquiv`:
  -- `tateCohomologyZeroIso` yields the *submodule* quotient `Module ℤ`, whereas
  -- the additive transport `tateProfiniteLayerZeroQuotEquiv` carries the
  -- canonical `Module ℤ` on the additive-group quotient. The two agree
  -- (`Subsingleton (Module ℤ _)`) and `AddEquiv.toIntLinearEquiv` reconciles
  -- them via `int_smul_eq_zsmul`. Composing the existing *terms* (rather than
  -- rewriting any `.ρ.invariants` type annotation) avoids materializing the
  -- nested `Rep ℤ` module diamond, so the assembly typechecks directly.
  tateCohomologyZeroIso (Rep.quotientToInvariants A (V : Subgroup G)) ≪≫
    (tateProfiniteLayerZeroQuotEquiv A V).toIntLinearEquiv.toModuleIso

-- Pin the carrier universe of `A` to one variable: left to the section variable, the
-- `HasQuotient` universes elaborate to `max u_1 u_2` (the `checkUnivs` linter warning).
omit A in
variable (A : Rep.{u} ℤ G) in
/-- The **canonical quotient projection** `A^G / B_V → A^G / B_U` (for `V ≤ U`),
induced by the identity of `A^G = A^G` and the filtration inclusion
`normFiltration_mono : B_V ⊆ B_U`. This is exactly the transition map cutting out
`UniversalNorms.invLim` (`QuotientAddGroup.map … (AddMonoidHom.id _)`), packaged
as a `ModuleCat ℤ` morphism via the canonical `ℤ`-linearity of an additive map.
-- blueprint.tex profinite-cohom:topology (ii) (quotient transition A^G/B_V → A^G/B_U) -/
noncomputable def normFiltrationQuotientMap {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    ModuleCat.of ℤ (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A V) ⟶
      ModuleCat.of ℤ (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A U) :=
  ModuleCat.ofHom
    (QuotientAddGroup.map (normFiltration A V) (normFiltration A U) (AddMonoidHom.id _)
      (by rw [AddSubgroup.comap_id]; exact normFiltration_mono A hVU)).toIntLinearMap

-- BUMP (A.1, translation 5): the `Module ℤ` seam on the middle object of
-- `tateProfiniteLayerZeroIso` (submodule quotient vs additive-group quotient, see the
-- construction comment there) is baked into the definition; `rw [Iso.trans_inv]`, `slice_lhs`
-- and `Category.assoc` no longer unify across it at `.implicit` transparency.
set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] in
/-- **Transition-map compatibility for step (a)** of `profinite-cohom:topology`
(ii): under the per-layer isos `tateProfiniteLayerZeroIso`, the degree-`0`
deflation transition `tateProfiniteTransition A hVU 0` corresponds to the
canonical quotient projection `A^G / B_V → A^G / B_U`. Concretely the square
```
  Ĥ⁰(G/V, A^V) --transition--> Ĥ⁰(G/U, A^U)
      |≅ layerIso V                |≅ layerIso U
  A^G / B_V ------ mkQ ---------> A^G / B_U
```
commutes. This is the cone-compatibility input consumed by
`profinite-cohom-4-2-3-1-4` to build the comparison to `UniversalNorms.invLim`.

Proof deferred to `profinite-cohom-4-2-3-1-3-1`: unfold `tateProfiniteTransition`
at degree `0` to `deflationTateZero + third-iso transport` (cf. the identity-layer
computation `tateProfiniteTransition_self_zero` in `Tate.lean`), rewrite through
`deflationTateZero_eq`/`tateCohomologyZeroIso`, and identify the resulting
coefficient `mapQ` (the norm/quotient map on `A^G`) with `QuotientAddGroup.map`.
-- blueprint.tex profinite-cohom:tate-profinite
-- blueprint.tex profinite-cohom:deflation -/
-- Length (46 lines, rule 6): necessary — unfold the transition (`tateProfiniteTransition_eq`,
-- `deflation_apply_zero`, `deflationTateZero_eq`), cancel the presentation isos, then one
-- element chase on quotient representatives; the conjugation step is already the extracted
-- `tateCohomologyIsoOfCompatiblePair_zero_conj`. The general-`k` coefficient identity
-- `tateProfiniteTransition_zero_eq_coeffMapGen` below is the same computation before the
-- additive transport; deriving this `ℤ` statement from it would cross the `Module ℤ` diamond the
-- `…Gen` section avoids, so the two stay separate. No circularity.
theorem tateProfiniteTransition_zero_eq_quotientMap {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (tateProfiniteLayerZeroIso A V).inv
        ≫ tateProfiniteTransition A hVU 0 (le_refl (0 : ℤ))
        ≫ (tateProfiniteLayerZeroIso A U).hom
      = normFiltrationQuotientMap A hVU := by
  -- Abbreviations for the layer objects and the third-isomorphism transport pair,
  -- exactly mirroring `tateProfiniteTransition_self_zero` in `Tate.lean` but for the
  -- genuine `V ≤ U` transition (not the identity layer).
  set B := Rep.quotientToInvariants A (V : Subgroup G) with hB
  set C := Rep.quotientToInvariants A (U : Subgroup G) with hC
  set P := Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G) with hP
  set e := (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G)
    hVU).symm with he
  set φ := Foundations.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU with hφ
  -- Unfold the degree-`0` transition to `deflationTateZero + third-iso transport`.
  have hunfold : tateProfiniteTransition A hVU (0 : ℤ) (le_refl (0 : ℤ))
      = deflationTateZero B P
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair e φ 0).hom := by
    rw [tateProfiniteTransition_eq, deflation_apply_zero]
  -- Expand the two layer isos into `tateCohomologyZeroIso` + additive quotient transport.
  rw [hunfold, deflationTateZero_eq, tateProfiniteLayerZeroIso, tateProfiniteLayerZeroIso,
    Iso.trans_inv, Iso.trans_hom]
  -- Collapse the presentation isos: `zeroIso B .inv ≫ zeroIso B .hom = 𝟙` and the conj bridge.
  slice_lhs 2 3 => rw [Iso.inv_hom_id]
  rw [Category.id_comp]
  slice_lhs 3 5 => rw [tateCohomologyIsoOfCompatiblePair_zero_conj e φ]
  -- Now the goal is a diagram of quotient maps; bring the `V`-transport iso across.
  rw [Iso.inv_comp_eq]
  -- Prove the resulting quotient-map identity by an element chase.
  refine ModuleCat.hom_ext ?_
  apply DFunLike.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    -- The two coefficient identifications agree on underlying vectors of `A`, hence the
    -- two `A^G`-representatives coincide as elements of `A^G = A.ρ.invariants`.
    have hcoef : invariantsOfInvariantsAddEquiv A (U : Subgroup G)
          (compatibleInvariantsMap e φ (invariantsInclToFixed B P x))
        = invariantsOfInvariantsAddEquiv A (V : Subgroup G) x := by
      apply Subtype.ext; rfl
    -- All four quotient maps act on the class of `x` by transporting a representative;
    -- `congr_mk`/`map_mk`/`mapQ_apply` are all `rfl`, so the whole equality reduces
    -- (definitionally) to `mk`-of-equal `A^G`-representatives, i.e. to `hcoef`.
    change (tateProfiniteLayerZeroQuotEquiv A U)
          (QuotientAddGroup.mk (compatibleInvariantsMap e φ (invariantsInclToFixed B P x)))
        = QuotientAddGroup.mk (invariantsOfInvariantsAddEquiv A (V : Subgroup G) x)
    exact congrArg QuotientAddGroup.mk hcoef
  -- blueprint.tex profinite-cohom:tate-profinite
  -- blueprint.tex profinite-cohom:deflation

omit [TotallyDisconnectedSpace G] in
/-- **The inverse-limit presentation of `Ĥ⁰(G, A)`** for step (a) of
`profinite-cohom:topology` (ii): as an additive group, the degree-`0` profinite
Tate group `tateProfinite A 0` — the categorical limit
`limit (tateProfiniteDiagram A 0 _)` (equal to `tateProfinite A 0` by
`tateProfinite_of_nonpos`) — is the concrete `UniversalNorms.invLim` of the norm
filtration `normFiltration A` over `Λ = OpenNormalSubgroup G`:
```
  Ĥ⁰(G, A) = varprojlim_V  A^G / N_{G/V} A^V .
```

Construction (deferred to `profinite-cohom-4-2-3-1-4-1`): the categorical limit in
`ModuleCat ℤ` is computed by the Mathlib limit cone (`ModuleCat` limits API),
whose sections are compatible threads `∀ V, Ĥ⁰(G/V, A^V)`. Transport each
coordinate through `tateProfiniteLayerZeroIso A V`
(`profinite-cohom-4-2-3-1-2`) into `A^G / B_V`, and use
`tateProfiniteTransition_zero_eq_quotientMap` (`profinite-cohom-4-2-3-1-3`) to
match the categorical cone-compatibility (`tateProfiniteπ_comp_transition`) with
the cutting condition of `invLim` (compatibility along `QuotientAddGroup.map`).
Then package the resulting bijection as an `≃+`.
-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex profinite-cohom:tate-profinite -/
-- Pointwise form of the transition-compatibility square
-- `tateProfiniteTransition_zero_eq_quotientMap`: applying the composite morphism
-- `(layerIso V).inv ≫ transition ≫ (layerIso U).hom` to `z ∈ A^G/B_V` equals the
-- canonical quotient projection `A^G/B_V → A^G/B_U`.
private theorem layerZero_compat_apply {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (z : ↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A V) :
    (tateProfiniteLayerZeroIso A U).hom
        ((tateProfiniteTransition A hVU 0 (le_refl 0))
          ((tateProfiniteLayerZeroIso A V).inv z))
      = (normFiltrationQuotientMap A hVU) z := by
  have h := congrArg (fun m => m z) (tateProfiniteTransition_zero_eq_quotientMap A hVU)
  simpa only [CategoryTheory.comp_apply] using h

-- The underlying additive map of `normFiltrationQuotientMap` is the raw quotient
-- transition `QuotientAddGroup.map … (id)` cutting out `invLim`.
omit [TotallyDisconnectedSpace G] in
private theorem normFiltrationQuotientMap_apply {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (z : ↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A V) :
    (normFiltrationQuotientMap A hVU) z
      = QuotientAddGroup.map (normFiltration A V) (normFiltration A U) (AddMonoidHom.id _)
          (by rw [AddSubgroup.comap_id]; exact normFiltration_mono A hVU) z := by
  rfl

-- Composition of the raw quotient transition maps cutting out `invLim`.
omit [TotallyDisconnectedSpace G] in
private theorem qmap_comp {a b c : OpenNormalSubgroup G}
    (hab : normFiltration A a ≤ normFiltration A b)
    (hbc : normFiltration A b ≤ normFiltration A c)
    (z : ↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A a) :
    QuotientAddGroup.map (normFiltration A b) (normFiltration A c) (AddMonoidHom.id _)
        (by rw [AddSubgroup.comap_id]; exact hbc)
        (QuotientAddGroup.map (normFiltration A a) (normFiltration A b) (AddMonoidHom.id _)
          (by rw [AddSubgroup.comap_id]; exact hab) z)
      = QuotientAddGroup.map (normFiltration A a) (normFiltration A c) (AddMonoidHom.id _)
          (by rw [AddSubgroup.comap_id]; exact hab.trans hbc) z := by
  induction z using QuotientAddGroup.induction_on with
  | _ w => rfl

/-- Evaluation-at-`V` additive homomorphism on `invLim (normFiltration A)`: the
`V`-component `A^G / B_V` of a compatible norm-filtration family. -/
noncomputable def invLimEval (V : OpenNormalSubgroup G) :
    ↥(invLim (normFiltration A)) →+
      (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A V) :=
  (Pi.evalAddMonoidHom _ V).comp (invLim (normFiltration A)).subtype

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem invLimEval_apply (V : OpenNormalSubgroup G)
    (t : ↥(invLim (normFiltration A))) :
    invLimEval A V t = t.1 V := rfl

/-- The `V`-component of the layer-transported section of a cone `s` over the
degree-`0` deflation diagram: `secFun s x V = (layerIso V) ((s.π.app V) x)`. -/
@[implicit_reducible]
private noncomputable def invLimSectionFun
    (s : CategoryTheory.Limits.Cone (tateProfiniteDiagram A 0 (le_refl 0)))
    (x : s.pt) (V : OpenNormalSubgroup G) :
    ↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A V :=
  (tateProfiniteLayerZeroIso A V).hom ((s.π.app V) x)

omit [TotallyDisconnectedSpace G] in
@[simp]
private theorem invLimSectionFun_def
    (s : CategoryTheory.Limits.Cone (tateProfiniteDiagram A 0 (le_refl 0)))
    (x : s.pt) (V : OpenNormalSubgroup G) :
    invLimSectionFun A s x V = (tateProfiniteLayerZeroIso A V).hom ((s.π.app V) x) := rfl

-- Compatibility of `invLimSectionFun` along a *subgroup* inclusion `X ≤ Y`.
omit [TotallyDisconnectedSpace G] in
private theorem invLimSectionFun_forward
    (s : CategoryTheory.Limits.Cone (tateProfiniteDiagram A 0 (le_refl 0)))
    (x : s.pt) {X Y : OpenNormalSubgroup G} (hXY : (X : Subgroup G) ≤ (Y : Subgroup G)) :
    QuotientAddGroup.map (normFiltration A X) (normFiltration A Y) (AddMonoidHom.id _)
        (by rw [AddSubgroup.comap_id]; exact normFiltration_mono A hXY)
        (invLimSectionFun A s x X) = invLimSectionFun A s x Y := by
  -- transition compatibility of the cone `s`
  have htrans : (tateProfiniteTransition A hXY 0 (le_refl 0)) ((s.π.app X) x)
      = (s.π.app Y) x := by
    have hw := congrArg (fun m => m x) (s.w (homOfLE (show X ≤ Y from hXY)))
    exact hw
  have hc := layerZero_compat_apply A hXY (invLimSectionFun A s x X)
  rw [normFiltrationQuotientMap_apply] at hc
  -- (layerIso X).inv (secFun X) = (s.π.app X) x
  rw [show (tateProfiniteLayerZeroIso A X).inv (invLimSectionFun A s x X)
        = (s.π.app X) x from
      (tateProfiniteLayerZeroIso A X).hom_inv_id_apply ((s.π.app X) x), htrans] at hc
  -- hc : (layerIso Y).hom ((s.π.app Y) x) = QuotientAddGroup.map … (secFun X)
  exact hc.symm

/-- The explicit limit cone over the degree-`0` deflation inverse system
`tateProfiniteDiagram A 0` with cone point `invLim (normFiltration A)`. -/
@[implicit_reducible]
private noncomputable def invLimCone :
    CategoryTheory.Limits.Cone (tateProfiniteDiagram A 0 (le_refl 0)) where
  pt := ModuleCat.of ℤ ↥(invLim (normFiltration A))
  π :=
    { app := fun V =>
        ModuleCat.ofHom (invLimEval A V).toIntLinearMap ≫ (tateProfiniteLayerZeroIso A V).inv
      naturality := fun V U f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro t
        have hVU : (V : Subgroup G) ≤ (U : Subgroup G) := fun _ hx => (leOfHom f) hx
        have hmem : QuotientAddGroup.map (normFiltration A V) (normFiltration A U)
            (AddMonoidHom.id _)
            (by rw [AddSubgroup.comap_id]; exact normFiltration_mono A hVU) (t.1 V) = t.1 U :=
          t.2 V U (normFiltration_mono A hVU)
        have hc := layerZero_compat_apply A hVU (t.1 V)
        rw [normFiltrationQuotientMap_apply, hmem] at hc
        -- hc : (layerIso U).hom (transition ((layerIso V).inv (t V))) = t U
        have hc' := congrArg (fun z => (tateProfiniteLayerZeroIso A U).inv z) hc
        rw [(tateProfiniteLayerZeroIso A U).hom_inv_id_apply] at hc'
        -- goal reduces (definitionally) to `hc'` transported across the layer isos
        exact hc'.symm }

-- The layer-transported section of a cone `s` really lies in the inverse limit:
-- the full `invLim` cutting condition holds by refining through `V ⊓ U`.
omit [TotallyDisconnectedSpace G] in
private theorem invLimSection_mem
    (s : CategoryTheory.Limits.Cone (tateProfiniteDiagram A 0 (le_refl 0))) (x : s.pt) :
    (fun V => invLimSectionFun A s x V) ∈ invLim (normFiltration A) := by
  intro V U h
  have hWV : ((V ⊓ U : OpenNormalSubgroup G) : Subgroup G) ≤ (V : Subgroup G) :=
    fun _ hx => (inf_le_left : (V ⊓ U : OpenNormalSubgroup G) ≤ V) hx
  have hWU : ((V ⊓ U : OpenNormalSubgroup G) : Subgroup G) ≤ (U : Subgroup G) :=
    fun _ hx => (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) hx
  change QuotientAddGroup.map (normFiltration A V) (normFiltration A U) (AddMonoidHom.id _) _
      (invLimSectionFun A s x V) = invLimSectionFun A s x U
  rw [← invLimSectionFun_forward A s x hWV, qmap_comp A (normFiltration_mono A hWV) h]
  exact invLimSectionFun_forward A s x hWU

/-- The additive lift `s.pt →+ invLim (normFiltration A)` from a cone `s`. -/
private noncomputable def invLimLiftHom
    (s : CategoryTheory.Limits.Cone (tateProfiniteDiagram A 0 (le_refl 0))) :
    s.pt →+ ↥(invLim (normFiltration A)) :=
  AddMonoidHom.mk'
    (fun x => ⟨fun V => invLimSectionFun A s x V, invLimSection_mem A s x⟩)
    (fun x y => by
      apply Subtype.ext; funext V
      exact map_add ((tateProfiniteLayerZeroIso A V).hom.hom.comp (s.π.app V).hom) x y)

/-- The cone `invLimCone` is a limit cone. -/
private noncomputable def invLimIsLimit :
    CategoryTheory.Limits.IsLimit (invLimCone A) where
  lift s := ModuleCat.ofHom
    { toFun := fun x => invLimLiftHom A s x
      map_add' := (invLimLiftHom A s).map_add
      map_smul' := fun r x => by
        apply Subtype.ext; funext V
        exact ((tateProfiniteLayerZeroIso A V).hom.hom.comp (s.π.app V).hom).map_smul r x }
  fac s V := by
    ext x
    exact (tateProfiniteLayerZeroIso A V).hom_inv_id_apply ((s.π.app V) x)
  uniq s m hm := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext V
    have hV : (tateProfiniteLayerZeroIso A V).inv ((m x).1 V) = (s.π.app V) x :=
      congrArg (fun mm => mm x) (hm V)
    have hV' := congrArg (fun z => (tateProfiniteLayerZeroIso A V).hom z) hV
    rw [(tateProfiniteLayerZeroIso A V).inv_hom_id_apply] at hV'
    exact hV'

/-- **The inverse-limit presentation of `Ĥ⁰(G, A)`** for step (a) of
`profinite-cohom:topology` (ii): as an additive group, the degree-`0` profinite
Tate group `tateProfinite A 0` is the concrete `UniversalNorms.invLim` of the norm
filtration `normFiltration A` over `Λ = OpenNormalSubgroup G`:
```
  Ĥ⁰(G, A) = varprojlim_V  A^G / N_{G/V} A^V .
```
The underlying identification is `invLimIsLimit`: `invLim (normFiltration A)`, with
the layer-transported projections, is a limit cone over `tateProfiniteDiagram A 0`,
hence canonically isomorphic to the categorical limit `tateProfinite A 0`.
-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex profinite-cohom:tate-profinite -/
@[implicit_reducible]
noncomputable def tateProfinite_zero_addEquiv_invLim :
    ↥(tateProfinite A 0) ≃+ ↥(invLim (normFiltration A)) :=
  ((CategoryTheory.eqToIso (tateProfinite_of_nonpos A 0 (le_refl 0))).trans
      (CategoryTheory.Limits.limit.isoLimitCone
        ⟨invLimCone A, invLimIsLimit A⟩)).toLinearEquiv.toAddEquiv

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Compatibility of the deflation-limit leg with the inverse-limit model.**
Under the concrete inverse-limit identification `tateProfinite_zero_addEquiv_invLim`,
the degree-`0` projection leg `tateProfiniteπ A 0 le_rfl U` composed with the
per-layer identification `tateProfiniteLayerZeroIso A U : Ĥ⁰(G/U, A^U) ≅ A^G / B_U`
is exactly *evaluation at `U`* of the compatible family:
```
  (layerIso U).hom (π_U x) = (invLim-image of x).component U   ∈ A^G / B_U .
```
This is the bridge that turns the categorical leg into a concrete quotient map,
used to describe its kernel.
-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex profinite-cohom:tate-profinite -/
theorem tateProfiniteπ_layerZeroIso_hom_apply (U : OpenNormalSubgroup G)
    (x : ↥(tateProfinite A 0)) :
    (tateProfiniteLayerZeroIso A U).hom ((tateProfiniteπ A 0 (le_refl 0) U) x)
      = invLimEval A U (tateProfinite_zero_addEquiv_invLim A x) := by
  -- Library compatibility square for the concrete limit cone (well-typed via the
  -- library lemma; we avoid hand-writing `isoLimitCone.hom ≫ cone.π.app U`, whose
  -- middle object triggers a `const`-functor defeq diamond).
  have hpi := CategoryTheory.Limits.limit.isoLimitCone_hom_π
    ⟨invLimCone A, invLimIsLimit A⟩ U
  have hx : (tateProfiniteπ A 0 (le_refl 0) U) x
      = (⟨invLimCone A, invLimIsLimit A⟩ :
          CategoryTheory.Limits.LimitCone (tateProfiniteDiagram A 0 (le_refl 0))).cone.π.app U
          ((CategoryTheory.Limits.limit.isoLimitCone
              ⟨invLimCone A, invLimIsLimit A⟩).hom
            ((eqToHom (tateProfinite_of_nonpos A 0 (le_refl 0))) x)) := by
    have hpix : (tateProfiniteπ A 0 (le_refl 0) U) x
        = (CategoryTheory.Limits.limit.π (tateProfiniteDiagram A 0 (le_refl 0)) U)
            ((eqToHom (tateProfinite_of_nonpos A 0 (le_refl 0))) x) := by
      rw [tateProfiniteπ, CategoryTheory.comp_apply]; rfl
    rw [hpix, ← hpi, CategoryTheory.comp_apply]
    rfl
  -- Morphism identity: `app U ≫ layerIso.hom = ofHom (invLimEval)` (avoids the
  -- `A.ρ.invariants` vs `(invariantsFunctor).obj A` quotient diamond at the
  -- element level, which would surface if we unfolded `app U` on an element).
  have hmor : (⟨invLimCone A, invLimIsLimit A⟩ :
          CategoryTheory.Limits.LimitCone (tateProfiniteDiagram A 0 (le_refl 0))).cone.π.app U
        ≫ (tateProfiniteLayerZeroIso A U).hom
      = ModuleCat.ofHom (invLimEval A U).toIntLinearMap := by
    change (ModuleCat.ofHom (invLimEval A U).toIntLinearMap
            ≫ (tateProfiniteLayerZeroIso A U).inv)
          ≫ (tateProfiniteLayerZeroIso A U).hom
        = ModuleCat.ofHom (invLimEval A U).toIntLinearMap
    rw [Category.assoc, (tateProfiniteLayerZeroIso A U).inv_hom_id, Category.comp_id]
  have happ := congrArg (fun m => m
      ((CategoryTheory.Limits.limit.isoLimitCone
          ⟨invLimCone A, invLimIsLimit A⟩).hom
        ((eqToHom (tateProfinite_of_nonpos A 0 (le_refl 0))) x))) hmor
  simp only [CategoryTheory.comp_apply] at happ
  rw [hx]
  exact happ

omit [TotallyDisconnectedSpace G] in
/-- **Integral kernel description of the deflation-limit leg at `U₀`.**
Blueprint `profinite-cohom:tate-les` / `profinite-cohom:topology`(ii): the leg
`tateProfiniteπ A 0 le_rfl U₀ : Ĥ⁰(G, A) → Ĥ⁰(G/U₀, A^{U₀}) = A^G / B_{U₀}`
kills exactly the compatible families whose `U₀`-component lies in the norm
subgroup `B_{U₀} = normFiltration A U₀` (equivalently, its representative is a
norm from a deeper layer). Concretely, `x` is in the kernel iff the `U₀`-component
of its inverse-limit image is zero in the quotient `A^G / B_{U₀}`.

This is the integral crux for the p-adic seam argument (the parent task's
prerequisite (1)): integrally the kernel is nonzero (deeper norms), and only
after `⊗ ℤ_[p]` does the p-adic transport absorb it.
-- blueprint.tex profinite-cohom:tate-les
-- blueprint.tex profinite-cohom:topology (ii) -/
theorem tateProfiniteπ_zero_mem_ker_iff (U₀ : OpenNormalSubgroup G)
    (x : ↥(tateProfinite A 0)) :
    x ∈ LinearMap.ker (tateProfiniteπ A 0 (le_refl 0) U₀).hom
      ↔ invLimEval A U₀ (tateProfinite_zero_addEquiv_invLim A x) = 0 := by
  rw [LinearMap.mem_ker]
  have key := tateProfiniteπ_layerZeroIso_hom_apply A U₀ x
  constructor
  · intro h
    have hcoe : (tateProfiniteπ A 0 (le_refl 0) U₀) x = 0 := h
    rw [← key, hcoe, map_zero]
  · intro h
    rw [h] at key
    -- key : (layerIso U₀).hom ((π U₀) x) = 0
    have hz : (tateProfiniteπ A 0 (le_refl 0) U₀) x = 0 := by
      have hc := congrArg (tateProfiniteLayerZeroIso A U₀).inv key
      rwa [(tateProfiniteLayerZeroIso A U₀).hom_inv_id_apply, map_zero] at hc
    exact hz

/-!
### The `p`-part of degree-`0` profinite Tate is `invLimPrimary`, NOT the
`primaryComponent` of the limit

The scaffold `profinite-cohom-4-2-3-1-5` once introduced here a def
`tateProfinite_zero_primaryComponent_addEquiv_invLimPrimary` claiming
`AddCommGroup.primaryComponent (tateProfinite A 0) p ≃+ invLimPrimary (normFiltration A) p`.
That statement is **mathematically false** and has been REMOVED.

The blueprint (blueprint.tex lines ~5461-5462, and the profinite convention
`A(p) = varprojlim A_i(p)` ~5359-5360) *defines* the degree-`0` `p`-part as
`Ĥ⁰(G, A)(p) = varprojlim_V (A^G / N_{G/V} A^V)(p) = invLimPrimary (normFiltration A) p`.
It is NOT the abstract `AddCommGroup.primaryComponent` (`{x | ∃k, pᵏ•x=0}`) of the
*limit*.

Counterexample (same one on `UniversalNorms.invLimPrimary`, used to void the
sibling `profinite-cohom-2-1-3-2` deliverable 2): take `A` with `A^G = ℤ`. Then
via `tateProfinite_zero_addEquiv_invLim` the limit is `≃+ ℤ_p`, torsion-free, so
`AddCommGroup.primaryComponent (tateProfinite A 0) p = 0`; whereas
`invLimPrimary (normFiltration A) p = varprojlim (ℤ/pⁿ)(p) = ℤ_p ≠ 0`. Per-layer
finiteness does NOT repair it (every layer `ℤ/pⁿ` is finite): a compatible thread
of layer-wise `p`-primary elements has *unbounded* orders and need not be
`p`-power torsion in the limit — the false converse. Hence there is NO
`primaryComponent(limit) ≃ invLimPrimary` bridge to prove; model `Ĥ⁰(G,A)(p)`
directly as `invLimPrimary (normFiltration A) p`.
-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex profinite-cohom:norm-padic-cofinal -/

/- **The degree-`0` `p`-primary Tate group is the `p`-adic completion of `A^G`**
(`profinite-cohom:topology`(ii), `Ĥ⁰(G, A)(p) ≅ A^G ⊗ ℤ_p`).

This result is NOT stated here. Its proof (blueprint lines 5464–5489) chains
`norm_padic_cofinal` with the *norm-multiplicativity* inputs
`exists_openNormal_fixed`, `normFiltration_scaling` and `normFiltration_le_pow`,
all of which live in `TateProfiniteNormMult.lean` — a module that **imports**
this one (it needs `normFiltration`/`invLimPrimary`). So the theorem cannot be
proved here without a circular import.

The faithful statement is therefore located at
`CFT.ProfiniteCohomology.tateProfiniteZero_padic_iso` in
`TateProfiniteNormMult.lean`, phrased with `invLimPrimary` (the blueprint
convention `A(p) = varprojlim A_i(p)`, NOT the abstract
`AddCommGroup.primaryComponent` of the limit — those disagree already for
`A^G = ℤ`; see the design note above and `UniversalNorms.invLimPrimary`).
-- blueprint.tex profinite-cohom:topology (ii) (`Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p`) -/

end LayerZeroIso

section GeneralKLayerZeroIso

/-!
### General base ring `k`: the degree-`0` inverse-limit identification

The `LayerZeroIso` section above builds `tateProfinite_zero_addEquiv_invLim` only
for `A : Rep ℤ G`, because the categorical limit `tateProfinite A 0 =
limit (tateProfiniteDiagram A 0)` lives in `ModuleCat ℤ` while the concrete
inverse limit `invLim (normFiltration A)` (quotients by an `AddSubgroup`) is only
an `AddCommGroup`, so the limit cone with that cone point can only be assembled
in `ModuleCat ℤ` after identifying the `Module ℤ` structures.

For a *general* base ring `CommRing k` the categorical limit lives in
`ModuleCat k`, but `invLim (normFiltration A)` is still only an `AddCommGroup`
(the layer quotients `A^G ⧸ B_V` are by `AddSubgroup`s), so it cannot be the cone
point of a `ModuleCat k` cone.  The structural fix (recommended route of
`class-formations-tatezero-invlim-genk-1`) is to descend the whole assembly along
the forgetful functor
`Gk := forget₂ (ModuleCat k) AddCommGrpCat`, which **preserves limits**
(`ModuleCat.forget₂AddCommGroup_preservesLimits`): `Gk.mapCone (limit.cone D)` is
a limit cone of `D ⋙ Gk`, and we build a *second* limit cone of `D ⋙ Gk` with
cone point `AddCommGrpCat.of (invLim (normFiltration A))`, mirroring the ℤ
`invLimCone`/`invLimIsLimit` 1:1 but purely additively.  The two limit cones are
then canonically isomorphic in `AddCommGrpCat`, giving the `≃+`.

No `Module ℤ` diamond arises here (it is a `k = ℤ` phenomenon); the obstruction is
purely the `ModuleCat k` vs `AddCommGrp` mismatch, resolved by `forget₂`.
-- blueprint.tex profinite-cohom:topology (ii) / cf:tate-les-lc (ii)
-- (degree-0 invariants → inverse-limit identification, general base ring k)
-/

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (A : Rep k G)

/-- `V` is normal as a plain subgroup (instance for quotient-type resolution). -/
-- `local` so this coe-form `Normal` instance does not leak downstream and add to
-- other files' instance-resolution/defeq burden (Mathlib already provides the
-- `V.toSubgroup.Normal` instance globally); needed only to elaborate the general-`k`
-- defs in this section.
local instance genk_normal (V : OpenNormalSubgroup G) : (V : Subgroup G).Normal := V.isNormal'

/-- The forgetful functor `ModuleCat k ⥤ AddCommGrpCat`; it preserves limits
(`ModuleCat.forget₂AddCommGroup_preservesLimits`), the key fact used to descend
the degree-`0` limit presentation to `AddCommGrpCat`. -/
noncomputable abbrev forgetToAddCommGrp (R : Type u) [CommRing R] :
    ModuleCat.{u} R ⥤ AddCommGrpCat.{u} :=
  forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}

/-- General-`k` sibling of `tateProfiniteLayerZeroQuotEquiv`: the additive quotient
transport `((A^V)^{G/V}) / N_{G/V} A^V ≃+ A^G / B_V` along the invariants-of-
invariants identification.  Same body as the ℤ version (the construction is
additive), stated for general `k`. -/
-- blueprint.tex profinite-cohom:topology (ii) ((A^V)^{G/V}/N ≃ A^G/B_V, general k)
@[implicit_reducible]
noncomputable def tateProfiniteLayerZeroQuotEquivGen (V : OpenNormalSubgroup G) :
    ((Rep.quotientToInvariants A (V : Subgroup G)).ρ.invariants
        ⧸ (normSubmodule (Rep.quotientToInvariants A (V : Subgroup G))).toAddSubgroup)
      ≃+ (↥(A.ρ.invariants) ⧸ normFiltration A V) :=
  QuotientAddGroup.congr
    (normSubmodule (Rep.quotientToInvariants A (V : Subgroup G))).toAddSubgroup
    (normFiltration A V)
    (invariantsOfInvariantsAddEquiv A (V : Subgroup G))
    rfl

/-- **General-`k` additive per-layer degree-`0` Tate identification** for step (a)
of `profinite-cohom:topology` (ii): the image under `Gk = forget₂` of the layer
Tate cohomology `Ĥ⁰(G/V, A^V)` is `A^G / B_V` as an object of `AddCommGrpCat`.
Built from `Gk.mapIso (tateCohomologyZeroIso (Rep.quotientToInvariants A V))` composed with the
additive quotient transport `tateProfiniteLayerZeroQuotEquivGen`.  General-`k`,
`AddCommGrpCat`-valued sibling of `tateProfiniteLayerZeroIso`.
-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex profinite-cohom:tate-profinite -/
noncomputable def tateProfiniteLayerZeroIsoAddGen (V : OpenNormalSubgroup G) :
    (forgetToAddCommGrp k).obj
        ((tateCohomologyFunctor 0).obj (Rep.quotientToInvariants A (V : Subgroup G))) ≅
      AddCommGrpCat.of (↥(A.ρ.invariants) ⧸ normFiltration A V) :=
  (forgetToAddCommGrp k).mapIso
      (tateCohomologyZeroIso (Rep.quotientToInvariants A (V : Subgroup G))) ≪≫
    (tateProfiniteLayerZeroQuotEquivGen A V).toAddCommGrpIso

/-- The `k`-linear coefficient map underlying the degree-`0` deflation transition
`A^V ⇝ A^U`: `compatibleInvariantsMap e φ ∘ invariantsInclToFixed`. -/
@[implicit_reducible]
noncomputable def genTransCoeff {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (Rep.quotientToInvariants A (V : Subgroup G)).ρ.invariants →ₗ[k]
      (Rep.quotientToInvariants A (U : Subgroup G)).ρ.invariants :=
  (compatibleInvariantsMap
      (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) hVU).symm
      (Foundations.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU)).comp
    (invariantsInclToFixed (Rep.quotientToInvariants A (V : Subgroup G))
      (Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G)))

omit [TotallyDisconnectedSpace G] in
lemma genTransCoeff_norm_le {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    normSubmodule (Rep.quotientToInvariants A (V : Subgroup G))
      ≤ Submodule.comap (genTransCoeff A hVU)
          (normSubmodule (Rep.quotientToInvariants A (U : Subgroup G))) := by
  refine le_trans (normSubmodule_le_comap (Rep.quotientToInvariants A (V : Subgroup G))
    (Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G))) ?_
  intro x hx
  rw [Submodule.mem_comap] at hx
  rw [Submodule.mem_comap, genTransCoeff, LinearMap.comp_apply]
  exact compatibleInvariantsMap_norm_le _ _ hx

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **General-`k` coefficient-level transition identity** (`ModuleCat k`).  The
degree-`0` deflation transition `tateProfiniteTransition A hVU 0`, conjugated
through the *untransported* presentation isos `tateCohomologyZeroIso`, is the
`Submodule.mapQ` induced by `genTransCoeff`.  This is the general-`k`,
coefficient-level heart of `tateProfiniteTransition_zero_eq_quotientMap` (a genuine
`ModuleCat k` statement); the additive `A^G / B_V` compatibility is obtained from
it below by transporting through `invariantsOfInvariantsAddEquiv`. -/
-- blueprint.tex profinite-cohom:tate-profinite / profinite-cohom:deflation (general k)
theorem tateProfiniteTransition_zero_eq_coeffMapGen {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (tateCohomologyZeroIso (Rep.quotientToInvariants A (V : Subgroup G))).inv
        ≫ tateProfiniteTransition A hVU 0 (le_refl (0 : ℤ))
        ≫ (tateCohomologyZeroIso (Rep.quotientToInvariants A (U : Subgroup G))).hom
      = ModuleCat.ofHom
        (Submodule.mapQ (normSubmodule (Rep.quotientToInvariants A (V : Subgroup G)))
          (normSubmodule (Rep.quotientToInvariants A (U : Subgroup G)))
          (genTransCoeff A hVU) (genTransCoeff_norm_le A hVU)) := by
  set B := Rep.quotientToInvariants A (V : Subgroup G) with hB
  set P := Foundations.quotOfQuot (V : Subgroup G) (U : Subgroup G) with hP
  set e := (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G)
    hVU).symm with he
  set φ := Foundations.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) hVU with hφ
  have hunfold : tateProfiniteTransition A hVU (0 : ℤ) (le_refl (0 : ℤ))
      = deflationTateZero B P
        ≫ (Foundations.tateCohomologyIsoOfCompatiblePair e φ 0).hom := by
    rw [tateProfiniteTransition_eq, deflation_apply_zero]
  rw [hunfold, deflationTateZero_eq]
  slice_lhs 1 2 => rw [Iso.inv_hom_id]
  rw [Category.id_comp]
  slice_lhs 2 4 => rw [tateCohomologyIsoOfCompatiblePair_zero_conj e φ]
  rw [← ModuleCat.ofHom_comp]
  congr 1
  refine LinearMap.ext (fun z => ?_)
  induction z using QuotientAddGroup.induction_on with
  | H x => rfl

omit [TotallyDisconnectedSpace G] in
/-- Pointwise action of `(tateProfiniteLayerZeroIsoAddGen A V).hom`. -/
theorem tateProfiniteLayerZeroIsoAddGen_hom_apply (V : OpenNormalSubgroup G)
    (w : ↥((forgetToAddCommGrp k).obj
        ((tateCohomologyFunctor 0).obj (Rep.quotientToInvariants A (V : Subgroup G))))) :
    (tateProfiniteLayerZeroIsoAddGen A V).hom w
      = tateProfiniteLayerZeroQuotEquivGen A V
          ((tateCohomologyZeroIso (Rep.quotientToInvariants A (V : Subgroup G))).hom w) := rfl

omit [TotallyDisconnectedSpace G] in
/-- Pointwise action of `(tateProfiniteLayerZeroIsoAddGen A V).inv`. -/
theorem tateProfiniteLayerZeroIsoAddGen_inv_apply (V : OpenNormalSubgroup G)
    (z : ↥(A.ρ.invariants) ⧸ normFiltration A V) :
    (tateProfiniteLayerZeroIsoAddGen A V).inv z
      = (tateCohomologyZeroIso (Rep.quotientToInvariants A (V : Subgroup G))).inv
          ((tateProfiniteLayerZeroQuotEquivGen A V).symm z) := rfl

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **General-`k` transition-map compatibility** (pointwise): under the additive
per-layer isos `tateProfiniteLayerZeroIsoAddGen`, the degree-`0` deflation
transition corresponds to the canonical quotient projection `A^G/B_V → A^G/B_U`.
General-`k` sibling of `layerZero_compat_apply`. -/
-- blueprint.tex profinite-cohom:tate-profinite / profinite-cohom:deflation (general k)
theorem layerZeroGen_compat_apply {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
    (z : ↥(A.ρ.invariants) ⧸ normFiltration A V) :
    (tateProfiniteLayerZeroIsoAddGen A U).hom
        ((tateProfiniteTransition A hVU 0 (le_refl 0))
          ((tateProfiniteLayerZeroIsoAddGen A V).inv z))
      = QuotientAddGroup.map (normFiltration A V) (normFiltration A U) (AddMonoidHom.id _)
          (by rw [AddSubgroup.comap_id]; exact normFiltration_mono A hVU) z := by
  rw [tateProfiniteLayerZeroIsoAddGen_inv_apply, tateProfiniteLayerZeroIsoAddGen_hom_apply]
  -- Collapse the ModuleCat-`k` core `zeroIso.inv ≫ t ≫ zeroIso.hom` via `hcore`.
  -- BUMP (A.1, translation 4): `simp only [comp_apply] at hcore` no longer fires across the
  -- `tateCohomology _ 0` presentation seam; state the pointwise form directly (it is `rfl`).
  have hcore : (tateCohomologyZeroIso (Rep.quotientToInvariants A (U : Subgroup G))).hom
        ((tateProfiniteTransition A hVU 0 (le_refl 0))
          ((tateCohomologyZeroIso (Rep.quotientToInvariants A (V : Subgroup G))).inv
            ((tateProfiniteLayerZeroQuotEquivGen A V).symm z)))
      = ModuleCat.ofHom
        (Submodule.mapQ (normSubmodule (Rep.quotientToInvariants A (V : Subgroup G)))
          (normSubmodule (Rep.quotientToInvariants A (U : Subgroup G)))
          (genTransCoeff A hVU) (genTransCoeff_norm_le A hVU))
          ((tateProfiniteLayerZeroQuotEquivGen A V).symm z) :=
    congrArg (fun m => m ((tateProfiniteLayerZeroQuotEquivGen A V).symm z))
      (tateProfiniteTransition_zero_eq_coeffMapGen A hVU)
  rw [hcore]
  -- Now everything is quotient-map bookkeeping; chase representatives.
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    refine congrArg QuotientAddGroup.mk ?_
    apply Subtype.ext
    rfl

/-- Evaluation-at-`V` additive homomorphism on `invLim (normFiltration A)` (general
`k` sibling of `invLimEval`). -/
noncomputable def invLimEvalGen (V : OpenNormalSubgroup G) :
    ↥(invLim (normFiltration A)) →+
      (↥(A.ρ.invariants) ⧸ normFiltration A V) :=
  (Pi.evalAddMonoidHom _ V).comp (invLim (normFiltration A)).subtype

omit [TotallyDisconnectedSpace G] in
@[simp]
theorem invLimEvalGen_apply (V : OpenNormalSubgroup G)
    (t : ↥(invLim (normFiltration A))) :
    invLimEvalGen A V t = t.1 V := rfl

/-- The `V`-component of the layer-transported section of a cone `s` over
`tateProfiniteDiagram A 0 ⋙ Gk`. -/
@[implicit_reducible]
private noncomputable def invLimSectionFunGen
    (s : CategoryTheory.Limits.Cone
      (tateProfiniteDiagram A 0 (le_refl 0) ⋙ forgetToAddCommGrp k))
    (x : s.pt) (V : OpenNormalSubgroup G) :
    ↥(A.ρ.invariants) ⧸ normFiltration A V :=
  (tateProfiniteLayerZeroIsoAddGen A V).hom ((s.π.app V) x)

omit [TotallyDisconnectedSpace G] in
private theorem invLimSectionFunGen_def
    (s : CategoryTheory.Limits.Cone
      (tateProfiniteDiagram A 0 (le_refl 0) ⋙ forgetToAddCommGrp k))
    (x : s.pt) (V : OpenNormalSubgroup G) :
    invLimSectionFunGen A s x V
      = (tateProfiniteLayerZeroIsoAddGen A V).hom ((s.π.app V) x) := rfl

-- Compatibility of `invLimSectionFunGen` along a *subgroup* inclusion `X ≤ Y`.
omit [TotallyDisconnectedSpace G] in
private theorem invLimSectionFunGen_forward
    (s : CategoryTheory.Limits.Cone
      (tateProfiniteDiagram A 0 (le_refl 0) ⋙ forgetToAddCommGrp k))
    (x : s.pt) {X Y : OpenNormalSubgroup G}
    (hXY : (X : Subgroup G) ≤ (Y : Subgroup G)) :
    QuotientAddGroup.map (normFiltration A X) (normFiltration A Y) (AddMonoidHom.id _)
        (by rw [AddSubgroup.comap_id]; exact normFiltration_mono A hXY)
        (invLimSectionFunGen A s x X) = invLimSectionFunGen A s x Y := by
  have htrans : (tateProfiniteTransition A hXY 0 (le_refl 0)) ((s.π.app X) x)
      = (s.π.app Y) x := by
    have hw := congrArg (fun m => m x) (s.w (homOfLE (show X ≤ Y from hXY)))
    exact hw
  have hc := layerZeroGen_compat_apply A hXY (invLimSectionFunGen A s x X)
  rw [show (tateProfiniteLayerZeroIsoAddGen A X).inv (invLimSectionFunGen A s x X)
        = (s.π.app X) x from
      (tateProfiniteLayerZeroIsoAddGen A X).hom_inv_id_apply ((s.π.app X) x),
    htrans] at hc
  exact hc.symm

/-- The explicit limit cone over `tateProfiniteDiagram A 0 ⋙ Gk` with cone point
`AddCommGrpCat.of (invLim (normFiltration A))` (general-`k` sibling of
`invLimCone`). -/
@[implicit_reducible]
private noncomputable def invLimConeGen :
    CategoryTheory.Limits.Cone
      (tateProfiniteDiagram A 0 (le_refl 0) ⋙ forgetToAddCommGrp k) where
  pt := AddCommGrpCat.of ↥(invLim (normFiltration A))
  π :=
    { app := fun V =>
        AddCommGrpCat.ofHom (invLimEvalGen A V) ≫ (tateProfiniteLayerZeroIsoAddGen A V).inv
      naturality := fun V U f => by
        refine AddCommGrpCat.hom_ext ?_
        refine DFunLike.ext _ _ (fun t => ?_)
        have hVU : (V : Subgroup G) ≤ (U : Subgroup G) := fun _ hx => (leOfHom f) hx
        have hmem : QuotientAddGroup.map (normFiltration A V) (normFiltration A U)
            (AddMonoidHom.id _)
            (by rw [AddSubgroup.comap_id]; exact normFiltration_mono A hVU) (t.1 V) = t.1 U :=
          t.2 V U (normFiltration_mono A hVU)
        have hc := layerZeroGen_compat_apply A hVU (t.1 V)
        rw [hmem] at hc
        have hc' := congrArg (fun z => (tateProfiniteLayerZeroIsoAddGen A U).inv z) hc
        rw [(tateProfiniteLayerZeroIsoAddGen A U).hom_inv_id_apply] at hc'
        exact hc'.symm }

-- Composition of the raw quotient transition maps cutting out `invLim` (general k).
omit [TotallyDisconnectedSpace G] in
private theorem qmap_compGen {a b c : OpenNormalSubgroup G}
    (hab : normFiltration A a ≤ normFiltration A b)
    (hbc : normFiltration A b ≤ normFiltration A c)
    (z : ↥(A.ρ.invariants) ⧸ normFiltration A a) :
    QuotientAddGroup.map (normFiltration A b) (normFiltration A c) (AddMonoidHom.id _)
        (by rw [AddSubgroup.comap_id]; exact hbc)
        (QuotientAddGroup.map (normFiltration A a) (normFiltration A b) (AddMonoidHom.id _)
          (by rw [AddSubgroup.comap_id]; exact hab) z)
      = QuotientAddGroup.map (normFiltration A a) (normFiltration A c) (AddMonoidHom.id _)
          (by rw [AddSubgroup.comap_id]; exact hab.trans hbc) z := by
  induction z using QuotientAddGroup.induction_on with
  | _ w => rfl

-- The layer-transported section of a cone `s` really lies in the inverse limit.
omit [TotallyDisconnectedSpace G] in
private theorem invLimSection_memGen
    (s : CategoryTheory.Limits.Cone
      (tateProfiniteDiagram A 0 (le_refl 0) ⋙ forgetToAddCommGrp k)) (x : s.pt) :
    (fun V => invLimSectionFunGen A s x V) ∈ invLim (normFiltration A) := by
  intro V U h
  have hWV : ((V ⊓ U : OpenNormalSubgroup G) : Subgroup G) ≤ (V : Subgroup G) :=
    fun _ hx => (inf_le_left : (V ⊓ U : OpenNormalSubgroup G) ≤ V) hx
  have hWU : ((V ⊓ U : OpenNormalSubgroup G) : Subgroup G) ≤ (U : Subgroup G) :=
    fun _ hx => (inf_le_right : (V ⊓ U : OpenNormalSubgroup G) ≤ U) hx
  change QuotientAddGroup.map (normFiltration A V) (normFiltration A U) (AddMonoidHom.id _) _
      (invLimSectionFunGen A s x V) = invLimSectionFunGen A s x U
  rw [← invLimSectionFunGen_forward A s x hWV,
    qmap_compGen A (normFiltration_mono A hWV) h]
  exact invLimSectionFunGen_forward A s x hWU

/-- The additive lift `s.pt →+ invLim (normFiltration A)` from a cone `s`. -/
private noncomputable def invLimLiftHomGen
    (s : CategoryTheory.Limits.Cone
      (tateProfiniteDiagram A 0 (le_refl 0) ⋙ forgetToAddCommGrp k)) :
    ↥s.pt →+ ↥(invLim (normFiltration A)) :=
  AddMonoidHom.mk'
    (fun x => ⟨fun V => invLimSectionFunGen A s x V, invLimSection_memGen A s x⟩)
    (fun x y => by
      apply Subtype.ext; funext V
      exact map_add ((tateProfiniteLayerZeroIsoAddGen A V).hom.hom.comp (s.π.app V).hom) x y)

/-- The cone `invLimConeGen` is a limit cone. -/
private noncomputable def invLimConeGenIsLimit :
    CategoryTheory.Limits.IsLimit (invLimConeGen A) where
  lift s := AddCommGrpCat.ofHom (invLimLiftHomGen A s)
  fac s V := by
    refine AddCommGrpCat.hom_ext ?_
    refine DFunLike.ext _ _ (fun x => ?_)
    exact (tateProfiniteLayerZeroIsoAddGen A V).hom_inv_id_apply ((s.π.app V) x)
  uniq s m hm := by
    refine AddCommGrpCat.hom_ext ?_
    refine DFunLike.ext _ _ (fun x => ?_)
    apply Subtype.ext
    funext V
    have hV : (tateProfiniteLayerZeroIsoAddGen A V).inv ((m x).1 V) = (s.π.app V) x :=
      congrArg (fun mm => mm x) (hm V)
    have hV' := congrArg (fun z => (tateProfiniteLayerZeroIsoAddGen A V).hom z) hV
    rw [(tateProfiniteLayerZeroIsoAddGen A V).inv_hom_id_apply] at hV'
    exact hV'

/-- **General-`k` inverse-limit presentation of `Ĥ⁰(G, A)`** (step (a) of
`profinite-cohom:topology` (ii)): as an additive group, the degree-`0` profinite
Tate group `tateProfinite A 0` is the concrete `invLim` of the norm filtration.
General-`k` sibling of `tateProfinite_zero_addEquiv_invLim`, built by descending
the categorical limit along `forget₂ (ModuleCat k) AddCommGrpCat` (which preserves
limits) and comparing to the explicit additive cone `invLimConeGen`.
-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex profinite-cohom:tate-profinite -/
@[implicit_reducible]
noncomputable def tateProfinite_zero_addEquiv_invLimGen :
    ↥(tateProfinite A 0) ≃+ ↥(invLim (normFiltration A)) :=
  ((forgetToAddCommGrp k).mapIso
        (CategoryTheory.eqToIso (tateProfinite_of_nonpos A 0 (le_refl 0))) ≪≫
      CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso
        (CategoryTheory.Limits.isLimitOfPreserves (forgetToAddCommGrp k)
          (CategoryTheory.Limits.limit.isLimit (tateProfiniteDiagram A 0 (le_refl 0))))
        (invLimConeGenIsLimit A)).addCommGroupIsoToAddEquiv

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **General-`k` compatibility of the deflation-limit leg with the inverse-limit
model.**  Under `tateProfinite_zero_addEquiv_invLimGen`, the degree-`0` projection
leg `tateProfiniteπ A 0 le_rfl U` composed with the per-layer identification
`tateProfiniteLayerZeroIsoAddGen A U` is *evaluation at `U`* of the compatible
family.  General-`k` sibling of `tateProfiniteπ_layerZeroIso_hom_apply`. -/
-- blueprint.tex profinite-cohom:topology (ii)
-- blueprint.tex profinite-cohom:tate-profinite
theorem tateProfiniteπ_layerZeroIsoGen_hom_apply (U : OpenNormalSubgroup G)
    (x : ↥(tateProfinite A 0)) :
    (tateProfiniteLayerZeroIsoAddGen A U).hom ((tateProfiniteπ A 0 (le_refl 0) U) x)
      = invLimEvalGen A U (tateProfinite_zero_addEquiv_invLimGen A x) := by
  set hLim1 := CategoryTheory.Limits.isLimitOfPreserves (forgetToAddCommGrp k)
    (CategoryTheory.Limits.limit.isLimit (tateProfiniteDiagram A 0 (le_refl 0))) with hL1
  set hLim2 := invLimConeGenIsLimit A with hL2
  set w := (forgetToAddCommGrp k).map
    (eqToHom (tateProfinite_of_nonpos A 0 (le_refl 0))) x with hw
  have hex : tateProfinite_zero_addEquiv_invLimGen A x
      = (CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso hLim1 hLim2).hom w := rfl
  have hcomp := congrArg (fun m => m w)
    (CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso_hom_comp hLim1 hLim2 U)
  simp only [CategoryTheory.comp_apply] at hcomp
  have hpi : ((forgetToAddCommGrp k).mapCone
        (CategoryTheory.Limits.limit.cone (tateProfiniteDiagram A 0 (le_refl 0)))).π.app U w
      = (tateProfiniteπ A 0 (le_refl 0) U) x := by
    rw [tateProfiniteπ, CategoryTheory.comp_apply]; rfl
  have hleg : (invLimConeGen A).π.app U
        ((CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso hLim1 hLim2).hom w)
      = (tateProfiniteLayerZeroIsoAddGen A U).inv
          (invLimEvalGen A U
            ((CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso hLim1 hLim2).hom w)) := rfl
  have hcomb : (tateProfiniteLayerZeroIsoAddGen A U).inv
        (invLimEvalGen A U
          ((CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso hLim1 hLim2).hom w))
      = (tateProfiniteπ A 0 (le_refl 0) U) x := by
    rw [← hleg, ← hpi]; exact hcomp
  rw [hex]
  have hfin := congrArg (fun z => (tateProfiniteLayerZeroIsoAddGen A U).hom z) hcomb
  rw [(tateProfiniteLayerZeroIsoAddGen A U).inv_hom_id_apply] at hfin
  exact hfin.symm

omit [TotallyDisconnectedSpace G] in
/-- **General-`k` kernel description of the deflation-limit leg at `U₀`.**  The leg
`tateProfiniteπ A 0 le_rfl U₀` kills exactly the compatible families whose
`U₀`-component lies in the norm subgroup `B_{U₀}`.  General-`k` sibling of
`tateProfiniteπ_zero_mem_ker_iff`. -/
-- blueprint.tex profinite-cohom:tate-les
-- blueprint.tex profinite-cohom:topology (ii)
theorem tateProfiniteπ_zero_mem_ker_iffGen (U₀ : OpenNormalSubgroup G)
    (x : ↥(tateProfinite A 0)) :
    x ∈ LinearMap.ker (tateProfiniteπ A 0 (le_refl 0) U₀).hom
      ↔ invLimEvalGen A U₀ (tateProfinite_zero_addEquiv_invLimGen A x) = 0 := by
  rw [LinearMap.mem_ker]
  have key := tateProfiniteπ_layerZeroIsoGen_hom_apply A U₀ x
  constructor
  · intro h
    have hcoe : (tateProfiniteπ A 0 (le_refl 0) U₀) x = 0 := h
    rw [← key, hcoe, map_zero]
  · intro h
    rw [h] at key
    have hz : (tateProfiniteπ A 0 (le_refl 0) U₀) x = 0 := by
      have hc := congrArg (tateProfiniteLayerZeroIsoAddGen A U₀).inv key
      rwa [(tateProfiniteLayerZeroIsoAddGen A U₀).hom_inv_id_apply, map_zero] at hc
    exact hz

end GeneralKLayerZeroIso

end CFT.ProfiniteCohomology
