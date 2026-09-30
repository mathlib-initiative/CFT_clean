/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-6-1; operator STANDING
-- generalization commit 2343add70): this file is in the irreducible Tate-norm defeq cone
-- anchored by the kept-[Fintype] Foundations bridges CompleteResolutionTateBridge{Zero,NegOne};
-- migrating it to [Finite]+ofFinite breaks those defeq consumers in-session (machine-checked
-- 2026, TateCohomologyZero->CompleteResolutionTateBridgeZero:93,185). Collected by -6-4/-10 sweep.
import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
import Mathlib.RepresentationTheory.Invariants
import CFT.ProfiniteCohomology.Homology

/-!
# Part 7: Degree-0 Tate cohomology presentation `Ĥ⁰(G, A) ≅ A^G / N_G A`

Mathlib's `TateCohomology` package exposes `isoGroupCohomology` (degrees
`n ≥ 1`) and `isoGroupHomology` (`Ĥ^{-n-1} ≅ Hₙ`, `n ≥ 1`) but **not** the
degree-`0` presentation. This module supplies it as a thin, well-namespaced
`build` node — analogous to `CFT/ProfiniteCohomology/ModifiedHomologyZero.lean`
— needed by the degree-`0` clause of the deflation statement
(`profinite-cohom:deflation` (ii)).

Throughout `G` is finite.

## Nodes

* `CFT.ProfiniteCohomology.tateCohomologyZeroIso A` — the presentation iso
  `Ĥ⁰(G, A) ≅ A^G / N_G A`, where `A^G = A.ρ.invariants` and
  `N_G A = normSubmodule A` is the image of the norm endomorphism (which lands in
  `A^G`, so `N_G A ⊆ A^G`). Concretely `Ĥ⁰(G, A)` is the homology of
  `tateComplex` at `0`, i.e. `ker(d₀₁)/im(tateNorm) = A^G / N_G A`.
  -- blueprint.tex profinite-cohom:deflation (ii) (Ĥ⁰(G,A) ≅ A^G / N_G A)

* `CFT.ProfiniteCohomology.tateZeroπ A` — the canonical surjection
  `A^G ↠ Ĥ⁰(G, A)` (i.e. `A^G → A^G/N_G A ≅ Ĥ⁰`), with a surjectivity API and the
  compatibility `tateZeroπ ≫ tateCohomologyZeroIso.hom = Submodule.mkQ …`.

## Reuse

The norm map is `Representation.norm` (`Mathlib/RepresentationTheory/Basic.lean`),
the invariants `A^G` are `Representation.invariants`
(`Mathlib/RepresentationTheory/Invariants.lean`). The degree-`0` slice of the
Tate complex is built from `Rep.tateNorm` and the degree-`0` group-cohomology
differential `groupCohomology.d₀₁`, whose kernel is `A^G` (`shortComplexH0`).
-/

open CategoryTheory groupCohomology groupHomology

namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- The norm endomorphism `N_G = ∑_{g} ρ g` of `A`, corestricted to the
invariants `A^G`: for every `x`, `N_G x` is `G`-invariant by
`Representation.self_norm_apply`. -/
-- blueprint.tex profinite-cohom:deflation (ii) (N_G : A → A^G)
noncomputable def tateNormToInvariants (A : Rep k G) : A.V →ₗ[k] A.ρ.invariants :=
  LinearMap.codRestrict A.ρ.invariants (Representation.norm A.ρ)
    (fun x g => Representation.self_norm_apply A.ρ g x)

/-- The norm submodule `N_G A ⊆ A^G`: the image of the norm endomorphism, viewed
inside the invariants `A^G` via `tateNormToInvariants`. -/
-- blueprint.tex profinite-cohom:deflation (ii) (N_G A ⊆ A^G)
noncomputable def normSubmodule (A : Rep k G) : Submodule k A.ρ.invariants :=
  LinearMap.range (tateNormToInvariants A)

/-- The short complex `A --N_G--> A --d₀₁--> (G → A)` whose homology at the middle
is `A^G / N_G A`: the incoming map is the norm `N_G` (`Rep.norm`), the outgoing
map is the degree-`0` cohomology differential `d₀₁` (kernel `A^G`); the composite
vanishes by `Rep.norm_comp_d_eq_zero`. This is the degree-`0` slice of the Tate
complex transported along `chainsIso₀`/`cochainsIso₀`/`cochainsIso₁` (see
`tateComplexScZeroIso`). -/
-- blueprint.tex profinite-cohom:deflation (ii) (Ĥ⁰ slice: A^G / N_G A)
noncomputable def normShortComplexZero (A : Rep k G) : ShortComplex (ModuleCat k) :=
  ShortComplex.mk A.norm.toModuleCatHom (d₀₁ A) (Rep.norm_comp_d_eq_zero A)

/-- The degree-`0` short complex of the Tate complex,
`(tateComplex A).sc' (-1) 0 1`, is isomorphic to `normShortComplexZero A` via
`chainsIso₀`, `cochainsIso₀`, `cochainsIso₁`: the incoming square unfolds
`Rep.tateNorm` and the outgoing square is `comp_d₀₁_eq`. -/
noncomputable def tateComplexScZeroIso (A : Rep k G) :
    (tateComplex A).sc' (-1) 0 1 ≅ normShortComplexZero A :=
  ShortComplex.isoMk (chainsIso₀ A) (cochainsIso₀ A) (cochainsIso₁ A)
    (by
      change (chainsIso₀ A).hom ≫ A.norm.toModuleCatHom
        = Rep.tateNorm A ≫ (cochainsIso₀ A).hom
      simp [Rep.tateNorm])
    (by
      dsimp only [normShortComplexZero, HomologicalComplex.sc',
        HomologicalComplex.shortComplexFunctor', tateComplex,
        CochainComplex.ConnectData.cochainComplex, CochainComplex.ConnectData.d_zero_one,
        CochainComplex.ConnectData.X_zero]
      exact comp_d₀₁_eq A)

omit [Fintype G] in
/-- The invariants `A^G` are exactly `ker(d₀₁)`: the degree-`0` cohomology short
complex `A^G ↪ A --d₀₁--> (G → A)` is exact (`shortComplexH0_exact`) with mono
first map. -/
theorem invariants_eq_ker_d₀₁ (A : Rep k G) :
    A.ρ.invariants = LinearMap.ker (d₀₁ A).hom := by
  exact (groupCohomology.d₀₁_ker_eq_invariants A).symm

/-- Under the identification `A^G = ker(d₀₁)`, the norm submodule `N_G A` maps to
the boundaries `range(moduleCatToCycles)` of `normShortComplexZero A`: both are
the image of the norm endomorphism corestricted to the (equal) submodules. -/
theorem normSubmodule_map_ofEq (A : Rep k G) :
    (normSubmodule A).map
        (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ A)).toLinearMap =
      LinearMap.range (normShortComplexZero A).moduleCatToCycles := by
  rw [normSubmodule, ← LinearMap.range_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The degree-`0` Tate presentation `A^G / N_G A ≅ Ĥ⁰(G, A) = H^0(tateComplex A)`
of `profinite-cohom:deflation` (ii): `Ĥ⁰(G, A)` is `ker(d₀₁)/im(tateNorm)`, which
under `A^G = ker(d₀₁)` (`invariants_eq_ker_d₀₁`) and `N_G A = im(tateNorm)`
(`normSubmodule_map_ofEq`) is `A^G / N_G A`. -/
-- blueprint.tex profinite-cohom:deflation (ii) (Ĥ⁰(G,A) ≅ A^G / N_G A)
noncomputable def tateCohomologyZeroIso (A : Rep k G) :
    (tateCohomologyFunctor 0).obj A ≅
      ModuleCat.of k (A.ρ.invariants ⧸ normSubmodule A) :=
  ((tateComplex A).homologyIsoSc' (-1) 0 1 (by simp) (by simp)) ≪≫
    ShortComplex.homologyMapIso (tateComplexScZeroIso A) ≪≫
      (normShortComplexZero A).moduleCatHomologyIso ≪≫
        (Submodule.Quotient.equiv _ _
          (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ A))
          (normSubmodule_map_ofEq A)).symm.toModuleIso

/-- The canonical surjection `A^G ↠ Ĥ⁰(G, A)`: the quotient map
`A^G → A^G/N_G A` followed by the presentation iso `A^G/N_G A ≅ Ĥ⁰(G, A)`. This
lets consumers push elements of `A^G` into `Ĥ⁰(G, A)`. -/
-- blueprint.tex profinite-cohom:deflation (ii) (A^G ↠ Ĥ⁰(G,A))
noncomputable def tateZeroπ (A : Rep k G) :
    ModuleCat.of k A.ρ.invariants ⟶ (tateCohomologyFunctor 0).obj A :=
  ModuleCat.ofHom (Submodule.mkQ (normSubmodule A)) ≫ (tateCohomologyZeroIso A).inv

/-!
The six definitions above are transparent wrappers — `LinearMap.codRestrict` of the norm,
its `LinearMap.range`, a `ShortComplex.mk` of two known maps, a `ShortComplex.isoMk` of three
known presentation isos, a `≪≫`-relabelling of four presentation isos, and a composite
`mkQ ≫ iso.inv`.  Their consumers (here and in
`TateCohomologyZeroCoind`) have to see through them, so they are tagged
`implicit_reducible`: the seam is removed at the definition (PORT_STANDARD.md §3 rule 2)
rather than declared at every consumer.  The attribute is applied post hoc, not as an
`@[...]` prefix, so the declaration headers stay byte-identical to `port-source`.
-/
attribute [implicit_reducible]
  tateNormToInvariants normSubmodule normShortComplexZero tateComplexScZeroIso
  tateCohomologyZeroIso tateZeroπ

/-- Compatibility: `tateZeroπ` followed by the presentation iso is the quotient
projection `A^G → A^G/N_G A`. -/
@[simp]
theorem tateZeroπ_comp_tateCohomologyZeroIso_hom (A : Rep k G) :
    tateZeroπ A ≫ (tateCohomologyZeroIso A).hom =
      ModuleCat.ofHom (Submodule.mkQ (normSubmodule A)) := by
  simp [tateZeroπ]

/-- The canonical surjection `A^G ↠ Ĥ⁰(G, A)` is surjective. -/
theorem tateZeroπ_surjective (A : Rep k G) : Function.Surjective (tateZeroπ A) := by
  simp only [tateZeroπ, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso (tateCohomologyZeroIso A).inv).2.comp
    (Submodule.mkQ_surjective _)

-- The marker is load-bearing and Mathlib-grade: the statement composes
-- `moduleCatHomologyIso` (target `moduleCatLeftHomologyData.H`) with a map out of
-- `LinearMap.ker _ ⧸ LinearMap.range _`, which agree only after unfolding Mathlib's
-- `ShortComplex.moduleCatLeftHomologyData` (annotation
-- `…::homologyMap_normShortComplexZero_comp_presentation`, `cause: upstream`).
set_option backward.isDefEq.respectTransparency false in
/-- **Presentation of a map of degree-`0` norm short complexes.**  A map
`ψ : normShortComplexZero A ⟶ normShortComplexZero B` whose middle component restricts to the
invariants map `f : A^G → B^{G'}` (`hψ`) induces, on the invariants/norm presentations
`A^G / N_G A` and `B^{G'} / N_{G'} B` of the two homologies (`moduleCatHomologyIso` followed by the
`Submodule.Quotient.equiv` of `invariants_eq_ker_d₀₁`/`normSubmodule_map_ofEq`, the last two
factors of `tateCohomologyZeroIso`), the map `Submodule.mapQ … f`.

This is the reusable half of every degree-`0` "homology map in the invariants-quotient
presentation" computation: it builds the `ShortComplex.LeftHomologyMapData` of `ψ` on the two
module presentations and commutes it past the presentation isos. -/
theorem homologyMap_normShortComplexZero_comp_presentation {G' : Type u} [Group G'] [Fintype G']
    {A : Rep k G} {B : Rep k G'} (ψ : normShortComplexZero A ⟶ normShortComplexZero B)
    (f : A.ρ.invariants →ₗ[k] B.ρ.invariants)
    (hf : normSubmodule A ≤ (normSubmodule B).comap f)
    (hψ : ∀ x : A.ρ.invariants, ψ.τ₂.hom x.1 = (f x).1) :
    ShortComplex.homologyMap ψ ≫ (normShortComplexZero B).moduleCatHomologyIso.hom ≫
        (Submodule.Quotient.equiv (normSubmodule B)
          (LinearMap.range (normShortComplexZero B).moduleCatToCycles)
          (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ B))
          (normSubmodule_map_ofEq B)).symm.toModuleIso.hom =
      (normShortComplexZero A).moduleCatHomologyIso.hom ≫
        (Submodule.Quotient.equiv (normSubmodule A)
          (LinearMap.range (normShortComplexZero A).moduleCatToCycles)
          (LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ A))
          (normSubmodule_map_ofEq A)).symm.toModuleIso.hom ≫
        ModuleCat.ofHom (Submodule.mapQ (normSubmodule A) (normSubmodule B) f hf) := by
  -- `ψ.τ₂` carries the cycles `ker d₀₁ = A^G` to the cycles `ker d₀₁ = B^{G'}`.
  have hker : ∀ x ∈ LinearMap.ker (normShortComplexZero A).g.hom,
      ψ.τ₂.hom x ∈ LinearMap.ker (normShortComplexZero B).g.hom := by
    intro x hx
    have hxinv : x ∈ A.ρ.invariants := by rw [invariants_eq_ker_d₀₁ A]; exact hx
    have hmem : ψ.τ₂.hom x ∈ B.ρ.invariants := by rw [hψ ⟨x, hxinv⟩]; exact (f ⟨x, hxinv⟩).2
    rw [invariants_eq_ker_d₀₁ B] at hmem; exact hmem
  -- The induced map on cycles, and its compatibility with the boundaries.
  set fK : LinearMap.ker (normShortComplexZero A).g.hom →ₗ[k]
      LinearMap.ker (normShortComplexZero B).g.hom :=
    LinearMap.codRestrict _ (ψ.τ₂.hom.comp (LinearMap.ker (normShortComplexZero A).g.hom).subtype)
      (fun x => hker x.1 x.2)
  have hrange : LinearMap.range (normShortComplexZero A).moduleCatToCycles ≤
      Submodule.comap fK (LinearMap.range (normShortComplexZero B).moduleCatToCycles) := by
    rintro c ⟨y, rfl⟩
    obtain ⟨w, hw⟩ := hf ⟨y, rfl⟩
    refine ⟨w, Subtype.ext ?_⟩
    have hwv := congrArg Subtype.val hw
    rw [← hψ] at hwv
    exact hwv
  -- The left-homology map data of `ψ` on the module presentations.
  let γ : ShortComplex.LeftHomologyMapData ψ (normShortComplexZero A).moduleCatLeftHomologyData
      (normShortComplexZero B).moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom fK
      φH := ModuleCat.ofHom (Submodule.mapQ _ _ fK hrange)
      commi := by apply ModuleCat.hom_ext; ext x; rfl
      commf' := by
        apply ModuleCat.hom_ext
        ext y
        apply Subtype.ext
        change ψ.τ₂.hom ((normShortComplexZero A).f.hom y)
          = (normShortComplexZero B).f.hom (ψ.τ₁.hom y)
        exact congr($(ψ.comm₁₂) y).symm
      commπ := by
        apply ModuleCat.hom_ext
        ext x
        rfl }
  -- `moduleCatHomologyIso` is Mathlib's name for `moduleCatLeftHomologyData.homologyIso`.
  have sq : ShortComplex.homologyMap ψ ≫ (normShortComplexZero B).moduleCatHomologyIso.hom
      = (normShortComplexZero A).moduleCatHomologyIso.hom ≫ γ.φH :=
    γ.homologyMap_comm
  rw [← Category.assoc, sq, Category.assoc]
  congr 1
  apply ModuleCat.hom_ext
  apply Submodule.linearMap_qext
  ext x
  exact congrArg (Submodule.Quotient.mk (p := normSubmodule B)) (Subtype.ext
    (hψ ((LinearEquiv.ofEq _ _ (invariants_eq_ker_d₀₁ A)).symm x)))
end CFT.ProfiniteCohomology
