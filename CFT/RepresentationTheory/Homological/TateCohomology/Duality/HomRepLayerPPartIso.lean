/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRepLayerSES

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimeToPTorsionVanish

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.Annihilation

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylow


/-!
# Part 10: the layerwise coefficient-side `p`-primary iso via the finite Tate LES

Core rung of Step 3 of the abstract duality theorem (blueprint.tex
`\label{dual:abstract}` (ii) Step 3, lines ~8574–8578).  Consuming the per-`U`
layer short exact sequence and the `Q_U`-killed-by-`n` bound from
`CFT/Duality/HomRepLayerSES.lean` (`dual-5-1-2-3-2-1`), this module feeds the
layer sequence into the **finite-group Tate long exact sequence** for each finite
layer `G ⧸ U` (`TateCohomology.tate_exact₁/₂`, the reuse over Mathlib's
`TateCohomology`), and shows the `Q_U`-terms drop out on `p`-primary components,
giving the layerwise `p`-primary isomorphism induced by `q*`.

## Main declarations (namespace `TateCohomology`)

* `TateCohomology.nsmul_tateCohomology_eq_zero_of_killedBy` — for a finite group `Γ`
  and `M : Rep ℤ Γ` killed by `n`, the finite Tate group `Ĥⁱ(Γ, M)` is killed by
  `n` (Tate functor additivity: `n • 𝟙 M = 0`, so `n • 𝟙 Ĥⁱ(Γ,M) = 0`).
* `TateCohomology.isTorsion_tateCohomology` — a finite-group Tate group is torsion
  (killed by `#Γ`).
* `TateCohomology.layerQ_tate_primaryComponent_eq_bot` — the `Q_U`-terms of the
  finite layer Tate LES have trivial `p`-part.
* `TateCohomology.layerPPrimaryQMap` — the `p`-primary restriction of the map
  `q*^U` induces on `Ĥⁱ(G/U, ·)`.
* `TateCohomology.layerPPrimaryQMap_injective` / `_surjective` — bijectivity of
  `layerPPrimaryQMap` from the finite Tate LES with the flanking `Q_U`-terms'
  `p`-part trivial.
* `TateCohomology.layerPPrimaryIso` — the per-`U`, per-degree layerwise `p`-primary
  isomorphism `Ĥⁱ(G/U, Hom(A/T_{p'},C)^U)(p) ≃+ Ĥⁱ(G/U, Hom(A,C)^U)(p)` induced
  by `q*`.

## Reuse

* `homRepLayerSES` / `homRepLayerSES_shortExact` / `layerQ` /
  `layerQ_exists_killedBy` (`CFT/Duality/HomRepLayerSES.lean`).
* `TateCohomology.exact₁` (Mathlib) / `TateCohomology.tate_exact₂` (the finite Tate LES around
  `Ĥⁱ(G/U, ·)`); `card_smul_tateCohomology` (`CFT/Foundations/Annihilation.lean`).
* `primaryComponentMap` / `exact_primaryComponentMap`
  (`CFT/ClassFormations/ProfinitePSylow.lean`); `primaryComponent_eq_bot_of_killedBy`
  (`CFT/Duality/PrimeToPTorsionVanish.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Representation
open TateCohomology ClassFieldTheory ContinuousCohomology

namespace TateCohomology

/-- Module-local `Fintype` from `Finite` (replaces the source's blanket
`attribute [local instance] Fintype.ofFinite`, which PORT_STANDARD.md rule 1 forbids;
same idiom as `CFT/Duality/ConcreteLayerDeflationNonpos.lean`). The finite Tate groups
`tateCohomology` over `Γ` and `G ⧸ U` need `Fintype`, the statements bind `Finite`. -/
noncomputable local instance instFintypeOfFiniteHomRepLayerPPartIso (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

section ExactHelpers

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- **Injectivity from exactness with a trivial source.** If `Function.Exact F Q`
and the domain of `F` is subsingleton, then `Q` is injective. -/
theorem injective_of_exact_subsingleton_left' (F : X →+ Y) (Q : Y →+ Z)
    (h : Function.Exact F Q) [Subsingleton X] : Function.Injective Q := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, hx⟩ := (h y).mp hy
  rw [← hx, Subsingleton.elim x 0, map_zero]

/-- **Surjectivity from exactness with a trivial subsequent target.** If
`Function.Exact Q D` and the codomain of `D` is subsingleton, then `Q` is
surjective. -/
theorem surjective_of_exact_subsingleton_right' (Q : X →+ Y) (D : Y →+ Z)
    (h : Function.Exact Q D) [Subsingleton Z] : Function.Surjective Q := fun y =>
  (h y).mp (Subsingleton.elim _ _)

end ExactHelpers

section FiniteTate

variable {Γ : Type} [Group Γ] [Finite Γ]

/-- **A finite-group Tate group is killed by any integer killing the coefficients.**
For `M : Rep ℤ Γ` (with `Γ` finite) killed by `n`, the finite Tate group
`Ĥⁱ(Γ, M)` is killed by `n`.  Proof: `n • 𝟙 M = 0` in `Rep ℤ Γ` (its underlying
map is `x ↦ n • x = 0`), and the additive Tate functor sends it to `n • 𝟙` on
`Ĥⁱ(Γ, M)`, which is therefore `0`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (Q_U-terms killed by n on finite Tate)
theorem nsmul_tateCohomology_eq_zero_of_killedBy (M : Rep ℤ Γ) {n : ℕ}
    (hkill : ∀ x : M, n • x = 0) (i : ℤ) (z : tateCohomology M i) :
    n • z = 0 := by
  -- `n • 𝟙 M = 0` as a morphism in `Rep ℤ Γ`, checked through the faithful,
  -- additive `forget₂ (Rep ℤ Γ) (ModuleCat ℤ)` to dodge the `Rep.hom_ext`
  -- `Module ℤ` diamond under the pinned `Rep.hV2`.
  have hzero : (n • 𝟙 M : M ⟶ M) = 0 := by
    apply (forget₂ (Rep ℤ Γ) (ModuleCat ℤ)).map_injective
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simpa using hkill x
  -- Additivity of the finite Tate functor: `Ĥⁱ(n • 𝟙 M) = n • 𝟙 Ĥⁱ(M)`.
  have : (tateCohomologyFunctor (R := ℤ) (G := Γ) i).Additive := by
    unfold tateCohomologyFunctor
    infer_instance
  have hmap : (tateCohomologyFunctor i).map (n • 𝟙 M)
      = n • 𝟙 (tateCohomology M i) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rw [hzero, Functor.map_zero] at hmap
  -- `hmap : (0 : Ĥⁱ ⟶ Ĥⁱ) = n • 𝟙 Ĥⁱ`; evaluate the endomorphism at `z`.
  have h2 := congrArg
    (fun m : tateCohomology M i ⟶ tateCohomology M i => m.hom z)
    hmap
  simpa using h2.symm

/-- **A finite-group Tate group is torsion** (killed by `#Γ`,
`card_smul_tateCohomology`). -/
-- blueprint.tex foundations:annihilation (Prop. 1.15): `#Γ` annihilates `Ĥⁱ(Γ, M)`
theorem isTorsion_tateCohomology (M : Rep ℤ Γ) (i : ℤ) :
    IsAddTorsion (tateCohomology M i) := fun z =>
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨Fintype.card Γ, Fintype.card_pos, card_smul_tateCohomology M i z⟩

end FiniteTate

section LayerIso

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

/-- The categorical middle-node `ShortComplex.Exact` in `ModuleCat ℤ` gives
`Function.Exact` of the underlying additive maps. -/
private theorem exact_bridge {M N P : ModuleCat.{0} ℤ} (f : M ⟶ N) (g : N ⟶ P)
    (hz : f ≫ g = 0) (hE : (ShortComplex.mk f g hz).Exact) :
    Function.Exact f.hom.toAddMonoidHom g.hom.toAddMonoidHom :=
  (LinearMap.exact_iff).mpr (ShortComplex.Exact.moduleCat_range_eq_ker hE).symm

omit [TotallyDisconnectedSpace G] in
/-- **The `Q_U`-terms have trivial `p`-part.** `Q_U` is killed by the prime-to-`p`
integer `n` (`layerQ_exists_killedBy`), hence so is `Ĥⁱ(G/U, Q_U)`
(`nsmul_tateCohomology_eq_zero_of_killedBy`), so its `p`-primary component is
trivial (`primaryComponent_eq_bot_of_killedBy`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (Q_U-terms drop out on p-primary components)
theorem layerQ_tate_primaryComponent_eq_bot [Module.Finite ℤ A.V]
    (U : OpenNormalSubgroup G) [Finite (G ⧸ (U : Subgroup G))] (i : ℤ) :
    AddCommGroup.primaryComponent (tateCohomology (layerQ p hp A C U) i) p = ⊥ := by
  obtain ⟨n, hn0, hnp, hkill⟩ := layerQ_exists_killedBy p hp A C U
  exact primaryComponent_eq_bot_of_killedBy hp hn0 hnp
    (fun z => nsmul_tateCohomology_eq_zero_of_killedBy (layerQ p hp A C U) hkill i z)

/-- The additive map `q*^U : Ĥⁱ(G/U, Hom(A/T_{p'},C)^U) →+ Ĥⁱ(G/U, Hom(A,C)^U)`
underlying the finite Tate functoriality of the layer map `q*^U`, restricted to
`p`-primary components. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q*` on p-parts, finite layer)
@[implicit_reducible]
noncomputable def layerPPrimaryQMap (U : OpenNormalSubgroup G)
    [Finite (G ⧸ (U : Subgroup G))] (i : ℤ) :
    AddCommGroup.primaryComponent
        (tateCohomology (homRepLayerSES p hp A C U).X₁ i) p →+
      AddCommGroup.primaryComponent
        (tateCohomology (homRepLayerSES p hp A C U).X₂ i) p :=
  primaryComponentMap
    ((tateCohomologyFunctor i).map
      (homRepLayerSES p hp A C U).f).hom.toAddMonoidHom p

omit [TotallyDisconnectedSpace G] in
/-- **Injectivity of `q*^U` on `p`-primary components.** Exactness of the finite
Tate LES at `Ĥⁱ(G/U, Hom(A/T_{p'},C)^U)` (`TateCohomology.exact₁` at degree `i-1`) reads
`Ĥⁱ⁻¹(G/U, Q_U) --δ--> Ĥⁱ(G/U, Hom(A/T_{p'},C)^U) --q*--> Ĥⁱ(G/U, Hom(A,C)^U)`; the
source of `δ` is `Ĥⁱ⁻¹(G/U, Q_U)`, whose `p`-part is trivial
(`layerQ_tate_primaryComponent_eq_bot`), so `q*` is injective on `p`-parts. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q*` injective on p-parts, finite layer)
theorem layerPPrimaryQMap_injective [Module.Finite ℤ A.V]
    (U : OpenNormalSubgroup G) [Finite (G ⧸ (U : Subgroup G))] (i : ℤ) :
    Function.Injective (layerPPrimaryQMap p hp A C U i) := by
  -- Work at degree `i = n + 1` so the `TateCohomology.exact₁` spot lands on the map at `i`.
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, i = n + 1 := ⟨i - 1, by ring⟩
  have hSE : (homRepLayerSES p hp A C U).ShortExact := homRepLayerSES_shortExact p hp A C U
  -- `Function.Exact δ q*` on the underlying additive groups at spot `Ĥⁿ⁺¹(X₁)`.
  have hexact := exact_bridge _ _ _ (TateCohomology.exact₁ hSE n)
  -- Pass to `p`-primary components (source `Ĥⁿ(X₃) = Ĥⁿ(Q_U)` is torsion).
  have hpexact := exact_primaryComponentMap
    (isTorsion_tateCohomology (homRepLayerSES p hp A C U).X₃ n) hp _ _ hexact
  -- The source `p`-primary component `primaryComponent (Ĥⁿ(Q_U)) p` is `⊥`.
  have : Subsingleton (AddCommGroup.primaryComponent
      (tateCohomology (homRepLayerSES p hp A C U).X₃ n) p) := by
    rw [show (homRepLayerSES p hp A C U).X₃ = layerQ p hp A C U from rfl,
      layerQ_tate_primaryComponent_eq_bot p hp A C U n]
    infer_instance
  exact injective_of_exact_subsingleton_left' _ _ hpexact

omit [TotallyDisconnectedSpace G] in
/-- **Surjectivity of `q*^U` on `p`-primary components.** Exactness of the finite
Tate LES at `Ĥⁱ(G/U, Hom(A,C)^U)` (`tate_exact₂` at degree `i`) reads
`Ĥⁱ(G/U, Hom(A/T_{p'},C)^U) --q*--> Ĥⁱ(G/U, Hom(A,C)^U) --g--> Ĥⁱ(G/U, Q_U)`; the
target of `g` is `Ĥⁱ(G/U, Q_U)`, whose `p`-part is trivial
(`layerQ_tate_primaryComponent_eq_bot`), so `q*` is surjective on `p`-parts. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q*` surjective on p-parts, finite layer)
theorem layerPPrimaryQMap_surjective [Module.Finite ℤ A.V]
    (U : OpenNormalSubgroup G) [Finite (G ⧸ (U : Subgroup G))] (i : ℤ) :
    Function.Surjective (layerPPrimaryQMap p hp A C U i) := by
  have hSE : (homRepLayerSES p hp A C U).ShortExact := homRepLayerSES_shortExact p hp A C U
  -- `Function.Exact q* g` on the underlying additive groups at spot `Ĥⁱ(X₂)`.
  have hexact := exact_bridge _ _ _ (tate_exact₂ hSE i)
  -- Pass to `p`-primary components (source `Ĥⁱ(X₁)` is torsion).
  have hpexact := exact_primaryComponentMap
    (isTorsion_tateCohomology (homRepLayerSES p hp A C U).X₁ i) hp _ _ hexact
  -- The target `p`-primary component `primaryComponent (Ĥⁱ(Q_U)) p` is `⊥`.
  have : Subsingleton (AddCommGroup.primaryComponent
      (tateCohomology (homRepLayerSES p hp A C U).X₃ i) p) := by
    rw [show (homRepLayerSES p hp A C U).X₃ = layerQ p hp A C U from rfl,
      layerQ_tate_primaryComponent_eq_bot p hp A C U i]
    infer_instance
  exact surjective_of_exact_subsingleton_right' _ _ hpexact

/-- **The layerwise coefficient-side `p`-primary isomorphism induced by `q*`.**
For a finitely generated `A : Rep ℤ G`, a prime `p`, every open normal `U` with
`G ⧸ U` finite, and every degree `i : ℤ`, the layer map `q*^U` induces a
`p`-primary isomorphism
`Ĥⁱ(G/U, Hom(A/T_{p'},C)^U)(p) ≃+ Ĥⁱ(G/U, Hom(A,C)^U)(p)`, packaged as an
`AddEquiv` from the bijective `layerPPrimaryQMap` via `AddEquiv.ofBijective`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (layerwise coefficient-side p-primary iso)
noncomputable def layerPPrimaryIso [Module.Finite ℤ A.V]
    (U : OpenNormalSubgroup G) [Finite (G ⧸ (U : Subgroup G))] (i : ℤ) :
    AddCommGroup.primaryComponent
        (tateCohomology (homRepLayerSES p hp A C U).X₁ i) p ≃+
      AddCommGroup.primaryComponent
        (tateCohomology (homRepLayerSES p hp A C U).X₂ i) p :=
  AddEquiv.ofBijective (layerPPrimaryQMap p hp A C U i)
    ⟨layerPPrimaryQMap_injective p hp A C U i,
     layerPPrimaryQMap_surjective p hp A C U i⟩

end LayerIso

end TateCohomology
