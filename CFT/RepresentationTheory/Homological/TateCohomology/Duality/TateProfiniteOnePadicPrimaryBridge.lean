/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TorsionTensorPadic

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual

public import CFT.RepresentationTheory.Homological.ContCohomology.TateConnecting

public import CFT.RepresentationTheory.Homological.ContCohomology.TateLES


/-!
# The degree-`1` `p`-adic ↔ `primaryComponent` bridge `Ĥ¹(G,A)(p) ≅ Ĥ¹(G,A) ⊗ ℤ_p`

For a finitely generated **discrete** `A : Rep ℤ G` (`G` compact profinite) and a
prime `p`, this module specializes the reusable abstract torsion bridge
`TateCohomology.torsionTensorPadicEquiv` (`X ⊗ ℤ_p ≅ X(p)` for torsion `X`,
`CFT/Duality/TorsionTensorPadic.lean`) to the degree-`1` profinite Tate group,
which is torsion outright (`isTorsion_tateProfinite_general A (le_refl 1)`).  The
identification is therefore **`hp`-free** — unlike the degree-`0` `p`-Sylow bridge
`tateProfiniteZeroPSylow_padic_bridge`, which genuinely needs `p^∞ ∣ #G`.

## Main declarations

* `TateCohomology.tateProfinitePadicOnePrimary_addEquiv` — the additive isomorphism
  `↥(tateProfinitePadic A p 1) ≃+ ↥(AddCommGroup.primaryComponent (TateDisc A 1) p)`
  transporting `torsionTensorPadicEquiv` along the carrier identifications.
* `TateCohomology.tateProfinitePadicOnePrimary_addEquiv_naturality` — the naturality
  square against a coefficient map `f : A ⟶ B`, relating `ρ_* =
  tateProfinitePadicMap` (in the `⊗ ℤ_p` world) to `primaryComponentMap ρ_*` (in
  the discrete-torsion world).
-/

@[expose] public section

-- blueprint.tex profinite-cohom:topology (Ĥ¹(G,A)(p) ≅ Ĥ¹(G,A) ⊗ ℤ_p, torsion degree)
-- blueprint.tex cf:tate-les-lc (p-primary component functor on torsion groups)

open CategoryTheory
open scoped TensorProduct
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A B : Rep ℤ G) (p : ℕ) [Fact p.Prime]

/-- Transport the identity along the (unique, `AddCommMonoid.subsingletonIntModule`)
`ℤ`-module structures on an abelian group `M`: the additively-trivial `ℤ`-linear
equivalence from `M` with an arbitrary `Module ℤ M` instance `inst` to `M` with
the canonical `AddCommGroup.toIntModule`.  Used to align the second tensor factor
of the `tateProfinitePadic` carrier (which carries the `ModuleCat` `.isModule`
structure) with the abstract `torsionTensorPadicEquiv` (stated over
`AddCommGroup.toIntModule`). -/
noncomputable def tensorRightModCast (N : Type*) [AddCommGroup N] (m₁ m₂ : Module ℤ N) :
    (@TensorProduct ℤ _ ℤ_[p] N _ _ _ m₁) ≃+ (@TensorProduct ℤ _ ℤ_[p] N _ _ _ m₂) :=
  -- `TensorProduct.congr` of the identity on `ℤ_[p]` and the identity of `N` read as an
  -- `m₁ → m₂` `ℤ`-linear equivalence (`AddEquiv.toIntLinearEquiv` takes both module
  -- structures implicitly); no cast along `Subsingleton.elim m₁ m₂`, so `_tmul` is `rfl`.
  (@TensorProduct.congr ℤ ℤ _ _ (RingHom.id ℤ) ℤ_[p] N ℤ_[p] N _ _ _ _ _ m₁ _ m₂
    (RingHom.id ℤ) _ _ (LinearEquiv.refl ℤ ℤ_[p])
    ((AddEquiv.refl N).toIntLinearEquiv (modM := m₁) (modM₂ := m₂))).toAddEquiv

@[simp]
theorem tensorRightModCast_tmul (N : Type*) [AddCommGroup N] (m₁ m₂ : Module ℤ N)
    (a : ℤ_[p]) (x : N) :
    tensorRightModCast p N m₁ m₂ (@TensorProduct.tmul ℤ _ ℤ_[p] N _ _ _ m₁ a x)
      = @TensorProduct.tmul ℤ _ ℤ_[p] N _ _ _ m₂ a x :=
  rfl

@[simp]
theorem tensorRightModCast_symm_tmul (N : Type*) [AddCommGroup N] (m₁ m₂ : Module ℤ N)
    (a : ℤ_[p]) (x : N) :
    (tensorRightModCast p N m₁ m₂).symm (@TensorProduct.tmul ℤ _ ℤ_[p] N _ _ _ m₂ a x)
      = @TensorProduct.tmul ℤ _ ℤ_[p] N _ _ _ m₁ a x :=
  rfl

/-- **The carrier bridge.** The `p`-adic Tate target `tateProfinitePadic A p 1`
has carrier `TensorProduct ℤ ((restrictScalars (Int.castRingHom ℤ_[p])).obj
(of ℤ_[p] ℤ_[p])) ↥(tateProfinite A 1)` (`tateProfinitePadic_def` +
`ModuleCat.extendScalars`).  This is the additive equivalence transporting the
`ℤ_[p]` factor from the `restrictScalars` `Module ℤ` structure to the plain one,
i.e. identifying it with `ℤ_[p] ⊗[ℤ] ↥(tateProfinite A 1)` (the source of the
abstract bridge).  Mirrors `padicZeroTensorBridge`
(`CFT/ClassFormations/TateProfiniteZeroPadicBridge.lean`). -/
noncomputable def tateProfinitePadicOneCarrierEquiv :
    ↥(tateProfinitePadic A p 1) ≃+
      (@TensorProduct ℤ _ ℤ_[p] ↥(tateProfinite A 1) _ _ _
        (AddCommGroup.toIntModule ↥(tateProfinite A 1))) :=
  ((TensorProduct.congr
    (show ((ModuleCat.restrictScalars (Int.castRingHom ℤ_[p])).obj
            (ModuleCat.of ℤ_[p] ℤ_[p])) ≃ₗ[ℤ] ℤ_[p]
      from AddEquiv.toIntLinearEquiv (AddEquiv.refl ℤ_[p]))
    (LinearEquiv.refl ℤ ↥(tateProfinite A 1))).toAddEquiv).trans
      (tensorRightModCast p ↥(tateProfinite A 1) (tateProfinite A 1).isModule
        (AddCommGroup.toIntModule _))

omit [TotallyDisconnectedSpace G] in
/-- The carrier bridge is the identity on simple tensors (transporting only the
`ℤ`-module bookkeeping on the two factors). -/
@[simp]
theorem tateProfinitePadicOneCarrierEquiv_tmul (C : Rep ℤ G) (s : ℤ_[p])
    (x : ↥(tateProfinite C 1)) :
    tateProfinitePadicOneCarrierEquiv C p (s ⊗ₜ[ℤ] x : ↥(tateProfinitePadic C p 1))
      = @TensorProduct.tmul ℤ _ ℤ_[p] ↥(tateProfinite C 1) _ _ _
          (AddCommGroup.toIntModule _) s x :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- The inverse carrier bridge on simple tensors. -/
@[simp]
theorem tateProfinitePadicOneCarrierEquiv_symm_tmul (C : Rep ℤ G) (s : ℤ_[p])
    (x : ↥(tateProfinite C 1)) :
    (tateProfinitePadicOneCarrierEquiv C p).symm
        (@TensorProduct.tmul ℤ _ ℤ_[p] ↥(tateProfinite C 1) _ _ _
          (AddCommGroup.toIntModule _) s x)
      = (s ⊗ₜ[ℤ] x : ↥(tateProfinitePadic C p 1)) := by
  apply (tateProfinitePadicOneCarrierEquiv C p).injective
  rw [AddEquiv.apply_symm_apply, tateProfinitePadicOneCarrierEquiv_tmul]

/-- **The degree-`1` `p`-adic ↔ `primaryComponent` bridge**
(`profinite-cohom:topology`): for a finitely generated discrete `A` and a prime
`p`, the additive isomorphism
`↥(tateProfinitePadic A p 1) ≃+ ↥(AddCommGroup.primaryComponent (TateDisc A 1) p)`,
`hp`-free.  Transport of the abstract torsion bridge
`torsionTensorPadicEquiv` along the carrier bridge, using that
`tateProfinite A 1` is torsion (`isTorsion_tateProfinite_general A (le_refl 1)`)
and `TateDisc A 1 = ↥(tateProfinite A 1)`. -/
-- blueprint.tex profinite-cohom:topology (Ĥ¹(G,A)(p) ≅ Ĥ¹(G,A) ⊗ ℤ_p, torsion degree)
noncomputable def tateProfinitePadicOnePrimary_addEquiv :
    ↥(tateProfinitePadic A p 1) ≃+ ↥(AddCommGroup.primaryComponent (TateDisc A 1) p) :=
  -- `TateDisc A 1` is `↥(tateProfinite A 1)` (`@[implicit_reducible]` type synonym).
  (tateProfinitePadicOneCarrierEquiv A p).trans
    (torsionTensorPadicEquiv ↥(tateProfinite A 1)
      (isTorsion_tateProfinite_general A (le_refl (1 : ℤ))) p)

omit [TotallyDisconnectedSpace G] in
/-- The degree-`1` `p`-adic bridge is the carrier bridge followed by the torsion
bridge `torsionTensorPadicEquiv`: the API consumers use instead of unfolding. -/
theorem tateProfinitePadicOnePrimary_addEquiv_apply (z : ↥(tateProfinitePadic A p 1)) :
    tateProfinitePadicOnePrimary_addEquiv A p z
      = torsionTensorPadicEquiv ↥(tateProfinite A 1)
          (isTorsion_tateProfinite_general A (le_refl (1 : ℤ))) p
          (tateProfinitePadicOneCarrierEquiv A p z) :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Naturality of the degree-`1` `p`-adic bridge against coefficient maps.**
For `f : A ⟶ B`, the bridge intertwines `ρ_* = tateProfinitePadicMap A B f p 1`
(in the `⊗ ℤ_p` world) with `primaryComponentMap ρ_*` (in the discrete-torsion
world).  Specialization of `torsionTensorPadicEquiv_naturality`. -/
-- blueprint.tex cf:tate-les-lc (p-primary component functor on torsion groups)
theorem tateProfinitePadicOnePrimary_addEquiv_naturality (f : A ⟶ B)
    (z : ↥(tateProfinitePadic A p 1)) :
    primaryComponentMap (tateProfiniteMap A B f 1).hom.toAddMonoidHom p
        (tateProfinitePadicOnePrimary_addEquiv A p z)
      = tateProfinitePadicOnePrimary_addEquiv B p
          ((tateProfinitePadicMap A B f p 1).hom z) := by
  set htorA := isTorsion_tateProfinite_general A (le_refl (1 : ℤ))
  set htorB := isTorsion_tateProfinite_general B (le_refl (1 : ℤ))
  set φ := (tateProfiniteMap A B f 1).hom with hφ
  -- `torsionTensorPadicEquiv` bakes the canonical `AddCommGroup.toIntModule`; use the
  -- corresponding `ℤ`-linear repackaging `φ'` of `φ` (same underlying map) so that
  -- `LinearMap.lTensor ℤ_[p] φ'` acts on the `toIntModule` tensor `bA z`.
  set φ' := φ.toAddMonoidHom.toIntLinearMap with hφ'
  set bA := tateProfinitePadicOneCarrierEquiv A p with hbA
  set bB := tateProfinitePadicOneCarrierEquiv B p with hbB
  -- `tateProfinitePadicOnePrimary_addEquiv = bA.trans (torsionTensorPadicEquiv …)`
  -- (`tateProfinitePadicOnePrimary_addEquiv_apply`).
  rw [tateProfinitePadicOnePrimary_addEquiv_apply, tateProfinitePadicOnePrimary_addEquiv_apply]
  -- Abstract naturality moves `primaryComponentMap` across the equiv, reducing to
  -- the carrier compatibility `lTensor φ (bA z) = bB (padicMap z)`.
  have hφ2 : φ'.toAddMonoidHom = φ.toAddMonoidHom := rfl
  have nat := torsionTensorPadicEquiv_naturality htorA htorB p φ' (bA z)
  rw [← hφ2, ← nat]
  congr 1
  clear nat hφ2
  -- Reduce to a statement over the plain tensor via `z = bA.symm w`.
  obtain ⟨w, rfl⟩ : ∃ w, bA.symm w = z := ⟨bA z, AddEquiv.symm_apply_apply _ _⟩
  rw [AddEquiv.apply_symm_apply]
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul s x =>
    -- The carrier bridge is the identity on simple tensors `s ⊗ x` (transporting only
    -- module-instance bookkeeping), so this reduces to `s ⊗ φ x = s ⊗ φ x` after
    -- `ExtendScalars.map_tmul`.  The `⊗ₜ` normalisation through the two module
    -- structures on the carrier is deferred.
    rw [LinearMap.lTensor_tmul, tateProfinitePadicOneCarrierEquiv_symm_tmul]
    -- `tateProfinitePadicMap = (extendScalars _).map (tateProfiniteMap _)` and its
    -- `map_tmul` are both `rfl`, so the induced map sends `s ⊗ x` to `s ⊗ φ x`.
    have hmap : (tateProfinitePadicMap A B f p 1).hom
          (s ⊗ₜ[ℤ] x : ↥(tateProfinitePadic A p 1))
        = (s ⊗ₜ[ℤ] φ x : ↥(tateProfinitePadic B p 1)) :=
      ModuleCat.ExtendScalars.map_tmul _ (tateProfiniteMap A B f 1) s x
    rw [hmap, tateProfinitePadicOneCarrierEquiv_tmul, hφ', AddMonoidHom.coe_toIntLinearMap,
      LinearMap.toAddMonoidHom_coe]

end TateCohomology
