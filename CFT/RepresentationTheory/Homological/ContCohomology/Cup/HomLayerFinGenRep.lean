/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.HomLayerFinGen


/-!
# Part 8/10: object-level `Hom(M^V, N_V C) ≅ UN_V(Hom(M,C))` carrier bridge

This module **upgrades** the submodule-membership characterisation
`ContinuousCohomology.mem_layerUniversalNorms_homRep_iff` (blueprint
`\label{rem:profinite-cup-fingen}`) to an *object-level* isomorphism of residual
representations `Rep ℤ (G ⧸ V)`
\[
  \Hom(M^V,\; \UN{V}{C}) \;\cong\; \UN{V}{\Hom(M,C)},
\]
for a finitely generated `ℤ`-free discrete `G`-module `M` and an open normal
`V ⊴ G` that **fixes `M`** (`hVfix : ∀ m g, M.ρ g m = m`, so `M^V = M`).  Here
`N_V C = ClassFieldTheory.layerUniversalNormsRep C V` is the per-layer
universal-norm *subobject* of `C^V` (`\label{cf:universal-norms-lc}`), so the
left-hand side `homRep (Rep.quotientToInvariants M V) (N_V C)` is the internal hom into that
subobject, while the right-hand side `layerUniversalNormsRep (homRep M C) V` is
the universal-norm subobject of `Hom(M,C)^V`.

The underlying `ℤ`-linear equivalence sends a `V`-fixed hom
`Φ : M^V ⟶ N_V C ⊆ C^V ⊆ C` to the corresponding `V`-fixed hom `M → C` whose
values already lie in `N_V C`; membership of that hom in
`layerUniversalNorms (homRep M C) V` is exactly the `mpr` direction of the
characterisation, and the inverse corestricts a universal-norm hom `M → C`
value-by-value into `N_V C` via the `mp` direction.

This is the "carrier reconciliation" sub-step
(`profinite-cup-10-5-3-3-1`) of the finite per-layer two-cup identity
`profinite-cup-10-5-3-3` (blueprint `\label{prop:profinite-cup-compat}` (ii),
LAYER route): the two finite `profiniteLayerCup` terms have first-factor carrier
`Rep.quotientToInvariants (homRep Aᵢ C) V`, while block 10-5-2 works with
`homRep (Rep.quotientToInvariants Aᵢ V) (N_V C)`; those differ, and this iso reconciles them.

## Reuse

* `homRep`, `homApply`, `homApply_ρ_fixed` — `TateCohomology` / `ContinuousCohomology`.
* `mem_layerUniversalNorms_homRep_iff` — `ContinuousCohomology` (10-2, both directions).
* `layerUniversalNormsRep`, `layerUniversalNormsSubtype`, `fixedRep_ρ_mk_coe` —
  `ClassFieldTheory`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology ClassFieldTheory
open TateCohomology

namespace ContinuousCohomology

/-- **Generic packaging of a `Rep k G` isomorphism from a linear equivalence plus
equivariance.**  This mirrors `Rep.mkIso ∘ Representation.Equiv.mk`, but is stated
over an *abstract* commutative ring `k` and *abstract* representations `X Y`.  The
abstraction is load-bearing: at the concrete `k = ℤ` internal-hom carriers used below
the intertwining condition `↑e ∘ₗ X.ρ g = Y.ρ g ∘ₗ ↑e` races the
`AddCommGroup.toIntModule` vs `LinearMap.module`/`Submodule.module` diamond during
elaboration; by binding `e`/`he` against the abstract module slots `X.hV2`, `Y.hV2`
here, the diamond never arises (there is no `Module ℤ` instance to compete with the
abstract `Module k`), and instantiating at `k = ℤ` simply carries the abstract slots
through.  (Same technique as `ClassFieldTheory.fixedRepDualCoinvariantsIso`, which
is proved for general `k` then specialised to `ℤ`.) -/
@[implicit_reducible]
noncomputable def mkRepIsoOfLinearEquiv {k : Type} [CommRing k] {G' : Type} [Group G']
    (X Y : Rep k G') (e : ↑X ≃ₗ[k] ↑Y)
    (he : ∀ g : G', (e : ↑X →ₗ[k] ↑Y) ∘ₗ X.ρ g = Y.ρ g ∘ₗ (e : ↑X →ₗ[k] ↑Y)) :
    X ≅ Y :=
  Rep.mkIso (Representation.Equiv.mk e he)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]


variable (M C : Rep ℤ G) (V : OpenNormalSubgroup G)
  (hVfix : ∀ (m : ↑M) (g : (V.toSubgroup : Subgroup G)), M.ρ g m = m)

/-- The inclusion `M ↪ M^V` (linear) available because `V` fixes `M`: every `m` is
`V`-invariant, so `m ↦ ⟨m, _⟩` corestricts the identity into
`M^V = Rep.quotientToInvariants M V`. -/
-- blueprint.tex rem:profinite-cup-fingen (`M^V = M` on the cofinal `V`-system)
@[implicit_reducible]
noncomputable def layerHomMk :
    @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) ↑M
      ↥(Representation.invariants (M.ρ.comp V.toSubgroup.subtype)) _ _ M.hV2
      (Representation.invariants (M.ρ.comp V.toSubgroup.subtype)).module :=
  LinearMap.codRestrict (Representation.invariants (M.ρ.comp V.toSubgroup.subtype))
    LinearMap.id (fun m => (Representation.mem_invariants _ _).2 (fun g => hVfix m g))

omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp] theorem layerHomMk_coe (m : ↑M) :
    ((layerHomMk M V hVfix m : Rep.quotientToInvariants M V.toSubgroup) : ↑M) = m := rfl

/-- Apply a hom `Φ : M^V ⟶ N_V C` to `x : M^V`, viewing `Φ` as the pinned linear
map `homLM (M^V) (N_V C)` it definitionally is (local analogue of `homApply` for
the residual `G ⧸ V`-representations, avoiding topology hypotheses on `G ⧸ V`). -/
@[implicit_reducible]
noncomputable def layerHomApplyMV
    (Φ : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)))
    (x : ↑(Rep.quotientToInvariants M V.toSubgroup)) : ↑(layerUniversalNormsRep C V) :=
  DFunLike.coe
    (F := homLM (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)) Φ x

/-- The `V`-fixed hom `M → C` underlying the image of a hom `Φ : M^V ⟶ N_V C`:
compose `Φ` with the inclusion `M ↪ M^V` (source) and the value inclusions
`N_V C ↪ C^V ↪ C` (target).  Its values land in `N_V C ⊆ C`. -/
-- blueprint.tex rem:profinite-cup-fingen (image hom `M → N_V C ⊆ C`)
-- `@[implicit_reducible]`: a transparent wrapper (a `∘ₗ` composite of named linear maps).
@[implicit_reducible]
noncomputable def layerHomFwd
    (Φ : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))) :
    ↑(homRep M C) :=
  ((Representation.invariants (C.ρ.comp V.toSubgroup.subtype)).subtype ∘ₗ
    (layerUniversalNorms C V).subtype ∘ₗ Φ) ∘ₗ layerHomMk M V hVfix

@[simp] theorem layerHomFwd_apply
    (Φ : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)))
    (m : ↑M) :
    homApply M C (layerHomFwd M C V hVfix Φ) m
      = ((layerHomApplyMV M C V Φ (layerHomMk M V hVfix m)).val.val : ↑C) := rfl

/-- The image hom `layerHomFwd Φ` is `V`-fixed in `Hom(M,C)`: its values are
`V`-invariant (they lie in `C^V`) and `V` fixes `M`. -/
theorem layerHomFwd_mem_invariants
    (Φ : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))) :
    layerHomFwd M C V hVfix Φ ∈
      Representation.invariants ((homRep M C).ρ.comp V.toSubgroup.subtype) := by
  rw [Representation.mem_invariants]
  rintro ⟨v, hv⟩
  refine LinearMap.ext (fun m => ?_)
  change homApply M C (((Rep.ihom M).obj C).ρ v (layerHomFwd M C V hVfix Φ)) m
      = homApply M C (layerHomFwd M C V hVfix Φ) m
  rw [homApply_rho, hVfix m ⟨v⁻¹, V.toSubgroup.inv_mem hv⟩]
  rw [layerHomFwd_apply]
  exact (Representation.mem_invariants _ _).mp
    (layerHomApplyMV M C V Φ (layerHomMk M V hVfix m)).val.property ⟨v, hv⟩

/-- The image hom `layerHomFwd Φ` lies in the universal norms of `Hom(M,C)`: its
values lie in `N_V C`, so the `mpr` direction of
`mem_layerUniversalNorms_homRep_iff` applies. -/
theorem layerHomFwd_mem_layerUniversalNorms
    [Module.Finite ℤ M] [Module.Free ℤ M]
    (Φ : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))) :
    (⟨layerHomFwd M C V hVfix Φ, layerHomFwd_mem_invariants M C V hVfix Φ⟩ :
        Rep.quotientToInvariants (homRep M C) V.toSubgroup)
      ∈ layerUniversalNorms (homRep M C) V := by
  refine (mem_layerUniversalNorms_homRep_iff M C V hVfix _).mpr (fun m => ?_)
  refine (valuedInLayerNorms_iff C V _).mpr ⟨(layerHomApplyMV M C V Φ (layerHomMk M V hVfix m)).val,
    (layerHomApplyMV M C V Φ (layerHomMk M V hVfix m)).property, ?_⟩
  rw [layerHomFwd_apply]

/-- The underlying hom `M → C` of a universal-norm element `Ψ` of `Hom(M,C)^V`. -/
noncomputable abbrev layerHomInvUnderlying
    (Ψ : ↑(layerUniversalNormsRep (homRep M C) V)) : ↑(homRep M C) :=
  Ψ.val.val

include hVfix in
/-- Each value `Ψ(m)` (for `m` `V`-fixed, i.e. `m : M^V`) is `V`-invariant. -/
theorem layerHomInv_val_mem_invariants
    (Ψ : ↑(layerUniversalNormsRep (homRep M C) V))
    (x : ↑(Rep.quotientToInvariants M V.toSubgroup)) :
    homApply M C (layerHomInvUnderlying M C V Ψ) (x : ↑M)
      ∈ Representation.invariants (C.ρ.comp V.toSubgroup.subtype) := by
  rw [Representation.mem_invariants]
  rintro ⟨w, hw⟩
  exact homApply_ρ_fixed M C hVfix Ψ.val (x : ↑M) w hw

/-- The `V`-fixed hom `M^V → C^V` underlying the preimage of `Ψ`: `x ↦ Ψ(x)`,
corestricted to `C^V` since each value is `V`-invariant. -/
noncomputable def layerHomInvFixed
    (Ψ : ↑(layerUniversalNormsRep (homRep M C) V)) :
    @LinearMap ℤ ℤ _ _ (RingHom.id ℤ)
      ↥(Representation.invariants (M.ρ.comp V.toSubgroup.subtype))
      ↥(Representation.invariants (C.ρ.comp V.toSubgroup.subtype)) _ _
      (Representation.invariants (M.ρ.comp V.toSubgroup.subtype)).module
      (Representation.invariants (C.ρ.comp V.toSubgroup.subtype)).module :=
  letI := (Representation.invariants (M.ρ.comp V.toSubgroup.subtype)).module
  LinearMap.codRestrict (Representation.invariants (C.ρ.comp V.toSubgroup.subtype))
    ((layerHomInvUnderlying M C V Ψ) ∘ₗ
      (Representation.invariants (M.ρ.comp V.toSubgroup.subtype)).subtype)
    (fun x => layerHomInv_val_mem_invariants M C V hVfix Ψ x)

@[simp] theorem layerHomInvFixed_apply_coe
    (Ψ : ↑(layerUniversalNormsRep (homRep M C) V))
    (x : ↑(Rep.quotientToInvariants M V.toSubgroup)) :
    ((layerHomInvFixed M C V hVfix Ψ x : Rep.quotientToInvariants C V.toSubgroup) : ↑C)
      = homApply M C (layerHomInvUnderlying M C V Ψ) (x : ↑M) := rfl

/-- Each value `Ψ(x)` lies in `N_V C`, by the `mp` direction of
`mem_layerUniversalNorms_homRep_iff`. -/
theorem layerHomInvFixed_mem_layerUniversalNorms
    [Module.Finite ℤ M] [Module.Free ℤ M]
    (Ψ : ↑(layerUniversalNormsRep (homRep M C) V))
    (x : ↑(Rep.quotientToInvariants M V.toSubgroup)) :
    layerHomInvFixed M C V hVfix Ψ x ∈ layerUniversalNorms C V := by
  obtain ⟨y, hy_mem, hy_eq⟩ :=
    (valuedInLayerNorms_iff C V _).mp
      ((mem_layerUniversalNorms_homRep_iff M C V hVfix Ψ.val).mp Ψ.property (x : ↑M))
  have hxy : layerHomInvFixed M C V hVfix Ψ x = y := by
    apply Subtype.ext
    rw [layerHomInvFixed_apply_coe, ← hy_eq]
  rw [hxy]; exact hy_mem

/-- The preimage hom `M^V ⟶ N_V C`: corestrict `layerHomInvFixed` into `N_V C`. -/
-- blueprint.tex rem:profinite-cup-fingen (preimage hom, values in `N_V C`)
noncomputable def layerHomInv [Module.Finite ℤ M] [Module.Free ℤ M]
    (Ψ : ↑(layerUniversalNormsRep (homRep M C) V)) :
    ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)) :=
  letI := (Rep.quotientToInvariants M V.toSubgroup).hV2
  letI : Module ℤ ↑(Rep.quotientToInvariants C V.toSubgroup) :=
    (Representation.invariants (C.ρ.comp V.toSubgroup.subtype)).module
  LinearMap.codRestrict (layerUniversalNorms C V) (layerHomInvFixed M C V hVfix Ψ)
    (fun x => layerHomInvFixed_mem_layerUniversalNorms M C V hVfix Ψ x)

@[simp] theorem layerHomInv_apply_coe [Module.Finite ℤ M] [Module.Free ℤ M]
    (Ψ : ↑(layerUniversalNormsRep (homRep M C) V))
    (x : ↑(Rep.quotientToInvariants M V.toSubgroup)) :
    ((layerHomApplyMV M C V (layerHomInv M C V hVfix Ψ) x).val.val : ↑C)
      = homApply M C (layerHomInvUnderlying M C V Ψ) (x : ↑M) := rfl

@[simp] theorem layerHomApplyMV_add
    (Φ Φ' : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)))
    (x : ↑(Rep.quotientToInvariants M V.toSubgroup)) :
    layerHomApplyMV M C V (Φ + Φ') x
      = layerHomApplyMV M C V Φ x + layerHomApplyMV M C V Φ' x := rfl

@[simp] theorem layerHomApplyMV_smul (r : ℤ)
    (Φ : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)))
    (x : ↑(Rep.quotientToInvariants M V.toSubgroup)) :
    layerHomApplyMV M C V (r • Φ) x = r • layerHomApplyMV M C V Φ x := rfl

/-- Residual `G ⧸ V`-action of the internal hom expressed through `layerHomApplyMV`
(local analogue of `homApply_rho` for the residual representations). -/
theorem layerHomApplyMV_rho (g : G)
    (Φ : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)))
    (x : ↑(Rep.quotientToInvariants M V.toSubgroup)) :
    layerHomApplyMV M C V
        ((homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)).ρ
          (QuotientGroup.mk g) Φ) x
      = (layerUniversalNormsRep C V).ρ (QuotientGroup.mk g)
          (layerHomApplyMV M C V Φ
            ((Rep.quotientToInvariants M V.toSubgroup).ρ (QuotientGroup.mk g)⁻¹ x)) := by
  simp only [layerHomApplyMV]; rfl

/-- Packaged forward image `Φ ↦ layerHomFwd Φ`, as an element of `UN_V(Hom(M,C))`. -/
@[implicit_reducible]
noncomputable def layerHomFwdRep [Module.Finite ℤ M] [Module.Free ℤ M]
    (Φ : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))) :
    ↑(layerUniversalNormsRep (homRep M C) V) :=
  ⟨⟨layerHomFwd M C V hVfix Φ, layerHomFwd_mem_invariants M C V hVfix Φ⟩,
    layerHomFwd_mem_layerUniversalNorms M C V hVfix Φ⟩

/-!
### Object-level bijection between the underlying carriers

The forward map `layerHomFwdRep` and inverse `layerHomInv` are mutually inverse
bijections between the carriers of `Hom(M^V, N_V C)` and `UN_V(Hom(M,C))`; the
next two lemmas record this at the level of the underlying functions, and are
assembled below into the `≃ₗ[ℤ]` `layerHomLinearEquiv` and then the object-level
`Rep ℤ (G ⧸ V)` isomorphism `layerHomFixedRepIso`.  Both directions below are
proved without any `smul` bookkeeping (values only), keeping them insensitive to
the `Rep ℤ` module diamond that the equivariance packaging navigates. -/

include hVfix in
/-- `layerHomInv` is a left inverse of the forward map on underlying functions. -/
theorem layerHomInv_layerHomFwdRep [Module.Finite ℤ M] [Module.Free ℤ M]
    (Φ : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))) :
    layerHomInv M C V hVfix (layerHomFwdRep M C V hVfix Φ) = Φ := by
  refine DFunLike.ext
    (F := homLM (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)) _ _
    (fun x => ?_)
  apply Subtype.ext; apply Subtype.ext
  change ((layerHomApplyMV M C V
      (layerHomInv M C V hVfix (layerHomFwdRep M C V hVfix Φ)) x)).val.val
    = ((layerHomApplyMV M C V Φ x)).val.val
  rw [layerHomInv_apply_coe,
    show layerHomInvUnderlying M C V (layerHomFwdRep M C V hVfix Φ)
      = layerHomFwd M C V hVfix Φ from rfl, layerHomFwd_apply,
    show layerHomMk M V hVfix (x : ↑M) = x from Subtype.ext rfl]

include hVfix in
/-- `layerHomInv` is a right inverse of the forward map on underlying functions. -/
theorem layerHomFwdRep_layerHomInv [Module.Finite ℤ M] [Module.Free ℤ M]
    (Ψ : ↑(layerUniversalNormsRep (homRep M C) V)) :
    layerHomFwdRep M C V hVfix (layerHomInv M C V hVfix Ψ) = Ψ := by
  apply Subtype.ext; apply Subtype.ext
  refine LinearMap.ext (fun m => ?_)
  change homApply M C (layerHomFwd M C V hVfix (layerHomInv M C V hVfix Ψ)) m
    = homApply M C (layerHomInvUnderlying M C V Ψ) m
  rw [layerHomFwd_apply, layerHomInv_apply_coe, layerHomMk_coe]

/-!
### The packaged `Rep ℤ (G ⧸ V)` isomorphism

We now bundle the values-only bijection above into an honest `≃ₗ[ℤ]` on the
underlying carriers and then into an isomorphism of residual representations
`Rep ℤ (G ⧸ V)`.  The `map_add'`/`map_smul'` obligations are discharged by
descending to the underlying `homApply` values (where the `Rep`-carrier `ℤ`-`smul`
resolves through the pinned `hV2`/`Submodule.module` instances consistently with
`layerHomApplyMV_add`/`layerHomApplyMV_smul`), never through a separately-proven
`homLM`-level linearity lemma (which would hit the `SubNegMonoid.toZSMul` diamond). -/

/-- The forward map `layerHomFwdRep` packaged as an additive homomorphism.  Additivity
(`map_add'`) descends to `homApply` values via `layerHomApplyMV_add` (no `smul`
bookkeeping, so the `ℤ`-`smul` diamond is not touched); `map_zero'` likewise. -/
noncomputable def layerHomFwdAddHom [Module.Finite ℤ M] [Module.Free ℤ M] :
    ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))
      →+ ↑(layerUniversalNormsRep (homRep M C) V) where
  toFun := layerHomFwdRep M C V hVfix
  map_zero' := by
    apply Subtype.ext; apply Subtype.ext
    refine LinearMap.ext fun m => ?_
    change homApply M C (layerHomFwd M C V hVfix 0) m = homApply M C (0 : ↑(homRep M C)) m
    rw [homApply_zero, layerHomFwd_apply]
    rfl
  map_add' := fun Φ Φ' => by
    apply Subtype.ext; apply Subtype.ext
    refine LinearMap.ext fun m => ?_
    change homApply M C (layerHomFwd M C V hVfix (Φ + Φ')) m
      = homApply M C (layerHomFwd M C V hVfix Φ + layerHomFwd M C V hVfix Φ') m
    rw [homApply_add, layerHomFwd_apply, layerHomFwd_apply, layerHomFwd_apply,
      layerHomApplyMV_add]
    rfl

@[simp] theorem layerHomFwdAddHom_apply [Module.Finite ℤ M] [Module.Free ℤ M]
    (Φ : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))) :
    layerHomFwdAddHom M C V hVfix Φ = layerHomFwdRep M C V hVfix Φ := rfl

/-- The underlying `ℤ`-linear equivalence `Hom(M^V, N_V C) ≃ₗ[ℤ] UN_V(Hom(M,C))`.

The `map_smul'` obligation is discharged through `layerHomFwdAddHom` and `map_zsmul`
(which holds for the additive-group `zsmul` on both sides), then bridged to the
pinned `Rep`-carrier module-`smul` via `Int.cast_smul_eq_zsmul` — the project's
canonical resolution of the `Rep ℤ` `SubNegMonoid.toZSMul` vs `Module.toSMul` diamond
(`tasks/sources/ELABORATION.md`), which never requires pushing a coercion past the
ambiguous `smul`. -/
-- blueprint.tex rem:profinite-cup-fingen (carrier equivalence)
noncomputable def layerHomLinearEquiv [Module.Finite ℤ M] [Module.Free ℤ M] :
    ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))
      ≃ₗ[ℤ] ↑(layerUniversalNormsRep (homRep M C) V) where
  toFun := layerHomFwdRep M C V hVfix
  map_add' := (layerHomFwdAddHom M C V hVfix).map_add'
  map_smul' := fun r Φ => by
    have h := map_zsmul (layerHomFwdAddHom M C V hVfix) r Φ
    rw [layerHomFwdAddHom_apply, layerHomFwdAddHom_apply,
      ← Int.cast_smul_eq_zsmul ℤ r Φ,
      ← Int.cast_smul_eq_zsmul ℤ r (layerHomFwdRep M C V hVfix Φ), Int.cast_id] at h
    exact h
  invFun := layerHomInv M C V hVfix
  left_inv := layerHomInv_layerHomFwdRep M C V hVfix
  right_inv := layerHomFwdRep_layerHomInv M C V hVfix

@[simp] theorem layerHomLinearEquiv_apply [Module.Finite ℤ M] [Module.Free ℤ M]
    (Φ : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))) :
    layerHomLinearEquiv M C V hVfix Φ = layerHomFwdRep M C V hVfix Φ := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- `homApply` is the value-inclusion coercion of the internal-hom carrier `↑M →ₗ ↑C`.
Converts a bare `⇑f m` into `homApply` form through a `rw` (the equivariance proof
below uses the extensionality lemma `homApply_ext` instead). -/
theorem homRep_coe_apply (M C : Rep ℤ G) (f : ↑M →ₗ[ℤ] ↑C) (m : ↑M) :
    homApply M C f m = f m := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- Extensionality for internal-hom elements through `homApply` values. -/
theorem homApply_ext (M C : Rep ℤ G) {f g : ↑(homRep M C)}
    (h : ∀ m : ↑M, homApply M C f m = homApply M C g m) : f = g :=
  LinearMap.ext h

/-- **`G`-equivariance of the forward hom** (values-only): the image hom of the
residual `⟦a⟧`-translate of `Φ` is the `homRep M C`-`ρ a`-translate of the image hom.
Stated at the `homLM`/`homApply` level so the iso's intertwining condition reduces to
it; the proof descends to values through `layerHomApplyMV_rho` and `homApply_rho`, and
closes with Mathlib's `subrepresentation_apply` / `ofQuotient_coe_apply`. -/
theorem layerHomFwd_rho [Module.Finite ℤ M] [Module.Free ℤ M] (a : G)
    (Φ : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))) :
    layerHomFwd M C V hVfix
        ((homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)).ρ
          (QuotientGroup.mk a) Φ)
      = (homRep M C).ρ a (layerHomFwd M C V hVfix Φ) := by
  refine homApply_ext M C fun m => ?_
  have harg : (Rep.quotientToInvariants M V.toSubgroup).ρ (QuotientGroup.mk a)⁻¹
        (layerHomMk M V hVfix m) = layerHomMk M V hVfix (M.ρ a⁻¹ m) := by
    apply Subtype.ext
    rw [← QuotientGroup.mk_inv, fixedRep_ρ_mk_coe, layerHomMk_coe, layerHomMk_coe]
  rw [layerHomFwd_apply, layerHomApplyMV_rho, homApply_rho, layerHomFwd_apply, harg]
  simp only [layerUniversalNormsRep, Rep.of_ρ, Representation.subrepresentation_apply,
    LinearMap.coe_restrict_apply, Representation.ofQuotient_coe_apply]

@[implicit_reducible]
noncomputable def layerHomFixedRepIso [Module.Finite ℤ M] [Module.Free ℤ M] :
    homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)
      ≅ layerUniversalNormsRep (homRep M C) V :=
  mkRepIsoOfLinearEquiv
    (homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))
    (layerUniversalNormsRep (homRep M C) V)
    (layerHomLinearEquiv M C V hVfix) (fun g =>
      QuotientGroup.induction_on g fun a => by
        refine LinearMap.ext fun Φ => ?_
        apply Subtype.ext
        apply Subtype.ext
        change layerHomFwd M C V hVfix
            ((homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)).ρ
              (QuotientGroup.mk a) Φ)
          = (homRep M C).ρ a (layerHomFwd M C V hVfix Φ)
        exact layerHomFwd_rho M C V hVfix a Φ)

/-- **Underlying-hom value of the forward iso.**  On the underlying carriers, the
forward direction of `layerHomFixedRepIso` is the packaged forward image
`layerHomFwdRep`. -/
@[simp] theorem layerHomFixedRepIso_hom_hom_apply [Module.Finite ℤ M] [Module.Free ℤ M]
    (φ : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V))) :
    (layerHomFixedRepIso M C V hVfix).hom.hom φ = layerHomFwdRep M C V hVfix φ := rfl

/-- **Underlying-hom value of the inverse iso.**  On the underlying carriers, the
inverse direction of `layerHomFixedRepIso` is `layerHomInv` (so consumers never unfold
`layerHomLinearEquiv`). -/
@[simp] theorem layerHomFixedRepIso_inv_hom_apply [Module.Finite ℤ M] [Module.Free ℤ M]
    (Ψ : ↑(layerUniversalNormsRep (homRep M C) V)) :
    (layerHomFixedRepIso M C V hVfix).inv.hom Ψ = layerHomInv M C V hVfix Ψ := rfl

-- Declared upstream seam: `Rep.subtype` carries its sub-`ℤ`-module through
-- `Submodule.module` while the target carries `Rep.hV2`; at `.implicit` the unfolded
-- `Rep.subtype` term is ill-typed (instance diamond `AddCommGroup.toIntModule` vs
-- `hV2`), so no rewrite chain through `Rep.hom_ofHom` closes it. See annotations.json.
set_option backward.isDefEq.respectTransparency false in
/-- **Value-level compatibility square** (consumed by `profinite-cup-10-5-3-3-2`).
Composing the forward iso with the target's universal-norms inclusion
`layerUniversalNormsSubtype (homRep M C) V` recovers, at each `m : M`, the value
`φ(mk m) ∈ N_V C` included into `C` (`j ∘ φ ∘ mk`).  I.e. the iso is compatible with
`layerUniversalNormsSubtype` on the target side and with the value inclusion
`N_V C ↪ C^V ↪ C` composed with `mk : M ↪ M^V` on the source side. -/
-- blueprint.tex rem:profinite-cup-fingen + cf:universal-norms-lc (value/inclusion square)
theorem layerHomFixedRepIso_compat_apply [Module.Finite ℤ M] [Module.Free ℤ M]
    (φ : ↑(homRep (Rep.quotientToInvariants M V.toSubgroup) (layerUniversalNormsRep C V)))
    (m : ↑M) :
    homApply M C
        (((layerUniversalNormsSubtype (homRep M C) V).hom
            ((layerHomFixedRepIso M C V hVfix).hom.hom φ)) :
          ↑(Rep.quotientToInvariants (homRep M C) V.toSubgroup)).val m
      = ((layerHomApplyMV M C V φ (layerHomMk M V hVfix m)).val.val : ↑C) := by
  rw [layerHomFixedRepIso_hom_hom_apply]
  exact layerHomFwd_apply M C V hVfix φ m

end ContinuousCohomology
