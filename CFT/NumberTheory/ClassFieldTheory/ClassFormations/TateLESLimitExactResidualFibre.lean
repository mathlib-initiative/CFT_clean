/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FlexibilityProduct

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNFlexibleFamilyResidual

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESLimitExactLevelInput

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESDefs


/-!
# LIMIT-LEVEL (a2-1): residual `FlexibleFamily` packaging + per-level fibre object

Task `dual-abstract-htate-flexibility-reroute-…-1-1-2-1` (child a2-1).  This is the
first module of the a2 split: the LIMIT-LEVEL `preimFibre`-analogue for the
residual family `A'(U) = unResidualSub A' A A'' i j U`
(`UNFlexibleFamilyResidual.lean`), together with its per-level
`Nonempty`/`Closed`/`Compact` certificates, so a2-2 can assemble the cofiltered
inverse system and child (b) can pull the limit.

## What this delivers

* `ClassFieldTheory.residualFlexibleFamily A' A A'' i j hij` — the residual
  family `A'(U) = unResidualSub A' A A'' i j U` packaged as a
  `FlexibleFamily A'` (`TateLESDefs.lean`).  The four fields are the standalone
  lemmas of `UNFlexibleFamilyResidual.lean`:
  * `sub U := unResidualSub A' A A'' i j U`;
  * `invt` ← `unResidualSub_invt`;
  * `layerUniversalNorms_le` ← `layerUniversalNorms_le_unResidualSub` (needs
    `hij : i ≫ j = 0`);
  * `transition_le` ← `unResidualSub_transition_le`.
  (`structure FlexibleFamily` has exactly these four *algebraic* fields; the
  topological closedness of `A'(U)` is not a structure field — it is carried
  separately by a1's `unLevelSESTopology.residualClosed` and only used to feed
  the König pull.)

* `ClassFieldTheory.residualFlexFibre hx h` — the LIMIT-LEVEL per-level fibre
  `flexFV (A := A') h ⁻¹' {a_U}` inside the compact product carrier
  `Ã'_V = flexProd A' U V`, anchored to a coherent `A'`-augmentation thread
  `x ∈ augLimit A'` via its `U`-component `a_U = ⟨x U, …⟩ ∈ augSub A' U`.

* `residualFlexFibre_nonempty` / `_isClosed` / `_isCompact` — the topological
  fibre certificates for the residual family, mirroring
  `flexFV_fibre_nonempty` / `_isClosed` / `_isCompact` (`FlexibilityProduct.lean`)
  instantiated at `A := A'`.

* `residualFlexibleFamily_layerUniversalNorms_le_sub` — the residual-anchoring
  bridge (re-exposing the flexibility field): a per-layer universal norm of `A'`
  lands in the residual `A'(U)`.  This is what a2-2's funktor-free thread
  extractor uses to conclude the extracted thread's coordinates land in
  `A'(U) = unResidualSub …`, exactly as `augLimit_le_augLimitSub`
  (`FlexibilityAugSurj.lean`) uses `F.layerUniversalNorms_le` to land in `F.sub`.

## Reuse and instantiation

As the a2 reconnaissance recorded, the generic
`flexProd`/`flexFV`/`flexFV_fibre_*` machinery of `FlexibilityProduct.lean` is
written for a *bare* `Rep` and its `augLimit`/`universalNorms`.  Since `A'` is a
`Rep`, all of it INSTANTIATES at `A := A'` directly, so the fibre object and its
`Nonempty`/`Closed`/`Compact` facts are the generic ones at `A := A'`.  The
`FlexibleFamily A'` packaging enters only to conclude the eventual thread's
coordinates land in the residual `A'(U)` (via the `\UN_U(A') ⊆ A'(U)` field),
keeping the fibre genuinely anchored to the residual constraint of the SES
`0 → A'(U) → \UN_U(A) → \UN_U(A'') → 0` from a1.

## Firewall

This host does NOT transitively import any of the seven forbidden negative-range
descent modules (`TateLESThreadSourceVanish`, `UNRelNegOneFibreCofinal`,
`NegOneNormImageProductDescent`, `NegOneUniversalNormDescentML`,
`NegOneNormPreimageASubStep2`, `NegOneNormKernelMLCore`,
`NegOneFibreNonemptyBelowBarrier`); re-verified by transitive-import grep.

-- blueprint.tex cf:flexibility (~7378–7400: flexible family + product-space fibre)
-- blueprint.tex cf:tate-les-lc-surj (~7404–7470: level surjectivity input)
-/

@[expose] public section

open Representation ContinuousCohomology CategoryTheory

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable {A' A A'' : Rep k G} {i : A' ⟶ A} {j : A ⟶ A''}

/-! ## Item 1: the residual `FlexibleFamily A'` packaging -/

/-- **Residual `FlexibleFamily A'` packaging.**  The `\UN`-based residual family
`A'(U) = unResidualSub A' A A'' i j U` of `UNFlexibleFamilyResidual.lean`, packaged
as the flexible-family data on `A'`.  The four structure fields are the standalone
lemmas of that module:
* `sub U := unResidualSub A' A A'' i j U`;
* `invt` ← `unResidualSub_invt` (`A'(U)` is a `G/U`-submodule of `(A')^U`);
* `layerUniversalNorms_le` ← `layerUniversalNorms_le_unResidualSub` (the faithful
  flexibility field `\UN_U(A') ⊆ A'(U)`, requiring `hij : i ≫ j = 0`);
* `transition_le` ← `unResidualSub_transition_le` (`Norm_{U/V}(A'(V)) ⊆ A'(U)`). -/
-- blueprint.tex cf:flexibility (`A'(U)` is a flexible family of closed `G`-submodules)
noncomputable def residualFlexibleFamily (A' A A'' : Rep k G) (i : A' ⟶ A)
    (j : A ⟶ A'') (hij : i ≫ j = 0) : FlexibleFamily A' where
  sub U := unResidualSub A' A A'' i j U
  invt U := unResidualSub_invt A' A A'' i j U
  layerUniversalNorms_le U := layerUniversalNorms_le_unResidualSub A' A A'' i j hij U
  transition_le h := unResidualSub_transition_le A' A A'' i j h

@[simp]
theorem residualFlexibleFamily_sub (hij : i ≫ j = 0) (U : OpenNormalSubgroup G) :
    (residualFlexibleFamily A' A A'' i j hij).sub U = unResidualSub A' A A'' i j U :=
  rfl

/-- **Residual-anchoring bridge.**  A per-layer universal norm of `A'` lands in
the residual `A'(U) = unResidualSub A' A A'' i j U` (the `\UN_U(A') ⊆ A'(U)`
flexibility field re-exposed on the packaged family).  a2-2's funktor-free thread
extractor uses this to conclude the extracted thread's coordinates land in
`A'(U)`, exactly as `augLimit_le_augLimitSub` uses `F.layerUniversalNorms_le`. -/
-- blueprint.tex cf:flexibility (`\UN_U(A') ⊆ A'(U)`)
theorem residualFlexibleFamily_layerUniversalNorms_le_sub (hij : i ≫ j = 0)
    (U : OpenNormalSubgroup G) :
    layerUniversalNorms A' U ≤ unResidualSub A' A A'' i j U :=
  (residualFlexibleFamily A' A A'' i j hij).layerUniversalNorms_le U

/-! ## Item 2: the per-level fibre object (instantiated at `A := A'`) -/

/-- **The LIMIT-LEVEL per-level fibre object** for the residual family, modelled
on the product-space fibre `flexFV h ⁻¹' {a_U}` of `FlexibilityProduct.lean`
instantiated at `A := A'`.  For a coherent `A'`-augmentation thread
`x ∈ augLimit A'` and open normal `V ≤ U`, this is the fibre of the coset-sum
composite `f_V = flexFV (A := A') h : Ã'_V → aug_{G/U}(A')^U` over the target
point `a_U = ⟨x U, …⟩ ∈ augSub A' U`, sitting inside the compact product carrier
`Ã'_V = flexProd A' U V`.  Its coordinates are per-layer universal norms of `A'`
(via `augSub_mem_flexFV_image` at `A := A'`), hence land in the residual `A'(U)`
by `residualFlexibleFamily_layerUniversalNorms_le_sub` — the residual anchoring. -/
-- blueprint.tex cf:flexibility (nonempty compact fibres, i = -1, family `A'(U)`)
noncomputable def residualFlexFibre
    {x : ∀ W : (OpenNormalSubgroup G)ᵒᵈ,
        Rep.quotientToInvariants A' (OrderDual.ofDual W).toSubgroup}
    (hx : x ∈ augLimit A') {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    Set (flexProd A' U V) :=
  flexFV (A := A') h ⁻¹'
    {(⟨x (OrderDual.toDual U), hx.2 (OrderDual.toDual U)⟩ : augSub A' U)}

/-! ## Item 3: the topological fibre facts (nonempty / closed / compact) -/

/-- **NONEMPTY fibre** for the residual family.  Instantiation of
`flexFV_fibre_nonempty` at `A := A'`: the target `a_U = N_{U/V}(x_V)` with
`x_V ∈ augSub A' V` (limit coherence), so `a_U ∈ aug_{G/U}(N_{U/V}(A')^V)`, which
is exactly the range of `f_V`.  The level surjectivity `\UN_U(A) ↠ \UN_U(A'')`
of a1 (`unSurjColumn_shortExact_levelInput`) is what makes such an `A'`-thread `x`
available for the residual pinning; here nonemptiness of the fibre over an
arbitrary coherent `A'`-thread is the product-space image lemma
`augSub_mem_flexFV_image`. -/
-- blueprint.tex cf:flexibility (nonempty compact fibres, i = -1, family `A'(U)`)
theorem residualFlexFibre_nonempty
    {x : ∀ W : (OpenNormalSubgroup G)ᵒᵈ,
        Rep.quotientToInvariants A' (OrderDual.ofDual W).toSubgroup}
    (hx : x ∈ augLimit A') {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    (residualFlexFibre hx h).Nonempty :=
  flexFV_fibre_nonempty hx h

/-- **CLOSED fibre** for the residual family.  Instantiation of
`flexFV_fibre_isClosed` at `A := A'`: the fibre is the preimage of a point under
the continuous `f_V` (`continuous_flexFV`) into the Hausdorff layer `(A')^U`. -/
-- blueprint.tex cf:flexibility (nonempty compact fibres, i = -1, family `A'(U)`)
theorem residualFlexFibre_isClosed (hlc' : IsLevelCompact A')
    {x : ∀ W : (OpenNormalSubgroup G)ᵒᵈ,
        Rep.quotientToInvariants A' (OrderDual.ofDual W).toSubgroup}
    (hx : x ∈ augLimit A') {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    @IsClosed _ (flexProdTopology hlc' U V) (residualFlexFibre hx h) :=
  flexFV_fibre_isClosed hlc' hx h

/-- **COMPACT fibre** for the residual family.  Instantiation of
`flexFV_fibre_isCompact` at `A := A'`: a closed subset of the compact product
carrier `Ã'_V = flexProd A' U V` (`flexProd_compactSpace`). -/
-- blueprint.tex cf:flexibility (nonempty compact fibres, i = -1, family `A'(U)`)
theorem residualFlexFibre_isCompact (hlc' : IsLevelCompact A')
    {x : ∀ W : (OpenNormalSubgroup G)ᵒᵈ,
        Rep.quotientToInvariants A' (OrderDual.ofDual W).toSubgroup}
    (hx : x ∈ augLimit A') {V U : OpenNormalSubgroup G} (h : V ≤ U) :
    @IsCompact _ (flexProdTopology hlc' U V) (residualFlexFibre hx h) :=
  flexFV_fibre_isCompact hlc' hx h

end ClassFieldTheory
