/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerCupNegOne

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.DeflationZeroCyclesMap


/-!
# Duality — the `i = 0` finite-layer cup cochain map (deliverable 1)

This module supplies **deliverable 1** of the `i = 0` branch
(`dual-1-3-1-1-1-2-1-1`) of the cochain-level finite-layer cup character
`z ↦ z ∪ yV` (`dual:topological-pairing`(b)).  For a fixed degree-2 cocycle
representative `yVrep ∈ cocycles₂ (Rep.quotientToInvariants A V)` of
`yV ∈ H²(G/V, A^V)` (degree `2 - i = 2`), it builds the genuine additive map

  `finiteLayerCupCochainMapZero yVrep :
      finiteLayerCycles A C V 0 →+ ↥(cocycles₂ (Rep.quotientToInvariants C V))`

from the degree-`0` Tate-complex cocycles of `Hom(A,C)^V` into the compact model
of the degree-2 cocycles of `C^V` (`dual-1-3-1-1-1-1`), together with the proof
that the produced 2-cochain is a `d₂₃`-cocycle.

## Mathematical content

At `p = 0` the cup twisting prefactor `cupPrefix 0 q = 1` is trivial, so the cup
2-cochain of an invariant `z₀` with `yVrep` is simply
`(g₁, g₂) ↦ z₀ ⊗ yVrep (g₁, g₂)`.  Post-composed with the finite-layer
evaluation coefficient leg
`φ := tensorCoeff (homRep A C) A V ≫ fixedRepMap ((homRep A C) ⊗ A) C (evalPairing A C) V`
(the same `φ` used by `ContinuousCohomology.profiniteLayerCup`, packaged as
`finiteLayerCupCoeff`), this yields the C-side 2-cochain

  `(g₁, g₂) ↦ φ.hom (z₀ ⊗ yVrep (g₁, g₂))`.

The **cocycle membership** is proved directly from the `G/V`-equivariance and
`ℤ`-bilinearity of `φ`, the invariance of `z₀`, and the degree-2 cocycle
identity of `yVrep`: for every `g h j`,
`ρ_g φ(z₀ ⊗ y(h,j)) - φ(z₀ ⊗ y(gh,j)) + φ(z₀ ⊗ y(g,hj)) - φ(z₀ ⊗ y(g,h))`
`= φ(z₀ ⊗ (ρ_g y(h,j) - y(gh,j) + y(g,hj) - y(g,h))) = φ(z₀ ⊗ 0) = 0`, using
`ρ_g z₀ = z₀`.

The invariant `z₀ = zeroTateCoord z ∈ (Hom(A,C)^V)ᴳ` is extracted from the
degree-`0` Tate cocycle `z` through the cocycle/invariants identification
`deflZeroCyclesEquivIso` of `CFT/Duality/DeflationZeroCyclesMap.lean`, so the
invariant form is available to the homology-agreement child `dual-1-3-1-1-1-2-1-1-2`.

## Reuse

`finiteLayerCupCoeff` (`CFT/Duality/FiniteLayerCupNegOne.lean`);
`finiteLayerCycles` / `finiteLayerSc` (`CFT/Duality/FiniteLayerCompact.lean`);
`cocycles₂` / `mem_cocycles₂_def` (Mathlib low-degree API);
`TateCohomology.tateCyclesIsoZero` (`CFT/Foundations/Tate.lean`);
`ShortComplex.moduleCatCyclesIso`; `Rep.hom_comm_apply` / `Rep.tensor_ρ` /
`Representation.tprod_apply`.

Faithful to blueprint `cup:tate-explicit` (Prop. 2.14, `p = 0`) and
`dual:topological-pairing`(b).
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct
open ContinuousCohomology ClassFieldTheory TateCohomology groupCohomology
open groupCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A] (V : OpenNormalSubgroup G)

/-- **The degree-`0` invariant coordinate** `z₀ ∈ (Hom(A,C)^V)ᴳ` of a Tate
cocycle `z ∈ finiteLayerCycles A C V 0`, obtained through the cocycle/invariants
identification `deflZeroCyclesEquivIso`.  This is the `p = 0` representative
feeding the cup 2-cochain; the invariant packaging (rather than the raw
`z.val default`) is what the `tateCup` homology-agreement route
(`dual-1-3-1-1-1-2-1-1-2`) consumes. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = 0) — the invariant representative z₀
@[implicit_reducible]
noncomputable def zeroTateCoord (z : finiteLayerCycles A C V 0) :
    (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).V :=
  ((deflZeroCyclesEquivIso A C V).hom.hom z).val

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- The degree-`0` invariant coordinate `z₀ = zeroTateCoord z` is `G/V`-invariant
(it is the underlying vector of an element of `(Hom(A,C)^V)ᴳ`). -/
theorem zeroTateCoord_invariant (z : finiteLayerCycles A C V 0)
    (g' : G ⧸ (V : Subgroup G)) :
    (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).ρ g' (zeroTateCoord A C V z)
      = zeroTateCoord A C V z :=
  ((deflZeroCyclesEquivIso A C V).hom.hom z).property g'

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
theorem zeroTateCoord_add (z z' : finiteLayerCycles A C V 0) :
    zeroTateCoord A C V (z + z') = zeroTateCoord A C V z + zeroTateCoord A C V z' := by
  simp only [zeroTateCoord]
  exact congrArg Subtype.val (map_add (deflZeroCyclesEquivIso A C V).hom.hom z z')

/-- **The raw `i = 0` cup 2-cochain** `G/V × G/V → C^V` induced by `z` and the
fixed degree-2 cocycle `yVrep` of `yV`.  At `p = 0` the cup twisting prefix is
trivial, so this is the invariant coordinate `z₀ = zeroTateCoord z` tensored with
`yVrep (g₁, g₂)` and paired through the finite-layer evaluation coefficient leg
`finiteLayerCupCoeff`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = 0, q = 2) — raw cup 2-cochain
@[implicit_reducible]
noncomputable def finiteLayerCupCochainZeroRaw
    (yVrep : cocycles₂ (Rep.quotientToInvariants A (V : Subgroup G)))
    (z : finiteLayerCycles A C V 0) :
    (G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) →
      Rep.quotientToInvariants C (V : Subgroup G) :=
  letI := (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).hV2
  letI := (Rep.quotientToInvariants A (V : Subgroup G)).hV2
  fun p =>
    (finiteLayerCupCoeff A C V).hom (zeroTateCoord A C V z ⊗ₜ[ℤ] yVrep p)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Cocycle membership.** The raw `i = 0` cup 2-cochain is a `d₂₃`-cocycle of
`C^V`, i.e. lands in `cocycles₂ (Rep.quotientToInvariants C V)`.  This is the direct consequence
of the `G/V`-equivariance and `ℤ`-bilinearity of the evaluation coefficient leg
`finiteLayerCupCoeff`, the invariance of `z₀ = zeroTateCoord z`, and the degree-2
cocycle identity of `yVrep`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = 0, q = 2) — hcocycle at the finite layer
theorem finiteLayerCupCochainZero_mem_cocycles
    (yVrep : cocycles₂ (Rep.quotientToInvariants A (V : Subgroup G)))
    (z : finiteLayerCycles A C V 0) :
    finiteLayerCupCochainZeroRaw A C V yVrep z ∈
      cocycles₂ (Rep.quotientToInvariants C (V : Subgroup G)) := by
  let := (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).hV2
  let := (Rep.quotientToInvariants A (V : Subgroup G)).hV2
  rw [mem_cocycles₂_def]
  intro g h j
  -- Invariance of z₀ = zeroTateCoord z under the `G/V`-action of `Hom(A,C)^V`.
  have hinv := zeroTateCoord_invariant A C V z g
  -- Tensor action on a pure tensor (stated as an element equation to avoid a
  -- dependent-type rewrite under `finiteLayerCupCoeff.hom`).
  have htens : (Rep.quotientToInvariants (homRep A C) (V : Subgroup G) ⊗
      Rep.quotientToInvariants A (V : Subgroup G)).ρ g
        (zeroTateCoord A C V z ⊗ₜ[ℤ] yVrep (h, j))
      = (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).ρ g (zeroTateCoord A C V z)
          ⊗ₜ[ℤ] (Rep.quotientToInvariants A (V : Subgroup G)).ρ g (yVrep (h, j)) := by
    rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]
  simp only [finiteLayerCupCochainZeroRaw]
  -- Push the `ρ_g` past the equivariant, bilinear coefficient leg and cancel z₀.
  rw [← Rep.hom_comm_apply (finiteLayerCupCoeff A C V) g, htens, hinv,
    ← map_sub, ← map_add, ← map_sub, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_add,
    ← TensorProduct.tmul_sub]
  -- The `yVrep` bracket vanishes by its degree-2 cocycle identity.
  rw [(mem_cocycles₂_def (yVrep : (G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) →
        Rep.quotientToInvariants A (V : Subgroup G))).1 yVrep.property g h j,
    TensorProduct.tmul_zero, map_zero]

/-- **Deliverable 1: the additive `i = 0` finite-layer cup cochain map.**  For a
fixed degree-2 cocycle representative `yVrep` of `yV`, the map sending a degree-`0`
Tate cocycle `z` to the degree-2 cocycle `z ∪ yV` of `C^V`, bundled as an
additive homomorphism
`finiteLayerCycles A C V 0 →+ ↥(cocycles₂ (Rep.quotientToInvariants C V))`.
Additivity is linearity in the invariant coordinate `z₀ = zeroTateCoord z`. -/
-- blueprint.tex dual:topological-pairing (b) — finite-layer cup cochain map (i = 0)
@[implicit_reducible]
noncomputable def finiteLayerCupCochainMapZero
    (yVrep : cocycles₂ (Rep.quotientToInvariants A (V : Subgroup G))) :
    finiteLayerCycles A C V 0 →+ ↥(cocycles₂ (Rep.quotientToInvariants C (V : Subgroup G))) :=
  AddMonoidHom.mk'
    (fun z => ⟨finiteLayerCupCochainZeroRaw A C V yVrep z,
      finiteLayerCupCochainZero_mem_cocycles A C V yVrep z⟩)
    (by
      let := (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).hV2
      let := (Rep.quotientToInvariants A (V : Subgroup G)).hV2
      intro z z'
      refine Subtype.ext ?_
      funext p
      simp only [Submodule.coe_add, Pi.add_apply,
        finiteLayerCupCochainZeroRaw, zeroTateCoord_add, add_tmul, map_add])

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
@[simp]
theorem finiteLayerCupCochainMapZero_coe
    (yVrep : cocycles₂ (Rep.quotientToInvariants A (V : Subgroup G)))
    (z : finiteLayerCycles A C V 0) :
    (finiteLayerCupCochainMapZero A C V yVrep z :
        (G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) →
          Rep.quotientToInvariants C (V : Subgroup G))
      = finiteLayerCupCochainZeroRaw A C V yVrep z :=
  rfl

/-! ## Deliverable 2: continuity of the `i = 0` finite-layer cup cochain map -/

-- `finiteLayerCupCoeffEval` and `finiteLayerCupCoeffEval_continuous` are the shared
-- `i = 0`/`i = -1` coefficient-leg objects; they now live in the common base module
-- `CFT/Duality/FiniteLayerCupNegOne.lean` (imported here) so both branches reuse them.

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
theorem finiteLayerCupCochainZeroRaw_apply_eq
    (yVrep : cocycles₂ (Rep.quotientToInvariants A (V : Subgroup G)))
    (z : finiteLayerCycles A C V 0)
    (p : (G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G))) :
    finiteLayerCupCochainZeroRaw A C V yVrep z p
      = finiteLayerCupCoeffEval A C V (yVrep p) (zeroTateCoord A C V z) :=
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Continuity of the invariant coordinate `z ↦ z₀ = zeroTateCoord z`.**  With
the compact `cyclesTopology` on the degree-`0` Tate cocycles (source) and the
compact `coeffTopology` on the coefficient module `Hom(A,C)^V` (target), the
invariant coordinate is continuous.

Proof: `zeroTateCoord z = ((deflZeroCyclesEquivIso A C V).hom.hom z).val`, and
`deflZeroCyclesEquivIso_hom_val` identifies the underlying vector of
`(deflZeroCyclesEquivIso A C V).hom.hom z` with `(cochainsIso₀ …).hom.hom z.val`,
i.e. the evaluation `z.val default` of the degree-`0` Tate term (a `Pi` under
`termTopology`) at the unique `Fin 0`-tuple.  Evaluation and the subtype
inclusion are continuous, giving continuity of the composite.  This mirrors the
internal continuity step `hφV` of `cyclesTopology_continuous_deflZeroCyclesMap`
(`CFT/Duality/ConcreteLayerTransitionZeroContinuous.lean`). -/
-- blueprint.tex dual:topological-pairing (b) — invariant coordinate z ↦ z₀ continuous
theorem zeroTateCoord_continuous (hlc : IsLevelCompact (homRep A C)) :
    @Continuous _ _ (cyclesTopology A C hlc V 0) (coeffTopology A C hlc V)
      (zeroTateCoord A C V) := by
  let cV : Rep ℤ (G ⧸ (V : Subgroup G)) :=
    Rep.quotientToInvariants (homRep A C) (V : Subgroup G)
  let := cV.hV2
  let : Module ℤ (Representation.invariants cV.ρ) := Submodule.module _
  let τVc : TopologicalSpace ↥cV := coeffTopology A C hlc V
  let τVi : TopologicalSpace ↥(Representation.invariants cV.ρ) :=
    TopologicalSpace.induced Subtype.val τVc
  let tZV : TopologicalSpace ↥(finiteLayerCycles A C V 0) := cyclesTopology A C hlc V 0
  let tXV : TopologicalSpace ((tateComplex cV).X 0) := termTopology A C hlc V 0
  -- Continuity of `x ↦ (deflZeroCyclesEquivIso A C V).hom.hom x` into the induced
  -- invariants topology `τVi` (mirrors `hφV` in `ConcreteLayerTransitionZeroContinuous`).
  have hφV : @Continuous _ _ tZV τVi
      (fun x : ↥(finiteLayerCycles A C V 0) => (deflZeroCyclesEquivIso A C V).hom.hom x) := by
    refine continuous_induced_rng.mpr ?_
    have hval : (Subtype.val ∘
          (fun x : ↥(finiteLayerCycles A C V 0) => (deflZeroCyclesEquivIso A C V).hom.hom x))
        = (fun x : ↥(finiteLayerCycles A C V 0) =>
            (groupCohomology.cochainsIso₀ cV).hom.hom (x : (finiteLayerSc A C V 0).X₂)) := by
      funext x; exact deflZeroCyclesEquivIso_hom_val A C V x
    rw [hval]
    have hev : @Continuous _ _ tXV τVc
        (fun f : ((tateComplex cV).X 0) => (groupCohomology.cochainsIso₀ cV).hom.hom f) :=
      (continuous_apply (default : Fin 0 → (G ⧸ (V : Subgroup G)))).congr (fun f => by
        simp only [groupCohomology.cochainsIso₀, LinearEquiv.toModuleIso_hom,
          ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.funUnique_apply,
          Function.eval]
        exact congrArg f (Subsingleton.elim _ _))
    exact hev.comp continuous_induced_dom
  -- `zeroTateCoord = Subtype.val ∘ (deflZeroCyclesEquivIso.hom.hom)`.
  exact (continuous_induced_dom (f := Subtype.val)).comp hφV

/-- **Continuity of the `i = 0` cup 2-cochain at a fixed coordinate `p`.**  For
each `(g₁, g₂)`, `z ↦ φ(z₀ ⊗ yVrep (g₁, g₂))` is continuous into `C^V`
(`c2CoeffTopology`), being the composite of the continuous invariant coordinate
`zeroTateCoord` (`zeroTateCoord_continuous`) with the continuous coefficient leg
evaluated at the fixed point `yVrep (g₁, g₂)` (`finiteLayerCupCoeffEval_continuous`). -/
-- blueprint.tex dual:topological-pairing (b) — per-coordinate continuity of the i = 0 cup
-- 2-cochain
theorem finiteLayerCupCochainZero_continuous_coord
    (hA : IsDiscrete A) (hlcC : IsLevelCompact C)
    (hlc : IsLevelCompact (homRep A C))
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hlcC U)
    (yVrep : cocycles₂ (Rep.quotientToInvariants A (V : Subgroup G)))
    (p : (G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G))) :
    @Continuous _ _ (cyclesTopology A C hlc V 0) (c2CoeffTopology C hlcC V)
      (fun z => finiteLayerCupCochainZeroRaw A C V yVrep z p) := by
  let tZV : TopologicalSpace ↥(finiteLayerCycles A C V 0) := cyclesTopology A C hlc V 0
  let τVc : TopologicalSpace ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) :=
    coeffTopology A C hlc V
  let τCc : TopologicalSpace ↥(Rep.quotientToInvariants C (V : Subgroup G)) :=
    c2CoeffTopology C hlcC V
  have h :=
    (finiteLayerCupCoeffEval_continuous A C hlc V hA hlcC hlctop (yVrep p)).comp
      (zeroTateCoord_continuous A C V hlc)
  refine h.congr (fun z => ?_)
  exact (finiteLayerCupCochainZeroRaw_apply_eq A C V yVrep z p).symm

/-- **Deliverable 2: continuity of the `i = 0` finite-layer cup cochain map.**
With the compact `cyclesTopology` on the degree-`0` Tate cocycles of `Hom(A,C)^V`
(source, `CFT/Duality/FiniteLayerCompact.lean`) and the compact
`cocyclesTwoTopology` on the degree-2 cocycles of `C^V` (target,
`dual-1-3-1-1-1-1`, `CFT/Duality/FiniteLayerC2Compact.lean`), the additive cup
cochain map `finiteLayerCupCochainMapZero A C V yVrep` is continuous.

Proof: continuity into the induced subtype topology `cocyclesTwoTopology`
(`continuous_induced_rng`) reduces to continuity into the product cochain group
`c2FunTop`, which is checked coordinatewise (`continuous_pi`); each coordinate is
`finiteLayerCupCochainZero_continuous_coord`.

The hypotheses `hA`, `hlcC`, `hlctop` pin the free source topology to the induced
`homRepLayerTopology` under which evaluation at `A`-points is continuous — the same
de-over-generalization used by `finiteLayerCupChar_continuous`
(`CFT/Duality/TopologicalDual.lean`), not a strengthening of the blueprint claim.
Composed with `cocyclesTwoClassMap_continuous` (`dual-1-3-1-1-1-1`), this yields
the continuous leg `Z⁰(Hom(A,C)^V) → Z²(C^V) → H²(C^V)` feeding
`finiteLayerCupChar_continuous`. -/
-- blueprint.tex dual:topological-pairing (b) — continuity of the i = 0 cup cochain map
theorem finiteLayerCupCochainMapZero_continuous
    (hA : IsDiscrete A) (hlcC : IsLevelCompact C)
    (hlc : IsLevelCompact (homRep A C))
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hlcC U)
    (yVrep : cocycles₂ (Rep.quotientToInvariants A (V : Subgroup G))) :
    @Continuous _ _ (cyclesTopology A C hlc V 0) (cocyclesTwoTopology C hlcC V)
      (finiteLayerCupCochainMapZero A C V yVrep) := by
  let tZV : TopologicalSpace ↥(finiteLayerCycles A C V 0) := cyclesTopology A C hlc V 0
  let τCc : TopologicalSpace ↥(Rep.quotientToInvariants C (V : Subgroup G)) :=
    c2CoeffTopology C hlcC V
  let tC2 : TopologicalSpace
      ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) →
        ↥(Rep.quotientToInvariants C (V : Subgroup G))) :=
    c2FunTop C hlcC V _
  refine continuous_induced_rng.mpr ?_
  refine continuous_pi (fun p => ?_)
  exact finiteLayerCupCochainZero_continuous_coord A C V hA hlcC hlc hlctop yVrep p

end TateCohomology
