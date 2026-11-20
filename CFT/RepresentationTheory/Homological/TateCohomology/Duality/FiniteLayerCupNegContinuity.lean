/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FiniteLayerCupNegMap

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairing


/-!
# Duality — continuity of the `i ≤ -2` finite-layer cup cochain map into `Z²(C^V)`

This module supplies the **continuity leg** (child `dual-1-3-1-1-1-2-3-2`) of the
`i ≤ -2` branch of the Hom-side cup leg of `dual:topological-pairing`(b).  Building
on the finite-layer cup cochain map `finiteLayerCupNegMap` of
`dual-1-3-1-1-1-2-3-1` (`CFT/Duality/FiniteLayerCupNegMap.lean`), it proves the map
is **continuous** from the compact degree-`i` Tate cocycle model
`cyclesTopology A C hlc V (Int.negSucc n)`
(`CFT/Duality/FiniteLayerCompact.lean`) into the compact degree-2 cocycle model
`cocyclesTwoTopology C hC V` (`CFT/Duality/FiniteLayerC2Compact.lean`).

## Threading hypotheses (de-over-generalization, not a strengthening)

As documented in `finiteLayerCupChar_continuous`
(`CFT/Duality/TopologicalDual.lean`), evaluation of a hom at an `A`-point is
continuous **only** for the *actual* level-compact topology
`homRepLayerTopology A C hA hC` on `Hom(A,C)^V`, never for an arbitrary
`IsLevelCompact` structure (which only guarantees `continuous_sigmaMap`).  So the
continuity theorem carries the same threading hypotheses as its consumer:
`hA : IsDiscrete A`, `hC : IsLevelCompact C`, and
`hlctop : ∀ U, hlc.topology U = homRepLayerTopology A C hA hC U`.  These pin the
*free* `hlc.topology` field to the induced topology under which
`continuous_homRepEv_coord` applies; the instantiation via `homRep_isLevelCompact`
discharges `hlctop` by `rfl`, so no generality is lost and no blueprint hypothesis
is added.

## Main results

* `TateCohomology.finiteLayerCupCoeffNeg_apply_continuous` — for a fixed `w : A^V` the
  coefficient pairing `m ↦ finiteLayerCupCoeffNeg (m ⊗ₜ w)` is continuous.
* `TateCohomology.finiteLayerCupNegMap_continuous` — the finite-layer cup cochain map
  is continuous from `cyclesTopology` into `cocyclesTwoTopology`.

blueprint.tex `cup:tate-explicit` (Prop. 2.14, case `p ≤ -2`);
`dual:topological-pairing`(a)/(b).
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct
open ContinuousCohomology ClassFieldTheory TateCohomology groupCohomology
open TateCohomology (evalPairing)
open groupCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hA : IsDiscrete A) (hC : IsLevelCompact C)
  (hlc : IsLevelCompact (homRep A C)) (V : OpenNormalSubgroup G)

/-- **The finite-layer coefficient pairing at a fixed `A`-point** `w`, as a plain
function `Hom(A,C)^V → C^V`, `m ↦ finiteLayerCupCoeffNeg (m ⊗ₜ w)`.  The two
`letI`s pin the `Rep`-carried `ℤ`-module structure (`Rep.hV2`) on the fixed-point
modules, so the tensor `m ⊗ₜ[ℤ] w` uses the same module instance as
`groupCohomology.tateNegCupCochain` (avoiding the `AddCommGroup.toIntModule` vs `Rep.hV2`
defeq clash that a bare `⊗ₜ[ℤ]` on the concrete fixed-point carriers triggers). -/
-- blueprint.tex dual:topological-pairing (a) — finite-layer coeff pairing at a fixed A-point
noncomputable abbrev finiteLayerCupCoeffNegRight
    (w : Rep.quotientToInvariants A (V : Subgroup G)) :
    Rep.quotientToInvariants (homRep A C) (V : Subgroup G) →
      Rep.quotientToInvariants C (V : Subgroup G) :=
  letI : Module ℤ ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) :=
    (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).hV2
  letI : Module ℤ ↥(Rep.quotientToInvariants A (V : Subgroup G)) :=
    (Rep.quotientToInvariants A (V : Subgroup G)).hV2
  fun m => (finiteLayerCupCoeffNeg A C V).hom (m ⊗ₜ[ℤ] w)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
set_option backward.isDefEq.respectTransparency false in
/-- **Underlying `C`-value of the finite-layer coefficient pairing**: for `m ∈
Hom(A,C)^V` and `w ∈ A^V`, the coefficient pairing `finiteLayerCupCoeffNegRight w m`
evaluates the hom `m` at the `A`-point `w`.  This is the element-level content of
`evalPairing`: `φ(m ⊗ w) = fixedRepMap(evalPairing)(tensorCoeff(m ⊗ w))`, whose
underlying vector is `m.1(w.1)` (via `tensorCoeff_hom_apply_tmul`, `fixedRepMap_val`,
`evalPairing_hom_tmul`). -/
-- blueprint.tex dual:topological-pairing (a) — coeff pairing value = evaluation m(w)
theorem finiteLayerCupCoeffNegRight_coe (w : Rep.quotientToInvariants A (V : Subgroup G))
    (m : Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) :
    ((finiteLayerCupCoeffNegRight A C V w m : Rep.quotientToInvariants C (V : Subgroup G)) : C)
      = homRepApply A C m.val w.val := by
  let : Module ℤ ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) :=
    (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).hV2
  let : Module ℤ ↥(Rep.quotientToInvariants A (V : Subgroup G)) :=
    (Rep.quotientToInvariants A (V : Subgroup G)).hV2
  change ((finiteLayerCupCoeffNeg A C V).hom (m ⊗ₜ[ℤ] w) : C) = homRepApply A C m.val w.val
  rfl

/-- **Continuity of the finite-layer evaluation coefficient pairing at a fixed
`A`-point** (`dual:topological-pairing`(a), branch `i ≤ -2`).  For a fixed
`w : A^V`, the coefficient map `finiteLayerCupCoeffNegRight w`
(`= evalPairing`-realisation evaluating the hom `m` at the `A`-point `w`) is
continuous from the compact Hom-layer topology `hlc.topology V` into the compact
coefficient topology `hC.topology V` — provided `hlc.topology` is the *actual*
evaluation-induced topology `homRepLayerTopology` (`hlctop`).

Proof: reduce along the closed embedding `C^V ↪ C^W` (`W := V ⊓ homRepFix`,
`sigmaMap C 1`), then write `w = ∑ᵢ cᵢ aᵢ` in the finite generating family
`homRepGen` (`homRepGen_repr`), so the coefficient map becomes the finite
ℤ-combination `m ↦ ∑ᵢ cᵢ · homRepEv m i` of the per-generator coordinate
evaluations, each continuous by `continuous_homRepEv_coord`. -/
-- blueprint.tex dual:topological-pairing (a) — coefficient pairing continuous at fixed A-point
theorem finiteLayerCupCoeffNeg_apply_continuous
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hC U)
    (w : Rep.quotientToInvariants A (V : Subgroup G)) :
    @Continuous _ _ (hlc.topology V.toOpenSubgroup) (hC.topology V.toOpenSubgroup)
      (finiteLayerCupCoeffNegRight A C V w) := by
  -- Length (~55 lines): necessary — the closed-embedding reduction `C^U ↪ C^W` (topology
  -- instances, `sigmaMap` continuity and injectivity) and the pointwise finite-sum identity
  -- `m(∑ cᵢ aᵢ) = ∑ cᵢ m(aᵢ)` under the pinned `Module ℤ` instances are both needed.
  -- No general lemma to extract: the embedding facts are one-line applications of the
  -- `IsLevelCompact` API, and the sum identity is specific to `homRepGen`/`homRepEv`.
  -- Strategy is direct (no circularity); the `letI` pins are what the length pays for.
  classical
  -- Pin the free `hlc.topology` to the evaluation-induced `homRepLayerTopology`.
  rw [hlctop V.toOpenSubgroup]
  set U : OpenSubgroup G := V.toOpenSubgroup with hU
  set W : OpenSubgroup G := homRepW A hA U with hW
  let tSrc : TopologicalSpace (invSub (homRep A C) U) := homRepLayerTopology A C hA hC U
  let tU : TopologicalSpace (invSub C U) := hC.topology U
  let tW : TopologicalSpace (invSub C W) := hC.topology W
  have : CompactSpace (invSub C U) := hC.compactSpace U
  have : T2Space (invSub C W) := hC.t2Space W
  have : IsTopologicalAddGroup (invSub C W) := hC.topologicalAddGroup W
  -- `W = U ⊓ V ⊆ U`, so `sigmaMap C 1` is the inclusion `C^U ↪ C^W`.
  have hWV : ∀ v : G, v ∈ W → (1 : G)⁻¹ * v * (1 : G) ∈ U := by
    intro v hv
    rw [hW, homRepW, OpenSubgroup.mem_inf] at hv
    simpa using hv.1
  set incl := sigmaMap C (1 : G) hWV with hincl
  have hinclcont : @Continuous _ _ tU tW incl :=
    hC.continuous_sigmaMap U W (1 : G) hWV
  have hinclinj : Function.Injective incl := by
    intro x y hxy
    apply Subtype.ext
    have h1 := congrArg Subtype.val hxy
    simpa only [hincl, sigmaMap_apply, map_one, one_apply_eq_self] using h1
  have hemb : @Topology.IsEmbedding _ _ tU tW incl :=
    (hinclcont.isClosedEmbedding hinclinj).isEmbedding
  -- Reduce continuity into `C^U` along the closed embedding `incl : C^U ↪ C^W`.
  change Continuous (finiteLayerCupCoeffNegRight A C V w)
  rw [hemb.continuous_iff]
  -- Pin `C.hV2` as the ambient `Module ℤ ↑C` so the level-compact coercions elaborate
  -- against the submodule's own module (avoiding the `AddCommGroup.toIntModule` clash).
  let iC : Module ℤ (↑C : Type) := C.hV2
  -- Write `w` as a ℤ-combination of the generators `aᵢ` of `A` (canonical `zsmul`).
  obtain ⟨c, hc⟩ := homRepGen_repr A w.val
  -- The reduced map is the finite ℤ-sum of the continuous per-generator evaluations.
  have hsum : Continuous
      (fun m : invSub (homRep A C) U => ∑ i, c i • homRepEv A C hA U m i) := by
    refine continuous_finsetSum Finset.univ (fun i _ => ?_)
    exact (continuous_homRepEv_coord A C hA hC U i).const_smul (c i)
  refine hsum.congr (fun m => ?_)
  -- Pointwise: `∑ᵢ cᵢ • m(aᵢ) = incl(m(w))`, as elements of `C^W`.
  apply Subtype.ext
  rw [Function.comp_apply, hincl, sigmaMap_apply, map_one, one_apply_eq_self,
    finiteLayerCupCoeffNegRight_coe, ← hc]
  -- View `m.1` as the pinned linear map, and the coercion `C^W → C` as the submodule
  -- inclusion.  Both `m.1` and the coercion are additive, so `map_sum`/`map_zsmul`
  -- fire over the *canonical* `ℤ`-action, sidestepping the `C.hV2` vs
  -- `AddCommGroup.toIntModule` `Module ℤ` diamond that `SetLike.val_smul`/`map_smul`
  -- would trigger.
  let L : homRepLM A C := m.val
  have happ : ∀ a : ↑A, homRepApply A C m.val a = L a := fun _ => rfl
  rw [happ, ← Submodule.subtype_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_zsmul, map_zsmul, Submodule.subtype_apply, homRepEv_apply_coe, happ]

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
open scoped Classical in
/-- **Continuity of one coordinate of the cocycle bridge** (step 1 of
`finiteLayerCupNegMap_continuous`).  For each `τ : Fin (n + 1) → G/V`, the map sending a
degree-`i` Tate cocycle `x` (`i = Int.negSucc n`) to the `τ`-coordinate of its
complete-resolution value function `negSuccTateValue A C V n x` is continuous from the
cocycle model `cyclesTopology` into the Hom-layer coefficient topology `coeffTopology`:
it is `Subtype.val`, then `expand` (`continuous_expand`), then a coordinate projection. -/
-- blueprint.tex dual:topological-pairing (b) — the cocycle bridge is coordinatewise continuous
theorem continuous_negSuccTateValue_apply (n : ℕ) (τ : Fin (n + 1) → (G ⧸ (V : Subgroup G))) :
    @Continuous _ _ (cyclesTopology A C hlc V (Int.negSucc n)) (coeffTopology A C hlc V)
      (fun x : ↥(finiteLayerCycles A C V (Int.negSucc n)) =>
        (negSuccTateValue A C V n x :
            (Fin (n + 1) → (G ⧸ (V : Subgroup G))) →
              ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G)))
          τ) := by
  let tMH : TopologicalSpace ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) :=
    coeffTopology A C hlc V
  -- `x ↦ x.1` continuous into the Tate term topology.
  let tX₂ : TopologicalSpace ((finiteLayerSc A C V (Int.negSucc n)).X₂) :=
    termTopology A C hlc V (Int.negSucc n)
  have hval1 : @Continuous _ _ (cyclesTopology A C hlc V (Int.negSucc n)) tX₂ Subtype.val :=
    continuous_induced_dom
  -- `expand` continuous into the value-function topology (domain retyped to `X₂`).
  have hexp : @Continuous _ _ tX₂ (valueFunTopology A C hlc V n)
      (expand (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) n) :=
    continuous_expand A C hlc V n
  -- coordinate `v ↦ v.val τ` continuous from the value-function topology.
  have hcoord : @Continuous _ _ (valueFunTopology A C hlc V n) tMH
      (fun v : Rep.EquivariantValueFun (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
          (Fin (n + 1) → (G ⧸ (V : Subgroup G))) =>
        (v : (Fin (n + 1) → (G ⧸ (V : Subgroup G))) →
            ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) τ) :=
    (continuous_apply τ).comp continuous_induced_dom
  -- Assemble; `negSuccTateValue = expand ∘ Subtype.val`.
  have hcomp := (hcoord.comp hexp).comp hval1
  refine hcomp.congr fun x => ?_
  rw [negSuccTateValue_eq]
  rfl

/-- **Continuity of the `i ≤ -2` finite-layer cup cochain map**
(`dual:topological-pairing`(b), child `dual-1-3-1-1-1-2-3-2`).  For a fixed
inhomogeneous cocycle representative `yRep` of `yV` (cocycle witness `hy`), the
finite-layer cup cochain map `finiteLayerCupNegMap` sending a degree-`i` Tate
cocycle `x` to the degree-2 cocycle `x ∪ yV` of `C^V` is continuous from the
compact Tate cocycle model `cyclesTopology A C hlc V (Int.negSucc n)` into the
compact degree-2 cocycle model `cocyclesTwoTopology C hC V`.

Route: continuity into the induced `cocyclesTwoTopology` reduces
(`continuous_induced_rng`) to continuity of `Subtype.val ∘ map` into `c2FunTop`
over `G/V × G/V`.  The underlying degree-2 cochain is the `(Fin 2 → G/V)`-indexed
`finiteLayerCupNegCochain` reindexed by `piFinTwoEquiv` (a continuous coordinate
reindexing, `hval`/`hreindex`).  Each `(Fin 2 → G/V)`-coordinate value on `σ` is a
FINITE `τ`-sum (`tateNegCupCochain_apply`, via `Phi`) of coefficient-pairing
evaluations `finiteLayerCupCoeffNeg ((bridge x) τ ⊗ wστ)` with `wστ` a FIXED
`Psi yRep`-value; `x ↦ (bridge x) τ` is continuous (`continuous_expand` +
coordinate projection), the pairing `m ↦ finiteLayerCupCoeffNeg (m ⊗ wστ)` is
continuous (`finiteLayerCupCoeffNeg_apply_continuous`), and finite sums of
continuous maps into the topological group `C^V` are continuous
(`continuous_finsetSum`). -/
-- blueprint.tex dual:topological-pairing (b) — finite-layer cup cochain map continuous (i ≤ -2)
theorem finiteLayerCupNegMap_continuous (n : ℕ) [NeZero n]
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hC U)
    (yRep : (Fin ((n + 1) + 2) → (G ⧸ (V : Subgroup G))) →
      Rep.quotientToInvariants A (V : Subgroup G))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G))
      ((n + 1) + 2) yRep = 0) :
    @Continuous _ _ (cyclesTopology A C hlc V (Int.negSucc n)) (cocyclesTwoTopology C hC V)
      (finiteLayerCupNegMap A C V n yRep hy) := by
  -- Length (~70 lines, 100+ at port-source): step 1 (coordinatewise continuity of the
  -- cocycle bridge) was extracted as `continuous_negSuccTateValue_apply`.  What remains is
  -- necessary: the per-`σ` finite-sum continuity, the `piFinTwoEquiv` reindexing and the
  -- identification of `Subtype.val ∘ finiteLayerCupNegMap` with the reindexed cochain,
  -- each a few lines plus the explicit topologies they are stated against.  The definitions
  -- are right (all wrappers, `@[implicit_reducible]`); strategy is direct, not circular.
  classical
  -- Topologies on the fixed-point coefficient modules and the cocycle model.
  let tMH : TopologicalSpace ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) :=
    coeffTopology A C hlc V
  let tMC : TopologicalSpace ↥(Rep.quotientToInvariants C (V : Subgroup G)) :=
    c2CoeffTopology C hC V
  have tgMC : @IsTopologicalAddGroup _ tMC _ :=
    c2CoeffTopology_topologicalAddGroup C hC V
  let tCyc : TopologicalSpace ↥(finiteLayerCycles A C V (Int.negSucc n)) :=
    cyclesTopology A C hlc V (Int.negSucc n)
  -- The reindexing equivalence `(Fin 2 → G/V) ≃ (G/V × G/V)`.
  set e : (Fin 2 → (G ⧸ (V : Subgroup G))) ≃ ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G))) :=
    piFinTwoEquiv fun _ => (G ⧸ (V : Subgroup G)) with he
  -- The product topology on the `(Fin 2 → G/V)`-indexed cochains.
  let tFT2 : TopologicalSpace
      ((Fin 2 → (G ⧸ (V : Subgroup G))) → ↥(Rep.quotientToInvariants C (V : Subgroup G))) :=
    c2FunTop C hC V (Fin 2 → (G ⧸ (V : Subgroup G)))
  -- ------------------------------------------------------------------
  -- STEP 2: per-`σ` continuity of the underlying cochain value.
  -- ------------------------------------------------------------------
  have hcochain : ∀ σ : Fin 2 → (G ⧸ (V : Subgroup G)),
      @Continuous _ _ tCyc tMC
        (fun x : ↥(finiteLayerCycles A C V (Int.negSucc n)) =>
          finiteLayerCupNegCochain A C V n yRep x σ) := by
    intro σ
    simp only [finiteLayerCupNegCochain, Phi, LinearMap.coe_mk, AddHom.coe_mk,
      tateNegCupCochain_apply]
    refine continuous_finsetSum Finset.univ (fun τ _ => ?_)
    exact (finiteLayerCupCoeffNeg_apply_continuous A C hA hC hlc V hlctop _).comp
      (continuous_negSuccTateValue_apply A C hlc V n τ)
  -- ------------------------------------------------------------------
  -- STEP 3: continuity of `x ↦ finiteLayerCupNegCochain … x` into `c2FunTop`.
  -- ------------------------------------------------------------------
  have hg : @Continuous _ _ tCyc tFT2
      (fun x : ↥(finiteLayerCycles A C V (Int.negSucc n)) =>
        finiteLayerCupNegCochain A C V n yRep x) :=
    continuous_pi (fun σ => hcochain σ)
  -- ------------------------------------------------------------------
  -- STEP 4: continuity of the reindexing `(Fin 2 → G/V) → (G/V × G/V)`.
  -- ------------------------------------------------------------------
  have hreindexfun : ⇑(cochainsIso₂ (Rep.quotientToInvariants C (V : Subgroup G))).hom.hom
      = fun f : (Fin 2 → (G ⧸ (V : Subgroup G))) → ↥(Rep.quotientToInvariants C (V : Subgroup G)) =>
          fun p => f (e.symm p) := by
    funext f p; rfl
  have hreindex : @Continuous _ _ tFT2
      (c2FunTop C hC V ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G))))
      ⇑(cochainsIso₂ (Rep.quotientToInvariants C (V : Subgroup G))).hom.hom := by
    rw [hreindexfun]
    exact continuous_pi (fun p => continuous_apply (e.symm p))
  -- ------------------------------------------------------------------
  -- STEP 5: identify `Subtype.val ∘ finiteLayerCupNegMap` with the reindexed cochain.
  -- ------------------------------------------------------------------
  have hval : ∀ x : ↥(finiteLayerCycles A C V (Int.negSucc n)),
      (Subtype.val (finiteLayerCupNegMap A C V n yRep hy x) :
          (G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) →
            ↥(Rep.quotientToInvariants C (V : Subgroup G)))
        = (cochainsIso₂ (Rep.quotientToInvariants C (V : Subgroup G))).hom.hom
            (finiteLayerCupNegCochain A C V n yRep x) := by
    intro x
    have hkey := isoCocycles₂_hom_comp_i_apply (Rep.quotientToInvariants C (V : Subgroup G))
      (cocyclesMk (finiteLayerCupNegCochain A C V n yRep x)
        (finiteLayerCupNegCochain_isCocycle A C V n yRep hy x))
    rw [groupCohomology.iCocycles_mk] at hkey
    convert hkey using 1 <;> rfl
  -- ------------------------------------------------------------------
  -- Assemble: continuity into the induced `cocyclesTwoTopology`.
  -- ------------------------------------------------------------------
  refine continuous_induced_rng.mpr ?_
  refine (hreindex.comp hg).congr ?_
  intro x
  exact (hval x).symm

end TateCohomology
