/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.FiniteLayerC2Compact
import CFT.Duality.FiniteLayerCompact
import CFT.Cup.TateExplicit
import CFT.TateNakayama.Duality
import CFT.ProfiniteCup.Basic
import CFT.FiniteReciprocity.Inflation

/-!
# Duality — the `i = -1` finite-layer cup cochain map (scaffold)

This module scaffolds the `i = -1` branch (`dual-1-3-1-1-1-2-2`) of the
cochain-level finite-layer cup character `z ↦ z ∪ yV`
(`dual:topological-pairing`(b)).  For a fixed inhomogeneous `3`-cochain
representative `yRep` of `yV ∈ H³(G/V, A^V)` (degree `2 - i = 3`), it builds a
genuine additive map

  `finiteLayerCycles A C V (-1) → ↥(cocycles₂ (Rep.quotientToInvariants C V))`

from the degree-`(-1)` Tate-complex cocycles of `Hom(A,C)^V` into the compact
model of the degree-2 cocycles of `C^V` (`dual-1-3-1-1-1-1`), induced by the
explicit `p = -1` cup cochain `CFT.Cup.tateNegOneCupCochain` composed with the
finite-layer evaluation coefficient leg
`tensorCoeff (homRep A C) A V ≫ fixedRepMap ((homRep A C) ⊗ A) C (evalPairing A C) V`
(the *same* `φ` used by `CFT.ProfiniteCup.profiniteLayerCup`), over the finite
group `G/V`.

The three obligations of the parent branch:

* `finiteLayerCupCochainNegOne_mem_cocycles` — the produced 2-cochain is a
  `d₂₃`-cocycle.  **Proved** (`dual-1-3-1-1-1-2-2-2`): the `(-1)`-cocycle condition
  places `negOneTateCoord z ∈ ₙM`, and `tateNegOneCupCochain_isCocycle` supplies the
  inhomogeneous `2`-cocycle identity, translated to the `d₂₃` form on `G×G`.
* `finiteLayerCupCochainNegOne_continuous` — continuity for the compact
  `cyclesTopology` / `cocyclesTwoTopology`.  **Proved** (`dual-1-3-1-1-1-2-2-2`):
  the per-coordinate value is the finite sum `∑_τ finiteLayerCupCoeffEval …`, a
  composite of `negOneTateCoord_continuous`, `coeffTopology_continuous_rho`, and
  the shared coefficient leg `finiteLayerCupCoeffEval_continuous`
  (`dual-1-3-1-1-1-2-1-2-1`).  Uses the same `homRepLayerTopology` pin (`hA`,
  `hlctop`) as the `i = 0` branch and the rest of the finite-layer continuity chain.
* `finiteLayerCupCochainNegOne_homology_agreement` — after post-composing with
  the class map `H2π`, the map represents `finiteLayerCupChar … (-1) … V yV`
  through the homology models (`sorry -- proof: dual-1-3-1-1-1-2-2-3`).

## Reuse

`CFT.Cup.tateNegOneCupCochain` / `tateNegOneCupCochain_apply`
(`CFT/Cup/TateExplicit.lean`); `finiteLayerCycles` / `cyclesTopology`
(`CFT/Duality/FiniteLayerCompact.lean`); `cocycles₂` / `cocyclesTwoTopology` /
`H2π` (`CFT/Duality/FiniteLayerC2Compact.lean` + Mathlib low-degree API);
`CFT.ProfiniteCohomology.tensorCoeff` / `fixedRepMap`;
`CFT.TateNakayama.evalPairing`; `CFT.ProfiniteCup.profiniteLayerCup` /
`profiniteLayerCup_eq_map`; `finiteLayerCupChar` / `finiteLayerHomologyEquiv`
(`CFT/Duality/TopologicalDual.lean`).

Faithful to blueprint `cup:tate-explicit` (Prop. 2.14, `p = -1`) and
`dual:topological-pairing`(b).
-/

open CategoryTheory MonoidalCategory TensorProduct
open CFT.ProfiniteCohomology CFT.ClassFormations CFT.Foundations CFT.Cup
open groupCohomology

namespace CFT.Duality

-- Enumerations from `[Finite _]` (the source carried a file-level `attribute [local instance]
-- Fintype.ofFinite`, forbidden by rule 1; a named local instance is `instanceReducible`, so
-- statements stay defeq-interchangeable with the `Fintype.ofFinite _` spelling; TechDebt.md §21).
private noncomputable local instance instFintypeOfFiniteFiniteLayerCupNegOne (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hlc : IsLevelCompact (homRep A C)) (V : OpenNormalSubgroup G)

/-- **The finite-layer evaluation coefficient leg** at `V` for the `i = -1`
cup, over the finite group `G/V`: the coefficient map
`(Hom(A,C))^V ⊗ A^V ⟶ C^V` obtained by first assembling the invariant tensor
`tensorCoeff (homRep A C) A V : (Hom(A,C))^V ⊗ A^V → ((Hom(A,C)) ⊗ A)^V`, then
applying the evaluation pairing on the fixed points
`fixedRepMap ((homRep A C) ⊗ A) C (evalPairing A C) V`.  This is *exactly* the
`φ` that `CFT.ProfiniteCup.profiniteLayerCup (homRep A C) A C (evalPairing A C)`
uses, so the homology-agreement obligation matches through
`profiniteLayerCup_eq_map`. -/
-- blueprint.tex dual:topological-pairing (b) — finite-layer eval coeff leg
-- (the φ of `profiniteLayerCup`, matched exactly)
@[implicit_reducible]
noncomputable def finiteLayerCupCoeff :
    (Rep.quotientToInvariants (homRep A C) (V : Subgroup G) ⊗ Rep.quotientToInvariants A
        (V : Subgroup G)) ⟶
      Rep.quotientToInvariants C (V : Subgroup G) :=
  tensorCoeff (homRep A C) A (V : Subgroup G) ≫
    fixedRepMap ((homRep A C) ⊗ A) C (evalPairing A C) (V : Subgroup G)

/-- **The degree-`(-1)` Tate coordinate of a cocycle** `z ∈ finiteLayerCycles A C V (-1)`.
The degree-`(-1)` Tate-complex term is
`(tateComplex (Rep.quotientToInvariants (homRep A C) V)).X (-1) = (Fin 0 → G/V) →₀ (Hom(A,C))^V`,
a `Finsupp` over the singleton `Fin 0 → G/V`; this returns its unique coordinate
value `x := z ()`, the norm-kernel representative `x ∈ ₙ((Hom(A,C))^V)` that feeds
`tateNegOneCupCochain`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1) — the ₙM representative x = z ()
@[implicit_reducible]
noncomputable def negOneTateCoord (z : finiteLayerCycles A C V (-1)) :
    Rep.quotientToInvariants (homRep A C) (V : Subgroup G) :=
  (show (Fin 0 → G ⧸ (V : Subgroup G)) →₀ Rep.quotientToInvariants (homRep A C)
      (V : Subgroup G) from z.1)
    (fun i => i.elim0)

/-- **The raw `i = -1` cup 2-cochain** `G/V × G/V → C^V` induced by `z` and the
fixed `3`-cochain `yRep` of `yV`.  It is the explicit `p = -1` cup cochain
`tateNegOneCupCochain … 2 x yRep` (`m = 2`, `q = 3`) at the coefficient leg
`finiteLayerCupCoeff`, with `x = negOneTateCoord z`, reindexed from `Fin 2 → G/V`
to `G/V × G/V` via `![·,·]`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1, q = 3) — raw cup 2-cochain
@[implicit_reducible]
noncomputable def finiteLayerCupCochainNegOneRaw
    (yRep : (Fin 3 → G ⧸ (V : Subgroup G)) → Rep.quotientToInvariants A (V : Subgroup G))
    (z : finiteLayerCycles A C V (-1)) :
    (G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) → Rep.quotientToInvariants C (V : Subgroup G) :=
  fun p =>
    tateNegOneCupCochain (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
        (Rep.quotientToInvariants A (V : Subgroup G))
      (Rep.quotientToInvariants C (V : Subgroup G)) (finiteLayerCupCoeff A C V) 2
      (negOneTateCoord A C V z) yRep ![p.1, p.2]

-- BUMP: `↑(finiteLayerSc A C V (-1)).X₂` vs the `Finsupp` chains carrier is `default`-defeq only
-- (A.1); the `Finsupp.sum_fintype` rewrite motive needs the `.types` knob.
set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Deliverable 2 (cocycle membership).** The raw `i = -1` cup 2-cochain is a
`d₂₃`-cocycle of `C^V`, i.e. lands in `cocycles₂ (Rep.quotientToInvariants C V)`.  This falls out
of the explicit `p = -1` cocycle lemma `tateCup_explicit_pNegOne_q_ge_two`
(`CFT/Cup/TateExplicit.lean`, `q = 3 ≥ 2`) together with `z.property` (the
degree-`(-1)` cocycle condition placing `negOneTateCoord z ∈ ₙM = ker N_G`) and
the `3`-cocycle hypothesis `hy` on `yRep`.  Deferred to `dual-1-3-1-1-1-2-2-2`. -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1, q = 3) — hcocycle at the finite layer
theorem finiteLayerCupCochainNegOne_mem_cocycles
    (yRep : (Fin 3 → G ⧸ (V : Subgroup G)) → Rep.quotientToInvariants A (V : Subgroup G))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G)) 3 yRep = 0)
    (z : finiteLayerCycles A C V (-1)) :
    finiteLayerCupCochainNegOneRaw A C V yRep z ∈ cocycles₂ (Rep.quotientToInvariants C
        (V : Subgroup G)) := by
  -- Pin the `ℤ`-module instance of the coefficient carrier to the one carried by the
  -- representation (`.hV2`), so `Representation.norm` elaborates against the same instance
  -- `(Rep.quotientToInvariants …).ρ` uses (avoiding the `AddCommGroup.toIntModule` vs `hV2` clash
  -- for `Rep ℤ`).
  -- cf. `FiniteLayerCompact.termTopology_continuous_tateNorm`.
  let : Module ℤ (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) :=
    (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).hV2
  let : Module ℤ (Rep.quotientToInvariants C (V : Subgroup G)) := (Rep.quotientToInvariants C
      (V : Subgroup G)).hV2
  -- The degree-`(-1)` cocycle condition on `z` places `x = negOneTateCoord z` in the
  -- norm kernel `ₙM = ker N_G`: `z` lies in `ker (d (-1) 0) = ker (Rep.tateNorm M)`,
  -- and `Rep.tateNorm` evaluates to `x ↦ N_G x` at the unique coordinate.
  have hx : (CFT.Foundations.normCoinvariantsToInvariants
        (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).hom
        (((Rep.coinvariantsMk ℤ (G ⧸ (V : Subgroup G))).app
          (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).hom
              (negOneTateCoord A C V z)) = 0 := by
    -- `z ∈ ker (tateComplex.d (-1) 0) = ker (Rep.tateNorm M)`.
    have hk : (Rep.tateNorm (Rep.quotientToInvariants (homRep A C)
        (V : Subgroup G))).hom z.val = 0 := by
      have h0 := LinearMap.mem_ker.mp z.property
      change ((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).d (-1)
          ((ComplexShape.up ℤ).next (-1))).hom z.val = 0 at h0
      rwa [show (ComplexShape.up ℤ).next (-1) = 0 from ComplexShape.next_eq' _ (by simp),
        tateComplex_d_neg_one] at h0
    -- `Rep.tateNorm M` evaluated at the empty tuple is the norm `N_G` of the coordinate
    -- (`.hV2` pinned above, so `.ρ.norm` elaborates cleanly).
    apply normCoinvariants_eq_zero_of_sum_rho
    have hval : ⇑((Rep.tateNorm (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).hom) z.val
        = fun _ : (Fin 0 → G ⧸ (V : Subgroup G)) =>
          (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).ρ.norm
              (negOneTateCoord A C V z) := by
      rw [Rep.tateNorm_eq]
      funext y
      simp only [ModuleCat.hom_ofHom, Finsupp.lsum_apply]
      rw [Finsupp.sum_fintype _ _ (fun _ => map_zero _), Fintype.sum_unique, LinearMap.pi_apply]
      exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
    have hkpt : ⇑((Rep.tateNorm (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).hom) z.val
        (fun i => i.elim0) = 0 := by rw [hk]; rfl
    have hnorm : (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).ρ.norm
        (negOneTateCoord A C V z) = 0 := by
      rw [← congrFun hval (fun i => i.elim0)]; exact hkpt
    -- Convert `N_G x = 0` to the `∑_σ ρ(σ) x = 0` form.
    simpa [Representation.norm, LinearMap.sum_apply] using hnorm
  -- The explicit `p = -1` cup cochain (`m = 1`, `q = 3`) is an inhomogeneous `2`-cocycle.
  have hd2 : inhomogeneousCochains.d (Rep.quotientToInvariants C (V : Subgroup G)) 2
      (tateNegOneCupCochain (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
          (Rep.quotientToInvariants A (V : Subgroup G))
        (Rep.quotientToInvariants C (V : Subgroup G)) (finiteLayerCupCoeff A C V) 2
        (negOneTateCoord A C V z) yRep) = 0 :=
    tateNegOneCupCochain_isCocycle (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
      (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants C (V : Subgroup G))
          (finiteLayerCupCoeff A C V)
      (negOneTateCoord A C V z) hx 1 yRep hy
  -- Translate the inhomogeneous-cochain cocycle condition to the `cocycles₂` (`d₂₃`) form
  -- by evaluating `hd2` on the tuple `![g, h, j]` and computing the three `contractNth` faces.
  rw [mem_cocycles₂_def]
  intro g h j
  simp only [finiteLayerCupCochainNegOneRaw]
  have el : (fun i : Fin 2 => (![g, h, j] : Fin 3 → G ⧸ (V : Subgroup G)) i.succ) = ![h, j] := by
    funext i; fin_cases i <;> rfl
  have c0 : Fin.contractNth 0 (· * ·) (![g, h, j] : Fin 3 → G ⧸
      (V : Subgroup G)) = ![g * h, j] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have c1 : Fin.contractNth 1 (· * ·) (![g, h, j] : Fin 3 → G ⧸
      (V : Subgroup G)) = ![g, h * j] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have c2 : Fin.contractNth 2 (· * ·) (![g, h, j] : Fin 3 → G ⧸ (V : Subgroup G)) = ![g, h] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have key := congrFun hd2 ![g, h, j]
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_three, el, c0, c1, c2, Matrix.cons_val_zero,
    Pi.zero_apply,
    show ((-1 : ℤ) ^ (((0 : Fin 3) : ℕ) + 1)) = -1 from by decide,
    show ((-1 : ℤ) ^ (((1 : Fin 3) : ℕ) + 1)) = 1 from by decide,
    show ((-1 : ℤ) ^ (((2 : Fin 3) : ℕ) + 1)) = -1 from by decide] at key
  rw [← key]
  module

/-- **Deliverable 1 (the map).** The `i = -1` finite-layer cup cochain map
`finiteLayerCycles A C V (-1) → ↥(cocycles₂ (Rep.quotientToInvariants C V))`, bundling the raw
cup 2-cochain with the cocycle-membership proof.  For a fixed `3`-cochain
representative `yRep` of `yV` (with cocycle witness `hy`), it sends a degree-`(-1)`
Tate cocycle `z` to the degree-2 cocycle `z ∪ yV` of `C^V`. -/
-- blueprint.tex dual:topological-pairing (b) — finite-layer cup cochain map (i = -1)
@[implicit_reducible]
noncomputable def finiteLayerCupCochainNegOne
    (yRep : (Fin 3 → G ⧸ (V : Subgroup G)) → Rep.quotientToInvariants A (V : Subgroup G))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G)) 3 yRep = 0)
    (z : finiteLayerCycles A C V (-1)) :
    ↥(cocycles₂ (Rep.quotientToInvariants C (V : Subgroup G))) :=
  ⟨finiteLayerCupCochainNegOneRaw A C V yRep z,
    finiteLayerCupCochainNegOne_mem_cocycles A C V yRep hy z⟩

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
@[simp]
theorem finiteLayerCupCochainNegOne_coe
    (yRep : (Fin 3 → G ⧸ (V : Subgroup G)) → Rep.quotientToInvariants A (V : Subgroup G))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G)) 3 yRep = 0)
    (z : finiteLayerCycles A C V (-1)) :
    (finiteLayerCupCochainNegOne A C V yRep hy z :
        (G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) → Rep.quotientToInvariants C
            (V : Subgroup G))
      = finiteLayerCupCochainNegOneRaw A C V yRep z :=
  rfl

/-- **Evaluation of the coefficient leg at a fixed `A^V`-point.**  For a fixed
`c ∈ A^V`, the map `m ↦ φ(m ⊗ c) : Hom(A,C)^V → C^V`, where
`φ = finiteLayerCupCoeff` is the evaluation coefficient leg.  This is the factor
of the cup 2-cochain that varies with the `Hom`-coordinate; the `i = 0` and
`i = -1` cups both feed it (the `i = -1` cup twists `c` by the group action), so
both branches share this definition (this file is the common base module).

The `letI`s pin the `ℤ`-module instance to the representation's own module
(`.hV2`), the one the `⊗ₜ[ℤ]` in the coefficient leg's domain is built over,
avoiding the `AddCommGroup.toIntModule` vs `.hV2` diamond in the term. -/
-- blueprint.tex dual:topological-pairing (b) — coefficient leg evaluated at a fixed A^V-point
@[implicit_reducible]
noncomputable def finiteLayerCupCoeffEval
    (c : ↥(Rep.quotientToInvariants A (V : Subgroup G))) :
    ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) → ↥(Rep.quotientToInvariants C
        (V : Subgroup G)) :=
  letI := (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).hV2
  letI := (Rep.quotientToInvariants A (V : Subgroup G)).hV2
  fun m => (finiteLayerCupCoeff A C V).hom (m ⊗ₜ[ℤ] c)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Underlying value of the evaluated coefficient leg**: `φ(m ⊗ c) = m(c)` in `C`
(the unfolding point of `finiteLayerCupCoeffEval`, so that consumers need not unfold
`finiteLayerCupCoeff` / `tensorCoeff`). -/
theorem finiteLayerCupCoeffEval_apply_coe
    (c : ↥(Rep.quotientToInvariants A (V : Subgroup G)))
    (m : ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) :
    ((finiteLayerCupCoeffEval A C V c m : ↥(Rep.quotientToInvariants C (V : Subgroup G))) : ↑C)
      = homRepApply A C m.1 c.1 :=
  rfl

/-- **Continuity of the coefficient leg evaluated at a fixed `A^V`-point.**  For a
fixed `c ∈ A^V`, `finiteLayerCupCoeffEval A C V c : Hom(A,C)^V → C^V`,
`m ↦ φ(m ⊗ c)`, is continuous for the compact coefficient topologies
(`coeffTopology` on the source, `c2CoeffTopology` on the target).

Mathematical content: `φ(m ⊗ c) = fixedRepMap(evalPairing)(tensorCoeff(m ⊗ c))`
is, coordinatewise over `G/V`, an evaluation of the hom `m` at the `A`-point `c`
(written in the `V`-fixed points).  Since `A` is finite and `A^V` is f.g., `c` is
a `ℤ`-linear combination of the generators `aᵢ`, so this reduces to the
evaluation-at-generator continuity `continuous_homRepEv_coord`
(`CFT/Duality/TopologicalPairing.lean`), which holds precisely for the induced
`homRepLayerTopology`; the hypothesis `hlctop` pins the free `hlc.topology`
(underlying `coeffTopology`) to that topology.  Shared by the `i = 0` and
`i = -1` cup-cochain continuity legs.  Deferred to the proof child
`dual-1-3-1-1-1-2-1-2-1`. -/
-- blueprint.tex dual:topological-pairing (b) — coefficient leg at a fixed point continuous
theorem finiteLayerCupCoeffEval_continuous
    (hA : IsDiscrete A) (hlcC : IsLevelCompact C)
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hlcC U)
    (c : ↥(Rep.quotientToInvariants A (V : Subgroup G))) :
    @Continuous _ _ (coeffTopology A C hlc V) (c2CoeffTopology C hlcC V)
      (finiteLayerCupCoeffEval A C V c) := by
  -- Pin the ambient `ℤ`-module instances to the `Rep`'s own (`hV2`), so the submodule
  -- scalar actions on `A`, `C` and the `homRepLM` linear-map action all coincide
  -- (avoiding the `Module ℤ` / `AddCommGroup.toIntModule` diamond).
  let := A.hV2
  let := C.hV2
  -- Pin the (free) source topology `coeffTopology = hlc.topology V` to the induced
  -- `homRepLayerTopology`, under which evaluation at `A`-points is continuous.
  rw [show coeffTopology A C hlc V = homRepLayerTopology A C hA hlcC V.toOpenSubgroup from
    hlctop V.toOpenSubgroup]
  let tX : TopologicalSpace ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) :=
    homRepLayerTopology A C hA hlcC V.toOpenSubgroup
  let tCV : TopologicalSpace ↥(Rep.quotientToInvariants C
      (V : Subgroup G)) := c2CoeffTopology C hlcC V
  let tCW : TopologicalSpace ↥(invSub C (homRepW A hA V.toOpenSubgroup)) :=
    hlcC.topology (homRepW A hA V.toOpenSubgroup)
  have : CompactSpace ↥(Rep.quotientToInvariants C (V : Subgroup G)) :=
    c2CoeffTopology_compactSpace C hlcC V
  have : T2Space ↥(invSub C (homRepW A hA V.toOpenSubgroup)) :=
    hlcC.t2Space (homRepW A hA V.toOpenSubgroup)
  have : IsTopologicalAddGroup ↥(invSub C (homRepW A hA V.toOpenSubgroup)) :=
    hlcC.topologicalAddGroup (homRepW A hA V.toOpenSubgroup)
  -- The layer `W := V ⊓ homRepFix A hA ≤ V` receiving the coordinate evaluations.
  have hincl : ∀ v : G, v ∈ homRepW A hA V.toOpenSubgroup →
      (1 : G)⁻¹ * v * 1 ∈ V.toOpenSubgroup := by
    intro v hv
    simpa using (OpenSubgroup.mem_inf.mp hv).1
  -- The inclusion `ι : C^V ↪ C^W` (identity on underlying vectors), continuous and
  -- injective, hence a closed embedding (`C^V` compact, `C^W` Hausdorff).  So a map
  -- into `C^V` is continuous iff its composite with `ι` into `C^W` is.
  have hιcont : @Continuous _ _ (c2CoeffTopology C hlcC V)
      (hlcC.topology (homRepW A hA V.toOpenSubgroup)) (sigmaMap C (1 : G) hincl) :=
    hlcC.continuous_sigmaMap V.toOpenSubgroup (homRepW A hA V.toOpenSubgroup) 1 hincl
  have hιinj : Function.Injective (sigmaMap C (1 : G) hincl) := by
    intro x y h
    have hxy := congrArg (Subtype.val) h
    rw [sigmaMap_apply, sigmaMap_apply, map_one, Module.End.one_apply,
      Module.End.one_apply] at hxy
    exact Subtype.ext hxy
  have hemb : Topology.IsClosedEmbedding (sigmaMap C (1 : G) hincl) :=
    hιcont.isClosedEmbedding hιinj
  refine (Topology.IsEmbedding.continuous_iff hemb.toIsEmbedding).mpr ?_
  -- Write the fixed `A`-point `c` as a ℤ-combination of the generators `aᵢ`.
  obtain ⟨n, hn⟩ := homRepGen_repr A c.1
  -- `ι ∘ (m ↦ φ(m ⊗ c)) = m ↦ ∑ᵢ nᵢ • homRepEv m i`, a finite ℤ-combination of the
  -- continuous per-generator evaluation maps.
  have hfun : (⇑(sigmaMap C (1 : G) hincl) ∘ finiteLayerCupCoeffEval A C V c)
      = fun m => ∑ i, n i • homRepEv A C hA V.toOpenSubgroup m i := by
    funext m
    apply Subtype.ext
    rw [Function.comp_apply, sigmaMap_apply, map_one, Module.End.one_apply]
    -- LHS underlying value of `φ(m ⊗ c)` in `C` is `m (c) = homRepApply m c`;
    -- expand `c = ∑ nᵢ aᵢ` and use `homRepLM`-linearity of `m` in the `A`-argument.
    -- pass to the `A.hV2`/`C.hV2`-pinned additive hom to avoid the ℤ-module diamond;
    -- the generator combination and coordinate action are the canonical group `zsmul`.
    set F : ↑A →+ ↑C := (m.1 : homRepLM A C).toAddMonoidHom with hF
    have hfa : ∀ x, homRepApply A C m.1 x = F x := fun _ => rfl
    rw [finiteLayerCupCoeffEval_apply_coe, hfa, ← hn, AddSubmonoidClass.coe_finsetSum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_zsmul F, ← hfa, ← homRepEv_apply_coe A C hA V.toOpenSubgroup m i]
    exact (map_zsmul (invSub C (homRepW A hA V.toOpenSubgroup)).subtype.toAddMonoidHom
      (n i) (homRepEv A C hA V.toOpenSubgroup m i)).symm
  rw [hfun]
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact (continuous_homRepEv_coord A C hA hlcC V.toOpenSubgroup i).zsmul (n i)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Continuity of the degree-`(-1)` Tate coordinate `z ↦ negOneTateCoord z`.**
With the compact `cyclesTopology` on the degree-`(-1)` Tate cocycles (source) and
the compact `coeffTopology` on `Hom(A,C)^V` (target), the singleton coordinate
projection is continuous.

Proof: `negOneTateCoord z = (z.1) default`, `z.1` in the degree-`(-1)` Tate term
`(tateComplex M).X (-1)`, a `Finsupp` over the singleton `Fin 0 → G/V` whose
`termTopology` is (by `rfl`) `induced Finsupp.addEquivFunOnFinite Pi`; so the
projection factors as (evaluation at `default`) ∘ (the inducing
`addEquivFunOnFinite`) ∘ (the inducing `Subtype.val` of `cyclesTopology`), a
composite of continuous maps.  Mirrors the `termTopology = induced …` dance of
`termTopology_continuous_chain_d` (`CFT/Duality/FiniteLayerCompact.lean`). -/
-- blueprint.tex dual:topological-pairing (b) — degree-(-1) Tate coordinate continuous
theorem negOneTateCoord_continuous :
    @Continuous _ _ (cyclesTopology A C hlc V (-1)) (coeffTopology A C hlc V)
      (negOneTateCoord A C V) := by
  let τVc : TopologicalSpace ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) :=
    coeffTopology A C hlc V
  let tZV : TopologicalSpace ↥(finiteLayerCycles A C V (-1)) := cyclesTopology A C hlc V (-1)
  let tXV : TopologicalSpace ((tateComplex (Rep.quotientToInvariants (homRep A C)
      (V : Subgroup G))).X (-1)) :=
    termTopology A C hlc V (-1)
  set eD : ((Fin 0 → (G ⧸ (V : Subgroup G))) →₀ ↥(Rep.quotientToInvariants (homRep A C)
      (V : Subgroup G))) ≃+
      ((Fin 0 → (G ⧸ (V : Subgroup G))) → ↥(Rep.quotientToInvariants (homRep A C)
          (V : Subgroup G))) :=
    Finsupp.addEquivFunOnFinite with hEDdef
  have hDomEq : termTopology A C hlc V (-1)
      = TopologicalSpace.induced eD Pi.topologicalSpace := rfl
  have he : @Continuous _ _ tXV Pi.topologicalSpace (⇑eD) := by
    rw [show tXV = TopologicalSpace.induced eD Pi.topologicalSpace from hDomEq]
    exact continuous_induced_dom
  have hsub : @Continuous _ _ tZV tXV
      (Subtype.val : ↥(finiteLayerCycles A C V (-1)) → _) := continuous_induced_dom
  have hev : @Continuous
      ((Fin 0 → (G ⧸ (V : Subgroup G))) → ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G)))
      _ Pi.topologicalSpace τVc
      (fun f => f (fun i : Fin 0 => i.elim0)) := continuous_apply _
  exact (hev.comp (he.comp hsub)).congr (fun z => rfl)

/-- **Deliverable 3 (continuity).** With the compact `cyclesTopology` on the
degree-`(-1)` Tate cocycles (source) and `cocyclesTwoTopology` on the degree-2
cocycles of `C^V` (target, `dual-1-3-1-1-1-1`), the finite-layer cup cochain map
is continuous.  The 2-cochain value at a fixed `σ` is a finite `ℤ`-linear
combination of `evalPairing.hom` evaluated on `ρ(τ) x ⊗ ρ(τ) yRep(cons τ⁻¹ σ)`,
where `x = negOneTateCoord z` is a continuous coordinate projection of the
compact cochain `z`, `yRep` is fixed, and `evalPairing.hom` is continuous on the
compact coefficient module.

Proof: `continuous_induced_rng` + `continuous_pi` reduce to per-coordinate
continuity; `tateNegOneCupCochain_apply` expands each coordinate into the finite
sum `∑_τ finiteLayerCupCoeffEval (ρ(τ) yRep(cons τ⁻¹ σ)) (ρ(τ) x)`, and each
summand is `(finiteLayerCupCoeffEval … b_τ) ∘ ρ(τ) ∘ negOneTateCoord`, a composite
of `finiteLayerCupCoeffEval_continuous`, `coeffTopology_continuous_rho`, and
`negOneTateCoord_continuous`; `continuous_finset_sum` closes the sum.  The extra
hypotheses `hA`, `hlctop` pin the free source topology to `homRepLayerTopology`
(the de-over-generalization the whole finite-layer continuity chain uses); the
evaluation leaf `finiteLayerCupCoeffEval_continuous` is the shared
`i = 0`/`i = -1` obligation (`dual-1-3-1-1-1-2-1-2-1`). -/
-- blueprint.tex dual:topological-pairing (b) — continuity of the i = -1 cup cochain map
theorem finiteLayerCupCochainNegOne_continuous
    (hA : IsDiscrete A) (hlcC : IsLevelCompact C)
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hlcC U)
    (yRep : (Fin 3 → G ⧸ (V : Subgroup G)) → Rep.quotientToInvariants A (V : Subgroup G))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G)) 3 yRep = 0) :
    @Continuous _ _ (cyclesTopology A C hlc V (-1)) (cocyclesTwoTopology C hlcC V)
      (finiteLayerCupCochainNegOne A C V yRep hy) := by
  let tZV : TopologicalSpace ↥(finiteLayerCycles A C V (-1)) := cyclesTopology A C hlc V (-1)
  let τVc : TopologicalSpace ↥(Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) :=
    coeffTopology A C hlc V
  let τCc : TopologicalSpace ↥(Rep.quotientToInvariants C
      (V : Subgroup G)) := c2CoeffTopology C hlcC V
  let tC2 : TopologicalSpace
      ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) → ↥(Rep.quotientToInvariants C
          (V : Subgroup G))) :=
    c2FunTop C hlcC V _
  have : @IsTopologicalAddGroup _ τCc _ := c2CoeffTopology_topologicalAddGroup C hlcC V
  refine continuous_induced_rng.mpr ?_
  refine continuous_pi (fun p => ?_)
  have hcoord : (fun z : ↥(finiteLayerCycles A C V (-1)) =>
        (Subtype.val (finiteLayerCupCochainNegOne A C V yRep hy z)) p)
      = fun z => ∑ τ : G ⧸ (V : Subgroup G),
          finiteLayerCupCoeffEval A C V
            ((Rep.quotientToInvariants A (V : Subgroup G)).ρ τ (yRep (Fin.cons τ⁻¹ ![p.1, p.2])))
            ((Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).ρ τ
                (negOneTateCoord A C V z)) := by
    funext z
    change finiteLayerCupCochainNegOneRaw A C V yRep z p = _
    rw [finiteLayerCupCochainNegOneRaw, tateNegOneCupCochain_apply]
    rfl
  refine (continuous_finsetSum Finset.univ (fun τ _ => ?_)).congr
    (fun z => (congrFun hcoord z).symm)
  exact (finiteLayerCupCoeffEval_continuous A C hlc V hA hlcC hlctop
      ((Rep.quotientToInvariants A (V : Subgroup G)).ρ τ (yRep (Fin.cons τ⁻¹ ![p.1, p.2])))).comp
    ((coeffTopology_continuous_rho A C hlc V τ).comp (negOneTateCoord_continuous A C hlc V))

/-- **The source Tate class of a degree-`(-1)` cocycle** `z`, as an element of
`Ĥ⁻¹(G/V, Hom(A,C)^V) = (tateCohomologyFunctor (-1)).obj (Rep.quotientToInvariants (homRep A C) V)`.
It is the image of `z` under the projection to the concrete subquotient model
`finiteLayerQuot = Z⁻¹/B⁻¹` (`Submodule.mkQ` of `finiteLayerBoundaries`) transported
back along `finiteLayerHomologyEquiv`.  The `letI` aligns the `ℤ`-module instance on
the cocycles with the one `finiteLayerBoundaries` is built over. -/
-- blueprint.tex dual:topological-pairing (a) — source Tate class of a cocycle (i = -1)
@[implicit_reducible]
noncomputable def negOneSrcClass (z : finiteLayerCycles A C V (-1)) :
    tateCohomology (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) (-1) := by
  letI : Module ℤ ↑(finiteLayerCycles A C V (-1)) := (finiteLayerCycles A C V (-1)).module
  exact (finiteLayerHomologyEquiv A C V (-1)).symm ((finiteLayerBoundaries A C V (-1)).mkQ z)

-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1): N_Γ kills the singleton coordinate
set_option backward.isDefEq.respectTransparency false in
/-- **Norm vanishing from a degree-`0` Tate-norm cycle.**  If the Tate norm kills a
`0`-chain `e ∈ (inhomogeneousChains B).X 0` (the singleton Finsupp over `Fin 0 → Γ`),
then the group norm `∑ σ, B.ρ σ` kills its unique coordinate `e ()`.  Stated at clean
`Rep ℤ Γ` generality (finite `Γ`) so that the `Finsupp.lsum` / `Rep.tateNorm_eq`
machinery runs over `B`'s single canonical module instance, avoiding the
`AddCommGroup.toIntModule` vs `Rep.quotientToInvariants`-module diamond when specialised to `Γ =
G/V`. -/
theorem sum_rho_coord_eq_zero_of_tateNorm_eq_zero
    {Γ : Type} [Group Γ] [Finite Γ] (B : Rep ℤ Γ)
    (e : (groupHomology.inhomogeneousChains B).X 0)
    (h : (Rep.tateNorm B).hom e = 0) :
    ∑ σ : Γ, B.ρ σ ((show (Fin 0 → Γ) →₀ B from e) default) = 0 := by
  -- `Rep.tateNorm` acts pointwise as `f ↦ (_ ↦ N_Γ(f default))` (`Rep.tateNorm_eq`).
  have hval : ⇑((Rep.tateNorm B).hom) e = fun _ : (Fin 0 → Γ) => B.ρ.norm (e default) := by
    rw [Rep.tateNorm_eq]
    funext y
    simp only [ModuleCat.hom_ofHom, Finsupp.lsum_apply]
    rw [Finsupp.sum_fintype _ _ (fun _ => map_zero _), Fintype.sum_unique, LinearMap.pi_apply]
  have h0 : B.ρ.norm (e default) = 0 := congrFun (hval ▸ h) default
  simpa only [Representation.norm, LinearMap.sum_apply] using h0

-- blueprint.tex cup:tate-explicit (Prop. 2.14, p = -1): z () ∈ ₙM = ker N_G
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Source norm-kernel condition (i = -1).**  The degree-`(-1)` Tate coordinate
`negOneTateCoord z = z ()` of a cocycle `z ∈ finiteLayerCycles A C V (-1)` lies in
the norm kernel `ₙ((Hom(A,C))^V) = ker N_{G/V}`, i.e. its coinvariant class is
killed by `normCoinvariantsToInvariants`.  This is exactly the `hx` premise the
explicit `p = -1` representative lemma `CFT.Cup.tateNegOneClass` /
`tateCup_explicit_pNegOne_q_ge_two` requires, and it is forced by the
degree-`(-1)` Tate cocycle condition `z.property` (the `finiteLayerCycles`
membership: `Rep.tateNorm` kills the underlying `0`-chain). -/
theorem negOneTateCoord_normCoinvariants_zero
    (z : finiteLayerCycles A C V (-1)) :
    (CFT.Foundations.normCoinvariantsToInvariants
          (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).hom
        (((Rep.coinvariantsMk ℤ (G ⧸ (V : Subgroup G))).app
            (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).hom
                (negOneTateCoord A C V z)) = 0 := by
  apply CFT.Cup.normCoinvariants_eq_zero_of_sum_rho
  -- `z.property` places `z.1` in `ker (d (-1) 0) = ker (Rep.tateNorm M)`.
  have hnext : (ComplexShape.up ℤ).next (-1 : ℤ) = 0 :=
    (ComplexShape.up ℤ).next_eq' (by simp)
  -- Present the underlying `0`-chain `z.1` at the `inhomogeneousChains` carrier (defeq)
  -- so the clean-generality helper unifies without a coercion search.
  have hz : (Rep.tateNorm (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).hom
        (show (groupHomology.inhomogeneousChains
          (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).X 0
          from (z : ↥(finiteLayerCycles A C V (-1))).1) = 0 := by
    have hmem := LinearMap.mem_ker.mp z.2
    -- `finiteLayerSc.g = (tateComplex M).d (-1) (next (-1))` (defeq); rewrite the seam
    -- index to `0` and identify `d (-1) 0 = Rep.tateNorm M` (`tateComplex_d_neg_one`, rfl).
    change ((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).d (-1)
        ((ComplexShape.up ℤ).next (-1))).hom
        (z : ↥(finiteLayerCycles A C V (-1))).1 = 0 at hmem
    rw [hnext, tateComplex_d_neg_one] at hmem
    exact hmem
  -- The finite-layer coordinate `negOneTateCoord z = z ()` is the unique Finsupp
  -- coordinate of the underlying `0`-chain `z.1`, so the clean-generality helper applies.
  exact sum_rho_coord_eq_zero_of_tateNorm_eq_zero
    (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
    (show (groupHomology.inhomogeneousChains
      (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).X 0
      from (z : ↥(finiteLayerCycles A C V (-1))).1) hz

-- BUMP: `↥(finiteLayerCycles A C V (-1))` vs `↑(… .sc (-1)).moduleCatLeftHomologyData.K` is
-- `default`-defeq only (A.1); `moduleCatCyclesIso_inv_*_apply` rewrites need the `.types` knob.
set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Source-class identification (i = -1).**  The concrete source Tate class
`negOneSrcClass z` (the image of the cocycle `z` under the projection to
`finiteLayerQuot = Z⁻¹/B⁻¹` transported back by `finiteLayerHomologyEquiv`) coincides
with the explicit `p = -1` representative `CFT.Cup.tateNegOneClass` of its unique
Tate coordinate `negOneTateCoord z = z ()`.  Both are the degree-`(-1)` homology
class of the same Tate-complex `(-1)`-cycle (`(chainsIso₀).inv (z ())`), read
through the shared `tateComplex`/`tateCohomologyNegOneIso` model; this pins the
source factor of the homology-agreement statement to the shape consumed by
`tateCup_explicit_pNegOne_q_ge_two`.  Deferred to the source-identification child
`dual-1-3-1-1-1-2-2-3-1`. -/
-- blueprint.tex dual:topological-pairing (a) / cup:tate-explicit (p = -1) — source class
theorem negOneSrcClass_eq_tateNegOneClass
    (z : finiteLayerCycles A C V (-1)) :
    negOneSrcClass A C V z
      = CFT.Cup.tateNegOneClass (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
          (negOneTateCoord A C V z) (negOneTateCoord_normCoinvariants_zero A C V z) := by
  -- Rewrite the explicit representative as the degree-`(-1)` homology projection of the
  -- concrete Tate cycle (`homologyπ_tateNegOneTateCycle`), so both sides are the homology
  -- class of a cycle of the *same* short complex `(tateComplex M).sc (-1) = finiteLayerSc`.
  rw [← CFT.Cup.homologyπ_tateNegOneTateCycle (Rep.quotientToInvariants (homRep A C)
      (V : Subgroup G))
    (negOneTateCoord A C V z) (negOneTateCoord_normCoinvariants_zero A C V z)]
  -- Step 1 (cycle level): the native `(-1)`-cycle carrying `z` is `tateNegOneTateCycle`.
  -- Both are pinned by their common image under the (mono) `iCycles`, which reads off the
  -- underlying `0`-chain: on the left `↑z`, on the right `chainsIso₀.inv (z ())`.
  have hcyc : (finiteLayerSc A C V (-1)).moduleCatCyclesIso.inv.hom z
      = CFT.Cup.tateNegOneTateCycle (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
          (negOneTateCoord A C V z) (negOneTateCoord_normCoinvariants_zero A C V z) := by
    -- Work on the `tateComplex M` model directly (no `coeffM` alias) so that the seam iso
    -- `cyclesIsoSc'` and `moduleCatCyclesIso` are pinned to the *same* short complex and the
    -- `≡`-composites type-check.
    change ((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).sc
        (-1)).moduleCatCyclesIso.inv.hom
          z
        = CFT.Cup.tateNegOneTateCycle (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
            (negOneTateCoord A C V z) (negOneTateCoord_normCoinvariants_zero A C V z)
    apply (ModuleCat.mono_iff_injective
      ((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).sc
          (-1)).iCycles).1 inferInstance
    -- Elementwise form of the leading cycles seam iso `cyclesIsoSc' (-2) (-1) 0`.
    have hel : ∀ w, (((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).sc
        (-1)).iCycles).hom
          (((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).cyclesIsoSc'
              (-2) (-1) 0
            (by simp) (by simp)).inv.hom w)
        = (((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).sc' (-2)
            (-1) 0).iCycles).hom w :=
          by
      intro w
      change ((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).iCycles
          (-1)).hom
          (((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).cyclesIsoSc'
              (-2) (-1) 0
            (by simp) (by simp)).inv.hom w)
        = (((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).sc' (-2)
            (-1) 0).iCycles).hom w
      rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesIsoSc'_inv_iCycles]
      rfl
    rw [CFT.Cup.tateNegOneTateCycle, ShortComplex.moduleCatCyclesIso_inv_iCycles_apply, hel,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
    -- Both `.i` are the subtype inclusion (defeq), so the goal is (up to defeq)
    -- `z.1 = (chainsIso₀ M).inv (negOneTateCoord z)` (`chainsIso₀.inv = uniqueLinearEquiv.symm`).
    have hval : (show (Fin 0 → G ⧸ (V : Subgroup G)) →₀ Rep.quotientToInvariants (homRep A C)
        (V : Subgroup G)
          from (z : ↑(finiteLayerCycles A C V (-1))).1)
        = (groupHomology.chainsIso₀ (Rep.quotientToInvariants (homRep A C)
            (V : Subgroup G))).inv.hom
            (negOneTateCoord A C V z) := by
      simp only [groupHomology.chainsIso₀, LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom,
        LinearEquiv.coe_coe]
      apply Finsupp.ext
      intro c
      rw [Finsupp.uniqueLinearEquiv_symm_apply_apply, negOneTateCoord]
      -- `z.1 c = z.1 (fun i => i.elim0)` since `Fin 0 → G/V` is a subsingleton.
      exact congrArg _ (Subsingleton.elim c _)
    exact hval
  -- Step 2 (class level): both classes are `moduleCatHomologyIso.inv (π z)`.  Reduce the
  -- right (`homologyπ` of the concrete cycle) via `moduleCatCyclesIso_inv_π`, and the left
  -- (`negOneSrcClass = finiteLayerHomologyEquiv.symm (mkQ z)`) is the same by definition.
  rw [← hcyc]
  change negOneSrcClass A C V z
      = (finiteLayerSc A C V (-1)).homologyπ.hom
          ((finiteLayerSc A C V (-1)).moduleCatCyclesIso.inv.hom z)
  rw [ShortComplex.moduleCatCyclesIso_inv_π_apply]
  unfold negOneSrcClass
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **LHS target-model bridge for the `i = -1` homology agreement.**  Post-composing
the finite-layer cup 2-cocycle with the class map `H2π (Rep.quotientToInvariants C V)` lands,
through
the `cocycles₂ ≅ cocycles _ 2` comparison (`isoCocycles₂` / `cochainsIso₂`, folding the
`Fin 2 → G/V ⇝ G/V × G/V` reindex `![·,·]`), on the degree-2 class of the explicit
cup cochain `tateNegOneCupCochain … finiteLayerCupCoeff 2 (negOneTateCoord z) yRep`
(the bridge cocycle `Wc` where the RHS Tate-cup engine also meets, after coefficient
functoriality). This is STEP 4 of `finiteLayerCupCochainNegOne_homology_agreement`. -/
-- blueprint.tex dual:topological-pairing (b) — LHS H2π model of the i = -1 cup cochain
theorem finiteLayerCupCochainNegOne_H2π_bridge
    (yRep : (Fin 3 → G ⧸ (V : Subgroup G)) → Rep.quotientToInvariants A (V : Subgroup G))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G)) 3 yRep = 0)
    (z : finiteLayerCycles A C V (-1)) :
    (groupCohomology.H2π (Rep.quotientToInvariants C (V : Subgroup G))).hom
        (finiteLayerCupCochainNegOne A C V yRep hy z)
      = (groupCohomology.π (Rep.quotientToInvariants C (V : Subgroup G)) 2).hom
          (groupCohomology.cocyclesMk
            (tateNegOneCupCochain (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
              (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants C
                  (V : Subgroup G))
              (finiteLayerCupCoeff A C V) 2 (negOneTateCoord A C V z) yRep)
            (CFT.Cup.tateNegOneCupCochain_isCocycle _ _ _ _ _
              (negOneTateCoord_normCoinvariants_zero A C V z) 1 yRep hy)) := by
  rw [groupCohomology.H2π]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [← groupCohomology.cocyclesMk₂_eq]
  congr 1
  apply (ModuleCat.mono_iff_injective
    (groupCohomology.iCocycles (Rep.quotientToInvariants C (V : Subgroup G)) 2)).1 inferInstance
  rw [groupCohomology.iCocycles_mk, groupCohomology.iCocycles_mk]
  funext σ
  have hσ : (![σ 0, σ 1] : Fin 2 → G ⧸ (V : Subgroup G)) = σ := by
    funext i; fin_cases i <;> rfl
  simp only [cochainsIso₂, Iso.symm_inv, LinearEquiv.toModuleIso, ModuleCat.hom_ofHom,
    finiteLayerCupCochainNegOne_coe]
  change finiteLayerCupCochainNegOneRaw A C V yRep z (σ 0, σ 1) = _
  rw [finiteLayerCupCochainNegOneRaw, hσ]

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Deliverable 4 (homology agreement).** After post-composing with the degree-2
class map `H2π (Rep.quotientToInvariants C V)` (`cocyclesTwoClassMap_continuous`,
`dual-1-3-1-1-1-1`), the finite-layer cup cochain map represents the homology-level
finite-layer cup `profiniteLayerCup (homRep A C) A C (evalPairing A C) (-1) 3 … V`
applied to `srcClass(z) ⊗ yV`, where `srcClass(z)` is the source Tate class of the
cocycle `z` (its image under the projection to `finiteLayerQuot` transported by
`finiteLayerHomologyEquiv`) and `yV = [yRep]` is the degree-3 class of `yRep`.
Since `profiniteLayerCup … (· ⊗ yV)` is precisely the homology-level engine of
`finiteLayerCupChar A C hlc (-1) _ V yV`, this is the descent of the cup character
through the concrete homology models via `profiniteLayerCup_eq_map` and the
`tateCup_explicit_pNegOne_q_ge_two` representative lemma.  Deferred to
`dual-1-3-1-1-1-2-2-3`. -/
-- blueprint.tex dual:topological-pairing (b) — homology agreement of the i = -1 cup cochain map
theorem finiteLayerCupCochainNegOne_homology_agreement
    (yRep : (Fin 3 → G ⧸ (V : Subgroup G)) → Rep.quotientToInvariants A (V : Subgroup G))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G)) 3 yRep = 0)
    (z : finiteLayerCycles A C V (-1)) :
    (H2π (Rep.quotientToInvariants C (V : Subgroup G))).hom
        (finiteLayerCupCochainNegOne A C V yRep hy z)
      = (CFT.ProfiniteCup.profiniteLayerCup (homRep A C) A C (evalPairing A C)
            (-1) 3 (by norm_num) (by norm_num) V).hom
          (negOneSrcClass A C V z
            ⊗ₜ[ℤ] (groupCohomology.π (Rep.quotientToInvariants A (V : Subgroup G)) 3).hom
              (groupCohomology.cocyclesMk yRep hy)) := by
  have : NeZero (3 : ℤ).toNat := ⟨by norm_num⟩
  have : NeZero ((-1 : ℤ) + 3).toNat := ⟨by norm_num⟩
  rw [CFT.ProfiniteCup.profiniteLayerCup_eq_map, negOneSrcClass_eq_tateNegOneClass]
  -- Expand the finite-layer cup to its coefficient-map form (`profiniteLayerCup_eq_map`),
  -- rewrite the source factor to the explicit `p = -1` representative
  -- (`negOneSrcClass_eq_tateNegOneClass`), and unfold the categorical composite /
  -- tensor into nested `ModuleCat` applications so the abstract Tate cup
  -- `tateCup … tensorCoeff (-1) 3` is applied directly to
  -- `tateNegOneClass … ⊗ₜ (iso.inv (π (cocyclesMk yRep hy)))`.
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply]
  -- Remaining (child `dual-1-3-1-1-1-2-2-3`): identify the `B`-leg with
  -- `tateCocycleClass (Rep.quotientToInvariants A V) 3 yRep hy`, apply the explicit `p = -1`,
  -- `q = 3` representative `tateCup_explicit_pNegOne_q_ge_two` (`m = 1`), fold the
  -- coefficient functoriality `tateCohomologyFunctor.map (fixedRepMap (evalPairing))`
  -- into the explicit cochain (`tensorCoeff ≫ fixedRepMap = finiteLayerCupCoeff`),
  -- and identify the `H2π` target model with the
  -- `tateCohomologyIsoGroupCohomology` transport in degree 2.
  -- Step 1: identify the B-leg with `tateCocycleClass (Rep.quotientToInvariants A V) 3 yRep hy`.
  rw [show ((eqToHom (by norm_num : tateCohomology (Rep.quotientToInvariants A (V : Subgroup G))
            ((Int.toNat 3 : ℕ) : ℤ) = tateCohomology (Rep.quotientToInvariants A (V : Subgroup G))
            ((1 + 2 : ℕ) : ℤ))).hom
          (((CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A
              (V : Subgroup G))
              (Int.toNat 3)).inv).hom
            ((groupCohomology.π (Rep.quotientToInvariants A (V : Subgroup G)) 3).hom
              (groupCohomology.cocyclesMk yRep hy))))
        = CFT.Cup.tateCocycleClass (Rep.quotientToInvariants A (V : Subgroup G)) 3 yRep hy from by
      rw [CFT.Cup.tateCocycleClass]; rfl]
  -- Step 2: apply the explicit `p = -1`, `q = 3 (= 1 + 2)` Tate cup formula.
  have key := CFT.Cup.tateCup_explicit_pNegOne_q_ge_two (Rep.quotientToInvariants (homRep A C)
      (V : Subgroup G))
    (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants (homRep A C ⊗ A)
        (V : Subgroup G))
    (tensorCoeff (homRep A C) A (V : Subgroup G)) (negOneTateCoord A C V z)
    (negOneTateCoord_normCoinvariants_zero A C V z) 1 yRep hy
  rw [show ((ModuleCat.Hom.hom
      (tateCup (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
          (Rep.quotientToInvariants A (V : Subgroup G))
        (Rep.quotientToInvariants (homRep A C ⊗ A) (V : Subgroup G)) (tensorCoeff (homRep A C) A
            (V : Subgroup G))
        (-1) 3))
      (CFT.Cup.tateNegOneClass (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
          (negOneTateCoord A C V z)
          (negOneTateCoord_normCoinvariants_zero A C V z) ⊗ₜ[ℤ]
        CFT.Cup.tateCocycleClass (Rep.quotientToInvariants A
            (V : Subgroup G)) 3 yRep hy)) = _ from key]
  -- REMAINING (this task, steps 3+4).  After steps 1-2 the goal is
  --   `(H2π (Rep.quotientToInvariants C V)).hom (finiteLayerCupCochainNegOne …)`
  --     `= iso_C.hom (eqToHom ((tateCohomologyFunctor (-1+3)).map (fixedRepMap evalPairing)`
  --         `(eqToHom ((isoGC (homRep⊗A) 2).inv (π (homRep⊗A) 2`
  --           `(cocyclesMk (tateNegOneCupCochain … tensorCoeff 2 (negOneTateCoord z) yRep)))))))`.
  -- Step 3 (coefficient functoriality): naturality of `tateCohomologyIsoGroupCohomology`
  --   (`(TateCohomology.isoGroupCohomology 2).hom.naturality`, cf. `tateIso_hom_naturality`
  --   in `CFT/FiniteReciprocity/Inflation.lean`) + `groupCohomology.functor_map` +
  --   same-group `CFT.Cup.map_π_cocyclesMk` (φ = id, fA = fixedRepMap evalPairing) +
  --   the pointwise coefficient-pull `ψ.hom (tateNegOneCupCochain … φ …) =`
  --   `tateNegOneCupCochain … (φ ≫ ψ) …` (map_sum) with `tensorCoeff ≫ fixedRepMap =`
  --   `finiteLayerCupCoeff` reduces the RHS to `(π (Rep.quotientToInvariants C V) 2).hom
  -- (cocyclesMk Wc hWc)`,
  --   `Wc = tateNegOneCupCochain … finiteLayerCupCoeff 2 (negOneTateCoord z) yRep`.
  -- Step 4 (target model): `H2π = isoCocycles₂.inv ≫ π 2`, and
  --   `isoCocycles₂.inv (finiteLayerCupCochainNegOne z) = cocyclesMk Wc hWc` modulo the
  --   `Fin 2 → G/V ⇝ G/V × G/V` reindexing (`![p.1,p.2]`), reduces the LHS to the same
  --   `(π (Rep.quotientToInvariants C V) 2).hom (cocyclesMk Wc hWc)`.
  -- Step 4 (target model, DONE): `finiteLayerCupCochainNegOne_H2π_bridge` rewrites the LHS to
  --   the bridge `(π (Rep.quotientToInvariants C V) 2).hom (cocyclesMk Wc hWc)`,
  --   `Wc = tateNegOneCupCochain … finiteLayerCupCoeff 2 (negOneTateCoord z) yRep`.
  rw [finiteLayerCupCochainNegOne_H2π_bridge A C V yRep hy z]
  -- Step 3 (coefficient functoriality).  All the `eqToHom` / `(-1+3)` / `(-1+3).toNat`
  -- / `(1+1)` degree casts on the RHS are defeq to `2`, so we first restate the RHS in
  -- its degree-`2`-normalised, `eqToHom`-free form (closed by `rfl`), then reduce it to
  -- the bridge cocycle `Wc` via naturality of `tateCohomologyIsoGroupCohomology` in the
  -- coefficient leg (`tateIso_hom_naturality`), `map_id_π_cocyclesMk`, and the coefficient
  -- pull `tateNegOneCupCochain_map` (with `tensorCoeff ≫ fixedRepMap evalPairing =
  -- finiteLayerCupCoeff`, defeq).
  set cW := groupCohomology.cocyclesMk
      (tateNegOneCupCochain (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
        (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants ((homRep A C) ⊗ A)
            (V : Subgroup G))
        (tensorCoeff (homRep A C) A (V : Subgroup G)) 2 (negOneTateCoord A C V z) yRep)
      (CFT.Cup.tateNegOneCupCochain_isCocycle _ _ _ _ _
        (negOneTateCoord_normCoinvariants_zero A C V z) 1 yRep hy) with hcW
  refine Eq.trans ?_ (rfl :
    (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C
        (V : Subgroup G)) 2).hom.hom
        (((tateCohomologyFunctor (2 : ℤ)).map
            (fixedRepMap ((homRep A C) ⊗ A) C (evalPairing A C) (V : Subgroup G))).hom
          ((CFT.Foundations.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants ((homRep A C) ⊗ A) (V : Subgroup G)) 2).inv.hom
            ((groupCohomology.π (Rep.quotientToInvariants ((homRep A C) ⊗ A)
                (V : Subgroup G)) 2).hom cW)))
      = _)
  -- Goal: `(π (Rep.quotientToInvariants C V) 2).hom (cocyclesMk Wc hWc) = rhs2`.
  have hnat := CFT.FiniteReciprocity.tateIso_hom_naturality (G' := G ⧸ (V : Subgroup G))
      (fixedRepMap ((homRep A C) ⊗ A) C (evalPairing A C) (V : Subgroup G))
  have happ := congr($hnat
      ((CFT.Foundations.tateCohomologyIsoGroupCohomology
          (Rep.quotientToInvariants ((homRep A C) ⊗ A) (V : Subgroup G)) 2).inv.hom
        ((groupCohomology.π (Rep.quotientToInvariants ((homRep A C) ⊗ A)
            (V : Subgroup G)) 2).hom cW)))
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at happ
  -- Cancel the inner `isoGC_D.hom ∘ isoGC_D.inv`.
  have hcancel : (CFT.Foundations.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants ((homRep A C) ⊗ A) (V : Subgroup G)) 2).hom.hom
        ((CFT.Foundations.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants ((homRep A C) ⊗ A) (V : Subgroup G)) 2).inv.hom
          ((groupCohomology.π (Rep.quotientToInvariants ((homRep A C) ⊗ A)
              (V : Subgroup G)) 2).hom cW))
      = (groupCohomology.π (Rep.quotientToInvariants ((homRep A C) ⊗ A)
          (V : Subgroup G)) 2).hom cW := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  rw [hcancel, hcW] at happ
  -- Coefficient functoriality on representatives: `map (id) fA 2 (π_D (cocyclesMk W))`
  -- `= π_C (cocyclesMk (fA.hom ∘ W))`.
  rw [map_id_π_cocyclesMk] at happ
  -- `happ : rhs2 = π_C (cocyclesMk (fA.hom ∘ W) …)`.  Reduce the coefficient-pulled
  -- cochain `fA.hom ∘ W` to the bridge cochain `Wc` (`tateNegOneCupCochain_map`,
  -- `tensorCoeff ≫ fixedRepMap evalPairing = finiteLayerCupCoeff`, defeq).
  refine Eq.trans ?_ happ.symm
  congr 1
  apply (ModuleCat.mono_iff_injective
    (groupCohomology.iCocycles (Rep.quotientToInvariants C (V : Subgroup G)) 2)).1 inferInstance
  rw [groupCohomology.iCocycles_mk, groupCohomology.iCocycles_mk]
  exact (tateNegOneCupCochain_map (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
    (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants ((homRep A C) ⊗ A)
        (V : Subgroup G))
    (Rep.quotientToInvariants C (V : Subgroup G)) (tensorCoeff (homRep A C) A (V : Subgroup G))
    (fixedRepMap ((homRep A C) ⊗ A) C (evalPairing A C) (V : Subgroup G)) 2
    (negOneTateCoord A C V z) yRep).symm

end CFT.Duality
