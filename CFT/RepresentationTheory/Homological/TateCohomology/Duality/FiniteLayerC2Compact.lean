/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalPairing

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Part 10: compact model of the degree-2 cocycles `Z²(G/V, C^V)` and continuity of the class map

This module supplies the **C-side leg** (`dual-1-3-1-1-1-1`) of the finite-layer cup
character continuity `dual:topological-pairing`(b): a compact Hausdorff
topological-abelian-group model of the degree-2 cocycles
`Z²(G/V, C^V) = groupCohomology.cocycles₂ (Rep.quotientToInvariants C V)` of the *inhomogeneous
cochain complex* of `Rep.quotientToInvariants C (V : Subgroup G)` (the coefficient module the
codomain `groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2` is built from),
together with
**continuity/local-constancy of the canonical class map**

    Z²(G/V, C^V) → H²(G/V, C^V) = ↥(groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2)

(`groupCohomology.H2π`) into the **finite** class group with the **discrete** topology.

## Mathematical content (blueprint.tex dual:topological-pairing (a)/(b))

For a level-compact coefficient module `C` (`IsLevelCompact C`, `cf:level-compact`)
the fixed submodule `C^V` is a **compact** Hausdorff topological abelian group. Hence:

* the cochain group `C²(G/V, C^V) = (G/V × G/V → C^V)` is a product of copies of the
  compact `C^V`, so it is **compact** (Tychonoff);
* the cocycles `Z² = ker d₂₃` are **closed** (preimage of `{0}` under the continuous
  differential `d₂₃`), hence **compact**;
* the coboundaries `B² = range d₁₂` are the continuous image of the compact `C¹`, hence
  **compact** and **closed** in the (Hausdorff) cochain group;
* since `H²(G/V, C^V)` is **finite** (`finiteLayerClassGroup_finite`), the kernel of the
  class map `H2π : Z² → H²` — which is exactly the closed subgroup
  `{z | ⇑z ∈ B²}` of the compact group `Z²` — is a **closed finite-index** subgroup,
  hence **open** (`AddSubgroup.isOpen_of_isClosed_of_finiteIndex`).  Therefore the class
  map `H2π` is **locally constant**, so continuous into the discrete finite `H²`.

## Reuse

Mirrors the term/cocycle topology construction in `CFT/Duality/FiniteLayerCompact.lean`
(for the *Tate* complex of `Hom(A,C)^V`), but here for the degree-2 *inhomogeneous group
cohomology* complex of `Rep.quotientToInvariants C V`, using Mathlib's concrete
`groupCohomology.cocycles₂`
/ `coboundaries₂` / `H2π` API (`Mathlib.RepresentationTheory.Homological.GroupCohomology.
LowDegree`).  Finiteness of `H²` is `finiteLayerClassGroup_finite`
(`CFT/Duality/TopologicalDual.lean`); the closed-finite-index ⇒ open step is
`AddSubgroup.isOpen_of_isClosed_of_finiteIndex` (as used in `CFT/Foundations/Sylow.lean`).
-/

@[expose] public section

open ClassFieldTheory ContinuousCohomology groupCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

section C2Compact

variable (C : Rep ℤ G) (hlcC : IsLevelCompact C) (V : OpenNormalSubgroup G)

/-- **Compact Hausdorff topology on the coefficient module** `C^V = Rep.quotientToInvariants C V`
(`dual:topological-pairing`(a)). The carrier of `Rep.quotientToInvariants C (V : Subgroup G)` is
definitionally `ClassFieldTheory.invSub C V.toOpenSubgroup`, so the level-compact
topology `hlcC.topology V.toOpenSubgroup` transports directly. -/
-- blueprint.tex dual:topological-pairing (a) (topology on the coefficient C^V)
@[reducible] noncomputable def c2CoeffTopology :
    TopologicalSpace ↥(Rep.quotientToInvariants C (V : Subgroup G)) :=
  hlcC.topology V.toOpenSubgroup

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `C^V` is compact for `c2CoeffTopology`. -/
theorem c2CoeffTopology_compactSpace :
    @CompactSpace _ (c2CoeffTopology C hlcC V) :=
  hlcC.compactSpace V.toOpenSubgroup

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `C^V` is Hausdorff for `c2CoeffTopology`. -/
theorem c2CoeffTopology_t2Space :
    @T2Space _ (c2CoeffTopology C hlcC V) :=
  hlcC.t2Space V.toOpenSubgroup

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- `C^V` is a topological additive group for `c2CoeffTopology`. -/
theorem c2CoeffTopology_topologicalAddGroup :
    @IsTopologicalAddGroup _ (c2CoeffTopology C hlcC V) _ :=
  hlcC.topologicalAddGroup V.toOpenSubgroup

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Continuity of the finite-quotient action on `C^V`** (`dual:topological-pairing`(a)).
For each `h : G ⧸ V`, the action endomorphism `(Rep.quotientToInvariants C V).ρ h` of the
coefficient module `C^V` is continuous for `c2CoeffTopology`.  Choosing a lift `g : G` of `h`, the
action `M.ρ ⟦g⟧` agrees with the level-compact action map
`ClassFieldTheory.sigmaMap C g` from `C^V` to `C^V` (available because `V` is normal),
which is continuous by `hlcC.continuous_sigmaMap`. -/
-- blueprint.tex dual:topological-pairing (a) (coefficient action continuous, C^V)
theorem c2CoeffTopology_continuous_rho (h : G ⧸ (V : Subgroup G)) :
    @Continuous _ _ (c2CoeffTopology C hlcC V) (c2CoeffTopology C hlcC V)
      ⇑((Rep.quotientToInvariants C (V : Subgroup G)).ρ h) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective h
  have hσ : ∀ v : G, v ∈ V.toOpenSubgroup → g⁻¹ * v * g ∈ V.toOpenSubgroup := by
    intro v hv
    have hconj : g⁻¹ * v * (g⁻¹)⁻¹ ∈ (V : Subgroup G) :=
      (inferInstance : (V : Subgroup G).Normal).conj_mem v hv g⁻¹
    simpa using hconj
  have hfun : ⇑((Rep.quotientToInvariants C (V : Subgroup G)).ρ (QuotientGroup.mk g))
      = ⇑(sigmaMap C (U := V.toOpenSubgroup) (V := V.toOpenSubgroup) g hσ) := by
    funext x
    apply Subtype.ext
    rw [fixedRep_ρ_mk_coe, sigmaMap_apply]
  rw [hfun]
  exact hlcC.continuous_sigmaMap V.toOpenSubgroup V.toOpenSubgroup g hσ

/-- **Product topology on a cochain group** `ι → C^V` (`ι` a finite index set of copies
of the compact coefficient `C^V`, e.g. `G/V × G/V`). -/
-- blueprint.tex dual:topological-pairing (a) (product topology on cochain groups)
@[reducible] noncomputable def c2FunTop (ι : Type) :
    TopologicalSpace (ι → ↥(Rep.quotientToInvariants C (V : Subgroup G))) :=
  @Pi.topologicalSpace ι (fun _ => ↥(Rep.quotientToInvariants C (V : Subgroup G)))
    (fun _ => c2CoeffTopology C hlcC V)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Each cochain group `ι → C^V` is compact (product of copies of the compact `C^V`). -/
theorem c2FunTop_compactSpace (ι : Type) :
    @CompactSpace _ (c2FunTop C hlcC V ι) := by
  let : TopologicalSpace ↥(Rep.quotientToInvariants C (V : Subgroup G)) := c2CoeffTopology C hlcC V
  let : CompactSpace ↥(Rep.quotientToInvariants C (V : Subgroup G)) :=
      c2CoeffTopology_compactSpace C hlcC V
  exact Pi.compactSpace

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Each cochain group `ι → C^V` is Hausdorff. -/
theorem c2FunTop_t2Space (ι : Type) :
    @T2Space _ (c2FunTop C hlcC V ι) := by
  let : TopologicalSpace ↥(Rep.quotientToInvariants C (V : Subgroup G)) := c2CoeffTopology C hlcC V
  let : T2Space ↥(Rep.quotientToInvariants C (V : Subgroup G)) := c2CoeffTopology_t2Space C hlcC V
  exact Pi.t2Space

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Each cochain group `ι → C^V` is a topological additive group. -/
theorem c2FunTop_topologicalAddGroup (ι : Type) :
    @IsTopologicalAddGroup _ (c2FunTop C hlcC V ι) _ := by
  let : TopologicalSpace ↥(Rep.quotientToInvariants C (V : Subgroup G)) := c2CoeffTopology C hlcC V
  let : IsTopologicalAddGroup ↥(Rep.quotientToInvariants C (V : Subgroup G)) :=
    c2CoeffTopology_topologicalAddGroup C hlcC V
  exact Pi.isTopologicalAddGroup

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Continuity of `d₁₂`** (the 1st inhomogeneous-cochain differential
`C¹(G/V, C^V) → C²(G/V, C^V)`, `f ↦ (g₁,g₂) ↦ ρ g₁ (f g₂) - f (g₁g₂) + f g₁`).
Each output coordinate is a finite ℤ-combination of continuous evaluations and the
continuous coefficient action `ρ g₁` (`c2CoeffTopology_continuous_rho`). -/
-- blueprint.tex dual:topological-pairing (a) (d₁₂ continuous)
theorem c2_continuous_d₁₂ :
    @Continuous _ _ (c2FunTop C hlcC V (G ⧸ (V : Subgroup G)))
      (c2FunTop C hlcC V ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G))))
      ⇑(d₁₂ (Rep.quotientToInvariants C (V : Subgroup G))).hom := by
  let : TopologicalSpace ↥(Rep.quotientToInvariants C (V : Subgroup G)) := c2CoeffTopology C hlcC V
  have : IsTopologicalAddGroup ↥(Rep.quotientToInvariants C (V : Subgroup G)) :=
    c2CoeffTopology_topologicalAddGroup C hlcC V
  refine continuous_pi (fun g => ?_)
  simp only [d₁₂_hom_apply]
  exact
    (((c2CoeffTopology_continuous_rho C hlcC V g.1).comp (continuous_apply g.2)).sub
        (continuous_apply _)).add (continuous_apply _)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Continuity of `d₂₃`** (the 2nd inhomogeneous-cochain differential
`C²(G/V, C^V) → C³(G/V, C^V)`,
`f ↦ (g₁,g₂,g₃) ↦ ρ g₁ (f (g₂,g₃)) - f (g₁g₂, g₃) + f (g₁, g₂g₃) - f (g₁, g₂)`).  As for
`d₁₂`, each output coordinate is continuous. -/
-- blueprint.tex dual:topological-pairing (a) (d₂₃ continuous)
theorem c2_continuous_d₂₃ :
    @Continuous _ _ (c2FunTop C hlcC V ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G))))
      (c2FunTop C hlcC V
        ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G))))
      ⇑(d₂₃ (Rep.quotientToInvariants C (V : Subgroup G))).hom := by
  let : TopologicalSpace ↥(Rep.quotientToInvariants C (V : Subgroup G)) := c2CoeffTopology C hlcC V
  have : IsTopologicalAddGroup ↥(Rep.quotientToInvariants C (V : Subgroup G)) :=
    c2CoeffTopology_topologicalAddGroup C hlcC V
  refine continuous_pi (fun g => ?_)
  simp only [d₂₃_hom_apply]
  exact
    ((((c2CoeffTopology_continuous_rho C hlcC V g.1).comp (continuous_apply _)).sub
          (continuous_apply _)).add (continuous_apply _)).sub (continuous_apply _)

/-- **Subspace topology on the degree-2 cocycles** `Z²(G/V, C^V) =
cocycles₂ (Rep.quotientToInvariants C V)`, induced from the compact product topology `c2FunTop`
on the cochain group. -/
-- blueprint.tex dual:topological-pairing (a) (subspace topology on Z²)
@[reducible] noncomputable def cocyclesTwoTopology :
    TopologicalSpace ↥(cocycles₂ (Rep.quotientToInvariants C (V : Subgroup G))) :=
  TopologicalSpace.induced Subtype.val
    (c2FunTop C hlcC V ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G))))

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`Z²` is closed** in the cochain group `C²`: `Z² = ker d₂₃` is the preimage of `{0}`
under the continuous `d₂₃` (`c2_continuous_d₂₃`) into the Hausdorff `C³`. -/
-- blueprint.tex dual:topological-pairing (a) (Z² closed)
theorem c2_isClosed_cocycles :
    @IsClosed _ (c2FunTop C hlcC V ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G))))
      (cocycles₂ (Rep.quotientToInvariants C (V : Subgroup G)) : Set _) := by
  let tX₂ : TopologicalSpace ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) →
      ↥(Rep.quotientToInvariants C (V : Subgroup G))) :=
    c2FunTop C hlcC V _
  let tX₃ : TopologicalSpace ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) ×
      (G ⧸ (V : Subgroup G)) → ↥(Rep.quotientToInvariants C (V : Subgroup G))) :=
    c2FunTop C hlcC V _
  have : @T2Space _ tX₃ := c2FunTop_t2Space C hlcC V _
  have hset : (cocycles₂ (Rep.quotientToInvariants C (V : Subgroup G)) : Set _)
      = ⇑(d₂₃ (Rep.quotientToInvariants C (V : Subgroup G))).hom ⁻¹' {0} := by
    ext x
    simp only [cocycles₂, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hset]
  exact IsClosed.preimage (c2_continuous_d₂₃ C hlcC V) isClosed_singleton

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`Z²` is compact** for `cocyclesTwoTopology`: a closed subset (`c2_isClosed_cocycles`)
of the compact cochain group `C²` (`c2FunTop_compactSpace`). -/
-- blueprint.tex dual:topological-pairing (a) (Z² compact)
theorem cocyclesTwoTopology_compactSpace :
    @CompactSpace _ (cocyclesTwoTopology C hlcC V) := by
  let tX₂ : TopologicalSpace ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) →
      ↥(Rep.quotientToInvariants C (V : Subgroup G))) :=
    c2FunTop C hlcC V _
  have : @CompactSpace _ tX₂ := c2FunTop_compactSpace C hlcC V _
  have hcl : @IsClosed _ tX₂ (cocycles₂ (Rep.quotientToInvariants C (V : Subgroup G)) : Set _) :=
    c2_isClosed_cocycles C hlcC V
  exact isCompact_iff_compactSpace.mp hcl.isCompact

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`Z²` is Hausdorff** for `cocyclesTwoTopology`: a subspace of the Hausdorff `C²`. -/
theorem cocyclesTwoTopology_t2Space :
    @T2Space _ (cocyclesTwoTopology C hlcC V) := by
  let tX₂ : TopologicalSpace ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) →
      ↥(Rep.quotientToInvariants C (V : Subgroup G))) :=
    c2FunTop C hlcC V _
  have : @T2Space _ tX₂ := c2FunTop_t2Space C hlcC V _
  exact inferInstance

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`Z²` is a topological additive group** for `cocyclesTwoTopology`: a submodule of the
topological additive group `C²`. -/
theorem cocyclesTwoTopology_topologicalAddGroup :
    @IsTopologicalAddGroup _ (cocyclesTwoTopology C hlcC V) _ := by
  let tX₂ : TopologicalSpace ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) →
      ↥(Rep.quotientToInvariants C (V : Subgroup G))) :=
    c2FunTop C hlcC V _
  have : @IsTopologicalAddGroup _ tX₂ _ := c2FunTop_topologicalAddGroup C hlcC V _
  exact Topology.IsInducing.isTopologicalAddGroup
    (cocycles₂ (Rep.quotientToInvariants C (V : Subgroup G))).subtype.toAddMonoidHom ⟨rfl⟩

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`B² = range d₁₂` is closed** in the cochain group `C²`: the continuous image
(`c2_continuous_d₁₂`) of the compact `C¹` (`c2FunTop_compactSpace`), hence compact and
closed in the Hausdorff `C²`. -/
-- blueprint.tex dual:topological-pairing (a) (B² compact & closed in C²)
theorem c2_isClosed_coboundaries :
    @IsClosed _ (c2FunTop C hlcC V ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G))))
      (coboundaries₂ (Rep.quotientToInvariants C (V : Subgroup G)) : Set _) := by
  let tX₁ :
      TopologicalSpace (G ⧸ (V : Subgroup G) → ↥(Rep.quotientToInvariants C (V : Subgroup G))) :=
    c2FunTop C hlcC V _
  let tX₂ : TopologicalSpace ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) →
      ↥(Rep.quotientToInvariants C (V : Subgroup G))) :=
    c2FunTop C hlcC V _
  have : @CompactSpace _ tX₁ := c2FunTop_compactSpace C hlcC V _
  have : @T2Space _ tX₂ := c2FunTop_t2Space C hlcC V _
  have hset : (coboundaries₂ (Rep.quotientToInvariants C (V : Subgroup G)) : Set _)
      = Set.range ⇑(d₁₂ (Rep.quotientToInvariants C (V : Subgroup G))).hom := by
    simp only [coboundaries₂, LinearMap.coe_range]
  rw [hset]
  exact (isCompact_range (c2_continuous_d₁₂ C hlcC V)).isClosed

end C2Compact

/-- **A homomorphism to a finite discrete group with closed kernel is continuous.** The
kernel is a closed subgroup of finite index (the quotient injects into the finite target),
hence open, and every fibre is a translate of it. Extracted from
`cocyclesTwoClassMap_continuous`. -/
theorem continuous_of_isClosed_ker_of_finite {Z H : Type*} [AddGroup Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [AddGroup H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]
    (φ : Z →+ H) (hK : IsClosed (φ.ker : Set Z)) : Continuous φ := by
  have : Finite (Z ⧸ φ.ker) := Finite.of_injective _ (QuotientAddGroup.kerLift_injective φ)
  have : φ.ker.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  have hKopen : IsOpen (φ.ker : Set Z) := φ.ker.isOpen_of_isClosed_of_finiteIndex hK
  refine (IsLocallyConstant.iff_isOpen_fiber_apply.2 fun x => ?_).continuous
  have hfib : φ ⁻¹' {φ x} = (fun y => y - x) ⁻¹' (φ.ker : Set Z) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, AddMonoidHom.mem_ker,
      map_sub, sub_eq_zero]
  rw [hfib]
  exact (continuous_id.sub continuous_const).isOpen_preimage _ hKopen

section ClassMap

variable (C : Rep ℤ G) (hlcC : IsLevelCompact C) (fmC : FormationModule C)
  (V : OpenNormalSubgroup G)

include fmC

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The degree-2 class map `H2π : Z²(G/V, C^V) → H²(G/V, C^V)` is continuous**
(`dual:topological-pairing`(b), C-side leg `dual-1-3-1-1-1-1`).  With the compact
`cocyclesTwoTopology` on the source and the **discrete** topology `⊥` on the finite
codomain `H²(G/V, C^V)` (`finiteLayerClassGroup_finite`), the class map is *locally
constant*, hence continuous.

Proof outline: the kernel `K = {z | H2π z = 0}` equals, by `H2π_eq_zero_iff`, the
closed subgroup `{z | ⇑z ∈ B²}` of the compact group `Z²` (`c2_isClosed_coboundaries`
pulled back along the continuous inclusion `Z² ↪ C²`).  Since `H²` is finite and `H2π`
is surjective (`Epi`), `K` has finite index; a closed finite-index subgroup of a
topological group is open (`AddSubgroup.isOpen_of_isClosed_of_finiteIndex`).  Every fibre
of `H2π` is a translate of `K`, hence open, so `H2π` is locally constant. -/
-- blueprint.tex dual:topological-pairing (b) (degree-2 class map continuous into finite H²)
theorem cocyclesTwoClassMap_continuous :
    @Continuous _ _ (cocyclesTwoTopology C hlcC V)
      (⊥ : TopologicalSpace ↥(groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2))
      ⇑(H2π (Rep.quotientToInvariants C (V : Subgroup G))).hom := by
  let tZ : TopologicalSpace ↥(cocycles₂ (Rep.quotientToInvariants C (V : Subgroup G))) :=
    cocyclesTwoTopology C hlcC V
  have htg : @IsTopologicalAddGroup _ tZ _ :=
    cocyclesTwoTopology_topologicalAddGroup C hlcC V
  let tH : TopologicalSpace ↥(groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2) := ⊥
  -- `H²` is finite (class formation invariant map).
  have hfin : Finite ↥(groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2) :=
    finiteLayerClassGroup_finite (Rep.trivial (k := ℤ) (G := G) ℤ) C fmC V
  -- The class map as an additive homomorphism; its kernel is `K`.
  set φ : ↥(cocycles₂ (Rep.quotientToInvariants C (V : Subgroup G))) →+
      ↥(groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2)
      := (H2π (Rep.quotientToInvariants C (V : Subgroup G))).hom.toAddMonoidHom with hφ
  -- `K = φ.ker` is closed: `K = Subtype.val ⁻¹' B²`, and `B²` is closed in `C²`.
  have hKclosed : @IsClosed _ tZ (φ.ker : Set _) := by
    let tC2 : TopologicalSpace ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G)) →
        ↥(Rep.quotientToInvariants C (V : Subgroup G))) :=
      c2FunTop C hlcC V _
    have hcont : @Continuous _ _ tZ
        (c2FunTop C hlcC V ((G ⧸ (V : Subgroup G)) × (G ⧸ (V : Subgroup G))))
        (Subtype.val : ↥(cocycles₂ (Rep.quotientToInvariants C (V : Subgroup G))) → _) :=
      continuous_induced_dom
    have hset : (φ.ker : Set _)
        = (Subtype.val : ↥(cocycles₂ (Rep.quotientToInvariants C (V : Subgroup G))) → _) ⁻¹'
            (coboundaries₂ (Rep.quotientToInvariants C (V : Subgroup G)) : Set _) := by
      ext z
      simp only [hφ, AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe, SetLike.mem_coe,
        Set.mem_preimage]
      exact H2π_eq_zero_iff z
    rw [hset]
    exact (c2_isClosed_coboundaries C hlcC V).preimage hcont
  have : @DiscreteTopology _ tH := ⟨rfl⟩
  exact continuous_of_isClosed_ker_of_finite φ hKclosed

end ClassMap

end TateCohomology
