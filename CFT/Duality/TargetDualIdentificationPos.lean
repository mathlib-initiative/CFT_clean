/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.TopologicalDual
import CFT.ClassFormations.Reciprocity
import CFT.ClassFormations.PontryaginLimitColimit
import CFT.ProfiniteCohomology.LayerPontryaginDual

/-!
# ℤ-free branch, `i ≥ 2`: the target-side dual identification (`cf:nakayama-tate-profinite`)

Blueprint `\label{cf:nakayama-tate-profinite}` (case `i ≥ 2`, the swapped pairing
`cor:profinite-cup-pairing-swapped`), feeding `\label{dual:abstract}` part (i),
`ℤ`-free branch.  This module is the **pure target-side plumbing** of `dual-4-3-3`:
it identifies the two dual targets appearing on the two sides of the `i ≥ 2`
Nakayama–Tate identification, up to the incarnation transport `eTgt`.

## The two targets

For `A : Rep ℤ G` finitely generated and `ℤ`-free (discrete), `i ≥ 2` and
`hj : (2 - i : ℤ) ≤ 0`, the module-side Tate group `Ĥ^{2-i}(G, A)` (degree
`2 - i ≤ 0`) is **compact profinite** (`aSideTopology`, `tateProfiniteProfiniteGrp`).
The two duals to be reconciled are:

* the **Pontryagin-dual** target of `nakayamaTateProfinitePos`
  (`CFT/ClassFormations/Reciprocity.lean`):
  `Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2-i))))`
  (circle-valued continuous characters of the compact `A`-side), and
* the **continuous `ℚ/ℤ`-dual** target of `thetaGeTwoCts`
  (`CFT/Duality/TopologicalDual.lean`):
  `Additive ↥(tateProfiniteProfiniteGrp A (2-i) hj) →ₜ+ QModZd`
  (continuous `ℚ/ℤ`-characters of the concrete profinite incarnation).

Both are **discrete** here: the LHS by
`discreteTopology_nakayamaTateProfinitePosTarget` (the Pontryagin dual of a compact
abelian group is discrete), and the RHS because a continuous homomorphism out of a
profinite (compact) group into the discrete `ℚ/ℤ` factors through a finite quotient.

## Structure of the identification

The identification is the composite of two independent pieces:

1. **The coefficient bridge** `tateProfinitePosPontryaginContinuousQModZEquiv`
   (`dual-4-3-3-1-1`): for the compact totally-disconnected `A`-side
   `X = ↥(tateProfinite A (2-i))` (with `aSideTopology`), a continuous circle-valued
   character has finite image (a profinite subgroup of `Circle` is finite, hence a
   group of roots of unity `⊆ image of ℚ/ℤ`), so
   `PontryaginDual (Multiplicative X)` is in bijection with the continuous
   `ℚ/ℤ`-characters `X →ₜ+ QModZd`.  This is the transpose of the discrete-torsion
   codomain bridge `dual-4-3-1-1`, and reuses the finite-layer reconciliation
   `characterModulePontryaginDualEquiv` (`LayerPontryaginDual.lean`) telescoped
   over the deflation layers via `tateProfiniteLayerPontryaginDualEquiv`
   (`PontryaginLimitColimit.lean`).

2. **The incarnation transport** along `eTgt` (`dual-4-3-3-1-2`): the canonical
   projection-compatible incarnation equiv `eTgt` (constrained by `hTgtπ`, as in
   `thetaGeTwoCts` / `thetaGeTwo_value_continuous`) is a **homeomorphism** between
   the concrete profinite incarnation `Additive ↥(tateProfiniteProfiniteGrp A
   (2-i) hj)` and the abstract compact carrier `↥(tateProfinite A (2-i))`
   (`aSideTopology`); precomposition of continuous characters along it transports
   the coefficient bridge's codomain `X →ₜ+ QModZd` to
   `Additive ↥(tateProfiniteProfiniteGrp A (2-i) hj) →ₜ+ QModZd`.

The two pieces compose to the deliverable `nakayamaTateProfinitePosTargetDualEquiv`.

## Status

This module is a **scaffold** for `dual-4-3-3-1`: it pins the faithful types of the
coefficient bridge and the assembled target identification, deferring their proofs
to the children `dual-4-3-3-1-1` (coefficient bridge) and `dual-4-3-3-1-2`
(incarnation transport + assembly).  It mentions no `theta*`, `dualityPairing*`,
or `nakayamaTate*` map — it is exactly the target-side plumbing named by
`dual-4-3-3`.
-/

open CFT.ClassFormations CFT.ProfiniteCohomology
open CategoryTheory CategoryTheory.Limits

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Continuity of the projection-compatible incarnation equiv `eTgt` into the
`A`-side topology** (`cf:nakayama-tate-profinite`, `i ≥ 2`).  For the canonical
projection-compatible incarnation equiv `eTgt` constrained by `hTgtπ`, the map
`eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2-i) hj) → ↥(tateProfinite A (2-i))`
is continuous for `aSideTopology A (2-i)`.  By the universal property
`continuous_into_aSide`, continuity reduces to layerwise continuity of
`tateProfiniteπ U ∘ eTgt`, which by `hTgtπ` equals the (continuous, finite/discrete
target) `ProfiniteGrp` limit projection `limit.π F U ∘ Additive.toMul`.  Extracted
from `nakayamaTateProfinitePosTargetDualEquiv` so downstream consumers
(`compactSpace_tateProfinitePSylowComap`, `dual-5-2-1`) can reuse the continuity. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, continuity of the incarnation equiv `eTgt`)
theorem continuous_eTgt_into_aSide (A : Rep ℤ G) [Module.Finite ℤ A]
    (i : ℤ) (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    @Continuous (Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj))
      ↥(tateProfinite A (2 - i)) _ (aSideTopology A (2 - i)) (⇑eTgt) := by
  set F := tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp with hF
  have htop : aSideTopology A (2 - i) = aSideTopologyNonpos A (2 - i) hj := dite_eq_left hj
  rw [htop]
  refine continuous_into_aSide A (2 - i) hj (⇑eTgt) (fun U => ?_)
  have hfin : Finite ↥(F.obj U) :=
    (finite_tateProfiniteLayer A U (2 - i) :
      Finite ↥((tateProfiniteDiagram A (2 - i) hj).obj U))
  have hdisc : DiscreteTopology ↥(F.obj U) := Finite.instDiscreteTopology
  have hcont : Continuous (⇑(limit.π F U)) := (ProfiniteGrp.Hom.hom (limit.π F U)).continuous
  have hcont' : @Continuous _ _ _ (⊥ : TopologicalSpace ↥(F.obj U)) (⇑(limit.π F U)) := by
    rw [← DiscreteTopology.eq_bot (α := ↥(F.obj U))]; exact hcont
  have hfun : (fun w : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) =>
        (tateProfiniteπ A (2 - i) hj U) (eTgt w))
      = (⇑(limit.π F U)) ∘ (Additive.toMul) :=
    funext (fun w => hTgtπ U (Additive.toMul w))
  rw [show (fun w : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) =>
    (tateProfiniteπ A (2 - i) hj U) (eTgt w)) = _ from hfun]
  exact hcont'.comp continuous_toMul

/-- The `Circle`-valued Pontryagin character of the compact `A`-side associated to a
continuous `ℚ/ℤ`-character `φ`, obtained by post-composing with the injection
`qCircleHom : ℚ/ℤ ↪ Circle`.  Continuity holds because `φ` is continuous into the
discrete `QModZd` and `qCircleHom` is continuous out of the discrete `ℚ/ℤ`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, ℚ/ℤ-character ↦ Circle-character)
noncomputable def qzChar (A : Rep ℤ G) [Module.Finite ℤ A] (i : ℤ) (_hj : (2 - i : ℤ) ≤ 0)
    (φ : letI := aSideTopology A (2 - i); (↥(tateProfinite A (2 - i)) →ₜ+ QModZd)) :
    letI := aSideTopology A (2 - i)
    PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i))) :=
  letI := aSideTopology A (2 - i)
  { toMonoidHom := qCircleHom.comp
      (AddMonoidHom.toMultiplicative
        (QModZd.equiv.toAddMonoidHom.comp φ.toAddMonoidHom))
    continuous_toFun :=
      (continuous_of_discreteTopology (f :=
        fun q : QModZd => qCircleHom (Multiplicative.ofAdd (QModZd.equiv q)))).comp
        (map_continuous φ) }

omit [TotallyDisconnectedSpace G] in
@[simp] theorem qzChar_apply (A : Rep ℤ G) [Module.Finite ℤ A] (i : ℤ)
    (hj : (2 - i : ℤ) ≤ 0)
    (φ : letI := aSideTopology A (2 - i); (↥(tateProfinite A (2 - i)) →ₜ+ QModZd))
    (m : Multiplicative ↥(tateProfinite A (2 - i))) :
    qzChar A i hj φ m
      = qCircleHom (Multiplicative.ofAdd (QModZd.equiv (φ (Multiplicative.toAdd m)))) :=
  rfl

/-- **Forward hom of the coefficient bridge** (`dual-4-3-3-1-1`): post-compose a
continuous `ℚ/ℤ`-character of the compact `A`-side with `qCircleHom` to get a
`Circle`-valued Pontryagin character (`qzChar`).  It is an additive-group hom into
the additive form of `PontryaginDual (Multiplicative X)`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, ℚ/ℤ-dual → Pontryagin dual, hom)
noncomputable def continuousQModZToPontryaginHom
    (A : Rep ℤ G) [Module.Finite ℤ A] (i : ℤ) (hj : (2 - i : ℤ) ≤ 0) :
    letI := aSideTopology A (2 - i)
    (↥(tateProfinite A (2 - i)) →ₜ+ QModZd)
      →+ Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i)))) :=
  letI := aSideTopology A (2 - i)
  { toFun := fun φ => Additive.ofMul (qzChar A i hj φ)
    map_zero' := by
      apply Additive.toMul.injective
      refine ContinuousMonoidHom.ext fun m => ?_
      exact map_one qCircleHom
    map_add' := fun φ ψ => by
      apply Additive.toMul.injective
      refine ContinuousMonoidHom.ext fun m => ?_
      exact map_mul qCircleHom _ _ }

omit [TotallyDisconnectedSpace G] in
/-- `continuousQModZToPontryaginHom` is **injective**: `qCircleHom` is injective, so
two continuous `ℚ/ℤ`-characters with equal `Circle`-valued post-compositions agree. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, coefficient bridge injective)
theorem continuousQModZToPontryaginHom_injective
    (A : Rep ℤ G) [Module.Finite ℤ A] (i : ℤ) (hj : (2 - i : ℤ) ≤ 0) :
    Function.Injective (continuousQModZToPontryaginHom A i hj) := by
  let := aSideTopology A (2 - i)
  intro φ ψ h
  have hchar : qzChar A i hj φ = qzChar A i hj ψ := congrArg Additive.toMul h
  apply ContinuousAddMonoidHom.ext
  intro x
  have hx : qCircleHom (Multiplicative.ofAdd (QModZd.equiv (φ x)))
      = qCircleHom (Multiplicative.ofAdd (QModZd.equiv (ψ x))) :=
    congrArg (fun c => c (Multiplicative.ofAdd x)) hchar
  have h2 := Multiplicative.ofAdd.injective (qCircleHom_injective hx)
  exact QModZd.equiv.injective h2

omit [TotallyDisconnectedSpace G] in
/-- `continuousQModZToPontryaginHom` is **surjective**: a continuous circle-valued
character `χ` of the compact totally-disconnected `A`-side is trivial on an open
subgroup (`tateProfiniteChar_trivial_openSubgroup`), hence on the kernel of a
finite-layer projection (`tateProfiniteπ_ker_cofinal`); by `circleChar_factor_extend`
it factors through a character `ψ` of the finite layer, which via
`characterModulePontryaginDualEquiv` corresponds to an algebraic `ℚ/ℤ`-character `c`
of the layer.  Pulling `c` back along the (continuous) layer projection yields a
continuous `ℚ/ℤ`-character mapping to `χ`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, coefficient bridge surjective)
theorem continuousQModZToPontryaginHom_surjective
    (A : Rep ℤ G) [Module.Finite ℤ A] (i : ℤ) (hj : (2 - i : ℤ) ≤ 0) :
    Function.Surjective (continuousQModZToPontryaginHom A i hj) := by
  let := aSideTopology A (2 - i)
  intro y
  set χ : PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i))) :=
    Additive.toMul y with hχ
  obtain ⟨H, hH⟩ := tateProfiniteChar_trivial_openSubgroup A (2 - i) hj χ
  obtain ⟨U, hU⟩ :=
    tateProfiniteπ_ker_cofinal A (2 - i) hj (H : Set _) H.isOpen (one_mem H)
  have htriv : ∀ m : Multiplicative ↥(tateProfinite A (2 - i)),
      (tateProfiniteπMulCont A (2 - i) hj U).toMonoidHom m = 1 → χ.toMonoidHom m = 1 := by
    intro m hm
    have hm1 : tateProfiniteπMulCont A (2 - i) hj U m = 1 := hm
    rw [tateProfiniteπMulCont_apply] at hm1
    have hm0 := ofAdd_eq_one.mp hm1
    have hmem : m ∈ H := by
      have hin := hU (Multiplicative.toAdd m) hm0
      simpa using hin
    exact hH m hmem
  obtain ⟨ψ, hψ⟩ := circleChar_factor_extend
    (tateProfiniteπMulCont A (2 - i) hj U).toMonoidHom χ.toMonoidHom htriv
  have hfin : Finite ↥((tateProfiniteDiagram A (2 - i) hj).obj U) :=
    finite_tateProfiniteLayer A U (2 - i)
  let : TopologicalSpace ↥((tateProfiniteDiagram A (2 - i) hj).obj U) := ⊥
  have : DiscreteTopology ↥((tateProfiniteDiagram A (2 - i) hj).obj U) := ⟨rfl⟩
  set ψ' : PontryaginDual (Multiplicative ↥((tateProfiniteDiagram A (2 - i) hj).obj U)) :=
    { toMonoidHom := ψ, continuous_toFun := continuous_of_discreteTopology } with hψ'
  obtain ⟨cc, hcc⟩ :=
    (characterModulePontryaginDualEquiv
      ↥((tateProfiniteDiagram A (2 - i) hj).obj U)).surjective ψ'
  set c : ↥((tateProfiniteDiagram A (2 - i) hj).obj U) →+ QModZ :=
    Multiplicative.toAdd cc with hc
  have hcψ : ∀ w : ↥((tateProfiniteDiagram A (2 - i) hj).obj U),
      qCircleHom (Multiplicative.ofAdd (c w)) = ψ (Multiplicative.ofAdd w) := by
    intro w
    have h1 : characterModuleToPontryaginDualHom
        ↥((tateProfiniteDiagram A (2 - i) hj).obj U) cc = ψ' := by
      rw [← characterModulePontryaginDualEquiv_apply]; exact hcc
    exact congrArg (fun η => η (Multiplicative.ofAdd w)) h1
  set πhom : ↥(tateProfinite A (2 - i)) →+ ↥((tateProfiniteDiagram A (2 - i) hj).obj U) :=
    AddMonoidHom.toMultiplicative.symm (tateProfiniteπMulCont A (2 - i) hj U).toMonoidHom
    with hπhom
  refine ⟨⟨QModZd.ofHom (c.comp πhom), ?_⟩, ?_⟩
  · change Continuous fun x =>
      (QModZd.ofHom c) ((tateProfiniteπ A (2 - i) hj U) x)
    exact Continuous.comp' continuous_of_discreteTopology
      (tateProfiniteπ_continuous_aSideTopology A (2 - i) hj U)
  apply Additive.toMul.injective
  refine ContinuousMonoidHom.ext fun m => ?_
  change qzChar A i hj _ m = χ m
  rw [qzChar_apply]
  change qCircleHom (Multiplicative.ofAdd (c (πhom (Multiplicative.toAdd m)))) = χ m
  rw [hcψ]
  exact hψ m

/-- Assembled equivalence: the `AddEquiv.ofBijective` of the injective, surjective
forward hom, then `.symm`. -/
noncomputable def tateProfinitePosPontryaginContinuousQModZEquiv
    (A : Rep ℤ G) [Module.Finite ℤ A] (i : ℤ) (hj : (2 - i : ℤ) ≤ 0) :
    letI := aSideTopology A (2 - i)
    Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i))))
      ≃+ (↥(tateProfinite A (2 - i)) →ₜ+ QModZd) :=
  letI := aSideTopology A (2 - i)
  (AddEquiv.ofBijective (continuousQModZToPontryaginHom A i hj)
    ⟨continuousQModZToPontryaginHom_injective A i hj,
     continuousQModZToPontryaginHom_surjective A i hj⟩).symm

/-- **Discreteness of the continuous `ℚ/ℤ`-dual of a compact additive group.**
For a compact topological additive group `X`, the compact-open topological dual
`X →ₜ+ QModZd` (continuous characters into the discrete `ℚ/ℤ`) is **discrete**:
the subbasic compact-open set `{f | f '' univ ⊆ {0}}` (`X` is compact, `{0}` open
in the discrete `QModZd`) is exactly the singleton `{0}`, so `{0}` is open and a
topological group with an open singleton is discrete.  This is the `ℚ/ℤ`-valued
analogue of `PontryaginDual.instDiscreteTopology` (dual of a compact group is
discrete), which is stated only for `Circle`-valued characters. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, continuous ℚ/ℤ-dual of compact is discrete)
-- (made non-private: reused by the `dual:abstract` (i) assembly `dual-4-5` in
-- `CFT/Duality/Abstract.lean` to supply the inverse-continuity `hinv` for the
-- `i = 1` and `i ≥ 2` discrete-source regimes, whose dual targets are discrete.)
theorem discreteTopology_continuousAddMonoidHom_qmodzd
    {X : Type} [TopologicalSpace X] [AddGroup X] [CompactSpace X] :
    DiscreteTopology (X →ₜ+ QModZd) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have hopen : IsOpen {f : X →ₜ+ QModZd | Set.MapsTo (⇑f) Set.univ {(0 : QModZd)}} :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (isOpen_discrete _))
  have heq : {f : X →ₜ+ QModZd | Set.MapsTo (⇑f) Set.univ {(0 : QModZd)}}
      = {(0 : X →ₜ+ QModZd)} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hf
      ext x
      have hx := hf (Set.mem_univ x)
      simpa using hx
    · rintro rfl x _
      simp
  rwa [heq] at hopen

/-- **Target-side dual identification for the `i ≥ 2` ℤ-free duality**
(`cf:nakayama-tate-profinite`, `dual-4-3-3-1`).  Identifies, as a topological
additive equivalence (`≃ₜ+`), the Pontryagin-dual target of
`nakayamaTateProfinitePos` with the continuous `ℚ/ℤ`-dual target of
`thetaGeTwoCts`, transported by the canonical projection-compatible incarnation
equiv `eTgt` (constrained by `hTgtπ`).  Both sides are discrete
(`discreteTopology_nakayamaTateProfinitePosTarget` on the left; a continuous
character out of a profinite group into discrete `ℚ/ℤ` on the right).

Assembled from the coefficient bridge
`tateProfinitePosPontryaginContinuousQModZEquiv` (`dual-4-3-3-1-1`) followed by the
`eTgt`-precomposition transport (`dual-4-3-3-1-2`).  Pure target-side plumbing: it
mentions no `theta*`, `dualityPairing*`, or `nakayamaTate*` map. -/
-- blueprint.tex cf:nakayama-tate-profinite (i ≥ 2, target dual identification)
noncomputable def nakayamaTateProfinitePosTargetDualEquiv
    (A : Rep ℤ G) [Module.Finite ℤ A] (i : ℤ) (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    letI := aSideTopology A (2 - i)
    ContinuousAddEquiv
      (Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i)))))
      (Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) →ₜ+ QModZd) := by
  letI := aSideTopology A (2 - i)
  set F := tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp with hF
  -- Step 2: `hTgtπ` pins `eTgt` to the canonical projection-compatible incarnation
  -- equiv `aSideAddEquiv` (both intertwine `tateProfiniteπ` with the `ProfiniteGrp`
  -- limit projection, which is jointly injective — `Concrete.limit_ext`).
  have hEqTgt : ∀ w : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj),
      eTgt w = aSideAddEquiv A (2 - i) hj w := by
    intro w
    have hpres : PreservesLimit F (forget ProfiniteGrp) := by
      have h1 : PreservesLimit F (forget₂ ProfiniteGrp Profinite ⋙ forget Profinite) :=
        inferInstance
      have e : forget₂ ProfiniteGrp Profinite ⋙ forget Profinite = forget ProfiniteGrp :=
        HasForget₂.forget_comp
      rwa [e] at h1
    have hval : Additive.toMul
        ((tateProfiniteTransportGrp A (2 - i) hj).addEquiv.symm (eTgt w)) = Additive.toMul w := by
      apply Concrete.limit_ext F
      intro U
      have h1 := tateProfiniteπ_eq_limitπ_Grp A (2 - i) hj U (eTgt w)
      have h2 := hTgtπ U (Additive.toMul w)
      -- `Additive.ofMul (Additive.toMul w) = w`, so `h2` is about `eTgt w`.
      exact h1.symm.trans h2
    have hval2 : (tateProfiniteTransportGrp A (2 - i) hj).addEquiv.symm (eTgt w) = w :=
      Additive.toMul.injective hval
    have hfin : eTgt w = (tateProfiniteTransportGrp A (2 - i) hj).addEquiv w := by
      have hh := congrArg (tateProfiniteTransportGrp A (2 - i) hj).addEquiv hval2
      rwa [AddEquiv.apply_symm_apply] at hh
    exact hfin
  -- The transport equation `aSideTopology = aSideTopologyNonpos` (`2-i ≤ 0`);
  -- `aSideTopologyNonpos` is by definition `tateProfiniteTopologyOfGrp (aSideAddEquiv)`.
  have htop : aSideTopology A (2 - i) = aSideTopologyNonpos A (2 - i) hj := dite_eq_left hj
  -- Step 2 (cont.): `eTgt` is **continuous** into `aSideTopology`.  By the universal
  -- property `continuous_into_aSide`, continuity reduces to layerwise continuity of
  -- `tateProfiniteπ U ∘ eTgt`, which by `hTgtπ` equals the `ProfiniteGrp` limit
  -- projection `limit.π F U ∘ Additive.toMul` into the (finite, discrete) layer.
  have hcontF : @Continuous (Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj))
      ↥(tateProfinite A (2 - i)) _ (aSideTopology A (2 - i)) (⇑eTgt) := by
    rw [htop]
    refine continuous_into_aSide A (2 - i) hj (⇑eTgt) (fun U => ?_)
    have hfin : Finite ↥(F.obj U) :=
      (finite_tateProfiniteLayer A U (2 - i) :
        Finite ↥((tateProfiniteDiagram A (2 - i) hj).obj U))
    have hdisc : DiscreteTopology ↥(F.obj U) := Finite.instDiscreteTopology
    have hcont : Continuous (⇑(limit.π F U)) := (ProfiniteGrp.Hom.hom (limit.π F U)).continuous
    have hcont' : @Continuous _ _ _ (⊥ : TopologicalSpace ↥(F.obj U)) (⇑(limit.π F U)) := by
      rw [← DiscreteTopology.eq_bot (α := ↥(F.obj U))]; exact hcont
    have hfun : (fun w : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) =>
          (tateProfiniteπ A (2 - i) hj U) (eTgt w))
        = (⇑(limit.π F U)) ∘ (Additive.toMul) :=
      funext (fun w => hTgtπ U (Additive.toMul w))
    rw [show (fun w : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) =>
      (tateProfiniteπ A (2 - i) hj U) (eTgt w)) = _ from hfun]
    exact hcont'.comp continuous_toMul
  -- Step 2 (cont.): a continuous bijection from a compact space to a Hausdorff space
  -- is a homeomorphism, so `eTgt` upgrades to a homeomorphism for `aSideTopology`.
  haveI hT2 : @T2Space ↥(tateProfinite A (2 - i)) (aSideTopology A (2 - i)) := by
    rw [htop]; exact t2Space_aSide A (2 - i) hj
  let eTgtHomeo : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃ₜ
      ↥(tateProfinite A (2 - i)) :=
    Continuous.homeoOfEquivCompactToT2 (f := eTgt.toEquiv) hcontF
  let eTgtCAE : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃ₜ+
      ↥(tateProfinite A (2 - i)) :=
    ContinuousAddEquiv.mk' eTgtHomeo (fun x y => map_add eTgt x y)
  -- Step 3: precompose continuous characters along the homeomorphism `eTgtCAE`.
  let precomp : (↥(tateProfinite A (2 - i)) →ₜ+ QModZd)
      ≃+ (Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) →ₜ+ QModZd) :=
    { toFun := fun f => f.comp (ContinuousAddMonoidHom.toContinuousAddMonoidHom eTgtCAE)
      invFun := fun g => g.comp (ContinuousAddMonoidHom.toContinuousAddMonoidHom eTgtCAE.symm)
      left_inv := by
        intro f
        apply ContinuousAddMonoidHom.ext
        intro x
        change f (eTgtCAE (eTgtCAE.symm x)) = f x
        rw [eTgtCAE.apply_symm_apply]
      right_inv := by
        intro g
        apply ContinuousAddMonoidHom.ext
        intro x
        change g (eTgtCAE.symm (eTgtCAE x)) = g x
        rw [eTgtCAE.symm_apply_apply]
      map_add' := by
        intro f g
        apply ContinuousAddMonoidHom.ext
        intro x
        rfl }
  -- Step 1 + 4: compose with the coefficient bridge and upgrade to `≃ₜ+` (both discrete).
  let e : Additive (PontryaginDual (Multiplicative ↥(tateProfinite A (2 - i))))
      ≃+ (Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) →ₜ+ QModZd) :=
    (tateProfinitePosPontryaginContinuousQModZEquiv A i hj).trans precomp
  haveI hLHS := discreteTopology_nakayamaTateProfinitePosTarget A i (by omega)
  haveI hRHS : DiscreteTopology
      (Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) →ₜ+ QModZd) :=
    discreteTopology_continuousAddMonoidHom_qmodzd
  exact ContinuousAddEquiv.mk'
    { toEquiv := e.toEquiv
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
    e.map_add

end CFT.Duality
