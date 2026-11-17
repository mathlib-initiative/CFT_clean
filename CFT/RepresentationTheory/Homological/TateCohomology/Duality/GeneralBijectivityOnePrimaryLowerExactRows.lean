/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityOnePrimaryLowerRow

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PSylowDualFunctionExactRows

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityNonposPrimaryRows

public import CFT.RepresentationTheory.Homological.ContCohomology.SeamPSylowForward

public import CFT.RepresentationTheory.Homological.ContCohomology.TateSeamH1System

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.SeamRangePrimary


/-!
# The lower exact rows of the `i = 1` seam `p`-primary five-lemma ladder
(`dual-5-3-1-1-2-2`)

Task `dual-5-3-1-1-2-2`.  The **lower row** of the `i = 1` seam, `p`-primary
five-lemma ladder (blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3): the
`Function.Exact` facts of the `ℚ/ℤ`-Pontryagin dual of the `A`-side `p`-part Tate
LES of the `ℤ`-free presentation `0 → R → F → A → 0`, around the seam degrees
`0, 1`.

This is the seam analog of the lower section of `GeneralBijectivityPosPrimaryRows`
(`exactL₂Pos`/`exactL₃Pos`/`exactL₄Pos`, task `dual-5-2-2-2-lower`), stated over
the seam lower ladder maps of `CFT/Duality/GeneralBijectivityOnePrimaryLowerRow.lean`
(`dual-5-3-1-1-1-3`):

* the profinite-regime `p`-Sylow duals `ladderMapGrhoOnePrimaryProf`
  /`ladderMapGpiOnePrimaryProf` (target degree `0`, the `A`-side `p`-Sylow closed
  subgroup `abelianProfinitePSylow`);
* the discrete-regime `primaryComponent` dual `ladderMapGrhoOnePrimaryDisc`
  (target degree `1`, the discrete torsion `p`-primary component);
* the seam-crossing lower connecting rung `ladderMapG2One`
  (`dual-5-3-1-1-1-3-1`), the `ℚ/ℤ`-dual `D(R,1)(p) → D(A,0)(p)` of the `A`-side
  seam boundary `δ : Ĥ⁰(A'') → Ĥ¹(A')`, carrying the connecting-rung sign
  `(-1)^{|i-1|+1}` (`i = 1`).

## The three lower nodes

The lower row `A`-side Tate LES dual (`p`-part, `ℚ/ℤ`-Pontryagin) around the seam
crossing `Ĥ⁰ → Ĥ¹` reads

    ⋯ →[ρ*] D(R,1) →[δ* = G2One] D(A,0) →[π*] D(F,0) →[ρ*] D(R,0) → ⋯

so the three exactness nodes (mirroring `exactL₄/L₃/L₂Pos`, whose base/raised
degrees `2-i`/`3-i` become `0`/`1` at the seam) are:

* **`exactL₄One`** — node `D(F,0)(p)`, `Function.Exact π* ρ*`, purely functorial
  (both profinite `p`-Sylow duals at degree `0`; no connecting rung, no sign).
  Proved here by consuming the packaged `A`-side `p`-Sylow exactness at `Ĥ⁰(F)(p)`
  (`exact_pSylowComapCtsMap_at_F` at `n = 0`) through the exact Pontryagin functor
  `compLeftQModZd_exact`.
* **`exactL₃One`** — node `D(A,0)(p)`, `Function.Exact G2One π*`, the seam-crossing
  node where the connecting rung meets the profinite degree-`0` `π`-dual.
* **`exactL₂One`** — node `D(R,1)(p)`, `Function.Exact ρ* G2One`, the seam-crossing
  node where the discrete degree-`1` `ρ`-dual meets the connecting rung.

`exactL₃One`/`exactL₂One` are the genuinely seam-crossing nodes: their underlying
(pre-dual) exactness is the `A`-side `p`-part Tate LES at the seam boundary
`Ĥ⁰(A'') → Ĥ¹(A')`, over the mixed profinite/discrete continuous restriction
`seamPSylowComapCtsMap` (`CFT/Duality/SeamConnectingPrimary.lean`).  That
seam-crossing pre-dual exactness is not yet packaged (the pos analog's
`exact_pSylowComapCtsMap_at_A`/`_at_R` require `n ≤ -1`, all-profinite).

`exactL₃One` (node `D(A,0)`, task `dual-5-3-1-1-2-2-1`) is now discharged as
compiling glue: it peels the connecting-rung sign (`exact_zsmul_left`) and dualises
the pre-dual seam exactness `exact_seamPSylowComapCtsMap_at_A` through the mixed
compact/discrete `ℚ/ℤ`-dual functor `compLeftQModZd_exact_mixed` (both helpers
introduced here; `compLeftQModZd_exact_mixed` is now proved (task
`dual-5-3-1-1-2-2-1-2`), while `exact_seamPSylowComapCtsMap_at_A`'s proof is
deferred to the covering child `dual-5-3-1-1-2-2-1-1`).  `exactL₂One` (node `D(R,1)`)
remains deferred to `dual-5-3-1-1-2-2-2`.

All exactness facts are carried faithfully from `cf:tate-les-lc` (no added
hypotheses).

Blueprint `dual:abstract`(ii) / `dual:ii-content` Step 3 (five-lemma ladder rows,
`i = 1` seam; lower row).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- Commutativity of a `p`-Sylow comap subtype of
`Additive ↥(tateProfiniteProfiniteGrp M n hn)`, read off the ambient `CommGroup`
structure `tateProfiniteProfiniteGrpCommGroup` (top-level restatement of
`ThetaResolutionVerticalsPos.comap_pSylow_add_comm`, so the seam lower rows can
feed `compLeftQModZd_exact`'s `Prop`-typed commutativity hypotheses without the
pos bundle in scope). -/
theorem comapPSylowAddComm (M : Rep ℤ G) [Module.Finite ℤ M] (p : ℕ) (n : ℤ) (hn : n ≤ 0)
    (eTgtM : Additive ↥(tateProfiniteProfiniteGrp M n hn) ≃+ ↥(tateProfinite M n))
    (a b : ↥((abelianProfinitePSylow p ↥(tateProfinite M n)).comap eTgtM.toAddMonoidHom)) :
    a + b = b + a :=
  Subtype.ext (add_comm (a : Additive ↥(tateProfiniteProfiniteGrp M n hn)) (b : _))

/-- **Mixed-regime Pontryagin (`ℚ/ℤ`) dual exactness with a discrete target pair**
(`dual:abstract`(ii) Step 3, `i = 1` seam).  The seam-crossing dual nodes join a
(compact profinite) source `X` to a **discrete torsion** pair `Y, Z`: a continuous
exact pair `φ₁ : X →ₜ+ Y`, `φ₂ : Y →ₜ+ Z` with `Y`, `Z` **discrete** dualises to
an exact pair (in reverse order) of continuous `ℚ/ℤ`-characters.

Unlike the both-profinite `compLeftQModZd_exact`
(`CFT/Duality/PSylowDualExactRow.lean`), which needs `X`, `Y`, `Z` all compact
(the Pontryagin extension-of-characters step uses compactness), here the target
pair `Y`, `Z` is discrete torsion (`primaryComponent (TateDisc · 1)`), which is
**not** compact.  The analytic content is instead the algebraic injectivity of
`ℚ/ℤ` (as in `tateDual_exact` / `characterModule_dual_exact`): a continuous
character of the discrete `Y` vanishing on `ker φ₂ = range φ₁` factors through
`Y / ker φ₂ ↪ Z` and extends to `Z`, the extension being continuous because `Z`
is discrete.  Compactness of `X` is not used — `φ₁` enters only through
`range φ₁ = ker φ₂`.

Proved (`dual-5-3-1-1-2-2-2-2`) via `Function.Exact.of_comp_of_mem_range`: the
`range ⊆ ker` half is formal (`φ₂ ∘ φ₁ = 0`); the `ker ⊆ range` half transports
`characterModule_dual_exact` of the algebraic pair `ker φ₂ ↪ Y →[φ₂] Z` across the
discrete codomain bridge `dCharEquiv` (continuous `ℚ/ℤ`-character = character module
for discrete `Y`, `Z`). -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content Step 3
-- (mixed compact/discrete ℚ/ℤ-dual of an exact pair)
theorem seamCompLeftQModZd_exact {X Y Z : Type}
    [AddGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [DiscreteTopology Y]
    [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z] [DiscreteTopology Z]
    (φ₁ : X →ₜ+ Y) (φ₂ : Y →ₜ+ Z) (h : Function.Exact φ₁ φ₂) :
    Function.Exact
      (ContinuousAddMonoidHom.compLeft QModZd φ₂).toAddMonoidHom
      (ContinuousAddMonoidHom.compLeft QModZd φ₁).toAddMonoidHom := by
  apply Function.Exact.of_comp_of_mem_range
  · -- The `range ⊆ ker` half is formal: `(χ ∘ φ₂) ∘ φ₁ = χ ∘ (φ₂ ∘ φ₁) = χ ∘ 0 = 0`.
    funext χ
    apply ContinuousAddMonoidHom.ext
    intro x
    change χ (φ₂ (φ₁ x)) = 0
    rw [h.apply_apply_eq_zero x, map_zero]
  · -- The `ker ⊆ range` half: algebraic injectivity of `ℚ/ℤ` (`characterModule_dual_exact`).
    intro ψ hψ
    -- `hψ : ψ ∘ φ₁ = 0`, i.e. `ψ` vanishes on `range φ₁`.
    have hvanish : ∀ x, ψ (φ₁ x) = 0 := fun x => DFunLike.congr_fun hψ x
    -- the algebraic character `ψ_alg : CharacterModule Y` (`Y` discrete, so continuous = algebraic)
    set ψalg : CharacterModule Y := dCharEquiv Y ψ with hψalg
    -- `characterModule_dual_exact` applied to `ker φ₂ ↪ Y →[φ₂] Z`
    set φ₂lin : Y →ₗ[ℤ] Z := φ₂.toAddMonoidHom.toIntLinearMap with hφ₂lin
    have hCM := ContinuousCohomology.characterModule_dual_exact
      (LinearMap.exact_subtype_ker_map φ₂lin)
    -- `ψ_alg` restricted to `ker φ₂ = range φ₁` vanishes
    have hker0 : CharacterModule.dual (LinearMap.ker φ₂lin).subtype ψalg = 0 := by
      ext y
      obtain ⟨y, hy⟩ := y
      have hy0 : φ₂ y = 0 := hy
      obtain ⟨x, rfl⟩ := (h y).mp hy0
      rw [CharacterModule.dual_apply, hψalg]
      change dCharEquiv Y ψ (φ₁ x) = 0
      rw [dCharEquiv_apply]
      rw [hvanish x, map_zero]
    -- hence `ψ_alg = χ_alg ∘ φ₂` for some algebraic character `χ_alg : CharacterModule Z`
    obtain ⟨χalg, hχalg⟩ := (hCM ψalg).mp hker0
    -- `χ_alg` is continuous because `Z` is discrete; `compLeft φ₂ χ = χ ∘ φ₂ = ψ`
    refine ⟨(dCharEquiv Z).symm χalg, ?_⟩
    apply ContinuousAddMonoidHom.ext
    intro y
    have hy := DFunLike.congr_fun hχalg y
    rw [hψalg, dCharEquiv_apply, CharacterModule.dual_apply] at hy
    change (dCharEquiv Z).symm χalg (φ₂ y) = ψ y
    rw [dCharEquiv_symm_apply]
    exact hy

/-- **Mixed compact/discrete Pontryagin (`ℚ/ℤ`) dual exactness** (`dual:abstract`(ii)
Step 3, seam node).  A `Function.Exact` pair `φ₁ : X →ₜ+ Y`, `φ₂ : Y →ₜ+ Z` of
topological abelian groups with the **source pair `X`, `Y` compact profinite** (bare
`AddGroup` with `Prop`-typed commutativity, as in `compLeftQModZd_exact`) and the
**target `Z` discrete** is sent by the topological `ℚ/ℤ`-dual `compLeft QModZd (-)` to
a `Function.Exact` pair in reverse order.  This is the seam-crossing analog of the
all-compact `compLeftQModZd_exact` (`CFT/Duality/PSylowDualExactRow.lean`) and the
all-discrete `compLeftQModZd_exact_disc`
(`CFT/Duality/GeneralBijectivityNonposPrimaryRows.lean`): here the seam pair mixes a
compact `p`-Sylow source with a discrete `p`-primary-component target, which
neither existing lemma covers.  Because the *target* `Z` is discrete, the analytic
`ker ⊆ range` half needs no Pontryagin character-extension: the extending character
is automatically continuous (`continuous_of_discreteTopology`), so the module-level
exactness of `Hom(-, ℚ/ℤ)` (`characterModule_dual_exact`) supplies it directly. -/
-- blueprint.tex dual:abstract (ii) Step 3 (mixed compact/discrete ℚ/ℤ-dual of exact pair)
theorem compLeftQModZd_exact_mixed {X Y Z : Type}
    [AddGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [AddGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    [AddCommGroup Z] [TopologicalSpace Z] [DiscreteTopology Z]
    (hXcomm : ∀ a b : X, a + b = b + a) (hYcomm : ∀ a b : Y, a + b = b + a)
    (φ₁ : X →ₜ+ Y) (φ₂ : Y →ₜ+ Z)
    (h : Function.Exact φ₁ φ₂) :
    Function.Exact
      (ContinuousAddMonoidHom.compLeft QModZd φ₂).toAddMonoidHom
      (ContinuousAddMonoidHom.compLeft QModZd φ₁).toAddMonoidHom := by
  -- Length (44 lines, half of them comments).  Necessary: the formal `range ⊆ ker` half
  -- is 5 lines and the `ker ⊆ range` half is the transport of `characterModule_dual_exact`;
  -- no lemma to extract beyond that one, no construction to fix, strategy direct.
  -- Rebuild the abelian structure on top of the given `AddGroup` instances on the
  -- (compact) source pair `X`, `Y` (diamond-free: `toAddMonoidHom` is definitionally
  -- the `AddGroup`'s), so `X`, `Y` become `ℤ`-modules and the algebraic character
  -- module machinery applies.  Commutativity moves from an instance to the `Prop`
  -- hypotheses so the `AddGroup`-typed `p`-Sylow comap maps feed.
  let : AddCommGroup X := { (inferInstance : AddGroup X) with add_comm := hXcomm }
  let : AddCommGroup Y := { (inferInstance : AddGroup Y) with add_comm := hYcomm }
  -- `Function.Exact` splits into the formal `range ⊆ ker` half (the composite dual
  -- vanishes because `φ₂ ∘ φ₁ = 0`) and the analytic `ker ⊆ range` half.  Because the
  -- *target* `Z` is discrete, the analytic half is purely algebraic: continuity of
  -- the extending character is automatic (`continuous_of_discreteTopology`), so no
  -- Pontryagin character-extension is needed and the module-level exactness of
  -- `Hom(-, ℚ/ℤ)` (`characterModule_dual_exact`) supplies the extension directly.
  -- (The compactness of `X`, `Y` is genuinely unused here; the seam pair keeps it
  -- so the lemma feeds the same `p`-Sylow comap maps as the all-compact analog.)
  refine Function.Exact.of_comp_of_mem_range ?_ ?_
  · -- `(compLeft φ₁) ∘ (compLeft φ₂) = 0`: for `χ : Z →ₜ+ QModZd` and `y : Y`,
    -- `((χ ∘ φ₂) ∘ φ₁) y = χ (φ₂ (φ₁ y)) = χ 0 = 0`.
    funext χ
    apply ContinuousAddMonoidHom.ext
    intro y
    change χ (φ₂ (φ₁ y)) = 0
    rw [h.apply_apply_eq_zero y, map_zero]
  · intro ψ hψ
    -- The module-level contravariant exactness of `Hom(-, ℚ/ℤ)` on the underlying
    -- `ℤ`-linear maps of `φ₁`, `φ₂` (`characterModule_dual_exact`).
    have hCM := characterModule_dual_exact
      (f := φ₁.toAddMonoidHom.toIntLinearMap) (g := φ₂.toAddMonoidHom.toIntLinearMap) h
    -- `ψ` as an algebraic character (`QModZd = QModZ` definitionally; `QModZd.equiv`
    -- is the identity), killed by `dual φ₁` since `ψ` vanishes on `range φ₁ = ker φ₂`.
    have hkill : CharacterModule.dual φ₁.toAddMonoidHom.toIntLinearMap
        (QModZd.equiv.toAddMonoidHom.comp ψ.toAddMonoidHom) = 0 := by
      ext x
      change QModZd.equiv (ψ (φ₁ x)) = 0
      rw [show ψ (φ₁ x) = 0 from DFunLike.congr_fun hψ x]
      rfl
    -- Hence `ψ` factors as `χalg ∘ φ₂` for some algebraic character `χalg` of `Z`.
    obtain ⟨χalg, hχ⟩ := (hCM _).mp hkill
    -- `Z` is discrete, so `χalg` is automatically a continuous `ℚ/ℤ`-character.
    refine ⟨⟨QModZd.ofHom χalg, continuous_of_discreteTopology⟩, ?_⟩
    apply ContinuousAddMonoidHom.ext
    intro y
    change χalg (φ₂ y) = ψ y
    exact DFunLike.congr_fun hχ y

-- `rw [← Category.assoc]` must match across the `tateProfiniteπ` codomain
-- `(tateCohomologyFunctor 0).obj (quotientToInvariants …)` vs the layer short complex's
-- `(S.map (quotientToInvariantsFunctor _)).X₃` (Mathlib's `ShortComplex.map`); BUMP.md A.1/5.
omit [TotallyDisconnectedSpace G] in
-- `Rep.quotientToInvariantsFunctor` is `@[implicit_reducible]` upstream (Mathlib v4.36);
-- seal retired.
/-- **Fixed-layer composite-zero at the seam node** (`profinite-cohom:tate-les`, `i = 0`):
the degree-`0` functoriality map `g_*` followed by the layer projection `π_{U₀}` and the
finite Tate connecting map of the fixed-point sequence at `U₀` vanishes.  Naturality
`tateProfiniteMap_comp_π` turns `π ∘ g_*` into the fixed-layer `g`, and `g ≫ δ = 0` is
`TateCohomology.map_δ`.  Extracted from `exact_seamPSylowComapCtsMap_at_A`. -/
-- blueprint.tex profinite-cohom:tate-les (composite g ≫ δ = 0 at the seam, finite layer)
theorem tateProfiniteMap_g_comp_π_comp_layerδ (S : ShortComplex (Rep ℤ G))
    (hSE : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) :
    tateProfiniteMap S.X₂ S.X₃ S.g 0
        ≫ tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀
        ≫ TateCohomology.δ (layerShortExact S hSE U₀ h₁ h₂ h₃ U₀ le_rfl) 0 = 0 := by
  rw [← Category.assoc, tateProfiniteMap_comp_π S.X₂ S.X₃ S.g 0 (le_refl (0 : ℤ)) U₀,
    Category.assoc,
    show (_root_.tateCohomologyFunctor 0).map
          (fixedRepMap S.X₂ S.X₃ S.g (U₀ : Subgroup G))
          ≫ TateCohomology.δ (layerShortExact S hSE U₀ h₁ h₂ h₃ U₀ le_rfl) 0 = 0 from
      TateCohomology.map_δ (layerShortExact S hSE U₀ h₁ h₂ h₃ U₀ le_rfl) 0,
    Limits.comp_zero]

/-- **Pre-dual `A`-side `p`-part Tate LES exactness at the seam node `Ĥ⁰(A)(p)`**
(`dual:abstract`(ii) Step 3, `i = 1` seam, dual node `D(A,0)(p)`).  The genuinely
seam-crossing (pre-dual) `Function.Exact` fact at the `A`-corner degree-`0` node,
crossing `Ĥ⁰ → Ĥ¹`: the profinite degree-`0` `p`-Sylow functoriality map
`π_* = pSylowComapCtsMap S.g …` (image) followed by the mixed profinite/discrete
seam connecting map `seamPSylowComapCtsMap …` (kernel).

This is the seam analog of the all-profinite pos node `exact_pSylowComapCtsMap_at_A`
(`CFT/Duality/PSylowANegExactRow.lean`, which requires `n ≤ -1`).  Where that node
transports the integral non-positive Tate LES `tateProfiniteLES_exact₃`, the seam
node's connecting arrow `Ĥ⁰(A'')(p) → H¹(A')(p)` exists only `p`-primarily; its
exactness is the `p`-primary seam triple `tateProfinitePadicLES_seam`
/`tateProfinitePadicLES_exact₃_seam` (`CFT/ProfiniteCohomology/TateLES.lean`),
restricted from the `⊗ ℤ_p` seam carriers onto the profinite `p`-Sylow / discrete
`primaryComponent` seam carriers (reusing the seam membership crux
`tateProfiniteδSeam_map_mem_primaryComponent`, `CFT/Duality/SeamConnectingPrimary.lean`,
which factors the seam δ through the finite fixed layer `Ĥ⁰(G/U₀, A''^{U₀})`).  Its
topological `ℚ/ℤ`-dual (through the mixed dual lemma `compLeftQModZd_exact_mixed`)
is exactly the seam node exactness `exactL₃One` needs.  Proof deferred to
`dual-5-3-1-1-2-2-1-1`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (pre-dual A-side exactness at seam node Ĥ⁰(A)(p))
-- blueprint.tex profinite-cohom:tate-les (p-primary seam Ĥ⁰(G,A'')(p) → H¹(G,A')(p), i = 0)
theorem exact_seamPSylowComapCtsMap_at_A (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) (hp : p.Prime)
    (eTgt₂ : Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ)))
        ≃+ ↥(tateProfinite S.X₂ 0))
    (hTgtπ₂ : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₂ 0 (le_refl (0 : ℤ)) U) (eTgt₂ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₂ 0 (le_refl (0 : ℤ))
                ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (eTgt₃ : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))
        ≃+ ↥(tateProfinite S.X₃ 0))
    (hTgtπ₃ : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgt₃ (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
                ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Function.Exact
      ⇑(pSylowComapCtsMap S.g p 0 (le_refl (0 : ℤ)) eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃)
      ⇑(seamPSylowComapCtsMap S hSE U₀ h₁ h₂ h₃ p hp eTgt₃ hTgtπ₃) := by
  -- Length (~75 lines).  Necessary: the two halves of `Function.Exact` are each an
  -- incarnation transport (`eTgt₂`/`eTgt₃`) of an integral fact — the composite-zero
  -- (extracted: `tateProfiniteMap_g_comp_π_comp_layerδ`) and the kernel inclusion
  -- `tateProfiniteδSeam_pSylow_ker_le_range` (already a lemma).  What remains is the
  -- subtype/incarnation bookkeeping; strategy direct, not circular, no construction to fix.
  -- The discreteness hypotheses are part of the statement but not used by the proof
  -- (TechDebt.md §21: an unused hypothesis is silenced by a use, not renamed).
  have _ := hd₁
  have _ := hd₂
  have _ := hd₃
  -- **Integral morphism-level seam composite-zero** `g ≫ δSeam = 0` at deg `0`
  -- (mirrors `exact_seamZeroPSylowComapCtsMap_at_A`'s `hcompM`, `⊗ℤ_p`-free): the
  -- naturality square `tateProfiniteMap_comp_π` reduces `π ∘ g` to the finite
  -- fixed-layer map `g_layer`, and `g_layer ≫ tateδ = 0` is the finite Tate
  -- composite `TateCohomology.map_δ` at layer `U₀`.
  have hcompM : tateProfiniteMap S.X₂ S.X₃ S.g 0
        ≫ tateProfiniteδSeam S hSE U₀ h₁ h₂ h₃ = 0 := by
    have hfront := tateProfiniteMap_g_comp_π_comp_layerδ S hSE U₀ h₁ h₂ h₃
    rw [tateProfiniteδSeam]
    -- the same `ShortComplex.map` object mismatch as in `hfront`'s own proof
    set_option backward.isDefEq.respectTransparency.types false in
    slice_lhs 1 3 => rw [hfront]
    simp only [Limits.zero_comp]
  refine Function.Exact.of_comp_of_mem_range ?_ ?_
  · -- **`π_* then δ = 0`.**  The seam value at `π_* b` coerces to
    -- `equiv⁻¹ (δSeam (g (eTgt₂ b)))`, and `g ≫ δSeam = 0` kills the argument.
    funext b
    apply Subtype.ext
    rw [Function.comp_apply, seamPSylowComapCtsMap_apply_coe, Pi.zero_apply,
      ZeroMemClass.coe_zero]
    rw [show eTgt₃ ((pSylowComapCtsMap S.g p 0 (le_refl (0 : ℤ)) eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃ b) :
            Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))))
          = tateProfiniteMap S.X₂ S.X₃ S.g 0
              (eTgt₂ (b : Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ))))) from
        eTgt_tateProfiniteProfiniteGrpMap S.g 0 (le_refl (0 : ℤ)) eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃
          (b : Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ))))]
    have hz : (tateProfiniteδSeam S hSE U₀ h₁ h₂ h₃).hom
        (tateProfiniteMap S.X₂ S.X₃ S.g 0
          (eTgt₂ (b : Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ)))))) = 0 := by
      have h : (tateProfiniteMap S.X₂ S.X₃ S.g 0 ≫ tateProfiniteδSeam S hSE U₀ h₁ h₂ h₃)
          (eTgt₂ (b : Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ))))) = 0 := by
        rw [hcompM]; rfl
      rwa [ModuleCat.comp_apply] at h
    exact hz
  · -- **`ker δ ⊆ range π_*`.**  Consume the child forward inclusion
    -- `tateProfiniteδSeam_pSylow_ker_le_range` (integral, on `abelianProfinitePSylow`,
    -- no `p`-divisibility hypothesis), then transport the lift `w` back to the
    -- `p`-Sylow comap subgroup via `eTgt₂⁻¹` / `eTgt_tateProfiniteProfiniteGrpMap`.
    intro b hb
    -- From `hb` (equality in the `primaryComponent` subtype), extract the integral
    -- seam kernel condition on `x = eTgt₃ b`.
    have hval : (tateProfiniteδSeam S hSE U₀ h₁ h₂ h₃).hom
        (eTgt₃ (b : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))))) = 0 := by
      have h := congrArg Subtype.val hb
      rw [ZeroMemClass.coe_zero, seamPSylowComapCtsMap_apply_coe] at h
      exact h
    have hx : eTgt₃ (b : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))))
        ∈ abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0) := AddSubgroup.mem_comap.mp b.2
    obtain ⟨w, hw_mem, hw_eq⟩ :=
      tateProfiniteδSeam_pSylow_ker_le_range S hSE U₀ h₁ h₂ h₃ p hp hx hval
    have hmem : eTgt₂.symm w
        ∈ (abelianProfinitePSylow p ↥(tateProfinite S.X₂ 0)).comap eTgt₂.toAddMonoidHom := by
      rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
      exact hw_mem
    refine ⟨⟨eTgt₂.symm w, hmem⟩, ?_⟩
    apply Subtype.ext
    apply eTgt₃.injective
    calc eTgt₃ ((pSylowComapCtsMap S.g p 0 (le_refl (0 : ℤ)) eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃
            ⟨eTgt₂.symm w, hmem⟩) :
            Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))))
        = tateProfiniteMap S.X₂ S.X₃ S.g 0 (eTgt₂ (eTgt₂.symm w)) :=
          eTgt_tateProfiniteProfiniteGrpMap S.g 0 (le_refl (0 : ℤ)) eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃
            (eTgt₂.symm w)
      _ = tateProfiniteMap S.X₂ S.X₃ S.g 0 w := by rw [AddEquiv.apply_symm_apply]
      _ = eTgt₃ (b : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))) := hw_eq

section LowerRow

variable (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
  [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
  (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃)
  (p : ℕ) (hp : p.Prime)
  -- degree-`0` (profinite) TARGET incarnations of the three corners
  (eTgt₁ : Additive ↥(tateProfiniteProfiniteGrp S.X₁ 0 (le_refl (0 : ℤ)))
      ≃+ ↥(tateProfinite S.X₁ 0))
  (hTgtπ₁ : ∀ (U : OpenNormalSubgroup G)
      (a : ↥(tateProfiniteProfiniteGrp S.X₁ 0 (le_refl (0 : ℤ)))),
      (tateProfiniteπ S.X₁ 0 (le_refl (0 : ℤ)) U) (eTgt₁ (Additive.ofMul a))
        = limit.π
            (tateProfiniteFiniteDiagram S.X₁ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
  (eTgt₂ : Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ)))
      ≃+ ↥(tateProfinite S.X₂ 0))
  (hTgtπ₂ : ∀ (U : OpenNormalSubgroup G)
      (a : ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ)))),
      (tateProfiniteπ S.X₂ 0 (le_refl (0 : ℤ)) U) (eTgt₂ (Additive.ofMul a))
        = limit.π
            (tateProfiniteFiniteDiagram S.X₂ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
  (eTgt₃ : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))
      ≃+ ↥(tateProfinite S.X₃ 0))
  (hTgtπ₃ : ∀ (U : OpenNormalSubgroup G)
      (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
      (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgt₃ (Additive.ofMul a))
        = limit.π
            (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)

include hS hd₁ hd₂ hd₃ hp in
/-- **`exactL₄One`** (`dual:abstract`(ii) Step 3, dual node `D(F,0)(p)`):
`Function.Exact g₃ g₄`, exactness at the `D(F)`-node of the `ℚ/ℤ`-dual seam lower
row at target degree `0` (profinite `p`-Sylow).  Purely functorial (only the
`π`- and `ρ`-duals; no connecting rung, no degree cast, no sign).  The underlying
exactness is the `A`-side `p`-Sylow exactness at `Ĥ⁰(F)(p)`
(`exact_pSylowComapCtsMap_at_F`, read at `n = 0`), passed through the exact
Pontryagin functor `compLeftQModZd_exact`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower row, dual node D(F,0)(p), i = 1 seam)
theorem exactL₄One :
    Function.Exact
      (ladderMapGpiOnePrimaryProf S.g p 0 (le_refl (0 : ℤ)) eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃)
      (ladderMapGrhoOnePrimaryProf S.f p 0 (le_refl (0 : ℤ))
        eTgt₁ hTgtπ₁ eTgt₂ hTgtπ₂) := by
  have := compactSpace_comap_pSylow
    (X := Additive ↥(tateProfiniteProfiniteGrp S.X₁ 0 (le_refl (0 : ℤ)))) p eTgt₁
  have := compactSpace_comap_pSylow
    (X := Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ)))) p eTgt₂
  have := compactSpace_comap_pSylow
    (X := Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))) p eTgt₃
  rw [ladderMapGrhoOnePrimaryProf, ladderMapGpiOnePrimaryProf]
  exact compLeftQModZd_exact
    (comapPSylowAddComm S.X₁ p 0 (le_refl (0 : ℤ)) eTgt₁)
    (comapPSylowAddComm S.X₂ p 0 (le_refl (0 : ℤ)) eTgt₂)
    (comapPSylowAddComm S.X₃ p 0 (le_refl (0 : ℤ)) eTgt₃)
    (pSylowComapCtsMap S.f p 0 (le_refl (0 : ℤ)) eTgt₁ hTgtπ₁ eTgt₂ hTgtπ₂)
    (pSylowComapCtsMap S.g p 0 (le_refl (0 : ℤ)) eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃)
    (exact_pSylowComapCtsMap_at_F S hS hd₁ hd₂ hd₃ p hp 0 (le_refl (0 : ℤ))
      eTgt₁ hTgtπ₁ eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃)

variable (U₀ : OpenNormalSubgroup G)
  (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
  (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))

include hS hd₁ hd₂ hd₃ hp in
/-- **`exactL₃One`** (`dual:abstract`(ii) Step 3, dual node `D(A,0)(p)`):
`Function.Exact g₂ g₃`, exactness at the `D(A)`-node of the `ℚ/ℤ`-dual seam lower
row.  The incoming map is the seam-crossing connecting rung
`g₂ = ladderMapG2One` (`D(R,1)(p) → D(A,0)(p)`, the `ℚ/ℤ`-dual of the `A`-side
seam boundary `δ : Ĥ⁰(A'') → Ĥ¹(A')`, carrying its `(-1)^{|i-1|+1}` (`i = 1`)
connecting-rung sign — exactness is invariant under that unit sign,
`exact_zsmul_left`); the outgoing map is the profinite degree-`0` `π`-dual
`g₃ = ladderMapGpiOnePrimaryProf`.  The underlying exactness is the `A`-side
`p`-part Tate LES at the seam node `Ĥ⁰(A)(p)` (crossing `Ĥ⁰ → Ĥ¹`), over the mixed
profinite/discrete `seamPSylowComapCtsMap`, passed through the exact Pontryagin
functor. -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower row, dual node D(A,0)(p), i = 1 seam)
theorem exactL₃One :
    Function.Exact
      (ladderMapG2One S hS U₀ h₁ h₂ h₃ p hp eTgt₃ hTgtπ₃)
      (ladderMapGpiOnePrimaryProf S.g p 0 (le_refl (0 : ℤ))
        eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃) := by
  -- Compactness of the two profinite `p`-Sylow comap source corners `Ĥ⁰(A)(p)`,
  -- `Ĥ⁰(F)(p)` (the discrete `Ĥ¹(R)(p)` target needs none).
  have := compactSpace_comap_pSylow
    (X := Additive ↥(tateProfiniteProfiniteGrp S.X₂ 0 (le_refl (0 : ℤ)))) p eTgt₂
  have := compactSpace_comap_pSylow
    (X := Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))) p eTgt₃
  -- Unfold the seam connecting rung (sign • dual of the seam δ) and the `π`-dual.
  rw [ladderMapG2One, ladderMapGpiOnePrimaryProf]
  -- Peel the connecting-rung unit sign `(-1)^{|i-1|+1}` (`i = 1`); exactness is
  -- invariant under a `ℤ`-unit rescale on the first map.
  refine exact_zsmul_left ((isUnit_one.neg).pow _) ?_
  -- Dualise the pre-dual seam exactness `exact_seamPSylowComapCtsMap_at_A`
  -- (`π_*` image = seam δ kernel) through the mixed compact/discrete `ℚ/ℤ`-dual
  -- functor `compLeftQModZd_exact_mixed` (order reverses under dualisation).
  exact compLeftQModZd_exact_mixed
    (comapPSylowAddComm S.X₂ p 0 (le_refl (0 : ℤ)) eTgt₂)
    (comapPSylowAddComm S.X₃ p 0 (le_refl (0 : ℤ)) eTgt₃)
    (pSylowComapCtsMap S.g p 0 (le_refl (0 : ℤ)) eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃)
    (seamPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgt₃ hTgtπ₃)
    (exact_seamPSylowComapCtsMap_at_A S hS hd₁ hd₂ hd₃ U₀ h₁ h₂ h₃ p hp
      eTgt₂ hTgtπ₂ eTgt₃ hTgtπ₃)

include hS hp in
omit [TotallyDisconnectedSpace G] in
/-- **Pre-dual seam exactness at `Ĥ¹(R)(p)`** (`dual:abstract`(ii) Step 3, `i = 1`
seam; the underlying exactness of `exactL₂One`).  The seam-crossing `A`-side
`p`-part Tate LES exactness at the seam node `Ĥ¹(R)(p)` (crossing `Ĥ⁰ → Ĥ¹`):
the restricted continuous seam connecting map `φ₁ = seamPSylowComapCtsMap`
(`D(A,0)`-pre-dual carrier `→` discrete `p`-primary `Ĥ¹(R)(p)`) followed by the
discrete degree-`1` `ρ`-dual `φ₂ = primaryComponent`-restriction of
`ρ_* = tateProfiniteMap S.X₁ S.X₂ S.f 1`.

Route (deferred to `dual-5-3-1-1-2-2-2-1`): transport the profinite `p`-primary
seam exactness `tateProfinitePadicLES_exact₁_seam`
(`CFT/ProfiniteCohomology/TateSeamH1System.lean`, at `Ĥ¹(G,A')(p)`, source of the
`f(p)` map) onto the mixed profinite/discrete `p`-Sylow / `primaryComponent`
carriers, reusing `tateProfiniteδSeam_map_mem_primaryComponent` for the seam
`p`-primary membership and `exact_primaryComponentMap` for the discrete degree-`1`
functorial half.  Not yet packaged; the pos analog
`exact_pSylowComapConnectingCtsMap_at_R` (`CFT/Duality/PSylowANegExactRow.lean`)
is all-profinite (`n ≤ -1`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (pre-dual seam exactness at Ĥ¹(R)(p), i = 1 seam)
theorem exact_seamPSylowComapCtsMap_at_R :
    Function.Exact
      ⇑(seamPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgt₃ hTgtπ₃)
      ⇑(⟨primaryComponentMap (tateProfiniteMap S.X₁ S.X₂ S.f 1).hom.toAddMonoidHom p,
          continuous_of_discreteTopology⟩ :
            ↥(AddCommGroup.primaryComponent (TateDisc S.X₁ 1) p)
              →ₜ+ ↥(AddCommGroup.primaryComponent (TateDisc S.X₂ 1) p)) := by
  -- `Fact p.Prime` powers the packaged `hp`-free `p`-primary seam exactness.
  have : Fact p.Prime := ⟨hp⟩
  -- The underlying profinite `p`-primary seam exactness at `Ĥ¹(R)(p)` in the
  -- `⊗ ℤ_p` world (`hp`-free): `range(δPSeam) = ker(f(p))` as a `Function.Exact`
  -- of the two ModuleCat `ℤ_[p]`-linear maps.
  have hfe : Function.Exact
      ⇑(tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p).hom
      ⇑(tateProfinitePadicMap S.X₁ S.X₂ S.f p 1).hom :=
    (LinearMap.exact_iff).mpr
      (ShortComplex.Exact.moduleCat_range_eq_ker
        (tateProfinitePadicSeamColim_exact₁ S hS U₀ h₁ h₂ h₃ p)).symm
  intro b
  -- Unfold the bundled discrete `ρ`-dual `φ₂ b = primaryComponentMap ρ_* p b`.
  change primaryComponentMap (tateProfiniteMap S.X₁ S.X₂ S.f 1).hom.toAddMonoidHom p b = 0
      ↔ b ∈ Set.range ⇑(seamPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgt₃ hTgtπ₃)
  -- SOURCE half: identify `range(φ₁)` with the target bridge image of the padic
  -- seam boundary image (`dual-5-3-1-1-2-2-2-1-2`).
  rw [seamPSylowComapCtsMap_range_eq S hS U₀ h₁ h₂ h₃ p hp eTgt₃ hTgtπ₃]
  -- Every `b` in the discrete torsion `Ĥ¹(R)(p)` is `e₁ z` for a unique padic `z`.
  obtain ⟨z, rfl⟩ : ∃ z, tateProfinitePadicOnePrimary_addEquiv S.X₁ p z = b :=
    ⟨(tateProfinitePadicOnePrimary_addEquiv S.X₁ p).symm b, AddEquiv.apply_symm_apply _ _⟩
  -- TARGET naturality (`dual-5-3-1-1-2-2-2-1-1`): move `primaryComponentMap ρ_*`
  -- through the bridge onto `f(p)` in the `⊗ ℤ_p` world.
  rw [tateProfinitePadicOnePrimary_addEquiv_naturality S.X₁ S.X₂ p S.f z, Set.mem_image]
  constructor
  · -- `e₂ (f(p) z) = 0` ⟹ (`e₂` injective) `f(p) z = 0` ⟹ (exactness) `z ∈ range δPSeam`.
    intro h
    have hz : (tateProfinitePadicMap S.X₁ S.X₂ S.f p 1).hom z = 0 :=
      (tateProfinitePadicOnePrimary_addEquiv S.X₂ p).injective (by rw [h]; exact (map_zero _).symm)
    exact ⟨z, (hfe z).mp hz, rfl⟩
  · -- Conversely `e₁ z' = e₁ z` with `z' ∈ range δPSeam` gives `z' = z ∈ ker f(p)`.
    rintro ⟨z', hz', hz'eq⟩
    obtain rfl : z' = z := (tateProfinitePadicOnePrimary_addEquiv S.X₁ p).injective hz'eq
    rw [(hfe z').mpr hz']
    exact map_zero _

include hS hp in
omit [TotallyDisconnectedSpace G] in
/-- **`exactL₂One`** (`dual:abstract`(ii) Step 3, dual node `D(R,1)(p)`):
`Function.Exact g₁ g₂`, exactness at the `D(R)`-node of the `ℚ/ℤ`-dual seam lower
row.  The incoming map is the discrete degree-`1` `ρ`-dual
`g₁ = ladderMapGrhoOnePrimaryDisc` (`D(F,1)(p) → D(R,1)(p)`); the outgoing map is
the seam-crossing connecting rung `g₂ = ladderMapG2One` (carrying its
`(-1)^{|i-1|+1}` sign, peeled by `exact_zsmul_right`).  The underlying exactness is
the `A`-side `p`-part Tate LES at the seam node `Ĥ¹(R)(p)` (crossing `Ĥ⁰ → Ĥ¹`),
over the mixed profinite/discrete `seamPSylowComapCtsMap`, passed through the exact
Pontryagin functor. -/
-- blueprint.tex dual:abstract (ii) Step 3 (lower row, dual node D(R,1)(p), i = 1 seam)
theorem exactL₂One :
    Function.Exact
      (ladderMapGrhoOnePrimaryDisc S.f 1 p)
      (ladderMapG2One S hS U₀ h₁ h₂ h₃ p hp eTgt₃ hTgtπ₃) := by
  -- Peel the connecting-rung unit sign `(-1)^{|i-1|+1}` (`i = 1`) from
  -- `ladderMapG2One = sign • compLeft(seamPSylowComapCtsMap)` (`exact_zsmul_right`),
  -- then unfold the incoming `ρ`-dual `ladderMapGrhoOnePrimaryDisc = compLeft(ρ_*)`.
  rw [ladderMapG2One, ladderMapGrhoOnePrimaryDisc]
  refine exact_zsmul_right ((isUnit_one.neg).pow _) ?_
  -- Apply the mixed compact/discrete Pontryagin-dual exactness to the pre-dual seam
  -- exactness at `Ĥ¹(R)(p)` (crossing `Ĥ⁰ → Ĥ¹`), over the seam connecting
  -- `φ₁ = seamPSylowComapCtsMap` and the discrete degree-`1` `ρ`-dual `φ₂`.  The
  -- incoming `ρ`-dual `ladderMapGrhoOnePrimaryDisc = compLeft(φ₂)` matches
  -- definitionally.
  exact seamCompLeftQModZd_exact _ _
    (exact_seamPSylowComapCtsMap_at_R S hS p hp eTgt₃ hTgtπ₃ U₀ h₁ h₂ h₃)

end LowerRow

end TateCohomology
