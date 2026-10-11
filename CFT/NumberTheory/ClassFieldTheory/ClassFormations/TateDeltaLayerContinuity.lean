/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateSnakeRepr


/-!
# Continuity of the finite-layer Tate connecting map `tateδ` on the compact layer topologies

Assembly step of the `tateδ` continuity engine
`class-formations-6-5-5-5-3-4-3-1-1` (blueprint `cf:tate-les-lc`(i),
blueprint.tex ~7250–7356; the "snake lemma in the abelian category of compact
abelian groups" step, blueprint.tex ~7436–7438).

For a short exact sequence `S : ShortComplex (Rep k F)` of finite-group
representations (`Fintype F`) with `hS : S.ShortExact`, and compact-Hausdorff
term topologies on the Tate complexes of `S.X₁ / S.X₂ / S.X₃`, we prove that the
underlying function of the finite-group Tate connecting map
`TateCohomology.TateCohomology.δ hS i` is `Continuous` for the transported abstract layer
topologies `scLayerTopology` (`CFT/ClassFormations/WholeLayerCompact.lean`) on the
source `tateCohomology S.X₃ i` and target `tateCohomology S.X₁ (i+1)`.

## The section-free snake descent

A continuous *set* section of the compact surjection `S.g` is **faithfully
impossible** to produce from level-compactness (a compact Hausdorff abelian group
need not be totally disconnected).  We instead follow the blueprint's "snake lemma
in the abelian category of compact abelian groups" (blueprint.tex ~7436–7438)
using the classical fact that a continuous surjection from a **compact** space
onto a **Hausdorff** space is a quotient map
(`IsQuotientMap.of_surjective_continuous`):

1. Build the compact **lift space**
   `P = {(z, x₂) | z ∈ Z³ = ker (M.X₃.sc i).g, (M.g.f i) x₂ = z.val}`,
   a closed subset of the compact `Z³ × (M.X₂).X i`.  The projection
   `π₁ : P → Z³` is continuous and surjective (because `(M.g.f i)` is
   surjective).
2. Define a **continuous** map `Φ : P → tateCohomology S.X₁ (i+1)` by
   `(z, x₂) ↦ [x₁]` where `x₁ = (M.f.f (i+1))⁻¹ (d x₂)` (well defined by
   degreewise exactness + `z` cocycle; unique by injectivity of `M.f.f (i+1)`,
   continuous by the closed-embedding pull-back trick).
3. The map `q : P → tateCohomology S.X₃ i`, `(z, x₂) ↦ [z]`, is a continuous
   surjection from the compact `P` onto the **Hausdorff** source layer, hence a
   **quotient map**.  By the representative snake formula
   `tateδ_scHomologyEquiv_symm_mk` (`CFT/ClassFormations/TateSnakeRepr.lean`),
   `Φ = (TateCohomology.δ hS i) ∘ q`, so `Continuous Φ` descends to
   `Continuous (TateCohomology.δ hS i)`.

The engine is stated generically in the term topologies + their compactness /
Hausdorff / continuity / surjectivity / injectivity data (the outputs of the
term-level continuity deliverables `-2-2`, `-2-3`, `-3-1` and the separation
deliverable `-3-2`), so it applies verbatim to both the `wholeTermTopology`
`fixedRep` layers and the universal-norm `surjColumn` layers.

## Main statement

`scLayer_continuous_tateδ` — `Continuous (TateCohomology.δ hS i).hom` for the source/target
`scLayerTopology` compact layer topologies.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

namespace ClassFieldTheory

open TateCohomology

universe u

/-- `Fintype` from `Finite`, local to this module: Mathlib's `tateComplexFunctor` needs an
enumeration of the finite group the statement carries as `[Finite F]` (replaces `port-source`'s
file-level `attribute [local instance] Fintype.ofFinite`, which the port standard forbids). -/
noncomputable local instance instFintypeOfFiniteTateDeltaLayerContinuity (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {k : Type u} [CommRing k]

/-- Snake step, algebraic half 1: for a short exact sequence of cochain complexes of modules,
if `g x₂` is a cocycle then `d x₂` lies in the image of `f` (exactness in degree `i + 1`).
Extracted from `scLayer_continuous_tateδ` (rule-7 extraction; topology-free). -/
private lemma snake_d_mem_range_f {M : ShortComplex (CochainComplex (ModuleCat k) ℤ)}
    (hM : M.ShortExact) (i : ℤ) (x₂ : M.X₂.X i)
    (hz : (M.X₃.d i (i + 1)).hom ((M.g.f i).hom x₂) = 0) :
    (M.X₂.d i (i + 1)).hom x₂ ∈ Set.range ⇑(M.f.f (i + 1)).hom := by
  have hdeg :
      (M.map (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) (i + 1))).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact M).mp hM (i + 1)
  have hexact : Function.Exact ⇑(M.f.f (i + 1)).hom ⇑(M.g.f (i + 1)).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hdeg.exact
  refine (hexact _).mp ?_
  have hcomm := congrArg (fun φ : M.X₂.X i ⟶ M.X₃.X (i + 1) => φ.hom x₂) (M.g.comm i (i + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
  rw [← hcomm, hz]

/-- Snake step, algebraic half 2: for a short exact sequence of cochain complexes of modules,
a lift `x₁` of `d x₂` along `f` is a cocycle (injectivity of `f` in degree `i + 2`).
Extracted from `scLayer_continuous_tateδ` (rule-7 extraction; topology-free). -/
private lemma snake_lift_d_eq_zero {M : ShortComplex (CochainComplex (ModuleCat k) ℤ)}
    (hM : M.ShortExact) (i : ℤ) (x₂ : M.X₂.X i) (x₁ : M.X₁.X (i + 1))
    (hx₁ : (M.f.f (i + 1)).hom x₁ = (M.X₂.d i (i + 1)).hom x₂) :
    (M.X₁.d (i + 1) (i + 2)).hom x₁ = 0 := by
  have hdeg :
      (M.map (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) (i + 2))).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact M).mp hM (i + 2)
  have hf_inj : Function.Injective ⇑(M.f.f (i + 2)).hom := hdeg.moduleCat_injective_f
  apply hf_inj
  rw [map_zero]
  have hcomm := congrArg (fun φ : M.X₁.X (i + 1) ⟶ M.X₂.X (i + 2) => φ.hom x₁)
    (M.f.comm (i + 1) (i + 2))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
  rw [← hcomm, hx₁]
  have hdd := congrArg (fun φ : M.X₂.X i ⟶ M.X₂.X (i + 2) => φ.hom x₂)
    (M.X₂.d_comp_d i (i + 1) (i + 2))
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using hdd

/-- **Continuity of the finite-layer Tate connecting map `tateδ`** for the compact
layer topologies (blueprint.tex `cf:tate-les-lc`(i), blueprint.tex ~7250–7356;
snake step ~7436–7438).

For a short exact sequence `S : ShortComplex (Rep k F)` over a finite group `F`
(`hS : S.ShortExact`), given compact-Hausdorff term topologies on the relevant
Tate terms and the term-level continuity/surjectivity/injectivity data of the
maps, the underlying function of `TateCohomology.δ hS i` is continuous for the transported
abstract layer topologies `scLayerTopology`.

The hypotheses are exactly the outputs of the term-level continuity deliverables:
* `hsrcT2` — the source layer is Hausdorff (`scLayerTopology_t2Space`, `-3-2`);
* `hX3T2` — the source degree-`i` term is Hausdorff (so the lift space is closed);
* `hZ3compact`, `hX2compact`, `hX1compact` — compactness of the cocycles `Z³`,
  the middle degree-`i` term, and the target degree-`(i+1)` term;
* `hX2'T2` — the middle degree-`(i+1)` term is Hausdorff (for the pull-back
  closed-embedding);
* `hg_cont`, `hg_surj` — continuity + surjectivity of the middle→right term map
  `M.g.f i` (`-3-1`);
* `hd_cont` — continuity of the Tate coboundary `d` on the middle term (`-2-2`);
* `hf_cont`, `hf_inj` — continuity + injectivity of the left→middle term map
  `M.f.f (i+1)` (`-2-3`). -/
-- blueprint.tex cf:tate-les-lc (i) — Continuous (TateCohomology.δ hS i) via the section-free
-- snake descent through the compact lift space.
-- Length (rule 7, ~140 lines). Necessary? Mostly: the statement is generic in the raw term
-- topologies, so every topology must be installed by hand (`let`/`have` block, ~30 lines) and
-- each continuity step is spelled `@Continuous _ _ t t'`. Extraction: the two algebraic snake
-- steps (`d x₂ ∈ range f`, the lift is a cocycle) are now `snake_d_mem_range_f` /
-- `snake_lift_d_eq_zero` above; what remains is one argument — compact lift space `P`, quotient
-- map `q : P → source layer`, continuous representative `Φ`, `Φ = δ ∘ q` — whose pieces share
-- the local topologies, so splitting further would re-thread ~15 topology arguments per lemma.
-- Strategy: the section-free descent is the blueprint's; not circular (`tateδ_scHomologyEquiv_
-- symm_mk` is the algebraic snake formula, proved independently in `TateSnakeRepr.lean`).
theorem scLayer_continuous_tateδ
    {F : Type u} [Group F] [Finite F]
    {S : ShortComplex (Rep k F)} (hS : S.ShortExact) (i : ℤ)
    (tX₃ : TopologicalSpace (((tateComplexFunctor k F).obj S.X₃).X i))
    (tX₂i : TopologicalSpace (((tateComplexFunctor k F).obj S.X₂).X i))
    (tX₂i1 : TopologicalSpace (((tateComplexFunctor k F).obj S.X₂).X (i + 1)))
    (tX₁ : TopologicalSpace (((tateComplexFunctor k F).obj S.X₁).X (i + 1)))
    (hsrcT2 : @T2Space _
      (scLayerTopology (((tateComplexFunctor k F).obj S.X₃).sc i) tX₃))
    (hX3T2 : @T2Space _ tX₃)
    (hZ3compact : @CompactSpace _
      (scCyclesTopology (((tateComplexFunctor k F).obj S.X₃).sc i) tX₃))
    (hX2compact : @CompactSpace _ tX₂i)
    (hX2'T2 : @T2Space _ tX₂i1)
    (hX1compact : @CompactSpace _ tX₁)
    (hg_cont : @Continuous _ _ tX₂i tX₃
      ⇑((S.map (tateComplexFunctor k F)).g.f i).hom)
    (hg_surj : Function.Surjective ⇑((S.map (tateComplexFunctor k F)).g.f i).hom)
    (hd_cont : @Continuous _ _ tX₂i tX₂i1
      ⇑(((tateComplexFunctor k F).obj S.X₂).d i (i + 1)).hom)
    (hf_cont : @Continuous _ _ tX₁ tX₂i1
      ⇑((S.map (tateComplexFunctor k F)).f.f (i + 1)).hom)
    (hf_inj : Function.Injective ⇑((S.map (tateComplexFunctor k F)).f.f (i + 1)).hom) :
    @Continuous _ _
      (scLayerTopology (((tateComplexFunctor k F).obj S.X₃).sc i) tX₃)
      (scLayerTopology (((tateComplexFunctor k F).obj S.X₁).sc (i + 1)) tX₁)
      ⇑(TateCohomology.δ hS i).hom := by
  classical
  set M : ShortComplex (CochainComplex (ModuleCat k) ℤ) :=
    S.map (tateComplexFunctor k F) with hM
  have hS' : M.ShortExact := TateCohomology.map_tateComplexFunctor_shortExact hS
  -- Install the term topologies as instances so subtype/product topologies fire.
  let i3 : TopologicalSpace (M.X₃.X i) := tX₃
  let i2 : TopologicalSpace (M.X₂.X i) := tX₂i
  let i2' : TopologicalSpace (M.X₂.X (i + 1)) := tX₂i1
  let i1 : TopologicalSpace (M.X₁.X (i + 1)) := tX₁
  have : @T2Space _ i3 := hX3T2
  have : @T2Space _ i2' := hX2'T2
  have : @CompactSpace _ i2 := hX2compact
  have : @CompactSpace _ i1 := hX1compact
  -- Index computation for `ComplexShape.up ℤ`.
  have hnext_i : (ComplexShape.up ℤ).next i = i + 1 :=
    (ComplexShape.up ℤ).next_eq' (rfl : (ComplexShape.up ℤ).Rel i (i + 1))
  have hnext_i1 : (ComplexShape.up ℤ).next (i + 1) = i + 2 :=
    (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (i + 1) (i + 2) (by ring))
  -- Short complexes and cocycles.
  set Sc3 : ShortComplex (ModuleCat k) := M.X₃.sc i with hSc3
  set Sc1 : ShortComplex (ModuleCat k) := M.X₁.sc (i + 1) with hSc1
  let tZ3 : TopologicalSpace ↥(scCycles Sc3) := scCyclesTopology Sc3 tX₃
  have : @CompactSpace _ tZ3 := hZ3compact
  -- The layer topologies (source Hausdorff by `hsrcT2`).
  let tQ3 : TopologicalSpace ↑Sc3.moduleCatLeftHomologyData.H := scQuotTopology Sc3 tX₃
  let tQ1 : TopologicalSpace ↑Sc1.moduleCatLeftHomologyData.H := scQuotTopology Sc1 tX₁
  let iSc3X₂ : TopologicalSpace (↑Sc3.X₂) := i3
  have : @T2Space _ iSc3X₂ := hX3T2
  let tLsrc : TopologicalSpace Sc3.homology := scLayerTopology Sc3 tX₃
  let tLtgt : TopologicalSpace Sc1.homology := scLayerTopology Sc1 tX₁
  let : TopologicalSpace (tateCohomology S.X₃ i) := tLsrc
  let : TopologicalSpace (tateCohomology S.X₁ (i + 1)) := tLtgt
  have : @T2Space _ tLsrc := hsrcT2
  -- Degreewise short exactness inputs.
  -- === The lift space `P` ==================================================
  -- `P = {(z, x₂) | (M.g.f i) x₂ = z.val}` inside `Z³ × (M.X₂.X i)`; `p.1.1 = z`,
  -- `p.1.2 = x₂`.
  set P : Set (↥(scCycles Sc3) × M.X₂.X i) :=
    {p | (M.g.f i).hom p.2 = (p.1 : ↑Sc3.X₂)} with hP
  have hPclosed : IsClosed P := by
    have hc1 : Continuous (fun p : ↥(scCycles Sc3) × M.X₂.X i => (M.g.f i).hom p.2) :=
      hg_cont.comp continuous_snd
    have hc2 : Continuous (fun p : ↥(scCycles Sc3) × M.X₂.X i => (p.1 : ↑Sc3.X₂)) :=
      (continuous_induced_dom (α := ↥(scCycles Sc3))).comp continuous_fst
    exact isClosed_eq hc1 hc2
  have hPcompact : CompactSpace ↥P :=
    isCompact_iff_compactSpace.mp hPclosed.isCompact
  -- === `q : P → source layer`, continuous surjection ========================
  set e : ↥(scCycles Sc3) → Sc3.homology :=
    fun z => (scHomologyEquiv Sc3).symm (Submodule.Quotient.mk z) with he_def
  set q : ↥P → Sc3.homology := fun p => e p.1.1 with hq_def
  have hmk3 : @Continuous _ _ tZ3 (scQuotTopology Sc3 tX₃) ⇑(scBoundaries Sc3).mkQ :=
    (scBoundaries Sc3).continuous_mkQ
  have he3 : @Continuous _ _ (scQuotTopology Sc3 tX₃) tLsrc ⇑(scHomologyEquiv Sc3).symm :=
    (Equiv.toHomeomorphOfIsInducing (scHomologyEquiv Sc3).toEquiv ⟨rfl⟩).symm.continuous
  have he_cont : @Continuous _ _ tZ3 tLsrc e := he3.comp hmk3
  have hπ1_cont : @Continuous _ _ _ tZ3 (fun p : ↥P => p.1.1) :=
    (continuous_fst.comp continuous_induced_dom)
  have hq_cont : @Continuous _ _ _ tLsrc q := he_cont.comp hπ1_cont
  have hq_surj : Function.Surjective q := by
    intro y
    obtain ⟨w, rfl⟩ := (scHomologyEquiv Sc3).symm.surjective y
    obtain ⟨z, rfl⟩ := (scBoundaries Sc3).mkQ_surjective w
    obtain ⟨x₂, hx₂⟩ := hg_surj (z : ↑Sc3.X₂)
    refine ⟨⟨(z, x₂), ?_⟩, ?_⟩
    · change (M.g.f i).hom x₂ = (z : ↑Sc3.X₂); exact hx₂
    · simp only [hq_def, he_def, Submodule.mkQ_apply]
  have hq_quot : @IsQuotientMap _ _ _ tLsrc q :=
    @IsQuotientMap.of_surjective_continuous _ _ _ tLsrc hPcompact _ q hq_surj hq_cont
  -- === The continuous representative map `Φ : P → target layer` =============
  set f1 : (M.X₁.X (i + 1)) →ₗ[k] (M.X₂.X (i + 1)) := (M.f.f (i + 1)).hom with hf1_def
  have hRT2 :
      @T2Space _ (@instTopologicalSpaceSubtype _ (fun y => y ∈ Set.range ⇑f1) i2') :=
    inferInstance
  have hf1_into : @Continuous _ _ i1
      (@instTopologicalSpaceSubtype _ (fun y => y ∈ Set.range ⇑f1) i2')
      (Equiv.ofInjective ⇑f1 hf_inj) :=
    Continuous.subtype_mk hf_cont (fun x => Set.mem_range_self x)
  set homeoF : @Homeomorph _ _ i1
      (@instTopologicalSpaceSubtype _ (fun y => y ∈ Set.range ⇑f1) i2') :=
    hf1_into.homeoOfEquivCompactToT2 with hhomeoF
  -- For `p : P`, `d x₂` lies in `range f1`.
  have hmem : ∀ p : ↥P, (M.X₂.d i (i + 1)).hom p.1.2 ∈ Set.range ⇑f1 := by
    intro p
    have hgx₂ := p.2
    rw [Set.mem_ofPred_eq] at hgx₂
    refine snake_d_mem_range_f hS' i p.1.2 ?_
    rw [hgx₂]
    have hzcyc : Sc3.g.hom ((p.1.1 : ↥(scCycles Sc3)) : ↑Sc3.X₂) = 0 :=
      LinearMap.mem_ker.mp p.1.1.2
    -- `Sc3.g = M.X₃.d i (next i)`, and `next i = i+1`.
    rw [← hnext_i]; exact hzcyc
  set x₁ : ↥P → M.X₁.X (i + 1) :=
    fun p => homeoF.symm ⟨(M.X₂.d i (i + 1)).hom p.1.2, hmem p⟩ with hx₁_def
  have hx₁_spec : ∀ p : ↥P, f1 (x₁ p) = (M.X₂.d i (i + 1)).hom p.1.2 := by
    intro p
    have happ := homeoF.apply_symm_apply
      (⟨(M.X₂.d i (i + 1)).hom p.1.2, hmem p⟩ : ↥(Set.range ⇑f1))
    have hval : (homeoF (x₁ p) : M.X₂.X (i + 1)) = f1 (x₁ p) := rfl
    rw [hx₁_def, ← hval, happ]
  -- `x₁ p` is a cocycle of `M.X₁` in degree `i+1`.
  have hx₁cyc : ∀ p : ↥P, x₁ p ∈ LinearMap.ker Sc1.g.hom := by
    intro p
    change x₁ p ∈ LinearMap.ker (M.X₁.d (i + 1) ((ComplexShape.up ℤ).next (i + 1))).hom
    rw [hnext_i1, LinearMap.mem_ker]
    exact snake_lift_d_eq_zero hS' i p.1.2 (x₁ p) (hx₁_spec p)
  set Φ : ↥P → Sc1.homology :=
    fun p => (scHomologyEquiv Sc1).symm
      (Submodule.Quotient.mk (⟨x₁ p, hx₁cyc p⟩ : ↥(scCycles Sc1))) with hΦ_def
  -- Continuity of `Φ`.
  have hx₁_cont : @Continuous _ _ _ i1 x₁ := by
    rw [hx₁_def]
    refine homeoF.symm.continuous.comp ?_
    refine Continuous.subtype_mk ?_ _
    exact hd_cont.comp (continuous_snd.comp continuous_induced_dom)
  let tZ1 : TopologicalSpace ↥(scCycles Sc1) := scCyclesTopology Sc1 tX₁
  have hx₁Z_cont : @Continuous _ _ _ tZ1
      (fun p : ↥P => (⟨x₁ p, hx₁cyc p⟩ : ↥(scCycles Sc1))) :=
    Continuous.subtype_mk hx₁_cont _
  have hmk1 : @Continuous _ _ tZ1 (scQuotTopology Sc1 tX₁) ⇑(scBoundaries Sc1).mkQ :=
    (scBoundaries Sc1).continuous_mkQ
  have he1 : @Continuous _ _ (scQuotTopology Sc1 tX₁) tLtgt ⇑(scHomologyEquiv Sc1).symm :=
    (Equiv.toHomeomorphOfIsInducing (scHomologyEquiv Sc1).toEquiv ⟨rfl⟩).symm.continuous
  have hΦ_cont : @Continuous _ _ _ tLtgt Φ := by
    have hcomp : @Continuous _ _ _ tLtgt
        (fun p : ↥P => (scHomologyEquiv Sc1).symm
          ((scBoundaries Sc1).mkQ ((⟨x₁ p, hx₁cyc p⟩ : ↥(scCycles Sc1))))) :=
      (he1.comp hmk1).comp hx₁Z_cont
    exact hcomp.congr (fun p => by rw [hΦ_def]; rfl)
  -- === `Φ = tateδ ∘ q` by the representative snake formula ===================
  have hΦq : ∀ p : ↥P, Φ p = (TateCohomology.δ hS i).hom (q p) := by
    intro p
    have hx₂ := p.2
    rw [Set.mem_ofPred_eq] at hx₂
    have hrepr := tateδ_scHomologyEquiv_symm_mk hS i p.1.1 p.1.2 hx₂
      (x₁ p) (hx₁_spec p) (hx₁cyc p)
    rw [hΦ_def, hq_def, he_def]
    exact hrepr.symm
  -- === Descend through the quotient map =====================================
  refine (hq_quot.continuous_iff (g := ⇑(TateCohomology.δ hS i).hom)).mpr ?_
  exact hΦ_cont.congr (fun p => hΦq p)

end ClassFieldTheory
