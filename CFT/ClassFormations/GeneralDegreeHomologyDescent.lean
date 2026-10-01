/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.GeneralDegreeHomologyThread
import CFT.ClassFormations.GeneralDegreeNormImageFactor
import CFT.ClassFormations.LayerUniversalNorms
import CFT.ClassFormations.NormImageHomologyFibreSystem
import CFT.ClassFormations.CoeffFiltrationHomologyCompact
import CFT.ClassFormations.NormImageCyclesLimit
import CFT.ClassFormations.NormImageChainCycleCompact

/-!
# General-degree (`n ≥ 1`) homology-coefficient descent

This module states the **homology-coefficient descent / Mittag-Leffler lemma**
that is the genuine non-formal core blocking
`iInf_layerNormTransitionHomology_range_le_universalNorms`
(`CFT/ClassFormations/GeneralDegreeUniversalNormCarrier.lean`).

Mathematical content (`\label{cf:flexibility}` homology-carrier norm-image core,
`i ≤ -2`; `\label{cf:universal-norms-lc}`).

For the DECREASING `OpenNormalSubgroup`-indexed coefficient filtration
`V ↦ N_{U/V} A^V ⊆ A^U` (the image of the norm morphism `N_{U/V} : A^V → A^U`,
with `⋂_{V ≤ U} N_{U/V} A^V = layerUniversalNorms A U`, cf.
`mem_layerUniversalNorms`), a class `x ∈ Hₙ(G/U, A^U)` carried by a coherent
thread `(y_V)` of homology norm-preimages (as produced by
`exists_layerNormTransitionHomology_thread`) descends to a single class in
`Hₙ(G/U, layerUniversalNormsRep A U)`: it is in the range of the group-homology
functoriality `groupHomology.map (𝟙 (G ⧸ U)) (layerUniversalNormsSubtype A U) n`.

This is the swap `⋂_V range (Hₙ.map incl_V) ≤ range (Hₙ.map incl_{⋂_V})` that is
NOT formal (the intersection of images of homology-functoriality maps is not the
image of the functoriality of the intersected coefficient submodule). It needs a
Mittag-Leffler / exact-inverse-limit input: that `Hₙ(G/U, ·)` behaves exactly on
the decreasing coefficient filtration `V ↦ N_{U/V} A^V` with limit
`layerUniversalNorms A U`, so a coherent thread of `Hₙ(G/U, N_{U/V} A^V)` classes
lifts to a `Hₙ(G/U, layerUniversalNormsRep A U)` class. This is where
compactness / König re-enters at the COEFFICIENT level (the analogue of the
reindexing at the end of `universalNorms_limit_surjective`, but on the homology
carrier).

## Status

This file *states* the descent lemma faithfully (`Type u`-valued: it needs no
topology on the carrier, so it compiles now).  The proof is deferred and split
into two content-independent children:

* `class-formations-5-2-1-1-1-2-2-1-1-2-1-1` — the per-`V` factorisation lemma
  `range (layerNormTransitionHomology hVU n).hom ⊆ range (Hₙ.map incl_{N_{U/V}A^V})`
  (genuine, small — from `deflationHomology = coinflationHomology ≫
  Hₙ.map (coeffNorm)` with `coeffNorm` image the norm submodule);
* `class-formations-5-2-1-1-1-2-2-1-1-2-1-2` — the descent / Mittag-Leffler
  lemma proper: discharge the `sorry` here, consuming the thread coherence and
  the factorisation to descend the coherent thread to the
  `layerUniversalNormsRep` carrier.  depends_on the factorisation child.

Consumed by `class-formations-5-2-1-1-1-2-2-1-1-2` to discharge
`iInf_layerNormTransitionHomology_range_le_universalNorms` (glue: `intro x hx`;
obtain the thread via `exists_layerNormTransitionHomology_thread`; apply this
descent lemma).

## Reuse

`exists_layerNormTransitionHomology_thread`, `layerNormTransitionHomology`,
`layerUniversalNormsRep`, `layerUniversalNormsSubtype`, `mem_layerUniversalNorms`,
`layerUniversalNorms`, `groupHomology.map`, `deflationHomology`,
`coinflationHomology`, `coeffNorm`, and the degree-`(-1)` reindexing pattern in
`UNSurjective.lean` / `universalNorms_limit_surjective`.
-/

open CategoryTheory CategoryTheory.Limits Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/- **Coefficient-level Mittag-Leffler swap** (`\label{cf:flexibility}`
homology-carrier norm-image core, `i ≤ -2`; `\label{cf:universal-norms-lc}`).

Given a class `x ∈ Hₙ(G/U, A^U)` that lies in the range of `Hₙ.map incl_V` for
*every* `V ≤ U` — where `incl_V : N_{U/V} A^V ↪ A^U` is `layerNormImageSubtype hVU`
and the coefficient submodules `V ↦ N_{U/V} A^V` form the DECREASING filtration
with `⋂_{V ≤ U} N_{U/V} A^V = layerUniversalNorms A U` (`mem_layerUniversalNorms`)
— `x` descends to the intersection carrier: it is in the range of
`Hₙ.map (layerUniversalNormsSubtype A U)`.

This is the genuine non-formal swap
`⋂_V range (Hₙ.map incl_V) ≤ range (Hₙ.map incl_{⋂_V})`, requiring the
Mittag-Leffler / exact-inverse-limit input on the coefficient filtration
(compactness / König at the coefficient level, analogue of the reindexing at the
end of `universalNorms_limit_surjective`).

Proof deferred to `class-formations-5-2-1-1-1-2-2-1-1-2-1-2-1`.

**Level-compactness.** This swap is genuine Mittag-Leffler / König content: it is
false for a general (non-compact) decreasing coefficient filtration, and the
fibre inverse system built to prove it (compact-Hausdorff preimages of `x` in the
homology carriers) exists only because the carrier topology of
`CoeffFiltrationHomologyCompact.lean` requires `hlc : IsLevelCompact A`. The
original statement omitted this hypothesis, which the blueprint's flexibility
lemma (`cf:flexibility`, level-compact discrete modules) and the sibling
`iInf_layerNormTransitionHomology_range_le_universalNorms` /
`universalNorms_limit_surjective` all carry; adding it restores faithfulness
(the statement is not provable without a coefficient-module compactness input). -/
-- blueprint.tex cf:flexibility (homology-carrier norm-image core, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc

/-- **Fibre-limit lift over the class `x`** (`\label{cf:flexibility}`, König
compact-fibre step, `i ≤ -2`).  Under level-compactness, the fibre inverse
system over the cofiltered index `{V ≤ U}` — fibre over `V` the compact-Hausdorff
preimage of `x` under `Hₙ.map incl_V` (nonempty by `hx V`), transition the
intra-filtration coefficient inclusions — has, by
`nonempty_sections_of_compact_t2_cofiltered_system` on the coefficient-level
homology carrier topology, a coherent section.  Reindexed, the section is an
element `ℓ` of the categorical limit `lim_V Hₙ(G/U, N_{U/V} A^V)` each of whose
legs `π_V ℓ` maps to `x` under `Hₙ.map incl_V`.

Proof deferred to `class-formations-5-2-1-1-1-2-2-1-1-2-1-2-1-2-1`. -/
-- blueprint.tex cf:flexibility (König compact-fibre section over x, i ≤ -2)
theorem exists_limit_lift_over_class (hlc : IsLevelCompact A)
    [TotallyDisconnectedSpace G] (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (x : groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)
    (hx : ∀ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        x ∈ LinearMap.range
          ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (layerNormImageSubtype (A := A) hVU) n :
              groupHomology (layerNormImageRep (A := A) hVU) n ⟶
              groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)).hom) :
    ∃ ℓ : (Limits.limit (normImageHomologyDiagram (A := A) U n) : ModuleCat.{u} k),
      ∀ V : normImageHomIndex U,
        (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerNormImageSubtype (A := A) V.2) n).hom
          ((Limits.limit.π (normImageHomologyDiagram (A := A) U n) V).hom ℓ) = x := by
  let F := normImageHomologyDiagram (A := A) U n
  -- The fibre inverse system over `x`: over `V ≤ U`, the preimage of `{x}` under
  -- `Hₙ.map incl_V` inside the coefficient-level homology carrier
  -- `Hₙ(G/U, N_{U/V} A^V)`.
  -- The fibre-defining set inside each homology carrier.
  let fib : ∀ V : normImageHomIndex U,
      Set (groupHomology (layerNormImageRep (A := A) V.2) n) := fun V =>
    {z | (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
      (layerNormImageSubtype (A := A) V.2) n).hom z = x}
  let Gfib : normImageHomIndex U ⥤ Type u :=
    { obj := fun V => ↥(fib V)
      map := fun {V W} f => TypeCat.ofHom (fun (y : ↥(fib V)) =>
        (⟨(F.map f).hom y.1, by
          -- `map towerIncl ≫ map incl_W = map incl_V`, so the fibre is preserved.
          have hcompRep :
              layerNormImageTowerIncl (A := A) (leOfHom f) W.2
                  ≫ layerNormImageSubtype (A := A) W.2
                = layerNormImageSubtype (A := A) V.2 :=
            Rep.hom_ext (by ext z; rfl)
          have hFmap : F.map f
              = groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
                  (layerNormImageTowerIncl (A := A) (leOfHom f) W.2) n :=
            normImageHomologyDiagram_map (A := A) U n f
          have hmap := groupHomology.map_id_comp
            (layerNormImageTowerIncl (A := A) (leOfHom f) W.2)
            (layerNormImageSubtype (A := A) W.2) n
          rw [hcompRep] at hmap
          -- `hmap : map incl_V n = map towerIncl n ≫ map incl_W n`
          have hap := congrArg (fun m => m.hom y.1) hmap
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hap
          -- `hap : (map incl_V).hom y.1 = (map incl_W).hom ((map towerIncl).hom y.1)`
          change (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (layerNormImageSubtype (A := A) W.2) n).hom ((F.map f).hom y.1) = x
          rw [hFmap]
          exact hap.symm.trans y.2⟩ : ↥(fib W)))
      map_id := fun V => by
        ext y
        change (F.map (𝟙 V)).hom y.1 = y.1
        rw [F.map_id]; rfl
      map_comp := fun {V W X} f g => by
        ext y
        change (F.map (f ≫ g)).hom y.1 = (F.map g).hom ((F.map f).hom y.1)
        rw [F.map_comp]; rfl }
  -- The coefficient-level compact-Hausdorff carrier topology on each fibre object.
  let topG : ∀ V : normImageHomIndex U, TopologicalSpace (Gfib.obj V) := fun V =>
    letI : TopologicalSpace (groupHomology (layerNormImageRep (A := A) V.2) n) :=
      layerNormImageHomologyCarrierTopology hlc V.2 n
    (inferInstance : TopologicalSpace ↥(fib V))
  -- Each fibre is closed: preimage of `{x}` under the continuous inclusion map
  -- into the Hausdorff base carrier `Hₙ(G/U, A^U)`.
  have hclosed : ∀ V : normImageHomIndex U,
      @IsClosed _ (layerNormImageHomologyCarrierTopology hlc V.2 n) (fib V) := by
    intro V
    have hsingleton : @IsClosed _ (homologyCarrierTopology hlc U n) {x} := by
      have : @T2Space _ (homologyCarrierTopology hlc U n) :=
        homologyCarrierTopology_t2Space hlc U n
      let : TopologicalSpace (groupHomology (Rep.quotientToInvariants A U.toSubgroup) n) :=
        homologyCarrierTopology hlc U n
      exact isClosed_singleton
    have hpre : fib V
        = (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerNormImageSubtype (A := A) V.2) n).hom ⁻¹' {x} :=
      Set.ext fun z => Iff.rfl
    rw [hpre]
    exact @IsClosed.preimage _ _ (layerNormImageHomologyCarrierTopology hlc V.2 n)
      (homologyCarrierTopology hlc U n) _
      (layerNormImageSubtype_homology_continuous hlc V.2 n) {x} hsingleton
  -- Each fibre is a compact space (closed in the compact carrier).
  have compactG : ∀ V, @CompactSpace _ (topG V) := by
    intro V
    let : TopologicalSpace (groupHomology (layerNormImageRep (A := A) V.2) n) :=
      layerNormImageHomologyCarrierTopology hlc V.2 n
    have : @CompactSpace _ (layerNormImageHomologyCarrierTopology hlc V.2 n) :=
      layerNormImageHomologyCarrierTopology_compactSpace hlc V.2 n
    have hc := (hclosed V).isCompact
    rw [isCompact_iff_compactSpace] at hc
    exact hc
  -- Each fibre is Hausdorff (subspace of the Hausdorff carrier).
  have t2G : ∀ V, @T2Space _ (topG V) := by
    intro V
    let : TopologicalSpace (groupHomology (layerNormImageRep (A := A) V.2) n) :=
      layerNormImageHomologyCarrierTopology hlc V.2 n
    have : @T2Space _ (layerNormImageHomologyCarrierTopology hlc V.2 n) :=
      layerNormImageHomologyCarrierTopology_t2Space hlc V.2 n
    exact Topology.IsEmbedding.subtypeVal.t2Space
  -- Each fibre is nonempty by `hx V`.
  have neG : ∀ V, Nonempty (Gfib.obj V) := by
    intro V
    obtain ⟨z, hz⟩ := hx V.1 V.2
    exact ⟨⟨z, hz⟩⟩
  -- The transition maps preserve the fibre and are continuous.
  have contG : ∀ {V W : normImageHomIndex U} (f : V ⟶ W),
      @Continuous _ _ (topG V) (topG W) (Gfib.map f) := by
    intro V W f
    let := layerNormImageHomologyCarrierTopology hlc V.2 n
    let := layerNormImageHomologyCarrierTopology hlc W.2 n
    exact Continuous.subtype_mk
      ((layerNormImageTowerIncl_homology_continuous hlc (leOfHom f) W.2 n).comp
        continuous_subtype_val) _
  -- Topological König: the compact cofiltered fibre system has a coherent section.
  obtain ⟨σ, hσ⟩ :=
    nonempty_sections_of_compact_t2_cofiltered_system Gfib topG compactG t2G neG contG
  -- Package the section as an element of the categorical `ModuleCat` limit.
  let e₁ := Limits.Types.isLimitEquivSections
    (isLimitOfPreserves (forget (ModuleCat.{u} k)) (Limits.limit.isLimit F))
  have hsec : (fun V => (σ V).1) ∈ (F ⋙ forget (ModuleCat.{u} k)).sections := by
    intro V W f
    exact congrArg Subtype.val (hσ f)
  set ℓ := e₁.symm ⟨fun V => (σ V).1, hsec⟩ with hℓ
  refine ⟨ℓ, ?_⟩
  intro V
  have hπ : (Limits.limit.π (normImageHomologyDiagram (A := A) U n) V).hom ℓ = (σ V).1 :=
    Limits.Types.isLimitEquivSections_symm_apply
      (isLimitOfPreserves (forget (ModuleCat.{u} k)) (Limits.limit.isLimit F))
      ⟨fun V => (σ V).1, hsec⟩ V
  rw [hπ]
  exact (σ V).2

/- **Surjectivity of the limit-comparison map** (`cf:universal-norms-lc`,
`R¹lim = 0` / Mittag-Leffler surjective half, `i ≤ -2`): the assembly below
reduces it to the compact cofiltered-limit right-exactness of the
cycle-to-homology transformation. -/

/-- **The cycle-to-homology natural transformation of the norm-image tower.**
The leg at `V ≤ U` is the canonical epimorphism `groupHomology.π :
Zₙ(G/U, N_{U/V} A^V) ↠ Hₙ(G/U, N_{U/V} A^V)` from `n`-cycles onto `n`-th group
homology.  Naturality against the tower transition maps is
`HomologicalComplex.homologyπ_naturality` for the chain map `chainsMap (id)
(layerNormImageTowerIncl …)` (`groupHomology.π`/`cyclesMap`/`map` unfold to
`homologyπ`/`cyclesMap`/`homologyMap` of that chain map — avoiding the `res id`
whnf blow-up). -/
-- blueprint.tex cf:universal-norms-lc (cycles ↠ homology, natural in the tower)
@[implicit_reducible]
noncomputable def normImageCyclesToHomology (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    cyclesDiagram (A := A) U n ⟶ normImageHomologyDiagram (A := A) U n where
  app V := groupHomology.π (layerNormImageRep (A := A) V.2) n
  naturality V W f := by
    rw [cyclesDiagram_map, normImageHomologyDiagram_map]
    exact (HomologicalComplex.homologyπ_naturality _ n).symm

/-- **The chains-to-cycles (boundary corestriction) natural transformation of the
norm-image tower.** The leg at `V ≤ U` is `toCycles : Cₙ₊₁(N_{U/V} A^V) ⟶
Zₙ(N_{U/V} A^V)`, the degree-`(n+1)` inhomogeneous chain differential corestricted
to the `n`-cycles (`HomologicalComplex.toCycles (n+1) n`).  This is the `α` fed to
`limMap_surjective_of_compact`: it forms, with `normImageCyclesToHomology`, the
short complex `Cₙ₊₁ → Zₙ → Hₙ` whose middle homology `Zₙ/Bₙ = Hₙ` is exact.
Naturality against the tower transitions is `toCycles_i`/`cyclesMap_i` +
`Hom.comm` of the chain map `chainsMap (id) (towerIncl)`, cancelled against the
mono `iCycles`. -/
-- blueprint.tex cf:flexibility (boundary Cₙ₊₁ → Zₙ, natural in the tower)
@[implicit_reducible]
noncomputable def chainsToCyclesDiagram (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    chainsTermDiagram (A := A) U (n + 1) ⟶ cyclesDiagram (A := A) U n where
  app V := (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.2)).toCycles (n + 1) n
  naturality V W f := by
    rw [chainsTermDiagram_map, cyclesDiagram_map]
    dsimp only [chainsTermDiagram, cyclesDiagram]
    refine (cancel_mono
      ((groupHomology.inhomogeneousChains (layerNormImageRep (A := A) W.2)).iCycles n)).1 ?_
    unfold groupHomology.cyclesMap
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.toCycles_i_assoc, HomologicalComplex.toCycles_i]
    apply HomologicalComplex.Hom.comm

/-- **`α ≫ β = 0`**: boundaries die in homology.  Levelwise this is
`HomologicalComplex.toCycles_comp_homologyπ` (`groupHomology.π` is
`(inhomogeneousChains _).homologyπ` by definition). -/
-- blueprint.tex cf:flexibility (boundaries vanish in homology)
theorem chainsToCyclesDiagram_comp_normImageCyclesToHomology
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    chainsToCyclesDiagram (A := A) U n ≫ normImageCyclesToHomology (A := A) U n = 0 := by
  apply NatTrans.ext
  funext V
  exact HomologicalComplex.toCycles_comp_homologyπ
    (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.2)) (n + 1) n

/-- **Levelwise exactness** of the short complex `Cₙ₊₁ → Zₙ → Hₙ` at the middle:
`Hₙ = Zₙ / im(toCycles)`, i.e. `homologyπ` is the cokernel of `toCycles`
(`HomologicalComplex.homologyIsCokernel`), which gives the `ShortComplex`
exactness via `ShortComplex.exact_of_g_is_cokernel`. -/
-- blueprint.tex cf:flexibility (homology = cycles / boundaries)
theorem chainsToCyclesDiagram_shortComplex_exact
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] (V : normImageHomIndex U) :
    (ShortComplex.mk ((chainsToCyclesDiagram (A := A) U n).app V)
        ((normImageCyclesToHomology (A := A) U n).app V)
        (by rw [← NatTrans.comp_app,
          chainsToCyclesDiagram_comp_normImageCyclesToHomology, zero_app])).Exact := by
  apply ShortComplex.exact_of_g_is_cokernel
  exact (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.2)).homologyIsCokernel
    (n + 1) n (by simp)

/-- **Levelwise surjectivity of `β`**: `groupHomology.π` is an epimorphism
(`HomologicalComplex.homologyπ` is epi), hence surjective on modules. -/
-- blueprint.tex cf:flexibility (cycles ↠ homology)
theorem normImageCyclesToHomology_app_surjective
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] (V : normImageHomIndex U) :
    Function.Surjective ((normImageCyclesToHomology (A := A) U n).app V) := by
  have h : Function.Surjective
      ((groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.2)).homologyπ n).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  exact h

/-- **The universal-norms cycle-to-homology comparison square** (`cf:universal-norms-lc`).
Composing the epimorphism `π_UN : Zₙ(UN) ↠ Hₙ(UN)` with the limit-comparison
map equals the composite of the cycle-cone comparison `Zₙ(UN) ≅ lim_V Zₙ(N_V)`
with `limMap` of the cycle-to-homology transformation.  Both sides are checked
leg-by-leg through `limit.lift_π`/`limMap_π` and reduce to
`HomologicalComplex.homologyπ_naturality`. -/
-- blueprint.tex cf:universal-norms-lc
theorem groupHomologyπ_comp_layerUniversalNormsToLimit
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    groupHomology.π (layerUniversalNormsRep A U) n ≫ layerUniversalNormsToLimit (A := A) U n
      = limit.lift _ (cyclesCone (A := A) U n)
          ≫ limMap (normImageCyclesToHomology (A := A) U n) := by
  refine limit.hom_ext (fun V => ?_)
  -- Reduce each leg separately (term-mode `.trans`, to avoid rewriting through
  -- the `(cyclesCone U n).pt` apex which is not syntactically reduced).
  have hLeg : layerUniversalNormsToLimit (A := A) U n
        ≫ limit.π (normImageHomologyDiagram (A := A) U n) V
      = groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerUniversalNormsToNormImage (A := A) V.2) n :=
    limit.lift_π (layerUniversalNormsCone (A := A) U n) V
  -- LHS leg: `(π_UN ≫ toLimit) ≫ π_V = π_UN ≫ map(toNormImage V)`.
  have hL : (groupHomology.π (layerUniversalNormsRep A U) n
          ≫ layerUniversalNormsToLimit (A := A) U n)
        ≫ limit.π (normImageHomologyDiagram (A := A) U n) V
      = groupHomology.π (layerUniversalNormsRep A U) n
        ≫ groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerUniversalNormsToNormImage (A := A) V.2) n := by
    rw [Category.assoc]
    exact congrArg (fun x => groupHomology.π (layerUniversalNormsRep A U) n ≫ x) hLeg
  -- RHS leg: `(lift cyclesCone ≫ limMap β) ≫ π_V = cyclesMap(toNormImage V) ≫ π_{N_V}`.
  have hR : (limit.lift (cyclesDiagram (A := A) U n) (cyclesCone (A := A) U n)
          ≫ limMap (normImageCyclesToHomology (A := A) U n))
        ≫ limit.π (normImageHomologyDiagram (A := A) U n) V
      = groupHomology.cyclesMap (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerUniversalNormsToNormImage (A := A) V.2) n
          ≫ groupHomology.π (layerNormImageRep (A := A) V.2) n := by
    rw [Category.assoc, limMap_π (normImageCyclesToHomology (A := A) U n) V,
      ← Category.assoc, limit.lift_π (cyclesCone (A := A) U n) V, cyclesCone_app]
    rfl
  -- The two legs agree by `homologyπ_naturality` (`π_UN ≫ map = cyclesMap ≫ π`).
  have hnat : groupHomology.π (layerUniversalNormsRep A U) n
        ≫ groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerUniversalNormsToNormImage (A := A) V.2) n
      = groupHomology.cyclesMap (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerUniversalNormsToNormImage (A := A) V.2) n
          ≫ groupHomology.π (layerNormImageRep (A := A) V.2) n :=
    HomologicalComplex.homologyπ_naturality _ n
  exact hL.trans (hnat.trans hR.symm)

-- blueprint.tex cf:universal-norms-lc
/- **`contAdd₂ V`**: the cycle carrier `Zₙ = ker dₙ` is a continuous-addition
topological space for `normImageCyclesCarrierTopology`.  That topology is the
topology induced by the (additive) kernel inclusion `iCycles n` from the
degree-`n` chain-term topology `normImageTermTopology (-(n+1))`, which is a
topological additive group (`normImageTermTopology_isTopologicalAddGroup`); the
induced topology of an additive map into a `ContinuousAdd` space is
`ContinuousAdd` (`continuousAdd_induced`). -/
-- blueprint.tex cf:universal-norms-lc
theorem normImageCyclesCarrierTopology_continuousAdd (hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) (n : ℕ) (V : normImageHomIndex U) :
    @ContinuousAdd _ (normImageCyclesCarrierTopology hlc U n V) _ := by
  let tC : TopologicalSpace ((groupHomology.inhomogeneousChains
      (layerNormImageRep (A := A) V.2)).X n) :=
    normImageTermTopology hlc V.2 (Int.negSucc n)
  have : @ContinuousAdd _ tC _ :=
    (normImageTermTopology_isTopologicalAddGroup hlc V.2 (Int.negSucc n)).toContinuousAdd
  exact continuousAdd_induced
    ((groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.2)).iCycles n).hom

/- **`cont_map₂ f`**: the cycle-diagram transition
`(cyclesDiagram U n).map f = cyclesMap (𝟙) (towerIncl …) n` is continuous for
`normImageCyclesCarrierTopology` on source and target.  Since the target is the
topology induced by `iCycles n`, `continuous_induced_rng` reduces continuity to
that of `iCycles_W ∘ cyclesMap`, which by the naturality square
`cyclesDiagram_map_comp_iCycles` (`cyclesMap ≫ iCycles_W = iCycles_V ≫
(chainsTermDiagram n).map f`) equals `(chainsTermDiagram n).map f ∘ iCycles_V`;
both factors are continuous (`continuous_induced_dom` and the degree-`n`
chain-term transition continuity `normImageTerm_continuous_towerIncl`). -/
-- blueprint.tex cf:universal-norms-lc
theorem normImageCyclesCarrierTopology_continuous_map (hlc : IsLevelCompact A)
    [TotallyDisconnectedSpace G] (U : OpenNormalSubgroup G) (n : ℕ)
    {V W : normImageHomIndex U} (f : V ⟶ W) :
    @Continuous _ _ (normImageCyclesCarrierTopology hlc U n V)
      (normImageCyclesCarrierTopology hlc U n W)
      ⇑((cyclesDiagram (A := A) U n).map f) := by
  let tZV : TopologicalSpace ((cyclesDiagram (A := A) U n).obj V) :=
    normImageCyclesCarrierTopology hlc U n V
  refine continuous_induced_rng.mpr ?_
  let tCV : TopologicalSpace ((groupHomology.inhomogeneousChains
      (layerNormImageRep (A := A) V.2)).X n) :=
    normImageTermTopology hlc V.2 (Int.negSucc n)
  let tCW : TopologicalSpace ((groupHomology.inhomogeneousChains
      (layerNormImageRep (A := A) W.2)).X n) :=
    normImageTermTopology hlc W.2 (Int.negSucc n)
  have hsq := cyclesDiagram_map_comp_iCycles (A := A) U n f
  have hcV : @Continuous _ _ (normImageCyclesCarrierTopology hlc U n V) tCV
      ⇑((groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.2)).iCycles n) :=
    continuous_induced_dom
  have hchain : @Continuous _ _ tCV tCW ⇑((chainsTermDiagram (A := A) U n).map f) := by
    rw [chainsTermDiagram_map]
    exact normImageTerm_continuous_towerIncl hlc (leOfHom f) W.2 (Int.negSucc n)
  -- the composite `iCycles_W ∘ cyclesMap = (cyclesMap ≫ iCycles_W)` = `iCycles_V ≫ chainsMap`
  have hcomp : @Continuous _ _ (normImageCyclesCarrierTopology hlc U n V) tCW
      ⇑((cyclesDiagram (A := A) U n).map f
        ≫ (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) W.2)).iCycles n) := by
    rw [hsq]
    exact hchain.comp hcV
  exact hcomp

/-- **Surjectivity of the cycle-to-homology `limMap`** (`R¹lim = 0` core,
`i ≤ -2`).  The induced map on limits of the cycle-to-homology transformation
`lim_V Zₙ(N_{U/V} A^V) → lim_V Hₙ(N_{U/V} A^V)` is surjective; this is the
genuine compact cofiltered-limit right-exactness input, obtained by feeding the
chains(n+1) → cycles(n) → homology short complex of cofiltered diagrams to
`limMap_surjective_of_compact` (levelwise: cycles ↠ homology is epi and
homology is exact at the middle) with the compact-Hausdorff cochain/cycle
carrier topologies of `CoeffFiltrationHomologyCompact.lean`.

Proof deferred to `class-formations-5-2-1-1-1-2-2-1-1-2-1-2-1-2-2-2-1`. -/
-- blueprint.tex cf:flexibility (varprojlim surjectivity / R¹lim = 0 on compact groups)
theorem limMap_normImageCyclesToHomology_surjective (hlc : IsLevelCompact A)
    [TotallyDisconnectedSpace G] (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    Function.Surjective (limMap (normImageCyclesToHomology (A := A) U n)).hom := by
  -- Feed the chains(n+1) → cycles(n) → homology short complex of cofiltered
  -- diagrams to the compact cofiltered-limit right-exactness lemma, with the
  -- chain/cycle-level compact-Hausdorff carrier topologies of
  -- `NormImageChainCycleCompact.lean` plus the two continuity/`ContinuousAdd`
  -- helpers above.
  have hsurj := limMap_surjective_of_compact
    (chainsToCyclesDiagram (A := A) U n) (normImageCyclesToHomology (A := A) U n)
    (fun V => normImageChainsTermTopology hlc U n V)
    (fun V => normImageCyclesCarrierTopology hlc U n V)
    (fun V => normImageChainsTermTopology_compactSpace hlc U n V)
    (fun V => normImageCyclesCarrierTopology_t2Space hlc U n V)
    (fun V => normImageCyclesCarrierTopology_continuousAdd hlc U n V)
    (fun V => normImageToCycles_continuous hlc U n V)
    (fun {V W} f => normImageCyclesCarrierTopology_continuous_map hlc U n f)
    (chainsToCyclesDiagram_comp_normImageCyclesToHomology (A := A) U n)
    (fun V => chainsToCyclesDiagram_shortComplex_exact (A := A) U n V)
    (fun V => normImageCyclesToHomology_app_surjective (A := A) U n V)
  exact hsurj

-- blueprint.tex cf:universal-norms-lc (limit-comparison surjective, i ≤ -2)
theorem layerUniversalNormsToLimit_surjective (hlc : IsLevelCompact A)
    [TotallyDisconnectedSpace G] (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    Function.Surjective (layerUniversalNormsToLimit (A := A) U n).hom := by
  -- Machine-checked reduction: transport `limMap` surjectivity through the
  -- cycle-cone iso, using the comparison square.
  have hsq := groupHomologyπ_comp_layerUniversalNormsToLimit (A := A) U n
  -- The cycle-cone comparison `Zₙ(UN) → lim_V Zₙ(N_V)` is an isomorphism.
  have : IsIso (limit.lift (cyclesDiagram (A := A) U n) (cyclesCone (A := A) U n)) :=
    (IsLimit.nonempty_isLimit_iff_isIso_lift
      (Limits.limit.isLimit (cyclesDiagram (A := A) U n))).1
      ⟨cyclesConeIsLimit (A := A) U n⟩
  have hlift : Function.Surjective
      (limit.lift (cyclesDiagram (A := A) U n) (cyclesCone (A := A) U n)).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hlim := limMap_normImageCyclesToHomology_surjective (A := A) hlc U n
  -- RHS composite is surjective; via the square so is `π_UN ≫ toLimit`.
  have hcomp : Function.Surjective
      ((limit.lift (cyclesDiagram (A := A) U n) (cyclesCone (A := A) U n)
          ≫ limMap (normImageCyclesToHomology (A := A) U n)).hom) := by
    rw [ModuleCat.hom_comp]; exact hlim.comp hlift
  rw [← hsq, ModuleCat.hom_comp] at hcomp
  exact Function.Surjective.of_comp hcomp

theorem iInf_range_layerNormImage_le_range_universalNorms (hlc : IsLevelCompact A)
    [TotallyDisconnectedSpace G] (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (x : groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)
    (hx : ∀ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        x ∈ LinearMap.range
          ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (layerNormImageSubtype (A := A) hVU) n :
              groupHomology (layerNormImageRep (A := A) hVU) n ⟶
              groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)).hom) :
    x ∈ LinearMap.range
        ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerUniversalNormsSubtype A U) n :
            groupHomology (layerUniversalNormsRep A U) n ⟶
            groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)).hom := by
  -- Machine-checked reduction: combine the König fibre-limit lift over `x`
  -- (`exists_limit_lift_over_class`) with the coefficient-level compact-limit
  -- exactness (`layerUniversalNormsToLimit_surjective`), doing the
  -- reindexing/composition bookkeeping here.
  obtain ⟨ℓ, hℓ⟩ := exists_limit_lift_over_class hlc U n x hx
  obtain ⟨w, hw⟩ := layerUniversalNormsToLimit_surjective (A := A) hlc U n ℓ
  refine ⟨w, ?_⟩
  -- Work at the top index `V = U` of the cofiltered poset `{V ≤ U}`.
  set V : normImageHomIndex U := ⟨U, le_refl U⟩ with hV
  -- `UN ↪ A^U` factors as `UN ↪ N_{U/U}A^U ↪ A^U`, so on homology
  -- `map incl_UN = map toNormImage_V ≫ map incl_V`.
  have hcomp :
      layerUniversalNormsToNormImage (A := A) V.2 ≫ layerNormImageSubtype (A := A) V.2
        = layerUniversalNormsSubtype A U :=
    Rep.hom_ext (by ext y; rfl)
  have hb :
      (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
          (layerUniversalNormsToNormImage (A := A) V.2) n)
        ≫ (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerNormImageSubtype (A := A) V.2) n)
        = (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerUniversalNormsSubtype A U) n :
            groupHomology (layerUniversalNormsRep A U) n ⟶
            groupHomology (Rep.quotientToInvariants A U.toSubgroup) n) := by
    rw [← groupHomology.map_id_comp, hcomp]
  -- The comparison map's `V`-leg is `map toNormImage_V` (`limit.lift_π`).
  have ha :
      layerUniversalNormsToLimit (A := A) U n
          ≫ Limits.limit.π (normImageHomologyDiagram (A := A) U n) V
        = groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerUniversalNormsToNormImage (A := A) V.2) n := by
    rw [layerUniversalNormsToLimit]
    exact Limits.limit.lift_π (layerUniversalNormsCone (A := A) U n) V
  -- Reduce the goal along `hb`, `ha`, `hw`, then close with the `V`-leg fact `hℓ`
  -- (`ModuleCat.hom_comp`/`LinearMap.comp_apply` are `rfl`, handled by `change`).
  rw [← hb]
  change (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
      (layerNormImageSubtype (A := A) V.2) n).hom
      ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
        (layerUniversalNormsToNormImage (A := A) V.2) n).hom w) = x
  rw [← ha]
  change (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
      (layerNormImageSubtype (A := A) V.2) n).hom
      ((Limits.limit.π (normImageHomologyDiagram (A := A) U n) V).hom
        ((layerUniversalNormsToLimit (A := A) U n).hom w)) = x
  rw [hw]
  exact hℓ V

/-- **Homology-coefficient descent of a coherent norm-carrier thread**
(`\label{cf:flexibility}` homology-carrier norm-image core, `i ≤ -2`;
`\label{cf:universal-norms-lc}`).

Let `U : OpenNormalSubgroup G`, `n ≥ 1`, and let `(y_V)_V` be a coherent family
of homology classes `y_V ∈ Hₙ(G/V, A^V)` with `y_U = x` (top compatibility) and
`layerNormTransitionHomology hWV n (y_W) = y_V` for `W ≤ V` (norm-transition
coherence) — exactly the König thread produced by
`exists_layerNormTransitionHomology_thread`.  Then `x` descends to a single class
in `Hₙ(G/U, layerUniversalNormsRep A U)`: it lies in the range of the group
homology functoriality
`groupHomology.map (𝟙 (G ⧸ U)) (layerUniversalNormsSubtype A U) n` induced by the
subrepresentation inclusion `UN_U(A) = layerUniversalNorms A U ↪ A^U`.

This is the Mittag-Leffler / exact-inverse-limit descent on the decreasing
coefficient filtration `V ↦ N_{U/V} A^V` (limit `layerUniversalNorms A U`); the
non-formal `⋂_V range (Hₙ.map incl_V) ≤ range (Hₙ.map incl_{⋂_V})` swap.

Proof deferred to `class-formations-5-2-1-1-1-2-2-1-1-2-1-2`. -/
-- blueprint.tex cf:flexibility (homology-carrier norm-image core, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
theorem layerNormTransitionHomology_thread_descends
    [TotallyDisconnectedSpace G] (_hlc : IsLevelCompact A)
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (x : groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)
    (y : ∀ V : OpenNormalSubgroup G,
        groupHomology (Rep.quotientToInvariants A V.toSubgroup) n)
    (hyU : y U = x)
    (hcoh : ∀ (V W : OpenNormalSubgroup G) (hWV : (W : Subgroup G) ≤ (V : Subgroup G)),
        (layerNormTransitionHomology (A := A) hWV n).hom (y W) = y V) :
    x ∈ LinearMap.range
        ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (layerUniversalNormsSubtype A U) n :
            groupHomology (layerUniversalNormsRep A U) n ⟶
            groupHomology (Rep.quotientToInvariants A U.toSubgroup) n)).hom := by
  -- Reduce to the coefficient-level Mittag-Leffler swap: it suffices to show `x`
  -- lies in `range (Hₙ.map incl_V)` for every `V ≤ U`.
  refine iInf_range_layerNormImage_le_range_universalNorms _hlc U n x ?_
  intro V hVU
  -- Thread coherence at the top level: `x = y U = (layerNormTransitionHomology hVU) (y V)`.
  have hxeq : (layerNormTransitionHomology (A := A) hVU n).hom (y V) = x := by
    rw [hcoh U V hVU, hyU]
  -- `x` is in the range of the transition map, which the per-`V` factorisation
  -- lemma bounds by `range (Hₙ.map incl_V)`.
  refine range_layerNormTransitionHomology_le_normImage (A := A) hVU n ?_
  rw [← hxeq]
  exact LinearMap.mem_range_self _ _

end CFT.ClassFormations
