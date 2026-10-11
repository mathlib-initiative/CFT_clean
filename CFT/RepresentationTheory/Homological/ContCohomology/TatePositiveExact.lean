/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyCochainColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousDimensionShiftLES

public import CFT.RepresentationTheory.Homological.ContCohomology.ColimitBridge


/-!
# Part 7: positive-range middle-node exactness of the Tate LES, general `k`,
no finiteness (`profinite-cohom:tate-les`, `cf:tate-les-lc`(ii))

For a general commutative coefficient ring `k` and `n ≥ 1`, the profinite Tate
group `Ĥⁿ(G, A) = Hⁿ(G, A)` is the *continuous* cohomology of the discrete
`G`-module `A` (`profinite-cohom:colim`). Its long exact sequence for a short
exact sequence of discrete `G`-modules is exact directly, because the continuous
cochain complexes form a short exact sequence of complexes (a locally constant
cochain lifts) — this is `mapShortComplex₂_exact` in
`ContinuousDimensionShiftLES.lean`, which needs only `ShortExact` and
`IsDiscrete S.X₂`, **no finiteness**.

The existing `tateProfiniteLES_exact₂_all` (`TateLES.lean`) is restricted to
`Rep ℤ G` and requires `Module.Finite ℤ S.Xᵢ` (so that a *single* open normal
`U₀` trivialises all three modules and each layer's fixed-point sequence is the
original SES). Level-compact modules are not finitely generated, so no single
`U₀` works and the per-layer fixed-point sequence is only left exact — hence the
finite-layer route cannot be re-homed to that setting. This module supplies the
finiteness-free replacement via the continuous-cochain LES.

## Main results

* `tateProfiniteContCohomologyIso` — the natural identification
  `tateProfinite M n ≅ contCohomology M n.toNat` for `n ≥ 1` and `IsDiscrete M`,
  assembled from `isColimit_homology_finiteLayerCochainCocone`
  (`colim_U Hⁿ(G⧸U, M^U) ≅ Hⁿ(C•(G,M))`), matching the definition
  `tateProfinite M n = colimit (finiteLayerSystem M n.toNat)`. (deferred)
* `contCohomologyForgottenIso` — `contCohomology M m ≅
  (forgottenContCohomologyFunctor m).obj M`, the homogeneous↔inhomogeneous model
  comparison via `homogInhomogCochainIso` passed through homology.
* `tateProfiniteForgottenContIso` (+ `_naturality`) — the composite bridge
  `tateProfinite M n ≅ (forgottenContCohomologyFunctor n.toNat).obj M`
  compatible with `tateProfiniteMap` / `forgottenContCohomologyFunctor.map`.
* `tateProfiniteLES_exact₂_pos_general` — middle-node exactness of the positive
  Tate LES for a general `CommRing k` and `n ≥ 1` with no finiteness, obtained by
  `ShortComplex.exact_of_iso` transporting `mapShortComplex₂_exact` across the
  spot bridges.

-- blueprint.tex profinite-cohom:tate-les / cf:tate-les-lc(ii)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ContinuousCohomology

universe u

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

section Bridge

/-- Degree-`n` homology functor on `CochainComplex (ModuleCat k) ℕ`. -/
private noncomputable abbrev homologyFunctorN (n : ℕ) :=
  HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) n

/-- **Model comparison: `contCohomology` vs the forgotten-homogeneous functor.**
The homogeneous↔inhomogeneous continuous-cochain iso `homogInhomogCochainIso`
(`ColimitBridge.lean`) identifies `forgottenContCochainComplex.obj M` (homogeneous
continuous cochains, forgotten) with `contCochainComplex M` (inhomogeneous
continuous cochains); passing it through the degree-`m` homology functor gives
`(forgottenContCohomologyFunctor m).obj M ≅ contCohomology M m`. -/
-- blueprint.tex profinite-cohom:colim (homogeneous ↔ inhomogeneous continuous model)
@[implicit_reducible]
noncomputable def contCohomologyForgottenIso (M : Rep.{u} k G) (hM : IsDiscrete M) (m : ℕ) :
    (forgottenContCohomologyFunctor (k := k) (H := G) m).obj M ≅ contCohomology M m :=
  -- `homologyFunctorN` inlined here (this is an exposed def body, which cannot reference the
  -- `private` abbrev); the abbrev is retained for the proof-body uses below.
  (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) m).mapIso
    (homogInhomogCochainIso M hM)

/-- **The colimit bridge `tateProfinite M n ≅ contCohomology M n.toNat`**
(`profinite-cohom:colim`, `profinite-cohom:tate-profinite`).

For `n ≥ 1`, `tateProfinite M n = colimit (finiteLayerSystem M n.toNat)`
(`tateProfinite_of_pos`), and `finiteLayerSystem M m` is *definitionally* the
diagram `finiteLayerCochainSystem M ⋙ homologyFunctor m` (group cohomology is the
homology of inhomogeneous cochains, and the inflation transitions are the homology
maps of the chain-level inflations). `isColimit_homology_finiteLayerCochainCocone`
identifies the colimit of that diagram with `Hⁿ(C•(G,M)) = contCohomology M n.toNat`.
The compatibility of the induced colimit map with the coefficient map
`tateProfiniteMap` (i.e. that the two colimit legs intertwine the layerwise
coefficient maps `finiteLayerSystemNatTrans` with the chain-level coefficient
map) is `tateProfiniteContCohomologyIso_naturality`. -/
-- blueprint.tex profinite-cohom:colim (colimit description of positive Tate cohomology)
@[implicit_reducible]
noncomputable def tateProfiniteContCohomologyIso (M : Rep.{u} k G) (hM : IsDiscrete M)
    (n : ℤ) (hn : 1 ≤ n) :
    tateProfinite M n ≅ contCohomology M n.toNat :=
  eqToIso (tateProfinite_of_pos M n (by omega)) ≪≫
    (colimit.isColimit (finiteLayerSystem M n.toNat)).coconePointUniqueUpToIso
      (isColimit_homology_finiteLayerCochainCocone M hM n.toNat).some

/-- **Chain-level coefficient naturality through the homogeneous↔inhomogeneous model.**
Specialising `homogInhomogCochainIso_general_naturality` to the identity group
homomorphism, the model iso `homogInhomogCochainIso` conjugates the forgotten
homogeneous coefficient map `forgottenContCochainComplex.map f` into the
inhomogeneous coefficient pushforward `contCochainComplexMap (id) f`. -/
-- blueprint.tex profinite-cohom:colim (coefficient naturality of the model iso)
theorem homogInhomog_forgotten_naturality (M N : Rep.{u} k G)
    (hM : IsDiscrete M) (hN : IsDiscrete N) (f : M ⟶ N) :
    (homogInhomogCochainIso M hM).inv ≫ forgottenContCochainComplex.map f ≫
        (homogInhomogCochainIso N hN).hom
      = contCochainComplexMap (MonoidHom.id G) continuous_id f := by
  have hnat := homogInhomogCochainIso_general_naturality M hM N hN
    (MonoidHom.id G) continuous_id (discreteModelFunctor.map f) f
    (fun a => (discreteModelFunctor_map_hom_apply f a).symm)
  rw [Iso.inv_comp_eq]
  exact hnat

omit [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Ambient coefficient-naturality square of the canonical chain inflation.**
Working in the *full* inhomogeneous cochains (before restricting to continuous
cochains), the layer coefficient map followed by `canonicalChainInf` for `N`
equals `canonicalChainInf` for `M` followed by the whole-group coefficient map.
Both are `cochainsMap` of the quotient projection `G ↠ G ⧸ U`; the identity uses
`cochainsMap`-functoriality and the fact that inflation and the coefficient map
commute on `M^U`. -/
-- blueprint.tex profinite-cohom:colim (coefficient naturality of the canonical chain map)
theorem canonicalChainInf_naturality (M N : Rep.{u} k G) (f : M ⟶ N)
    (U : Subgroup G) [U.Normal] :
    (groupCohomology.cochainsFunctor k (G ⧸ U)).map (fixedRepMap M N f U) ≫
        canonicalChainInf (M := N) U
      = canonicalChainInf (M := M) U ≫ (groupCohomology.cochainsFunctor k G).map f := by
  simp only [groupCohomology.cochainsFunctor_map]
  rw [canonicalChainInf, canonicalChainInf]
  refine (groupCohomology.cochainsMap_comp (MonoidHom.id (G ⧸ U)) (QuotientGroup.mk' U)
      _ _).symm.trans
    (Eq.trans (groupCohomology.cochainsMap_congr ?_ ?_)
      (groupCohomology.cochainsMap_comp (QuotientGroup.mk' U) (MonoidHom.id G) _ _))
  · ext g; rfl
  · ext x; rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- Value of the continuous inflation leg: `contCochainInflation` is the
`codRestrict` of `canonicalChainInf`, so its value is definitionally the ambient
canonical value. -/
theorem contCochainInflation_f_hom_val (M : Rep.{u} k G) (U : OpenNormalSubgroup G) (i : ℕ)
    (d : (groupCohomology.inhomogeneousCochains
      (Rep.quotientToInvariants M (U : Subgroup G))).X i) :
    (((contCochainInflation (M := M) U).f i).hom d).val
      = ((canonicalChainInf (M := M) (U : Subgroup G)).f i).hom d := rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- Value of the continuous coefficient pushforward: `contCochainComplexMap` is
the `restrict` of `cochainsMap`, so its value is definitionally the ambient
cochain-map value. -/
theorem contCochainComplexMap_f_hom_val (M N : Rep.{u} k G) (f : M ⟶ N) (i : ℕ)
    (e : (contCochainComplex M).X i) :
    (((contCochainComplexMap (MonoidHom.id G) continuous_id f).f i).hom e).val
      = ((groupCohomology.cochainsMap (MonoidHom.id G) f).f i).hom e.val := rfl

-- `respectTransparency false`: measured necessary — without it
-- `rw [contCochainInflation_comp_inclusion]` does not find
-- `contCochainInflation ?U ≫ contCochainInclusion _` (the goal carries the
-- `OpenNormalSubgroup → OpenSubgroup → Subgroup` coercion chain `↑U.toOpenSubgroup`); only
-- Mathlib definitions unfold (annotated `upstream`). The statement itself is type-correct only
-- at `default`: `(cochainsFunctor k _).map φ ≫ contCochainInflation U` composes through
-- `(cochainsFunctor k _).obj X`, which is `inhomogeneousCochains X` only by unfolding Mathlib's
-- `cochainsFunctor`, so no restated API lemma can make the proof honest at `.implicit`.
-- Length (≈40 lines): two degreewise-`rfl`
-- compatibilities and a mono cancellation around the ambient square
-- `canonicalChainInf_naturality` (extracted); direct, not circular.
omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Chain-level coefficient naturality of the finite-layer cochain cocone leg.**
For `f : M ⟶ N` and an open normal `U ⊴ G`, the layer coefficient map
`cochainsMap (id) (fixedRepMap M N f U)` followed by the pullback leg
`contCochainInflation N U` equals the pullback leg `contCochainInflation M U`
followed by the whole-group coefficient pushforward
`contCochainComplexMap (id) f`. Both sides send an `M^U`-valued cochain `c` to
`σ ↦ f((c ⟦σ⟧))`. -/
-- blueprint.tex profinite-cohom:colim (coefficient naturality of the pullback legs)
theorem contCochainInflation_naturality (M N : Rep.{u} k G) (f : M ⟶ N)
    (U : OpenNormalSubgroup G) :
    (groupCohomology.cochainsFunctor k (G ⧸ (U : Subgroup G))).map
        (fixedRepMap M N f (U : Subgroup G)) ≫ contCochainInflation (M := N) U
      = contCochainInflation (M := M) U ≫
          contCochainComplexMap (MonoidHom.id G) continuous_id f := by
  -- Whole-group coefficient pushforward commutes with the continuous-cochain inclusion
  -- (both are `restrict`/`subtype` of the same ambient `cochainsMap`, so degreewise `rfl`).
  have hcompat : contCochainComplexMap (MonoidHom.id G) continuous_id f ≫ contCochainInclusion N
      = contCochainInclusion M ≫ (groupCohomology.cochainsFunctor k G).map f := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl
  -- After composing with the (degreewise injective) inclusion into all cochains, both sides
  -- collapse to the ambient `canonicalChainInf` naturality square via
  -- `contCochainInflation_comp_inclusion`.
  have key : ((groupCohomology.cochainsFunctor k (G ⧸ (U : Subgroup G))).map
          (fixedRepMap M N f (U : Subgroup G)) ≫ contCochainInflation (M := N) U)
        ≫ contCochainInclusion N
      = (contCochainInflation (M := M) U ≫
          contCochainComplexMap (MonoidHom.id G) continuous_id f) ≫ contCochainInclusion N := by
    rw [Category.assoc, contCochainInflation_comp_inclusion, Category.assoc, hcompat,
      ← Category.assoc, contCochainInflation_comp_inclusion]
    exact canonicalChainInf_naturality M N f (U : Subgroup G)
  -- Cancel the degreewise-mono inclusion.
  apply HomologicalComplex.hom_ext
  intro i
  have : Mono ((contCochainInclusion N).f i) := by
    rw [contCochainInclusion_f]
    exact (ModuleCat.mono_iff_injective _).2 (Submodule.subtype_injective _)
  apply (cancel_mono ((contCochainInclusion N).f i)).mp
  simpa only [HomologicalComplex.comp_f] using HomologicalComplex.congr_hom key i

-- `respectTransparency.types false` (measured necessary: removing it breaks the build):
-- `Iso.trans_hom` does not fire on `(tateProfiniteContCohomologyIso …).hom` because the middle
-- object `colimit (finiteLayerSystem M n.toNat)` and the apex of
-- `isColimit_homology_finiteLayerCochainCocone` agree only after unfolding Mathlib's
-- `groupCohomology`/`homologyFunctor` (BUMP.md A.1 translation 5); without it `colimit.hom_ext`
-- sees a stuck `HasColimit ?m`. The two `erw` (leg laws, `homologyMap_comp` fold) need
-- default-transparency matching through Mathlib's `homologyFunctor`/`groupCohomology`; see the
-- site comments.
-- Length (≈60 lines): the argument is one colimit-leg check (`colimit.hom_ext`) reducing to the
-- chain-level square `contCochainInflation_naturality` (extracted, as is the model-comparison
-- square `homogInhomog_forgotten_naturality`); what remains is bookkeeping of two `eqToHom`
-- apex casts and of the defeq-but-not-syntactic diagram `finiteLayerSystem X m` vs
-- `finiteLayerCochainSystem X ⋙ homologyFunctor m`. A cleaner route would state
-- `tateProfinite_of_pos` against the cochain-system colimit directly; not circular.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Compatibility of `tateProfiniteContCohomologyIso` with the coefficient map.**
For `f : M ⟶ N` between discrete modules, the bridge intertwines `tateProfiniteMap`
with the coefficient-induced map on continuous cohomology. -/
-- blueprint.tex profinite-cohom:tate-profinite (functoriality of the colimit bridge)
theorem tateProfiniteContCohomologyIso_naturality (M N : Rep.{u} k G)
    (hM : IsDiscrete M) (hN : IsDiscrete N) (f : M ⟶ N) (n : ℤ) (hn : 1 ≤ n) :
    tateProfiniteMap M N f n ≫ (tateProfiniteContCohomologyIso N hN n hn).hom
      = (tateProfiniteContCohomologyIso M hM n hn).hom ≫
          (contCohomologyForgottenIso M hM n.toNat).inv ≫
          (forgottenContCohomologyFunctor n.toNat).map f ≫
          (contCohomologyForgottenIso N hN n.toNat).hom := by
  have hi : ¬ (n : ℤ) ≤ 0 := by omega
  -- Expand the coefficient map and the two spot isos.
  rw [tateProfiniteMap_of_pos M N f n hi]
  simp only [tateProfiniteContCohomologyIso, Iso.trans_hom, eqToIso.hom, Category.assoc]
  -- Cancel the common leading `eqToHom (tateProfinite_of_pos M …)`.
  congr 1
  -- Goal (Step 1): `colimMap α ≫ uisoN.hom = uisoM.hom ≫ (C_M.inv ≫ (forg m).map f ≫ C_N.hom)`.
  -- Test on each colimit leg.
  refine colimit.hom_ext (fun U => ?_)
  simp only [ι_colimMap_assoc, finiteLayerSystemNatTrans_app, groupCohomology.functor_map]
  -- Rewrite the coefficient map at `contCohomology` (`ccMap`) at the chain level.
  have hccMap :
      (contCohomologyForgottenIso M hM n.toNat).inv ≫
          (forgottenContCohomologyFunctor n.toNat).map f ≫
            (contCohomologyForgottenIso N hN n.toNat).hom
        = (homologyFunctorN n.toNat).map
            (contCochainComplexMap (MonoidHom.id G) continuous_id f) := by
    rw [← homogInhomog_forgotten_naturality M N hM hN f, Functor.map_comp, Functor.map_comp]
    rfl
  rw [hccMap]
  -- Merge and clear the pair of apex `eqToHom` casts sitting between `colimit.ι N U`
  -- and `uisoN.hom` (from `tateProfiniteMap_of_pos` / the leading `eqToIso` of `I_N`).
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- Fire the colimit leg law on both sides. `erw`, not `rw`: the leg law
  -- `colimit.comp_coconePointUniqueUpToIso_hom` has codomain the cocone apex
  -- `(homologyFunctorN _).obj _`, the goal has `contCohomology _ _`; they agree only after
  -- unfolding Mathlib's `homologyFunctor` (restating the `have`s at the goal's spelling only
  -- moves that unfolding into their `:=` terms, which fail `with_implicit`).
  have legN : colimit.ι (finiteLayerSystem N n.toNat) U ≫
      ((colimit.isColimit (finiteLayerSystem N n.toNat)).coconePointUniqueUpToIso
        (isColimit_homology_finiteLayerCochainCocone N hN n.toNat).some).hom
      = ((homologyFunctorN n.toNat).mapCocone (finiteLayerCochainCocone N)).ι.app U :=
    colimit.comp_coconePointUniqueUpToIso_hom _ U
  have legM : colimit.ι (finiteLayerSystem M n.toNat) U ≫
      ((colimit.isColimit (finiteLayerSystem M n.toNat)).coconePointUniqueUpToIso
        (isColimit_homology_finiteLayerCochainCocone M hM n.toNat).some).hom
      = ((homologyFunctorN n.toNat).mapCocone (finiteLayerCochainCocone M)).ι.app U :=
    colimit.comp_coconePointUniqueUpToIso_hom _ U
  erw [legN, reassoc_of% legM]
  -- Read off the mapped-cocone legs as `homologyMap (contCochainInflation …)`.
  simp only [Functor.mapCocone_ι_app, finiteLayerCochainCocone_ι_app,
    HomologicalComplex.homologyFunctor_map]
  -- The per-`U` goal is the image under degree-`n.toNat` homology of the chain-level
  -- coefficient square `contCochainInflation_naturality`; fold the composites
  -- (`homologyMap_comp`) and close up to the defeq `cochainsFunctor.map = cochainsMap (id)`.
  -- Plain `rw` fails here ("did not find an occurrence"): the composites' objects are
  -- `(finiteLayerSystem _ _).obj U`, Mathlib's `groupCohomology`, not syntactically `homology`.
  erw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun φ => HomologicalComplex.homologyMap φ n.toNat)
    (contCochainInflation_naturality M N f U.unop)

/-- **The composite bridge `tateProfinite M n ≅ (forgottenContCohomologyFunctor
n.toNat).obj M`.** This is the spot iso consumed by the exactness transport: it
lands on the object whose short complex is `mapShortComplex₂`. -/
-- blueprint.tex profinite-cohom:tate-les / cf:tate-les-lc(ii)
@[implicit_reducible]
noncomputable def tateProfiniteForgottenContIso (M : Rep.{u} k G) (hM : IsDiscrete M)
    (n : ℤ) (hn : 1 ≤ n) :
    tateProfinite M n ≅ (forgottenContCohomologyFunctor (k := k) (H := G) n.toNat).obj M :=
  tateProfiniteContCohomologyIso M hM n hn ≪≫ (contCohomologyForgottenIso M hM n.toNat).symm

/-- Naturality of the composite bridge with respect to the coefficient map:
`tateProfiniteMap` intertwines with `forgottenContCohomologyFunctor.map`. -/
-- blueprint.tex profinite-cohom:tate-les / cf:tate-les-lc(ii)
theorem tateProfiniteForgottenContIso_naturality (M N : Rep.{u} k G)
    (hM : IsDiscrete M) (hN : IsDiscrete N) (f : M ⟶ N) (n : ℤ) (hn : 1 ≤ n) :
    tateProfiniteMap M N f n ≫ (tateProfiniteForgottenContIso N hN n hn).hom
      = (tateProfiniteForgottenContIso M hM n hn).hom ≫
          (forgottenContCohomologyFunctor n.toNat).map f := by
  simp only [tateProfiniteForgottenContIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, tateProfiniteContCohomologyIso_naturality M N hM hN f n hn]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Bridge

section Exact

/-- **Positive-range middle-node exactness of the Tate LES, general `k`, no
finiteness.** For a general commutative ring `k`, a short exact sequence
`S : ShortComplex (Rep k G)` with `IsDiscrete` on all three terms, and `n ≥ 1`,
the sequence `Ĥⁿ(G, S.X₁) → Ĥⁿ(G, S.X₂) → Ĥⁿ(G, S.X₃)` is exact. Proved by
transporting the continuous-cochain LES middle exactness `mapShortComplex₂_exact`
(which needs only `ShortExact` + `IsDiscrete S.X₂`) across the spot bridges
`tateProfiniteForgottenContIso`. -/
-- blueprint.tex cf:tate-les-lc(ii) / profinite-cohom:tate-les (middle exactness, positive range)
theorem tateProfiniteLES_exact₂_pos_general (S : ShortComplex (Rep.{u} k G))
    (hS : S.ShortExact) (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂)
    (hd₃ : IsDiscrete S.X₃) (n : ℤ) (hn : 1 ≤ n) :
    (ShortComplex.mk (tateProfiniteMap S.X₁ S.X₂ S.f n)
      (tateProfiniteMap S.X₂ S.X₃ S.g n)
      (by rw [← tateProfiniteMap_comp, S.zero, tateProfiniteMap_zero_all])).Exact := by
  -- The continuous-cochain LES middle exactness, no finiteness hypothesis.
  have hsrc := mapShortComplex₂_exact hS hd₂ n.toNat
  -- Transport it back along the spot bridges `tateProfiniteForgottenContIso`.
  refine ShortComplex.exact_of_iso
    (ShortComplex.isoMk
      (tateProfiniteForgottenContIso S.X₁ hd₁ n hn)
      (tateProfiniteForgottenContIso S.X₂ hd₂ n hn)
      (tateProfiniteForgottenContIso S.X₃ hd₃ n hn) ?_ ?_).symm hsrc
  · exact (tateProfiniteForgottenContIso_naturality S.X₁ S.X₂ hd₁ hd₂ S.f n hn).symm
  · exact (tateProfiniteForgottenContIso_naturality S.X₂ S.X₃ hd₂ hd₃ S.g n hn).symm

/-- **Discrete positive-range connecting map of the profinite Tate LES**
(`profinite-cohom:tate-les`, `n ≥ 1`), general `k`, **no finiteness, no
level-compactness** — only discreteness of the three terms.

`Ĥⁿ(G,A'') ⟶ Ĥⁿ⁺¹(G,A')` for `n ≥ 1`, built as genuine data: the endpoint
identification `tateProfinite S.X₃ n ≅ Hⁿ_cont(G,S.X₃)`
(`tateProfiniteForgottenContIso`), followed by the continuous-cochain connecting
map `ContinuousCohomology.δ` of the short exact sequence
`0 → S.X₁ → S.X₂ → S.X₃ → 0` of discrete modules, followed by the endpoint
identification `Hⁿ⁺¹_cont(G,S.X₁) ≅ tateProfinite S.X₁ (n+1)`.

This is the `IsDiscrete`-only analogue of the level-compact `tateδPosGen`
(`CFT/ClassFormations/TateLESConnectingPosGen.lean`) — which carries
`IsLevelCompact` hypotheses that are *false* for a nonzero `ℤ`-free module — and
of the `Rep ℤ G` finitely-generated `tateProfiniteδPos`
(`CFT/ProfiniteCohomology/TateLES.lean`).  On the ladder's `A`-side resolution
`0 → R → F → A → 0` of discrete f.g. `ℤ`-modules neither hypothesis is available,
but discreteness is; this is exactly the connecting map the blueprint's
`foundations:les` route uses in degrees `≥ 2`. -/
-- blueprint.tex profinite-cohom:tate-les (i ≥ 1) / foundations:les (positive connecting map)
-- Transparent wrapper (composite of the two endpoint isos and `δ`, the same body as the tagged
-- `tateδPosGen`), tagged so `tateδUnbounded_pos_eq_tateProfiniteδPosDisc` closes at `.implicit`.
@[implicit_reducible]
noncomputable def tateProfiniteδPosDisc (S : ShortComplex (Rep.{u} k G))
    (hSE : S.ShortExact) (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂)
    (hd₃ : IsDiscrete S.X₃) (n : ℤ) (hn : 1 ≤ n) :
    tateProfinite S.X₃ n ⟶ tateProfinite S.X₁ (n + 1) :=
  (tateProfiniteForgottenContIso S.X₃ hd₃ n hn).hom ≫
    ContinuousCohomology.δ hSE hd₂ n.toNat (n + 1).toNat (by omega) ≫
    (tateProfiniteForgottenContIso S.X₁ hd₁ (n + 1) (by omega)).inv

/-- **Composite-zero at `Ĥⁿ(G,A'')`** for the discrete positive Tate LES:
`Ĥⁿ(G,A) →ᵍ Ĥⁿ(G,A'') →ᵟ Ĥⁿ⁺¹(G,A')` is zero, i.e.
`tateProfiniteMap S.g n ≫ tateProfiniteδPosDisc = 0`.  After transporting the
coefficient map across the endpoint bridge this is the continuous-cochain LES
composite `Hⁿ(g) ≫ δ = 0` (`ShortComplex.ShortExact.comp_δ`). -/
-- blueprint.tex profinite-cohom:tate-les (i ≥ 1) (composite `g ≫ δ` vanishes)
theorem tateProfiniteMap_comp_δPosDisc (S : ShortComplex (Rep.{u} k G))
    (hSE : S.ShortExact) (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂)
    (hd₃ : IsDiscrete S.X₃) (n : ℤ) (hn : 1 ≤ n) :
    tateProfiniteMap S.X₂ S.X₃ S.g n ≫ tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ n hn = 0 := by
  have hij' : (ComplexShape.up ℕ).Rel n.toNat (n + 1).toNat := by
    change n.toNat + 1 = (n + 1).toNat; omega
  have nat := tateProfiniteForgottenContIso_naturality S.X₂ S.X₃ hd₂ hd₃ S.g n hn
  have h0 : (forgottenContCohomologyFunctor (k := k) (H := G) n.toNat).map S.g ≫
        ContinuousCohomology.δ hSE hd₂ n.toNat (n + 1).toNat (by omega) = 0 :=
    (map_forgottenContCochainComplex_shortExact hSE hd₂).comp_δ n.toNat (n + 1).toNat hij'
  rw [tateProfiniteδPosDisc, ← Category.assoc, nat, Category.assoc,
    ← Category.assoc ((forgottenContCohomologyFunctor (k := k) (H := G) n.toNat).map S.g),
    h0, zero_comp, comp_zero]

/-- **Composite-zero at `Ĥⁿ⁺¹(G,A')`** for the discrete positive Tate LES:
`Ĥⁿ(G,A'') →ᵟ Ĥⁿ⁺¹(G,A') →ᶠ Ĥⁿ⁺¹(G,A)` is zero, i.e.
`tateProfiniteδPosDisc ≫ tateProfiniteMap S.f (n+1) = 0`.  After transporting the
coefficient map across the endpoint bridge this is the continuous-cochain LES
composite `δ ≫ Hⁿ⁺¹(f) = 0` (`ShortComplex.ShortExact.δ_comp`). -/
-- blueprint.tex profinite-cohom:tate-les (i ≥ 1) (composite `δ ≫ f` vanishes)
theorem δPosDisc_comp_tateProfiniteMap (S : ShortComplex (Rep.{u} k G))
    (hSE : S.ShortExact) (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂)
    (hd₃ : IsDiscrete S.X₃) (n : ℤ) (hn : 1 ≤ n) :
    tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ n hn
        ≫ tateProfiniteMap S.X₁ S.X₂ S.f (n + 1) = 0 := by
  have hij' : (ComplexShape.up ℕ).Rel n.toNat (n + 1).toNat := by
    change n.toNat + 1 = (n + 1).toNat; omega
  have nat := tateProfiniteForgottenContIso_naturality S.X₁ S.X₂ hd₁ hd₂ S.f (n + 1) (by omega)
  have h0 : ContinuousCohomology.δ hSE hd₂ n.toNat (n + 1).toNat (by omega) ≫
        (forgottenContCohomologyFunctor (k := k) (H := G) (n + 1).toNat).map S.f = 0 :=
    (map_forgottenContCochainComplex_shortExact hSE hd₂).δ_comp n.toNat (n + 1).toNat hij'
  -- Move the endpoint inverse past the coefficient map.
  have nat' :
      (tateProfiniteForgottenContIso S.X₁ hd₁ (n + 1) (by omega)).inv ≫
          tateProfiniteMap S.X₁ S.X₂ S.f (n + 1) =
        (forgottenContCohomologyFunctor (k := k) (H := G) (n + 1).toNat).map S.f ≫
          (tateProfiniteForgottenContIso S.X₂ hd₂ (n + 1) (by omega)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← nat, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [tateProfiniteδPosDisc, Category.assoc, Category.assoc, nat',
    ← Category.assoc (ContinuousCohomology.δ hSE hd₂ n.toNat (n + 1).toNat (by omega)),
    h0, zero_comp, comp_zero]

/-- **Positive-range exactness at `Ĥⁿ(G,A'')` of the Tate LES, general `k`, no
finiteness** (`profinite-cohom:tate-les`, `n ≥ 1`).  For a short exact sequence
`S : 0 → A' → A → A'' → 0` of discrete `G`-modules and `n ≥ 1`, the three-term
sequence `Ĥⁿ(G,A) →ᵍ Ĥⁿ(G,A'') →ᵟ Ĥⁿ⁺¹(G,A')` is exact.

Proved by transporting the continuous-cochain LES third-node exactness
`ShortComplex.ShortExact.homology_exact₃` of
`map_forgottenContCochainComplex_shortExact` across the endpoint bridges
`tateProfiniteForgottenContIso` (the coefficient square) and the definitional
factorisation of `tateProfiniteδPosDisc` (the connecting square). -/
-- blueprint.tex profinite-cohom:tate-les / foundations:les (exactness at `Ĥⁿ(G,A'')`, n ≥ 1)
theorem tateProfiniteLES_exact₃_pos_general (S : ShortComplex (Rep.{u} k G))
    (hSE : S.ShortExact) (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂)
    (hd₃ : IsDiscrete S.X₃) (n : ℤ) (hn : 1 ≤ n) :
    (ShortComplex.mk (tateProfiniteMap S.X₂ S.X₃ S.g n)
      (tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ n hn)
      (tateProfiniteMap_comp_δPosDisc S hSE hd₁ hd₂ hd₃ n hn)).Exact := by
  have hSEc := map_forgottenContCochainComplex_shortExact hSE hd₂
  have hij' : (ComplexShape.up ℕ).Rel n.toNat (n + 1).toNat := by
    change n.toNat + 1 = (n + 1).toNat; omega
  have hsrc := hSEc.homology_exact₃ n.toNat (n + 1).toNat hij'
  -- Coefficient square (naturality of the endpoint bridge for `S.g`).
  have sqf : tateProfiniteMap S.X₂ S.X₃ S.g n ≫
        (tateProfiniteForgottenContIso S.X₃ hd₃ n hn).hom
      = (tateProfiniteForgottenContIso S.X₂ hd₂ n hn).hom ≫
        (forgottenContCohomologyFunctor (k := k) (H := G) n.toNat).map S.g :=
    tateProfiniteForgottenContIso_naturality S.X₂ S.X₃ hd₂ hd₃ S.g n hn
  -- Connecting square (definition of `tateProfiniteδPosDisc`).
  have sqg : tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ n hn ≫
        (tateProfiniteForgottenContIso S.X₁ hd₁ (n + 1) (by omega)).hom
      = (tateProfiniteForgottenContIso S.X₃ hd₃ n hn).hom ≫
        ContinuousCohomology.δ hSE hd₂ n.toNat (n + 1).toNat (by omega) := by
    rw [tateProfiniteδPosDisc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ShortComplex.exact_of_iso
    (ShortComplex.isoMk
      (tateProfiniteForgottenContIso S.X₂ hd₂ n hn)
      (tateProfiniteForgottenContIso S.X₃ hd₃ n hn)
      (tateProfiniteForgottenContIso S.X₁ hd₁ (n + 1) (by omega))
      sqf.symm sqg.symm).symm hsrc

/-- **Positive-range exactness at `Ĥⁿ⁺¹(G,A')` of the Tate LES, general `k`, no
finiteness** (`profinite-cohom:tate-les`, `n ≥ 1`).  For a short exact sequence
`S : 0 → A' → A → A'' → 0` of discrete `G`-modules and `n ≥ 1`, the three-term
sequence `Ĥⁿ(G,A'') →ᵟ Ĥⁿ⁺¹(G,A') →ᶠ Ĥⁿ⁺¹(G,A)` is exact.

Proved by transporting the continuous-cochain LES first-node exactness
`ShortComplex.ShortExact.homology_exact₁` across the endpoint bridges and the
definitional factorisation of `tateProfiniteδPosDisc`. -/
-- blueprint.tex profinite-cohom:tate-les / foundations:les (exactness at `Ĥⁿ⁺¹(G,A')`, n ≥ 1)
theorem tateProfiniteLES_exact₁_pos_general (S : ShortComplex (Rep.{u} k G))
    (hSE : S.ShortExact) (hd₁ : IsDiscrete S.X₁) (hd₂ : IsDiscrete S.X₂)
    (hd₃ : IsDiscrete S.X₃) (n : ℤ) (hn : 1 ≤ n) :
    (ShortComplex.mk (tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ n hn)
      (tateProfiniteMap S.X₁ S.X₂ S.f (n + 1))
      (δPosDisc_comp_tateProfiniteMap S hSE hd₁ hd₂ hd₃ n hn)).Exact := by
  have hSEc := map_forgottenContCochainComplex_shortExact hSE hd₂
  have hij' : (ComplexShape.up ℕ).Rel n.toNat (n + 1).toNat := by
    change n.toNat + 1 = (n + 1).toNat; omega
  have hsrc := hSEc.homology_exact₁ n.toNat (n + 1).toNat hij'
  -- Connecting square (definition of `tateProfiniteδPosDisc`).
  have sqf : tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ n hn ≫
        (tateProfiniteForgottenContIso S.X₁ hd₁ (n + 1) (by omega)).hom
      = (tateProfiniteForgottenContIso S.X₃ hd₃ n hn).hom ≫
        ContinuousCohomology.δ hSE hd₂ n.toNat (n + 1).toNat (by omega) := by
    rw [tateProfiniteδPosDisc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- Coefficient square (naturality of the endpoint bridge for `S.f`).
  have sqg : tateProfiniteMap S.X₁ S.X₂ S.f (n + 1) ≫
        (tateProfiniteForgottenContIso S.X₂ hd₂ (n + 1) (by omega)).hom
      = (tateProfiniteForgottenContIso S.X₁ hd₁ (n + 1) (by omega)).hom ≫
        (forgottenContCohomologyFunctor (k := k) (H := G) (n + 1).toNat).map S.f :=
    tateProfiniteForgottenContIso_naturality S.X₁ S.X₂ hd₁ hd₂ S.f (n + 1) (by omega)
  exact ShortComplex.exact_of_iso
    (ShortComplex.isoMk
      (tateProfiniteForgottenContIso S.X₃ hd₃ n hn)
      (tateProfiniteForgottenContIso S.X₁ hd₁ (n + 1) (by omega))
      (tateProfiniteForgottenContIso S.X₂ hd₂ (n + 1) (by omega))
      sqf.symm sqg.symm).symm hsrc

end Exact

end ContinuousCohomology
