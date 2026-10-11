/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflation

public import CFT.RepresentationTheory.Homological.ContCohomology.ClosedSubgroupColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.CupColimitCont

public import CFT.RepresentationTheory.Homological.TateCohomology.InflationRestriction

public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-!
# Part 7: continuous inflation–restriction — injectivity of inflation in degree `n`

This module states the **continuous-cohomology** form of the inflation half of
the inflation–restriction sequence (`foundations:inf-res`) needed by the
triviality reduction `cohomologicallyTrivial_fixedRep_of` (`triviality-2-3-1`).

The abstract, discrete-group five-term inflation–restriction sequence (and its
degree-`n` analogue) lives in `CFT/Foundations/InflationRestriction.lean`
(`foundations-15`, `foundations-15-3`) and is stated for Mathlib's
`groupCohomology`.  The predicate `groupCohomology.CohomologicallyTrivial`
(`CFT/Triviality/Basic.lean`), however, is stated with the **continuous**
cohomology `continuousCohomology k H n` of the closed subgroups `H` of a
profinite group `G`, applied to `ContinuousCohomology.discreteModel`.  The
abstract sequence therefore does not directly discharge the continuous predicate;
the continuous statement below is the bridge.

## Main statement

* `ContinuousCohomology.mono_continuousInf` (proved downstream in
  `ContinuousInfResExact.lean`) — for a profinite group `G`, a
  discrete `G`-module `A`, an open normal subgroup `U ⊴ G` (finite quotient
  `G ⧸ U`), and `n ≥ 1`, if the continuous cohomology `Hⁱ_cont(U, A) = 0` for
  every `1 ≤ i ≤ n-1`, then the continuous inflation
  `Hⁿ(G ⧸ U, A^U) → Hⁿ_cont(G, A)` (`continuousInf A n U`) is a monomorphism.

  Here `Hⁱ_cont(U, A)` is the continuous cohomology of the (profinite) subgroup
  `↥U` acting on the discrete model of `Rep.res U.subtype A`, matching the
  encoding used by `CohomologicallyTrivial`; and `Hⁿ(G ⧸ U, A^U)` is the
  continuous cohomology of the finite group `G ⧸ U` on the fixed module
  `A^U = fixedRepTop A U`.

`triviality-2-3-1` instantiates this with the profinite group taken to be a
closed subgroup `H ⊆ G` (so `A` becomes `Rep.res H.subtype A`) and `U` an open
normal subgroup of `H` with `H ⧸ U` a subgroup of `G ⧸ U`.

## Provenance / reuse

The proof (deferred to `triviality-2-3-1-1-1`) transports the abstract degree-`n`
inflation–restriction injectivity (`foundations:inf-res`,
`TateCohomology.fiveTermInfResHigher_exact` and its interior mono lemma) across
the continuous↔abstract comparison on the finite layers
(`isZero_continuousCohomology_discreteModel_iff`,
`isColimit_finiteLayerCocone`, the closed-subgroup colimit
`isColimit_uSideLayerCocone`), rather than reproving inflation–restriction from
scratch.

-- blueprint.tex foundations:inf-res (inflation injective in degree n, continuous form)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TopRep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- blueprint.tex foundations:inf (Def. 1.15) — reverse coefficient identification
-- The two nested `quotientToInvariants` layers and the third-isomorphism iso make
-- instance search and defeq checking heavy in this equivariance proof, so we raise
-- the heartbeat limits (as `TateCohomology.infTransCoeffIso` does for the forward
-- coefficient iso).
/-- **Reverse third-isomorphism coefficient iso.**

The coefficient identification `res ē (A^U) ≅ (A^V)^{U/V}` over `(G⧸V)/(U/V)`,
where `ē = infTransEquiv V U h : (G⧸V)/(U/V) ≃* G⧸U`.  Its underlying linear map
is `(infTransCoeffLinearEquiv A V U h).symm`, i.e. the identity on underlying
vectors of `A` (mirror of `TateCohomology.infTransCoeffIso`, oriented so its
source is `res ē (A^U)`, ready to feed `groupCohomology.map ē`). -/
noncomputable def revCoeffIso (A : Rep.{u, u, u} k G) {V U : Subgroup G}
    [V.Normal] [U.Normal] (h : V ≤ U) :
    Rep.res (QuotientGroup.quotientQuotientEquivQuotient V U h).toMonoidHom
        (Rep.quotientToInvariants A U) ≅
      (Rep.quotientToInvariants A V).quotientToInvariants (TateCohomology.quotOfQuot V U) :=
  Rep.mkIso <| Representation.Equiv.mk
    (TateCohomology.infTransCoeffLinearEquiv A V U h).symm <| by
    intro g
    refine QuotientGroup.induction_on g fun x => ?_
    refine QuotientGroup.induction_on x fun a => ?_
    ext y
    have he : (QuotientGroup.quotientQuotientEquivQuotient V U h)
        (((a : G ⧸ V) : (G ⧸ V) ⧸ TateCohomology.quotOfQuot V U)) = (a : G ⧸ U) := by
      rw [← QuotientGroup.quotientQuotientEquivQuotient_symm_mk V U h a,
        MulEquiv.apply_symm_apply]
    simp [TateCohomology.infTransCoeffLinearEquiv, Rep.quotientToInvariants, he,
      Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
      LinearMap.coe_restrict_apply]

-- Transparent wrapper: `Rep.mkIso (Representation.Equiv.mk (infTransCoeffLinearEquiv …).symm _)`,
-- the mirror of `TateCohomology.infTransCoeffIso` (tagged for the same reason, see
-- `dashboard/definitions/TateCohomology.infTransCoeffIso.json`); tagging it keeps the
-- `ext v; rfl` steps of its consumers free of transparency seams (PORT_STANDARD §2).
attribute [implicit_reducible] revCoeffIso

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **The `ε'` bridge between finite-layer and abstract inflation.** For open normal `V ≤ U`,
the discrete finite-layer inflation `inflationMap A h n : Hⁿ(G ⧸ U, A^U) ⟶ Hⁿ(G ⧸ V, A^V)`
factors as an isomorphism `ε'` followed by the abstract inflation `inf (A^V) (U/V) n`:
`ε'` is `groupCohomology.map` along the third-isomorphism-theorem equivalence
`(G⧸V)/(U/V) ≃* G⧸U` and the coefficient iso `revCoeffIso`, with inverse induced by
`infTransCoeffIso`. Shared by `mono_inflationMap` and `isIso_inflationMap_one`. -/
theorem exists_iso_comp_inf_eq_inflationMap (A : Rep.{u, u, u} k G) (n : ℕ)
    {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G)) :
    ∃ ε' : groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) n ≅
        groupCohomology ((Rep.quotientToInvariants A (V : Subgroup G)).quotientToInvariants
          (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G))) n,
      ε'.hom ≫ TateCohomology.inf (Rep.quotientToInvariants A (V : Subgroup G))
          (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) n
        = inflationMap (A := A) h n := by
  set B := Rep.quotientToInvariants A (V : Subgroup G) with hB
  set K := TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G) with hKdef
  set e := QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G) h
    with hedef
  set φ := (TateCohomology.infTransCoeffIso A (V : Subgroup G) (U : Subgroup G) h).hom
    with hφ
  set ψ := (revCoeffIso A h).hom with hψ
  set ε := groupCohomology.map e.symm.toMonoidHom φ n with hε
  set ε' := groupCohomology.map e.toMonoidHom ψ n with hε'
  have hid1 : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id (G ⧸ (U : Subgroup G)) := by
    ext x; simp
  have hid2 : e.symm.toMonoidHom.comp e.toMonoidHom
      = MonoidHom.id ((G ⧸ (V : Subgroup G)) ⧸ K) := by
    ext x; simp
  have hεε' : ε ≫ ε' = 𝟙 _ := by
    rw [hε, hε', ← groupCohomology.map_comp]
    refine Eq.trans (groupCohomology.map_congr (ψ := 𝟙 _) hid2 ?_ n)
      (groupCohomology.map_id (B := B.quotientToInvariants K) (n := n))
    ext v; rfl
  have hε'ε : ε' ≫ ε = 𝟙 _ := by
    rw [hε, hε', ← groupCohomology.map_comp]
    refine Eq.trans (groupCohomology.map_congr (ψ := 𝟙 _) hid1 ?_ n)
      (groupCohomology.map_id (B := Rep.quotientToInvariants A (U : Subgroup G)) (n := n))
    ext v; rfl
  refine ⟨⟨ε', ε, hε'ε, hεε'⟩, ?_⟩
  change ε' ≫ TateCohomology.inf B K n = inflationMap (A := A) h n
  rw [hε', TateCohomology.inf, inflationMap, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ n
  · ext x
    simp only [e, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, QuotientGroup.map_mk,
      MonoidHom.id_apply, QuotientGroup.mk'_apply,
      QuotientGroup.quotientQuotientEquivQuotient]
    exact QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk
      (V : Subgroup G) (U : Subgroup G) h x
  · ext v; rfl

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **Finite-layer transition inflation is Mono (discrete form).**

For open normal `V ≤ U` of the profinite group `G` and `n ≥ 1`, the *discrete*
finite-layer inflation `inflationMap A h n : Hⁿ(G ⧸ U, A^U) ⟶ Hⁿ(G ⧸ V, A^V)`
(`FiniteLayers.lean`) is a monomorphism, given the intermediate vanishing of the
finite cohomology of the normal subgroup `U/V ⊴ G/V` with coefficients `A^V`,
in the exact shape consumed by `TateCohomology.infResComplexHigher_mono`.

`G ⧸ V` is finite with normal subgroup `U/V := Subgroup.map (mk' V) U`, whose
quotient `(G⧸V)/(U/V)` identifies with `G ⧸ U` (third isomorphism theorem) and
`(A^V)^{U/V} ≅ A^U`.  Under those identifications `inflationMap A h n` is the
abstract inflation `inf (A^V) (U/V) n` (up to the cohomology iso `ε'` induced by
`revCoeffIso`) whose degree-`n` injectivity is
`TateCohomology.infResComplexHigher_mono` (`foundations:inf-res`); Mono
transports along `ε'`. -/
-- blueprint.tex foundations:inf-res (finite-layer inflation injective, discrete form)
theorem mono_inflationMap (A : Rep.{u, u, u} k G) (n : ℕ) (hn : 1 ≤ n)
    {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G))
    (hvanish : ∀ i : ℕ, 1 ≤ i → i ≤ n - 1 →
      IsZero (groupCohomology (Rep.res
        (Subgroup.map (QuotientGroup.mk' (V : Subgroup G)) (U : Subgroup G)).subtype
        (Rep.quotientToInvariants A (V : Subgroup G))) i)) :
    Mono (inflationMap (A := A) h n) := by
  obtain ⟨ε', hmain⟩ := exists_iso_comp_inf_eq_inflationMap A n h
  have : Mono (TateCohomology.inf (Rep.quotientToInvariants A (V : Subgroup G))
      (TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G)) n) :=
    TateCohomology.infResComplexHigher_mono _ _ n hn hvanish
  rw [← hmain]
  infer_instance

omit [TopologicalSpace k] [DiscreteTopology k] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **Finite-layer transition inflation is an isomorphism in degree `1` from
vanishing of `H¹` of the normal subgroup.**

For open normal `V ≤ U` of the profinite group `G`, the *discrete* finite-layer
inflation `inflationMap A h 1 : H¹(G ⧸ U, A^U) ⟶ H¹(G ⧸ V, A^V)`
(`FiniteLayers.lean`) is an isomorphism, given that the finite cohomology
`H¹(U/V, A^V)` of the normal subgroup `U/V ⊴ G/V` with coefficients `A^V`
vanishes.

Proof route: as in `mono_inflationMap`, `inflationMap A h 1` factors as
`ε' ≫ inf (A^V) (U/V) 1` with `ε'` an isomorphism (third-isomorphism-theorem and
coefficient identifications).  The abstract inflation `inf (A^V) (U/V) 1` is the
leftmost map `(H1InfRes (A^V) (U/V)).f` of the five-term inflation–restriction
sequence (`foundations:inf-res`); it is always a monomorphism
(`groupCohomology`'s `Mono` instance), and it is an epimorphism because the
sequence is exact (`H1InfRes_exact`) and its restriction target
`H¹(U/V, A^V)` vanishes (so the restriction map is zero,
`ShortComplex.exact_iff_epi`).  Mono + Epi in the balanced abelian category
`ModuleCat k` gives `IsIso`, which transports along the iso `ε'`. -/
-- blueprint.tex foundations:inf-res (finite-layer inflation iso in degree 1 from
-- H¹ vanishing of the normal subgroup)
theorem isIso_inflationMap_one (A : Rep.{u, u, u} k G)
    {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G))
    (hvanish : IsZero (groupCohomology (Rep.res
        (Subgroup.map (QuotientGroup.mk' (V : Subgroup G)) (U : Subgroup G)).subtype
        (Rep.quotientToInvariants A (V : Subgroup G))) 1)) :
    IsIso (inflationMap (A := A) h 1) := by
  set B := Rep.quotientToInvariants A (V : Subgroup G) with hB
  set K := TateCohomology.quotOfQuot (V : Subgroup G) (U : Subgroup G) with hKdef
  -- The abstract inflation `inf B K 1 = (H1InfRes B K).f` is an isomorphism.
  have hz : IsZero (groupCohomology.H1InfRes B K).X₃ := hvanish
  have hg0 : (groupCohomology.H1InfRes B K).g = 0 := hz.eq_of_tgt _ 0
  have : Epi (groupCohomology.H1InfRes B K).f :=
    (ShortComplex.exact_iff_epi _ hg0).1 (groupCohomology.H1InfRes_exact B K)
  have : IsIso (groupCohomology.H1InfRes B K).f := isIso_of_mono_of_epi _
  have : IsIso (TateCohomology.inf B K 1) := this
  -- Transport along the `ε'` bridge.
  obtain ⟨ε', hmain⟩ := exists_iso_comp_inf_eq_inflationMap A 1 h
  rw [← hmain]
  infer_instance

/-- **Transport of finite-layer inflation Mono from discrete to continuous.**

The *continuous* finite-layer inflation `continuousInflationMap (discreteModel A) n h` and the
*discrete* `inflationMap A h n` are intertwined by the per-layer continuous =
discrete cohomology identification `contLayerIso` (`CupColimitCont.lean`,
`contLayerIso_inflation_intertwine`).  Since `contLayerIso` is an isomorphism and
the forgetful functor `TopModuleCat k ⥤ ModuleCat k` is faithful (hence reflects
monomorphisms), `Mono (inflationMap A h n)` transports to
`Mono (continuousInflationMap (discreteModel A) n h)`. -/
-- blueprint.tex foundations:inf-res / profinite-cohom:colim (transport of inflation mono)
theorem mono_continuousInflationMap_of_mono (A : Rep.{u, u, u} k G) (n : ℕ)
    {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G))
    (hmono : Mono (inflationMap (A := A) h n)) :
    Mono (continuousInflationMap (discreteModel A) n h) := by
  -- Morphism `op U ⟶ op V` in the opposite poset of open normal subgroups.
  let f : (Opposite.op U) ⟶ (Opposite.op V) := (homOfLE (show V ≤ U from h)).op
  -- The pointwise change-of-group intertwining, assembled into a morphism identity.
  have key : (contLayerIso A (Opposite.op U) n).hom ≫ (finiteLayerSystem A n).map f
      = (forgetTopModuleCat k).map ((finiteLayerSystemCont A n).map f)
          ≫ (contLayerIso A (Opposite.op V) n).hom := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun a => ?_
    change ((finiteLayerSystem A n).map f).hom ((contLayerIso A (Opposite.op U) n).hom.hom a)
        = (contLayerIso A (Opposite.op V) n).hom.hom
            (((forgetTopModuleCat k).map ((finiteLayerSystemCont A n).map f)).hom a)
    exact contLayerIso_inflation_intertwine A n f a
  -- Solve `key` for the forgotten continuous transition map.
  have heq : (forgetTopModuleCat k).map ((finiteLayerSystemCont A n).map f)
      = (contLayerIso A (Opposite.op U) n).hom ≫ (finiteLayerSystem A n).map f
          ≫ (contLayerIso A (Opposite.op V) n).inv := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).mpr key.symm
  -- `(finiteLayerSystem A n).map f` is definitionally `inflationMap A h n`, hence Mono.
  have : Mono ((finiteLayerSystem A n).map f) := hmono
  -- Faithful forgetful functor reflects monos; the forgotten map is iso ∘ mono ∘ iso.
  suffices hforget : Mono ((forgetTopModuleCat k).map ((finiteLayerSystemCont A n).map f)) by
    exact (forgetTopModuleCat k).mono_of_mono_map hforget
  rw [heq]
  infer_instance

/-- **Finite-layer continuous inflation transition is Mono in degree `n`**
(`triviality-2-3-1-1-1-1`).

For open normal `V ≤ U` of the profinite group `G` and `n ≥ 1`, the continuous
finite-layer inflation `continuousInflationMap (discreteModel A) n h : Hⁿ_cont(G⧸U, A^U) ⟶
Hⁿ_cont(G⧸V, A^V)` is a monomorphism, given the intermediate vanishing of the
finite cohomology of `U/V ⊴ G/V` with coefficients `A^V` (in the shape consumed
by `infResComplexHigher_mono`).

Proof: transport the discrete `mono_inflationMap` across the layer identification
`contLayerIso` via `mono_continuousInflationMap_of_mono`. Cite
`foundations:inf-res`. -/
-- blueprint.tex foundations:inf-res (finite-layer inflation injective, continuous form)
theorem mono_continuousInflationMap (A : Rep.{u, u, u} k G) (n : ℕ) (hn : 1 ≤ n)
    {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G))
    (hvanish : ∀ i : ℕ, 1 ≤ i → i ≤ n - 1 →
      IsZero (groupCohomology (Rep.res
        (Subgroup.map (QuotientGroup.mk' (V : Subgroup G)) (U : Subgroup G)).subtype
        (Rep.quotientToInvariants A (V : Subgroup G))) i)) :
    Mono (continuousInflationMap (discreteModel A) n h) :=
  mono_continuousInflationMap_of_mono A n h (mono_inflationMap A n hn h hvanish)

/-- **Filtered-colimit-leg mono criterion for `continuousInf`**
(`triviality-2-3-1-1-1-2-1`).

For a profinite group `G` and a *discrete* `G`-module `A`, the canonical
continuous inflation leg `continuousInf A n U : Hⁿ_cont(G ⧸ U, A^U) ⟶ Hⁿ_cont(G, A)`
is a monomorphism as soon as every finite-layer transition
`continuousInflationMap A n (h : V ≤ U)` out of `U` (`V` open normal, `V ≤ U`)
is a monomorphism.

Proof route (`profinite-cohom:colim`): `continuousInf A n U` is the leg at
`Opposite.op U` of the filtered-colimit cocone `finiteLayerCocone A n`
(`FiniteLayerCocone.lean`), whose forgetful image in `ModuleCat k` is a colimit
by `isColimit_forget_finiteLayerCocone`. The forgetful functor
`forgetTopModuleCat k` is faithful, hence reflects monomorphisms; and in
`ModuleCat k` a morphism is mono iff injective. Injectivity of the leg is the
standard filtered-colimit fact (`IsColimit.eq_iff'`): if two elements at `U`
have equal image in the colimit, some transition out of `U` (to a `V ≤ U` in
the filtered index) already identifies them; a mono transition then forces them
equal. -/
-- blueprint.tex profinite-cohom:colim (filtered-colimit leg mono from transition monos)
theorem mono_continuousInf_of_transition_mono (A : Rep.{u, u, u} k G)
    (U : OpenNormalSubgroup G) (n : ℕ) (hA : IsDiscrete A)
    (hmono : ∀ (V : OpenNormalSubgroup G) (h : (V : Subgroup G) ≤ (U : Subgroup G)),
        Mono (continuousInflationMap (discreteModel A) n h)) :
    Mono (continuousInf (discreteModel A) n (U : Subgroup G)) := by
  -- The forgotten finite-layer cocone is a colimit in `ModuleCat k`.
  obtain ⟨hcol⟩ := isColimit_forget_finiteLayerCocone A hA n
  -- Faithful forgetful functor reflects monos: reduce to `ModuleCat k`.
  apply (forgetTopModuleCat k).mono_of_mono_map
    (f := continuousInf (discreteModel A) n (U : Subgroup G))
  -- In `ModuleCat k`, mono ⟺ injective; and the forgotten leg is the colimit
  -- cocone leg at `Opposite.op U`.
  rw [ModuleCat.mono_iff_injective]
  intro x y hxy
  -- Reinterpret the leg equality as an equality of colimit-cocone legs.
  have hxy' : ((forgetTopModuleCat k).mapCocone (finiteLayerCocone A n)).ι.app
        (Opposite.op U) x
      = ((forgetTopModuleCat k).mapCocone (finiteLayerCocone A n)).ι.app
        (Opposite.op U) y := hxy
  -- Filtered-colimit identification: some transition out of `U` equates `x`, `y`.
  have : IsFilteredOrEmpty ((OpenNormalSubgroup G)ᵒᵖ) := inferInstance
  have : PreservesFilteredColimits (forget (ModuleCat k)) := inferInstance
  obtain ⟨j, f, hf⟩ := (hcol.eq_iff' x y).mp hxy'
  -- `f : op U ⟶ j` in `(OpenNormalSubgroup G)ᵒᵖ`, i.e. `j.unop ≤ U`.
  have h : (j.unop : Subgroup G) ≤ (U : Subgroup G) := fun _ hx => (leOfHom f.unop) hx
  -- The transition is `continuousInflationMap (discreteModel A) n h`, mono by hypothesis; forget
  -- it into `ModuleCat k` (forgetful preserves monos) and read off injectivity.
  have : Mono (continuousInflationMap (discreteModel A) n h) := hmono j.unop h
  have : (forgetTopModuleCat k).PreservesMonomorphisms := inferInstance
  have : Mono ((finiteLayerSystemCont A n ⋙ forgetTopModuleCat k).map f) := by
    have hfm : (finiteLayerSystemCont A n).map f =
        continuousInflationMap (discreteModel A) n h := rfl
    rw [Functor.comp_map, hfm]
    exact Functor.map_mono (forgetTopModuleCat k) (continuousInflationMap (discreteModel A) n h)
  exact (ModuleCat.mono_iff_injective _).mp this hf

-- **Injectivity of continuous inflation in degree `n`** (`foundations:inf-res`,
-- continuous form; the piece `triviality-2-3-1` consumes).
--
-- The statement `Mono (continuousInf (discreteModel A) n (U : Subgroup G))` is proved as
-- `ContinuousCohomology.mono_continuousInf` in
-- `CFT/ProfiniteCohomology/ContinuousInfResExact.lean` (task
-- `triviality-2-3-1-1-1`): its proof needs the continuous inflation–restriction
-- exact-sequence machinery (`continuousInfResShortComplex`,
-- `layerInfResDiagramColimIso`, `mono_forget_continuousInf_infRes`), which is
-- built in that downstream file — the import direction
-- (`ContinuousInfResExact` imports this file) forbids stating it here.  It is
-- deliberately *not* re-declared as a `sorry` in this file: a duplicate
-- forward-declaration cannot be discharged without an import cycle.

end ContinuousCohomology
