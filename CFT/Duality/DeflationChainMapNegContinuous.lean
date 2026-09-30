/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.DeflationChainMapNeg

/-!
# Duality — term-level continuity of the negative-degree deflation term map

This module discharges task `dual-3-2-2-2-2-1`: the negative-degree deflation
term map `(deflNegTermMap A C hVU n).hom` of
`CFT/Duality/DeflationChainMapNeg.lean` is continuous for the `termTopology`
structures of `CFT/Duality/FiniteLayerCompact.lean`.

The proof follows the pattern of `termTopology_continuous_chain_d`: both
`termTopology` structures at `-(n+1)` are the induced product/`Finsupp`
topologies transported through `Finsupp.addEquivFunOnFinite`, so continuity into
the codomain reduces to each coordinate `t : Fin n → G ⧸ U`.  The term map is
`(groupHomology.chainsMap (deflProj hVU) (deflCoeffNeg A C hVU)).f n`, so on a
basis vector `single g a` it produces `single (deflProj ∘ g) (deflCoeffNeg.hom a)`
(`groupHomology.chainsMap_f_single`).  Each coordinate is therefore a finite sum
of continuous singleton contributions, using:

* the continuous coordinate evaluations `x ↦ x g` (through
  `continuous_induced_dom` and `continuous_apply`);
* the coefficient-level continuity of `(deflCoeffNeg A C hVU).hom` for the
  `coeffTopology` structures (`coeffTopology_continuous_deflCoeffNeg`).
-/

open CategoryTheory Finsupp Rep Representation CFT.ProfiniteCohomology CFT.ClassFormations
  CFT.Foundations

namespace CFT.Duality

universe u

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hlc : IsLevelCompact (homRep A C))
  {V U : OpenNormalSubgroup G}
  (hVU : (V : Subgroup G) ≤ (U : Subgroup G))
  [Finite (G ⧸ (V : Subgroup G))] [Finite (G ⧸ (U : Subgroup G))]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Module.Finite ℤ A]
    [Finite (G ⧸ (U : Subgroup G))] in
/-- **Coefficient-level continuity of the folded deflation coefficient morphism**
(`dual-3-2-2-2-2-1`, coefficient step).  The underlying map of `deflCoeffNeg`,
`coeffM V = Hom(A,C)^V → coeffM U = Hom(A,C)^U`, is the folded coefficient norm
`N_{U/V} = ∑_{τ ∈ U/V} ρ(τ)` composed with the coinvariant projection and the
identity-on-underlying third-isomorphism transport; it is continuous for the
compact `coeffTopology` structures because it is a finite sum of continuous
coefficient actions (`coeffTopology_continuous_rho` / `hlc.continuous_sigmaMap`).

Proof deferred to `dual-3-2-2-2-2-1-1`. -/
-- blueprint.tex profinite-cohom:deflation — continuity of the folded coefficient norm
theorem coeffTopology_continuous_deflCoeffNeg :
    @Continuous _ _ (coeffTopology A C hlc V) (coeffTopology A C hlc U)
      ⇑(deflCoeffNeg A C hVU).hom := by
  classical
  have : Fintype (quotOfQuot (V : Subgroup G) (U : Subgroup G)) := Fintype.ofFinite _
  -- Fix the compact-Hausdorff coefficient topologies as ambient instances.
  let tV : TopologicalSpace (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) :=
    coeffTopology A C hlc V
  let tU : TopologicalSpace (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) :=
    coeffTopology A C hlc U
  have : IsTopologicalAddGroup (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) :=
    coeffTopology_topologicalAddGroup A C hlc V
  have : CompactSpace (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)) :=
    coeffTopology_compactSpace A C hlc U
  have : T2Space (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) :=
    coeffTopology_t2Space A C hlc V
  let : Module ℤ (↑(Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) :=
    (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).hV2
  let : Module ℤ (↑(Rep.quotientToInvariants (homRep A C) (U : Subgroup G))) :=
    (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)).hV2
  let : Module ℤ (↑((Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).quotientToInvariants
      (quotOfQuot (V : Subgroup G) (U : Subgroup G)))) :=
    ((Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).quotientToInvariants
      (quotOfQuot (V : Subgroup G) (U : Subgroup G))).hV2
  let : Module ℤ (↑((Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).quotientToCoinvariants
      (quotOfQuot (V : Subgroup G) (U : Subgroup G)))) :=
    ((Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).quotientToCoinvariants
      (quotOfQuot (V : Subgroup G) (U : Subgroup G))).hV2
  -- The inclusion `ι : C^U → C^V`, `a ↦ ρ(1) a = a` (σ = 1, available since `V ≤ U`);
  -- continuous by `continuous_sigmaMap`.
  have hισ : ∀ v : G, v ∈ V.toOpenSubgroup →
      (1 : G)⁻¹ * v * (1 : G) ∈ U.toOpenSubgroup := by
    intro v hv
    have : v ∈ (V : Subgroup G) := hv
    have : v ∈ (U : Subgroup G) := hVU this
    simpa using this
  set ι := sigmaMap (homRep A C) (U := U.toOpenSubgroup) (V := V.toOpenSubgroup)
    (1 : G) hισ with hιdef
  have hιcont : @Continuous _ _ (coeffTopology A C hlc U) (coeffTopology A C hlc V) ⇑ι :=
    hlc.continuous_sigmaMap U.toOpenSubgroup V.toOpenSubgroup (1 : G) hισ
  -- `ι` is the identity on underlying vectors, hence injective.
  have hιcoe : ∀ a : (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)),
      ((ι a : (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) : homRep A C)
        = ((a : (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))) : homRep A C) := by
    intro a
    rw [hιdef, sigmaMap_apply, map_one]; rfl
  have hιinj : Function.Injective ⇑ι := by
    intro a b hab
    apply Subtype.ext
    have := congrArg
        (fun z => ((z : (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) : homRep A C)) hab
    rw [hιcoe, hιcoe] at this
    exact this
  -- `ι` is a closed embedding (continuous injection, compact domain, Hausdorff codomain).
  have hemb : Topology.IsEmbedding ⇑ι :=
    (hιcont.isClosedEmbedding hιinj).isEmbedding
  -- Reduce continuity of `f` to continuity of `ι ∘ f` through the embedding.
  refine (hemb.continuous_iff).mpr ?_
  -- `ι ∘ f = N_{U/V} = normEndo`; a finite sum of continuous coefficient actions.
  have hcompose : ⇑ι ∘ ⇑(deflCoeffNeg A C hVU).hom
      = fun x => normEndo (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
          (quotOfQuot (V : Subgroup G) (U : Subgroup G)) x := by
    funext x
    apply Subtype.ext
    -- underlying vectors: `ι (f x) = f x`, and `f x = normEndo x` on underlying vectors.
    rw [Function.comp_apply, hιcoe]
    -- The following mirrors `deflCoeffNeg_norm_mapsTo_ker`'s `hT`/`hunf` unfolding.
    have hT : ∀ (z : ((Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).quotientToInvariants
          (quotOfQuot (V : Subgroup G) (U : Subgroup G))).V),
        (((deflCoeffThird A C hVU).hom.toLinearMap z :
            (Rep.res (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G)
                hVU).toMonoidHom
              (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).V) : homRep A C)
          = ((z.1 : (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).V) : homRep A C) := by
      have hEqid : ∀ {W : Rep ℤ ((G ⧸ (V : Subgroup G)) ⧸
            quotOfQuot (V : Subgroup G) (U : Subgroup G))}
          (h : (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).quotientToInvariants
              (quotOfQuot (V : Subgroup G) (U : Subgroup G)) = W)
          (z' : ((Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).quotientToInvariants
              (quotOfQuot (V : Subgroup G) (U : Subgroup G))).V),
          HEq ((Hom.hom (eqToHom h)) z') z' := by
        rintro W rfl z'; rfl
      intro z
      rw [deflCoeffThird, Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
        resMap_hom_toLinearMap]
      simp only [infTransCoeffIso, Rep.mkIso_hom_hom_toLinearMap,
        Representation.IntertwiningMap.coe_toLinearMap]
      exact congrArg (fun w => ((infTransCoeffLinearEquiv (homRep A C)
          (V : Subgroup G) (U : Subgroup G) hVU w :
          (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)).V) : homRep A C))
              (eq_of_heq (hEqid _ z))
    have hE : ∀ {φ : (G ⧸ (V : Subgroup G)) →* G ⧸ (U : Subgroup G)}
        (hh : (QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G)
            hVU).toMonoidHom.comp
            (QuotientGroup.mk' (quotOfQuot (V : Subgroup G) (U : Subgroup G))) = φ)
        (z : (Rep.res
            ((QuotientGroup.quotientQuotientEquivQuotient (V : Subgroup G) (U : Subgroup G)
                hVU).toMonoidHom.comp
            (QuotientGroup.mk' (quotOfQuot (V : Subgroup G) (U : Subgroup G))))
            (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).V),
        ((((eqToHom (congrArg
              (fun m => (Rep.resFunctor m).obj
                  (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)))
              hh)).hom.toLinearMap z :
            (Rep.res φ (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).V)) : homRep A C)
          = ((z : (Rep.quotientToInvariants (homRep A C) (U : Subgroup G)).V) : homRep A C) := by
      rintro φ rfl z; rfl
    rw [show ((deflCoeffNeg A C hVU).hom x :
          (Rep.res (deflProj hVU) (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).V)
        = (deflCoeffNeg A C hVU).hom.toLinearMap x from rfl, deflCoeffNeg]
    rw [Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
      hE (infTransEquiv_comp_mk'_eq_deflProj hVU)]
    erw [Rep.hom_comp_toLinearMap]
    rw [LinearMap.comp_apply]
    erw [resMap_hom_toLinearMap]
    rw [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, hT]
    rw [show ((Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).toCoinvariantsMkQ
          (quotOfQuot (V : Subgroup G) (U : Subgroup G))).hom.toLinearMap x
        = Coinvariants.mk _ x from rfl, coeffNorm_hom_apply_mk]
    -- [Finite migration] under `Fintype.ofFinite` the two `Fintype` instances coincide,
    -- so the former `congrArg _ (Subsingleton.elim _ _)` step is now definitionally closed.
  rw [hcompose]
  -- [Finite migration] pin the coset Fintype to `ofFinite` BEFORE stating `hsum`, so the
  -- RHS sum in `hsum`'s type and `normEndo_apply`'s sum share one instance (Fintype is
  -- data; a body-level letI leaves the statement's sum on the ambient instance — playbook (i)).
  let : Fintype ↥(quotOfQuot (V : Subgroup G) (U : Subgroup G)) := Fintype.ofFinite _
  -- `normEndo = ∑_{τ ∈ U/V} ρ(τ)`, a finite sum of continuous coefficient actions.
  have hsum : (fun x => normEndo (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
        (quotOfQuot (V : Subgroup G) (U : Subgroup G)) x)
      = fun x => ∑ τ : quotOfQuot (V : Subgroup G) (U : Subgroup G),
          (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)).ρ
            (τ : G ⧸ (V : Subgroup G)) x := by
    funext x; rw [normEndo_apply]
  rw [hsum]
  exact continuous_finsetSum _ (fun τ _ =>
    coeffTopology_continuous_rho A C hlc V (τ : G ⧸ (V : Subgroup G)))

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Term-level continuity of the negative-degree deflation term map**
(`dual-3-2-2-2-2-1`).  `(deflNegTermMap A C hVU n).hom` is continuous for the
`termTopology` structures at degree `-(n+1)`. -/
-- blueprint.tex profinite-cohom:deflation — term-level continuity of deflNegTermMap
theorem termTopology_continuous_deflNegTermMap (n : ℕ) :
    @Continuous _ _ (termTopology A C hlc V (-(n + 1 : ℤ)))
      (termTopology A C hlc U (-(n + 1 : ℤ)))
      ⇑(deflNegTermMap A C hVU n).hom := by
  classical
  let τMV : TopologicalSpace ((Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) :=
    coeffTopology A C hlc V
  let τMU : TopologicalSpace ((Rep.quotientToInvariants (homRep A C) (U : Subgroup G))) :=
    coeffTopology A C hlc U
  have : IsTopologicalAddGroup ((Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) :=
    coeffTopology_topologicalAddGroup A C hlc V
  have : IsTopologicalAddGroup ((Rep.quotientToInvariants (homRep A C) (U : Subgroup G))) :=
    coeffTopology_topologicalAddGroup A C hlc U
  let tDomX : TopologicalSpace
      ((tateComplex (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))).X (-(n + 1 : ℤ))) :=
    termTopology A C hlc V (-(n + 1 : ℤ))
  let tCodX : TopologicalSpace
      ((tateComplex (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))).X (-(n + 1 : ℤ))) :=
    termTopology A C hlc U (-(n + 1 : ℤ))
  let tDom : TopologicalSpace
      ((Fin n → (G ⧸ (V : Subgroup G))) →₀
          (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) :=
    termTopology A C hlc V (-(n + 1 : ℤ))
  let tCod : TopologicalSpace
      ((Fin n → (G ⧸ (U : Subgroup G))) →₀
          (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))) :=
    termTopology A C hlc U (-(n + 1 : ℤ))
  -- The two `Finsupp` term topologies are (definitionally) the induced product topologies.
  set eD : ((Fin n → (G ⧸ (V : Subgroup G))) →₀
      (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) ≃+
      ((Fin n → (G ⧸ (V : Subgroup G))) →
        (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) :=
    Finsupp.addEquivFunOnFinite with hEDdef
  set eC : ((Fin n → (G ⧸ (U : Subgroup G))) →₀
      (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))) ≃+
      ((Fin n → (G ⧸ (U : Subgroup G))) →
        (Rep.quotientToInvariants (homRep A C) (U : Subgroup G))) :=
    Finsupp.addEquivFunOnFinite with hECdef
  have hDomEq : termTopology A C hlc V (-(n + 1 : ℤ))
      = TopologicalSpace.induced eD Pi.topologicalSpace := rfl
  have hCodEq : termTopology A C hlc U (-(n + 1 : ℤ))
      = TopologicalSpace.induced eC Pi.topologicalSpace := rfl
  -- Coordinate evaluations `x ↦ x g` on the induced domain topology are continuous.
  have hDomEval : ∀ g : Fin n → (G ⧸ (V : Subgroup G)),
      @Continuous _ _ (termTopology A C hlc V (-(n + 1 : ℤ))) τMV
        (fun x : (Fin n → (G ⧸ (V : Subgroup G))) →₀
            (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) =>
          x g) := by
    intro g
    have he : @Continuous _ _ (termTopology A C hlc V (-(n + 1 : ℤ)))
        Pi.topologicalSpace (⇑eD) := by
      rw [hDomEq]; exact continuous_induced_dom
    exact (continuous_apply g).comp he
  -- Continuity into the induced codomain reduces to each coordinate `t`.
  rw [hCodEq]
  refine continuous_induced_rng.mpr (continuous_pi (fun t => ?_))
  -- Reduce coordinate `t` of the image to a finite sum of singleton contributions.
  have hcoord : (fun x : (Fin n → (G ⧸ (V : Subgroup G))) →₀
        (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) =>
        (eC ((deflNegTermMap A C hVU n).hom x)) t)
      = fun x => ∑ g : Fin n → (G ⧸ (V : Subgroup G)),
          (eC ((deflNegTermMap A C hVU n).hom (Finsupp.single g (x g)))) t := by
    funext x
    -- BUMP (A.1, translation 4): `rw [map_sum]` no longer matches — the sum is typed at the
    -- `Finsupp` carrier while `(deflNegTermMap …).hom` lives on the `tateComplex` term, and
    -- the two `AddCommMonoid` instances unify only at `default`; state both steps as terms.
    have h1 : (deflNegTermMap A C hVU n).hom x
        = (deflNegTermMap A C hVU n).hom (∑ g, Finsupp.single g (x g)) :=
      congrArg _ (Finsupp.univ_sum_single x).symm
    have h2 : (deflNegTermMap A C hVU n).hom (∑ g, Finsupp.single g (x g))
        = ∑ g, (deflNegTermMap A C hVU n).hom (Finsupp.single g (x g)) :=
      map_sum _ _ _
    rw [hECdef]
    exact (congrArg (fun y => addEquivFunOnFinite y t) (h1.trans h2)).trans
      ((congrFun (map_sum addEquivFunOnFinite
        (fun g => (deflNegTermMap A C hVU n).hom (Finsupp.single g (x g)))
        Finset.univ) t).trans (Finset.sum_apply t Finset.univ _))
  refine Continuous.congr ?_ (fun x => (congrFun hcoord x).symm)
  refine continuous_finsetSum Finset.univ (fun g _ => ?_)
  -- `chainsMap_f_single`: `single g a ↦ single (deflProj ∘ g) (deflCoeffNeg.hom a)`.
  have key : ∀ a : (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)),
      (deflNegTermMap A C hVU n).hom (Finsupp.single g a)
        = Finsupp.single (deflProj hVU ∘ g) ((deflCoeffNeg A C hVU).hom a) :=
    fun a => groupHomology.chainsMap_f_single
      (f := deflProj hVU) (φ := deflCoeffNeg A C hVU) n g a
  simp only [key]
  change @Continuous _ _ (termTopology A C hlc V (-(n + 1 : ℤ))) _
    (fun x : (Fin n → (G ⧸ (V : Subgroup G))) →₀
        (Rep.quotientToInvariants (homRep A C) (V : Subgroup G)) =>
      (Finsupp.single (deflProj hVU ∘ g) ((deflCoeffNeg A C hVU).hom (x g))) t)
  simp only [Finsupp.single_apply]
  by_cases h : (deflProj hVU ∘ g) = t
  · simp only [h, ↓reduceIte]
    exact (coeffTopology_continuous_deflCoeffNeg A C hlc hVU).comp (hDomEval g)
  · simp only [h, ↓reduceIte]; exact continuous_const

end CFT.Duality
