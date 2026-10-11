/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.CupColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteGroupCohomology


/-!
# Part 7: transporting the diagonal layer cups onto the continuous layer system

This module is the **second half of the continuous/discrete bridge** for clause
(d) of `blueprint.tex \label{profinite-cohom:functor-limit}` /
`\label{profinite-cohom:colim}`.

The profinite cup product lives on **continuous** cohomology
`Hᵖ_cont(G, A)`, whose finite layers are the *continuous* cohomology objects
`finiteLayerSystemCont A p` (valued in `TopModuleCat k`, `Colimit.lean`). The
diagonal layer cups already landed — `finiteLayerCup` and its inflation
compatibility `finiteLayerCup_naturality` (`CupColimit.lean`) — live on the
*discrete* `groupCohomology (Rep.quotientToInvariants A U) p` layers (`finiteLayerSystem A p`,
`FiniteLayers.lean`).

Using the finite-group continuous = discrete cohomology identification
`finiteGroupCohomologyIso` (`FiniteGroupCohomology.lean`), which for each open
normal `U ⊴ G` identifies

    (forgetTopModuleCat k).obj ((finiteLayerSystemCont A p).obj U)
      ≅ (finiteLayerSystem A p).obj U

(the layer `G ⧸ U` is finite and discrete, and its coefficient
`(relInvariantsFunctor k U).obj (discreteModel A)` is isomorphic to
`discreteModel (Rep.quotientToInvariants A U)` by `relInvariantsDiscreteModelIso`), we
transport the diagonal layer cups onto the **continuous** finite-layer systems,
obtaining a bilinear, diagonal-natural family in exactly the shape consumed by the
generic bilinear colimit descent
(`profinite-cohom-1-3-4-2-2-1-1`).

## Main definitions

* `contLayerIso A U p` — the per-layer identification
  `(forgetTopModuleCat k).obj ((finiteLayerSystemCont A p).obj U)
    ≅ (finiteLayerSystem A p).obj U`, i.e. `finiteGroupCohomologyIso` for the
  finite discrete group `G ⧸ U` and coefficient `Rep.quotientToInvariants A U`, preceded by
  the coefficient iso `relInvariantsDiscreteModelIso`.
* `continuousLayerCup A B U p q` — the **transported continuous layer cup**, the
  conjugate of `finiteLayerCup` by `contLayerIso`, a bilinear map on the
  forgetful `ModuleCat`-images of the continuous finite-layer objects.
* `continuousLayerCup_naturality` — the diagonal-natural compatibility of the
  transported cups with the continuous transition maps
  `continuousInflationMap` (forgotten to `ModuleCat`), in the shape of
  `finiteLayerCup_naturality`.

-- blueprint.tex profinite-cohom:functor-limit (d) / profinite-cohom:colim
-/

@[expose] public section

open CategoryTheory MonoidalCategory Rep

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

section LayerIso

variable (A : Rep k G)

/-- The **per-layer continuous = discrete cohomology identification**: for an
open normal `U ⊴ G`, the finite quotient `G ⧸ U` is finite and discrete, so the
continuous cohomology of the finite-layer coefficient
`(relInvariantsFunctor k U).obj (discreteModel A)`, forgotten to `ModuleCat k`, is the ordinary
group cohomology `groupCohomology (Rep.quotientToInvariants A U) p`. Concretely this is the
coefficient iso `relInvariantsDiscreteModelIso A U` passed through
`ContinuousCohomology.functor`, followed by `finiteGroupCohomologyIso` for the group `G ⧸ U`,
matching the objects of the two finite-layer systems:

    (forgetTopModuleCat k).obj ((finiteLayerSystemCont A p).obj U)
      ≅ (finiteLayerSystem A p).obj U.

(Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: at `port-source` the layer coefficient was
`fixedRepTop A U = discreteModel (fixedRep A U)` definitionally, so the iso was
`finiteGroupCohomologyIso` alone; the two carriers are now different subtypes of `A`. The
statement is unchanged; the same construction is `finiteLayerContApexIso` in `ResSylow.lean`.) -/
-- blueprint.tex profinite-cohom:functor-limit (d) / profinite-cohom:colim
noncomputable def contLayerIso (U : (OpenNormalSubgroup G)ᵒᵖ) (p : ℕ) :
    (forgetTopModuleCat k).obj ((finiteLayerSystemCont A p).obj U) ≅
      (finiteLayerSystem A p).obj U :=
  haveI : DiscreteTopology (G ⧸ (U.unop : Subgroup G)) :=
    QuotientGroup.discreteTopology_iff.mpr U.unop.toOpenSubgroup.isOpen'
  (forgetTopModuleCat k).mapIso ((ContinuousCohomology.functor k _ p).mapIso
      (relInvariantsDiscreteModelIso A (U.unop : Subgroup G))) ≪≫
    finiteGroupCohomologyIso (Rep.quotientToInvariants A (U.unop : Subgroup G)) p

omit [TotallyDisconnectedSpace G] in
/-- The forward map of `contLayerIso` (API lemma): the coefficient iso
`relInvariantsDiscreteModelIso` on continuous cohomology, followed by
`finiteGroupCohomologyIso`. -/
theorem contLayerIso_hom (U : (OpenNormalSubgroup G)ᵒᵖ) (p : ℕ) :
    haveI : DiscreteTopology (G ⧸ (U.unop : Subgroup G)) :=
      QuotientGroup.discreteTopology_iff.mpr U.unop.toOpenSubgroup.isOpen'
    (contLayerIso A U p).hom =
      (forgetTopModuleCat k).map (HomologicalComplex.homologyMap
          (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id _)
            (X := (TopRep.relInvariantsFunctor k (U.unop : Subgroup G)).obj (discreteModel A))
            (Y := discreteModel (Rep.quotientToInvariants A (U.unop : Subgroup G)))
            (relInvariantsDiscreteModelIso A (U.unop : Subgroup G)).hom) p) ≫
        (finiteGroupCohomologyIso (Rep.quotientToInvariants A (U.unop : Subgroup G)) p).hom :=
  rfl

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex profinite-cohom:functor-limit (d) / profinite-cohom:colim
-- (the per-layer identification `contLayerIso` equals the homology-level bridge
-- iso `bridgeU` of `ColimitBridge.lean`: both are assembled from the same
-- pieces — `forgetHomologyNatIso`, `homogInhomogCochainIso`, and the finite
-- continuous=all-cochains iso — over the finite quotient `G ⧸ U`).
/-- The per-layer identification `contLayerIso A U p`
(`= finiteGroupCohomologyIso (Rep.quotientToInvariants A U.unop) p`, preceded by the layer
coefficient iso `relInvariantsDiscreteModelIso`) coincides with the
homology-level bridge iso `bridgeU A U.unop p` (`ColimitBridge.lean`). Both are
built by taking degree-`p` homology of the same chain-level composite
`forgetHomologyNatIso ∘ homogInhomogCochainIso ∘ (continuous = all cochains)` over
the finite quotient `G ⧸ U`, so they agree; the finite continuous=all-cochains
comparison is `finiteContCochainComplexIso` on one side and
`finiteLayerContCochainIso` on the other, both the chain-level inclusion
`contCochainInclusion`. -/
theorem contLayerIso_eq_bridgeU (U : (OpenNormalSubgroup G)ᵒᵖ) (p : ℕ)
    [T2Space G] :
    contLayerIso A U p = bridgeU A U.unop p := by
  have : DiscreteTopology (G ⧸ (U.unop : Subgroup G)) :=
    QuotientGroup.discreteTopology_iff.mpr U.unop.toOpenSubgroup.isOpen'
  -- The two finite continuous=all-cochains isos share the same underlying
  -- morphism (`contCochainInclusion`).
  have hfc : (finiteContCochainComplexIso (Rep.quotientToInvariants A (U.unop : Subgroup G))).hom
      = (finiteLayerContCochainIso A U.unop).hom := by
    rw [finiteLayerContCochainIso_hom]
    apply HomologicalComplex.hom_ext
    intro n
    rw [finiteContCochainComplexIso_hom_f, contCochainInclusion_f]
  -- Naturality of the forget-homology comparison on the coefficient cochain map.
  have hnat := (forgetHomologyNatIso (k := k) p).inv.naturality
    (ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id _)
      (X := (TopRep.relInvariantsFunctor k (U.unop : Subgroup G)).obj (discreteModel A))
      (Y := discreteModel (Rep.quotientToInvariants A (U.unop : Subgroup G)))
      (relInvariantsDiscreteModelIso A (U.unop : Subgroup G)).hom)
  apply Iso.ext
  rw [contLayerIso_hom, bridgeU_hom, finiteGroupCohomologyIso_hom, Iso.trans_hom,
    fixedLayerHomogInhomogCochainIso, Iso.trans_hom, Functor.mapIso_hom, hfc]
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map,
    HomologicalComplex.homologyMap_comp] at hnat ⊢
  refine ((reassoc_of% hnat) _).trans ?_
  rw [homogeneousCochainsCoeffIso_hom]
  exact Category.assoc _ _ _

/-- **Change-of-group intertwining of the layer identification with inflation.**

For `f : U ⟶ V` in `(OpenNormalSubgroup G)ᵒᵖ` (so `V ≤ U` as subgroups) the
per-layer identification `contLayerIso` intertwines the *continuous* inflation
`continuousInflationMap` (the transition map of `finiteLayerSystemCont`,
forgotten to `ModuleCat k`) with the *discrete* inflation `inflationMap` (the
transition map of `finiteLayerSystem`):

    (contLayerIso A U p).hom ≫ (finiteLayerSystem A p).map f
      = (forgetTopModuleCat k).map ((finiteLayerSystemCont A p).map f)
          ≫ (contLayerIso A V p).hom.

This is the compatibility of the finite continuous = discrete cohomology
identification (`finiteGroupCohomologyIso`) with change of group: continuous and
discrete inflation are carried to one another across the identification. It is
the substance underlying the diagonal naturality of the transported cups; its
proof needs the concrete construction of `finiteGroupCohomologyIso`
(`profinite-cohom-1-3-4-2-2-1-2-1-2`) and is deferred to the follow-up task. -/
-- blueprint.tex profinite-cohom:functor-limit (d) / profinite-cohom:colim
-- (layer identification intertwines continuous and discrete inflation)
theorem contLayerIso_inflation_intertwine (p : ℕ)
    {U V : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ V)
    (a : (forgetTopModuleCat k).obj ((finiteLayerSystemCont A p).obj U)) :
    (((finiteLayerSystem A p).map f).hom) ((contLayerIso A U p).hom.hom a)
      = (contLayerIso A V p).hom.hom
          (((forgetTopModuleCat k).map ((finiteLayerSystemCont A p).map f)).hom a) := by
  have : T2Space G := inferInstance
  have h : (V.unop : Subgroup G) ≤ U.unop := fun _ hx => (leOfHom f.unop) hx
  -- The change-of-group intertwining as a morphism identity.
  have key :
      (contLayerIso A U p).hom ≫ (finiteLayerSystem A p).map f
        = (forgetTopModuleCat k).map ((finiteLayerSystemCont A p).map f)
            ≫ (contLayerIso A V p).hom := by
    -- Replace `contLayerIso` by the homology-level bridge iso `bridgeU`.
    rw [contLayerIso_eq_bridgeU A U, contLayerIso_eq_bridgeU A V]
    -- The discrete inflation is `homologyMap` of the chain-level inflation
    -- `cochainInflationMap`; the continuous inflation is `continuousInflationMap`:
    -- this is exactly the bridge transition square.
    exact (continuousInflationMap_comp_bridgeV A h p).symm
  -- Evaluate the morphism identity at `a`.
  have happ := congrArg (fun m : _ ⟶ _ => (ModuleCat.Hom.hom m) a) key
  simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] using happ

end LayerIso

section TransportCup

variable (A B : Rep k G)

/-- The **transported continuous layer cup** at an open normal `U ⊴ G`:
`Hᵖ_cont(G ⧸ U, A^U) × Hᵍ_cont(G ⧸ U, B^U) → Hᵖ⁺ᵍ_cont(G ⧸ U, (A ⊗ B)^U)`,
obtained from the discrete-layer cup `finiteLayerCup A B U p q` by conjugating
with the layer identifications `contLayerIso`: pass to discrete cohomology on both
factors (`contLayerIso .hom`), cup there, and pass back on the target
(`contLayerIso .inv`). This is `finiteLayerCup` carried onto the forgetful
`ModuleCat`-images of the continuous finite-layer objects. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (transported continuous layer cup)
noncomputable def continuousLayerCup (U : (OpenNormalSubgroup G)ᵒᵖ) (p q : ℕ) :
    (forgetTopModuleCat k).obj ((finiteLayerSystemCont A p).obj U) →ₗ[k]
      (forgetTopModuleCat k).obj ((finiteLayerSystemCont B q).obj U) →ₗ[k]
        (forgetTopModuleCat k).obj
          ((finiteLayerSystemCont (A ⊗ B : Rep k G) (p + q)).obj U) :=
  ((finiteLayerCup A B (U.unop : Subgroup G) p q).compr₂
        (contLayerIso (A ⊗ B : Rep k G) U (p + q)).inv.hom).compl₁₂
    (contLayerIso A U p).hom.hom (contLayerIso B U q).hom.hom

omit [TotallyDisconnectedSpace G] in
/-- Value of the transported continuous layer cup (API lemma: consumers rewrite with it instead
of unfolding `continuousLayerCup`): pass both factors to discrete cohomology, cup there with
`finiteLayerCup`, and pass back with `contLayerIso .inv`. -/
theorem continuousLayerCup_apply (U : (OpenNormalSubgroup G)ᵒᵖ) (p q : ℕ)
    (x : (forgetTopModuleCat k).obj ((finiteLayerSystemCont A p).obj U))
    (y : (forgetTopModuleCat k).obj ((finiteLayerSystemCont B q).obj U)) :
    continuousLayerCup A B U p q x y =
      (contLayerIso (A ⊗ B : Rep k G) U (p + q)).inv.hom
        (finiteLayerCup A B (U.unop : Subgroup G) p q
          ((contLayerIso A U p).hom.hom x) ((contLayerIso B U q).hom.hom y)) :=
  rfl

variable {A B}

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- **Generic algebraic transport of bilinear naturality across three
identifications.** This is the arithmetic-free skeleton of the transported-cup
naturality: given per-factor identifications (`homA*`/`homB*`/`homAB*` with the
target inverses `invAB*`), transition maps on the source (`t*`) and target (`s*`)
sides that are intertwined by the identifications (`iA`/`iB`/`iC`), a bilinear
map `cupu`/`cupv` on each layer whose naturality against the `s*` transitions is
`nat`, and the two inverse laws `hcd`/`hhi` for the target identification, the
conjugated bilinear maps are natural against the `t*` transitions. Stated over
abstract modules so that Lean never unfolds the heavy continuous-cohomology
carriers. -/
theorem bilinearTransportNaturality
    {DUA DUB DUAB DVA DVB DVAB CUA CUB CUAB CVA CVB CVAB : Type u}
    [AddCommGroup DUA] [Module k DUA] [AddCommGroup DUB] [Module k DUB]
    [AddCommGroup DUAB] [Module k DUAB] [AddCommGroup DVA] [Module k DVA]
    [AddCommGroup DVB] [Module k DVB] [AddCommGroup DVAB] [Module k DVAB]
    [AddCommGroup CUA] [Module k CUA] [AddCommGroup CUB] [Module k CUB]
    [AddCommGroup CUAB] [Module k CUAB] [AddCommGroup CVA] [Module k CVA]
    [AddCommGroup CVB] [Module k CVB] [AddCommGroup CVAB] [Module k CVAB]
    (homAU : CUA →ₗ[k] DUA) (homBU : CUB →ₗ[k] DUB) (homABU : CUAB →ₗ[k] DUAB)
    (invABU : DUAB →ₗ[k] CUAB)
    (homAV : CVA →ₗ[k] DVA) (homBV : CVB →ₗ[k] DVB) (homABV : CVAB →ₗ[k] DVAB)
    (invABV : DVAB →ₗ[k] CVAB)
    (tA : CUA →ₗ[k] CVA) (tB : CUB →ₗ[k] CVB) (tC : CUAB →ₗ[k] CVAB)
    (sA : DUA →ₗ[k] DVA) (sB : DUB →ₗ[k] DVB) (sC : DUAB →ₗ[k] DVAB)
    (cupu : DUA →ₗ[k] DUB →ₗ[k] DUAB) (cupv : DVA →ₗ[k] DVB →ₗ[k] DVAB)
    (iA : ∀ a, sA (homAU a) = homAV (tA a))
    (iB : ∀ b, sB (homBU b) = homBV (tB b))
    (iC : ∀ a, sC (homABU a) = homABV (tC a))
    (nat : ∀ a b, cupv (sA a) (sB b) = sC (cupu a b))
    (hcd : ∀ c, homABU (invABU c) = c)
    (hhi : ∀ z, invABV (homABV z) = z)
    (x : CUA) (y : CUB) :
    invABV (cupv (homAV (tA x)) (homBV (tB y)))
      = tC (invABU (cupu (homAU x) (homBU y))) := by
  rw [← iA, ← iB, nat]
  set c := cupu (homAU x) (homBU y) with hc
  have hstep : sC c = homABV (tC (invABU c)) := by
    have h := iC (invABU c)
    rw [hcd] at h
    rw [h]
  rw [hstep, hhi]

/-- **Diagonal naturality of the transported cups** (clause (d)): the continuous
layer cups `continuousLayerCup` form a bilinear morphism of the continuous
finite-layer direct systems — cupping first and then transitioning (RHS) equals
transitioning both factors and then cupping (LHS), on the `finiteLayerSystemCont`
transition maps `continuousInflationMap` (forgotten to `ModuleCat`). This is the
continuous avatar of `finiteLayerCup_naturality`, in the shape consumed by the
generic bilinear colimit descent `profinite-cohom-1-3-4-2-2-1-1`.

The proof is the transport of `finiteLayerCup_naturality` across `contLayerIso`,
using that the layer identification `finiteGroupCohomologyIso` intertwines the
continuous inflation `continuousInflationMap` with the discrete inflation
`inflationMap` (compatibility of continuous = discrete cohomology with change of
group). That intertwining is the substance and is deferred to the follow-up
proof task. -/
-- blueprint.tex profinite-cohom:functor-limit (d) (transported cups are diagonal-natural)
theorem continuousLayerCup_naturality (p q : ℕ)
    {U V : (OpenNormalSubgroup G)ᵒᵖ} (f : U ⟶ V)
    (x : (forgetTopModuleCat k).obj ((finiteLayerSystemCont A p).obj U))
    (y : (forgetTopModuleCat k).obj ((finiteLayerSystemCont B q).obj U)) :
    continuousLayerCup A B V p q
        (((forgetTopModuleCat k).map ((finiteLayerSystemCont A p).map f)).hom x)
        (((forgetTopModuleCat k).map ((finiteLayerSystemCont B q).map f)).hom y)
      = (((forgetTopModuleCat k).map
            ((finiteLayerSystemCont (A ⊗ B : Rep k G) (p + q)).map f)).hom)
          (continuousLayerCup A B U p q x y) := by
  -- Unfold the transported cups (conjugation of `finiteLayerCup` by `contLayerIso`)
  -- on both sides, then discharge the resulting purely algebraic identity with the
  -- generic `bilinearTransportNaturality`, fed the per-factor intertwinings
  -- `contLayerIso_inflation_intertwine`, the discrete-layer naturality
  -- `finiteLayerCup_naturality`, and the two `contLayerIso` inverse laws.
  have hcd : ∀ c, (contLayerIso (A ⊗ B : Rep k G) U (p + q)).hom.hom
        ((contLayerIso (A ⊗ B : Rep k G) U (p + q)).inv.hom c) = c := by
    intro c
    simp
  have hhi : ∀ z, (contLayerIso (A ⊗ B : Rep k G) V (p + q)).inv.hom
      ((contLayerIso (A ⊗ B : Rep k G) V (p + q)).hom.hom z) = z := by
    intro z
    simp
  rw [continuousLayerCup_apply, continuousLayerCup_apply]
  exact bilinearTransportNaturality
    (contLayerIso A U p).hom.hom (contLayerIso B U q).hom.hom
    (contLayerIso (A ⊗ B : Rep k G) U (p + q)).hom.hom
    (contLayerIso (A ⊗ B : Rep k G) U (p + q)).inv.hom
    (contLayerIso A V p).hom.hom (contLayerIso B V q).hom.hom
    (contLayerIso (A ⊗ B : Rep k G) V (p + q)).hom.hom
    (contLayerIso (A ⊗ B : Rep k G) V (p + q)).inv.hom
    (((forgetTopModuleCat k).map ((finiteLayerSystemCont A p).map f)).hom)
    (((forgetTopModuleCat k).map ((finiteLayerSystemCont B q).map f)).hom)
    (((forgetTopModuleCat k).map ((finiteLayerSystemCont (A ⊗ B : Rep k G) (p + q)).map f)).hom)
    (((finiteLayerSystem A p).map f).hom) (((finiteLayerSystem B q).map f).hom)
    (((finiteLayerSystem (A ⊗ B : Rep k G) (p + q)).map f).hom)
    (finiteLayerCup A B (U.unop : Subgroup G) p q)
    (finiteLayerCup A B (V.unop : Subgroup G) p q)
    (fun a => contLayerIso_inflation_intertwine A p f a)
    (fun b => contLayerIso_inflation_intertwine B q f b)
    (fun a => contLayerIso_inflation_intertwine (A ⊗ B : Rep k G) (p + q) f a)
    (fun a b => finiteLayerCup_naturality A B p q f a b)
    hcd hhi x y

end TransportCup

end ContinuousCohomology
