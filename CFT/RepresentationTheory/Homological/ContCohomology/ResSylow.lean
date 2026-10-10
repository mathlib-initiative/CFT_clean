/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Sylow

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousRestriction

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit

public import CFT.RepresentationTheory.Homological.ContCohomology.JointSurjectivity

public import CFT.RepresentationTheory.Homological.ContCohomology.RestrictionColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteGroupCohomology

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayerCoeffTrace

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayerResSquare

public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures

/-!
# `foundations:res-sylow`, profinite non-open Sylow case

This module states the profinite, `n ≥ 1`, general (not necessarily open) closed
`p`-Sylow case of the restriction–Sylow proposition
`-- blueprint.tex foundations:res-sylow (Prop)`.

## Why a separate file, and which cohomology model

The finite and *open* cases of `foundations:res-sylow` live in
`CFT/Foundations/Sylow.lean` (`res_injOn_primaryComponent_of_open`,
`tateRes_injective_on_primaryComponent`). The **non-open** case cannot be placed
there: its proof needs the colimit description of profinite cohomology
(`prop:colim-finite`, `CFT/ProfiniteCohomology/Colimit.lean`) and the
restriction-as-colimit characterisation
(`CFT/ProfiniteCohomology/RestrictionColimit.lean`), and the whole
`CFT/ProfiniteCohomology/*` package *imports* `CFT/Foundations/*`. Putting this
theorem in `Foundations/Sylow.lean` would create an import cycle. It therefore
lives here, importing both `TateCohomology.Sylow` (for `IsProSylow`,
`ClosedSubgroup`) and the colimit modules.

**Cohomology model — continuous cohomology, not abstract `groupCohomology`.**
The open/finite cases in `Sylow.lean` use Mathlib's abstract `cohomology A n`
(`= groupCohomology`), which is legitimate there because those results follow
purely from the index identity `cor ∘ res = [G : H] • id`, valid in any
cohomology theory. For the *non-open* case that argument is unavailable (a closed
non-open Sylow has infinite index), and the blueprint proof genuinely runs
through the finite-layer colimit identification — which, as documented in
`Colimit.lean` / `ContinuousCochain.lean`, holds for **continuous** cohomology
and is *false* for abstract `groupCohomology` on a genuinely profinite group
(the `A = ℚ/ℤ`, `G = Ẑ` counterexample: the canonical map from the finite-layer
colimit is not surjective). Stating this deliverable with the abstract apex
`groupCohomology A n` would therefore be a *false* proposition. Accordingly the
apex used here is Mathlib's continuous cohomology
`continuousCohomology n (discreteModel A)` (with `A` given the discrete
topology via `discreteModel`), exactly matching the apex of `profinite-cohom:colim`
in `Colimit.lean`, and the restriction map is the continuous restriction
`continuousRes` of `ContinuousRestriction.lean` (the topological analogue of
`TateCohomology.res`). This is faithful to the blueprint `Hⁿ(G, A)`, which for a
profinite `G` and discrete `A` denotes continuous cohomology.

The master theorem `continuousRes_injOn_primaryComponent_of_isProSylow` and the
mixed-layer descent `exists_layer_res_zero_mixed` that runs through the mixed
(`A^V`) finite-layer colimit now live in the downstream file `ResSylowClosed.lean`
(they consume the mixed colimit infrastructure that itself imports this file, so
keeping them here would create an import cycle).

## Note on the transitive-`sorry` warning

The scaffold task warned that the continuous-cochain colimit input might route
through `contCochainInclusion_quasiIso` (`profinite-cohom-17-3-2-3`). That lemma
has since been *removed* from `ContinuousCochain.lean` (it was false — it claimed
an isomorphism onto the abstract apex). The live colimit input is
`isColimit_finiteLayerCocone` (`Colimit.lean`); the proof child
`foundations-13-3-4-2` should route through that.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TopRep
open ContinuousCohomology TateCohomology

namespace ContinuousCohomology

universe u

section ResSylowProfinite

variable {k : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable (A : Rep.{u} k G) (p : ℕ) [Fact p.Prime]

omit [Fact (Nat.Prime p)] in
/-- An additive map sends the `p`-primary component into the `p`-primary component (the step
`p ^ m • x = 0 ⇒ p ^ m • f x = 0` used several times below). -/
private theorem map_mem_primaryComponent {M N F : Type*} [AddCommGroup M] [AddCommGroup N]
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) {x : M}
    (hx : x ∈ AddCommGroup.primaryComponent M p) :
    f x ∈ AddCommGroup.primaryComponent N p := by
  obtain ⟨m, hm⟩ := (AddCommGroup.mem_primaryComponent).1 hx
  exact (AddCommGroup.mem_primaryComponent).2 ⟨m, by rw [← map_nsmul, hm, map_zero]⟩

omit [TopologicalSpace k] [DiscreteTopology k] in
/-- The cohomology map along a group isomorphism `e`, with identity coefficients, is an
isomorphism: it is the `.hom` of Mathlib's `groupCohomology.mapIso e.symm (LinearEquiv.refl _)`. -/
private theorem isIso_map_mulEquiv_id {K L : Type u} [Group K] [Group L] (e : K ≃* L)
    (X : Rep.{u} k L) (n : ℕ) :
    IsIso (groupCohomology.map e.toMonoidHom (𝟙 (Rep.res e.toMonoidHom X)) n) := by
  have hI := (groupCohomology.mapIso (A := Rep.res e.toMonoidHom X) (B := X) e.symm
    (LinearEquiv.refl k _) (fun g => LinearMap.ext fun x => by simp) n).isIso_hom
  rw [groupCohomology.mapIso_hom] at hI
  rwa [groupCohomology.map_congr rfl rfl n] at hI

/-- **Finite-layer continuous apex ≅ abstract cohomology** (`foundations:res-sylow`,
res-sylow bridge piece (1)).

For a finite layer `G ⧸ V` (open normal `V`, so the quotient is finite and
discrete) the *continuous* cohomology apex
`continuousCohomology n ((relInvariantsFunctor k V).obj (discreteModel A))`, viewed in
`ModuleCat k` through `forgetTopModuleCat k`, is isomorphic to the abstract group cohomology
`groupCohomology (Rep.quotientToInvariants A V) n` of the finite `G ⧸ V`-module `A^V`.

This is the object-level bridge `finiteGroupCohomologyIso`
(`FiniteGroupCohomology.lean`, sorry-free) instantiated at `M = Rep.quotientToInvariants A V`,
preceded by the layer iso `relInvariantsDiscreteModelIso A V` (`ColimitBridge.lean`) passed
through `ContinuousCohomology.functor`. (Reshaped, `tasks/sources/CONTCOHOM_TOPREP.md` §2: at
`port-source` the source was `(continuousCohomology k (G ⧸ V) n).obj (fixedRepTop A V)`, and
`fixedRepTop A V = discreteModel (fixedRep A V)` held definitionally, so the iso was
`finiteGroupCohomologyIso` alone; the two carriers are now different subtypes of `A`.)
The `DiscreteTopology`/`Finite` instances on `G ⧸ V` come from `V.isOpen`. -/
-- blueprint.tex foundations:res-sylow (Prop) — finite-layer apex identification
noncomputable def finiteLayerContApexIso (V : OpenNormalSubgroup G) (n : ℕ) :
    (forgetTopModuleCat k).obj
        (continuousCohomology n
          ((relInvariantsFunctor k (V : Subgroup G)).obj (discreteModel A))) ≅
      groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) n :=
  haveI : DiscreteTopology (G ⧸ (V : Subgroup G)) :=
    QuotientGroup.discreteTopology V.isOpen
  haveI : Finite (G ⧸ (V : Subgroup G)) := inferInstance
  (forgetTopModuleCat k).mapIso ((ContinuousCohomology.functor k _ n).mapIso
      (relInvariantsDiscreteModelIso A (V : Subgroup G))) ≪≫
    finiteGroupCohomologyIso (Rep.quotientToInvariants A (V : Subgroup G)) n

/-- **Subgroup-layer continuous apex ≅ abstract cohomology, correct `A^{H∩V}`
coefficients** (`foundations:res-sylow`, res-sylow bridge piece (2a)).

For the closed subgroup `H = Gₚ.toSubgroup` and an open normal `V ⊴ G`, the
*target-side* finite-layer continuous apex — the value of the H-side layer system
reindexed along `U ↦ H ∩ U` at `V`, i.e.
`Hⁿ_cont(H ⧸ (H∩V), A^{H∩V})` — is isomorphic, in `ModuleCat k`, to the abstract
group cohomology `groupCohomology (Rep.quotientToInvariants (Rep.res H.subtype A)
(restrictionONS H V)) n` of the finite group `H ⧸ (H∩V)` with the **(H∩V)-fixed**
coefficients `A^{H∩V}`.

This is the subgroup-side analogue of `finiteLayerContApexIso`, with `G ↝ H`,
`A ↝ Rep.res H.subtype A`, `V ↝ restrictionONS H V`. The coefficient module is
`A^{H∩V}` (`Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V)`), faithful to the
target of `continuousLayerRes` (`ContinuousRestriction.lean`) — **not** `A^V`.
(The requested `A^V`-coefficient variant is mathematically false; see
`foundations-13-3-4-2-1-3-1-2-1-1`.)

The LHS unfolds definitionally to
`continuousCohomology n ((relInvariantsFunctor k (H∩V)).obj
(discreteModel (Rep.res H.subtype A)))`, so this is `finiteGroupCohomologyIso`
(`FiniteGroupCohomology.lean`, sorry-free) at
`M = Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H V)`, preceded by the layer
iso `relInvariantsDiscreteModelIso` (reshaped as `finiteLayerContApexIso`). The
`DiscreteTopology (H ⧸ (H∩V))` instance comes from
`(restrictionONS H V).isOpen'`, and `Finite` from compactness of `H` (a closed
subgroup of the compact `G`, via `Gₚ.isClosed'`). -/
-- blueprint.tex foundations:res-sylow (Prop) — subgroup-layer apex identification (A^{H∩V})
noncomputable def subgroupLayerContApexIso (Gₚ : ClosedSubgroup G)
    (V : OpenNormalSubgroup G) (n : ℕ) :
    (forgetTopModuleCat k).obj
        ((finiteLayerSystemCont (Rep.res Gₚ.toSubgroup.subtype A) n).obj
          ((restrictionIndexFunctor Gₚ.toSubgroup).obj (Opposite.op V))) ≅
      groupCohomology
        (Rep.quotientToInvariants (Rep.res Gₚ.toSubgroup.subtype A)
          (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup)) n :=
  haveI : CompactSpace (Gₚ.toSubgroup : Type u) :=
    isCompact_iff_compactSpace.mp Gₚ.isClosed'.isCompact
  haveI : DiscreteTopology
      ((Gₚ.toSubgroup : Type u) ⧸ (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup)) :=
    QuotientGroup.discreteTopology_iff.mpr (restrictionONS Gₚ.toSubgroup V).isOpen'
  haveI : Finite
      ((Gₚ.toSubgroup : Type u) ⧸ (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup)) :=
    inferInstance
  (forgetTopModuleCat k).mapIso ((ContinuousCohomology.functor k _ n).mapIso
      (relInvariantsDiscreteModelIso (Rep.res Gₚ.toSubgroup.subtype A)
        (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup))) ≪≫
  finiteGroupCohomologyIso
    (Rep.quotientToInvariants (Rep.res Gₚ.toSubgroup.subtype A)
      (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup)) n

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Restriction compatibility square, coefficient-change form**
(`foundations:res-sylow`, res-sylow bridge piece (2b)).

Under the two finite-layer apex isomorphisms — the source-side
`finiteLayerContApexIso` (`A^V` coefficients over `G ⧸ V`) and the target-side
`subgroupLayerContApexIso` (`A^{H∩V}` coefficients over `H ⧸ (H∩V)`, with
`H = Gₚ.toSubgroup`) — the *continuous* finite-layer restriction
`continuousLayerRes A H n V` (`ContinuousRestriction.lean`) corresponds to the
*abstract* finite-layer restriction `layerRes A H V n` (`RestrictionLimit.lean`),
i.e. `groupCohomology.map` along `restrictionQuotientMap H V : H⧸(H∩V) →* G⧸V`
with the coefficient inclusion `fixedInclRes : A^V ↪ A^{H∩V}`.

Note the target carries `A^{H∩V}` coefficients (not `A^V`): the abstract map
`layerRes` already bundles the coefficient change `A^V ↪ A^{H∩V}` (its coefficient
morphism is `fixedInclRes = Submodule.inclusion invariants_le_res`, the abstract
analogue of `continuousCoeffLayerRes`). The blueprint's routing of `layerRes`
through restriction to the finite layer `layerImage H V = HV/V` followed by the
coefficient change is `layerRes_eq_res_transport_coeff` (`RestrictionLimit.lean`);
see the corollary `continuousLayerRes_apex_square_blueprint` below for the fully
expanded form.

Proof: after unfolding the two apex isos (layer iso `relInvariantsDiscreteModelIso` followed
by `finiteGroupCohomologyIso`) and `layerRes = groupCohomology.map (restrictionQuotientMap H V)
fixedInclRes`, this is the object-level finite-layer res-intertwining square
`finiteLayerResSquareHomology` (`FiniteLayerResSquare.lean`), itself the group-hom naturality
of `finiteGroupCohomologyIso` at `φ = restrictionQuotientMap H V`, `cf = fixedInclRes`. -/
-- blueprint.tex foundations:res-sylow (Prop) — continuous vs abstract restriction square
theorem continuousLayerRes_apex_square
    (Gₚ : ClosedSubgroup G) (V : OpenNormalSubgroup G) (n : ℕ) :
    (forgetTopModuleCat k).map (continuousLayerRes A Gₚ.toSubgroup n V)
        ≫ (subgroupLayerContApexIso A Gₚ V n).hom
      = (finiteLayerContApexIso A V n).hom
          ≫ layerRes A Gₚ.toSubgroup (V : Subgroup G) n := by
  have : DiscreteTopology (G ⧸ (V : Subgroup G)) :=
    QuotientGroup.discreteTopology V.isOpen
  have : Finite (G ⧸ (V : Subgroup G)) := inferInstance
  have : CompactSpace (Gₚ.toSubgroup : Type u) :=
    isCompact_iff_compactSpace.mp Gₚ.isClosed'.isCompact
  have : DiscreteTopology
      ((Gₚ.toSubgroup : Type u) ⧸ (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup)) :=
    QuotientGroup.discreteTopology_iff.mpr (restrictionONS Gₚ.toSubgroup V).isOpen'
  have : Finite
      ((Gₚ.toSubgroup : Type u) ⧸ (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup)) :=
    inferInstance
  have : DiscreteTopology (Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup) :=
    QuotientGroup.discreteTopology_iff.mpr (restrictionONS Gₚ.toSubgroup V).isOpen'
  have : Finite (Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup) :=
    (inferInstance : Finite
      ((Gₚ.toSubgroup : Type u) ⧸ (restrictionONS Gₚ.toSubgroup V : Subgroup Gₚ.toSubgroup)))
  -- Under the layer isos `relInvariantsDiscreteModelIso`, this is the object-level
  -- finite-layer res-intertwining square `finiteLayerResSquareHomology`.
  rw [finiteLayerContApexIso, subgroupLayerContApexIso, Iso.trans_hom, Iso.trans_hom,
    Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapIso_hom, layerRes]
  exact (finiteLayerResSquareHomology A Gₚ.toSubgroup V n).symm

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Restriction compatibility square, blueprint (three-step) form.** Rewriting
the abstract restriction `layerRes` of `continuousLayerRes_apex_square` via
`layerRes_eq_res_transport_coeff`, the continuous finite-layer restriction
corresponds under the apex isos to: restriction to the finite subgroup layer
`layerImage H V = HV/V` (`TateCohomology.res`, coefficients `A^V`), then transport
along the group isomorphism `H⧸(H∩V) ≃* layerImage H V`, then the coefficient
change `A^V ↪ A^{H∩V}` on `Hⁿ(H⧸(H∩V), -)`. This is the form feeding the
injectivity recovery `foundations-13-3-4-2-1-3-1-2-3`. -/
-- blueprint.tex foundations:res-sylow (Prop) — square in res-to-layer ∘ transport ∘ coeff form
theorem continuousLayerRes_apex_square_blueprint
    (Gₚ : ClosedSubgroup G) (V : OpenNormalSubgroup G) (n : ℕ) :
    (forgetTopModuleCat k).map (continuousLayerRes A Gₚ.toSubgroup n V)
        ≫ (subgroupLayerContApexIso A Gₚ V n).hom
      = (finiteLayerContApexIso A V n).hom
          ≫ TateCohomology.res (Rep.quotientToInvariants A (V : Subgroup G))
              (Gₚ.toSubgroup.map (QuotientGroup.mk' (V : Subgroup G))) n
          ≫ groupCohomology.map
              (restrictionLayerEquiv (H := Gₚ.toSubgroup) (V : Subgroup G)).toMonoidHom
              (𝟙 (Rep.res (restrictionLayerEquiv (H := Gₚ.toSubgroup)
                  (V : Subgroup G)).toMonoidHom
                (Rep.res (Gₚ.toSubgroup.map (QuotientGroup.mk' (V : Subgroup G))).subtype
                  (Rep.quotientToInvariants A (V : Subgroup G))))) n
          ≫ groupCohomology.map
              (MonoidHom.id (Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup))
              (A := Rep.res (restrictionQuotientMap Gₚ.toSubgroup (V : Subgroup G))
                (Rep.quotientToInvariants A (V : Subgroup G))) fixedInclRes n := by
  rw [continuousLayerRes_apex_square, layerRes_eq_res_transport_coeff]

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Fact (Nat.Prime p)] in
/-- **(a) Inflation preserves the `p`-primary component** (`foundations:res-sylow`,
res-sylow bridge piece (3)). The finite-layer continuous inflation
`continuousInflationMap A n h` (`Inflation.lean`) is an additive group
homomorphism, so it sends `p`-power-torsion to `p`-power-torsion: if `ξ₀` lies in
the `p`-primary component of the `U`-layer apex, the inflated class
`continuousInflationMap A n h ξ₀` lies in the `p`-primary component of the
`V`-layer apex. -/
-- blueprint.tex foundations:res-sylow (Prop) — inflation preserves the p-part
theorem continuousInflationMap_mem_primaryComponent {V U : OpenNormalSubgroup G}
    (h : (V : Subgroup G) ≤ (U : Subgroup G)) (n : ℕ)
    {ξ₀ : continuousCohomology n ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A))}
    (hξ₀ : ξ₀ ∈ AddCommGroup.primaryComponent
        (continuousCohomology n
            ((relInvariantsFunctor k (U : Subgroup G)).obj (discreteModel A))) p) :
    (continuousInflationMap (discreteModel A) n h) ξ₀ ∈ AddCommGroup.primaryComponent
        (continuousCohomology n
            ((relInvariantsFunctor k (V : Subgroup G)).obj (discreteModel A))) p := by
  exact map_mem_primaryComponent p _ hξ₀

omit [TopologicalSpace k] [DiscreteTopology k] [T2Space G] [TotallyDisconnectedSpace G] in
/-- **(b) Restriction is injective on the `p`-part of a finite layer**
(`foundations:res-sylow`, res-sylow bridge piece (3)). At the finite quotient
`G ⧸ V`, the image `Gₚ V / V = layerImage Gₚ V` is a subgroup whose index is
prime to `p` (`IsProSylow.indexPrimeToP`), so the finite/open case
`res_injOn_primaryComponent_of_open` (`Sylow.lean`) applies: a `p`-primary class
of `Hⁿ(G ⧸ V, A^V)` whose restriction to `layerImage Gₚ V` vanishes is `0`. -/
-- blueprint.tex foundations:res-sylow (Prop) — layer injectivity via index prime to p
theorem res_injOn_primaryComponent_layerImage
    (Gₚ : ClosedSubgroup G) (hGp : TateCohomology.IsProSylow p Gₚ) (V : OpenNormalSubgroup G)
    (n : ℕ) :
    ∀ x ∈ AddCommGroup.primaryComponent
        (groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) n) p,
      (TateCohomology.res (Rep.quotientToInvariants A (V : Subgroup G))
          (layerImage Gₚ.toSubgroup V) n).hom x = 0 → x = 0 := by
  have : DiscreteTopology (G ⧸ (V : Subgroup G)) :=
    QuotientGroup.discreteTopology V.isOpen
  have : Finite (G ⧸ (V : Subgroup G)) := inferInstance
  have : Finite ((G ⧸ (V : Subgroup G)) ⧸ (layerImage Gₚ.toSubgroup V)) := inferInstance
  exact TateCohomology.res_injOn_primaryComponent_of_open
    (Rep.quotientToInvariants A (V : Subgroup G)) p
    (layerImage Gₚ.toSubgroup V) (hGp.indexPrimeToP V) n

omit [T2Space G] in
/-- **The composite corestriction coefficient `m = [V : H∩V] · [G⧸V : Gₚ V/V]`
is prime to `p`** (`foundations:cor-res`, Cor. 1.21).

For `H = Gₚ.toSubgroup` (a pro-`p` Sylow `Gₚ`) and an open normal `V ⊴ G`, the
coefficient of the composite `layerRes ≫ absCorLayer = m • 𝟙` (sibling `-1`) is
`m = (interInV H V).index * (corLayerSubgroup H V).index`.  Both factors divide
the (supernatural) index `[G : Gₚ]`, hence are prime to `p`:

* `(interInV H V).index = [V : Gₚ ∩ V]` is prime to `p` by
  `coeffTraceOrder_primeToP` (which realises it as a factor of `[G:Gₚ]`), using
  the standing finiteness of `[V : Gₚ∩V]`;
* `(corLayerSubgroup H V).index = (layerImage Gₚ V).index = [G⧸V : Gₚ V/V]` is
  prime to `p` directly by `IsProSylow.indexPrimeToP` (Sylow.lean:92).

Since `p` is prime, `¬ p ∣ (a * b)` reduces to `¬ p ∣ a ∧ ¬ p ∣ b`
(`Nat.Prime.dvd_mul`). -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) — composite corestriction coeff prime to p
theorem corLayer_index_prod_primeToP
    (Gₚ : ClosedSubgroup G) (hGₚ : TateCohomology.IsProSylow p Gₚ)
    (V : OpenNormalSubgroup G)
    [Finite ((V : Subgroup G) ⧸ Gₚ.toSubgroup.subgroupOf (V : Subgroup G))] :
    ¬ p ∣ ((interInV Gₚ.toSubgroup (V : Subgroup G)).index
        * (corLayerSubgroup Gₚ.toSubgroup (V : Subgroup G)).index) := by
  set H := Gₚ.toSubgroup with hH
  have : Finite ((V : Subgroup G) ⧸
      (H ⊓ (V : Subgroup G)).subgroupOf (V : Subgroup G)) := by
    rw [Subgroup.inf_subgroupOf_right]; infer_instance
  -- factor 1: `[V : H∩V]` prime to `p`
  have h1 : ¬ p ∣ (interInV H (V : Subgroup G)).index := by
    have ho := TateCohomology.coeffTraceOrder_primeToP (p := p) Gₚ hGₚ V
    rw [Subgroup.inf_subgroupOf_right] at ho
    simpa [interInV, Subgroup.index] using ho
  -- factor 2: `[G⧸V : GₚV/V]` prime to `p`
  have h2 : ¬ p ∣ (corLayerSubgroup H (V : Subgroup G)).index := by
    simpa [corLayerSubgroup, layerImage] using hGₚ.indexPrimeToP V
  intro hdvd
  rcases (Nat.Prime.dvd_mul (Fact.out : p.Prime)).mp hdvd with ha | hb
  · exact h1 ha
  · exact h2 hb

omit [TopologicalSpace k] [DiscreteTopology k] [T2Space G] in
/-- **(a-iii) Coefficient-change is injective on the `p`-primary component**
(`foundations:res-sylow`, res-sylow crux route (a), step 3). Combining the
`H/(H∩V)`-equivariant coefficient trace retraction
`coeffTraceRes ∘ fixedInclRes = m • 𝟙` (`coeffTraceRes_comp_fixedInclRes`, sibling
`-2`) with the prime-to-`p` fact `¬ p ∣ m` for `m = [V : H∩V] = card (V/(H∩V))`
(`coeffTraceOrder_primeToP`, sibling `-1`), the coefficient change
`coeffChange = groupCohomology.map (id) fixedInclRes n` — the last map of
`continuousLayerRes_apex_square_blueprint` — is injective on the `p`-primary
component of `Hⁿ(H⧸(H∩V), A^V)`.

Note the added instance hypothesis `[Finite (V ⧸ H.subgroupOf V)]` (= `[V:H∩V]`
finite): the trace `coeffTraceRes` is defined only under this finiteness (see
sibling `-1`'s note — `m` is *not* automatically finite for a non-open Sylow),
and the downstream assembly (`-4`) supplies it exactly where route (a) applies. -/
-- blueprint.tex foundations:res-sylow (Prop) — coeff-change injective on the p-part
theorem coeffChange_injOn_primaryComponent
    (Gₚ : ClosedSubgroup G) (hGₚ : TateCohomology.IsProSylow p Gₚ)
    (V : OpenNormalSubgroup G) (n : ℕ)
    [Finite ((V : Subgroup G) ⧸ Gₚ.toSubgroup.subgroupOf (V : Subgroup G))] :
    ∀ y ∈ AddCommGroup.primaryComponent
        (groupCohomology
          (Rep.res (restrictionQuotientMap Gₚ.toSubgroup (V : Subgroup G))
            (Rep.quotientToInvariants A (V : Subgroup G))) n) p,
      (groupCohomology.map (MonoidHom.id _)
        (A := Rep.res (restrictionQuotientMap Gₚ.toSubgroup (V : Subgroup G))
          (Rep.quotientToInvariants A (V : Subgroup G)))
        fixedInclRes n).hom y = 0
        → y = 0 := by
  set H := Gₚ.toSubgroup with hH
  set SR := Rep.res (restrictionQuotientMap H (V : Subgroup G))
    (Rep.quotientToInvariants A (V : Subgroup G))
    with hSR
  set m : ℕ := Nat.card ((V : Subgroup G) ⧸ H.subgroupOf (V : Subgroup G)) with hm_def
  have : Finite ((V : Subgroup G) ⧸ (H ⊓ (V : Subgroup G)).subgroupOf (V : Subgroup G)) := by
    rw [Subgroup.inf_subgroupOf_right]; infer_instance
  have hm : ¬ p ∣ m := by
    have := TateCohomology.coeffTraceOrder_primeToP (p := p) Gₚ hGₚ V
    rwa [Subgroup.inf_subgroupOf_right] at this
  -- The coefficient change (as it appears in the apex square) and its retraction.
  set cc := groupCohomology.map (MonoidHom.id (H ⧸ (V : Subgroup G).subgroupOf H))
    (A := SR) fixedInclRes n with hcc
  set tr := groupCohomology.map (MonoidHom.id (H ⧸ (V : Subgroup G).subgroupOf H))
    (A := Rep.quotientToInvariants (Rep.res H.subtype A) ((V : Subgroup G).subgroupOf H))
    (coeffTraceRes (A := A) (H := H) (W := (V : Subgroup G))) n with htr
  have hretr : cc ≫ tr = m • 𝟙 (groupCohomology SR n) := by
    rw [hcc, htr, ← groupCohomology.map_id_comp, coeffTraceRes_comp_fixedInclRes]
    have hmn := Functor.map_nsmul
      (F := groupCohomology.functor k (H ⧸ (V : Subgroup G).subgroupOf H) n)
      (f := 𝟙 SR) (n := m)
    rw [CategoryTheory.Functor.map_id] at hmn
    exact hmn
  have hcomp : ∀ x, tr.hom (cc.hom x) = m • x := by
    intro x
    have := ConcreteCategory.congr_hom hretr x
    simpa [ConcreteCategory.comp_apply] using this
  exact injective_on_primaryComponent_of_comp p
    (M := groupCohomology SR n)
    (N := groupCohomology (Rep.quotientToInvariants (Rep.res H.subtype A)
      ((V : Subgroup G).subgroupOf H)) n)
    cc.hom.toAddMonoidHom tr.hom.toAddMonoidHom hcomp hm

omit [T2Space G] in
/-- **(a-iv) Assembly of the coeff-change injectivity crux**
(`foundations:res-sylow`, res-sylow crux route (a), final step). Given a
`p`-primary descent representative `ξV : Hⁿ(G ⧸ V, A^V)` whose associated
continuous finite-layer restriction vanishes — i.e. the continuous class
`(finiteLayerContApexIso A V n).inv ξV` is killed by `continuousLayerRes` — the
restriction of `ξV` to the finite subgroup layer `layerImage Gₚ V = Gₚ V / V`
vanishes.

Proof: rewrite the vanishing through `continuousLayerRes_apex_square_blueprint`,
which identifies the continuous finite-layer restriction (under the apex isos)
with `res(to layerImage) ≫ transport ≫ coeffChange`. Since the apex isos are
isomorphisms, the vanishing forces `coeffChange (transport (res ξV)) = 0`. The
transport map `groupCohomology.map (restrictionLayerEquiv ...).toMonoidHom (𝟙 _) n`
is an iso (`isIso_groupCohomology_map_of_mulEquiv`), and `res ξV` — hence
`transport (res ξV)` — is `p`-primary. Apply `coeffChange_injOn_primaryComponent`
(sibling `-3`) to get `transport (res ξV) = 0`, then injectivity of the transport
iso gives `res ξV = 0`. -/
-- blueprint.tex foundations:res-sylow (Prop) — coeff-change crux assembly
theorem res_layerImage_eq_zero_of_continuousLayerRes
    (Gₚ : ClosedSubgroup G) (hGp : TateCohomology.IsProSylow p Gₚ)
    (V : OpenNormalSubgroup G) (n : ℕ)
    [Finite ((V : Subgroup G) ⧸ Gₚ.toSubgroup.subgroupOf (V : Subgroup G))]
    {ξV : groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) n}
    (hξV : ξV ∈ AddCommGroup.primaryComponent
        (groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) n) p)
    (hvan : (forgetTopModuleCat k).map (continuousLayerRes A Gₚ.toSubgroup n V)
        ((finiteLayerContApexIso A V n).inv ξV) = 0) :
    (TateCohomology.res (Rep.quotientToInvariants A (V : Subgroup G))
        (layerImage Gₚ.toSubgroup V) n).hom ξV = 0 := by
  -- Work in direct (`ConcreteCategory`) coercion form, matching the apex square
  -- (`layerImage = _.map (mk' V)` and `f.hom x = f x` are definitional).
  change (TateCohomology.res (Rep.quotientToInvariants A (V : Subgroup G))
      (Gₚ.toSubgroup.map (QuotientGroup.mk' (V : Subgroup G))) n) ξV = 0
  -- Step 1: transport `hvan` through the blueprint apex square.
  have hsq := continuousLayerRes_apex_square_blueprint A Gₚ V n
  have key := ConcreteCategory.congr_hom hsq ((finiteLayerContApexIso A V n).inv ξV)
  simp only [ConcreteCategory.comp_apply] at key
  rw [hvan, map_zero, CategoryTheory.Iso.inv_hom_id_apply] at key
  -- Name the res-to-layer class `r`, the transport, and the coeff-change.
  set r := (TateCohomology.res (Rep.quotientToInvariants A (V : Subgroup G))
      (Gₚ.toSubgroup.map (QuotientGroup.mk' (V : Subgroup G))) n) ξV with hr
  set transport := groupCohomology.map
      (restrictionLayerEquiv (H := Gₚ.toSubgroup) (V : Subgroup G)).toMonoidHom
      (𝟙 (Rep.res (restrictionLayerEquiv (H := Gₚ.toSubgroup) (V : Subgroup G)).toMonoidHom
          (Rep.res (Gₚ.toSubgroup.map (QuotientGroup.mk' (V : Subgroup G))).subtype
            (Rep.quotientToInvariants A (V : Subgroup G))))) n with htransport
  set cc := groupCohomology.map
      (MonoidHom.id (Gₚ.toSubgroup ⧸ (V : Subgroup G).subgroupOf Gₚ.toSubgroup))
      (A := Rep.res (restrictionQuotientMap Gₚ.toSubgroup (V : Subgroup G))
        (Rep.quotientToInvariants A (V : Subgroup G))) fixedInclRes n with hcc
  -- `key : 0 = cc (transport r)`.
  -- The transport map is an isomorphism (map along a `MulEquiv`, identity coeff).
  have : IsIso transport := isIso_map_mulEquiv_id _ _ n
  -- `r` — hence `transport r` — is `p`-primary (images of the `p`-primary `ξV`).
  have htr_prim : transport r ∈ AddCommGroup.primaryComponent _ p :=
    map_mem_primaryComponent p _ (map_mem_primaryComponent p _ hξV)
  -- Step 2: coeff-change is injective on the `p`-part, so `transport r = 0`.
  have htr0 : transport r = 0 :=
    coeffChange_injOn_primaryComponent A p Gₚ hGp V n (transport r) htr_prim key.symm
  -- Step 3: `transport` is an iso, hence injective, so `r = 0`.
  have h := ModuleCat.inv_hom_apply (asIso transport) r
  rw [asIso_hom, htr0, map_zero] at h
  exact h.symm

omit [T2Space G] [Fact (Nat.Prime p)] in
/-- **(A) Layer representative of a `p`-primary class** (`foundations:res-sylow`).
Since continuous cohomology `Hⁿ_cont(G, A)` is the filtered colimit of the
finite-layer cohomologies `Hⁿ_cont(G ⧸ U, A^U)` (`isColimit_finiteLayerCocone`,
`prop:colim-finite`), every element `x` of the `p`-primary component is the
inflation `continuousInf A n U₀ ξ₀` of a class `ξ₀` living in the `p`-primary
component of some finite layer `Hⁿ_cont(G ⧸ U₀, A^{U₀})`. The proof is deferred to
its child task. -/
-- blueprint.tex foundations:res-sylow (Prop) — colimit representation
theorem exists_layer_repr_of_primaryComponent
    (hA : ContinuousCohomology.IsDiscrete A) (n : ℕ)
    {x : continuousCohomology n (discreteModel A)}
    (hx : x ∈ AddCommGroup.primaryComponent
        (continuousCohomology n (discreteModel A)) p) :
    ∃ (U₀ : OpenNormalSubgroup G)
      (ξ₀ : continuousCohomology n
          ((relInvariantsFunctor k (U₀ : Subgroup G)).obj (discreteModel A))),
      ξ₀ ∈ AddCommGroup.primaryComponent
          (continuousCohomology n
              ((relInvariantsFunctor k (U₀ : Subgroup G)).obj (discreteModel A))) p ∧
        (continuousInf (discreteModel A) n (U₀ : Subgroup G)) ξ₀ = x := by
  classical
  -- `x` is `p`-primary: `p ^ m • x = 0` for some `m`.
  obtain ⟨m, hm⟩ := (AddCommGroup.mem_primaryComponent).1 hx
  -- Joint surjectivity of the inflation legs: `x = continuousInf U₁ ξ₁` for some
  -- layer `U₁` and class `ξ₁` (`exists_layer_continuousInf_eq`).
  obtain ⟨U₁, ξ₁, hξ₁⟩ := exists_layer_continuousInf_eq A hA n x
  -- Then `p ^ m • ξ₁` inflates to `p ^ m • x = 0`, so it is equalised with `0` at
  -- some deeper layer `U₀ ≤ U₁` (filtered-colimit equalisation of the legs).
  have hzero : (continuousInf (discreteModel A) n (U₁ : Subgroup G)).hom ((p ^ m : ℕ) • ξ₁)
      = (continuousInf (discreteModel A) n (U₁ : Subgroup G)).hom 0 := by
    rw [map_zero, map_nsmul, hξ₁, hm]
  obtain ⟨U₀, hVU, hinfl⟩ :=
    exists_le_continuousInflationMap_eq A hA n U₁ ((p ^ m : ℕ) • ξ₁) 0 hzero
  -- The `U₀`-layer representative: inflate `ξ₁` from `U₁` down to `U₀`.
  refine ⟨U₀, (continuousInflationMap (discreteModel A) n hVU).hom ξ₁, ?_, ?_⟩
  · -- `p ^ m • ξ₀ = continuousInflationMap (p ^ m • ξ₁) = continuousInflationMap 0 = 0`,
    -- so `ξ₀` is `p`-primary.
    refine (AddCommGroup.mem_primaryComponent).2 ⟨m, ?_⟩
    rw [← map_nsmul, hinfl, map_zero]
  · -- Cocone compatibility: `continuousInf U₀ ∘ continuousInflationMap = continuousInf U₁`.
    have hcocone := continuousInflationMap_comp_continuousInf (discreteModel A) n hVU
    have := ConcreteCategory.congr_hom hcocone ξ₁
    simp only [ConcreteCategory.comp_apply] at this
    rw [this, hξ₁]

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Fact (Nat.Prime p)] in
/-- Step 1 of `exists_layer_res_zero` (cocone-morphism square): if the layer representative `ξ₀`
of `x` inflates to `x` and `res^G_H x = 0`, then the H-side layer class
`res^{U₀}_{H∩U₀}(ξ₀)` inflates to `0` in `Hⁿ_cont(H, A)`. -/
private theorem continuousInf_continuousLayerRes_eq_zero (H : Subgroup G) (n : ℕ)
    {x : continuousCohomology n (discreteModel A)} {U₀ : OpenNormalSubgroup G}
    {ξ₀ : continuousCohomology n
      ((relInvariantsFunctor k (U₀ : Subgroup G)).obj (discreteModel A))}
    (hξ : (continuousInf (discreteModel A) n (U₀ : Subgroup G)) ξ₀ = x)
    (hres : (continuousRes A H n) x = 0) :
    (continuousInf (discreteModel (Rep.res H.subtype A)) n
        (restrictionONS H U₀ : Subgroup H)).hom ((continuousLayerRes A H n U₀).hom ξ₀) =
      (continuousInf (discreteModel (Rep.res H.subtype A)) n
        (restrictionONS H U₀ : Subgroup H)).hom 0 := by
  have hsq := congrArg (fun f => f.hom ξ₀) (continuousLayerRes_comp_continuousInf A H n U₀)
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at hsq
  rw [map_zero]
  exact hsq.trans ((congrArg _ hξ).trans hres)

omit [T2Space G] [Fact (Nat.Prime p)] in
/-- Steps 2–4 of `exists_layer_res_zero`: an H-side layer class `res^{U₀}_{H∩U₀}(ξ₀)` that
inflates to `0` in `Hⁿ_cont(H, A)` is killed by an H-side transition map at some later layer
`V ≤ U₀`, i.e. `continuousLayerRes` of the `V`-inflation of `ξ₀` vanishes. The forgotten H-side
finite-layer cocone, reindexed along the final functor `U ↦ H ∩ U`, is a filtered colimit in
`ModuleCat k` (`isColimit_forget_finiteLayerCocone`, `Functor.Final.isColimitWhiskerEquiv`), so
`Concrete.isColimit_exists_of_rep_eq` applies; the naturality of the finite-layer restriction
(`continuousInflationMap_comp_continuousLayerRes`) turns the transition map into the goal. -/
private theorem exists_layer_res_zero_of_continuousInf_eq (hA : IsDiscrete A) (H : Subgroup G)
    [hH : CompactSpace H] (n : ℕ) {U₀ : OpenNormalSubgroup G}
    {ξ₀ : continuousCohomology n
      ((relInvariantsFunctor k (U₀ : Subgroup G)).obj (discreteModel A))}
    (h0 : (continuousInf (discreteModel (Rep.res H.subtype A)) n
        (restrictionONS H U₀ : Subgroup H)).hom ((continuousLayerRes A H n U₀).hom ξ₀) =
      (continuousInf (discreteModel (Rep.res H.subtype A)) n
        (restrictionONS H U₀ : Subgroup H)).hom 0) :
    ∃ (V : OpenNormalSubgroup G) (hV : (V : Subgroup G) ≤ (U₀ : Subgroup G)),
      (continuousLayerRes A H n V)
          ((continuousInflationMap (discreteModel A) n hV) ξ₀) = 0 := by
  obtain ⟨hc⟩ := isColimit_forget_finiteLayerCocone.{u} (Rep.res H.subtype A)
    (isDiscrete_res A H hA) n
  have hcw := (Functor.Final.isColimitWhiskerEquiv (restrictionIndexFunctor H) _).symm hc
  have : PreservesColimitsOfShape (OpenNormalSubgroup G)ᵒᵖ (forget (ModuleCat.{u} k)) :=
    inferInstance
  obtain ⟨W, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq.{u} _ hcw _ _ h0
  obtain rfl : f = g := Subsingleton.elim f g
  refine ⟨W.unop, leOfHom f.unop, ?_⟩
  rw [← ConcreteCategory.comp_apply,
    continuousInflationMap_comp_continuousLayerRes A H n (leOfHom f.unop),
    ConcreteCategory.comp_apply]
  exact hfg.trans (map_zero _)

omit [T2Space G] in
/-- **(B) Layer-vanishing descent** (`foundations:res-sylow`).
Given a layer representative `ξ₀ : Hⁿ_cont(G ⧸ U₀, A^{U₀})` with
`continuousInf A n U₀ ξ₀ = x`, if the total continuous restriction of `x` to the
closed `p`-Sylow `Gₚ` vanishes, then — because `res` is the colimit of the
finite-layer restrictions `continuousLayerRes` (`res_eq_isColimitMap_layerRes` /
`continuousLayerRes_comp_continuousInf`, `profinite-cohom:functor-limit` (b)) and
the colimit is filtered — there is a smaller open normal `V ≤ U₀` at which the
finite-layer restriction of the inflated class `continuousInflationMap A n hV ξ₀`
to the Sylow image `Gₚ V / V ⊆ G / V` already vanishes. The proof is deferred to
its child task. -/
-- blueprint.tex foundations:res-sylow (Prop) — layer-vanishing descent
-- The discreteness hypothesis `hA` is genuinely required: the descent runs through
-- the H-side finite-layer colimit `isColimit_whisker_finiteLayerCocone`, whose
-- existence needs `A` discrete (all coefficient modules in the blueprint are
-- discrete). It is supplied by the master theorem, which carries `hA`.
theorem exists_layer_res_zero
    (hA : ContinuousCohomology.IsDiscrete A)
    (Gₚ : ClosedSubgroup G) (n : ℕ)
    {x : continuousCohomology n (discreteModel A)}
    {U₀ : OpenNormalSubgroup G}
    {ξ₀ : continuousCohomology n ((relInvariantsFunctor k (U₀ : Subgroup G)).obj (discreteModel A))}
    (hξ : (continuousInf (discreteModel A) n (U₀ : Subgroup G)) ξ₀ = x)
    (hres : (continuousRes A Gₚ.toSubgroup n) x = 0) :
    ∃ (V : OpenNormalSubgroup G) (hV : (V : Subgroup G) ≤ (U₀ : Subgroup G)),
      (continuousLayerRes A Gₚ.toSubgroup n V)
          ((continuousInflationMap (discreteModel A) n hV) ξ₀) = 0 := by
  -- Step 1 (cocone-morphism square), then Steps 2–4 (filtered colimit over the H-side layers).
  exact exists_layer_res_zero_of_continuousInf_eq A hA Gₚ.toSubgroup
    (hH := isCompact_iff_compactSpace.mp Gₚ.isClosed'.isCompact) n
    (continuousInf_continuousLayerRes_eq_zero A Gₚ.toSubgroup n hξ hres)

/-- **Mixed finite-layer leg** `Hⁿ_cont(G ⧸ V, A^V) ⟶ Hⁿ_cont(GₚV/V, A^V)`
(`foundations:res-sylow`, mixed res-sylow bridge piece (1)).

Unlike `continuousLayerRes` (whose target carries the `A^{H∩V}` coefficients via
the non-injective coefficient change `A^V ↪ A^{H∩V}`), this leg keeps `A^V`
coefficients on *both* sides. It is the genuine continuous restriction from the
finite group `G ⧸ V` to its finite subgroup `layerImage Gₚ.toSubgroup V = GₚV/V`,
obtained by reusing the total continuous-restriction engine `continuousRes`
(`ContinuousRestriction.lean`) with ambient group `G ⧸ V`, coefficient module
`Rep.quotientToInvariants A V`, and subgroup `layerImage Gₚ.toSubgroup V`. Since both groups are
finite and discrete, continuous cohomology agrees with abstract cohomology, so
this leg is the topological realisation of `TateCohomology.res (Rep.quotientToInvariants A V)
(layerImage Gₚ.toSubgroup V) n` (see `mixedLayerRes_apex_square`). (Reshaped,
`tasks/sources/CONTCOHOM_TOPREP.md` §2: the source
`continuousCohomology n ((relInvariantsFunctor k V).obj (discreteModel A))` is no longer
definitionally the source `continuousCohomology n (discreteModel (Rep.quotientToInvariants A V))`
of `continuousRes`, as `fixedRepTop A V = discreteModel (fixedRep A V)` was at `port-source`, so
the leg is preceded by the layer iso `relInvariantsDiscreteModelIso A V`.) -/
-- blueprint.tex foundations:res-sylow (Prop) — mixed (A^V) finite-layer leg
noncomputable def mixedLayerRes (Gₚ : ClosedSubgroup G) (V : OpenNormalSubgroup G) (n : ℕ) :
    continuousCohomology n ((relInvariantsFunctor k (V : Subgroup G)).obj (discreteModel A)) ⟶
      continuousCohomology n
        (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (Rep.quotientToInvariants A (V : Subgroup G)))) :=
  (ContinuousCohomology.functor k _ n).map (relInvariantsDiscreteModelIso A (V : Subgroup G)).hom ≫
    continuousRes (Rep.quotientToInvariants A (V : Subgroup G)) (layerImage Gₚ.toSubgroup V) n

/-- **Target-side finite-layer apex ≅ abstract cohomology, `A^V` coefficients**
(`foundations:res-sylow`, mixed res-sylow bridge piece (1), target side).

For the *finite* subgroup `layerImage Gₚ.toSubgroup V = GₚV/V ⊆ G ⧸ V` and the
`A^V` coefficients restricted along its inclusion, the continuous cohomology apex
`Hⁿ_cont(GₚV/V, A^V)`, viewed in `ModuleCat k` through `forgetTopModuleCat k`, is
isomorphic to the abstract group cohomology
`groupCohomology (Rep.res (layerImage …).subtype (Rep.quotientToInvariants A V)) n`.

This is `finiteGroupCohomologyIso` (`FiniteGroupCohomology.lean`, sorry-free)
instantiated at `M = Rep.res (layerImage …).subtype (Rep.quotientToInvariants A V)`, using that
`layerImage Gₚ.toSubgroup V` is a subgroup of the finite discrete group `G ⧸ V`
(hence finite and discrete). Target-side analogue of `finiteLayerContApexIso`,
keeping `A^V` (not `A^{H∩V}`) coefficients. -/
-- blueprint.tex foundations:res-sylow (Prop) — target finite-layer apex (A^V)
noncomputable def mixedLayerContApexIso (Gₚ : ClosedSubgroup G)
    (V : OpenNormalSubgroup G) (n : ℕ) :
    (forgetTopModuleCat k).obj
        (continuousCohomology n
          (discreteModel (Rep.res (layerImage Gₚ.toSubgroup V).subtype
            (Rep.quotientToInvariants A (V : Subgroup G))))) ≅
      groupCohomology
        (Rep.res (layerImage Gₚ.toSubgroup V).subtype
          (Rep.quotientToInvariants A (V : Subgroup G))) n :=
  haveI : DiscreteTopology (G ⧸ (V : Subgroup G)) :=
    QuotientGroup.discreteTopology V.isOpen
  haveI : Finite (G ⧸ (V : Subgroup G)) := inferInstance
  finiteGroupCohomologyIso
    (Rep.res (layerImage Gₚ.toSubgroup V).subtype (Rep.quotientToInvariants A (V : Subgroup G))) n

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Mixed restriction compatibility square** (`foundations:res-sylow`, mixed
res-sylow bridge piece (1)). Under the source apex iso `finiteLayerContApexIso`
(`A^V` over `G ⧸ V`) and the target apex iso `mixedLayerContApexIso` (`A^V` over
`GₚV/V`), the mixed continuous leg `mixedLayerRes` corresponds to the abstract
finite-layer restriction `TateCohomology.res (Rep.quotientToInvariants A V) (layerImage …) n`,
i.e. `groupCohomology.map` along the subgroup inclusion `GₚV/V ↪ G ⧸ V` with the
identity coefficient map `A^V ↪ A^V`. This is the equality feeding
`exists_layer_res_zero_mixed`.

Proof: the homology-level group-hom naturality of `finiteGroupCohomologyIso`
(`finiteGroupCohomologyIso_groupHom_naturality`) at `φ = (layerImage …).subtype`,
`cfHom = continuousCoeffRes (Rep.quotientToInvariants A V) (layerImage …)`, `cf = 𝟙 _` (both
underlying maps the identity `A^V → A^V`, so `hcf` is `rfl`), once the shared layer iso
`relInvariantsDiscreteModelIso A V` of the mixed leg and of `finiteLayerContApexIso` is
cancelled. -/
-- blueprint.tex foundations:res-sylow (Prop) — mixed (A^V) continuous-vs-abstract res square
theorem mixedLayerRes_apex_square
    (Gₚ : ClosedSubgroup G) (V : OpenNormalSubgroup G) (n : ℕ) :
    (forgetTopModuleCat k).map (mixedLayerRes A Gₚ V n)
        ≫ (mixedLayerContApexIso A Gₚ V n).hom
      = (finiteLayerContApexIso A V n).hom
          ≫ TateCohomology.res (Rep.quotientToInvariants A (V : Subgroup G))
              (layerImage Gₚ.toSubgroup V) n := by
  have : DiscreteTopology (G ⧸ (V : Subgroup G)) :=
    QuotientGroup.discreteTopology V.isOpen
  have : Finite (G ⧸ (V : Subgroup G)) := inferInstance
  rw [mixedLayerRes, finiteLayerContApexIso, mixedLayerContApexIso, Iso.trans_hom,
    Functor.mapIso_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc, Category.assoc]
  congr 1
  -- Group-hom naturality of `finiteGroupCohomologyIso` at the subgroup inclusion
  -- `φ = (layerImage …).subtype`, identity coefficient map.
  exact finiteGroupCohomologyIso_groupHom_naturality
    (Rep.quotientToInvariants A (V : Subgroup G))
    (Rep.res (layerImage Gₚ.toSubgroup V).subtype (Rep.quotientToInvariants A (V : Subgroup G)))
    (layerImage Gₚ.toSubgroup V).subtype
    continuous_subtype_val
    (continuousCoeffRes (Rep.quotientToInvariants A (V : Subgroup G)) (layerImage Gₚ.toSubgroup V))
    (𝟙 _)
    (fun _ => rfl) n

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **(C) Finite-layer conclusion** (`foundations:res-sylow`).
At a finite layer `G / V`, the image `Gₚ V / V` is an open `p`-Sylow of the
finite group `G / V` (its index is prime to `p`, `IsProSylow`), so the finite/open
case `res_injOn_primaryComponent_of_open` applies: a `p`-primary class of
`Hⁿ_cont(G ⧸ V, A^V)` whose finite-layer restriction to `Gₚ V / V` vanishes is
itself `0`. Since inflation from `U₀` factors through `V`
(`continuousInflationMap`) and the inflation cocone is compatible, the inflated
class — hence the original layer representative `continuousInf A n U₀ ξ₀` — is
`0`. The proof is deferred to its child task. -/
-- blueprint.tex foundations:res-sylow (Prop) — finite-layer conclusion (A^V level)
theorem layer_conclusion
    (hA : ContinuousCohomology.IsDiscrete A)
    (Gₚ : ClosedSubgroup G) (hGp : TateCohomology.IsProSylow p Gₚ) (n : ℕ) (hn : 1 ≤ n)
    {U₀ : OpenNormalSubgroup G}
    {ξ₀ : continuousCohomology n ((relInvariantsFunctor k (U₀ : Subgroup G)).obj (discreteModel A))}
    (hξ₀ : ξ₀ ∈ AddCommGroup.primaryComponent
        (continuousCohomology n
            ((relInvariantsFunctor k (U₀ : Subgroup G)).obj (discreteModel A))) p)
    {V : OpenNormalSubgroup G} (hV : (V : Subgroup G) ≤ (U₀ : Subgroup G))
    (hlayer : (TateCohomology.res (Rep.quotientToInvariants A (V : Subgroup G))
          (layerImage Gₚ.toSubgroup V) n).hom
        ((finiteLayerContApexIso A V n).hom
          ((continuousInflationMap (discreteModel A) n hV) ξ₀)) = 0) :
    (continuousInf (discreteModel A) n (U₀ : Subgroup G)) ξ₀ = 0 := by
  -- `hA` and `hn` are part of the `port-source` statement but not needed by this proof.
  have _ := hA
  have _ := hn
  have hxi : (continuousInflationMap (discreteModel A) n hV) ξ₀ ∈ AddCommGroup.primaryComponent
      (continuousCohomology n
          ((relInvariantsFunctor k (V : Subgroup G)).obj (discreteModel A))) p :=
    continuousInflationMap_mem_primaryComponent (A := A) (p := p) (h := hV) (n := n) (hξ₀ := hξ₀)
  have hxiV :
      (finiteLayerContApexIso A V n).hom ((continuousInflationMap (discreteModel A) n hV) ξ₀)
      ∈ AddCommGroup.primaryComponent
          (groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) n) p :=
    map_mem_primaryComponent p _ hxi
  have hxiV0 :
      (finiteLayerContApexIso A V n).hom ((continuousInflationMap (discreteModel A) n hV) ξ₀) = 0 :=
    res_injOn_primaryComponent_layerImage A p Gₚ hGp V n _ hxiV hlayer
  have hxi0 : (continuousInflationMap (discreteModel A) n hV) ξ₀ = 0 := by
    have h1 : (finiteLayerContApexIso A V n).inv
        ((finiteLayerContApexIso A V n).hom ((continuousInflationMap (discreteModel A) n hV) ξ₀))
        = (continuousInflationMap (discreteModel A) n hV) ξ₀ :=
      CategoryTheory.Iso.hom_inv_id_apply _ _
    rw [← h1, hxiV0, map_zero]
  have hc := ConcreteCategory.congr_hom
    (continuousInflationMap_comp_continuousInf (discreteModel A) n hV) ξ₀
  simp only [ConcreteCategory.comp_apply] at hc
  rw [← hc, hxi0, map_zero]

end ResSylowProfinite

end ContinuousCohomology
