/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.ContCohomology.Homology

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyConnecting

public import CFT.RepresentationTheory.Homological.ContCohomology.ModifiedHomologyZero

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneCoeffNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.NegativeStandardComplex

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCohomologyZero

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCohomologyZeroNat

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupIso

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import CFT.RepresentationTheory.Homological.TateCohomology.HomologyGroupIso

public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Part 7: deflation build pieces (coefficient norm and coinflation on homology)

This module supplies the two greenfield pieces out of which the *deflation* map
of the blueprint (`\label{profinite-cohom:deflation}`, Lean-facing remark
`\label{profinite-cohom:deflation-mathlib}`) is assembled, degree by degree.

Let `G` be a finite group, `U ⊴ G` a normal subgroup and `A : Rep k G`. The
deflation `def : Ĥⁱ(G, A) → Ĥⁱ(G/U, A^U)` for `i ≤ 0` is built (blueprint
clause (i), for `i ≤ -2`, i.e. homological degree `j = -i-1 ≥ 1`) as the
composite

  Hⱼ(G, A)  --coinf-->  Hⱼ(G/U, A_U)  --(N_U)_*-->  Hⱼ(G/U, A^U),

where `coinf` is *coinflation on homology* and `N_U : A_U → A^U` is the
*coefficient norm* of `U`. This file provides exactly those two ingredients.

Everything is stated for a general finite group `G`, so the *general* transition
map of `\label{profinite-cohom:deflation}` — over the finite group `G/V` with
normal subgroup `U/V` and coefficients `A^V` (`Rep.quotientToInvariants A V`) — is obtained by
specialising `G := G/V`, `A := Rep.quotientToInvariants A V`, `U := U/V`; the blueprint identity
`(A^V)^{U/V} = A^U` then matches the target `Rep.quotientToInvariants A U`. The special case
`V = 1` is the displayed `G`, `U`, `A` statement.

## Main definitions

* `ContinuousCohomology.normEndo A U` — the norm endomorphism
  `∑_{τ ∈ U} ρ(τ) : A → A`.
* `ContinuousCohomology.coeffNorm A U` — the **coefficient norm**
  `N_U : A_U → A^U`, a morphism of `G/U`-representations from the `U`-coinvariants
  `quotientToCoinvariants A U` to the `U`-invariants `A^U = Rep.quotientToInvariants A U`.
  -- blueprint.tex profinite-cohom:deflation (clause (i), the norm `N_U`)
* `ContinuousCohomology.coinflationHomology A U n` — **coinflation on homology**
  `Hₙ(G, A) ⟶ Hₙ(G/U, A_U)`, the thin wrapper over Mathlib's
  `groupHomology.coinfNatTrans`.
  -- blueprint.tex profinite-cohom:deflation (clause (i), `coinf`)

## Reuse

* `Representation.Coinvariants`, `Rep.quotientToCoinvariants`
  (`Mathlib/RepresentationTheory/Coinvariants.lean`) for `A_U`;
* `Representation.invariants`, `Rep.quotientToInvariants` (= `Rep.quotientToInvariants`,
  `Mathlib/RepresentationTheory/Invariants.lean`) for `A^U`
  (`\label{foundations:H0}`);
* `groupHomology.coinfNatTrans` / `groupHomology.map`
  (`.../GroupHomology/Functoriality.lean`) for coinflation on homology.
-/

@[expose] public section

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (cf. `CFT/ProfiniteCohomology/TateShapiroNegDesc.lean`).
noncomputable local instance instFintypeOfFiniteLocal_RepresentationTheory_Homological_ContCohomology_Deflation (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

open CategoryTheory Rep Representation

namespace ContinuousCohomology

universe u

open TateCohomology in
/-- Value of the third-isomorphism coefficient iso `infTransCoeffIso` on a vector: it is
`infTransCoeffLinearEquiv` (the identity on underlying `A`-vectors). The carrier step of the
degree `-1` telescopes below, so that they rewrite instead of unfolding `Rep.mkIso`. -/
lemma infTransCoeffIso_hom_hom_apply {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
    (H F : Subgroup G) [H.Normal] [F.Normal] (h : H ≤ F)
    (x : ((A.quotientToInvariants H).quotientToInvariants (quotOfQuot H F)).V) :
    (infTransCoeffIso A H F h).hom.hom x = infTransCoeffLinearEquiv A H F h x := by
  rw [infTransCoeffIso, Rep.mkIso_hom_hom_apply, ← Representation.Equiv.toLinearEquiv_toLinearMap,
    Representation.Equiv.toLinearEquiv_mk', LinearEquiv.coe_coe]

section CoeffNorm

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
  (U : Subgroup G) [U.Normal] [Finite U]

/-- The **norm endomorphism** `N_U = ∑_{τ ∈ U} ρ(τ) : A → A` attached to a finite
subgroup `U ≤ G`. Its factorisation through the `U`-coinvariants, landing in the
`U`-invariants, is the coefficient norm `coeffNorm`. -/
-- blueprint.tex profinite-cohom:deflation (clause (i): the multiplication ∑_{τ ∈ U} τ)
noncomputable def normEndo : A.V →ₗ[k] A.V := ∑ τ : U, A.ρ (τ : G)

omit [U.Normal] in
lemma normEndo_apply (x : A.V) : normEndo A U x = ∑ τ : U, A.ρ (τ : G) x := by
  simp [normEndo, LinearMap.sum_apply]

omit [U.Normal] in
/-- The norm endomorphism lands in the `U`-invariants: `N_U x` is fixed by `U`. -/
lemma normEndo_mem_invariants (x : A.V) :
    normEndo A U x ∈ invariants (A.ρ.comp U.subtype) := by
  refine (mem_invariants _ _).2 fun u => ?_
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, normEndo_apply, map_sum]
  refine Fintype.sum_bijective (fun τ : U => u * τ) (Equiv.mulLeft u).bijective _ _ fun τ => ?_
  simp only [Subgroup.coe_mul, ← Module.End.mul_apply, ← map_mul]

omit [U.Normal] in
/-- Right `U`-translation invariance of the norm: `N_U (ρ u x) = N_U x` for `u ∈ U`. -/
lemma normEndo_comp_rho (u : U) (x : A.V) :
    normEndo A U (A.ρ (u : G) x) = normEndo A U x := by
  simp only [normEndo_apply]
  refine Fintype.sum_bijective (fun τ : U => τ * u) (Equiv.mulRight u).bijective _ _ fun τ => ?_
  simp only [Subgroup.coe_mul, ← Module.End.mul_apply, ← map_mul]

/-- Equivariance of the norm under the full group (uses normality of `U`):
`ρ g ∘ N_U = N_U ∘ ρ g`. -/
lemma rho_comp_normEndo (g : G) (x : A.V) :
    A.ρ g (normEndo A U x) = normEndo A U (A.ρ g x) := by
  simp only [normEndo_apply, map_sum]
  -- LHS `= ∑_τ ρ(g τ) x`, RHS `= ∑_τ ρ(τ g) x`; reindex by conjugation `τ ↦ g τ g⁻¹`.
  refine (Fintype.sum_bijective
    (fun τ : U => ⟨g⁻¹ * τ * g, by simpa using ‹U.Normal›.conj_mem τ τ.2 g⁻¹⟩)
    ?_ _ _ fun τ => ?_).symm
  · refine (Equiv.mk _ (fun σ : U => ⟨g * σ * g⁻¹, ‹U.Normal›.conj_mem σ σ.2 g⟩) ?_ ?_).bijective
    · intro τ; ext; simp [mul_assoc]
    · intro σ; ext; simp [mul_assoc]
  · rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    congr 2
    group

/-- The coefficient norm as a linear map `A → A^U`. -/
@[implicit_reducible]
noncomputable def normToInvariants :
    A.V →ₗ[k] invariants (A.ρ.comp U.subtype) :=
  LinearMap.codRestrict _ (normEndo A U) (normEndo_mem_invariants A U)

/-- The **coefficient norm** `N_U : A_U → A^U` of `\label{profinite-cohom:deflation}`
clause (i): it factors the multiplication `∑_{τ ∈ U} τ` through the
`U`-coinvariants `A_U = A / I_U A` (`quotientToCoinvariants A U`) and lands in the
`U`-invariants `A^U` (`Rep.quotientToInvariants A U`, `\label{foundations:H0}`). Delivered as a
morphism of representations of `G/U`. The general layer form `N_{U/V} :
(A^V)_{U/V} → A^U` is this applied to `A := Rep.quotientToInvariants A V` (`U := U/V`), using
`(A^V)^{U/V} = A^U`. -/
-- blueprint.tex profinite-cohom:deflation (clause (i): coefficient norm N_U : A_U → A^U)
@[implicit_reducible]
noncomputable def coeffNorm :
    quotientToCoinvariants A U ⟶ Rep.quotientToInvariants A U :=
  Rep.ofHom
    { toLinearMap :=
        Coinvariants.lift (A.ρ.comp U.subtype) (normToInvariants A U) fun u =>
          LinearMap.ext fun x => Subtype.ext (normEndo_comp_rho A U u x)
      isIntertwining' := fun g => by
        refine QuotientGroup.induction_on g fun g => LinearMap.ext fun z => ?_
        refine Coinvariants.induction_on z fun x => ?_
        apply Subtype.ext
        simp only [LinearMap.comp_apply, Representation.ofQuotient_coe_apply,
          Representation.toCoinvariants_mk, Representation.Coinvariants.lift_mk,
          Representation.subrepresentation_apply, LinearMap.coe_restrict_apply,
          normToInvariants, LinearMap.codRestrict_apply]
        exact (rho_comp_normEndo A U g x).symm }

@[simp]
lemma coeffNorm_hom_apply_mk (x : A.V) :
    ((coeffNorm A U).hom.toLinearMap (Coinvariants.mk _ x) : A.V) = normEndo A U x :=
  rfl

end CoeffNorm

section Coinflation

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
  (U : Subgroup G) [U.Normal] (n : ℕ)

/-- **Coinflation on homology** `coinf : Hₙ(G, A) → Hₙ(G/U, A_U)` for `n ≥ 1`
(`\label{profinite-cohom:deflation}` clause (i)): the map on `groupHomology`
induced by the projection `G ↠ G/U` together with the coinvariant projection
`A → A_U`. Thin wrapper over Mathlib's `groupHomology.coinfNatTrans`.

The general layer form `coinf : Hⱼ(G/V, A^V) → Hⱼ(G/U, (A^V)_{U/V})` is this
applied to `A := Rep.quotientToInvariants A V` and the normal subgroup `U/V ≤ G/V`. -/
-- blueprint.tex profinite-cohom:deflation (clause (i): coinflation on homology)
-- Transparent wrapper (one component of Mathlib's `groupHomology.coinfNatTrans`):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3).
@[implicit_reducible]
noncomputable def coinflationHomology :
    groupHomology A n ⟶ groupHomology (quotientToCoinvariants A U) n :=
  (groupHomology.coinfNatTrans (k := k) U n).app A

lemma coinflationHomology_eq :
    coinflationHomology A U n =
      groupHomology.map (QuotientGroup.mk' U) (Rep.toCoinvariantsMkQ A U) n :=
  rfl

/-- **Naturality of coinflation on homology in the coefficient representation.**
For a morphism `f : A ⟶ B` of `Rep k G` and a normal subgroup `U ⊴ G`, the
coinflation maps commute with the maps on homology induced by `f` and by the
coinvariants image `(quotientToCoinvariantsFunctor k U).map f : A_U ⟶ B_U`.
This is exactly the `.naturality` field of the natural transformation
`groupHomology.coinfNatTrans U n`, unwound through `functor_map`. -/
-- blueprint.tex profinite-cohom:deflation (clause (i): coinflation on homology)
lemma coinflationHomology_naturality {A B : Rep k G} (f : A ⟶ B) :
    coinflationHomology A U n ≫
        groupHomology.map (MonoidHom.id (G ⧸ U))
          ((quotientToCoinvariantsFunctor k U).map f) n
      = groupHomology.map (MonoidHom.id G) f n ≫ coinflationHomology B U n :=
  ((groupHomology.coinfNatTrans (k := k) U n).naturality f).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Endofunctor-form naturality of coinflation on homology.**  The same square as
`coinflationHomology_naturality` but with the coinvariants image expressed through the
degree-`n` group-homology endofunctor `groupHomology.functor k (G ⧸ U) n` rather than the
bare `groupHomology.map (id) …` form.  This is the shape produced when a coinflation
prefix is slid across a `transportTailPrefix`-style factor (whose factors are
`groupHomology.functor.map` images, cf.
`HomologyMackeySidesDelta.transportTailPrefix_eq_functor_map`),
so having it in functor form avoids re-deriving the `functor.obj`/`groupHomology` seam at
the use site.  Cheap: `groupHomology.functor_map` rewrites the endofunctor image to the
`map (id)` form and the square is then `coinflationHomology_naturality`. -/
-- blueprint.tex profinite-cohom:deflation (clause (i): coinflation on homology, functor form)
lemma coinflationHomology_naturality_functor {B C : Rep k G} (f : B ⟶ C) :
    coinflationHomology B U n ≫
        (groupHomology.functor k (G ⧸ U) n).map
          ((quotientToCoinvariantsFunctor k U).map f)
      = groupHomology.map (MonoidHom.id G) f n ≫ coinflationHomology C U n := by
  rw [groupHomology.functor_map]
  exact coinflationHomology_naturality (k := k) U n f

end Coinflation

/-- **Explicit-instance `groupHomology.map_comp` fusion.** A wrapper over
`groupHomology.map_comp` (Mathlib `GroupHomology/Functoriality.lean`) whose three
`Group` instances *and* the middle representation `B` are passed as **explicit**
arguments. This mirrors the `@groupHomology.map_comp …` trick already used inside
`deflationHomology_as_map` (below), but packaged as a reusable lemma so that a
two-step fusion `map f φ n ≫ map g ψ n = map (g.comp f) (φ ≫ (resFunctor f).map ψ) n`
can be driven by `rw [← groupHomology_map_comp_of instG instH instK B f g φ ψ n]`
without ever re-running `[Group K]` typeclass synthesis on the fused change-of-group.

The motivating consumers are the comap-quotient groups
`↥H ⧸ (·.subgroupOf H) ⧸ Subgroup.comap e.toMonoidHom (…)` arising in the layer
transition bridge, whose `Group` instances are derivable but only under a heavily
bumped `synthInstance.maxHeartbeats`; supplying the instances explicitly at the
fusion site sidesteps that search entirely. (Because the group and target-quotient
instances are given, the elaborator also avoids the expensive `isDefEq` inversion
of `res f B` that a bare `← groupHomology.map_comp` incurs.) -/
-- reuse: Mathlib groupHomology.map_comp (Functoriality.lean) — explicit-instance repackage
-- NB: kept OUT of the `groupHomology` namespace on purpose — declaring it as
-- `groupHomology.map_comp_of` would open a `ContinuousCohomology.groupHomology`
-- namespace that shadows the root `groupHomology` for later `open groupHomology`.
theorem groupHomology_map_comp_of {k : Type u} [CommRing k]
    {G H K : Type u} (_instG : Group G) (_instH : Group H) (_instK : Group K)
    {A : Rep k G} (B : Rep k H) {C : Rep k K}
    (f : G →* H) (g : H →* K)
    (φ : A ⟶ Rep.res f B) (ψ : B ⟶ Rep.res g C) (n : ℕ) :
    groupHomology.map (g.comp f) (φ ≫ (Rep.resFunctor f).map ψ) n
      = groupHomology.map f φ n ≫ groupHomology.map g ψ n :=
  groupHomology.map_comp f g φ ψ n

/-- **Demonstration** that `groupHomology_map_comp_of` fuses a two-step homology
`map ≫ map` whose *middle* group is a `comap`-of-`subgroupOf` quotient
`Q ⧸ Subgroup.comap e.toMonoidHom (N.subgroupOf S)` — exactly the shape of the two
quotient groups that block the residual square in
`deflationHomology_transition_bridge_layer` (task
`profinite-cohom-18-2-4-1-2-2-1-1-3-1-3-5-1`). The three `Group` instances are
handed to the wrapper explicitly (here via `inferInstance`, but at the concrete
bridge site one passes the goal's own locally-`haveI`'d instances), so the fusion
`rw` performs **no** `[Group _]` synthesis on the fused change-of-group map.

The concrete bridge composite (built from `corLayerEquiv`/`infTransBridgeT`, which
live downstream of this module) is fused the same way inside the consumer task's
file; only its abstract shape can be exercised here. -/
example {k : Type u} [CommRing k]
    {G K : Type u} [Group G] [Group K]
    {Q R : Type u} [Group Q] [Group R]
    (S : Subgroup R) (N : Subgroup R) [N.Normal] (e : Q ≃* S)
    (A : Rep k G) (C : Rep k K)
    (B : Rep k (Q ⧸ Subgroup.comap e.toMonoidHom (N.subgroupOf S)))
    (f : G →* (Q ⧸ Subgroup.comap e.toMonoidHom (N.subgroupOf S)))
    (g : (Q ⧸ Subgroup.comap e.toMonoidHom (N.subgroupOf S)) →* K)
    (φ : A ⟶ Rep.res f B) (ψ : B ⟶ Rep.res g C) (n : ℕ) :
    groupHomology.map f φ n ≫ groupHomology.map g ψ n
      = groupHomology.map (g.comp f) (φ ≫ (Rep.resFunctor f).map ψ) n := by
  rw [← groupHomology_map_comp_of (inferInstance) (inferInstance) (inferInstance)
    B f g φ ψ n]

section CoinflationComposition

open TateCohomology

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
  (W V : Subgroup G) [W.Normal] [V.Normal] (h : W ≤ V) (n : ℕ)

/-- **Underlying-vector action of `(infCoinvCoeffIso A W V h).inv`**: it is the inverse
coefficient map `infCoinvInverse` (`mk_{V/W} (mk_W x) ↦ mk_V x`, `infCoinvInverse_mk_mk`).
API lemma for the coefficient legs of the coinflation folds below, so that they do not
unfold `infCoinvCoeffIso`/`infCoinvCoeffLinearEquiv`/`infCoinvInverse`/`infCoinvWLift`. -/
lemma infCoinvCoeffIso_inv_hom_apply
    (y : ((A.quotientToCoinvariants W).quotientToCoinvariants (quotOfQuot W V)).V) :
    (infCoinvCoeffIso A W V h).inv.hom.toLinearMap y = infCoinvInverse A W V h y := by
  rw [infCoinvCoeffIso, Rep.mkIso_inv_hom_toLinearMap, Representation.Equiv.mk_symm,
    ← Representation.Equiv.toLinearEquiv_toLinearMap, Representation.Equiv.toLinearEquiv_mk',
    LinearEquiv.coe_coe, infCoinvCoeffLinearEquiv_symm_apply]

omit [W.Normal] [V.Normal] in
/-- **Underlying-vector action of Mathlib's coinvariant projection** `A ⟶ A.toCoinvariants S`:
`x ↦ mk_S x`. -/
lemma toCoinvariantsMkQ_hom_apply (S : Subgroup G) [S.Normal] (x : A.V) :
    (A.toCoinvariantsMkQ S).hom.toLinearMap x = Coinvariants.mk (A.ρ.comp S.subtype) x :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Two-step composition of coinflation on homology across a nested normal
chain `W ≤ V`.** The two successive layer coinflations

  `coinf : Hₙ(G, A) → Hₙ(G/W, A_W)` followed by
  `coinf : Hₙ(G/W, A_W) → Hₙ((G/W)/(V/W), (A_W)_{V/W})`,

transported to `Hₙ(G/V, A_V)` through the third-isomorphism change-of-group
identification `groupHomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient W V h)
(infCoinvCoeffIso A W V h)` (the group iso `(G/W)/(V/W) ≃* G/V` of Noether's
third theorem together with the coinvariants coefficient identification
`(A_W)_{V/W} ≅ A_V`), equals the single coinflation `coinf : Hₙ(G, A) →
Hₙ(G/V, A_V)`.

Proof: unfold each coinflation to `groupHomology.map (mk') (toCoinvariantsMkQ)`
(`coinflationHomology_eq`) and the change-of-group iso to
`groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient W V h) (infCoinvCoeffIso A W V
h).inv`
(`groupHomologyIsoOfCompatiblePair_hom`), fuse the three `map`s with
`groupHomology.map_comp`, rewrite the composite group hom
`e ∘ (mk'_{V/W} ∘ mk'_W) = mk'_V` (`infTransEquiv_comp_mk'_mk'`), and check the
resulting coefficient morphism agrees with `toCoinvariantsMkQ A V` on underlying
vectors (`x ↦ mk_V x`, via `infCoinvInverse_mk_mk`). -/
-- blueprint.tex foundations:inf (Def. 1.15) — coinflation composition across W ≤ V
-- blueprint.tex profinite-cohom:deflation (clause (i): coinflation on homology)
theorem coinflationHomology_comp :
    coinflationHomology A W n
        ≫ coinflationHomology (A.quotientToCoinvariants W) (quotOfQuot W V) n
        ≫ (groupHomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient W V h)
            (infCoinvCoeffIso A W V h) n).hom
      = coinflationHomology A V n := by
  rw [coinflationHomology_eq, coinflationHomology_eq, coinflationHomology_eq,
    groupHomologyIsoOfCompatiblePair_hom, ← groupHomology.map_comp,
    ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ n
  · rw [MonoidHom.comp_assoc]
    exact infTransEquiv_comp_mk'_mk' W V h
  · refine LinearMap.ext fun x => ?_
    simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply]
    rw [Rep.resMap_hom_toLinearMap, Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
      Rep.resMap_hom_toLinearMap, infCoinvCoeffIso_inv_hom_apply, toCoinvariantsMkQ_hom_apply,
      toCoinvariantsMkQ_hom_apply, toCoinvariantsMkQ_hom_apply, infCoinvInverse_mk_mk]

end CoinflationComposition

section BotLayerHelpers

/-!
## Trivial-subgroup (`⊥`) deflation helpers (task `profinite-cohom-4-1-1-1-3-1`)

For a finite group `K` and `C : Rep k K`, the deflation building blocks
(`normEndo`, `coeffNorm`, `coinflationHomology`) over the trivial subgroup
`S = ⊥` reduce to identities / iso-induced maps, because `⊥ = {1}` and the
canonical quotient map `K ↠ K/⊥` is an isomorphism.  These are the ingredients
feeding the `HOM` lemma in the sibling task `profinite-cohom-4-1-1-1-3-2`.
-/

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)

-- `↥⊥` is `Unique` (its only element is `1`), hence finite.
noncomputable instance : Fintype ↥(⊥ : Subgroup G) := Fintype.ofFinite _

/-- **`normEndo` over `⊥` is the identity.** The norm endomorphism
`N_⊥ = ∑_{τ ∈ ⊥} ρ(τ)` collapses to the single identity term `ρ(1) = id`, so
`normEndo A ⊥ x = x`. -/
-- blueprint.tex profinite-cohom:deflation (clause (i): norm over the trivial subgroup ⊥)
lemma normEndo_bot (x : A.V) : normEndo A (⊥ : Subgroup G) x = x := by
  rw [normEndo_apply, Fintype.sum_unique]
  have h1 : ((default : ↥(⊥ : Subgroup G)) : G) = 1 := by
    simpa using (Subgroup.mem_bot).1 (default : ↥(⊥ : Subgroup G)).2
  rw [h1, map_one]
  rfl

/-- **`normEndo` over a subgroup that is trivial (`= ⊥`) is the identity.** For
any finite subgroup `W` with `W = ⊥`, the norm endomorphism `N_W = ∑_{τ ∈ W} ρ(τ)`
collapses: every `τ ∈ W` is `1` (so `ρ(τ) = id`) and `W` is a singleton, hence
`normEndo A W x = x`.  This generalises `normEndo_bot` to any subgroup that merely
*equals* `⊥` (e.g. the trivial layer `quotOfQuot U U`, `quotOfQuot_self`), where
no `Unique`/literal-`⊥` instance is available. -/
-- blueprint.tex profinite-cohom:deflation (clause (i): norm over a trivial layer W = ⊥)
lemma normEndo_of_eq_bot {W : Subgroup G} [Finite W] (hW : W = ⊥) (x : A.V) :
    normEndo A W x = x := by
  rw [normEndo_apply]
  have hone : ∀ τ : ↥W, A.ρ (τ : G) x = x := by
    intro τ
    have hτ : (τ : G) = 1 := Subgroup.mem_bot.mp (hW ▸ τ.2)
    rw [hτ, map_one]; rfl
  rw [Finset.sum_congr rfl (fun τ _ => hone τ), Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card ↥W = 1 := by
    have hn : Nat.card ↥W = 1 := by rw [hW]; exact Nat.card_unique
    rwa [Nat.card_eq_fintype_card] at hn
  rw [hcard, one_smul]

/-- **`coeffNorm` over `⊥` is the identity behaviour.** Under the canonical
identifications of the `⊥`-coinvariants `A_⊥` and `⊥`-invariants `A^⊥` with `A`
(both given on underlying vectors of `A` by the identity), the coefficient norm
`coeffNorm A ⊥ : A_⊥ ⟶ A^⊥` is the identity: on a class `Coinvariants.mk _ x`
its underlying vector is `x`.  (Combines `coeffNorm_hom_apply_mk` with
`normEndo_bot`.) -/
-- blueprint.tex profinite-cohom:deflation (clause (i): coefficient norm over ⊥ is the identity)
@[simp]
lemma coeffNorm_bot_apply_mk (x : A.V) :
    ((coeffNorm A (⊥ : Subgroup G)).hom.toLinearMap (Coinvariants.mk _ x) : A.V) = x := by
  rw [coeffNorm_hom_apply_mk, normEndo_bot]

/-- The coefficient linear identification `A_⊥ ≃ₗ A`: the `⊥`-coinvariants are
everything, since `Coinvariants.ker (A.ρ ∘ ⊥.subtype) = 0` (the only element of
`⊥` is `1`, and `ρ 1 x - x = 0`).  The forward map is the coinvariants section
`Coinvariants.lift id` and its inverse is `Coinvariants.mk`. -/
-- blueprint.tex profinite-cohom:deflation (clause (i): ⊥-coinvariants ≃ everything)
noncomputable def botLayerCoinvCoeffLinearEquiv :
    (Representation.Coinvariants (A.ρ.comp (⊥ : Subgroup G).subtype)) ≃ₗ[k] A.V :=
  LinearEquiv.ofLinearMap
    (Representation.Coinvariants.lift _ LinearMap.id (fun s => by
      obtain ⟨s, hs⟩ := s
      rw [Subgroup.mem_bot] at hs
      subst hs
      ext x
      simp))
    (Representation.Coinvariants.mk _)
    (by ext x; rfl)
    (Representation.Coinvariants.hom_ext (by ext x; rfl))

/-- The coefficient identification as an iso of `G`-representations along the
canonical iso `G/⊥ ≅ G` (`QuotientGroup.quotientBot`):
`res (quotientBot.symm) (A_⊥) ≅ A`.  Its `inv` is the coinvariant projection
`toCoinvariantsMkQ A ⊥`.  (The coinvariants side analogue of
`botLayerSourceCoeffIso`.) -/
-- blueprint.tex profinite-cohom:deflation (clause (i): ⊥-coinvariants Rep iso)
noncomputable def botLayerCoinvCoeffIso :
    Rep.res (QuotientGroup.quotientBot (G := G)).symm.toMonoidHom
        (Rep.quotientToCoinvariants A (⊥ : Subgroup G)) ≅ A :=
  Rep.mkIso <| Representation.Equiv.mk (botLayerCoinvCoeffLinearEquiv A) <| by
    intro g
    refine Representation.Coinvariants.hom_ext ?_
    ext x
    change botLayerCoinvCoeffLinearEquiv A
        ((Rep.quotientToCoinvariants A (⊥ : Subgroup G)).ρ
          ((QuotientGroup.quotientBot (G := G)).symm g) (Representation.Coinvariants.mk _ x))
      = A.ρ g (botLayerCoinvCoeffLinearEquiv A (Representation.Coinvariants.mk _ x))
    rw [show (QuotientGroup.quotientBot (G := G)).symm g
        = (QuotientGroup.mk g : G ⧸ (⊥ : Subgroup G)) from rfl]
    rw [Representation.ofQuotient_coe_apply]
    rfl

/-- **`coinflationHomology` over `⊥` is an isomorphism.** -/
-- blueprint.tex profinite-cohom:deflation (clause (i): coinflation over ⊥ is iso-induced)
instance coinflationHomology_bot_isIso (n : ℕ) :
    IsIso (coinflationHomology A (⊥ : Subgroup G) n) := by
  rw [coinflationHomology_eq]
  have hcoeff : (botLayerCoinvCoeffIso A).inv = Rep.toCoinvariantsMkQ A (⊥ : Subgroup G) := by
    apply Rep.hom_ext
    ext x
    rfl
  have key : groupHomology.map (QuotientGroup.mk' (⊥ : Subgroup G))
        (Rep.toCoinvariantsMkQ A (⊥ : Subgroup G)) n
      = (TateCohomology.groupHomologyIsoOfCompatiblePair
          (QuotientGroup.quotientBot (G := G)).symm (botLayerCoinvCoeffIso A) n).hom := by
    rw [TateCohomology.groupHomologyIsoOfCompatiblePair_hom, hcoeff]
    rfl
  rw [key]
  infer_instance

end BotLayerHelpers

section DeflationHomology

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
  (U : Subgroup G) [U.Normal] [Finite U] (n : ℕ)

/-- **Deflation on homology** `Hₙ(G, A) ⟶ Hₙ(G/U, A^U)` for `n ≥ 1`
(`\label{profinite-cohom:deflation}` clause (i)): the composite

  Hₙ(G, A)  --coinf-->  Hₙ(G/U, A_U)  --(N_U)_*-->  Hₙ(G/U, A^U),

of coinflation on homology (`coinflationHomology`) with the map induced on
homology by the coefficient norm `N_U : A_U → A^U` (`coeffNorm`). This is the
homological ingredient out of which the degree `i ≤ -2` clause of the deflation
map on Tate cohomology is assembled (via `profinite-cohom:homology-duality`,
`Ĥⁱ ≅ Hₙ` with `n = -i-1 ≥ 1`).

The general layer form `Hₙ(G/V, A^V) ⟶ Hₙ(G/U, A^U)` with norm `N_{U/V}` is
this applied to `A := Rep.quotientToInvariants A V` and `U := U/V`, using `(A^V)^{U/V} = A^U`. -/
-- blueprint.tex profinite-cohom:deflation (clause (i): coinf followed by (N_U)_*)
noncomputable def deflationHomology :
    groupHomology A n ⟶ groupHomology (Rep.quotientToInvariants A U) n :=
  coinflationHomology A U n ≫ (groupHomology.functor k (G ⧸ U) n).map (coeffNorm A U)

lemma deflationHomology_eq :
    deflationHomology A U n =
      coinflationHomology A U n ≫ (groupHomology.functor k (G ⧸ U) n).map (coeffNorm A U) :=
  rfl

/-- `deflationHomology_eq` at the `groupHomology.map` spelling: the middle object of the
composite is `groupHomology (Rep.quotientToCoinvariants A U) n` rather than
`(groupHomology.functor k (G ⧸ U) n).obj _`, so `Category.assoc` and the `@[reassoc]` form
match consumers' goals syntactically, without unfolding `groupHomology.functor`. (The one
reconciliation of the two spellings, Mathlib's `groupHomology.functor` unfolding, happens here,
once, against `deflationHomology_eq`; no `CFT` definition unfolds.) -/
@[reassoc]
lemma deflationHomology_eq_coinflationHomology_map :
    deflationHomology A U n =
      coinflationHomology A U n ≫ groupHomology.map (MonoidHom.id (G ⧸ U)) (coeffNorm A U) n :=
  deflationHomology_eq A U n

/-- `deflationHomology` folded into a single `groupHomology.map`: the coinflation
and the coefficient-norm functoriality map combine, via `groupHomology.map_comp`,
into one change-of-group map along `mk' U` with coefficient morphism
`toCoinvariantsMkQ ≫ (resFunctor (mk' U)).map (coeffNorm B U)`. The proof uses
`exact` so the `toCoinvariants`/`quotientToCoinvariants` defeq is discharged by
unification rather than by `rw` motive type-checking. -/
-- blueprint.tex profinite-cohom:def-comp-def (deflation on homology as a single map)
lemma deflationHomology_as_map (B : Rep k G) (U : Subgroup G) [U.Normal]
    [Finite U] (m : ℕ) :
    deflationHomology B U m
      = groupHomology.map ((MonoidHom.id (G ⧸ U)).comp (QuotientGroup.mk' U))
          (Rep.toCoinvariantsMkQ B U
            ≫ (Rep.resFunctor (QuotientGroup.mk' U)).map (coeffNorm B U)) m := by
  rw [deflationHomology_eq, coinflationHomology_eq, groupHomology.functor_map]
  -- Providing the middle representation `quotientToCoinvariants B U` explicitly
  -- avoids an expensive `isDefEq` inversion of `res` in `map_comp`.
  exact (@groupHomology.map_comp k _ G (G ⧸ U) (G ⧸ U) _ _ _
    B (B.quotientToCoinvariants U) (Rep.quotientToInvariants B U) (QuotientGroup.mk' U)
    (MonoidHom.id (G ⧸ U)) (Rep.toCoinvariantsMkQ B U) (coeffNorm B U) m).symm

end DeflationHomology

section DeflationTateNeg

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (U : Subgroup G) [U.Normal] [Finite U]

-- `G/U` is finite because `G` is; needed for its Tate cohomology.
noncomputable instance : Fintype (G ⧸ U) := Fintype.ofFinite _

/-- **Deflation on Tate cohomology in degrees `i ≤ -2`**
(`\label{profinite-cohom:deflation}` clause (i)):

  Ĥⁱ(G, A) ⟶ Ĥⁱ(G/U, A^U),   i ≤ -2,

for `i = -(n+1)` with `n ≥ 1`. Under the homology–duality identification
`Ĥⁱ(G, A) ≅ Hₙ(G, A)` (`tateNegIsoHomology`, `Θ^{-n-1} ≅ Hₙ`) on both sides,
this is the deflation on homology `deflationHomology` (coinflation followed by
the coefficient norm). The general layer form over `G/V` with coefficients
`A^V` is obtained by specialising `A := Rep.quotientToInvariants A V`, `U := U/V`. -/
-- blueprint.tex profinite-cohom:deflation (clause (i): degrees i ≤ -2)
noncomputable def deflationTateNeg (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    (tateCohomologyFunctor m).obj A ⟶
      (tateCohomologyFunctor m).obj (Rep.quotientToInvariants A U) :=
  (tateNegIsoHomology A m n hmn).hom ≫ deflationHomology A U n ≫
    (tateNegIsoHomology (Rep.quotientToInvariants A U) m n hmn).inv

lemma deflationTateNeg_eq (m : ℤ) (n : ℕ) (hmn : m = -(n + 1)) [NeZero n] :
    deflationTateNeg A U m n hmn =
      (tateNegIsoHomology A m n hmn).hom ≫ deflationHomology A U n ≫
        (tateNegIsoHomology (Rep.quotientToInvariants A U) m n hmn).inv :=
  rfl

end DeflationTateNeg

section DeflationTateNegOne

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (U : Subgroup G) [U.Normal] [Finite U]

-- `G/U` is finite because `G` is; pin the same `Fintype.ofFinite` instance used
-- throughout the deflation development so that `modifiedHomologyZeroIsoTateNegOne
-- (Rep.quotientToInvariants A U)` resolves to a single instance and its `hom`/`inv` cancel on
-- the nose in the degree-`(-1)` conjugation/telescoping lemmas.
noncomputable instance : Fintype (G ⧸ U) := Fintype.ofFinite _

-- `omit [Finite G] [Finite U]`: this is definitional (`rfl`) and only
-- accidentally carries the section finiteness; the profinite proof stack
-- instantiates it at the (non-`Fintype`) profinite ambient `G` (target route of
-- `normToInvariants_layer_shift`), so it must not require `[Finite G]`.
omit [Finite G] [Finite U] in
/-- Coercion of the coefficient norm's target action: for `g : G`, the action of
`ḡ = g mod U` on `A^U` is `A.ρ g` on underlying vectors (`ofQuotient`/`subrepresentation`). -/
lemma fixedRep_rho_coe (g : G) (v : (Rep.quotientToInvariants A U).V) :
    (((Rep.quotientToInvariants A U).ρ (g : G ⧸ U)) v : A.V) = A.ρ g (v : A.V) :=
  rfl

-- `[Finite G]` `omit`-ted: this coercion identity is definitional, so it is usable
-- over a profinite ambient `G` (consumed by `normToInvariants_layer_shift_profinite`).
omit [Finite G] [U.Normal] in
lemma normToInvariants_coe (x : A.V) :
    (normToInvariants A U x : A.V) = normEndo A U x :=
  rfl

/-- The coefficient norm `N_U : A → A^U` carries the norm kernel `{}_{N_G}A`
into the norm kernel `{}_{N_{G/U}}(A^U)`: this is the fact that
`N_{G/U} ∘ N_U = N_G` (the factorisation of the full-group norm through the
layer norm), so `N_G a = 0` implies `N_{G/U}(N_U a) = 0`.

(`\label{profinite-cohom:deflation}` clause (iii): `N_U` carries `{}_{N_G}A`
into `{}_{N_{G/U}}A^U`.) -/
-- blueprint.tex profinite-cohom:deflation (clause (iii): N_U carries {}_{N_G}A → {}_{N_{G/U}}A^U)
theorem normToInvariants_mem_normKer (c : normKer A) :
    normToInvariants A U (c : A.V) ∈ normKer (Rep.quotientToInvariants A U) := by
  classical
  rw [normKer, LinearMap.mem_ker]
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero]
  -- The layer norm of `N_U c` equals `∑_{g ∈ G} ρ(g) c = N_G c = 0`.
  have hc : ∑ g : G, A.ρ g (c : A.V) = 0 := by
    have h1 : Representation.norm A.ρ (c : A.V) = 0 := LinearMap.mem_ker.1 c.2
    rwa [Representation.norm, LinearMap.sum_apply] at h1
  rw [← hc]
  rw [Representation.norm, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
  rw [← Fintype.sum_fiberwise (QuotientGroup.mk : G → G ⧸ U) (fun g => A.ρ g (c : A.V))]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
  -- `((Rep.quotientToInvariants).ρ q (N_U c) : A) = A.ρ g₀ (N_U c) = ∑_{τ ∈ U} A.ρ (g₀ τ) c`.
  rw [fixedRep_rho_coe, normToInvariants_coe, normEndo_apply, map_sum]
  -- bijection `U ≃ {h // h ≡ g₀}`, `τ ↦ g₀ τ`.
  let : Fintype (↥U) := Fintype.ofFinite _
  refine Fintype.sum_bijective
    (fun τ : U => (⟨g₀ * (τ : G), by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 τ.2, mul_one]⟩ :
        {h : G // (QuotientGroup.mk h : G ⧸ U) = QuotientGroup.mk g₀}))
    ?_ (fun τ => A.ρ g₀ (A.ρ (τ : G) (c : A.V)))
    (fun h => A.ρ (h : G) (c : A.V)) (fun τ => ?_)
  · constructor
    · intro τ σ h
      have : g₀ * (τ : G) = g₀ * (σ : G) := congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel this)
    · rintro ⟨h, hh⟩
      refine ⟨⟨g₀⁻¹ * h, ?_⟩, ?_⟩
      · exact QuotientGroup.eq.1 hh.symm
      · exact Subtype.ext (by simp)
  · simp only [← Module.End.mul_apply, ← map_mul]

/-- The coefficient norm restricted to norm kernels,
`N_U : {}_{N_G}A → {}_{N_{G/U}}(A^U)` (`\label{profinite-cohom:deflation}`
clause (iii)). -/
-- blueprint.tex profinite-cohom:deflation (clause (iii): N_U : {}_{N_G}A → {}_{N_{G/U}}A^U)
noncomputable def coeffNormNormKer :
    normKer A →ₗ[k] normKer (Rep.quotientToInvariants A U) :=
  LinearMap.codRestrict _ ((normToInvariants A U).comp (normKer A).subtype)
    (normToInvariants_mem_normKer A U)

/-- Underlying-vector value of `coeffNormNormKer`: on `A.V` it is the norm
endomorphism `N_U = ∑_{τ ∈ U} A.ρ τ`. -/
lemma coeffNormNormKer_coe (x : normKer A) :
    ((coeffNormNormKer A U x : (Rep.quotientToInvariants A U).V) : A.V) = normEndo A U (x : A.V) :=
  rfl

/-- Value of `coeffNormNormKer` in `A^U`: it is the coefficient norm `normToInvariants`. -/
lemma coeffNormNormKer_apply_val (x : normKer A) :
    (coeffNormNormKer A U x : (Rep.quotientToInvariants A U).V) = normToInvariants A U (x : A.V) :=
  rfl

omit [Finite G] in
/-- The coefficient norm `N_U` carries the augmentation submodule `I_G A` into
`I_{G/U}(A^U)` at the level of underlying modules: `N_U(σ·a - a) = ρ̄(σ̄)(N_U a) - N_U a`. -/
lemma normToInvariants_coinvariantsKer_le :
    Representation.Coinvariants.ker A.ρ ≤
      (Representation.Coinvariants.ker (Rep.quotientToInvariants A U).ρ).comap
        (normToInvariants A U) := by
  rw [Representation.Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨g, a⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  have key : normToInvariants A U (A.ρ g a - a)
      = (Rep.quotientToInvariants A U).ρ (g : G ⧸ U)
        (normToInvariants A U a) - normToInvariants A U a := by
    apply Subtype.ext
    rw [AddSubgroupClass.coe_sub, fixedRep_rho_coe]
    simp only [normToInvariants_coe]
    rw [map_sub, ← rho_comp_normEndo]
  rw [key]
  exact Representation.Coinvariants.sub_mem_ker _ _

/-- The coefficient norm `N_U` carries the augmentation submodule `I_G A` into
`I_{G/U}(A^U)` (`\label{profinite-cohom:deflation}` clause (iii)), so it descends
to the modified-homology quotients `{}_{N_G}A / I_G A → {}_{N_{G/U}}A^U /
I_{G/U}A^U`. Stated as the `Submodule.mapQ` compatibility condition. -/
-- blueprint.tex profinite-cohom:deflation (clause (iii): N_U carries I_G A → I_{G/U}A^U)
theorem coeffNormNormKer_augmentation_le :
    (Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype ≤
      ((Representation.Coinvariants.ker (Rep.quotientToInvariants A U).ρ).comap
          (normKer (Rep.quotientToInvariants A U)).subtype).comap (coeffNormNormKer A U) := by
  intro c hc
  rw [Submodule.mem_comap] at hc ⊢
  rw [Submodule.mem_comap]
  -- `(coeffNormNormKer A U c : (Rep.quotientToInvariants).V) = normToInvariants A U (c : A.V)`.
  exact normToInvariants_coinvariantsKer_le A U hc

/-- **Deflation on Tate cohomology in degree `-1`**
(`\label{profinite-cohom:deflation}` clause (iii)):

  Ĥ⁻¹(G, A) ⟶ Ĥ⁻¹(G/U, A^U).

Under the degree-`(-1)` modified-homology presentation
`Ĥ⁻¹(G/X, A^X) ≅ {}_{N_{G/X}}(A^X) / I_{G/X} A^X`
(`modifiedHomologyZeroIsoTateNegOne`), deflation is the map induced by the
coefficient norm `N_U : A → A^U` (`coeffNorm`/`normToInvariants`), which carries
`{}_{N_G}A` into `{}_{N_{G/U}}A^U` (`normToInvariants_mem_normKer`) and `I_G A`
into `I_{G/U}A^U` (`coeffNormNormKer_augmentation_le`). The load-bearing arrow
direction is source `G`, target `G/U`. The general layer form over `G/V` with
coefficients `A^V` is obtained by specialising `A := Rep.quotientToInvariants A V`, `U := U/V`. -/
-- blueprint.tex profinite-cohom:deflation (clause (iii): degree -1)
noncomputable def deflationTateNegOne :
    (tateCohomologyFunctor (-1)).obj A ⟶
      (tateCohomologyFunctor (-1)).obj (Rep.quotientToInvariants A U) :=
  (modifiedHomologyZeroIsoTateNegOne A).inv ≫
    ModuleCat.ofHom
      (Submodule.mapQ _ _ (coeffNormNormKer A U) (coeffNormNormKer_augmentation_le A U)) ≫
    (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U)).hom

/-- Over `⊥` the coefficient norm on norm kernels
`coeffNormNormKer A ⊥ : {}_{N_G}A → {}_{N_{G/⊥}}(A^⊥)` is, on underlying vectors,
the identity — i.e. it is exactly the canonical coefficient identification
`A ≅ A^⊥` (`botLayerSourceCoeffLinearEquiv`), with no genuine norm contribution.
(Faithfulness support for `deflationTateNegOne_bot`.) -/
-- blueprint.tex profinite-cohom:deflation (clause (iii): trivial layer, coeff norm = id)
lemma coeffNormNormKer_bot_coe (c : normKer A) :
    ((coeffNormNormKer A (⊥ : Subgroup G) c : (Rep.quotientToInvariants A
      (⊥ : Subgroup G)).V) : A.V)
      = (c : A.V) := by
  change (normToInvariants A (⊥ : Subgroup G) (c : A.V) : A.V) = (c : A.V)
  rw [normToInvariants_coe, normEndo_bot]

/-- **`deflationTateNegOne` over the trivial subgroup `⊥`.**

By definition `deflationTateNegOne A ⊥` is the composite

  Ĥ⁻¹(G, A) ≅ {}_{N_G}A / I_G A
    --mapQ (coeffNormNormKer A ⊥)-->
  {}_{N_{G/⊥}}(A^⊥) / I_{G/⊥} A^⊥ ≅ Ĥ⁻¹(G/⊥, A^⊥),

where the outer isomorphisms are `modifiedHomologyZeroIsoTateNegOne`.  Over `⊥`
the middle map `coeffNormNormKer A ⊥` carries no genuine norm contribution: on
underlying vectors it is the identity (`coeffNormNormKer_bot_coe`,
`normEndo_bot`).  Hence `deflationTateNegOne A ⊥` is the canonical isomorphism
`Ĥ⁻¹(G, A) ≅ Ĥ⁻¹(G/⊥, A^⊥)` induced purely by the coefficient identification
`A ≅ A^⊥`.  This feeds the trivial-layer identity
`tateProfiniteTransition_self_negOne` (`profinite-cohom-4-1-1-1-2`). -/
-- blueprint.tex profinite-cohom:deflation (clause (iii): trivial layer characterization)
theorem deflationTateNegOne_bot :
    deflationTateNegOne A (⊥ : Subgroup G) =
      (modifiedHomologyZeroIsoTateNegOne A).inv ≫
        ModuleCat.ofHom
          (Submodule.mapQ _ _ (coeffNormNormKer A (⊥ : Subgroup G))
            (coeffNormNormKer_augmentation_le A (⊥ : Subgroup G))) ≫
        (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A (⊥ : Subgroup G))).hom :=
  rfl

end DeflationTateNegOne

section DeflationChain

/-!
## The `α_{-i}` chain maps (`\label{profinite-cohom:deflation-chain}`, part 1)

With `G` finite and `U ⊴ G`, the blueprint's chain-level deflation in low degrees
(`\label{profinite-cohom:deflation-chain}`) is built from the `G`-maps
```
  α_{-i} : X_{-i}^{(G/U)} ⟶ X_{-i}^{(G)},
  (σ₀U,…,σ_{i-1}U) ↦ ∑_{τ₀,…,τ_{i-1} ∈ U} (σ₀τ₀,…,σ_{i-1}τ_{i-1}),
```
where the source `X_{-i}^{(G/U)} = k[(G/U)ⁱ]` (`negTerm k (G ⧸ U) i`) is regarded
as a `G`-representation by *restriction* along the quotient `G ↠ G/U`
(`Rep.res (QuotientGroup.mk' U) …`), and the target is `X_{-i}^{(G)} = k[Gⁱ]`
(`negTerm k G i`).

The value `∑_{τ ∈ Uⁱ} (σ·τ)` is exactly the sum of all `Gⁱ`-basis tuples lying
over the coset tuple `(σ₀U,…,σ_{i-1}U)` — i.e. over the *fibre* of the
coordinatewise quotient `π : Gⁱ → (G/U)ⁱ`. We therefore *define* `α_{-i}` by the
manifestly representative-independent fibre sum (`alphaNegD`), and record the
blueprint's coset-representative formula as `alphaNegD_single_eq_coset`.
-/

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (U : Subgroup G) [U.Normal] [DecidablePred (· ∈ U)]

/-- The `k`-linear map underlying `α_{-i} : k[(G/U)ⁱ] → k[Gⁱ]`.  On a basis coset
tuple `q` it is the sum of all `Gⁱ`-basis tuples `g` lying over `q` under the
coordinatewise quotient `π g = (g₀U,…)`; this fibre is precisely the product of
cosets `∏ⱼ σⱼU`, so the value is the blueprint's `∑_{τ ∈ Uⁱ}(σ·τ)` and is
manifestly independent of the chosen representatives `σ`. -/
-- blueprint.tex profinite-cohom:deflation-chain (the G-map α_{-i}, fibre-sum form)
noncomputable def alphaNegD (i : ℕ) :
    MonoidAlgebra k (Fin i → G ⧸ U) →ₗ[k] MonoidAlgebra k (Fin i → G) :=
  Finsupp.lift (MonoidAlgebra k (Fin i → G)) k (Fin i → G ⧸ U) (fun q =>
      ∑ g : Fin i → G,
        if (fun j => (QuotientGroup.mk (g j) : G ⧸ U)) = q then
          MonoidAlgebra.single g (1 : k) else 0) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

omit [U.Normal] in
theorem alphaNegD_single (i : ℕ) (q : Fin i → G ⧸ U) (r : k) :
    alphaNegD U i (MonoidAlgebra.single q r) =
      ∑ g : Fin i → G,
        if (fun j => (QuotientGroup.mk (g j) : G ⧸ U)) = q then
          MonoidAlgebra.single g r else 0 := by
  rw [alphaNegD]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [show (MonoidAlgebra.coeffLinearEquiv k) (MonoidAlgebra.single q r)
      = Finsupp.single q r from rfl, Finsupp.lift_apply, Finsupp.sum_single_index]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_ite, smul_zero, MonoidAlgebra.smul_single', mul_one]
  · simp

/-- The blueprint's coset-representative formula for `α_{-i}`: choosing any
representatives `σ` of a coset tuple, `α_{-i}(σ₀U,…,σ_{i-1}U) =
∑_{τ ∈ Uⁱ}(σ₀τ₀,…,σ_{i-1}τ_{i-1})`.  (Faithfulness of `alphaNegD` w.r.t.
`\label{profinite-cohom:deflation-chain}`.) -/
-- blueprint.tex profinite-cohom:deflation-chain (α_{-i} on representatives, ∑ over Uⁱ)
theorem alphaNegD_single_eq_coset (i : ℕ) (σ : Fin i → G) (r : k) :
    alphaNegD U i (MonoidAlgebra.single (fun j => (QuotientGroup.mk (σ j) : G ⧸ U)) r) =
      ∑ τ : Fin i → U, MonoidAlgebra.single (fun j => σ j * (τ j : G)) r := by
  rw [alphaNegD_single, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun (τ : Fin i → U) _ => fun j => σ j * (τ j : G)) ?_ ?_ ?_ ?_).symm
  · -- lands in the fibre of `π σ`
    intro τ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    funext j
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (τ j).2, mul_one]
  · -- injective
    intro τ₁ _ τ₂ _ h
    funext j
    exact Subtype.ext (mul_left_cancel (congrFun h j))
  · -- surjective
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨fun j => ⟨(σ j)⁻¹ * g j, ?_⟩, Finset.mem_univ _, ?_⟩
    · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        ← congrFun hg j, inv_mul_cancel]
    · funext j; simp [mul_inv_cancel_left]
  · intro τ _; rfl

/-- Equivariance of `α_{-i}` for the restricted `G`-action: it intertwines the
diagonal `G`-action on `k[(G/U)ⁱ]` (via `G ↠ G/U`) with that on `k[Gⁱ]`.  The
fibre sum makes this immediate: translating `g ↦ g₀·g` matches `q ↦ (g₀U)·q`. -/
theorem alphaNegD_comm (i : ℕ) (g₀ : G) (x : MonoidAlgebra k (Fin i → G ⧸ U)) :
    alphaNegD U i
        ((Representation.ofMulAction k (G ⧸ U) (Fin i → G ⧸ U)) (QuotientGroup.mk g₀) x)
      = (Representation.ofMulAction k G (Fin i → G)) g₀ (alphaNegD U i x) := by
  refine MonoidAlgebra.induction_linear x ?_ ?_ ?_
  · simp
  · intro a b h₁ h₂; simp only [map_add, h₁, h₂]
  · intro q r
    rw [ofMulAction_single, alphaNegD_single, alphaNegD_single, map_sum]
    simp only [apply_ite ((Representation.ofMulAction k G (Fin i → G)) g₀), map_zero,
      ofMulAction_single]
    refine Fintype.sum_bijective (fun g : Fin i → G => g₀⁻¹ • g) (MulAction.bijective g₀⁻¹) _ _
      fun g => ?_
    have hgg : g₀ • g₀⁻¹ • g = g := by rw [smul_smul, mul_inv_cancel, one_smul]
    rw [hgg]
    -- the two `if` conditions are equivalent
    have hiff : ((fun j => (QuotientGroup.mk ((g₀⁻¹ • g) j) : G ⧸ U)) = q)
        ↔ ((fun j => (QuotientGroup.mk (g j) : G ⧸ U)) = (QuotientGroup.mk g₀ : G ⧸ U) • q) := by
      constructor
      · intro hc; funext j
        have := congrFun hc j
        rw [Pi.smul_apply, smul_eq_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at this
        rw [Pi.smul_apply, smul_eq_mul, ← this, ← mul_assoc, mul_inv_cancel, one_mul]
      · intro hc; funext j
        have := congrFun hc j
        rw [Pi.smul_apply, smul_eq_mul] at this
        rw [Pi.smul_apply, smul_eq_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, this,
          ← mul_assoc, inv_mul_cancel, one_mul]
    by_cases h : (fun j => (QuotientGroup.mk (g j) : G ⧸ U)) = (QuotientGroup.mk g₀ : G ⧸ U) • q
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.mp hc))]

/-- The `G`-map `α_{-i} : X_{-i}^{(G/U)} ⟶ X_{-i}^{(G)}` of
`\label{profinite-cohom:deflation-chain}`, delivered as a morphism of `Rep k G`
(the source is the `G/U`-representation `negTerm k (G ⧸ U) i` restricted to `G`
along `G ↠ G/U`).  See `alphaNegD_single_eq_coset` for the blueprint's
coset-representative formula `∑_{τ ∈ Uⁱ}(σ·τ)`. -/
-- blueprint.tex profinite-cohom:deflation-chain (α_{-i} as a Rep k G morphism)
noncomputable def alphaNeg (i : ℕ) :
    Rep.res (QuotientGroup.mk' U) (negTerm k (G ⧸ U) i) ⟶ negTerm k G i :=
  Rep.homEquiv.symm
    { toLinearMap := alphaNegD U i
      isIntertwining' := fun g => by
        refine LinearMap.ext fun x => ?_
        exact alphaNegD_comm U i g x }

@[simp]
theorem alphaNeg_hom_apply (i : ℕ) (x : MonoidAlgebra k (Fin i → G ⧸ U)) :
    (alphaNeg U i).hom x = alphaNegD U i x := rfl

omit [U.Normal] in
/-- **Chain-map lemma** for the `α_{-i}` on the truncated negative complex
`τ_{≤-2}` (`\label{profinite-cohom:deflation-chain}`): `α` commutes with the
differentials `∂_{-i}` of the negative standard complex, i.e.
`∂_{-i}^{(G)} ∘ α_{-i} = α_{-(i+1)} ∘ ∂_{-i}^{(G/U)}`.  (`negDiff` on the source
is restricted along `G ↠ G/U`.)  The blueprint's proof is a direct computation
with the `∂_{-i}` formula, the inner sums over `U` matching the extra summation
over `G` distinguishing `∂_{-i}` from `∂_i`; deferred as scaffolded. -/
-- blueprint.tex profinite-cohom:deflation-chain (α_{-i} is a chain map on τ_{≤-2})
theorem alphaNegD_comp_negD (i : ℕ) :
    (negD (k := k) (G := G) i).comp (alphaNegD U i)
      = (alphaNegD U (i + 1)).comp (negD (k := k) (G := G ⧸ U) i) := by
  -- Check the equality of `k`-linear maps on the basis `single q 1`.
  refine MonoidAlgebra.lhom_ext' fun q => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply]
  -- Goal: `∂_{-i}^{(G)}(α_{-i}(q)) = α_{-(i+1)}(∂_{-i}^{(G/U)}(q))`.
  -- Both composites reduce to the common middle term `M`: a double sum over the
  -- insertion position `p : Fin (i+1)` and over all `Gⁱ⁺¹`-tuples `h` lying over
  -- `q` after deleting the `p`-th coordinate (`removeNth p (π h) = q`).
  set M : MonoidAlgebra k (Fin (i + 1) → G) :=
    ∑ p : Fin (i + 1), ∑ h : Fin (i + 1) → G,
      (if (fun j => (QuotientGroup.mk (h (p.succAbove j)) : G ⧸ U)) = q
        then MonoidAlgebra.single h ((-1 : k) ^ (p : ℕ)) else 0) with hM
  trans M
  · -- LHS = M : expand `α_{-i}` as a fibre sum, apply `∂_{-i}^{(G)}`, then reindex
    -- `(g, τ) ↦ insertNth p τ g` bijectively onto `Gⁱ⁺¹`.
    rw [alphaNegD_single, map_sum]
    have step : ∀ g : Fin i → G,
        negD (k := k) (G := G) i
            (if (fun j => (QuotientGroup.mk (g j) : G ⧸ U)) = q
              then MonoidAlgebra.single g (1 : k) else 0)
          = ∑ p : Fin (i + 1), ∑ τ : G,
              (if (fun j => (QuotientGroup.mk (g j) : G ⧸ U)) = q
                then MonoidAlgebra.single (Fin.insertNth p τ g) ((-1 : k) ^ (p : ℕ))
                else 0) := by
      intro g
      split_ifs with hg
      · rw [negD_single]; simp only [one_mul]
      · simp
    simp_rw [step]
    rw [Finset.sum_comm, hM]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
    refine Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => G) p) _ _ ?_
    rintro ⟨τ, g⟩
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
  · -- M = RHS : expand `∂_{-i}^{(G/U)}(q)`, apply `α_{-(i+1)}` as a fibre sum, then
    -- for fixed `h` only the coset `ρ = π(h p)` contributes to the inner `∑_{G/U}`.
    rw [hM, negD_single]
    simp only [map_sum, alphaNegD_single, one_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    symm
    rw [Finset.sum_eq_single (QuotientGroup.mk (h p) : G ⧸ U)]
    · refine if_congr ?_ rfl rfl
      rw [Fin.eq_insertNth_iff]
      constructor
      · rintro ⟨-, h2⟩; exact h2
      · intro hC; exact ⟨rfl, hC⟩
    · intro ρ _ hρ
      refine ite_eq_right ?_
      rw [Fin.eq_insertNth_iff]
      rintro ⟨h1, -⟩
      exact hρ h1.symm
    · intro hcon; exact absurd (Finset.mem_univ _) hcon

/-- The chain-map lemma at the level of `Rep k G` morphisms:
`α_{-i} ≫ ∂_{-i}^{(G)} = ∂_{-i}^{(G/U)} ≫ α_{-(i+1)}` on the truncated negative
standard complexes (`\label{profinite-cohom:deflation-chain}`). -/
-- blueprint.tex profinite-cohom:deflation-chain (chain map, morphism level)
theorem alphaNeg_chain_map (i : ℕ) :
    alphaNeg U i ≫ negDiff (k := k) (G := G) i
      = (Rep.resFunctor (QuotientGroup.mk' U)).map (negDiff (k := k) (G := G ⧸ U) i) ≫
          alphaNeg U (i + 1) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  refine MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring ?_
  change negD i (alphaNegD U i (MonoidAlgebra.single x (1 : k)))
      = alphaNegD U (i + 1) (negD i (MonoidAlgebra.single x (1 : k)))
  have h := LinearMap.congr_fun (alphaNegD_comp_negD U i) (MonoidAlgebra.single x (1 : k))
  simp only [LinearMap.comp_apply] at h
  rw [h]

end DeflationChain

section TruncHomComplex

/-!
## The truncated Hom-complex `τ_{≤-2} Hom_G(X•, A)`
(`\label{profinite-cohom:deflation-chain}`, part 3)

With `G` finite and `A : Rep k G`, the negative standard complex `X_{-•}^{(G)}`
(`NegativeStandardComplex.lean`) is a chain complex `∂_{-i} : X_{-i} ⟶ X_{-(i+1)}`
in the terms `X_{-i} = negTerm k G i` (`i ≥ 1`).  Applying the contravariant
`Hom_{Rep k G}(-, A)` turns it into a *cochain* complex
`Hom_G(X_{-i}, A)` whose (cohomological) degree is `-i` and whose differential
`Hom_G(X_{-(i+1)}, A) → Hom_G(X_{-i}, A)` is precomposition with `∂_{-i}`.

The blueprint's *truncation* `τ_{≤-2}` keeps the terms in degrees `≤ -2`, i.e.
`i ≥ 2`.  We model it by an honest `ℕ`-indexed **chain** complex of `k`-modules
`truncHomComplex A : ChainComplex (ModuleCat k) ℕ`, where the index `n`
measures the depth into the negative tail (`n ↔ i = n + 2`, cohomological degree
`-(n+2)`); the chain differential `X_{n+1} ⟶ X_n` decreases `n` (increases the
cohomological degree from `-(n+3)` to `-(n+2)`), so this is exactly the
truncated Tate cochain complex in degrees `≤ -2`, capped above at `-2` (`n = 0`)
and unbounded below.  Precomposition with `∂` is the `k`-linear
`CategoryTheory.Linear.leftComp` on the (`k`-linear) hom-modules of `Rep k G`.
-/

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)

/-- Degree-`n` term of `τ_{≤-2} Hom_G(X•, A)`: the `k`-module
`Hom_{Rep k G}(X_{-(n+2)}, A) = Hom_{Rep k G}(negTerm k G (n+2), A)`. -/
-- blueprint.tex profinite-cohom:deflation-chain (τ_{≤-2} Hom_G(X•,A), term in degree -(n+2))
@[implicit_reducible]
noncomputable def truncHomTerm (n : ℕ) : ModuleCat.{u} k :=
  ModuleCat.of k (negTerm k G (n + 2) ⟶ A)

/-- The differential `X_{n+1} ⟶ X_n` of `τ_{≤-2} Hom_G(X•,A)`: precomposition with
the negative differential `∂_{-(n+2)} : X_{-(n+2)} ⟶ X_{-(n+3)}`, i.e. the
`k`-linear `leftComp` sending `f : X_{-(n+3)} ⟶ A` to `∂_{-(n+2)} ≫ f`. -/
-- blueprint.tex profinite-cohom:deflation-chain (differential of τ_{≤-2} Hom_G(X•,A))
noncomputable def truncHomD (n : ℕ) : truncHomTerm A (n + 1) ⟶ truncHomTerm A n :=
  ModuleCat.ofHom (Linear.leftComp k A (negDiff (k := k) (G := G) (n + 2)))

-- Transparent wrapper (`ModuleCat.ofHom` of precomposition with the known `negDiff`).
attribute [implicit_reducible] truncHomD

lemma truncHomD_hom_apply (n : ℕ) (f : negTerm k G (n + 1 + 2) ⟶ A) :
    (truncHomD A n).hom f = negDiff (k := k) (G := G) (n + 2) ≫ f := rfl

/-- The differentials of `τ_{≤-2} Hom_G(X•, A)` compose to zero: precomposition with
`∂ ≫ ∂ = 0` (`negDiff_comp_negDiff`). -/
lemma truncHomD_comp_truncHomD (n : ℕ) : truncHomD A (n + 1) ≫ truncHomD A n = 0 := by
  ext w
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, truncHomD_hom_apply, truncHomD_hom_apply,
    ← Category.assoc, negDiff_comp_negDiff, Limits.zero_comp, ModuleCat.hom_zero,
    LinearMap.zero_apply]

/-- The **truncated Hom-cochain complex** `τ_{≤-2} Hom_G(X•^{(G)}, A)` of
`\label{profinite-cohom:deflation-chain}`, delivered as a genuine complex object
`ChainComplex (ModuleCat k) ℕ` (index `n ↔` cohomological degree `-(n+2)`).
Its differential is `d²=0` because `∂_{-(n+2)} ≫ ∂_{-(n+3)} = 0`
(`negDiff_comp_negDiff`). -/
-- blueprint.tex profinite-cohom:deflation-chain (the complex τ_{≤-2} Hom_G(X•^{(G)},A))
@[implicit_reducible]
noncomputable def truncHomComplex : ChainComplex (ModuleCat.{u} k) ℕ :=
  ChainComplex.of (truncHomTerm A) (truncHomD A) (truncHomD_comp_truncHomD A)

@[simp]
lemma truncHomComplex_X (n : ℕ) : (truncHomComplex A).X n = truncHomTerm A n := rfl

lemma truncHomComplex_d (n : ℕ) :
    (truncHomComplex A).d (n + 1) n = truncHomD A n := by
  simp [truncHomComplex]

end TruncHomComplex

section DeflationCochain

/-!
## The chain-level deflation cochain map `def = (α_{-i}^*, (N_U)_*)`
(`\label{profinite-cohom:deflation-chain}`, part 4)

The chain-level deflation
`def : τ_{≤-2} Hom_G(X•^{(G)}, A) → τ_{≤-2} Hom_{G/U}(X•^{(G/U)}, A^U)`
is, in each negative degree `-i` (`i ≥ 2`), the composite
```
  Hom_G(X_{-i}^{(G)}, A)  --α_{-i}^*-->  Hom_G(res X_{-i}^{(G/U)}, A)
                          --(N_U)_*-->  Hom_{G/U}(X_{-i}^{(G/U)}, A^U),
```
where `α_{-i}^*` is precomposition with the `G`-map `alphaNeg U i` of
`profinite-cohom-3-3-2` (dualising the first factor) and `(N_U)_*` is the
norm-adjunction `normAdj`: a `G`-map `res_{G↠G/U} M ⟶ A` postcomposed with the
coefficient norm `N_U : A → A^U` (`normToInvariants`, equivalently `coeffNorm`
via `A → A_U`, see `coeffNorm_hom_apply_mk`) becomes a `G/U`-map `M ⟶ A^U`.
-/

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (U : Subgroup G) [U.Normal] [DecidablePred (· ∈ U)] [Finite U]

/-- The **norm adjunction morphism** `(N_U)_*` on a single term: a `G`-map
`h : res_{G↠G/U} M ⟶ A` (`M : Rep k (G/U)`) becomes the `G/U`-map
`M ⟶ A^U`, `x ↦ N_U (h x)`, postcomposing with the coefficient norm
`N_U : A → A^U` (`normToInvariants`).  `G/U`-equivariance uses `hom_comm_apply`
for `h` (with the restricted action `(res M).ρ ḡ = M.ρ ḡ`) together with
`rho_comp_normEndo`. -/
-- blueprint.tex profinite-cohom:deflation-chain ((N_U)_* on Hom terms)
noncomputable def normAdjMor {M : Rep k (G ⧸ U)}
    (h : Rep.res (QuotientGroup.mk' U) M ⟶ A) : M ⟶ Rep.quotientToInvariants A U :=
  Rep.ofHom
    { toLinearMap := (normToInvariants A U).comp h.hom.toLinearMap
      isIntertwining' := fun q => by
        refine QuotientGroup.induction_on q fun g₀ => LinearMap.ext fun x => ?_
        simp only [LinearMap.comp_apply]
        have hc : h.hom.toLinearMap (M.ρ (QuotientGroup.mk g₀) x)
            = A.ρ g₀ (h.hom.toLinearMap x) := hom_comm_apply h g₀ x
        rw [hc]
        apply Subtype.ext
        rw [normToInvariants_coe, fixedRep_rho_coe, normToInvariants_coe, rho_comp_normEndo] }

omit [Finite G] [DecidablePred fun x ↦ x ∈ U] in
@[simp]
lemma normAdjMor_hom_apply {M : Rep k (G ⧸ U)}
    (h : Rep.res (QuotientGroup.mk' U) M ⟶ A) (x : M.V) :
    ((normAdjMor A U h).hom.toLinearMap x : A.V) = normEndo A U (h.hom.toLinearMap x) := rfl

/-- The norm adjunction `(N_U)_*` as a `k`-linear map on the hom-modules:
`Hom_G(res_{G↠G/U} M, A) →ₗ[k] Hom_{G/U}(M, A^U)`. -/
-- blueprint.tex profinite-cohom:deflation-chain ((N_U)_* as a k-linear map on Hom)
noncomputable def normAdj {M : Rep k (G ⧸ U)} :
    (Rep.res (QuotientGroup.mk' U) M ⟶ A) →ₗ[k] (M ⟶ Rep.quotientToInvariants A U) where
  toFun h := normAdjMor A U h
  map_add' h₁ h₂ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    change (normToInvariants A U).comp (h₁ + h₂).hom.toLinearMap
        = ((normAdjMor A U h₁).hom + (normAdjMor A U h₂).hom).toLinearMap
    rw [add_hom, Representation.IntertwiningMap.add_toLinearMap,
      Representation.IntertwiningMap.add_toLinearMap, LinearMap.comp_add]
    rfl
  map_smul' r h := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    simp only [normAdjMor, Rep.hom_ofHom]
    change (normToInvariants A U).comp (r • h.hom.toLinearMap)
        = r • (normToInvariants A U).comp h.hom.toLinearMap
    rw [LinearMap.comp_smul]

omit [Finite ↥U] in
/-- The fibre sum `α_{-i}` lands in the `U`-invariants of `X_{-i}^{(G)}`: for
`u ∈ U`, left translation by `u` fixes `alphaNegD U i x`, because `u·(-)`
permutes each fibre of `G ↠ G/U` inside the sum defining `α`. -/
-- blueprint.tex profinite-cohom:deflation-chain (α_{-i} lands in the U-invariants)
lemma alphaNegD_mem_invariants (i : ℕ) (u : U) (x : MonoidAlgebra k (Fin i → G ⧸ U)) :
    (negTerm k G i).ρ (u : G) (alphaNegD U i x) = alphaNegD U i x := by
  have h := alphaNegD_comm U i (u : G) x
  have hu : (QuotientGroup.mk (u : G) : G ⧸ U) = 1 := (QuotientGroup.eq_one_iff _).2 u.2
  rw [hu] at h
  simp only [map_one, Module.End.one_eq_id, LinearMap.id_apply] at h
  exact h.symm

omit [Finite ↥U] in
/-- For a `G`-morphism `f : X_{-i}^{(G)} ⟶ A`, the value `f(α_{-i} x)` is
`U`-invariant: `α_{-i} x` is `U`-invariant (`alphaNegD_mem_invariants`) and `f`
is `G`-equivariant, so `ρ(u)(f(α x)) = f(ρ(u)(α x)) = f(α x)`.  This is what makes
the corestriction-only chain-level deflation well-defined. -/
-- blueprint.tex profinite-cohom:deflation-chain (f(α x) is U-invariant)
lemma alphaComp_mem_invariants (i : ℕ) (f : negTerm k G i ⟶ A)
    (x : MonoidAlgebra k (Fin i → G ⧸ U)) :
    f.hom.toLinearMap (alphaNegD U i x) ∈ invariants (A.ρ.comp U.subtype) := by
  refine (mem_invariants _ _).2 fun u => ?_
  have hcomm := hom_comm_apply f (u : G) (alphaNegD U i x)
  rw [alphaNegD_mem_invariants (i := i) (u := u) (x := x)] at hcomm
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
  exact hcomm.symm

/-- The degree-`i` chain-level deflation on a single Hom term: precompose the
`G`-morphism `f : X_{-i}^{(G)} ⟶ A` with the `G`-map `α_{-i}` (`alphaNeg U i`)
and **corestrict** the result to the `U`-invariants `A^U`.  There is *no*
coefficient-norm `N_U` here: `f(α x)` is already `U`-invariant
(`alphaComp_mem_invariants`), so re-averaging by `N_U` would over-count by the
factor `|U|`.  The coefficient norm belongs on the `z`/homology side, matching
the blueprint pair `(α_{-i}^*, (N_U)_*)`. -/
-- blueprint.tex profinite-cohom:deflation-chain (chain-level def = corestrict(f ∘ α))
noncomputable def alphaCompMor (i : ℕ) (f : negTerm k G i ⟶ A) :
    negTerm k (G ⧸ U) i ⟶ Rep.quotientToInvariants A U :=
  Rep.ofHom
    { toLinearMap :=
        LinearMap.codRestrict _ (f.hom.toLinearMap ∘ₗ alphaNegD U i)
          (fun x => alphaComp_mem_invariants A U i f x)
      isIntertwining' := fun q => by
        refine QuotientGroup.induction_on q fun g₀ => LinearMap.ext fun x => ?_
        apply Subtype.ext
        change f.hom.toLinearMap (alphaNegD U i
            ((Representation.ofMulAction k (G ⧸ U) (Fin i → G ⧸ U))
              (QuotientGroup.mk g₀) x))
            = A.ρ g₀ (f.hom.toLinearMap (alphaNegD U i x))
        rw [alphaNegD_comm]
        exact hom_comm_apply f g₀ (alphaNegD U i x) }

omit [Finite ↥U] in
@[simp]
lemma alphaCompMor_coe (i : ℕ) (f : negTerm k G i ⟶ A) (x : MonoidAlgebra k (Fin i → G ⧸ U)) :
    ((alphaCompMor A U i f).hom.toLinearMap x : A.V) = f.hom.toLinearMap (alphaNegD U i x) :=
  rfl

/-- The degree-`i` component of the deflation cochain map: precompose with the
`α_{-i}` of `profinite-cohom-3-3-2` (`α_{-i}^*`) and corestrict to the
`U`-invariants `A^U` (`alphaCompMor`).  A `k`-linear map
`Hom_G(X_{-i}^{(G)}, A) →ₗ[k] Hom_{G/U}(X_{-i}^{(G/U)}, A^U)`.  The coefficient
norm `N_U` is deliberately *not* applied here (see `alphaCompMor`). -/
-- blueprint.tex profinite-cohom:deflation-chain (deflation cochain map, degree -i)
noncomputable def deflHomDeg (i : ℕ) :
    (negTerm k G i ⟶ A) →ₗ[k] (negTerm k (G ⧸ U) i ⟶ Rep.quotientToInvariants A U) where
  toFun f := alphaCompMor A U i f
  map_add' f g := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((f + g).hom.toLinearMap (alphaNegD U i x) : A.V)
        = f.hom.toLinearMap (alphaNegD U i x) + g.hom.toLinearMap (alphaNegD U i x)
    rw [add_hom, Representation.IntertwiningMap.add_toLinearMap, LinearMap.add_apply]
  map_smul' r f := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((r • f).hom.toLinearMap (alphaNegD U i x) : A.V)
        = r • f.hom.toLinearMap (alphaNegD U i x)
    rw [smul_hom, Representation.IntertwiningMap.toLinearMap_smul, LinearMap.smul_apply]

omit [Finite ↥U] in
lemma deflHomDeg_apply (i : ℕ) (f : negTerm k G i ⟶ A) :
    deflHomDeg A U i f = alphaCompMor A U i f := rfl

omit [Finite G] [DecidablePred fun x ↦ x ∈ U] in
/-- **Cochain-map property** of the deflation cochain map
(`\label{profinite-cohom:deflation-chain}`): the degreewise maps `deflHomDeg`
commute with the two truncated differentials `truncHomD`, i.e. `def` is a map of
complexes `τ_{≤-2} Hom_G(X•^{(G)}, A) → τ_{≤-2} Hom_{G/U}(X•^{(G/U)}, A^U)`.
Deferred; follows from `alphaNeg_chain_map` of `profinite-cohom-3-3-2` and
naturality of `(N_U)_*` (`normAdj`). -/
-- blueprint.tex profinite-cohom:deflation-chain (naturality of (N_U)_*)
lemma normAdjMor_naturality {M N : Rep k (G ⧸ U)}
    (φ : N ⟶ M) (h : Rep.res (QuotientGroup.mk' U) M ⟶ A) :
    normAdjMor A U ((Rep.resFunctor (QuotientGroup.mk' U)).map φ ≫ h)
      = φ ≫ normAdjMor A U h := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  ext x
  rfl

omit [Finite ↥U] in
-- blueprint.tex profinite-cohom:deflation-chain (def is a cochain map on τ_{≤-2})
theorem deflCochain_comm (i : ℕ) :
    ModuleCat.ofHom (deflHomDeg A U (i + 1 + 2)) ≫ truncHomD (Rep.quotientToInvariants A U) i
      = truncHomD A i ≫ ModuleCat.ofHom (deflHomDeg A U (i + 2)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change (truncHomD (Rep.quotientToInvariants A U) i).hom (deflHomDeg A U (i + 1 + 2) f)
      = deflHomDeg A U (i + 2) ((truncHomD A i).hom f)
  rw [truncHomD_hom_apply, truncHomD_hom_apply, deflHomDeg_apply, deflHomDeg_apply]
  -- Reduce to the chain-map identity `∂^{(G)} ∘ α = α ∘ ∂^{(G/U)}` on the fibre sums.
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change f.hom.toLinearMap (alphaNegD U (i + 1 + 2)
      (negD (k := k) (G := G ⧸ U) (i + 2) x))
      = f.hom.toLinearMap (negD (k := k) (G := G) (i + 2) (alphaNegD U (i + 2) x))
  have h := LinearMap.congr_fun (alphaNegD_comp_negD U (i + 2)) x
  simp only [LinearMap.comp_apply] at h
  rw [h]

/-- The **chain-level deflation cochain map** `def = (α_{-i}^*, (N_U)_*)` of
`\label{profinite-cohom:deflation-chain}`, as a morphism of complexes
`τ_{≤-2} Hom_G(X•^{(G)}, A) ⟶ τ_{≤-2} Hom_{G/U}(X•^{(G/U)}, A^U)`.  In each
degree it is `deflHomDeg`; the cochain-map property is `deflCochain_comm`. -/
-- blueprint.tex profinite-cohom:deflation-chain (the deflation cochain map def)
@[implicit_reducible]
noncomputable def deflCochain :
    truncHomComplex A ⟶ truncHomComplex (Rep.quotientToInvariants A U) :=
  ChainComplex.ofHom (X := truncHomComplex A) (Y := truncHomComplex (Rep.quotientToInvariants A U))
    (fun i => ModuleCat.ofHom (deflHomDeg A U (i + 2)))
    (fun i => by
      rw [truncHomComplex_d, truncHomComplex_d]
      exact deflCochain_comm A U i)

end DeflationCochain

section NormSquare

/-!
## Norm-square characterization of the chain-level deflation
(`\label{profinite-cohom:deflation-chain}`, part 5)

The blueprint states that the deflation cochain map `def` of
`profinite-cohom-3-3-3-1` is **uniquely determined** by the commuting square
relating the two *norm isomorphisms* `N_G` (on `Hom_G(X_{-i}^{(G)}, A)`) and
`N_{G/U}` (on `Hom_{G/U}(X_{-i}^{(G/U)}, A^U)`) to the pair
`(α_{-i}^*, (N_U)_*)`: explicitly, if `x = N_G z` then
`def x = N_{G/U}(α_{-i}^*,(N_U)_*)z`.

Here the norm map on the Hom-complex is the *norm of the internal-hom
representation* `Rep.linHom X.ρ B.ρ` (conjugation action on
`X.V →ₗ[k] B.V`): given a not-necessarily-equivariant `z : X.V →ₗ[k] B.V`,
`N_H z = ∑_{h ∈ H} B.ρ h ∘ z ∘ X.ρ h⁻¹` is `H`-invariant, hence an honest
morphism `X ⟶ B` of `Rep k H` (`Representation.self_norm_apply`).  This is the
norm isomorphism of `\label{profinite-cohom:homology-duality}`/
`\label{profinite-cohom:deflation-chain}` on the truncated Hom-complexes.
-/

variable {k : Type u} [CommRing k]

/-- The **norm map on the Hom-complex** `N_H` as a morphism of `Rep k H`: for a
finite group `H` and representations `X`, `B`, a (non-equivariant)
`z : X.V →ₗ[k] B.V` maps to the `H`-equivariant
`N_H z = ∑_{h ∈ H} B.ρ h ∘ z ∘ X.ρ h⁻¹` (the norm of the internal-hom
representation `Rep.linHom X.ρ B.ρ`, `Representation.norm`); `H`-invariance is
`Representation.self_norm_apply`. -/
-- blueprint.tex profinite-cohom:deflation-chain (norm isomorphism N_H on Hom_H(X,B))
noncomputable def homNormMor {H : Type u} [Group H] [Finite H] {X B : Rep k H}
    (z : X.V →ₗ[k] B.V) : X ⟶ B :=
  Rep.ofHom
    { toLinearMap := Representation.norm (Representation.linHom X.ρ B.ρ) z
      isIntertwining' := fun g => by
        have h := Representation.self_norm_apply (Representation.linHom X.ρ B.ρ) g z
        rw [Representation.linHom_apply] at h
        -- `h : B.ρ g ∘ₗ (N z) ∘ₗ X.ρ g⁻¹ = N z`; precompose with `X.ρ g` and cancel.
        calc Representation.norm (Representation.linHom X.ρ B.ρ) z ∘ₗ X.ρ g
            = (B.ρ g ∘ₗ Representation.norm (Representation.linHom X.ρ B.ρ) z ∘ₗ X.ρ g⁻¹)
                ∘ₗ X.ρ g := by rw [h]
          _ = B.ρ g ∘ₗ Representation.norm (Representation.linHom X.ρ B.ρ) z := by
                rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
                  ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id,
                  LinearMap.comp_id] }

@[simp]
lemma homNormMor_toLinearMap {H : Type u} [Group H] [Finite H] {X B : Rep k H}
    (z : X.V →ₗ[k] B.V) :
    (homNormMor z).hom.toLinearMap = Representation.norm (Representation.linHom X.ρ B.ρ) z :=
  rfl

/-- The **norm isomorphism** `N_H` on the Hom-complex as a `k`-linear map
`(X.V →ₗ[k] B.V) →ₗ[k] (X ⟶ B)` (see `homNormMor`). -/
-- blueprint.tex profinite-cohom:deflation-chain (N_H as a k-linear map on the Hom-complex)
noncomputable def homNorm {H : Type u} [Group H] [Finite H] (X B : Rep k H) :
    (X.V →ₗ[k] B.V) →ₗ[k] (X ⟶ B) where
  toFun := homNormMor (X := X) (B := B)
  map_add' z₁ z₂ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    rw [add_hom, Representation.IntertwiningMap.add_toLinearMap,
      homNormMor_toLinearMap, homNormMor_toLinearMap, homNormMor_toLinearMap, map_add]
  map_smul' r z := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    change Representation.norm (Representation.linHom X.ρ B.ρ) (r • z)
        = r • Representation.norm (Representation.linHom X.ρ B.ρ) z
    rw [map_smul]

@[simp]
lemma homNorm_apply {H : Type u} [Group H] [Finite H] {X B : Rep k H}
    (z : X.V →ₗ[k] B.V) : homNorm X B z = homNormMor z := rfl

variable {G : Type u} [Group G] [Finite G] (A : Rep k G)
  (U : Subgroup G) [U.Normal] [DecidablePred (· ∈ U)] [Finite U]

noncomputable instance : Fintype (G ⧸ U) := Fintype.ofFinite _

/-- **Norm-square characterization of the chain-level deflation**
(`\label{profinite-cohom:deflation-chain}`).  This is the load-bearing identity
of the blueprint lemma: the deflation cochain map `def = deflHomDeg` and the two
norm isomorphisms `N_G = homNorm (negTerm k G i) A`,
`N_{G/U} = homNorm (negTerm k (G⧸U) i) (Rep.quotientToInvariants A U)` fit into a commuting
square with the pair `(α_{-i}^*, (N_U)_*)`.  Explicitly, for every `i ≥ 2` and
every (non-equivariant) `z : X_{-i}^{(G)} →ₗ[k] A`, writing `x = N_G z`,
```
  def x = N_{G/U} ((α_{-i}^*, (N_U)_*) z),
```
where `(α_{-i}^*, (N_U)_*) z = N_U ∘ z ∘ α_{-i} = normToInvariants A U ∘ z ∘
alphaNeg U i` (precomposition with the `G`-map `alphaNeg U i` and postcomposition
with the coefficient norm `N_U : A → A^U`).  This uniquely determines `def` on
the truncated Hom-complexes.  The proof is the commuting-square computation of
the blueprint (equivariance of `alphaNeg` and of `normToInvariants`, unwinding
the duality `D_i`). -/
-- blueprint.tex profinite-cohom:deflation-chain (x = N_G z ⟹ def x = N_{G/U}(α*,(N_U)_*)z)
theorem deflHomDeg_homNorm (i : ℕ) (z : (negTerm k G i).V →ₗ[k] A.V) :
    deflHomDeg A U i (homNorm (negTerm k G i) A z)
      = homNorm (negTerm k (G ⧸ U) i) (Rep.quotientToInvariants A U)
          ((normToInvariants A U).comp (z.comp (alphaNeg U i).hom.toLinearMap)) := by
  classical
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [deflHomDeg_apply, alphaCompMor_coe, homNorm_apply, homNorm_apply,
    homNormMor_toLinearMap, homNormMor_toLinearMap]
  set w := (normToInvariants A U).comp (z.comp (alphaNeg U i).hom.toLinearMap) with hw
  -- Unfold the internal-hom norm on each side into an explicit `∑`.
  have hLHS : Representation.norm (Representation.linHom (negTerm k G i).ρ A.ρ) z
        (alphaNegD U i x)
      = ∑ h : G, A.ρ h (z ((negTerm k G i).ρ h⁻¹ (alphaNegD U i x))) := by
    rw [Representation.norm]
    simp only [LinearMap.sum_apply, Representation.linHom_apply, LinearMap.comp_apply]
  have hRHS : ((Representation.norm
        (Representation.linHom (negTerm k (G ⧸ U) i).ρ (Rep.quotientToInvariants A U).ρ) w x :
          (Rep.quotientToInvariants A U).V) : A.V)
      = ∑ q : G ⧸ U, (((Rep.quotientToInvariants A U).ρ q
          (w ((negTerm k (G ⧸ U) i).ρ q⁻¹ x)) : (Rep.quotientToInvariants A U).V) : A.V) := by
    rw [Representation.norm]
    simp only [LinearMap.sum_apply, Representation.linHom_apply, LinearMap.comp_apply]
    rw [AddSubmonoidClass.coe_finsetSum]
  rw [hLHS, hRHS,
    ← Fintype.sum_fiberwise (QuotientGroup.mk : G → G ⧸ U)
      (fun h => A.ρ h (z ((negTerm k G i).ρ h⁻¹ (alphaNegD U i x))))]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
  -- The `U`-invariant value `w₀ = ρ(g₀⁻¹)(α x)` around which both sides organise.
  have hinv : ∀ u : U, (negTerm k G i).ρ (u : G)
      ((negTerm k G i).ρ g₀⁻¹ (alphaNegD U i x))
      = (negTerm k G i).ρ g₀⁻¹ (alphaNegD U i x) := by
    intro u
    -- `u·(g₀⁻¹·v) = g₀⁻¹·((g₀ u g₀⁻¹)·v)` and `g₀ u g₀⁻¹ ∈ U` fixes `v = α x`.
    rw [← Module.End.mul_apply, ← map_mul]
    have hconj : (u : G) * g₀⁻¹ = g₀⁻¹ * (g₀ * (u : G) * g₀⁻¹) := by group
    rw [hconj, map_mul, Module.End.mul_apply]
    have hmem : g₀ * (u : G) * g₀⁻¹ ∈ U := by
      simpa using (‹U.Normal›).conj_mem (u : G) u.2 g₀
    rw [alphaNegD_mem_invariants U i ⟨g₀ * (u : G) * g₀⁻¹, hmem⟩ x]
  -- Reduce the RHS coset term to `∑_{u∈U} ρ(g₀)ρ(u)(z(ρ(g₀⁻¹)(α x)))`.
  rw [fixedRep_rho_coe]
  simp only [hw, LinearMap.comp_apply]
  rw [normToInvariants_coe]
  have hα : (alphaNeg U i).hom.toLinearMap
        ((negTerm k (G ⧸ U) i).ρ (QuotientGroup.mk g₀)⁻¹ x)
      = (negTerm k G i).ρ g₀⁻¹ (alphaNegD U i x) := by
    rw [Representation.IntertwiningMap.toLinearMap_apply, alphaNeg_hom_apply]
    rw [← QuotientGroup.mk_inv]
    exact alphaNegD_comm U i g₀⁻¹ x
  rw [hα, normEndo_apply, map_sum]
  -- Bijection `U ≃ {h // h ≡ g₀}` via `u ↦ g₀·u`; match the summands.
  let : Fintype (↥U) := Fintype.ofFinite _
  refine (Fintype.sum_bijective
    (fun u : U => (⟨g₀ * (u : G), by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 u.2, mul_one]⟩ :
        {h : G // (QuotientGroup.mk h : G ⧸ U) = QuotientGroup.mk g₀}))
    ?_
    (fun u => A.ρ g₀ (A.ρ (u : G) (z ((negTerm k G i).ρ g₀⁻¹ (alphaNegD U i x)))))
    (fun h => A.ρ (h : G) (z ((negTerm k G i).ρ (h : G)⁻¹ (alphaNegD U i x))))
    (fun u => ?_)).symm
  · constructor
    · intro u₁ u₂ h
      have : g₀ * (u₁ : G) = g₀ * (u₂ : G) := congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel this)
    · rintro ⟨h, hh⟩
      refine ⟨⟨g₀⁻¹ * h, ?_⟩, ?_⟩
      · exact QuotientGroup.eq.1 hh.symm
      · exact Subtype.ext (by simp)
  · -- `ρ(g₀)ρ(u)(z w₀) = ρ(g₀u)(z(ρ((g₀u)⁻¹)(α x)))`
    rw [← Module.End.mul_apply, ← map_mul]
    congr 1
    -- The `z`-arguments agree because `ρ(g₀⁻¹)(α x)` is `U`-invariant.
    have : (negTerm k G i).ρ (g₀ * (u : G))⁻¹ (alphaNegD U i x)
        = (negTerm k G i).ρ g₀⁻¹ (alphaNegD U i x) := by
      have huinv : ((u : G))⁻¹ ∈ U := U.inv_mem u.2
      rw [mul_inv_rev, map_mul, Module.End.mul_apply,
        hinv ⟨((u : G))⁻¹, huinv⟩]
    rw [this]

end NormSquare

section DeflationTateZero

/-!
## Deflation in degree `0` (`\label{profinite-cohom:deflation}` clause (ii))

With `G` finite and `U ⊴ G`, the degree-`0` clause of the deflation map is

  `def : Ĥ⁰(G, A) ⟶ Ĥ⁰(G/U, A^U)`.

Under the degree-`0` Tate presentation
`Ĥ⁰(G/X, A^X) ≅ (A^X)^{G/X} / N_{G/X} A^X = A^G / N_{G/X} A^X`
(`tateCohomologyZeroIso`, node `profinite-cohom-3-2-1-1`), deflation is the map
induced by the **identity on `A^G`**: an invariant `x ∈ A^G` is fixed by `U`,
hence lies in `A^U`, and its class in `A^U` is fixed by `G/U`, so it defines an
element of `(A^U)^{G/U} = A^G` (`invariantsInclToFixed`, the identity on
underlying vectors). This descends to the quotients because
`N_G A = N_{G/U}(N_U A) ⊆ N_{G/U} A^U` (`normSubmodule_le_comap`, from the
factorisation of the full-group norm `N_G = N_{G/U} ∘ N_U`).

The load-bearing arrow direction is source `G`, target `G/U`. The general layer
form over `G/V` with coefficients `A^V` is obtained by specialising
`A := Rep.quotientToInvariants A V`, `U := U/V`, using `(A^V)^{U/V} = A^U`.
-/

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (U : Subgroup G) [U.Normal] [Finite U]

-- `G/U` is finite because `G` is; needed for its degree-`0` Tate presentation.
noncomputable instance : Fintype (G ⧸ U) := Fintype.ofFinite _

omit [Finite G] [Finite U] [U.Normal] in
/-- An element of `A^G` (fixed by all of `G`), viewed inside `A`, is fixed by
`U`; i.e. it lies in `A^U = (Rep.quotientToInvariants A U).V`. -/
-- blueprint.tex profinite-cohom:deflation (ii) (A^G ⊆ A^U)
lemma invariants_mem_U (x : A.ρ.invariants) :
    (x : A.V) ∈ Representation.invariants (A.ρ.comp U.subtype) :=
  (Representation.mem_invariants _ _).2 fun u => x.2 (u : G)

omit [Finite G] [Finite U] in
/-- An element of `A^G`, viewed inside `A^U`, is fixed by the `G/U`-action; i.e.
it lies in `(A^U)^{G/U} = (Rep.quotientToInvariants A U).ρ.invariants`. This is the blueprint's
identification `(A^U)^{G/U} = A^G` on underlying vectors. -/
-- blueprint.tex profinite-cohom:deflation (ii) ((A^U)^{G/U} = A^G)
lemma invariants_mem_GU (x : A.ρ.invariants) :
    (⟨(x : A.V), invariants_mem_U A U x⟩ : (Rep.quotientToInvariants A U).V)
      ∈ Representation.invariants (Rep.quotientToInvariants A U).ρ := by
  refine (Representation.mem_invariants _ _).2 fun q => ?_
  refine QuotientGroup.induction_on q fun g => ?_
  apply Subtype.ext
  rw [fixedRep_rho_coe]
  exact x.2 g

/-- The **identity on `A^G`** as the coefficient map `A^G → (A^U)^{G/U}` of
`\label{profinite-cohom:deflation}` clause (ii): on underlying vectors it is the
identity, using `A^G ⊆ A^U` (`invariants_mem_U`) and
`(A^U)^{G/U} = A^G` (`invariants_mem_GU`). -/
-- blueprint.tex profinite-cohom:deflation (ii) (identity A^G → (A^U)^{G/U})
@[implicit_reducible]
noncomputable def invariantsInclToFixed :
    A.ρ.invariants →ₗ[k] (Rep.quotientToInvariants A U).ρ.invariants where
  toFun x := ⟨⟨(x : A.V), invariants_mem_U A U x⟩, invariants_mem_GU A U x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The factorisation of the full-group norm through the layer norm, on invariants:
the `G/U`-norm of `N_U x ∈ A^U` equals the full-group norm `N_G x = ∑_{g ∈ G} ρ(g) x`.
This is `N_G = N_{G/U} ∘ N_U` at the level of underlying vectors. -/
-- blueprint.tex profinite-cohom:deflation (ii) (N_G = N_{G/U} ∘ N_U)
lemma norm_fixedRep_normToInvariants (x : A.V) :
    ((Representation.norm (Rep.quotientToInvariants A U).ρ (normToInvariants A U x) :
      (Rep.quotientToInvariants A U).V) : A.V)
      = ∑ g : G, A.ρ g x := by
  classical
  rw [Representation.norm, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
  rw [← Fintype.sum_fiberwise (QuotientGroup.mk : G → G ⧸ U) (fun g => A.ρ g x)]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
  rw [fixedRep_rho_coe, normToInvariants_coe, normEndo_apply, map_sum]
  let : Fintype (↥U) := Fintype.ofFinite _
  refine Fintype.sum_bijective
    (fun τ : U => (⟨g₀ * (τ : G), by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 τ.2, mul_one]⟩ :
        {h : G // (QuotientGroup.mk h : G ⧸ U) = QuotientGroup.mk g₀}))
    ?_ (fun τ => A.ρ g₀ (A.ρ (τ : G) x))
    (fun h => A.ρ (h : G) x) (fun τ => ?_)
  · constructor
    · intro τ σ h
      have : g₀ * (τ : G) = g₀ * (σ : G) := congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel this)
    · rintro ⟨h, hh⟩
      refine ⟨⟨g₀⁻¹ * h, ?_⟩, ?_⟩
      · exact QuotientGroup.eq.1 hh.symm
      · exact Subtype.ext (by simp)
  · simp only [← Module.End.mul_apply, ← map_mul]

/-- Compatibility of the coefficient identity with the norms: the identity
`A^G → (A^U)^{G/U}` sends `N_G x` (as an element of `A^G`) to `N_{G/U}(N_U x)`
(as an element of `(A^U)^{G/U}`). This is `N_G = N_{G/U} ∘ N_U`. -/
-- blueprint.tex profinite-cohom:deflation (ii) (identity carries N_G to N_{G/U}∘N_U)
theorem invariantsInclToFixed_tateNorm (x : A.V) :
    invariantsInclToFixed A U (tateNormToInvariants A x)
      = tateNormToInvariants (Rep.quotientToInvariants A U) (normToInvariants A U x) := by
  apply Subtype.ext
  apply Subtype.ext
  change Representation.norm A.ρ x = _
  rw [Representation.norm, LinearMap.sum_apply]
  exact (norm_fixedRep_normToInvariants A U x).symm

/-- The identity `A^G → (A^U)^{G/U}` carries `N_G A` into `N_{G/U} A^U`
(`\label{profinite-cohom:deflation}` clause (ii)): since `N_G A = N_{G/U}(N_U A)`
(`invariantsInclToFixed_tateNorm`), the image lands in the range of `N_{G/U}`.
This is the well-definedness `N_G A ⊆ N_{G/U} A^U` that lets deflation descend to
the degree-`0` quotients. -/
-- blueprint.tex profinite-cohom:deflation (ii) (N_G A ⊆ N_{G/U} A^U)
theorem normSubmodule_le_comap :
    normSubmodule A ≤ (normSubmodule (Rep.quotientToInvariants A U)).comap
      (invariantsInclToFixed A U) := by
  intro y hy
  rw [normSubmodule, LinearMap.mem_range] at hy
  obtain ⟨x, rfl⟩ := hy
  rw [Submodule.mem_comap, invariantsInclToFixed_tateNorm, normSubmodule]
  exact LinearMap.mem_range_self _ _

/-- **Deflation on Tate cohomology in degree `0`**
(`\label{profinite-cohom:deflation}` clause (ii)):

  Ĥ⁰(G, A) ⟶ Ĥ⁰(G/U, A^U).

Under the degree-`0` Tate presentation `Ĥ⁰(G/X, A^X) ≅ A^G / N_{G/X} A^X`
(`tateCohomologyZeroIso`), deflation is induced by the **identity on `A^G`**
(`invariantsInclToFixed`), which is well defined on the quotients because
`N_G A ⊆ N_{G/U} A^U` (`normSubmodule_le_comap`). The load-bearing arrow
direction is source `G`, target `G/U`. The general layer form over `G/V` with
coefficients `A^V` is obtained by specialising `A := Rep.quotientToInvariants A V`, `U := U/V`. -/
-- blueprint.tex profinite-cohom:deflation (ii): degree 0
noncomputable def deflationTateZero :
    (tateCohomologyFunctor 0).obj A ⟶
      (tateCohomologyFunctor 0).obj (Rep.quotientToInvariants A U) :=
  (tateCohomologyZeroIso A).hom ≫
    ModuleCat.ofHom
      (Submodule.mapQ (normSubmodule A) (normSubmodule (Rep.quotientToInvariants A U))
        (invariantsInclToFixed A U) (normSubmodule_le_comap A U)) ≫
    (tateCohomologyZeroIso (Rep.quotientToInvariants A U)).inv

lemma deflationTateZero_eq :
    deflationTateZero A U =
      (tateCohomologyZeroIso A).hom ≫
        ModuleCat.ofHom
          (Submodule.mapQ (normSubmodule A) (normSubmodule (Rep.quotientToInvariants A U))
            (invariantsInclToFixed A U) (normSubmodule_le_comap A U)) ≫
        (tateCohomologyZeroIso (Rep.quotientToInvariants A U)).inv :=
  rfl

/-- **Degree-`0` naturality of deflation via `tateZeroπ`.** Precomposing the
degree-`0` deflation with the canonical surjection `tateZeroπ` (from `A^G`)
intertwines it with the coefficient identity `invariantsInclToFixed : A^G → (A^U)^{G/U}`
followed by the surjection `tateZeroπ` from `(A^U)^{G/U} = A^U` for `G/U`. This is
the element-level form of `deflationTateZero` used in transitivity chases. -/
-- blueprint.tex profinite-cohom:deflation (ii): degree 0 (tateZeroπ form)
theorem tateZeroπ_comp_deflationTateZero :
    tateZeroπ A ≫ deflationTateZero A U =
      ModuleCat.ofHom (invariantsInclToFixed A U) ≫ tateZeroπ (Rep.quotientToInvariants A U) := by
  have hmapQ :
      ModuleCat.ofHom (Submodule.mkQ (normSubmodule A)) ≫
          ModuleCat.ofHom (Submodule.mapQ (normSubmodule A) (normSubmodule
            (Rep.quotientToInvariants A U))
            (invariantsInclToFixed A U) (normSubmodule_le_comap A U)) =
        ModuleCat.ofHom (invariantsInclToFixed A U) ≫
          ModuleCat.ofHom (Submodule.mkQ (normSubmodule (Rep.quotientToInvariants A U))) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp [Submodule.mapQ_apply]
  rw [deflationTateZero_eq, tateZeroπ, tateZeroπ]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc, ← Category.assoc
    (ModuleCat.ofHom (Submodule.mkQ (normSubmodule A))), hmapQ, Category.assoc]

/-- **Element (`apply`) form of `tateZeroπ_comp_deflationTateZero`.**  Applying the
degree-`0` deflation to a class `(tateZeroπ A) w` coming from `A^G` returns the
class of `invariantsInclToFixed A U w`.  This is the instance-free element form of
`tateZeroπ_comp_deflationTateZero`, used in element chases where the categorical
`rw` cannot fire because of subsingleton `[Normal]`/`[Fintype]` instance
mismatches on `deflationTateZero`. -/
-- blueprint.tex profinite-cohom:deflation (ii): degree 0 (element/apply form)
theorem deflationTateZero_tateZeroπ_apply (w : A.ρ.invariants) :
    (deflationTateZero A U).hom ((tateZeroπ A).hom w)
      = (tateZeroπ (Rep.quotientToInvariants A U)).hom (invariantsInclToFixed A U w) := by
  have h := tateZeroπ_comp_deflationTateZero A U
  have h' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) w
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    using h'

end DeflationTateZero

section Deflation

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (U : Subgroup G) [U.Normal] [Finite U]

-- `G/U` is finite because `G` is; needed for its Tate cohomology.
noncomputable instance : Fintype (G ⧸ U) := Fintype.ofFinite _

/-- **The deflation map on Tate cohomology** (`\label{profinite-cohom:deflation}`),
assembled from the three degree clauses into a single family indexed by `i ≤ 0`:

  deflation : Ĥⁱ(G, A) ⟶ Ĥⁱ(G/U, A^U),   i ≤ 0.

Defined by cases on `i ≤ 0`:
* `i = 0`  → `deflationTateZero` (clause (ii), identity on `A^G`);
* `i = -1` → `deflationTateNegOne` (clause (iii), coefficient norm `N_U`);
* `i ≤ -2` → `deflationTateNeg` with `n = (-i-1).toNat` (clause (i),
  homology duality + coinflation + norm).

The load-bearing arrow direction (source `G`, target `G/U`) is carried exactly.
The general layer form `Ĥⁱ(G/V, A^V) ⟶ Ĥⁱ(G/U, A^U)` for `V ◁ U ◁ G` is this
specialised to `A := Rep.quotientToInvariants A V`, `U := U/V` (used as the transition map of the
inverse system in `profinite-cohom:tate-profinite`). -/
-- blueprint.tex profinite-cohom:deflation (unified family over i ≤ 0)
noncomputable def deflation (i : ℤ) (hi : i ≤ 0) :
    (tateCohomologyFunctor i).obj A ⟶
      (tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U) := by
  by_cases h0 : i = 0
  · -- `i = 0`
    exact h0 ▸ deflationTateZero A U
  · by_cases h1 : i = -1
    · -- `i = -1`
      exact h1 ▸ deflationTateNegOne A U
    · -- `i ≤ -2`
      have hi2 : i ≤ -2 := by omega
      have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
      have hmn : i = -(((-i - 1).toNat : ℕ) + 1) := by push_cast [hcast]; omega
      haveI : NeZero ((-i - 1).toNat) := ⟨by omega⟩
      exact deflationTateNeg A U i ((-i - 1).toNat) hmn

/-- Evaluation of the unified deflation family at degree `0`: it is
`deflationTateZero`. -/
-- blueprint.tex profinite-cohom:deflation (unified family at i = 0)
theorem deflation_apply_zero (hi : (0 : ℤ) ≤ 0) :
    deflation A U 0 hi = deflationTateZero A U := by
  rw [deflation, dite_eq_left rfl]

/-- Evaluation of the unified deflation family at degree `-1`: it is
`deflationTateNegOne`. -/
-- blueprint.tex profinite-cohom:deflation (unified family at i = -1)
theorem deflation_apply_negOne (hi : (-1 : ℤ) ≤ 0) :
    deflation A U (-1) hi = deflationTateNegOne A U := by
  rw [deflation, dite_eq_right (show ¬ (-1 : ℤ) = 0 by decide), dite_eq_left rfl]

/-- **Conjugated `mapQ` form of degree-`(-1)` deflation.**  Conjugated through the
modified-homology presentations `modifiedHomologyZeroIsoTateNegOne`, the
degree-`(-1)` deflation `deflationTateNegOne` is the `Submodule.mapQ` induced by
the coefficient norm `coeffNormNormKer`.  This is immediate from the definition
of `deflationTateNegOne` and cancels the outer presentation isos; it is the form
that telescopes when threading deflations through transport isos. -/
-- blueprint.tex profinite-cohom:deflation (degree -1 deflation, conjugated form)
theorem deflationTateNegOne_conj :
    (modifiedHomologyZeroIsoTateNegOne A).hom ≫ deflationTateNegOne A U
        ≫ (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U)).inv =
      ModuleCat.ofHom (Submodule.mapQ _ _ (coeffNormNormKer A U)
        (coeffNormNormKer_augmentation_le A U)) := by
  rw [deflationTateNegOne]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [Iso.hom_inv_id, Category.comp_id]

/-- Evaluation of the unified deflation family in degrees `i ≤ -2`: it is the
homology-duality deflation `deflationTateNeg` at `n = (-i-1).toNat`.  (Because the
degree witness `hmn` is a `Prop` and `NeZero n` is a subsingleton, the choice of
`n` on the right is pinned to `(-i-1).toNat` and the witnesses are irrelevant.) -/
-- blueprint.tex profinite-cohom:deflation (unified family at i ≤ -2)
theorem deflation_apply_neg (i : ℤ) (hi : i ≤ 0) (n : ℕ) (hmn : i = -(n + 1))
    [NeZero n] : deflation A U i hi = deflationTateNeg A U i n hmn := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
  have hn : (-i - 1).toNat = n := by omega
  rw [deflation, dite_eq_right (show ¬ i = 0 by omega), dite_eq_right (show ¬ i = -1 by omega)]
  subst hn
  rfl

/-- **Data-level subgroup transport for `deflation`.**  If two normal subgroups
`S₁ = S₂` are propositionally (not definitionally) equal, the deflation maps over
them agree up to the canonical `eqToHom` transport identifying their codomains
`Ĥⁱ(G/S₁, A^{S₁})` and `Ĥⁱ(G/S₂, A^{S₂})`.  The source `Ĥⁱ(G, A)` does not depend
on the subgroup, so no transport is needed there.  This is the reusable
infrastructure lemma behind the `.subgroupOf` vs `.comap`-orientation
reconciliation of the finite-crux deflation in the per-layer Tate-corestriction
naturality assembly (`profinite-cohom-18-5-2-1-3`): because `deflation` depends on
its subgroup as *data*, a bare `rw` of the subgroup argument hits a motive/
dependent-typing failure, and this `eqToHom` transport is what makes the rewrite
well-typed. -/
-- blueprint.tex profinite-cohom:deflation (deflation subgroup transport, eqToHom form)
theorem deflation_subgroup_congr {S₁ S₂ : Subgroup G} [S₁.Normal] [S₂.Normal]
    [Finite ↥S₁] [Finite ↥S₂] (h : S₁ = S₂) (i : ℤ) (hi : i ≤ 0) :
    deflation A S₁ i hi
      = deflation A S₂ i hi ≫ eqToHom (by subst h; rfl) := by
  subst h
  -- [Finite refactor] `[Finite ↥S₁]` is now a `Prop` (proof-irrelevant), so the
  -- two `deflation A S₁ i hi` are defeq and `simp` closes the goal outright; the
  -- former `congr 1 <;> exact Subsingleton.elim _ _` (needed when the binders
  -- were DATA `[Fintype ↥S₁]`) is now dead.
  simp only [eqToHom_refl, Category.comp_id]

end Deflation

section NormMultiplicativity

/-!
## Multiplicativity of the coefficient norm (support for `profinite-cohom:def-comp-def`)

For nested finite subgroups `H ≤ K ≤ G`, the norm endomorphism `N_K = ∑_{σ ∈ K}
ρ(σ)` decomposes along the cosets of `H` in `K` as
`N_K = (∑_{q ∈ K/H} ρ(q)) ∘ N_H`, i.e. the coset arithmetic
`∑_{σ ∈ K} = ∑_{q ∈ K/H} ∑_{τ ∈ H}` (`normEndo_of_le`).

Applied through the layer identifications this is the blueprint's
`N_{U/W} = N_{U/V} ∘ N_{V/W}` on coefficients (the special case `W = 1` recovers
the vector-level `N_U = N_{U/V} ∘ N_V` used in `profinite-cohom:tate-profinite`,
already available for the full group as `norm_fixedRep_normToInvariants`).
-/

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)

/-- **Multiplicativity of the norm endomorphism** along a nested pair of finite
subgroups `H ≤ K ≤ G` (`\label{profinite-cohom:def-comp-def}`, coefficient
level): choosing the canonical coset representatives `q.out : K` of `K ⧸ H` (with
`H` viewed inside `K` as `H.subgroupOf K`),

  `N_K x = ∑_{q ∈ K/H} ρ(q.out) (N_H x)`.

This is the coset decomposition `∑_{σ ∈ K} = ∑_{q ∈ K/H} ∑_{τ ∈ H}` that drives
both the degree `-1` clause and the coinvariant factor of the degrees `≤ -2`
clause of deflation transitivity. -/
-- blueprint.tex profinite-cohom:def-comp-def (norm multiplicativity N_K = N_{K/H} ∘ N_H)
theorem normEndo_of_le (H K : Subgroup G) (hHK : H ≤ K) [(H.subgroupOf K).Normal]
    [Finite H] [Finite K] (x : A.V) :
    haveI : Fintype (K ⧸ H.subgroupOf K) := Fintype.ofFinite _
    normEndo A K x
      = ∑ q : K ⧸ H.subgroupOf K, A.ρ ((Quotient.out q : K) : G) (normEndo A H x) := by
  classical
  let : Fintype (K ⧸ H.subgroupOf K) := Fintype.ofFinite _
  -- Expand `N_H x = ∑_{τ ∈ H} ρ(τ) x` and push `ρ(q.out)` through the sum.
  simp only [normEndo_apply, map_sum]
  -- The inclusion `H → K` (valid since `H ≤ K`).
  set ι : H → K := fun τ => ⟨(τ : G), hHK τ.2⟩ with hι
  -- LHS `= ∑_{σ : K} ρ(σ) x`; split the sum over `K` into the fibres of
  -- `K ↠ K ⧸ H.subgroupOf K`, then match each fibre with `H`.
  rw [← Fintype.sum_fiberwise (QuotientGroup.mk : K → K ⧸ H.subgroupOf K)
        (fun σ : K => A.ρ (σ : G) x)]
  refine Finset.sum_congr rfl fun q _ => ?_
  -- On the fibre over `q`, reindex `σ = q.out * ι τ` for `τ : H`.
  refine (Fintype.sum_bijective
    (fun τ : H => (⟨Quotient.out q * ι τ, by
        rw [QuotientGroup.mk_mul]
        have hτ : (ι τ : K) ∈ H.subgroupOf K := by
          simp [Subgroup.mem_subgroupOf, hι]
        rw [(QuotientGroup.eq_one_iff _).2 hτ, mul_one]
        exact Quotient.out_eq' q⟩ :
          {σ : K // (QuotientGroup.mk σ : K ⧸ H.subgroupOf K) = q}))
    ?_ (fun τ : H => A.ρ ((Quotient.out q : K) : G) (A.ρ (τ : G) x))
    (fun σ => A.ρ ((σ : K) : G) x) (fun τ => by
      -- The summand identity `ρ((q.out · ιτ)) x = ρ(q.out) (ρ(τ) x)`.
      rw [← Module.End.mul_apply, ← map_mul]
      congr 2)).symm
  · constructor
    · intro τ σ h
      have : (Quotient.out q : K) * ι τ = (Quotient.out q : K) * ι σ := congrArg Subtype.val h
      have hτσ : ι τ = ι σ := mul_left_cancel this
      have hval : ((τ : G)) = ((σ : G)) := congrArg (Subtype.val : K → G) hτσ
      exact Subtype.ext hval
    · rintro ⟨σ, hσ⟩
      refine ⟨⟨(((Quotient.out q)⁻¹ * σ : K) : G), ?_⟩, ?_⟩
      · -- `(q.out)⁻¹ * σ ∈ H` because `σ` and `q.out` lie in the same `H`-coset.
        have he : (QuotientGroup.mk (Quotient.out q) : K ⧸ H.subgroupOf K)
            = QuotientGroup.mk σ := by
          rw [hσ]; exact Quotient.out_eq' q
        have hmem : ((Quotient.out q)⁻¹ * σ : K) ∈ H.subgroupOf K :=
          (QuotientGroup.eq).1 he
        simpa [Subgroup.mem_subgroupOf] using hmem
      · apply Subtype.ext
        change (Quotient.out q : K) * ((Quotient.out q)⁻¹ * σ : K) = σ
        rw [← mul_assoc, mul_inv_cancel, one_mul]

end NormMultiplicativity

section NormLayerMultiplicativity

open TateCohomology

/-!
## Layer form of norm multiplicativity and nested norm-image inclusions
(support for `profinite-cohom:def-comp-def`)

These are the two coefficient-level facts that drive the transitivity of
deflation, both matched through the third-isomorphism coefficient identification
`TateCohomology.infTransCoeffLinearEquiv` (`(A^X)^{Y/X} ≃ₗ A^Y`, the identity on
underlying vectors of `A`):

* the layer multiplicativity `N_{U/V} ∘ N_{V/W} = N_{U/W}` on `A^W`
  (`normToInvariants_layer_mul`), the coset arithmetic
  `∑_{τ ∈ U/W} = ∑_{σ ∈ U/V} ∑_{ρ ∈ V/W}`;
* the nested norm-image inclusions `N_{G/W}A^W ⊆ N_{G/V}A^V ⊆ N_{G/U}A^U`
  (`normSubmodule_layer_le`), the well-definedness input for the degree-`0`
  clause; each step follows from multiplicativity
  `N_{G/W} = N_{G/V} ∘ N_{V/W}`.
-/

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (W V U : Subgroup G) [W.Normal] [V.Normal] [U.Normal]
  (hWV : W ≤ V) (hVU : V ≤ U)

-- The layer subgroups `V/W`, `U/V`, `U/W` are finite because `G` is; needed for
-- the layer norms `normToInvariants`/`normSubmodule`.
noncomputable instance : Fintype (quotOfQuot W V) := Fintype.ofFinite _
noncomputable instance : Fintype (quotOfQuot V U) := Fintype.ofFinite _
noncomputable instance : Fintype (quotOfQuot W U) := Fintype.ofFinite _
noncomputable instance : Fintype W := Fintype.ofFinite _
noncomputable instance : Fintype V := Fintype.ofFinite _
noncomputable instance : Fintype U := Fintype.ofFinite _

-- blueprint.tex profinite-cohom:def-comp-def (layer norm on underlying vectors)
-- `omit [Finite G]`: the underlying content only needs finiteness of the layer
-- quotient `Y/X` and of `Y ⧸ X.subgroupOf Y` (both explicit hypotheses); at a
-- profinite ambient `G` the target route of `normToInvariants_layer_shift`
-- instantiates this at ambient `G` (with `X := U`, `Y := W`), so `[Finite G]`
-- must be dropped.
-- [Finite refactor] `omit [Finite G]` retained: the profinite caller
-- `normToInvariants_layer_shift_profinite` instantiates this at ambient `G`
-- WITHOUT `[Finite G]`, so the body must route its Fintypes through the two
-- explicit `[Finite …]` layer-quotient binders (via the `letI` pins below),
-- never through the ambient `[Finite G]`.
-- [Finite refactor] Bump `Fintype.ofFinite` to priority 10000 FOR THIS LEMMA so
-- it beats the project's `instFintypeQuotientSubgroup_cFT_*` instances. Those
-- derive `Fintype (↥Y ⧸ X.subgroupOf Y)` via `Finite ↥Y ← Finite G`, which would
-- force `[Finite G]` into the signature and break the profinite caller
-- `normToInvariants_layer_shift_profinite` (infinite ambient `G`). With the
-- bump every Fintype routes `ofFinite ←` the explicit `[Finite …]` layer-quotient
-- binders, so the lemma stays `[Finite G]`-free (`omit` below).
section
-- Same, at the priority the comment above demands (the enumeration must beat the
-- explicit layer-quotient `Fintype`s declared above, so the lemma stays `[Finite G]`-free).
noncomputable local instance (priority := 10000) instFintypeOfFiniteHi
    (α : Type*) [Finite α] : Fintype α := Fintype.ofFinite α
omit [Finite G] in
/-- Underlying-vector value of a layer norm `N_{Y/X}` on `A^X`: for a nested
normal pair `X ≤ Y`, the norm endomorphism of `Rep.quotientToInvariants A X` along
`quotOfQuot X Y = Y/X`, applied to `v ∈ A^X` and coerced back into `A`, is the
sum of `A.ρ (rep)` over coset representatives `Quotient.out t` (`t ∈ Y/X`). This
repackages `∑_{τ ∈ Y/X}` as a sum over `Y ⧸ X.subgroupOf Y` via the group
identification `TateCohomology.quotEquivQuotOfQuot`. -/
private lemma normEndo_layer_coe {X Y : Subgroup G} [X.Normal] [Y.Normal]
    [Finite ↥(quotOfQuot X Y)] [Finite (Y ⧸ X.subgroupOf Y)]
    (v : (Rep.quotientToInvariants A X).V) :
    (((normEndo (Rep.quotientToInvariants A X) (quotOfQuot X Y) v) :
      (Rep.quotientToInvariants A X).V) : A.V)
      = ∑ t : Y ⧸ X.subgroupOf Y, A.ρ ((Quotient.out t : Y) : G) (v : A.V) := by
  classical
  rw [normEndo_apply, AddSubmonoidClass.coe_finsetSum]
  refine (Fintype.sum_bijective (quotEquivQuotOfQuot X Y)
    (quotEquivQuotOfQuot X Y).bijective
    (fun t => A.ρ ((Quotient.out t : Y) : G) (v : A.V))
    (fun τ => (((Rep.quotientToInvariants A X).ρ ((τ : quotOfQuot X Y) : G ⧸ X)) v : A.V))
    (fun t => ?_)).symm
  have hmk : ((quotEquivQuotOfQuot X Y t : quotOfQuot X Y) : G ⧸ X)
      = (((Quotient.out t : Y) : G) : G ⧸ X) := by
    conv_lhs => rw [← Quotient.out_eq' t]
    exact quotEquivQuotOfQuot_coe_mk X Y (Quotient.out t)
  rw [hmk, fixedRep_rho_coe]
end

/-- **Layer multiplicativity of the coefficient norm**
(`\label{profinite-cohom:def-comp-def}`): for a nested normal chain
`W ≤ V ≤ U` in the finite group `G`, the composite of the layer norms
`N_{V/W} : A^W → A^V` and `N_{U/V} : A^V → A^U` equals the total layer norm
`N_{U/W} : A^W → A^U`, once all three targets are matched to the honest fixed
modules `A^V`, `A^U` through the third-isomorphism coefficient identification
`TateCohomology.infTransCoeffLinearEquiv` (`(A^X)^{Y/X} ≃ₗ A^Y`).

This is the coset decomposition `∑_{τ ∈ U/W} = ∑_{σ ∈ U/V} ∑_{ρ ∈ V/W}`, whose
underlying-vector content is `normEndo_of_le`. It drives the degree `-1` clause
and the coinvariant-level factor of the degrees `≤ -2` clause of deflation
transitivity; the special case `W = 1` recovers `N_U = N_{U/V} ∘ N_V`. -/
-- blueprint.tex profinite-cohom:def-comp-def (layer norm multiplicativity)
theorem normToInvariants_layer_mul (x : (Rep.quotientToInvariants A W).V) :
    infTransCoeffLinearEquiv A V U hVU
        (normToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U)
          (infTransCoeffLinearEquiv A W V hWV
            (normToInvariants (Rep.quotientToInvariants A W) (quotOfQuot W V) x)))
      = infTransCoeffLinearEquiv A W U (hWV.trans hVU)
          (normToInvariants (Rep.quotientToInvariants A W) (quotOfQuot W U) x) := by
  classical
  let : Fintype (U ⧸ V.subgroupOf U) := Fintype.ofFinite _
  let : Fintype (V ⧸ W.subgroupOf V) := Fintype.ofFinite _
  let : Fintype (U ⧸ W.subgroupOf U) := Fintype.ofFinite _
  -- `x` is fixed by `W`.
  have hxW : ∀ (g : G), g ∈ W → A.ρ g (x : A.V) = (x : A.V) :=
    fun g hg => (Representation.mem_invariants _ _).1 x.2 ⟨g, hg⟩
  -- The inner layer `N_{V/W}` on underlying vectors.
  have hy : ((infTransCoeffLinearEquiv A W V hWV
        (normToInvariants (Rep.quotientToInvariants A W) (quotOfQuot W V) x) :
          (Rep.quotientToInvariants A V).V) : A.V)
      = ∑ r : V ⧸ W.subgroupOf V, A.ρ ((Quotient.out r : V) : G) (x : A.V) := by
    rw [show ((infTransCoeffLinearEquiv A W V hWV
          (normToInvariants (Rep.quotientToInvariants A W) (quotOfQuot W V) x) :
            (Rep.quotientToInvariants A V).V) : A.V)
        = (((normToInvariants (Rep.quotientToInvariants A W) (quotOfQuot W V) x) :
          (Rep.quotientToInvariants A W).V) : A.V)
        from rfl, normToInvariants_coe, normEndo_layer_coe]
  refine Subtype.ext ?_
  rw [show ((infTransCoeffLinearEquiv A V U hVU
        (normToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U)
          (infTransCoeffLinearEquiv A W V hWV
            (normToInvariants (Rep.quotientToInvariants A W) (quotOfQuot W V) x))) :
              (Rep.quotientToInvariants A U).V) : A.V)
      = (((normToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U)
            (infTransCoeffLinearEquiv A W V hWV
              (normToInvariants (Rep.quotientToInvariants A W) (quotOfQuot W V) x))) :
                (Rep.quotientToInvariants A V).V) : A.V)
      from rfl, normToInvariants_coe, normEndo_layer_coe]
  rw [show ((infTransCoeffLinearEquiv A W U (hWV.trans hVU)
        (normToInvariants (Rep.quotientToInvariants A W) (quotOfQuot W U) x) :
          (Rep.quotientToInvariants A U).V) : A.V)
      = (((normToInvariants (Rep.quotientToInvariants A W) (quotOfQuot W U) x) :
        (Rep.quotientToInvariants A W).V) : A.V)
      from rfl, normToInvariants_coe, normEndo_layer_coe]
  simp only [hy]
  -- Push `A.ρ` through the inner sum and combine the two group elements.
  simp only [map_sum]
  simp only [← Module.End.mul_apply, ← map_mul]
  -- Reindex the double coset sum `∑_{U/V} ∑_{V/W}` as `∑_{U/W}`.
  rw [← Fintype.sum_prod_type
    (f := fun p : (U ⧸ V.subgroupOf U) × (V ⧸ W.subgroupOf V) =>
      A.ρ (((Quotient.out p.1 : U) : G) * ((Quotient.out p.2 : V) : G)) (x : A.V))]
  -- `hle : W.subgroupOf U ≤ V.subgroupOf U`.
  have hle : W.subgroupOf U ≤ V.subgroupOf U := Subgroup.comap_mono hWV
  refine Fintype.sum_bijective
    (fun p : (U ⧸ V.subgroupOf U) × (V ⧸ W.subgroupOf V) =>
      (QuotientGroup.mk (Quotient.out p.1 *
          (⟨((Quotient.out p.2 : V) : G), hVU (Quotient.out p.2).2⟩ : U)) :
        U ⧸ W.subgroupOf U)) ?_ _ _ ?_
  · -- Bijectivity of the coset-tower map.
    constructor
    · -- Injectivity.
      rintro p q hpq
      dsimp only at hpq
      have hmem0 : ((Quotient.out p.1 *
            (⟨((Quotient.out p.2 : V) : G), hVU (Quotient.out p.2).2⟩ : U))⁻¹
          * (Quotient.out q.1 *
            (⟨((Quotient.out q.2 : V) : G), hVU (Quotient.out q.2).2⟩ : U)))
          ∈ W.subgroupOf U := QuotientGroup.eq.1 hpq
      -- projection to `U/V` recovers the first coordinate
      have hproj : ∀ r : (U ⧸ V.subgroupOf U) × (V ⧸ W.subgroupOf V),
          (QuotientGroup.mk (Quotient.out r.1 *
              (⟨((Quotient.out r.2 : V) : G), hVU (Quotient.out r.2).2⟩ : U)) :
            U ⧸ V.subgroupOf U) = r.1 := by
        intro r
        conv_rhs => rw [← Quotient.out_eq' r.1]
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        have hcoe : (((Quotient.out r.1 *
              (⟨((Quotient.out r.2 : V) : G), hVU (Quotient.out r.2).2⟩ : U))⁻¹
              * Quotient.out r.1 : U) : G)
            = ((Quotient.out r.2 : V) : G)⁻¹ := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          group
        rw [hcoe]
        exact inv_mem (Quotient.out r.2).2
      have hp1 : p.1 = q.1 := by
        rw [← hproj p, ← hproj q]
        exact QuotientGroup.eq.2 (hle hmem0)
      have hp2 : p.2 = q.2 := by
        rw [← Quotient.out_eq' p.2, ← Quotient.out_eq' q.2, QuotientGroup.eq,
          Subgroup.mem_subgroupOf]
        have hout : (Quotient.out p.1 : U) = Quotient.out q.1 := congrArg Quotient.out hp1
        have hval : (((Quotient.out p.2 : V)⁻¹ * Quotient.out q.2 : V) : G)
            = (((Quotient.out p.1 *
                (⟨((Quotient.out p.2 : V) : G), hVU (Quotient.out p.2).2⟩ : U))⁻¹
                * (Quotient.out q.1 *
                (⟨((Quotient.out q.2 : V) : G), hVU (Quotient.out q.2).2⟩ : U)) : U) : G) := by
          rw [hout]
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          group
        rw [hval]
        exact (Subgroup.mem_subgroupOf).1 hmem0
      exact Prod.ext hp1 hp2
    · -- Surjectivity.
      intro t
      set s : U ⧸ V.subgroupOf U := QuotientGroup.mk (Quotient.out t) with hs
      have hdmem : ((Quotient.out s)⁻¹ * Quotient.out t : U) ∈ V.subgroupOf U :=
        QuotientGroup.eq.1 ((Quotient.out_eq' s).trans hs)
      have hd : (((Quotient.out s)⁻¹ * Quotient.out t : U) : G) ∈ V :=
        (Subgroup.mem_subgroupOf).1 hdmem
      set dV : V := ⟨(((Quotient.out s)⁻¹ * Quotient.out t : U) : G), hd⟩ with hdV
      set r : V ⧸ W.subgroupOf V := QuotientGroup.mk dV with hr
      refine ⟨(s, r), ?_⟩
      rw [← Quotient.out_eq' t, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      have hrmem : ((Quotient.out r)⁻¹ * dV : V) ∈ W.subgroupOf V :=
        QuotientGroup.eq.1 ((Quotient.out_eq' r).trans hr)
      have hrW := (Subgroup.mem_subgroupOf).1 hrmem
      have hgoal : (((Quotient.out s *
            (⟨((Quotient.out r : V) : G), hVU (Quotient.out r).2⟩ : U))⁻¹
            * Quotient.out t : U) : G)
          = (((Quotient.out r)⁻¹ * dV : V) : G) := by
        simp only [hdV, Subgroup.coe_mul, Subgroup.coe_inv]
        group
      rw [hgoal]
      exact hrW
  · -- The summand identity, using `W`-invariance of `x`.
    intro p
    set a : U := Quotient.out p.1 *
      (⟨((Quotient.out p.2 : V) : G), hVU (Quotient.out p.2).2⟩ : U) with ha
    have haG : (((Quotient.out p.1 : U) : G) * ((Quotient.out p.2 : V) : G))
        = ((a : U) : G) := by
      rw [ha]; simp only [Subgroup.coe_mul]
    rw [haG]
    have hmkeq : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk a : U ⧸ W.subgroupOf U))
        : U ⧸ W.subgroupOf U) = QuotientGroup.mk a := Quotient.out_eq' _
    have hcoset : ((Quotient.out (QuotientGroup.mk a : U ⧸ W.subgroupOf U))⁻¹ * a)
        ∈ W.subgroupOf U := QuotientGroup.eq.1 hmkeq
    have hwG := (Subgroup.mem_subgroupOf).1 hcoset
    have haeq : (a : U)
        = Quotient.out (QuotientGroup.mk a : U ⧸ W.subgroupOf U)
          * ((Quotient.out (QuotientGroup.mk a : U ⧸ W.subgroupOf U))⁻¹ * a) := by
      rw [mul_inv_cancel_left]
    have haG2 : ((a : U) : G)
        = ((Quotient.out (QuotientGroup.mk a : U ⧸ W.subgroupOf U) : U) : G)
          * (((Quotient.out (QuotientGroup.mk a : U ⧸ W.subgroupOf U))⁻¹ * a : U) : G) := by
      rw [← Subgroup.coe_mul, ← haeq]
    rw [haG2, map_mul, Module.End.mul_apply, hxW _ hwG]

open TateCohomology in
/-- **Third-isomorphism norm-shift on coefficients** (support for
`\label{profinite-cohom:def-comp-def}`, the `i = -1` clause of the third-iso
naturality of deflation): for a nested normal chain `V ≤ U ≤ W ◁ G` in the finite
group `G`, the *second-layer* coefficient norm
`N_{(W/V)/(U/V)} = normToInvariants (Rep.quotientToInvariants (Rep.quotientToInvariants A V)
(quotOfQuot V U))
    (quotOfQuot (quotOfQuot V U) (quotOfQuot V W))`
over the iterated quotient `(G/V)/(U/V)` with coefficients `(A^V)^{U/V}`, matched
through the third-isomorphism coefficient identifications
`TateCohomology.infTransCoeffLinearEquiv` to the honest fixed modules `A^U`, `A^W`,
equals the *one-layer* coefficient norm `N_{W/U} = normToInvariants (Rep.quotientToInvariants A U)
(quotOfQuot U W)` over `G/U` with coefficients `A^U`.

The underlying mathematical content is the coset bijection `W/U ≅ (W/V)/(U/V)`;
the proof coerces both norms to `A.V` via `normEndo_layer_coe` and reindexes the
two sums by a `Fintype.sum_bijective`, using the `U/V`-invariance of `y` to fix
coset representatives (mirroring `normToInvariants_layer_mul`). This is the shared
coefficient-level identity behind the `i = -1` clause of both
`deflation_thirdIso_naturality_negOne` and its profinite sibling. -/
-- blueprint.tex profinite-cohom:def-comp-def (second-layer = one-layer coeff norm)
-- blueprint.tex foundations:inf (Def. 1.15) — third-iso coefficient identifications
theorem normToInvariants_layer_shift
    (V U W : Subgroup G) [V.Normal] [U.Normal] [W.Normal]
    (hVU : V ≤ U) (hUW : U ≤ W)
    (y : (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U)).V) :
    infTransCoeffLinearEquiv A V W (hVU.trans hUW)
        (infTransCoeffLinearEquiv (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
            (Subgroup.map_mono hUW)
          (normToInvariants (Rep.quotientToInvariants (Rep.quotientToInvariants A V)
            (quotOfQuot V U))
              (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) y))
      = infTransCoeffLinearEquiv A U W hUW
          (normToInvariants (Rep.quotientToInvariants A U) (quotOfQuot U W)
            (infTransCoeffLinearEquiv A V U hVU y)) := by
  classical
  let : Fintype (G ⧸ V) := Fintype.ofFinite _
  let : Fintype ↥(quotOfQuot V U) := Fintype.ofFinite _
  let : Fintype ↥(quotOfQuot V W) := Fintype.ofFinite _
  let : Fintype ↥(quotOfQuot U W) := Fintype.ofFinite _
  let : Fintype ↥(quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) := Fintype.ofFinite _
  let : Fintype (W ⧸ U.subgroupOf W) := Fintype.ofFinite _
  let : Fintype ((quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W)) :=
    Fintype.ofFinite _
  -- `↑y` is invariant under `U/V = quotOfQuot V U`.
  have hyP : ∀ p : quotOfQuot V U,
      (Rep.quotientToInvariants A V).ρ (p : G ⧸ V) (y : (Rep.quotientToInvariants A V).V) =
        (y : (Rep.quotientToInvariants A V).V) :=
    fun p => (Representation.mem_invariants _ _).1 y.2 p
  refine Subtype.ext ?_
  -- Reduce the source route to a sum over `(W/V)/(U/V)`.
  rw [show (((infTransCoeffLinearEquiv A V W (hVU.trans hUW)
        (infTransCoeffLinearEquiv (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
            (Subgroup.map_mono hUW)
          (normToInvariants (Rep.quotientToInvariants (Rep.quotientToInvariants A V)
            (quotOfQuot V U))
              (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) y))) :
        (Rep.quotientToInvariants A W).V) : A.V)
      = (((normToInvariants (Rep.quotientToInvariants (Rep.quotientToInvariants A V)
        (quotOfQuot V U))
              (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) y :
            (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U)).V) :
              (Rep.quotientToInvariants A V).V) : A.V)
      from rfl, normToInvariants_coe, normEndo_layer_coe]
  -- Reduce the target route to a sum over `W/U`.
  rw [show (((infTransCoeffLinearEquiv A U W hUW
          (normToInvariants (Rep.quotientToInvariants A U) (quotOfQuot U W)
            (infTransCoeffLinearEquiv A V U hVU y))) : (Rep.quotientToInvariants A W).V) : A.V)
      = (((normToInvariants (Rep.quotientToInvariants A U) (quotOfQuot U W)
            (infTransCoeffLinearEquiv A V U hVU y)) : (Rep.quotientToInvariants A U).V) : A.V)
      from rfl, normToInvariants_coe, normEndo_layer_coe]
  -- Push the coercion into the `(W/V)/(U/V)` sum.
  rw [AddSubmonoidClass.coe_finsetSum]
  -- Reindex the `(W/V)/(U/V)` sum as a `W/U` sum via `s ↦ [mk_V (out s)]`.
  refine (Fintype.sum_bijective
    (fun s : W ⧸ U.subgroupOf W =>
      (QuotientGroup.mk (⟨QuotientGroup.mk' V ((Quotient.out s : W) : G),
          Subgroup.mem_map_of_mem _ (Quotient.out s).2⟩ : quotOfQuot V W) :
        (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W)))
    ?_
    (fun s => A.ρ ((Quotient.out s : W) : G)
      ((infTransCoeffLinearEquiv A V U hVU y : (Rep.quotientToInvariants A U).V) : A.V))
    (fun t => (((Rep.quotientToInvariants A V).ρ ((Quotient.out t : quotOfQuot V W) : G ⧸ V)
        (y : (Rep.quotientToInvariants A V).V)) : A.V))
    ?_).symm
  · -- Bijectivity of the coset-tower map `W/U ≅ (W/V)/(U/V)`.
    constructor
    · -- Injectivity.
      intro s1 s2 hs
      dsimp only at hs
      have hmem : (⟨QuotientGroup.mk' V ((Quotient.out s1 : W) : G),
            Subgroup.mem_map_of_mem _ (Quotient.out s1).2⟩ : quotOfQuot V W)⁻¹
          * ⟨QuotientGroup.mk' V ((Quotient.out s2 : W) : G),
            Subgroup.mem_map_of_mem _ (Quotient.out s2).2⟩
          ∈ (quotOfQuot V U).subgroupOf (quotOfQuot V W) := QuotientGroup.eq.1 hs
      have hmemG : (QuotientGroup.mk' V (((Quotient.out s1 : W) : G)⁻¹
          * ((Quotient.out s2 : W) : G))) ∈ quotOfQuot V U := by
        have := Subgroup.mem_subgroupOf.1 hmem
        simpa [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv] using this
      obtain ⟨u, hu, hueq⟩ := Subgroup.mem_map.1 hmemG
      have hgU : ((Quotient.out s1 : W) : G)⁻¹ * ((Quotient.out s2 : W) : G) ∈ U := by
        have hv : u⁻¹ * (((Quotient.out s1 : W) : G)⁻¹ * ((Quotient.out s2 : W) : G)) ∈ V :=
          QuotientGroup.eq.1 hueq
        have : ((Quotient.out s1 : W) : G)⁻¹ * ((Quotient.out s2 : W) : G)
            = u * (u⁻¹ * (((Quotient.out s1 : W) : G)⁻¹ * ((Quotient.out s2 : W) : G))) := by
          rw [mul_inv_cancel_left]
        rw [this]
        exact mul_mem hu (hVU hv)
      have hmemW : (Quotient.out s1 : W)⁻¹ * Quotient.out s2 ∈ U.subgroupOf W :=
        Subgroup.mem_subgroupOf.2 (by simpa [Subgroup.coe_mul, Subgroup.coe_inv] using hgU)
      rw [← Quotient.out_eq' s1, ← Quotient.out_eq' s2]
      exact QuotientGroup.eq.2 hmemW
    · -- Surjectivity.
      intro t
      obtain ⟨w0, hw0, hw0eq⟩ := Subgroup.mem_map.1 (Quotient.out t : quotOfQuot V W).2
      set s0 : W ⧸ U.subgroupOf W := QuotientGroup.mk (⟨w0, hw0⟩ : W) with hs0
      refine ⟨s0, ?_⟩
      dsimp only
      rw [← Quotient.out_eq' t]
      refine QuotientGroup.eq.2 ?_
      rw [Subgroup.mem_subgroupOf]
      -- The relevant `W/U`-representatives differ by a `U`-element.
      have hsW : (Quotient.out s0 : W)⁻¹ * ⟨w0, hw0⟩ ∈ U.subgroupOf W :=
        QuotientGroup.eq.1 ((Quotient.out_eq' s0).trans hs0)
      have hsU : ((Quotient.out s0 : W) : G)⁻¹ * w0 ∈ U := by
        simpa [Subgroup.coe_mul, Subgroup.coe_inv] using Subgroup.mem_subgroupOf.1 hsW
      have hmemG : (QuotientGroup.mk' V (((Quotient.out s0 : W) : G)⁻¹ * w0))
          ∈ quotOfQuot V U := Subgroup.mem_map_of_mem _ hsU
      simpa [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, ← hw0eq] using hmemG
  · -- Summand identity, using `U/V`-invariance of `↑y`.
    intro s
    set ws : quotOfQuot V W := ⟨QuotientGroup.mk' V ((Quotient.out s : W) : G),
      Subgroup.mem_map_of_mem _ (Quotient.out s).2⟩ with hws
    -- `out (mk ws)` differs from `ws` by an element of `U/V`.
    have hmkeq : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk ws :
          (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W))) :
          (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W))
        = QuotientGroup.mk ws := Quotient.out_eq' _
    have hp : (Quotient.out (QuotientGroup.mk ws :
            (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W)))⁻¹ * ws
          ∈ (quotOfQuot V U).subgroupOf (quotOfQuot V W) := QuotientGroup.eq.1 hmkeq
    have hws_eq : ws = Quotient.out (QuotientGroup.mk ws :
          (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W))
        * ((Quotient.out (QuotientGroup.mk ws :
            (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W)))⁻¹ * ws) := by
      rw [mul_inv_cancel_left]
    have hrho : (Rep.quotientToInvariants A V).ρ ((ws : quotOfQuot V W) : G ⧸ V) (y :
      (Rep.quotientToInvariants A V).V)
        = (Rep.quotientToInvariants A V).ρ ((Quotient.out (QuotientGroup.mk ws :
          (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W)) :
            quotOfQuot V W) : G ⧸ V) (y : (Rep.quotientToInvariants A V).V) := by
      conv_lhs => rw [hws_eq]
      rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply,
        hyP ⟨(((Quotient.out (QuotientGroup.mk ws :
              (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W)))⁻¹ * ws :
            quotOfQuot V W) : G ⧸ V), Subgroup.mem_subgroupOf.1 hp⟩]
    rw [← hrho, show ((ws : quotOfQuot V W) : G ⧸ V)
        = (((Quotient.out s : W) : G) : G ⧸ V) from rfl, fixedRep_rho_coe]
    rfl

/-- Underlying-vector value of the quotient-group norm `N_{G/X}` on `A^X`: the
corestricted full-group norm of `Rep.quotientToInvariants A X` (the group `G/X`), applied to
`v ∈ A^X` and coerced back into `A`, is the sum of `A.ρ (rep)` over coset
representatives `Quotient.out q` (`q ∈ G/X`). This is the analogue of
`normEndo_layer_coe` for the *full* quotient-group norm rather than a layer
norm. -/
-- blueprint.tex profinite-cohom:def-comp-def (quotient-group norm on underlying vectors)
private lemma tateNorm_fixedRep_coe (X : Subgroup G) [X.Normal] [Finite (G ⧸ X)]
    (v : (Rep.quotientToInvariants A X).V) :
    (((tateNormToInvariants (Rep.quotientToInvariants A X) v) :
      (Rep.quotientToInvariants A X).V) : A.V)
      = ∑ q : G ⧸ X, A.ρ (Quotient.out q) (v : A.V) := by
  classical
  change ((Representation.norm (Rep.quotientToInvariants A X).ρ v :
    (Rep.quotientToInvariants A X).V) : A.V) = _
  rw [Representation.norm, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => rw [← Quotient.out_eq' q]
  exact fixedRep_rho_coe A X (Quotient.out q) v

/-- **Multiplicativity of the quotient-group norm on underlying vectors**
(`\label{profinite-cohom:def-comp-def}`): for nested normal `X ≤ Y` in the finite
group `G` and an `X`-invariant vector `v`, the coset-representative decomposition
`∑_{p ∈ G/X} = ∑_{q ∈ G/Y} ∑_{r ∈ Y/X}` holds:
`N_{G/Y}(N_{Y/X} v) = N_{G/X} v` on underlying vectors. This is the
quotient-group (outer group = full `G/Y`) analogue of `normEndo_of_le`, obtained
by the coset-tower bijection `(G/Y) × (Y/X) ≃ G/X`. -/
-- blueprint.tex profinite-cohom:def-comp-def (N_{G/Y} ∘ N_{Y/X} = N_{G/X} on vectors)
private lemma norm_quot_layer_mul (X Y : Subgroup G) [X.Normal] [Y.Normal]
    [Finite (G ⧸ X)] [Finite (G ⧸ Y)] [Finite (Y ⧸ X.subgroupOf Y)]
    (hXY : X ≤ Y) (v : A.V) (hv : ∀ g ∈ X, A.ρ g v = v) :
    ∑ q : G ⧸ Y, A.ρ (Quotient.out q)
        (∑ r : Y ⧸ X.subgroupOf Y, A.ρ ((Quotient.out r : Y) : G) v)
      = ∑ p : G ⧸ X, A.ρ (Quotient.out p) v := by
  classical
  simp only [map_sum, ← Module.End.mul_apply, ← map_mul]
  rw [← Fintype.sum_prod_type
    (f := fun p : (G ⧸ Y) × (Y ⧸ X.subgroupOf Y) =>
      A.ρ (Quotient.out p.1 * ((Quotient.out p.2 : Y) : G)) v)]
  refine Fintype.sum_bijective
    (fun p : (G ⧸ Y) × (Y ⧸ X.subgroupOf Y) =>
      (QuotientGroup.mk (Quotient.out p.1 * ((Quotient.out p.2 : Y) : G)) : G ⧸ X))
    ?_ _ _ ?_
  · constructor
    · -- Injectivity.
      rintro p q hpq
      dsimp only at hpq
      have hmem0 : (Quotient.out p.1 * ((Quotient.out p.2 : Y) : G))⁻¹
            * (Quotient.out q.1 * ((Quotient.out q.2 : Y) : G)) ∈ X :=
        QuotientGroup.eq.1 hpq
      have hproj : ∀ r : (G ⧸ Y) × (Y ⧸ X.subgroupOf Y),
          (QuotientGroup.mk (Quotient.out r.1 * ((Quotient.out r.2 : Y) : G)) : G ⧸ Y)
            = r.1 := by
        intro r
        conv_rhs => rw [← Quotient.out_eq' r.1]
        rw [QuotientGroup.eq]
        have hcoe : (Quotient.out r.1 * ((Quotient.out r.2 : Y) : G))⁻¹
              * Quotient.out r.1 = ((Quotient.out r.2 : Y) : G)⁻¹ := by group
        rw [hcoe]
        exact inv_mem (Quotient.out r.2).2
      have hp1 : p.1 = q.1 := by
        rw [← hproj p, ← hproj q]
        exact QuotientGroup.eq.2 (hXY hmem0)
      have hp2 : p.2 = q.2 := by
        rw [← Quotient.out_eq' p.2, ← Quotient.out_eq' q.2, QuotientGroup.eq,
          Subgroup.mem_subgroupOf]
        have hout : Quotient.out p.1 = Quotient.out q.1 := congrArg Quotient.out hp1
        have hval : (((Quotient.out p.2 : Y)⁻¹ * Quotient.out q.2 : Y) : G)
            = (Quotient.out p.1 * ((Quotient.out p.2 : Y) : G))⁻¹
              * (Quotient.out q.1 * ((Quotient.out q.2 : Y) : G)) := by
          rw [hout]
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          group
        rw [hval]
        exact hmem0
      exact Prod.ext hp1 hp2
    · -- Surjectivity.
      intro t
      set q : G ⧸ Y := QuotientGroup.mk (Quotient.out t) with hq
      have hdmem : (Quotient.out q)⁻¹ * Quotient.out t ∈ Y :=
        QuotientGroup.eq.1 ((Quotient.out_eq' q).trans hq)
      set dY : Y := ⟨(Quotient.out q)⁻¹ * Quotient.out t, hdmem⟩ with hdY
      set r : Y ⧸ X.subgroupOf Y := QuotientGroup.mk dY with hr
      refine ⟨(q, r), ?_⟩
      rw [← Quotient.out_eq' t, QuotientGroup.eq]
      have hrmem : (Quotient.out r)⁻¹ * dY ∈ X.subgroupOf Y :=
        QuotientGroup.eq.1 ((Quotient.out_eq' r).trans hr)
      have hrX := (Subgroup.mem_subgroupOf).1 hrmem
      have hdYcoe : ((dY : Y) : G) = (Quotient.out q)⁻¹ * Quotient.out t := rfl
      have hgoal : (Quotient.out q * ((Quotient.out r : Y) : G))⁻¹ * Quotient.out t
          = (((Quotient.out r : Y)⁻¹ * dY : Y) : G) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, hdYcoe]
        group
      rw [hgoal]
      exact hrX
  · -- The summand identity, using `X`-invariance of `v`.
    intro p
    set a : G := Quotient.out p.1 * ((Quotient.out p.2 : Y) : G) with ha
    have hmkeq : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk a : G ⧸ X)) : G ⧸ X)
        = QuotientGroup.mk a := Quotient.out_eq' _
    have hcoset : (Quotient.out (QuotientGroup.mk a : G ⧸ X))⁻¹ * a ∈ X :=
      QuotientGroup.eq.1 hmkeq
    have haeq : a = Quotient.out (QuotientGroup.mk a : G ⧸ X)
        * ((Quotient.out (QuotientGroup.mk a : G ⧸ X))⁻¹ * a) := by
      rw [mul_inv_cancel_left]
    conv_lhs => rw [haeq]
    rw [map_mul, Module.End.mul_apply, hv _ hcoset]

/-- **Generic nested norm-image inclusion** `N_{G/X} A^X ⊆ N_{G/Y} A^Y` for
nested normal `X ≤ Y` (`\label{profinite-cohom:def-comp-def}`, degree-`0`
well-definedness): under the identifications `(A^X)^{G/X} = A^G = (A^Y)^{G/Y}`
given by `invariantsInclToFixed`, the layer norm image over `G/X` is contained in
the one over `G/Y`. This follows from the multiplicativity
`N_{G/X} = N_{G/Y} ∘ N_{Y/X}` (`norm_quot_layer_mul`): given `x ∈ A^G` with
`x = N_{G/X} v`, take `w := N_{Y/X} v ∈ A^Y`
(`infTransCoeffLinearEquiv ∘ normToInvariants`), so `x = N_{G/Y} w`. -/
-- blueprint.tex profinite-cohom:def-comp-def (nested inclusion N_{G/X}A^X ⊆ N_{G/Y}A^Y)
private theorem normSubmodule_layer_le_step (X Y : Subgroup G) [X.Normal] [Y.Normal]
    [Finite (G ⧸ X)] [Finite (G ⧸ Y)] [Finite ↥(quotOfQuot X Y)]
    [Finite (Y ⧸ X.subgroupOf Y)] (hXY : X ≤ Y) :
    (normSubmodule (Rep.quotientToInvariants A X)).comap (invariantsInclToFixed A X)
      ≤ (normSubmodule (Rep.quotientToInvariants A Y)).comap (invariantsInclToFixed A Y) := by
  classical
  intro y hy
  rw [Submodule.mem_comap, normSubmodule, LinearMap.mem_range] at hy
  obtain ⟨v, hv⟩ := hy
  have hvcoe : ∀ g ∈ X, A.ρ g (v : A.V) = (v : A.V) :=
    fun g hg => (Representation.mem_invariants _ _).1 v.2 ⟨g, hg⟩
  have hcoe : (((tateNormToInvariants (Rep.quotientToInvariants A X) v) :
    (Rep.quotientToInvariants A X).V) : A.V)
      = (y : A.V) := by rw [hv]; rfl
  rw [tateNorm_fixedRep_coe] at hcoe
  set w : (Rep.quotientToInvariants A Y).V :=
    infTransCoeffLinearEquiv A X Y hXY
      (normToInvariants (Rep.quotientToInvariants A X) (quotOfQuot X Y) v) with hw
  have hwcoe : ((w : (Rep.quotientToInvariants A Y).V) : A.V)
      = ∑ r : Y ⧸ X.subgroupOf Y, A.ρ ((Quotient.out r : Y) : G) (v : A.V) := by
    rw [hw, show (((infTransCoeffLinearEquiv A X Y hXY
          (normToInvariants (Rep.quotientToInvariants A X) (quotOfQuot X Y) v)) :
            (Rep.quotientToInvariants A Y).V) : A.V)
        = (((normToInvariants (Rep.quotientToInvariants A X) (quotOfQuot X Y) v) :
          (Rep.quotientToInvariants A X).V) : A.V)
        from rfl, normToInvariants_coe, normEndo_layer_coe]
  rw [Submodule.mem_comap, normSubmodule, LinearMap.mem_range]
  refine ⟨w, ?_⟩
  refine Subtype.ext (Subtype.ext ?_)
  rw [tateNorm_fixedRep_coe]
  change ∑ q : G ⧸ Y, A.ρ (Quotient.out q) (w : A.V) = (y : A.V)
  rw [hwcoe, norm_quot_layer_mul A X Y hXY (v : A.V) hvcoe, hcoe]

include hWV in
/-- **First nested norm-image inclusion** `N_{G/W} A^W ⊆ N_{G/V} A^V`
(`\label{profinite-cohom:def-comp-def}`, degree-`0` well-definedness): under the
identifications `(A^W)^{G/W} = A^G = (A^V)^{G/V}` given by `invariantsInclToFixed`,
the layer norm image over `G/W` is contained in the one over `G/V`. This follows
from the multiplicativity `N_{G/W} = N_{G/V} ∘ N_{V/W}`, so
`N_{G/W} A^W = N_{G/V}(N_{V/W} A^W) ⊆ N_{G/V} A^V`. -/
-- blueprint.tex profinite-cohom:def-comp-def (nested inclusion N_{G/W}A^W ⊆ N_{G/V}A^V)
theorem normSubmodule_layer_le_WV :
    (normSubmodule (Rep.quotientToInvariants A W)).comap (invariantsInclToFixed A W)
      ≤ (normSubmodule (Rep.quotientToInvariants A V)).comap (invariantsInclToFixed A V) := by
  let : Fintype (G ⧸ W) := Fintype.ofFinite _
  let : Fintype (G ⧸ V) := Fintype.ofFinite _
  let : Fintype (V ⧸ W.subgroupOf V) := Fintype.ofFinite _
  exact normSubmodule_layer_le_step A W V hWV

include hVU in
/-- **Second nested norm-image inclusion** `N_{G/V} A^V ⊆ N_{G/U} A^U`
(`\label{profinite-cohom:def-comp-def}`, degree-`0` well-definedness): the
continuation of `normSubmodule_layer_le_WV` one layer up, from the
multiplicativity `N_{G/V} = N_{G/U} ∘ N_{U/V}`. Chaining the two gives the full
nested chain `N_{G/W} A^W ⊆ N_{G/V} A^V ⊆ N_{G/U} A^U`. -/
-- blueprint.tex profinite-cohom:def-comp-def (nested inclusion N_{G/V}A^V ⊆ N_{G/U}A^U)
theorem normSubmodule_layer_le_VU :
    (normSubmodule (Rep.quotientToInvariants A V)).comap (invariantsInclToFixed A V)
      ≤ (normSubmodule (Rep.quotientToInvariants A U)).comap (invariantsInclToFixed A U) := by
  let : Fintype (G ⧸ V) := Fintype.ofFinite _
  let : Fintype (G ⧸ U) := Fintype.ofFinite _
  let : Fintype (U ⧸ V.subgroupOf U) := Fintype.ofFinite _
  exact normSubmodule_layer_le_step A V U hVU

end NormLayerMultiplicativity

section DeflationTransport

open TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (W V : Subgroup G) [W.Normal] [V.Normal] (h : W ≤ V)

-- The two nested quotients are finite because `G` is; needed for their Tate
-- cohomology and for `tateCohomologyIsoOfCompatiblePair`.
noncomputable instance : Fintype (G ⧸ V) := Fintype.ofFinite _
noncomputable instance : Fintype ((G ⧸ W) ⧸ quotOfQuot W V) := Fintype.ofFinite _

/-- **Tate-cohomology transport isomorphism along the third-isomorphism
identification** (support for `profinite-cohom:def-comp-def`).

For a nested normal chain `W ≤ V` (both normal in the finite group `G`) and
every `i : ℤ`, the degreewise isomorphism of `ModuleCat k`
\[
  ε_i : Ĥⁱ((G/W)/(V/W),\, (A^W)^{V/W}) \;≅\; Ĥⁱ(G/V,\, A^V).
\]

This is the object that makes the composite `def_{V,U} ∘ ε ∘ def_{W,V}`
well-typed in the deflation-transitivity equation: `def_{W,V}` lands in
`Ĥⁱ((G/W)/(V/W), (A^W)^{V/W})` whereas `def_{V,U}` starts at `Ĥⁱ(G/V, A^V)`,
and these are isomorphic but not equal objects.

Because Tate cohomology is not functorial in the group in general, the transport
is built from `TateCohomology.tateCohomologyIsoOfCompatiblePair`, which *does*
provide change-of-group transport along a group **isomorphism**
`e : H₁ ≃* H₂` together with a compatible coefficient iso
`φ : Rep.res e.toMonoidHom B ≅ A`. Here we take
`e := (QuotientGroup.quotientQuotientEquivQuotient W V h).symm : G/V ≃* (G/W)/(V/W)` (Noether's
third
isomorphism theorem, `TateCohomology.infTransEquiv`) and
`φ := infTransCoeffIso A W V h : Rep.res e.toMonoidHom ((A^W)^{V/W}) ≅ A^V`
(the coefficient `Rep`-iso, `TateCohomology.infTransCoeffIso`). The compatible-pair
construction is uniform in `i`, so no degreewise case split is needed. -/
-- blueprint.tex profinite-cohom:def-comp-def (transitivity of deflation) —
-- the third-isomorphism transport iso ε for composing the two deflations.
-- blueprint.tex foundations:inf (Def. 1.15) — third-isomorphism identifications.
-- Transparent wrapper: a relabel of `tateCohomologyIsoOfCompatiblePair` at the third-isomorphism
-- pair. Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in
-- `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def deflationTransportIso (i : ℤ) :
    (_root_.tateCohomologyFunctor i).obj
        ((Rep.quotientToInvariants A W).quotientToInvariants (quotOfQuot W V)) ≅
      (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A V) :=
  tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient W V h).symm
    (infTransCoeffIso A W V h) i

/-- **Degree-`(-1)` modified-homology characterization of `deflationTransportIso`**
(specialization of `tateCohomologyIsoOfCompatiblePair_negOne_conj`; support for
`profinite-cohom:def-comp-def`).

Conjugated through the modified-homology presentation
`modifiedHomologyZeroIsoTateNegOne`, the transport iso `deflationTransportIso`
at degree `-1` is the `Submodule.mapQ` on the norm-kernel / augmentation
quotients `{}_{N}·/I·` induced by the compatible-pair norm-kernel map
`compatibleNormKerMap (QuotientGroup.quotientQuotientEquivQuotient W V h).symm (infTransCoeffIso A W
V h)`.
Since `infTransCoeffIso A W V h = Rep.mkIso (… infTransCoeffLinearEquiv …)`, the
underlying linear map of this compatible-pair map is `infTransCoeffLinearEquiv`
(the identity on underlying vectors of `A`), so this identifies the degree-`(-1)`
transport with the modified-homology map induced by `infTransCoeffLinearEquiv`. -/
-- blueprint.tex profinite-cohom:def-comp-def (degree -1 transport characterization)
-- blueprint.tex foundations:inf (Def. 1.15); foundations:tate-cor-res (Prop. 1.20)
theorem deflationTransportIso_negOne_conj :
    (modifiedHomologyZeroIsoTateNegOne
          ((Rep.quotientToInvariants A W).quotientToInvariants (quotOfQuot W V))).hom
        ≫ (deflationTransportIso A W V h (-1)).hom
        ≫ (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A V)).inv =
      ModuleCat.ofHom (Submodule.mapQ _ _
        (compatibleNormKerMap (QuotientGroup.quotientQuotientEquivQuotient W V h).symm
          (infTransCoeffIso A W V h))
        (compatibleNormKerMap_augmentation_le
          (QuotientGroup.quotientQuotientEquivQuotient W V h).symm
          (infTransCoeffIso A W V h))) := by
  -- `deflationTransportIso A W V h (-1)` is by definition the compatible-pair
  -- transport iso for `e := (QuotientGroup.quotientQuotientEquivQuotient W V h).symm` and
  -- `φ := infTransCoeffIso A W V h`, so this is precisely the general lemma
  -- `tateCohomologyIsoOfCompatiblePair_negOne_conj` specialized.
  exact tateCohomologyIsoOfCompatiblePair_negOne_conj
    (QuotientGroup.quotientQuotientEquivQuotient W V h).symm (infTransCoeffIso A W V h)

/-- **Homology-duality compatibility of the deflation transport isomorphism**
(support for `profinite-cohom:def-comp-def`, degrees `i = -(n+1) ≤ -2`).

Under the homology-duality identification `Θ^{-(n+1)} ≅ Hₙ`
(`tateNegIsoHomology`), the change-of-group transport isomorphism
`deflationTransportIso A W V h i = tateCohomologyIsoOfCompatiblePair
(QuotientGroup.quotientQuotientEquivQuotient W V h).symm (infTransCoeffIso A W V h) i` corresponds
to the
ordinary `groupHomology` change-of-group functoriality map along the
third-isomorphism iso `QuotientGroup.quotientQuotientEquivQuotient W V h : (G/W)/(V/W) ≃* G/V` and
the
coefficient iso `infTransCoeffIso A W V h`.  Concretely, the square

  Θ^{-(n+1)}((G/W)/(V/W), (A^W)^{V/W}) --ε--> Θ^{-(n+1)}(G/V, A^V)
         |                                          |
   tateNegIsoHomology                        tateNegIsoHomology
         v                                          v
  Hₙ((G/W)/(V/W), (A^W)^{V/W}) --map--> Hₙ(G/V, A^V)

commutes, where the bottom map is `groupHomology.map` for the compatible pair.

This is the negative-degree bridge that transports the homology-level identity
(`profinite-cohom-3-4-3-3-1`) up to Tate cohomology in degrees `≤ -2`; it is the
specialisation of `TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology`
to `e := (QuotientGroup.quotientQuotientEquivQuotient W V h).symm`, `φ := infTransCoeffIso A W V h`.
-/
-- blueprint.tex profinite-cohom:def-comp-def (transitivity of deflation, degrees ≤ -2)
-- blueprint.tex profinite-cohom:homology-duality (Θ^{-n-1} ≅ Hₙ)
theorem deflationTransportIso_hom_comp_tateNegIsoHomology
    (i : ℤ) (n : ℕ) (hin : i = -(n + 1)) [NeZero n] :
    (deflationTransportIso A W V h i).hom
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants A V) i n hin).hom
      = (tateNegIsoHomology
            ((Rep.quotientToInvariants A W).quotientToInvariants (quotOfQuot W V)) i n hin).hom
        ≫ groupHomology.map
          (QuotientGroup.quotientQuotientEquivQuotient W V h).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient W V h).symm
                ((Rep.quotientToInvariants A W).quotientToInvariants (quotOfQuot W V))
              ≫ (Rep.resFunctor
                (QuotientGroup.quotientQuotientEquivQuotient W V h).symm.symm.toMonoidHom).map
                  (infTransCoeffIso A W V h).hom) n := by
  exact tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology
    (QuotientGroup.quotientQuotientEquivQuotient W V h).symm (infTransCoeffIso A W V h) i n hin

end DeflationTransport

section DeflationTransitivity

open TateCohomology CategoryTheory

/-!
## Transitivity of deflation (node `profinite-cohom:def-comp-def`)

For a nested normal chain `W ◁ V ◁ U ◁ G` and every `i ≤ 0`, deflation is
transitive:
\[
  def_{V,U} ∘ def_{W,V} = def_{W,U} : Ĥⁱ(G/W, A^W) ⟶ Ĥⁱ(G/U, A^U).
\]
Since the intermediate objects `Ĥⁱ((G/W)/(V/W), (A^W)^{V/W})` (the target of
`def_{W,V}`) and `Ĥⁱ(G/V, A^V)` (the source of `def_{V,U}`) are isomorphic but
not equal `ModuleCat`s, the composite is threaded through the third-isomorphism
transport isomorphisms `ε = deflationTransportIso` of `profinite-cohom-3-4-1`.
-/

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (W V U : Subgroup G) [W.Normal] [V.Normal] [U.Normal]
  (hWV : W ≤ V) (hVU : V ≤ U)

-- All the layer quotients are finite because `G` is; needed for their Tate
-- cohomology and for the deflation/transport constructions below.
noncomputable instance : Fintype (G ⧸ W) := Fintype.ofFinite _
noncomputable instance : Fintype (G ⧸ V) := Fintype.ofFinite _
noncomputable instance : Fintype (G ⧸ U) := Fintype.ofFinite _
noncomputable instance : Fintype (quotOfQuot W V) := Fintype.ofFinite _
noncomputable instance : Fintype (quotOfQuot V U) := Fintype.ofFinite _
noncomputable instance : Fintype (quotOfQuot W U) := Fintype.ofFinite _

/-- **Transitivity of deflation** (`\label{profinite-cohom:def-comp-def}`):
for a nested normal chain `W ◁ V ◁ U ◁ G` and every `i ≤ 0`, the two-step
deflation `def_{V,U} ∘ def_{W,V}` equals the one-step deflation `def_{W,U}`, as
maps `Ĥⁱ(G/W, A^W) ⟶ Ĥⁱ(G/U, A^U)`.

Here `def_{X,Y} = deflation (Rep.quotientToInvariants A X) (quotOfQuot X Y) i hi` is the
deflation of `profinite-cohom:deflation` applied to `G/X`, its normal subgroup
`Y/X = quotOfQuot X Y`, and coefficients `A^X = Rep.quotientToInvariants A X` (recall
`(A^X)^{Y/X} = A^Y`). The transport isomorphisms
`ε_{X,Y} = deflationTransportIso A X Y h i` of `profinite-cohom-3-4-1` identify
the intermediate objects `Ĥⁱ((G/X)/(Y/X), (A^X)^{Y/X}) ≅ Ĥⁱ(G/Y, A^Y)` so that
the two deflations compose on the nose.

The proof is degreewise, per the blueprint:
* **degree `0`** — both deflations are induced by the identity on `A^G`, so the
  composite is the identity-induced map, well defined via the nested inclusions
  `N_{G/W}A^W ⊆ N_{G/V}A^V ⊆ N_{G/U}A^U` (`normSubmodule_layer_le_WV/VU`);
* **degree `-1`** — the composite of the coefficient norms
  `N_{U/V} ∘ N_{V/W} = N_{U/W}` (`normToInvariants_layer_mul`);
* **degrees `≤ -2`** — the chain-level `α_{-i}` transitivity of
  `profinite-cohom-3-3` together with the norm multiplicativity above.

The common transitivity equation is abbreviated `DeflationComp i hi` below; the
main theorem is assembled by case split on `i ≤ 0` from the three clause lemmas
(`deflation_comp_deflation_zero`/`_negOne`/`_neg`), each deferred to its own
proof child. -/
-- blueprint.tex profinite-cohom:def-comp-def (transitivity of deflation) —
-- the shared LHS = RHS equation, degree-generic.
def DeflationComp (i : ℤ) (hi : i ≤ 0) : Prop :=
    deflation (Rep.quotientToInvariants A W) (quotOfQuot W V) i hi
        ≫ (deflationTransportIso A W V hWV i).hom
        ≫ deflation (Rep.quotientToInvariants A V) (quotOfQuot V U) i hi
        ≫ (deflationTransportIso A V U hVU i).hom
      = deflation (Rep.quotientToInvariants A W) (quotOfQuot W U) i hi
        ≫ (deflationTransportIso A W U (hWV.trans hVU) i).hom

-- Transparent wrapper: a `Prop` abbreviation of one commuting square.
attribute [implicit_reducible] DeflationComp

/-- **Degree `0` clause** of deflation transitivity: both deflations are induced
by the identity on `A^G`, so the composite is the identity-induced map, well
defined via the nested inclusions `N_{G/W}A^W ⊆ N_{G/V}A^V ⊆ N_{G/U}A^U`
(`normSubmodule_layer_le_WV`/`_VU`), with the transport isos matched via
`tateCohomologyIsoOfCompatiblePair` naturality. -/
-- blueprint.tex profinite-cohom:def-comp-def (degree 0 clause)
theorem deflation_comp_deflation_zero (i : ℤ) (hi : i ≤ 0) (h0 : i = 0) :
    DeflationComp A W V U hWV hVU i hi := by
  subst h0
  unfold DeflationComp
  -- Reduce each deflation at degree `0` to `deflationTateZero`, and unfold the
  -- transport isos to compatible-pair Tate isos.
  simp only [deflation_apply_zero, deflationTransportIso]
  -- It suffices to check the equality after precomposing with the canonical
  -- surjection `tateZeroπ (Rep.quotientToInvariants A W)`, which is an epimorphism.
  have : Epi (tateZeroπ (Rep.quotientToInvariants A W)) :=
    (ModuleCat.epi_iff_surjective _).2 (tateZeroπ_surjective _)
  rw [← cancel_epi (tateZeroπ (Rep.quotientToInvariants A W))]
  -- Push `tateZeroπ` through each deflation and each transport iso.
  rw [reassoc_of% (tateZeroπ_comp_deflationTateZero (Rep.quotientToInvariants A W)
    (quotOfQuot W V)),
    reassoc_of% (tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair
      (QuotientGroup.quotientQuotientEquivQuotient W V hWV).symm (infTransCoeffIso A W V hWV)),
    reassoc_of% (tateZeroπ_comp_deflationTateZero (Rep.quotientToInvariants A V) (quotOfQuot V U)),
    tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair
      (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm (infTransCoeffIso A V U hVU),
    reassoc_of% (tateZeroπ_comp_deflationTateZero (Rep.quotientToInvariants A W) (quotOfQuot W U)),
    tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair
      (QuotientGroup.quotientQuotientEquivQuotient W U (hWV.trans hVU)).symm
        (infTransCoeffIso A W U (hWV.trans hVU))]
  -- Now both sides are `ofHom (composite invariants map) ≫ tateZeroπ (Rep.quotientToInvariants A
  -- U)`.
  -- The two composite invariants maps agree, because each factor is the identity
  -- on the underlying `A^G`-vector.
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

/-- **Degree `-1` clause** of deflation transitivity: the composite of the
coefficient norms `N_{U/V} ∘ N_{V/W} = N_{U/W}` (`normToInvariants_layer_mul`),
with the transport isos matched via `tateCohomologyIsoOfCompatiblePair`
naturality. -/
-- blueprint.tex profinite-cohom:def-comp-def (degree -1 clause)
theorem deflation_comp_deflation_negOne (i : ℤ) (hi : i ≤ 0) (h1 : i = -1) :
    DeflationComp A W V U hWV hVU i hi := by
  subst h1
  unfold DeflationComp
  -- Reduce each deflation at degree `-1` to `deflationTateNegOne`.
  rw [deflation_apply_negOne, deflation_apply_negOne, deflation_apply_negOne]
  -- Post-compose both sides with `M(A^U).inv` so that the trailing transport iso
  -- also acquires a matching `M(A^U).inv` factor for the conjugation lemma.
  rw [← cancel_mono (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U)).inv]
  -- Unfold `deflationTateNegOne` and normalise the
  -- `Rep.quotientToInvariants`/`quotientToInvariants`
  -- object forms so the transport conjugation lemmas below match on the nose.
  rw [deflationTateNegOne, deflationTateNegOne, deflationTateNegOne]
  simp only [Category.assoc]
  -- The degree `-1` characterization of each transport iso.
  have cWV := deflationTransportIso_negOne_conj A W V hWV
  have cVU := deflationTransportIso_negOne_conj A V U hVU
  have cWU := deflationTransportIso_negOne_conj A W U (hWV.trans hVU)
  -- Replace each `M(·).hom ≫ transport.hom ≫ M(·).inv` block by its `mapQ` form.
  rw [reassoc_of% cWV, cVU, cWU]
  -- Cancel the outer isomorphism `M(A^W).inv` on both sides.
  rw [Iso.cancel_iso_inv_left]
  -- Normalise every `Rep.quotientToInvariants`/`quotientToInvariants`/`modifiedHomologyZero` form
  -- uniformly so the `Submodule.mapQ` composites become syntactically type-correct.
  dsimp only [modifiedHomologyZero]
  -- Merge the `Submodule.mapQ` composites into single `ofHom`s.
  simp only [← ModuleCat.ofHom_comp]
  -- Reduce to the underlying linear-map equality on the norm-kernel quotients.
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_ofHom]
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro x
  -- Both sides are `mkQ` of a norm-kernel element; reduce to the underlying `A^U`.
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
  congr 1
  apply Subtype.ext
  -- Underlying-vector computation: `N_{U/V} ∘ N_{V/W} = N_{U/W}`, matched through
  -- the third-isomorphism coefficient identifications `infTransCoeffLinearEquiv`.
  rw [compatibleNormKerMap_coe, compatibleNormKerMap_coe, coeffNormNormKer_apply_val,
    coeffNormNormKer_apply_val, compatibleNormKerMap_coe, coeffNormNormKer_apply_val,
    infTransCoeffIso_hom_hom_apply, infTransCoeffIso_hom_hom_apply, infTransCoeffIso_hom_hom_apply]
  exact normToInvariants_layer_mul A W V U hWV hVU x

include hWV hVU in
/-- **Homology-level three-layer transitivity of `deflationHomology`** across a
nested normal chain `W ◁ V ◁ U` (the degrees `≤ -2` core of
`\label{profinite-cohom:def-comp-def}`).

This is the identity that the Tate transitivity equation `DeflationComp` for
`i = -(n+1) ≤ -2` descends to on `groupHomology` after conjugating by
`tateNegIsoHomology` and moving the three `deflationTransportIso` factors across
via `deflationTransportIso_hom_comp_tateNegIsoHomology`.  Under that descent each
`deflation` factor becomes a `deflationHomology` and each `deflationTransportIso`
factor becomes the `groupHomology.map` transport along the third-isomorphism
pair `e = (QuotientGroup.quotientQuotientEquivQuotient …).symm`, `φ = infTransCoeffIso …` (the shape
produced
by the bridge lemma).

Proof (deferred): fold every factor to a single `groupHomology.map`
(`deflationHomology_as_map` + `groupHomology.map_comp`), then close with
`groupHomology.map_congr`, matching the composite group homomorphism
(Noether's third-isomorphism collapse `mk'` / `QuotientGroup.quotientQuotientEquivQuotient`
coherence across
the two layers) and the composite coefficient morphism (three-layer norm
multiplicativity `N_{U/V} ∘ N_{V/W} = N_{U/W}`). -/
-- blueprint.tex profinite-cohom:def-comp-def (transitivity of deflation, homology core)
theorem deflationHomology_comp_layer (n : ℕ) [NeZero n] :
    deflationHomology (Rep.quotientToInvariants A W) (quotOfQuot W V) n
        ≫ groupHomology.map
          (QuotientGroup.quotientQuotientEquivQuotient W V hWV).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient W V hWV).symm
                ((Rep.quotientToInvariants A W).quotientToInvariants (quotOfQuot W V))
              ≫ (Rep.resFunctor
                (QuotientGroup.quotientQuotientEquivQuotient W V hWV).symm.symm.toMonoidHom).map
                  (infTransCoeffIso A W V hWV).hom) n
        ≫ deflationHomology (Rep.quotientToInvariants A V) (quotOfQuot V U) n
        ≫ groupHomology.map
          (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
                ((Rep.quotientToInvariants A V).quotientToInvariants (quotOfQuot V U))
              ≫ (Rep.resFunctor
                (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.symm.toMonoidHom).map
                  (infTransCoeffIso A V U hVU).hom) n
      = deflationHomology (Rep.quotientToInvariants A W) (quotOfQuot W U) n
        ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient W U
          (hWV.trans hVU)).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient W U (hWV.trans hVU)).symm
                ((Rep.quotientToInvariants A W).quotientToInvariants (quotOfQuot W U))
              ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient W U
                (hWV.trans hVU)).symm.symm.toMonoidHom).map
                  (infTransCoeffIso A W U (hWV.trans hVU)).hom) n := by
  classical
  -- Fold each `deflationHomology` factor to a single `groupHomology.map`
  -- (`deflationHomology_as_map`), then fuse all `groupHomology.map` factors on
  -- each side with `← groupHomology.map_comp` and close by
  -- `groupHomology.map_congr`.
  rw [deflationHomology_as_map, deflationHomology_as_map, deflationHomology_as_map,
    ← groupHomology.map_comp, ← groupHomology.map_comp, ← groupHomology.map_comp,
    ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ n
  · -- Group-hom compatibility: the two-layer third-isomorphism collapse
    -- `QuotientGroup.quotientQuotientEquivQuotient V U ∘ mk'(U/V) ∘
    -- QuotientGroup.quotientQuotientEquivQuotient W V ∘ mk'(V/W)`
    -- `= QuotientGroup.quotientQuotientEquivQuotient W U ∘ mk'(U/W)` on `G/W`.
    ext x
    have hWVx := DFunLike.congr_fun (infTransEquiv_comp_mk'_mk' W V hWV) x
    have hVUx := DFunLike.congr_fun (infTransEquiv_comp_mk'_mk' V U hVU) x
    have hWUx := DFunLike.congr_fun (infTransEquiv_comp_mk'_mk' W U (hWV.trans hVU)) x
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_symm, QuotientGroup.mk'_apply] at hWVx hVUx hWUx ⊢
    rw [hWVx, hVUx, hWUx]
  · -- Coefficient compatibility: three-layer norm multiplicativity
    -- `N_{U/V} ∘ N_{V/W} = N_{U/W}` on underlying vectors
    -- (`normToInvariants_layer_mul`).
    refine LinearMap.ext fun x => ?_
    exact normToInvariants_layer_mul A W V U hWV hVU x

/-- **Degrees `≤ -2` clause** of deflation transitivity: the chain-level `α_{-i}`
transitivity (`alphaNeg_chain_map` / `deflCochain` agreement, `profinite-cohom-3-3-3`)
together with norm multiplicativity (`normToInvariants_layer_mul`) and
coinvariant functoriality, with the transport isos matched via
`tateCohomologyIsoOfCompatiblePair` naturality. -/
-- blueprint.tex profinite-cohom:def-comp-def (degrees ≤ -2 clause)
theorem deflation_comp_deflation_neg (i : ℤ) (hi : i ≤ 0) (h2 : i ≤ -2) :
    DeflationComp A W V U hWV hVU i hi := by
  -- Degree data: `i = -(n+1)` with `n ≥ 1`.
  obtain ⟨n, hmn⟩ : ∃ n : ℕ, i = -((n : ℤ) + 1) :=
    ⟨(-i - 1).toNat, by
      have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
      push_cast [hcast]; omega⟩
  have : NeZero n := ⟨by omega⟩
  unfold DeflationComp
  -- Replace each `deflation` factor by the homology-duality `deflationTateNeg`
  -- and expand it as `tateNegIsoHomology.hom ≫ deflationHomology ≫ tateNegIsoHomology.inv`.
  rw [deflation_apply_neg (Rep.quotientToInvariants A W) (quotOfQuot W V) i hi n hmn,
      deflation_apply_neg (Rep.quotientToInvariants A V) (quotOfQuot V U) i hi n hmn,
      deflation_apply_neg (Rep.quotientToInvariants A W) (quotOfQuot W U) i hi n hmn,
      deflationTateNeg_eq, deflationTateNeg_eq, deflationTateNeg_eq]
  -- Post-compose with the (iso, hence mono) target homology comparison and
  -- normalise associativity so the transport isos sit next to a
  -- `tateNegIsoHomology.hom` and can be descended via the bridge.
  rw [← cancel_mono (tateNegIsoHomology (Rep.quotientToInvariants A U) i n hmn).hom]
  simp only [Category.assoc]
  -- Descend every `deflationTransportIso` factor to `groupHomology.map` via
  -- `deflationTransportIso_hom_comp_tateNegIsoHomology`.
  rw [deflationTransportIso_hom_comp_tateNegIsoHomology A V U hVU i n hmn,
      deflationTransportIso_hom_comp_tateNegIsoHomology A W U (hWV.trans hVU) i n hmn,
      reassoc_of% deflationTransportIso_hom_comp_tateNegIsoHomology A W V hWV i n hmn]
  -- Cancel the `tateNegIsoHomology` inverse–hom pairs.
  simp only [Iso.inv_hom_id_assoc]
  -- Rewrite the shared homology suffix by the homology-level three-layer
  -- transitivity of `deflationHomology`; both sides then coincide.
  rw [deflationHomology_comp_layer A W V U hWV hVU n]

/-- **Transitivity of deflation** (`\label{profinite-cohom:def-comp-def}`):
for a nested normal chain `W ◁ V ◁ U ◁ G` and every `i ≤ 0`, the two-step
deflation equals the one-step deflation. Assembled from the three degree clauses
by case split on `i ≤ 0`. -/
-- blueprint.tex profinite-cohom:def-comp-def (transitivity of deflation)
theorem deflation_comp_deflation (i : ℤ) (hi : i ≤ 0) :
    deflation (Rep.quotientToInvariants A W) (quotOfQuot W V) i hi
        ≫ (deflationTransportIso A W V hWV i).hom
        ≫ deflation (Rep.quotientToInvariants A V) (quotOfQuot V U) i hi
        ≫ (deflationTransportIso A V U hVU i).hom
      = deflation (Rep.quotientToInvariants A W) (quotOfQuot W U) i hi
        ≫ (deflationTransportIso A W U (hWV.trans hVU) i).hom := by
  by_cases h0 : i = 0
  · exact deflation_comp_deflation_zero A W V U hWV hVU i hi h0
  · by_cases h1 : i = -1
    · exact deflation_comp_deflation_negOne A W V U hWV hVU i hi h1
    · exact deflation_comp_deflation_neg A W V U hWV hVU i hi (by omega)

end DeflationTransitivity

section DeflationNaturality

open CategoryTheory

/-!
## Coefficient naturality of the deflation map (node `profinite-cohom:deflation`)

For a finite group `G`, a normal subgroup `U ⊴ G`, and every `i ≤ 0`, the
deflation map `def : Ĥⁱ(G, A) ⟶ Ĥⁱ(G/U, A^U)` is natural in the coefficient
module `A`: for a morphism of `G`-modules `f : A ⟶ B` in `Rep k G`, the square
\[
  \begin{array}{ccc}
    Ĥⁱ(G, A) & \xrightarrow{def_A} & Ĥⁱ(G/U, A^U)\\
    \big\downarrow{\scriptstyle f_*} & & \big\downarrow{(f^U)_*}\\
    Ĥⁱ(G, B) & \xrightarrow{def_B} & Ĥⁱ(G/U, B^U)
  \end{array}
\]
commutes, where `f^U = (Rep.quotientToInvariantsFunctor (k := k) U).map f : A^U ⟶ B^U`
is the induced map on `U`-fixed points.

Mirroring the case split used for `deflation` itself, the statement is proved
degreewise from the three clause lemmas
(`deflation_naturality_zero`/`_negOne`/`_neg`, i.e. `i = 0`, `i = -1`, `i ≤ -2`).
-/

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  {A B : Rep k G} (f : A ⟶ B) (U : Subgroup G) [U.Normal] [Finite U]

-- `G/U` is finite because `G` is; needed for its Tate cohomology.
noncomputable instance : Fintype (G ⧸ U) := Fintype.ofFinite _

/-- **Coefficient-naturality square of deflation** (`\label{profinite-cohom:deflation}`):
the shared LHS = RHS equation asserting that `deflation` commutes with the
coefficient map `f : A ⟶ B` via the induced map `f^U` on `U`-fixed points
(`Rep.quotientToInvariantsFunctor U`), degree-generic in `i ≤ 0`. -/
-- blueprint.tex profinite-cohom:deflation (coefficient naturality of deflation)
def DeflationNaturalitySquare (i : ℤ) (hi : i ≤ 0) : Prop :=
    deflation A U i hi
        ≫ (tateCohomologyFunctor i).map ((Rep.quotientToInvariantsFunctor (k := k) U).map f)
      = (tateCohomologyFunctor i).map f ≫ deflation B U i hi

-- Transparent wrapper: a `Prop` abbreviation of one commuting square.
attribute [implicit_reducible] DeflationNaturalitySquare

set_option backward.isDefEq.respectTransparency false in
/-- **Degree `0` clause** of coefficient naturality of deflation: in degree `0`
deflation is induced by the identity `A^G → A^G` (`deflationTateZero`), so the
square commutes by naturality of `tateCohomologyZeroIso` and of the identity
inclusion `A^G ⊆ A^U` under `f`. -/
-- blueprint.tex profinite-cohom:deflation (coefficient naturality, degree 0 clause)
theorem deflation_naturality_zero (i : ℤ) (hi : i ≤ 0) (h0 : i = 0) :
    DeflationNaturalitySquare f U i hi := by
  subst h0
  unfold DeflationNaturalitySquare
  -- Reduce each deflation at degree `0` to `deflationTateZero`.
  simp only [deflation_apply_zero]
  -- It suffices to check after precomposing with the epimorphism `tateZeroπ A`.
  have : Epi (tateZeroπ A) :=
    (ModuleCat.epi_iff_surjective _).2 (tateZeroπ_surjective _)
  rw [← cancel_epi (tateZeroπ A)]
  -- Push `tateZeroπ` through each deflation and each functor map, using the
  -- degree-0 naturality bridges.
  have hnatU := tateZeroπ_comp_tateCohomologyFunctor_map (A := Rep.quotientToInvariants A U)
    (B := Rep.quotientToInvariants B U) ((Rep.quotientToInvariantsFunctor (k := k) U).map f)
  rw [reassoc_of% (tateZeroπ_comp_deflationTateZero A U), hnatU,
    reassoc_of% (tateZeroπ_comp_tateCohomologyFunctor_map f),
    tateZeroπ_comp_deflationTateZero B U]
  -- Both sides are now `ofHom (composite invariants map) ≫ tateZeroπ (Rep.quotientToInvariants B
  -- U)`,
  -- and the two composite invariants maps agree, being induced by `f` and the
  -- identity inclusion `A^G ⊆ A^U` on underlying vectors.
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

omit [Finite G] in
/-- **Coefficient naturality of the coefficient norm** `N_U : A_U ⟶ A^U`
(`coeffNorm`): for `f : A ⟶ B` in `Rep k G`, the induced map on `U`-coinvariants
commutes with `N_U` and the induced map `f^U` on `U`-invariants, because
`N_U (f x) = f (N_U x)` (`f` is a `G`-map, `hom_comm_apply`). -/
-- blueprint.tex profinite-cohom:deflation (clause (i): naturality of N_U in coefficients)
lemma coeffNorm_naturality :
    (Rep.quotientToCoinvariantsFunctor (k := k) U).map f ≫ coeffNorm B U
      = coeffNorm A U ≫ (Rep.quotientToInvariantsFunctor (k := k) U).map f := by
  apply Rep.hom_ext
  ext x
  induction x using Representation.Coinvariants.induction_on with
  | _ y =>
    -- Both underlying `B.V`-values reduce definitionally: the left is
    -- `N_U (f y)` (coinvariant map then `coeffNorm`), the right is `f (N_U y)`.
    change normEndo B U (f.hom y) = f.hom (normEndo A U y)
    simp only [normEndo_apply, map_sum]
    exact Finset.sum_congr rfl fun τ _ => (hom_comm_apply f (τ : G) y).symm

/-- **Coefficient naturality of the norm-kernel coefficient norm**
(`\label{profinite-cohom:deflation}` clause (iii)): the coefficient norm on norm
kernels `coeffNormNormKer` is natural in the coefficient module.  For `f : A ⟶ B`
over `G`, the square of `k`-linear maps `normKer A → normKer (Rep.quotientToInvariants B U)`

    coeffMapNormKer (f^U) ∘ₗ coeffNormNormKer A U
      = coeffNormNormKer B U ∘ₗ coeffMapNormKer f

commutes (with `f^U = (Rep.quotientToInvariantsFunctor U).map f`).  On underlying
vectors this is `f (N_U a) = N_U (f a)`, i.e. `f` commutes with the norm
endomorphism `normEndo` because `f` is `G`-equivariant (`hom_comm_apply`). -/
-- blueprint.tex profinite-cohom:deflation (clause (iii): coeffNormNormKer natural in coeffs)
lemma coeffNormNormKer_naturality :
    coeffMapNormKer ((Rep.quotientToInvariantsFunctor (k := k) U).map f) ∘ₗ
        coeffNormNormKer A U
      = coeffNormNormKer B U ∘ₗ coeffMapNormKer f := by
  apply LinearMap.ext
  intro x
  simp only
  apply Subtype.ext
  apply Subtype.ext
  -- Reduce both sides to underlying vectors in `B.V` and use
  -- `f (N_U a) = N_U (f a)`.
  change f.hom (normToInvariants A U (x : A.V) : A.V)
      = (normToInvariants B U (f.hom (x : A.V)) : B.V)
  rw [normToInvariants_coe, normToInvariants_coe]
  -- `f (N_U a) = N_U (f a)`.
  simp only [normEndo_apply, map_sum]
  exact Finset.sum_congr rfl fun τ _ => hom_comm_apply f (τ : G) (x : A.V)

/-- **Coefficient naturality of `coeffNormNormKer` at the modified-homology
quotients** (`\label{profinite-cohom:deflation}` clause (iii)): the induced
`Submodule.mapQ` maps on the modified-homology quotients `{}_{N}·/I·` form a
commuting square, obtained from `coeffNormNormKer_naturality` by passing to the
quotients.  This is the norm-kernel input to the degree-`(-1)` deflation
naturality square. -/
-- blueprint.tex profinite-cohom:deflation (clause (iii): mapQ square on mod-homology quotients)
lemma coeffNormNormKer_mapQ_naturality :
    (Submodule.mapQ _ _ (coeffMapNormKer ((Rep.quotientToInvariantsFunctor (k := k) U).map f))
          (coeffMapNormKer_augmentation_le _)).comp
        (Submodule.mapQ _ _ (coeffNormNormKer A U) (coeffNormNormKer_augmentation_le A U))
      = (Submodule.mapQ _ _ (coeffNormNormKer B U) (coeffNormNormKer_augmentation_le B U)).comp
          (Submodule.mapQ _ _ (coeffMapNormKer f) (coeffMapNormKer_augmentation_le f)) := by
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp only [LinearMap.comp_apply]
  exact congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun (coeffNormNormKer_naturality f U) w)

set_option backward.isDefEq.respectTransparency false in
/-- **Degree `-1` clause** of coefficient naturality of deflation: in degree `-1`
deflation is induced by the coefficient norm `N_U : A_U → A^U`
(`deflationTateNegOne`), which is natural in `A`, so the square commutes.

Both vertical Tate maps are rewritten through the degree-`(-1)` bridge
`tateNegOne_coeffMap_conj` into `Submodule.mapQ` maps on the norm-kernel /
augmentation quotients; conjugating `deflationTateNegOne` by the same
`modifiedHomologyZeroIsoTateNegOne` presentation turns the whole square into a
square of `Submodule.mapQ` maps, closed by `coeffNormNormKer_mapQ_naturality`. -/
-- blueprint.tex profinite-cohom:deflation (coefficient naturality, degree -1 clause)
theorem deflation_naturality_negOne (i : ℤ) (hi : i ≤ 0) (h1 : i = -1) :
    DeflationNaturalitySquare f U i hi := by
  subst h1
  unfold DeflationNaturalitySquare
  rw [deflation_apply_negOne, deflation_apply_negOne]
  -- Restate each `deflationTateNegOne` with its outer target isomorphism written
  -- in `quotientToInvariantsFunctor.obj` form rather than the `Rep.quotientToInvariants`
  -- abbreviation (definitionally equal, so each restatement is `rfl`).  This makes
  -- the target objects syntactically match the degree-`(-1)` bridge
  -- `tateNegOne_coeffMap_conj` applied to `f^U`.
  rw [show deflationTateNegOne A U
        = (modifiedHomologyZeroIsoTateNegOne A).inv ≫
            ModuleCat.ofHom (Submodule.mapQ _ _
              (coeffNormNormKer A U :
                normKer A →ₗ[k] normKer ((Rep.quotientToInvariantsFunctor (k := k) U).obj A))
              (coeffNormNormKer_augmentation_le A U)) ≫
            (modifiedHomologyZeroIsoTateNegOne
              ((Rep.quotientToInvariantsFunctor (k := k) U).obj A)).hom from rfl,
    show deflationTateNegOne B U
        = (modifiedHomologyZeroIsoTateNegOne B).inv ≫
            ModuleCat.ofHom (Submodule.mapQ _ _
              (coeffNormNormKer B U :
                normKer B →ₗ[k] normKer ((Rep.quotientToInvariantsFunctor (k := k) U).obj B))
              (coeffNormNormKer_augmentation_le B U)) ≫
            (modifiedHomologyZeroIsoTateNegOne
              ((Rep.quotientToInvariantsFunctor (k := k) U).obj B)).hom from rfl]
  -- Conjugate the whole square by the outer isomorphisms `M(A).hom`, `M(B^U).inv`.
  rw [← cancel_epi (modifiedHomologyZeroIsoTateNegOne A).hom,
    ← cancel_mono (modifiedHomologyZeroIsoTateNegOne
      ((Rep.quotientToInvariantsFunctor (k := k) U).obj B)).inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  -- LHS = `Q(A) ≫ (M(A^U).hom ≫ map f^U ≫ M(B^U).inv)`,
  -- RHS = `(M(A).hom ≫ map f ≫ M(B).inv) ≫ Q(B)`; rewrite both bridge blocks via
  -- `tateNegOne_coeffMap_conj`.
  rw [tateNegOne_coeffMap_conj ((Rep.quotientToInvariantsFunctor (k := k) U).map f),
    reassoc_of% (tateNegOne_coeffMap_conj f)]
  -- Reduce to the `Submodule.mapQ` naturality square.
  rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
  exact congrArg ModuleCat.ofHom (coeffNormNormKer_mapQ_naturality f U)

/-- **Coefficient naturality of `deflationTateNeg`** (`i = -(n+1) ≤ -2`): the
degree-`i` deflation on Tate cohomology commutes with the coefficient map `f`
and the induced map `f^U` on `U`-invariants.  Proved from the naturality of the
three factors: the homology-duality iso `tateNegIsoHomology` (`Θ^{-(n+1)} ≅ Hₙ`),
coinflation on homology (`groupHomology.coinfNatTrans`), and the coefficient norm
(`coeffNorm_naturality`). -/
-- blueprint.tex profinite-cohom:deflation (coefficient naturality of def, degrees ≤ -2)
theorem deflationTateNeg_naturality (i : ℤ) (n : ℕ) (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    deflationTateNeg A U i n hmn
        ≫ (tateCohomologyFunctor i).map ((Rep.quotientToInvariantsFunctor (k := k) U).map f)
      = (tateCohomologyFunctor i).map f ≫ deflationTateNeg B U i n hmn := by
  simp only [deflationTateNeg_eq]
  -- Ascribe the coefficient map `f^U = (quotientToInvariantsFunctor U).map f` the
  -- type `Rep.quotientToInvariants A U ⟶ Rep.quotientToInvariants B U` (via the
  -- `Rep.quotientToInvariants` abbreviations). This
  -- keeps every homology-side object syntactically `groupHomology _ n` (matching
  -- the `homology` abbrev in `tateNegIsoHomology`), so no opaque `Functor.obj`
  -- blocks the rewrites below.
  let fU : Rep.quotientToInvariants A U ⟶ Rep.quotientToInvariants B U :=
    (Rep.quotientToInvariantsFunctor (k := k) U).map f
  have hfr : (Rep.quotientToInvariantsFunctor (k := k) U).map f = fU := rfl
  rw [hfr]
  -- Naturality of `tateNegIsoHomology` (`Θ^{-(n+1)} ≅ Hₙ`) in the coefficients,
  -- for `f` over `G` and for `f^U = fU` over `G/U`, in `groupHomology.map` form.
  have natf : (tateCohomologyFunctor i).map f ≫ (tateNegIsoHomology B i n hmn).hom
      = (tateNegIsoHomology A i n hmn).hom ≫ groupHomology.map (MonoidHom.id G) f n := by
    have h := (TateCohomology.isoGroupHomology (R := k) (G := G) i n hmn).hom.naturality f
    simp only [groupHomology.functor_map] at h
    exact h
  have natFU : (tateNegIsoHomology (Rep.quotientToInvariants A U) i n hmn).inv
        ≫ (tateCohomologyFunctor i).map fU
      = groupHomology.map (MonoidHom.id (G ⧸ U)) fU n
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants B U) i n hmn).inv := by
    have h := (TateCohomology.isoGroupHomology (R := k) (G := G ⧸ U) i n hmn).inv.naturality fU
    simp only [groupHomology.functor_map] at h
    exact h.symm
  -- Package `deflationHomology` as a natural transformation and read off its
  -- naturality square, letting the `NatTrans` machinery handle all the object
  -- bookkeeping.  It is coinflation (`coinfNatTrans`) followed by the coefficient
  -- norm, whose coefficient naturality is `coeffNorm_naturality`.
  let coeffNormNat : Rep.quotientToCoinvariantsFunctor (k := k) U
      ⟶ Rep.quotientToInvariantsFunctor (k := k) U :=
    { app := fun X => coeffNorm X U
      naturality := fun _ _ φ => coeffNorm_naturality φ U }
  let dHNat : groupHomology.functor k G n
      ⟶ Rep.quotientToInvariantsFunctor (k := k) U ⋙ groupHomology.functor k (G ⧸ U) n :=
    groupHomology.coinfNatTrans (k := k) U n
      ≫ Functor.whiskerRight coeffNormNat (groupHomology.functor k (G ⧸ U) n)
  -- `dHNat.app X = deflationHomology X U n` definitionally, so its naturality is `hDH`.
  have hDHf : deflationHomology A U n
        ≫ (groupHomology.functor k (G ⧸ U) n).map
            ((Rep.quotientToInvariantsFunctor (k := k) U).map f)
      = (groupHomology.functor k G n).map f ≫ deflationHomology B U n :=
    (dHNat.naturality f).symm
  have hDH : deflationHomology A U n
        ≫ groupHomology.map (MonoidHom.id (G ⧸ U)) fU n
      = groupHomology.map (MonoidHom.id G) f n ≫ deflationHomology B U n := by
    have h := hDHf
    simp only [groupHomology.functor_map] at h
    exact h
  -- Assemble by rewriting the two `tateNegIsoHomology` squares and `hDH`.
  simp only [Category.assoc]
  -- Re-elaborate the goal (at default transparency) with `fU`-typed maps so that
  -- every object is syntactically `groupHomology (Rep.quotientToInvariants _ U) n`; this unblocks
  -- the rewrites below.
  change (tateNegIsoHomology A i n hmn).hom
        ≫ deflationHomology A U n
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants A U) i n hmn).inv
        ≫ (tateCohomologyFunctor i).map fU
      = (tateCohomologyFunctor i).map f
        ≫ (tateNegIsoHomology B i n hmn).hom
        ≫ deflationHomology B U n
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants B U) i n hmn).inv
  rw [natFU]
  rw [← Category.assoc (deflationHomology A U n), hDH]
  rw [← Category.assoc ((tateCohomologyFunctor i).map f), natf]
  simp only [Category.assoc]

/-- **Degrees `≤ -2` clause** of coefficient naturality of deflation: in degrees
`i = -(n+1) ≤ -2` deflation is homology duality followed by coinflation on
homology and the coefficient norm (`deflationTateNeg`/`deflationHomology`), each
of which is natural in the coefficients, so the square commutes. -/
-- blueprint.tex profinite-cohom:deflation (coefficient naturality, degrees ≤ -2 clause)
theorem deflation_naturality_neg (i : ℤ) (hi : i ≤ 0) (h2 : i ≤ -2) :
    DeflationNaturalitySquare f U i hi := by
  have h0 : ¬ i = 0 := by omega
  have h1 : ¬ i = -1 := by omega
  have : NeZero ((-i - 1).toNat) := ⟨by omega⟩
  unfold DeflationNaturalitySquare
  -- Reduce both deflations at `i ≤ -2` to `deflationTateNeg` (the def's branch),
  -- then invoke the generic coefficient naturality of `deflationTateNeg`.
  simp only [deflation, dite_eq_right h0, dite_eq_right h1]
  exact deflationTateNeg_naturality f U i _ _

/-- **Coefficient naturality of deflation** (`\label{profinite-cohom:deflation}`):
for `f : A ⟶ B` in `Rep k G`, deflation commutes with the induced map on
`U`-fixed points `f^U = (Rep.quotientToInvariantsFunctor (k := k) U).map f`. Assembled from
the three degree clauses by case split on `i ≤ 0`. -/
-- blueprint.tex profinite-cohom:deflation (coefficient naturality of deflation)
theorem deflation_naturality (i : ℤ) (hi : i ≤ 0) :
    deflation A U i hi
        ≫ (tateCohomologyFunctor i).map ((Rep.quotientToInvariantsFunctor (k := k) U).map f)
      = (tateCohomologyFunctor i).map f ≫ deflation B U i hi := by
  by_cases h0 : i = 0
  · exact deflation_naturality_zero f U i hi h0
  · by_cases h1 : i = -1
    · exact deflation_naturality_negOne f U i hi h1
    · exact deflation_naturality_neg f U i hi (by omega)

end DeflationNaturality

section BotLayerCollapse

open TateCohomology CategoryTheory

/-!
## Trivial (`⊥`) base layer of a deflation chain (support for `profinite-cohom-4-1-1-2`)

When `deflation_comp_deflation` is instantiated on a finite ambient group `Ḡ`
with the nested chain `⊥ ≤ X ≤ Y`, the first factor is a deflation whose *source*
layer is the trivial subgroup `⊥`. The lemma `deflation_bot_layer` collapses that
base layer: the deflation from the `⊥`-layer, transported by the third-iso
`deflationTransportIso A ⊥ X`, equals the plain deflation `deflation A X`, matched
through the source identification `Ĥⁱ(Ḡ/⊥, A^⊥) ≅ Ĥⁱ(Ḡ, A)` (`botLayerSourceIso`,
built from `tateCohomologyIsoOfCompatiblePair` on `Ḡ/⊥ ≃* Ḡ`
(`QuotientGroup.quotientBot`) and the coefficient iso `A^⊥ ≅ A`).
-/

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)

noncomputable instance : Fintype (G ⧸ (⊥ : Subgroup G)) := Fintype.ofFinite _

/-- The coefficient linear identification `A^⊥ ≃ₗ A`: invariants under the trivial
subgroup are everything. Given on underlying vectors of `A` by the identity. -/
-- blueprint.tex profinite-cohom:def-comp-def (⊥-layer coefficient identification)
noncomputable def botLayerSourceCoeffLinearEquiv :
    (Representation.invariants (A.ρ.comp (⊥ : Subgroup G).subtype)) ≃ₗ[k] A.V where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v, (Representation.mem_invariants _ _).2 fun s => by
    obtain ⟨g, hg⟩ := s
    rw [Subgroup.mem_bot] at hg
    subst hg
    simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coefficient identification as an iso of `G`-representations:
`res (quotientBot.symm) (A^⊥) ≅ A`, the identity on underlying vectors of `A`. -/
-- blueprint.tex profinite-cohom:def-comp-def (⊥-layer coefficient Rep iso)
noncomputable def botLayerSourceCoeffIso :
    Rep.res (QuotientGroup.quotientBot (G := G)).symm.toMonoidHom
        (Rep.quotientToInvariants A (⊥ : Subgroup G)) ≅ A :=
  Rep.mkIso <| Representation.Equiv.mk (botLayerSourceCoeffLinearEquiv A) <| by
    intro g
    ext x
    change (((Rep.quotientToInvariants A (⊥ : Subgroup G)).ρ
        ((QuotientGroup.quotientBot (G := G)).symm g)) x : A.V) = A.ρ g (x : A.V)
    rw [show (QuotientGroup.quotientBot (G := G)).symm g
        = (QuotientGroup.mk g : G ⧸ (⊥ : Subgroup G)) from rfl, fixedRep_rho_coe]

omit [Finite G] in
/-- Value of `botLayerSourceCoeffIso` on a vector: its underlying `A`-vector. -/
lemma botLayerSourceCoeffIso_hom_hom_apply_val
    (v : (Rep.quotientToInvariants A (⊥ : Subgroup G)).V) :
    (botLayerSourceCoeffIso A).hom.hom v = (v : A.V) :=
  rfl

/-- The **source identification** `Ĥⁱ(Ḡ/⊥, A^⊥) ≅ Ĥⁱ(Ḡ, A)` for the ⊥-layer,
built from `tateCohomologyIsoOfCompatiblePair` on the group iso
`QuotientGroup.quotientBot : Ḡ/⊥ ≃* Ḡ` and the coefficient iso
`botLayerSourceCoeffIso` (`A^⊥ ≅ A`). This is the `X = ⊥` (source-layer) analogue
of `tateCohomologyResTopIso`. -/
-- blueprint.tex profinite-cohom:def-comp-def (⊥-layer source identification)
noncomputable def botLayerSourceIso (i : ℤ) :
    (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A (⊥ : Subgroup G)) ≅
      (_root_.tateCohomologyFunctor i).obj A :=
  tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientBot (G := G)).symm
    (botLayerSourceCoeffIso A) i

-- Transparent wrapper: a relabel of `tateCohomologyIsoOfCompatiblePair` at named data.
attribute [implicit_reducible] botLayerSourceIso

variable (X : Subgroup G) [X.Normal]

omit [X.Normal] in
/-- Underlying-vector value of the ⊥-layer norm: the norm endomorphism of
`Rep.quotientToInvariants A ⊥` along `quotOfQuot ⊥ X = X/⊥ ≅ X`, applied to `v ∈ A^⊥` and coerced
back into `A`, is the plain norm `N_X` of `v` on `A`. This is the ⊥-specialisation
that identifies the two coefficient norms on the two sides of the collapse. -/
-- blueprint.tex profinite-cohom:def-comp-def (⊥-layer norm on underlying vectors)
private lemma normEndo_bot_layer_coe (v : (Rep.quotientToInvariants A (⊥ : Subgroup G)).V) :
    (((normEndo (Rep.quotientToInvariants A (⊥ : Subgroup G)) (quotOfQuot (⊥ : Subgroup G) X) v)
        : (Rep.quotientToInvariants A (⊥ : Subgroup G)).V) : A.V)
      = normEndo A X (v : A.V) := by
  classical
  have hinj : Function.Injective (QuotientGroup.mk' (⊥ : Subgroup G)) := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk']
  set e := X.equivMapOfInjective (QuotientGroup.mk' (⊥ : Subgroup G)) hinj with he
  rw [normEndo_apply, AddSubmonoidClass.coe_finsetSum, normEndo_apply]
  refine (Fintype.sum_bijective (⇑e) e.bijective
    (fun x : X => A.ρ (x : G) (v : A.V))
    (fun τ : (quotOfQuot (⊥ : Subgroup G) X) =>
      (((Rep.quotientToInvariants A (⊥ : Subgroup G)).ρ (τ : G ⧸ (⊥ : Subgroup G))) v : A.V))
    (fun x => ?_)).symm
  have hcoe : ((e x : quotOfQuot (⊥ : Subgroup G) X) : G ⧸ (⊥ : Subgroup G))
      = ((x : G) : G ⧸ (⊥ : Subgroup G)) := by
    rw [he, Subgroup.coe_equivMapOfInjective_apply]
    rfl
  rw [hcoe, fixedRep_rho_coe]

-- blueprint.tex profinite-cohom:def-comp-def (⊥-layer collapse, homology level)
/-- **Homology-level ⊥-layer deflation collapse** (support for
`profinite-cohom-4-1-1-2-1-3`): the `W = ⊥` specialisation of the
deflation-homology collapse. For `n ≥ 1`, the ⊥-layer deflation on homology,
transported by the *homology counterpart* of the third-isomorphism transport
iso `deflationTransportIso A ⊥ X bot_le` (the `groupHomology.map` appearing on
the RHS of `deflationTransportIso_hom_comp_tateNegIsoHomology`), agrees with the
plain deflation on homology `deflationHomology A X n`, matched through the
homology counterpart of the source identification `botLayerSourceIso A` (the
`groupHomology.map` produced by `tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology`
on the group iso `QuotientGroup.quotientBot` and the coefficient iso
`botLayerSourceCoeffIso A`).

Since `W = ⊥`, coinflation `Ḡ → Ḡ/⊥ ≅ Ḡ` is the identity up to
`QuotientGroup.quotientBot`, and the ⊥-layer coefficient norm `N_{⊥}` /
the `A^⊥ ≅ A` identification (`botLayerSourceCoeffIso`) make the ⊥-layer
`deflationHomology` agree with the plain `deflationHomology A X` after transport
through the third-isomorphism map. This is the homology-level content out of
which the degrees `≤ -2` clause `deflation_bot_layer_neg` is assembled (child
`profinite-cohom-4-1-1-2-1-3-2`) via the `tateNegIsoHomology` bridges. -/
-- blueprint.tex profinite-cohom:def-comp-def (⊥-layer collapse, homology level)
theorem deflationHomology_bot_layer_collapse (n : ℕ) [NeZero n] :
    deflationHomology (Rep.quotientToInvariants A (⊥ : Subgroup G)) (quotOfQuot
      (⊥ : Subgroup G) X) n
        ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient
          (⊥ : Subgroup G) X bot_le).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient
              (⊥ : Subgroup G) X bot_le).symm
                ((Rep.quotientToInvariants A (⊥ : Subgroup G)).quotientToInvariants
                  (quotOfQuot (⊥ : Subgroup G) X))
              ≫ (Rep.resFunctor
                    (QuotientGroup.quotientQuotientEquivQuotient
                      (⊥ : Subgroup G) X bot_le).symm.symm.toMonoidHom).map
                  (infTransCoeffIso A (⊥ : Subgroup G) X bot_le).hom) n
      = groupHomology.map (QuotientGroup.quotientBot (G := G)).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientBot (G := G)).symm
                (Rep.quotientToInvariants A (⊥ : Subgroup G))
              ≫ (Rep.resFunctor
                    (QuotientGroup.quotientBot (G := G)).symm.symm.toMonoidHom).map
                  (botLayerSourceCoeffIso A).hom) n
        ≫ deflationHomology A X n := by
  rw [deflationHomology_as_map, deflationHomology_as_map,
    ← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ n
  · -- Group-hom compatibility `e ∘ mk'(X/⊥) = mk' X ∘ quotientBot`.
    refine MonoidHom.ext fun x => ?_
    induction x using QuotientGroup.induction_on with
    | _ g =>
      have hkey := DFunLike.congr_fun
        (infTransEquiv_comp_mk'_mk' (⊥ : Subgroup G) X bot_le) g
      simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        MonoidHom.id_apply] at hkey ⊢
      exact hkey
  · -- Coefficient morphisms agree on underlying vectors: both are `N_X`.
    -- Both folded coefficient morphisms are, on underlying vectors, the plain
    -- norm `N_X`: the transport/source iso pieces (`resSymmResHom`,
    -- `infTransCoeffIso`, `botLayerSourceCoeffIso`) act by the identity on
    -- underlying vectors, and the two coefficient norms agree by
    -- `normEndo_bot_layer_coe`. All the identity pieces hold definitionally, so
    -- the goal reduces (after `Subtype.ext`) exactly to that lemma.
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact normEndo_bot_layer_coe A X v

/-- Shared LHS = RHS equation of the ⊥-layer collapse, degree-generic:
the deflation from the `⊥`-layer transported by the third-iso equals the plain
deflation, matched through `botLayerSourceIso`. -/
-- blueprint.tex profinite-cohom:def-comp-def (⊥-layer collapse, degree-generic)
def BotLayerDeflation (i : ℤ) (hi : i ≤ 0) : Prop :=
    deflation (Rep.quotientToInvariants A (⊥ : Subgroup G)) (quotOfQuot (⊥ : Subgroup G) X) i hi
        ≫ (deflationTransportIso A (⊥ : Subgroup G) X bot_le i).hom
      = (botLayerSourceIso A i).hom ≫ deflation A X i hi

-- Transparent wrapper: a `Prop` abbreviation of one commuting square.
attribute [implicit_reducible] BotLayerDeflation

/-- **Degree `0` clause** of the ⊥-layer collapse. -/
-- blueprint.tex profinite-cohom:def-comp-def (⊥-layer collapse, degree 0 clause)
theorem deflation_bot_layer_zero (i : ℤ) (hi : i ≤ 0) (h0 : i = 0) :
    BotLayerDeflation A X i hi := by
  subst h0
  unfold BotLayerDeflation
  -- Abbreviations for the compatible pairs.
  set e := (QuotientGroup.quotientQuotientEquivQuotient (⊥ : Subgroup G) X bot_le).symm with he
  set φ := infTransCoeffIso A (⊥ : Subgroup G) X bot_le with hφ
  set e' := (QuotientGroup.quotientBot (G := G)).symm with he'
  set φ' := botLayerSourceCoeffIso A with hφ'
  -- Conjugate the two transport isos into `Submodule.mapQ` form.
  have htr : (deflationTransportIso A (⊥ : Subgroup G) X bot_le 0).hom
      = (tateCohomologyZeroIso
            ((Rep.quotientToInvariants A (⊥ : Subgroup G)).quotientToInvariants
              (quotOfQuot (⊥ : Subgroup G) X))).hom
          ≫ ModuleCat.ofHom (Submodule.mapQ
              (normSubmodule ((Rep.quotientToInvariants A (⊥ : Subgroup G)).quotientToInvariants
                (quotOfQuot (⊥ : Subgroup G) X)))
              (normSubmodule (Rep.quotientToInvariants A X)) (compatibleInvariantsMap e φ)
              (compatibleInvariantsMap_norm_le e φ))
          ≫ (tateCohomologyZeroIso (Rep.quotientToInvariants A X)).inv := by
    have h := tateCohomologyIsoOfCompatiblePair_zero_conj e φ
    rw [Iso.inv_comp_eq] at h
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).2 h
  have hsrc : (botLayerSourceIso A 0).hom
      = (tateCohomologyZeroIso (Rep.quotientToInvariants A (⊥ : Subgroup G))).hom
          ≫ ModuleCat.ofHom (Submodule.mapQ
              (normSubmodule (Rep.quotientToInvariants A (⊥ : Subgroup G))) (normSubmodule A)
              (compatibleInvariantsMap e' φ') (compatibleInvariantsMap_norm_le e' φ'))
          ≫ (tateCohomologyZeroIso A).inv := by
    have h := tateCohomologyIsoOfCompatiblePair_zero_conj e' φ'
    rw [Iso.inv_comp_eq] at h
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).2 h
  rw [deflation_apply_zero, deflation_apply_zero, deflationTateZero_eq, deflationTateZero_eq, htr,
    hsrc]
  -- Cancel the presentation isos; the equation collapses to a `mapQ` identity.
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- Cancel the leading presentation iso.
  congr 1
  -- Cancel the trailing presentation iso.
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  -- Reduce to equality of the two `Submodule.mapQ` composites.
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    Submodule.mapQ_apply]
  -- The underlying linear maps agree: both are the identity on underlying `A.V` vectors.
  refine congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext ?_))
  rw [compatibleInvariantsMap_coe, hφ, infTransCoeffIso_hom_hom_apply_coe]
  simp only [invariantsInclToFixed, LinearMap.coe_mk, AddHom.coe_mk]
  rw [compatibleInvariantsMap_coe, hφ', botLayerSourceCoeffIso_hom_hom_apply_val]

/-- **Degree `-1` clause** of the ⊥-layer collapse. -/
-- blueprint.tex profinite-cohom:def-comp-def (⊥-layer collapse, degree -1 clause)
theorem deflation_bot_layer_negOne (i : ℤ) (hi : i ≤ 0) (h1 : i = -1) :
    BotLayerDeflation A X i hi := by
  subst h1
  unfold BotLayerDeflation
  -- Compatible pairs for the two transport isos.
  set e := (QuotientGroup.quotientQuotientEquivQuotient (⊥ : Subgroup G) X bot_le).symm with he
  set φ := infTransCoeffIso A (⊥ : Subgroup G) X bot_le with hφ
  set e' := (QuotientGroup.quotientBot (G := G)).symm with he'
  set φ' := botLayerSourceCoeffIso A with hφ'
  -- Pin canonical `Fintype` instances so the presentation isos coming from
  -- `deflationTateNegOne` and from the compatible-pair conjugation agree.
  let : Fintype (G ⧸ (⊥ : Subgroup G)) := Fintype.ofFinite _
  let : Fintype (G ⧸ X) := Fintype.ofFinite _
  let : Fintype ((G ⧸ (⊥ : Subgroup G)) ⧸ quotOfQuot (⊥ : Subgroup G) X) :=
    Fintype.ofFinite _
  -- The two deflations at degree `-1` are `deflationTateNegOne`.
  rw [deflation_apply_negOne, deflation_apply_negOne]
  -- Presentation-iso conjugation of the transport iso
  -- (specialization of `tateCohomologyIsoOfCompatiblePair_negOne_conj`).
  have htr : (deflationTransportIso A (⊥ : Subgroup G) X bot_le (-1)).hom
      = (modifiedHomologyZeroIsoTateNegOne
            (Rep.quotientToInvariants (Rep.quotientToInvariants A (⊥ : Subgroup G)) (quotOfQuot
              (⊥ : Subgroup G) X))).inv
          ≫ ModuleCat.ofHom (Submodule.mapQ _ _
              (compatibleNormKerMap e φ) (compatibleNormKerMap_augmentation_le e φ))
          ≫ (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A X)).hom := by
    have hde : (deflationTransportIso A (⊥ : Subgroup G) X bot_le (-1)).hom
        = (tateCohomologyIsoOfCompatiblePair e φ (-1)).hom := rfl
    have hconj := tateCohomologyIsoOfCompatiblePair_negOne_conj e φ
    have h2 := (Iso.comp_inv_eq _).1 ((Iso.eq_inv_comp _).2 hconj)
    rw [Category.assoc] at h2
    rw [hde]; exact h2
  -- Presentation-iso conjugation of the source iso.
  have hsrc : (botLayerSourceIso A (-1)).hom
      = (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A (⊥ : Subgroup G))).inv
          ≫ ModuleCat.ofHom (Submodule.mapQ _ _
              (compatibleNormKerMap e' φ') (compatibleNormKerMap_augmentation_le e' φ'))
          ≫ (modifiedHomologyZeroIsoTateNegOne A).hom := by
    have hde : (botLayerSourceIso A (-1)).hom
        = (tateCohomologyIsoOfCompatiblePair e' φ' (-1)).hom := rfl
    have hconj := tateCohomologyIsoOfCompatiblePair_negOne_conj e' φ'
    have h2 := (Iso.comp_inv_eq _).1 ((Iso.eq_inv_comp _).2 hconj)
    rw [Category.assoc] at h2
    rw [hde]; exact h2
  -- The key coefficient-level identity `N_{X/⊥} = N_X`, packaged as equality of
  -- the two induced norm-kernel maps on `A^⊥`.
  have hkey : ∀ x : normKer (Rep.quotientToInvariants A (⊥ : Subgroup G)),
      compatibleNormKerMap e φ
          (coeffNormNormKer (Rep.quotientToInvariants A (⊥ : Subgroup G)) (quotOfQuot
            (⊥ : Subgroup G) X) x)
        = coeffNormNormKer A X (compatibleNormKerMap e' φ' x) := by
    intro x
    refine Subtype.ext (Subtype.ext ?_)
    let : Fintype ((⊥ : Subgroup G)) := Fintype.ofFinite _
    let : Fintype (X ⧸ (⊥ : Subgroup G).subgroupOf X) := Fintype.ofFinite _
    -- Both coefficient isos are the identity on underlying `A`-vectors, so the
    -- residual identity is `N_{X/⊥} = N_X`.
    rw [compatibleNormKerMap_coe, hφ, infTransCoeffIso_hom_hom_apply_coe,
      coeffNormNormKer_apply_val, coeffNormNormKer_apply_val, compatibleNormKerMap_coe, hφ',
      botLayerSourceCoeffIso_hom_hom_apply_val]
    rw [normToInvariants_coe, normToInvariants_coe,
      normEndo_layer_coe (Y := X),
      normEndo_of_le A (⊥ : Subgroup G) X bot_le]
    simp only [normEndo_bot]
  -- The two `Submodule.mapQ` composites agree (no presentation isos involved).
  have hPQ :
      ModuleCat.ofHom (Submodule.mapQ _ _
          (coeffNormNormKer (Rep.quotientToInvariants A (⊥ : Subgroup G)) (quotOfQuot
            (⊥ : Subgroup G) X))
          (coeffNormNormKer_augmentation_le _ _))
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _ (compatibleNormKerMap e φ)
          (compatibleNormKerMap_augmentation_le e φ))
      = ModuleCat.ofHom (Submodule.mapQ _ _ (compatibleNormKerMap e' φ')
          (compatibleNormKerMap_augmentation_le e' φ'))
        ≫ ModuleCat.ofHom (Submodule.mapQ _ _ (coeffNormNormKer A X)
          (coeffNormNormKer_augmentation_le _ _)) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      Submodule.mapQ_apply]
    rw [hkey]
  -- Precompose with `M(A^⊥).hom` (epi) so the leading `M(A^⊥).inv` telescopes and
  -- the domain becomes the modified-homology quotient.
  refine (cancel_epi (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A
    (⊥ : Subgroup G))).hom).mp ?_
  rw [htr, hsrc, deflationTateNegOne, deflationTateNegOne]
  -- Cancel all interior presentation isos.
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc]
  -- Reduce to the `Submodule.mapQ` composite identity `hPQ`, reassociated past
  -- the trailing presentation iso.
  exact (Category.assoc _ _ _).symm.trans
    ((hPQ =≫ (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A X)).hom).trans
      (Category.assoc _ _ _))

/-- **Degrees `≤ -2` clause** of the ⊥-layer collapse. -/
-- blueprint.tex profinite-cohom:def-comp-def (⊥-layer collapse, degrees ≤ -2 clause)
theorem deflation_bot_layer_neg (i : ℤ) (hi : i ≤ 0) (h2 : i ≤ -2) :
    BotLayerDeflation A X i hi := by
  -- Degree data: `i = -(n+1)` with `n ≥ 1`.
  set n := (-i - 1).toNat with hn
  have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
  have hmn : i = -((n : ℤ) + 1) := by rw [hn]; push_cast [hcast]; omega
  have : NeZero n := ⟨by rw [hn]; omega⟩
  unfold BotLayerDeflation
  -- Reduce both `deflation`s at `i ≤ -2` to `deflationTateNeg` and unfold to the
  -- `tateNegIsoHomology`-conjugated `deflationHomology`.
  rw [deflation_apply_neg (Rep.quotientToInvariants A (⊥ : Subgroup G)) (quotOfQuot
    (⊥ : Subgroup G) X) i hi n hmn,
      deflation_apply_neg A X i hi n hmn,
      deflationTateNeg_eq, deflationTateNeg_eq]
  -- Inverse-conjugated form of the transport bridge
  -- (`deflationTransportIso_hom_comp_tateNegIsoHomology`).
  have e := deflationTransportIso_hom_comp_tateNegIsoHomology A (⊥ : Subgroup G) X bot_le i n hmn
  have bridge1 : (tateNegIsoHomology
        ((Rep.quotientToInvariants A (⊥ : Subgroup G)).quotientToInvariants (quotOfQuot
          (⊥ : Subgroup G) X))
        i n hmn).inv ≫ (deflationTransportIso A (⊥ : Subgroup G) X bot_le i).hom
      = groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient
        (⊥ : Subgroup G) X bot_le).symm.symm.toMonoidHom
          (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient
            (⊥ : Subgroup G) X bot_le).symm
              ((Rep.quotientToInvariants A (⊥ : Subgroup G)).quotientToInvariants (quotOfQuot
                (⊥ : Subgroup G) X))
            ≫ (Rep.resFunctor
                  (QuotientGroup.quotientQuotientEquivQuotient
                    (⊥ : Subgroup G) X bot_le).symm.symm.toMonoidHom).map
                (infTransCoeffIso A (⊥ : Subgroup G) X bot_le).hom) n
        ≫ (tateNegIsoHomology (Rep.quotientToInvariants A X) i n hmn).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  -- Source bridge for `botLayerSourceIso`
  -- (`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology`).
  have bridge2 : (botLayerSourceIso A i).hom ≫ (tateNegIsoHomology A i n hmn).hom
      = (tateNegIsoHomology (Rep.quotientToInvariants A (⊥ : Subgroup G)) i n hmn).hom
        ≫ groupHomology.map (QuotientGroup.quotientBot (G := G)).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientBot (G := G)).symm (Rep.quotientToInvariants A
              (⊥ : Subgroup G))
              ≫ (Rep.resFunctor (QuotientGroup.quotientBot (G := G)).symm.symm.toMonoidHom).map
                  (botLayerSourceCoeffIso A).hom) n :=
    tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology
      (QuotientGroup.quotientBot (G := G)).symm (botLayerSourceCoeffIso A) i n hmn
  -- Right-associate, then chain the two bridges through the homology-level collapse.
  simp only [Category.assoc]
  rw [bridge1, reassoc_of% deflationHomology_bot_layer_collapse A X n,
    reassoc_of% bridge2]

/-- **Trivial (`⊥`) base-layer collapse of a deflation chain**
(`\label{profinite-cohom:def-comp-def}`, support for `profinite-cohom-4-1-1-2`):
for a finite ambient group `Ḡ`, `A : Rep k Ḡ`, a normal subgroup `X ⊴ Ḡ`, and
`i ≤ 0`, the deflation from the trivial layer `⊥`, followed by the
third-isomorphism transport `deflationTransportIso A ⊥ X bot_le i`, equals the
plain deflation `deflation A X i hi`, once the two sides are matched through the
source identification `botLayerSourceIso : Ĥⁱ(Ḡ/⊥, A^⊥) ≅ Ĥⁱ(Ḡ, A)`. Assembled
from the three degree clauses by case split on `i ≤ 0`. -/
-- blueprint.tex profinite-cohom:def-comp-def (⊥-layer base collapse)
theorem deflation_bot_layer (i : ℤ) (hi : i ≤ 0) :
    deflation (Rep.quotientToInvariants A (⊥ : Subgroup G)) (quotOfQuot (⊥ : Subgroup G) X) i hi
        ≫ (deflationTransportIso A (⊥ : Subgroup G) X bot_le i).hom
      = (botLayerSourceIso A i).hom ≫ deflation A X i hi := by
  by_cases h0 : i = 0
  · exact deflation_bot_layer_zero A X i hi h0
  · by_cases h1 : i = -1
    · exact deflation_bot_layer_negOne A X i hi h1
    · exact deflation_bot_layer_neg A X i hi (by omega)

end BotLayerCollapse

section DeflationHomologyComp

open TateCohomology CategoryTheory

/-!
## Two-step composition of deflation on homology (assembly for
`profinite-cohom:def-comp-def`, homology core of the degrees `≤ -2` clause)

For a nested normal chain `W ≤ V` in the finite group `G` and coefficients
`A : Rep k G`, the one-step homology deflation `deflationHomology A V` factors as
the two successive layer deflations

  `deflationHomology A W : Hₙ(G, A) → Hₙ(G/W, A^W)` followed by
  `deflationHomology (A^W) (V/W) : Hₙ(G/W, A^W) → Hₙ((G/W)/(V/W), (A^W)^{V/W})`,

transported to `Hₙ(G/V, A^V)` through the third-isomorphism change-of-group
identification `groupHomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient W V
h).symm
(infTransCoeffIso A W V h)` (the group iso `(G/W)/(V/W) ≃* G/V` of Noether's
third theorem together with the invariants coefficient identification
`(A^W)^{V/W} ≅ A^V`).

This is `deflationHomology_comp` requested by `profinite-cohom-3-4-3-3-1`, the
homology-level (pre-`tateNegIsoHomology`) transitivity of `deflationHomology`.
The three-subgroup form `def_{V,U} ∘ def_{W,V} = def_{W,U}` over `G/W` (task
title wording `W ≤ V ≤ U`) is this two-layer statement instantiated at the
quotient group `G/W`, coefficients `A^W`, subgroups `V/W ≤ U/W`.
-/

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (W V : Subgroup G) [W.Normal] [V.Normal] (h : W ≤ V) (n : ℕ)

-- The layer quotients are finite because `G` is; needed for the deflation /
-- coinflation / coefficient-norm constructions below.
noncomputable instance : Fintype W := Fintype.ofFinite _
noncomputable instance : Fintype V := Fintype.ofFinite _
noncomputable instance : Fintype (quotOfQuot W V) := Fintype.ofFinite _
noncomputable instance : Fintype (G ⧸ W) := Fintype.ofFinite _
noncomputable instance : Fintype (G ⧸ V) := Fintype.ofFinite _

include h in
/-- **Two-step composition of deflation on homology across a nested normal chain
`W ≤ V`** (`\label{profinite-cohom:def-comp-def}`, homology-level core of the
degrees `≤ -2` clause; assembly for `profinite-cohom-3-4-3-3-1`).

The two successive layer deflations `deflationHomology A W` and
`deflationHomology (A^W) (V/W)`, transported by the third-isomorphism
change-of-group iso `groupHomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient W
V h).symm
(infTransCoeffIso A W V h)` (whose `.inv` collapses `(G/W)/(V/W)` to `G/V` and
`(A^W)^{V/W}` to `A^V`), equal the single deflation `deflationHomology A V`.

Proof: rewrite the trailing transport `.inv` to the RHS via `Iso.comp_inv_eq`,
fold every `deflationHomology` to a single `groupHomology.map`
(`deflationHomology_as_map`), fuse the two factors on each side with
`groupHomology.map_comp`, then match the two composite group homs (Noether's
third-isomorphism collapse, `infTransEquiv_comp_mk'_mk'`) and the two composite
coefficient linear maps.  The coefficient side is the layer norm
multiplicativity `N_{V/W} ∘ N_W = N_V` on underlying vectors
(`normEndo_layer_coe` + `normEndo_of_le`), matched to `deflationHomology A V`
through the identity-on-vectors coefficient iso `infTransCoeffIso`. -/
-- blueprint.tex profinite-cohom:def-comp-def (transitivity of deflation, homology core)
-- blueprint.tex foundations:inf (Def. 1.15) — third-isomorphism identifications
theorem deflationHomology_comp :
    deflationHomology A W n
        ≫ deflationHomology (Rep.quotientToInvariants A W) (quotOfQuot W V) n
        ≫ (groupHomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient W V h).symm
            (infTransCoeffIso A W V h) n).inv
      = deflationHomology A V n := by
  classical
  have : (W.subgroupOf V).Normal := Subgroup.normal_subgroupOf
  let : Fintype (V ⧸ W.subgroupOf V) := Fintype.ofFinite _
  rw [← Category.assoc, Iso.comp_inv_eq, groupHomologyIsoOfCompatiblePair_hom,
    deflationHomology_as_map, deflationHomology_as_map, deflationHomology_as_map,
    ← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ n
  · -- Group-hom compatibility: `mk'(V/W) ∘ mk'W = e.symm ∘ mk'V`.
    ext x
    have hkey := DFunLike.congr_fun (infTransEquiv_comp_mk'_mk' W V h) x
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom] at hkey ⊢
    rw [← hkey, MulEquiv.symm_apply_apply]
  · -- Coefficient compatibility: `N_{V/W}(N_W x) = N_V x` on underlying vectors.
    refine LinearMap.ext fun x => ?_
    refine Subtype.ext (Subtype.ext ?_)
    change (((normToInvariants (Rep.quotientToInvariants A W) (quotOfQuot W V)
            (normToInvariants A W x)) : (Rep.quotientToInvariants A W).V) : A.V)
        = (((infTransCoeffLinearEquiv A W V h).symm
            (normToInvariants A V x) : (Rep.quotientToInvariants A W).V) : A.V)
    rw [normToInvariants_coe, normEndo_layer_coe, normToInvariants_coe]
    rw [show (((infTransCoeffLinearEquiv A W V h).symm
          (normToInvariants A V x) : (Rep.quotientToInvariants A W).V) : A.V)
        = ((normToInvariants A V x : (Rep.quotientToInvariants A V).V) : A.V) from rfl,
      normToInvariants_coe, normEndo_of_le A W V h x]

end DeflationHomologyComp

section ThirdIsoDeflationNaturality

open TateCohomology CategoryTheory

/-!
## Third-isomorphism naturality of deflation (support for `profinite-cohom:def-comp-def`)

Bridge lemma feeding `tateProfiniteTransition_comp` (`profinite-cohom-4-1-1-2`).
For a nested normal chain `V ◁ U ◁ W ◁ G` (finite `G`), the second-layer
deflation over the iterated quotient `(G/V)/(U/V)`, transported by the
third-isomorphism isomorphisms on source and target, agrees with the one-layer
deflation over `G/U`. Concretely this says that `deflation` commutes with the
change-of-group transport `deflationTransportIso`
(`tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient …).symm
(infTransCoeffIso …)`)
induced by Noether's third isomorphism.
-/

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
  (V U W : Subgroup G) [V.Normal] [U.Normal] [W.Normal]
  (hVU : V ≤ U) (hUW : U ≤ W)

-- All the layer quotients are finite because `G` is; declared so that the
-- `deflation` and `deflationTransportIso` invocations below resolve their
-- `Fintype` hypotheses to the same instances.
noncomputable instance : Fintype (G ⧸ V) := Fintype.ofFinite _
noncomputable instance : Fintype (G ⧸ U) := Fintype.ofFinite _
noncomputable instance : Fintype (G ⧸ W) := Fintype.ofFinite _
noncomputable instance : Fintype (quotOfQuot V U) := Fintype.ofFinite _
noncomputable instance : Fintype (quotOfQuot V W) := Fintype.ofFinite _
noncomputable instance : Fintype (quotOfQuot U W) := Fintype.ofFinite _
noncomputable instance :
    Fintype (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) := Fintype.ofFinite _
noncomputable instance : Fintype ((G ⧸ V) ⧸ quotOfQuot V U) := Fintype.ofFinite _
noncomputable instance : Fintype ((G ⧸ V) ⧸ quotOfQuot V W) := Fintype.ofFinite _
noncomputable instance : Fintype ((G ⧸ U) ⧸ quotOfQuot U W) := Fintype.ofFinite _
noncomputable instance :
    Fintype (((G ⧸ V) ⧸ quotOfQuot V U) ⧸
      quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
omit [Finite G] in
/-- **Coinflation-layer third-isomorphism naturality** (building block for
`deflationHomology_thirdIso_naturality`, `profinite-cohom-4-1-1-2-2-1-3-1-1`).

This is the coinflation-only analogue of `deflationHomology_thirdIso_naturality`:
both routes act on the `groupHomology (… coinvariants …)` objects.  Each
`deflationHomology` factor is replaced by its `coinflationHomology` factor
(`= groupHomology.map (QuotientGroup.mk' …) (Rep.toCoinvariantsMkQ …)`) and each
invariants transport is replaced by the coinvariants transport
`groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient …).toMonoidHom (infCoinvCoeffIso
…).inv` — the
coinvariants-side third-isomorphism transport built from `infCoinvCoeffIso`
(`res e.toMonoidHom (A_V) ≅ (A_W)_{V/W}`, so its `.inv` gives the needed
`(A_W)_{V/W} ⟶ res e (A_V)`; note this uses `e = QuotientGroup.quotientQuotientEquivQuotient …`
directly, the
coinvariants orientation, rather than the `e.symm.symm`/`resSymmResHom` shape of
the invariants side).

The two routes `Hₙ((G/V)/(U/V), (A_V)_{U/V}) ⟶ Hₙ(G/W, A_W)` agree:

* **source route** — the third-iso transport collapsing the `U/V` layer, then
  the one-layer coinflation `coinflationHomology (A_U) (W/U)`, then the transport
  collapsing `W/U`;
* **target route** — the second-layer coinflation
  `coinflationHomology ((A_V)_{U/V}) ((W/V)/(U/V))`, then the transport collapsing
  `(U/V)` inside `G/V`, then the transport collapsing `W/V`.

Since every factor is a `groupHomology.map`, the proof folds each route to a
single `groupHomology.map` via `groupHomology.map_comp` and then matches the two
composite group homs (Noether's third-isomorphism collapse to `G/W`) and the two
composite coefficient linear maps (both the coinvariant projection `x ↦ [x]_W`). -/
-- blueprint.tex profinite-cohom:def-comp-def (third-iso naturality, coinflation layer)
-- blueprint.tex foundations:inf (Def. 1.15) — third-isomorphism identifications (coinvariants)
theorem coinflationHomology_thirdIso_naturality (n : ℕ) :
    groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).toMonoidHom
          (infCoinvCoeffIso A V U hVU).inv n
        ≫ coinflationHomology (A.quotientToCoinvariants U) (quotOfQuot U W) n
        ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient U W hUW).toMonoidHom
            (infCoinvCoeffIso A U W hUW).inv n
      = coinflationHomology
            ((A.quotientToCoinvariants V).quotientToCoinvariants (quotOfQuot V U))
            (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) n
        ≫ groupHomology.map
            (QuotientGroup.quotientQuotientEquivQuotient (quotOfQuot V U) (quotOfQuot V W)
                (Subgroup.map_mono hUW)).toMonoidHom
            (infCoinvCoeffIso (A.quotientToCoinvariants V) (quotOfQuot V U)
              (quotOfQuot V W) (Subgroup.map_mono hUW)).inv n
        ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V W
          (hVU.trans hUW)).toMonoidHom
            (infCoinvCoeffIso A V W (hVU.trans hUW)).inv n := by
  simp only [coinflationHomology_eq, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ n
  · -- Group-hom compatibility: both composites collapse `(G/V)/(U/V)` to `G/W`.
    ext g
    simp [MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.quotientQuotientEquivQuotient,
      QuotientGroup.quotientQuotientEquivQuotient,
      QuotientGroup.quotientQuotientEquivQuotientAux_mk]
  · -- Coefficient compatibility: both composites are the coinvariant projection
    -- to `A_W` on underlying vectors.
    refine LinearMap.ext fun z => ?_
    simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply]
    rw [Rep.resMap_hom_toLinearMap, Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
      Rep.resMap_hom_toLinearMap, infCoinvCoeffIso_inv_hom_apply, infCoinvCoeffIso_inv_hom_apply,
      Rep.resMap_hom_toLinearMap, Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
      Rep.resMap_hom_toLinearMap, infCoinvCoeffIso_inv_hom_apply, infCoinvCoeffIso_inv_hom_apply]
    induction z using Coinvariants.induction_on with
    | h x =>
      induction x using Coinvariants.induction_on with
      | h a =>
        rw [infCoinvInverse_mk_mk, toCoinvariantsMkQ_hom_apply, toCoinvariantsMkQ_hom_apply,
          infCoinvInverse_mk_mk, infCoinvInverse_mk_mk, infCoinvInverse_mk_mk]

/-- **Coefficient-norm third-isomorphism transport multiplicativity**
(building block for `deflationHomology_thirdIso_naturality`,
`profinite-cohom-4-1-1-2-2-1-3-1-1`).

This is the coefficient-level content of the `(groupHomology.functor …).map
(coeffNorm …)` factors of `deflationHomology_thirdIso_naturality`.  After folding
the two routes of that homology square into single `groupHomology.map`s (via
`deflationHomology_as_map` and `groupHomology.map_comp`) and applying
`groupHomology.map_congr`, the group-homomorphism side is Noether's third
isomorphism collapse and the coefficient side is exactly the equality below: the
single layer coefficient norm `N_{W/U}` computed over `G` (on the third-iso image
`(A^V)^{U/V} ≅ A^U` of `z`) agrees, on underlying vectors, with the single layer
coefficient norm `N_{(W/V)/(U/V)}` computed over `G ⧸ V` (on `z` directly).

Both are the same layer norm `N_{W/U}` expressed relative to different base
groups; the equality is the invariance of the layer norm under the
third-isomorphism identifications `infTransCoeffLinearEquiv` /
`QuotientGroup.quotientQuotientEquivQuotient`
(the source-side transports `resSymmResHom`/`infTransCoeffIso` acting by the
identity on underlying vectors, and `toCoinvariantsMkQ ≫ coeffNorm` acting as
`normEndo`).  On underlying vectors both sides expand, via `normEndo_layer_coe`,
to sums over coset systems of `W ⧸ U` that biject under Noether's third
isomorphism, with each summand depending only on the `U`-coset of its
representative because `z` is `U`-invariant. -/
-- blueprint.tex profinite-cohom:def-comp-def (coeffNorm transport multiplicativity)
-- blueprint.tex foundations:inf (Def. 1.15) — third-isomorphism coefficient identifications
theorem coeffNorm_thirdIso_naturality (hUW : U ≤ W)
    (z : ((Rep.quotientToInvariants A V).quotientToInvariants (quotOfQuot V U)).V) :
    (((normEndo (Rep.quotientToInvariants A U) (quotOfQuot U W)
          (infTransCoeffLinearEquiv A V U hVU z)) : (Rep.quotientToInvariants A U).V) : A.V)
      = (((((normEndo (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U))
          (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) z) :
            (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U)).V) :
          (Rep.quotientToInvariants A V).V)) : A.V) := by
  -- `normToInvariants_layer_shift` states exactly this equality, wrapped in the
  -- coefficient identifications `infTransCoeffLinearEquiv`, which are the identity
  -- on underlying vectors of `A` (`infTransCoeffLinearEquiv A H F h x = x.1.1`).
  -- Coercing that equation into `A.V` collapses every wrapper by `rfl`, and
  -- `normToInvariants_coe` turns each `normToInvariants` into the matching
  -- `normEndo`, so the residual is exactly this goal (up to `.symm`).
  exact (congrArg (fun t : (Rep.quotientToInvariants A W).V => (t : A.V))
    (normToInvariants_layer_shift A V U W hVU hUW z)).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Homology-level third-isomorphism naturality of `deflationHomology`**
(prerequisite for the degrees `i ≤ -2` clause `deflation_thirdIso_naturality_neg`,
`profinite-cohom-4-1-1-2-2-1-3`).

This is the equation that the shared equation `ThirdIsoNat A V U W hVU hUW i hi`
for `i = -(n+1) ≤ -2` descends to on `groupHomology` after applying
`tateNegIsoHomology` and the bridge
`deflationTransportIso_hom_comp_tateNegIsoHomology` to every factor.  Under that
descent each `deflation` factor becomes `deflationHomology` (`= coinflationHomology
≫ groupHomology.functor.map (coeffNorm …)`) and each `deflationTransportIso`
factor becomes the `groupHomology.map` transport along the third-isomorphism pair
`e = (QuotientGroup.quotientQuotientEquivQuotient …).symm`, `φ = infTransCoeffIso …`, i.e.
`groupHomology.map e.symm.toMonoidHom (resSymmResHom e B ≫ (resFunctor …).map φ.hom) n`
(the shape produced by `deflationTransportIso_hom_comp_tateNegIsoHomology`).

The two routes
`Hₙ((G/V)/(U/V), (A^V)^{U/V}) ⟶ Hₙ(G/W, A^W)` agree:

* **source route** — the third-iso transport collapsing the `U/V` layer, then the
  one-layer `deflationHomology (A^U) (W/U)`, then the transport collapsing `W/U`;
* **target route** — the second-layer `deflationHomology ((A^V)^{U/V}) ((W/V)/(U/V))`,
  then the transport collapsing `(U/V)` inside `G/V`, then the transport collapsing
  `W/V`.

The proof (deferred) is the homology-level naturality built from coinflation
naturality (`coinflationHomology`) under the third-isomorphism change of group,
the coefficient-norm compatibility (`coeffNorm`/`normEndo` multiplicativity of
`NormMultiplicativity`/`NormLayerMultiplicativity`), and `groupHomology.map`
functoriality/composition. -/
-- blueprint.tex profinite-cohom:def-comp-def (third-iso naturality, homology level)
-- blueprint.tex profinite-cohom:homology-duality (Θ^{-n-1} ≅ Hₙ)
theorem deflationHomology_thirdIso_naturality (n : ℕ) [NeZero n] :
    (groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.symm.toMonoidHom
          (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
              ((Rep.quotientToInvariants A V).quotientToInvariants (quotOfQuot V U))
            ≫ (Rep.resFunctor
              (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.symm.toMonoidHom).map
                (infTransCoeffIso A V U hVU).hom) n)
        ≫ deflationHomology (Rep.quotientToInvariants A U) (quotOfQuot U W) n
        ≫ (groupHomology.map
          (QuotientGroup.quotientQuotientEquivQuotient U W hUW).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient U W hUW).symm
                ((Rep.quotientToInvariants A U).quotientToInvariants (quotOfQuot U W))
              ≫ (Rep.resFunctor
                (QuotientGroup.quotientQuotientEquivQuotient U W hUW).symm.symm.toMonoidHom).map
                  (infTransCoeffIso A U W hUW).hom) n)
      = deflationHomology (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U))
            (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) n
        ≫ (groupHomology.map
            (QuotientGroup.quotientQuotientEquivQuotient (quotOfQuot V U) (quotOfQuot V W)
                (Subgroup.map_mono hUW)).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient (quotOfQuot V U)
              (quotOfQuot V W)
                  (Subgroup.map_mono hUW)).symm
                (((Rep.quotientToInvariants A V).quotientToInvariants
                  (quotOfQuot V U)).quotientToInvariants
                  (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)))
              ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient (quotOfQuot V U)
                (quotOfQuot V W)
                    (Subgroup.map_mono hUW)).symm.symm.toMonoidHom).map
                  (infTransCoeffIso (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
                    (Subgroup.map_mono hUW)).hom) n)
        ≫ (groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V W
          (hVU.trans hUW)).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V W (hVU.trans hUW)).symm
                ((Rep.quotientToInvariants A V).quotientToInvariants (quotOfQuot V W))
              ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient V W
                (hVU.trans hUW)).symm.symm.toMonoidHom).map
                  (infTransCoeffIso A V W (hVU.trans hUW)).hom) n) := by
  rw [deflationHomology_as_map, deflationHomology_as_map,
    ← groupHomology.map_comp, ← groupHomology.map_comp,
    ← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ n
  · ext g
    simp [MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.quotientQuotientEquivQuotient,
      QuotientGroup.quotientQuotientEquivQuotient,
      QuotientGroup.quotientQuotientEquivQuotientAux_mk]
  · -- Coefficient compatibility: both folded coefficient morphisms reduce, on
    -- underlying vectors, to the single layer norm `N_{W/U}` (the source-side
    -- transports `resSymmResHom`/`infTransCoeffIso` are the identity on
    -- underlying vectors, and `toCoinvariantsMkQ ≫ coeffNorm` is `normEndo`).
    -- The residual is the `coeffNorm` transport-multiplicativity square.
    refine LinearMap.ext fun z => ?_
    exact Subtype.ext (coeffNorm_thirdIso_naturality A V U W hVU hUW z)

/-- **Third-isomorphism naturality of deflation** (support for
`\label{profinite-cohom:def-comp-def}`, the `map_comp` case over a profinite
group, `profinite-cohom-4-1-1-2`).

For a nested normal chain `V ◁ U ◁ W ◁ G` (finite `G`), the two routes
`Ĥⁱ((G/V)/(U/V), (A^V)^{U/V}) ⟶ Ĥⁱ(G/W, A^W)` agree:

* **source route** — first collapse the `U/V` layer via the third-isomorphism
  transport `deflationTransportIso A V U` to land in `Ĥⁱ(G/U, A^U)`, then the
  one-layer deflation `deflation (A^U) (W/U)` over `G/U`, then the transport
  `deflationTransportIso A U W` down to `Ĥⁱ(G/W, A^W)`;
* **target route** — first the second-layer deflation
  `deflation ((A^V)^{U/V}) ((W/V)/(U/V))` over the iterated quotient
  `(G/V)/(U/V)`, then the transport `deflationTransportIso (A^V) (U/V) (W/V)`
  collapsing the `U/V` layer, then the transport `deflationTransportIso A V W`
  collapsing `W/V`.

This is the third-isomorphism naturality that `deflation` obeys with respect to
the change-of-group transport `deflationTransportIso`
(`tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient …).symm
(infTransCoeffIso …)`),
via the identifications `(G/V)/(U/V) ≅ G/U`, `(G/V)/(W/V) ≅ G/W` and the
coefficient identifications `(A^V)^{U/V} = A^U`, `(A^V)^{W/V} = A^W`. -/
-- blueprint.tex profinite-cohom:def-comp-def (third-isomorphism naturality of deflation)
-- blueprint.tex foundations:inf (Def. 1.15) — third-isomorphism identifications
--
-- The shared LHS = RHS equation (`ThirdIsoNat`) is abbreviated below so the main
-- theorem `deflation_thirdIso_naturality` can be assembled by case split on
-- `i ≤ 0` from the three degree clauses.
def ThirdIsoNat (i : ℤ) (hi : i ≤ 0) : Prop :=
    (deflationTransportIso A V U hVU i).hom
        ≫ deflation (Rep.quotientToInvariants A U) (quotOfQuot U W) i hi
        ≫ (deflationTransportIso A U W hUW i).hom
      = deflation (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U))
            (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) i hi
        ≫ (deflationTransportIso (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
            (Subgroup.map_mono hUW) i).hom
        ≫ (deflationTransportIso A V W (hVU.trans hUW) i).hom

-- Transparent wrapper: a `Prop` abbreviation of one commuting square.
attribute [implicit_reducible] ThirdIsoNat

/-- **Degree `0` clause** of third-isomorphism naturality of deflation: both
deflations are induced by the identity on `A^G`, so both routes reduce to the
identity-induced map, matched through the transport isos via
`tateCohomologyIsoOfCompatiblePair` naturality (`_trans`/`_congr_group`/`_refl`). -/
-- blueprint.tex profinite-cohom:def-comp-def (degree 0 clause)
theorem deflation_thirdIso_naturality_zero (i : ℤ) (hi : i ≤ 0) (h0 : i = 0) :
    ThirdIsoNat A V U W hVU hUW i hi := by
  subst h0
  unfold ThirdIsoNat
  -- Reduce each deflation at degree `0` to `deflationTateZero`, and unfold the
  -- transport isos to compatible-pair Tate isos.
  simp only [deflation_apply_zero, deflationTransportIso]
  -- It suffices to check the equality after precomposing with the canonical
  -- surjection `tateZeroπ` of the shared domain object, which is an epimorphism.
  have : Epi (tateZeroπ ((Rep.quotientToInvariants A V).quotientToInvariants (quotOfQuot V U))) :=
    (ModuleCat.epi_iff_surjective _).2 (tateZeroπ_surjective _)
  rw [← cancel_epi (tateZeroπ ((Rep.quotientToInvariants A V).quotientToInvariants
    (quotOfQuot V U)))]
  -- Push `tateZeroπ` through each transport iso and each degree-`0` deflation.
  rw [reassoc_of% (tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair
        (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm (infTransCoeffIso A V U hVU)),
    reassoc_of% (tateZeroπ_comp_deflationTateZero (Rep.quotientToInvariants A U) (quotOfQuot U W)),
    tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair
      (QuotientGroup.quotientQuotientEquivQuotient U W hUW).symm (infTransCoeffIso A U W hUW),
    reassoc_of% (tateZeroπ_comp_deflationTateZero
      (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U))
      (quotOfQuot (quotOfQuot V U) (quotOfQuot V W))),
    reassoc_of% (tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair
      (QuotientGroup.quotientQuotientEquivQuotient (quotOfQuot V U) (quotOfQuot V W)
        (Subgroup.map_mono hUW)).symm
      (infTransCoeffIso (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
        (Subgroup.map_mono hUW))),
    tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair
      (QuotientGroup.quotientQuotientEquivQuotient V W (hVU.trans hUW)).symm
        (infTransCoeffIso A V W (hVU.trans hUW))]
  -- Both sides are now `ofHom (composite invariants map) ≫ tateZeroπ (Rep.quotientToInvariants A
  -- W)`.
  -- Each factor is the identity on the underlying `A^G`-vector, so the two
  -- composite invariants maps agree.
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
  rfl

/-- **Single-norm third-isomorphism compatibility of the coefficient norm**
(coefficient-level core of `deflation_thirdIso_naturality_negOne`).

For a nested normal chain `V ◁ U ◁ W ◁ G`, the layer norm `N_{W/U}` on `A^U`
and the layer norm `N_{(W/V)/(U/V)}` on `(A^V)^{U/V}` are *the same norm*, once
matched through the third-isomorphism coefficient identifications
`infTransCoeffLinearEquiv` (all the identity on underlying vectors of `A`) and
the group identification `(W/V)/(U/V) ≅ W/U`.  Unlike the *two-norm* transitivity
identity `normToInvariants_layer_mul`, the third-iso naturality in degree `-1`
reduces to this *single-norm* compatibility. -/
-- blueprint.tex profinite-cohom:def-comp-def (degree -1 clause, single-norm coefficient identity)
theorem normToInvariants_thirdIso_single
    (x : ((Rep.quotientToInvariants A V).quotientToInvariants (quotOfQuot V U)).V) :
    infTransCoeffLinearEquiv A U W hUW
        (normToInvariants (Rep.quotientToInvariants A U) (quotOfQuot U W)
          (infTransCoeffLinearEquiv A V U hVU x))
      = infTransCoeffLinearEquiv A V W (hVU.trans hUW)
          (infTransCoeffLinearEquiv (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
              (Subgroup.map_mono hUW)
            (normToInvariants (Rep.quotientToInvariants (Rep.quotientToInvariants A V)
              (quotOfQuot V U))
              (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) x)) :=
  -- Exactly the symmetric form of the second-layer/one-layer coefficient-norm
  -- identity `normToInvariants_layer_shift` (same file), instantiated at this
  -- nested normal chain `V ≤ U ≤ W`.
  (normToInvariants_layer_shift A V U W hVU hUW x).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
-- The nested `Rep.quotientToInvariants`/`quotientToInvariants` layers and the presentation-iso
-- telescoping make defeq checking heavy; measured need is between 200000 and
-- 400000 heartbeats (times out at 200000, passes at 400000).
/-- **Degree `-1` clause** of third-isomorphism naturality of deflation: the
coefficient-norm identifications `N_{W/U} ∘ N_{U/V}` transported through the
third-isomorphism isos, matched via `tateCohomologyIsoOfCompatiblePair`
naturality. -/
-- blueprint.tex profinite-cohom:def-comp-def (degree -1 clause)
theorem deflation_thirdIso_naturality_negOne (i : ℤ) (hi : i ≤ 0) (h1 : i = -1) :
    ThirdIsoNat A V U W hVU hUW i hi := by
  subst h1
  unfold ThirdIsoNat
  -- Reduce each deflation at degree `-1` to `deflationTateNegOne`.
  rw [deflation_apply_negOne, deflation_apply_negOne]
  -- Prepend `M(dom).hom` and append `M(cod).inv` so the leading transport `T1`
  -- (LHS) and the trailing transport `T4` (RHS) acquire matching presentation
  -- isos for the conjugation lemma `deflationTransportIso_negOne_conj`.
  rw [← cancel_mono (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A W)).inv]
  rw [← cancel_epi (modifiedHomologyZeroIsoTateNegOne
    ((Rep.quotientToInvariants A V).quotientToInvariants (quotOfQuot V U))).hom]
  -- Insert an `M(Q2)`-pair between the two adjacent RHS transports `T3`, `T4`.
  rw [show (deflationTransportIso A V W (hVU.trans hUW) (-1)).hom
        = (modifiedHomologyZeroIsoTateNegOne
              ((Rep.quotientToInvariants A V).quotientToInvariants (quotOfQuot V W))).inv
          ≫ (modifiedHomologyZeroIsoTateNegOne
              ((Rep.quotientToInvariants A V).quotientToInvariants (quotOfQuot V W))).hom
          ≫ (deflationTransportIso A V W (hVU.trans hUW) (-1)).hom from
      (Iso.inv_hom_id_assoc _ _).symm]
  -- Unfold the two `deflationTateNegOne` factors and normalise associativity.
  dsimp only [deflationTateNegOne]
  simp only [Category.assoc]
  -- Degree `-1` characterization of each of the four transport isos.
  have cT1 := deflationTransportIso_negOne_conj A V U hVU
  have cT2 := deflationTransportIso_negOne_conj A U W hUW
  have cT3 := deflationTransportIso_negOne_conj (Rep.quotientToInvariants A V) (quotOfQuot V U)
    (quotOfQuot V W) (Subgroup.map_mono hUW)
  have cT4 := deflationTransportIso_negOne_conj A V W (hVU.trans hUW)
  -- Replace each `M(·).hom ≫ transport.hom ≫ M(·).inv` block by its `mapQ` form and cancel
  -- the leading `M(dom).hom ≫ M(dom).inv`.
  rw [reassoc_of% cT1, cT2, Iso.hom_inv_id_assoc, reassoc_of% cT3, cT4]
  -- The outer presentation isos are already absorbed into the `mapQ` factors; the
  -- goal is now a pure `Submodule.mapQ` composite equality.
  -- Normalise object/iso forms so the `Submodule.mapQ` composites are type-correct.
  dsimp only [modifiedHomologyZero]
  simp only [← ModuleCat.ofHom_comp]
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_ofHom]
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
  congr 1
  apply Subtype.ext
  -- Underlying-vector computation: the single-norm third-iso compatibility.
  rw [compatibleNormKerMap_coe, compatibleNormKerMap_coe, coeffNormNormKer_apply_val,
    compatibleNormKerMap_coe, compatibleNormKerMap_coe, coeffNormNormKer_apply_val,
    infTransCoeffIso_hom_hom_apply, infTransCoeffIso_hom_hom_apply, infTransCoeffIso_hom_hom_apply,
    infTransCoeffIso_hom_hom_apply]
  exact normToInvariants_thirdIso_single A V U W hVU hUW x

/-- **Degrees `≤ -2` clause** of third-isomorphism naturality of deflation: the
chain-level `α_{-i}` structure transported through the third-isomorphism isos,
matched via `tateCohomologyIsoOfCompatiblePair` naturality. -/
-- blueprint.tex profinite-cohom:def-comp-def (degrees ≤ -2 clause)
theorem deflation_thirdIso_naturality_neg (i : ℤ) (hi : i ≤ 0) (h2 : i ≤ -2) :
    ThirdIsoNat A V U W hVU hUW i hi := by
  -- Degree data: `i = -(n+1)` with `n ≥ 1`.
  obtain ⟨n, hmn⟩ : ∃ n : ℕ, i = -((n : ℤ) + 1) :=
    ⟨(-i - 1).toNat, by
      have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
      push_cast [hcast]; omega⟩
  have : NeZero n := ⟨by omega⟩
  unfold ThirdIsoNat
  -- Replace each `deflation` factor by the homology-duality `deflationTateNeg`
  -- and expand it as `tateNegIsoHomology.hom ≫ deflationHomology ≫ tateNegIsoHomology.inv`.
  rw [deflation_apply_neg (Rep.quotientToInvariants A U) (quotOfQuot U W) i hi n hmn,
      deflation_apply_neg (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U))
        (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) i hi n hmn,
      deflationTateNeg_eq, deflationTateNeg_eq]
  -- Post-compose with the (iso, hence mono) target homology comparison and
  -- normalise associativity so the transport isos sit next to a
  -- `tateNegIsoHomology.hom` and can be descended via the bridge.
  rw [← cancel_mono (tateNegIsoHomology (Rep.quotientToInvariants A W) i n hmn).hom]
  simp only [Category.assoc]
  -- Descend every `deflationTransportIso` factor to `groupHomology.map` via
  -- `deflationTransportIso_hom_comp_tateNegIsoHomology` (final transports first so
  -- their output `tateNegIsoHomology.hom` exposes the inner transports).
  rw [deflationTransportIso_hom_comp_tateNegIsoHomology A U W hUW i n hmn,
      deflationTransportIso_hom_comp_tateNegIsoHomology A V W (hVU.trans hUW) i n hmn,
      reassoc_of% deflationTransportIso_hom_comp_tateNegIsoHomology A V U hVU i n hmn,
      reassoc_of% deflationTransportIso_hom_comp_tateNegIsoHomology (Rep.quotientToInvariants A V)
        (quotOfQuot V U) (quotOfQuot V W) (Subgroup.map_mono hUW) i n hmn]
  -- Cancel the `tateNegIsoHomology` inverse–hom pairs.
  simp only [Iso.inv_hom_id_assoc]
  -- Peel off the shared leading `tateNegIsoHomology.hom` and apply the
  -- homology-level third-isomorphism naturality of `deflationHomology`.
  congr 1
  exact deflationHomology_thirdIso_naturality A V U W hVU hUW n

theorem deflation_thirdIso_naturality (i : ℤ) (hi : i ≤ 0) :
    (deflationTransportIso A V U hVU i).hom
        ≫ deflation (Rep.quotientToInvariants A U) (quotOfQuot U W) i hi
        ≫ (deflationTransportIso A U W hUW i).hom
      = deflation (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U))
            (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) i hi
        ≫ (deflationTransportIso (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
            (Subgroup.map_mono hUW) i).hom
        ≫ (deflationTransportIso A V W (hVU.trans hUW) i).hom := by
  by_cases h0 : i = 0
  · exact deflation_thirdIso_naturality_zero A V U W hVU hUW i hi h0
  · by_cases h1 : i = -1
    · exact deflation_thirdIso_naturality_negOne A V U W hVU hUW i hi h1
    · exact deflation_thirdIso_naturality_neg A V U W hVU hUW i hi (by omega)

end ThirdIsoDeflationNaturality

section BotLayerHOM

open TateCohomology CategoryTheory Representation

/-!
## The pure `groupHomology` identity over the trivial layer (task `profinite-cohom-4-1-1-1-3-2`)

Over the trivial layer `S = quotOfQuot U U = ⊥ ⊆ G/U`, the homology deflation
`deflationHomology (Rep.quotientToInvariants A U) S n` composed with the third-isomorphism
transport factor is the identity on `Hₙ(G/U, A^U)`. This is the homological
core (`HOM`) out of which the degree `i ≤ -2` clause of
`tateProfiniteTransition_self` is assembled (via the homology-duality bridge
`deflationTransportIso_hom_comp_tateNegIsoHomology`).
-/

-- The trivial-layer HOM identity needs only the finiteness of the layer
-- quotient `G ⧸ U` and of the trivial layer subgroup `quotOfQuot U U`, *not*
-- of the ambient group `G`; taking these as hypotheses (rather than deriving
-- them from `[Finite G]`) keeps the lemma usable over a profinite ambient `G`
-- (`tateProfiniteTransition_self_neg`, `profinite-cohom-4-1-1-1-3-3`), where the
-- finite quotient is available but `G` itself is infinite.
variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
  (U : Subgroup G) [U.Normal] [Finite (G ⧸ U)]
  [Finite ↥(quotOfQuot (U : Subgroup G) (U : Subgroup G))]

/-- **The norm over the trivial layer `quotOfQuot U U = ⊥` is the identity.**
The sum `∑_{τ ∈ U/U} ρ(τ)` collapses to the single identity term because
`U/U = ⊥` (`quotOfQuot_self`). -/
-- blueprint.tex profinite-cohom:deflation (norm over the trivial layer U/U = ⊥)
lemma normEndo_quotOfQuot_self (C : Rep k (G ⧸ U)) (x : C.V) :
    normEndo C (quotOfQuot (U : Subgroup G) (U : Subgroup G)) x = x := by
  rw [normEndo_apply]
  have hone : ∀ τ : ↥(quotOfQuot (U : Subgroup G) (U : Subgroup G)), (τ : G ⧸ U) = 1 := by
    intro τ
    have hmem := τ.2
    simp only [quotOfQuot_self, Subgroup.mem_bot] at hmem
    exact hmem
  have : Subsingleton ↥(quotOfQuot (U : Subgroup G) (U : Subgroup G)) :=
    ⟨fun a b => Subtype.ext (by rw [hone a, hone b])⟩
  rw [Fintype.sum_subsingleton _ (1 : ↥(quotOfQuot (U : Subgroup G) (U : Subgroup G)))]
  simp

omit [Finite (G ⧸ U)] [Finite ↥(quotOfQuot U U)] in
/-- **The trivial-layer group-homomorphism identity.** Cancelling the surjection
`mk' U : G ↠ G/U` from `infTransEquiv_comp_mk'_mk'` gives
`e ∘ mk'(U/U) = id` on `G/U`, where `e = QuotientGroup.quotientQuotientEquivQuotient U U le_refl`.
-/
-- blueprint.tex foundations:inf (Def. 1.15) — third-iso quotient-map compatibility over U/U
lemma infTransEquiv_self_comp_mk' :
    ((QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G)
      (U : Subgroup G) le_rfl).toMonoidHom.comp
        (QuotientGroup.mk' (quotOfQuot (U : Subgroup G) (U : Subgroup G))))
      = MonoidHom.id (G ⧸ U) := by
  have hsurj : Function.Surjective (QuotientGroup.mk' (U : Subgroup G)) :=
    QuotientGroup.mk'_surjective _
  refine (MonoidHom.cancel_right hsurj).1 ?_
  rw [MonoidHom.id_comp, MonoidHom.comp_assoc]
  exact infTransEquiv_comp_mk'_mk' (U : Subgroup G) (U : Subgroup G) le_rfl

set_option backward.isDefEq.respectTransparency false in
/-- **`HOM`: the trivial-layer homology deflation is the identity.**
(`\label{profinite-cohom:def-comp-def}`, identity/`map_id` layer, homology core.)

Over the trivial layer `S = quotOfQuot U U = ⊥`, the homology deflation
`deflationHomology (Rep.quotientToInvariants A U) S n` (coinflation followed by the coefficient
norm) composed with the third-isomorphism transport factor of
`deflationTransportIso_hom_comp_tateNegIsoHomology` is the identity on
`Hₙ(G/U, A^U)`.

Proof: fold the three `groupHomology.map` factors into a single one via
`map_comp`; the resulting group homomorphism `e ∘ mk'(U/U)` is the identity
(`infTransEquiv_self_comp_mk'`) and the composed coefficient map is the identity
on underlying vectors (the norm over `⊥` is the identity,
`normEndo_quotOfQuot_self`, and the coinvariant/invariant/third-iso
identifications are all the identity on underlying vectors of `A`), so
`groupHomology.map_congr` + `groupHomology.map_id` collapse it to `𝟙`. -/
-- blueprint.tex profinite-cohom:def-comp-def (identity/map_id layer, homology core)
lemma deflationHomology_quotOfQuot_self_transport (n : ℕ) :
    deflationHomology (Rep.quotientToInvariants A U) (quotOfQuot (U : Subgroup G)
      (U : Subgroup G)) n
      ≫ groupHomology.map
          (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G)
            (U : Subgroup G) le_rfl).symm.symm.toMonoidHom
          (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G)
            (U : Subgroup G) le_rfl).symm
              ((Rep.quotientToInvariants A U).quotientToInvariants
                (quotOfQuot (U : Subgroup G) (U : Subgroup G)))
            ≫ (Rep.resFunctor
                (QuotientGroup.quotientQuotientEquivQuotient (U : Subgroup G)
                  (U : Subgroup G) le_rfl).symm.symm.toMonoidHom).map
                (infTransCoeffIso A (U : Subgroup G) (U : Subgroup G) le_rfl).hom) n
      = 𝟙 (groupHomology (Rep.quotientToInvariants A U) n) := by
  -- `e.symm.symm = e`, so the transport group homomorphism is `e.toMonoidHom`.
  simp only [MulEquiv.symm_symm]
  -- Unfold deflation = coinflation followed by the coefficient-norm-induced map.
  rw [deflationHomology_eq, coinflationHomology_eq, groupHomology.functor_map]
  -- Fold the three `groupHomology.map` factors into a single one.
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  -- The folded group hom is the identity and the folded coefficient map is the
  -- identity on underlying vectors, so `groupHomology.map_congr` + `map_id` finish.
  refine (groupHomology.map_congr (A := Rep.quotientToInvariants A U)
    (B := Rep.quotientToInvariants A U)
      (g := MonoidHom.id (G ⧸ U))
      ?hf (ψ := (𝟙 (Rep.quotientToInvariants A U))) ?hφ n).trans (groupHomology.map_id
        (A := Rep.quotientToInvariants A U) n)
  case hf =>
    -- `e ∘ (id ∘ mk'(U/U)) = id` on `G/U` (`infTransEquiv_self_comp_mk'`).
    rw [MonoidHom.id_comp]
    exact infTransEquiv_self_comp_mk' U
  case hφ =>
    -- The composite coefficient map `N_{U/U} ∘ mk` followed by the third-iso
    -- identification is the identity on underlying vectors of `A^U`.
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, Rep.hom_id]
    -- `infTransCoeffLinearEquiv` and the coefficient norm are the identity on
    -- underlying vectors, and the norm over `U/U = ⊥` is the identity.
    change (((normToInvariants (Rep.quotientToInvariants A U) (quotOfQuot (U : Subgroup G)
      (U : Subgroup G)) x).1 :
          (Rep.quotientToInvariants A U).V)).1 = (x : (Rep.quotientToInvariants A U).V).1
    rw [normToInvariants_coe, normEndo_quotOfQuot_self]

end BotLayerHOM

section ThirdIsoDeflationNaturalityProfinite

open TateCohomology CategoryTheory

/-!
## Third-isomorphism naturality of deflation at a profinite ambient
(support for `tateProfiniteTransition_comp`, `profinite-cohom-4-1-1-2`)

This is the `[Finite G]`-free variant of `deflation_thirdIso_naturality`.  The
consumer `tateProfiniteTransition_comp` lives over a *profinite* ambient group
`G`, which is **not** a `Fintype` (only its open-normal quotients `G/V`, `G/U`,
`G/W`, … are finite).  The finite-ambient bridge `deflation_thirdIso_naturality`
cannot be instantiated there because it is phrased through `deflationTransportIso`,
whose `variable` block carries `[Finite G]`.

We therefore restate the identical square with the transports written as the RAW
compatible-pair isos `tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient
…).symm
(infTransCoeffIso …)` (exactly the form `tateProfiniteTransition` uses), and with
`[Finite G]` weakened to finiteness of the relevant quotients.

Finiteness note: the layer quotients `G/V`, `(G/V)/(U/V)`, `(G/V)/(W/V)`,
`(G/U)/(W/U)`, and the subgroups `U/V`, `W/V`, `W/U`, … are all finite once the
named *group* quotients are.  In principle only `[Finite (G ⧸ V)]` is needed
mathematically, but the ambient types `G/U` and `G/W` occur *literally* in the
statement (`Rep.quotientToInvariants A U : Rep k (G ⧸ U)`), and instance synthesis cannot recover
`Fintype (G ⧸ U)` from `Finite (G ⧸ V)` without the propositional witness
`hVU : V ≤ U` (which is not available to typeclass search).  We therefore take
`[Finite (G ⧸ V)] [Finite (G ⧸ U)] [Finite (G ⧸ W)]` as instance arguments — a
pure finiteness hypothesis, strictly weaker than `[Finite G]`, and satisfied at
the call site (`instFintypeQuotientOpenNormal` supplies each one independently
for open-normal subgroups of a profinite group).
-/

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
  (V U W : Subgroup G) [V.Normal] [U.Normal] [W.Normal]
  (hVU : V ≤ U) (hUW : U ≤ W)
  [Finite (G ⧸ V)] [Finite (G ⧸ U)] [Finite (G ⧸ W)]

-- All layer quotients are finite because the three named group quotients are;
-- declared so that the `deflation` and `tateCohomologyIsoOfCompatiblePair`
-- invocations below resolve their `Fintype`/`Finite` hypotheses uniformly.
noncomputable instance : Fintype (G ⧸ V) := Fintype.ofFinite _
noncomputable instance : Fintype (G ⧸ U) := Fintype.ofFinite _
noncomputable instance : Fintype (G ⧸ W) := Fintype.ofFinite _
noncomputable instance : Fintype (quotOfQuot V U) := Fintype.ofFinite _
noncomputable instance : Fintype (quotOfQuot V W) := Fintype.ofFinite _
noncomputable instance : Fintype (quotOfQuot U W) := Fintype.ofFinite _
noncomputable instance : Fintype ((G ⧸ V) ⧸ quotOfQuot V U) := Fintype.ofFinite _
noncomputable instance : Fintype ((G ⧸ V) ⧸ quotOfQuot V W) := Fintype.ofFinite _
noncomputable instance : Fintype ((G ⧸ U) ⧸ quotOfQuot U W) := Fintype.ofFinite _
noncomputable instance :
    Fintype (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) := Fintype.ofFinite _
noncomputable instance :
    Fintype (((G ⧸ V) ⧸ quotOfQuot V U) ⧸
      quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) := Fintype.ofFinite _
-- blueprint.tex profinite-cohom:def-comp-def (layer norm-compatibility, profinite ambient)
omit [Finite (G ⧸ W)] in
/-- Profinite-ambient variant of `normToInvariants_layer_shift`: the two-level
coefficient-norm identity matched through the third-isomorphism identifications,
with `[Finite G]` weakened to finiteness of the group quotients `G/V`, `G/U`,
`G/W`.  Same statement as the finite version, and proved by the *same* body: the
helper stack (`fixedRep_rho_coe`, `normToInvariants_coe`, `normEndo_layer_coe`)
is now `[Finite G]`-free (via `omit`), so only the layer `Fintype` witnesses are
needed.  The two subgroup-layer coset spaces `W ⧸ U.subgroupOf W` and
`(W/V) ⧸ (U/V).subgroupOf (W/V)` are finite because `U`, `W` have finite index in
`G`; their finiteness is transported across the Noether identifications
`quotEquivQuotOfQuot` from the finite subgroup quotients `quotOfQuot U W` and
`quotOfQuot (quotOfQuot V U) (quotOfQuot V W)`. -/
theorem normToInvariants_layer_shift_profinite
    (y : (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U)).V) :
    infTransCoeffLinearEquiv A V W (hVU.trans hUW)
        (infTransCoeffLinearEquiv (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
            (Subgroup.map_mono hUW)
          (normToInvariants (Rep.quotientToInvariants (Rep.quotientToInvariants A V)
            (quotOfQuot V U))
              (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) y))
      = infTransCoeffLinearEquiv A U W hUW
          (normToInvariants (Rep.quotientToInvariants A U) (quotOfQuot U W)
            (infTransCoeffLinearEquiv A V U hVU y)) := by
  -- The one genuinely new finiteness input: `W ⧸ U.subgroupOf W` is finite because
  -- `U` has finite index in `G` (`Finite (G ⧸ U)`), hence `U.subgroupOf W` has
  -- finite index in `W`.
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (U.subgroupOf W).FiniteIndex := inferInstance
  have : Finite (W ⧸ U.subgroupOf W) := Subgroup.finite_quotient_of_finiteIndex
  -- The body below mirrors the finite `normToInvariants_layer_shift` verbatim:
  -- reduce both routes to underlying-vector sums via `normToInvariants_coe`/
  -- `normEndo_layer_coe` (now `[Finite G]`-free) and reindex by the coset
  -- bijection `W/U ≅ (W/V)/(U/V)`.  The `letI`s resolve against the profinite
  -- finiteness hypotheses instead of `[Finite G]`.
  classical
  let : Fintype (G ⧸ V) := Fintype.ofFinite _
  let : Fintype ↥(quotOfQuot V U) := Fintype.ofFinite _
  let : Fintype ↥(quotOfQuot V W) := Fintype.ofFinite _
  let : Fintype ↥(quotOfQuot U W) := Fintype.ofFinite _
  let : Fintype ↥(quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) := Fintype.ofFinite _
  let : Fintype (W ⧸ U.subgroupOf W) := Fintype.ofFinite _
  let : Fintype ((quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W)) :=
    Fintype.ofFinite _
  -- `↑y` is invariant under `U/V = quotOfQuot V U`.
  have hyP : ∀ p : quotOfQuot V U,
      (Rep.quotientToInvariants A V).ρ (p : G ⧸ V) (y : (Rep.quotientToInvariants A V).V) =
        (y : (Rep.quotientToInvariants A V).V) :=
    fun p => (Representation.mem_invariants _ _).1 y.2 p
  refine Subtype.ext ?_
  -- Reduce the source route to a sum over `(W/V)/(U/V)`.
  rw [show (((infTransCoeffLinearEquiv A V W (hVU.trans hUW)
        (infTransCoeffLinearEquiv (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
            (Subgroup.map_mono hUW)
          (normToInvariants (Rep.quotientToInvariants (Rep.quotientToInvariants A V)
            (quotOfQuot V U))
              (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) y))) :
        (Rep.quotientToInvariants A W).V) : A.V)
      = (((normToInvariants (Rep.quotientToInvariants (Rep.quotientToInvariants A V)
        (quotOfQuot V U))
              (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) y :
            (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U)).V) :
              (Rep.quotientToInvariants A V).V) : A.V)
      from rfl, normToInvariants_coe, normEndo_layer_coe]
  -- Reduce the target route to a sum over `W/U`.
  rw [show (((infTransCoeffLinearEquiv A U W hUW
          (normToInvariants (Rep.quotientToInvariants A U) (quotOfQuot U W)
            (infTransCoeffLinearEquiv A V U hVU y))) : (Rep.quotientToInvariants A W).V) : A.V)
      = (((normToInvariants (Rep.quotientToInvariants A U) (quotOfQuot U W)
            (infTransCoeffLinearEquiv A V U hVU y)) : (Rep.quotientToInvariants A U).V) : A.V)
      from rfl, normToInvariants_coe, normEndo_layer_coe]
  -- Push the coercion into the `(W/V)/(U/V)` sum.
  rw [AddSubmonoidClass.coe_finsetSum]
  -- Reindex the `(W/V)/(U/V)` sum as a `W/U` sum via `s ↦ [mk_V (out s)]`.
  refine (Fintype.sum_bijective
    (fun s : W ⧸ U.subgroupOf W =>
      (QuotientGroup.mk (⟨QuotientGroup.mk' V ((Quotient.out s : W) : G),
          Subgroup.mem_map_of_mem _ (Quotient.out s).2⟩ : quotOfQuot V W) :
        (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W)))
    ?_
    (fun s => A.ρ ((Quotient.out s : W) : G)
      ((infTransCoeffLinearEquiv A V U hVU y : (Rep.quotientToInvariants A U).V) : A.V))
    (fun t => (((Rep.quotientToInvariants A V).ρ ((Quotient.out t : quotOfQuot V W) : G ⧸ V)
        (y : (Rep.quotientToInvariants A V).V)) : A.V))
    ?_).symm
  · -- Bijectivity of the coset-tower map `W/U ≅ (W/V)/(U/V)`.
    constructor
    · -- Injectivity.
      intro s1 s2 hs
      dsimp only at hs
      have hmem : (⟨QuotientGroup.mk' V ((Quotient.out s1 : W) : G),
            Subgroup.mem_map_of_mem _ (Quotient.out s1).2⟩ : quotOfQuot V W)⁻¹
          * ⟨QuotientGroup.mk' V ((Quotient.out s2 : W) : G),
            Subgroup.mem_map_of_mem _ (Quotient.out s2).2⟩
          ∈ (quotOfQuot V U).subgroupOf (quotOfQuot V W) := QuotientGroup.eq.1 hs
      have hmemG : (QuotientGroup.mk' V (((Quotient.out s1 : W) : G)⁻¹
          * ((Quotient.out s2 : W) : G))) ∈ quotOfQuot V U := by
        have := Subgroup.mem_subgroupOf.1 hmem
        simpa [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv] using this
      obtain ⟨u, hu, hueq⟩ := Subgroup.mem_map.1 hmemG
      have hgU : ((Quotient.out s1 : W) : G)⁻¹ * ((Quotient.out s2 : W) : G) ∈ U := by
        have hv : u⁻¹ * (((Quotient.out s1 : W) : G)⁻¹ * ((Quotient.out s2 : W) : G)) ∈ V :=
          QuotientGroup.eq.1 hueq
        have : ((Quotient.out s1 : W) : G)⁻¹ * ((Quotient.out s2 : W) : G)
            = u * (u⁻¹ * (((Quotient.out s1 : W) : G)⁻¹ * ((Quotient.out s2 : W) : G))) := by
          rw [mul_inv_cancel_left]
        rw [this]
        exact mul_mem hu (hVU hv)
      have hmemW : (Quotient.out s1 : W)⁻¹ * Quotient.out s2 ∈ U.subgroupOf W :=
        Subgroup.mem_subgroupOf.2 (by simpa [Subgroup.coe_mul, Subgroup.coe_inv] using hgU)
      rw [← Quotient.out_eq' s1, ← Quotient.out_eq' s2]
      exact QuotientGroup.eq.2 hmemW
    · -- Surjectivity.
      intro t
      obtain ⟨w0, hw0, hw0eq⟩ := Subgroup.mem_map.1 (Quotient.out t : quotOfQuot V W).2
      set s0 : W ⧸ U.subgroupOf W := QuotientGroup.mk (⟨w0, hw0⟩ : W) with hs0
      refine ⟨s0, ?_⟩
      dsimp only
      rw [← Quotient.out_eq' t]
      refine QuotientGroup.eq.2 ?_
      rw [Subgroup.mem_subgroupOf]
      -- The relevant `W/U`-representatives differ by a `U`-element.
      have hsW : (Quotient.out s0 : W)⁻¹ * ⟨w0, hw0⟩ ∈ U.subgroupOf W :=
        QuotientGroup.eq.1 ((Quotient.out_eq' s0).trans hs0)
      have hsU : ((Quotient.out s0 : W) : G)⁻¹ * w0 ∈ U := by
        simpa [Subgroup.coe_mul, Subgroup.coe_inv] using Subgroup.mem_subgroupOf.1 hsW
      have hmemG : (QuotientGroup.mk' V (((Quotient.out s0 : W) : G)⁻¹ * w0))
          ∈ quotOfQuot V U := Subgroup.mem_map_of_mem _ hsU
      simpa [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, ← hw0eq] using hmemG
  · -- Summand identity, using `U/V`-invariance of `↑y`.
    intro s
    set ws : quotOfQuot V W := ⟨QuotientGroup.mk' V ((Quotient.out s : W) : G),
      Subgroup.mem_map_of_mem _ (Quotient.out s).2⟩ with hws
    -- `out (mk ws)` differs from `ws` by an element of `U/V`.
    have hmkeq : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk ws :
          (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W))) :
          (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W))
        = QuotientGroup.mk ws := Quotient.out_eq' _
    have hp : (Quotient.out (QuotientGroup.mk ws :
            (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W)))⁻¹ * ws
          ∈ (quotOfQuot V U).subgroupOf (quotOfQuot V W) := QuotientGroup.eq.1 hmkeq
    have hws_eq : ws = Quotient.out (QuotientGroup.mk ws :
          (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W))
        * ((Quotient.out (QuotientGroup.mk ws :
            (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W)))⁻¹ * ws) := by
      rw [mul_inv_cancel_left]
    have hrho : (Rep.quotientToInvariants A V).ρ ((ws : quotOfQuot V W) : G ⧸ V) (y :
      (Rep.quotientToInvariants A V).V)
        = (Rep.quotientToInvariants A V).ρ ((Quotient.out (QuotientGroup.mk ws :
          (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W)) :
            quotOfQuot V W) : G ⧸ V) (y : (Rep.quotientToInvariants A V).V) := by
      conv_lhs => rw [hws_eq]
      rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply,
        hyP ⟨(((Quotient.out (QuotientGroup.mk ws :
              (quotOfQuot V W) ⧸ (quotOfQuot V U).subgroupOf (quotOfQuot V W)))⁻¹ * ws :
            quotOfQuot V W) : G ⧸ V), Subgroup.mem_subgroupOf.1 hp⟩]
    rw [← hrho, show ((ws : quotOfQuot V W) : G ⧸ V)
        = (((Quotient.out s : W) : G) : G ⧸ V) from rfl, fixedRep_rho_coe]
    rfl

-- `hUW` appears only in the proof term (`normToInvariants_layer_shift_profinite`),
-- so include it explicitly.
include hUW in
omit [Finite (G ⧸ W)] in
/-- **Profinite-ambient coefficient identity** behind the `i = -1` clause of the
profinite third-isomorphism naturality of deflation (support for
`deflationHomology_thirdIso_naturality_profinite`, `profinite-cohom-4-1-1-2-3-3-1-1`).

This is the `[Finite G]`-free analogue of `coeffNorm_thirdIso_naturality`: the
second-layer coefficient norm `N_{(W/V)/(U/V)}` on `A^U`-valued classes agrees, on
underlying vectors of `A`, with the one-layer coefficient norm `N_{W/U}`.  Same
underlying `A.V` equation as the finite version, obtained by coercing
`normToInvariants_layer_shift_profinite` (whose helper stack is now
`[Finite G]`-free) into `A.V`. -/
-- blueprint.tex profinite-cohom:def-comp-def (coeffNorm transport multiplicativity,
-- profinite ambient)
-- blueprint.tex foundations:inf (Def. 1.15) — third-isomorphism coefficient identifications
theorem coeffNorm_thirdIso_naturality_profinite
    (z : ((Rep.quotientToInvariants A V).quotientToInvariants (quotOfQuot V U)).V) :
    (((normEndo (Rep.quotientToInvariants A U) (quotOfQuot U W)
          (infTransCoeffLinearEquiv A V U hVU z)) : (Rep.quotientToInvariants A U).V) : A.V)
      = (((((normEndo (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U))
          (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) z) :
            (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U)).V) :
          (Rep.quotientToInvariants A V).V)) : A.V) :=
  (congrArg (fun t : (Rep.quotientToInvariants A W).V => (t : A.V))
    (normToInvariants_layer_shift_profinite A V U W hVU hUW z)).symm

/-- The shared LHS = RHS equation of the **profinite** third-isomorphism
naturality of deflation, with the transports written as raw compatible-pair isos
`tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient …).symm
(infTransCoeffIso …)`
(the definitional expansion of `deflationTransportIso`).  Abbreviated so the main
theorem can be assembled from the three degree clauses by case split on `i ≤ 0`. -/
-- blueprint.tex profinite-cohom:def-comp-def (third-isomorphism naturality of deflation)
-- blueprint.tex foundations:inf (Def. 1.15) — third-isomorphism identifications
def ThirdIsoNatProfinite (i : ℤ) (hi : i ≤ 0) : Prop :=
    (tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
        (infTransCoeffIso A V U hVU) i).hom
        ≫ deflation (Rep.quotientToInvariants A U) (quotOfQuot U W) i hi
        ≫ (tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient U W hUW).symm
            (infTransCoeffIso A U W hUW) i).hom
      = deflation (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U))
            (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) i hi
        ≫ (tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (quotOfQuot V U) (quotOfQuot V W)
              (Subgroup.map_mono hUW)).symm
            (infTransCoeffIso (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
              (Subgroup.map_mono hUW)) i).hom
        ≫ (tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient V W
          (hVU.trans hUW)).symm
            (infTransCoeffIso A V W (hVU.trans hUW)) i).hom

-- Transparent wrapper: a `Prop` abbreviation of one commuting square.
attribute [implicit_reducible] ThirdIsoNatProfinite

/-- **Degree `0` clause** of the profinite third-isomorphism naturality of
deflation. Proof deferred to `profinite-cohom-4-1-1-2-3-1`. -/
-- blueprint.tex profinite-cohom:def-comp-def (degree 0 clause, profinite ambient)
theorem deflation_thirdIso_naturality_profinite_zero (i : ℤ) (hi : i ≤ 0) (h0 : i = 0) :
    ThirdIsoNatProfinite A V U W hVU hUW i hi := by
  subst h0
  unfold ThirdIsoNatProfinite
  rw [deflation_apply_zero, deflation_apply_zero]
  -- Both routes are checked after precomposing with the epi `tateZeroπ` of the
  -- source object, reducing to an identity of identity-induced invariants maps.
  have : Epi (tateZeroπ (Rep.quotientToInvariants (Rep.quotientToInvariants A V)
    (quotOfQuot V U))) :=
    (ModuleCat.epi_iff_surjective _).2 (tateZeroπ_surjective _)
  rw [← cancel_epi (tateZeroπ (Rep.quotientToInvariants (Rep.quotientToInvariants A V)
    (quotOfQuot V U)))]
  -- LHS route.
  rw [reassoc_of% (tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair
        (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm (infTransCoeffIso A V U hVU)),
    reassoc_of% (tateZeroπ_comp_deflationTateZero (Rep.quotientToInvariants A U) (quotOfQuot U W)),
    tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair
        (QuotientGroup.quotientQuotientEquivQuotient U W hUW).symm (infTransCoeffIso A U W hUW)]
  -- RHS route.
  rw [reassoc_of% (tateZeroπ_comp_deflationTateZero
        (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U))
        (quotOfQuot (quotOfQuot V U) (quotOfQuot V W))),
    reassoc_of% (tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair
        (QuotientGroup.quotientQuotientEquivQuotient (quotOfQuot V U) (quotOfQuot V W)
          (Subgroup.map_mono hUW)).symm
        (infTransCoeffIso (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
          (Subgroup.map_mono hUW))),
    tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair
        (QuotientGroup.quotientQuotientEquivQuotient V W (hVU.trans hUW)).symm
          (infTransCoeffIso A V W (hVU.trans hUW))]
  -- Both sides are now `ofHom (…) ≫ tateZeroπ (A^W)`; compare the invariants maps.
  simp only [← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
-- The conjugation/telescoping through the modified-homology presentations at the
-- five profinite layer objects makes `whnf` defeq checking heavy. MEASURED
-- (hygiene-heartbeats-27-4, per-module `lake build`): this decl times out at
-- `whnf` (Deflation.lean:4369) at both 200000 and 400000, and passes at 600000
-- (~42s); lowered from 800000 to the measured minimum 600000. This is the
-- profinite third-iso presentation telescope, not a cup/shift-down seam, so
-- the transport API (TRANSPORT-API.md) — which packages the shift/degree-cast
-- seams — does not apply here.
/-- **Degree `-1` clause** of the profinite third-isomorphism naturality of
deflation. Proof deferred to `profinite-cohom-4-1-1-2-3-2-2`. -/
-- blueprint.tex profinite-cohom:def-comp-def (degree -1 clause, profinite ambient)
theorem deflation_thirdIso_naturality_profinite_negOne (i : ℤ) (hi : i ≤ 0) (h1 : i = -1) :
    ThirdIsoNatProfinite A V U W hVU hUW i hi := by
  subst h1
  unfold ThirdIsoNatProfinite
  -- Both deflations at `-1` are `deflationTateNegOne`.
  rw [deflation_apply_negOne, deflation_apply_negOne]
  -- The four transport isos, each in conjugated `mapQ` form
  -- `iso.hom = M(B).inv ≫ ofHom (mapQ (compatibleNormKerMap …)) ≫ M(A).hom`,
  -- obtained from `tateCohomologyIsoOfCompatiblePair_negOne_conj`.
  have h1eq := (Iso.comp_inv_eq _).1 ((Iso.eq_inv_comp _).2
    (tateCohomologyIsoOfCompatiblePair_negOne_conj
      (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm (infTransCoeffIso A V U hVU)))
  rw [Category.assoc] at h1eq
  have h2eq := (Iso.comp_inv_eq _).1 ((Iso.eq_inv_comp _).2
    (tateCohomologyIsoOfCompatiblePair_negOne_conj
      (QuotientGroup.quotientQuotientEquivQuotient U W hUW).symm (infTransCoeffIso A U W hUW)))
  rw [Category.assoc] at h2eq
  have h3eq := (Iso.comp_inv_eq _).1 ((Iso.eq_inv_comp _).2
    (tateCohomologyIsoOfCompatiblePair_negOne_conj
      (QuotientGroup.quotientQuotientEquivQuotient (quotOfQuot V U) (quotOfQuot V W)
        (Subgroup.map_mono hUW)).symm
      (infTransCoeffIso (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
        (Subgroup.map_mono hUW))))
  rw [Category.assoc] at h3eq
  have h4eq := (Iso.comp_inv_eq _).1 ((Iso.eq_inv_comp _).2
    (tateCohomologyIsoOfCompatiblePair_negOne_conj
      (QuotientGroup.quotientQuotientEquivQuotient V W (hVU.trans hUW)).symm
        (infTransCoeffIso A V W (hVU.trans hUW))))
  rw [Category.assoc] at h4eq
  -- Unfold the two deflations and substitute the conjugated iso forms.
  simp only [deflationTateNegOne]
  rw [h1eq, h2eq, h3eq, h4eq]
  -- Normalise `Rep.quotientToInvariants`/`quotientToInvariants` so the presentation isos at each
  -- deflation–transport junction are syntactically identical and cancel.
  simp only [Category.assoc]
  -- Telescope every adjacent `M(·).hom ≫ M(·).inv` pair.
  rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc]
  -- Cancel the shared leading `M(S).inv`, then pass to underlying linear maps and
  -- to elements of the source quotient (`M(A^W).hom` is kept and stripped below).
  refine (cancel_epi (modifiedHomologyZeroIsoTateNegOne
    (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U))).inv).mpr ?_
  -- Both sides are composites of `ofHom (mapQ …)` factors ending in the shared
  -- presentation iso `M(A^W).hom`.  Pass to underlying linear maps and to elements
  -- of the source quotient.  Note: the `A^W` coefficient module carries a
  -- `Fintype (G ⧸ W)` instance diamond, so `simp [LinearMap.comp_apply]` cannot
  -- push the outer application through the `M(A^W)` junction; instead we peel the
  -- presentation iso and the quotient maps with defeq-tolerant `congrArg`
  -- (unification reduces each `mapQ … (mk _)` to `mk (…)`).
  apply ModuleCat.hom_ext
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro x
  -- Strip the presentation iso `M(A^W).hom`.
  refine congrArg (⇑(modifiedHomologyZeroIsoTateNegOne (A.quotientToInvariants W)).hom) ?_
  -- Strip the quotient map `mk`.
  refine congrArg (Submodule.Quotient.mk (p :=
    Submodule.comap (normKer (A.quotientToInvariants W)).subtype
      (Representation.Coinvariants.ker (A.ρ.quotientToInvariants W)))) ?_
  apply Subtype.ext
  -- Rewrite the coefficient isos / coefficient norms to their underlying
  -- `infTransCoeffLinearEquiv` / `normToInvariants` forms, then close by the
  -- two-level norm-compatibility lemma.
  simp only [infTransCoeffIso]
  exact (normToInvariants_layer_shift_profinite A V U W hVU hUW
      (x : (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U)).V)).symm

set_option backward.isDefEq.respectTransparency false in
omit [Finite (G ⧸ W)] in
/-- **Homology-level third-isomorphism naturality of `deflationHomology` at a
profinite ambient** (`profinite-cohom-4-1-1-2-3-3-1`).

This is the `[Finite G]`-free analogue of `deflationHomology_thirdIso_naturality`
(finite ambient).  It is the *same* `groupHomology`-level equation — the two routes
`Hₙ((G/V)/(U/V), (A^V)^{U/V}) ⟶ Hₙ(G/W, A^W)` agree, built from `deflationHomology`
on each layer and `groupHomology.map` along the third-isomorphism pair
`(QuotientGroup.quotientQuotientEquivQuotient …).symm` / `infTransCoeffIso …` — but phrased over the
profinite
variable block with `[Finite G]` weakened to
`[Finite (G ⧸ V)] [Finite (G ⧸ U)] [Finite (G ⧸ W)]`.  All Tate/homology objects
in the equation live over the *finite quotient* groups `G/V`, `G/U`, `G/W`, … —
not over `G` — so no `Fintype G` is needed; only the quotient finiteness matters.

The proof (deferred) is the homology-level naturality built from coinflation
naturality (`coinflationHomology`) under the third-isomorphism change of group, the
coefficient-norm compatibility (`coeffNorm`/`normEndo` multiplicativity of
`NormMultiplicativity`/`NormLayerMultiplicativity`), and `groupHomology.map`
functoriality/composition; it mirrors the finite proof
(`profinite-cohom-4-1-1-2-2-1-3-1-1`), dropping `[Finite G]` for the
quotient-finiteness instances. -/
-- blueprint.tex profinite-cohom:def-comp-def (third-iso naturality, homology level,
-- profinite ambient)
-- blueprint.tex profinite-cohom:homology-duality (Θ^{-n-1} ≅ Hₙ)
theorem deflationHomology_thirdIso_naturality_profinite (n : ℕ) [NeZero n] :
    (groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.symm.toMonoidHom
          (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
              ((Rep.quotientToInvariants A V).quotientToInvariants (quotOfQuot V U))
            ≫ (Rep.resFunctor
              (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm.symm.toMonoidHom).map
                (infTransCoeffIso A V U hVU).hom) n)
        ≫ deflationHomology (Rep.quotientToInvariants A U) (quotOfQuot U W) n
        ≫ (groupHomology.map
          (QuotientGroup.quotientQuotientEquivQuotient U W hUW).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient U W hUW).symm
                ((Rep.quotientToInvariants A U).quotientToInvariants (quotOfQuot U W))
              ≫ (Rep.resFunctor
                (QuotientGroup.quotientQuotientEquivQuotient U W hUW).symm.symm.toMonoidHom).map
                  (infTransCoeffIso A U W hUW).hom) n)
      = deflationHomology (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U))
            (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) n
        ≫ (groupHomology.map
            (QuotientGroup.quotientQuotientEquivQuotient (quotOfQuot V U) (quotOfQuot V W)
                (Subgroup.map_mono hUW)).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient (quotOfQuot V U)
              (quotOfQuot V W)
                  (Subgroup.map_mono hUW)).symm
                (((Rep.quotientToInvariants A V).quotientToInvariants
                  (quotOfQuot V U)).quotientToInvariants
                  (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)))
              ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient (quotOfQuot V U)
                (quotOfQuot V W)
                    (Subgroup.map_mono hUW)).symm.symm.toMonoidHom).map
                  (infTransCoeffIso (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
                    (Subgroup.map_mono hUW)).hom) n)
        ≫ (groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V W
          (hVU.trans hUW)).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V W (hVU.trans hUW)).symm
                ((Rep.quotientToInvariants A V).quotientToInvariants (quotOfQuot V W))
              ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient V W
                (hVU.trans hUW)).symm.symm.toMonoidHom).map
                  (infTransCoeffIso A V W (hVU.trans hUW)).hom) n) := by
  rw [deflationHomology_as_map, deflationHomology_as_map,
    ← groupHomology.map_comp, ← groupHomology.map_comp,
    ← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ n
  · ext g
    simp [MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.quotientQuotientEquivQuotient,
      QuotientGroup.quotientQuotientEquivQuotient,
      QuotientGroup.quotientQuotientEquivQuotientAux_mk]
  · -- Coefficient compatibility (Fintype-`G`-free): identical to the finite
    -- proof, calling the `[Finite G]`-free variant
    -- `coeffNorm_thirdIso_naturality_profinite`.
    refine LinearMap.ext fun z => ?_
    exact Subtype.ext (coeffNorm_thirdIso_naturality_profinite A V U W hVU hUW z)

/-- Fintype-`G`-free negative-degree bridge: the raw compatible-pair transport
`tateCohomologyIsoOfCompatiblePair e φ i` descends, under the homology-duality
isos `tateNegIsoHomology` (`Θ^{-n-1} ≅ Hₙ`), to the ordinary `groupHomology.map`
change-of-group functoriality map along `(e.symm, ψ)`.  This is the profinite
analogue of `deflationTransportIso_hom_comp_tateNegIsoHomology`, phrased over the
two *finite* groups `H₁`, `H₂` directly (no ambient `Fintype G` needed); it is the
specialisation of `TateCohomology.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology`
with `tateCohomologyIsoGroupHomology` unfolded to the abbrev `tateNegIsoHomology`. -/
-- blueprint.tex profinite-cohom:homology-duality (Θ^{-n-1} ≅ Hₙ)
private lemma transportIso_hom_comp_tateNegIsoHomology_profinite
    {H₁ H₂ : Type u} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (e : H₁ ≃* H₂) {A' : Rep k H₁} {B' : Rep k H₂}
    (φ : Rep.res e.toMonoidHom B' ≅ A') (i : ℤ) (n : ℕ) (hin : i = -(n + 1)) [NeZero n] :
    (tateCohomologyIsoOfCompatiblePair e φ i).hom
        ≫ (tateNegIsoHomology A' i n hin).hom
      = (tateNegIsoHomology B' i n hin).hom
        ≫ groupHomology.map e.symm.toMonoidHom
            (resSymmResHom e B' ≫ (Rep.resFunctor e.symm.toMonoidHom).map φ.hom) n :=
  tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology e φ i n hin

/-- **Degrees `≤ -2` clause** of the profinite third-isomorphism naturality of
deflation: the chain-level `α_{-i}` structure (homology duality) transported
through the third-isomorphism isos, matched via the Fintype-`G`-free homology
naturality `deflationHomology_thirdIso_naturality_profinite`.  Mirrors the finite
proof `deflation_thirdIso_naturality_neg`, with the transports written as raw
`tateCohomologyIsoOfCompatiblePair` isos and descended by
`transportIso_hom_comp_tateNegIsoHomology_profinite`. -/
-- blueprint.tex profinite-cohom:def-comp-def (degrees ≤ -2 clause, profinite ambient)
theorem deflation_thirdIso_naturality_profinite_neg (i : ℤ) (hi : i ≤ 0) (h2 : i ≤ -2) :
    ThirdIsoNatProfinite A V U W hVU hUW i hi := by
  -- Degree data: `i = -(n+1)` with `n ≥ 1`.
  obtain ⟨n, hmn⟩ : ∃ n : ℕ, i = -((n : ℤ) + 1) :=
    ⟨(-i - 1).toNat, by
      have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
      push_cast [hcast]; omega⟩
  have : NeZero n := ⟨by omega⟩
  unfold ThirdIsoNatProfinite
  -- Replace each `deflation` factor by the homology-duality `deflationTateNeg`
  -- and expand it via `tateNegIsoHomology`.
  rw [deflation_apply_neg (Rep.quotientToInvariants A U) (quotOfQuot U W) i hi n hmn,
      deflation_apply_neg (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U))
        (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) i hi n hmn,
      deflationTateNeg_eq, deflationTateNeg_eq]
  -- Post-compose with the (iso, hence mono) target homology comparison.
  rw [← cancel_mono (tateNegIsoHomology (Rep.quotientToInvariants A W) i n hmn).hom]
  simp only [Category.assoc]
  -- Descend every compatible-pair transport to `groupHomology.map` (final
  -- transports first so their output `tateNegIsoHomology.hom` exposes the inner
  -- transports).
  rw [transportIso_hom_comp_tateNegIsoHomology_profinite
        (QuotientGroup.quotientQuotientEquivQuotient U W hUW).symm
          (infTransCoeffIso A U W hUW) i n hmn,
      transportIso_hom_comp_tateNegIsoHomology_profinite
        (QuotientGroup.quotientQuotientEquivQuotient V W (hVU.trans hUW)).symm
          (infTransCoeffIso A V W (hVU.trans hUW))
        i n hmn,
      reassoc_of% transportIso_hom_comp_tateNegIsoHomology_profinite
        (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
          (infTransCoeffIso A V U hVU) i n hmn,
      reassoc_of% transportIso_hom_comp_tateNegIsoHomology_profinite
        (QuotientGroup.quotientQuotientEquivQuotient (quotOfQuot V U) (quotOfQuot V W)
          (Subgroup.map_mono hUW)).symm
        (infTransCoeffIso (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
          (Subgroup.map_mono hUW)) i n hmn]
  -- Cancel the `tateNegIsoHomology` inverse–hom pairs.
  simp only [Iso.inv_hom_id_assoc]
  -- Peel off the shared leading `tateNegIsoHomology.hom` and apply the
  -- homology-level third-isomorphism naturality.
  congr 1
  exact deflationHomology_thirdIso_naturality_profinite A V U W hVU hUW n

/-- **Third-isomorphism naturality of deflation at a profinite ambient**
(`\label{profinite-cohom:def-comp-def}`, `map_comp` case; support for
`tateProfiniteTransition_comp`, `profinite-cohom-4-1-1-2`).

This is `deflation_thirdIso_naturality` with every `deflationTransportIso A X Y h i`
replaced by its definitional expansion `tateCohomologyIsoOfCompatiblePair
(QuotientGroup.quotientQuotientEquivQuotient X Y h).symm (infTransCoeffIso A X Y h) i` and `[Finite
G]` weakened
to `[Finite (G ⧸ V)] [Finite (G ⧸ U)] [Finite (G ⧸ W)]`, so it can be consumed at
a profinite ambient `G` where `G` is not a `Fintype`. -/
-- blueprint.tex profinite-cohom:def-comp-def (third-isomorphism naturality, profinite ambient)
-- blueprint.tex foundations:inf (Def. 1.15) — third-isomorphism identifications
theorem deflation_thirdIso_naturality_profinite (i : ℤ) (hi : i ≤ 0) :
    (tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient V U hVU).symm
        (infTransCoeffIso A V U hVU) i).hom
        ≫ deflation (Rep.quotientToInvariants A U) (quotOfQuot U W) i hi
        ≫ (tateCohomologyIsoOfCompatiblePair
          (QuotientGroup.quotientQuotientEquivQuotient U W hUW).symm
            (infTransCoeffIso A U W hUW) i).hom
      = deflation (Rep.quotientToInvariants (Rep.quotientToInvariants A V) (quotOfQuot V U))
            (quotOfQuot (quotOfQuot V U) (quotOfQuot V W)) i hi
        ≫ (tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (quotOfQuot V U) (quotOfQuot V W)
              (Subgroup.map_mono hUW)).symm
            (infTransCoeffIso (Rep.quotientToInvariants A V) (quotOfQuot V U) (quotOfQuot V W)
              (Subgroup.map_mono hUW)) i).hom
        ≫ (tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient V W
          (hVU.trans hUW)).symm
            (infTransCoeffIso A V W (hVU.trans hUW)) i).hom := by
  by_cases h0 : i = 0
  · exact deflation_thirdIso_naturality_profinite_zero A V U W hVU hUW i hi h0
  · by_cases h1 : i = -1
    · exact deflation_thirdIso_naturality_profinite_negOne A V U W hVU hUW i hi h1
    · exact deflation_thirdIso_naturality_profinite_neg A V U W hVU hUW i hi (by omega)

end ThirdIsoDeflationNaturalityProfinite

open TateCohomology CategoryTheory

section GroupHomologyDeltaMapNaturality

variable {k : Type u} [CommRing k]

/-- **`(φ, f)`-naturality of the group-homology connecting map.** For a group
homomorphism `f : G →* H`, short exact sequences `S` over `G` and `S'` over `H`,
and a family of coefficient morphisms `φᵢ : S.Xᵢ ⟶ Res(f)(S'.Xᵢ)` that commute
with the maps of `S` and `S'` (`hf`, `hg`), the group-homology connecting map
commutes with the change-of-group maps `groupHomology.map f φᵢ`.

This is the homology-side analogue of `groupCohomology.δ_naturality` for a change
of group.  It is obtained by assembling the family `chainsMap f φᵢ` into a
morphism of short exact sequences of chain complexes and invoking the general
homological-algebra naturality `HomologicalComplex.HomologySequence.δ_naturality`. -/
theorem groupHomology_map_δ_naturality {G H : Type u} [Group G] [Group H]
    (f : G →* H) {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {S' : ShortComplex (Rep k H)} (hS' : S'.ShortExact)
    (φ₁ : S.X₁ ⟶ Rep.res f S'.X₁) (φ₂ : S.X₂ ⟶ Rep.res f S'.X₂)
    (φ₃ : S.X₃ ⟶ Rep.res f S'.X₃)
    (hf : S.f ≫ φ₂ = φ₁ ≫ (Rep.resFunctor f).map S'.f)
    (hg : S.g ≫ φ₃ = φ₂ ≫ (Rep.resFunctor f).map S'.g)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hS i j hij ≫ groupHomology.map f φ₁ j
      = groupHomology.map f φ₃ i ≫ groupHomology.δ hS' i j hij := by
  let Φ : S.map (groupHomology.chainsFunctor k G)
      ⟶ S'.map (groupHomology.chainsFunctor k H) :=
    { τ₁ := groupHomology.chainsMap f φ₁
      τ₂ := groupHomology.chainsMap f φ₂
      τ₃ := groupHomology.chainsMap f φ₃
      comm₁₂ := by
        change groupHomology.chainsMap f φ₁
            ≫ groupHomology.chainsMap (MonoidHom.id H) S'.f
          = groupHomology.chainsMap (MonoidHom.id G) S.f
            ≫ groupHomology.chainsMap f φ₂
        rw [← groupHomology.chainsMap_comp, ← groupHomology.chainsMap_comp]
        refine groupHomology.chainsMap_congr ?_ ?_
        · rw [MonoidHom.id_comp, MonoidHom.comp_id]
        · rw [← hf]; rfl
      comm₂₃ := by
        change groupHomology.chainsMap f φ₂
            ≫ groupHomology.chainsMap (MonoidHom.id H) S'.g
          = groupHomology.chainsMap (MonoidHom.id G) S.g
            ≫ groupHomology.chainsMap f φ₃
        rw [← groupHomology.chainsMap_comp, ← groupHomology.chainsMap_comp]
        refine groupHomology.chainsMap_congr ?_ ?_
        · rw [MonoidHom.id_comp, MonoidHom.comp_id]
        · rw [← hg]; rfl }
  exact HomologicalComplex.HomologySequence.δ_naturality Φ
    (groupHomology.map_chainsFunctor_shortExact hS)
    (groupHomology.map_chainsFunctor_shortExact hS') i j hij

/-- **The compatible-pair group-homology isomorphism commutes with the connecting
map `δ` (forward map).**  For a group isomorphism `e : H₁ ≃* H₂`, a short exact
sequence `S₁` of `Rep k H₁`-modules and its compatible-pair image `S₂` in
`Rep k H₂` (encoded by three component coefficient isomorphisms `φ₁, φ₂, φ₃`
intertwining the restricted maps of `S₂` with those of `S₁`), the compatible-pair
transport `groupHomologyIsoOfCompatiblePair e φ _` commutes with the
group-homology connecting homomorphism `groupHomology.δ` of the two long exact
sequences across one degree (`j + 1 = i`).

This is the group-**homology** analogue of
`TateCohomology.tateCohomologyIsoOfCompatiblePair_δ_naturality`, and the δ-leg
companion of the coefficient-pair naturality
`TateCohomology.groupHomologyIsoOfCompatiblePair_hom_naturality`.  Since the
forward map of `groupHomologyIsoOfCompatiblePair e φ` is the ordinary
change-of-group functoriality map `groupHomology.map e.toMonoidHom φ.inv`
(`groupHomologyIsoOfCompatiblePair_hom`), it reduces to
`groupHomology_map_δ_naturality` for `e.toMonoidHom` and the inverse coefficient
morphisms `φᵢ.inv`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (compatible-pair homology δ-naturality)
theorem groupHomologyIsoOfCompatiblePair_δ_naturality {H₁ H₂ : Type u} [Group H₁]
    [Group H₂] (e : H₁ ≃* H₂)
    {S₁ : ShortComplex (Rep k H₁)} {S₂ : ShortComplex (Rep k H₂)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (φ₁ : Rep.res e.toMonoidHom S₂.X₁ ≅ S₁.X₁)
    (φ₂ : Rep.res e.toMonoidHom S₂.X₂ ≅ S₁.X₂)
    (φ₃ : Rep.res e.toMonoidHom S₂.X₃ ≅ S₁.X₃)
    (h₁₂ : (Rep.resFunctor e.toMonoidHom).map S₂.f ≫ φ₂.hom = φ₁.hom ≫ S₁.f)
    (h₂₃ : (Rep.resFunctor e.toMonoidHom).map S₂.g ≫ φ₃.hom = φ₂.hom ≫ S₁.g)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hS₁ i j hij ≫ (groupHomologyIsoOfCompatiblePair e φ₁ j).hom
      = (groupHomologyIsoOfCompatiblePair e φ₃ i).hom
        ≫ groupHomology.δ hS₂ i j hij := by
  -- Convert the `.hom`-form coefficient squares into the `.inv`-form squares
  -- that `groupHomology_map_δ_naturality` consumes.
  have hf : S₁.f ≫ φ₂.inv = φ₁.inv ≫ (Rep.resFunctor e.toMonoidHom).map S₂.f := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁₂, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hg : S₁.g ≫ φ₃.inv = φ₂.inv ≫ (Rep.resFunctor e.toMonoidHom).map S₂.g := by
    rw [Iso.comp_inv_eq, Category.assoc, h₂₃, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  rw [groupHomologyIsoOfCompatiblePair_hom, groupHomologyIsoOfCompatiblePair_hom]
  exact groupHomology_map_δ_naturality e.toMonoidHom hS₁ hS₂ φ₁.inv φ₂.inv φ₃.inv
    hf hg i j hij

/-- **The compatible-pair group-homology isomorphism commutes with the connecting
map `δ` (inverse map).**  The `.inv` form of
`groupHomologyIsoOfCompatiblePair_δ_naturality`, obtained by iso cancellation
(`Iso.inv_comp_eq`).  This is the shape consumed by the coinvariants
transport-tail per-factor δ-square, whose bridge opens with the compatible-pair
iso `.inv` (`corLayerCoeffHomologyTransport`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (compatible-pair homology δ-naturality)
theorem groupHomologyIsoOfCompatiblePair_inv_δ_naturality {H₁ H₂ : Type u} [Group H₁]
    [Group H₂] (e : H₁ ≃* H₂)
    {S₁ : ShortComplex (Rep k H₁)} {S₂ : ShortComplex (Rep k H₂)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (φ₁ : Rep.res e.toMonoidHom S₂.X₁ ≅ S₁.X₁)
    (φ₂ : Rep.res e.toMonoidHom S₂.X₂ ≅ S₁.X₂)
    (φ₃ : Rep.res e.toMonoidHom S₂.X₃ ≅ S₁.X₃)
    (h₁₂ : (Rep.resFunctor e.toMonoidHom).map S₂.f ≫ φ₂.hom = φ₁.hom ≫ S₁.f)
    (h₂₃ : (Rep.resFunctor e.toMonoidHom).map S₂.g ≫ φ₃.hom = φ₂.hom ≫ S₁.g)
    (i j : ℕ) (hij : j + 1 = i) :
    (groupHomologyIsoOfCompatiblePair e φ₃ i).inv ≫ groupHomology.δ hS₁ i j hij
      = groupHomology.δ hS₂ i j hij
        ≫ (groupHomologyIsoOfCompatiblePair e φ₁ j).inv := by
  have hnat := groupHomologyIsoOfCompatiblePair_δ_naturality e hS₁ hS₂ φ₁ φ₂ φ₃
    h₁₂ h₂₃ i j hij
  rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Naturality of the coinvariant projection `Rep.toCoinvariantsMkQ` in the
coefficient module: for `h : A ⟶ B` in `Rep k G`, the square relating the two
projections to the `U`-coinvariants commutes (`mk (h a) = (h_U)(mk a)`), read as
a `G`-map via restriction along `G ↠ G/U`. -/
theorem toCoinvariantsMkQ_naturality {G : Type u} [Group G] (U : Subgroup G) [U.Normal]
    {A B : Rep k G} (h : A ⟶ B) :
    h ≫ Rep.toCoinvariantsMkQ B U
      = Rep.toCoinvariantsMkQ A U
        ≫ (Rep.resFunctor (QuotientGroup.mk' U)).map
            ((Rep.quotientToCoinvariantsFunctor (k := k) U).map h) := by
  apply Rep.hom_ext
  ext x
  rfl

/-- **δ-compatibility of coinflation on group homology.**

For a short exact sequence `X : 0 → X₁ → X₂ → X₃ → 0` of `Rep k G`-modules whose
coinvariants sequence `X_U` (image under `Rep.quotientToCoinvariantsFunctor`) is
still short exact, the group-homology connecting map `groupHomology.δ`
(`Hᵢ(G, X₃) ⟶ Hⱼ(G, X₁)`) commutes with coinflation
`coinflationHomology` (= `groupHomology.coinfNatTrans U`):

  `coinf ≫ δ' = δ ≫ coinf`.

This is the homology-side naturality of the connecting map with respect to the
change-of-group coinflation `G ↠ G/U`, `A ↠ A_U`.  Unlike `TateCohomology.δ_naturality`
(naturality over a *fixed* group) it crosses groups `G ⇝ G/U`, so it is obtained
from the general change-of-group connecting-map naturality
`groupHomology_map_δ_naturality` for the homomorphism `mk' U` and the coefficient
family `toCoinvariantsMkQ`, whose naturality is `toCoinvariantsMkQ_naturality`. -/
-- blueprint.tex profinite-cohom:deflation (δ-compatibility of coinflation on homology)
lemma coinflationHomology_comp_δ {G : Type u} [Group G] (U : Subgroup G) [U.Normal]
    {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    [(Rep.quotientToCoinvariantsFunctor (k := k) U).PreservesZeroMorphisms]
    (hX' : (X.map (Rep.quotientToCoinvariantsFunctor (k := k) U)).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    coinflationHomology X.X₃ U i ≫ groupHomology.δ hX' i j hij
      = groupHomology.δ hX i j hij ≫ coinflationHomology X.X₁ U j := by
  rw [coinflationHomology_eq, coinflationHomology_eq]
  exact (groupHomology_map_δ_naturality (QuotientGroup.mk' U) hX hX'
    (Rep.toCoinvariantsMkQ X.X₁ U) (Rep.toCoinvariantsMkQ X.X₂ U) (Rep.toCoinvariantsMkQ X.X₃ U)
    (toCoinvariantsMkQ_naturality U X.f) (toCoinvariantsMkQ_naturality U X.g) i j hij).symm

end GroupHomologyDeltaMapNaturality

section DeflationCoeff

/-!
## The deflation coefficient morphism `deflCoeff` and its homology identification

Single source of truth for the combined change-of-group coefficient morphism
`deflCoeff A U = coinf ≫ (N_U)_*` and the identification of `deflationHomology`
with `groupHomology.map (mk' U) (deflCoeff A U)`.  Both are consumed downstream by
`HomologyDualityChainIso.lean` (chain-level deflation) as well as by the Tate-δ
deflation naturality below, so they live here in the upstream file.
-/

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
  (U : Subgroup G) [U.Normal] [Finite U]

/-- **Combined coefficient morphism** of deflation (`profinite-cohom:deflation-chain`):
the composite `A → A_U → A^U` of the coinvariant projection
(`Rep.toCoinvariantsMkQ`) with the coefficient norm `N_U : A_U → A^U`
(`coeffNorm`), read as a `G`-map via restriction along `G ↠ G/U`.  On an
underlying vector it is the norm endomorphism `N_U = ∑_{τ ∈ U} ρ(τ)`
(`deflCoeff_hom_apply`).  This is the single change-of-group coefficient map out
of which `deflationHomology` is `groupHomology.map (mk' U)` (see
`deflationHomology_eq_map`). -/
-- blueprint.tex profinite-cohom:deflation-chain (coefficient map of coinf ≫ (N_U)_*)
noncomputable def deflCoeff : A ⟶ Rep.res (QuotientGroup.mk' U) (Rep.quotientToInvariants A U) :=
  Rep.toCoinvariantsMkQ A U ≫ (Rep.resFunctor (QuotientGroup.mk' U)).map (coeffNorm A U)

@[simp]
lemma deflCoeff_hom_apply (a : A.V) :
    (((deflCoeff A U).hom.toLinearMap a : (Rep.quotientToInvariants A U).V) : A.V) =
      normEndo A U a := by
  simp only [deflCoeff]
  rfl

variable [Finite G]

omit [Finite G] in
/-- **`deflationHomology` as a single change-of-group map** along `mk' U` with
coefficient morphism `deflCoeff` (fusing coinflation and the coefficient norm via
`groupHomology.map_comp`, `deflationHomology_as_map`). -/
-- blueprint.tex profinite-cohom:deflation-chain (deflationHomology = map (mk' U) deflCoeff)
lemma deflationHomology_eq_map (m : ℕ) :
    deflationHomology A U m
      = groupHomology.map (QuotientGroup.mk' U) (deflCoeff A U) m := by
  rw [deflationHomology_as_map]
  exact groupHomology.map_congr (MonoidHom.id_comp _) rfl m

end DeflationCoeff

section TateHomologyDelta

/-!
## The Tate connecting map `TateCohomology.δ` at degrees `-2 / -1` as a homology connecting map

This is the *coefficient-level* (constant finite group `G`) bridge required by the
degree `i = -2` clause of the Tate-δ deflation naturality square
(`tateδ_comp_deflation_negTwo`, task `profinite-cohom-5-2-1-1-1-2`).  It says that
the Tate connecting map `TateCohomology.δ hT (-2) : Ĥ⁻²(G, T.X₃) ⟶ Ĥ⁻¹(G, T.X₁)`,
conjugated through the homology-duality presentations
`tateNegIsoHomology T.X₃ (-2) 1 _` (`Θ⁻² ≅ H₁`) on the source and
`modifiedHomologyZeroIsoTateNegOne T.X₁` (`Ĥ₀ ≅ Θ⁻¹`) on the target, refines the
`groupHomology` long-exact-sequence connecting map `groupHomology.δ hT 1 0`
(`H₁(G, T.X₃) ⟶ H₀(G, T.X₁)`).

Because the boundary of the Tate LES in degree `-1` is the *modified* homology
`Ĥ₀ = {}_{N}A / I A` — the norm kernel modulo the augmentation submodule — rather
than the full coinvariants `H₀ = A / I A`, the identification is stated with the
natural mono `modifiedHomologyZeroToHomologyZero` (`{}_{N}A / I A ↪ A / I A ≅ H₀`)
applied to the target: the Tate connecting map lands in the norm-kernel quotient,
and postcomposing with this inclusion recovers the ordinary homology connecting
map.
-/

variable {k : Type u} [CommRing k]
variable {G : Type u} [Group G] [Finite G]

/-- The natural map `Ĥ₀(G, A) = {}_{N_G}A / I_G A ⟶ A_G = H₀(G, A)` induced by the
inclusion of the norm kernel `{}_{N_G}A ↪ A`: since the augmentation submodule
`I_G A = Coinvariants.ker` sits inside the norm kernel
(`coinvariantsKer_le_normKer`) and is exactly the submodule quotiented out on the
source (by definition `comap`), the inclusion descends to the quotients.  This is
the monomorphism through which the boundary of the negative Tate LES
(`{}_{N_G}A / I_G A`) refines the full homology connecting map (`A_G`). -/
-- blueprint.tex profinite-cohom:homology-duality (Ĥ₀ = {}_{N}A / I A ↪ A_G = H₀)
noncomputable def modifiedHomologyZeroToHomologyZero (A : Rep k G) :
    modifiedHomologyZero A ⟶ groupHomology A 0 :=
  ModuleCat.ofHom
      (Submodule.mapQ _ (Representation.Coinvariants.ker A.ρ) (normKer A).subtype le_rfl)
    ≫ (groupHomology.H0Iso A).inv

-- A transparent composite of named maps (`ofHom (mapQ …) ≫ H0Iso.inv`): exposed at `.implicit` so
-- its element-level API lemma below re-checks without unfolding a plain `def` of ours.
attribute [implicit_reducible] modifiedHomologyZeroToHomologyZero

/-- Value of the natural mono `modifiedHomologyZeroToHomologyZero` on a
norm-kernel class `mk c`: it is the class `H0π A (c : A.V)` of the underlying
vector in `H₀(G, A)` under Mathlib's quotient map `groupHomology.H0π`.  (Here
`groupHomology.H0Iso = groupHomology.H0Iso` and `Submodule.Quotient.mk (c : A.V)` is
`(coinvariantsMk k G).app A (c : A.V)` definitionally, so this is precisely
`coinvariantsMk_comp_H0Iso_inv`.) -/
-- blueprint.tex profinite-cohom:homology-duality (Ĥ₀ ↪ H₀ on a norm-kernel class)
lemma modifiedHomologyZeroToHomologyZero_mk (A : Rep k G) (c : normKer A) :
    (modifiedHomologyZeroToHomologyZero A).hom (Submodule.Quotient.mk c)
      = (groupHomology.H0π A).hom (c : A.V) := by
  simp only [modifiedHomologyZeroToHomologyZero]
  exact groupHomology.coinvariantsMk_comp_H0Iso_inv_apply A (c : A.V)

/-- The natural map `Ĥ₀(G, A) = {}_{N_G}A / I_G A ↪ A_G = H₀(G, A)` is a
monomorphism: it is the isomorphism `groupHomology.H0Iso.inv` precomposed with the
descent of the norm-kernel inclusion, which is injective because the submodule
quotiented out on the source (`comap (normKer A).subtype (I_G A)`) is exactly the
preimage of `I_G A`.  This is the mono through which the degree-`(-1)` boundary
`{}_{N_G}A / I_G A` of the Tate LES refines the ordinary homology `H₀ = A_G`;
it is what lets the degree `i = -2` Tate-δ deflation square be closed by
`cancel_mono`. -/
-- blueprint.tex profinite-cohom:homology-duality (Ĥ₀ ↪ H₀ is mono)
instance modifiedHomologyZeroToHomologyZero_mono (A : Rep k G) :
    Mono (modifiedHomologyZeroToHomologyZero A) := by
  rw [modifiedHomologyZeroToHomologyZero]
  apply mono_comp'
  · rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [ModuleCat.ofHom_apply, ModuleCat.ofHom_apply, Submodule.mapQ_apply, Submodule.mapQ_apply,
      Submodule.Quotient.eq] at hxy
    dsimp only [modifiedHomologyZero]
    rw [Submodule.Quotient.eq, Submodule.mem_comap, map_sub]
    exact hxy
  · exact inferInstanceAs (Mono (groupHomology.H0Iso A).inv)

/-- **Coefficient-level naturality of the modified→full `H₀` mono w.r.t. the
degree-`0` deflation** (`\label{profinite-cohom:deflation}`,
`\label{profinite-cohom:homology-duality}`).

For a finite group `G`, a normal `U : Subgroup G` with `[Finite U]`, and
`A : Rep k G`, the modified deflation `mapQ (coeffNormNormKer A U)` (the map on
`{}_{N}A / I A` induced by the coefficient norm `N_U`) followed by the natural
mono `modifiedHomologyZeroToHomologyZero (Rep.quotientToInvariants A U)` into full `H₀ = A^U_{G/U}`
equals the mono into full `H₀ = A_G` followed by the ordinary homology deflation
`deflationHomology A U 0`.

This is the missing coefficient-level (no-δ) ingredient letting the degree
`i = -2` clause of the Tate-δ deflation naturality square cross from the *modified*
homology quotient `{}_{N}A / I A` (where `deflationTateNegOne` lives, as
`mapQ (coeffNormNormKer …)`) to *full* homology `H₀`.

Proof: fold `deflationHomology A U 0` to a single change-of-group map
`groupHomology.map (mk' U) (deflCoeff A U) 0` (`deflationHomology_eq_map`), then
evaluate on a norm-kernel class `mk c`.  Both sides reduce, via
`modifiedHomologyZeroToHomologyZero_mk` and the naturality of `H0π`
(`groupHomology.H0π_comp_map`), to `H0π (Rep.quotientToInvariants A U) (N_U c)`. -/
-- blueprint.tex profinite-cohom:deflation (H₀ mono naturality w.r.t. degree-0 deflation)
theorem modifiedHomologyZeroToHomologyZero_comp_deflationHomology
    (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite U] :
    ModuleCat.ofHom (Submodule.mapQ _ _ (coeffNormNormKer A U)
        (coeffNormNormKer_augmentation_le A U))
      ≫ modifiedHomologyZeroToHomologyZero (Rep.quotientToInvariants A U)
      = modifiedHomologyZeroToHomologyZero A ≫ deflationHomology A U 0 := by
  rw [deflationHomology_eq_map]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  -- Distribute both composites elementwise (defeq: `mapQ (mk c) = mk (f c)`).
  change (modifiedHomologyZeroToHomologyZero (Rep.quotientToInvariants A U)).hom
      (Submodule.Quotient.mk (coeffNormNormKer A U c))
    = (groupHomology.map (QuotientGroup.mk' U) (deflCoeff A U) 0).hom
        ((modifiedHomologyZeroToHomologyZero A).hom (Submodule.Quotient.mk c))
  -- Both inner vectors are the coefficient norm `N_U c` in `A^U = (Rep.quotientToInvariants A U).V`
  -- (`coeffNormNormKer` and `deflCoeff` both act as `normToInvariants`), so the
  -- two `H0π`-classes coincide.
  rw [modifiedHomologyZeroToHomologyZero_mk (Rep.quotientToInvariants A U) (coeffNormNormKer A U c),
    modifiedHomologyZeroToHomologyZero_mk A c, groupHomology.H0π_comp_map_apply]
  rfl

/-- **Seam element-characterization of `modifiedHomologyZeroToHomologyZero`.**

The natural mono `Ĥ₀(G, A) = {}_{N_G}A / I_G A ⟶ A_G = H₀(G, A)` acts, on the
class of a norm-kernel element `x ∈ {}_{N_G}A`, by re-expanding the norm-kernel
quotient to the full coinvariants: it sends `[x]` to `(groupHomology.H0Iso A).inv`
applied to the coinvariant class `[x.1]` of the underlying element `x.1 ∈ A`.

This is the concrete `[ā] ↦ [a]` description of the seam refinement map used in
the negative Tate-δ ↔ groupHomology-δ bridge: the augmentation submodule
`I_G A = Coinvariants.ker` sits inside `{}_{N_G}A` (`coinvariantsKer_le_normKer`)
and is exactly what is quotiented out on both sides, so the inclusion of cycles
`{}_{N_G}A ↪ A` descends to `A/I_G A = A_G`.  Reusable in the assembly task
`profinite-cohom-5-2-1-1-1-2-2-1-3`. -/
-- blueprint.tex profinite-cohom:homology-duality (seam Ĥ₀ ↪ H₀, [ā] ↦ [a])
theorem modifiedHomologyZeroToHomologyZero_hom_mk (A : Rep k G) (x : normKer A) :
    (modifiedHomologyZeroToHomologyZero A).hom (Submodule.Quotient.mk x)
      = (groupHomology.H0Iso A).inv.hom (Representation.Coinvariants.mk A.ρ x.1) := by
  rfl

/-- **The seam refinement map `Θ⁻¹`-slice homology `⟶ H₀`.**

The degree-`(-1)` slice of the Tate complex is `normShortComplex A`
(`tateComplexScNegOneIso`, whose outgoing differential is the Tate norm `N_G`),
so the tateComplex snake target at degree `-1` is the *homology* of
`normShortComplex A`.  This is the composite carrying that homology, first to the
modified homology `Ĥ₀ = {}_{N_G}A / I_G A`
(`modifiedHomologyZeroIsoNormShortComplexH`), then into the full coinvariants
`H₀ = A_G` via the natural mono `modifiedHomologyZeroToHomologyZero`.  It is the
target-side (seam) half of the negative Tate-δ ↔ groupHomology-δ bridge
`tateNegTwo_tateδ_conj_eq_homologyδ`. -/
-- blueprint.tex profinite-cohom:homology-duality (seam: (Θ⁻¹ slice)-homology ⟶ H₀)
noncomputable def normShortComplexHomologyToHomologyZero (A : Rep k G) :
    (normShortComplex A).homology ⟶ groupHomology A 0 :=
  (normShortComplex A).moduleCatHomologyIso.hom
    ≫ (modifiedHomologyZeroIsoNormShortComplexH A).inv
    ≫ modifiedHomologyZeroToHomologyZero A

-- A composite of three named maps: a transparent wrapper, declared `implicit_reducible`
-- (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
attribute [implicit_reducible] normShortComplexHomologyToHomologyZero

/-- **Element characterization of the seam refinement map.**

The seam map `normShortComplexHomologyToHomologyZero` sends the homology class
`homologyπ` of a norm-kernel cycle `x ∈ {}_{N_G}A` (a cycle of `normShortComplex`,
i.e. an element of `ker N_G`, transported through the concrete-cycles iso
`moduleCatCyclesIso`) to the ordinary coinvariant class `H0π x.1` of its
underlying vector `x.1 ∈ A`.  This is the `[a] ↦ [a]` re-expansion of the
norm-kernel quotient `{}_{N_G}A / I_G A` to the full coinvariants `A / I_G A =
A_G`, on cycle representatives.  The chase uses `moduleCatCyclesIso_inv_π`
(homology class of a cycle ↔ its `moduleCatLeftHomologyData.π`-image) together
with `modifiedHomologyZeroToHomologyZero_mk`.  Reusable in the assembly task
`profinite-cohom-5-2-1-1-1-2-2-1-3`, which transports the tate snake output to a
`normShortComplex` cycle via `tateComplexScNegOneIso` / `homologyIsoSc'`. -/
-- blueprint.tex profinite-cohom:homology-duality (seam map on a norm-kernel cycle, [a] ↦ [a])
theorem normShortComplexHomologyToHomologyZero_homologyπ (A : Rep k G) (x : normKer A) :
    (normShortComplexHomologyToHomologyZero A).hom
        ((normShortComplex A).homologyπ.hom
          ((normShortComplex A).moduleCatCyclesIso.inv.hom x))
      = (groupHomology.H0π A).hom x.1 := by
  rw [normShortComplexHomologyToHomologyZero]
  have hmor : (normShortComplex A).moduleCatCyclesIso.inv ≫ (normShortComplex A).homologyπ
        ≫ (normShortComplex A).moduleCatHomologyIso.hom
      = (normShortComplex A).moduleCatLeftHomologyData.π := by
    rw [ShortComplex.moduleCatCyclesIso_inv_π_assoc]; simp
  have hx : (normShortComplex A).moduleCatHomologyIso.hom.hom
      ((normShortComplex A).homologyπ.hom
        ((normShortComplex A).moduleCatCyclesIso.inv.hom x))
      = (normShortComplex A).moduleCatLeftHomologyData.π.hom x := by
    rw [← hmor]; rfl
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hx]
  rw [show (modifiedHomologyZeroIsoNormShortComplexH A).inv.hom
        ((normShortComplex A).moduleCatLeftHomologyData.π.hom x)
        = Submodule.Quotient.mk x from rfl]
  exact modifiedHomologyZeroToHomologyZero_mk A x

attribute [local implicit_reducible] HomologicalComplex.homologyFunctor tateCohomologyFunctor tateComplexFunctor in
/-- **Seam factorization of the negative Tate-δ target composite.**

The composite `(modifiedHomologyZeroIsoTateNegOne A).inv ≫
modifiedHomologyZeroToHomologyZero A` — the target-side half of the bridge
`tateNegTwo_tateδ_conj_eq_homologyδ`, carrying `Θ⁻¹(G, A)` (Tate cohomology in
degree `-1`) into full homology `H₀ = A_G` — factors, through the tate-complex
degree-`(-1)` slice iso `homologyIsoSc'` and the norm short-complex
identification `tateComplexScNegOneIso`, as the seam refinement map
`normShortComplexHomologyToHomologyZero`.  This is a pure unfolding of
`modifiedHomologyZeroIsoTateNegOne`; combined with
`normShortComplexHomologyToHomologyZero_homologyπ` it reduces the seam step of the
negative bridge to a cycle-representative computation, isolating the remaining
tate-snake-output ↦ `normShortComplex`-cycle chase for the assembly task
`profinite-cohom-5-2-1-1-1-2-2-1-3`. -/
-- blueprint.tex profinite-cohom:tate-les (negative bridge target composite factorization)
theorem modifiedHomologyZeroIsoTateNegOne_inv_comp_modifiedHomologyZeroToHomologyZero
    (A : Rep k G) :
    (modifiedHomologyZeroIsoTateNegOne A).inv ≫ modifiedHomologyZeroToHomologyZero A
      = ((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).hom
          ≫ (ShortComplex.homologyMapIso (tateComplexScNegOneIso A)).hom
          ≫ normShortComplexHomologyToHomologyZero A := by
  rw [normShortComplexHomologyToHomologyZero, modifiedHomologyZeroIsoTateNegOne]
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc]

/-! ### Target-row seam maps of the negative-seam `SnakeInput.Hom`

These are the genuinely-new seam building blocks needed for the negative-seam
`SnakeInput.Hom` of task `profinite-cohom-5-2-1-1-1-2-2-1-3-1-1`, whose assembly
(task `...-3-1-1-2`) glues them into a morphism of `ShortComplex.SnakeInput`s and
feeds `ShortComplex.SnakeInput.naturality_δ` to produce the parent `...-3-1`
equation.

**Direction (resolved).** The natural degreewise-identity chain map is a chain map
only `full-tate ⟶ restricted-tate`: the restricted complex
`(tateComplex A).restriction (embeddingUpIntLE (-1))` (over `ComplexShape.down ℕ`)
truncates the outgoing norm-out differential at target degree, so `id` on objects
is a chain map that *forgets* that differential; the reverse would require
`N_G = 0`.  Hence the whole `SnakeInput.Hom` is `snakeInput hT ⟶ snakeInput hR`
(full ⟶ restricted), and the target-row seam maps below go
`(full-tate cycles/homology at `-1`) ⟶ (restricted-tate cycles/homology at down-ℕ `0`)`.

Concretely, at the snake **target** degree:
* full-tate cycles at `-1` is `ker N_G` (the degree-`(-1)` slice `normShortComplex`
  has outgoing differential `N_G`);
* restricted-tate cycles at down-ℕ `0` is the **whole** `X_{-1}` (degree `0` has no
  successor in `down ℕ`, so `iCycles 0` is an iso, `ChainComplex.cycles₀Iso`).
The comparison is therefore the natural inclusion `ker N_G ↪ X_{-1}` — a mono, not
an iso — realized as `iCycles (-1)` followed by the restriction/`cycles₀Iso`
transpositions. -/

open ComplexShape in
/-- **Cycles seam map at the snake target** (`f₂` core of the negative-seam
`SnakeInput.Hom`).  With `e := embeddingUpIntLE (-1)` (so `e.f 0 = -1`), this is the
comparison from the full-tate cycles at `-1` (which is `ker N_G`) to the
restricted-tate cycles at down-ℕ `0` (which is the whole `X_{-1}`): the natural
inclusion `ker N_G ↪ X_{-1}`, realized as `iCycles (-1)` (the inclusion of cycles
into `X_{-1}`) followed by the restriction transposition
`(restrictionXIso e _).inv : X_{-1} ⟶ (restriction).X 0` and the inverse of the
cycles-are-everything iso `(cycles₀Iso).inv : (restriction).X 0 ⟶ (restriction).cycles 0`.
It is a monomorphism (composite of the mono `iCycles` with two isos). -/
-- blueprint.tex profinite-cohom:tate-les (target-row cycles seam ker N_G ↪ X_{-1})
noncomputable def tateCyclesSeamTarget (A : Rep k G) :
    (tateComplex A).cycles (-1) ⟶
      ((tateComplex A).restriction (ComplexShape.embeddingUpIntLE (-1))).cycles 0 :=
  (tateComplex A).iCycles (-1)
    ≫ ((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
        (by simp)).inv
    ≫ (ChainComplex.cycles₀Iso
        ((tateComplex A).restriction (ComplexShape.embeddingUpIntLE (-1)))).inv

/-- The cycles seam map `tateCyclesSeamTarget` is a monomorphism: it is
`iCycles (-1)` (always a mono) followed by two isomorphisms. -/
instance tateCyclesSeamTarget_mono (A : Rep k G) : Mono (tateCyclesSeamTarget A) := by
  rw [tateCyclesSeamTarget]
  infer_instance

/-- **Cycles X₁-identification of the seam target map.**

The cycles seam map `tateCyclesSeamTarget A`, followed by the *target*
presentation of the restricted-tate cycles at down-ℕ `0` as `X_{-1}`
(`cycles₀Iso` then `restrictionXIso`) and the norm short-complex identification
of the degree-`(-1)` slice's middle object (`tateComplexScNegOneIso`'s `τ₂`,
i.e. `chainsIso₀`, sending `X_{-1}` to `A`), coincides with the *cycle-level
seam*: the full-tate cycles at `-1` presented as `ker N_G`
(`cyclesIsoSc'` then `cyclesMap tateComplexScNegOneIso` then `moduleCatCyclesIso`),
followed by the norm-kernel inclusion `ker N_G ↪ A`
(`moduleCatLeftHomologyData.i`).

In other words, once both ends are transported to the concrete descriptions,
`tateCyclesSeamTarget A` *is* the inclusion `ker N_G ↪ X_{-1}`.  This is the
`f₂.τ₁` slice the assembly task `...-3-1-1-2` consumes as the `X₁` comm-square
input.  Proof: on the target side the two presentation isos cancel the two isos
inside `tateCyclesSeamTarget`, leaving `iCycles (-1)`; on the source side
`ShortComplex.cyclesMap_i` and `HomologicalComplex.cyclesIsoSc'_hom_iCycles`
rewrite the ker-`N_G` inclusion to the same `iCycles (-1) ≫ τ₂`. -/
-- blueprint.tex profinite-cohom:tate-les (cycles seam X₁-identification, ker N_G ↪ X_{-1})
theorem tateCyclesSeamTarget_target_pres (A : Rep k G) :
    tateCyclesSeamTarget A
        ≫ (ChainComplex.cycles₀Iso
            ((tateComplex A).restriction (ComplexShape.embeddingUpIntLE (-1)))).hom
        ≫ ((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
            (show (ComplexShape.embeddingUpIntLE (-1)).f 0 = -1 by simp)).hom
        ≫ (tateComplexScNegOneIso A).hom.τ₂
      = ((tateComplex A).cyclesIsoSc' (-2) (-1) 0 (by simp) (by simp)).hom
          ≫ ShortComplex.cyclesMap (tateComplexScNegOneIso A).hom
          ≫ (normShortComplex A).moduleCatCyclesIso.hom
          ≫ (normShortComplex A).moduleCatLeftHomologyData.i := by
  rw [tateCyclesSeamTarget]
  -- Source side: `moduleCatCyclesIso.hom ≫ i = iCycles`, then `cyclesMap_i`,
  -- then `cyclesIsoSc'_hom_iCycles`; target side: cancel the presentation isos
  -- against the two isos in the def.  All the required lemmas are `@[simp]`.
  simp only [Category.assoc, Iso.inv_hom_id_assoc,
    ShortComplex.moduleCatCyclesIso_hom_i,
    ShortComplex.cyclesMap_i,
    HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]

open ComplexShape in
/-- **Seam boundary vanishing at the snake target.**  The incoming full-tate
differential `X_{-2} ⟶ cycles_{-1}` (`toCycles (-2) (-1)`), pushed through the
cycles seam `tateCyclesSeamTarget A` into the restricted-tate cycles at down-ℕ `0`,
lands in the image of the restricted incoming differential `toCycles 1 0` (the
norm-out differential `-2 → -1` is preserved by the restriction, so full-tate
boundaries map to restricted-tate boundaries).  Concretely, this composite equals
`(restrictionXIso (e.f 1 = -2)).inv ≫ (restriction).toCycles 1 0`. -/
-- blueprint.tex profinite-cohom:tate-les (target-row seam sends boundaries to boundaries)
theorem toCycles_comp_tateCyclesSeamTarget (A : Rep k G) :
    (tateComplex A).toCycles (-2) (-1) ≫ tateCyclesSeamTarget A
      = ((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
            (show (ComplexShape.embeddingUpIntLE (-1)).f 1 = -2 by simp)).inv
        ≫ ((tateComplex A).restriction (ComplexShape.embeddingUpIntLE (-1))).toCycles 1 0 := by
  rw [tateCyclesSeamTarget, ← cancel_mono
    (((tateComplex A).restriction (ComplexShape.embeddingUpIntLE (-1))).iCycles 0)]
  simp only [Category.assoc, HomologicalComplex.toCycles_i]
  rw [ChainComplex.cycles₀Iso]
  simp only [HomologicalComplex.iCyclesIso_inv_hom_id, Category.comp_id,
    HomologicalComplex.restriction_d_eq _ _
      (show (ComplexShape.embeddingUpIntLE (-1)).f 1 = -2 by simp)
      (show (ComplexShape.embeddingUpIntLE (-1)).f 0 = -1 by simp)]
  simp

open ComplexShape in
/-- **The `comm₁₂` inter-row glue of the negative-seam `SnakeInput.Hom`** — the
opcycles→cycles seam square, mirroring Mathlib's
`restrictionOpcyclesIso_hom_opcyclesToCycles` (which supplies `comm₁₂` in the
reference `restrictionShortExact_δ_restrictionHomologyIso`).  On the full-tate
side `opcyclesToCycles (-2) (-1)` maps into the cycles seam `tateCyclesSeamTarget A`;
on the restricted side the in-range opcycles restriction iso (`.inv`, for the
full ⟶ restricted direction) at source degree `-2` composes with the
restricted-tate `opcyclesToCycles 1 0`.  This is exactly the equality of the two
composites `f₁.τ ≫ (v₁₂ target)` and `(v₁₂ source) ≫ f₂.τ` that becomes the
`comm₁₂` field once instantiated at `A = S.X₁, S.X₂, S.X₃`.

Proof: `cancel_epi (pOpcycles (-2))` / `cancel_mono ((restriction).iCycles 0)`
reduce both sides to the differential identity `restrictionXIso.inv ≫
(restriction).d 1 0`, using `pOpcycles_restrictionOpcyclesIso_inv`,
`pOpcycles_opcyclesToCycles(_iCycles)`, `toCycles_comp_tateCyclesSeamTarget` and
`toCycles_i` — the seam analogue of `toCycles_comp_tateCyclesSeamTarget`. -/
-- blueprint.tex profinite-cohom:tate-les (negative-seam SnakeInput.Hom comm₁₂
-- opcyclesToCycles seam)
theorem opcyclesToCycles_comp_tateCyclesSeamTarget (A : Rep k G) :
    ((tateComplex A).restrictionOpcyclesIso (ComplexShape.embeddingUpIntLE (-1)) 2 1
          (show (ComplexShape.down ℕ).prev 1 = 2 by simp)
          (show (ComplexShape.embeddingUpIntLE (-1)).f 2 = -3 by simp)
          (show (ComplexShape.embeddingUpIntLE (-1)).f 1 = -2 by simp)
          (show (ComplexShape.up ℤ).prev (-2) = -3 by simp)).inv
        ≫ ((tateComplex A).restriction (ComplexShape.embeddingUpIntLE (-1))).opcyclesToCycles 1 0
      = (tateComplex A).opcyclesToCycles (-2) (-1) ≫ tateCyclesSeamTarget A := by
  rw [← cancel_epi ((tateComplex A).pOpcycles (-2)),
    ← cancel_mono (((tateComplex A).restriction
      (ComplexShape.embeddingUpIntLE (-1))).iCycles 0)]
  simp only [Category.assoc]
  rw [HomologicalComplex.pOpcycles_restrictionOpcyclesIso_inv_assoc,
    HomologicalComplex.pOpcycles_opcyclesToCycles_iCycles,
    HomologicalComplex.pOpcycles_opcyclesToCycles_assoc,
    reassoc_of% toCycles_comp_tateCyclesSeamTarget,
    HomologicalComplex.toCycles_i]

open ComplexShape in
/-- **Homology seam map at the snake target** (`f₃` core of the negative-seam
`SnakeInput.Hom`).  This is the map on homology induced by the cycles seam
`tateCyclesSeamTarget A`, descending through `homologyπ`: it carries the full-tate
homology `Ĥ₀ = Θ⁻¹(G,A)` at degree `-1` into the restricted-tate homology `H₀ = A_G`
at down-ℕ `0`.  There is no cross-shape chain map (and `homology 0` of the
restricted `ChainComplex ℕ` is not trivial, so `homologyMap` is unavailable), so it
is built as the descent of `tateCyclesSeamTarget A ≫ (restriction).homologyπ 0`
through the cokernel presentation `homologyIsCokernel` of `(tateComplex A).homology (-1)`,
using `toCycles_comp_tateCyclesSeamTarget` (boundaries ↦ boundaries) to kill the
incoming differential. -/
-- blueprint.tex profinite-cohom:tate-les (target-row homology seam Ĥ₀ ↪ H₀)
noncomputable def tateHomologySeamTarget (A : Rep k G) :
    (tateComplex A).homology (-1) ⟶
      ((tateComplex A).restriction (ComplexShape.embeddingUpIntLE (-1))).homology 0 :=
  ((tateComplex A).homologyIsCokernel (-2) (-1)
      (show (ComplexShape.up ℤ).prev (-1) = -2 by simp)).desc
    (Limits.CokernelCofork.ofπ
      (tateCyclesSeamTarget A ≫
        ((tateComplex A).restriction (ComplexShape.embeddingUpIntLE (-1))).homologyπ 0)
      (by
        rw [reassoc_of% toCycles_comp_tateCyclesSeamTarget,
          HomologicalComplex.toCycles_comp_homologyπ, Limits.comp_zero]))

@[reassoc (attr := simp)]
lemma homologyπ_comp_tateHomologySeamTarget (A : Rep k G) :
    (tateComplex A).homologyπ (-1) ≫ tateHomologySeamTarget A
      = tateCyclesSeamTarget A ≫
        ((tateComplex A).restriction (ComplexShape.embeddingUpIntLE (-1))).homologyπ 0 := by
  rw [tateHomologySeamTarget]
  exact Limits.Cofork.IsColimit.π_desc
    ((tateComplex A).homologyIsCokernel (-2) (-1)
      (show (ComplexShape.up ℤ).prev (-1) = -2 by simp))

set_option backward.isDefEq.respectTransparency false in
open ComplexShape in
/-- **Homology X₁-identification of the seam target map** (`f₃.τ₁` slice of the
negative-seam `SnakeInput.Hom`).  Postcomposing the homology seam
`tateHomologySeamTarget A` with `homologyMap restrictionLEIso.hom 0` — the
genuine iso `(restriction).homology 0 ≅ (inhomogeneousChains A).homology 0 =
homology A 0` coming from `CochainComplex.ConnectData.restrictionLEIso` (which
identifies the restricted-tate complex with the inhomogeneous chains in degrees
`≤ -1`, hence at down-ℕ degree `0`) — recovers the already-landed seam refinement
map `normShortComplexHomologyToHomologyZero A`, transported to the full-tate
degree-`(-1)` homology through `homologyIsoSc'` and `tateComplexScNegOneIso`.

This is the homology-level analogue of the cycles X₁-identification
`tateCyclesSeamTarget_target_pres`, and is exactly the `f₃.τ₁` comm-square input
the assembly task `...-3-1-1-2` consumes.  The proof cancels the epi
`homologyπ (-1)` and reduces both sides to cycle representatives: the LHS through
`homologyπ_comp_tateHomologySeamTarget` and `homologyπ_naturality`, the RHS
through `π_homologyIsoSc'_hom`, `homologyπ_naturality`, and the cycle
characterization `normShortComplexHomologyToHomologyZero_homologyπ`; the two
cycle-level composites are then identified by `tateCyclesSeamTarget_target_pres`. -/
-- blueprint.tex profinite-cohom:tate-les (homology seam X₁-identification, Ĥ₀ ↪ H₀)
theorem tateHomologySeamTarget_comp_restrictionLEIso (A : Rep k G) :
    tateHomologySeamTarget A
        ≫ HomologicalComplex.homologyMap
            (tateComplexConnectData A).restrictionLEIso.hom 0
      = ((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).hom
          ≫ (ShortComplex.homologyMapIso (tateComplexScNegOneIso A)).hom
          ≫ normShortComplexHomologyToHomologyZero A := by
  -- Cycle-level identity relating the two seam presentations before descending
  -- to homology.
  have hcyc : HomologicalComplex.cyclesMap (tateComplexConnectData A).restrictionLEIso.hom 0
      = (ChainComplex.cycles₀Iso
            ((tateComplex A).restriction (ComplexShape.embeddingUpIntLE (-1)))).hom
        ≫ ((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
            (show (ComplexShape.embeddingUpIntLE (-1)).f 0 = -1 by simp)).hom
        ≫ (groupHomology.chainsIso₀ A).hom
        ≫ (groupHomology.cyclesIso₀ A).inv := by
    rw [← cancel_mono (groupHomology.iCycles A 0)]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i]
    rw [groupHomology.cyclesIso₀_inv_comp_iCycles]
    simp [ChainComplex.cycles₀Iso, CochainComplex.ConnectData.restrictionLEIso_hom_f]
  -- Helper: the seam refinement map on `normShortComplex` cycle representatives.
  have hseam : (normShortComplex A).homologyπ ≫ normShortComplexHomologyToHomologyZero A
      = (normShortComplex A).moduleCatCyclesIso.hom
        ≫ (normShortComplex A).moduleCatLeftHomologyData.i
        ≫ (groupHomology.cyclesIso₀ A).inv ≫ groupHomology.π A 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    have hx : (normShortComplex A).moduleCatCyclesIso.inv.hom
        ((normShortComplex A).moduleCatCyclesIso.hom.hom c) = c := by
      simp
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    conv_lhs => rw [← hx]
    rw [normShortComplexHomologyToHomologyZero_homologyπ]
    rfl
  -- Descend to homology by cancelling the epi `homologyπ (-1)`.  Process the RHS
  -- (still in clean homology form) first, then reduce the LHS to the same cycle
  -- expression via the cycles X₁ lemma.
  refine (cancel_epi ((tateComplex A).homologyπ (-1))).1 ?_
  conv_rhs => rw [← Category.assoc ((tateComplex A).homologyπ (-1))
      ((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).hom,
    HomologicalComplex.π_homologyIsoSc'_hom (tateComplex A) (-2) (-1) 0 (by simp) (by simp)]
  simp only [Category.assoc,
    show (ShortComplex.homologyMapIso (tateComplexScNegOneIso A)).hom
        = ShortComplex.homologyMap (tateComplexScNegOneIso A).hom from rfl,
    ShortComplex.homologyπ_naturality_assoc]
  rw [hseam, show groupHomology.π A 0 = (groupHomology.inhomogeneousChains A).homologyπ 0 from rfl,
    ← reassoc_of% tateCyclesSeamTarget_target_pres]
  conv_lhs => rw [homologyπ_comp_tateHomologySeamTarget_assoc,
    HomologicalComplex.homologyπ_naturality, hcyc]
  simp only [Category.assoc, tateComplexScNegOneIso, ShortComplex.isoMk_hom_τ₂]

open ComplexShape in
/-- **Naturality of the target-row cycles seam map** w.r.t. a `Rep k G` morphism
`φ : A ⟶ B` (the genuinely-new `f₂` content of the negative-seam `SnakeInput.Hom`).

The cycles seam `tateCyclesSeamTarget` commutes with the cycles maps induced by
`(tateComplexFunctor k G).map φ = tateComplex.map φ` on the full-tate side (at
degree `-1`) and by its restriction `restrictionMap (tateComplex.map φ) e` on the
restricted-tate side (at down-ℕ degree `0`).  Instantiated at `φ := S.f` and
`φ := S.g` this yields exactly the `comm₁₂`/`comm₂₃` squares of the `f₂` row of
the `SnakeInput.Hom` (the seam analogue of `restrictionCyclesIso_hom_cyclesMap`).

Proof: unfold `tateCyclesSeamTarget` (`= iCycles (-1) ≫ restrictionXIso.inv ≫
cycles₀Iso.inv`), cancel the mono `iCycles 0` of the restricted target, then use
`cyclesMap_i` (on both the full seam map and the restricted `cyclesMap`),
`cycles₀Iso.inv ≫ iCycles 0 = 𝟙` (`iCyclesIso_inv_hom_id`), and the restricted
chain-map component `restrictionMap_f'` (which introduces the `restrictionXIso`
transposition cancelling the one inside the seam). -/
-- blueprint.tex profinite-cohom:tate-les (target-row cycles seam naturality)
theorem tateCyclesSeamTarget_naturality {A B : Rep k G} (φ : A ⟶ B) :
    HomologicalComplex.cyclesMap (tateComplex.map φ) (-1) ≫ tateCyclesSeamTarget B
      = tateCyclesSeamTarget A
        ≫ HomologicalComplex.cyclesMap
            (HomologicalComplex.restrictionMap (tateComplex.map φ)
              (ComplexShape.embeddingUpIntLE (-1))) 0 := by
  rw [tateCyclesSeamTarget, tateCyclesSeamTarget,
    ← cancel_mono (((tateComplex B).restriction
      (ComplexShape.embeddingUpIntLE (-1))).iCycles 0)]
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i]
  simp only [ChainComplex.cycles₀Iso, HomologicalComplex.iCyclesIso_inv_hom_id,
    HomologicalComplex.iCyclesIso_inv_hom_id_assoc, Category.comp_id]
  rw [HomologicalComplex.cyclesMap_i_assoc,
    HomologicalComplex.restrictionMap_f' (φ := tateComplex.map φ)
      (e := ComplexShape.embeddingUpIntLE (-1)) (i := 0) (i' := -1)
      (show (ComplexShape.embeddingUpIntLE (-1)).f 0 = -1 by simp)]
  simp only [Iso.inv_hom_id_assoc]

/-- The `comm₁₂` square of the `f₂` (target cycles) row of the negative-seam
`SnakeInput.Hom`: the cycles seam naturality instantiated at `S.f`. -/
-- blueprint.tex profinite-cohom:tate-les (f₂ row comm₁₂ : cycles seam vs S.f)
theorem tateCyclesSeamTarget_naturality_f {S : ShortComplex (Rep k G)} :
    HomologicalComplex.cyclesMap (tateComplex.map S.f) (-1) ≫ tateCyclesSeamTarget S.X₂
      = tateCyclesSeamTarget S.X₁
        ≫ HomologicalComplex.cyclesMap
            (HomologicalComplex.restrictionMap (tateComplex.map S.f)
              (ComplexShape.embeddingUpIntLE (-1))) 0 :=
  tateCyclesSeamTarget_naturality S.f

/-- The `comm₂₃` square of the `f₂` (target cycles) row of the negative-seam
`SnakeInput.Hom`: the cycles seam naturality instantiated at `S.g`. -/
-- blueprint.tex profinite-cohom:tate-les (f₂ row comm₂₃ : cycles seam vs S.g)
theorem tateCyclesSeamTarget_naturality_g {S : ShortComplex (Rep k G)} :
    HomologicalComplex.cyclesMap (tateComplex.map S.g) (-1) ≫ tateCyclesSeamTarget S.X₃
      = tateCyclesSeamTarget S.X₂
        ≫ HomologicalComplex.cyclesMap
            (HomologicalComplex.restrictionMap (tateComplex.map S.g)
              (ComplexShape.embeddingUpIntLE (-1))) 0 :=
  tateCyclesSeamTarget_naturality S.g

open ComplexShape in
/-- **Naturality of the target-row homology seam map** w.r.t. a `Rep k G`
morphism `φ : A ⟶ B` (the genuinely-new `f₃` content of the negative-seam
`SnakeInput.Hom`).

The homology seam `tateHomologySeamTarget` commutes with the homology maps
induced by `(tateComplexFunctor k G).map φ = tateComplex.map φ` on the full-tate
side (at degree `-1`) and by its restriction `restrictionMap (tateComplex.map φ) e`
on the restricted-tate side (at down-ℕ degree `0`).  Instantiated at `φ := S.f`
and `φ := S.g` this yields exactly the `comm₁₂`/`comm₂₃` squares of the `f₃` row
of the `SnakeInput.Hom`.

Proof: cancel the epi `homologyπ (-1)` and descend to cycles.  On both sides
`homologyπ_comp_tateHomologySeamTarget` reduces the seam to the cycle-level
`tateCyclesSeamTarget ≫ (restriction).homologyπ 0`; `homologyπ_naturality`
moves the `homologyMap`s onto `homologyπ`/`cyclesMap`, and the residual
cycle-level square is exactly `tateCyclesSeamTarget_naturality`. -/
-- blueprint.tex profinite-cohom:tate-les (target-row homology seam naturality)
theorem tateHomologySeamTarget_naturality {A B : Rep k G} (φ : A ⟶ B) :
    HomologicalComplex.homologyMap (tateComplex.map φ) (-1) ≫ tateHomologySeamTarget B
      = tateHomologySeamTarget A
        ≫ HomologicalComplex.homologyMap
            (HomologicalComplex.restrictionMap (tateComplex.map φ)
              (ComplexShape.embeddingUpIntLE (-1))) 0 := by
  refine (cancel_epi ((tateComplex A).homologyπ (-1))).1 ?_
  rw [homologyπ_comp_tateHomologySeamTarget_assoc,
    HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_comp_tateHomologySeamTarget,
    reassoc_of% tateCyclesSeamTarget_naturality φ,
    HomologicalComplex.homologyπ_naturality]

/-- The `comm₁₂` square of the `f₃` (target homology) row of the negative-seam
`SnakeInput.Hom`: the homology seam naturality instantiated at `S.f`. -/
-- blueprint.tex profinite-cohom:tate-les (f₃ row comm₁₂ : homology seam vs S.f)
theorem tateHomologySeamTarget_naturality_f {S : ShortComplex (Rep k G)} :
    HomologicalComplex.homologyMap (tateComplex.map S.f) (-1) ≫ tateHomologySeamTarget S.X₂
      = tateHomologySeamTarget S.X₁
        ≫ HomologicalComplex.homologyMap
            (HomologicalComplex.restrictionMap (tateComplex.map S.f)
              (ComplexShape.embeddingUpIntLE (-1))) 0 :=
  tateHomologySeamTarget_naturality S.f

/-- The `comm₂₃` square of the `f₃` (target homology) row of the negative-seam
`SnakeInput.Hom`: the homology seam naturality instantiated at `S.g`. -/
-- blueprint.tex profinite-cohom:tate-les (f₃ row comm₂₃ : homology seam vs S.g)
theorem tateHomologySeamTarget_naturality_g {S : ShortComplex (Rep k G)} :
    HomologicalComplex.homologyMap (tateComplex.map S.g) (-1) ≫ tateHomologySeamTarget S.X₃
      = tateHomologySeamTarget S.X₂
        ≫ HomologicalComplex.homologyMap
            (HomologicalComplex.restrictionMap (tateComplex.map S.g)
              (ComplexShape.embeddingUpIntLE (-1))) 0 :=
  tateHomologySeamTarget_naturality S.g

/-! ### In-range rows and inter-row glue of the negative-seam `SnakeInput.Hom`

The genuinely-new *in-range* infrastructure of the negative-seam
`ShortComplex.SnakeInput.Hom`
`snakeInput hT (-2)(-1) ⟶ snakeInput hR 1 0` (direction full ⟶ restricted,
`e := embeddingUpIntLE (-1)`), assembled by task
`profinite-cohom-5-2-1-1-1-2-2-1-3-1-1-2-3-3`.

* `restrictedTateShortExact` (`hR`) — the restricted-tate degreewise short exact
  sequence, mirroring the `hS'` construction of
  `TateCohomology.restrictionShortExact_δ_restrictionHomologyIso`.
* `tateSnakeHomF₀` / `tateSnakeOpcyclesF₁` — the source rows `f₀` (homology at
  `-2`) and `f₁` (opcycles at `-2`), fully in range, whose components are the
  in-range `restrictionHomologyIso` / `restrictionOpcyclesIso` (their `.inv`, for
  the full ⟶ restricted direction) and whose comm squares are the `.inv`-form
  naturality lemmas below.
* `tateSnakeComm₀₁` / `tateSnakeComm₂₃Component` — the reusable inter-row
  components consumed by the assembly.

The restriction isomorphisms and their naturality/`homologyι`/`homologyπ`
compatibilities are reused from Mathlib (`HomologicalComplex` namespace) and from
`TateCohomology`; only the `.inv`-direction naturality (below) and the tate-degree
instantiations are new here. -/

/-- `.inv`-direction naturality of `restrictionHomologyIso` in the complex (full ⟶
restricted): the mirror of `TateCohomology.restrictionHomologyIso_hom_homologyMap`
for the `full-tate ⟶ restricted-tate` direction used by the negative-seam
`SnakeInput.Hom`.  Obtained from the `.hom` version by the standard iso
cancellation. -/
-- blueprint.tex profinite-cohom:tate-les (restrictionHomologyIso .inv naturality)
lemma restrictionHomologyIso_inv_homologyMap
    {C : Type*} [CategoryTheory.Category C] [CategoryTheory.Abelian C] {cι cι' : Type*}
    {c : ComplexShape cι} {c' : ComplexShape cι'} (e : c.Embedding c') [e.IsRelIff]
    {K L : HomologicalComplex C c'} (φ : K ⟶ L)
    (i j kk : cι) (hi : c.prev j = i) (hk : c.next j = kk)
    {i' j' k' : cι'} (hi' : e.f i = i') (hj' : e.f j = j') (hk' : e.f kk = k')
    (hi'' : c'.prev j' = i') (hk'' : c'.next j' = k')
    [K.HasHomology j'] [(K.restriction e).HasHomology j]
    [L.HasHomology j'] [(L.restriction e).HasHomology j] :
    (K.restrictionHomologyIso e i j kk hi hk hi' hj' hk' hi'' hk'').inv ≫
        HomologicalComplex.homologyMap (HomologicalComplex.restrictionMap φ e) j
      = HomologicalComplex.homologyMap φ j' ≫
        (L.restrictionHomologyIso e i j kk hi hk hi' hj' hk' hi'' hk'').inv := by
  rw [← CategoryTheory.cancel_epi
      (K.restrictionHomologyIso e i j kk hi hk hi' hj' hk' hi'' hk'').hom,
    Iso.hom_inv_id_assoc,
    reassoc_of% (TateCohomology.restrictionHomologyIso_hom_homologyMap e φ i j kk hi hk
      hi' hj' hk' hi'' hk''),
    Iso.hom_inv_id, CategoryTheory.Category.comp_id]

/-- **`hR`: the restricted-tate degreewise short exact sequence.**  For a short
exact sequence `T` of `Rep k G`-modules, applying `tateComplexFunctor k G` and
then restricting along `e := embeddingUpIntLE (-1)` yields a short exact sequence of
`ComplexShape.down ℕ`-indexed complexes.  Built via
`HomologicalComplex.shortExact_of_degreewise_shortExact`, mirroring the `hS'`
construction inside `TateCohomology.restrictionShortExact_δ_restrictionHomologyIso`;
each degree `i` reduces to `map_tateComplexFunctor_shortExact hT` evaluated at
`e.f i`.  This is the SES that names `snakeInput hR 1 0` in the assembly. -/
-- blueprint.tex profinite-cohom:tate-les (restricted-tate degreewise SES hR)
theorem restrictedTateShortExact {T : ShortComplex (Rep k G)} (hT : T.ShortExact) :
    (T.map (tateComplexFunctor k G ⋙
        (ComplexShape.embeddingUpIntLE (-1)).restrictionFunctor (ModuleCat k))).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun i => (TateCohomology.map_tateComplexFunctor_shortExact hT).map_of_exact
      (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ)
        ((ComplexShape.embeddingUpIntLE (-1)).f i)))

/-- The in-range homology restriction iso at the source degree `-2` (down-ℕ `1`),
`.hom : (restricted-tate).homology 1 ≅ (full-tate).homology (-2)`.  Its `.inv`
provides the `τ` components of the `f₀` row (full ⟶ restricted). -/
-- blueprint.tex profinite-cohom:tate-les (in-range homology restriction iso, degrees -3/-2/-1)
noncomputable abbrev tateInRangeHomologyIso (A : Rep k G) :
    ((tateComplex A).restriction (ComplexShape.embeddingUpIntLE (-1))).homology 1 ≅
      (tateComplex A).homology (-2) :=
  (tateComplex A).restrictionHomologyIso (ComplexShape.embeddingUpIntLE (-1)) 2 1 0
    (i' := -3) (j' := -2) (k' := -1)
    ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl)
    (by decide) (by decide) (by decide)
    ((ComplexShape.up ℤ).prev_eq' (by decide)) ((ComplexShape.up ℤ).next_eq' (by decide))

/-- The in-range opcycles restriction iso at the source degree `-2` (down-ℕ `1`).
Its `.inv` provides the `τ` components of the `f₁` row (full ⟶ restricted). -/
-- blueprint.tex profinite-cohom:tate-les (in-range opcycles restriction iso, degrees -3/-2)
noncomputable abbrev tateInRangeOpcyclesIso (A : Rep k G) :
    ((tateComplex A).restriction (ComplexShape.embeddingUpIntLE (-1))).opcycles 1 ≅
      (tateComplex A).opcycles (-2) :=
  (tateComplex A).restrictionOpcyclesIso (ComplexShape.embeddingUpIntLE (-1)) 2 1
    (i' := -3) (j' := -2)
    ((ComplexShape.down ℕ).prev_eq' rfl) (by decide) (by decide)
    ((ComplexShape.up ℤ).prev_eq' (by decide))

/-- **`f₀`: the source-homology (degree `-2`, fully in range) row** of the
negative-seam `SnakeInput.Hom` as a `ShortComplex.Hom` between the snake `L₀`
rows, each `τᵢ` the in-range `tateInRangeHomologyIso` `.inv` (full ⟶ restricted)
and its two comm squares from `restrictionHomologyIso_inv_homologyMap` at
`S.f`/`S.g`. -/
-- blueprint.tex profinite-cohom:tate-les (negative-seam SnakeInput.Hom in-range f₀ row)
noncomputable def tateSnakeHomF₀ {T : ShortComplex (Rep k G)} (hT : T.ShortExact) :
    (HomologicalComplex.HomologySequence.snakeInput
        (TateCohomology.map_tateComplexFunctor_shortExact hT) (-2) (-1) (by decide)).L₀ ⟶
      (HomologicalComplex.HomologySequence.snakeInput
        (restrictedTateShortExact hT) 1 0 rfl).L₀ where
  τ₁ := (tateInRangeHomologyIso T.X₁).inv
  τ₂ := (tateInRangeHomologyIso T.X₂).inv
  τ₃ := (tateInRangeHomologyIso T.X₃).inv
  comm₁₂ := restrictionHomologyIso_inv_homologyMap _ (tateComplex.map T.f) 2 1 0
    (i' := -3) (j' := -2) (k' := -1)
    ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl)
    (by decide) (by decide) (by decide)
    ((ComplexShape.up ℤ).prev_eq' (by decide)) ((ComplexShape.up ℤ).next_eq' (by decide))
  comm₂₃ := restrictionHomologyIso_inv_homologyMap _ (tateComplex.map T.g) 2 1 0
    (i' := -3) (j' := -2) (k' := -1)
    ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl)
    (by decide) (by decide) (by decide)
    ((ComplexShape.up ℤ).prev_eq' (by decide)) ((ComplexShape.up ℤ).next_eq' (by decide))

-- A `ShortComplex.Hom` literal of three named isos (the comm fields are proofs): a transparent
-- wrapper, declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in
-- `dashboard/definitions/`).
attribute [implicit_reducible] tateSnakeHomF₀

/-- **`f₁`: the source-opcycles (degree `-2`, in range) row** of the negative-seam
`SnakeInput.Hom` as a `ShortComplex.Hom`, each `τᵢ` the in-range
`tateInRangeOpcyclesIso` `.inv` and comm squares from
`restrictionOpcyclesIso_inv_opcyclesMap` at `S.f`/`S.g`. -/
-- blueprint.tex profinite-cohom:tate-les (negative-seam SnakeInput.Hom in-range f₁ row)
noncomputable def tateSnakeOpcyclesF₁ {T : ShortComplex (Rep k G)} (hT : T.ShortExact) :
    (HomologicalComplex.HomologySequence.snakeInput
        (TateCohomology.map_tateComplexFunctor_shortExact hT) (-2) (-1) (by decide)).L₁ ⟶
      (HomologicalComplex.HomologySequence.snakeInput
        (restrictedTateShortExact hT) 1 0 rfl).L₁ where
  τ₁ := (tateInRangeOpcyclesIso T.X₁).inv
  τ₂ := (tateInRangeOpcyclesIso T.X₂).inv
  τ₃ := (tateInRangeOpcyclesIso T.X₃).inv
  comm₁₂ := (TateCohomology.restrictionOpcyclesIso_inv_opcyclesMap _ (tateComplex.map T.f) 2 1
    (i' := -3) (j' := -2)
    ((ComplexShape.down ℕ).prev_eq' rfl) (by decide) (by decide)
    ((ComplexShape.up ℤ).prev_eq' (by decide))).symm
  comm₂₃ := (TateCohomology.restrictionOpcyclesIso_inv_opcyclesMap _ (tateComplex.map T.g) 2 1
    (i' := -3) (j' := -2)
    ((ComplexShape.down ℕ).prev_eq' rfl) (by decide) (by decide)
    ((ComplexShape.up ℤ).prev_eq' (by decide))).symm

/-- **`comm₀₁` inter-row component** of the negative-seam `SnakeInput.Hom`: the
square relating `f₀` (homology at `-2`) to `f₁` (opcycles at `-2`) through
`v₀₁ = natTransHomologyι` (`homologyι`).  On the in-range rows this is exactly the
Mathlib `restrictionHomologyIso_inv_homologyι`, componentwise.  Packaged so it
discharges the `comm₀₁` field of the assembly. -/
-- blueprint.tex profinite-cohom:tate-les (negative-seam SnakeInput.Hom comm₀₁ homologyι)
lemma tateSnakeComm₀₁ {T : ShortComplex (Rep k G)} (hT : T.ShortExact) :
    tateSnakeHomF₀ hT ≫ (HomologicalComplex.HomologySequence.snakeInput
        (restrictedTateShortExact hT) 1 0 rfl).v₀₁
      = (HomologicalComplex.HomologySequence.snakeInput
          (TateCohomology.map_tateComplexFunctor_shortExact hT) (-2) (-1) (by decide)).v₀₁
        ≫ tateSnakeOpcyclesF₁ hT := by
  refine ShortComplex.hom_ext _ _ ?_ ?_ ?_ <;>
    exact HomologicalComplex.restrictionHomologyIso_inv_homologyι _ _ _ _ _ _ _ _ _ _ _ _

/-- **`comm₂₃` inter-row component** of the negative-seam `SnakeInput.Hom` at a
representation `A`: the seam square relating `f₂` (cycles seam
`tateCyclesSeamTarget`) to `f₃` (homology seam `tateHomologySeamTarget`) through
`v₂₃ = natTransHomologyπ` (`homologyπ`).  This is exactly the (symm of the) already
proven seam relation `homologyπ_comp_tateHomologySeamTarget`, repackaged in the
`f₂.τ ≫ v₂₃ = v₂₃ ≫ f₃.τ` orientation the assembly's `comm₂₃` field expects. -/
-- blueprint.tex profinite-cohom:tate-les (negative-seam SnakeInput.Hom comm₂₃ homologyπ seam)
lemma tateSnakeComm₂₃Component (A : Rep k G) :
    tateCyclesSeamTarget A
        ≫ ((tateComplex A).restriction (ComplexShape.embeddingUpIntLE (-1))).homologyπ 0
      = (tateComplex A).homologyπ (-1) ≫ tateHomologySeamTarget A :=
  (homologyπ_comp_tateHomologySeamTarget A).symm

/-- **Final assembly: the negative-seam `ShortComplex.SnakeInput.Hom`.**

For a short exact sequence `T` of `Rep k G`-modules (finite `G`), this is the
morphism of snake inputs

  `f : snakeInput hT (-2) (-1) ⟶ snakeInput hR 1 0`

from the full-tate homology sequence (source degrees `-2 → -1`) to the
restricted-tate homology sequence (down-ℕ degrees `1 → 0`, `e :=
embeddingUpIntLE (-1)`), where `hT = TateCohomology.map_tateComplexFunctor_shortExact hT`
and `hR = restrictedTateShortExact hT`.  This mirrors the `let f := { … }; exact
naturality_δ f` construction of
`TateCohomology.restrictionShortExact_δ_restrictionHomologyIso`, but for the
negative seam where the source rows `f₀`/`f₁` (degree `-2`, fully in range) are the
in-range restriction isos and the target rows `f₂`/`f₃` (the seam at degree
`-1`/down-ℕ `0`) are the genuinely-new seam maps `tateCyclesSeamTarget` /
`tateHomologySeamTarget` (monos `ker N_G ↪ X_{-1}` and `Ĥ₀ ↪ H₀`), not isos.

The four rows are:
* `f₀` = `tateSnakeHomF₀ hT` (in-range homology restriction iso `.inv`);
* `f₁` = `tateSnakeOpcyclesF₁ hT` (in-range opcycles restriction iso `.inv`);
* `f₂` = the cycles seam `tateCyclesSeamTarget` with comm squares
  `tateCyclesSeamTarget_naturality_f`/`_g`;
* `f₃` = the homology seam `tateHomologySeamTarget` with comm squares
  `tateHomologySeamTarget_naturality_f`/`_g`.
The inter-row glue is `tateSnakeComm₀₁` (`comm₀₁`),
`opcyclesToCycles_comp_tateCyclesSeamTarget` (`comm₁₂`) and
`tateSnakeComm₂₃Component` (`comm₂₃`).  Exposed as a named `noncomputable def` so
that `ShortComplex.SnakeInput.naturality_δ (tateSnakeHom hT)` is available to the
downstream δ-compatibility task. -/
-- blueprint.tex profinite-cohom:tate-les (negative-seam SnakeInput.Hom assembly)
noncomputable def tateSnakeHom {T : ShortComplex (Rep k G)} (hT : T.ShortExact) :
    HomologicalComplex.HomologySequence.snakeInput
        (TateCohomology.map_tateComplexFunctor_shortExact hT) (-2) (-1) (by decide) ⟶
      HomologicalComplex.HomologySequence.snakeInput
        (restrictedTateShortExact hT) 1 0 rfl where
  f₀ := tateSnakeHomF₀ hT
  f₁ := tateSnakeOpcyclesF₁ hT
  f₂ :=
    { τ₁ := tateCyclesSeamTarget T.X₁
      τ₂ := tateCyclesSeamTarget T.X₂
      τ₃ := tateCyclesSeamTarget T.X₃
      comm₁₂ := tateCyclesSeamTarget_naturality_f.symm
      comm₂₃ := tateCyclesSeamTarget_naturality_g.symm }
  f₃ :=
    { τ₁ := tateHomologySeamTarget T.X₁
      τ₂ := tateHomologySeamTarget T.X₂
      τ₃ := tateHomologySeamTarget T.X₃
      comm₁₂ := tateHomologySeamTarget_naturality_f.symm
      comm₂₃ := tateHomologySeamTarget_naturality_g.symm }
  comm₀₁ := tateSnakeComm₀₁ hT
  comm₁₂ := by
    refine ShortComplex.hom_ext _ _ ?_ ?_ ?_ <;>
      exact opcyclesToCycles_comp_tateCyclesSeamTarget _
  comm₂₃ := by
    refine ShortComplex.hom_ext _ _ ?_ ?_ ?_ <;>
      exact tateSnakeComm₂₃Component _

-- A `SnakeInput.Hom` literal of named rows (the comm fields are proofs): a transparent wrapper,
-- declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
attribute [implicit_reducible] tateSnakeHom

set_option backward.isDefEq.respectTransparency false in
/-- **Seam δ transport equation** (deliverable of task
`profinite-cohom-5-2-1-1-1-2-2-1-3-1`).

Applying `ShortComplex.SnakeInput.naturality_δ` to the negative-seam morphism
`tateSnakeHom hT : snakeInput hT (-2) (-1) ⟶ snakeInput hR 1 0` (with
`hR := restrictedTateShortExact hT`) gives the naturality square relating the
full-tate connecting map `δ (-2) (-1)` and the restricted-tate connecting map
`δ 1 0`, intertwined on the source-homology corner by
`(tateInRangeHomologyIso _).inv` (the `f₀.τ₃` component, `= R3.inv`) and on the
target-homology corner by the seam mono `tateHomologySeamTarget T.X₁` (the
`f₃.τ₁` component).  Post-composing with `homologyMap restrictionLEIso.hom 0` and
identifying the seam mono via the already-landed
`tateHomologySeamTarget_comp_restrictionLEIso` recovers the seam target map
`seamTgt T.X₁ = homologyIsoSc'.hom ≫ homologyMapIso.hom ≫
normShortComplexHomologyToHomologyZero`, and pre-composing with `R3.hom` cancels
the source iso.  Consumed by `profinite-cohom-5-2-1-1-1-2-2-1-3` to finish
`tateNegTwo_tateδ_conj_eq_homologyδ`. -/
-- blueprint.tex profinite-cohom:tate-les (seam δ transport, degrees -2/-1 ↔ down-ℕ 1/0)
theorem tateSnake_seam_δ_transport {T : ShortComplex (Rep k G)} (hT : T.ShortExact) :
    (tateInRangeHomologyIso T.X₃).hom
        ≫ (TateCohomology.map_tateComplexFunctor_shortExact hT).δ (-2) (-1) (by decide)
        ≫ (((tateComplex T.X₁).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).hom
            ≫ (ShortComplex.homologyMapIso (tateComplexScNegOneIso T.X₁)).hom
            ≫ normShortComplexHomologyToHomologyZero T.X₁)
      = (restrictedTateShortExact hT).δ 1 0 rfl
          ≫ HomologicalComplex.homologyMap
              (tateComplexConnectData T.X₁).restrictionLEIso.hom 0 := by
  -- The snake-input naturality square for the negative-seam morphism `f`
  -- (`SnakeInput.δ` is `ShortExact.δ` by definition, so we ascribe the type):
  -- `δT ≫ tateHomologySeamTarget T.X₁ = (tateInRangeHomologyIso T.X₃).inv ≫ δR`.
  have h : (TateCohomology.map_tateComplexFunctor_shortExact hT).δ (-2) (-1) (by decide)
        ≫ tateHomologySeamTarget T.X₁
      = (tateInRangeHomologyIso T.X₃).inv
          ≫ (restrictedTateShortExact hT).δ 1 0 rfl :=
    ShortComplex.SnakeInput.naturality_δ (tateSnakeHom hT)
  -- Generalise the two connecting maps to plain morphisms so no rewrite has to
  -- abstract the fragile `ComplexShape.Rel` proof terms buried inside `δ`; then
  -- finish entirely in term mode (whiskering + `Iso.hom_inv_id_assoc`), which
  -- uses definitional equality and never builds a motive.
  revert h
  generalize (TateCohomology.map_tateComplexFunctor_shortExact hT).δ (-2) (-1) (by decide) = δT
  generalize (restrictedTateShortExact hT).δ 1 0 rfl = δR
  intro h
  set hm := HomologicalComplex.homologyMap
      (tateComplexConnectData T.X₁).restrictionLEIso.hom 0 with hm_def
  -- `R3.hom ≫ δT ≫ tateHomologySeamTarget T.X₁ = δR` after cancelling the source iso.
  have key : (tateInRangeHomologyIso T.X₃).hom ≫ δT ≫ tateHomologySeamTarget T.X₁ = δR :=
    ((tateInRangeHomologyIso T.X₃).hom ≫= h).trans
      (Iso.hom_inv_id_assoc (tateInRangeHomologyIso T.X₃) δR)
  -- Fold `seamTgt` into `tateHomologySeamTarget ≫ hm` and reassociate, then apply `key`.
  have seam := tateHomologySeamTarget_comp_restrictionLEIso T.X₁
  have step1 : (tateInRangeHomologyIso T.X₃).hom ≫ δT
        ≫ (((tateComplex T.X₁).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).hom
            ≫ (ShortComplex.homologyMapIso (tateComplexScNegOneIso T.X₁)).hom
            ≫ normShortComplexHomologyToHomologyZero T.X₁)
      = (tateInRangeHomologyIso T.X₃).hom ≫ δT
          ≫ (tateHomologySeamTarget T.X₁ ≫ hm) :=
    congrArg (fun z => (tateInRangeHomologyIso T.X₃).hom ≫ δT ≫ z) seam.symm
  have step2 : (tateInRangeHomologyIso T.X₃).hom ≫ δT ≫ (tateHomologySeamTarget T.X₁ ≫ hm)
      = ((tateInRangeHomologyIso T.X₃).hom ≫ δT ≫ tateHomologySeamTarget T.X₁) ≫ hm := by
    simp only [Category.assoc]
  exact step1.trans (step2.trans (key =≫ hm))

set_option backward.isDefEq.respectTransparency false in
/-- **Bridge: `TateCohomology.δ` at degrees `-2 / -1` is the homology connecting map**
(`\label{profinite-cohom:tate-les}`, `\label{profinite-cohom:homology-duality}`).

For a finite group `G` and a short exact sequence `T` of `Rep k G`-modules, the
Tate connecting map `TateCohomology.δ hT (-2) : Ĥ⁻²(G, T.X₃) ⟶ Ĥ⁻¹(G, T.X₁)`,
read through the homology-duality iso `tateNegIsoHomology` on the source degree
`-2` (`Θ⁻² ≅ H₁`) and the modified-homology iso `modifiedHomologyZeroIsoTateNegOne`
on the target degree `-1` (`Ĥ₀ ≅ Θ⁻¹`), refines the `groupHomology` connecting map
`groupHomology.δ hT 1 0 : H₁(G, T.X₃) ⟶ H₀(G, T.X₁)` through the natural mono
`modifiedHomologyZeroToHomologyZero`.  Coefficient-level fact, independent of any
change of group. -/
-- blueprint.tex profinite-cohom:tate-les (Tate LES connecting map)
-- blueprint.tex profinite-cohom:homology-duality (Ĥₙ ≅ Θ^{-n-1}, degrees -2/-1)
theorem tateNegTwo_tateδ_conj_eq_homologyδ {T : ShortComplex (Rep k G)}
    (hT : T.ShortExact) :
    (tateNegIsoHomology T.X₃ (-2) 1 (by norm_num)).inv
        ≫ TateCohomology.δ hT (-2)
        ≫ eqToHom (by norm_num)
        ≫ (modifiedHomologyZeroIsoTateNegOne T.X₁).inv
        ≫ modifiedHomologyZeroToHomologyZero T.X₁
      = groupHomology.δ hT 1 0 rfl := by
  rw [Iso.inv_comp_eq]
  -- Source identification: `Θ⁻² ≅ H₁` is `R3.inv ≫ homologyMap restrictionLEIso 1`
  -- (the `homologyIsoNeg` of `tateComplexConnectData`, whose baked
  -- `restrictionHomologyIso` at `n = 1` has the same degree data as
  -- `tateInRangeHomologyIso`).
  have tc3 : (tateNegIsoHomology T.X₃ (-2) 1 (by norm_num)).hom
      = (tateInRangeHomologyIso T.X₃).inv
          ≫ HomologicalComplex.homologyMap
              (tateComplexConnectData T.X₃).restrictionLEIso.hom 1 := by
    simp only [tateNegIsoHomology, TateCohomology.isoGroupHomology,
      CochainComplex.ConnectData.homologyIsoNeg]
    rfl
  -- `TateCohomology.δ hT (-2)` is the snake `δ (-2) (-1)` of `map_tateComplexFunctor_shortExact`
  -- (up to the `-2+1 = -1` `eqToHom`).
  have hδeq : TateCohomology.δ hT (-2)
        ≫ eqToHom (show _root_.tateCohomology T.X₁ ((-2 : ℤ) + 1)
          = _root_.tateCohomology T.X₁ (-1) from by norm_num)
      = (TateCohomology.map_tateComplexFunctor_shortExact hT).δ (-2) (-1) (by decide) := by
    simp only [TateCohomology.δ]
    rfl
  -- δ-naturality of the restriction chain map `Φ : restricted-tate ⟶ chains`,
  -- exactly as in `TateCohomology.tateδ_comp_isoGroupHomology`.
  let Φ : (T.map (tateComplexFunctor k G ⋙
        (ComplexShape.embeddingUpIntLE (-1)).restrictionFunctor (ModuleCat k))) ⟶
      T.map (groupHomology.chainsFunctor k G) :=
    { τ₁ := (tateComplexConnectData T.X₁).restrictionLEIso.hom
      τ₂ := (tateComplexConnectData T.X₂).restrictionLEIso.hom
      τ₃ := (tateComplexConnectData T.X₃).restrictionLEIso.hom
      comm₁₂ := (restrictionMap_tateComplexMap_comp_restrictionLEIso T.f).symm
      comm₂₃ := (restrictionMap_tateComplexMap_comp_restrictionLEIso T.g).symm }
  have nat : (restrictedTateShortExact hT).δ 1 0 rfl
        ≫ HomologicalComplex.homologyMap
            (tateComplexConnectData T.X₁).restrictionLEIso.hom 0
      = HomologicalComplex.homologyMap
            (tateComplexConnectData T.X₃).restrictionLEIso.hom 1
          ≫ groupHomology.δ hT 1 0 rfl :=
    HomologicalComplex.HomologySequence.δ_naturality Φ
      (restrictedTateShortExact hT) (groupHomology.map_chainsFunctor_shortExact hT) 1 0 rfl
  -- Seam δ transport (`profinite-cohom-5-2-1-1-1-2-2-1-3-1`), rewritten by cancelling
  -- the source iso `R3.hom`.
  have htrans := tateSnake_seam_δ_transport hT
  have key : (TateCohomology.map_tateComplexFunctor_shortExact hT).δ (-2) (-1) (by decide)
        ≫ (((tateComplex T.X₁).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).hom
            ≫ (ShortComplex.homologyMapIso (tateComplexScNegOneIso T.X₁)).hom
            ≫ normShortComplexHomologyToHomologyZero T.X₁)
      = (tateInRangeHomologyIso T.X₃).inv
          ≫ ((restrictedTateShortExact hT).δ 1 0 rfl
              ≫ HomologicalComplex.homologyMap
                  (tateComplexConnectData T.X₁).restrictionLEIso.hom 0) :=
    (Iso.eq_inv_comp _).mpr htrans
  rw [tc3, modifiedHomologyZeroIsoTateNegOne_inv_comp_modifiedHomologyZeroToHomologyZero,
    ← Category.assoc (TateCohomology.δ hT (-2)), hδeq]
  -- Goal: `δT ≫ seamComp = (R3.inv ≫ HM3) ≫ groupHomology.δ`.  Finish in term mode
  -- (avoiding `rw` over the fragile `decide`-typed `δ (-2) (-1)` proof term).
  exact key.trans ((congrArg ((tateInRangeHomologyIso T.X₃).inv ≫ ·) nat).trans
    (Category.assoc _ _ _).symm)

end TateHomologyDelta

section DeflationHomologyDelta

/-!
## The homology connecting map commutes with `deflationHomology`

Homology-level δ-compatibility feeding the degree `i = -2` clause of the Tate-δ
deflation naturality square (`tateδ_comp_deflation_negTwo`,
`profinite-cohom-5-2-1-1-1-2`).

For a short exact sequence `T : 0 → X₁ → X₂ → X₃ → 0` of `Rep k G`-modules which
stays short exact after taking `P`-fixed points (`hT'`), the `groupHomology`
long-exact-sequence connecting map `groupHomology.δ` commutes with the
change-of-group `deflationHomology` (coinflation `coinflationHomology` followed by
the coefficient norm `coeffNorm`, see `deflationHomology`), in the degree pair
`(1, 0)` relevant to Tate degree `i = -2`.
-/

variable {k : Type u} [CommRing k]
variable {G : Type u} [Group G]
  {T : ShortComplex (Rep k G)} (hT : T.ShortExact)
  (P : Subgroup G) [P.Normal] [Finite P]
  (hT' : (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).ShortExact)

/-- The `P`-coinvariants functor `Rep k G ⥤ Rep k (G/P)` preserves zero morphisms.
This is needed to form `T.map (quotientToCoinvariantsFunctor P)` (Mathlib does not
register this instance for the quotient variant). It holds because the functor's
action on morphisms factors through `resFunctor` and `coinvariantsFunctor`, both of
which preserve zero. -/
instance quotientToCoinvariantsFunctor_preservesZeroMorphisms
    {G : Type u} [Group G] (P : Subgroup G) [P.Normal] :
    (Rep.quotientToCoinvariantsFunctor (k := k) P).PreservesZeroMorphisms where
  map_zero X Y := by
    apply Rep.hom_ext
    ext x
    induction x using Representation.Coinvariants.induction_on with
    | h v => rfl

omit [Finite ↥P] in
/-- **The homology connecting map commutes with `coinflationHomology`**
(`\label{profinite-cohom:tate-les}`, coinflation δ-naturality half): the
`groupHomology` LES connecting map `δ : H₁(G, X₃) ⟶ H₀(G, X₁)` for the short
exact sequence `T` matches, through the change-of-group `coinflationHomology`
(coinflation on homology, `= (groupHomology.coinfNatTrans P n).app`), the
connecting map `δ : H₁(G/P, (X₃)_P) ⟶ H₀(G/P, (X₁)_P)` for `T` on
`P`-coinvariants.

The target connecting map lives on the `P`-coinvariants sequence
`T.map (Rep.quotientToCoinvariantsFunctor P)` in `Rep k (G ⧸ P)`; its short
exactness `hT''` is a genuine hypothesis (carried exactly, as `inf_comm_δ`
carries the `P`-invariants exactness). Coinvariants is only right exact in
general (`quotientToCoinvariantsFunctor` is a left adjoint), so the target δ
needs this witness to even exist — it is not derivable from `hT` alone.

Proof: `coinflationHomology X P n = homologyMap (chainsMap (mk' P)
(toCoinvariantsMkQ X P)) n` is the component of a group-changing morphism `Φ`
of short exact sequences of chain complexes (each vertical map the coinflation
chain map `chainsMap (mk' P) (toCoinvariantsMkQ · P)`), so snake-lemma
naturality of `δ` (`HomologicalComplex.HomologySequence.δ_naturality`) gives the
square. This is the coinflation input to `δ_comp_deflationHomology`. -/
-- blueprint.tex profinite-cohom:tate-les (homology δ commutes with coinflationHomology;
-- degree pair (1,0))
theorem δ_comp_coinflationHomology
    (hT'' : (T.map (Rep.quotientToCoinvariantsFunctor (k := k) P)).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hT i j hij ≫ coinflationHomology T.X₁ P j
      = coinflationHomology T.X₃ P i ≫ groupHomology.δ hT'' i j hij := by
  -- The coefficient projections `Xᵢ → (Xᵢ)_P` (as morphisms into `res (mk' P) …`),
  -- the same ones underlying `coinflationHomology`. The codomain is written as
  -- `res (mk' P) ((T.map QTC).Xᵢ)` (defeq to `toCoinvariants T.Xᵢ P`) so the
  -- coinflation chain maps have exactly the types the mapped short complex demands.
  let coeff₁ : T.X₁ ⟶ Rep.res (QuotientGroup.mk' P)
      ((T.map (Rep.quotientToCoinvariantsFunctor (k := k) P)).X₁) :=
    Rep.toCoinvariantsMkQ T.X₁ P
  let coeff₂ : T.X₂ ⟶ Rep.res (QuotientGroup.mk' P)
      ((T.map (Rep.quotientToCoinvariantsFunctor (k := k) P)).X₂) :=
    Rep.toCoinvariantsMkQ T.X₂ P
  let coeff₃ : T.X₃ ⟶ Rep.res (QuotientGroup.mk' P)
      ((T.map (Rep.quotientToCoinvariantsFunctor (k := k) P)).X₃) :=
    Rep.toCoinvariantsMkQ T.X₃ P
  -- The coinflation morphism of short exact sequences of chain complexes: on the
  -- original chains over `G` to the `P`-coinvariants chains over `G ⧸ P`, each
  -- vertical map the coinflation chain map `chainsMap (mk' P) (toCoinvariantsMkQ)`.
  let Φ : T.map (groupHomology.chainsFunctor k G) ⟶
      (T.map (Rep.quotientToCoinvariantsFunctor (k := k) P)).map
        (groupHomology.chainsFunctor k (G ⧸ P)) :=
    { τ₁ := groupHomology.chainsMap (QuotientGroup.mk' P) coeff₁
      τ₂ := groupHomology.chainsMap (QuotientGroup.mk' P) coeff₂
      τ₃ := groupHomology.chainsMap (QuotientGroup.mk' P) coeff₃
      comm₁₂ := by
        ext n : 1
        apply ModuleCat.hom_ext
        refine Finsupp.lhom_ext' fun x => LinearMap.ext fun a => ?_
        change (groupHomology.chainsMap (MonoidHom.id (G ⧸ P))
              ((Rep.quotientToCoinvariantsFunctor (k := k) P).map T.f)).f n
              ((groupHomology.chainsMap (QuotientGroup.mk' P) coeff₁).f n (Finsupp.single x a))
          = (groupHomology.chainsMap (QuotientGroup.mk' P) coeff₂).f n
              ((groupHomology.chainsMap (MonoidHom.id G) T.f).f n (Finsupp.single x a))
        rw [groupHomology.chainsMap_f_single, groupHomology.chainsMap_f_single,
          groupHomology.chainsMap_f_single, groupHomology.chainsMap_f_single]
        rfl
      comm₂₃ := by
        ext n : 1
        apply ModuleCat.hom_ext
        refine Finsupp.lhom_ext' fun x => LinearMap.ext fun a => ?_
        change (groupHomology.chainsMap (MonoidHom.id (G ⧸ P))
              ((Rep.quotientToCoinvariantsFunctor (k := k) P).map T.g)).f n
              ((groupHomology.chainsMap (QuotientGroup.mk' P) coeff₂).f n (Finsupp.single x a))
          = (groupHomology.chainsMap (QuotientGroup.mk' P) coeff₃).f n
              ((groupHomology.chainsMap (MonoidHom.id G) T.g).f n (Finsupp.single x a))
        rw [groupHomology.chainsMap_f_single, groupHomology.chainsMap_f_single,
          groupHomology.chainsMap_f_single, groupHomology.chainsMap_f_single]
        rfl }
  -- Snake-lemma naturality of `δ` for this group-changing morphism of SES of
  -- chain complexes; `coinflationHomology = homologyMap (chainsMap …)` and
  -- `groupHomology.δ = (map_chainsFunctor_shortExact …).δ` hold definitionally.
  exact HomologicalComplex.HomologySequence.δ_naturality Φ
    (groupHomology.map_chainsFunctor_shortExact hT)
    (groupHomology.map_chainsFunctor_shortExact hT'') i j hij

/-- **The homology connecting map commutes with the coefficient norm**
(`\label{profinite-cohom:tate-les}`, coefficient-norm δ-naturality half): the
`groupHomology` LES connecting map for the `P`-coinvariants sequence
`T'' := T.map (quotientToCoinvariantsFunctor P)` matches, through the map induced
on homology by the coefficient norm `coeffNorm : A_P ⟶ A^P`, the connecting map
for the `P`-invariants sequence `T' := T.map (quotientToInvariantsFunctor P)`, in
degree pair `(1, 0)`.

This is ordinary δ-naturality of `groupHomology` under a *fixed-group* coefficient
morphism of short exact sequences: the `coeffNorm` maps assemble into a morphism
`ν : T'' ⟶ T'` in `ShortComplex (Rep k (G ⧸ P))` (its two commuting squares are
the coefficient naturality of `coeffNorm`, `coeffNorm_naturality`, reproved
inline because the ambient section does not assume `[Finite G]`), and applying
the chains functor gives a morphism of short exact sequences of chain complexes
over `G ⧸ P` to which `HomologicalComplex.HomologySequence.δ_naturality` applies.
Here `homologyMap (chainsMap (id) (coeffNorm ·)) = (groupHomology.functor).map
(coeffNorm ·)` and `groupHomology.δ = (map_chainsFunctor_shortExact …).δ` hold
definitionally. Coefficient-norm input to `δ_comp_deflationHomology`. -/
-- blueprint.tex profinite-cohom:tate-les (homology δ commutes with coeffNorm; degree pair (1,0))
theorem δ_comp_coeffNorm
    (hT'' : (T.map (Rep.quotientToCoinvariantsFunctor (k := k) P)).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hT'' i j hij ≫ (groupHomology.functor k (G ⧸ P) j).map (coeffNorm T.X₁ P)
      = (groupHomology.functor k (G ⧸ P) i).map (coeffNorm T.X₃ P)
          ≫ groupHomology.δ hT' i j hij := by
  -- The `coeffNorm` maps assemble into a morphism `ν : T'' ⟶ T'` in
  -- `ShortComplex (Rep k (G ⧸ P))`. Its commuting squares are the coefficient
  -- naturality of `coeffNorm` (reproved inline: no `[Finite G]` here).
  have hnat : ∀ {A B : Rep k G} (f : A ⟶ B),
      (Rep.quotientToCoinvariantsFunctor (k := k) P).map f ≫ coeffNorm B P
        = coeffNorm A P ≫ (Rep.quotientToInvariantsFunctor (k := k) P).map f := by
    intro A B f
    apply Rep.hom_ext
    ext x
    induction x using Representation.Coinvariants.induction_on with
    | _ y =>
      change normEndo B P (f.hom y) = f.hom (normEndo A P y)
      simp only [normEndo_apply, map_sum]
      exact Finset.sum_congr rfl fun τ _ => (hom_comm_apply f (τ : G) y).symm
  let ν : T.map (Rep.quotientToCoinvariantsFunctor (k := k) P) ⟶
      T.map (Rep.quotientToInvariantsFunctor (k := k) P) :=
    { τ₁ := coeffNorm T.X₁ P
      τ₂ := coeffNorm T.X₂ P
      τ₃ := coeffNorm T.X₃ P
      comm₁₂ := (hnat T.f).symm
      comm₂₃ := (hnat T.g).symm }
  -- Push `ν` through the chains functor over `G ⧸ P` to a morphism of short exact
  -- sequences of chain complexes, then apply snake-lemma δ-naturality.
  exact HomologicalComplex.HomologySequence.δ_naturality
    ((groupHomology.chainsFunctor k (G ⧸ P)).mapShortComplex.map ν)
    (groupHomology.map_chainsFunctor_shortExact hT'')
    (groupHomology.map_chainsFunctor_shortExact hT') i j hij

/-- **The homology connecting map commutes with `deflationHomology`**
(`\label{profinite-cohom:tate-les}`, homology δ-naturality half): the
`groupHomology` LES connecting map `δ : H₁(G, X₃) ⟶ H₀(G, X₁)` for the short
exact sequence `T` matches, through the change-of-group `deflationHomology`
(coinflation composed with the coefficient norm), the connecting map
`δ : H₁(G/P, X₃ᴾ) ⟶ H₀(G/P, X₁ᴾ)` for `T` on `P`-invariants. This is the
homology-level input to the degree `i = -2` clause of the Tate-δ deflation
naturality square (`tateδ_comp_deflation_negTwo`).

The `P`-coinvariants short exactness `hT''` is a genuine hypothesis (coinvariants
is only right exact in general — `quotientToCoinvariantsFunctor` is a left
adjoint), exactly as `hT'` carries the `P`-invariants short exactness; it feeds
the coinflation half `δ_comp_coinflationHomology`. Assembled by rewriting both
`deflationHomology` via `deflationHomology_eq` and chaining
`δ_comp_coinflationHomology` (coinflation half) with `δ_comp_coeffNorm`
(coefficient-norm half). -/
-- blueprint.tex profinite-cohom:tate-les (homology δ vs deflationHomology; degrees (1,0))
theorem δ_comp_deflationHomology
    (hT'' : (T.map (Rep.quotientToCoinvariantsFunctor (k := k) P)).ShortExact)
    (i j : ℕ) (hij : j + 1 = i) :
    groupHomology.δ hT i j hij ≫ deflationHomology T.X₁ P j
      = deflationHomology T.X₃ P i ≫ groupHomology.δ hT' i j hij := by
  -- Unfold both `deflationHomology` and chain the coinflation half
  -- (`δ_comp_coinflationHomology`) with the coefficient-norm half
  -- (`δ_comp_coeffNorm`). The `congrArg` steps (rather than `rw`) let `exact`
  -- unification discharge the `groupHomology _ _` vs `(functor _).obj _` defeq,
  -- which otherwise defeats `rw`'s motive type-checking (cf. `deflationHomology_as_map`).
  -- Unfold both `deflationHomology`; then chain the coinflation and
  -- coefficient-norm halves with `.trans`, building each step as a term (via
  -- `congrArg` / `Category.assoc`) so full-transparency defeq closes the
  -- `groupHomology _ _` vs `(functor _).obj _` gaps that defeat `rw`'s motive.
  rw [deflationHomology_eq, deflationHomology_eq]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (groupHomology.functor k (G ⧸ P) j).map (coeffNorm T.X₁ P))
    (δ_comp_coinflationHomology hT P hT'' i j hij)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (coinflationHomology T.X₃ P i ≫ ·)
    (δ_comp_coeffNorm P hT' hT'' i j hij)).trans ?_
  exact (Category.assoc _ _ _).symm

end DeflationHomologyDelta

section TateDeltaDeflationNaturality

/-!
## δ commutes with `deflation` (the Tate-δ half of profinite Tate-δ naturality)

For a finite group `Ḡ`, a normal subgroup `P ≤ Ḡ`, a short exact sequence
`T : 0 → B₁ → B₂ → B₃ → 0` of `Rep k Ḡ`-modules that stays short exact after
taking `P`-fixed points (`T.map (Rep.quotientToInvariantsFunctor P)` short
exact), and every `i ≤ -1`, the Tate connecting map `TateCohomology.δ`
commutes with the change-of-group deflation `deflation` (`Ĥⁱ(Ḡ,B) ⟶ Ĥⁱ(Ḡ/P,Bᴾ)`):

  `TateCohomology.δ hT i ≫ deflation B₁ P (i+1) = deflation B₃ P i ≫ TateCohomology.δ hT' i`.

This is the `deflation` half of the naturality square used to build the
negative/integral profinite Tate connecting map (`profinite-cohom-5-2-1-1`);
it is the δ-analogue of `deflation_naturality` (which handles coefficient
morphisms `f : A ⟶ B`).

Mirroring the case split used for `deflation` itself, the proof is degreewise.
Since the source degree `i` and the target degree `i+1` land in different
clauses of `deflation`, the break points are at `i = -1`, `i = -2`, and
`i ≤ -3`:
* `i = -1`  : source `deflation _ P (-1)` = `deflationTateNegOne`,
              target `deflation _ P 0` = `deflationTateZero`;
* `i = -2`  : source `deflationTateNeg`, target `deflationTateNegOne`;
* `i ≤ -3`  : both `deflationTateNeg`.
-/

variable {k : Type u} [CommRing k]
variable {G : Type u} [Group G] [Finite G]
  {T : ShortComplex (Rep k G)} (hT : T.ShortExact)
  (P : Subgroup G) [P.Normal] [Finite P]
  (hT' : (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).ShortExact)

-- `G/P` is finite because `G` is; needed for its Tate cohomology.
noncomputable instance : Fintype (G ⧸ P) := Fintype.ofFinite _

omit [Finite G] in
/-- **Naturality of the deflation coefficient morphism** `deflCoeff` in the
coefficient module.  On underlying vectors it is `N_P (h x) = h (N_P x)`, i.e.
`h` commutes with the norm endomorphism because `h` is `G`-equivariant
(`hom_comm_apply`); combines the naturality of the coinvariant projection with
`coeffNorm_naturality`. -/
private lemma deflCoeff_naturality {A B : Rep k G} (h : A ⟶ B) :
    h ≫ deflCoeff B P
      = deflCoeff A P
        ≫ (Rep.resFunctor (QuotientGroup.mk' P)).map
            ((Rep.quotientToInvariantsFunctor (k := k) P).map h) := by
  apply Rep.hom_ext
  ext x
  change normEndo B P (h.hom x) = h.hom (normEndo A P x)
  simp only [normEndo_apply, map_sum]
  exact Finset.sum_congr rfl fun τ _ => (hom_comm_apply h (τ : G) x).symm

omit [Finite G] in
/-- **The group-homology connecting map commutes with `deflationHomology`.**
(`\label{profinite-cohom:tate-les-mathlib}`, homology core of the degrees `≤ -3`
clause.)  For a finite group `G`, a normal subgroup `P`, a short exact sequence
`T` that stays short exact on `P`-invariants (`hT'`), and `n ≥ 2`, the
group-homology connecting maps `Hₙ(G,·) ⟶ H_{n-1}(G,·)` over `G` and `G/P`
commute with the change-of-group deflation `deflationHomology`
(`= coinflationHomology ≫ coeffNorm`).

Route: fuse `deflationHomology` into one `groupHomology.map (mk' P) (deflCoeff)`
(`deflationHomology_eq_map`), then apply the `(φ, f)`-naturality of the
group-homology connecting map (`groupHomology_map_δ_naturality`) for the group
homomorphism `mk' P` and the coefficient family `deflCoeff`, whose naturality in
the coefficients is `deflCoeff_naturality`. -/
-- blueprint.tex profinite-cohom:tate-les (δ commutes with deflationHomology; homology core)
theorem groupHomology_δ_comp_deflationHomology (n : ℕ) (hn : 2 ≤ n) :
    groupHomology.δ hT n (n - 1) (by omega) ≫ deflationHomology T.X₁ P (n - 1)
      = deflationHomology T.X₃ P n ≫ groupHomology.δ hT' n (n - 1) (by omega) := by
  rw [deflationHomology_eq_map, deflationHomology_eq_map]
  exact groupHomology_map_δ_naturality (QuotientGroup.mk' P) hT hT'
    (deflCoeff T.X₁ P) (deflCoeff T.X₂ P) (deflCoeff T.X₃ P)
    (deflCoeff_naturality P T.f) (deflCoeff_naturality P T.g) n (n - 1) (by omega)

/-- **The Tate-δ deflation naturality square** (`\label{profinite-cohom:tate-les-mathlib}`,
deflation half): the shared LHS = RHS equation asserting that the Tate connecting
map `TateCohomology.δ` commutes with the change-of-group deflation
`deflation` on both the sub-object `B₁ = T.X₁` (at degree `i+1`) and the quotient
`B₃ = T.X₃` (at degree `i`), degree-generic in `i ≤ -1`. -/
-- blueprint.tex profinite-cohom:tate-les (δ commutes with deflation; i ≤ -1)
-- Transparent wrapper: a `Prop` abbreviation for one commuting square.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
def TateδDeflationSquare (i : ℤ) (hi : i ≤ -1) : Prop :=
    TateCohomology.δ hT i ≫ deflation T.X₁ P (i + 1) (by omega)
      = deflation T.X₃ P i (by omega) ≫ TateCohomology.δ hT' i

set_option backward.isDefEq.respectTransparency false in
/-- **Degree `-2` clause** of Tate-δ deflation naturality: source deflation is
the homology-duality deflation `deflationTateNeg` and target deflation is the
coefficient norm `deflationTateNegOne`. Combine the homology-duality identity
`tateNegIsoHomology` with the coinflation/coefficient-norm δ-compatibilities. -/
-- blueprint.tex profinite-cohom:tate-les (δ vs deflation, degree -2 clause)
-- Length (~85 lines): necessary as a single argument — it glues four already-extracted
-- lemmas (`groupHomology_map_δ_naturality`, `tateNegTwo_tateδ_conj_eq_homologyδ` twice,
-- `deflationTateNegOne_conj`, `modifiedHomologyZeroToHomologyZero_comp_deflationHomology`)
-- through one monic postcomposition; most lines are the `have` statements of the legs. No
-- further general lemma is visible (the legs are specific to degree `-2`); the strategy is
-- not circular; the term-mode tail is forced by the statement-level
-- `tateCohomology`/`tateCohomologyFunctor.obj` spelling (upstream annotation).
theorem tateδ_comp_deflation_negTwo (i : ℤ) (hi : i ≤ -1) (h2 : i = -2) :
    TateδDeflationSquare hT P hT' i hi := by
  subst h2
  -- Normalise the target degree `-2 + 1` to `-1` propositionally (the `Int.reduceAdd`
  -- simproc; a `change` here did the arithmetic by `whnf` and cost ~120000 heartbeats) and
  -- resolve each deflation to its degree-specific form: the source (degree `-2`)
  -- is the homology-duality `deflationTateNeg` (n = 1); the target (degree `-1`)
  -- is the coefficient-norm `deflationTateNegOne`.
  unfold TateδDeflationSquare
  simp only [Int.reduceAdd]
  rw [deflation_apply_negOne T.X₁ P (by norm_num),
      deflation_apply_neg T.X₃ P (-2) (by norm_num) 1 (by norm_num)]
  -- Homology-level δ-compatibility in the degree pair `(1, 0)`, obtained (as in
  -- the degrees `≤ -3` clause) from the fused change-of-group naturality of the
  -- group-homology connecting map; no coinvariants short exactness is needed.
  have DH : groupHomology.δ hT 1 0 rfl ≫ deflationHomology T.X₁ P 0
      = deflationHomology T.X₃ P 1 ≫ groupHomology.δ hT' 1 0 rfl := by
    rw [deflationHomology_eq_map, deflationHomology_eq_map]
    exact groupHomology_map_δ_naturality (QuotientGroup.mk' P) hT hT'
      (deflCoeff T.X₁ P) (deflCoeff T.X₂ P) (deflCoeff T.X₃ P)
      (deflCoeff_naturality P T.f) (deflCoeff_naturality P T.g) 1 0 rfl
  -- The two coefficient-level `TateCohomology.δ ↔ homology δ` bridges, in eqToHom-free form
  -- (the raw bridge carries `eqToHom` for the degree witness `-2 + 1 = -1`,
  -- which is `rfl`, hence removable).
  -- Conjugated (leading-`inv`) bridges, eqToHom-free: the raw bridge's `eqToHom`
  -- (for `-2 + 1 = -1`) is definitionally the identity, so `exact` closes them.
  have B1c : (tateNegIsoHomology T.X₃ (-2) 1 (by norm_num)).inv ≫ TateCohomology.δ hT (-2) ≫
        (modifiedHomologyZeroIsoTateNegOne T.X₁).inv ≫ modifiedHomologyZeroToHomologyZero T.X₁
      = groupHomology.δ hT 1 0 rfl := tateNegTwo_tateδ_conj_eq_homologyδ hT
  have B2c : (tateNegIsoHomology (Rep.quotientToInvariants T.X₃ P) (-2) 1 (by norm_num)).inv ≫
        TateCohomology.δ hT' (-2) ≫
        (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants T.X₁ P)).inv
          ≫ modifiedHomologyZeroToHomologyZero (Rep.quotientToInvariants T.X₁ P)
      = groupHomology.δ hT' 1 0 rfl := tateNegTwo_tateδ_conj_eq_homologyδ hT'
  -- Precomposed (leading-`hom`) form of the source bridge.
  have B1 := (Iso.inv_comp_eq _).mp B1c
  -- `deflationTateNegOne` followed by the target presentation-inverse is the raw
  -- coefficient-norm `mapQ` preceded by the source presentation-inverse
  -- (`deflationTateNegOne_conj`), in the `Rep.quotientToInvariants`-shaped form matching the
  -- H₀ mono naturality lemma below.
  have conj := (Iso.eq_inv_comp (modifiedHomologyZeroIsoTateNegOne T.X₁)).mpr
    (deflationTateNegOne_conj T.X₁ P)
  -- Coefficient-level (no-`TateCohomology.δ`) reduction of the target leg
  -- `deflationTateNegOne ≫ (target presentation-inverse) ≫ (H₀ mono)` to
  -- `(source presentation-inverse) ≫ (H₀ mono) ≫ deflationHomology`, combining
  -- `conj` with the H₀ mono naturality (2-3).
  have stepA : deflationTateNegOne T.X₁ P
        ≫ (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants T.X₁ P)).inv
        ≫ modifiedHomologyZeroToHomologyZero (Rep.quotientToInvariants T.X₁ P)
      = (modifiedHomologyZeroIsoTateNegOne T.X₁).inv
        ≫ modifiedHomologyZeroToHomologyZero T.X₁ ≫ deflationHomology T.X₁ P 0 := by
    rw [← Category.assoc, conj, Category.assoc]
    exact congrArg (fun f => (modifiedHomologyZeroIsoTateNegOne T.X₁).inv ≫ f)
      (modifiedHomologyZeroToHomologyZero_comp_deflationHomology T.X₁ P)
  -- Postcompose by the (monic) inclusion of the target modified homology into
  -- full `H₀ = A^P_{G/P}`, then reduce both legs to the homology connecting map.
  -- The reduction is done in term-mode (`calc` with `Category.assoc`, `congrArg`
  -- and `reassoc_of%` terms) because the `tateCohomology`/`tateCohomologyFunctor.obj`
  -- and `modifiedHomologyZero`/`ModuleCat.of _` defeqs block `rw`/`simp`'s motive
  -- check at reducible transparency but are fine for term elaboration.
  rw [← cancel_mono ((modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants T.X₁ P)).inv ≫
        modifiedHomologyZeroToHomologyZero (Rep.quotientToInvariants T.X₁ P))]
  set Q := (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants T.X₁ P)).inv ≫
        modifiedHomologyZeroToHomologyZero (Rep.quotientToInvariants T.X₁ P) with hQ
  -- Source leg: reduce `TateCohomology.δ ≫ deflationTateNegOne ≫ Q` to
  -- `tn3.hom ≫ deflationHomology X₃ 1 ≫ δ'` (via `stepA`, source bridge `B1`, `DH`).
  have lhsRed : (TateCohomology.δ hT (-2) ≫ deflationTateNegOne T.X₁ P) ≫ Q
      = (tateNegIsoHomology T.X₃ (-2) 1 (by norm_num)).hom
        ≫ deflationHomology T.X₃ P 1 ≫ groupHomology.δ hT' 1 0 rfl :=
    (Category.assoc _ _ _).trans
      ((congrArg (TateCohomology.δ hT (-2) ≫ ·) stepA).trans
        (((reassoc_of% B1) (deflationHomology T.X₁ P 0)).trans
          (congrArg ((tateNegIsoHomology T.X₃ (-2) 1 (by norm_num)).hom ≫ ·) DH)))
  -- Target leg: reduce `deflationTateNeg ≫ tateδ' ≫ Q` to the same middle term
  -- (via `deflationTateNeg_eq` and the target bridge `B2c`).
  have rhsRed : (deflationTateNeg T.X₃ P (-2) 1 (by norm_num)
        ≫ TateCohomology.δ hT' (-2)) ≫ Q
      = (tateNegIsoHomology T.X₃ (-2) 1 (by norm_num)).hom
        ≫ deflationHomology T.X₃ P 1 ≫ groupHomology.δ hT' 1 0 rfl :=
    (Category.assoc _ _ _).trans
      (((reassoc_of% (deflationTateNeg_eq T.X₃ P (-2) 1 (by norm_num)))
          (TateCohomology.δ hT' (-2) ≫ Q)).trans
        (congrArg ((tateNegIsoHomology T.X₃ (-2) 1 (by norm_num)).hom
          ≫ deflationHomology T.X₃ P 1 ≫ ·) B2c))
  exact lhsRed.trans rhsRed.symm

/-- **Degrees `≤ -3` clause** of Tate-δ deflation naturality: both source and
target deflations are the homology-duality deflation `deflationTateNeg`. The
δ-naturality follows from the homology-duality identification `tateNegIsoHomology`
together with the compatibility of the homology connecting map with coinflation
(`groupHomology.coinfNatTrans`) and the coefficient norm (`coeffNorm`). -/
-- blueprint.tex profinite-cohom:tate-les (δ vs deflation, degrees ≤ -3 clause)
theorem tateδ_comp_deflation_neg (i : ℤ) (hi : i ≤ -1) (h3 : i ≤ -3) :
    TateδDeflationSquare hT P hT' i hi := by
  unfold TateδDeflationSquare
  -- Degree bookkeeping: source degree `i` uses `n = (-i-1).toNat ≥ 2`, target
  -- degree `i+1` uses `n - 1`.  Both `Ĥ`-groups lie in the strictly-negative Tate
  -- range, so `[NeZero n]` and `[NeZero (n-1)]`.
  have hin : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
  set n := (-i - 1).toNat with hn_def
  have hnc : (n : ℤ) = -i - 1 := hin
  have hn2 : 2 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n - 1) := ⟨by omega⟩
  have hmn : i = -((n : ℤ) + 1) := by omega
  have hmn' : i + 1 = -(((n - 1 : ℕ) : ℤ) + 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; omega
  -- The two prerequisite lemmas.
  --  `tateNegIsoHomology` intertwines `TateCohomology.δ` with `groupHomology.δ` over `G`…
  have HG := tateNegIsoHomology_intertwines_δ hT n i hmn hmn'
  --  …and over `G/P` (SES `T.map (quotientToInvariantsFunctor P)`, whose objects
  --    are definitionally `Rep.quotientToInvariants T.Xⱼ P`); re-spell its duality isos in the
  --    `Rep.quotientToInvariants` form used by `deflationTateNeg` (defeq, so `rfl`).
  -- Keep the `G/P`-side connecting-map identity entirely in the
  -- `(T.map quotientToInvariantsFunctor P)` spelling produced by `hT'`: this
  -- avoids any `rw` crossing the (defeq but syntactically distinct) boundary
  -- between `(T.map Q).Xⱼ` and `Rep.quotientToInvariants T.Xⱼ P` in the `TateCohomology.δ` factor.
  have HGP := tateNegIsoHomology_intertwines_δ hT' n i hmn hmn'
  --  δ commutes with `deflationHomology`.
  have H33 := groupHomology_δ_comp_deflationHomology hT P hT' n hn2
  -- Reduce the source `TateCohomology.δ` factor (over `G`) to the group-homology connecting
  -- map.  The `G`-side isos carry no `Fintype`-diamond, so this is a clean `rw`.
  have eG : TateCohomology.δ hT i
      = (tateNegIsoHomology T.X₃ i n hmn).hom
        ≫ groupHomology.δ hT n (n - 1) (by omega)
        ≫ (tateNegIsoHomology T.X₁ (i + 1) (n - 1) hmn').inv := by
    rw [← HG]
    simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- Move the `G/P` connecting map across `tateNegIsoHomology` (single spelling).
  have keyB : (tateNegIsoHomology
        (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).X₃ i n hmn).inv
        ≫ TateCohomology.δ hT' i
      = groupHomology.δ hT' n (n - 1) (by omega)
        ≫ (tateNegIsoHomology
            (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).X₁ (i + 1) (n - 1) hmn').inv := by
    rw [Iso.eq_comp_inv, Category.assoc]
    exact HGP
  -- Expand both deflations (both are `deflationTateNeg` for `i ≤ -3`).
  rw [deflation_apply_neg T.X₁ P (i + 1) (by omega) (n - 1) hmn',
      deflation_apply_neg T.X₃ P i (by omega) n hmn,
      deflationTateNeg_eq, deflationTateNeg_eq, eG]
  -- Cancel the `G`-side `tateNegIsoHomology` pair, then apply `H33`.
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% H33]
  -- Goal:  a3.hom ≫ dh3 ≫ (δGP ≫ b1.inv) = a3.hom ≫ dh3 ≫ (b3.inv ≫ TateCohomology.δ hT' i).
  -- Reattach the shared prefix `a3.hom ≫ dh3` around `keyB`.  The `G/P`-side isos
  -- are spelled through the (defeq but distinct) deflation-section `Fintype (G/P)`
  -- instance, so this is closed by `exact` (defeq), not `rw`.
  exact congrArg (fun t => (tateNegIsoHomology T.X₃ i n hmn).hom
      ≫ deflationHomology T.X₃ P n ≫ t) keyB.symm

end TateDeltaDeflationNaturality

section H0NormSquare

/-!
## The H₀ coefficient-norm map `φ` and the tying middle square

The degree `-1`/degree `0` deflation bridge needs, at the level of `H₀`
(coinvariants), the coefficient-norm map

  `φ : A_G ⟶ (A^U)_{G/U}`

and the commuting square relating it to the tying norm
`N : A_G → A^G` (`TateCohomology.normCoinvariantsToInvariants`) via the identity
coefficient inclusion `A^G → (A^U)^{G/U}` (`invariantsInclToFixed`). The
load-bearing identity `invariantsInclToFixed_tateNorm` (`N_G = N_{G/U} ∘ N_U` on
invariants) makes the square hold; this section is the packaging.
-/

open TateCohomology CategoryTheory CategoryTheory.Limits

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
  (U : Subgroup G) [U.Normal]

/-- The **coinvariants-of-coinvariants** identification (the `H₀` shadow of
`infCoinvCoeffIso`): `A_G ≅ (A_U)_{G/U}`, i.e.
`(coinvariantsFunctor k G).obj A ≅ (coinvariantsFunctor k (G ⧸ U)).obj
(quotientToCoinvariants A U)`. Forward sends `mk_G x ↦ mk_{G/U}(mk_U x)`; the
inverse descends `mk_G` through the two coinvariant layers. -/
-- blueprint.tex profinite-cohom:deflation (H₀ shadow of the third-iso transport)
noncomputable def coinvDoubleIso :
    (coinvariantsFunctor k G).obj A ≅
      (coinvariantsFunctor k (G ⧸ U)).obj (quotientToCoinvariants A U) :=
  LinearEquiv.toModuleIso <|
    { toFun :=
        Coinvariants.lift A.ρ
          (Coinvariants.mk ((quotientToCoinvariants A U).ρ) ∘ₗ
            Coinvariants.mk (A.ρ.comp U.subtype))
          (fun g => LinearMap.ext fun x => by
            simp only [LinearMap.coe_comp, Function.comp_apply]
            rw [← Representation.toCoinvariants_mk A.ρ U g x]
            exact Coinvariants.mk_self_apply ((quotientToCoinvariants A U).ρ)
              (g : G ⧸ U) (Coinvariants.mk (A.ρ.comp U.subtype) x))
      map_add' := map_add _
      map_smul' := map_smul _
      invFun :=
        Coinvariants.lift ((quotientToCoinvariants A U).ρ)
          (Coinvariants.lift (A.ρ.comp U.subtype) (Coinvariants.mk A.ρ)
            (fun u => LinearMap.ext fun x =>
              Coinvariants.mk_self_apply A.ρ (u : G) x))
          (fun q => LinearMap.ext fun y => by
            refine QuotientGroup.induction_on q fun g => ?_
            refine Coinvariants.induction_on y fun x => ?_
            simp only [LinearMap.coe_comp, Function.comp_apply]
            rw [show (quotientToCoinvariants A U).ρ (g : G ⧸ U)
                  (Coinvariants.mk (A.ρ.comp U.subtype) x)
                = Coinvariants.mk (A.ρ.comp U.subtype) (A.ρ g x) from rfl,
                Coinvariants.lift_mk, Coinvariants.lift_mk]
            exact Coinvariants.mk_self_apply A.ρ g x)
      left_inv := fun z => by
        refine Coinvariants.induction_on z fun x => ?_
        rfl
      right_inv := fun y => by
        refine Coinvariants.induction_on y fun w => ?_
        refine Coinvariants.induction_on w fun x => ?_
        rfl }

@[simp]
lemma coinvDoubleIso_hom_apply_mk (x : A.V) :
    (coinvDoubleIso A U).hom (Coinvariants.mk A.ρ x)
      = Coinvariants.mk ((quotientToCoinvariants A U).ρ)
          (Coinvariants.mk (A.ρ.comp U.subtype) x) :=
  rfl

variable [Finite G] [Finite U]

-- `G/U` is finite because `G` is; needed for the `G/U`-norm on `(A^U)_{G/U}`.
noncomputable instance : Fintype (G ⧸ U) := Fintype.ofFinite _

/-- **The H₀ coefficient-norm deflation map** `φ : A_G ⟶ (A^U)_{G/U}`
(`\label{profinite-cohom:deflation}`, degree-`0`/degree-`-1` bridge): the
coinvariants image of the coefficient norm `coeffNorm A U : A_U → A^U`,
precomposed with the coinvariants-of-coinvariants identification
`coinvDoubleIso` (`A_G ≅ (A_U)_{G/U}`). -/
-- blueprint.tex profinite-cohom:deflation (H₀ coefficient-norm map φ)
noncomputable def h0CoeffNorm :
    (coinvariantsFunctor k G).obj A ⟶
      (coinvariantsFunctor k (G ⧸ U)).obj (Rep.quotientToInvariants A U) :=
  (coinvDoubleIso A U).hom ≫ (coinvariantsFunctor k (G ⧸ U)).map (coeffNorm A U)

attribute [implicit_reducible] h0CoeffNorm

omit [Finite G] in
lemma h0CoeffNorm_apply_mk (x : A.V) :
    (h0CoeffNorm A U).hom (Coinvariants.mk A.ρ x)
      = Coinvariants.mk ((Rep.quotientToInvariants A U).ρ) (normToInvariants A U x) := by
  change (Representation.Coinvariants.map _ _ (coeffNorm A U).hom)
      ((coinvDoubleIso A U).hom (Coinvariants.mk A.ρ x)) = _
  rw [coinvDoubleIso_hom_apply_mk, Representation.Coinvariants.map_mk]
  rfl

/-- **The tying middle square** (`\label{profinite-cohom:deflation}`): the
coefficient-norm map `φ = h0CoeffNorm` intertwines the tying norm
`N : A_G → A^G` (`normCoinvariantsToInvariants`) with its `G/U`-analogue via the
identity coefficient inclusion `A^G → (A^U)^{G/U}` (`invariantsInclToFixed`).
Proved on generators by `invariantsInclToFixed_tateNorm` (`N_G = N_{G/U} ∘ N_U`). -/
-- blueprint.tex profinite-cohom:deflation (tying middle square)
theorem normCoinvariantsToInvariants_comp_invariantsInclToFixed :
    normCoinvariantsToInvariants A ≫ ModuleCat.ofHom (invariantsInclToFixed A U)
      = h0CoeffNorm A U ≫ normCoinvariantsToInvariants (Rep.quotientToInvariants A U) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  refine Coinvariants.induction_on z fun x => ?_
  change invariantsInclToFixed A U (tateNormToInvariants A x)
    = normCoinvariantsToInvariants (Rep.quotientToInvariants A U)
        ((h0CoeffNorm A U).hom (Coinvariants.mk A.ρ x))
  rw [h0CoeffNorm_apply_mk]
  rw [normCoinvariantsToInvariants, ModuleCat.ofHom_apply,
    Representation.Coinvariants.lift_mk, ← tateNormToInvariants]
  exact invariantsInclToFixed_tateNorm A U x

open CategoryTheory.Limits

/-- The range of the tying norm `N_G : A_G → A^G`
(`normCoinvariantsToInvariants`) equals the norm submodule `N_G A ⊆ A^G`
(`normSubmodule`): both are the image of the corestricted norm endomorphism
`A.ρ.norm.codRestrict A.ρ.invariants`, one read off the coinvariants `A_G`, the
other off `A.V` directly (`Coinvariants.mk` is surjective, so the two ranges
coincide). -/
-- blueprint.tex profinite-cohom:deflation (ii) (range N_G = N_G A)
lemma range_normCoinvariantsToInvariants :
    LinearMap.range (normCoinvariantsToInvariants A).hom = normSubmodule A := by
  apply le_antisymm
  · intro y hy
    rw [LinearMap.mem_range] at hy
    obtain ⟨z, rfl⟩ := hy
    refine Coinvariants.induction_on z fun x => ?_
    exact ⟨x, rfl⟩
  · intro y hy
    rw [normSubmodule, LinearMap.mem_range] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨Coinvariants.mk A.ρ x, rfl⟩

/-- **Cokernel presentation of `Ĥ⁰`.** The categorical cokernel of the tying
norm `N_G : A_G → A^G` (`normCoinvariantsToInvariants`) is the degree-`0` Tate
group `Ĥ⁰(G, A)`: `cokernel N_G ≅ A^G ⧸ range N_G = A^G ⧸ N_G A ≅ Ĥ⁰(G, A)`,
via `ModuleCat.cokernelIsoRangeQuotient`, the range/`normSubmodule`
reconciliation, and `tateCohomologyZeroIso`. -/
-- blueprint.tex profinite-cohom:deflation (ii) (cokernel N_G ≅ Ĥ⁰)
noncomputable def tateZeroCokernelIso :
    cokernel (normCoinvariantsToInvariants.{u, u} A) ≅
      (_root_.tateCohomologyFunctor 0).obj A :=
  ModuleCat.cokernelIsoRangeQuotient (normCoinvariantsToInvariants A) ≪≫
    (Submodule.quotEquivOfEq _ _ (range_normCoinvariantsToInvariants A)).toModuleIso ≪≫
    (tateCohomologyZeroIso A).symm

/-- Compatibility: the cokernel projection `cokernel N_G ↞ A^G` followed by the
presentation iso `tateZeroCokernelIso` is the canonical surjection
`tateZeroπ : A^G ↠ Ĥ⁰(G, A)`. -/
lemma cokernelπ_comp_tateZeroCokernelIso_hom :
    cokernel.π (normCoinvariantsToInvariants.{u, u} A) ≫ (tateZeroCokernelIso A).hom
      = tateZeroπ A := by
  have hmk :
      ModuleCat.ofHom (LinearMap.range (normCoinvariantsToInvariants A).hom).mkQ ≫
          (Submodule.quotEquivOfEq _ _
            (range_normCoinvariantsToInvariants A)).toModuleIso.hom
        = ModuleCat.ofHom (normSubmodule A).mkQ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  rw [tateZeroCokernelIso, tateZeroπ, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom,
    ← Category.assoc, hmk]

/-- The `inv` form of `cokernelπ_comp_tateZeroCokernelIso_hom`. -/
lemma tateZeroπ_comp_tateZeroCokernelIso_inv :
    tateZeroπ A ≫ (tateZeroCokernelIso A).inv
      = cokernel.π (normCoinvariantsToInvariants.{u, u} A) := by
  rw [← cokernelπ_comp_tateZeroCokernelIso_hom A, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

-- The epi-cancellation chase composes several presentation isos
-- (`tateZeroCokernelIso`, `tateCohomologyZeroIso`); MEASURED to build at the
-- 200000 default (hygiene-heartbeats-27-4), so no heartbeat override is needed.
/-- **The degree-`0` cokernel bridge lemma** (`\label{profinite-cohom:deflation}`,
degree-`0`/degree-`-1` bridge, cokernel side): the degree-`0` deflation
`deflationTateZero A U : Ĥ⁰(G, A) → Ĥ⁰(G/U, A^U)` is, transported across the
cokernel presentation `tateZeroCokernelIso`, exactly `cokernel.map` of the tying
middle square `normCoinvariantsToInvariants_comp_invariantsInclToFixed`
(`N_G ≫ invInclToFixed = φ ≫ N_{G/U}`). Proved by cancelling the epi `tateZeroπ`
and chasing generators through `deflationTateZero` (via
`tateZeroπ_comp_deflationTateZero`) and `cokernel.map` (via `cokernel.π_desc`). -/
-- blueprint.tex profinite-cohom:deflation (ii) (deflation = cokernel.map of the tying square)
theorem deflationTateZero_eq_cokernelMap :
    deflationTateZero A U =
      (tateZeroCokernelIso A).inv ≫
        cokernel.map (normCoinvariantsToInvariants.{u, u} A)
          (normCoinvariantsToInvariants.{u, u} (Rep.quotientToInvariants A U)) (h0CoeffNorm A U)
          (ModuleCat.ofHom (invariantsInclToFixed A U))
          (normCoinvariantsToInvariants_comp_invariantsInclToFixed A U) ≫
        (tateZeroCokernelIso (Rep.quotientToInvariants A U)).hom := by
  have hepi : Epi (tateZeroπ A) :=
    (ModuleCat.epi_iff_surjective _).2 (tateZeroπ_surjective A)
  rw [← cancel_epi (tateZeroπ A), tateZeroπ_comp_deflationTateZero,
    ← Category.assoc, tateZeroπ_comp_tateZeroCokernelIso_inv, ← Category.assoc,
    cokernel.π_desc, Category.assoc, cokernelπ_comp_tateZeroCokernelIso_hom]

/-- **Kernel presentation of degree-`(-1)` Tate cohomology, source side.** The
degree-`(-1)` Tate cohomology `Ĥ⁻¹(G, A)` is isomorphic to the *categorical*
kernel of the concrete tying norm `N_G : A_G → Aᴳ`
(`normCoinvariantsToInvariants A`), obtained from the concrete-kernel form
`tateCohomologyNegOneIsoKerNorm` (`Ĥ⁻¹ ≅ of k (ker N_G.hom)`) and
`ModuleCat.kernelIsoKer` (`kernel N_G ≅ of k (ker N_G.hom)`).  This is the
presentation under which degree-`(-1)` deflation becomes `kernel.map` of the
tying square. -/
-- blueprint.tex profinite-cohom:deflation (deg -1 kernel presentation)
noncomputable def kernelBridgeNegOne :
    (_root_.tateCohomologyFunctor (-1)).obj A ≅ kernel (normCoinvariantsToInvariants A) :=
  tateCohomologyNegOneIsoKerNorm A ≪≫
    (ModuleCat.kernelIsoKer (normCoinvariantsToInvariants A)).symm

omit [Finite G] in
/-- The kernel-of-norm presentation `tateCohomologyNegOneIsoKerNorm`, followed by
the underlying-submodule inclusion `ker N_G ↪ A_G`, equals the tying map
`tateNegOneToH0` into `H₀` composed with the `H₀ ≅ A_G` identification. Both send
a degree-`(-1)` class to its representative in the coinvariants `A_G`. -/
private lemma tateCohomologyNegOneIsoKerNorm_hom_ker_ι (A : Rep k G) [Finite G] :
    (tateCohomologyNegOneIsoKerNorm A).hom
        ≫ ModuleCat.ofHom (LinearMap.ker (normCoinvariantsToInvariants A).hom).subtype
      = tateNegOneToH0 A ≫ (groupHomology.H0Iso A).hom := by
  unfold tateCohomologyNegOneIsoKerNorm tateNegOneToH0 tateH0Norm
  simp only [Iso.trans_hom, Category.assoc, kernelCompMono_hom, kernelIsIsoComp_hom]
  rw [ModuleCat.kernelIsoKer_hom_ker_subtype, kernel.lift_ι, kernel.lift_ι]

omit [Finite G] in
/-- The degree-`(-1)` kernel bridge `kernelBridgeNegOne`, postcomposed with the
categorical kernel inclusion `kernel N_G ↪ A_G`, is the tying map
`tateNegOneToH0 ≫ (H₀ ≅ A_G)`. -/
@[reassoc]
private lemma kernelBridgeNegOne_hom_ι (A : Rep k G) [Finite G] :
    (kernelBridgeNegOne A).hom ≫ kernel.ι (normCoinvariantsToInvariants A)
      = tateNegOneToH0 A ≫ (groupHomology.H0Iso A).hom := by
  rw [kernelBridgeNegOne, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ModuleCat.kernelIsoKer_inv_kernel_ι]
  exact tateCohomologyNegOneIsoKerNorm_hom_ker_ι A

set_option backward.isDefEq.respectTransparency false in
open groupHomology groupCohomology in
omit [Finite G] in
/-- On the concrete modified-homology quotient, the composite
`modifiedHomologyZeroIsoTateNegOne ≫ tateNegOneToH0 ≫ (H₀ ≅ A_G)` sends the class
`[c]` of a norm-kernel element `c ∈ {}_{N_G}A` to its coinvariants class
`[c] ∈ A_G`. Proof: the concrete cycle transport reconciling the two degree-`(-1)`
presentations, discharged by `tateNegOneToH0_moduleCatHomologyClass`. -/
private lemma modHomIso_tateNegOneToH0_H0Iso_mk (A : Rep k G) [Finite G]
    (c : normKer A) :
    (groupHomology.H0Iso A).hom.hom
        ((tateNegOneToH0 A).hom
          ((modifiedHomologyZeroIsoTateNegOne A).hom.hom
            (Submodule.Quotient.mk c)))
      = ((Rep.coinvariantsMk k G).app A).hom (c : A.V) := by
  classical
  set a := (c : A.V) with ha
  have hnorm : Representation.norm A.ρ a = 0 := LinearMap.mem_ker.1 c.2
  have hcyc : a ∈ LinearMap.ker (normShortComplex A).g.hom := c.2
  have tateNorm_eq' : Rep.tateNorm A =
      (chainsIso₀ A).hom ≫ ModuleCat.ofHom (Representation.norm A.ρ) ≫
        (cochainsIso₀ A).inv := rfl
  have hmemsc : (chainsIso₀ A).inv.hom a ∈
      LinearMap.ker ((tateComplex A).sc' (-2) (-1) 0).g.hom := by
    rw [LinearMap.mem_ker, HomologicalComplex.shortComplexFunctor'_obj_g, tateComplex_d_neg_one,
      tateNorm_eq', ModuleCat.hom_comp, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.comp_apply,
      ← LinearMap.comp_apply (ModuleCat.Hom.hom (chainsIso₀ A).hom), ← ModuleCat.hom_comp,
      Iso.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply, hnorm, map_zero]
  have hcyceq :
      (ShortComplex.cyclesMap (tateComplexScNegOneIso A).inv).hom
          ((normShortComplex A).moduleCatCyclesIso.inv.hom ⟨a, hcyc⟩)
        = ((tateComplex A).sc' (-2) (-1) 0).moduleCatCyclesIso.inv.hom
            ⟨(chainsIso₀ A).inv.hom a, hmemsc⟩ := by
    apply (ModuleCat.mono_iff_injective
      ((tateComplex A).sc' (-2) (-1) 0).iCycles).1 inferInstance
    -- Mathlib v4.36 (leanprover-community/mathlib4#45589) shifts the elementwise `iCycles`
    -- spelling to `ModuleCat.Hom.hom`, so the `ConcreteCategory.hom`-keyed
    -- `moduleCatCyclesIso_inv_iCycles_apply` no longer `rw`-matches the goal.  Restate it
    -- goal-spelled as a ∀-`have` (defeq to the generated lemma) and fire it per short complex.
    have hinv : ∀ (S : ShortComplex (ModuleCat k)) [S.HasHomology]
        (x : LinearMap.ker S.g.hom),
        S.iCycles.hom (S.moduleCatCyclesIso.inv.hom x) = (x : S.X₂) :=
      fun S _ x => ShortComplex.moduleCatCyclesIso_inv_iCycles_apply S x
    rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply, hinv, hinv]
    rfl
  have hBrel : (normShortComplex A).moduleCatHomologyIso.inv.hom
        (Submodule.Quotient.mk ⟨a, hcyc⟩)
      = (normShortComplex A).homologyπ.hom
          ((normShortComplex A).moduleCatCyclesIso.inv.hom ⟨a, hcyc⟩) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  have hnat : (ShortComplex.homologyMap (tateComplexScNegOneIso A).inv).hom
        ((normShortComplex A).homologyπ.hom
          ((normShortComplex A).moduleCatCyclesIso.inv.hom ⟨a, hcyc⟩))
      = ((tateComplex A).sc' (-2) (-1) 0).homologyπ.hom
          ((ShortComplex.cyclesMap (tateComplexScNegOneIso A).inv).hom
            ((normShortComplex A).moduleCatCyclesIso.inv.hom ⟨a, hcyc⟩)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ShortComplex.homologyπ_naturality,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  have hDrel : ((tateComplex A).sc' (-2) (-1) 0).homologyπ.hom
        (((tateComplex A).sc' (-2) (-1) 0).moduleCatCyclesIso.inv.hom
          ⟨(chainsIso₀ A).inv.hom a, hmemsc⟩)
      = ((tateComplex A).sc' (-2) (-1) 0).moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk ⟨(chainsIso₀ A).inv.hom a, hmemsc⟩) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  have hARG : (modifiedHomologyZeroIsoTateNegOne A).hom.hom (Submodule.Quotient.mk c)
      = ((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom
          (((tateComplex A).sc' (-2) (-1) 0).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk ⟨(chainsIso₀ A).inv.hom a, hmemsc⟩)) := by
    rw [modifiedHomologyZeroIsoTateNegOne, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
      Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, ModuleCat.hom_comp, ModuleCat.hom_comp,
      ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      show (modifiedHomologyZeroIsoNormShortComplexH A).hom.hom (Submodule.Quotient.mk c)
          = Submodule.Quotient.mk (⟨a, hcyc⟩ : LinearMap.ker (normShortComplex A).g.hom)
        from rfl,
      hBrel, ShortComplex.homologyMapIso_inv, hnat, hcyceq, hDrel]
    -- the two sides are typed in `(tateCohomologyFunctor (-1)).obj A` resp.
    -- `(tateComplex A).homology (-1)` (plain Mathlib def, the upstream seam of this lemma);
    -- `rw`'s reducible `rfl` does not unfold it, `with_implicit rfl` does (the `.implicit`
    -- re-check names no CFT constant, scripts/seamprobe.py)
    rfl
  have hkey : (tateNegOneToH0 A).hom
      (((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom
        (((tateComplex A).sc' (-2) (-1) 0).moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk ⟨(chainsIso₀ A).inv.hom a, hmemsc⟩)))
      = (groupHomology.H0Iso A).inv.hom (((Rep.coinvariantsMk k G).app A).hom a) :=
    tateNegOneToH0_moduleCatHomologyClass A a hnorm
  rw [hARG, hkey, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]

omit [Finite G] in
/-- **Public restatement** of the file-private computational handle
`modHomIso_tateNegOneToH0_H0Iso_mk`, for consumers outside this module (the
`ClassFormations` residual-deflation modules used to carry byte-identical copies of its
proof): `modifiedHomologyZeroIsoTateNegOne ≫ tateNegOneToH0 ≫ (H₀ ≅ A_G)` sends the class
`[c]` of a norm-kernel element `c ∈ {}_{N_G}A` to its coinvariants class `[c] ∈ A_G`. -/
lemma H0Iso_tateNegOneToH0_modHomIso_mk (A : Rep k G) [Finite G] (c : normKer A) :
    (groupHomology.H0Iso A).hom.hom
        ((tateNegOneToH0 A).hom
          ((modifiedHomologyZeroIsoTateNegOne A).hom.hom
            (Submodule.Quotient.mk c)))
      = ((Rep.coinvariantsMk k G).app A).hom (c : A.V) :=
  modHomIso_tateNegOneToH0_H0Iso_mk A c

/-- **Bridge lemma (deg `-1`, kernel side).** Conjugated through the kernel
presentations `kernelBridgeNegOne` (`Ĥ⁻¹ ≅ kernel N`), the degree-`(-1)`
deflation `deflationTateNegOne A U` is exactly `kernel.map` of the tying
commuting square `normCoinvariantsToInvariants_comp_invariantsInclToFixed`
(from `profinite-cohom-5-2-1-1-1-1-1-1`): the vertical maps are the H₀
coefficient norm `h0CoeffNorm A U` (`A_G → (A^U)_{G/U}`) and the identity
coefficient inclusion `invariantsInclToFixed A U` (`Aᴳ → (A^U)^{G/U}`) on
invariants, so `deflationTateNegOne` sits over
`kernel (N_G) → kernel (N_{G/U})` as the induced map of the square.

The proof transports the conjugated `Submodule.mapQ` form
`deflationTateNegOne_conj` (the `coeffNormNormKer` mapQ over the
`modifiedHomologyZeroIsoTateNegOne` presentations) across the presentation isos
`tateCohomologyNegOneIsoKerNorm` / `ModuleCat.kernelIsoKer`, using that the H₀
coefficient norm `h0CoeffNorm` restricts on norm kernels to `coeffNormNormKer`.
-/
-- blueprint.tex profinite-cohom:deflation (clause (iii): deg -1 as kernel.map of the tying square)
theorem deflationTateNegOne_kernelMap :
    (kernelBridgeNegOne A).inv ≫ deflationTateNegOne A U
        ≫ (kernelBridgeNegOne (Rep.quotientToInvariants A U)).hom
      = kernel.map (f := normCoinvariantsToInvariants A)
          (normCoinvariantsToInvariants (Rep.quotientToInvariants A U))
          (h0CoeffNorm A U) (ModuleCat.ofHom (invariantsInclToFixed A U))
          (normCoinvariantsToInvariants_comp_invariantsInclToFixed A U) := by
  -- Precompose with the iso `K(A) = P(A).hom ≫ kernelBridge(A).hom` (epi).
  have : IsIso ((modifiedHomologyZeroIsoTateNegOne A).hom
      ≫ (kernelBridgeNegOne A).hom) := inferInstance
  refine (cancel_epi ((modifiedHomologyZeroIsoTateNegOne A).hom
      ≫ (kernelBridgeNegOne A).hom)).1 ?_
  -- Unfold deflation and cancel the presentation/bridge isos on the LHS.
  unfold deflationTateNegOne
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  -- Cancel the mono `kernel.ι N_{A^U}`.
  refine (cancel_mono (kernel.ι (normCoinvariantsToInvariants (Rep.quotientToInvariants A U)))).1 ?_
  simp only [Category.assoc, kernel.lift_ι]
  rw [kernelBridgeNegOne_hom_ι (Rep.quotientToInvariants A U), kernelBridgeNegOne_hom_ι_assoc A]
  -- Check on generators `[c]`, `c ∈ {}_{N_G}A`.
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp only [ModuleCat.hom_comp]
  change (groupHomology.H0Iso (Rep.quotientToInvariants A U)).hom.hom
      ((tateNegOneToH0 (Rep.quotientToInvariants A U)).hom
        ((modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants A U)).hom.hom
          (Submodule.Quotient.mk (coeffNormNormKer A U c))))
    = (h0CoeffNorm A U).hom
      ((groupHomology.H0Iso A).hom.hom
        ((tateNegOneToH0 A).hom
          ((modifiedHomologyZeroIsoTateNegOne A).hom.hom (Submodule.Quotient.mk c))))
  rw [modHomIso_tateNegOneToH0_H0Iso_mk (Rep.quotientToInvariants A U) (coeffNormNormKer A U c),
    modHomIso_tateNegOneToH0_H0Iso_mk A c,
    show ((Rep.coinvariantsMk k G).app A).hom (c : A.V)
        = Coinvariants.mk A.ρ (c : A.V) from rfl,
    h0CoeffNorm_apply_mk]
  rfl

end H0NormSquare

end ContinuousCohomology
