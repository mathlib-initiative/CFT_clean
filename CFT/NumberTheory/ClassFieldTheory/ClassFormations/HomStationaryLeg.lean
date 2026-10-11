/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerHomTN

public import CFT.RepresentationTheory.Homological.ContCohomology.Colimit

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInfResMidColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousInflationRestriction


/-!
# Hom-side stationary colimit leg (`cf:nakayama-tate-profinite`, `i = 1`)

For a profinite group `G`, a finitely generated `ℤ`-free discrete `G`-module `A`,
and a formation module `C` (`FormationModule C`), the positive-degree profinite
Tate group `tateProfinite (Hom(A,C)) 1 = colim_U H¹(G ⧸ U, Hom(A,C)^U)` is
**stationary** from any open normal `U₀` acting trivially on `A`.  This is leg
`(a)` of the `i = 1` stationary-limit clause of `cf:nakayama-tate-profinite`
(assembled in `class-formations-8-2-4`, consumed via
`nakayamaTateProfiniteOneAddEquiv`).

## Route (blueprint `cf:nakayama-tate-profinite`, case `i = 1`)

For every open normal `V ⊆ U₀`, `V` also acts trivially on `A` (`A^V = A`), so
the coefficient identification `homFixedRepIso` gives
`Hom(A,C)^V ≅ Hom(A^V, C^V) = Hom(A, C^V)`, whence
`H¹(U₀ ⧸ V, Hom(A,C)^V) ≅ H¹(U₀ ⧸ V, C^V)^{rk A} = 0` by the formation-module
axiom (I) (`IsClassModule`, condition (i)).  Inflation–restriction
(`foundations:inf-res`) then makes each inflation transition
`H¹(G ⧸ U₀, Hom(A,C)^{U₀}) ⟶ H¹(G ⧸ V, Hom(A,C)^V)` an isomorphism
(`homStationaryTransitionIso`).  A filtered colimit whose transition maps are all
isomorphisms from a cofinal object `U₀` onward is computed by that object's leg
(`homColimitLegIso`), so the colimit cocone leg
`colimit.ι (finiteLayerSystem (Hom(A,C)) 1) (op U₀)` is an isomorphism, and its
inverse packages `tateProfinite (Hom(A,C)) 1` as the finite layer
`H¹(G ⧸ U₀, Hom(A,C)^{U₀})` (`homStationaryLegAddEquiv`).

## Main declarations

* `homStationaryTransitionIso` — each inflation transition out of `U₀` is an iso
  (`class-formations-8-2-1-1`).
* `homColimitLegIso` — the colimit cocone leg at `U₀` is an iso
  (`class-formations-8-2-1-2`).
* `homStationaryLegAddEquiv` — the resulting `AddEquiv`
  `tateProfinite (Hom(A,C)) 1 ≃+ H¹(G ⧸ U₀, Hom(A,C)^{U₀})` (headline, this task);
  proved by machine-checked glue from `homColimitLegIso` and `tateProfinite_of_pos`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep

namespace ClassFieldTheory

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids; a named
-- `local instance` is `instanceReducible`, so the statements stay defeq-interchangeable with the
-- `Fintype.ofFinite _` spelling (TechDebt.md Part III, "Replacing `attribute [local instance]
-- Fintype.ofFinite`").
noncomputable local instance instFintypeOfFiniteHomStationaryLeg (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

-- `Rep ℤ H` has finite biproducts (derived from finite products), needed for the
-- `⨁`-decomposition of `Hom(A', C')` below.  A named `local instance` instead of the source's
-- file-level `attribute [local instance]` (rule 1); `HasFiniteBiproducts` is a `Prop` class.
local instance instHasFiniteBiproductsRepHomStationaryLeg {k H : Type} [Ring k]
    [Group H] : HasFiniteBiproducts (Rep.{0} k H) :=
  HasFiniteBiproducts.of_hasFiniteProducts

open ContinuousCohomology
  (IsDiscrete tateProfinite tateProfinite_of_pos finiteLayerSystem
    layerInfResMid layerInfResIndex LayerInfResIndexCat)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- **Biproduct decomposition of `Hom(A', C')` for a trivial free module `A'`**
(`tn:nakayama-tate`, Hom-vanishing core, structural step).

For a finite group `H`, a finitely generated `ℤ`-free `H`-module `A'` on which
`H` acts **trivially** (`htriv`), and any `H`-module `C'`, the internal hom
`Hom_ℤ(A', C')` splits as the finite biproduct `⨁_{basis A'} C'` of copies of
`C'` indexed by a `ℤ`-basis of `A'`: picking a basis exhibits
`A' ≅ (trivial ℤ)^{⊕ r}` as `H`-modules (equivariant precisely because `A'` is
trivial), and `ihom(⊕ ℤ, C') ≅ ∏ ihom(ℤ, C') ≅ ∏ C' ≅ ⊕ C'` (finite index).

The biproduct is indexed by `Fin (Module.finrank ℤ A')` (the `ℤ`-rank of `A'`).
This is the genuine module-theoretic content of the Hom-vanishing core; the
cohomological vanishing is assembled from it in
`isZero_tateCohomology_ihom_trivialFree`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1; `Hom(A^V,C^V) ≅ (C^V)^{rk A}` at a
-- trivial-action layer) / tn:nakayama-tate (formation axiom (I), Hom form)
-- Long proof (≈88 lines, PORT_STANDARD rule 7).  Necessary? Mostly: it writes down a
-- `Bicone` by hand — two families of equivariant maps (evaluation at a basis vector and the
-- rank-one inclusions), each with its `isIntertwining'` obligation, then `ι_π` and the total
-- identity.  General lemma to extract? The basis-completeness step `hbasis`
-- (`∑ j, smulRight (b.coord j) (ψ (b j)) = ψ`) is the only reusable piece and has one user;
-- the decomposition of `Rep.ihom` of a trivial free module is not in Mathlib, so no
-- construction here is wrong.  Strategy: direct and not circular; a route through
-- `Rep.ihom` preserving biproducts would need that preservation lemma first (not available).
noncomputable def ihomTrivialFreeBiprodIso {k : Type} [CommRing k] [StrongRankCondition k]
    {H : Type} [Group H]
    (A' C' : Rep k H) [Module.Finite k A'] [Module.Free k A']
    (htriv : ∀ (h : H) (a : A'), A'.ρ h a = a) :
    (Rep.ihom A').obj C' ≅
      ⨁ (fun _ : Fin (Module.finrank k A') => C') := by
  classical
  -- A `k`-basis of the finitely generated free module `A'`, indexed by its rank.
  -- (The construction is stated for a general commutative ring `k`: keeping `k`
  -- abstract sidesteps the `AddCommGroup.toIntModule` vs `LinearMap.module`
  -- diamond that specializing to `k = ℤ` up front would trigger on `A' →ₗ[k] C'`.)
  let b := Module.finBasis k A'
  -- Evaluation-at-`b j` projections `Hom(A', C') ⟶ C'`.  These are `H`-equivariant
  -- precisely because `A'` carries the trivial action (`htriv`):
  -- `(g • φ)(b j) = C'.ρ g (φ (A'.ρ g⁻¹ (b j))) = C'.ρ g (φ (b j))`.
  let p : (j : Fin (Module.finrank k A')) → ((Rep.ihom A').obj C' ⟶ C') := fun j =>
    Rep.ofHom
      { toFun := fun φ => φ (b j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        isIntertwining' := fun g => by
          refine LinearMap.ext fun φ => ?_
          simp only [LinearMap.coe_mk, AddHom.coe_mk,
            Representation.linHom_apply, LinearMap.comp_apply, htriv] }
  -- Rank-one inclusions `C' ⟶ Hom(A', C')`, `c ↦ (b.coord j) • c`; again equivariant
  -- by triviality of the `A'`-action together with `k`-linearity of `C'.ρ g`.
  let s : (j : Fin (Module.finrank k A')) → (C' ⟶ (Rep.ihom A').obj C') := fun j =>
    Rep.ofHom
      { toFun := fun c => LinearMap.smulRight (b.coord j) c
        map_add' := fun c c' => by
          refine LinearMap.ext fun a => ?_
          simp only [LinearMap.smulRight_apply, LinearMap.add_apply, smul_add]
        map_smul' := fun r c => by
          refine LinearMap.ext fun a => ?_
          simp only [LinearMap.smulRight_apply, RingHom.id_apply, LinearMap.smul_apply]
          exact smul_comm _ r c
        isIntertwining' := fun g => by
          refine LinearMap.ext fun c => LinearMap.ext fun x => ?_
          simp only [LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.smulRight_apply, Representation.linHom_apply, LinearMap.comp_apply,
            htriv, map_smul] }
  -- Composition of an inclusion with a projection: `s j ≫ p j' = (b.coord j (b j')) • 𝟙`.
  have hsp : ∀ (j j' : Fin (Module.finrank k A')) (c : C'),
      (s j ≫ p j') c = b.coord j (b j') • c := fun j j' c => rfl
  -- The two families exhibit `Hom(A', C')` as the biproduct `⨁_{j} C'`.
  let bic : Bicone (fun _ : Fin (Module.finrank k A') => C') :=
    { pt := (Rep.ihom A').obj C'
      π := p
      ι := s
      ι_π := by
        intro j j'
        by_cases h : j = j'
        · subst h
          rw [dite_eq_left rfl]
          change s j ≫ p j = 𝟙 C'
          refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun c => ?_))
          have := hsp j j c
          rw [b.coord_apply, b.repr_self_apply, ite_eq_left rfl, one_smul] at this
          simpa using this
        · rw [dite_eq_right h]
          refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun c => ?_))
          have := hsp j j' c
          rw [b.coord_apply, b.repr_self_apply, ite_eq_right (Ne.symm h), zero_smul] at this
          simpa using this }
  -- The `total = 𝟙` identity is the completeness of the basis expansion
  -- `φ x = ∑ j (b.coord j x) • φ (b j)`.
  -- Basis-completeness identity, stated for a genuine linear map `ψ : A' →ₗ[k] C'`.
  -- Stated for a genuine linear map `ψ : A' →ₗ[k] C'`; each `smulRight` summand is a
  -- rank-one map and the sum recovers `ψ` by completeness of the basis.
  have hbasis : ∀ ψ : ↑A' →ₗ[k] ↑C',
      ∑ j, LinearMap.smulRight (b.coord j) (ψ (b j)) = ψ := fun ψ => by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.coe_sum, Finset.sum_apply]
    calc ∑ j, (LinearMap.smulRight (b.coord j) (ψ (b j))) x
        = ∑ j, ψ (b.coord j x • b j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [LinearMap.smulRight_apply, map_smul]
      _ = ψ (∑ j, b.coord j x • b j) := (map_sum _ _ _).symm
      _ = ψ x := by
          refine congrArg _ ?_
          simp only [b.coord_apply]
          exact b.sum_repr x
  have htotal : ∑ j, bic.π j ≫ bic.ι j = 𝟙 bic.pt := by
    change ∑ j, p j ≫ s j = 𝟙 ((Rep.ihom A').obj C')
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun φ => ?_))
    -- Distribute the finite sum of morphisms, keeping everything at the carrier type.
    have hsum : (∑ j, p j ≫ s j).hom.toLinearMap φ = ∑ j, s j (p j φ) := by
      rw [Rep.sum_hom, Representation.IntertwiningMap.toLinearMap_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ => Rep.comp_apply (p j) (s j) φ
    -- `s j (p j φ) = smulRight (b.coord j) (φ (b j))` and `(𝟙).hom.toLinearMap φ = φ`
    -- both hold definitionally, so basis completeness closes the goal.
    rw [hsum]
    exact hbasis φ
  exact biproduct.uniqueUpToIso _ (isBilimitOfTotal bic htotal)

/-- **Tate `Ĥ¹`-vanishing of `Hom(A', C')` for a trivial free `A'`**
(`tn:nakayama-tate`, Hom-vanishing core, cohomological step).

For a finite group `H`, a finitely generated `ℤ`-free `H`-module `A'` on which
`H` acts trivially, and any `H`-module `C'` with `Ĥ¹(H, C') = 0`, one has
`Ĥ¹(H, Hom(A', C')) = 0`.  Route: the biproduct decomposition
`Hom(A', C') ≅ ⨁ C'` (`ihomTrivialFreeBiprodIso`), the additivity of the Tate
cohomology functor (`tateCohomologyFunctor` is `Additive`, hence preserves finite
biproducts, `Functor.mapBiproduct`), and the fact that a biproduct of zero
objects is zero. -/
-- blueprint.tex tn:nakayama-tate (formation axiom (I), i = 1, Hom form): `Ĥ¹(H,Hom(A',C'))=0`
theorem isZero_tateCohomology_ihom_trivialFree {H : Type} [Group H] [Finite H]
    (A' C' : Rep ℤ H) [Module.Finite ℤ A'] [Module.Free ℤ A']
    (htriv : ∀ (h : H) (a : A'), A'.ρ h a = a)
    (hC' : IsZero (tateCohomology C' 1)) :
    IsZero (tateCohomology ((Rep.ihom A').obj C') 1) := by
  classical
  set F := tateCohomologyFunctor (R := ℤ) (G := H) 1 with hF
  have hadd : F.Additive := by
    rw [hF]
    unfold tateCohomologyFunctor
    infer_instance
  -- `Hom(A',C') ≅ ⨁ C'`, then `Ĥ¹` additive gives `Ĥ¹(Hom) ≅ ⨁ Ĥ¹(C')`.
  -- The `ℤ`-module structure `A'.hV2` carried by the representation is only propositionally
  -- (not definitionally) equal to `AddCommGroup.toIntModule`, so `Module.Finite`/`Module.Free`
  -- synthesised by `inferInstance` land on the wrong side of the diamond.  Transport the
  -- instances onto `A'.hV2` before invoking the (ring-generic) biproduct decomposition.
  have e : A'.hV2 = AddCommGroup.toIntModule (↑A' : Type) := Subsingleton.elim _ _
  have hfin : @Module.Finite ℤ (↑A') _ _ A'.hV2 :=
    e.symm ▸ (inferInstance : Module.Finite ℤ (↑A' : Type))
  have hfree : @Module.Free ℤ (↑A') _ _ A'.hV2 :=
    e.symm ▸ (inferInstance : Module.Free ℤ (↑A' : Type))
  -- Take the rank with respect to the representation's own module structure `A'.hV2`,
  -- matching the (ring-generic) biproduct decomposition.
  set n : ℕ := @Module.finrank ℤ (↑A') _ _ A'.hV2 with hn
  have iso1 : F.obj ((Rep.ihom A').obj C') ≅
      ⨁ (fun _ : Fin n => F.obj C') :=
    F.mapIso (@ihomTrivialFreeBiprodIso ℤ _ _ H _ A' C' hfin hfree htriv) ≪≫
      F.mapBiproduct (fun _ : Fin n => C')
  refine (?_ : IsZero (⨁ (fun _ : Fin n => F.obj C'))).of_iso iso1
  -- A biproduct of zero objects is zero: `𝟙 (⨁ …) = 0` component-wise.
  rw [IsZero.iff_id_eq_zero]
  refine biproduct.hom_ext' _ _ (fun j => ?_)
  rw [Category.comp_id, comp_zero]
  exact IsZero.eq_zero_of_src hC' _

/-- The invariants `A^V` of a finitely generated `ℤ`-free representation are again finitely
generated and `ℤ`-free: a submodule of a f.g. free module over the PID `ℤ`.  (Extracted from
`homStationaryTransitionIso`, PORT_STANDARD rule 7.) -/
private theorem finite_free_quotientToInvariants {Γ : Type} [Group Γ] (A : Rep ℤ Γ)
    [Module.Finite ℤ A] [Module.Free ℤ A] (V : Subgroup Γ) [V.Normal] :
    Module.Finite ℤ (Rep.quotientToInvariants A V) ∧
      Module.Free ℤ (Rep.quotientToInvariants A V) := by
  have hAnoeth : @IsNoetherian ℤ ↑A _ _ A.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑A using 2
  have hFG := hAnoeth.noetherian
    (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2 (A.ρ.comp V.subtype))
  have hfinA : Module.Finite ℤ (Rep.quotientToInvariants A V) := by
    convert (@Module.Finite.iff_fg ℤ ↑A _ _ A.hV2
      (@Representation.invariants ℤ _ ↑A _ _ _ A.hV2
        (A.ρ.comp V.subtype))).mpr hFG using 2
    exact Subsingleton.elim _ _
  -- `isTorsionFree_int_iff_isAddTorsionFree` and Mathlib's `IsAddTorsionFree → IsTorsionFree ℤ`
  -- instance are over `AddCommGroup.toIntModule`; the hypotheses are over `A.hV2` (the default
  -- since Mathlib #44219).
  have hATF : IsAddTorsionFree ↑A :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by
        convert (inferInstance : Module.IsTorsionFree ℤ A) using 2
        exact Subsingleton.elim _ _)
  have hTFA : Module.IsTorsionFree ℤ ↑A :=
    ⟨fun r hr x y h => zsmul_right_injective (by simpa [isRegular_iff_ne_zero] using hr)
      (by simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h)⟩
  -- the invariants submodule inherits torsion-freeness (scalar action computed in `A`)
  have hTF : Module.IsTorsionFree ℤ (Rep.quotientToInvariants A V) :=
    ⟨fun r hr x y h => Subtype.ext (hTFA.isSMulRegular hr (by
      have h' := congrArg Subtype.val h
      simp at h'
      simpa only [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] using h'))⟩
  -- f.g. + torsion-free over the PID `ℤ` ⇒ free
  have hfreeA : Module.Free ℤ (Rep.quotientToInvariants A V) :=
    Module.free_of_finite_type_torsion_free'
  exact ⟨hfinA, hfreeA⟩

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **Stationarity of the inflation transitions out of a trivial-action layer**
(`cf:nakayama-tate-profinite`, `i = 1`, leg (a), step 1).

For `A` finitely generated `ℤ`-free discrete, `C` a formation module, and an open
normal `U₀` acting trivially on `A` (`htriv`, equivalently `A^{U₀} = A`), every
inflation transition `f : op U₀ ⟶ op V` of the degree-`1` Hom-side finite-layer
system (i.e. `V ⊆ U₀` open normal) is an isomorphism.

Proof route: for `V ⊆ U₀`, `V` acts trivially on `A` too, so
`Hom(A,C)^V ≅ Hom(A, C^V) ≅ (C^V)^{rk A}` (`homFixedRepIso`), whence
`H¹(U₀ ⧸ V, Hom(A,C)^V) = 0` (formation-module axiom (I)); inflation–restriction
`foundations:inf-res` then forces the inflation
`H¹(G ⧸ U₀, Hom(A,C)^{U₀}) ⟶ H¹(G ⧸ V, Hom(A,C)^V)` to be an isomorphism. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1; inflation transitions from a
-- trivial-action layer are isos) + foundations:inf-res
-- Long proof (≈80 lines, PORT_STANDARD rule 7).  Necessary? Yes: inflation–restriction,
-- the coefficient identification `homFixedRepIso`, the Tate↔ordinary bridge and the
-- class-module axiom each contribute a step, plus the triviality of the `U₀/V`-action on
-- `A^V`.  Extraction: the f.g.-free property of `A^V` (≈30 lines) was extracted as
-- `finite_free_quotientToInvariants`; the remaining blocks (`coeffIso`, `htrivRes`) are
-- specific to this layer.  Strategy: the blueprint's route, not circular.
theorem homStationaryTransitionIso (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (hA : IsDiscrete A) {C : Rep ℤ G} (fm : FormationModule C)
    (U₀ : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a)
    {V : (OpenNormalSubgroup G)ᵒᵖ} (f : Opposite.op U₀ ⟶ V) :
    IsIso ((finiteLayerSystem ((Rep.ihom A).obj C) 1).map f) := by
  -- `hA` (discreteness) is part of `port-source`'s statement but unused by this proof.
  have _ := hA
  -- The transition map of the degree-`1` finite-layer system is the inflation
  -- `inflationMap (V.unop ≤ U₀) 1` (see `FiniteLayers.finiteLayerSystem`).
  have hle :
      (V.unop : OpenNormalSubgroup G).toSubgroup ≤ (U₀ : OpenNormalSubgroup G).toSubgroup :=
    fun _ hx => (leOfHom f.unop) hx
  change IsIso (ContinuousCohomology.inflationMap (A := (Rep.ihom A).obj C) hle 1)
  -- By inflation–restriction in degree `1` (`isIso_inflationMap_one`,
  -- `foundations:inf-res`), the inflation is an isomorphism once
  -- `H¹(U₀/V, Hom(A,C)^V) = 0`.  That vanishing is the strictly-smaller remaining
  -- obligation: via the coefficient identification `homFixedRepIso`
  -- (`Hom(A,C)^V ≅ Hom(A, C^V) ≅ (C^V)^{rk A}`) and the formation-module axiom (I)
  -- (`IsClassModule`, condition (i)) transported from Tate to ordinary `H¹`.
  refine ContinuousCohomology.isIso_inflationMap_one ((Rep.ihom A).obj C) hle ?_
  -- Machine-checked coefficient-identification reduction (blueprint
  -- `cf:nakayama-tate-profinite`, i = 1, step 1).  We fold the layer subgroup
  -- `V := V.unop` and the finite quotient subgroup `H = U₀/V ⊆ G/V`, then
  -- transport the target ordinary `H¹` across the `homFixedRepIso` coefficient
  -- identification (restricted to `H`) and the positive-degree Tate↔ordinary
  -- comparison (`tateCohomologyIsoGroupCohomology`), reducing to the strictly
  -- smaller Tate vanishing `Ĥ¹(U₀/V, Hom(A^V, C^V)) = 0`.
  set Vsub : Subgroup G := (V.unop : OpenNormalSubgroup G).toSubgroup with hVsub
  set H : Subgroup (G ⧸ Vsub) :=
    Subgroup.map (QuotientGroup.mk' Vsub) (U₀ : OpenNormalSubgroup G).toSubgroup with hH
  have : Finite (G ⧸ Vsub) := inferInstance
  have : Finite ↥H := inferInstance
  let : Fintype ↥H := Fintype.ofFinite _
  -- `V ⊆ U₀` acts trivially on `A` (from `htriv`), so `A^V = A`.
  have hVtriv : ∀ (v : ((V.unop : OpenNormalSubgroup G) : Subgroup G)) (a : A),
      A.ρ (v : G) a = a := fun v a => htriv ⟨(v : G), hle v.2⟩ a
  -- Coefficient identification `Hom(A,C)^V ≅ Hom(A^V, C^V)` (`homFixedRepIso`),
  -- restricted along `H = U₀/V ↪ G/V`.
  have coeffIso :
      Rep.res H.subtype (Rep.quotientToInvariants ((Rep.ihom A).obj C) Vsub) ≅
        Rep.res H.subtype
          ((Rep.ihom (Rep.quotientToInvariants A Vsub)).obj (Rep.quotientToInvariants C Vsub)) :=
    (Rep.resFunctor H.subtype).mapIso (homFixedRepIso A C (V.unop) hVtriv)
  -- Transport ordinary `H¹` across the coefficient iso, then bridge to Tate `Ĥ¹`
  -- (positive degree).  The remaining Tate vanishing is the child obligation.
  refine (?_ : IsZero (tateCohomology
      (Rep.res H.subtype
        ((Rep.ihom (Rep.quotientToInvariants A Vsub)).obj (Rep.quotientToInvariants C Vsub)))
      1)).of_iso
    (((groupCohomology.functor ℤ (↥H) 1).mapIso coeffIso) ≪≫
      (TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.res H.subtype
          ((Rep.ihom (Rep.quotientToInvariants A Vsub)).obj (Rep.quotientToInvariants C Vsub)))
        1).symm)
  -- Discharge the Tate `Ĥ¹`-vanishing residue `Ĥ¹(U₀/V, Hom(A^V, C^V)) = 0`
  -- (`class-formations-8-2-1-1-1-1`).  It is the Hom-vanishing core
  -- `isZero_tateCohomology_ihom_trivialFree` applied on the finite group `H = U₀/V`,
  -- to `A^V|_H` (trivial f.g. ℤ-free) and the class module `C^V|_H`.
  have : Fintype (G ⧸ Vsub) := Fintype.ofFinite _
  -- `A^V = Rep.quotientToInvariants A Vsub` is f.g. ℤ-free (a submodule of the f.g. free
  -- `A`).
  obtain ⟨hfinA, hfreeA⟩ := finite_free_quotientToInvariants A Vsub
  have hfinResA : Module.Finite ℤ (Rep.res H.subtype (Rep.quotientToInvariants A Vsub)) := hfinA
  have hfreeResA : Module.Free ℤ (Rep.res H.subtype (Rep.quotientToInvariants A Vsub)) := hfreeA
  -- `H = U₀/V` acts trivially on `A^V|_H`: any `h ∈ H` is `mk' V u` for `u ∈ U₀`,
  -- and `u` acts trivially on `A` (`htriv`), hence on `A^V`.
  have htrivRes : ∀ (h : ↥H) (a : Rep.res H.subtype (Rep.quotientToInvariants A Vsub)),
      (Rep.res H.subtype (Rep.quotientToInvariants A Vsub)).ρ h a = a := by
    intro h a
    obtain ⟨u, hu, hval⟩ := Subgroup.mem_map.1 h.2
    apply Subtype.ext
    have hsub : (H.subtype h : G ⧸ Vsub) = QuotientGroup.mk' Vsub u := hval.symm
    change ((Rep.quotientToInvariants A Vsub).ρ (H.subtype h)
        (a : Rep.quotientToInvariants A Vsub)).1 = (a : Rep.quotientToInvariants A Vsub).1
    rw [hsub]
    simpa [Rep.quotientToInvariants, QuotientGroup.mk'_apply,
      Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
      LinearMap.coe_restrict_apply] using htriv ⟨u, hu⟩ (a : Rep.quotientToInvariants A Vsub).1
  -- `C^V|_H` is a class module (formation axiom (I)), so `Ĥ¹(H, C^V) = 0`.
  have hcm : TateCohomology.IsClassModule (Rep.quotientToInvariants C Vsub) :=
    fm.isClassModule_fixed (V.unop).toOpenSubgroup
  have hC'zero :
      IsZero (tateCohomology (Rep.res H.subtype (Rep.quotientToInvariants C Vsub)) 1) :=
    ((TateCohomology.isClassModule_iff _).mp hcm H).1
  exact isZero_tateCohomology_ihom_trivialFree
    (Rep.res H.subtype (Rep.quotientToInvariants A Vsub))
    (Rep.res H.subtype (Rep.quotientToInvariants C Vsub)) htrivRes hC'zero

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- **The colimit cocone leg at a trivial-action layer is an isomorphism**
(`cf:nakayama-tate-profinite`, `i = 1`, leg (a), step 2).

Since the finite-layer poset `(OpenNormalSubgroup G)ᵒᵖ` is filtered and the open
normal subgroups `V ⊆ U₀` are cofinal in it, and every transition out of `U₀` is
an isomorphism (`homStationaryTransitionIso`), the filtered colimit
`colimit (finiteLayerSystem (Hom(A,C)) 1)` is computed by the leg at `U₀`: the
cocone leg `colimit.ι (finiteLayerSystem (Hom(A,C)) 1) (op U₀)` is an
isomorphism. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1; stationary filtered colimit)
-- Long proof (≈45 lines, PORT_STANDARD rule 7).  It was ≈83: the hand-built colimit cocone
-- over the initial layer was replaced by Mathlib's `isIso_ι_of_isInitial`.  What remains is
-- the initial object of the `V ≤ U₀` subcategory, invertibility of all its transitions and
-- the cofinality transfer; no further general lemma, not circular.
theorem homColimitLegIso (A : Rep ℤ G) [Module.Finite ℤ A] [Module.Free ℤ A]
    (hA : IsDiscrete A) {C : Rep ℤ G} (fm : FormationModule C)
    (U₀ : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    IsIso (colimit.ι (finiteLayerSystem ((Rep.ihom A).obj C) 1) (Opposite.op U₀)) := by
  classical
  -- The cofinal middle diagram over the `V ≤ U₀` subcategory
  -- (`layerInfResMid = (layerInfResIndex U₀).ι ⋙ finiteLayerSystem`).
  set mid := layerInfResMid ((Rep.ihom A).obj C) 1 U₀ with hmid
  -- The layer `U₀ ≤ U₀` itself is the initial object of that subcategory.
  set j₀ : LayerInfResIndexCat U₀ := ⟨Opposite.op U₀, le_rfl⟩ with hj₀
  have hinit : IsInitial j₀ := by
    refine IsInitial.ofUniqueHom
      (fun Y => ObjectProperty.homMk
        (homOfLE (show (Y.obj.unop : OpenNormalSubgroup G) ≤ U₀ by
          exact_mod_cast Y.property)).op)
      (fun Y m => ?_)
    apply ObjectProperty.hom_ext
    apply Subsingleton.elim
  -- Every inflation transition out of `j₀` is an iso (`homStationaryTransitionIso`,
  -- `class-formations-8-2-1-1`; STATEMENT cited, no proof dependency).
  have hiso : ∀ Y, IsIso (mid.map (hinit.to Y)) := fun Y =>
    homStationaryTransitionIso A hA fm U₀ htriv
      ((layerInfResIndex U₀).ι.map (hinit.to Y))
  -- Hence every transition of `mid` is an iso: `g = (j₀ ⟶ X)⁻¹ ≫ (j₀ ⟶ Y)`.
  have hall : ∀ (X Y : LayerInfResIndexCat U₀) (g : X ⟶ Y), IsIso (mid.map g) := by
    intro X Y g
    have := hiso X
    have := hiso Y
    have key : mid.map (hinit.to X) ≫ mid.map g = mid.map (hinit.to Y) := by
      rw [← Functor.map_comp, hinit.hom_ext (hinit.to X ≫ g) (hinit.to Y)]
    rw [← IsIso.eq_inv_comp] at key
    rw [key]
    infer_instance
  -- A colimit over an index category with an initial object and invertible transitions is
  -- computed by the leg at that object (Mathlib's `isIso_ι_of_isInitial`).
  have hmidleg : IsIso (colimit.ι mid j₀) := isIso_ι_of_isInitial hinit mid
  -- Cofinality (`layerInfResIndex_ι_final`): the colimit leg over the full index
  -- category at `op U₀` factors through the cofinal one, so it is an iso too.
  have hbridge : colimit.ι (finiteLayerSystem ((Rep.ihom A).obj C) 1) (Opposite.op U₀)
      = colimit.ι mid j₀ ≫ (Functor.Final.colimitIso (layerInfResIndex U₀).ι
          (finiteLayerSystem ((Rep.ihom A).obj C) 1)).hom :=
    (Functor.Final.ι_colimitIso_hom (layerInfResIndex U₀).ι
      (finiteLayerSystem ((Rep.ihom A).obj C) 1) j₀).symm
  rw [hbridge]
  -- BUMP (bump-final-green-16): the `IsIso (colimitIso …).hom` instance is no longer found by
  -- search across the `Rep.ihom A ≡ A.ihom` carrier seam (A.1, translation 2): give it as a term.
  exact IsIso.comp_isIso' hmidleg
    (Functor.Final.colimitIso (layerInfResIndex U₀).ι
      (finiteLayerSystem ((Rep.ihom A).obj C) 1)).isIso_hom

/-- **Hom-side stationary colimit leg** (`cf:nakayama-tate-profinite`, `i = 1`,
leg (a), HEADLINE of `class-formations-8-2-1`).

For a profinite group `G`, a finitely generated `ℤ`-free discrete `G`-module `A`,
a formation module `C`, and an open normal `U₀` acting trivially on `A`
(`htriv`), the positive-degree profinite Tate group
`tateProfinite (Hom(A,C)) 1` is identified — as an additive group — with the
finite layer `H¹(G ⧸ U₀, Hom(A,C)^{U₀})` via the (inverse of the) colimit cocone
leg at `U₀`.

This is the algebraic input `(a)` to the `i = 1` stationary-limit assembly
(`class-formations-8-2-4`).  The identification of `tateProfinite (Hom(A,C)) 1`
with `colimit (finiteLayerSystem (Hom(A,C)) 1)` is `tateProfinite_of_pos`
(`(1 : ℤ).toNat = 1`), and the leg is an isomorphism by `homColimitLegIso`. -/
-- blueprint.tex cf:nakayama-tate-profinite (i = 1; Hom-side stationary leg AddEquiv)
noncomputable def homStationaryLegAddEquiv (A : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) {C : Rep ℤ G} (fm : FormationModule C)
    (U₀ : OpenNormalSubgroup G)
    (htriv : ∀ (u : (U₀ : Subgroup G)) (a : A), A.ρ (u : G) a = a) :
    ↥(tateProfinite ((Rep.ihom A).obj C) 1) ≃+
      ↥(groupCohomology (Rep.quotientToInvariants ((Rep.ihom A).obj C) (U₀ : Subgroup G)) 1) := by
  haveI := homColimitLegIso A hA fm U₀ htriv
  -- `tateProfinite (Hom(A,C)) 1 = colimit (finiteLayerSystem (Hom(A,C)) 1)`.
  have hcol : tateProfinite ((Rep.ihom A).obj C) 1
      = colimit (finiteLayerSystem ((Rep.ihom A).obj C) 1) := by
    rw [tateProfinite_of_pos ((Rep.ihom A).obj C) 1 (by norm_num)]
    norm_num
  -- The cocone leg at `U₀` is an iso; its inverse is the desired identification.
  refine ((eqToIso hcol).trans
    (asIso (colimit.ι (finiteLayerSystem ((Rep.ihom A).obj C) 1)
      (Opposite.op U₀))).symm).toLinearEquiv.toAddEquiv

end ClassFieldTheory
