/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- NOTE: this file needs only the *statement*-layer defs (`tateLESMapι/j`,
-- `tateδLES`, `tateLESComplexA…`) from `TateLESStatement`, which is the upstream
-- parent of `TateLESStatementTwoSided`.  It must NOT import
-- `TateLESStatementTwoSided`: the two-sided assembly `tateLES_twoSided_unbounded`
-- consumes the downstream unbounded-exactness files
-- (`TateLESExactA''/A'Unbounded`), which import this file — so importing
-- `TateLESStatementTwoSided` here would create a build cycle
-- (`TateLESStatementTwoSided → …Unbounded → …ConnectingUnbounded →
-- TateDeltaZeroConcreteGen → TateDeltaZeroConcrete`).  The only reference to
-- `tateLES_twoSided_unbounded` in this file is in prose comments.
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESStatement

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeInflation

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNMapSurjective

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateZeroInvariantsSurjection

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylow

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerTateCompact

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerShortExact

public import CFT.RepresentationTheory.Homological.ContCohomology.TateConnecting

public import CFT.RepresentationTheory.Homological.ContCohomology.DeflationH0Seam

-- BUMP (E.8 family): `Concrete.colimit_rep_eq_zero` is no longer in the transitive closure.
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures

/-!
# Part 9: the concrete degree-`0` connecting map `δ⁰` and the finite-layer inflation

This module supplies the **finite-layer inflation datum** for the concrete
degree-`0 → 1` connecting map of the level-compact Tate long exact sequence,
blueprint `\label{cf:tate-les-lc}`(ii)/(iii) (blueprint.tex ~7548–7642).

The blueprint's boundary
`δ⁰ : Θ⁰(G,A'') = (A'')^G/UN ⟶ H¹(G,A') = Θ¹(G,A')` crosses from the compact
range (degree `≤ 0`, an inverse limit of finite-layer Tate groups) into the
discrete range (degree `≥ 1`, a filtered colimit of finite-layer cohomology),
and — as the blueprint stresses — **need not be continuous**; it is computed "by
hand" by lifting a `G`-fixed representative to a finite layer `U` and taking the
inflation of the layer boundary.  The `p`-primary refinement of part (iii) (that
`δ⁰` respects `p`-parts) rests on this finite-layer inflation description.

## Contents

* `layerInfl A' U` — the blueprint's inflation map
  `infl : Ĥ¹(G/U,(A')ᵁ) → H¹(G,A') = Θ¹(G,A')`, i.e. inflation from the finite
  layer `G/U` followed by the coefficient map `(A')ᵁ → A'`.  Concretely it is the
  finite-group Tate↔ordinary bridge `tateCohomologyIsoGroupCohomology` (`Ĥ¹ ≅ H¹`
  for degree `1`) followed by the inflation-colimit inclusion
  `colimit.ι (finiteLayerSystem A' 1) (op U)` — whose transition maps are exactly
  the inflation maps `inflationMap` (inflation *and* the coefficient lift
  `(A')ᵁ ↪ A'`), identifying `H¹(G/U,(A')ᵁ)` with `Θ¹(G,A') = colim_U H¹(G/U,(A')ᵁ)`.

  This reuses the same inflation-colimit inclusion consumed by the profinite
  `p`-only seam boundary `ContinuousCohomology.tateProfiniteδPSeamFixedLayer`;
  it is the level-compact `Θ¹` version of that target leg.

* `tateδ0` — the concrete degree-`0 → 1` connecting map
  `δ⁰ : Θ⁰(G,A'') ⟶ Θ¹(G,A')`, assembled in the `DeltaZero` section below by
  **descending** the global element-wise seam map `seamGlobal` through the
  compact-invariants surjection `q₀ : (A'')^G ↠ Θ⁰(G,A'')`
  (`tateZeroFromInvariants`, level compactness of `A''`), which is legitimate
  because `ker q₀ = N_G A'' ⊆ ker seamGlobal` (`seamGlobal_ker_le`).  Because the
  degree-`0` inverse-limit model lives only at `k = ℤ`, `δ⁰` is stated for
  `A' A A'' : Rep ℤ G`.  Its defining property `δ⁰(q₀ m'') = seamGlobal m''`
  (the blueprint's element-wise recipe) is `tateδ0_tateZeroFromInvariants`.

## Reuse

`TateCohomology.tateCohomologyIsoGroupCohomology` (`Ĥ¹ ≅ H¹`),
`ContinuousCohomology.finiteLayerSystem` / `fixedRep` /
`tateProfinite_of_pos` (`Tate.lean`).  Do **not** re-introduce inflation locally —
the layer inflation into `H¹(G,A')` *is* the colimit inclusion of the inflation
direct system `finiteLayerSystem`, and the finite-quotient inflation API lives in
`RelativeInflation` (imported).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology
open Representation

namespace ClassFieldTheory

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids; a named
-- `local instance` is `instanceReducible`, so the statements stay defeq-interchangeable with the
-- `Fintype.ofFinite _` spelling (TechDebt.md Part III, "Replacing `attribute [local instance]
-- Fintype.ofFinite`").
noncomputable local instance instFintypeOfFiniteTateDeltaZeroConcrete (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Finite-layer inflation into `Θ¹(G,A') = H¹(G,A')`** (blueprint
`\label{cf:tate-les-lc}`(iii), the map `infl : Ĥ¹(G/U,(A')ᵁ) → H¹(G,A')`,
blueprint.tex ~7636–7640).

For an open normal subgroup `U ≤ G`, this is the blueprint's `infl`: inflation
from the finite quotient `G/U`, followed by the coefficient map `(A')ᵁ → A'`.  It
is realised as the finite-group Tate↔ordinary bridge
`tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A' U) 1` (`Ĥ¹(G/U,(A')ᵁ) ≅
H¹(G/U,(A')ᵁ)`) composed with the inflation-colimit inclusion
`colimit.ι (finiteLayerSystem A' 1) (op U)` — whose transition maps `inflationMap`
*are* inflation together with the coefficient lift `(A')ᵁ ↪ A'` — landing in
`colimit (finiteLayerSystem A' 1) = tateProfinite A' 1` (`tateProfinite_of_pos`).

This is the level-compact `Θ¹` analogue of the target leg of the profinite
`p`-only seam boundary `ContinuousCohomology.tateProfiniteδPSeamFixedLayer`;
the two share the same inflation-colimit inclusion. -/
-- blueprint.tex cf:tate-les-lc(iii) (finite-layer inflation `infl : Ĥ¹(G/U,(A')ᵁ) → H¹(G,A')`)
-- blueprint.tex foundations:inf-res (Prop. 1.29) (inflation + coefficient map (A')ᵁ → A')
@[implicit_reducible]
noncomputable def layerInfl (A' : Rep k G) (U : OpenNormalSubgroup G) :
    (tateCohomologyFunctor (1 : ℤ)).obj (Rep.quotientToInvariants A' (U : Subgroup G)) ⟶
      tateProfinite A' 1 :=
  (TateCohomology.tateCohomologyIsoGroupCohomology
    (Rep.quotientToInvariants A' (U : Subgroup G)) 1).hom
    ≫ colimit.ι (finiteLayerSystem A' 1) (Opposite.op U)
    ≫ eqToHom (tateProfinite_of_pos A' 1 (by norm_num)).symm

/-!
## The per-representative finite-layer seam datum

We now build the *value* building block of the concrete degree-`0` boundary
`δ⁰`, following the blueprint's element-wise computation (blueprint.tex
~7585–7612, `\label{cf:tate-les-lc}`).  Given a short exact sequence
`0 → A' →ⁱ A →ʲ A'' → 0` of level-compact `G`-modules and a `G`-fixed
representative `m'' ∈ (A'')^G`, we:

* lift `m''` to a preimage `m ∈ A` (surjectivity of `j`) fixed by some open
  normal `U` (discreteness of `A`) — this is `seamLayerLift`; and
* attach to a datum `(U, m)` the finite-layer class in
  `Ĥ¹(G/U, (A')ᵁ) = (tateCohomologyFunctor 1).obj (Rep.quotientToInvariants A' U)` represented by
  the `1`-cocycle `σ ↦ σ • m − m` — this is `seamLayerClass`, built from the
  cocycle `seamLayerCocycle`.

The cocycle lands in `(A')ᵁ`: `σ • m − m` maps to `σ • m'' − m'' = 0` under `j`
(`m''` is `G`-fixed), so by exactness it comes from `A'`; and its `A'`-preimage
is `U`-invariant because `U` is *normal* and `m ∈ A^U`.  It is well defined on
the quotient `G/U` because `m` is `U`-fixed.
-/

section Seam

variable {A' A A'' : Rep k G}

/-- **Element-wise layer-lift datum** (deliverable 1; blueprint.tex ~7588–7591,
`\label{cf:tate-les-lc}`).  For a `G`-fixed representative `m'' ∈ (A'')^G` there
exist an open normal subgroup `U ≤ G` and a preimage `m ∈ A` of `m''` under the
surjection `j` with `m ∈ A^U`.

Surjectivity of `j` comes from the short-exactness `hSE`; the existence of a
trivializing layer `U` for the single element `m` uses only that `A` is a
discrete `G`-module (`hA`) — crucially **not** that all of `A`, `A'`, `A''` are
fixed by a common layer, which fails in the level-compact (non finitely
generated) setting.  This is exactly why the blueprint computes `δ⁰`
element-wise. -/
-- blueprint.tex cf:tate-les-lc (choose `m'' = j(m)` with `m ∈ A^U`, ~7588–7591)
theorem seamLayerLift (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (m'' : A''.V) :
    ∃ (U : OpenNormalSubgroup G) (m : A.V),
      j.hom m = m'' ∧ m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype) := by
  have hepi : Epi j := hSE.epi_g
  obtain ⟨m, hm⟩ := (Rep.epi_iff_surjective j).1 hepi m''
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_mem_invariants hA m
  exact ⟨U, m, hm, hU⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The difference `σ • m − m` lies in the image of `i` (equivalently, the kernel
of `j`), whenever `j(m)` is `G`-fixed.  This is `j(σ • m − m) = σ • j(m) − j(m) =
0` together with exactness `hexact`. -/
-- blueprint.tex cf:tate-les-lc (`σ • m − m ∈ im i`, ~7602)
theorem seamPre_mem_range (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (m : A.V) (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) (g : G) :
    A.ρ g m - m ∈ Set.range i.hom.toLinearMap := by
  apply (hexact _).mp
  have hcomm : j.hom.toLinearMap (A.ρ g m - m) = A''.ρ g (j.hom m) - j.hom m := by
    rw [map_sub]
    congr 1
    exact Rep.hom_comm_apply j g m
  rw [hcomm, hfix g, sub_self]

/-- The `A'`-preimage of `σ • m − m`, i.e. the value `σ ↦ σ • m − m` of the seam
cocycle read inside `A'` (chosen via exactness; unique by injectivity of `i`). -/
-- blueprint.tex cf:tate-les-lc (the cocycle `σ ↦ σ • m − m` valued in `A'`, ~7602)
noncomputable def seamPre (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (m : A.V) (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) (g : G) : A'.V :=
  (seamPre_mem_range i j hexact m hfix g).choose

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem seamPre_spec (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (m : A.V) (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) (g : G) :
    i.hom.toLinearMap (seamPre i j hexact m hfix g) = A.ρ g m - m :=
  (seamPre_mem_range i j hexact m hfix g).choose_spec

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Coset well-definedness** of the seam value: `σ ↦ σ • m − m` depends only on
the coset `σU` when `m` is `U`-fixed, because `(gu) • m = g • m` for `u ∈ U`. -/
-- blueprint.tex cf:tate-les-lc (well-defined on `G/U` since `m ∈ A^U`, ~7602)
theorem seamPre_coset (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m)
    (g : G) (u : G) (hu : u ∈ (U : Subgroup G)) :
    seamPre i j hexact m hfix (g * u) = seamPre i j hexact m hfix g := by
  apply hmono
  rw [seamPre_spec, seamPre_spec]
  have hum : A.ρ u m = m := hmU ⟨u, hu⟩
  rw [map_mul, Module.End.mul_apply, hum]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`U`-invariance** of the seam value: each `seamPre g` lies in `(A')ᵁ`.  Uses
that `U` is normal (so `g⁻¹ u g ∈ U`) and `m ∈ A^U`. -/
-- blueprint.tex cf:tate-les-lc (`σ • m − m` is `U`-invariant since `m ∈ A^U`, ~7602)
theorem seamPre_mem_invariants (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) (g : G) :
    seamPre i j hexact m hfix g ∈ invariants (A'.ρ.comp (U : Subgroup G).subtype) := by
  rw [mem_invariants]
  rintro ⟨u, hu⟩
  apply hmono
  rw [seamPre_spec]
  -- Rewrite the `U`-action `(A'.ρ.comp subtype) ⟨u,hu⟩` as `A'.ρ u` (defeq).
  change i.hom.toLinearMap (A'.ρ u (seamPre i j hexact m hfix g)) = A.ρ g m - m
  -- `i (u • (seamPre g)) = u • (g • m − m) = (ug) • m − m`
  rw [show i.hom.toLinearMap (A'.ρ u (seamPre i j hexact m hfix g))
        = A.ρ u (i.hom.toLinearMap (seamPre i j hexact m hfix g)) from
      Rep.hom_comm_apply i u _, seamPre_spec, map_sub]
  -- `(ug) • m = g • m` since `g⁻¹ u g ∈ U` fixes `m`.
  have hconj : g⁻¹ * u * g ∈ (U : Subgroup G) :=
    Subgroup.Normal.conj_mem' inferInstance u hu g
  have hfixm : A.ρ (g⁻¹ * u * g) m = m := hmU ⟨_, hconj⟩
  have hug : A.ρ u (A.ρ g m) = A.ρ g m := by
    have h1 : A.ρ u (A.ρ g m) = A.ρ (u * g) m := by
      rw [map_mul, Module.End.mul_apply]
    have h2 : A.ρ (u * g) m = A.ρ (g * (g⁻¹ * u * g)) m := by
      congr 1; group
    have h3 : A.ρ (g * (g⁻¹ * u * g)) m = A.ρ g (A.ρ (g⁻¹ * u * g) m) := by
      rw [map_mul, Module.End.mul_apply]
    rw [h1, h2, h3, hfixm]
  have hum : A.ρ u m = m := hmU ⟨u, hu⟩
  rw [hug, hum]

/-- The seam cochain as a function on the finite quotient `G/U`, valued in
`(A')ᵁ = (Rep.quotientToInvariants A' U).V`: `σU ↦ (σ • m − m ∈ (A')ᵁ)`, well defined by
`seamPre_coset`. -/
-- blueprint.tex cf:tate-les-lc (the `1`-cochain `σ ↦ σ • m − m` on `G/U`, ~7602)
@[implicit_reducible]
noncomputable def seamCocycleFun (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) :
    (G ⧸ (U : Subgroup G)) → (Rep.quotientToInvariants A' (U : Subgroup G)).V :=
  fun q => Quotient.liftOn' q
    (fun g => (⟨seamPre i j hexact m hfix g,
        seamPre_mem_invariants i j hexact hmono U m hmU hfix g⟩ :
      (Rep.quotientToInvariants A' (U : Subgroup G)).V))
    (by
      rintro a b hab
      have hmem : a⁻¹ * b ∈ (U : Subgroup G) := QuotientGroup.leftRel_apply.mp hab
      apply Subtype.ext
      change seamPre i j hexact m hfix a = seamPre i j hexact m hfix b
      have : b = a * (a⁻¹ * b) := by group
      rw [this, seamPre_coset i j hexact hmono U m hmU hfix a (a⁻¹ * b) hmem])

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
@[simp]
theorem seamCocycleFun_mk (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) (g : G) :
    ((seamCocycleFun i j hexact hmono U m hmU hfix (QuotientGroup.mk g) :
        (Rep.quotientToInvariants A' (U : Subgroup G)).V) : A'.V)
      = seamPre i j hexact m hfix g := rfl

/-- **The seam `1`-cocycle** `σ ↦ σ • m − m ∈ (A')ᵁ` as an element of
`cocycles₁ (Rep.quotientToInvariants A' U) = Z¹(G/U, (A')ᵁ)` (deliverable 2, cocycle part;
blueprint.tex ~7602–7604).  The cocycle identity holds because both sides map,
under the injective `i`, to `(gh) • m − m`. -/
-- blueprint.tex cf:tate-les-lc (the class of `σ ↦ σ • m − m` in `Ĥ¹(G/U,(A')ᵁ)`, ~7602)
@[implicit_reducible]
noncomputable def seamLayerCocycle (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) :
    groupCohomology.cocycles₁ (Rep.quotientToInvariants A' (U : Subgroup G)) :=
  ⟨seamCocycleFun i j hexact hmono U m hmU hfix, by
    rw [groupCohomology.mem_cocycles₁_iff]
    intro x y
    induction x using QuotientGroup.induction_on with
    | H g =>
    induction y using QuotientGroup.induction_on with
    | H h =>
    -- Prove the cocycle identity on underlying `A'`-values via injectivity of `i`.
    apply Subtype.ext
    -- underlying values
    change ((seamCocycleFun i j hexact hmono U m hmU hfix
        (QuotientGroup.mk g * QuotientGroup.mk h)) : A'.V)
      = (((Rep.quotientToInvariants A' (U : Subgroup G)).ρ (QuotientGroup.mk g)
          (seamCocycleFun i j hexact hmono U m hmU hfix (QuotientGroup.mk h))) : A'.V)
        + ((seamCocycleFun i j hexact hmono U m hmU hfix (QuotientGroup.mk g)) : A'.V)
    rw [← QuotientGroup.mk_mul, seamCocycleFun_mk]
    rw [show (((Rep.quotientToInvariants A' (U : Subgroup G)).ρ (QuotientGroup.mk g)
          (seamCocycleFun i j hexact hmono U m hmU hfix (QuotientGroup.mk h))) : A'.V)
        = A'.ρ g ((seamCocycleFun i j hexact hmono U m hmU hfix (QuotientGroup.mk h)) : A'.V)
        from rfl]
    rw [seamCocycleFun_mk, seamCocycleFun_mk]
    apply hmono
    rw [seamPre_spec, map_add]
    rw [show i.hom.toLinearMap (A'.ρ g (seamPre i j hexact m hfix h))
          = A.ρ g (i.hom.toLinearMap (seamPre i j hexact m hfix h)) from
        Rep.hom_comm_apply i g _, seamPre_spec, seamPre_spec]
    -- `(gh)•m − m = g•(h•m − m) + (g•m − m)`
    rw [map_mul, Module.End.mul_apply, map_sub]
    abel⟩

/-- **The per-representative finite-layer seam class** in
`Ĥ¹(G/U, (A')ᵁ) = (tateCohomologyFunctor 1).obj (Rep.quotientToInvariants A' U)` (deliverable 2;
blueprint.tex ~7602–7604).  It is the group-cohomology class of the seam cocycle
`seamLayerCocycle`, transported to Tate cohomology through the bridge
`tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A' U) 1 : Ĥ¹ ≅ H¹`.

Composing `layerInfl A' U` with this class yields the layer contribution
`infl(δ⁰-class)` to the concrete boundary `δ⁰`; choice-independence of that
inflated class (over `U`, `m` and the representative of `x`) is the sibling task
`class-formations-6-5-5-4-2-1-1-2`. -/
-- blueprint.tex cf:tate-les-lc (the layer class `c ∈ Ĥ¹(G/U,(A')ᵁ)`, ~7602)
@[implicit_reducible]
noncomputable def seamLayerClass (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) :
    (tateCohomologyFunctor (1 : ℤ)).obj (Rep.quotientToInvariants A' (U : Subgroup G)) :=
  (TateCohomology.tateCohomologyIsoGroupCohomology
    (Rep.quotientToInvariants A' (U : Subgroup G)) 1).inv
    (groupCohomology.H1π (Rep.quotientToInvariants A' (U : Subgroup G))
      (seamLayerCocycle i j hexact hmono U m hmU hfix))

/-- The `G`-fixed image `j(m)` of a lift datum `(V, m)`, packaged as a
`(G ⧸ V)`-invariant element of `(A'')ᵛ = (Rep.quotientToInvariants A'' V).V`.  Underlying value is
`j(m)`; it is `V`-invariant because `j(m)` is `G`-fixed (`hfix`), and it is
`(G ⧸ V)`-invariant for the same reason.  This is the degree-`0` class fed to the
group-cohomology connecting map in `seamLayerClass_eq_layerConnecting`. -/
-- blueprint.tex cf:tate-les-lc (the `H⁰`-class `[j m] ∈ (A'')^G` at the layer, ~7602)
@[implicit_reducible]
noncomputable def seamConnectingInvariant (j : A ⟶ A'') (V : OpenNormalSubgroup G)
    (m : A.V) (hmV : m ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) :
    (Rep.quotientToInvariants A'' (V : Subgroup G)).ρ.invariants :=
  ⟨(fixedRepMap A A'' j (V : Subgroup G)).hom ⟨m, hmV⟩, by
    rw [Representation.mem_invariants]
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply Subtype.ext
      -- underlying: `A''.ρ g (j m) = j m` by `hfix`
      exact hfix g⟩

omit [TotallyDisconnectedSpace G] in
/-- **Seam class = ordinary connecting map** (deepest sub-step of the finite-layer
realisation of `δ_V`; blueprint `\label{cf:tate-les-lc}`(ii); child
`class-formations-6-5-5-4-2-1-4-1-2-5-1-2-1-1`).

The per-layer seam class `seamLayerClass … V m …` is exactly `iso.inv` of the
*ordinary* group-cohomology connecting map `δ` of the fixed-point short exact
sequence `layerShortExact` at the layer `G/V`, applied to the `H⁰`-class of the
`G`-fixed image `j(m)` (via `seamConnectingInvariant`).

The seam cochain `σ ↦ σ•m − m` (valued in `(A')ᵛ` via `seamPre`) is *by
construction* the connecting cocycle: `i ∘ seamCocycleFun = d₀₁ (Aᵛ) ⟨m,hmV⟩` is
exactly `seamPre_spec` (`i (seamPre g) = A.ρ g m − m`).  Mathlib's
`groupCohomology.δ₀_apply` then identifies `δ` of the `H⁰`-class of `j(m)` with
the `H¹`-class of this cocycle; applying `iso.inv` to both sides gives the
result. -/
-- blueprint.tex cf:tate-les-lc (ii) (finite-layer seam class = iso.inv (δ_V [j m]))
theorem seamLayerClass_eq_layerConnecting (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy (ShortComplex.mk i j hij).X₁ (U₀ : Subgroup G))
    (h₂ : IsFixedBy (ShortComplex.mk i j hij).X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy (ShortComplex.mk i j hij).X₃ (U₀ : Subgroup G))
    (V : OpenNormalSubgroup G) (hV : (V : Subgroup G) ≤ (U₀ : Subgroup G))
    (m : A.V) (hmV : m ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) :
    seamLayerClass i j hexact hmono V m hmV hfix
      = (TateCohomology.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants A' (V : Subgroup G)) 1).inv
          (groupCohomology.δ
            (layerShortExact (ShortComplex.mk i j hij) hSE U₀ h₁ h₂ h₃ V hV) 0 1 rfl
            ((groupCohomology.H0Iso (Rep.quotientToInvariants A'' (V : Subgroup G))).inv
              (seamConnectingInvariant j V m hmV hfix))) := by
  -- The finite-layer fixed-point SES on `Rep ℤ (G ⧸ V)`.
  set Sc : ShortComplex (Rep k (G ⧸ (V : Subgroup G))) :=
    (ShortComplex.mk i j hij).map (Rep.quotientToInvariantsFunctor (k := k) (V : Subgroup G))
    with hScdef
  set hXe : Sc.ShortExact :=
    layerShortExact (ShortComplex.mk i j hij) hSE U₀ h₁ h₂ h₃ V hV with hXedef
  -- The seam cochain, as the connecting cochain `x` for `δ₀_apply`.
  set x : (G ⧸ (V : Subgroup G)) → (Rep.quotientToInvariants A' (V : Subgroup G)).V :=
    seamCocycleFun i j hexact hmono V m hmV hfix with hxdef
  -- `x` is the connecting cochain: `i ∘ x = d₀₁ (Aᵛ) ⟨m,hmV⟩` (this is `seamPre_spec`).
  have hx : Sc.f.hom ∘ x = groupCohomology.d₀₁ Sc.X₂ ⟨m, hmV⟩ := by
    funext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply Subtype.ext
      -- both underlying `A`-values are `A.ρ g m − m` (via `seamPre_spec`)
      change i.hom.toLinearMap (seamPre i j hexact m hfix g) = A.ρ g m - m
      exact seamPre_spec i j hexact m hfix g
  rw [seamLayerClass]
  congr 1
  -- Reduce to the group-cohomology connecting identity `δ₀_apply`.
  refine Eq.trans ?_ (groupCohomology.δ₀_apply hXe
    (seamConnectingInvariant j V m hmV hfix) ⟨m, hmV⟩ rfl x hx).symm
  -- The seam cocycle equals the connecting cocycle `⟨x, …⟩` (same underlying function).
  congr 1

end Seam

/-!
## Choice-independence of the inflated seam class (part (a): layer & lift)

We now prove that the inflated finite-layer seam class
`layerInfl A' U (seamLayerClass … U m …)` does not depend on the open normal
layer `U` nor on the chosen lift `m ∈ A^U` of a `G`-fixed representative `m''`
(blueprint.tex ~7590–7612, `\label{cf:tate-les-lc}`).

The argument is the coboundary/refinement one flagged in the task's negative
result: one refines two data `(U₁,m₁)`, `(U₂,m₂)` to a common layer `V ≤ U₁ ⊓ U₂`
(the *inflation*-colimit inclusions `colimit.ι (finiteLayerSystem A' 1)` agree
after the inflation transition), where the two layer cocycles `σ ↦ σ•mₐ − mₐ`
differ by the coboundary of `m₁ − m₂ ∈ (A')ᵛ`.

(Part (b) — representative-independence modulo universal norms — is the sibling
task `class-formations-6-5-5-4-2-1-1-2-1`.)
-/

open groupCohomology

section SeamIndep

variable {A' A A'' : Rep k G}

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Inflation of the seam class to a finer layer** (part (a) building block).
For `V ≤ U` open normal and a lift `m ∈ A^U ⊆ A^V`, the finite-layer inflation
map `inflationMap` sends the `U`-seam `H¹`-class to the `V`-seam `H¹`-class of the
*same* `m`.  This is because inflation of a `1`-cocycle is precomposition with the
quotient map `G/V ↠ G/U` and the coefficient inclusion `(A')ᵁ ↪ (A')ᵛ`, and both
send the cocycle `σ ↦ σ•m − m` (valued via `seamPre`) to the same underlying
`A'`-valued function. -/
-- blueprint.tex cf:tate-les-lc (refinement: inflate the layer cocycle `σ↦σ•m−m` to `V`, ~7605)
theorem inflationMap_H1π_seamLayerCocycle (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    {V U : OpenNormalSubgroup G} (h : (V : Subgroup G) ≤ (U : Subgroup G))
    (m : A.V) (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hmV : m ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) :
    (inflationMap (A := A') h 1)
        (H1π (Rep.quotientToInvariants A' (U : Subgroup G))
          (seamLayerCocycle i j hexact hmono U m hmU hfix))
      = H1π (Rep.quotientToInvariants A' (V : Subgroup G))
          (seamLayerCocycle i j hexact hmono V m hmV hfix) := by
  rw [inflationMap, H1π_comp_map_apply]
  congr 1
  apply DFunLike.coe_injective
  rw [coe_mapCocycles₁]
  funext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply Subtype.ext
    -- both underlying `A'`-values are `seamPre … g`
    rfl

omit [TotallyDisconnectedSpace G] in
/-- **Refinement independence** (part (a), step 1): computing the inflated seam
class at a layer `U` or at any finer open normal layer `V ≤ U` (with the same
lift `m`) gives the same element of `Θ¹(G,A') = tateProfinite A' 1`. -/
-- blueprint.tex cf:tate-les-lc (the inflated class is layer-independent, ~7605)
theorem layerInfl_seamLayerClass_refine (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    {V U : OpenNormalSubgroup G} (hle : V ≤ U)
    (m : A.V) (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hmV : m ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) :
    (layerInfl A' U) (seamLayerClass i j hexact hmono U m hmU hfix)
      = (layerInfl A' V) (seamLayerClass i j hexact hmono V m hmV hfix) := by
  have hSub : (V : Subgroup G) ≤ (U : Subgroup G) := fun x hx => hle hx
  -- unfold `layerInfl (seamLayerClass …)` to `eqToHom (colimit.ι … (H1π …))`
  have hEq : ∀ (W : OpenNormalSubgroup G) (mW : A.V)
      (hmW : mW ∈ invariants (A.ρ.comp (W : Subgroup G).subtype))
      (hfixW : ∀ g : G, A''.ρ g (j.hom mW) = j.hom mW),
      (layerInfl A' W) (seamLayerClass i j hexact hmono W mW hmW hfixW)
        = (eqToHom (tateProfinite_of_pos A' 1 (by norm_num)).symm)
            (colimit.ι (finiteLayerSystem A' 1) (Opposite.op W)
              (H1π (Rep.quotientToInvariants A' (W : Subgroup G))
                (seamLayerCocycle i j hexact hmono W mW hmW hfixW))) := by
    intro W mW hmW hfixW
    rw [layerInfl, seamLayerClass]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
    congr 2
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  rw [hEq, hEq]
  congr 1
  -- reduce to the colimit inclusions
  rw [← inflationMap_H1π_seamLayerCocycle i j hexact hmono hSub m hmU hmV hfix]
  -- the `U`-inclusion equals the `V`-inclusion after the inflation transition
  have key : ∀ z : (finiteLayerSystem A' 1).obj (Opposite.op U),
      colimit.ι (finiteLayerSystem A' 1) (Opposite.op V)
          ((finiteLayerSystem A' 1).map (homOfLE hle).op z)
        = colimit.ι (finiteLayerSystem A' 1) (Opposite.op U) z := by
    intro z
    rw [← ModuleCat.comp_apply, colimit.w]
  rw [← key]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Same-layer, same-image independence** (part (a), step 2): at a fixed layer
`V`, two lifts `m₁, m₂ ∈ A^V` of the *same* `G`-fixed image `j(m₁) = j(m₂)` give
the same inflated seam class.  Their layer cocycles `σ ↦ σ•mₐ − mₐ` differ by the
coboundary of `m₁ − m₂ ∈ (A')ᵛ` (which exists by exactness), so the `H¹`-classes
agree. -/
-- blueprint.tex cf:tate-les-lc (independence of the lift `m` via a coboundary, ~7605)
theorem seamLayerCocycle_sub_mem_coboundaries (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (V : OpenNormalSubgroup G) (m₁ m₂ : A.V)
    (hmV₁ : m₁ ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hmV₂ : m₂ ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hfix₁ : ∀ g : G, A''.ρ g (j.hom m₁) = j.hom m₁)
    (hfix₂ : ∀ g : G, A''.ρ g (j.hom m₂) = j.hom m₂)
    (hsame : j.hom m₁ = j.hom m₂) :
    (⇑(seamLayerCocycle i j hexact hmono V m₁ hmV₁ hfix₁)
        - ⇑(seamLayerCocycle i j hexact hmono V m₂ hmV₂ hfix₂))
      ∈ coboundaries₁ (Rep.quotientToInvariants A' (V : Subgroup G)) := by
  -- `m₁ − m₂ ∈ ker j = range i`.
  have hker : j.hom.toLinearMap (m₁ - m₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hsame
  obtain ⟨a₀, ha₀⟩ := (hexact _).mp hker
  -- `a₀ ∈ (A')ᵛ` because `m₁ − m₂ ∈ A^V` and `i` is injective and `V`-equivariant.
  have ha₀V : a₀ ∈ invariants (A'.ρ.comp (V : Subgroup G).subtype) := by
    intro g
    apply hmono
    change i.hom.toLinearMap (A'.ρ g.1 a₀) = i.hom.toLinearMap a₀
    rw [show (Rep.Hom.hom i).toLinearMap (A'.ρ g.1 a₀) = A.ρ g.1 (i.hom.toLinearMap a₀)
        from Rep.hom_comm_apply i g.1 a₀, ha₀, map_sub,
      show A.ρ g.1 m₁ = m₁ from hmV₁ g, show A.ρ g.1 m₂ = m₂ from hmV₂ g]
  refine ⟨⟨a₀, ha₀V⟩, ?_⟩
  funext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply Subtype.ext
    rw [d₀₁_hom_apply]
    -- underlying `A'`-values: `ρ g a₀ − a₀ = seamPre m₁ g − seamPre m₂ g`
    change A'.ρ g a₀ - a₀
        = (seamPre i j hexact m₁ hfix₁ g) - (seamPre i j hexact m₂ hfix₂ g)
    apply hmono
    rw [map_sub, map_sub, seamPre_spec, seamPre_spec,
      show (Rep.Hom.hom i).toLinearMap (A'.ρ g a₀) = A.ρ g (i.hom.toLinearMap a₀)
        from Rep.hom_comm_apply i g a₀, ha₀, map_sub]
    abel

omit [TotallyDisconnectedSpace G] in
/-- **Choice-independence of the inflated seam class over layer & lift**
(part (a) of the well-definedness crux, blueprint.tex ~7590–7612,
`\label{cf:tate-les-lc}`).  Any two lift data `(U₁,m₁)`, `(U₂,m₂)` of the same
`G`-fixed image `j(m₁) = j(m₂)` produce the same inflated finite-layer seam class
in `Θ¹(G,A') = tateProfinite A' 1`. -/
-- blueprint.tex cf:tate-les-lc(a) (layer/lift independence of `infl(seam class)`, ~7605)
theorem layerInfl_seamLayerClass_indep (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U₁ U₂ : OpenNormalSubgroup G) (m₁ m₂ : A.V)
    (hmU₁ : m₁ ∈ invariants (A.ρ.comp (U₁ : Subgroup G).subtype))
    (hmU₂ : m₂ ∈ invariants (A.ρ.comp (U₂ : Subgroup G).subtype))
    (hfix₁ : ∀ g : G, A''.ρ g (j.hom m₁) = j.hom m₁)
    (hfix₂ : ∀ g : G, A''.ρ g (j.hom m₂) = j.hom m₂)
    (hsame : j.hom m₁ = j.hom m₂) :
    (layerInfl A' U₁) (seamLayerClass i j hexact hmono U₁ m₁ hmU₁ hfix₁)
      = (layerInfl A' U₂) (seamLayerClass i j hexact hmono U₂ m₂ hmU₂ hfix₂) := by
  -- refine to the common layer `V = U₁ ⊓ U₂`
  have hV₁ : (U₁ ⊓ U₂ : OpenNormalSubgroup G) ≤ U₁ := inf_le_left
  have hV₂ : (U₁ ⊓ U₂ : OpenNormalSubgroup G) ≤ U₂ := inf_le_right
  have hSub₁ : ((U₁ ⊓ U₂ : OpenNormalSubgroup G) : Subgroup G) ≤ (U₁ : Subgroup G) :=
    fun x hx => hV₁ hx
  have hSub₂ : ((U₁ ⊓ U₂ : OpenNormalSubgroup G) : Subgroup G) ≤ (U₂ : Subgroup G) :=
    fun x hx => hV₂ hx
  have hmV₁ : m₁ ∈ invariants (A.ρ.comp ((U₁ ⊓ U₂ : OpenNormalSubgroup G) : Subgroup G).subtype) :=
    fun g => hmU₁ ⟨g.1, hSub₁ g.2⟩
  have hmV₂ : m₂ ∈ invariants (A.ρ.comp ((U₁ ⊓ U₂ : OpenNormalSubgroup G) : Subgroup G).subtype) :=
    fun g => hmU₂ ⟨g.1, hSub₂ g.2⟩
  rw [layerInfl_seamLayerClass_refine i j hexact hmono hV₁ m₁ hmU₁ hmV₁ hfix₁,
    layerInfl_seamLayerClass_refine i j hexact hmono hV₂ m₂ hmU₂ hmV₂ hfix₂]
  -- now both are computed at the common layer `V`; the two seam classes agree
  have hcls : seamLayerClass i j hexact hmono (U₁ ⊓ U₂) m₁ hmV₁ hfix₁
      = seamLayerClass i j hexact hmono (U₁ ⊓ U₂) m₂ hmV₂ hfix₂ := by
    rw [seamLayerClass, seamLayerClass]
    congr 1
    rw [H1π_eq_iff]
    exact seamLayerCocycle_sub_mem_coboundaries i j hexact hmono (U₁ ⊓ U₂)
      m₁ m₂ hmV₁ hmV₂ hfix₁ hfix₂ hsame
  rw [hcls]

/-!
## Choice-independence of the inflated seam class (part (b): representative modulo norms)

We now prove the second half of the well-definedness crux: the inflated seam
class is unchanged when the `G`-fixed representative `m''` is altered by a
universal norm `N_{G/U₀} a''`.  The mathematical heart is that a **norm
representative admits a `G`-fixed lift**: at a layer `U₀` trivializing all three
modules, the map `j : A^{U₀} → (A'')^{U₀}` is surjective (`layerShortExact`), so a
lift `a ∈ A^{U₀}` of `a''` exists, and its finite-group norm
`m₀ := N_{G/U₀} a ∈ A^{U₀}` is `G`-fixed with `j(m₀) = N_{G/U₀} a''`.  For a
`G`-fixed lift the seam cocycle `σ ↦ σ•m − m` is identically zero, so the seam
class — and hence its inflation — vanishes; by part (a) this is independent of
the chosen layer and lift.  This mirrors
`tateProfiniteδPSeamFixedLayer_norm_eq_zero`
(`CFT/ProfiniteCohomology/TateConnecting.lean`).
-/

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Vanishing of the seam cocycle for a `G`-fixed lift** (part (b) core).
If the lift `m` is `G`-invariant (`A.ρ g m = m` for all `g`), then the seam
cocycle `σ ↦ σ•m − m` is identically zero: its `A'`-value `seamPre … g` maps
under the injective `i` to `g•m − m = 0`. -/
-- blueprint.tex cf:tate-les-lc(b) (a `G`-fixed lift gives the zero seam cocycle, ~7610)
theorem seamLayerCocycle_eq_zero_of_isGInvariant (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m)
    (hG : ∀ g : G, A.ρ g m = m) :
    seamLayerCocycle i j hexact hmono U m hmU hfix = 0 := by
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply Subtype.ext
    -- underlying `A'`-value: `seamPre … g = 0`, since `i (seamPre g) = g•m − m = 0`
    change (seamPre i j hexact m hfix g : A'.V) =
      ((0 : (Rep.quotientToInvariants A' (U : Subgroup G)).V) : A'.V)
    apply hmono
    rw [seamPre_spec, hG g, sub_self, ZeroMemClass.coe_zero, map_zero]

omit [TotallyDisconnectedSpace G] in
/-- **Vanishing of the seam class for a `G`-fixed lift** (part (b) core).
Any `G`-invariant lift `m` produces the zero finite-layer seam class in
`Ĥ¹(G/U, (A')ᵁ)`. -/
-- blueprint.tex cf:tate-les-lc(b) (a `G`-fixed lift gives the zero seam class, ~7610)
theorem seamLayerClass_eq_zero_of_isGInvariant (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m)
    (hG : ∀ g : G, A.ρ g m = m) :
    seamLayerClass i j hexact hmono U m hmU hfix = 0 := by
  rw [seamLayerClass,
    seamLayerCocycle_eq_zero_of_isGInvariant i j hexact hmono U m hmU hfix hG,
    map_zero, map_zero]

omit [TotallyDisconnectedSpace G] in
/-- **Vanishing of the inflated seam class for a `G`-fixed lift** (part (b), the
inflated form).  Immediate from `seamLayerClass_eq_zero_of_isGInvariant` since
`layerInfl A' U` is a `k`-linear map. -/
-- blueprint.tex cf:tate-les-lc(b) (inflation of the zero seam class is `0`, ~7610)
theorem layerInfl_seamLayerClass_eq_zero_of_isGInvariant (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m)
    (hG : ∀ g : G, A.ρ g m = m) :
    (layerInfl A' U) (seamLayerClass i j hexact hmono U m hmU hfix) = 0 := by
  rw [seamLayerClass_eq_zero_of_isGInvariant i j hexact hmono U m hmU hfix hG, map_zero]

omit [TotallyDisconnectedSpace G] in
/-- **Representative independence via a `G`-fixed lift** (part (b), general form).
If the `G`-fixed image `m'' = j(m)` of *some* lift datum `(U, m)` admits a
`G`-fixed lift `(U₀, m₀)` — i.e. `m₀ ∈ A^{U₀}` with `A.ρ g m₀ = m₀` for all `g`
and `j(m₀) = j(m)` — then the inflated seam class of `(U, m)` is `0`.  Combined
with the norm-lift construction below, this is exactly the statement that the
inflated seam class kills the universal norms. -/
-- blueprint.tex cf:tate-les-lc(b) (norm reps have `G`-fixed lifts, so infl class = 0, ~7610)
theorem layerInfl_seamLayerClass_eq_zero_of_exists_isGInvariant_lift
    (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m)
    (U₀ : OpenNormalSubgroup G) (m₀ : A.V)
    (hmU₀ : m₀ ∈ invariants (A.ρ.comp (U₀ : Subgroup G).subtype))
    (hG₀ : ∀ g : G, A.ρ g m₀ = m₀)
    (hsame : j.hom m = j.hom m₀) :
    (layerInfl A' U) (seamLayerClass i j hexact hmono U m hmU hfix) = 0 := by
  have hfix₀ : ∀ g : G, A''.ρ g (j.hom m₀) = j.hom m₀ := fun g => by
    rw [← hsame]; exact hfix g
  rw [layerInfl_seamLayerClass_indep i j hexact hmono U U₀ m m₀ hmU hmU₀ hfix hfix₀ hsame]
  exact layerInfl_seamLayerClass_eq_zero_of_isGInvariant i j hexact hmono U₀ m₀ hmU₀ hfix₀ hG₀

open ContinuousCohomology in
omit [TotallyDisconnectedSpace G] in
/-- **The inflated seam class kills the universal norms** (part (b), headline).
At a layer `U₀` trivializing all three modules of the short exact sequence
`0 → A' →ⁱ A →ʲ A'' → 0` (so `j` is surjective), the inflated finite-layer seam
class of any representative that equals a universal norm `N_{G/U₀} a''` vanishes.

Proof: the finite-group norm `N_{G/U₀} a''` of `a'' ∈ (A'')^{U₀}` admits a
`G`-fixed lift `m₀ = N_{G/U₀} a` (`a` a lift of `a''`, which exists because `j` is
surjective on `U₀`-invariants below the trivializing layer, and `N_{G/U₀} a` is
`G`-fixed by `Representation.self_norm_apply`); its image under `j` is
`N_{G/U₀} a''` by naturality of the norm (`Rep.norm_comm`).  Then
`layerInfl_seamLayerClass_eq_zero_of_exists_isGInvariant_lift` applies.

This mirrors `tateProfiniteδPSeamFixedLayer_norm_eq_zero`
(`CFT/ProfiniteCohomology/TateConnecting.lean`). -/
-- blueprint.tex cf:tate-les-lc(b) (the seam boundary kills `N_{G/U₀} A''`, ~7610)
theorem layerInfl_seamLayerClass_norm_eq_zero
    (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hepi : Function.Surjective j.hom.toLinearMap)
    (U₀ : OpenNormalSubgroup G) [Finite (G ⧸ (U₀ : Subgroup G))]
    (hfixA : IsFixedBy A (U₀ : Subgroup G))
    (a'' : (Rep.quotientToInvariants A'' (U₀ : Subgroup G)).V)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m)
    (hval : j.hom m
      = ((Rep.norm (Rep.quotientToInvariants A'' (U₀ : Subgroup G))).asHom.hom a'').val) :
    (layerInfl A' U) (seamLayerClass i j hexact hmono U m hmU hfix) = 0 := by
  -- lift `a''.val` to `a ∈ A^{U₀}` (`j` surjective; `A` fixed by `U₀`)
  obtain ⟨a, ha⟩ := hepi a''.val
  have haInv : a ∈ invariants (A.ρ.comp (U₀ : Subgroup G).subtype) :=
    fun u => hfixA a u.1 u.2
  -- the underlying value of the functor-mapped `j` is `j.hom` on `.val`
  have hvalmap : ∀ v : (Rep.quotientToInvariants A (U₀ : Subgroup G)).V,
      (((Rep.quotientToInvariantsFunctor (k := k) (U₀ : Subgroup G)).map j).hom v).val
        = j.hom v.val := fun _ => rfl
  -- the `G`-fixed norm lift `m₀ = N_{G/U₀} a`
  set m₀ : A.V :=
    ((Rep.norm (Rep.quotientToInvariants A (U₀ : Subgroup G))).asHom.hom ⟨a, haInv⟩).val with hm₀
  have hm₀Inv : m₀ ∈ invariants (A.ρ.comp (U₀ : Subgroup G).subtype) :=
    ((Rep.norm (Rep.quotientToInvariants A (U₀ : Subgroup G))).asHom.hom ⟨a, haInv⟩).2
  have hm₀G : ∀ g : G, A.ρ g m₀ = m₀ := fun g =>
    congrArg Subtype.val
      (Representation.self_norm_apply (Rep.quotientToInvariants A (U₀ : Subgroup G)).ρ
        (QuotientGroup.mk g) ⟨a, haInv⟩)
  -- `j m₀ = N_{G/U₀} a'' = j m` by naturality of the norm
  have hjm₀ : j.hom m₀ = j.hom m := by
    rw [hval]
    have hφa : ((Rep.quotientToInvariantsFunctor (k := k) (U₀ : Subgroup G)).map j).hom
        ⟨a, haInv⟩ = a'' := Subtype.ext ha
    have hnc := Rep.norm_comm_apply
      ((Rep.quotientToInvariantsFunctor (k := k) (U₀ : Subgroup G)).map j) ⟨a, haInv⟩
    rw [hφa] at hnc
    have hval' := congrArg Subtype.val hnc
    exact (hval'.trans (hvalmap _)).symm
  exact layerInfl_seamLayerClass_eq_zero_of_exists_isGInvariant_lift
    i j hexact hmono U m hmU hfix U₀ m₀ hm₀Inv hm₀G hjm₀.symm

end SeamIndep

/-!
## The global seam map on the compact invariants `(A'')^G`

Assembling the choice-independent inflated finite-layer seam class into a single
`k`-linear map

  `seamGlobal : (A''.ρ).invariants →ₗ[k] Θ¹(G,A') = tateProfinite A' 1`

(blueprint.tex ~7588–7612, `\label{cf:tate-les-lc}`).  A `G`-fixed representative
`m'' ∈ (A'')^G` is lifted to a finite-layer datum `(U, m)` via `seamLayerLift`
(existence needs `A` discrete, `hA : IsDiscrete A`), and sent to the inflated seam
class `layerInfl A' U (seamLayerClass … U m …)` of ANY such lift.  The value is
well defined by `layerInfl_seamLayerClass_indep` (`seamGlobalVal_eq`).  Additivity
and `k`-scalar compatibility come from additivity/`k`-linearity of the seam value
`seamPre` in the lift `m`, transported through the `k`-linear
`H1π`/`tateCohomologyIsoGroupCohomology`/`layerInfl`.

This is the value building block of the concrete degree-`0` boundary `δ⁰`; it is
consumed by the sibling `-5` (universal-norm vanishing, already available here as
`layerInfl_seamLayerClass_norm_eq_zero`) and by the parent δ⁰ assembly (descent
through the compact surjection `(A'')^G ↠ Θ⁰(G,A'')`).
-/

section SeamGlobal

variable {A' A A'' : Rep k G}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Additivity of the seam value** `seamPre` in the lift `m`.  Since
`i (seamPre (m₁+m₂) g) = (g•(m₁+m₂)) − (m₁+m₂)`, the injectivity of `i` forces
`seamPre (m₁+m₂) g = seamPre m₁ g + seamPre m₂ g`. -/
-- blueprint.tex cf:tate-les-lc (the seam cocycle `σ↦σ•m−m` is additive in `m`, ~7602)
theorem seamPre_add (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (m₁ m₂ : A.V)
    (hfix₁ : ∀ g : G, A''.ρ g (j.hom m₁) = j.hom m₁)
    (hfix₂ : ∀ g : G, A''.ρ g (j.hom m₂) = j.hom m₂)
    (hfixs : ∀ g : G, A''.ρ g (j.hom (m₁ + m₂)) = j.hom (m₁ + m₂)) (g : G) :
    seamPre i j hexact (m₁ + m₂) hfixs g
      = seamPre i j hexact m₁ hfix₁ g + seamPre i j hexact m₂ hfix₂ g := by
  apply hmono
  simp only [map_add, seamPre_spec]
  abel

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`k`-scalar compatibility of the seam value** `seamPre` in the lift `m`. -/
-- blueprint.tex cf:tate-les-lc (the seam cocycle `σ↦σ•m−m` is `k`-linear in `m`, ~7602)
theorem seamPre_smul (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (c : k) (m : A.V)
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m)
    (hfixc : ∀ g : G, A''.ρ g (j.hom (c • m)) = j.hom (c • m)) (g : G) :
    seamPre i j hexact (c • m) hfixc g = c • seamPre i j hexact m hfix g := by
  apply hmono
  simp only [map_smul, seamPre_spec, smul_sub]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Additivity of the seam layer cocycle** in the lift `m` (at a fixed layer
`V`).  Pointwise this is `seamPre_add`. -/
-- blueprint.tex cf:tate-les-lc (additivity of the layer cocycle `Z¹(G/V,(A')ᵛ)`, ~7602)
theorem seamLayerCocycle_add (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (V : OpenNormalSubgroup G) (m₁ m₂ : A.V)
    (hmV₁ : m₁ ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hmV₂ : m₂ ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hmVs : m₁ + m₂ ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hfix₁ : ∀ g : G, A''.ρ g (j.hom m₁) = j.hom m₁)
    (hfix₂ : ∀ g : G, A''.ρ g (j.hom m₂) = j.hom m₂)
    (hfixs : ∀ g : G, A''.ρ g (j.hom (m₁ + m₂)) = j.hom (m₁ + m₂)) :
    seamLayerCocycle i j hexact hmono V (m₁ + m₂) hmVs hfixs
      = seamLayerCocycle i j hexact hmono V m₁ hmV₁ hfix₁
        + seamLayerCocycle i j hexact hmono V m₂ hmV₂ hfix₂ := by
  apply Subtype.ext
  rw [Submodule.coe_add]
  funext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [Pi.add_apply]
    apply Subtype.ext
    rw [Submodule.coe_add]
    exact seamPre_add i j hexact hmono m₁ m₂ hfix₁ hfix₂ hfixs g

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`k`-scalar compatibility of the seam layer cocycle** in the lift `m`. -/
-- blueprint.tex cf:tate-les-lc (`k`-linearity of the layer cocycle in `m`, ~7602)
theorem seamLayerCocycle_smul (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (V : OpenNormalSubgroup G) (c : k) (m : A.V)
    (hmV : m ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hmVc : c • m ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m)
    (hfixc : ∀ g : G, A''.ρ g (j.hom (c • m)) = j.hom (c • m)) :
    seamLayerCocycle i j hexact hmono V (c • m) hmVc hfixc
      = c • seamLayerCocycle i j hexact hmono V m hmV hfix := by
  apply Subtype.ext
  rw [SetLike.val_smul]
  funext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [Pi.smul_apply]
    apply Subtype.ext
    rw [SetLike.val_smul]
    exact seamPre_smul i j hexact hmono c m hfix hfixc g

omit [TotallyDisconnectedSpace G] in
/-- **Additivity of the seam layer class** in the lift `m` (at a fixed layer). -/
-- blueprint.tex cf:tate-les-lc (additivity of the layer class in `Ĥ¹(G/V,(A')ᵛ)`, ~7602)
theorem seamLayerClass_add (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (V : OpenNormalSubgroup G) (m₁ m₂ : A.V)
    (hmV₁ : m₁ ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hmV₂ : m₂ ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hmVs : m₁ + m₂ ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hfix₁ : ∀ g : G, A''.ρ g (j.hom m₁) = j.hom m₁)
    (hfix₂ : ∀ g : G, A''.ρ g (j.hom m₂) = j.hom m₂)
    (hfixs : ∀ g : G, A''.ρ g (j.hom (m₁ + m₂)) = j.hom (m₁ + m₂)) :
    seamLayerClass i j hexact hmono V (m₁ + m₂) hmVs hfixs
      = seamLayerClass i j hexact hmono V m₁ hmV₁ hfix₁
        + seamLayerClass i j hexact hmono V m₂ hmV₂ hfix₂ := by
  rw [seamLayerClass, seamLayerClass, seamLayerClass,
    seamLayerCocycle_add i j hexact hmono V m₁ m₂ hmV₁ hmV₂ hmVs hfix₁ hfix₂ hfixs,
    map_add, map_add]

omit [TotallyDisconnectedSpace G] in
/-- **`k`-scalar compatibility of the seam layer class** in the lift `m`. -/
-- blueprint.tex cf:tate-les-lc (`k`-linearity of the layer class in `m`, ~7602)
theorem seamLayerClass_smul (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (V : OpenNormalSubgroup G) (c : k) (m : A.V)
    (hmV : m ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hmVc : c • m ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m)
    (hfixc : ∀ g : G, A''.ρ g (j.hom (c • m)) = j.hom (c • m)) :
    seamLayerClass i j hexact hmono V (c • m) hmVc hfixc
      = c • seamLayerClass i j hexact hmono V m hmV hfix := by
  rw [seamLayerClass, seamLayerClass,
    seamLayerCocycle_smul i j hexact hmono V c m hmV hmVc hfix hfixc,
    map_smul, map_smul]

/-- **The seam value on a single `G`-fixed representative** (deliverable 1).
For `m'' ∈ (A'')^G`, this is the inflated finite-layer seam class of the
(`Classical.choose`n) lift datum `(U, m)` produced by `seamLayerLift`.  It is
well defined (independent of the chosen `(U, m)`) by `seamGlobalVal_eq`, which
rests on `layerInfl_seamLayerClass_indep`. -/
-- blueprint.tex cf:tate-les-lc (value of `δ⁰` on `m'' ∈ (A'')^G`, ~7588–7612)
noncomputable def seamGlobalVal (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (m'' : (A''.ρ).invariants) : tateProfinite A' 1 :=
  layerInfl A' (seamLayerLift i j hij hA hSE m''.val).choose
    (seamLayerClass i j hexact hmono
      (seamLayerLift i j hij hA hSE m''.val).choose
      (seamLayerLift i j hij hA hSE m''.val).choose_spec.choose
      (seamLayerLift i j hij hA hSE m''.val).choose_spec.choose_spec.2
      (fun g => by
        rw [(seamLayerLift i j hij hA hSE m''.val).choose_spec.choose_spec.1]
        exact m''.2 g))

/-- **Well-definedness of the seam value** (deliverable 1): `seamGlobalVal m''`
equals the inflated seam class of *any* lift datum `(U, m)` of `m''`, not only the
chosen one.  Immediate from `layerInfl_seamLayerClass_indep`. -/
-- blueprint.tex cf:tate-les-lc (choice-independence of the value on `m''`, ~7605)
theorem seamGlobalVal_eq (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (m'' : (A''.ρ).invariants)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m)
    (hval : j.hom m = m''.val) :
    seamGlobalVal i j hij hexact hmono hA hSE m''
      = layerInfl A' U (seamLayerClass i j hexact hmono U m hmU hfix) := by
  rw [seamGlobalVal]
  exact layerInfl_seamLayerClass_indep i j hexact hmono
    (seamLayerLift i j hij hA hSE m''.val).choose U
    (seamLayerLift i j hij hA hSE m''.val).choose_spec.choose m _ hmU _ hfix
    ((seamLayerLift i j hij hA hSE m''.val).choose_spec.choose_spec.1.trans hval.symm)

/-- **The global seam map on `(A'')^G`** (deliverable 3, blueprint.tex ~7588–7612,
`\label{cf:tate-les-lc}`).  The choice-independent inflated finite-layer seam
class, bundled as a `k`-linear map `(A''.ρ).invariants →ₗ[k] Θ¹(G,A')`.

Additivity and `k`-scalar compatibility follow from `seamLayerClass_add` /
`seamLayerClass_smul` (additivity/`k`-linearity of the seam cocycle `σ ↦ σ•m − m`
in the lift `m`), applied on a common refining layer `V = U₁ ⊓ U₂` and pushed
through the `k`-linear `layerInfl`, using `seamGlobalVal_eq` to compute the value
on the sum/scalar lift. -/
-- blueprint.tex cf:tate-les-lc (the `k`-linear seam map `(A'')^G → Θ¹(G,A')`, ~7588–7612)
noncomputable def seamGlobal (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact) :
    (A''.ρ).invariants →ₗ[k] tateProfinite A' 1 where
  toFun := seamGlobalVal i j hij hexact hmono hA hSE
  map_add' a b := by
    obtain ⟨U₁, m₁, hjm₁, hmU₁⟩ := seamLayerLift i j hij hA hSE a.val
    obtain ⟨U₂, m₂, hjm₂, hmU₂⟩ := seamLayerLift i j hij hA hSE b.val
    have hV₁ : ((U₁ ⊓ U₂ : OpenNormalSubgroup G) : Subgroup G) ≤ (U₁ : Subgroup G) :=
      fun x hx => (inf_le_left : (U₁ ⊓ U₂ : OpenNormalSubgroup G) ≤ U₁) hx
    have hV₂ : ((U₁ ⊓ U₂ : OpenNormalSubgroup G) : Subgroup G) ≤ (U₂ : Subgroup G) :=
      fun x hx => (inf_le_right : (U₁ ⊓ U₂ : OpenNormalSubgroup G) ≤ U₂) hx
    have hmV₁ : m₁ ∈
        invariants (A.ρ.comp ((U₁ ⊓ U₂ : OpenNormalSubgroup G) : Subgroup G).subtype) :=
      fun g => hmU₁ ⟨g.1, hV₁ g.2⟩
    have hmV₂ : m₂ ∈
        invariants (A.ρ.comp ((U₁ ⊓ U₂ : OpenNormalSubgroup G) : Subgroup G).subtype) :=
      fun g => hmU₂ ⟨g.1, hV₂ g.2⟩
    have hmVs : m₁ + m₂ ∈
        invariants (A.ρ.comp ((U₁ ⊓ U₂ : OpenNormalSubgroup G) : Subgroup G).subtype) :=
      add_mem hmV₁ hmV₂
    have hfix₁ : ∀ g : G, A''.ρ g (j.hom m₁) = j.hom m₁ := fun g => by rw [hjm₁]; exact a.2 g
    have hfix₂ : ∀ g : G, A''.ρ g (j.hom m₂) = j.hom m₂ := fun g => by rw [hjm₂]; exact b.2 g
    have hjms : j.hom (m₁ + m₂) = (a + b).val := by rw [map_add, hjm₁, hjm₂]; rfl
    have hfixs : ∀ g : G, A''.ρ g (j.hom (m₁ + m₂)) = j.hom (m₁ + m₂) := fun g => by
      rw [hjms]; exact (a + b).2 g
    rw [seamGlobalVal_eq i j hij hexact hmono hA hSE (a + b) (U₁ ⊓ U₂) (m₁ + m₂) hmVs hfixs hjms,
      seamGlobalVal_eq i j hij hexact hmono hA hSE a (U₁ ⊓ U₂) m₁ hmV₁ hfix₁ hjm₁,
      seamGlobalVal_eq i j hij hexact hmono hA hSE b (U₁ ⊓ U₂) m₂ hmV₂ hfix₂ hjm₂,
      seamLayerClass_add i j hexact hmono (U₁ ⊓ U₂) m₁ m₂ hmV₁ hmV₂ hmVs hfix₁ hfix₂ hfixs,
      map_add]
  map_smul' c a := by
    obtain ⟨U₁, m₁, hjm₁, hmU₁⟩ := seamLayerLift i j hij hA hSE a.val
    have hmVc : c • m₁ ∈ invariants (A.ρ.comp (U₁ : Subgroup G).subtype) :=
      Submodule.smul_mem _ c hmU₁
    have hfix₁ : ∀ g : G, A''.ρ g (j.hom m₁) = j.hom m₁ := fun g => by rw [hjm₁]; exact a.2 g
    have hjmc : j.hom (c • m₁) = (c • a).val := by rw [map_smul, hjm₁]; rfl
    have hfixc : ∀ g : G, A''.ρ g (j.hom (c • m₁)) = j.hom (c • m₁) := fun g => by
      rw [hjmc]; exact (c • a).2 g
    rw [RingHom.id_apply,
      seamGlobalVal_eq i j hij hexact hmono hA hSE (c • a) U₁ (c • m₁) hmVc hfixc hjmc,
      seamGlobalVal_eq i j hij hexact hmono hA hSE a U₁ m₁ hmU₁ hfix₁ hjm₁,
      seamLayerClass_smul i j hexact hmono U₁ c m₁ hmU₁ hmVc hfix₁ hfixc,
      map_smul]

@[simp]
theorem seamGlobal_apply (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (m'' : (A''.ρ).invariants) :
    seamGlobal i j hij hexact hmono hA hSE m'' = seamGlobalVal i j hij hexact hmono hA hSE m'' :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Universal norms are `G`-invariant.**  Every universal norm `u ∈ N_G A` is a
layer norm `N_{G/U} w` (here at the top layer), and layer norms land in `A^G` by
`Representation.self_norm_apply`. -/
-- blueprint.tex cf:universal-norms (`N_{G/U}C^U ⊆ C^G`, so `N_G A ⊆ A^G`)
theorem mem_universalNorms_isInvariant {A : Rep k G} {u : A.V}
    (hu : u ∈ universalNorms A) (g : G) : A.ρ g u = u := by
  obtain ⟨y, hyr, hyeq⟩ :=
    Submodule.mem_map.mp (mem_universalNorms.mp hu (topOpenNormal : OpenNormalSubgroup G))
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hyr
  rw [← hyeq, ← hw]
  have hself := Representation.self_norm_apply
    (Rep.quotientToInvariants A (topOpenNormal : OpenNormalSubgroup G).toSubgroup).ρ
    (QuotientGroup.mk g) w
  have hv := congrArg Subtype.val hself
  rw [fixedRep_ρ_mk_coe] at hv
  exact hv

/-- **The global seam map kills the universal norms** (the descent hypothesis for
`δ⁰`, blueprint.tex ~7602–7612, `\label{cf:tate-les-lc}`).  If a `G`-fixed
representative `m'' ∈ (A'')^G` lies in the universal-norm submodule
`N_G A'' = ⋂_U N_{G/U}(A'')^U`, then `seamGlobal m'' = 0`.

Proof (the blueprint's snake top-row `N_G A ↠ N_G A''`): by the level-compact
surjectivity of the universal-norm map `N_G(j) : N_G A → N_G A''`
(`universalNorms_map_surjective`, `cf:tate-les-lc`(i)), the universal norm
`m''` lifts to a universal norm `u ∈ N_G A`, which is `G`-invariant
(`mem_universalNorms_isInvariant`).  Thus `m''` admits a `G`-fixed lift, so its
inflated finite-layer seam class vanishes
(`layerInfl_seamLayerClass_eq_zero_of_exists_isGInvariant_lift`).  Since
`ker (tateZeroFromInvariants) = N_G A''` (sibling `-4`), this is exactly the
descent hypothesis letting `seamGlobal` factor through the compact surjection to
define `δ⁰`. -/
-- blueprint.tex cf:tate-les-lc (the seam map descends: it kills `N_G A''`, ~7602–7612)
theorem seamGlobal_eq_zero_of_mem_universalNorms
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (m'' : (A''.ρ).invariants)
    (hUN : (m'' : A''.V) ∈ universalNorms A'') :
    seamGlobal i j hij hexact hmono hA hSE m'' = 0 := by
  -- Lift the universal norm `m''` to a `G`-invariant universal norm `u ∈ N_G A`.
  obtain ⟨u, huUN, hju⟩ :=
    universalNorms_map_surjective hlcA hlcA'' j hf hsurj m''.val hUN
  have huG : ∀ g : G, A.ρ g u = u := mem_universalNorms_isInvariant huUN
  -- Compute `seamGlobal m''` from any lift datum `(U, m)` of `m''`.
  obtain ⟨U, m, hjm, hmU⟩ := seamLayerLift i j hij hA hSE m''.val
  have hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m := fun g => by rw [hjm]; exact m''.2 g
  rw [seamGlobal_apply, seamGlobalVal_eq i j hij hexact hmono hA hSE m'' U m hmU hfix hjm]
  -- The `G`-fixed lift `u` of `m''` forces the inflated seam class to vanish.
  set U₀ : OpenNormalSubgroup G := topOpenNormal with hU₀
  have hmU₀ : u ∈ invariants (A.ρ.comp (U₀ : Subgroup G).subtype) :=
    (Representation.mem_invariants _ _).2 (fun g => huG g)
  exact layerInfl_seamLayerClass_eq_zero_of_exists_isGInvariant_lift
    i j hexact hmono U m hmU hfix U₀ u hmU₀ huG (hjm.trans hju.symm)

/-- **The global seam map kills any element with a `G`-invariant lift.**  If a
`G`-fixed representative `m'' ∈ (A'')^G` admits a `G`-invariant preimage
`u ∈ A` under `j` (i.e. `A.ρ g u = u` for all `g` and `j u = m''`), then
`seamGlobal m'' = 0`.  Indeed the top-layer datum `(⊤, u)` is a `G`-fixed lift
of `m''`, so its inflated seam class vanishes
(`layerInfl_seamLayerClass_eq_zero_of_exists_isGInvariant_lift`), and this is the
value of `seamGlobal m''` by `seamGlobalVal_eq`.  This is the direct form of the
descent fact used to prove `tateLESMapj_comp_tateδ0`: any class coming from
`Θ⁰(G,A)` has a `G`-invariant lift, hence is killed. -/
-- blueprint.tex cf:tate-les-lc (the seam map kills classes with a `G`-invariant lift, ~7602)
theorem seamGlobal_eq_zero_of_exists_isGInvariant_lift
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (m'' : (A''.ρ).invariants)
    (u : A.V) (huG : ∀ g : G, A.ρ g u = u) (hju : j.hom u = m''.val) :
    seamGlobal i j hij hexact hmono hA hSE m'' = 0 := by
  -- Compute `seamGlobal m''` from any lift datum `(U, m)` of `m''`.
  obtain ⟨U, m, hjm, hmU⟩ := seamLayerLift i j hij hA hSE m''.val
  have hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m := fun g => by rw [hjm]; exact m''.2 g
  rw [seamGlobal_apply, seamGlobalVal_eq i j hij hexact hmono hA hSE m'' U m hmU hfix hjm]
  -- The `G`-fixed lift `u` of `m''` (at the top layer) forces the seam class to vanish.
  set U₀ : OpenNormalSubgroup G := topOpenNormal with hU₀
  have hmU₀ : u ∈ invariants (A.ρ.comp (U₀ : Subgroup G).subtype) :=
    (Representation.mem_invariants _ _).2 (fun g => huG g)
  exact layerInfl_seamLayerClass_eq_zero_of_exists_isGInvariant_lift
    i j hexact hmono U m hmU hfix U₀ u hmU₀ huG (hjm.trans hju.symm)

end SeamGlobal

/-!
## The concrete degree-`0` connecting map `δ⁰`

We now assemble the boundary
`δ⁰ : Θ⁰(G,A'') = tateProfinite A'' 0 ⟶ Θ¹(G,A') = tateProfinite A' 1`
(blueprint.tex ~7585–7642, `\label{cf:tate-les-lc}`(ii)).

The degree-`0` profinite object `tateProfinite A'' 0` is the inverse limit
`varprojlim_V ((A'')^G / B_V)` (`tateProfinite_zero_addEquiv_invLim`), and because
`A''` is **level-compact** the compact-invariants coset map
`q₀ : (A'')^G ↠ varprojlim_V ((A'')^G/B_V)` is *surjective*
(`tateZeroFromInvariantsToInvLim_surjective`) with kernel exactly the universal
norms `N_G A''` (`tateZeroFromInvariantsToInvLim_ker`).  The blueprint's
element-wise seam value `seamGlobal : (A'')^G →ₗ Θ¹(G,A')` kills the universal
norms (`seamGlobal_eq_zero_of_mem_universalNorms`), i.e. `ker q₀ ⊆ ker seamGlobal`,
so `seamGlobal` **descends** through the surjection `q₀` to a well-defined map out
of the inverse limit — this descent *is* `δ⁰`.  This is exactly the blueprint's
point that `δ⁰` "need not be continuous": it is defined by lifting a `G`-fixed
representative to a finite layer, and well-definedness on `Θ⁰` rests on the
compact global-representative fact (no completion gap), not on any cocone/limit
functoriality (which fails, per the session-1 negative result).

Because the degree-`0` inverse-limit model `tateProfinite_zero_addEquiv_invLim`
is only available for `A : Rep ℤ G` with `G : Type` (the class-formations base
ring is `ℤ`; the general-`k` model triggers a genuine `Module ℤ` diamond), `δ⁰`
is assembled here in that setting.  It carries the additional faithful hypothesis
`IsDiscrete A` (the blueprint assumes all modules are discrete; it is needed by
`seamLayerLift`) on top of the level-compact Tate LES bundle.
-/

section DeltaZero

-- `Module ℤ` diamond: `↑A` carries both the `Rep`-structure module `Rep.hV2`
-- (used by `seamGlobal`, `tateZeroFromInvariants*` and their invariants carrier)
-- and the generic `AddCommGroup.toIntModule`.  Default synthesis prefers
-- `toIntModule`, which would mismatch the `hV2`-based types of the imported
-- degree-`0` machinery; boosting `Rep.hV2` forces every `↑A'`/`↑A`/`↑A''` module
-- and all intermediate linear maps onto the `hV2` structure (same technique as
-- `CFT/Foundations/DimensionShift.lean`).

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A' A A'' : Rep ℤ G}

/-- An `eqToHom` between `ℤ`-module objects reflects vanishing (it is an isomorphism).
(Extracted from `exists_seamPre_eq_coboundary` and
`exists_refine_layerInfl_eq_of_coeff_layerInfl_eq_zero`, PORT_STANDARD rule 7.) -/
private theorem eq_zero_of_eqToHom_apply_eq_zero {M N : ModuleCat ℤ} (h : M = N) (a : M)
    (ha : (eqToHom h) a = 0) : a = 0 := by
  subst h
  simpa using ha

/-- **The descent hypothesis for `δ⁰`.**  The kernel of the compact-invariants
coset map `q₀ : (A'')^G → varprojlim_V ((A'')^G/B_V)` is contained in the kernel
of the global seam map `seamGlobal`.  Indeed `ker q₀ = N_G A''`
(`tateZeroFromInvariantsToInvLim_ker`) and `seamGlobal` kills the universal norms
(`seamGlobal_eq_zero_of_mem_universalNorms`).  This is the well-definedness fact
that lets `seamGlobal` descend through `q₀` to define `δ⁰`. -/
-- blueprint.tex cf:tate-les-lc (ii) (`ker q₀ = N_G A'' ⊆ ker seamGlobal`, ~7602–7612)
theorem seamGlobal_ker_le
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j) :
    (tateZeroFromInvariantsToInvLim A'').ker ≤
      (seamGlobal i j hij hexact hmono hA hSE).toAddMonoidHom.ker := by
  intro m hm
  rw [tateZeroFromInvariantsToInvLim_ker] at hm
  simp only [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
    Submodule.coe_subtype, Submodule.mem_toAddSubgroup] at hm
  rw [AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe]
  exact seamGlobal_eq_zero_of_mem_universalNorms i j hij hexact hmono hA hSE
    hlcA hlcA'' hf hsurj m hm

/-- **The concrete degree-`0` connecting map** `δ⁰ : Θ⁰(G,A'') ⟶ Θ¹(G,A')`
(deliverable 1; blueprint.tex ~7585–7642, `\label{cf:tate-les-lc}`(ii)).

For a short-exact `0 → A' →ⁱ A →ʲ A'' → 0` of level-compact `ℤ[G]`-modules with
`A` discrete, `δ⁰` is the descent of the global seam map
`seamGlobal : (A'')^G →ₗ Θ¹(G,A')` through the compact-invariants surjection
`q₀ : (A'')^G ↠ Θ⁰(G,A'')` (identified with `varprojlim_V ((A'')^G/B_V)` via
`tateProfinite_zero_addEquiv_invLim`).  The descent is legitimate because
`ker q₀ ⊆ ker seamGlobal` (`seamGlobal_ker_le`).

Concretely: `q₀` is surjective (level compactness of `A''`), so
`(A'')^G ⧸ ker q₀ ≃ varprojlim` (`quotientKerEquivOfSurjective`); `seamGlobal`
factors through `(A'')^G ⧸ ker q₀` (`QuotientAddGroup.lift`); precomposing with
the inverse of that equivalence and with the inverse-limit identification of
`Θ⁰` yields the additive map `δ⁰`, packaged as a `ℤ`-linear `ModuleCat`
morphism.  As the blueprint stresses, `δ⁰` need not be continuous. -/
-- blueprint.tex cf:tate-les-lc (ii) (concrete degree-`0` connecting map `δ⁰`, ~7585–7642)
noncomputable def tateδ0
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j) :
    tateProfinite A'' 0 ⟶ tateProfinite A' 1 :=
  let sg := (seamGlobal i j hij hexact hmono hA hSE).toAddMonoidHom
  let q₀ := tateZeroFromInvariantsToInvLim A''
  let hker : q₀.ker ≤ sg.ker :=
    seamGlobal_ker_le i j hij hexact hmono hA hSE hlcA hlcA'' hf hsurj
  let lift := QuotientAddGroup.lift q₀.ker sg hker
  let keq := QuotientAddGroup.quotientKerEquivOfSurjective q₀
    (tateZeroFromInvariantsToInvLim_surjective A'' hlcA'')
  let gAdd : ↥(tateProfinite A'' 0) →+ ↥(tateProfinite A' 1) :=
    lift.comp (keq.symm.toAddMonoidHom.comp
      (tateProfinite_zero_addEquiv_invLim A'').toAddMonoidHom)
  -- `X`/`Y` are given explicitly so that `ModuleCat.of ℤ ↥(tateProfinite _ _)` meets the declared
  -- type by structure eta, instead of unfolding `tateProfinite` to its degree-`1` colimit.
  ModuleCat.ofHom (X := ↥(tateProfinite A'' 0)) (Y := ↥(tateProfinite A' 1))
    { toFun := gAdd
      map_add' := gAdd.map_add
      map_smul' := fun c a =>
        (congrArg gAdd (int_smul_eq_zsmul _ c a)).trans
          ((map_zsmul gAdd c a).trans (int_smul_eq_zsmul _ c (gAdd a)).symm) }

/-- Unfolding lemma for `tateδ0`: on elements, `δ⁰` is the descended seam map read through the
inverse-limit model of `Θ⁰` (the interface consumers rewrite with instead of unfolding the
definition). -/
theorem tateδ0_hom_apply
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (x : ↥(tateProfinite A'' 0)) :
    (tateδ0 i j hij hexact hmono hA hSE hlcA hlcA'' hf hsurj).hom x =
      QuotientAddGroup.lift (tateZeroFromInvariantsToInvLim A'').ker
        (seamGlobal i j hij hexact hmono hA hSE).toAddMonoidHom
        (seamGlobal_ker_le i j hij hexact hmono hA hSE hlcA hlcA'' hf hsurj)
        ((QuotientAddGroup.quotientKerEquivOfSurjective (tateZeroFromInvariantsToInvLim A'')
            (tateZeroFromInvariantsToInvLim_surjective A'' hlcA'')).symm
          (tateProfinite_zero_addEquiv_invLim A'' x)) :=
  rfl

/-- **Defining property of `δ⁰`** (the descent identity, blueprint.tex ~7602–7612).
For a `G`-fixed representative `m'' ∈ (A'')^G`, `δ⁰` applied to the class
`q₀(m'') ∈ Θ⁰(G,A'')` equals the element-wise seam value `seamGlobal m''`.  This
is exactly the blueprint's element-wise recipe for the boundary. -/
-- blueprint.tex cf:tate-les-lc (ii) (`δ⁰ ∘ q₀ = seamGlobal`, the element-wise recipe)
@[simp]
theorem tateδ0_tateZeroFromInvariants
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (m'' : (A''.ρ).invariants) :
    (tateδ0 i j hij hexact hmono hA hSE hlcA hlcA'' hf hsurj).hom
        (tateZeroFromInvariants A'' m'')
      = seamGlobal i j hij hexact hmono hA hSE m'' := by
  have hsurj0 := tateZeroFromInvariantsToInvLim_surjective A'' hlcA''
  -- `keq.symm (q₀ m'') = mk m''` since `keq (mk m'') = kerLift q₀ (mk m'') = q₀ m''`.
  have hk : (QuotientAddGroup.quotientKerEquivOfSurjective
        (tateZeroFromInvariantsToInvLim A'') hsurj0).symm
        (tateZeroFromInvariantsToInvLim A'' m'')
      = (QuotientAddGroup.mk m''
          : _ ⧸ (tateZeroFromInvariantsToInvLim A'').ker) := by
    rw [AddEquiv.symm_apply_eq]
    exact (QuotientAddGroup.kerLift_mk _ _).symm
  rw [tateδ0_hom_apply, tateZeroFromInvariants_apply, AddEquiv.apply_symm_apply, hk,
    QuotientAddGroup.lift_mk, LinearMap.toAddMonoidHom_coe]

/-- **The boundary is computed at a finite layer** (deliverable 2, general form;
blueprint.tex ~7588–7612, `\label{cf:tate-les-lc}`(iii)).  For *any* element
`x ∈ Θ⁰(G,A'')` there exist an open normal subgroup `U ≤ G` and a finite-layer
class `c ∈ Ĥ¹(G/U,(A')ᵁ)` such that `δ⁰(x) = infl_U(c)`.

The blueprint's element-wise recipe: `x` has a `G`-fixed representative
`m'' ∈ (A'')^G` (compact-invariants surjectivity `tateZeroFromInvariants_surjective`),
which lifts through `j` to some `m ∈ A^U` for an open normal `U`
(`seamLayerLift`, using that `A` is discrete).  Since `m'' = j(m)` with `m ∈ A^U`
is `G`-fixed, the boundary `δ⁰(x) = seamGlobal m''` is the inflation from the
layer `U` of the seam class of the cocycle `σ ↦ σ•m − m` (`seamGlobalVal_eq`). -/
-- blueprint.tex cf:tate-les-lc (iii) (`δ⁰(x) = infl_U(c)` at a finite layer, ~7588–7612)
theorem exists_tateδ0_eq_layerInfl
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (x : ↥(tateProfinite A'' 0)) :
    ∃ (U : OpenNormalSubgroup G)
      (c : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (U : Subgroup G))),
      (tateδ0 i j hij hexact hmono hA hSE hlcA hlcA'' hf hsurj).hom x
        = layerInfl A' U c := by
  -- `x` has a `G`-fixed representative `m'' ∈ (A'')^G` (compact surjectivity).
  obtain ⟨m'', hmx⟩ := tateZeroFromInvariants_surjective A'' hlcA'' x
  -- choose a layer lift `(U, m)` of `m''`.
  obtain ⟨U, m, hjm, hmU⟩ := seamLayerLift i j hij hA hSE m''.val
  have hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m := fun g => by rw [hjm]; exact m''.2 g
  refine ⟨U, seamLayerClass i j hexact hmono U m hmU hfix, ?_⟩
  subst hmx
  rw [tateδ0_tateZeroFromInvariants i j hij hexact hmono hA hSE hlcA hlcA'' hf hsurj m'',
    seamGlobal_apply,
    seamGlobalVal_eq i j hij hexact hmono hA hSE m'' U m hmU hfix hjm]

/-- **Finite-layer lift lemma for `δ⁰`** (deliverable 2; blueprint.tex ~7588–7642,
`\label{cf:tate-les-lc}`(iii)).  For a prime `p` and a `p`-Sylow element
`x ∈ Θ⁰(G,A'')(p)`, the boundary `δ⁰(x)` is computed at a finite layer `U`: there
exist `U ≤ G` open normal, natural numbers `N, k` with `#(G/U) = N·pᵏ` and
`(N,p) = 1`, and a class `c ∈ Ĥ¹(G/U,(A')ᵁ)` such that `δ⁰(x) = infl_U(c)`.

The finite-layer contribution `δ⁰(x) = infl_U(c)` holds for every `x`
(`exists_tateδ0_eq_layerInfl`); the extra data here is the factorization of the
layer index `#(G/U) = Nat.card (G/U)` into its prime-to-`p` part `N = ord_compl`
and `p`-part `pᵏ` (automatic for any finite index).  The `p`-Sylow hypothesis on
`x` records the intended usage domain (the crux for the `p`-primary refinement,
sibling `class-formations-6-5-5-4-2-1-3`): there `#(G/U) = N·pᵏ` annihilates the
layer group `Ĥ¹(G/U,(A')ᵁ)` (`card_smul_tateCohomology`), and `N` (coprime to `p`)
acts invertibly on its `p`-part. -/
-- blueprint.tex cf:tate-les-lc (iii) (finite-layer lift of a `p`-Sylow element, ~7588–7642)
theorem exists_tateδ0_eq_layerInfl_pSylow
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hA : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (p : ℕ) (hp : p.Prime)
    (x : ↥(tateProfinite A'' 0))
    (_hx : x ∈ abelianProfinitePSylow p (↥(tateProfinite A'' 0))) :
    ∃ (U : OpenNormalSubgroup G) (N k : ℕ)
      (c : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (U : Subgroup G))),
      ¬ p ∣ N ∧ Nat.card (G ⧸ (U : Subgroup G)) = N * p ^ k ∧
      (tateδ0 i j hij hexact hmono hA hSE hlcA hlcA'' hf hsurj).hom x
        = layerInfl A' U c := by
  obtain ⟨U, c, hUc⟩ :=
    exists_tateδ0_eq_layerInfl i j hij hexact hmono hA hSE hlcA hlcA'' hf hsurj x
  have : Finite (G ⧸ (U : Subgroup G)) := inferInstance
  set n := Nat.card (G ⧸ (U : Subgroup G)) with hn
  have hn0 : n ≠ 0 := Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  refine ⟨U, ordCompl[p] n, n.factorization p, c, Nat.not_dvd_ordCompl hp hn0, ?_, hUc⟩
  rw [mul_comm]
  exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm

omit [TotallyDisconnectedSpace G] in
/-- **Degree-`0` naturality of the compact-invariants coset map under `j`**
(child `class-formations-6-5-5-4-2-1-4-1-2-1`; blueprint.tex `\label{cf:tate-les-lc}`
(ii)).  The same-degree profinite map `Θ⁰(j) = tateLESMapj A A'' j 0` intertwines
the compact-invariants coset maps `q_A`/`q_{A''}` (`tateZeroFromInvariants`) with
the coefficient map `j` on invariants:
```
  Θ⁰(j) (q_A m) = q_{A''} (j m)      for  m ∈ (A)^G .
```
Both sides live in `tateProfinite A'' 0`.  Proof route (the direct inverse-limit
route of the task): `tateZeroFromInvariants` is defined through
`tateProfinite_zero_addEquiv_invLim`, so it suffices (that equiv being injective)
to match the two images componentwise in `varprojlim_V ((A'')^G/B_V)`.  The `V`-th
component is computed by the layer bridge `tateProfiniteπ_layerZeroIso_hom_apply`,
the projection compatibility of the profinite map `tateProfiniteMap_comp_π`, and
the finite-layer coefficient naturality of the degree-`0` identification
`tateProfiniteZeroLayerProj_layerIso_naturality`: the layer-quotient action sends
`[m] ↦ [j m]`, matching the `V`-component `[j m]` of `q_{A''}(j m)`. -/
-- blueprint.tex cf:tate-les-lc (ii) (naturality `Θ⁰(j)∘q_A = q_A''∘(j on invariants)`)
-- Long proof (≈75 lines, PORT_STANDARD rule 7).  Necessary? Yes: the inverse-limit model
-- forces a componentwise comparison — the left side through the profinite map's projection
-- compatibility and the layer naturality of the degree-`0` identification, the right side
-- through the definition of `tateZeroFromInvariants`; each half is a short `rw` chain.
-- General lemma to extract? The two halves (`hLHS`, `hRHS`) compute different maps and have
-- one user each; the layer bridge they share is already the API lemma
-- `tateProfiniteπ_layerZeroIso_hom_apply`.  Strategy: the task's direct inverse-limit route,
-- not circular.
theorem tateProfiniteMap_zero_tateZeroFromInvariants
    (j : A ⟶ A'') (m : (A.ρ).invariants)
    (hinv : j.hom (m : A) ∈ (A''.ρ).invariants) :
    (tateLESMapj A A'' j 0).hom (tateZeroFromInvariants A m)
      = tateZeroFromInvariants A'' ⟨j.hom (m : A), hinv⟩ := by
  set X0 := tateZeroFromInvariants A m with hX0
  set mjm : A''.ρ.invariants := ⟨j.hom (m : A), hinv⟩ with hmjm
  -- Reduce to a componentwise equality in the inverse-limit model.
  apply (tateProfinite_zero_addEquiv_invLim A'').injective
  apply Subtype.ext
  funext V
  -- The `equiv A` image of `q_A m` is the compatible family `V ↦ [m]`.
  have hEA : tateProfinite_zero_addEquiv_invLim A X0
      = tateZeroFromInvariantsToInvLim A m := by
    rw [hX0, tateZeroFromInvariants_apply, AddEquiv.apply_symm_apply]
  -- Layer value of `q_A m`: `(layerIso A V).hom (π_A X0) = [m]` (canonical carrier).
  have hzA : (tateProfiniteLayerZeroIso A V).hom
        ((tateProfiniteπ A 0 (le_refl 0) V) X0)
      = (tateProfiniteZeroLayerProj A V).hom m := by
    rw [tateProfiniteπ_layerZeroIso_hom_apply A V X0, invLimEval_apply, hEA,
      tateZeroFromInvariantsToInvLim_coe]
    rfl
  -- Consequently `π_A X0 = (layerIso A V).inv [m]`.
  have hzAinv : (tateProfiniteπ A 0 (le_refl 0) V) X0
      = (tateProfiniteLayerZeroIso A V).inv.hom
          ((tateProfiniteZeroLayerProj A V).hom m) := by
    rw [← hzA]
    exact ((tateProfiniteLayerZeroIso A V).hom_inv_id_apply _).symm
  -- Finite-layer coefficient naturality of the degree-`0` identification.
  have hnat := tateProfiniteZeroLayerProj_layerIso_naturality
    (ShortComplex.mk (0 : A ⟶ A) j (zero_comp)) V
  have HN := congrArg (fun mm => (ModuleCat.Hom.hom mm) m) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at HN
  -- `HN : (layerIso A'' V).inv [j m] = (fixedRepMap-map) ((layerIso A V).inv [m])`.
  -- Projection compatibility of the profinite map at `V`.
  have hcompπ := congrArg (fun mm => (ModuleCat.Hom.hom mm) X0)
    (tateProfiniteMap_comp_π A A'' j 0 (le_refl (0 : ℤ)) V)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcompπ
  -- LHS `V`-component reduced to the layer form `[j m]`.
  have hLHS : (tateProfinite_zero_addEquiv_invLim A''
        ((tateLESMapj A A'' j 0).hom X0)).1 V
      = (tateProfiniteZeroLayerProj A'' V).hom
          (((Rep.invariantsFunctor ℤ G).map j).hom m) := by
    have e1 := (tateProfiniteπ_layerZeroIso_hom_apply A'' V
      ((tateLESMapj A A'' j 0).hom X0)).symm
    rw [invLimEval_apply] at e1
    rw [e1]
    -- `tateLESMapj = tateProfiniteMap` (defeq); rewrite the projection.
    change (tateProfiniteLayerZeroIso A'' V).hom
        ((tateProfiniteπ A'' 0 (le_refl 0) V)
          ((tateProfiniteMap A A'' j 0).hom X0)) = _
    -- Argument-level identity (in `Θ⁰(G/V,(A'')^V)`, a non-quotient type): the
    -- layer projection of the mapped class is `(layerIso A'' V).inv [j m]`.
    have inner : (tateProfiniteπ A'' 0 (le_refl 0) V)
          ((tateProfiniteMap A A'' j 0).hom X0)
        = (tateProfiniteLayerZeroIso A'' V).inv.hom
            ((tateProfiniteZeroLayerProj A'' V).hom
              (((Rep.invariantsFunctor ℤ G).map j).hom m)) := by
      rw [hcompπ, hzAinv]; exact HN.symm
    exact (congrArg (fun z => (tateProfiniteLayerZeroIso A'' V).hom z) inner).trans
      ((tateProfiniteLayerZeroIso A'' V).inv_hom_id_apply _)
  -- RHS `V`-component reduced to the layer form `[j m]`.
  have hRHS : (tateProfinite_zero_addEquiv_invLim A''
        (tateZeroFromInvariants A'' mjm)).1 V
      = (tateProfiniteZeroLayerProj A'' V).hom mjm := by
    have e1 := (tateProfiniteπ_layerZeroIso_hom_apply A'' V
      (tateZeroFromInvariants A'' mjm)).symm
    rw [invLimEval_apply] at e1
    rw [e1, tateProfiniteπ_layerZeroIso_hom_apply A'' V (tateZeroFromInvariants A'' mjm),
      invLimEval_apply,
      show tateProfinite_zero_addEquiv_invLim A'' (tateZeroFromInvariants A'' mjm)
          = tateZeroFromInvariantsToInvLim A'' mjm from by
        rw [tateZeroFromInvariants_apply, AddEquiv.apply_symm_apply],
      tateZeroFromInvariantsToInvLim_coe]
    rfl
  rw [hLHS, hRHS]
  -- Both sides are `[j m]`; reconcile `(invariantsFunctor).map j` with `⟨j m, hinv⟩`.
  refine congrArg (fun x => (tateProfiniteZeroLayerProj A'' V).hom x) ?_
  apply Subtype.ext
  rfl

/-!
## Degree-`0` composite-zero and exactness for the concrete boundary `δ⁰`

The genuinely NEW, self-contained node facts for the concrete degree-`0`
connecting map `tateδ0` (`\label{cf:tate-les-lc}`(ii), ℤ-coefficient / `G : Type`),
mirroring the negative-range analogues `tateLES_exact_at_A''` / `tateLES_exact_at_A'`
of `TateLESStatement.lean` and the composite-zeros of `TateLESCompositeZero.lean`.

These feed the concrete-`δ⁰` two-sided assembly
(`class-formations-6-5-5-4-2-1-4-1`, `tateLES_twoSided_unbounded_deltaZero`).
-/

/-- **Composite-zero at `Θ⁰(G,A'')`** (deliverable 1; `\label{cf:tate-les-lc}`(ii),
degree-`0`).  The same-degree map `Θ⁰(G,A) →ʲ Θ⁰(G,A'')` followed by the concrete
connecting map `δ⁰` composes to zero.

Proof route (the ℤ / degree-`0` analogue of `tateLESMapj_comp_tateδLES`): every
element of `Θ⁰(G,A) = tateProfinite A 0` has a `G`-fixed representative
`m ∈ (A)^G` (compact-invariants surjectivity `tateZeroFromInvariants_surjective`,
level compactness of `A`).  By naturality of the compact-invariants coset map
under the coefficient map `j`
(`tateProfiniteMap_zero_tateZeroFromInvariants`, child `…-1`),
`Θ⁰(j)(q_A m) = q_{A''}(jₘ m)` where `jₘ m ∈ (A'')^G`.  The descent identity
`tateδ0_tateZeroFromInvariants` then gives `δ⁰(q_{A''}(jₘ m)) = seamGlobal (jₘ m)`,
and `jₘ m = j(m)` admits the `G`-invariant lift `m`, so
`seamGlobal_eq_zero_of_exists_isGInvariant_lift` kills it. -/
-- blueprint.tex cf:tate-les-lc (ii) (composite-zero at the node Θ⁰(G,A''), degree 0)
theorem tateLESMapj_comp_tateδ0
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j) :
    tateLESMapj A A'' j 0
        ≫ tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj = 0 := by
  -- Elementwise on `ModuleCat ℤ`, using compact-invariants surjectivity of the
  -- source coset map to reduce to a `G`-fixed representative `m ∈ (A)^G`.
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  obtain ⟨m, rfl⟩ := tateZeroFromInvariants_surjective A hlcA x
  -- `j m ∈ (A'')^G`: naturality of `j` plus invariance of `m`.
  have hinv : j.hom (m : A) ∈ (A''.ρ).invariants :=
    (A''.ρ.mem_invariants _).2 (fun g => by
      rw [← Rep.hom_comm_apply j g (m : A)]; exact congrArg j.hom (m.2 g))
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
    LinearMap.zero_apply]
  -- Degree-`0` naturality (child `…-1`) : `Θ⁰(j)(q_A m) = q_{A''}(j m)`.
  rw [tateProfiniteMap_zero_tateZeroFromInvariants j m hinv,
    -- Descent identity : `δ⁰(q_{A''}(j m)) = seamGlobal (j m)`.
    tateδ0_tateZeroFromInvariants i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj
      ⟨j.hom (m : A), hinv⟩]
  -- `j m` has the `G`-invariant lift `m`, so the seam class vanishes.
  exact seamGlobal_eq_zero_of_exists_isGInvariant_lift i j hij hexact hmono hAdisc hSE
    ⟨j.hom (m : A), hinv⟩ (m : A) (fun g => m.2 g) rfl

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer inflation naturality under `Θ¹(i)`** (helper for the degree-`0`
composite-zero at `Θ¹(G,A')`).  Transporting a finite-layer class `c ∈
Ĥ¹(G/U,(A')ᵁ)` up to `Θ¹(G,A')` via `layerInfl A' U` and then applying the
coefficient-induced map `Θ¹(i) = tateProfiniteMap A' A i 1` equals first pushing
`c` through the finite-layer coefficient map
`Θ¹(i)_U = (tateCohomologyFunctor 1).map (fixedRepMap A' A i U)` and then
inflating with `layerInfl A U`.

This is the naturality square of the inflation-colimit inclusion
`colimit.ι (finiteLayerSystem · 1) (op U)` (whose functoriality in the
coefficients is `finiteLayerSystemNatTrans`, consumed by `tateProfiniteMap`)
composed with the coefficient naturality of the finite-group Tate↔ordinary bridge
`tateCohomologyIsoGroupCohomology`. -/
-- blueprint.tex cf:tate-les-lc (iii) (naturality of `infl` under `Θ¹(i)`)
theorem layerInfl_naturality (i : A' ⟶ A) (U : OpenNormalSubgroup G)
    (c : (tateCohomologyFunctor (1 : ℤ)).obj (Rep.quotientToInvariants A' (U : Subgroup G))) :
    (tateProfiniteMap A' A i 1).hom (layerInfl A' U c)
      = layerInfl A U
          ((tateCohomologyFunctor (1 : ℤ)).map
            (fixedRepMap A' A i (U : Subgroup G)) c) := by
  -- Morphism-level naturality square, then evaluate at `c`.
  have hmor :
      layerInfl A' U ≫ tateProfiniteMap A' A i 1
        = (tateCohomologyFunctor (1 : ℤ)).map
            (fixedRepMap A' A i (U : Subgroup G)) ≫ layerInfl A U := by
    -- Coefficient naturality of the finite-group Tate↔ordinary bridge, stated with the
    -- integer degree `(1:ℤ)` so it matches the goal's `tateCohomologyFunctor (1:ℤ)`.
    have hnat :
        (tateCohomologyFunctor (1 : ℤ)).map
              (fixedRepMap A' A i (U : Subgroup G))
            ≫ (TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants A (U : Subgroup G)) 1).hom
          = (TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants A' (U : Subgroup G)) 1).hom
            ≫ (finiteLayerSystemNatTrans A' A i 1).app (Opposite.op U) :=
      TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology _ 1
    -- The layer inclusion followed by `Θ¹(i)`, with the `tateProfinite_of_pos` `eqToHom` pair kept
    -- bundled (the `tateProfinite` dite is never unfolded).
    have hι : colimit.ι (finiteLayerSystem A' 1) (Opposite.op U)
          ≫ eqToHom (tateProfinite_of_pos A' 1 (by norm_num)).symm ≫ tateProfiniteMap A' A i 1
        = (finiteLayerSystemNatTrans A' A i 1).app (Opposite.op U)
          ≫ colimit.ι (finiteLayerSystem A 1) (Opposite.op U)
          ≫ eqToHom (tateProfinite_of_pos A 1 (by norm_num)).symm := by
      rw [tateProfiniteMap_of_pos A' A i 1 (by norm_num), eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      exact ι_colimMap_assoc _ _ _
    -- Coefficient naturality applied to the RHS head `(tate)map φ ≫ iso.hom ≫ …`.
    rw [layerInfl, layerInfl, Category.assoc, Category.assoc, hι, reassoc_of% hnat]
  have hc := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hmor) c
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using hc

omit [TotallyDisconnectedSpace G] in
/-- **The seam class dies under `Θ¹(i)`** (helper for the degree-`0` composite-zero
at `Θ¹(G,A')`).  Pushing the finite-layer seam class `seamLayerClass … U m` through
the coefficient-induced map `Θ¹(i)_U = (tateCohomologyFunctor 1).map (fixedRepMap A' A i U)`
yields `0` in `Ĥ¹(G/U, Aᵁ)`.

Reason: the pushed cocycle is `σ ↦ i(σ•m − m) = σ•m − m` (`seamPre_spec`), the
coboundary of `m ∈ A^U` in `H¹(G/U, A^U)`; hence its class vanishes.  Transport
through `tateCohomologyIsoGroupCohomology` reduces this to the group-cohomology
`H¹` coboundary characterization. -/
-- blueprint.tex cf:tate-les-lc (ii) (`Θ¹(i)` kills the seam class: `σ↦σ•m−m` is `d⁰(m)`)
theorem tateCohomologyFunctor_one_map_seamLayerClass_eq_zero (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m) :
    (tateCohomologyFunctor (1 : ℤ)).map
        (fixedRepMap A' A i (U : Subgroup G))
        (seamLayerClass i j hexact hmono U m hmU hfix) = 0 := by
  have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  rw [seamLayerClass]
  set φ := fixedRepMap A' A i (U : Subgroup G) with hφ
  set c := seamLayerCocycle i j hexact hmono U m hmU hfix with hc
  -- The pushed group-cohomology class vanishes: the cocycle `σ ↦ i(σ•m − m) =
  -- σ•m − m` is the coboundary `d₀₁(⟨m, hmU⟩)` of `m ∈ (A)ᵁ`.
  have hGmap :
      (groupCohomology.functor ℤ (G ⧸ (U : Subgroup G)) 1).map φ
          (groupCohomology.H1π (Rep.quotientToInvariants A' (U : Subgroup G)) c) = 0 := by
    change groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G))) φ 1
        (groupCohomology.H1π (Rep.quotientToInvariants A' (U : Subgroup G)) c) = 0
    rw [groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_eq_zero_iff]
    -- membership in `coboundaries₁ = range d₀₁`, witness `⟨m, hmU⟩ ∈ (A)ᵁ`.
    refine ⟨(⟨m, hmU⟩ : (Rep.quotientToInvariants A (U : Subgroup G)).V), ?_⟩
    funext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      apply Subtype.ext
      rw [groupCohomology.d₀₁_hom_apply, groupCohomology.coe_mapCocycles₁]
      -- underlying `A`-values: `A.ρ g m − m = i (seamPre g)`.
      change A.ρ g m - m
          = i.hom.toLinearMap (seamPre i j hexact m hfix g)
      rw [seamPre_spec]
  -- Coefficient naturality of the positive-range comparison `Ĥ¹ ≅ H¹`
  -- (inverse form, elementwise), the same square needed by sibling `…-3-1`.
  have hnat := NatTrans.naturality_apply
    (TateCohomology.isoGroupCohomology (R := ℤ) (G := G ⧸ (U : Subgroup G)) 1).inv φ
    (groupCohomology.H1π (Rep.quotientToInvariants A' (U : Subgroup G)) c)
  rw [hGmap, map_zero] at hnat
  exact hnat.symm

/-- **Composite-zero at `Θ¹(G,A')`** (deliverable 2; `\label{cf:tate-les-lc}`(ii),
degree-`0`).  The concrete connecting map `δ⁰` followed by the same-degree map
`Θ¹(G,A') →ⁱ Θ¹(G,A)` composes to zero.  (`(0:ℤ)+1` is defeq `1`, so
`tateLESMapι A' A i 1` is the correct codomain partner.)

Proof route (the degree-`0` analogue of `tateδLES_comp_tateLESMapι`): for any
`x ∈ Θ⁰(G,A'')`, `δ⁰(x) = infl_U(c)` for a finite layer `U` and the seam class
`c = seamLayerClass … U m` (`exists_tateδ0_eq_layerInfl`).  By naturality of the
inflation map under `Θ¹(i)` (`tateProfiniteMap_one_layerInfl`, child `…-3`),
`Θ¹(i)(infl_U c) = infl_U(Θ¹(i)_U c)`, and pushing the seam cocycle
`σ ↦ σ•m−m` forward through `i` yields the coboundary of `m ∈ A^U`, which is
cohomologically trivial in `Ĥ¹(G/U, A^U)`; hence the layer class vanishes. -/
-- blueprint.tex cf:tate-les-lc (ii) (composite-zero at the node Θ¹(G,A'), degree 0)
theorem tateδ0_comp_tateLESMapι
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j) :
    tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj
        ≫ tateLESMapι A' A i 1 = 0 := by
  -- Pointwise: reduce to `Θ¹(i)(δ⁰ x) = 0` for every `x ∈ Θ⁰(G,A'')`.
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply]
  -- Extract the finite-layer seam datum: a `G`-fixed representative `m'' ∈ (A'')^G`
  -- lifts to `m ∈ A^U`, and `δ⁰ x = infl_U(seamLayerClass … U m)`.
  obtain ⟨m'', hmx⟩ := tateZeroFromInvariants_surjective A'' hlcA'' x
  obtain ⟨U, m, hjm, hmU⟩ := seamLayerLift i j hij hAdisc hSE m''.val
  have hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m := fun g => by rw [hjm]; exact m''.2 g
  have hval : (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom x
      = layerInfl A' U (seamLayerClass i j hexact hmono U m hmU hfix) := by
    rw [← hmx,
      tateδ0_tateZeroFromInvariants i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj m'',
      seamGlobal_apply,
      seamGlobalVal_eq i j hij hexact hmono hAdisc hSE m'' U m hmU hfix hjm]
  -- Naturality of inflation under `Θ¹(i)`, then vanishing of the pushed seam class.
  rw [hval, show tateLESMapι A' A i 1 = tateProfiniteMap A' A i 1 from rfl,
    layerInfl_naturality i U (seamLayerClass i j hexact hmono U m hmU hfix),
    tateCohomologyFunctor_one_map_seamLayerClass_eq_zero i j hexact hmono U m hmU hfix,
    map_zero]

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer coboundary extraction for the vanishing seam class**
(residual descent core of `exists_isGInvariant_lift_of_seamGlobal_eq_zero`;
blueprint `\label{cf:tate-les-lc}`(ii), degree-`0`; child
`class-formations-6-5-5-4-2-1-4-1-2-4-1-1`).

If the inflated finite-layer seam class `layerInfl A' U (seamLayerClass … U m)`
vanishes in `Θ¹(G,A')`, then the seam cocycle `σ ↦ σ•m − m` (read inside `A'`
via `seamPre`) is a coboundary: there is `a' ∈ A'` with
`seamPre σ = σ•a' − a'` for every `σ ∈ G`.

Proof: vanishing in the inflation colimit `colimit (finiteLayerSystem A' 1) =
Θ¹(G,A')` means, by `Concrete.colimit_rep_eq_zero`, the bridged class dies after
some inflation transition to a finer open normal layer `V ≤ U`; the transported
class is `H1π` of the same seam cocycle read on `G/V`, and its vanishing in
`H¹(G/V,(A')ᵛ)` (Tate `≅` ordinary in degree `1`, via `tateCohomologyIso…`)
exhibits the cocycle as the coboundary `d⁰ a'` of some `a' ∈ (A')ᵛ ⊆ A'`;
`seamPre` factoring through the coset (`seamPre_coset`) and `a' ∈ (A')ᵛ` being
`V`-fixed make the coboundary identity `seamPre σ = σ•a' − a'` hold on all of
`G`, not merely on coset representatives.

This isolates exactly the colimit-vanishing + finite-layer-coboundary content;
the algebraic glue building the `G`-fixed lift `n = m − i(a')` is discharged in
`exists_isGInvariant_lift_of_seamGlobal_eq_zero`. -/
-- blueprint.tex cf:tate-les-lc (ii) (vanishing inflated seam class ⇒ finite-layer coboundary)
theorem exists_seamPre_eq_coboundary
    (i : A' ⟶ A) (j : A ⟶ A'')
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (U : OpenNormalSubgroup G) (m : A.V)
    (hmU : m ∈ invariants (A.ρ.comp (U : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m)
    (h0 : layerInfl A' U (seamLayerClass i j hexact hmono U m hmU hfix) = 0) :
    ∃ a' : A'.V, ∀ g : G, seamPre i j hexact m hfix g = A'.ρ g a' - a' := by
  classical
  have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  -- Unfold `layerInfl (seamLayerClass …)` (bridge `hom (inv …)` cancels) to the
  -- `eqToHom`-composed inflation-colimit inclusion of `H1π (seamLayerCocycle …)`.
  rw [seamLayerClass] at h0
  simp only [layerInfl, ModuleCat.comp_apply, CategoryTheory.Iso.inv_hom_id_apply] at h0
  -- The `H1π`-class of the seam cocycle dies at the colimit apex.
  have hcol := eq_zero_of_eqToHom_apply_eq_zero (tateProfinite_of_pos A' 1 (by norm_num)).symm _ h0
  -- Filteredness: some inflation transition `inflationMap (V ≤ U) 1` already kills it.
  obtain ⟨W, f, hf0⟩ := Concrete.colimit_rep_eq_zero (R := ℤ) (finiteLayerSystem A' 1)
    (Opposite.op U)
    (groupCohomology.H1π (Rep.quotientToInvariants A' (U : Subgroup G))
      (seamLayerCocycle i j hexact hmono U m hmU hfix)) hcol
  obtain ⟨V, rfl⟩ : ∃ V, Opposite.op V = W := ⟨W.unop, rfl⟩
  -- The layer inclusion `(V : Subgroup G) ≤ U` and `m ∈ A^V ⊇ A^U`.
  have hVU : (V : Subgroup G) ≤ (U : Subgroup G) := fun _ hx => (leOfHom f.unop) hx
  have hmV : m ∈ invariants (A.ρ.comp (V : Subgroup G).subtype) :=
    invariants_comp_subtype_mono (A := A) hVU hmU
  -- `(finiteLayerSystem A' 1).map f` is defeq `inflationMap hVU 1`; rewrite the
  -- inflated `H1π`-class to the `V`-layer seam cocycle (`inflationMap_H1π_seamLayerCocycle`).
  have hinfl : inflationMap (A := A') hVU 1
      (groupCohomology.H1π (Rep.quotientToInvariants A' (U : Subgroup G))
        (seamLayerCocycle i j hexact hmono U m hmU hfix)) = 0 := hf0
  have hV0 : groupCohomology.H1π (Rep.quotientToInvariants A' (V : Subgroup G))
      (seamLayerCocycle i j hexact hmono V m hmV hfix) = 0 := by
    rw [← inflationMap_H1π_seamLayerCocycle i j hexact hmono hVU m hmU hmV hfix]
    exact hinfl
  -- `H1π = 0` ⇒ the `V`-layer seam cocycle is a coboundary `d₀₁ y`, `y ∈ (A')ᵛ`.
  obtain ⟨y, hy⟩ := (groupCohomology.H1π_eq_zero_iff _).1 hV0
  refine ⟨(y : A'.V), fun g => ?_⟩
  -- Read the coboundary identity `d₀₁ y = seam cocycle` at the coset `mk g` on
  -- underlying `A'`-values: `A'.ρ g ↑y − ↑y = seamPre … g`.
  have h3 := congr_fun hy (QuotientGroup.mk g)
  rw [groupCohomology.d₀₁_hom_apply] at h3
  have h4 := congrArg (Subtype.val) h3
  rw [Submodule.coe_sub] at h4
  exact h4.symm

/-- **Descent core of exactness at `Θ⁰(G,A'')`** (the layer-descent step;
blueprint `\label{cf:tate-les-lc}`(ii), degree-`0`).  If a `G`-fixed
representative `m'' ∈ (A'')^G` has vanishing global seam value
`seamGlobal m'' = 0`, then `m''` lifts to a `G`-fixed element `n ∈ (A)^G` modulo
universal norms: there is `n ∈ (A.ρ).invariants` with
`j(n) − m'' ∈ N_G A'' = universalNorms A''`.

This is the honest mathematical content of exactness at the `A''`-node isolated
from the homological-algebra plumbing (`ShortComplex.Exact`, the compact
surjection `q₀`, and the descent identity `tateδ0_tateZeroFromInvariants`, all
discharged in the glue proof of `tateδ0_exact_at_A''`).  Its blueprint proof: the
vanishing of `seamGlobal m''` in `Θ¹(G,A')` means the finite-layer seam cocycle
`σ ↦ σ•m − m` (for a layer lift `(U,m)` of `m''`) becomes a coboundary from
`(A')ᵁ` at some deeper layer modulo norms (finite-layer exactness of the Tate LES
at the layer + descent), so `m − i(a')` is a `G`-fixed lift of `m''` up to
universal norms; take `n = m − i(a')`.  Deferred to
`class-formations-6-5-5-4-2-1-4-1-2-4-1`. -/
-- blueprint.tex cf:tate-les-lc (ii) (seam-vanishing ⇒ G-fixed lift mod norms, degree 0)
theorem exists_isGInvariant_lift_of_seamGlobal_eq_zero
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (m'' : (A''.ρ).invariants)
    (hsg : seamGlobal i j hij hexact hmono hAdisc hSE m'' = 0) :
    ∃ n : (A.ρ).invariants,
      (j.hom (n : A) - (m'' : A''.V)) ∈ universalNorms A'' := by
  -- `hf`, `hsurj`: part of `port-source`'s statement, unused by this proof.
  have _ := hf
  have _ := hsurj
  -- Layer-lift datum `(U, m)` of `m''`: `m ∈ A^U`, `j(m) = m''`.
  obtain ⟨U, m, hjm, hmU⟩ := seamLayerLift i j hij hAdisc hSE m''.val
  have hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m := fun g => by rw [hjm]; exact m''.2 g
  -- The vanishing hypothesis is exactly `layerInfl A' U (seamLayerClass …) = 0`.
  rw [seamGlobal_apply,
    seamGlobalVal_eq i j hij hexact hmono hAdisc hSE m'' U m hmU hfix hjm] at hsg
  -- Finite-layer coboundary: `seamPre σ = σ•a' − a'` for some `a' ∈ A'`.
  obtain ⟨a', ha'⟩ := exists_seamPre_eq_coboundary i j hexact hmono U m hmU hfix hsg
  -- `n := m − i(a')` is `G`-invariant, from `i(σ•a' − a') = σ•m − m`.
  have hinv : ∀ g : G, A.ρ g (m - i.hom.toLinearMap a') = m - i.hom.toLinearMap a' := by
    intro g
    have hs := seamPre_spec i j hexact m hfix g
    rw [ha' g, map_sub] at hs
    have hcomm : i.hom.toLinearMap (A'.ρ g a') = A.ρ g (i.hom.toLinearMap a') :=
      Rep.hom_comm_apply i g a'
    rw [hcomm] at hs
    -- hs : `A.ρ g (i a') − i a' = A.ρ g m − m`.
    have hgm : A.ρ g m
        = A.ρ g (i.hom.toLinearMap a') - i.hom.toLinearMap a' + m := by
      rw [hs]; abel
    rw [map_sub, hgm]; abel
  refine ⟨⟨m - i.hom.toLinearMap a', (A.ρ.mem_invariants _).2 hinv⟩, ?_⟩
  -- `j(n) − m'' = 0 ∈ N_G A''`; here in fact `j(n) = m''` exactly.
  have hji : j.hom (i.hom.toLinearMap a') = 0 := hexact.apply_apply_eq_zero a'
  have hz : j.hom (m - i.hom.toLinearMap a') - (m'' : A''.V) = 0 := by
    rw [map_sub, hjm, hji, sub_zero, sub_self]
  change j.hom (m - i.hom.toLinearMap a') - (m'' : A''.V) ∈ universalNorms A''
  rw [hz]
  exact Submodule.zero_mem _

/-- **Exactness at `Θ⁰(G,A'')`** (deliverable 3; `\label{cf:tate-les-lc}`(ii),
degree-`0`).  The short complex `Θ⁰(G,A) →ʲ Θ⁰(G,A'') →ᵟ Θ¹(G,A')` for the
concrete boundary is exact at `Θ⁰(G,A'')` (the ℤ / degree-`0` analogue of
`tateLES_exact_at_A''`). -/
-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θ⁰(G,A''), degree 0)
theorem tateδ0_exact_at_A''
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA' : IsLevelCompact A') (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i)
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j) :
    (ShortComplex.mk (tateLESMapj A A'' j 0)
        (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj)
        (tateLESMapj_comp_tateδ0 i j hij hexact hmono hAdisc hSE
          hlcA hlcA'' hf hsurj)).Exact := by
  -- `hi`: part of `port-source`'s statement, unused by this proof.
  have _ := hi
  -- Reduce `ShortComplex.Exact` to the elementwise `ker ⊆ range` statement.
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  -- `x` has a `G`-fixed representative `m'' ∈ (A'')^G` (compact surjectivity).
  obtain ⟨m'', rfl⟩ := tateZeroFromInvariants_surjective A'' hlcA'' x
  -- The kernel condition `δ⁰(q₀ m'') = 0` is the vanishing of the seam value.
  have hsg : seamGlobal i j hij hexact hmono hAdisc hSE m'' = 0 := by
    rw [← tateδ0_tateZeroFromInvariants i j hij hexact hmono hAdisc hSE
      hlcA hlcA'' hf hsurj m'']
    exact hx
  -- Descent: `m''` lifts to a `G`-fixed `n ∈ (A)^G` modulo universal norms.
  obtain ⟨n, hn⟩ := exists_isGInvariant_lift_of_seamGlobal_eq_zero i j hij hexact hmono
    hAdisc hSE hlcA hlcA'' hf hsurj m'' hsg
  -- `j n ∈ (A'')^G`: naturality of `j` plus invariance of `n`.
  have hinv : j.hom (n : A) ∈ (A''.ρ).invariants :=
    (A''.ρ.mem_invariants _).2 (fun g => by
      rw [← Rep.hom_comm_apply j g (n : A)]; exact congrArg j.hom (n.2 g))
  refine ⟨tateZeroFromInvariants A n, ?_⟩
  -- The preimage: `Θ⁰(j)(q_A n) = q_{A''}(j n) = q_{A''}(m'')` mod norms.
  change (tateLESMapj A A'' j 0).hom (tateZeroFromInvariants A n)
      = tateZeroFromInvariants A'' m''
  rw [tateProfiniteMap_zero_tateZeroFromInvariants j n hinv, ← sub_eq_zero, ← map_sub,
    tateZeroFromInvariants_apply]
  -- `q₀(⟨j n⟩ − m'') = 0` since `j n − m'' ∈ N_G A'' = ker q₀`.
  have hker : tateZeroFromInvariantsToInvLim A'' (⟨j.hom (n : A), hinv⟩ - m'') = 0 := by
    rw [← AddMonoidHom.mem_ker, tateZeroFromInvariantsToInvLim_ker]
    simpa only [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype,
      Submodule.mem_toAddSubgroup, Submodule.coe_sub] using hn
  rw [hker, map_zero]

private theorem eqToHom_symm_apply {M N : ModuleCat ℤ} (h : M = N) (a : M) :
    (eqToHom h.symm) ((eqToHom h) a) = a := by
  rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]

omit [TotallyDisconnectedSpace G] in
/-- **Joint surjectivity of `layerInfl` onto `Θ¹(G,B)`** (helper for exactness at
`Θ¹(G,A')`; blueprint `\label{cf:tate-les-lc}`(iii), the inflation colimit).
Every class `y ∈ Θ¹(G,B) = H¹(G,B)` is inflated from a single finite layer:
there are `U` open normal and `c ∈ Ĥ¹(G/U,Bᵁ)` with `layerInfl B U c = y`.
Proved directly from `Concrete.colimit_exists_rep`, so it applies to the
level-compact (non finitely generated) modules `A'`, `A`, `A''` — unlike
`aColimitLayerιHom_jointly_surjective`, which needs `Module.Finite ℤ B`. -/
-- blueprint.tex cf:tate-les-lc (iii) (every class of Θ¹ is inflated from a finite layer)
theorem exists_eq_layerInfl (B : Rep ℤ G) (y : ↥(tateProfinite B 1)) :
    ∃ (U : OpenNormalSubgroup G)
      (c : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants B (U : Subgroup G))),
      layerInfl B U c = y := by
  obtain ⟨jj, z, hz⟩ := Concrete.colimit_exists_rep (finiteLayerSystem B 1)
    ((eqToHom (tateProfinite_of_pos B 1 (by norm_num))) y)
  obtain ⟨U, rfl⟩ : ∃ U, Opposite.op U = jj := ⟨jj.unop, rfl⟩
  refine ⟨U, (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants B (U : Subgroup G)) 1).inv z, ?_⟩
  -- Cancel the bridge iso, then reduce to `colimit.ι z` and cancel the `eqToHom`s.
  have hbridge : layerInfl B U ((TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants B (U : Subgroup G)) 1).inv z)
      = (eqToHom (tateProfinite_of_pos B 1 (by norm_num)).symm)
          ((colimit.ι (finiteLayerSystem B 1) (Opposite.op U)) z) := by
    simp only [layerInfl, ModuleCat.comp_apply, CategoryTheory.Iso.inv_hom_id_apply]
  rw [hbridge, hz]
  exact eqToHom_symm_apply (tateProfinite_of_pos B 1 (by norm_num)) y

omit [TotallyDisconnectedSpace G] in
/-- **Refinement step for the residual core** (blueprint `\label{cf:tate-les-lc}`(ii),
degree-`0`; child `class-formations-6-5-5-4-2-1-4-1-2-5-1-1`).  The inflation
colimit `layerInfl A` is injective only *up to refinement*: if the
coefficient-pushed layer class `i_U(c) = Θ¹(i)_U c` inflates to `0` in `Θ¹(G,A)`,
then there is a finer open normal layer `V ≤ U` and a class
`cV ∈ Ĥ¹(G/V,(A')ᵛ)` — the inflation transition of `c` — with the **same**
inflation `layerInfl A' V cV = layerInfl A' U c`, but whose coefficient push
`i_V(cV) = 0` already **at the finite layer** `G/V` (no colimit).

This is the genuine content isolated from `exists_tateδ0_eq_of_coeff_layerInfl_eq_zero`:
vanishing of `layerInfl A U (i_U c)` means the bridged class dies in the filtered
colimit `colimit (finiteLayerSystem A 1) = Θ¹(G,A)`, so by
`Concrete.colimit_rep_eq_zero` some transition map `inflationMap (V ≤ U) 1` sends
it to `0`; naturality of the transition under `Θ¹(i)` (`fixedRepMap`) then moves
the vanishing onto the `A'`-side refinement `cV`, and `colimit.w` gives the
inflation-transition compatibility `layerInfl A' U = layerInfl A' V ∘ (refine)`. -/
-- blueprint.tex cf:tate-les-lc (ii) (inflation colimit injective up to refinement, degree 0)
-- Long proof (≈80 lines, PORT_STANDARD rule 7).  Necessary? Yes: colimit vanishing
-- (`Concrete.colimit_rep_eq_zero`), the naturality of the Tate↔ordinary bridge under the
-- coefficient map, and `colimit.w` are three separate arguments, each stated at the finite
-- layer.  Extraction: the `eqToHom` vanishing helper (shared with
-- `exists_seamPre_eq_coboundary`) is now `eq_zero_of_eqToHom_apply_eq_zero`; the bridge
-- naturality is the existing `tateCohomologyFunctor_map_comp_isoGroupCohomology`.  Strategy:
-- the blueprint's refinement argument, not circular.
theorem exists_refine_layerInfl_eq_of_coeff_layerInfl_eq_zero
    (i : A' ⟶ A) (U : OpenNormalSubgroup G)
    (c : (tateCohomologyFunctor (1 : ℤ)).obj
          (Rep.quotientToInvariants A' (U : Subgroup G)))
    (hc : layerInfl A U ((tateCohomologyFunctor (1 : ℤ)).map
            (fixedRepMap A' A i (U : Subgroup G)) c) = 0) :
    ∃ (V : OpenNormalSubgroup G)
      (cV : (tateCohomologyFunctor (1 : ℤ)).obj
            (Rep.quotientToInvariants A' (V : Subgroup G))),
      layerInfl A' V cV = layerInfl A' U c ∧
      (tateCohomologyFunctor (1 : ℤ)).map
          (fixedRepMap A' A i (V : Subgroup G)) cV = 0 := by
  classical
  have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
  have hpos : ¬ (1 : ℤ) ≤ 0 := by norm_num
  -- Generic unfolding of `layerInfl` to the `eqToHom`-composed colimit inclusion.
  have hunfold : ∀ (B : Rep ℤ G) (W : OpenNormalSubgroup G)
      (x : (tateCohomologyFunctor (1 : ℤ)).obj (Rep.quotientToInvariants B (W : Subgroup G))),
      layerInfl B W x
        = (eqToHom (tateProfinite_of_pos B 1 hpos).symm)
            (colimit.ι (finiteLayerSystem B 1) (Opposite.op W)
              ((TateCohomology.tateCohomologyIsoGroupCohomology
                  (Rep.quotientToInvariants B (W : Subgroup G)) 1).hom x)) := by
    intro B W x
    rw [layerInfl, ModuleCat.comp_apply, ModuleCat.comp_apply]
  -- The `A'`-side bridge of `c`.
  set zA' : (finiteLayerSystem A' 1).obj (Opposite.op U) :=
    (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants A' (U : Subgroup G)) 1).hom c with hzA'
  -- Coefficient naturality of the bridge: `(iso A U).hom (i_U c)` is the finite-layer
  -- natural-transformation image of `zA'`.
  have hyeq : (TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants A (U : Subgroup G)) 1).hom
        ((tateCohomologyFunctor (1 : ℤ)).map
          (fixedRepMap A' A i (U : Subgroup G)) c)
      = (finiteLayerSystemNatTrans A' A i 1).app (Opposite.op U) zA' := by
    have hnatU := TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology
      (fixedRepMap A' A i (U : Subgroup G)) 1
    have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hnatU) c
    simp only [ModuleCat.hom_comp] at h2
    rw [finiteLayerSystemNatTrans_app]
    simp only [Opposite.unop_op]
    rw [hzA']
    exact h2
  -- Vanishing of `layerInfl A U (i_U c)` means the class dies at the `A`-side colimit apex.
  have hy0 : colimit.ι (finiteLayerSystem A 1) (Opposite.op U)
      ((finiteLayerSystemNatTrans A' A i 1).app (Opposite.op U) zA') = 0 := by
    refine eq_zero_of_eqToHom_apply_eq_zero (tateProfinite_of_pos A 1 hpos).symm _ ?_
    rw [← hyeq, ← hunfold A U _]
    exact hc
  -- Filteredness: some inflation transition `inflationMap (V ≤ U) 1` already kills it.
  obtain ⟨W, f, hf0⟩ := Concrete.colimit_rep_eq_zero (R := ℤ) (finiteLayerSystem A 1)
    (Opposite.op U) ((finiteLayerSystemNatTrans A' A i 1).app (Opposite.op U) zA') hy0
  obtain ⟨V, rfl⟩ : ∃ V, Opposite.op V = W := ⟨W.unop, rfl⟩
  -- The refined class `cV` is the `A'`-side inflation transition of `c`.
  refine ⟨V, (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants A' (V : Subgroup G)) 1).inv ((finiteLayerSystem A' 1).map f zA'),
    ?_, ?_⟩
  · -- Same inflation: `colimit.w` (`ι_V ∘ map f = ι_U`) after cancelling the bridge.
    rw [hunfold A' V, hunfold A' U, CategoryTheory.Iso.inv_hom_id_apply, ← hzA']
    congr 1
    rw [← ModuleCat.comp_apply, colimit.w]
  · -- Coefficient push vanishes already at the finite layer `G/V`.
    -- Abstract the transition image as a `groupCohomology`-typed element `w`, so that
    -- the subsequent rewrites never touch the `finiteLayerSystem.obj`/`Opposite.unop`
    -- coercions (which are not reducible at the `instances` transparency of `rw`).
    set w : groupCohomology (Rep.quotientToInvariants A' (V : Subgroup G)) 1 :=
      (finiteLayerSystem A' 1).map f zA' with hw
    have hnatV := TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology
      (fixedRepMap A' A i (V : Subgroup G)) 1
    have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hnatV)
      ((TateCohomology.tateCohomologyIsoGroupCohomology
          (Rep.quotientToInvariants A' (V : Subgroup G)) 1).inv w)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
    -- The `functor`-side of `h2` vanishes: cancel `hom ∘ inv`, identify with the
    -- natural transformation `NT.app (op V)`, and apply its naturality against `hf0`.
    have hrhs0 : (groupCohomology.functor ℤ (G ⧸ (V : Subgroup G)) 1).map
          (fixedRepMap A' A i (V : Subgroup G))
          ((TateCohomology.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants A' (V : Subgroup G)) 1).hom
            ((TateCohomology.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants A' (V : Subgroup G)) 1).inv
              w)) = 0 := by
      rw [CategoryTheory.Iso.inv_hom_id_apply]
      change (finiteLayerSystemNatTrans A' A i 1).app (Opposite.op V) w = 0
      rw [hw, NatTrans.naturality_apply]
      exact hf0
    have key := h2.trans hrhs0
    have hfin := congrArg (TateCohomology.tateCohomologyIsoGroupCohomology
      (Rep.quotientToInvariants A (V : Subgroup G)) 1).inv key
    rw [CategoryTheory.Iso.hom_inv_id_apply] at hfin
    exact hfin.trans (map_zero _)

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer seam realisation of the connecting map** (residual core of
`exists_tateδ0_eq_layerInfl_of_layer_coeff_eq_zero`; blueprint
`\label{cf:tate-les-lc}`(ii), degree-`0`; child
`class-formations-6-5-5-4-2-1-4-1-2-5-1-2`).

Given a layer class `cV ∈ Ĥ¹(G/V,(A')ᵛ)` whose coefficient push `i_V(cV)` vanishes
already **at the finite layer** `G/V` (in `Ĥ¹(G/V,Aᵛ)`), finite-layer Tate LES
exactness at degree `1` for the fixed-point SES at `G/V`
(`groupCohomology.mapShortComplex₁_exact` via `tateConnectingLayerShortComplex_exact`,
for `layerShortExact`) produces a class `c'' ∈ Ĥ⁰(G/V,(A'')ᵛ) = (A'')^G` with the
finite Tate connecting map `δ_V(c'') = cV`.  The concrete seam realises `δ_V` at
the layer, so this is packaged as: there is a lift datum `(V, m)` — `m ∈ A^V` with
`j(m)` **`G`-fixed** — whose finite-layer seam class equals `cV`.

This is the genuine content isolated from
`exists_tateδ0_eq_layerInfl_of_layer_coeff_eq_zero`: the global boundary wiring
(`tateZeroFromInvariants`, `tateδ0_tateZeroFromInvariants`, `seamGlobalVal_eq`) is
discharged by that theorem's now machine-checked glue; the residual obligation is
exactly the finite-layer exactness lift plus the seam↔`δ_V` identification. -/
-- blueprint.tex cf:tate-les-lc (ii) (finite-layer seam = δ_V realises the killed layer class)
-- Long proof (≈70 lines, PORT_STANDARD rule 7).  Necessary? Yes: it transports the
-- vanishing through the Tate↔ordinary bridge, reads off a coboundary, and checks the
-- `G`-fixedness of `j(y)` and the cocycle identity on underlying values.  No general lemma:
-- each block is specific to the seam cocycle (the reusable parts are `seamPre_spec` and the
-- bridge naturality lemma).  Strategy: a direct route that avoids the layer short exact
-- sequence entirely (see the comment in the proof); not circular.
theorem exists_layer_lift_seamLayerClass_eq_of_layer_coeff_eq_zero
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (V : OpenNormalSubgroup G)
    (cV : (tateCohomologyFunctor (1 : ℤ)).obj
          (Rep.quotientToInvariants A' (V : Subgroup G)))
    (hcV : (tateCohomologyFunctor (1 : ℤ)).map
            (fixedRepMap A' A i (V : Subgroup G)) cV = 0) :
    ∃ (m : A.V) (hmV : m ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
      (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m),
      seamLayerClass i j hexact hmono V m hmV hfix = cV := by
  -- `hAdisc`, `hSE`: part of `port-source`'s statement, unused by this proof.
  have _ := hAdisc
  have _ := hSE
  classical
  -- Work in ordinary group cohomology `H¹(G/V, (A')ᵛ)` via the Tate comparison iso.
  -- Push the vanishing `i_V(cV)=0` across the naturality bridge, then read off a
  -- lift `m` from the fact that the pushed cocycle is a coboundary; the `G`-fixed
  -- image `j(m)` and the seam-class equality both follow from that single identity.
  -- (This direct route realises `δ_V` at the layer without needing the layer SES to
  -- be short exact, so no trivializing-subgroup hypothesis on `V` is required.)
  -- Represent `iso.hom cV` by a 1-cocycle `x` (`H1π` is epi, hence surjective).
  have hsurj :
      Function.Surjective (groupCohomology.H1π (Rep.quotientToInvariants A' (V : Subgroup G))) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨x, hx⟩ := hsurj
    ((TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants A' (V : Subgroup G)) 1).hom cV)
  -- Translate the coefficient-push vanishing to group cohomology through the Tate
  -- comparison naturality square, working at the underlying `LinearMap` level
  -- (`ModuleCat.hom_comp`) to sidestep the `(tateFunctor 1).obj = tateCohomology`
  -- non-syntactic middle object in the composition.
  have hcVh : (ModuleCat.Hom.hom ((tateCohomologyFunctor ((1 : ℕ) : ℤ)).map
      (fixedRepMap A' A i (V : Subgroup G)))) cV = 0 := hcV
  have hnat := TateCohomology.tateCohomologyFunctor_map_comp_isoGroupCohomology
    (fixedRepMap A' A i (V : Subgroup G)) 1
  rw [groupCohomology.functor_map] at hnat
  have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hnat) cV
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  rw [hcVh, map_zero] at h2
  have hpush : groupCohomology.map (MonoidHom.id (G ⧸ (V : Subgroup G)))
      (fixedRepMap A' A i (V : Subgroup G)) 1
      ((TateCohomology.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants A' (V : Subgroup G)) 1).hom cV) = 0 := h2.symm
  -- The pushed cocycle `φ ∘ x` is a coboundary `d₀₁ y`;
  -- `y ∈ (Rep.quotientToInvariants A V).V = A^V`.
  rw [← hx, groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_eq_zero_iff] at hpush
  obtain ⟨y, hy⟩ := hpush
  -- Underlying `A`-values of the coboundary identity: `i(x[g]) = g • y.1 − y.1`.
  have hspec : ∀ g₀ : G,
      i.hom.toLinearMap ((x (QuotientGroup.mk g₀)).1)
        = A.ρ g₀ (y.1 : A.V) - y.1 := by
    intro g₀
    have hq := funext_iff.1 hy.symm (QuotientGroup.mk g₀)
    rw [groupCohomology.coe_mapCocycles₁] at hq
    exact congrArg Subtype.val hq
  -- `j(y.1)` is `G`-fixed: `g • y.1 − y.1 ∈ im i = ker j`.
  have hfix : ∀ g₀ : G, A''.ρ g₀ (j.hom (y.1 : A.V)) = j.hom (y.1 : A.V) := by
    intro g₀
    have hj0 : j.hom.toLinearMap (A.ρ g₀ (y.1 : A.V) - y.1) = 0 := by
      rw [← hspec g₀]; exact hexact.apply_apply_eq_zero _
    have hcomm : j.hom.toLinearMap (A.ρ g₀ (y.1 : A.V))
        = A''.ρ g₀ (j.hom (y.1 : A.V)) := Rep.hom_comm_apply j g₀ (y.1 : A.V)
    rw [map_sub, hcomm, sub_eq_zero] at hj0
    exact hj0
  -- Produce the lift datum `(y.1, y.2, hfix)`; the seam cocycle equals `x`.
  refine ⟨y.1, y.2, hfix, ?_⟩
  have hcoceq : seamLayerCocycle i j hexact hmono V y.1 y.2 hfix = x := by
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | H g₀ =>
      apply Subtype.ext
      apply hmono
      change i.hom.toLinearMap (seamPre i j hexact y.1 hfix g₀)
        = i.hom.toLinearMap ((x (QuotientGroup.mk g₀)).1)
      rw [seamPre_spec]
      exact (hspec g₀).symm
  rw [seamLayerClass, hcoceq, hx,
    CategoryTheory.Iso.hom_inv_id_apply]

/-- **Finite-layer exactness lift for the residual core** (blueprint
`\label{cf:tate-les-lc}`(ii), degree-`0`; child
`class-formations-6-5-5-4-2-1-4-1-2-5-1-2`).  This is the residual core
*strengthened* so that the kernel condition holds **at the finite layer** `G/V`
(`i_V(cV) = 0` in `Ĥ¹(G/V,Aᵛ)`), rather than only after inflating to `Θ¹(G,A)`.

With the vanishing already at the finite layer, finite-layer Tate LES exactness
at degree `1` for the fixed-point SES at `G/V`
(`groupCohomology.mapShortComplex₁_exact` via `tateConnectingLayerShortComplex_exact`,
for `layerShortExact`) yields a class `c'' ∈ Ĥ⁰(G/V,(A'')ᵛ)` with the finite Tate
connecting map `δ_V(c'') = cV`.  The `G`-fixed representative of `c''` builds
`x ∈ Θ⁰(G,A'')` (via `tateZeroFromInvariants`), and the concrete seam `δ⁰`
realises `δ_V` at the layer (`seamGlobalVal_eq` / `exists_tateδ0_eq_layerInfl`), so
`δ⁰(x) = layerInfl A' V cV`. -/
-- blueprint.tex cf:tate-les-lc (ii) (layer class killed by i_V at the finite layer comes from δ⁰)
theorem exists_tateδ0_eq_layerInfl_of_layer_coeff_eq_zero
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA' : IsLevelCompact A') (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i)
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (V : OpenNormalSubgroup G)
    (cV : (tateCohomologyFunctor (1 : ℤ)).obj
          (Rep.quotientToInvariants A' (V : Subgroup G)))
    (hcV : (tateCohomologyFunctor (1 : ℤ)).map
            (fixedRepMap A' A i (V : Subgroup G)) cV = 0) :
    ∃ x : ↥(tateProfinite A'' 0),
      (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom x
        = layerInfl A' V cV := by
  -- `hi`: part of `port-source`'s statement, unused by this proof.
  have _ := hi
  -- Finite-layer exactness + seam↔δ_V identification: a lift datum `(V, m)` whose
  -- finite-layer seam class is `cV` (deferred to the child).
  obtain ⟨m, hmV, hfix, hseam⟩ :=
    exists_layer_lift_seamLayerClass_eq_of_layer_coeff_eq_zero
      i j hij hexact hmono hAdisc hSE V cV hcV
  -- The `G`-fixed representative `m'' := j(m) ∈ (A'')^G` builds `x ∈ Θ⁰(G,A'')`.
  refine ⟨tateZeroFromInvariants A'' ⟨j.hom m, fun g => hfix g⟩, ?_⟩
  -- `δ⁰(x) = seamGlobal m'' = infl_V (seamLayerClass … V m …) = infl_V cV`.
  rw [tateδ0_tateZeroFromInvariants i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj
      ⟨j.hom m, fun g => hfix g⟩,
    seamGlobal_apply,
    seamGlobalVal_eq i j hij hexact hmono hAdisc hSE ⟨j.hom m, fun g => hfix g⟩
      V m hmV hfix rfl,
    hseam]

/-- **Residual core of exactness at `Θ¹(G,A')`** (the layer-lift step; blueprint
`\label{cf:tate-les-lc}`(ii), degree-`0`).  A finite-layer class
`c ∈ Ĥ¹(G/U,(A')ᵁ)` whose coefficient-pushed inflation `Θ¹(i)(infl_U c) =
infl_U(i_U c)` vanishes in `Θ¹(G,A)` is the boundary `δ⁰(x)` of some
`x ∈ Θ⁰(G,A'')`.  Isolated by `tateδ0_exact_at_A'` after the
ShortComplex→elementwise reduction, joint surjectivity of `layerInfl`
(`exists_eq_layerInfl`) and the naturality translation of the kernel condition
(`layerInfl_naturality`). -/
-- blueprint.tex cf:tate-les-lc (ii) (layer class killed by Θ¹(i) comes from δ⁰, degree 0)
theorem exists_tateδ0_eq_of_coeff_layerInfl_eq_zero
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA' : IsLevelCompact A') (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i)
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j)
    (U : OpenNormalSubgroup G)
    (c : (tateCohomologyFunctor (1 : ℤ)).obj
          (Rep.quotientToInvariants A' (U : Subgroup G)))
    (hc : layerInfl A U ((tateCohomologyFunctor (1 : ℤ)).map
            (fixedRepMap A' A i (U : Subgroup G)) c) = 0) :
    ∃ x : ↥(tateProfinite A'' 0),
      (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj).hom x
        = layerInfl A' U c := by
  -- Refine to a finite layer `V ≤ U` where the coefficient push already vanishes
  -- (colimit injectivity up to refinement), keeping the same inflation.
  obtain ⟨V, cV, hcompat, hcoeff⟩ :=
    exists_refine_layerInfl_eq_of_coeff_layerInfl_eq_zero i U c hc
  -- Finite-layer degree-`1` exactness at `G/V` produces the boundary preimage.
  obtain ⟨x, hx⟩ := exists_tateδ0_eq_layerInfl_of_layer_coeff_eq_zero
    i j hij hexact hmono hAdisc hSE hlcA' hlcA hlcA'' hi hf hsurj V cV hcoeff
  exact ⟨x, by rw [hx, hcompat]⟩

/-- **Exactness at `Θ¹(G,A')`** (deliverable 4; `\label{cf:tate-les-lc}`(ii),
degree-`0`).  The short complex `Θ⁰(G,A'') →ᵟ Θ¹(G,A') →ⁱ Θ¹(G,A)` for the
concrete boundary is exact at `Θ¹(G,A')` (the degree-`0` analogue of
`tateLES_exact_at_A'`). -/
-- blueprint.tex cf:tate-les-lc (ii) (exactness at Θ¹(G,A'), degree 0)
theorem tateδ0_exact_at_A'
    (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hAdisc : IsDiscrete A) (hSE : (ShortComplex.mk i j hij).ShortExact)
    (hlcA' : IsLevelCompact A') (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hi : IsContinuousFixedMap hlcA' hlcA i)
    (hf : IsContinuousFixedMap hlcA hlcA'' j)
    (hsurj : LevelCompactSurjHyp A A'' j) :
    (ShortComplex.mk (tateδ0 i j hij hexact hmono hAdisc hSE hlcA hlcA'' hf hsurj)
        (tateLESMapι A' A i 1)
        (tateδ0_comp_tateLESMapι i j hij hexact hmono hAdisc hSE
          hlcA hlcA'' hf hsurj)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  obtain ⟨U, c, rfl⟩ := exists_eq_layerInfl A' y
  refine exists_tateδ0_eq_of_coeff_layerInfl_eq_zero i j hij hexact hmono hAdisc hSE
    hlcA' hlcA hlcA'' hi hf hsurj U c ?_
  rw [← layerInfl_naturality i U c]
  exact hy

-- NOTE: `tateLES_twoSided_unbounded_deltaZero` (the `δ⁰`-strengthened unbounded
-- two-sided level-compact Tate LES, blueprint `\label{cf:tate-les-lc}`(ii),
-- deliverable of `class-formations-6-5-5-4-2-1-4`) was MOVED downstream to
-- `CFT/ClassFormations/TateDeltaZeroConcreteUnbounded.lean` and there PROVED
-- (`class-formations-6-5-5-4-2-1-4-1`).  It cannot live in THIS file: its proof
-- consumes the general assembly `tateLES_twoSided_unbounded`
-- (`TateLESStatementTwoSided`), and importing that module here would create a
-- build cycle (`TateLESStatementTwoSided → …Unbounded → …ConnectingUnbounded →
-- TateDeltaZeroConcreteGen → TateDeltaZeroConcrete`).  This file still supplies
-- the concrete degree-`0` data (`tateδ0`, `tateδ0_exact_at_A''/A'`,
-- `tateLESMapj_comp_tateδ0`, `tateδ0_comp_tateLESMapι`) that the moved theorem
-- glues onto that assembly.

end DeltaZero

section LayerProjection

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The degree-`0` layer projection** `π_U : Θ⁰(G,A'') → Ĥ⁰(G/U, (A'')ᵁ)`
(deliverable 1 of `class-formations-6-5-5-4-2-1-3-1-1`; blueprint.tex ~7615–7642,
`\label{cf:tate-les-lc}`(iii), the inverse-limit component / deflation leg).

Degree `0` of the profinite Tate object is the cofiltered limit of the deflation
inverse system `tateProfiniteDiagram A'' 0` over the layers `U`
(`tateProfinite_of_nonpos`), so its component at layer `U` is the limit-cone leg
`tateProfiniteπ A'' 0 le_rfl U`, which lands directly in the finite-layer group
`Ĥ⁰(G/U, (A'')ᵁ) = (tateCohomologyFunctor 0).obj (Rep.quotientToInvariants A'' U)`.  `π_U` is the
underlying additive homomorphism of that `ℤ`-linear cone leg; additivity is the
limit structure and needs no extra work.  It is used in the ψ route of
`class-formations-6-5-5-4-2-1-3-1` to carry the profinite `p`-Sylow of `x` into
the layer `p`-Sylow (`map_mem_abelianProfinitePSylow`), for which an additive
`→+` suffices (no continuity is required of `π_U`). -/
-- blueprint.tex cf:tate-les-lc (iii) (layer projection `Θ⁰(G,A'') → Ĥ⁰(G/U,(A'')ᵁ)`, ~7615–7642)
noncomputable def layerProjZero (A'' : Rep k G) (U : OpenNormalSubgroup G) :
    ↥(tateProfinite A'' 0) →+
      ↥((tateCohomologyFunctor (0 : ℤ)).obj
          (Rep.quotientToInvariants A'' (U : Subgroup G))) :=
  (tateProfiniteπ A'' 0 le_rfl U).hom.toAddMonoidHom

omit [TotallyDisconnectedSpace G] in
/-- `layerProjZero` is by definition the underlying additive map of the profinite
Tate limit projection `tateProfiniteπ A'' 0 le_rfl U` (the U-component of the
degree-`0` inverse limit). -/
theorem layerProjZero_apply (A'' : Rep k G) (U : OpenNormalSubgroup G)
    (x : ↥(tateProfinite A'' 0)) :
    layerProjZero A'' U x = (tateProfiniteπ A'' 0 le_rfl U).hom x :=
  rfl

-- Pin the `Rep`-carried `Module ℤ` (`.hV2`) so `(A''.ρ).invariants` resolves to the
-- carrier baked into `tateZeroFromInvariants`/`normFiltration` (the `tateInvariants`
-- carrier), matching the boosted `DeltaZero` section above; without this,
-- `(A''.ρ).invariants` synthesizes `AddCommGroup.toIntModule` and clashes.

/-- `m''`, a `G`-fixed element of `A''`, packaged as a `(G ⧸ U)`-invariant element
of the layer coefficients `(A'')ᵁ`.  This is the additive shadow of the
invariants-of-invariants identification `(A''^U)^{G/U} = (A'')^G`
(`invariantsOfInvariantsAddEquiv`), avoiding the `Module ℤ` diamond.  It is used to
name the finite-layer `H⁰`-class of `m''` at the layer `U`. -/
-- blueprint.tex profinite-cohom:topology (ii) ((A''^U)^{G/U} = (A'')^G, layer view of m'')
-- NB: the return type is left to be inferred as the exact codomain of
-- `invariantsOfInvariantsAddEquiv` (the `Rep`-carried `.hV2` `Module ℤ`).  Writing
-- the annotation `(Rep.quotientToInvariants A'' U).ρ.invariants` freshly synthesizes
-- `AddCommGroup.toIntModule` on the `Rep.quotientToInvariants` layer (the boost does not fire
-- through `Rep.quotientToInvariants`), which is not defeq to the equiv's stored instance.
@[implicit_reducible]
noncomputable def layerInvariant (A'' : Rep k G) (U : OpenNormalSubgroup G)
    (m'' : (A''.ρ).invariants) :=
  (ContinuousCohomology.invariantsOfInvariantsAddEquiv A'' (U : Subgroup G)).symm m''

-- The ℤ-specific layer computation `layerProjZero_tateZeroFromInvariants` uses the
-- ℤ-only compact-invariants surjection `tateZeroFromInvariants` and the ℤ-only
-- inverse-limit iso `tateProfiniteLayerZeroIso`, both stated for `G : Type` (Type 0);
-- so it lives in a `Type 0` subsection.  The general-`k` sibling
-- `layerProjZero_tateZeroFromInvariantsGen` (built from the general-`k` additive
-- iso `tateProfiniteLayerZeroIsoAddGen`) lives in `TateDeltaZeroConcreteGen.lean`.
section LayerProjectionInt

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **Layer projection of a compact-invariants class is its `H⁰`/invariants layer
class.**  For a `G`-fixed representative `m''`, the degree-`0` layer projection
`layerProjZero A'' U` of the compact-invariants coset class
`tateZeroFromInvariants A'' m''` equals the finite-layer `Ĥ⁰`-class of `m''` viewed
at the layer `U`, i.e. the image under the tying surjection `H⁰ ↠ Ĥ⁰`
(`tateH0ToTateZero`) of the `H⁰`-class `(H0Iso).inv (layerInvariant m'')`.

Route: `layerProjZero_apply` unfolds `π_U` to the profinite limit leg; the layer-`U`
component is computed exactly as the `hzA` step of
`tateProfiniteMap_zero_tateZeroFromInvariants`, reducing `π_U(q m'')` to
`(tateProfiniteLayerZeroIso A'' U).inv ((tateProfiniteZeroLayerProj A'' U) m'')`.
`tateProfiniteLayerZeroIso_inv_proj_apply` rewrites this to
`(tateZeroπ (Rep.quotientToInvariants A'' U)) (layerInvariant m'')`, and
`H0Iso_inv_comp_tateH0ToTateZero` identifies `tateZeroπ = (H0Iso).inv ≫ tateH0ToTateZero`,
matching the RHS. -/
-- blueprint.tex cf:tate-les-lc (iii) (π_U of a compact-invariants class = its layer H0 class)
theorem layerProjZero_tateZeroFromInvariants (A'' : Rep ℤ G)
    (U : OpenNormalSubgroup G) (m'' : (A''.ρ).invariants) :
    layerProjZero A'' U (tateZeroFromInvariants A'' m'')
      = (TateCohomology.tateH0ToTateZero (Rep.quotientToInvariants A'' (U : Subgroup G))).hom
          ((groupCohomology.H0Iso (Rep.quotientToInvariants A'' (U : Subgroup G))).inv.hom
            (layerInvariant A'' U m'')) := by
  -- Layer-`U` component of `q m''` in the inverse-limit model (as in `hzA`).
  have hEA : tateProfinite_zero_addEquiv_invLim A'' (tateZeroFromInvariants A'' m'')
      = tateZeroFromInvariantsToInvLim A'' m'' := by
    rw [tateZeroFromInvariants_apply, AddEquiv.apply_symm_apply]
  have hzA : (tateProfiniteLayerZeroIso A'' U).hom
        ((tateProfiniteπ A'' 0 (le_refl 0) U) (tateZeroFromInvariants A'' m''))
      = (tateProfiniteZeroLayerProj A'' U).hom m'' := by
    rw [tateProfiniteπ_layerZeroIso_hom_apply A'' U _, invLimEval_apply, hEA,
      tateZeroFromInvariantsToInvLim_coe]
    rfl
  have hzAinv : (tateProfiniteπ A'' 0 (le_refl 0) U) (tateZeroFromInvariants A'' m'')
      = (tateProfiniteLayerZeroIso A'' U).inv.hom
          ((tateProfiniteZeroLayerProj A'' U).hom m'') := by
    rw [← hzA]
    exact ((tateProfiniteLayerZeroIso A'' U).hom_inv_id_apply _).symm
  -- Assemble: unfold `π_U`, apply the layer identification, then the presentation bridge.
  rw [layerProjZero_apply, hzAinv, tateProfiniteLayerZeroIso_inv_proj_apply A'' U m'']
  -- RHS: `(H0Iso).inv ≫ tateH0ToTateZero = tateZeroπ`.
  have hbridge := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (ContinuousCohomology.H0Iso_inv_comp_tateH0ToTateZero
      (Rep.quotientToInvariants A'' (U : Subgroup G)))) (layerInvariant A'' U m'')
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hbridge
  rw [hbridge]
  -- `layerInvariant A'' U m''` is definitionally `(invariantsOfInvariantsAddEquiv A'' U).symm m''`.
  rfl

end LayerProjectionInt

end LayerProjection

section LayerTateConnecting

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {A' A A'' : Rep ℤ G}

-- Same `Rep`-carried `Module ℤ` boost as the `LayerProjection` section: it makes
-- `(A''.ρ).invariants` resolve to the `tateInvariants` carrier baked into
-- `tateZeroFromInvariants` so `tateZeroFromInvariants A'' m''` typechecks.

/-- **The finite-layer Tate connecting map as an additive homomorphism**
(deliverable 1 of `class-formations-6-5-5-4-2-1-3-1-3-1-4`).

For the fixed-point short exact sequence `layerShortExact …` on the finite
quotient `G/V` (`V ≤ U₀`, with `U₀` fixing all three modules of the SES), this
packages the genuine finite-layer Tate connecting map
`tateδ (layerShortExact …) 0 : Ĥ⁰(G/V,(A'')ᵛ) → Ĥ¹(G/V,(A')ᵛ)` as its underlying
additive homomorphism (additivity is free from the `ℤ`-linear structure of the
underlying `ModuleCat` morphism).

NB (SESSION-6 correction, see the task notes / child
`class-formations-6-5-5-4-2-1-3-1-3-1-3`): the degree-`0` map here is the honest
Tate connecting map `tateδ … 0`, **not** `group-δ ∘ (bogus Ĥ⁰≅H⁰)`.  There is no
iso `Ĥ⁰ ≅ H⁰` (`Ĥ⁰ = (A^V)^{G/V}/N`, `H⁰ = (A^V)^{G/V}`); the tying map `H⁰ ↠ Ĥ⁰`
is the canonical surjection `tateH0ToTateZero`.  The seam-class identity
(`seamLayerClass_eq_layerTateConnecting`) recovers the ordinary group-δ form via
the degree-`0` seam factoring
`tateH0ToTateZero ≫ tateδ 0 = group-δ ≫ (Ĥ¹≅H¹).inv`
(`TateCohomology.tateH0ToTateZero_comp_tateδ`). -/
-- blueprint.tex cf:tate-les-lc (ii)/(iii) (finite-layer Tate δ_V : Ĥ⁰(G/V,(A'')ᵛ) → Ĥ¹(G/V,(A')ᵛ))
@[implicit_reducible]
noncomputable def layerTateConnecting (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy (ShortComplex.mk i j hij).X₁ (U₀ : Subgroup G))
    (h₂ : IsFixedBy (ShortComplex.mk i j hij).X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy (ShortComplex.mk i j hij).X₃ (U₀ : Subgroup G))
    (V : OpenNormalSubgroup G) (hV : (V : Subgroup G) ≤ (U₀ : Subgroup G)) :
    ((tateCohomologyFunctor (0 : ℤ)).obj
        (Rep.quotientToInvariants A'' (V : Subgroup G))) →+
      ((tateCohomologyFunctor (1 : ℤ)).obj
        (Rep.quotientToInvariants A' (V : Subgroup G))) :=
  have _ := hexact
  have _ := hmono
  -- `hexact`/`hmono` are kept in the signature so the map's data matches the
  -- consuming `seamLayerClass_eq_layerConnecting` (and the `seamLayerClass` call);
  -- the connecting map itself only needs the layer short-exactness.
  (TateCohomology.δ
      (layerShortExact (ShortComplex.mk i j hij) hSE U₀ h₁ h₂ h₃ V hV) 0).hom.toAddMonoidHom

omit [TotallyDisconnectedSpace G] in
/-- **The finite-layer seam class is the layer Tate connecting map applied to the
layer projection** (deliverable 2 of `class-formations-6-5-5-4-2-1-3-1-3-1-4`).

For a lift datum `(V, m)` of a `G`-fixed representative `m''` of `x`
(`m ∈ A^V`, `j m = m''.val`, `j m` `G`-fixed via `hfix`), the per-layer seam class
`seamLayerClass … V m …` equals the layer Tate connecting map `layerTateConnecting`
applied to the degree-`0` layer projection `layerProjZero A'' V` of the
compact-invariants class `tateZeroFromInvariants A'' m''`.

Proof: `seamLayerClass_eq_layerConnecting` gives the seam class as
`(Ĥ¹≅H¹).inv (group-δ (H0Iso.inv (seamConnectingInvariant)))`; the α lemma
`layerProjZero_tateZeroFromInvariants` rewrites the layer projection to
`tateH0ToTateZero (H0Iso.inv (layerInvariant m''))`; `layerInvariant m''` and
`seamConnectingInvariant` are the same `(G⧸V)`-invariant `j m` (`hinv`); and the
degree-`0` seam factoring `tateH0ToTateZero_comp_tateδ` identifies the composite
`tateδ 0 ∘ tateH0ToTateZero` with `(Ĥ¹≅H¹).inv ∘ group-δ`. -/
-- blueprint.tex cf:tate-les-lc (ii)/(iii) (seam class = δ_V of the layer projection of x)
theorem seamLayerClass_eq_layerTateConnecting (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap)
    (hSE : (ShortComplex.mk i j hij).ShortExact)
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy (ShortComplex.mk i j hij).X₁ (U₀ : Subgroup G))
    (h₂ : IsFixedBy (ShortComplex.mk i j hij).X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy (ShortComplex.mk i j hij).X₃ (U₀ : Subgroup G))
    (V : OpenNormalSubgroup G) (hV : (V : Subgroup G) ≤ (U₀ : Subgroup G))
    (m : A.V) (hmV : m ∈ invariants (A.ρ.comp (V : Subgroup G).subtype))
    (hfix : ∀ g : G, A''.ρ g (j.hom m) = j.hom m)
    (m'' : (A''.ρ).invariants) (hm'' : (m'' : A''.V) = j.hom m) :
    seamLayerClass i j hexact hmono V m hmV hfix
      = layerTateConnecting i j hij hexact hmono hSE U₀ h₁ h₂ h₃ V hV
          (layerProjZero A'' V (tateZeroFromInvariants A'' m'')) := by
  -- The layer-`V` invariant class of `m''` is the seam connecting invariant `j m`.
  have hinv : seamConnectingInvariant j V m hmV hfix = layerInvariant A'' V m'' := by
    apply Subtype.ext
    apply Subtype.ext
    exact hm''.symm
  rw [seamLayerClass_eq_layerConnecting i j hij hexact hmono hSE U₀ h₁ h₂ h₃ V hV m hmV hfix,
    layerProjZero_tateZeroFromInvariants A'' V m'', hinv]
  -- Unfold `layerTateConnecting` to the additive Tate δ applied to the α class.
  change _ = (TateCohomology.δ
      (layerShortExact (ShortComplex.mk i j hij) hSE U₀ h₁ h₂ h₃ V hV) 0).hom
      ((TateCohomology.tateH0ToTateZero (Rep.quotientToInvariants A'' (V : Subgroup G))).hom
        ((groupCohomology.H0Iso (Rep.quotientToInvariants A'' (V : Subgroup G))).inv.hom
          (layerInvariant A'' V m'')))
  -- Degree-`0` seam compatibility: `tateH0ToTateZero ≫ tateδ 0 = group-δ ≫ (Ĥ¹≅H¹).inv`.
  have hbridge := DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom
      (TateCohomology.tateH0ToTateZero_comp_tateδ
        (layerShortExact (ShortComplex.mk i j hij) hSE U₀ h₁ h₂ h₃ V hV)))
    ((groupCohomology.H0Iso (Rep.quotientToInvariants A'' (V : Subgroup G))).inv.hom
      (layerInvariant A'' V m''))
  simp only [ModuleCat.hom_comp] at hbridge
  exact hbridge.symm

end LayerTateConnecting

end ClassFieldTheory
