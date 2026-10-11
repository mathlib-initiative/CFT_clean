/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Tate

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateGroupIso

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateExplicit

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.ChangeOfGroup

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.GradedCommShift

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.DeflationTateNegOne

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.DeflationFiberSum

public import CFT.RepresentationTheory.Homological.ContCohomology.CupColimit

public import CFT.RepresentationTheory.Homological.ContCohomology.BilinearColimitDescent

public import CFT.RepresentationTheory.Homological.ContCohomology.Tate

public import CFT.RepresentationTheory.Homological.ContCohomology.TateFunctor

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Part 8: base of the profinite cup product (`profinite-cup`)

This module states the load-bearing finite-layer compatibility on which the whole
profinite cup product of Part 8 rests: the **deflation–cup square**
(`\label{prop:profinite-cup-deflation-cup}`).

For a **finite** group `G` with a normal subgroup `U ⊴ G`, and integer degrees
`i ≤ 0`, `q ≥ 1`, the finite-layer Tate cup product commutes with deflation on the
negative Tate factor and inflation on the positive factor and the target:
`x̄ ∪ inf ȳ = inf (def x̄ ∪ ȳ)` in `Ĥ^q(G, A ⊗ B)`.

## Modelling choices

* Everything is phrased in **Tate cohomology** `tateCohomology`
  over the finite groups `G` and `G ⧸ U`, with the cup product the Tate cup
  `groupCohomology.tateCup` of `cup:tate`. In the positive degrees `q - i ≥ 1` and
  `q ≥ 1` the Tate groups are the ordinary cohomology groups (blueprint's
  `H^{q-i}`, `H^q`), so no faithfulness is lost: we write the two positive factors
  as Tate groups and inflation as the Tate-level inflation `tateInf` built here.
* The degrees are the two independent integers `i` (Tate, `≤ 0`) and `n = q - i`
  (`≥ 1`), with output degree `q = i + n`. The blueprint hypotheses `i ≤ 0`,
  `q ≥ 1` become `i ≤ 0`, `1 ≤ i + n` (from which `1 ≤ n` follows). This avoids
  the `q - i` subtraction bookkeeping in the degree indices.
* The **left** vertical is the deflation `ContinuousCohomology.deflation`
  (`profinite-cohom:deflation`, `def : Ĥⁱ(G,A) → Ĥⁱ(G/U,A^U)`).
* The **right** verticals are inflation `TateCohomology.inf`
  (`foundations:inf`) transported to Tate cohomology in positive degrees via the
  comparison isomorphism `TateCohomology.tateCohomologyIsoGroupCohomology`;
  packaged here as `tateInf`.
* The right-hand inflation uses the canonical coefficient map
  `A^U ⊗ B^U → (A ⊗ B)^U` (`rem:profinite-cup-deflation-index`), which already
  exists as `ContinuousCohomology.tensorCoeff`; the top cup uses the identity
  pairing `A ⊗ B → A ⊗ B` (a general pairing `A ⊗ B → C` follows by
  `cup:tate`(i) functoriality, as in the blueprint proof).

## Reuse

`profinite-cup:deflation-cup` is a `build` node. We consume `groupCohomology.tateCup`
(`cup:tate`), `ContinuousCohomology.deflation` (`profinite-cohom:deflation`),
`TateCohomology.inf` (`foundations:inf`), the comparison isomorphism
`TateCohomology.tateCohomologyIsoGroupCohomology`, and the canonical coefficient
map `ContinuousCohomology.tensorCoeff`; nothing is redefined.

The two profinite pairings that pass this square to the limit —
`cor:profinite-cup-pairing` and `cor:profinite-cup-pairing-swapped` — are the
subject of the follow-up scaffold tasks `profinite-cup-1-2` and
`profinite-cup-1-3` (they require the finite-layer limit/colimit compatibility
API and are stated there, building on this file).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TateCohomology groupCohomology ContinuousCohomology
open ContinuousCohomology.BilinearColimitDescent

namespace ContinuousCohomology

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (TechDebt.md Part II).
noncomputable local instance instFintypeOfFinitePCBasic (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (A B : Rep.{u, u, u} k G) (U : Subgroup G) [U.Normal] [Finite U]

/-- **Tate-level inflation** `Ĥⁿ(G/U, A^U) ⟶ Ĥⁿ(G, A)` for `n ≥ 1` (finite `G`,
`U ⊴ G`). In degrees `n ≥ 1` Tate cohomology is ordinary cohomology, so this is
the ordinary inflation `TateCohomology.inf` (`foundations:inf`) transported
along the comparison isomorphism `tateCohomologyIsoGroupCohomology`.

This is the arrow denoted `inf` in the top-right and middle-right of the
deflation–cup square of `prop:profinite-cup-deflation-cup`. -/
-- blueprint.tex foundations:inf (Def. 1.15), in the positive-degree Tate form used
-- by prop:profinite-cup-deflation-cup
@[implicit_reducible]
noncomputable def tateInf (n : ℤ) (hn : 1 ≤ n) :
    (tateCohomologyFunctor n).obj (Rep.quotientToInvariants A U) ⟶
      (tateCohomologyFunctor n).obj A := by
  have hm : ((n.toNat : ℤ)) = n := Int.toNat_of_nonneg (by omega)
  haveI : NeZero n.toNat := ⟨by omega⟩
  exact eqToHom (by rw [hm]) ≫
    (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A U) n.toNat).hom ≫
    TateCohomology.inf A U n.toNat ≫
    (tateCohomologyIsoGroupCohomology A n.toNat).inv ≫
    eqToHom (by rw [hm])

omit [Finite U] in
/-- `tateInf` commutes with the `eqToHom` degree casts on its source and target. -/
private theorem tateInf_eqToHom_apply (C : Rep k G) {d d' : ℤ} (h : d = d') (hd : 1 ≤ d)
    (hd' : 1 ≤ d') (z : tateCohomology (Rep.quotientToInvariants C U) d) :
    (tateInf C U d' hd').hom
        ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C U)) h)).hom z)
      = (eqToHom (congrArg (tateCohomology C) h)).hom ((tateInf C U d hd).hom z) := by
  subst h; simp

omit [Finite U] in
/-- **Coefficient naturality of `tateInf`.** A morphism `φ : A' ⟶ A''` of
`G`-modules induces a commuting square between the layer coefficient maps and the
Tate-level inflation `tateInf`. This is the Tate-range form of
`TateCohomology.inf_naturality` (`foundations:change-compat`) transported through
the comparison isomorphisms `tateCohomologyIsoGroupCohomology`. -/
-- blueprint.tex foundations:inf (Def. 1.15) / profinite-cup:pairing (coeff naturality of inf)
-- Length: necessary -- degree-`n.toNat` naturality (three squares: comparison iso,
-- `inf_naturality`, inverse comparison) then transport through the two `eqToHom` degree bridges of
-- `tateInf`; each square is a one-line Mathlib/`Foundations` citation. No reusable lemma beyond
-- those cited; direct.
theorem tateInf_naturality (A' A'' : Rep k G) (φ : A' ⟶ A'') (n : ℤ) (hn : 1 ≤ n) :
    haveI : NeZero n.toNat := ⟨by omega⟩
    (tateCohomologyFunctor n).map (fixedRepMap A' A'' φ U) ≫ tateInf A'' U n hn
      = tateInf A' U n hn ≫ (tateCohomologyFunctor n).map φ := by
  have : NeZero n.toNat := ⟨by omega⟩
  have hm : ((n.toNat : ℤ)) = n := Int.toNat_of_nonneg (by omega)
  -- Degree-`n.toNat` naturality, entirely in the ordinary range via the isoGC bridges.
  have key :
      (tateCohomologyFunctor (n.toNat : ℤ)).map (fixedRepMap A' A'' φ U)
          ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A'' U) n.toNat).hom
          ≫ TateCohomology.inf A'' U n.toNat
          ≫ (tateCohomologyIsoGroupCohomology A'' n.toNat).inv
        = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A' U) n.toNat).hom
          ≫ TateCohomology.inf A' U n.toNat
          ≫ (tateCohomologyIsoGroupCohomology A' n.toNat).inv
          ≫ (tateCohomologyFunctor (n.toNat : ℤ)).map φ := by
    -- Everything is stated in `groupCohomology.map` form: this makes every interior object a
    -- raw `groupCohomology (Rep.quotientToInvariants _ U) n.toNat`, matching `inf` and `isoGC`
    -- *syntactically*.
    -- (Ascribing the types is essential: otherwise the `≫` boundaries elaborate as
    -- `(groupCohomology.functor ..).obj _`, which is only defeq — not syntactically equal — to
    -- `groupCohomology _ _`, and that breaks every `rw`/`simp`/`reassoc` associativity motive.)
    have h1 : (tateCohomologyFunctor (n.toNat : ℤ)).map (fixedRepMap A' A'' φ U)
          ≫ (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A'' U) n.toNat).hom
        = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A' U) n.toNat).hom
          ≫ groupCohomology.map (MonoidHom.id (G ⧸ U)) (fixedRepMap A' A'' φ U) n.toNat := by
      rw [← groupCohomology.functor_map]
      exact tateCohomologyFunctor_map_comp_isoGroupCohomology (fixedRepMap A' A'' φ U) n.toNat
    -- `inf_naturality`, restated with `fixedRepMap` (defeq to `quotientToInvariantsFunctor.map`).
    have hnat : groupCohomology.map (MonoidHom.id (G ⧸ U)) (fixedRepMap A' A'' φ U) n.toNat
          ≫ TateCohomology.inf A'' U n.toNat
        = TateCohomology.inf A' U n.toNat ≫ groupCohomology.map (MonoidHom.id G) φ n.toNat :=
      TateCohomology.inf_naturality φ U n.toNat
    -- `mapT φ ≫ isoGC.inv = isoGC.inv ≫ mapT φ` (inv-naturality of the comparison iso).
    have h3 : groupCohomology.map (MonoidHom.id G) φ n.toNat
          ≫ (tateCohomologyIsoGroupCohomology A'' n.toNat).inv
        = (tateCohomologyIsoGroupCohomology A' n.toNat).inv
          ≫ (tateCohomologyFunctor (n.toNat : ℤ)).map φ := by
      have hn := (TateCohomology.isoGroupCohomology (R := k) (G := G) n.toNat).inv.naturality φ
      simp only [groupCohomology.functor_map] at hn
      simp only [tateCohomologyIsoGroupCohomology, Iso.app_inv]
      exact hn
    rw [reassoc_of% h1, reassoc_of% hnat, h3]
  -- Transport `key` through the `eqToHom` degree bridges of `tateInf`.
  have hhQ := congrArg (tateCohomologyFunctor (R := k) (G := G ⧸ U)) hm
  have hhG := congrArg (tateCohomologyFunctor (R := k) (G := G)) hm
  unfold tateInf
  rw [Functor.congr_hom hhQ.symm (fixedRepMap A' A'' φ U),
    Functor.congr_hom hhG.symm φ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [reassoc_of% key]

/-!
### Representative surjectivity for `tateH0Class` and `tateCocycleClass`

The pure-tensor reduction used in the `i = 0` assembly (`profinite-cup-1-1-3-4`)
needs to know that *every* Tate cohomology class in the relevant degrees is a
class of the explicit representatives `groupCohomology.tateH0Class` (degree `0`, from an
invariant) and `groupCohomology.tateCocycleClass` (degree `n ≥ 1`, from an inhomogeneous
cocycle).  Both are surjective onto their target Tate group: `tateH0ToTateZero`
is an epimorphism (`tateTyingExactRight`) and `H0Iso` is an iso, so degree `0` is
covered; `groupCohomology.π` is an epimorphism and
`tateCohomologyIsoGroupCohomology` is an iso, so degree `n ≥ 1` is covered.
-/

/-- Every degree-`0` Tate class comes from an invariant: it is a `tateH0Class`
representative.  `Ĥ⁰(G, A) = Aᴳ / N_G A`, so the composite
`Aᴳ ≅ H⁰ ↠ Ĥ⁰` (`groupCohomology.H0Iso` then the epi
`TateCohomology.tateH0ToTateZero`) is surjective. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): Ĥ⁰ = Aᴳ/N_G is a quotient of Aᴳ
theorem exists_tateH0Class (A : Rep k G) (z : tateCohomology A 0) :
    ∃ x : A.ρ.invariants, z = groupCohomology.tateH0Class A x := by
  have : Epi (TateCohomology.tateH0ToTateZero A) := (TateCohomology.tateTyingExactRight A).2
  obtain ⟨h0, hh0⟩ :=
    (ModuleCat.epi_iff_surjective (TateCohomology.tateH0ToTateZero A)).1 inferInstance z
  refine ⟨(groupCohomology.H0Iso A).hom h0, ?_⟩
  rw [groupCohomology.tateH0Class, ModuleCat.inv_hom_apply, hh0]

/-- Every degree-`n` Tate class (`n ≥ 1`) comes from an inhomogeneous cocycle: it
is a `tateCocycleClass` representative.  `Ĥⁿ ≅ Hⁿ`
(`TateCohomology.tateCohomologyIsoGroupCohomology`, an iso) and
`Hⁿ = Zⁿ / Bⁿ` with the surjection `groupCohomology.π` from the cocycles, whose
elements are exactly `cocyclesMk` of inhomogeneous cocycles. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): Ĥⁿ ≅ Hⁿ for n ≥ 1, a quotient of Zⁿ
theorem exists_tateCocycleClass (B : Rep k G) (n : ℕ) [NeZero n]
    (w : tateCohomology B (n : ℤ)) :
    ∃ (y : (Fin n → G) → B) (hy : inhomogeneousCochains.d B n y = 0),
      w = groupCohomology.tateCocycleClass B n y hy := by
  set e := TateCohomology.tateCohomologyIsoGroupCohomology B n with he
  have : Epi (groupCohomology.π B n) := by
    change Epi ((groupCohomology.inhomogeneousCochains B).homologyπ n)
    infer_instance
  -- Pick a cocycle representative of `e.hom w ∈ Hⁿ` via the epi `π`.
  obtain ⟨c, hc⟩ :=
    (ModuleCat.epi_iff_surjective (groupCohomology.π B n)).1 inferInstance (e.hom w)
  -- The underlying cochain of `c` is an inhomogeneous `n`-cocycle.
  have hy : inhomogeneousCochains.d B n (groupCohomology.iCocycles B n c) = 0 := by
    have h := (groupCohomology.inhomogeneousCochains B).iCycles_d (i := n) (j := n + 1)
    have h2 := congrArg (fun m : groupCohomology.cocycles B n ⟶ _ => m.hom c) h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, CochainComplex.of.d] at h2
    exact h2
  refine ⟨groupCohomology.iCocycles B n c, hy, ?_⟩
  -- `cocyclesMk (iCocycles c) hy = c` since `iCocycles` is a monomorphism.
  have hmk : groupCohomology.cocyclesMk (groupCohomology.iCocycles B n c) hy = c := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles B n)).1 inferInstance
    rw [groupCohomology.iCocycles_mk]
  rw [groupCohomology.tateCocycleClass, hmk, hc, he, ModuleCat.inv_hom_apply]

/-- The Tate norm `tateH0Norm` read through the degree-0 isomorphisms, evaluated at an element:
`tateH0Norm (H0Iso.inv c) = H0Iso.inv (N_G c)` (homology `H₀ ≅ A_G` on the left, cohomology
`H⁰ ≅ Aᴳ` on the right). Shared by both halves of `exists_tateNegOneClass`. -/
private theorem H0Iso_inv_tateH0Norm_apply (A : Rep k G) (c : (Rep.coinvariantsFunctor k G).obj A) :
    (TateCohomology.tateH0Norm A).hom ((groupHomology.H0Iso A).inv.hom c)
      = (groupCohomology.H0Iso A).inv.hom
          ((TateCohomology.normCoinvariantsToInvariants A).hom c) := by
  have hcomp : (groupHomology.H0Iso A).inv ≫ TateCohomology.tateH0Norm A
      = TateCohomology.normCoinvariantsToInvariants A ≫ (groupCohomology.H0Iso A).inv := by
    rw [TateCohomology.tateH0Norm, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact congrArg (fun m => m.hom c) hcomp

/-- Every degree-`(-1)` Tate class comes from a norm-kernel element: it is a
`tateNegOneClass` representative.  `Ĥ⁻¹(G, A) = ₙA / I_G A`, and the composite
`Ĥ⁻¹ ≅ ker (tateH0Norm A)` (`TateCohomology.tateCohomologyNegOneIso`, iso),
`ker (tateH0Norm A) ≅ H₀(G, A)`-subobject (`ModuleCat.kernelIsoKer`), then
`H₀(G, A) ≅ A_G` (`groupHomology.H0Iso`, iso) with the surjection
`Rep.coinvariantsMk : A ↠ A_G`, lets us pick a representative `a ∈ A`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): Ĥ⁻¹ = ₙA/I_G is a quotient of ₙA
theorem exists_tateNegOneClass (A : Rep k G)
    (z : tateCohomology A (-1)) :
    ∃ (a : A) (ha : (TateCohomology.normCoinvariantsToInvariants A).hom
        (((Rep.coinvariantsMk k G).app A).hom a) = 0),
      z = groupCohomology.tateNegOneClass A a ha := by
  -- Transport `z` to `ker (tateH0Norm A)` and then to the subtype kernel.
  set w := (TateCohomology.tateCohomologyNegOneIso A).hom.hom z with hw
  set k0 := (ModuleCat.kernelIsoKer (TateCohomology.tateH0Norm A)).hom.hom w with hk0
  -- The coinvariants class `[a] ∈ A_G` underlying the kernel element.
  set aG := (groupHomology.H0Iso A).hom.hom (k0 : groupHomology.H0 A) with haG
  -- `coinvariantsMk` is a surjection `A ↠ A_G`; pick a representative `a`.
  obtain ⟨a, ha_map⟩ :=
    (ModuleCat.epi_iff_surjective ((Rep.coinvariantsMk k G).app A)).1 inferInstance aG
  -- `k0.1 = H0Iso.inv [a]` since `H0Iso.hom (k0.1) = aG = [a]`.
  have hk1 : (groupHomology.H0Iso A).inv.hom (((Rep.coinvariantsMk k G).app A).hom a)
      = (k0 : groupHomology.H0 A) := by
    rw [ha_map, haG, ModuleCat.inv_hom_apply]
  -- The reverse of the `hcomp`/`h2` argument: `N_G [a] = 0`.
  have ha : (TateCohomology.normCoinvariantsToInvariants A).hom
      (((Rep.coinvariantsMk k G).app A).hom a) = 0 := by
    have h2 := H0Iso_inv_tateH0Norm_apply A (((Rep.coinvariantsMk k G).app A).hom a)
    -- `tateH0Norm (k0.1) = 0` because `k0 ∈ ker (tateH0Norm A)`.
    have hker : (TateCohomology.tateH0Norm A).hom (k0 : groupHomology.H0 A) = 0 := by
      have := k0.2
      rwa [LinearMap.mem_ker] at this
    rw [hk1, hker] at h2
    -- `(groupCohomology.H0Iso A).inv` is injective (an iso), so the norm is `0`.
    have hinj : Function.Injective (groupCohomology.H0Iso A).inv.hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    apply hinj
    rw [map_zero]
    exact h2.symm
  refine ⟨a, ha, ?_⟩
  -- Unfold `tateNegOneClass` and cancel the isos back to `z`.
  rw [groupCohomology.tateNegOneClass]
  have hsub : (⟨(groupHomology.H0Iso A).inv.hom (((Rep.coinvariantsMk k G).app A).hom a), by
        rw [LinearMap.mem_ker, H0Iso_inv_tateH0Norm_apply, ha, map_zero]⟩ :
          LinearMap.ker (TateCohomology.tateH0Norm A).hom) = k0 :=
    Subtype.ext hk1
  rw [hsub, hk0, ModuleCat.inv_hom_apply, hw, ModuleCat.inv_hom_apply]

/-- Every degree-`(-(n+1))` Tate class (`i = Int.negSucc n ≤ -2`) comes from a
complete-resolution cocycle: it is a `tateNegClass` representative.  This is the
`i ≤ -2` analogue of `exists_tateNegOneClass` (degree `-1`) and
`exists_tateCocycleClass` (positive degrees).

`Ĥ⁻ⁿ⁻¹(G, A) ≅ Hₙ(G, A)` (`TateCohomology.tateCohomologyIsoGroupHomology`, an
iso) and `Hₙ = Zₙ / Bₙ` with the surjection `groupHomology.π` from the cycles.
A cycle representative is a genuine inhomogeneous chain in `(Fin n → G) →₀ A`;
the complete-resolution `reduce` map is surjective onto that (its right inverse
is the homogenization `groupCohomology.Psi`, via `groupCohomology.Phi_Psi`), so the cycle is
`reduce A n x` for an equivariant value function `x`, and its cocycle condition
follows from `reduce_d_eq_zero_iff`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): Ĥⁱ ≅ Hₙ for i = -(n+1) ≤ -2, a quotient of Zₙ
-- Length: necessary -- an explicit cycle representative is built and checked against the
-- complete-resolution cocycle condition; the general steps (`Phi_Psi`, `reduceCycle`) are already
-- separate lemmas. Strategy is the direct one (lift through the epi `π`, homogenise, compare).
theorem exists_tateNegClass (A : Rep k G) [DecidableEq G] (n : ℕ) [NeZero n]
    (z : tateCohomology A (Int.negSucc n)) :
    ∃ (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
      (hx : TateCohomology.IsCompleteResolutionCocycle A n x),
      z = groupCohomology.tateNegClass A n x hx := by
  set e := TateCohomology.tateCohomologyIsoGroupHomology A (Int.negSucc n) n
      (by rw [Int.negSucc_eq]) with he
  have : Epi (groupHomology.π A n) := by
    change Epi ((groupHomology.inhomogeneousChains A).homologyπ n)
    infer_instance
  -- Pick a cycle representative of `e.hom z ∈ Hₙ` via the epi `π`.
  obtain ⟨c, hc⟩ :=
    (ModuleCat.epi_iff_surjective (groupHomology.π A n)).1 inferInstance (e.hom z)
  -- The underlying chain `g` of the cycle `c`.
  set g : (Fin n → G) →₀ A := groupHomology.iCycles A n c with hg
  -- The homogenization `Psi A n g` is a `G`-equivariant value function.
  have hmem : (groupCohomology.Psi A n (⇑g) : (Fin (n + 1) → G) → A)
      ∈ Rep.EquivariantValueFun A (Fin (n + 1) → G) := by
    rw [Rep.mem_equivariantValueFun]
    intro gg s
    have h := groupCohomology.isHomogeneous_Psi A n (⇑g) gg s
    have hact : (gg • s) = (fun i => gg * s i) := rfl
    rw [hact]
    exact h
  set x : Rep.EquivariantValueFun A (Fin (n + 1) → G) :=
    ⟨groupCohomology.Psi A n (⇑g), hmem⟩ with hxdef
  -- On the section representatives, `x (partialProd w) = g w` (by `Phi_Psi`).
  have hval : ∀ w : Fin n → G,
      (x : (Fin (n + 1) → G) → A) (Fin.partialProd w) = g w := by
    intro w
    have h := congrArg (fun f => f w) (groupCohomology.Phi_Psi A n (⇑g))
    simpa [groupCohomology.Phi, hxdef] using h
  -- Hence `reduce A n x = g`, the underlying cycle chain.
  have hred : reduce A n x = g := by
    rw [reduce_apply_single_sum]
    refine Finsupp.ext (fun w' => ?_)
    simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact hval w'
  -- `g` is a cycle: `d (iCycles c) = 0`.
  have hcyc0 : (groupHomology.inhomogeneousChains A).d n ((ComplexShape.down ℕ).next n)
      (reduce A n x) = 0 := by
    rw [hred]
    have h := (groupHomology.inhomogeneousChains A).iCycles_d
      (i := n) (j := (ComplexShape.down ℕ).next n)
    have h2 := congrArg (fun m : groupHomology.cycles A n ⟶ _ => m.hom c) h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h2
    exact h2
  -- The complete-resolution cocycle condition on `x`.
  have hx : TateCohomology.IsCompleteResolutionCocycle A n x :=
    (reduce_d_eq_zero_iff A n x).mp hcyc0
  refine ⟨x, hx, ?_⟩
  -- `reduceCycle A n x hx = c` since `iCycles` is a monomorphism.
  have hcyc_eq : reduceCycle A n x hx = c := by
    apply (ModuleCat.mono_iff_injective (groupHomology.iCycles A n)).1 inferInstance
    rw [iCycles_reduceCycle, hred, hg]
  rw [groupCohomology.tateNegClass, TateCohomology.tateNegClass, hcyc_eq, hc, he,
    ModuleCat.inv_hom_apply]

/-!
## `tateInf` on a cocycle-represented Tate class (`n ≥ 1`)

Element-level description of `tateInf` in positive degree, used in the `i = 0`
range of `prop:profinite-cup-deflation-cup`: it sends the class of a
`G/U`-cocycle `y ∈ Zⁿ(G/U, B^U)` to the class of its **inflation**, the
`G`-cocycle obtained by pulling `y` back along `G ↠ G/U` and applying the
coefficient inclusion `B^U ↪ B` (`B.ρ.quotientToInvariants_lift U`).
-/

omit [Finite U] in
/-- **`tateInf` on a cocycle class** (blueprint `foundations:inf`, positive-degree
Tate form used by `prop:profinite-cup-deflation-cup`).

For `q ≥ 1` and a `q`-cocycle `y ∈ Zᵍ(G/U, B^U)`, the Tate-level inflation
`tateInf` sends the Tate class of `y` to the Tate class of the inflated cocycle
`σ ↦ (B^U ↪ B) (y (QuotientGroup.mk' U ∘ σ))`, i.e. of `groupCohomology.pull` of `y`
along `QuotientGroup.mk' U` with coefficient map `B.ρ.quotientToInvariants_lift U`.
This is `inf` transported through the comparison isomorphism `Ĥ = H` in degrees
`≥ 1`, made explicit via `groupCohomology.map_π_cocyclesMk` (`inf` is
`groupCohomology.map (QuotientGroup.mk' U) (coeff)`). -/
-- blueprint.tex foundations:inf (Def. 1.15), positive-degree Tate form (pull form)
theorem tateInf_tateCocycleClass_pull (q : ℕ) [NeZero q]
    (y : (Fin q → G ⧸ U) → (Rep.quotientToInvariants B U))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants B U) q y = 0) :
    (tateInf B U (q : ℤ) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))).hom
        (groupCohomology.tateCocycleClass (Rep.quotientToInvariants B U) q y hy)
      = groupCohomology.tateCocycleClass B q
          (groupCohomology.pull (QuotientGroup.mk' U)
            (Rep.ofHom <| B.ρ.quotientToInvariants_lift U) q y)
          (groupCohomology.d_pull_eq_zero (QuotientGroup.mk' U)
            (Rep.ofHom <| B.ρ.quotientToInvariants_lift U) q y hy) := by
  have : NeZero ((q : ℤ)).toNat := by rw [Int.toNat_natCast]; infer_instance
  -- Unfold `tateInf` and both cocycle classes; the degree index `(↑q).toNat`
  -- reduces to `q`, so the bookkeeping `eqToHom`s are identities.
  simp only [tateInf, tateCocycleClass, Int.toNat_natCast, eqToHom_refl,
    Category.id_comp, Category.comp_id, ModuleCat.comp_apply]
  -- The two comparison isomorphisms cancel (`iso.hom (iso.inv x) = x`), leaving
  -- `inf` on a cocycle class, which `map_π_cocyclesMk` rewrites to the class of
  -- the pulled-back cocycle.
  rw [Iso.inv_hom_id_apply]
  rw [TateCohomology.inf, groupCohomology.map_π_cocyclesMk]

/-- The inflated inhomogeneous `n`-cochain: pull back a `G/U`-cochain `y` valued in
`B^U = Rep.quotientToInvariants B U` along the quotient map `QuotientGroup.mk' U : G ↠ G/U`, then
include the coefficients `B^U ↪ B` via `B.ρ.quotientToInvariants_lift U`. This is
exactly `(cochainsMap (QuotientGroup.mk' U) (B^U ↪ B)).f n` applied to `y`, i.e.
the cochain underlying inflation `TateCohomology.inf`. -/
-- blueprint.tex foundations:inf (Def. 1.15): the cochain-level pullback of inflation
@[implicit_reducible]
noncomputable def infCochain (n : ℕ) (y : (Fin n → G ⧸ U) → (Rep.quotientToInvariants B U)) :
    (Fin n → G) → B :=
  fun g => (Rep.ofHom (B.ρ.quotientToInvariants_lift U)).hom
    (y (fun i => QuotientGroup.mk' U (g i)))

omit [Finite G] [Finite U] in
lemma infCochain_eq_cochainsMap (n : ℕ) (y : (Fin n → G ⧸ U) → (Rep.quotientToInvariants B U)) :
    infCochain B U n y =
      ((groupCohomology.cochainsMap (QuotientGroup.mk' U)
          (Rep.ofHom (B.ρ.quotientToInvariants_lift U))).f n).hom y := rfl

omit [Finite G] [Finite U] in
/-- The layer inclusion `A^U ↪ A` (`Rep.ofHom` of `quotientToInvariants_lift`) on elements is the
subtype coercion. -/
private lemma ofHom_quotientToInvariants_lift_apply (z : Rep.quotientToInvariants B U) :
    (Rep.ofHom (B.ρ.quotientToInvariants_lift U)).hom z = (z : B.V) := rfl

omit [Finite G] [Finite U] in
/-- Inflation preserves the cocycle condition: the pullback `infCochain` of an
`n`-cocycle is an `n`-cocycle. This is the chain-map property of `cochainsMap`. -/
-- blueprint.tex foundations:inf (Def. 1.15): inflation is a chain map
lemma infCochain_isCocycle (n : ℕ) (y : (Fin n → G ⧸ U) → (Rep.quotientToInvariants B U))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants B U) n y = 0) :
    inhomogeneousCochains.d B n (infCochain B U n y) = 0 := by
  let cm : groupCohomology.inhomogeneousCochains (Rep.quotientToInvariants B U) ⟶
      groupCohomology.inhomogeneousCochains B :=
    groupCohomology.cochainsMap (QuotientGroup.mk' U)
      (Rep.ofHom (B.ρ.quotientToInvariants_lift U))
  have hcomm := cm.comm n (n + 1)
  have hcomm' := congrArg (fun m : (groupCohomology.inhomogeneousCochains
      (Rep.quotientToInvariants B U)).X n ⟶
      (groupCohomology.inhomogeneousCochains B).X (n + 1) => m.hom y) hcomm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm'
  have hcomplex : ((groupCohomology.inhomogeneousCochains B).d n (n + 1)).hom
      ((cm.f n).hom y) = 0 := by
    rw [hcomm']
    have hy0 : ((groupCohomology.inhomogeneousCochains (Rep.quotientToInvariants B U)).d n
        (n + 1)).hom y = 0 := by
      simpa using hy
    rw [hy0, map_zero]
  have hstd : inhomogeneousCochains.d B n ((cm.f n).hom y) = 0 := by simpa using hcomplex
  rw [infCochain_eq_cochainsMap]
  exact hstd

omit [Finite U] in
/-- **Cochain-level description of Tate inflation** on the explicit positive-degree
cocycle representative (`profinite-cup-1-1-2-2`).

For `n ≥ 1`, `tateInf B U n` sends the Tate class of a `G/U`-cocycle `y` valued in
`B^U` (`tateCocycleClass (Rep.quotientToInvariants B U) n y hy`) to the Tate class of its
inflation `infCochain B U n y = (σ₁,…,σ_n) ↦ (y (σ₁U,…,σ_nU) : B)`. This is the
positive-degree cochain description of `TateCohomology.inf` transported through
`tateCohomologyIsoGroupCohomology`, exactly the identification packaged in
`tateInf`. -/
-- blueprint.tex foundations:inf (Def. 1.15) via tateCohomologyIsoGroupCohomology
theorem tateInf_tateCocycleClass (n : ℕ) [NeZero n] (hn : 1 ≤ (n : ℤ))
    (y : (Fin n → G ⧸ U) → (Rep.quotientToInvariants B U))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants B U) n y = 0) :
    tateInf B U (n : ℤ) hn (tateCocycleClass (Rep.quotientToInvariants B U) n y hy)
      = tateCocycleClass B n (infCochain B U n y) (infCochain_isCocycle B U n y hy) := by
  -- The cocycle-level identity: `cocyclesMap` sends `cocyclesMk y` to
  -- `cocyclesMk (infCochain y)`.
  let cm : groupCohomology.inhomogeneousCochains (Rep.quotientToInvariants B U) ⟶
      groupCohomology.inhomogeneousCochains B :=
    groupCohomology.cochainsMap (QuotientGroup.mk' U)
      (Rep.ofHom (B.ρ.quotientToInvariants_lift U))
  have hcoc : (HomologicalComplex.cyclesMap cm n).hom (groupCohomology.cocyclesMk y hy)
      = groupCohomology.cocyclesMk (infCochain B U n y)
          (infCochain_isCocycle B U n y hy) := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles B n)).1 inferInstance
    have hmap := congrArg (fun m : groupCohomology.cocycles (Rep.quotientToInvariants B U) n ⟶
        (groupCohomology.inhomogeneousCochains B).X n => m.hom (groupCohomology.cocyclesMk y hy))
      (HomologicalComplex.cyclesMap_i cm n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hmap
    change (groupCohomology.iCocycles B n).hom
        ((HomologicalComplex.cyclesMap cm n).hom (groupCohomology.cocyclesMk y hy)) = _
    rw [hmap, groupCohomology.iCocycles_mk, groupCohomology.iCocycles_mk,
      infCochain_eq_cochainsMap]
  -- Inflation, read on the represented cocycle class, is `π`-image of `cocyclesMap`.
  have hπ : TateCohomology.inf B U n
        ((groupCohomology.π (Rep.quotientToInvariants B U) n).hom (groupCohomology.cocyclesMk y hy))
      = (groupCohomology.π B n).hom
          (groupCohomology.cocyclesMk (infCochain B U n y)
            (infCochain_isCocycle B U n y hy)) := by
    rw [TateCohomology.inf, groupCohomology.π_map_apply, ← hcoc]
  -- Unfold `tateInf`/`tateCocycleClass`, discharge the `toNat`/`eqToHom` bookkeeping,
  -- cancel the comparison isomorphisms, and apply `hπ`.
  simp only [tateInf, tateCocycleClass, Int.toNat_natCast, eqToHom_refl,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.id_apply, Iso.inv_hom_id_apply, hπ]

/-- **The deflation–cup square** (`\label{prop:profinite-cup-deflation-cup}`).

For a finite group `G`, a normal subgroup `U ⊴ G`, `G`-modules `A, B`, and integer
degrees `i ≤ 0`, `n` with `1 ≤ i + n` (so `q := i + n ≥ 1` and `n = q - i ≥ 1`),
the finite-layer Tate cup product commutes with deflation on the negative factor
and inflation on the positive factor and target:
`x̄ ∪ inf ȳ = inf (def x̄ ∪ ȳ)` in `Ĥ^q(G, A ⊗ B)`.

Stated as the commuting square of morphisms out of
`Ĥⁱ(G, A) ⊗ Ĥⁿ(G/U, B^U)`:

* left–then–top: inflate `B^U` to `B`, then cup on `G` (identity pairing
  `A ⊗ B → A ⊗ B`);
* deflate–bottom–then–right: deflate on the `A` factor, cup on `G/U` through the
  canonical coefficient map `tensorCoeff : A^U ⊗ B^U → (A ⊗ B)^U`, then inflate the
  target to `G`.

A general pairing `A ⊗ B → C` is obtained from this identity-pairing case by
`cup:tate`(i) functoriality, exactly as in the blueprint proof.

Packaged as a `Prop` (`DeflationCupEq`) so the main theorem and its three case
lemmas share one faithful statement, avoiding any drift between the pieces. -/
-- blueprint.tex profinite-cup:deflation-cup (prop:profinite-cup-deflation-cup)
def DeflationCupEq (i n : ℤ) (hi : i ≤ 0) (hq : 1 ≤ i + n) : Prop :=
    MonoidalCategory.tensorHom (𝟙 (tateCohomology A i)) (tateInf B U n (by omega)) ≫
        tateCup A B (A ⊗ B) (𝟙 (A ⊗ B)) i n =
      MonoidalCategory.tensorHom (deflation A U i hi)
          (𝟙 (tateCohomology (Rep.quotientToInvariants B U) n)) ≫
        tateCup (Rep.quotientToInvariants A U) (Rep.quotientToInvariants B U)
            (Rep.quotientToInvariants (A ⊗ B : Rep k G) U)
            (tensorCoeff A B U) i n ≫
          tateInf (A ⊗ B : Rep k G) U (i + n) hq

/-- **Unfolding lemma for `DeflationCupEq`.** Consumers rewrite with this instead of
unfolding the predicate. -/
theorem deflationCupEq_iff (i n : ℤ) (hi : i ≤ 0) (hq : 1 ≤ i + n) :
    DeflationCupEq A B U i n hi hq ↔
      MonoidalCategory.tensorHom (𝟙 (tateCohomology A i)) (tateInf B U n (by omega)) ≫
          tateCup A B (A ⊗ B) (𝟙 (A ⊗ B)) i n =
        MonoidalCategory.tensorHom (deflation A U i hi)
            (𝟙 (tateCohomology (Rep.quotientToInvariants B U) n)) ≫
          tateCup (Rep.quotientToInvariants A U) (Rep.quotientToInvariants B U)
              (Rep.quotientToInvariants (A ⊗ B : Rep k G) U)
              (tensorCoeff A B U) i n ≫
            tateInf (A ⊗ B : Rep k G) U (i + n) hq := by
  rw [DeflationCupEq]

/-- The fibre of `G ↠ G/U` over the coset of `g₀`, reindexed by `U` via `u ↦ g₀ * u`. -/
private def cosetFiberEquiv (g₀ : G) :
    U ≃ {i : G // (QuotientGroup.mk' U) i = (g₀ : G ⧸ U)} where
  toFun u := ⟨g₀ * (u : G), by
    rw [map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff (u : G)).2 u.2, mul_one]⟩
  invFun i := ⟨g₀⁻¹ * i.1, by
    have h : (i.1 : G ⧸ U) = (g₀ : G ⧸ U) := by
      rw [← QuotientGroup.mk'_apply, i.2]
    simpa [mul_inv_rev] using U.inv_mem (QuotientGroup.eq.1 h)⟩
  left_inv u := by ext; simp
  right_inv i := by ext; simp

omit [Finite G] [Finite U] in
private theorem cosetFiberEquiv_apply_coe (g₀ : G) (u : U) :
    ((cosetFiberEquiv U g₀ u : {i : G // (QuotientGroup.mk' U) i = (g₀ : G ⧸ U)}) : G)
      = g₀ * (u : G) := by
  -- Not `rfl`: a `rfl`-proved lemma is used by `simp` as a `dsimp` step, which leaves no trace in
  -- the proof term, so consumers would still need `cosetFiberEquiv` unfolded.
  simp only [cosetFiberEquiv, Equiv.coe_fn_mk]

/-- **Transversal cochain identity** for the `i = -1` deflation–cup square
(`profinite-cup-1-1-2-4`, blueprint.tex ~5900–5940, `∑_{u∈U} tu·a = t·(N_U a)`).

For a norm-kernel element `a` and a `G/U`-cochain `y` valued in `B^U`, the top
`G`-cup cochain built from the deflated coefficient `N_U a` and inflated `y`
equals the inflation of the bottom `G/U`-cup cochain built from `N_U a` and `y`
via `tensorCoeff`.  Both sides are functions `(Fin (m+1) → G) → (A ⊗ B)`.

Proof: evaluate at `σ`, group the `∑_{τ∈G}` on the right fibrewise over
`G/U` via `Finset.sum_fiberwise` along `QuotientGroup.mk' U`, reparametrise each
fibre by `U` (`u ↦ (out τ̄)·u`), and use `U`-invariance of both `y`-values and of
`N_U a` to factor `∑_{u∈U} (tu)·a = t·(N_U a)`. -/
-- blueprint.tex profinite-cup:deflation-cup (prop:profinite-cup-deflation-cup), i = -1 cochain
-- heart
theorem infCochain_tateNegOneCupCochain (m : ℕ) (a : A)
    (_ha : (TateCohomology.normCoinvariantsToInvariants A).hom
            (((Rep.coinvariantsMk k G).app A).hom a) = 0)
    (y : (Fin (m + 2) → G ⧸ U) → (Rep.quotientToInvariants B U)) :
    infCochain (A ⊗ B : Rep k G) U (m + 1)
        (tateNegOneCupCochain (Rep.quotientToInvariants A U) (Rep.quotientToInvariants B U)
            (Rep.quotientToInvariants (A ⊗ B : Rep k G) U) (tensorCoeff A B U) (m + 1)
            (normToInvariants A U a) y)
      = tateNegOneCupCochain A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)) (m + 1)
            a (infCochain B U (m + 2) y) := by
  classical
  funext σ
  simp only [infCochain, tateNegOneCupCochain_apply]
  rw [map_sum]
  rw [← Fintype.sum_fiberwise (QuotientGroup.mk' U)]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  induction q using QuotientGroup.induction_on with
  | H g₀ =>
    -- `w` is the `U`-invariant value of `y` on this coset's pulled-back tuple.
    set w : (Rep.quotientToInvariants B U) :=
      y (Fin.cons ((g₀ : G ⧸ U))⁻¹ (fun i => (QuotientGroup.mk' U) (σ i))) with hw
    -- On every element of the fibre the pulled-back `y`-argument is this tuple.
    have hfib : ∀ i : {i : G // (QuotientGroup.mk' U) i = (g₀ : G ⧸ U)},
        (y fun i_1 => (QuotientGroup.mk' U) ((Fin.cons (i.1)⁻¹ σ : Fin (m + 2) → G) i_1)) = w := by
      intro i
      rw [hw]; congr 1; funext j
      refine Fin.cases ?_ (fun t => ?_) j
      · simp only [Fin.cons_zero, map_inv, i.2]
      · simp only [Fin.cons_succ]
    simp only [hfib]
    -- Reindex the fibre `{i // mk' i = ⟦g₀⟧}` by `U` via `u ↦ g₀·u`.
    rw [← Equiv.sum_comp (cosetFiberEquiv U g₀)]
    simp only [cosetFiberEquiv_apply_coe]
    -- Reduce to the underlying modules: the coefficient inclusion `(A ⊗ B)^U ↪ A ⊗ B` and
    -- `tensorCoeff` through their API lemmas; then the identity pairing is the identity and
    -- the `G/U`-action on `D^U` is `ρ g` read on the underlying module (Mathlib's
    -- `ofQuotient`/`subrepresentation`, definitional, no apply lemma upstream).
    rw [ofHom_quotientToInvariants_lift_apply, tensorCoeff_hom_apply_tmul]
    change (A.ρ g₀) (normToInvariants A U a : A.V) ⊗ₜ[k] (B.ρ g₀) (w : B.V)
        = ∑ x : U, (A.ρ (g₀ * (x : G))) a ⊗ₜ[k] (B.ρ (g₀ * (x : G))) (w : B.V)
    rw [normToInvariants_coe]
    -- Right side: factor the constant `B`-slot using `U`-invariance of `w`, then
    -- collect the `U`-sum in the `A`-slot into `N_U a`.
    have hRHS : ∀ x : U,
        (A.ρ (g₀ * (x : G))) a ⊗ₜ[k] (B.ρ (g₀ * (x : G))) (w : B.V)
          = (A.ρ g₀) ((A.ρ (x : G)) a) ⊗ₜ[k] (B.ρ g₀) (w : B.V) := by
      intro x
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
      congr 1
      exact congrArg (B.ρ g₀) (w.2 x)
    rw [normEndo_apply, Finset.sum_congr rfl (fun x _ => hRHS x),
      ← TensorProduct.sum_tmul, ← map_sum]

open scoped Classical in
omit [Finite U] in
/-- **Transversal cochain identity** for the strictly-negative range `i ≤ -2`
(`j = n + 1 ≥ 2`), the general-degree analogue of
`infCochain_tateNegOneCupCochain` (blueprint.tex ~5900–5940, the inner-`U`-sum
reindexing that reconstitutes `N_G z = x` on lifted arguments).

(This declaration opens `Classical` for the fibre subtype's `Fintype` instance.)

For a complete-resolution cochain `x : (Fin j → G) → A` and a `G/U`-cochain `y`
valued in `B^U`, let `xbar : (Fin j → G/U) → A^U` be its deflated coefficient
cochain, characterised by the *transversal fibre sum* (`hX`): on each `G/U`-tuple
`tbar` the underlying value of `xbar tbar` is the sum of `x τ` over the fibre
`{τ : (mk' U) ∘ τ = tbar}`.  This fibre sum is exactly the blueprint's
`N_{G/U}((α*,(N_U)_*) …)` reparametrised fibrewise by `U^j` (each fibre is a
coset of `U^j`, so the sum is the iterated coefficient norm `N_U` composed with
the coinflation `α*` on the index side, followed by `N_{G/U}`).

Then the inflation of the bottom `G/U`-cup cochain built from `xbar` and `y` via
`tensorCoeff` equals the top `G`-cup cochain `tateNegCupCochain A B (A⊗B) (𝟙 _)`
built from `x` and the inflated `infCochain B U … y`.  Both sides are functions
`(Fin (q+1) → G) → (A ⊗ B)`.

Proof: evaluate at `σ`, expand `infCochain`/`tateNegCupCochain_apply`, group the
top `∑_{τ : Fin j → G}` fibrewise over `(Fin j → G/U)` via `Fintype.sum_fiberwise`
along `τ ↦ (mk' U) ∘ τ`.  On each fibre the `y`-argument
`(mk' U) ∘ (append (reverse τ) σ)` is the constant `append (reverse tbar) (mk' U ∘ σ)`
(`harg`), so the `B`-slot factors out; collecting the `A`-slot fibre sum via
`TensorProduct.sum_tmul` and `hX` matches the deflated coefficient `xbar tbar`. -/
-- blueprint.tex profinite-cup:deflation-cup (prop:profinite-cup-deflation-cup), i ≤ -2 cochain
-- heart
theorem infCochain_tateNegCupCochain (j q : ℕ)
    (x : (Fin j → G) → A)
    (xbar : (Fin j → G ⧸ U) → (Rep.quotientToInvariants A U))
    (hX : ∀ tbar : Fin j → G ⧸ U,
        ((xbar tbar : (Rep.quotientToInvariants A U)) : A)
          = ∑ τ : {τ : Fin j → G // (fun i => QuotientGroup.mk' U (τ i)) = tbar}, x τ.1)
    (y : (Fin (j + (q + 1)) → G ⧸ U) → (Rep.quotientToInvariants B U)) :
    infCochain (A ⊗ B : Rep k G) U (q + 1)
        (tateNegCupCochain (Rep.quotientToInvariants A U) (Rep.quotientToInvariants B U)
            (Rep.quotientToInvariants (A ⊗ B : Rep k G) U) (tensorCoeff A B U) j q xbar y)
      = tateNegCupCochain A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)) j q
            x (infCochain B U (j + (q + 1)) y) := by
  classical
  funext σ
  simp only [infCochain, tateNegCupCochain_apply]
  rw [map_sum]
  rw [← Fintype.sum_fiberwise (fun τ : Fin j → G => fun i => QuotientGroup.mk' U (τ i))]
  refine Finset.sum_congr rfl (fun tbar _ => ?_)
  -- The common `y`-argument, constant along the fibre over `tbar`.
  set ARG : Fin (j + (q + 1)) → G ⧸ U :=
    Fin.append (fun i => tbar i.rev) (fun i => QuotientGroup.mk' U (σ i)) with hARG
  have harg : ∀ τ : {τ : Fin j → G // (fun i => QuotientGroup.mk' U (τ i)) = tbar},
      (fun i => QuotientGroup.mk' U
          ((Fin.append (fun k => (τ.1) k.rev) σ : Fin (j + (q + 1)) → G) i)) = ARG := by
    intro τ
    funext i
    rw [hARG]
    induction i using Fin.addCases with
    | left l => simp only [Fin.append_left]; exact congrArg (fun f => f l.rev) τ.2
    | right r => simp only [Fin.append_right]
  simp only [harg]
  -- `𝟙.hom` is the identity, so strip it; then the constant `B`-slot factors out.
  have hid : ∀ z : (A ⊗ B : Rep k G).V,
      ((𝟙 (A ⊗ B : Rep k G) : (A ⊗ B : Rep k G) ⟶ (A ⊗ B : Rep k G)).hom) z = z := fun z => by
    rw [Rep.hom_id, Representation.IntertwiningMap.id_apply]
  simp only [hid]
  rw [← TensorProduct.sum_tmul, ← hX tbar]
  exact tensorCoeff_hom_apply_tmul A B U (xbar tbar) (y ARG)

open scoped Classical in
/-- **Fibrewise class-form deflation on `tateNegClass` in degrees `i ≤ -2`**
(`profinite-cohom:deflation-chain`, transversal-sum form).

This is the reconstitution content of the `i ≤ -2` deflation–cup square: for a
complete-resolution cocycle value function `x` representing a Tate class in
`Ĥ⁻ⁿ⁻¹(G,A)`, the deflation of its class `tateNegClass A N x hx` is again a
`tateNegClass` on the fixed representation, whose deflated value function `xbar`
has the blueprint's **transversal fibre-sum** description: on each `G/U`-tuple
`tbar`, the underlying value of `xbar tbar` is `∑_{τ ↦ tbar} x τ`, the sum over
the fibre of `(mk' U)^{×(N+1)}` above `tbar` (each fibre a coset of `U^{N+1}`,
so the sum is `N_{G/U}((α*,(N_U)_*) z)` reparametrised fibrewise — cf.
`deflation_tateNegClass` in `xOfZ` form and `infCochain_tateNegCupCochain`).

This packages the two representation bridges the class-level assembly needs (the
`xOfZ`-form of `deflation_tateNegClass` plus the fibre-sum characterisation) into
the single statement consumed here; its proof is deferred. -/
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, deflation on tateNegClass, fibre-sum form)
theorem deflation_tateNegClass_fiberwise (N : ℕ) [NeZero N]
    (x : Rep.EquivariantValueFun A (Fin (N + 1) → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A N x)
    (hi : (Int.negSucc N : ℤ) ≤ 0) :
    ∃ (xbar : Rep.EquivariantValueFun (Rep.quotientToInvariants A U) (Fin (N + 1) → G ⧸ U))
      (hxbar : TateCohomology.IsCompleteResolutionCocycle (Rep.quotientToInvariants A U) N xbar),
      (deflation A U (Int.negSucc N) hi).hom (groupCohomology.tateNegClass A N x hx)
          = groupCohomology.tateNegClass (Rep.quotientToInvariants A U) N xbar hxbar
        ∧ ∀ tbar : Fin (N + 1) → G ⧸ U,
            (((xbar : (Fin (N + 1) → G ⧸ U) → (Rep.quotientToInvariants A U)) tbar :
                (Rep.quotientToInvariants A U)) : A)
              = ∑ τ : {τ : Fin (N + 1) → G // (fun i => QuotientGroup.mk' U (τ i)) = tbar},
                  (x : (Fin (N + 1) → G) → A) τ.1 :=
  ⟨deflFiberSumFun A U N x, isCompleteResolutionCocycle_deflFiberSumFun A U N x hx,
    deflation_tateNegClass_deflFiberSumFun A U N x hx hi,
    fun tbar => deflFiberSumFun_apply A U N x tbar⟩

-- The `[DecidablePred (· ∈ U)]` binder is part of the `port-source` statement (rule 5 forbids
-- dropping it); the linter is silenced on this declaration only (TechDebt.md §12).
set_option linter.unusedDecidableInType false in
-- blueprint.tex profinite-cohom:deflation-chain (i ≤ -2, deflation on tateNegClass, fibre-sum form)
/-- **`[DecidableEq]`-parameterised variant of `deflation_tateNegClass_fiberwise`.**
Identical content to `deflation_tateNegClass_fiberwise`, but taking the group and
quotient `DecidableEq` instances as explicit hypotheses instead of baking
`Classical.propDecidable` via `open scoped Classical`.  The `Classical`-baked form
is unusable from a caller that carries its own computable `[DecidableEq G]`
(e.g. the `k = ℤ`, `G = Γ'` re-statement in `CFT/ClassFormations`): the hardcoded
`Classical.propDecidable` inside the baked `tateNegClass`/subtype-`Fintype` clashes
with the caller's instance, and reconciling them forces a divergent `whnf` on the
`Finset.univ`/`Fintype.elems` reduction over `Fin (N+1) → G`.  Routing through the
downstream helpers (`deflFiberSumFun` &c.), which already take genuine
`[DecidableEq G] [DecidableEq (G ⧸ U)]` hypotheses, keeps the caller's instances
throughout so no seam is crossed. -/
theorem deflation_tateNegClass_fiberwise' [DecidableEq G] [DecidableEq (G ⧸ U)]
    [DecidablePred (· ∈ U)] (N : ℕ) [NeZero N]
    (x : Rep.EquivariantValueFun A (Fin (N + 1) → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A N x)
    (hi : (Int.negSucc N : ℤ) ≤ 0) :
    ∃ (xbar : Rep.EquivariantValueFun (Rep.quotientToInvariants A U) (Fin (N + 1) → G ⧸ U))
      (hxbar : TateCohomology.IsCompleteResolutionCocycle (Rep.quotientToInvariants A U) N xbar),
      (deflation A U (Int.negSucc N) hi).hom (groupCohomology.tateNegClass A N x hx)
          = groupCohomology.tateNegClass (Rep.quotientToInvariants A U) N xbar hxbar
        ∧ ∀ tbar : Fin (N + 1) → G ⧸ U,
            (((xbar : (Fin (N + 1) → G ⧸ U) → (Rep.quotientToInvariants A U)) tbar :
                (Rep.quotientToInvariants A U)) : A)
              = ∑ τ : {τ : Fin (N + 1) → G // (fun i => QuotientGroup.mk' U (τ i)) = tbar},
                  (x : (Fin (N + 1) → G) → A) τ.1 :=
  ⟨deflFiberSumFun A U N x, isCompleteResolutionCocycle_deflFiberSumFun A U N x hx,
    deflation_tateNegClass_deflFiberSumFun A U N x hx hi,
    fun tbar => deflFiberSumFun_apply A U N x tbar⟩

omit [Finite G] [Finite U] in
/-- `QuotientGroup.mk' U` commutes with `Fin.partialProd` (it is a monoid hom). -/
theorem mk'_partialProd (m : ℕ) (f : Fin m → G) (j : Fin (m + 1)) :
    Fin.partialProd (fun i => QuotientGroup.mk' U (f i)) j
      = QuotientGroup.mk' U (Fin.partialProd f j) := by
  induction j using Fin.induction with
  | zero => simp only [Fin.partialProd_zero, map_one]
  | succ j ih => rw [Fin.partialProd_succ, Fin.partialProd_succ, map_mul, ih]

omit [Finite G] [Finite U] in
/-- **`Ψ` commutes with inflation `infCochain`.** For a homogeneous cochain
representative the comparison map `Ψ` intertwines the coefficient-inclusion /
pullback inflation `infCochain` (the intertwining property of
`quotientToInvariants_lift`, plus `mk' U` being a group hom). -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2) / foundations:inf (Def. 1.15)
theorem Psi_infCochain (D : Rep k G) (n : ℕ)
    (y : (Fin n → G ⧸ U) → (Rep.quotientToInvariants D U)) :
    groupCohomology.Psi D n (infCochain D U n y)
      = infCochain D U (n + 1) (groupCohomology.Psi (Rep.quotientToInvariants D U) n y) := by
  funext h
  simp only [groupCohomology.Psi, infCochain, LinearMap.coe_mk, AddHom.coe_mk]
  have harg : (fun i : Fin n => QuotientGroup.mk' U ((h i.castSucc)⁻¹ * h i.succ))
      = fun i : Fin n => (QuotientGroup.mk' U (h i.castSucc))⁻¹ * QuotientGroup.mk' U
          (h i.succ) := by
    funext i; rw [map_mul, map_inv]
  rw [harg]
  rfl

omit [Finite G] [Finite U] in
/-- **`Φ` commutes with inflation `infCochain`.** Dual to `Psi_infCochain`: the
homogeneous-to-inhomogeneous comparison map `Φ` (evaluate on `Fin.partialProd`)
intertwines `infCochain`, using that `mk' U` commutes with `Fin.partialProd`
(`mk'_partialProd`). -/
-- blueprint.tex cup:homog-comparison (Lemma 2.2) / foundations:inf (Def. 1.15)
theorem Phi_infCochain (D : Rep k G) (q : ℕ)
    (W : (Fin (q + 1) → G ⧸ U) → (Rep.quotientToInvariants D U)) :
    infCochain D U q (groupCohomology.Phi (Rep.quotientToInvariants D U) q W)
      = groupCohomology.Phi D q (infCochain D U (q + 1) W) := by
  funext g
  have hpp : (Fin.partialProd fun i => QuotientGroup.mk' U (g i))
      = fun i => QuotientGroup.mk' U (Fin.partialProd g i) := by
    funext i; rw [mk'_partialProd]
  simp only [groupCohomology.Phi, infCochain, LinearMap.coe_mk, AddHom.coe_mk, hpp]

/-- **Case `i ≤ -2`** of `prop:profinite-cup-deflation-cup` (blueprint proof, first
range). Proved chain-level via the norm isomorphisms `N_G, N_{G/U}` and the dual
of the homological coinflation map `α_{-j}` (`profinite-cohom:deflation-chain`),
together with the coefficient norm `N_U`.  The reconstitution content is packaged
in `deflation_tateNegClass_fiberwise`. -/
-- blueprint.tex profinite-cup:deflation-cup (prop:profinite-cup-deflation-cup), case i ≤ -2
-- Length: necessary -- degree bookkeeping (`negSucc` split, bridge cast), then the explicit `p ≤
-- -2` cup formula on both sides; the fibre-sum identity is the extracted
-- `deflation_tateNegClass_fiberwise`, the cochain commutations `infCochain_tateNeg*CupCochain`.
-- The three degree cases share only the opening, which is `deflationCupEq_iff`.
theorem deflationCupEq_of_le_neg_two (i n : ℤ) (hi : i ≤ 0) (hq : 1 ≤ i + n)
    (hi2 : i ≤ -2) : DeflationCupEq A B U i n hi hq := by
  classical
  -- Write `i = negSucc N` with `N ≥ 1`, and `n = (N+1)+q` with `q ≥ 1`; then the
  -- target degree is `i + n = q`.
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, i = Int.negSucc N :=
    ⟨(-i - 1).toNat, by rw [Int.negSucc_eq]; omega⟩
  have : NeZero N := ⟨by rw [Int.negSucc_eq] at hi2; omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = (((N + 1) + q : ℕ) : ℤ) := by
    refine ⟨(n - (N + 1)).toNat, ?_⟩
    have hge : (0 : ℤ) ≤ n - (N + 1) := by rw [Int.negSucc_eq] at hq; omega
    push_cast [Int.toNat_of_nonneg hge]; ring
  have : NeZero q := ⟨by rw [Int.negSucc_eq] at hq; push_cast at hq; omega⟩
  have hqZ : (1 : ℤ) ≤ (q : ℤ) := by
    rw [Int.negSucc_eq] at hq; push_cast at hq ⊢; omega
  -- Degree bridge `(q : ℤ) = negSucc N + ((N+1)+q)`.
  have hbridge : ((q : ℕ) : ℤ) = Int.negSucc N + (((N + 1) + q : ℕ) : ℤ) := by
    push_cast [Int.negSucc_eq]; ring
  -- Commuting inflation on `A ⊗ B` past the degree-bridge `eqToHom`.
  rw [deflationCupEq_iff]
  refine ModuleCat.hom_ext (TensorProduct.ext' fun w z => ?_)
  obtain ⟨x, hx, rfl⟩ := exists_tateNegClass A N w
  obtain ⟨y, hy, rfl⟩ := exists_tateCocycleClass (Rep.quotientToInvariants B U) ((N + 1) + q) z
  -- Deflation of the first-slot Tate class, with its fibre-sum coefficient.
  obtain ⟨xbar, hxbar, hdefl, hX⟩ :=
    deflation_tateNegClass_fiberwise A U N x hx hi
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom,
    ModuleCat.hom_id]
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
  -- LHS: inflate the second slot, then apply the explicit `p ≤ -2` cup formula.
  rw [show (tateInf B U (((N + 1) + q : ℕ) : ℤ) (by omega)).hom
          (tateCocycleClass (Rep.quotientToInvariants B U) ((N + 1) + q) y hy)
        = tateCocycleClass B ((N + 1) + q) (infCochain B U ((N + 1) + q) y)
            (infCochain_isCocycle B U ((N + 1) + q) y hy)
      from tateInf_tateCocycleClass B U ((N + 1) + q) (by omega) y hy]
  rw [tateCup_explicit_pNeg A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)) N x hx q
        (infCochain B U ((N + 1) + q) y) (infCochain_isCocycle B U ((N + 1) + q) y hy)]
  -- RHS: deflate the first slot, apply the explicit cup on `G/U`, then inflate.
  rw [hdefl]
  rw [tateCup_explicit_pNeg (Rep.quotientToInvariants A U) (Rep.quotientToInvariants B U)
      (Rep.quotientToInvariants (A ⊗ B : Rep k G) U)
        (tensorCoeff A B U) N xbar hxbar q y hy]
  rw [tateInf_eqToHom_apply U (A ⊗ B : Rep k G) hbridge hqZ]
  rw [tateInf_tateCocycleClass (A ⊗ B : Rep k G) U q hqZ]
  -- The underlying cochain identity, via the commutation lemmas and the
  -- transversal cochain identity `infCochain_tateNegCupCochain`.
  have hcochain :
      groupCohomology.Phi (A ⊗ B : Rep k G) q
          (tateNegCupCochain A B (A ⊗ B : Rep k G) (𝟙 (A ⊗ B : Rep k G)) (N + 1) q
            (x : (Fin (N + 1) → G) → A)
            (groupCohomology.Psi B ((N + 1) + q) (infCochain B U ((N + 1) + q) y)))
        = infCochain (A ⊗ B : Rep k G) U q
            (groupCohomology.Phi (Rep.quotientToInvariants (A ⊗ B : Rep k G) U) q
              (tateNegCupCochain (Rep.quotientToInvariants A U) (Rep.quotientToInvariants B U)
                  (Rep.quotientToInvariants (A ⊗ B : Rep k G) U)
                (tensorCoeff A B U) (N + 1) q (xbar : (Fin (N + 1) → G ⧸ U) →
                    (Rep.quotientToInvariants A U))
                (groupCohomology.Psi (Rep.quotientToInvariants B U) ((N + 1) + q) y))) := by
    rw [Phi_infCochain,
      infCochain_tateNegCupCochain (j := N + 1) (q := q) (x := (x : (Fin (N + 1) → G) → A))
        (xbar := (xbar : (Fin (N + 1) → G ⧸ U) → (Rep.quotientToInvariants A U))) (hX := hX)
        (y := groupCohomology.Psi (Rep.quotientToInvariants B U) ((N + 1) + q) y),
      Psi_infCochain (D := B) (n := (N + 1) + q) (y := y)]
    -- the two `infCochain` degree indices `N+1+q+1` and `N+1+(q+1)` are defeq.
    rfl
  -- Transport the class along `hcochain` (the cocycle witnesses are proof-irrelevant).
  have key : ∀ (c₁ c₂ : (Fin q → G) → (A ⊗ B : Rep k G))
      (hc₁ : inhomogeneousCochains.d (A ⊗ B : Rep k G) q c₁ = 0)
      (hc₂ : inhomogeneousCochains.d (A ⊗ B : Rep k G) q c₂ = 0),
      c₁ = c₂ →
      (eqToHom (congrArg (tateCohomology (A ⊗ B : Rep k G)) hbridge)).hom
          (tateCocycleClass (A ⊗ B : Rep k G) q c₁ hc₁)
        = (eqToHom (congrArg (tateCohomology (A ⊗ B : Rep k G)) hbridge)).hom
          (tateCocycleClass (A ⊗ B : Rep k G) q c₂ hc₂) := by
    intro c₁ c₂ hc₁ hc₂ hcc; subst hcc; rfl
  exact key _ _ _ _ hcochain

/-- **Case `i = -1`** of `prop:profinite-cup-deflation-cup` (blueprint proof,
second range). Uses `Ĥ⁻¹(G,A) = {}_{N_G}A / I_G A` and that deflation in degree
`-1` is induced by the coefficient norm `N_U`; the transversal computation
`∑_{u∈U} tu·a = t·N_U a` matches the two cochains. -/
-- blueprint.tex profinite-cup:deflation-cup (prop:profinite-cup-deflation-cup), case i = -1
-- Length: necessary -- as `deflationCupEq_of_le_neg_two` for the `i = -1` cup formula (norm-kernel
-- classes); the transversal identity is `infCochain_tateNegOneCupCochain` (extracted). Direct.
theorem deflationCupEq_neg_one (i n : ℤ) (hi : i ≤ 0) (hq : 1 ≤ i + n)
    (hi1 : i = -1) : DeflationCupEq A B U i n hi hq := by
  subst hi1
  -- `hq : 1 ≤ -1 + n` forces `n ≥ 2`; write `n = m + 2` (`m : ℕ`).
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 2 : ℕ) : ℤ) := by
    refine ⟨(n - 2).toNat, ?_⟩
    have hge : (0 : ℤ) ≤ n - 2 := by omega
    push_cast [Int.toNat_of_nonneg hge]; ring
  have : NeZero (m + 2) := ⟨by omega⟩
  have : NeZero (m + 1) := ⟨by omega⟩
  have hd1 : (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by push_cast; omega
  have hbridge : ((m + 1 : ℕ) : ℤ) = (-1) + ((m + 2 : ℕ) : ℤ) := by push_cast; ring
  -- Commuting inflation on `A ⊗ B` past the degree-bridge `eqToHom` (as in `zero`).
  rw [deflationCupEq_iff]
  refine ModuleCat.hom_ext (TensorProduct.ext' fun w z => ?_)
  obtain ⟨a, ha, rfl⟩ := exists_tateNegOneClass A w
  obtain ⟨y, hy, rfl⟩ := exists_tateCocycleClass (Rep.quotientToInvariants B U) (m + 2) z
  -- Norm-kernel hypothesis for the deflated coefficient `N_U a ∈ (A^U)`.
  have ha' : (TateCohomology.normCoinvariantsToInvariants (Rep.quotientToInvariants A U)).hom
        (((Rep.coinvariantsMk k (G ⧸ U)).app (Rep.quotientToInvariants A U)).hom
            (normToInvariants A U a)) = 0 := by
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero]
    have hmem := normToInvariants_mem_normKer A U
      ⟨a, mem_normKer_of_normCoinvariants_eq_zero A a ha⟩
    rw [ContinuousCohomology.normKer, LinearMap.mem_ker] at hmem
    exact hmem
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom,
    ModuleCat.hom_id]
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
  rw [deflation_apply_negOne, deflationTateNegOne_tateNegOneClass A U a ha ha']
  rw [show (tateInf B U (((m + 2 : ℕ)) : ℤ) (by omega)).hom
          (tateCocycleClass (Rep.quotientToInvariants B U) (m + 2) y hy)
        = tateCocycleClass B (m + 2) (infCochain B U (m + 2) y)
            (infCochain_isCocycle B U (m + 2) y hy)
      from tateInf_tateCocycleClass B U (m + 2) (by omega) y hy]
  rw [tateCup_explicit_pNegOne_q_ge_two, tateCup_explicit_pNegOne_q_ge_two]
  simp only []
  rw [tateInf_eqToHom_apply U (A ⊗ B : Rep k G) hbridge hd1]
  -- Fold the fixed-layer class, inflate it, and fold the top-layer class.
  have hfold : ∀ (c : (Fin (m + 1) → G ⧸ U) → (Rep.quotientToInvariants (A ⊗ B : Rep k G) U))
      (hc : inhomogeneousCochains.d (Rep.quotientToInvariants (A ⊗ B : Rep k G) U) (m + 1) c = 0),
      (tateInf (A ⊗ B : Rep k G) U (↑(m + 1)) hd1).hom
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants (A ⊗ B : Rep k G) U)
              (m + 1)).inv.hom
            ((groupCohomology.π (Rep.quotientToInvariants (A ⊗ B : Rep k G) U) (m + 1)).hom
              (groupCohomology.cocyclesMk c hc)))
        = tateCocycleClass (A ⊗ B : Rep k G) (m + 1) (infCochain (A ⊗ B : Rep k G) U (m + 1) c)
            (infCochain_isCocycle (A ⊗ B : Rep k G) U (m + 1) c hc) :=
    fun c hc => tateInf_tateCocycleClass (A ⊗ B : Rep k G) U (m + 1) hd1 c hc
  have hfoldL : ∀ (c : (Fin (m + 1) → G) → (A ⊗ B : Rep k G))
      (hc : inhomogeneousCochains.d (A ⊗ B : Rep k G) (m + 1) c = 0),
      (tateCohomologyIsoGroupCohomology (A ⊗ B : Rep k G) (m + 1)).inv.hom
          ((groupCohomology.π (A ⊗ B : Rep k G) (m + 1)).hom (groupCohomology.cocyclesMk c hc))
        = tateCocycleClass (A ⊗ B : Rep k G) (m + 1) c hc := fun _ _ => rfl
  congr 1
  rw [hfold, hfoldL]
  -- Reduce to the underlying `G`-cochain equality (the transversal identity).
  simp only [infCochain_tateNegOneCupCochain A B U m a ha y]

/-!
## The profinite pairing (`cor:profinite-cup-pairing`)

We now pass `prop:profinite-cup-deflation-cup` (`tateCup_deflation_cup`) to the
limit over open normal subgroups, for a **profinite** group `G`. This is the
cup-product pairing

`Ĥⁱ(G, A) × H^{q-i}(G, B) → H^q(G, A ⊗ B)` (resp. `→ H^q(G, C)` for a pairing
`φ : A ⊗ B → C`),  `i ≤ 0`, `q ≥ 1`,

obtained as the limit of the finite-layer pairings. Following the blueprint we
parametrise by the two independent integers `i` (Tate, `≤ 0`) and `m := q - i`
(`≥ 1`), so the output degree is `q = i + m`.

Because "limit of the finite-layer pairings" is a *construction*, we state it —
faithfully — as the **existence of a morphism together with its characterizing
finite-layer compatibility**: on the negative Tate factor the profinite object is
the deflation limit, projected by `tateProfiniteπ`; on the positive factors it is
the inflation colimit (`profinite-cohom:colim` = continuous cohomology), whose
coprojections are `tateProfiniteι` below. The characterizing identity is the
profinite reflection of `x ∪ y = inf(x_U ∪ y_U)`: the pairing precomposed with a
level-`U` coprojection on the positive factor equals the level-`U` cup product
(`tateCup`) precomposed with the limit projection on the Tate factor and
postcomposed with the level-`U` coprojection into the target. This pins the
morphism down; bare existence would be trivially satisfied by the zero map. -/

-- `respectTransparency.types`: upstream seam. Unfolding `tateCohomologyIsoNormQuotient` /
-- `tateCohomologyZeroIso` exposes `homologyIsoSc'` on `(tateComplex A).homology 0`, which is the
-- declared `tateCohomology A 0 = (tateCohomologyFunctor 0).obj A` only by unfolding Mathlib's
-- plain `def tateCohomologyFunctor` (no `obj` API upstream); the later chase crosses Mathlib's
-- `ofHasKernelOfHasCokernel` / `moduleCatLeftHomologyData` carriers the same way.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Morphism-level presentation compatibility** (the residual core of
`tateH0Class_eq_tateZeroπ`).  The `H⁰ ↠ Ĥ⁰` surjection of the *cokernel*
presentation (`TateCohomology.tateH0ToTateZero`, from
`tateCohomologyIsoNormQuotient`), followed by the *submodule-quotient* presentation
iso (`tateCohomologyZeroIso`), equals `H⁰ ≅ A^G` (`H0Iso`) followed by the plain
quotient projection `A^G ↠ A^G/N_G A`.  Both `tateCohomologyIsoNormQuotient` and
`tateCohomologyZeroIso` begin with the *shared* factor
`(tateComplex A).homologyIsoSc' (-1) 0 1`, so this reduces to the agreement of the
remaining factors on the class of a degree-`0` cycle. -/
-- blueprint.tex profinite-cohom:deflation (ii): Ĥ⁰(G,A) ≅ A^G/N_G A presentation compat
-- Length: necessary -- a diagram chase through the five factors of `tateCohomologyIsoNormQuotient`
-- and the three of `tateCohomologyZeroIso`; each step is a named factor lemma. A shorter route
-- needs a common presentation of the two isos upstream; not circular.
theorem tateH0ToTateZero_comp_tateCohomologyZeroIso_hom (A : Rep k G) :
    TateCohomology.tateH0ToTateZero A ≫ (tateCohomologyZeroIso A).hom =
      (groupCohomology.H0Iso A).hom ≫
        ModuleCat.ofHom (Submodule.mkQ (normSubmodule A)) := by
  -- Diagram chase through the now-public degree-`0` factors of
  -- `tateCohomologyIsoNormQuotient` (`tateSC0`, `tateAlpha0`, `tateKer0Iso`,
  -- `tateW0`, `cokernelTateToNorm0`) and the factors of `tateCohomologyZeroIso`
  -- (`tateComplexScZeroIso`, `moduleCatHomologyIso`, the quotient equiv).  After
  -- cancelling the shared `homologyIsoSc'` factor the remaining `homologyπ`/
  -- `homologyIsoCokernelLift`/`moduleCatHomologyIso` maps must be matched on the
  -- class of the cycle represented by an invariant.
  rw [TateCohomology.tateH0ToTateZero, TateCohomology.tateCohomologyIsoNormQuotient,
    tateCohomologyZeroIso]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [TateCohomology.cokernelTateToNorm0]
  simp only [TateCohomology.tateH0Norm, Iso.trans_hom, cokernelEpiComp_hom, cokernelEpiComp_inv,
    cokernel.mapIso_hom, cokernel.mapIso_inv, Category.assoc,
    cokernel.map, cokernel.π_desc_assoc]
  -- The cokernel-presentation (`P`) factors have fully collapsed: the leading
  -- `H0Iso.hom` now matches on both sides.  Cancel it, leaving the residual
  -- comparison of the two degree-`0` homology presentations on the invariants.
  rw [Iso.cancel_iso_hom_left]
  -- Residual (`G2`): `(tateKer0Iso A).inv ≫ cokernel.π (kernel.lift …) ≫
  --   homologyIsoCokernelLift.inv ≫ (homologyMapIso tateComplexScZeroIso).hom ≫
  --   moduleCatHomologyIso.hom ≫ (quotEquiv).symm.hom = mkQ`.
  -- The composite of the first four factors is the recasting `A^G ≃ ker d₀₁`
  -- (`LinearEquiv.ofEq`); after that the two quotient projections compose to `mkQ`.
  have hP : (tateKer0Iso A).inv ≫
        (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (tateSC0 A)).cyclesIso.inv ≫
        ShortComplex.cyclesMap (tateComplexScZeroIso A).hom ≫
        (normShortComplexZero A).moduleCatCyclesIso.hom
      = ModuleCat.ofHom (LinearEquiv.ofEq A.ρ.invariants ((groupCohomology.d₀₁ A).hom.ker)
          (invariants_eq_ker_d₀₁ A)).toLinearMap := by
    -- Cancel the (mono) kernel inclusion of `normShortComplexZero A`.
    rw [← cancel_mono (normShortComplexZero A).moduleCatLeftHomologyData.i]
    -- LHS: use `moduleCatCyclesIso.hom ≫ i = iCycles`, then `cyclesMap`/`cyclesIso`
    -- naturality to peel down to the kernel inclusion of `tateSC0 A`.
    simp only [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i,
      tateComplexScZeroIso, ShortComplex.isoMk_hom_τ₂, Category.assoc]
    -- `hci` is stated in the goal's spelling: the goal composes `cyclesIso.inv` after
    -- `(tateKer0Iso A).inv : _ ⟶ kernel (tateSC0 A).g`, i.e. at the object `kernel _`, whereas
    -- Mathlib's `cyclesIso_inv_comp_iCycles` composes it at `(ofHasKernelOfHasCokernel _).K`
    -- (equal to `kernel _` only by unfolding Mathlib's `ofHasKernelOfHasCokernel`). With the
    -- whole prefix and suffix fixed, plain `rw [hci]` matches syntactically.
    have hci : (tateKer0Iso A).inv ≫
        (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (tateSC0 A)).cyclesIso.inv ≫
        (tateSC0 A).iCycles ≫ (groupCohomology.cochainsIso₀ A).hom =
          (tateKer0Iso A).inv ≫ kernel.ι (tateSC0 A).g ≫ (groupCohomology.cochainsIso₀ A).hom :=
      (tateKer0Iso A).inv ≫= (reassoc_of% (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
          (tateSC0 A)).cyclesIso_inv_comp_iCycles) _
    rw [hci, ← TateCohomology.tateKer0Iso_hom_subtype, Iso.inv_hom_id_assoc]
    -- RHS: the recasting followed by the kernel inclusion is `A^G ↪ A.V`.
    apply ModuleCat.hom_ext; ext x; rfl
  -- Rewrite the homology-API tail down to concrete quotient maps.
  rw [ShortComplex.homologyIsoCokernelLift, ShortComplex.leftHomologyIsoCokernelLift]
  simp only [Iso.trans_inv, Iso.symm_inv, ShortComplex.homologyMapIso_hom, Category.assoc]
  rw [show cokernel.π (kernel.lift (tateSC0 A).g (tateSC0 A).f (tateSC0 A).zero)
        = (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (tateSC0 A)).π from rfl]
  -- The goal composes `(ofHasKernelOfHasCokernel _).π` at the object `kernel _` (the codomain
  -- of `(tateKer0Iso A).inv`), which is its domain `.K` only by unfolding Mathlib's
  -- `ofHasKernelOfHasCokernel`; no pattern with a metavariable tail matches it at `.implicit`.
  -- `hπ` packages Mathlib's `π_comp_leftHomologyIso_inv` and `homologyπ_comp_leftHomologyIso_inv`
  -- with the `(tateKer0Iso A).inv` prefix, so its left side is the goal's own spelling; it is
  -- applied by `Eq.trans` (this step also elaborates with the `.types` flag switched back on, and
  -- under `with_implicit`).
  have hπ : ∀ {Z : ModuleCat k} (r : (tateSC0 A).homology ⟶ Z),
      (tateKer0Iso A).inv ≫ (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (tateSC0 A)).π ≫
        (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (tateSC0 A)).leftHomologyIso.inv ≫
          (tateSC0 A).leftHomologyIso.hom ≫ r =
      (tateKer0Iso A).inv ≫
        (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (tateSC0 A)).cyclesIso.inv ≫
          (tateSC0 A).homologyπ ≫ r := fun r =>
    (tateKer0Iso A).inv ≫= ((reassoc_of% (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel
        (tateSC0 A)).π_comp_leftHomologyIso_inv) _).trans
      ((ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (tateSC0 A)).cyclesIso.inv ≫= by
        rw [← ShortComplex.homologyπ_comp_leftHomologyIso_inv_assoc, Iso.inv_hom_id_assoc])
  refine (hπ _).trans ?_
  rw [ShortComplex.homologyπ_naturality_assoc, ShortComplex.π_moduleCatCyclesIso_hom_assoc]
  -- `erw`: Mathlib's `π_moduleCatCyclesIso_hom` leaves `moduleCatLeftHomologyData.π` (codomain
  -- `.H`) composed with the quotient equivalence on `ker d₀₁ ⧸ range` (equal to `.H` only by
  -- unfolding Mathlib's `moduleCatLeftHomologyData`), and every junction of the `hP` prefix is
  -- likewise spelled two ways (`kernel _` vs `.K`, `.K` vs `↧ker`), so `rw` misses `hP`.
  -- Closing the tail first (`π ≫ e = ofHom _`) and reassociating by fully explicit
  -- `← Category.assoc` still fails to match with the `.types` flag on; see the `erw=` annotation.
  erw [reassoc_of% hP]
  -- Now both projections compose to `mkQ`.
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- **Bridge (degree 0): the invariant class agrees with the norm-quotient
surjection.** For finite `G`, the Tate `Ĥ⁰` class of an invariant `x ∈ A^G`
(`groupCohomology.tateH0Class`, built from `groupCohomology.H0Iso` and
`TateCohomology.tateH0ToTateZero`, i.e. the cokernel presentation
`tateCohomologyIsoNormQuotient`) coincides with the canonical surjection
`ContinuousCohomology.tateZeroπ : A^G ↠ Ĥ⁰(G,A)` (built from the submodule
quotient presentation `tateCohomologyZeroIso`). Both degree-`0` presentations are
the blueprint identification `Ĥ⁰(G,A) ≅ A^G / N_G A`
(`foundations:tate-def` / `profinite-cohom:deflation` (ii)), so the two class
constructions agree. This presentation-compatibility is the reusable content that
lets the class-form degree-`0` deflation identity be assembled from the
morphism-level `tateZeroπ_comp_deflationTateZero`. -/
-- blueprint.tex profinite-cohom:deflation (ii): Ĥ⁰(G,A) ≅ A^G/N_G A presentation compat
-- (cup:tate-explicit p = 0 ↔ tateZeroπ)
theorem tateH0Class_eq_tateZeroπ (A : Rep k G) (x : A.ρ.invariants) :
    tateH0Class A x = (tateZeroπ A).hom x := by
  -- Both classes live in `Ĥ⁰(G,A)`; compare them after applying the (iso, hence
  -- injective) submodule-quotient presentation `tateCohomologyZeroIso`.
  have hinj : Function.Injective (tateCohomologyZeroIso A).hom.hom :=
    (ConcreteCategory.bijective_of_isIso (tateCohomologyZeroIso A).hom).1
  apply hinj
  -- Right side: `tateZeroπ` is `mkQ` followed by `tateCohomologyZeroIso.inv`, so the
  -- presentation iso sends it back to the plain quotient class `mkQ x` (public
  -- compatibility `tateZeroπ_comp_tateCohomologyZeroIso_hom`).
  have h := congrArg (fun m : ModuleCat.of k A.ρ.invariants ⟶ _ => m.hom x)
    (tateZeroπ_comp_tateCohomologyZeroIso_hom A)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h
  rw [h]
  -- Left side: reduce to the morphism-level compatibility applied to the invariant
  -- `x`, transported along `H0Iso` (whose `inv` builds `tateH0Class`).
  have key := congrArg
    (fun m : groupCohomology.H0 A ⟶ ModuleCat.of k (A.ρ.invariants ⧸ normSubmodule A) =>
      m.hom ((groupCohomology.H0Iso A).inv.hom x))
    (tateH0ToTateZero_comp_tateCohomologyZeroIso_hom A)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at key
  rw [show tateH0Class A x
        = (TateCohomology.tateH0ToTateZero A).hom ((groupCohomology.H0Iso A).inv.hom x)
      from rfl, key]
  simp

/-- **Degree-`0` deflation on the invariant-represented Tate class**
(`profinite-cohom:deflation` clause (ii), class form; blueprint
`cup:tate-explicit`, `p = 0`). For finite `G` and `U ⊴ G`, the degree-`0`
deflation sends the class of an invariant `x ∈ A^G` to the class of the *same*
underlying vector, now viewed in `(A^U)^{G/U}` via the identity
`A^G ↪ (A^U)^{G/U}` (`invariantsInclToFixed`). This is the element-level
statement that deflation in degree `0` is induced by the identity on `A^G`. -/
-- blueprint.tex profinite-cohom:deflation (ii) (class form, p = 0 of cup:tate-explicit)
theorem deflation_tateH0Class (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite U]
    (x : A.ρ.invariants) :
    (deflation A U 0 (le_refl 0)).hom (tateH0Class A x)
      = tateH0Class (Rep.quotientToInvariants A U) (invariantsInclToFixed A U x) := by
  rw [tateH0Class_eq_tateZeroπ, tateH0Class_eq_tateZeroπ, deflation_apply_zero]
  have h := congrArg (fun m : ModuleCat.of k A.ρ.invariants ⟶ _ => m.hom x)
    (tateZeroπ_comp_deflationTateZero A U)
  simpa using h

/-- **Case `i = 0`** of `prop:profinite-cup-deflation-cup` (blueprint proof, third
range). Uses `Ĥ⁰(G,A) = Aᴳ / N_G A` and that deflation in degree `0` is induced by
the identity `Aᴳ ↪ (A^U)^{G/U} = Aᴳ`; the top cochain is literally the inflation
of the bottom one. -/
-- blueprint.tex profinite-cup:deflation-cup (prop:profinite-cup-deflation-cup), case i = 0
-- Length: necessary -- the `i = 0` case of the deflation-cup square: fold classes, inflate, reduce
-- to the cochain equality; the class lemmas (`H0Iso_inv_tateH0Norm_apply`) are extracted. Direct.
theorem deflationCupEq_zero (i n : ℤ) (hi : i ≤ 0) (hq : 1 ≤ i + n)
    (hi0 : i = 0) : DeflationCupEq A B U i n hi hq := by
  subst hi0
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) :=
    ⟨n.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hm1 : NeZero m := ⟨by rintro rfl; norm_num at hq⟩
  have : NeZero (0 + m) := by rw [Nat.zero_add]; infer_instance
  have hd0m : (1 : ℤ) ≤ ((0 + m : ℕ) : ℤ) := by
    have := (NeZero.ne m); omega
  rw [deflationCupEq_iff]
  refine ModuleCat.hom_ext (TensorProduct.ext' fun w z => ?_)
  obtain ⟨x, rfl⟩ := exists_tateH0Class A w
  obtain ⟨y, hy, rfl⟩ := exists_tateCocycleClass (Rep.quotientToInvariants B U) m z
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom,
    ModuleCat.hom_id]
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply]
  rw [deflation_tateH0Class]
  rw [show (tateInf B U (↑m : ℤ) (by omega)).hom (tateCocycleClass
      (Rep.quotientToInvariants B U) m y hy)
        = tateCocycleClass B m (infCochain B U m y) (infCochain_isCocycle B U m y hy)
      from tateInf_tateCocycleClass B U m (by omega) y hy]
  rw [tateCup_explicit_p0, tateCup_explicit_p0]
  simp only []
  rw [tateInf_eqToHom_apply U (A ⊗ B : Rep k G)
    (by push_cast; ring : ((0 + m : ℕ) : ℤ) = 0 + ↑m) hd0m]
  -- Fold the fixed-layer class and inflate it, and fold the top-layer class.
  have hfold : ∀ (c : (Fin (0 + m) → G ⧸ U) → (Rep.quotientToInvariants (A ⊗ B : Rep k G) U))
      (hc : inhomogeneousCochains.d (Rep.quotientToInvariants (A ⊗ B : Rep k G) U) (0 + m) c = 0),
      (tateInf (A ⊗ B : Rep k G) U (↑(0 + m)) hd0m).hom
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants (A ⊗ B : Rep k G) U)
              (0 + m)).inv.hom
            ((groupCohomology.π (Rep.quotientToInvariants (A ⊗ B : Rep k G) U) (0 + m)).hom
              (groupCohomology.cocyclesMk c hc)))
        = tateCocycleClass (A ⊗ B : Rep k G) (0 + m) (infCochain (A ⊗ B : Rep k G) U (0 + m) c)
            (infCochain_isCocycle (A ⊗ B : Rep k G) U (0 + m) c hc) :=
    fun c hc => tateInf_tateCocycleClass (A ⊗ B : Rep k G) U (0 + m) hd0m c hc
  have hfoldL : ∀ (c : (Fin (0 + m) → G) → (A ⊗ B : Rep k G))
      (hc : inhomogeneousCochains.d (A ⊗ B : Rep k G) (0 + m) c = 0),
      (tateCohomologyIsoGroupCohomology (A ⊗ B : Rep k G) (0 + m)).inv.hom
          ((groupCohomology.π (A ⊗ B : Rep k G) (0 + m)).hom (groupCohomology.cocyclesMk c hc))
        = tateCocycleClass (A ⊗ B : Rep k G) (0 + m) c hc := fun _ _ => rfl
  congr 1
  rw [hfold, hfoldL]
  -- Reduce to the underlying cochain equality; the two `G`-cochains coincide
  -- (identity pairing inflation vs. `tensorCoeff` bottom cup, both
  -- `σ ↦ x ⊗ y(σ mod U)`).
  refine groupCohomology.tateCocycleClass_congr_of_eq _ _ _ _ _ _ (funext fun g => ?_)
  have hp : ∀ {H : Type u} [Group H] (h : Fin (0 + m) → H), groupCohomology.cupPrefix 0 m h = 1 :=
    fun h => by simp [groupCohomology.cupPrefix]
  have hincl : (((invariantsInclToFixed A U x : (Rep.quotientToInvariants A U).ρ.invariants) :
      Rep.quotientToInvariants A U) : A.V) = (x : A.V) := rfl
  rw [infCochain, cupCochain_apply, cupCochain_apply, infCochain, hp, hp, map_one, map_one,
    Module.End.one_apply, Module.End.one_apply, Rep.hom_id, Representation.IntertwiningMap.id_apply,
    ofHom_quotientToInvariants_lift_apply, ofHom_quotientToInvariants_lift_apply,
    tensorCoeff_hom_apply_tmul, hincl]

/-- **The deflation–cup square** (`prop:profinite-cup-deflation-cup`), assembled
from the three degree ranges of the blueprint proof. -/
-- blueprint.tex profinite-cup:deflation-cup (prop:profinite-cup-deflation-cup)
theorem tateCup_deflation_cup (i n : ℤ) (hi : i ≤ 0) (hq : 1 ≤ i + n) :
    MonoidalCategory.tensorHom (𝟙 (tateCohomology A i)) (tateInf B U n (by omega)) ≫
        tateCup A B (A ⊗ B) (𝟙 (A ⊗ B)) i n =
      MonoidalCategory.tensorHom (deflation A U i hi)
          (𝟙 (tateCohomology (Rep.quotientToInvariants B U) n)) ≫
        tateCup (Rep.quotientToInvariants A U) (Rep.quotientToInvariants B U)
            (Rep.quotientToInvariants (A ⊗ B : Rep k G) U)
            (tensorCoeff A B U) i n ≫
          tateInf (A ⊗ B : Rep k G) U (i + n) hq := by
  -- `i ≤ 0` splits (over `ℤ`) into `i = 0`, `i = -1`, `i ≤ -2`.
  rw [← deflationCupEq_iff]
  rcases lt_trichotomy i (-1) with h | h | h
  · exact deflationCupEq_of_le_neg_two A B U i n hi hq (by omega)
  · exact deflationCupEq_neg_one A B U i n hi hq h
  · exact deflationCupEq_zero A B U i n hi hq (by omega)

section Profinite

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A B : Rep k G)

/-- **Positive-degree coprojection** into the profinite Tate object
`Ĥⁿ(G, A) = Hⁿ(G, A)`, `n ≥ 1`: the coprojection
`Hⁿ(G/U, A^U) ⟶ Hⁿ(G, A)` of the inflation colimit `finiteLayerSystem`
(`profinite-cohom:colim`). Dual to the limit projection
`ContinuousCohomology.tateProfiniteπ` on the `i ≤ 0` (deflation-limit)
branch. This is the arrow denoted `inf` (inflation from a finite layer) in the
blueprint construction of `cor:profinite-cup-pairing`. -/
-- blueprint.tex profinite-cohom:colim (inflation colimit coprojection `Hⁿ(G/U,A^U) → Hⁿ(G,A)`)
@[implicit_reducible]
noncomputable def tateProfiniteι (n : ℤ) (hn : ¬ n ≤ 0) (U : OpenNormalSubgroup G) :
    groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) n.toNat ⟶ tateProfinite A n :=
  colimit.ι (finiteLayerSystem A n.toNat) (Opposite.op U) ≫
    eqToHom (tateProfinite_of_pos A n hn).symm

/-- **Finite-layer pairing** at an open normal subgroup `U` (`i ≤ 0`, `m ≥ 1`,
`i + m ≥ 1`), for a pairing `φ : A ⊗ B ⟶ C`:

`Ĥⁱ(G/U, A^U) ⊗ H^m(G/U, B^U) ⟶ H^{i+m}(G/U, C^U)`,

the finite-layer Tate cup product `tateCup` on the finite group `G/U` through the
coefficient map `A^U ⊗ B^U → (A ⊗ B)^U → C^U` (`tensorCoeff` followed by the
induced map on invariants `fixedRepMap φ`), read on the positive factors through
the comparison isomorphism `Ĥ = H` in degrees `≥ 1`
(`tateCohomologyIsoGroupCohomology`). This is `x_U ∪ y_U` of the blueprint. -/
-- blueprint.tex profinite-cup:deflation-cup (finite-layer cup `x_U ∪ y_U`,
-- cor:profinite-cup-pairing)
@[implicit_reducible]
noncomputable def profiniteLayerCup (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (i m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ i + m) (U : OpenNormalSubgroup G) :
    tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) i ⊗
        groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat ⟶
      groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) (i + m).toNat := by
  haveI : NeZero m.toNat := ⟨by omega⟩
  haveI : NeZero (i + m).toNat := ⟨by omega⟩
  haveI : (U : Subgroup G).Normal := U.isNormal'
  exact
    MonoidalCategory.tensorHom (𝟙 (tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) i))
        ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B
            (U : Subgroup G)) m.toNat).inv ≫
          eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
      tateCup (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants B
          (U : Subgroup G))
          (Rep.quotientToInvariants C (U : Subgroup G))
          (tensorCoeff A B (U : Subgroup G) ≫ fixedRepMap (A ⊗ B) C φ (U : Subgroup G)) i m ≫
        eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i + m)]) ≫
          (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (U : Subgroup G))
              (i + m).toNat).hom

omit [TotallyDisconnectedSpace G] in
/-- **Functoriality split of `profiniteLayerCup`** (`cup:tate`(i) functoriality,
as invoked in the blueprint proof of `prop:profinite-cup-deflation-cup`). The
finite-layer pairing at level `V`, whose coefficient map is
`tensorCoeff ≫ fixedRepMap φ`, factors as the *identity-pairing* finite-layer
cup (coefficient `tensorCoeff : A^V ⊗ B^V → (A ⊗ B)^V`) followed by the induced
Tate map on the pairing `fixedRepMap (A ⊗ B) C φ V : (A ⊗ B)^V → C^V`.

This is the step that reduces the general-`φ` deflation–cup square to the
identity-pairing case `tateCup_deflation_cup`. -/
-- blueprint.tex profinite-cup:deflation-cup (cup:tate(i) functoriality split)
theorem profiniteLayerCup_eq_map (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (i m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ i + m) (V : OpenNormalSubgroup G)
    [NeZero m.toNat] [NeZero (i + m).toNat] :
    profiniteLayerCup A B C φ i m hm hq V =
      MonoidalCategory.tensorHom
          (𝟙 (tateCohomology (Rep.quotientToInvariants A (V : Subgroup G)) i))
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B
              (V : Subgroup G)) m.toNat).inv ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
        tateCup (Rep.quotientToInvariants A (V : Subgroup G)) (Rep.quotientToInvariants B
            (V : Subgroup G))
            (Rep.quotientToInvariants (A ⊗ B : Rep k G) (V : Subgroup G))
            (tensorCoeff A B (V : Subgroup G)) i m ≫
          (tateCohomologyFunctor (i + m)).map
              (fixedRepMap (A ⊗ B) C φ (V : Subgroup G)) ≫
          eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ i + m)]) ≫
            (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (V : Subgroup G))
                (i + m).toNat).hom := by
  have hfun := (tateCup_isTateCup (k := k) (G := G ⧸ (V : Subgroup G))).functorial
    (𝟙 (Rep.quotientToInvariants A (V : Subgroup G))) (𝟙 (Rep.quotientToInvariants B
        (V : Subgroup G)))
    (fixedRepMap (A ⊗ B) C φ (V : Subgroup G))
    (tensorCoeff A B (V : Subgroup G))
    (tensorCoeff A B (V : Subgroup G) ≫ fixedRepMap (A ⊗ B) C φ (V : Subgroup G))
    (by simp) i m
  have hid : MonoidalCategory.tensorHom
      ((tateCohomologyFunctor i).map (𝟙 (Rep.quotientToInvariants A (V : Subgroup G))))
      ((tateCohomologyFunctor m).map (𝟙 (Rep.quotientToInvariants B (V : Subgroup G))))
      = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      MonoidalCategory.id_tensorHom_id]
  rw [hid, Category.id_comp] at hfun
  rw [profiniteLayerCup, hfun]
  simp only [Category.assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Group-hom compatibility for the third-isomorphism inflation bridge.**
For normal `W ≤ U ⊴ G`, the third-isomorphism iso
`e = QuotientGroup.quotientQuotientEquivQuotient W U`
(`(G/W)/(U/W) ≃* G/U`) satisfies
`e.symm ∘ (G/W ↠ G/U) = (G/W ↠ (G/W)/(U/W))`, i.e. the layer quotient map
`QuotientGroup.map W U id` composed with the third-iso identification is the
canonical projection to the layer subgroup `quotOfQuot W U = U/W`. -/
-- blueprint.tex foundations:inf (Def. 1.15) — third-iso quotient-map compatibility
theorem infTransEquivSymm_comp_quotientMap {W U : Subgroup G} [W.Normal] [U.Normal]
    (hWU : W ≤ U) :
    (QuotientGroup.quotientQuotientEquivQuotient W U hWU).symm.toMonoidHom.comp
        (QuotientGroup.map W U (MonoidHom.id G) (by simpa using hWU))
      = QuotientGroup.mk' (quotOfQuot W U) := by
  have h1 : (QuotientGroup.map W U (MonoidHom.id G) (by simpa using hWU)).comp
      (QuotientGroup.mk' W) = QuotientGroup.mk' U := quotientMap_comp_mk' hWU
  have h2 : (QuotientGroup.mk' (quotOfQuot W U)).comp (QuotientGroup.mk' W)
      = (QuotientGroup.quotientQuotientEquivQuotient W U hWU).symm.toMonoidHom.comp
          (QuotientGroup.mk' U) := by
    rw [← infTransEquiv_comp_mk'_mk' W U hWU]; ext x; simp
  refine (MonoidHom.cancel_right (QuotientGroup.mk'_surjective W)).mp ?_
  rw [MonoidHom.comp_assoc, h1, h2]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The `groupCohomology.map`-level inflation bridge through the
third-isomorphism transport** (`prop:profinite-cup-deflation-cup`; the
`groupCohomology.map` naturality square along the third-iso quotient maps).

For a discrete `G`-module `M` and open normal `W ≤ U`, the finite-layer
inflation `inflationMap (A := M) hWU N : Hⁿ(G/U, M^U) → Hⁿ(G/W, M^W)`
precomposed with the third-isomorphism transport
`groupCohomology.map e.symm (infTransCoeffIso M W U).hom`
(identifying `Hⁿ((G/W)/(U/W), (M^W)^{U/W}) ≅ Hⁿ(G/U, M^U)`) equals the
inflation `inf` inside the *finite* group `G/W` for its normal subgroup
`U/W = quotOfQuot W U`. This is the ordinary-cohomology core of the
positive-factor/target bridge for `profiniteLayerCup_deflation_square`. -/
-- blueprint.tex profinite-cup:deflation-cup / foundations:inf (Def. 1.15)
theorem map_infTransCoeffIso_comp_inflationMap (M : Rep k G) {W U : Subgroup G}
    [W.Normal] [U.Normal] (hWU : W ≤ U) (N : ℕ) :
    groupCohomology.map (QuotientGroup.quotientQuotientEquivQuotient W U hWU).symm.toMonoidHom
          (infTransCoeffIso M W U hWU).hom N
        ≫ inflationMap (A := M) hWU N
      = TateCohomology.inf (Rep.quotientToInvariants M W) (quotOfQuot W U) N := by
  rw [inflationMap, TateCohomology.inf, ← groupCohomology.map_comp]
  exact groupCohomology.map_congr (infTransEquivSymm_comp_quotientMap hWU) (by ext x; rfl) N

omit [TotallyDisconnectedSpace G] in
/-- **Tate-level positive-factor/target bridge** for
`profiniteLayerCup_deflation_square` (blueprint `prop:profinite-cup-deflation-cup`
/ `cor:profinite-cup-pairing`). For open normal `W ≤ U` of a profinite `G`, a
discrete `G`-module `M`, and `n ≥ 1`, the finite-layer Tate inflation
`tateInf (Rep.quotientToInvariants M W) (U/W) n` on the finite group `G/W` (with normal subgroup
`U/W = quotOfQuot W U`) is, through the third-isomorphism Tate transport
`tateCohomologyIsoOfCompatiblePair (QuotientGroup.quotientQuotientEquivQuotient W U).symm
(infTransCoeffIso M W U)`
and the positive-degree comparison isos `tateCohomologyIsoGroupCohomology`,
exactly the finite-layer inflation
`inflationMap (A := M) hWU n : Hⁿ(G/U, M^U) → Hⁿ(G/W, M^W)`.

Applied to `M := B` in degree `m` this is the positive `B`-factor bridge, and to
`M := C` in degree `i + m` the target bridge, of the deflation–cup square. The
transport iso is the same one used by `tateProfiniteTransition` on the negative
factor. -/
-- blueprint.tex profinite-cup:deflation-cup / profinite-cup:pairing (positive-factor bridge)
theorem tateInf_layer_eq_inflationMap (M : Rep k G) {W U : OpenNormalSubgroup G}
    (hWU : (W : Subgroup G) ≤ (U : Subgroup G)) (n : ℤ) (hn : 1 ≤ n) [NeZero n.toNat] :
    tateInf (Rep.quotientToInvariants M (W : Subgroup G)) (quotOfQuot (W : Subgroup G)
        (U : Subgroup G)) n hn
      = eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)]) ≫
        (tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (U : Subgroup G) hWU).symm
            (infTransCoeffIso M (W : Subgroup G) (U : Subgroup G) hWU) (n.toNat : ℤ)).hom ≫
        (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants M
            (U : Subgroup G)) n.toNat).hom ≫
        inflationMap (A := M) hWU n.toNat ≫
        (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants M
            (W : Subgroup G)) n.toNat).inv ≫
        eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)]) := by
  have : (W : Subgroup G).Normal := W.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  rw [tateInf, ← map_infTransCoeffIso_comp_inflationMap M hWU n.toNat]
  simp only [Category.assoc]
  rw [← reassoc_of% (tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupCohomology
      (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (U : Subgroup G) hWU).symm
      (infTransCoeffIso M (W : Subgroup G) (U : Subgroup G) hWU) n.toNat)]

omit [TotallyDisconnectedSpace G] in
/-- **Bridge (B1): top `W`-cup, identity-target vs `tensorCoeff` cup.**
For open normal `W` of a profinite `G`, the top finite-layer Tate cup (on the
finite group `G/W`) with coefficient map `tensorCoeff A B W : A^W ⊗ B^W → (A⊗B)^W`
factors as the *identity-target* engine cup (into the raw tensor `A^W ⊗ B^W`,
pairing `𝟙`) followed by the induced Tate map on `tensorCoeff A B W`. This is an
instance of `cup:tate`(i) coefficient functoriality (`tateCup_isTateCup.functorial`)
with `fA = 𝟙`, `fB = 𝟙`, `fC = tensorCoeff A B W`, exactly as in
`profiniteLayerCup_eq_map`. It is the coefficient-functoriality bridge feeding the
assembly of the identity-pairing deflation–cup core. -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing, B1 top-cup coeff bridge)
theorem tateCup_tensorCoeff_eq_id_map (i m : ℤ)
    {W : OpenNormalSubgroup G} [Subgroup.Normal (W : Subgroup G)] :
    tateCup (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants B
        (W : Subgroup G))
        (Rep.quotientToInvariants (A ⊗ B : Rep k G) (W : Subgroup G))
            (tensorCoeff A B (W : Subgroup G)) i m
      = tateCup (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants B
          (W : Subgroup G))
            (Rep.quotientToInvariants A (W : Subgroup G) ⊗ Rep.quotientToInvariants B
                (W : Subgroup G)) (𝟙 _) i m ≫
          (tateCohomologyFunctor (i + m)).map (tensorCoeff A B (W : Subgroup G)) := by
  have hfun := (tateCup_isTateCup (k := k) (G := G ⧸ (W : Subgroup G))).functorial
    (𝟙 (Rep.quotientToInvariants A (W : Subgroup G))) (𝟙 (Rep.quotientToInvariants B
        (W : Subgroup G)))
    (tensorCoeff A B (W : Subgroup G))
    (𝟙 (Rep.quotientToInvariants A (W : Subgroup G) ⊗ Rep.quotientToInvariants B (W : Subgroup G)))
    (tensorCoeff A B (W : Subgroup G))
    (by simp) i m
  have hid : MonoidalCategory.tensorHom
      ((tateCohomologyFunctor i).map (𝟙 (Rep.quotientToInvariants A (W : Subgroup G))))
      ((tateCohomologyFunctor m).map (𝟙 (Rep.quotientToInvariants B (W : Subgroup G))))
      = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      MonoidalCategory.id_tensorHom_id]
  rw [hid, Category.id_comp] at hfun
  exact hfun

set_option backward.isDefEq.respectTransparency false in
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Coefficient-compatibility for the identity-pairing deflation-cup square.**
The single genuinely-new algebraic fact feeding `groupCohomology.tateCup_compatiblePair`
in the identity-pairing (`C := A ⊗ B`, `φ := 𝟙`) case of
`profiniteLayerCup_deflation_square_id`. With
`e := (QuotientGroup.quotientQuotientEquivQuotient W U).symm`
(so `H₁ = G/U`, `H₂ = (G/W)/P`, `P := quotOfQuot W U`), the coefficient isos
`φ_(M) := infTransCoeffIso M W U hWU` (identity on underlying vectors), and the
`(G/W)/P`-pairing `φ := tensorCoeff (A^W) (B^W) P ≫ P-invariants of
tensorCoeff A B W`, this is precisely the `hφ` hypothesis of
`tateCup_compatiblePair`: cupping the coefficient isos and then applying the
`G/U`-pairing `tensorCoeff A B U` agrees with restricting the `(G/W)/P`-pairing
and then applying `φ_(A⊗B)`.

Both sides send `x ⊗ₜ y ↦ x.1.1 ⊗ₜ y.1.1` into the underlying `A.V ⊗ B.V` of
`(A⊗B)^U`, because `infTransCoeffLinearEquiv` is the identity on vectors and
`cupCoeff`/`tensorCoeff` are identity-on-vectors on pure tensors; the equality
is closed by `Rep.hom_ext` + `TensorProduct.ext'` and `rfl`. -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing, id-pairing coeff compat)
theorem cupCoeff_infTransCoeffIso_tensorCoeff_id
    {W U : OpenNormalSubgroup G} (hWU : (W : Subgroup G) ≤ (U : Subgroup G))
    [Subgroup.Normal (W : Subgroup G)] [Subgroup.Normal (U : Subgroup G)] :
    haveI : (quotOfQuot (W : Subgroup G) (U : Subgroup G)).Normal :=
      ‹Subgroup.Normal (U : Subgroup G)›.map (QuotientGroup.mk' _)
        (QuotientGroup.mk'_surjective _)
    groupCohomology.cupCoeff (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G)
        (U : Subgroup G) hWU).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G)) (quotOfQuot
            (W : Subgroup G) (U : Subgroup G)))
        (Rep.quotientToInvariants (Rep.quotientToInvariants B (W : Subgroup G)) (quotOfQuot
            (W : Subgroup G) (U : Subgroup G)))
        (Rep.quotientToInvariants A (U : Subgroup G)) (Rep.quotientToInvariants B (U : Subgroup G))
        (infTransCoeffIso A (W : Subgroup G) (U : Subgroup G) hWU).hom
        (infTransCoeffIso B (W : Subgroup G) (U : Subgroup G) hWU).hom
      ≫ tensorCoeff A B (U : Subgroup G)
    = (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G)
        (U : Subgroup G) hWU).symm.toMonoidHom).map
          (tensorCoeff (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants B
              (W : Subgroup G))
              (quotOfQuot (W : Subgroup G) (U : Subgroup G))
            ≫ fixedRepMap (Rep.quotientToInvariants A (W : Subgroup G) ⊗ Rep.quotientToInvariants B
                (W : Subgroup G))
                (Rep.quotientToInvariants (A ⊗ B : Rep k G) (W : Subgroup G))
                (tensorCoeff A B (W : Subgroup G))
                (quotOfQuot (W : Subgroup G) (U : Subgroup G)))
        ≫ (infTransCoeffIso (A ⊗ B : Rep k G) (W : Subgroup G) (U : Subgroup G) hWU).hom := by
  have : (quotOfQuot (W : Subgroup G) (U : Subgroup G)).Normal :=
    ‹Subgroup.Normal (U : Subgroup G)›.map (QuotientGroup.mk' _)
      (QuotientGroup.mk'_surjective _)
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun a b => ?_
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Bridge (B2): bottom-cup coefficient functoriality** for the identity-pairing
deflation-cup square of `cor:profinite-cup-pairing`
(`profiniteLayerCup_deflation_square_id`, blueprint.tex ~5957-6035).

Over the finite group `H₂ := (G/W)/P` with `P := quotOfQuot W U`, the engine's
raw-tensor bottom cup `tateCup ((A^W)_P) ((B^W)_P) ((A^W ⊗ B^W)_P)` (identity
target, coefficient `tensorCoeff (A^W) (B^W) P`) postcomposed with the induced
Tate map on the pairing `fixedRepMap (A^W ⊗ B^W) ((A⊗B)^W) (tensorCoeff A B W) P`
agrees with the compat-lemma's `fixedRepMap`-precomposed cup whose coefficient is
`tensorCoeff (A^W) (B^W) P ≫ fixedRepMap …`.

This is a direct application of `tateCup_isTateCup.functorial` over `H₂` with
`fA = fB = 𝟙`, `fC = fixedRepMap …`, following the `profiniteLayerCup_eq_map`
pattern (Basic.lean:~820). Consumed by the thin assembly child
`profinite-cup-1-2-1-1-1-1-3-1-2-3`. -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing, B2 bottom-cup bridge)
theorem tateCup_bottomBridge_B2
    {W U : OpenNormalSubgroup G} (hWU : (W : Subgroup G) ≤ (U : Subgroup G))
    [Subgroup.Normal (W : Subgroup G)] [Subgroup.Normal (U : Subgroup G)]
    (i m : ℤ) :
    haveI : (quotOfQuot (W : Subgroup G) (U : Subgroup G)).Normal :=
      ‹Subgroup.Normal (U : Subgroup G)›.map (QuotientGroup.mk' _)
        (QuotientGroup.mk'_surjective _)
    tateCup (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G)) (quotOfQuot
        (W : Subgroup G) (U : Subgroup G)))
          (Rep.quotientToInvariants (Rep.quotientToInvariants B (W : Subgroup G)) (quotOfQuot
              (W : Subgroup G) (U : Subgroup G)))
          (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G)
              ⊗ Rep.quotientToInvariants B (W : Subgroup G))
            (quotOfQuot (W : Subgroup G) (U : Subgroup G)))
          (tensorCoeff (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants B
              (W : Subgroup G))
            (quotOfQuot (W : Subgroup G) (U : Subgroup G))) i m
        ≫ (tateCohomologyFunctor (i + m)).map
            (fixedRepMap (Rep.quotientToInvariants A (W : Subgroup G) ⊗ Rep.quotientToInvariants B
                (W : Subgroup G))
              (Rep.quotientToInvariants (A ⊗ B : Rep k G) (W : Subgroup G))
              (tensorCoeff A B (W : Subgroup G))
              (quotOfQuot (W : Subgroup G) (U : Subgroup G)))
      = tateCup (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G)) (quotOfQuot
          (W : Subgroup G) (U : Subgroup G)))
          (Rep.quotientToInvariants (Rep.quotientToInvariants B (W : Subgroup G)) (quotOfQuot
              (W : Subgroup G) (U : Subgroup G)))
          (Rep.quotientToInvariants (Rep.quotientToInvariants (A ⊗ B : Rep k G) (W : Subgroup G))
            (quotOfQuot (W : Subgroup G) (U : Subgroup G)))
          (tensorCoeff (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants B
              (W : Subgroup G))
              (quotOfQuot (W : Subgroup G) (U : Subgroup G))
            ≫ fixedRepMap (Rep.quotientToInvariants A (W : Subgroup G) ⊗ Rep.quotientToInvariants B
                (W : Subgroup G))
                (Rep.quotientToInvariants (A ⊗ B : Rep k G) (W : Subgroup G))
                (tensorCoeff A B (W : Subgroup G))
                (quotOfQuot (W : Subgroup G) (U : Subgroup G))) i m := by
  -- `hWU` is part of the statement but not needed by the proof (unusedVariables).
  have _ := hWU
  have : (quotOfQuot (W : Subgroup G) (U : Subgroup G)).Normal :=
    ‹Subgroup.Normal (U : Subgroup G)›.map (QuotientGroup.mk' _)
      (QuotientGroup.mk'_surjective _)
  have hfun := (tateCup_isTateCup (k := k)
      (G := (G ⧸ (W : Subgroup G)) ⧸ quotOfQuot (W : Subgroup G) (U : Subgroup G))).functorial
    (𝟙 (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G)) (quotOfQuot
        (W : Subgroup G) (U : Subgroup G))))
    (𝟙 (Rep.quotientToInvariants (Rep.quotientToInvariants B (W : Subgroup G)) (quotOfQuot
        (W : Subgroup G) (U : Subgroup G))))
    (fixedRepMap (Rep.quotientToInvariants A (W : Subgroup G) ⊗ Rep.quotientToInvariants B
        (W : Subgroup G))
      (Rep.quotientToInvariants (A ⊗ B : Rep k G) (W : Subgroup G))
      (tensorCoeff A B (W : Subgroup G))
      (quotOfQuot (W : Subgroup G) (U : Subgroup G)))
    (tensorCoeff (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants B
        (W : Subgroup G))
      (quotOfQuot (W : Subgroup G) (U : Subgroup G)))
    (tensorCoeff (Rep.quotientToInvariants A (W : Subgroup G)) (Rep.quotientToInvariants B
        (W : Subgroup G))
        (quotOfQuot (W : Subgroup G) (U : Subgroup G))
      ≫ fixedRepMap (Rep.quotientToInvariants A (W : Subgroup G) ⊗ Rep.quotientToInvariants B
          (W : Subgroup G))
          (Rep.quotientToInvariants (A ⊗ B : Rep k G) (W : Subgroup G))
          (tensorCoeff A B (W : Subgroup G))
          (quotOfQuot (W : Subgroup G) (U : Subgroup G)))
    (by simp) i m
  have hid : MonoidalCategory.tensorHom
      ((tateCohomologyFunctor i).map
        (𝟙 (Rep.quotientToInvariants (Rep.quotientToInvariants A (W : Subgroup G)) (quotOfQuot
            (W : Subgroup G) (U : Subgroup G)))))
      ((tateCohomologyFunctor m).map
        (𝟙 (Rep.quotientToInvariants (Rep.quotientToInvariants B (W : Subgroup G)) (quotOfQuot
            (W : Subgroup G) (U : Subgroup G)))))
      = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      MonoidalCategory.id_tensorHom_id]
  rw [hid, Category.id_comp] at hfun
  exact hfun.symm

/-- **Degree-cast naturality of the compatible-pair Tate iso.** For a degree
equality `d = d'`, the change-of-group iso `tateCohomologyIsoOfCompatiblePair`
commutes with the `eqToHom` degree casts on source and target. Used to align the
`n.toNat`-indexed and `ℤ`-indexed occurrences of the isos in the residual (★) of
`profiniteLayerCup_deflation_square_id`. -/
theorem tateCohomologyIsoOfCompatiblePair_eqToHom_cast
    {H₁ H₂ : Type u} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂] (e : H₁ ≃* H₂)
    {X : Rep k H₁} {Y : Rep k H₂} (φ : Rep.res e.toMonoidHom Y ≅ X)
    {d d' : ℤ} (h : d = d') :
    (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ d).hom
        ≫ eqToHom (show tateCohomology X d = tateCohomology X d' by rw [h])
      = eqToHom (show tateCohomology Y d = tateCohomology Y d' by rw [h])
        ≫ (TateCohomology.tateCohomologyIsoOfCompatiblePair e φ d').hom := by
  subst h; simp

omit [TotallyDisconnectedSpace G] in
/-- **Identity-pairing core of the finite-layer transported deflation-cup
square.** The special case `C := A ⊗ B`, `φ := 𝟙 (A ⊗ B)` of
`profiniteLayerCup_deflation_square`. This is the transport-heavy mathematical
core threading the identity-pairing finite-layer square `tateCup_deflation_cup`
(on the finite group `G/W` with normal subgroup `U/W = quotOfQuot W U`) through
the third-isomorphism transport isos: `tateProfiniteTransition` on the negative
factor, the positive `B`-factor/target bridge `tateInf_layer_eq_inflationMap`,
and the cup transport-naturality `groupCohomology.tateCup_compatiblePair`. The general
square follows from this by `cup:tate`(i) functoriality
(`profiniteLayerCup_eq_map`) plus coefficient naturality of inflation. -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing, id-pairing core)
-- Length (~100 lines): intrinsic -- three transports (negative-factor transition, positive
-- inflation bridge, cup transport naturality) are each a cited lemma
-- (`tateInf_layer_eq_inflationMap`, `groupCohomology.tateCup_compatiblePair`,
-- `tateCup_bottomBridge_B2`,
-- extracted for this proof); what remains is the residual iso/`eqToHom` identity (★) on whiskered
-- composites. Extraction attempt: the degree-cast commutation was extracted
-- (`tateCohomologyIsoOfCompatiblePair_eqToHom_cast`); the residual whiskered cancellation is
-- specific to this composite and does not recur. Not circular.
theorem profiniteLayerCup_deflation_square_id
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    {W U : OpenNormalSubgroup G} (hWU : (W : Subgroup G) ≤ (U : Subgroup G))
    [Subgroup.Normal (W : Subgroup G)] [Subgroup.Normal (U : Subgroup G)] :
    MonoidalCategory.tensorHom (𝟙 (tateCohomology (Rep.quotientToInvariants A (W : Subgroup G)) i))
          (inflationMap (A := B) hWU m.toNat) ≫
        profiniteLayerCup A B (A ⊗ B) (𝟙 (A ⊗ B)) i m hm hq W =
      MonoidalCategory.tensorHom (tateProfiniteTransition A hWU i hi)
            (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat)) ≫
          profiniteLayerCup A B (A ⊗ B) (𝟙 (A ⊗ B)) i m hm hq U ≫
            inflationMap (A := (A ⊗ B : Rep k G)) hWU (i + m).toNat := by
  have : (W : Subgroup G).Normal := W.isNormal'
  have : (U : Subgroup G).Normal := U.isNormal'
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero (i + m).toNat := ⟨by omega⟩
  -- Opening reduction (landed & green): unfold both finite-layer cups via the
  -- `cup:tate`(i) functoriality split, and collapse the identity pairing
  -- `fixedRepMap (𝟙) = 𝟙`. This leaves the transport-heavy core goal relating the
  -- `G/W`-level `tensorCoeff` cup (with `inflationMap` on the `B`-factor/target)
  -- to the `G/U`-level one (with `tateProfiniteTransition` on the `A`-factor).
  rw [profiniteLayerCup_eq_map, profiniteLayerCup_eq_map]
  simp only [fixedRepMap_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hPnorm : (quotOfQuot (W : Subgroup G) (U : Subgroup G)).Normal :=
    ‹Subgroup.Normal (U : Subgroup G)›.map (QuotientGroup.mk' _)
      (QuotientGroup.mk'_surjective _)
  rw [tateCup_tensorCoeff_eq_id_map A B i m]
  rw [groupCohomology.tateCup_compatiblePair _ _ _ _ _ _ _ _ _ _ _ _
      (cupCoeff_infTransCoeffIso_tensorCoeff_id A B hWU) i m]
  rw [← tateCup_bottomBridge_B2 A B hWU i m]
  -- Engine equation over `H := G⧸W`, subgroup `P := quotOfQuot W U`.
  have hEng := tateCup_deflation_cup (Rep.quotientToInvariants A (W : Subgroup G))
    (Rep.quotientToInvariants B (W : Subgroup G)) (U := quotOfQuot (W : Subgroup G)
        (U : Subgroup G))
    i m hi hq
  -- Step 1 (landed & green): unfold the negative-factor transition to expose the
  -- `deflation (A^W) P i ≫ isoOCP.hom` shape matching the finite engine `hEng` RHS.
  unfold tateProfiniteTransition
  -- Reconcile the finite engine's raw-tensor target `tateInf (A^W ⊗ B^W) P (i+m)`
  -- with the pairing object via coefficient naturality of `tateInf`.
  have hNat := tateInf_naturality (Rep.quotientToInvariants A (W : Subgroup G)
      ⊗ Rep.quotientToInvariants B (W : Subgroup G))
    (Rep.quotientToInvariants (A ⊗ B : Rep k G) (W : Subgroup G)) (tensorCoeff A B (W : Subgroup G))
    (U := quotOfQuot (W : Subgroup G) (U : Subgroup G)) (i + m) hq
  -- Bridge the positive `B`-factor inflation and the target inflation to `tateInf`.
  have hBinf := tateInf_layer_eq_inflationMap B hWU m hm
  have hABinf := tateInf_layer_eq_inflationMap (A ⊗ B : Rep k G) hWU (i + m) hq
  have key := congrArg (· ≫ (tateCohomologyFunctor (i + m)).map
      (tensorCoeff A B (W : Subgroup G))) hEng
  simp only [Category.assoc] at key
  rw [← hNat] at key
  -- Reduce `key` fully into `inflationMap`/comparison-iso terms. NOTE: the
  -- `haveI : Fintype (G ⧸ W)` that previous runs added at the top of this proof
  -- SHADOWED the canonical `Fintype` instance, so the engine's `tateInf` and the
  -- bridge lemmas' `tateInf` carried different (data-level) `Fintype` instances
  -- and these `simp only` rewrites silently failed. With that `haveI` removed the
  -- instances agree and both bridges fire.
  simp only [hBinf, hABinf] at key
  -- Normalise both `key` and the goal into whiskering (`◁`/`▷`) form; this
  -- exposes that the goal LHS is exactly `key`'s LHS pre-composed by the
  -- whiskered iso prefix `X ◁ (e1 ≫ oB_m.hom ≫ gB_U.hom)` and post-composed by
  -- `e1 ≫ gAB_W.hom`.
  simp only [Category.assoc, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight] at key ⊢
  -- The whiskered iso prefix of `key`'s LHS, packaged as an honest `Iso` so we can
  -- cancel it without a `cancel_epi` defeq blowup.
  set preIso :=
    MonoidalCategory.whiskerLeftIso (tateCohomology (Rep.quotientToInvariants A (W : Subgroup G)) i)
      (eqToIso (show tateCohomology
            (Rep.quotientToInvariants (Rep.quotientToInvariants B (W : Subgroup G))
              (quotOfQuot (W : Subgroup G) (U : Subgroup G))) m
          = tateCohomology
            (Rep.quotientToInvariants (Rep.quotientToInvariants B (W : Subgroup G))
              (quotOfQuot (W : Subgroup G) (U : Subgroup G))) (m.toNat : ℤ) by
          rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ m by omega)]) ≪≫
        tateCohomologyIsoOfCompatiblePair
            (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (U : Subgroup G) hWU).symm
            (infTransCoeffIso B (W : Subgroup G) (U : Subgroup G) hWU) (m.toNat : ℤ) ≪≫
        tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B
            (U : Subgroup G)) m.toNat) with hpreIso
  rw [← cancel_epi preIso.hom]
  simp only [hpreIso, MonoidalCategory.whiskerLeftIso_hom, Iso.trans_hom, eqToIso.hom,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% key]
  -- Residual (★): a pure iso / `eqToHom` degree-cast identity with the raw pairing
  -- cup core `tcupP ≫ mapφ` shared on both sides; no `tateCup`/inflation content
  -- remains to move. First collapse the trailing `gABw` iso/eqToHom cast on the LHS.
  simp only [eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id, Iso.inv_hom_id]
  -- Align the RHS target-degree cast: `oAB(i+m).hom ≫ eqToHom = eqToHom ≫ oAB(↑(i+m).toNat).hom`.
  rw [reassoc_of% tateCohomologyIsoOfCompatiblePair_eqToHom_cast
      (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (U : Subgroup G) hWU).symm
      (infTransCoeffIso (A ⊗ B) (W : Subgroup G) (U : Subgroup G) hWU)
      (show i + m = ((i + m).toNat : ℤ) from (Int.toNat_of_nonneg (by omega)).symm)]
  -- The B-factor degree-cast commutation used inside the whiskered iso prefix.
  have castB := tateCohomologyIsoOfCompatiblePair_eqToHom_cast
      (QuotientGroup.quotientQuotientEquivQuotient (W : Subgroup G) (U : Subgroup G) hWU).symm
      (infTransCoeffIso B (W : Subgroup G) (U : Subgroup G) hWU)
      (show ((m.toNat : ℤ)) = m from Int.toNat_of_nonneg (by omega))
  -- Reduce the whiskered iso prefix on the RHS to `deflA ▷ YW`.
  slice_rhs 1 8 =>
    rw [MonoidalCategory.tensorHom_def]
    simp only [MonoidalCategory.whisker_exchange, MonoidalCategory.whisker_exchange_assoc,
      Category.assoc, MonoidalCategory.hom_inv_whiskerRight,
      MonoidalCategory.inv_hom_whiskerRight, MonoidalCategory.hom_inv_whiskerRight_assoc,
      MonoidalCategory.inv_hom_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      castB, reassoc_of% castB, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.id_whiskerRight]
  -- Both sides now agree: `deflA ▷ YW ≫ tcupP ≫ mapφ ≫ eqToHom ≫ oAB.hom ≫ gABu.hom ≫ inflAB`.
  simp only [Category.assoc]

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer transported deflation–cup square** underlying the cocone
compatibility `profiniteLayerCup_naturality`.

For open normal `W ≤ U` of a profinite `G`, the level-`U` finite-layer cup
`profiniteLayerCup … U` and the level-`W` one `profiniteLayerCup … W` are related
by: inflating the positive `B`-factor from `G/U` to `G/W` and then cupping at
level `W` equals deflating the negative `A`-factor along the Tate transition
`tateProfiniteTransition` (`Ĥⁱ(G/W,A^W) → Ĥⁱ(G/U,A^U)`), cupping at level `U`,
and inflating the target from `G/U` to `G/W`.

This is the finite-layer deflation–cup square `tateCup_deflation_cup`
(`prop:profinite-cup-deflation-cup`) for the finite group `G/W` with normal
subgroup `U/W`, threaded through the third-isomorphism transport isos
(`QuotientGroup.quotientQuotientEquivQuotient`/`infTransCoeffIso`). It is the transport-heavy core
of the
cocone compatibility; `profiniteLayerCup_naturality` follows from it by the
limit-cone law `tateProfiniteπ_comp_transition` on the negative factor and the
colimit cocone law for `tateProfiniteι` on the target. Proof deferred; the
underlying `tateCup_deflation_cup` is cited by statement. -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing, finite-layer square)
-- Length: necessary -- reduces to the identity-pairing core
-- `profiniteLayerCup_deflation_square_id` by functoriality (`profiniteLayerCup_eq_map`) plus
-- coefficient/inflation naturality of `fixedRepMap φ`; the latter is inline because the standalone
-- form (`functorMap_fixedRepMap_comp_inflationMap`) is stated later for the positive range.
-- Direct.
theorem profiniteLayerCup_deflation_square (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    {W U : OpenNormalSubgroup G} (hWU : (W : Subgroup G) ≤ (U : Subgroup G))
    [Subgroup.Normal (W : Subgroup G)] [Subgroup.Normal (U : Subgroup G)] :
    MonoidalCategory.tensorHom (𝟙 (tateCohomology (Rep.quotientToInvariants A (W : Subgroup G)) i))
          (inflationMap (A := B) hWU m.toNat) ≫
        profiniteLayerCup A B C φ i m hm hq W =
      MonoidalCategory.tensorHom (tateProfiniteTransition A hWU i hi)
            (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat)) ≫
          profiniteLayerCup A B C φ i m hm hq U ≫
            inflationMap (A := C) hWU (i + m).toNat := by
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero (i + m).toNat := ⟨by omega⟩
  -- `cup:tate`(i) functoriality: reduce the general pairing `φ` to the identity
  -- pairing on `A ⊗ B`, factoring off the coefficient map `Hⁿ.map (fixedRepMap φ)`.
  have hnat : ∀ (V : OpenNormalSubgroup G),
      profiniteLayerCup A B C φ i m hm hq V =
        profiniteLayerCup A B (A ⊗ B) (𝟙 (A ⊗ B)) i m hm hq V ≫
          groupCohomology.map (MonoidHom.id (G ⧸ (V : Subgroup G)))
            (fixedRepMap (A ⊗ B) C φ (V : Subgroup G)) (i + m).toNat := by
    intro V
    have : (V : Subgroup G).Normal := V.isNormal'
    rw [profiniteLayerCup_eq_map A B C φ i m hm hq V,
        profiniteLayerCup_eq_map A B (A ⊗ B) (𝟙 (A ⊗ B)) i m hm hq V,
        fixedRepMap_id, CategoryTheory.Functor.map_id, Category.id_comp]
    simp only [Category.assoc]
    -- Naturality of the degree-reindexing `eqToHom` across the `tateCohomologyFunctor` family.
    have hcast : ∀ {X Y : Rep k (G ⧸ (V : Subgroup G))} (ψ : X ⟶ Y) {j : ℤ}
        (h : i + m = j),
        (tateCohomologyFunctor (i + m)).map ψ ≫
            eqToHom (show (tateCohomologyFunctor (i + m)).obj Y
              = (tateCohomologyFunctor j).obj Y from by rw [h])
          = eqToHom (show (tateCohomologyFunctor (i + m)).obj X
              = (tateCohomologyFunctor j).obj X from by rw [h])
            ≫ (tateCohomologyFunctor j).map ψ := by
      intro X Y ψ j h; subst h; simp
    have hn : i + m = ((i + m).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    rw [reassoc_of% hcast (fixedRepMap (A ⊗ B) C φ (V : Subgroup G)) hn,
        tateCohomologyFunctor_map_comp_isoGroupCohomology, groupCohomology.functor_map]
    rfl
  -- Coefficient/inflation naturality of `fixedRepMap φ` (inline; cf. the later
  -- `functorMap_fixedRepMap_comp_inflationMap`), via `groupCohomology.map`
  -- bifunctoriality.
  have hcoeff :
      groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
            (fixedRepMap (A ⊗ B) C φ (U : Subgroup G)) (i + m).toNat ≫
          inflationMap (A := C) hWU (i + m).toNat
        = inflationMap (A := (A ⊗ B : Rep k G)) hWU (i + m).toNat ≫
          groupCohomology.map (MonoidHom.id (G ⧸ (W : Subgroup G)))
            (fixedRepMap (A ⊗ B) C φ (W : Subgroup G)) (i + m).toNat := by
    simp only [inflationMap]
    rw [← groupCohomology.map_comp (A := (Rep.quotientToInvariants (A ⊗ B : Rep k G)
        (U : Subgroup G)))
          (MonoidHom.id (G ⧸ (U : Subgroup G)))
          (QuotientGroup.map (N := (W : Subgroup G)) (U : Subgroup G) (MonoidHom.id G)
            (by simpa using hWU))
          (fixedRepMap (A ⊗ B) C φ (U : Subgroup G)) (fixedIncl (A := C) hWU),
      ← groupCohomology.map_comp (A := (Rep.quotientToInvariants (A ⊗ B : Rep k G)
          (U : Subgroup G)))
          (QuotientGroup.map (N := (W : Subgroup G)) (U : Subgroup G) (MonoidHom.id G)
            (by simpa using hWU))
          (MonoidHom.id (G ⧸ (W : Subgroup G)))
          (fixedIncl (A := (A ⊗ B : Rep k G)) hWU) (fixedRepMap (A ⊗ B) C φ (W : Subgroup G))]
    refine groupCohomology.map_congr (by ext g; rfl) ?_ (i + m).toNat
    ext x; rfl
  -- Assemble: rewrite both cups via `hnat`, apply the identity-pairing square, then
  -- move the coefficient map across inflation with `hcoeff`.
  rw [hnat W, hnat U]
  rw [← Category.assoc _ (profiniteLayerCup A B (A ⊗ B) (𝟙 (A ⊗ B)) i m hm hq W) _]
  rw [profiniteLayerCup_deflation_square_id A B i m hi hm hq hWU]
  simp only [Category.assoc]
  rw [hcoeff]

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer inflation naturality of `profiniteLayerCup`** (the
cocone-compatibility of `cor:profinite-cup-pairing`).

For open normal subgroups `W ≤ U` of a profinite group `G`, the level-`U` and
level-`W` legs of the target cocone agree after transporting along the inflation
transition on the positive `B`-factor. Concretely, precomposing the level-`W`
leg with `𝟙 (tateProfinite A i) ⊗ inflationMap (W ≤ U)` yields the level-`U` leg.

This is exactly the cocone condition consumed by the assembly task
`profinite-cup-1-2-1-2` when descending the finite-layer pairings through the
`B`-factor inflation colimit `finiteLayerSystem B m.toNat` (whose transition maps
are `inflationMap`): it is the profinite reflection of `x ∪ y = inf(x_U ∪ y_U)`.

The proof reduces via `profiniteLayerCup_deflation_square` to the finite-layer
deflation–cup square `tateCup_deflation_cup` (`prop:profinite-cup-deflation-cup`)
applied to the finite group `G/W` with normal subgroup `U/W`, transitivity of
inflation (`inflationMap_comp`/`inflationMap_comp_canonicalInf`,
`foundations:inf`), and the limit-cone compatibility
`tateProfiniteπ_comp_transition` on the negative Tate factor. -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing, cocone compatibility)
-- Length: necessary -- limit/colimit cocone laws for the two factors, the finite-layer square, and
-- an interchange; each step cites one lemma. Direct.
theorem profiniteLayerCup_naturality (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    {W U : OpenNormalSubgroup G} (hWU : (W : Subgroup G) ≤ (U : Subgroup G))
    [Subgroup.Normal (W : Subgroup G)] [Subgroup.Normal (U : Subgroup G)] :
    MonoidalCategory.tensorHom (𝟙 (tateProfinite A i))
          (inflationMap (A := B) hWU m.toNat) ≫
        (MonoidalCategory.tensorHom (tateProfiniteπ A i hi W)
              (𝟙 (groupCohomology (Rep.quotientToInvariants B (W : Subgroup G)) m.toNat)) ≫
            profiniteLayerCup A B C φ i m hm hq W ≫
              tateProfiniteι C (i + m) (by omega) W) =
      MonoidalCategory.tensorHom (tateProfiniteπ A i hi U)
            (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat)) ≫
          profiniteLayerCup A B C φ i m hm hq U ≫
            tateProfiniteι C (i + m) (by omega) U := by
  -- Negative factor: the limit-cone law `πU = πW ≫ transition`.
  have hπ : tateProfiniteπ A i hi U
      = tateProfiniteπ A i hi W ≫ tateProfiniteTransition A hWU i hi :=
    (tateProfiniteπ_comp_transition A i hi hWU).symm
  -- Target: the colimit cocone law `ιU = inflC ≫ ιW`.
  have hιC : tateProfiniteι C (i + m) (by omega) U
      = inflationMap (A := C) hWU (i + m).toNat ≫ tateProfiniteι C (i + m) (by omega) W := by
    have hw := colimit.w (finiteLayerSystem C (i + m).toNat)
      (Quiver.Hom.op (homOfLE (show W ≤ U from hWU)))
    simp only [tateProfiniteι]
    rw [← Category.assoc]
    exact congrArg (· ≫ eqToHom (tateProfinite_of_pos C (i + m) (by omega)).symm) hw.symm
  -- The finite-layer square.
  have key := profiniteLayerCup_deflation_square A B C φ i m hi hm hq hWU
  rw [hπ, hιC]
  -- Interchange to expose the common `(πW ⊗ 𝟙_{B^U})` prefix on both sides.
  have eL :
      MonoidalCategory.tensorHom (𝟙 (tateProfinite A i)) (inflationMap (A := B) hWU m.toNat) ≫
          MonoidalCategory.tensorHom (tateProfiniteπ A i hi W)
            (𝟙 (groupCohomology (Rep.quotientToInvariants B (W : Subgroup G)) m.toNat))
        = MonoidalCategory.tensorHom (tateProfiniteπ A i hi W)
              (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat)) ≫
            MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants A (W : Subgroup G)) i))
              (inflationMap (A := B) hWU m.toNat) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  have eR :
      MonoidalCategory.tensorHom (tateProfiniteπ A i hi W ≫ tateProfiniteTransition A hWU i hi)
            (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat))
        = MonoidalCategory.tensorHom (tateProfiniteπ A i hi W)
              (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat)) ≫
            MonoidalCategory.tensorHom (tateProfiniteTransition A hWU i hi)
              (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  rw [eR]
  simp only [Category.assoc]
  rw [← Category.assoc (MonoidalCategory.tensorHom (𝟙 (tateProfinite A i))
    (inflationMap (A := B) hWU m.toNat)), eL]
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc (MonoidalCategory.tensorHom
    (𝟙 (tateCohomology (Rep.quotientToInvariants A (W : Subgroup G)) i))
    (inflationMap (A := B) hWU m.toNat)), key]
  simp only [Category.assoc]

omit [TotallyDisconnectedSpace G] in
/-- **The profinite cup-product pairing** (`\label{cor:profinite-cup-pairing}`).

For a profinite group `G`, discrete `G`-modules `A, B`, a pairing
`φ : A ⊗ B ⟶ C`, and integer degrees `i ≤ 0`, `m ≥ 1` with `i + m ≥ 1` (so
`q := i + m ≥ 1` and `m = q - i`), there is a bilinear cup-product pairing

`Ĥⁱ(G, A) ⊗ H^{q-i}(G, B) ⟶ H^q(G, C)`,

obtained as the limit of the finite-layer pairings
`Ĥⁱ(G/U, A^U) ⊗ H^{q-i}(G/U, B^U) ⟶ H^q(G/U, C^U)`.

The pairing is characterized by its finite-layer compatibility (the profinite
reflection of `x ∪ y = inf(x_U ∪ y_U)`): for every open normal `U`, precomposing
with the level-`U` coprojection `tateProfiniteι` on the positive factor equals
the level-`U` cup product `profiniteLayerCup` precomposed with the limit
projection `tateProfiniteπ` on the Tate factor and postcomposed with the
level-`U` coprojection into the target. Taking `C = A ⊗ B` and `φ = 𝟙` gives the
`Ĥⁱ(G, A) ⊗ H^{q-i}(G, B) ⟶ H^q(G, A ⊗ B)` form of the statement. -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing)
-- Length: necessary -- `IsColimit.desc` through `tensorLeft X` with the cocone compatibility
-- `profiniteLayerCup_naturality` and the uniqueness `tensor_tateProfiniteι_hom_ext` (both
-- extracted); what remains is cocone plumbing. Direct.
theorem exists_profiniteCupPairing (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ i + m) :
    ∃ pairing : tateProfinite A i ⊗ tateProfinite B m ⟶ tateProfinite C (i + m),
      ∀ U : OpenNormalSubgroup G,
        MonoidalCategory.tensorHom (𝟙 (tateProfinite A i))
              (tateProfiniteι B m (by omega) U) ≫ pairing =
          MonoidalCategory.tensorHom (tateProfiniteπ A i hi U)
              (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat)) ≫
            profiniteLayerCup A B C φ i m hm hq U ≫
              tateProfiniteι C (i + m) (by omega) U := by
  -- Descend the finite-layer pairings through the `B`-factor inflation colimit.
  -- The negative Tate factor `X := tateProfinite A i` is fixed; `tensorLeft X`
  -- preserves the colimit `tateProfinite B m = colimit (finiteLayerSystem B m.toNat)`
  -- (ModuleCat is monoidal closed), so the pairing is `IsColimit.desc` of the
  -- target cocone whose legs are the finite-layer pairings and whose
  -- cocone-compatibility is `profiniteLayerCup_naturality`.
  set X := tateProfinite A i with hXdef
  have hBcolim : tateProfinite B m = colimit (finiteLayerSystem B m.toNat) :=
    tateProfinite_of_pos B m (by omega)
  -- The target cocone on `finiteLayerSystem B m.toNat ⋙ tensorLeft X`.
  let s : Cocone (finiteLayerSystem B m.toNat ⋙ MonoidalCategory.tensorLeft X) :=
    { pt := tateProfinite C (i + m)
      ι :=
        { app := fun U =>
            MonoidalCategory.tensorHom (tateProfiniteπ A i hi U.unop)
                (𝟙 (groupCohomology (Rep.quotientToInvariants B (U.unop : Subgroup G)) m.toNat)) ≫
              profiniteLayerCup A B C φ i m hm hq U.unop ≫
                tateProfiniteι C (i + m) (by omega) U.unop
          naturality := fun U V f => by
            have := (U.unop).isNormal'
            have := (V.unop).isNormal'
            have hle : (V.unop : Subgroup G) ≤ (U.unop : Subgroup G) :=
              fun _ hx => (leOfHom f.unop) hx
            have hnat := profiniteLayerCup_naturality A B C φ i m hi hm hq hle
            rw [MonoidalCategory.id_tensorHom] at hnat
            simp only [Functor.const_obj_map]
            exact hnat } }
  -- `tensorLeft X` preserves the inflation colimit (ModuleCat is monoidal closed).
  let hc : IsColimit ((MonoidalCategory.tensorLeft X).mapCocone
      (colimit.cocone (finiteLayerSystem B m.toNat))) :=
    isColimitOfPreserves (MonoidalCategory.tensorLeft X)
      (colimit.isColimit (finiteLayerSystem B m.toNat))
  refine ⟨MonoidalCategory.tensorHom (𝟙 X) (eqToHom hBcolim) ≫ hc.desc s, fun U => ?_⟩
  -- The characterizing identity is `IsColimit.fac`. The level-`(op U)` leg of the
  -- mapped cocone is `𝟙 X ⊗ colimit.ι … (op U)`, and
  -- `tateProfiniteι B m … U = colimit.ι … (op U) ≫ eqToHom hBcolim.symm`, so the
  -- `eqToHom hBcolim.symm`/`eqToHom hBcolim` pair cancels.
  have hfac := hc.fac s (Opposite.op U)
  simp only [Functor.mapCocone_ι_app, colimit.cocone_ι] at hfac
  have e : tateProfiniteι B m (by omega) U ≫ eqToHom hBcolim
      = colimit.ι (finiteLayerSystem B m.toNat) (Opposite.op U) := by
    simp only [tateProfiniteι]
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
    ← MonoidalCategory.whiskerLeft_comp_assoc, e]
  exact hfac

/-!
## The swapped profinite pairing (`cor:profinite-cup-pairing-swapped`)

The pairing `cor:profinite-cup-pairing` (`exists_profiniteCupPairing`) places the
**negative** Tate factor first. For the profinite Tate–Nakayama theorem in
degrees `i ≥ 2` the negative Tate factor occurs *second*; we supply this swapped
pairing by graded commutativity.

For `j ≤ 0`, `p ≥ 1`, `p + j ≥ 1`, the swapped cup
`H^p(G, A) × Ĥ^j(G, B) → H^{p+j}(G, C)` is *defined* by the
graded-commutativity relation
`a ∪ b = (-1)^{p j} · (b ∪_sw a)`, where `b ∪_sw a` is the pairing of
`cor:profinite-cup-pairing` for the swapped pairing `B × A → C`
(`ψ := (β_ B A).hom ≫ φ`), whose first factor `b ∈ Ĥ^j(G, B)` is in Tate degree
`j ≤ 0` and whose second factor `a ∈ H^p(G, A)` is in ordinary degree `p ≥ 1`,
with output in degree `p + j ≥ 1` — precisely the hypotheses of
`cor:profinite-cup-pairing`. The sign `(-1)^{p j}` is the `Linear k` scalar action
on `ModuleCat k` homs, matching `groupCohomology.tateCup_graded_comm` (`cup:assoc-comm` in
its Tate form). -/

/-- **The swapped profinite cup-product pairing** (`cor:profinite-cup-pairing-swapped`).

For a profinite `G`, discrete `G`-modules `A, B`, a pairing `φ : A ⊗ B ⟶ C`, and
degrees `p ≥ 1`, `j ≤ 0` with `p + j ≥ 1`, the bilinear cup pairing

`H^p(G, A) ⊗ Ĥ^j(G, B) ⟶ H^{p+j}(G, C)`,

defined by graded commutativity from `cor:profinite-cup-pairing`: it is
`(-1)^{p j}` times the braided image of the profinite pairing `b ∪_sw a`
(`exists_profiniteCupPairing` for the swapped pairing `(β_ B A).hom ≫ φ`,
first factor `Ĥ^j(G, B)` in Tate degree `j ≤ 0`, second `H^p(G, A)` in degree
`p ≥ 1`, output degree `j + p = p + j`). The witnessing pairing is chosen from
the existence statement `exists_profiniteCupPairing`; its graded-commutativity
characterization is `profiniteCupSwapped_graded_comm`. -/
-- blueprint.tex profinite-cup:pairing-swapped (cor:profinite-cup-pairing-swapped)
noncomputable def profiniteCupSwapped (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (p j : ℤ) (hp : 1 ≤ p) (hj : j ≤ 0) (hpj : 1 ≤ p + j) :
    tateProfinite A p ⊗ tateProfinite B j ⟶ tateProfinite C (p + j) :=
  ((-1 : k) ^ (p * j).natAbs) •
    ((β_ (tateProfinite A p) (tateProfinite B j)).hom ≫
      Classical.choose
          (exists_profiniteCupPairing B A C ((β_ B A).hom ≫ φ) j p hj hp (by omega)) ≫
        eqToHom (by rw [show (j + p : ℤ) = p + j by ring]))

omit [TotallyDisconnectedSpace G] in
/-- **Uniqueness input** for the profinite pairing: the family of level-`U`
coprojections `𝟙_X ⊗ tateProfiniteι A n` into `X ⊗ Ĥⁿ(G, A)` (`n ≥ 1`, where
`Ĥⁿ(G, A) = colimit (finiteLayerSystem A n)` is the inflation colimit) is jointly
epic, because `tensorLeft X` preserves colimits (`ModuleCat k` is monoidal
closed). Hence a morphism out of `X ⊗ Ĥⁿ(G, A)` is determined by its
finite-layer restrictions along `tateProfiniteι`. This is the categorical core of
the uniqueness of `cor:profinite-cup-pairing`. -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing): finite-layer
-- coprojections jointly epic (tensorLeft preserves the inflation colimit)
theorem tensor_tateProfiniteι_hom_ext {X Z : ModuleCat.{u} k} (n : ℤ) (hn : ¬ n ≤ 0)
    (f g : X ⊗ tateProfinite A n ⟶ Z)
    (h : ∀ U : OpenNormalSubgroup G,
        MonoidalCategory.tensorHom (𝟙 X) (tateProfiniteι A n hn U) ≫ f =
          MonoidalCategory.tensorHom (𝟙 X) (tateProfiniteι A n hn U) ≫ g) :
    f = g := by
  set F := finiteLayerSystem A n.toNat with hF
  have e : tateProfinite A n = colimit F := tateProfinite_of_pos A n hn
  -- `tensorLeft X` preserves the inflation colimit, so `X ⊗ colimit F` *is* the
  -- colimit `colimit (F ⋙ tensorLeft X)` (via `preservesColimitIso`), whose
  -- coprojections `X ◁ colimit.ι F j` are precisely the finite-layer maps
  -- `𝟙_X ⊗ tateProfiniteι`. Hence a morphism out of `X ⊗ colimit F` is determined
  -- by its finite-layer restrictions.
  have step : ∀ j : (OpenNormalSubgroup G)ᵒᵖ,
      (tensorLeft X).map (colimit.ι F j) ≫ (X ◁ eqToHom e.symm)
        = MonoidalCategory.tensorHom (𝟙 X) (tateProfiniteι A n hn (Opposite.unop j)) := by
    intro j
    rw [MonoidalCategory.id_tensorHom]
    change (X ◁ colimit.ι F j) ≫ (X ◁ eqToHom e.symm) = X ◁ tateProfiniteι A n hn (Opposite.unop j)
    rw [← MonoidalCategory.whiskerLeft_comp]
    congr 1
  have key : (X ◁ eqToHom e.symm) ≫ f = (X ◁ eqToHom e.symm) ≫ g := by
    refine (cancel_epi (preservesColimitIso (tensorLeft X) F).inv).1 ?_
    refine colimit.hom_ext fun j => ?_
    rw [ι_preservesColimitIso_inv_assoc, ι_preservesColimitIso_inv_assoc]
    have hh := h (Opposite.unop j)
    rw [← step j] at hh
    exact (Category.assoc _ _ f).symm.trans (hh.trans (Category.assoc _ _ g))
  -- Cancel the isomorphism `X ◁ eqToHom e.symm`.
  have hiso : (X ◁ eqToHom e) ≫ (X ◁ eqToHom e.symm) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, eqToHom_trans, eqToHom_refl,
      MonoidalCategory.whiskerLeft_id]
  calc
    f = (X ◁ eqToHom e) ≫ (X ◁ eqToHom e.symm) ≫ f := by
          rw [← Category.assoc, hiso, Category.id_comp]
    _ = (X ◁ eqToHom e) ≫ (X ◁ eqToHom e.symm) ≫ g := by rw [key]
    _ = g := by rw [← Category.assoc, hiso, Category.id_comp]

omit [TotallyDisconnectedSpace G] in
/-- **Graded-commutativity characterization** of the swapped profinite pairing
(`cor:profinite-cup-pairing-swapped`): `a ∪ b = (-1)^{p j} · (b ∪_sw a)`.

For *any* profinite pairing `bsw : Ĥ^j(G, B) ⊗ H^p(G, A) ⟶ H^{j+p}(G, C)`
satisfying the finite-layer characterization of `cor:profinite-cup-pairing` for
the swapped pairing `(β_ B A).hom ≫ φ` (the profinite reflection of
`x ∪ y = inf(x_U ∪ y_U)`), the swapped cup `profiniteCupSwapped` equals
`(-1)^{p j}` times the braided `bsw` (degree `j + p = p + j` absorbed by
`eqToHom`). This pins `profiniteCupSwapped` down independently of the
`Classical.choose` used in its definition, and is the layerwise
graded-commutativity of `cup:assoc-comm` passed to the profinite limit. -/
-- blueprint.tex profinite-cup:pairing-swapped (cor:profinite-cup-pairing-swapped):
-- graded-commutativity relation a ∪ b = (-1)^{pj} (b ∪_sw a)
theorem profiniteCupSwapped_graded_comm (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (p j : ℤ) (hp : 1 ≤ p) (hj : j ≤ 0) (hpj : 1 ≤ p + j)
    (bsw : tateProfinite B j ⊗ tateProfinite A p ⟶ tateProfinite C (j + p))
    (hbsw : ∀ U : OpenNormalSubgroup G,
        MonoidalCategory.tensorHom (𝟙 (tateProfinite B j))
              (tateProfiniteι A p (by omega) U) ≫ bsw =
          MonoidalCategory.tensorHom (tateProfiniteπ B j hj U)
              (𝟙 (groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) p.toNat)) ≫
            profiniteLayerCup B A C ((β_ B A).hom ≫ φ) j p hp (by omega) U ≫
              tateProfiniteι C (j + p) (by omega) U) :
    profiniteCupSwapped A B C φ p j hp hj hpj =
      ((-1 : k) ^ (p * j).natAbs) •
        ((β_ (tateProfinite A p) (tateProfinite B j)).hom ≫ bsw ≫
          eqToHom (by rw [show (j + p : ℤ) = p + j by ring])) := by
  -- The `Classical.choose` pairing `P` in `profiniteCupSwapped` and the given
  -- `bsw` both satisfy the finite-layer characterization of
  -- `cor:profinite-cup-pairing`, so by the joint-epi uniqueness input
  -- `tensor_tateProfiniteι_hom_ext` they coincide; the claimed identity is then
  -- definitional.
  have hP := Classical.choose_spec
    (exists_profiniteCupPairing B A C ((β_ B A).hom ≫ φ) j p hj hp (by omega))
  have hPeq :
      Classical.choose
          (exists_profiniteCupPairing B A C ((β_ B A).hom ≫ φ) j p hj hp (by omega))
        = bsw := by
    apply tensor_tateProfiniteι_hom_ext (A := A) p (by omega)
    intro U
    rw [hP U, hbsw U]
  rw [profiniteCupSwapped, hPeq]

/-!
## The ordinary both-positive profinite cup (`cor:profinite-cup-pairing`, positive range)

The pairings above place a **negative** Tate factor either first
(`exists_profiniteCupPairing`) or second (`profiniteCupSwapped`). We now supply the
ordinary continuous-cohomology cup with **both** factors in positive degree
(`p ≥ 1`, `q ≥ 1`), passed to the profinite limit. Here both profinite factors are
*inflation colimits* (`tateProfinite_of_pos`), so the descent is through **both**
colimits — the double-colimit `bilinDesc` pattern of
`ContinuousCohomology.profiniteCup` (`profinite-cohom:functor-limit`(d)),
rather than the single-colimit descent of `exists_profiniteCupPairing`.
-/

/-- **Finite-layer both-positive cup** at an open normal subgroup `U`
(`p ≥ 1`, `q ≥ 1`), for a pairing `φ : A ⊗ B ⟶ C`:

`H^p(G/U, A^U) ⊗ H^q(G/U, B^U) ⟶ H^{p+q}(G/U, C^U)`.

This reuses `profiniteLayerCup` (whose first factor is Tate cohomology in any
degree) precomposed with the comparison isomorphism
`tateCohomologyIsoGroupCohomology` on the positive `A`-factor (`Ĥ^p = H^p` for
`p ≥ 1`), so that both inputs are ordinary group cohomology of the finite layer
`G/U`. This is `x_U ∪ y_U` of the blueprint for the ordinary both-positive cup. -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing, positive range, finite layer)
@[implicit_reducible]
noncomputable def profiniteLayerCupPos (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (p q : ℤ) (hp : 1 ≤ p) (hq : 1 ≤ q) (U : OpenNormalSubgroup G) :
    groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) p.toNat ⊗
        groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) q.toNat ⟶
      groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) (p + q).toNat := by
  haveI : NeZero p.toNat := ⟨by omega⟩
  exact
    MonoidalCategory.tensorHom
        ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A
            (U : Subgroup G)) p.toNat).inv ≫
          eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ p)]))
        (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) q.toNat)) ≫
      profiniteLayerCup A B C φ p q hq (by omega) U

/-- Auxiliary coherence for the comparison isomorphism `Ĥⁿ ≅ Hⁿ` across two
definitionally-equal degrees `a = b`: conjugating the inverse at `a` by the
degree `eqToHom` and the forward map at `b` collapses to the degree `eqToHom` on
ordinary cohomology.  Used to reconcile the target degree
`(↑m + ↑n).toNat = m + n` in `profiniteLayerCupPos_apply`. -/
private theorem tateIso_eqToHom_collapse {H : Type u} [Group H] [Finite H]
    (M : Rep k H) {a b : ℕ} (c : ℤ) (hac : (a : ℤ) = c) (hcb : c = (b : ℤ)) (hab : a = b)
    [NeZero a] [NeZero b] (Z : groupCohomology M a) :
    (TateCohomology.tateCohomologyIsoGroupCohomology M b).hom.hom
        ((eqToHom (by rw [hcb] : tateCohomology M c
              = tateCohomology M (b : ℤ))).hom
          ((eqToHom (by rw [hac] : tateCohomology M (a : ℤ)
                = tateCohomology M c)).hom
            ((TateCohomology.tateCohomologyIsoGroupCohomology M a).inv.hom Z)))
      = (eqToHom (by rw [hab] : groupCohomology M a = groupCohomology M b)).hom Z := by
  subst hab
  subst hac
  simp

omit [TotallyDisconnectedSpace G] in
/-- **Per-layer bridge to the ordinary `cupH`-based finite-layer cup**
(blueprint `cor:profinite-cup-pairing`, positive range). For `p ≥ 1`, `q ≥ 1`
and open normal `U`, the both-positive finite-layer Tate cup
`profiniteLayerCupPos`, evaluated on classes `x ∈ Hᵖ(G/U, A^U)`,
`y ∈ Hᵍ(G/U, B^U)`, equals the ordinary cohomology-level finite-layer cup
`ContinuousCohomology.finiteLayerCup` (built from `groupCohomology.cupH`) followed by
the pairing coefficient map `map (fixedRepMap φ)`, modulo the degree bridge
`p.toNat + q.toNat = (p + q).toNat` absorbed by `eqToHom`. -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing, positive range, per-layer bridge)
-- Length: necessary -- unfolds the two finite-layer cups and normalises the degree casts (`ℤ`/`ℕ`
-- toNat) until the explicit positive-degree cup formula applies. Direct.
theorem profiniteLayerCupPos_apply (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (p q : ℤ) (hp : 1 ≤ p) (hq : 1 ≤ q) (U : OpenNormalSubgroup G)
    (x : groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) p.toNat)
    (y : groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) q.toNat) :
    (profiniteLayerCupPos A B C φ p q hp hq U).hom (x ⊗ₜ[k] y) =
      (eqToHom (by rw [Int.toNat_add (by omega : (0 : ℤ) ≤ p) (by omega : (0 : ℤ) ≤ q)] :
          groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) (p.toNat + q.toNat)
            = groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) (p + q).toNat)).hom
        ((groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
            (fixedRepMap (A ⊗ B) C φ (U : Subgroup G)) (p.toNat + q.toNat)).hom
          (finiteLayerCup A B (U : Subgroup G) p.toNat q.toNat x y)) := by
  have hUn : (U : Subgroup G).Normal := U.isNormal'
  have : NeZero p.toNat := ⟨by omega⟩
  have : NeZero q.toNat := ⟨by omega⟩
  -- Unfold the two finite-layer cup definitions and break down the composite.
  -- (Kept with `p q : ℤ` so the domain object `p.toNat` matches the class `x`.)
  simp only [profiniteLayerCupPos, profiniteLayerCup, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_tensorHom,
    ModuleCat.hom_id]
  -- Now the classes `x`, `y` are consumed; move to natural-number degrees so the
  -- explicit positive-degree Tate-cup formula applies.
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = (m : ℤ) := ⟨p.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = (n : ℤ) := ⟨q.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : NeZero (m + n) := ⟨by omega⟩
  have : NeZero ((m : ℤ) + (n : ℤ)).toNat := ⟨by omega⟩
  -- Normalise the class types `(↑m).toNat = m`, `(↑n).toNat = n`.
  simp only [Int.toNat_natCast] at x y
  -- Finish reducing the whiskered tensor maps to a pure `⊗ₜ`.
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  -- Rewrite the positive-degree Tate cup via the explicit `cupH` formula.
  rw [tateCup_explicit_pos (Rep.quotientToInvariants A (U : Subgroup G))
      (Rep.quotientToInvariants B (U : Subgroup G))
    (Rep.quotientToInvariants C (U : Subgroup G))
    (tensorCoeff A B (U : Subgroup G) ≫ fixedRepMap (A ⊗ B) C φ (U : Subgroup G)) m n]
  -- Normalise the positive-factor degrees, remove identities/`functor.map`, collapse
  -- the two adjacent degree `eqToHom`s on the target factor, and cancel the
  -- comparison isos on the two positive factors.
  simp only [Int.toNat_natCast,
    LinearMap.id_apply, eqToHom_refl, ModuleCat.hom_id, ModuleCat.hom_inv_apply]
  -- Collapse the target comparison-iso envelope across `m + n = (↑m + ↑n).toNat`.
  -- BUMP (bump-final-green-16): the `simp only [eqToHom_refl]` above now also collapses the two
  -- degree `eqToHom`s between `m + n` and `(↑m + ↑n).toNat` (`rfl`-equal degrees) *and* the
  -- outer `eqToHom` on the RHS, so `tateIso_eqToHom_collapse` no longer finds its pattern; the
  -- envelope `iso_b.hom (iso_a.inv Z)` with `a ≡ b` is cancelled directly at `default`.
  -- `Z` is typed in the goal's spelling `(groupCohomology.functor _ _ (m + n)).obj _` (the
  -- `simp only` above leaves `cupH x y` as an argument of that type), so plain `rw [hcol]`
  -- finds the occurrence.
  have hcol : ∀ (Z : (groupCohomology.functor k (G ⧸ (U : Subgroup G)) (m + n)).obj
        (Rep.quotientToInvariants C (U : Subgroup G))),
      (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (U : Subgroup G))
          ((m : ℤ) + (n : ℤ)).toNat).hom.hom
        ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (U : Subgroup G))
            (m + n)).inv.hom Z)
        = Z :=
    fun Z => Iso.inv_hom_id_apply _ Z
  rw [hcol]
  -- Split the coefficient functor along `tensorCoeff ≫ fixedRepMap φ` (staying in
  -- `functor.map` form, which is type-correct), cancel the positive-factor isos, and
  -- expose `finiteLayerCup`.
  rw [CategoryTheory.Functor.map_comp]
  simp only [finiteLayerCup_apply,
    groupCohomology.functor_map]
  -- BUMP (bump-final-green-16): with the degree `eqToHom`s already collapsed, the
  -- `simp only` above (`finiteLayerCup_apply`, `ModuleCat.hom_inv_apply` on the two
  -- positive-factor isos) leaves both sides syntactically `map (fixedRepMap φ) (map
  -- tensorCoeff (cupH x y))`, differing only in `default`-defeq implicit carriers; the
  -- former `congr 1` / `unfold finiteLayerCup` / `show` / `exact` tail is dead (A.3).
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Coefficient/inflation naturality square** for the pairing coefficient map
`fixedRepMap φ` at the finite layers. For open normal `W ≤ U` of a profinite `G`
and a pairing `φ : A ⊗ B ⟶ C`, applying the layer coefficient map `fixedRepMap φ`
(via `groupCohomology.functor`) and then inflating the target `C` from `G/U` to
`G/W` equals inflating the source `A ⊗ B` from `G/U` to `G/W` and then applying
the layer coefficient map at the `W`-layer.

This is the coefficient-functoriality analogue of `finiteLayerCup_inflation`; it
feeds the assembly of `profiniteLayerCupPos_naturality`. The proof is
`groupCohomology.map` bifunctoriality (`map_comp` in both orders, `map_hom_congr`
to reconcile the two `id`-composed group homs) once the underlying Rep-morphism
square `fixedIncl ≫ fixedRepMap φ_W = fixedRepMap φ_U ≫ fixedIncl` is checked on
vectors (both are the identity-on-vectors inclusion followed by the underlying
map of `φ`). -/
-- blueprint.tex profinite-cohom:colim / profinite-cup:pairing
-- (coefficient functoriality of inflation, cor:profinite-cup-pairing)
theorem functorMap_fixedRepMap_comp_inflationMap (C : Rep k G) (φ : A ⊗ B ⟶ C)
    {W U : Subgroup G} [W.Normal] [U.Normal] (hWU : W ≤ U) (n : ℕ) :
    (groupCohomology.functor k (G ⧸ U) n).map (fixedRepMap (A ⊗ B) C φ U) ≫
        inflationMap (A := C) hWU n
      = inflationMap (A := (A ⊗ B : Rep k G)) hWU n ≫
        (groupCohomology.functor k (G ⧸ W) n).map (fixedRepMap (A ⊗ B) C φ W) := by
  -- Unfold the inflation maps and the coefficient functor into `groupCohomology.map`.
  simp only [inflationMap, groupCohomology.functor_map]
  -- The morphism identity, combining each side into a single `groupCohomology.map`
  -- via bifunctoriality (`map_comp`), then reconciling the two `id`-composed group
  -- homs and the underlying Rep-morphism square
  -- `fixedIncl ≫ fixedRepMap φ_W = fixedRepMap φ_U ≫ fixedIncl` (identity on vectors then `φ`).
  have key :
      groupCohomology.map (MonoidHom.id (G ⧸ U)) (fixedRepMap (A ⊗ B) C φ U) n
          ≫ groupCohomology.map
              (QuotientGroup.map (N := W) U (MonoidHom.id G) (by simpa using hWU))
              (fixedIncl (A := C) hWU) n
        = groupCohomology.map
              (QuotientGroup.map (N := W) U (MonoidHom.id G) (by simpa using hWU))
              (fixedIncl (A := (A ⊗ B : Rep k G)) hWU) n
          ≫ groupCohomology.map (MonoidHom.id (G ⧸ W)) (fixedRepMap (A ⊗ B) C φ W) n := by
    rw [← groupCohomology.map_comp (A := (Rep.quotientToInvariants (A ⊗ B : Rep k G) U))
        (MonoidHom.id (G ⧸ U))
          (QuotientGroup.map (N := W) U (MonoidHom.id G) (by simpa using hWU))
          (fixedRepMap (A ⊗ B) C φ U) (fixedIncl (A := C) hWU),
      ← groupCohomology.map_comp (A := (Rep.quotientToInvariants (A ⊗ B : Rep k G) U))
          (QuotientGroup.map (N := W) U (MonoidHom.id G) (by simpa using hWU))
          (MonoidHom.id (G ⧸ W))
          (fixedIncl (A := (A ⊗ B : Rep k G)) hWU) (fixedRepMap (A ⊗ B) C φ W)]
    refine groupCohomology.map_congr (by ext g; rfl) ?_ n
    ext x; rfl
  exact key

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Naturality of the finite-layer `inflationMap` across a degree `eqToHom`
(`a = b`): inflating and then transporting the degree equals transporting the
degree and then inflating. Used to reconcile the two degree conventions
`p.toNat + q.toNat` vs `(p+q).toNat` in `profiniteLayerCupPos_naturality`. -/
private theorem inflationMap_degree_eqToHom {M : Rep k G} {W U : Subgroup G}
    [W.Normal] [U.Normal] (hWU : W ≤ U) {a b : ℕ} (hab : a = b)
    (z : groupCohomology (Rep.quotientToInvariants M U) a) :
    (eqToHom (by rw [hab] :
        groupCohomology (Rep.quotientToInvariants M W) a = groupCohomology
            (Rep.quotientToInvariants M W) b)).hom
        ((inflationMap (A := M) hWU a).hom z)
      = (inflationMap (A := M) hWU b).hom
          ((eqToHom (by rw [hab] :
            groupCohomology (Rep.quotientToInvariants M U) a = groupCohomology
                (Rep.quotientToInvariants M U) b)).hom z) := by
  subst hab; simp

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer inflation naturality of `profiniteLayerCupPos`** (the
cocone-compatibility of `cor:profinite-cup-pairing` in the both-positive range).

For open normal subgroups `W ≤ U` of a profinite group `G` and degrees
`p ≥ 1`, `q ≥ 1`, inflating **both** factors from `G/U` to `G/W` and cupping at
level `W` equals cupping at level `U` and inflating the target from `G/U` to
`G/W`. Both factors here are inflation colimits (`tateProfinite_of_pos`), so this
is the both-variable inflation–cup square: the profinite reflection of
`x ∪ y = inf(x_U ∪ y_U)` used to descend `profiniteLayerCupPos` through the tensor
of the two inflation colimits in `exists_profiniteCupPairingPos`.

The proof reduces to the finite-layer inflation naturality of the Tate cup
`groupCohomology.tateCup` (`prop:profinite-cup-deflation-cup` in the all-positive range,
where both verticals are inflation and no deflation occurs), transported through
the comparison isomorphism `tateCohomologyIsoGroupCohomology` on the positive
factors. Proof deferred to the finite-layer inflation–cup square. -/
-- blueprint.tex profinite-cup:pairing
-- (cor:profinite-cup-pairing, both-positive cocone compatibility)
-- Length: necessary -- coefficient/inflation square plus per-layer bridge on both sides, via
-- `ModuleCat`/tensor extensionality; both squares are extracted lemmas. Direct.
theorem profiniteLayerCupPos_naturality (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (p q : ℤ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    {W U : OpenNormalSubgroup G} (hWU : (W : Subgroup G) ≤ (U : Subgroup G))
    [Subgroup.Normal (W : Subgroup G)] [Subgroup.Normal (U : Subgroup G)] :
    MonoidalCategory.tensorHom (inflationMap (A := A) hWU p.toNat)
          (inflationMap (A := B) hWU q.toNat) ≫
        profiniteLayerCupPos A B C φ p q hp hq W =
      profiniteLayerCupPos A B C φ p q hp hq U ≫
        inflationMap (A := C) hWU (p + q).toNat := by
  -- Degree bridge: `p.toNat + q.toNat = (p+q).toNat`.
  have hnm : p.toNat + q.toNat = (p + q).toNat :=
    (Int.toNat_add (by omega : (0 : ℤ) ≤ p) (by omega : (0 : ℤ) ≤ q)).symm
  -- The coefficient/inflation square (`profinite-cup-12-1-2`), in `groupCohomology.map`
  -- form, applied to the `U`-layer ordinary cup class.
  have key := functorMap_fixedRepMap_comp_inflationMap A B C φ hWU (p.toNat + q.toNat)
  simp only [groupCohomology.functor_map] at key
  -- Morphism equality via `ModuleCat`/tensor extensionality; reduce to classes `x`, `y`.
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun x y => ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom]
  rw [TensorProduct.map_tmul]
  -- Per-layer bridge (`profinite-cup-12-1-1`) on both sides.
  rw [profiniteLayerCupPos_apply A B C φ p q hp hq W,
    profiniteLayerCupPos_apply A B C φ p q hp hq U]
  -- Move the two factor `inflationMap`s inside the `W`-layer cup
  -- (`finiteLayerCup_inflation`, `profinite-cup-12-1` proven).
  rw [ContinuousCohomology.finiteLayerCup_inflation hWU p.toNat q.toNat x y]
  -- Move the target `inflationMap C` past `map (fixedRepMap φ)` via the square `key`.
  -- `ModuleCat.hom_comp` is definitional (`rfl`), so the composite equation `key`
  -- applied to the class is defeq to this fully-applied form.
  have key2 :
      (inflationMap (A := C) hWU (p.toNat + q.toNat)).hom
          ((groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
              (fixedRepMap (A ⊗ B) C φ (U : Subgroup G)) (p.toNat + q.toNat)).hom
            (finiteLayerCup A B (U : Subgroup G) p.toNat q.toNat x y))
        = (groupCohomology.map (MonoidHom.id (G ⧸ (W : Subgroup G)))
              (fixedRepMap (A ⊗ B) C φ (W : Subgroup G)) (p.toNat + q.toNat)).hom
            ((inflationMap (A := (A ⊗ B : Rep k G)) hWU (p.toNat + q.toNat)).hom
              (finiteLayerCup A B (U : Subgroup G) p.toNat q.toNat x y)) :=
    congrArg
      (fun m : groupCohomology (Rep.quotientToInvariants (A ⊗ B : Rep k G) (U : Subgroup G))
          (p.toNat + q.toNat)
          ⟶ groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (p.toNat + q.toNat) =>
        m.hom (finiteLayerCup A B (U : Subgroup G) p.toNat q.toNat x y)) key
  rw [← key2]
  -- Reconcile the degree `eqToHom`s with `inflationMap C` across `p.toNat+q.toNat=(p+q).toNat`.
  generalize (groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
        (fixedRepMap (A ⊗ B) C φ (U : Subgroup G)) (p.toNat + q.toNat)).hom
      (finiteLayerCup A B (U : Subgroup G) p.toNat q.toNat x y) = z
  exact inflationMap_degree_eqToHom (M := C) hWU hnm z

omit [TotallyDisconnectedSpace G] in
/-- **The ordinary both-positive profinite cup-product pairing**
(`\label{cor:profinite-cup-pairing}`, positive range).

For a profinite group `G`, discrete `G`-modules `A, B`, a pairing `φ : A ⊗ B ⟶ C`,
and integer degrees `p ≥ 1`, `q ≥ 1`, there is a bilinear cup-product pairing

`H^p(G, A) ⊗ H^q(G, B) ⟶ H^{p+q}(G, C)`,

obtained as the (double) colimit of the finite-layer cups
`H^p(G/U, A^U) ⊗ H^q(G/U, B^U) ⟶ H^{p+q}(G/U, C^U)` (`profiniteLayerCupPos`).

The pairing is characterized by its finite-layer compatibility (the profinite
reflection of `x ∪ y = inf(x_U ∪ y_U)`): for every open normal `U`, precomposing
with the level-`U` coprojections `tateProfiniteι` on **both** positive factors
equals the finite-layer cup `profiniteLayerCupPos … U` postcomposed with the
level-`U` coprojection into the target. Since both factors are inflation colimits,
this is a descent through **both** colimits, mirroring the double-colimit
`bilinDesc` pattern of `ContinuousCohomology.profiniteCup`. Taking `C = A ⊗ B`
and `φ = 𝟙` gives the `H^p(G, A) ⊗ H^q(G, B) ⟶ H^{p+q}(G, A ⊗ B)` form. -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing, both-positive range)
-- Length: necessary -- the double-colimit descent `BilinearColimitDescent.bilinDesc` (the general
-- lemma, already extracted) applied to `profiniteLayerCupPos` with its naturality; the rest is the
-- diagonal family and transition plumbing. Direct.
theorem exists_profiniteCupPairingPos (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (p q : ℤ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ pairing : tateProfinite A p ⊗ tateProfinite B q ⟶ tateProfinite C (p + q),
      ∀ U : OpenNormalSubgroup G,
        MonoidalCategory.tensorHom (tateProfiniteι A p (by omega) U)
              (tateProfiniteι B q (by omega) U) ≫ pairing =
          profiniteLayerCupPos A B C φ p q hp hq U ≫
            tateProfiniteι C (p + q) (by omega) U := by
  -- Both `tateProfinite A p` and `tateProfinite B q` are inflation colimits, so the
  -- pairing is the double-colimit descent `BilinearColimitDescent.bilinDesc` of the
  -- finite-layer both-positive cups `profiniteLayerCupPos`, whose diagonal
  -- naturality is `profiniteLayerCupPos_naturality`.
  have hApos : ¬ p ≤ 0 := by omega
  have hBpos : ¬ q ≤ 0 := by omega
  have hCpos : ¬ (p + q) ≤ 0 := by omega
  have hA : tateProfinite A p = colimit (finiteLayerSystem A p.toNat) :=
    tateProfinite_of_pos A p hApos
  have hB : tateProfinite B q = colimit (finiteLayerSystem B q.toNat) :=
    tateProfinite_of_pos B q hBpos
  have hC : tateProfinite C (p + q) = colimit (finiteLayerSystem C (p + q).toNat) :=
    tateProfinite_of_pos C (p + q) hCpos
  -- The diagonal bilinear family of finite-layer cups.
  let μ : (V : (OpenNormalSubgroup G)ᵒᵖ) →
      ((finiteLayerSystem A p.toNat).obj V →ₗ[k] (finiteLayerSystem B q.toNat).obj V →ₗ[k]
        (finiteLayerSystem C (p + q).toNat).obj V) :=
    fun V => TensorProduct.curry (profiniteLayerCupPos A B C φ p q hp hq V.unop).hom
  have hμ : ∀ {V W : (OpenNormalSubgroup G)ᵒᵖ} (f : V ⟶ W)
      (x : (finiteLayerSystem A p.toNat).obj V) (y : (finiteLayerSystem B q.toNat).obj V),
      μ W ((finiteLayerSystem A p.toNat).map f x) ((finiteLayerSystem B q.toNat).map f y)
        = (finiteLayerSystem C (p + q).toNat).map f (μ V x y) := by
    intro V W f x y
    have := (V.unop).isNormal'
    have := (W.unop).isNormal'
    have hle : (W.unop : Subgroup G) ≤ (V.unop : Subgroup G) := fun _ hx => (leOfHom f.unop) hx
    have hnat := ConcreteCategory.congr_hom
      (profiniteLayerCupPos_naturality A B C φ p q hp hq hle) (x ⊗ₜ[k] y)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul] at hnat
    simp only [μ]
    rw [TensorProduct.curry_apply, TensorProduct.curry_apply]
    -- the transition maps are the inflation maps (proof-irrelevant).
    exact hnat
  -- The double-colimit bilinear descent, retyped through the irreducible `colimit`
  -- objects so that `TensorProduct.lift` lands on the monoidal tensor object.
  let bd : (colimit (finiteLayerSystem A p.toNat) : ModuleCat.{u} k) →ₗ[k]
      (colimit (finiteLayerSystem B q.toNat) : ModuleCat.{u} k) →ₗ[k]
      (colimit (finiteLayerSystem C (p + q).toNat) : ModuleCat.{u} k) :=
    bilinDesc (cH := colimit.cocone (finiteLayerSystem C (p + q).toNat))
      (colimit.isColimit (finiteLayerSystem A p.toNat))
      (colimit.isColimit (finiteLayerSystem B q.toNat)) μ hμ
  set P := ModuleCat.ofHom (TensorProduct.lift bd) with hP
  -- Core finite-layer factorisation of the descent, before the `eqToHom` transport.
  have core : ∀ U : OpenNormalSubgroup G,
      MonoidalCategory.tensorHom (colimit.ι (finiteLayerSystem A p.toNat) (Opposite.op U))
            (colimit.ι (finiteLayerSystem B q.toNat) (Opposite.op U)) ≫ P
        = profiniteLayerCupPos A B C φ p q hp hq U
            ≫ colimit.ι (finiteLayerSystem C (p + q).toNat) (Opposite.op U) := by
    intro U
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun x y => ?_
    have key : bd ((colimit.ι (finiteLayerSystem A p.toNat) (Opposite.op U)).hom x)
          ((colimit.ι (finiteLayerSystem B q.toNat) (Opposite.op U)).hom y)
        = (colimit.ι (finiteLayerSystem C (p + q).toNat) (Opposite.op U)).hom
            (μ (Opposite.op U) x y) :=
      bilinDesc_ι (cH := colimit.cocone (finiteLayerSystem C (p + q).toNat))
        (colimit.isColimit (finiteLayerSystem A p.toNat))
        (colimit.isColimit (finiteLayerSystem B q.toNat)) μ hμ (Opposite.op U) x y
    conv_lhs => rw [ModuleCat.hom_comp, LinearMap.comp_apply, hP, ModuleCat.hom_ofHom,
      ModuleCat.hom_tensorHom, TensorProduct.map_tmul, TensorProduct.lift.tmul, key]
    simp only [μ]
    rw [TensorProduct.curry_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine ⟨MonoidalCategory.tensorHom (eqToHom hA) (eqToHom hB) ≫ P ≫ eqToHom hC.symm, ?_⟩
  intro U
  have := U.isNormal'
  simp only [tateProfiniteι]
  rw [← Category.assoc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [eqToHom_trans, eqToHom_trans, eqToHom_refl, eqToHom_refl, Category.comp_id,
    Category.comp_id]
  rw [← Category.assoc]
  exact (congrArg (· ≫ eqToHom hC.symm) (core U)).trans (Category.assoc _ _ _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Coefficient/braiding bridge for the both-positive finite layer.** Swapping
the two positive layer factors via the braiding
`β_ (Rep.quotientToInvariants B U) (Rep.quotientToInvariants A U)`
and then applying the `A ⊗ B` coefficient map `tensorCoeff` followed by the layer
coefficient map `fixedRepMap φ` equals applying the `B ⊗ A` coefficient map
`tensorCoeff` followed by the layer coefficient map of the braided pairing
`(β_ B A).hom ≫ φ`.  This is the Rep-level identity underlying the finite-layer
graded-commutativity of `profiniteLayerCupPos`: on invariant vectors both sides
send `b ⊗ a ↦ φ (a ⊗ b)`.  Reusable, and independent of the degree bookkeeping. -/
-- blueprint.tex cup:assoc-comm / profinite-cup:pairing
-- (coefficient/braiding bridge for the both-positive layer cup)
theorem tensorCoeff_braiding_fixedRepMap (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (U : Subgroup G) [U.Normal] :
    (β_ (Rep.quotientToInvariants B (U : Subgroup G)) (Rep.quotientToInvariants A
        (U : Subgroup G))).hom ≫
        ContinuousCohomology.tensorCoeff A B U ≫ fixedRepMap (A ⊗ B) C φ U
      = ContinuousCohomology.tensorCoeff B A U ≫
          fixedRepMap (B ⊗ A : Rep k G) C ((β_ B A).hom ≫ φ) U := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  refine TensorProduct.ext' fun b a => ?_
  apply Subtype.ext
  -- underlying value of the layer coefficient map `fixedRepMap g` on `w` is `g.hom ↑w`
  have hfr : ∀ {M : Rep k G} (g : M ⟶ C) (w : Rep.quotientToInvariants M (U : Subgroup G)),
      (((fixedRepMap M C g (U : Subgroup G)).hom w : _) : C.V) = g.hom (w : M.V) :=
    fun _ _ => rfl
  -- both sides are `φ.hom (a.1 ⊗ₜ b.1)`; on the RHS the braiding `β_ B A` sends
  -- `b.1 ⊗ₜ a.1 ↦ a.1 ⊗ₜ b.1`
  rw [Rep.hom_comp, Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.coe_toLinearMap,
    Representation.IntertwiningMap.coe_toLinearMap, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.comp_apply,
    hfr, hfr, Rep.hom_braiding, Representation.Equiv.coe_toIntertwiningMap,
    Representation.TensorProduct.comm_apply]
  rw [tensorCoeff_hom_apply_tmul A B U a b, tensorCoeff_hom_apply_tmul B A U b a, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, Rep.hom_braiding,
    Representation.Equiv.coe_toIntertwiningMap, Representation.TensorProduct.comm_apply]

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer positive graded commutativity** (blueprint `cup:assoc-comm`,
both-positive range, at a single finite layer `U`).  For `p ≥ 1`, `q ≥ 1` the
both-positive finite-layer cup `profiniteLayerCupPos A B C φ p q` equals
`(-1)^{pq}` times the braided finite-layer cup of the swapped pairing
`(β_ B A).hom ≫ φ` (degree `q + p = p + q` absorbed by `eqToHom`).  This is the
finite-group graded commutativity `groupCohomology.cupH_graded_comm` on the quotient
`G ⧸ U`, bridged through `profiniteLayerCupPos_apply` and the coefficient/braiding
bridge `tensorCoeff_braiding_fixedRepMap`.  It is the real content of the profinite
positive graded commutativity: `profiniteCupPos_graded_comm` lifts it across the
two inflation colimits. -/
-- blueprint.tex cup:assoc-comm (finite-layer both-positive graded commutativity)
-- Length: necessary -- sign extraction plus moving the degree transport `▸` of `cupH_graded_comm`
-- out past the coefficient maps; the two `eqToHom` helpers are local `have`s used only here.
-- Direct.
theorem profiniteLayerCupPos_graded_comm (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (p q : ℤ) (hp : 1 ≤ p) (hq : 1 ≤ q) (U : OpenNormalSubgroup G) :
    profiniteLayerCupPos A B C φ p q hp hq U
      = ((-1 : k) ^ (p * q).natAbs) •
        ((β_ (groupCohomology (Rep.quotientToInvariants A (U : Subgroup G)) p.toNat)
              (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) q.toNat)).hom ≫
          profiniteLayerCupPos B A C ((β_ B A).hom ≫ φ) q p hq hp U ≫
            eqToHom (congrArg (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C
                (U : Subgroup G)) d.toNat)
              (show (q + p : ℤ) = p + q by ring))) := by
  have hUn : (U : Subgroup G).Normal := U.isNormal'
  have : NeZero p.toNat := ⟨by omega⟩
  have : NeZero q.toNat := ⟨by omega⟩
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun x y => ?_
  rw [profiniteLayerCupPos_apply A B C φ p q hp hq U]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_smul, LinearMap.smul_apply]
  rw [ModuleCat.MonoidalCategory.braiding_hom_apply x y]
  rw [profiniteLayerCupPos_apply B A C ((β_ B A).hom ≫ φ) q p hq hp U y x]
  rw [finiteLayerCup_apply, finiteLayerCup_apply]
  rw [groupCohomology.cupH_graded_comm (Rep.quotientToInvariants A (U : Subgroup G))
      (Rep.quotientToInvariants B (U : Subgroup G))
    p.toNat q.toNat x y]
  -- Helper: move a degree `eqToHom` past `groupCohomology.map` (functoriality in the
  -- degree slot); cf. `inflationMap_degree_eqToHom`, `tateIso_eqToHom_collapse`.
  have gc_map_deg_cast : ∀ {M N : Rep k (G ⧸ (U : Subgroup G))} (g : M ⟶ N) {a b : ℕ} (h : a = b)
      (z : groupCohomology M a),
      (groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G))) g b).hom
          ((eqToHom (congrArg (groupCohomology M) h)).hom z)
        = (eqToHom (congrArg (groupCohomology N) h)).hom
            ((groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G))) g a).hom z) := by
    intro M N g a b h z; subst h; simp
  -- Helper: rewrite the degree transport `▸` (from `cupH_graded_comm`) as an `eqToHom`.
  have hcast : ∀ {M : Rep k (G ⧸ (U : Subgroup G))} {a b : ℕ} (h : a = b)
      (z : groupCohomology M a),
      h ▸ z = (eqToHom (congrArg (groupCohomology M) h)).hom z := by
    intro M a b h z; subst h; simp
  -- Pull the sign `(-1)^{mn}` out of the layer-cup maps (all `k`-linear).
  simp only [map_smul]
  -- Signs match: `(p*q).natAbs = p.toNat * q.toNat` for `p,q ≥ 1`.
  have hsign : (p * q).natAbs = p.toNat * q.toNat := by
    rw [Int.natAbs_mul]; congr 1 <;> omega
  rw [hsign]
  -- Convert `▸` to `eqToHom` and move it out past the two coefficient maps.
  have hqp : q.toNat + p.toNat = p.toNat + q.toNat := by omega
  rw [hcast hqp, gc_map_deg_cast _ hqp, gc_map_deg_cast _ hqp]
  -- Combine the three degree-`(q.toNat+p.toNat)` maps into one and apply the
  -- coefficient/braiding bridge (item 1).
  have hcomb :
      (groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
            (fixedRepMap (A ⊗ B) C φ (U : Subgroup G)) (q.toNat + p.toNat)).hom
          ((groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
              (ContinuousCohomology.tensorCoeff A B (U : Subgroup G)) (q.toNat + p.toNat)).hom
            ((groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
                (β_ (Rep.quotientToInvariants B (U : Subgroup G)) (Rep.quotientToInvariants A
                    (U : Subgroup G))).hom
                  (q.toNat + p.toNat)).hom
              (cupH (Rep.quotientToInvariants B (U : Subgroup G)) (Rep.quotientToInvariants A
                  (U : Subgroup G))
                q.toNat p.toNat y x)))
        = (groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
              (fixedRepMap (B ⊗ A) C ((β_ B A).hom ≫ φ) (U : Subgroup G)) (q.toNat + p.toNat)).hom
            ((groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
                (ContinuousCohomology.tensorCoeff B A (U : Subgroup G)) (q.toNat + p.toNat)).hom
              (cupH (Rep.quotientToInvariants B (U : Subgroup G)) (Rep.quotientToInvariants A
                  (U : Subgroup G))
                q.toNat p.toNat y x)) := by
    have hmor :
        (groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
              (β_ (Rep.quotientToInvariants B (U : Subgroup G)) (Rep.quotientToInvariants A
                  (U : Subgroup G))).hom
                (q.toNat + p.toNat)) ≫
            (groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
              (ContinuousCohomology.tensorCoeff A B (U : Subgroup G)) (q.toNat + p.toNat)) ≫
            (groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
              (fixedRepMap (A ⊗ B) C φ (U : Subgroup G)) (q.toNat + p.toNat))
          = (groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
              (ContinuousCohomology.tensorCoeff B A (U : Subgroup G)) (q.toNat + p.toNat)) ≫
            (groupCohomology.map (MonoidHom.id (G ⧸ (U : Subgroup G)))
              (fixedRepMap (B ⊗ A) C ((β_ B A).hom ≫ φ) (U : Subgroup G)) (q.toNat + p.toNat)) := by
      rw [← groupCohomology.map_id_comp, ← groupCohomology.map_id_comp,
        ← groupCohomology.map_id_comp]
      congr 1
      exact tensorCoeff_braiding_fixedRepMap A B C φ (U : Subgroup G)
    have := congrArg
      (fun m : groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)
          ⊗ Rep.quotientToInvariants A (U : Subgroup G))
            (q.toNat + p.toNat) ⟶
          groupCohomology (Rep.quotientToInvariants C (U : Subgroup G)) (q.toNat + p.toNat) =>
        m.hom (cupH (Rep.quotientToInvariants B (U : Subgroup G)) (Rep.quotientToInvariants A
            (U : Subgroup G))
          q.toNat p.toNat y x)) hmor
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using this
  rw [hcomb]
  -- Reconcile the remaining degree `eqToHom`s (both sides transport the same class
  -- from degree `q.toNat+p.toNat` to `(p+q).toNat`).
  simp only [← ModuleCat.comp_apply, Category.assoc, eqToHom_trans]

omit [TotallyDisconnectedSpace G] in
/-- **Left-slot mirror** of `tensor_tateProfiniteι_hom_ext`: the level-`U`
coprojections `tateProfiniteι A n ⊗ 𝟙_X` into `Ĥⁿ(G, A) ⊗ X` (`n ≥ 1`, where
`Ĥⁿ(G, A) = colimit (finiteLayerSystem A n)`) are jointly epic, because
`tensorRight X` preserves colimits.  Hence a morphism out of `Ĥⁿ(G, A) ⊗ X` is
determined by its finite-layer restrictions along `tateProfiniteι` on the first
factor. -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing): first-factor
-- coprojections jointly epic (tensorRight preserves the inflation colimit)
theorem tensor_tateProfiniteι_hom_ext_left {X Z : ModuleCat.{u} k} (n : ℤ) (hn : ¬ n ≤ 0)
    (f g : tateProfinite A n ⊗ X ⟶ Z)
    (h : ∀ U : OpenNormalSubgroup G,
        MonoidalCategory.tensorHom (tateProfiniteι A n hn U) (𝟙 X) ≫ f =
          MonoidalCategory.tensorHom (tateProfiniteι A n hn U) (𝟙 X) ≫ g) :
    f = g := by
  set F := finiteLayerSystem A n.toNat with hF
  have e : tateProfinite A n = colimit F := tateProfinite_of_pos A n hn
  have step : ∀ j : (OpenNormalSubgroup G)ᵒᵖ,
      (tensorRight X).map (colimit.ι F j) ≫ (eqToHom e.symm ▷ X)
        = MonoidalCategory.tensorHom (tateProfiniteι A n hn (Opposite.unop j)) (𝟙 X) := by
    intro j
    rw [MonoidalCategory.tensorHom_id]
    change (colimit.ι F j ▷ X) ≫ (eqToHom e.symm ▷ X)
      = tateProfiniteι A n hn (Opposite.unop j) ▷ X
    rw [← MonoidalCategory.comp_whiskerRight]
    congr 1
  have key : (eqToHom e.symm ▷ X) ≫ f = (eqToHom e.symm ▷ X) ≫ g := by
    refine (cancel_epi (preservesColimitIso (tensorRight X) F).inv).1 ?_
    refine colimit.hom_ext fun j => ?_
    rw [ι_preservesColimitIso_inv_assoc, ι_preservesColimitIso_inv_assoc]
    have hh := h (Opposite.unop j)
    rw [← step j] at hh
    exact (Category.assoc _ _ f).symm.trans (hh.trans (Category.assoc _ _ g))
  have hiso : (eqToHom e ▷ X) ≫ (eqToHom e.symm ▷ X) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, eqToHom_trans, eqToHom_refl,
      MonoidalCategory.id_whiskerRight]
  calc
    f = (eqToHom e ▷ X) ≫ (eqToHom e.symm ▷ X) ≫ f := by
          rw [← Category.assoc, hiso, Category.id_comp]
    _ = (eqToHom e ▷ X) ≫ (eqToHom e.symm ▷ X) ≫ g := by rw [key]
    _ = g := by rw [← Category.assoc, hiso, Category.id_comp]

omit [TotallyDisconnectedSpace G] in
/-- **Colimit factorization of `tateProfiniteι`.** For `W ≤ U` open normal, the
level-`U` coprojection factors through the level-`W` coprojection along the
inflation transition map of `finiteLayerSystem` (the colimit cocone law). -/
-- blueprint.tex profinite-cohom:colim (cocone law for the inflation coprojections)
theorem tateProfiniteι_factor (n : ℤ) (hn : ¬ n ≤ 0)
    {W U : OpenNormalSubgroup G} (hWU : W ≤ U) :
    tateProfiniteι A n hn U
      = inflationMap (A := A) (show (W : Subgroup G) ≤ (U : Subgroup G) from hWU) n.toNat
          ≫ tateProfiniteι A n hn W := by
  have hw := colimit.w (finiteLayerSystem A n.toNat) (Quiver.Hom.op (homOfLE hWU))
  simp only [tateProfiniteι]
  rw [← Category.assoc]
  exact congrArg (· ≫ eqToHom (tateProfinite_of_pos A n hn).symm) hw.symm

omit [TotallyDisconnectedSpace G] in
/-- **Both-slot diagonal joint epi.** Two morphisms out of
`Ĥᵖ(G, A) ⊗ Ĥᵍ(G, B)` (`p, q ≥ 1`, both factors inflation colimits) that agree
after precomposing the *diagonal* level-`U` coprojections
`tateProfiniteι A p U ⊗ tateProfiniteι B q U` for every open normal `U` are equal.
Descends the `B`-slot (`tensor_tateProfiniteι_hom_ext`) and the `A`-slot
(`tensor_tateProfiniteι_hom_ext_left`), then derives the off-diagonal agreement
from the diagonal hypothesis by factoring both coprojections through a common
refinement `W ≤ V ⊓ U` (`tateProfiniteι_factor`). -/
-- blueprint.tex profinite-cup:pairing (cor:profinite-cup-pairing): both-factor
-- diagonal coprojections jointly epic (double-colimit descent)
theorem tensor_tateProfiniteι_diag_hom_ext {Z : ModuleCat.{u} k}
    (p q : ℤ) (hp : ¬ p ≤ 0) (hq : ¬ q ≤ 0)
    (f g : tateProfinite A p ⊗ tateProfinite B q ⟶ Z)
    (h : ∀ U : OpenNormalSubgroup G,
        MonoidalCategory.tensorHom (tateProfiniteι A p hp U) (tateProfiniteι B q hq U) ≫ f =
          MonoidalCategory.tensorHom (tateProfiniteι A p hp U) (tateProfiniteι B q hq U) ≫ g) :
    f = g := by
  apply tensor_tateProfiniteι_hom_ext (A := B) q hq
  intro U
  apply tensor_tateProfiniteι_hom_ext_left (A := A) p hp
  intro V
  -- reduce the two nested slot-restrictions to a single off-diagonal coprojection
  rw [← Category.assoc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.comp_id, Category.id_comp]
  -- off-diagonal → diagonal via a common refinement `W = V ⊓ U`
  rw [tateProfiniteι_factor A p hp (inf_le_left : V ⊓ U ≤ V),
    tateProfiniteι_factor B q hq (inf_le_right : V ⊓ U ≤ U)]
  simp only [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
  rw [h (V ⊓ U)]

omit [TotallyDisconnectedSpace G] in
/-- **Degree-cast coherence for `tateProfiniteι`.** Transporting the level-`V`
coprojection along a degree equality `d₁ = d₂` commutes past the corresponding
`eqToHom`s on the finite layer and on `tateProfinite`. -/
private theorem tateProfiniteι_deg_cast (C : Rep k G) {d₁ d₂ : ℤ} (hd : d₁ = d₂)
    (hn₁ : ¬ d₁ ≤ 0) (hn₂ : ¬ d₂ ≤ 0) (V : OpenNormalSubgroup G) :
    tateProfiniteι C d₁ hn₁ V ≫ eqToHom (congrArg (tateProfinite C) hd)
      = eqToHom (congrArg (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C
          (V : Subgroup G)) d.toNat) hd)
          ≫ tateProfiniteι C d₂ hn₂ V := by
  subst hd
  simp

omit [TotallyDisconnectedSpace G] in
/-- **Positive-positive graded commutativity for the profinite cup** (blueprint
`cup:assoc-comm`, both-positive range, passed to the profinite limit).  Mirror of
`profiniteCupSwapped_graded_comm` for `p ≥ 1`, `q ≥ 1` (where the swapped variant's
second-factor degree `≤ 0` hypothesis fails, since here both factors are positive).

Since there is no `profiniteCupPos` definition (the positive cup is only
characterized per layer by `profiniteLayerCupPos`, via
`exists_profiniteCupPairingPos`), this is stated in the hypothesis-driven form: for
any profinite cup `cup` characterized by its finite-layer factorization `hcup`
through `profiniteLayerCupPos`, and any braided cup `bsw` characterized by `hbsw`
through the swapped `profiniteLayerCupPos B A C ((β_ B A).hom ≫ φ) q p`, we have
`cup = (-1)^{pq} • (β ≫ bsw)` (degree `q + p = p + q` absorbed by `eqToHom`).

Both profinite factors are inflation colimits, so the descent is through **both**
colimits: joint-epi descent (`tensor_tateProfiniteι_hom_ext` in each slot, off the
diagonal reduced to the diagonal via the colimit transition maps), rewriting `cup`
by `hcup`, `bsw` by `hbsw`, and braiding-naturality of `β_`, reduces the identity
per layer to `profiniteLayerCupPos_graded_comm`.  Consumed by the seam-regime
two-sided δ-cup combinators (`profinite-cup-9-1-2`, `profinite-cup-9-1-3`). -/
-- blueprint.tex cup:assoc-comm (profinite both-positive graded commutativity)
theorem profiniteCupPos_graded_comm (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (p q : ℤ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (cup : tateProfinite A p ⊗ tateProfinite B q ⟶ tateProfinite C (p + q))
    (hcup : ∀ U : OpenNormalSubgroup G,
        MonoidalCategory.tensorHom (tateProfiniteι A p (by omega) U)
              (tateProfiniteι B q (by omega) U) ≫ cup =
          profiniteLayerCupPos A B C φ p q hp hq U ≫
            tateProfiniteι C (p + q) (by omega) U)
    (bsw : tateProfinite B q ⊗ tateProfinite A p ⟶ tateProfinite C (q + p))
    (hbsw : ∀ U : OpenNormalSubgroup G,
        MonoidalCategory.tensorHom (tateProfiniteι B q (by omega) U)
              (tateProfiniteι A p (by omega) U) ≫ bsw =
          profiniteLayerCupPos B A C ((β_ B A).hom ≫ φ) q p hq hp U ≫
            tateProfiniteι C (q + p) (by omega) U) :
    cup = ((-1 : k) ^ (p * q).natAbs) •
        ((β_ (tateProfinite A p) (tateProfinite B q)).hom ≫ bsw ≫
          eqToHom (congrArg (tateProfinite C) (show (q + p : ℤ) = p + q by ring))) := by
  -- Double-colimit joint-epi descent: check the identity after precomposing the
  -- diagonal level-`V` coprojections on both positive factors.
  apply tensor_tateProfiniteι_diag_hom_ext A B p q (by omega) (by omega)
  intro V
  -- Rewrite `cup` by `hcup`, pull the sign scalar out of both sides.
  rw [hcup V, Linear.comp_smul, profiniteLayerCupPos_graded_comm A B C φ p q hp hq V,
    Linear.smul_comp]
  congr 1
  -- Braiding naturality moves the profinite braiding down to the finite-layer
  -- braiding, exposing the swapped diagonal coprojection consumed by `hbsw`;
  -- the residual degree-cast coherence is `tateProfiniteι_deg_cast`.
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_assoc (tateProfiniteι A p (by omega) V)
      (tateProfiniteι B q (by omega) V),
    reassoc_of% (hbsw V),
    tateProfiniteι_deg_cast C (show (q + p : ℤ) = p + q by ring) (by omega) (by omega) V]

end Profinite

end ContinuousCohomology

