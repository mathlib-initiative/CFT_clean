/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.Axioms

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.ClassModule

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# Part 9: the finite-layer class-module bridge (`cf:inv-map`(ii))

This module bridges the finite-layer *ordinary* cohomology substrate of the
class-formation axioms (`CFT/ClassFormations/AxiomsSubstrate.lean`,
`CFT/ClassFormations/Axioms.lean`) to the Part 5 notion of a **class module**
(`TateCohomology.IsClassModule`, blueprint `\label{tn:class-module}`), so that
the statement `cf:inv-map`(ii) (blueprint `\label{cf:inv-map}`) — "for every open
normal `U ◁ G` the invariants `C^U` form a class module for the finite group
`G/U`" — can be asserted faithfully.

## The impedance mismatch

* `TateCohomology.IsClassModule` is defined on `Rep ℤ H` for a **finite** group
  `H`, using the **full** Tate cohomology `TateCohomology.tateCohomology`
  (negative range included), quantified over *all* subgroups of `H`.
* The class-formation layers (`layerCohH1` / `layerCohH2`) are the *ordinary*
  (positive-degree) `groupCohomology` of the finite quotients `U'/U`, and the
  formation axioms give `Ĥ¹(U'/U, C^U) = 0` and `Ĥ²(U'/U, C^U)` cyclic of order
  `[U':U]` only through that ordinary substrate.

In the positive range Tate cohomology *agrees* with ordinary group cohomology
(`TateCohomology.tateCohomologyIsoGroupCohomology`, blueprint
`\label{foundations:tate-def}`), which is exactly the comparison that lets the
finite-layer axioms feed the class-module conditions.

## Main definitions / statements

* `ClassFieldTheory.layerSubgroup U U'` — the subgroup `U'/U ≤ G/U` (image of
  the open subgroup `U'` under `G ↠ G/U`).
* `ClassFieldTheory.tateFixedIsoLayerCohH1` / `tateFixedIsoLayerCohH2` — the
  positive-range identifications
  `Ĥⁿ(U'/U, (C^U)|_{U'/U}) ≅ Ĥⁿ(U'/U, C^U)` (Tate on `G/U`-subgroups vs. the
  ordinary layer groups `layerCohHⁿ A U' U`), for `n = 1, 2`.
* `ClassFieldTheory.FormationModule.isClassModule_fixed` — the bridge
  (`cf:inv-map`(ii)): a formation module on `A : Rep ℤ G` makes `C^U` a class
  module for `G/U` for every open normal `U ◁ G` (with `G/U` finite).

Proofs are deferred to `class-formations-3-3-2-1`.

## Coefficient specialisation

`IsClassModule` forces `A : Rep ℤ G` (the blueprint's `C` is a `ℤ[G]`-module),
so this file specialises the generic-`k` `FormationModule` to `k = ℤ`; that is a
faithful specialisation of the blueprint, not a weakening.

## Reuse

`IsClassModule` is imported from `TateCohomology.ClassModule` — **not** restated
here. The layer groups/axioms are from `ClassFieldTheory.Axioms`; the fixed
representation `C^U = Rep.quotientToInvariants A U` over `G/U` is
`Rep.quotientToInvariants` (Mathlib); the Tate-vs-ordinary comparison is
`TateCohomology.tateCohomologyIsoGroupCohomology` (Part 1).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ClassFieldTheory

universe u

-- `IsClassModule` forces the ambient group into `Type` (Part 5 fixes `k = ℤ` and
-- `G : Type`); we specialise the profinite base group `G` accordingly.
variable {G : Type} [Group G] [TopologicalSpace G]

/-- The finite-group subgroup `U'/U ≤ G/U` attached to an open subgroup
`U' : OpenSubgroup G` and an open normal `U ◁ G`: the image of `(U' : Subgroup G)`
under the quotient projection `G ↠ G/U`. For `U ≤ U'` this is genuinely `U'/U`. -/
-- blueprint.tex cf:inv-map (ii) (the subgroups `U'/U` of `G/U`)
noncomputable def layerSubgroup (U U' : OpenSubgroup G) [(U : Subgroup G).Normal] :
    Subgroup (G ⧸ (U : Subgroup G)) :=
  (U' : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))

-- Transparent wrapper (the image `Subgroup.map (mk' U) U'`): tagged so consumers see
-- through it without a defeq marker (port standard rule 2).
attribute [implicit_reducible] layerSubgroup

/-- **Tate-vs-ordinary identification in degree 1** (positive range).  For an open
`U' ⊇ U` with `U ◁ G` (and `G/U` finite), the Tate cohomology of the
`G/U`-subgroup `U'/U` with coefficients in `C^U = Rep.quotientToInvariants A U`, in degree `1`,
agrees with the ordinary finite-layer group `layerCohH1 A U' U`
(`= Ĥ¹(U'/U, C^U)` in the ordinary range).  This is the degree-`1` instance of
the Tate-vs-ordinary comparison `foundations:tate-def`, transported along the
identification `U'/U ≅ ↥U' ⧸ (U.subgroupOf U')`. -/
-- blueprint.tex foundations:tate-def / cf:inv-map (ii) (positive-range comparison, n = 1)
noncomputable def tateFixedIsoLayerCohH1 (A : Rep ℤ G) (U U' : OpenSubgroup G)
    (hUU' : U ≤ U') [(U : Subgroup G).Normal]
    [((U : Subgroup G).subgroupOf (U' : Subgroup G)).Normal]
    [Finite (G ⧸ (U : Subgroup G))] :
    letI : Fintype ↥(layerSubgroup U U') := Fintype.ofFinite _
    tateCohomology
        (Rep.res (layerSubgroup U U').subtype (Rep.quotientToInvariants A (U : Subgroup G))) 1
      ≅ layerCohH1 A U' U hUU' :=
  letI : Fintype ↥(layerSubgroup U U') := Fintype.ofFinite _
  letI : Fintype ↥((U' : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))) :=
    Fintype.ofFinite _
  letI : Finite (↥(U' : Subgroup G) ⧸ (U : Subgroup G).subgroupOf (U' : Subgroup G)) :=
    Finite.of_equiv _
      (TateCohomology.quotEquivQuotOfQuot (U : Subgroup G) (U' : Subgroup G)).toEquiv.symm
  letI : Fintype (↥(U' : Subgroup G) ⧸ (U : Subgroup G).subgroupOf (U' : Subgroup G)) :=
    Fintype.ofFinite _
  -- Change of group `U'/U ≅ ↥U' ⧸ U.subgroupOf U'` (Noether I,
  -- `TateCohomology.quotEquivQuotOfQuot`) with the coefficient identification
  -- `(C^U)|_{U'/U} ≅ layerCoeff` (`TateCohomology.resInfCoeffIso`), at the Tate level,
  -- then Tate-vs-ordinary `Ĥ¹ ≅ H¹` (`tateCohomologyIsoGroupCohomology`).
  TateCohomology.tateCohomologyIsoOfCompatiblePair
      (TateCohomology.quotEquivQuotOfQuot (U : Subgroup G) (U' : Subgroup G))
      (TateCohomology.resInfCoeffIso A (U : Subgroup G) (U' : Subgroup G) hUU') 1
    ≪≫ TateCohomology.tateCohomologyIsoGroupCohomology (layerCoeff A U' U) 1

/-- **Tate-vs-ordinary identification in degree 2** (positive range).  For an open
`U' ⊇ U` with `U ◁ G` (and `G/U` finite), the Tate cohomology of the
`G/U`-subgroup `U'/U` with coefficients in `C^U = Rep.quotientToInvariants A U`, in degree `2`,
agrees with the ordinary finite-layer group `layerCohH2 A U' U`
(`= Ĥ²(U'/U, C^U)` in the ordinary range).  Degree-`2` instance of the
Tate-vs-ordinary comparison `foundations:tate-def`. -/
-- blueprint.tex foundations:tate-def / cf:inv-map (ii) (positive-range comparison, n = 2)
noncomputable def tateFixedIsoLayerCohH2 (A : Rep ℤ G) (U U' : OpenSubgroup G)
    (hUU' : U ≤ U') [(U : Subgroup G).Normal]
    [((U : Subgroup G).subgroupOf (U' : Subgroup G)).Normal]
    [Finite (G ⧸ (U : Subgroup G))] :
    letI : Fintype ↥(layerSubgroup U U') := Fintype.ofFinite _
    tateCohomology
        (Rep.res (layerSubgroup U U').subtype (Rep.quotientToInvariants A (U : Subgroup G))) 2
      ≅ layerCohH2 A U' U hUU' :=
  letI : Fintype ↥(layerSubgroup U U') := Fintype.ofFinite _
  letI : Fintype ↥((U' : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))) :=
    Fintype.ofFinite _
  letI : Finite (↥(U' : Subgroup G) ⧸ (U : Subgroup G).subgroupOf (U' : Subgroup G)) :=
    Finite.of_equiv _
      (TateCohomology.quotEquivQuotOfQuot (U : Subgroup G) (U' : Subgroup G)).toEquiv.symm
  letI : Fintype (↥(U' : Subgroup G) ⧸ (U : Subgroup G).subgroupOf (U' : Subgroup G)) :=
    Fintype.ofFinite _
  TateCohomology.tateCohomologyIsoOfCompatiblePair
      (TateCohomology.quotEquivQuotOfQuot (U : Subgroup G) (U' : Subgroup G))
      (TateCohomology.resInfCoeffIso A (U : Subgroup G) (U' : Subgroup G) hUU') 2
    ≪≫ TateCohomology.tateCohomologyIsoGroupCohomology (layerCoeff A U' U) 2

/-- The additive order of the generator `1/n mod ℤ` of `(1/n)ℤ/ℤ` is exactly `n`
(for `n ≠ 0`): `n·(1/n) = 1 ≡ 0`, and no smaller positive multiple `m/n`
(`0 < m < n`) is an integer. -/
-- blueprint.tex cf:axioms (the cyclic target `(1/n)ℤ/ℤ` has order `n`)
theorem addOrderOf_cyclicGen {n : ℕ} (hn : n ≠ 0) : addOrderOf (cyclicGen n) = n := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hncast : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [addOrderOf_eq_iff hnpos]
  refine ⟨?_, ?_⟩
  · change n • qmod (1 / (n : ℚ)) = 0
    rw [qmod, ← map_nsmul, nsmul_eq_mul]
    have : (n : ℚ) * (1 / (n : ℚ)) = 1 := by field_simp
    rw [this, qmodHom, QuotientAddGroup.mk'_apply]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)
  · intro m hmn hm0 hzero
    rw [cyclicGen, qmod, qmodHom] at hzero
    rw [← map_nsmul, nsmul_eq_mul, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hzero
    obtain ⟨z, hz⟩ := hzero
    -- `hz : z • (1 : ℚ) = m * (1/n)`, i.e. `(z : ℚ) = m / n`.
    rw [zsmul_eq_mul, mul_one] at hz
    have hzn : (z : ℚ) * n = m := by rw [hz]; field_simp
    have hzn' : z * (n : ℤ) = m := by exact_mod_cast hzn
    have hmn' : (m : ℤ) < n := by exact_mod_cast hmn
    have hm0' : (0 : ℤ) < m := by exact_mod_cast hm0
    have hn0' : (0 : ℤ) < n := by exact_mod_cast hnpos
    -- `0 < m < n` forces `z ≤ 0` (giving `z·n ≤ 0 < m`) or `z ≥ 1` (giving `n ≤ z·n = m`).
    rcases lt_or_ge z 1 with hz1 | hz1
    · have hzle : z ≤ 0 := by omega
      have : z * (n : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hzle (le_of_lt hn0')
      omega
    · have : (n : ℤ) ≤ z * (n : ℤ) := le_mul_of_one_le_left (le_of_lt hn0') hz1
      omega

/-- The cyclic target `(1/n)ℤ/ℤ` is an abstract cyclic group of order `n`:
`(1/n)ℤ/ℤ ≃+ ℤ/nℤ` (for `n ≠ 0`). Built from the generator `1/n mod ℤ` of order
`n` (`addOrderOf_cyclicGen`). -/
-- blueprint.tex cf:axioms ((1/n)ℤ/ℤ ≅ ℤ/nℤ)
noncomputable def cyclicTargetAddEquivZMod {n : ℕ} (hn : n ≠ 0) :
    cyclicTarget n ≃+ ZMod n := by
  have hcard : Nat.card ↥(cyclicTarget n) = n := by
    rw [cyclicTarget, Nat.card_zmultiples, addOrderOf_cyclicGen hn]
  have hgen : ∀ x : ↥(cyclicTarget n),
      x ∈ AddSubgroup.zmultiples
        (⟨cyclicGen n, AddSubgroup.mem_zmultiples _⟩ : ↥(cyclicTarget n)) := by
    rintro ⟨y, hy⟩
    rw [cyclicTarget, AddSubgroup.mem_zmultiples_iff] at hy
    obtain ⟨k, hk⟩ := hy
    rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  exact (zmodAddEquivOfGenerator hgen hcard).symm

/-- **The finite-layer class-module bridge** (`cf:inv-map`(ii)).  If `A : Rep ℤ G`
carries a formation-module structure (`cf:axioms`), then for every open normal
`U ◁ G` (with `G/U` finite) the invariants `C^U = Rep.quotientToInvariants A U`, viewed as a
`Rep ℤ (G/U)`, form a **class module** for the finite group `G/U` in the sense of
`tn:class-module`.

Proof sketch (deferred to `class-formations-3-3-2-1`): every subgroup of `G/U` is
`U'/U` for an open `U' ⊇ U`; via the positive-range comparisons
`tateFixedIsoLayerCohHⁿ`, condition (i) `Ĥ¹ = 0` follows from formation axiom (I)
(`FormationModule.h1_trivial`), and condition (ii) `Ĥ²` cyclic of order `[U':U] =
#(U'/U)` follows from the invariant isomorphism `FormationModule.inv` onto
`cyclicTarget [U':U] ≅ ℤ/[U':U]`. -/
-- The profinite standing hypothesis of `cf:axioms` (`G` a topological group) is
-- load-bearing here: it makes every intermediate subgroup `U ≤ K ≤ G` open
-- (`Subgroup.isOpen_mono`), which is what realises an arbitrary subgroup of the
-- finite quotient `G/U` as a finite layer `U'/U` of the formation. Without it the
-- preimage `U'` need not be an `OpenSubgroup` and `fm` supplies no data for it.
-- blueprint.tex cf:inv-map (ii)
theorem FormationModule.isClassModule_fixed [IsTopologicalGroup G] {A : Rep ℤ G}
    (fm : FormationModule A) (U : OpenSubgroup G) [(U : Subgroup G).Normal]
    [Finite (G ⧸ (U : Subgroup G))] :
    TateCohomology.IsClassModule (Rep.quotientToInvariants A (U : Subgroup G)) := by
  intro H
  let : Fintype ↥H := Fintype.ofFinite _
  -- `U'` = preimage of `H` under `G ↠ G/U`, an open subgroup containing `U`.
  set K : Subgroup G := H.comap (QuotientGroup.mk' (U : Subgroup G)) with hK
  have hUK : (U : Subgroup G) ≤ K := by
    intro u hu
    simp only [hK, Subgroup.mem_comap, QuotientGroup.mk'_apply]
    have hu1 : ((u : G) : G ⧸ (U : Subgroup G)) = 1 := (QuotientGroup.eq_one_iff u).mpr hu
    rw [hu1]
    exact one_mem H
  have hKopen : IsOpen (K : Set G) := Subgroup.isOpen_mono hUK U.isOpen
  set U' : OpenSubgroup G := ⟨K, hKopen⟩ with hU'
  have hUU' : U ≤ U' := hUK
  have : ((U : Subgroup G).subgroupOf (U' : Subgroup G)).Normal :=
    Subgroup.normal_subgroupOf
  -- `layerSubgroup U U' = H`: `map`/`comap` cancel since `mk' U` is surjective.
  have hLS : layerSubgroup U U' = H := by
    change K.map (QuotientGroup.mk' (U : Subgroup G)) = H
    rw [hK, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) H]
  -- `#H = [U':U]`.
  have hcard : Nat.card ↥(layerSubgroup U U') = layerIndex U' U := by
    rw [layerIndex, Subgroup.relIndex, Subgroup.index]
    exact Nat.card_congr
      (TateCohomology.quotEquivQuotOfQuot (U : Subgroup G) (U' : Subgroup G)).toEquiv.symm
  -- transport both class-module conditions from the layer `U'/U` to `H`.
  rw [← hLS]
  refine ⟨?_, ?_⟩
  · -- (i) `Ĥ¹(U'/U, C^U) = 0` from axiom (I).
    exact (fm.h1_trivial U' U hUU').of_iso (tateFixedIsoLayerCohH1 A U U' hUU')
  · -- (ii) `Ĥ²(U'/U, C^U)` cyclic of order `[U':U] = #(U'/U)`.
    have : Fintype ↥(layerSubgroup U U') := Fintype.ofFinite _
    refine ⟨?_⟩
    rw [hcard]
    exact
      ((tateFixedIsoLayerCohH2 A U U' hUU').toLinearEquiv.toAddEquiv.trans
        ((fm.inv U' U hUU').trans
          (cyclicTargetAddEquivZMod (fm.index_ne_zero U' U hUU'))))

end ClassFieldTheory
