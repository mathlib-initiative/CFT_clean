/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Nakayama.ClassModule

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerClassModule

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteLayerDeflation

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNCohTrivialLayer

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeInflation

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.InflationRestrictionDegTwo


/-!
# The residual (quotient-layer) class module: `D^N` is a class module for `Γ/N`

For a **finite** group `Γ`, a normal subgroup `N ⊴ Γ`, and a class module
`D : Rep ℤ Γ` (`TateCohomology.IsClassModule`), the `N`-invariants layer
`Rep.quotientToInvariants D N : Rep ℤ (Γ ⧸ N)` is itself a class module
for the quotient group `Γ ⧸ N`.

This is the residual (quotient-layer) analogue of the already-landed
`TateCohomology.isClassModule_restrict` (restriction to a *subgroup*): the
standard "a quotient / layer of a class formation is again a class formation"
statement.  It supplies the residual fundamental class in
`Ĥ²(Γ⧸N, D^N) ≅ ℤ/|Γ⧸N|`, against which the evaluation pairing
`Hom(A,D)^N ⊗ A^N → D^N` is cupped in the cup-product route to the faithful base
case of the relative Tate–Nakayama Pontryagin duality.

## Reuse / route

`IsClassModule (Rep.quotientToInvariants D N)` quantifies over all subgroups `H ⊆ Γ⧸N`; a
subgroup of `Γ⧸N` is `H = K/N` for `N ⊆ K ⊆ Γ`.  Each layer `Ĥⁱ(K/N, D^N)` is
compared to the layer cohomology of `D` at `K` via the deflation-layer
identifications `ClassFieldTheory.deflationLayerCohH1Iso` /
`deflationLayerCohH2Iso` (`CFT/ClassFormations/FiniteLayerDeflation.lean`), whose
index equality is `deflationLayerIndex_eq`; the cyclicity/order and `Ĥ¹ = 0`
conditions then follow from `hD` at the subgroup `K` (`isClassModule_restrict`),
mirroring the `FormationModule` template
`ClassFieldTheory.FormationModule.isClassModule_fixed`
(`CFT/ClassFormations/FiniteLayerClassModule.lean`).

Cycle-safe: `ClassFormations`-local, imports only `CFT/TateNakayama/*` and
`CFT/ClassFormations/*` (no `CFT/Duality/`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace ClassFieldTheory

universe u

-- `IsClassModule` fixes `k = ℤ` and forces the ambient group into `Type`.
-- Route P (p15-finite-refactor-8-1): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by statements / Mathlib APIs are supplied by explicit
-- `letI : Fintype _ := Fintype.ofFinite _` (proof-irrelevance defeq, Route-P idiom).

variable {Γ : Type} [Group Γ] [Finite Γ]

/-- **Residual degree-1 vanishing** (`tn:class-module`, condition (i) for the
quotient layer).  For a class module `D` over a finite `Γ` and a normal `N ⊴ Γ`,
the first Tate cohomology of every subgroup `H ⊆ Γ⧸N` with coefficients in the
invariants layer `Rep.quotientToInvariants D N` vanishes.

Mathematical content (deferred to the proof task): writing `H = K/N` for
`N ≤ K ≤ Γ`, inflation `Ĥ¹(K/N, D^N) ↪ Ĥ¹(K, D)` is injective (degree-1
inflation–restriction, `TateCohomology.InflationRestriction`), and
`Ĥ¹(K, D) = 0` by `isClassModule_restrict D hD K`; hence `Ĥ¹(K/N, D^N) = 0`. -/
-- blueprint.tex tn:class-module (condition (i), quotient layer) / foundations:inf-res
theorem isZero_tateCohomology_one_fixedRep (N : Subgroup Γ) [N.Normal] [Finite (Γ ⧸ N)]
    (D : Rep ℤ Γ) (hD : TateCohomology.IsClassModule D) (H : Subgroup (Γ ⧸ N)) :
    letI : Fintype ↥H := Fintype.ofFinite _
    Limits.IsZero (tateCohomology (Rep.res H.subtype (Rep.quotientToInvariants D N)) 1) := by
  let : Fintype ↥H := Fintype.ofFinite _
  -- Discrete topology on the finite `Γ`, so every subgroup is open and can be
  -- packaged as an `OpenSubgroup` for the finite-layer identifications.
  let : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  -- `H = K/N` for `K = mk'⁻¹(H)`, an intermediate subgroup `N ≤ K ≤ Γ`.
  set K : Subgroup Γ := H.comap (QuotientGroup.mk' N) with hK
  have hNK : N ≤ K := by
    intro u hu
    simp only [hK, Subgroup.mem_comap, QuotientGroup.mk'_apply]
    rw [(QuotientGroup.eq_one_iff u).mpr hu]
    exact one_mem H
  let : Fintype ↥K := Fintype.ofFinite _
  have : (N.subgroupOf K).Normal := Subgroup.normal_subgroupOf
  let Nopen : OpenSubgroup Γ := ⟨N, isOpen_discrete _⟩
  let Kopen : OpenSubgroup Γ := ⟨K, isOpen_discrete _⟩
  have hNKopen : Nopen ≤ Kopen := hNK
  have : ((Nopen : Subgroup Γ).subgroupOf (Kopen : Subgroup Γ)).Normal :=
    Subgroup.normal_subgroupOf
  -- `layerSubgroup Nopen Kopen = K.map (mk' N) = H` (`map`/`comap` cancel).
  have hLS : layerSubgroup Nopen Kopen = H := by
    change K.map (QuotientGroup.mk' N) = H
    rw [hK, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) H]
  -- (i) `Ĥ¹(K, D) = 0` for the class module `D` at the subgroup `K`, read off as
  -- ordinary group cohomology via the positive-range Tate comparison.
  have hGX : Limits.IsZero (groupCohomology (Rep.res K.subtype D) 1) :=
    ((TateCohomology.isClassModule_iff D).1 hD K).1.of_iso
      (TateCohomology.tateCohomologyIsoGroupCohomology (Rep.res K.subtype D) 1).symm
  -- The inflation `H¹(K/N, D^N) ↪ H¹(K, D)` is a mono into `0`, so its source
  -- `H¹(K/N, D^N) = layerCohH1 D K N` vanishes (degree-1 inflation–restriction;
  -- `isZero_groupCohomology_quotientToInvariants_of` at `n = 1`, whose lower-degree
  -- hypotheses are vacuous).
  have hlayer : Limits.IsZero (layerCohH1 D Kopen Nopen hNKopen) :=
    isZero_groupCohomology_quotientToInvariants_of (N.subgroupOf K) (Rep.res K.subtype D) 1
      le_rfl hGX (fun i hi hle => absurd (le_trans hi hle) (by norm_num))
  -- Transport back to `H = K/N` via the positive-range layer identification.
  rw [← hLS]
  exact hlayer.of_iso (tateFixedIsoLayerCohH1 D Nopen Kopen hNKopen)

/-- **Degree-2 Tate cohomology of the relative invariants layer of a class module.**
For a class module `KD` over a finite group `K` and a normal `N' ⊴ K`, the group
`Ĥ²(K⧸N', KD^{N'})` is cyclic of order `|K⧸N'|`: inflation into the cyclic
`Ĥ²(K, KD) ≅ ℤ/#K` is injective (`Ĥ¹(N', KD) = 0`), and its image, the kernel of the
surjective restriction to `Ĥ²(N', KD) ≅ ℤ/#N'`, has order `#K / #N'`.

The group-theoretic core of `nonempty_tateCohomology_two_fixedRep_equiv`, extracted so
that the quotient-layer statement only carries the `H = K/N` bookkeeping. -/
-- blueprint.tex tn:class-module (condition (ii), quotient layer) / cf:axioms (deflation)
-- Length (≈70 lines): necessary — cyclicity of `Ĥ²(K)`, a generator, surjectivity of
-- restriction from the fundamental-class property, then Lagrange twice; each step is one
-- library lemma plus its instance bookkeeping. This lemma *is* the extraction (it was the middle
-- 80 lines of `nonempty_tateCohomology_two_fixedRep_equiv`); no construction is at fault and the
-- strategy (blueprint's inflation–restriction count) is direct, not circular.
private theorem nonempty_tateCohomology_two_relFixedRep_equiv {K : Type} [Group K] [Finite K]
    (KD : Rep ℤ K) (hKD : TateCohomology.IsClassModule KD) (N' : Subgroup K) [N'.Normal] :
    letI : Fintype (K ⧸ N') := Fintype.ofFinite _
    Nonempty (↥(tateCohomology (ClassFieldTheory.RelativeInflation.fixedRep N' KD) 2)
      ≃+ ZMod (Nat.card (K ⧸ N'))) := by
  classical
  let : Fintype K := Fintype.ofFinite _
  have hKD' := (TateCohomology.isClassModule_iff KD).1 hKD
  -- Degree-1 vanishing `Ĥ¹(N', KD) = 0` (class-module axiom (i) at `N'`).
  have hN1 : Limits.IsZero (tateCohomology (Rep.res N'.subtype KD) 1) := (hKD' N').1
  -- Degree-2 inflation `inf : Ĥ²(K/N', KDᴺ') → Ĥ²(K, KD)` is injective, and its
  -- image is the kernel of restriction (`foundations-inf-res-deg2-exact-1`).
  have hinf_inj := TateCohomology.injective_tateInflation_two N' KD hN1
  have hrange := TateCohomology.range_tateInflation_two_eq_ker_res N' KD hN1
  -- `|Ĥ²(K, KD)| = #K` (class-module condition (ii) at `⊤`).
  have hcardT : Nat.card ↥(tateCohomology KD 2) = Nat.card K :=
    TateCohomology.natCard_tateCohomology_two KD hKD
  -- `Ĥ²(K, KD)` is (additively) cyclic: it is `≃+ ZMod #⊤` via the top-restriction
  -- iso together with class-module axiom (ii) at `⊤`.
  let : Fintype ↥(⊤ : Subgroup K) := Fintype.ofFinite _
  obtain ⟨etop⟩ := (hKD' ⊤).2
  have : IsAddCyclic ↥(tateCohomology KD 2) := by
    have f : ZMod (Nat.card ↥(⊤ : Subgroup K)) ≃+ ↥(tateCohomology KD 2) :=
      etop.symm.trans (TateCohomology.tateCohomologyResTopIso KD 2).toLinearEquiv.toAddEquiv
    exact isAddCyclic_of_surjective f f.surjective
  -- A fundamental class `γ` of `Ĥ²(K, KD)` (a generator).
  obtain ⟨γ, hγtop⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp
    (inferInstance : IsAddCyclic ↥(tateCohomology KD 2))
  have hγF : TateCohomology.IsFundamentalClass KD γ :=
    (TateCohomology.isFundamentalClass_iff KD γ).2 hγtop
  -- Its restriction to `N'` is a fundamental class of `Ĥ²(N', KD)`
  -- (`tateRes_isFundamentalClass`), hence restriction is surjective.
  have hResF := TateCohomology.tateRes_isFundamentalClass KD hKD γ hγF N'
  rw [TateCohomology.isFundamentalClass_iff] at hResF
  set f := (TateCohomology.tateRes KD N' 2).hom.toAddMonoidHom with hfdef
  have hsurj : Function.Surjective ⇑f := by
    rw [← AddMonoidHom.range_eq_top]
    have hmem : (TateCohomology.tateRes KD N' 2).hom γ ∈ f.range := ⟨γ, rfl⟩
    have hle : AddSubgroup.zmultiples ((TateCohomology.tateRes KD N' 2).hom γ) ≤ f.range :=
      AddSubgroup.zmultiples_le.2 hmem
    rw [hResF] at hle
    exact top_le_iff.mp hle
  -- Cardinality bookkeeping: `|ker res| = #K / #N' = |K/N'|`.
  have hquotcard : Nat.card (↥(tateCohomology KD 2) ⧸ f.ker)
      = Nat.card ↥(tateCohomology (Rep.res N'.subtype KD) 2) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
  obtain ⟨eB⟩ := (hKD' N').2
  have hcardB : Nat.card ↥(tateCohomology (Rep.res N'.subtype KD) 2)
      = Nat.card ↥N' := by
    rw [Nat.card_congr eB.toEquiv, Nat.card_zmod]
  have hlagr : Nat.card ↥(tateCohomology KD 2)
      = Nat.card (↥(tateCohomology KD 2) ⧸ f.ker) * Nat.card ↥f.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have hkercard : Nat.card ↥f.ker = Nat.card (K ⧸ N') := by
    have h1 : Nat.card ↥N' * Nat.card ↥f.ker = Nat.card ↥N' * Nat.card (K ⧸ N') := by
      calc Nat.card ↥N' * Nat.card ↥f.ker
          = Nat.card (↥(tateCohomology KD 2) ⧸ f.ker) * Nat.card ↥f.ker := by
            rw [← hcardB, ← hquotcard]
        _ = Nat.card ↥(tateCohomology KD 2) := hlagr.symm
        _ = Nat.card K := hcardT
        _ = Nat.card ↥N' * Nat.card (K ⧸ N') := (Subgroup.card_mul_index N').symm
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  -- `range inf = ker res` has order `|K/N'|`.
  have hrangecard :
      Nat.card ↥(ClassFieldTheory.RelativeInflation.tateInflationHom N' KD 2).range
        = Nat.card (K ⧸ N') := by
    rw [hrange]; exact hkercard
  -- `inf` injective ⇒ source `≃+` its image; the image is a subgroup of the cyclic
  -- `Ĥ²(K, KD)`, hence itself cyclic of order `|K/N'|`, so `≃+ ZMod |K/N'|`.
  have eSrange :
      ↥(tateCohomology (ClassFieldTheory.RelativeInflation.fixedRep N' KD) 2)
        ≃+ ↥(ClassFieldTheory.RelativeInflation.tateInflationHom N' KD 2).range :=
    AddMonoidHom.ofInjective hinf_inj
  exact ⟨hrangecard ▸ (eSrange.trans (zmodAddCyclicAddEquiv inferInstance).symm)⟩

/-- **Residual degree-2 cyclicity and order** (`tn:class-module`, condition (ii)
for the quotient layer).  For a class module `D` over a finite `Γ` and a normal
`N ⊴ Γ`, the second Tate cohomology of every subgroup `H ⊆ Γ⧸N` with coefficients
in the invariants layer `Rep.quotientToInvariants D N` is cyclic of order `#H`.

Mathematical content (deferred to the proof task): writing `H = K/N` for
`N ≤ K ≤ Γ`, inflation `Ĥ²(K/N, D^N) ↪ Ĥ²(K, D)` is injective, and its image is
the unique subgroup of order `[K:N] = #H` inside the cyclic `Ĥ²(K, D) ≅ ℤ/#K`
(deflation of the fundamental class); hence `Ĥ²(K/N, D^N)` is cyclic of order
`#H`. -/
-- blueprint.tex tn:class-module (condition (ii), quotient layer) / cf:axioms (deflation)
-- Length (≈45 lines): the group-theoretic core is extracted
-- (`nonempty_tateCohomology_two_relFixedRep_equiv`); what remains is the `H = K/N` set-up
-- (discrete topology, `Nopen`/`Kopen`, `hLS`) shared with `isZero_tateCohomology_one_fixedRep`,
-- which needs the proof-local `TopologicalSpace Γ := ⊥` and so does not extract cleanly, plus
-- the layer transport. Not circular.
theorem nonempty_tateCohomology_two_fixedRep_equiv (N : Subgroup Γ) [N.Normal]
    [Finite (Γ ⧸ N)] (D : Rep ℤ Γ) (hD : TateCohomology.IsClassModule D)
    (H : Subgroup (Γ ⧸ N)) :
    letI : Fintype ↥H := Fintype.ofFinite _
    Nonempty (↥(tateCohomology (Rep.res H.subtype (Rep.quotientToInvariants D N)) 2)
      ≃+ ZMod (Nat.card ↥H)) := by
  classical
  let : Fintype ↥H := Fintype.ofFinite _
  -- Discrete topology on the finite `Γ`, so every subgroup is open (for the
  -- finite-layer identifications).
  let : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  -- `H = K/N` for `K = mk'⁻¹(H)`, an intermediate subgroup `N ≤ K ≤ Γ`.
  set K : Subgroup Γ := H.comap (QuotientGroup.mk' N) with hK
  have hNK : N ≤ K := by
    intro u hu
    simp only [hK, Subgroup.mem_comap, QuotientGroup.mk'_apply]
    rw [(QuotientGroup.eq_one_iff u).mpr hu]
    exact one_mem H
  let : Fintype ↥K := Fintype.ofFinite _
  set N' : Subgroup ↥K := N.subgroupOf K with hN'
  have : N'.Normal := Subgroup.normal_subgroupOf
  let Nopen : OpenSubgroup Γ := ⟨N, isOpen_discrete _⟩
  let Kopen : OpenSubgroup Γ := ⟨K, isOpen_discrete _⟩
  have hNKopen : Nopen ≤ Kopen := hNK
  have : ((Nopen : Subgroup Γ).subgroupOf (Kopen : Subgroup Γ)).Normal :=
    Subgroup.normal_subgroupOf
  -- `layerSubgroup Nopen Kopen = K.map (mk' N) = H` (`map`/`comap` cancel).
  have hLS : layerSubgroup Nopen Kopen = H := by
    change K.map (QuotientGroup.mk' N) = H
    rw [hK, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) H]
  -- The restriction `KD := D|_K` is a class module for `↥K` (`isClassModule_restrict`);
  -- the group-theoretic core is `nonempty_tateCohomology_two_relFixedRep_equiv`.
  set KD : Rep ℤ ↥K := Rep.res K.subtype D with hKDdef
  obtain ⟨eS⟩ := nonempty_tateCohomology_two_relFixedRep_equiv KD
    (TateCohomology.isClassModule_restrict D hD K) N'
  -- `#(layerSubgroup) = |↥K/N'|` (`quotEquivQuotOfQuot`).
  have e1 : Nat.card ↥(layerSubgroup Nopen Kopen) = Nat.card (↥K ⧸ N') :=
    (Nat.card_congr
      (TateCohomology.quotEquivQuotOfQuot (N : Subgroup Γ) (K : Subgroup Γ)).toEquiv).symm
  -- The bridge `layerCohH2 = groupCohomology (layerCoeff) 2 ≅ Ĥ²(layerCoeff)`.
  have eBridge :
      ↥(layerCohH2 D Kopen Nopen hNKopen)
        ≃+ ↥(tateCohomology
              (ClassFieldTheory.RelativeInflation.fixedRep N' KD) 2) :=
    (TateCohomology.tateCohomologyIsoGroupCohomology
        (ClassFieldTheory.RelativeInflation.fixedRep N' KD) 2).symm.toLinearEquiv.toAddEquiv
  -- Transport everything back from the layer `K/N` to `H` via `hLS`.
  rw [← hLS]
  exact ⟨(tateFixedIsoLayerCohH2 D Nopen Kopen hNKopen).toLinearEquiv.toAddEquiv.trans
    (eBridge.trans (eS.trans (ZMod.ringEquivCongr e1.symm).toAddEquiv))⟩

/-- **The residual class module** (`tn:class-module`, quotient-layer analogue of
`tn:class-module-restriction`).  For a finite group `Γ`, a normal subgroup
`N ⊴ Γ`, and a class module `D : Rep ℤ Γ`, the `N`-invariants layer
`Rep.quotientToInvariants D N : Rep ℤ (Γ ⧸ N)` is a class module for
the quotient group `Γ ⧸ N`.

This is the residual (quotient-layer) analogue of
`TateCohomology.isClassModule_restrict` (restriction to a subgroup): a layer /
quotient of a class formation is again a class formation.  It supplies the
residual fundamental class `Ĥ²(Γ⧸N, D^N) ≅ ℤ/|Γ⧸N|` for the cup-product route to
the faithful base case of the relative Tate–Nakayama Pontryagin duality.

The proof splits the class-module conjunction into the degree-1 vanishing
(`isZero_tateCohomology_one_fixedRep`) and the degree-2 cyclicity/order
(`nonempty_tateCohomology_two_fixedRep_equiv`), which are genuinely distinct
arguments. -/
-- blueprint.tex tn:class-module / tn:class-module-restriction (quotient-layer analogue)
theorem isClassModule_fixedRep (N : Subgroup Γ) [N.Normal] [Finite (Γ ⧸ N)]
    (D : Rep ℤ Γ) (hD : TateCohomology.IsClassModule D) :
    TateCohomology.IsClassModule (Rep.quotientToInvariants D N) := by
  rw [TateCohomology.isClassModule_iff]
  intro H
  exact ⟨isZero_tateCohomology_one_fixedRep N D hD H,
    nonempty_tateCohomology_two_fixedRep_equiv N D hD H⟩

end ClassFieldTheory
