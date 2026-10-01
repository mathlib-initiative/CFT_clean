/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.RestrictedNormSnakeDeflation
import CFT.ClassFormations.RestrictedNormSnake'

/-!
# Restricted norm-snake DEFLATION rows, per-position ambient reps (`CompatibleRestrictedSES'`)

This module is the per-position (multi-ambient) analogue of the coefficient-norm
/ deflation-hom layer of `CFT/ClassFormations/RestrictedNormSnakeDeflation.lean`
(the single-ambient file, `restrictedH0CoeffNorm` ≈ line 180 up to just before
`restrictedNormSnakeQL₀X₃Iso` ≈ line 1290).  It supplies, over a
`CFT.ClassFormations.CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h`
(each position `m ∈ {1,2,3}` carrying its own ambient rep `Aₘ`), the primed
analogues of the two restricted deflation rows `restrictedCoinvDeflHom` /
`restrictedInvDeflHom` and their supporting per-square naturalities.

## Reuse of the position-local coefficient-norm legs (no re-thread needed)

The objectwise coefficient-norm legs of the single-ambient file
— `restrictedH0CoeffNorm`, `restrictedH0CoeffNorm_apply_mk`,
`restrictedH0CoeffNorm_mapsTo_normKer`, `restrictedH0CoeffNormNormKer`,
`restrictedH0CoeffNormNormKer_changeOfGroupIso` (+ `_val`/`_leg_val`),
`restrictedH0CoeffNorm_legPush`, `restrictedH0CoeffNorm_conjLeg_coe`,
`restrictedH0CoeffNorm_normCoinvariantsToInvariants_coe` (+ `_conj_coe`),
`restrictedH0CoeffNormNormKer_self`, `restrictedH0CoeffNormNormKer_comp`,
`restrictedInvToCoinv` (+ `_hom_apply`), `restrictedInvCoeffNormLE` (+ `_coe`),
`restrictedInvCoeffNorm`, and the `subrepUD*` lemmas (`subrepUD_norm_coe`, …) —
are all stated over a **single, generic ambient rep** `A : Rep k G` with
*explicit* submodule arguments `(h SV SU hV hU hcompat)` and NO reference to any
`CompatibleRestrictedSES`.  A deflation leg at position `m` never compares
`A`-vectors across positions, so each of these constructions applies verbatim at
its own ambient `Aₘ` — e.g. `restrictedH0CoeffNorm h D.SV₁ D.SU₁ …` resolves the
ambient rep to `A₁` from `D.SV₁ : Submodule k (Rep.quotientToInvariants A₁ V.toSubgroup)`.  Hence
these are **reused directly** from `RestrictedNormSnakeDeflation.lean` (imported
here); re-threading them under primed names would be pure duplication, forbidden
by the project's reuse discipline.

## What genuinely re-threads: the `CompatibleRestrictedSES'`-indexed layer

Only the declarations that actually take a `CompatibleRestrictedSES` (the two
deflation rows and their per-square naturalities, lines ≈ 959–1241 of the
single-ambient file) need a primed analogue, because they must consume the
per-position structure `CompatibleRestrictedSES'` and its coefficient-family
naturalities `D.coeff_naturality_f`/`_g`.  Their proofs re-thread verbatim per
position; the only edit is the ambient rep in the `congrArg` type ascriptions
(`Rep.quotientToInvariants A …` ⇝ `Rep.quotientToInvariants A₁ …`/`A₂`/`A₃`) and the primed
`restrictedNormSnakeInputV'` / `restrictedNormSnakeInputUD'` snake inputs from
`RestrictedNormSnake'.lean` in place of the single-ambient ones.
-/

universe u

open CategoryTheory CategoryTheory.Limits Representation
open CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.ClassFormations

/-- `Fintype` from `Finite`, as `port-source`'s file-level `attribute [local instance]
Fintype.ofFinite` did (the port standard forbids file-level attributes): the finite-group norms
in the statements below need it. Same idiom as `RestrictedNormSnakeDeflation.lean`. -/
private noncomputable local instance instFintypeOfFiniteRestrictedNormSnakeDeflation' (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

section RestrictedDeflRows'

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)]
  (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h)

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Naturality of `restrictedH0CoeffNorm` on positions 1→2** (per-position; the
`comm₁₂` square of the coinvariants deflation row).  On a coinvariants generator
`⟦x⟧` both sides reduce, via `restrictedH0CoeffNorm_apply_mk` and
`Coinvariants.map_mk`, to the per-position coefficient naturality
`CompatibleRestrictedSES'.coeff_naturality_f`. -/
-- blueprint.tex profinite-cohom:deflation (coinv deflation row naturality, restricted, f, per-pos)
lemma restrictedH0CoeffNorm_naturality_f' :
    restrictedH0CoeffNorm h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁
        ≫ (Rep.coinvariantsFunctor k
            ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map D.subrepUDf
      = (Rep.coinvariantsFunctor k (G ⧸ V.toSubgroup)).map D.fV
        ≫ restrictedH0CoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂ := by
  have key : ∀ x, (restrictedCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂).hom
        (Representation.Coinvariants.mk _ (D.fV.hom x))
      = D.subrepUDf.hom ((restrictedCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁).hom
        (Representation.Coinvariants.mk _ x)) :=
    fun x => congrArg
      (fun φ : Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁ ⟶
          Rep.res (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
            (subrepUD h D.SU₂ D.hU₂) => φ.hom x) D.coeff_naturality_f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using Representation.Coinvariants.induction_on with
  | h x =>
    change Representation.Coinvariants.map _ _ D.subrepUDf.hom
        ((restrictedH0CoeffNorm h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁).hom
          (Representation.Coinvariants.mk _ x))
      = (restrictedH0CoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂).hom
          (Representation.Coinvariants.map _ _ D.fV.hom
            (Representation.Coinvariants.mk _ x))
    rw [restrictedH0CoeffNorm_apply_mk, Representation.Coinvariants.map_mk,
      Representation.Coinvariants.map_mk, restrictedH0CoeffNorm_apply_mk]
    exact congrArg (Representation.Coinvariants.mk _) (key x).symm

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Naturality of `restrictedH0CoeffNorm` on positions 2→3** (per-position),
mirror of `restrictedH0CoeffNorm_naturality_f'`, reducing to
`CompatibleRestrictedSES'.coeff_naturality_g`. -/
-- blueprint.tex profinite-cohom:deflation (coinv deflation row naturality, restricted, g, per-pos)
lemma restrictedH0CoeffNorm_naturality_g' :
    restrictedH0CoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂
        ≫ (Rep.coinvariantsFunctor k
            ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map D.subrepUDg
      = (Rep.coinvariantsFunctor k (G ⧸ V.toSubgroup)).map D.gV
        ≫ restrictedH0CoeffNorm h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ := by
  have key : ∀ x, (restrictedCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃).hom
        (Representation.Coinvariants.mk _ (D.gV.hom x))
      = D.subrepUDg.hom ((restrictedCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂).hom
        (Representation.Coinvariants.mk _ x)) :=
    fun x => congrArg
      (fun φ : Rep.subrepresentation (Rep.quotientToInvariants A₂ V.toSubgroup) D.SV₂ D.hV₂ ⟶
          Rep.res (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
            (subrepUD h D.SU₃ D.hU₃) => φ.hom x) D.coeff_naturality_g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using Representation.Coinvariants.induction_on with
  | h x =>
    change Representation.Coinvariants.map _ _ D.subrepUDg.hom
        ((restrictedH0CoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂).hom
          (Representation.Coinvariants.mk _ x))
      = (restrictedH0CoeffNorm h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃).hom
          (Representation.Coinvariants.map _ _ D.gV.hom
            (Representation.Coinvariants.mk _ x))
    rw [restrictedH0CoeffNorm_apply_mk, Representation.Coinvariants.map_mk,
      Representation.Coinvariants.map_mk, restrictedH0CoeffNorm_apply_mk]
    exact congrArg (Representation.Coinvariants.mk _) (key x).symm

/-- **The restricted coinvariants deflation row** `restrictedCoinvDeflHom'`
(per-position; primed analogue of `restrictedCoinvDeflHom`): the morphism of short
complexes `(restrictedNormSnakeInputV' D).L₁ ⟶ (restrictedNormSnakeInputUD' D).L₁`,
objectwise the restricted coefficient-norm deflation `restrictedH0CoeffNorm` at the
three positions, with commuting squares
`restrictedH0CoeffNorm_naturality_f'`/`_g'`. -/
-- blueprint.tex profinite-cohom:deflation (coinv deflation row, restricted V→U, per-pos)
noncomputable def restrictedCoinvDeflHom' :
    (restrictedNormSnakeInputV' D).L₁ ⟶ (restrictedNormSnakeInputUD' D).L₁ :=
  ShortComplex.homMk
    (restrictedH0CoeffNorm h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁)
    (restrictedH0CoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂)
    (restrictedH0CoeffNorm h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃)
    (restrictedH0CoeffNorm_naturality_f' D) (restrictedH0CoeffNorm_naturality_g' D)

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Coefficient naturality of `restrictedInvCoeffNormLE` on positions 1→2**
(per-position; the invariants-domain mirror of
`restrictedH0CoeffNorm_naturality_f'`).  On a `Q`-invariant generator `t` both
sides reduce, via `restrictedInvCoeffNormLE = restrictedInvToCoinv ≫
restrictedCoeffNormLE`, to `CompatibleRestrictedSES'.coeff_naturality_f`
applied to `t.1`. -/
-- blueprint.tex profinite-cohom:deflation (inv deflation-row naturality, restricted, f, per-pos)
lemma restrictedInvCoeffNormLE_naturality_f' :
    restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ ≫ D.subrepUDf
      = (Rep.quotientToInvariantsFunctor (k := k)
            (quotOfQuot V.toSubgroup U.toSubgroup)).map D.fV
        ≫ restrictedInvCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂ := by
  have key : ∀ x, (restrictedCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂).hom
        (Representation.Coinvariants.mk _ (D.fV.hom x))
      = D.subrepUDf.hom ((restrictedCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁).hom
        (Representation.Coinvariants.mk _ x)) :=
    fun x => congrArg
      (fun φ : Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁ ⟶
          Rep.res (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
            (subrepUD h D.SU₂ D.hU₂) => φ.hom x) D.coeff_naturality_f
  refine Rep.hom_ext ?_
  ext t
  exact (key t.1).symm

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Coefficient naturality of `restrictedInvCoeffNormLE` on positions 2→3**
(per-position), mirror of `restrictedInvCoeffNormLE_naturality_f'`, reducing to
`CompatibleRestrictedSES'.coeff_naturality_g`. -/
-- blueprint.tex profinite-cohom:deflation (inv deflation-row naturality, restricted, g, per-pos)
lemma restrictedInvCoeffNormLE_naturality_g' :
    restrictedInvCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂ ≫ D.subrepUDg
      = (Rep.quotientToInvariantsFunctor (k := k)
            (quotOfQuot V.toSubgroup U.toSubgroup)).map D.gV
        ≫ restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ := by
  have key : ∀ x, (restrictedCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃).hom
        (Representation.Coinvariants.mk _ (D.gV.hom x))
      = D.subrepUDg.hom ((restrictedCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂).hom
        (Representation.Coinvariants.mk _ x)) :=
    fun x => congrArg
      (fun φ : Rep.subrepresentation (Rep.quotientToInvariants A₂ V.toSubgroup) D.SV₂ D.hV₂ ⟶
          Rep.res (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
            (subrepUD h D.SU₃ D.hU₃) => φ.hom x) D.coeff_naturality_g
  refine Rep.hom_ext ?_
  ext t
  exact (key t.1).symm

/-- **The invariants identity-inclusion row** `restrictedInvInclRow'`
(per-position): the morphism of short complexes objectwise the WELL-DEFINED
identity inclusion `invariantsInclToFixed`, with squares
`invariantsInclToFixed_naturality`.  Primed analogue of `restrictedInvInclRow`. -/
-- blueprint.tex profinite-cohom:deflation (ii) (inv identity-inclusion row, G/V, Q, per-pos)
noncomputable def restrictedInvInclRow' :
    (ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.invariantsFunctor k (G ⧸ V.toSubgroup))
      ⟶ ((ShortComplex.mk D.fV D.gV D.zeroV).map
            (Rep.quotientToInvariantsFunctor (k := k)
              (quotOfQuot V.toSubgroup U.toSubgroup))).map
          (Rep.invariantsFunctor k
            ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) :=
  ShortComplex.homMk
    (ModuleCat.ofHom (invariantsInclToFixed
      (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)
      (quotOfQuot V.toSubgroup U.toSubgroup)))
    (ModuleCat.ofHom (invariantsInclToFixed
      (Rep.subrepresentation (Rep.quotientToInvariants A₂ V.toSubgroup) D.SV₂ D.hV₂)
      (quotOfQuot V.toSubgroup U.toSubgroup)))
    (ModuleCat.ofHom (invariantsInclToFixed
      (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃)
      (quotOfQuot V.toSubgroup U.toSubgroup)))
    (invariantsInclToFixed_naturality (quotOfQuot V.toSubgroup U.toSubgroup) D.fV)
    (invariantsInclToFixed_naturality (quotOfQuot V.toSubgroup U.toSubgroup) D.gV)

/-- **The invariants-domain coefficient-norm row** `restrictedInvCoeffNormRow'`
(per-position): the morphism of short complexes `(mk D.fV D.gV D.zeroV).map (·^Q)
  ⟶ D.subrepUDShortComplex`, objectwise the honest invariants-domain coefficient
norm `restrictedInvCoeffNormLE`, with squares
`restrictedInvCoeffNormLE_naturality_f'`/`_g'`.  Primed analogue of
`restrictedInvCoeffNormRow`. -/
-- blueprint.tex profinite-cohom:deflation (inv-domain coeff-norm row, restricted V→U, per-pos)
noncomputable def restrictedInvCoeffNormRow' :
    (ShortComplex.mk D.fV D.gV D.zeroV).map
        (Rep.quotientToInvariantsFunctor (k := k) (quotOfQuot V.toSubgroup U.toSubgroup))
      ⟶ D.subrepUDShortComplex :=
  ShortComplex.homMk
    (restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁)
    (restrictedInvCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂)
    (restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃)
    (restrictedInvCoeffNormLE_naturality_f' D) (restrictedInvCoeffNormLE_naturality_g' D)

/-- **The restricted invariants deflation row** `restrictedInvDeflHom'`
(per-position; primed analogue of `restrictedInvDeflHom`): the morphism of short
complexes `(restrictedNormSnakeInputV' D).L₂ ⟶ (restrictedNormSnakeInputUD' D).L₂`,
obtained by pasting the identity-inclusion row `restrictedInvInclRow'` with the
`(G/V)/Q`-invariants image of the coefficient-norm row
`restrictedInvCoeffNormRow'`.  Objectwise its legs are the restricted invariants
deflation legs `restrictedInvCoeffNorm`. -/
-- blueprint.tex profinite-cohom:deflation (inv deflation row, restricted V→U, per-pos)
noncomputable def restrictedInvDeflHom' :
    (restrictedNormSnakeInputV' D).L₂ ⟶ (restrictedNormSnakeInputUD' D).L₂ :=
  restrictedInvInclRow' D
    ≫ (Rep.invariantsFunctor k
        ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).mapShortComplex.map
      (restrictedInvCoeffNormRow' D)

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- The objectwise position-`1` leg of `restrictedInvDeflHom'`. -/
lemma restrictedInvDeflHom_τ₁' :
    (restrictedInvDeflHom' D).τ₁
      = restrictedInvCoeffNorm h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- The objectwise position-`2` leg of `restrictedInvDeflHom'`. -/
lemma restrictedInvDeflHom_τ₂' :
    (restrictedInvDeflHom' D).τ₂
      = restrictedInvCoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂ :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- The objectwise position-`3` leg of `restrictedInvDeflHom'`. -/
lemma restrictedInvDeflHom_τ₃' :
    (restrictedInvDeflHom' D).τ₃
      = restrictedInvCoeffNorm h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- The `f` map of the source row `(restrictedNormSnakeInputV' D).L₂`. -/
lemma restrictedNormSnakeInputV'_L₂_f' :
    (restrictedNormSnakeInputV' D).L₂.f
      = (Rep.invariantsFunctor k (G ⧸ V.toSubgroup)).map D.fV :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- The `g` map of the source row `(restrictedNormSnakeInputV' D).L₂`. -/
lemma restrictedNormSnakeInputV'_L₂_g' :
    (restrictedNormSnakeInputV' D).L₂.g
      = (Rep.invariantsFunctor k (G ⧸ V.toSubgroup)).map D.gV :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- The `f` map of the target row `(restrictedNormSnakeInputUD' D).L₂`. -/
lemma restrictedNormSnakeInputUD'_L₂_f' :
    (restrictedNormSnakeInputUD' D).L₂.f
      = (Rep.invariantsFunctor k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map D.subrepUDf :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- The `g` map of the target row `(restrictedNormSnakeInputUD' D).L₂`. -/
lemma restrictedNormSnakeInputUD'_L₂_g' :
    (restrictedNormSnakeInputUD' D).L₂.g
      = (Rep.invariantsFunctor k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map D.subrepUDg :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Naturality of `restrictedInvCoeffNorm` on positions 1→2** (per-position),
realised as the `comm₁₂` of `restrictedInvDeflHom'`. -/
-- blueprint.tex profinite-cohom:deflation (inv deflation-row naturality, restricted, f, per-pos)
lemma restrictedInvCoeffNorm_naturality_f' :
    restrictedInvCoeffNorm h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁
        ≫ (Rep.invariantsFunctor k
            ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map D.subrepUDf
      = (Rep.invariantsFunctor k (G ⧸ V.toSubgroup)).map D.fV
        ≫ restrictedInvCoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂ :=
  (restrictedInvInclRow' D
    ≫ (Rep.invariantsFunctor k
        ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).mapShortComplex.map
      (restrictedInvCoeffNormRow' D)).comm₁₂

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Naturality of `restrictedInvCoeffNorm` on positions 2→3** (per-position),
realised as the `comm₂₃` of `restrictedInvDeflHom'`. -/
-- blueprint.tex profinite-cohom:deflation (inv deflation-row naturality, restricted, g, per-pos)
lemma restrictedInvCoeffNorm_naturality_g' :
    restrictedInvCoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂
        ≫ (Rep.invariantsFunctor k
            ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map D.subrepUDg
      = (Rep.invariantsFunctor k (G ⧸ V.toSubgroup)).map D.gV
        ≫ restrictedInvCoeffNorm h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ :=
  (restrictedInvInclRow' D
    ≫ (Rep.invariantsFunctor k
        ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).mapShortComplex.map
      (restrictedInvCoeffNormRow' D)).comm₂₃

end RestrictedDeflRows'

/-! ### Reuse of the position-agnostic kernel/cokernel/coinv/inv change-of-group conjugation isos

The deliverable's `restrictedNormKerConjIso'`,
`restrictedH0CoeffNormNormCoker_changeOfGroupIso'`, `restrictedNormCokerConjIso'`,
`restrictedH0CoeffNormCoinvariants_changeOfGroupIso'`,
`restrictedH0CoeffNormInvariants_changeOfGroupIso'` and
`restrictedH0CoeffNormCoinvariants_changeOfGroupIso_norm_comm'` are exactly the
single-ambient conjugation isos of `RestrictedNormSnakeDeflation.lean`
(sections `RestrictedNormKerConj` / `RestrictedNormCokerConj` /
`RestrictedNormCoinvConj`).  Those declarations are stated over a **single generic
ambient rep** `A : Rep k G` with *explicit* arguments `(h SU hU)` and carry NO
`CompatibleRestrictedSES` dependence at all: they compare only `A`-vectors at ONE
position (`subrepUD → subrep_U` over that position's ambient).  At position `m`
the ambient is fixed to `Aₘ` by the concrete `SU`/`hU` supplied (e.g.
`restrictedNormCokerConjIso h D.SU₁ D.hU₁` resolves `A := A₁` from
`D.SU₁ : Submodule k (Rep.quotientToInvariants A₁ U.toSubgroup)`).  Re-threading them under primed
names would be pure duplication, forbidden by the project's reuse discipline —
so they are **reused directly** (imported here), exactly as the coeff-norm layer
of `…-3-3-3-3-1` reused `restrictedH0CoeffNorm*` / `restrictedInvCoeffNorm*`.

## What genuinely re-threads: the `CompatibleRestrictedSES'`-indexed layer

Only the declarations that actually take a `CompatibleRestrictedSES` need a primed
analogue, because they must consume the per-position structure
`CompatibleRestrictedSES'` and the primed `Q`-invariants short-exactness
`restrictedShortExactQ'` from `RestrictedNormSnake'.lean`: the two presentation
isos, the two outer-leg transports, and the four kernel/cokernel bridges.  Their
bodies re-thread verbatim per position; the only edit is the ambient rep in the
explicit `Rep.quotientToInvariants A …` occurrences
(`Rep.quotientToInvariants A₁ …` at position 1 for the
cokernel bridges, `Rep.quotientToInvariants A₃ …` at position 3 for the kernel bridges), the
primed structure `CompatibleRestrictedSES'`, and `restrictedShortExactQ'` in place
of the single-ambient `restrictedShortExactQ`. -/

section RestrictedNormSnakePresentationIso'

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)]

/-- **Restricted `Ĥ⁻¹`/kernel-side presentation iso, per-position picture.**
Primed analogue of `restrictedNormSnakeQL₀X₃Iso`: the whole-layer
`normSnakeL₀X₃Iso` instantiated at the primed `Q`-invariants short-exactness
`restrictedShortExactQ' D` (`= D.shortExactVQ`).  The codomain is spelled as the
declared codomain of `normSnakeL₀X₃Iso` (the honest tying-norm kernel
`kernel N_{X₃}` in the `Q`-invariants presentation), which is defeq to the
inferred type; giving it explicitly pins the finite-group instances so the three
ambient reps `A₁ A₂ A₃` no longer stall Fintype-instance resolution. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les
-- (kernel presentation iso, Q-invariants picture, per-pos)
noncomputable def restrictedNormSnakeQL₀X₃Iso'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h)
    (hSEQ : D.QShortExact) :
    (normSnakeInput hSEQ).L₀.X₃ ≅
      Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map
          (Rep.quotientToInvariantsFunctor (k := k)
            (quotOfQuot V.toSubgroup U.toSubgroup))).X₃)) :=
  normSnakeL₀X₃Iso hSEQ

/-- **Restricted `Ĥ⁰`/cokernel-side presentation iso, per-position picture.**
Primed analogue of `restrictedNormSnakeQL₃X₁Iso`: the whole-layer
`normSnakeL₃X₁Iso` instantiated at `restrictedShortExactQ' D`.  Codomain spelled
as the declared codomain of `normSnakeL₃X₁Iso` (the honest tying-norm cokernel
`cokernel N_{X₁}`), defeq to the inferred type; see
`restrictedNormSnakeQL₀X₃Iso'` for why it is given explicitly. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les
-- (cokernel presentation iso, Q-invariants picture, per-pos)
noncomputable def restrictedNormSnakeQL₃X₁Iso'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h)
    (hSEQ : D.QShortExact) :
    (normSnakeInput hSEQ).L₃.X₁ ≅
      Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map
          (Rep.quotientToInvariantsFunctor (k := k)
            (quotOfQuot V.toSubgroup U.toSubgroup))).X₁)) :=
  normSnakeL₃X₁Iso hSEQ

end RestrictedNormSnakePresentationIso'

section RestrictedNormSnakeCokerLeg'

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite (G ⧸ V.toSubgroup)]

-- Kept suppression (TechDebt.md Part I §12): `linter.defProp` asks for `theorem`, which changes
-- the `port-source` signature the textual sigdiff compares; the proof-valued `def` is kept.
set_option linter.defProp false in
/-- **Restricted cokernel-side (`Ĥ⁰`, `f₃.τ₁`) outer-leg transport, per-position
`Q`-invariants picture.**  Primed analogue of `restrictedNormSnakeQ_e_cok`: the
`e_cok` step is PURE REUSE of the whole-layer
`preserves_cokernel_iso_comp_cokernel_map` at `G ⧸ V`, subgroup
`Q := quotOfQuot V U`, instantiated at `hT := D.shortExactV`,
`hT' := restrictedShortExactQ' D`.  Type left INFERRED for the Fintype-instance
reason noted in `restrictedNormSnakeQL₀X₃Iso'`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les
-- (cokernel-leg transport, Q-invariants picture, per-pos)
noncomputable def restrictedNormSnakeQ_e_cok'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h)
    (hSEQ : D.QShortExact) :=
  (Limits.preserves_cokernel_iso_comp_cokernel_map (G := ShortComplex.π₁)
      (f := normVert (ShortComplex.mk D.fV D.gV D.zeroV))
      (normVert ((ShortComplex.mk D.fV D.gV D.zeroV).map
        (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))))
      (coinvDeflHom D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
        hSEQ)
      (invDeflHom D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
        hSEQ)
      (coinvDeflHom_comp_normVert D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
        hSEQ).symm).symm

end RestrictedNormSnakeCokerLeg'

section RestrictedNormSnakeKerLeg'

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite (G ⧸ V.toSubgroup)]

-- Kept suppression (TechDebt.md Part I §12): `linter.defProp` asks for `theorem`, which changes
-- the `port-source` signature the textual sigdiff compares; the proof-valued `def` is kept.
set_option linter.defProp false in
/-- **Restricted kernel-side (`Ĥ⁻¹`, `f₀.τ₃`) outer-leg transport, per-position
`Q`-invariants picture.**  Primed analogue of `restrictedNormSnakeQ_e_ker`: the
`e_ker` step is PURE REUSE of the whole-layer
`kernel_map_comp_preserves_kernel_iso_inv` at `G ⧸ V`, subgroup
`Q := quotOfQuot V U`, instantiated at `hT := D.shortExactV`,
`hT' := restrictedShortExactQ' D` (NOT `.symm`, unlike the cokernel leg).  Type
left INFERRED for the Fintype-instance reason. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les
-- (kernel-leg transport, Q-invariants picture, per-pos)
noncomputable def restrictedNormSnakeQ_e_ker'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h)
    (hSEQ : D.QShortExact) :=
  Limits.kernel_map_comp_preserves_kernel_iso_inv (G := ShortComplex.π₃)
      (f := normVert (ShortComplex.mk D.fV D.gV D.zeroV))
      (normVert ((ShortComplex.mk D.fV D.gV D.zeroV).map
        (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))))
      (coinvDeflHom D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
        hSEQ)
      (invDeflHom D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
        hSEQ)
      (coinvDeflHom_comp_normVert D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
        hSEQ).symm

end RestrictedNormSnakeKerLeg'

section RestrictedNormSnakeBridge'

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite (G ⧸ V.toSubgroup)]

/-- **The BRIDGE cokernel morphism** `cokernel N_{(subrep_V₁)^Q} ⟶ cokernel
N_{subrep_U₁}` (per-position, position 1 ambient `A₁`).  Primed analogue of
`restrictedNormCokerBridge`: the honest `cokernel.map` induced by the
invariants-domain coefficient-norm leg
`restrictedInvCoeffNormLE : (subrep_V₁)^Q ⟶ subrepUD` (tied by
`normCoinvariantsToInvariants_naturality`), post-composed with the change-of-group
cokernel conjugation `restrictedNormCokerConjIso h D.SU₁ D.hU₁` (reused; ambient
resolves to `A₁`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (BRIDGE cokernel morphism, Q-invariants → G/U picture, per-pos)
noncomputable def restrictedNormCokerBridge'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        ((Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup)
            D.SV₁ D.hV₁).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup))) ⟶
      Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A₁ U.toSubgroup) D.SU₁ D.hU₁)) :=
  Limits.cokernel.map
      (normCoinvariantsToInvariants.{u, u}
        ((Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup)
            D.SV₁ D.hV₁).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup)))
      (normCoinvariantsToInvariants.{u, u}
        (subrepUD.{u, u} h D.SU₁ D.hU₁ :
          Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)))
      ((Rep.coinvariantsFunctor k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁))
      ((Rep.invariantsFunctor k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁))
      (normCoinvariantsToInvariants_naturality
        (restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁)).symm
    ≫ (restrictedNormCokerConjIso h D.SU₁ D.hU₁).hom

/-- **The functor-image-domain BRIDGE cokernel morphism** (primed analogue of
`restrictedNormCokerBridge_a`, position 1 ambient `A₁`).  The SAME morphism as
`restrictedNormCokerBridge' D` with its domain cokernel spelled in the
functor-image form that `restrictedNormSnakeQL₃X₁Iso' D` lands its codomain in, so
the two compose syntactically; the funcimg↔unfolded Rep seam is crossed once via a
cheap `eqToHom (rfl : …)`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (BRIDGE cokernel morphism, functor-image domain, per-pos)
noncomputable def restrictedNormCokerBridge_a'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₁)) ⟶
      Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A₁ U.toSubgroup) D.SU₁ D.hU₁)) :=
  Limits.cokernel.map
      (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₁))
      (normCoinvariantsToInvariants.{u, u}
        (subrepUD.{u, u} h D.SU₁ D.hU₁ :
          Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)))
      ((Rep.coinvariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (eqToHom (rfl : ((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor
            (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₁
            = (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup)
                D.SV₁ D.hV₁).quotientToInvariants
                (quotOfQuot V.toSubgroup U.toSubgroup))
          ≫ restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁))
      ((Rep.invariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (eqToHom (rfl : ((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor
            (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₁
            = (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup)
                D.SV₁ D.hV₁).quotientToInvariants
                (quotOfQuot V.toSubgroup U.toSubgroup))
          ≫ restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁))
      (normCoinvariantsToInvariants_naturality
        (eqToHom (rfl : ((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor
            (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₁
            = (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup)
                D.SV₁ D.hV₁).quotientToInvariants
                (quotOfQuot V.toSubgroup U.toSubgroup))
          ≫ restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁)).symm
    ≫ (restrictedNormCokerConjIso h D.SU₁ D.hU₁).hom

/-- **The BRIDGE kernel morphism** `kernel N_{(subrep_V₃)^Q} ⟶ kernel N_{subrep_U₃}`
(per-position, position 3 ambient `A₃`).  Kernel-side mirror of
`restrictedNormCokerBridge'`: honest `kernel.map` induced by
`restrictedInvCoeffNormLE : (subrep_V₃)^Q ⟶ subrepUD` (tied by
`normCoinvariantsToInvariants_naturality`), post-composed with
`restrictedNormKerConjIso h D.SU₃ D.hU₃` (reused; ambient resolves to `A₃`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (BRIDGE kernel morphism, Q-invariants → G/U picture, per-pos)
noncomputable def restrictedNormKerBridge'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    Limits.kernel (normCoinvariantsToInvariants.{u, u}
        ((Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup)
            D.SV₃ D.hV₃).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup))) ⟶
      Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup) D.SU₃ D.hU₃)) :=
  Limits.kernel.map
      (normCoinvariantsToInvariants.{u, u}
        ((Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup)
            D.SV₃ D.hV₃).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup)))
      (normCoinvariantsToInvariants.{u, u}
        (subrepUD.{u, u} h D.SU₃ D.hU₃ :
          Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)))
      ((Rep.coinvariantsFunctor k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃))
      ((Rep.invariantsFunctor k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃))
      (normCoinvariantsToInvariants_naturality
        (restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃)).symm
    ≫ (restrictedNormKerConjIso h D.SU₃ D.hU₃).hom

/-- **The functor-image-domain BRIDGE kernel morphism** (kernel mirror of
`restrictedNormCokerBridge_a'`, position 3 ambient `A₃`).  The SAME morphism as
`restrictedNormKerBridge' D` with its domain kernel spelled in the funcimg form
that `restrictedNormSnakeQL₀X₃Iso' D` lands its `.hom` codomain in; the
funcimg↔unfolded seam is crossed once via a cheap `eqToHom (rfl : …)`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (BRIDGE kernel morphism, functor-image domain, per-pos)
noncomputable def restrictedNormKerBridge_a'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h) :
    Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₃)) ⟶
      Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup) D.SU₃ D.hU₃)) :=
  Limits.kernel.map
      (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₃))
      (normCoinvariantsToInvariants.{u, u}
        (subrepUD.{u, u} h D.SU₃ D.hU₃ :
          Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)))
      ((Rep.coinvariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (eqToHom (rfl : ((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor
            (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₃
            = (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup)
                D.SV₃ D.hV₃).quotientToInvariants
                (quotOfQuot V.toSubgroup U.toSubgroup))
          ≫ restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃))
      ((Rep.invariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (eqToHom (rfl : ((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor
            (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₃
            = (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup)
                D.SV₃ D.hV₃).quotientToInvariants
                (quotOfQuot V.toSubgroup U.toSubgroup))
          ≫ restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃))
      (normCoinvariantsToInvariants_naturality
        (eqToHom (rfl : ((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor
            (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₃
            = (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup)
                D.SV₃ D.hV₃).quotientToInvariants
                (quotOfQuot V.toSubgroup U.toSubgroup))
          ≫ restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃)).symm
    ≫ (restrictedNormKerConjIso h D.SU₃ D.hU₃).hom

end RestrictedNormSnakeBridge'

section RestrictedNormCokerLegTransport'

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite (G ⧸ V.toSubgroup)]

/-- **The transported cokernel leg** `cokernel N_{subrep_V₁} ⟶ cokernel
N_{subrep_U₁}` (item 1 of the cokernel-leg construction crux).  Built as the
honest step-A `cokernel.map` (left leg the coinvariants coefficient-norm
`h0CoeffNorm subrep_V₁ Q`, right leg the identity inclusion
`invariantsInclToFixed subrep_V₁ Q`, tied by the honest
`normCoinvariantsToInvariants_comp_invariantsInclToFixed`) followed by the BRIDGE
`restrictedNormCokerBridge'`.  This is NOT a single `cokernel.map` with a
subrepUD-level tie (that recipe is off by `|Q|`; see the section docstring, the
grandparent `…-1-2` notes, and the module header `|Q|` obstruction). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (transported cokernel leg N_{subrep_V₁} → N_{subrep_U₁}, honest composite)
noncomputable def restrictedNormCokerLegTransport' (D : CompatibleRestrictedSES' (A₁ := A₁)
    (A₂ := A₂) (A₃ := A₃) h) :
    Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)) ⟶
      Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A₁ U.toSubgroup) D.SU₁ D.hU₁)) :=
  Limits.cokernel.map
      (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁))
      (normCoinvariantsToInvariants.{u, u}
        ((Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup)
            D.SV₁ D.hV₁).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup)))
      (h0CoeffNorm (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)
        (quotOfQuot V.toSubgroup U.toSubgroup))
      (ModuleCat.ofHom (invariantsInclToFixed
        (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)
        (quotOfQuot V.toSubgroup U.toSubgroup)))
      (normCoinvariantsToInvariants_comp_invariantsInclToFixed
        (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)
        (quotOfQuot V.toSubgroup U.toSubgroup))
    ≫ restrictedNormCokerBridge' D

/-- **The functor-image-form transported cokernel leg** (task …-3-3-1-2-3).
The SAME morphism as `restrictedNormCokerLegTransport' D`, routed through the
*functor-image* intermediate cokernel: the whole-layer honest step-A
`cokernel.map N_{subrep_V₁} N_{funcimg X₁}` (right leg the identity inclusion
`invariantsInclToFixed`, tied by `normCoinvariantsToInvariants_comp_invariantsInclToFixed`)
followed by the functor-image BRIDGE `restrictedNormCokerBridge_a'`.  Because its
intermediate cokernel is spelled in the functor-image form that the presentation
iso `restrictedNormSnakeQL₃X₁Iso'` produces, it composes syntactically with the
`normSnakeCokerLeg_e_cok` cokernel-leg square; and it is DEFINITIONALLY equal to
`restrictedNormCokerLegTransport' D` (see `restrictedNormCokerLegTransport_a_eq'`).
This lets the deliverable `restrictedNormSnakeCokerLeg_subrepU'`
(task …-3-3-1-2-2) conclude without a residual funcimg↔unfolded seam. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (transported cokernel leg, functor-image form, matching the presentation iso)
noncomputable def restrictedNormCokerLegTransport_a' (D : CompatibleRestrictedSES' (A₁ := A₁)
    (A₂ := A₂) (A₃ := A₃) h) :
    Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)) ⟶
      Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A₁ U.toSubgroup) D.SU₁ D.hU₁)) :=
  Limits.cokernel.map
      (normCoinvariantsToInvariants.{u, u} (Rep.subrepresentation
          (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁))
      (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₁))
      (h0CoeffNorm (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)
          (quotOfQuot V.toSubgroup U.toSubgroup))
      (ModuleCat.ofHom (invariantsInclToFixed (Rep.subrepresentation
          (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)
        (quotOfQuot V.toSubgroup U.toSubgroup)))
      (normCoinvariantsToInvariants_comp_invariantsInclToFixed (Rep.subrepresentation
          (Rep.quotientToInvariants A₁ V.toSubgroup) D.SV₁ D.hV₁)
        (quotOfQuot V.toSubgroup U.toSubgroup))
    ≫ restrictedNormCokerBridge_a' D

/-- The functor-image-form leg `restrictedNormCokerLegTransport_a'` is the SAME
morphism as the unfolded-form `restrictedNormCokerLegTransport'` (they differ only
in the syntactic spelling of the intermediate `Q`-invariants cokernel, which are
definitionally equal via `((…).map (quotientToInvariantsFunctor Q)).X₁
= subrep_V₁.quotientToInvariants Q`).  With the universe pin in place this holds by
`rfl`.  Task …-3-3-1-2-2 uses this to rewrite the deliverable's RHS. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i) (funcimg-form leg = unfolded leg)
theorem restrictedNormCokerLegTransport_a_eq' (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂)
    (A₃ := A₃) h) :
    restrictedNormCokerLegTransport_a' D = restrictedNormCokerLegTransport' D :=
  rfl
/-- **Object bridge for the cokernel-side leg** (technique 1/3, ELABORATION.md).
The honest-`Q` presentation cokernel appears in two definitionally-equal but
syntactically-distinct forms: the *functor-image* form
`((…).map (quotientToInvariantsFunctor Q)).X₁` (universe-annotated `.{u,u}`)
produced by `restrictedNormSnakeQL₃X₁Iso'`, and the *unfolded* form
`subrep_V₁.quotientToInvariants Q` (universe-inferred) used by
`restrictedNormCokerBridge'`.  The two ends carry deliberately DIFFERENT universe
annotations so that composing `iso.hom ≫ eqToHom this ≫ BRIDGE` matches BOTH
neighbours syntactically — otherwise `isDefEq` unifies through `Rep.ρ` and diverges
(4M heartbeats / 273s, ELABORATION.md meta-rule).  The proof rewrites the cheap
object-level `rfl` and closes on the universe-only residue. -/
theorem restrictedNormSnakeQ_cokObjEq' (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂)
    (A₃ := A₃) h) :
    Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₁))
      = Limits.cokernel (normCoinvariantsToInvariants
        ((Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup)
            D.SV₁ D.hV₁).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup))) := by
  have hR : ((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
        (quotOfQuot V.toSubgroup U.toSubgroup))).X₁
      = (Rep.subrepresentation (Rep.quotientToInvariants A₁ V.toSubgroup)
          D.SV₁ D.hV₁).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup) := rfl
  rw [hR]

-- NOTE (deliverable `restrictedNormSnakeCokerLeg_subrepU'`, task `…-3-3-1-2-2`).
-- The final cokernel-side outer-leg transport equality
--   `(restrictedNormSnakeHomQ'' D).f₃.τ₁ ≫ (restrictedNormSnakeQL₃X₁Iso' D).hom
--        ≫ restrictedNormCokerBridge_a' D
--      = (normSnakeL₃X₁Iso D.shortExactV).hom ≫ restrictedNormCokerLegTransport' D`
-- is now reachable, via three committed, compiling ingredients:
--   * `normSnakeCokerLeg_e_cok` — the abstract (general finite group) `e_cok`
--     square, so the honest-`Q` half instantiates by substitution;
--   * `restrictedNormCokerBridge_a'` — the functor-image-DOMAIN BRIDGE, matching the
--     presentation iso's codomain form, so `iso.hom ≫ restrictedNormCokerBridge_a' D`
--     composes syntactically;
--   * `restrictedNormCokerLegTransport_a_eq' : …_a D = restrictedNormCokerLegTransport' D`.
-- RESOLVED (task `…-3-3-1-2-3`): the earlier divergence at the `iso ↦ bridge`
-- junction was a UNIVERSE collapse — the presentation iso lives at Rep
-- module-carrier universe `u₂ = u` (`Limits.cokernel.{u, u+1}`) while
-- `restrictedNormCokerConjIso`/`…Bridge` had left `u₂` unconstrained, so Lean
-- defaulted it to `0` (`Limits.cokernel.{0, …}`); composing the two different
-- `Limits.cokernel` universe instantiations forced the divergent `isDefEq`/`whnf`.
-- Pinning `u₂ = u` with the `.{u, u}` annotations above (and the funcimg-domain
-- `restrictedNormCokerBridge_a'`) makes the whole composition — and the `rfl`
-- proof of `restrictedNormCokerLegTransport_a_eq'` — elaborate cheaply.

/-- **Restricted cokernel-side (`Ĥ⁰`, `f₃.τ₁`) outer-leg transport equality into
the `subrep_U` / `G/U` picture** (deliverable of task `…-3-3-1-2-2`, the crux ★).
The cokernel-side outer leg `f₃.τ₁` of the change-of-group snake morphism
`restrictedNormSnakeHomQ'' D`, composed with the honest-`Q` presentation iso
`restrictedNormSnakeQL₃X₁Iso' D` and the functor-image BRIDGE
`restrictedNormCokerBridge_a' D`, equals the whole-layer presentation iso
`normSnakeL₃X₁Iso D.shortExactV` followed by the honest transported cokernel leg
`restrictedNormCokerLegTransport' D`.

Proof route (per the task/prerequisite `…-3-3-1-2-3` notes): the first two LHS
factors are exactly the abstract cokernel-leg `e_cok` square
`normSnakeCokerLeg_e_cok` (a pure-reuse instance of
`preserves_cokernel_iso_comp_cokernel_map`) at the finite subquotient
`H := G ⧸ V`, `P := Q := quotOfQuot V U`, `hT' := restrictedShortExactQ' D`;
rewriting by it and reassociating turns the LHS into the whole-layer iso followed
by `step-A cokernel.map ≫ restrictedNormCokerBridge_a' D`, which is definitionally
`restrictedNormCokerLegTransport_a' D = restrictedNormCokerLegTransport' D`.  The
functor-image spellings of `restrictedNormCokerBridge_a'` /
`restrictedNormCokerLegTransport_a'` (matching the presentation iso's codomain
form, universe-pinned `.{u, u}`) make the whole composition — hence the closing
`rfl` — elaborate under budget, avoiding the funcimg↔unfolded seam divergence. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les
--   (cokernel-side outer-leg transport, Q-invariants → subrep_U/G⧸U picture)
theorem restrictedNormSnakeCokerLeg_subrepU' (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂)
    (A₃ := A₃) h)
    (hSEQ : D.QShortExact) :
    (restrictedNormSnakeHomQ'' D hSEQ).f₃.τ₁ ≫ (restrictedNormSnakeQL₃X₁Iso' D hSEQ).hom
        ≫ restrictedNormCokerBridge_a' D
      = (normSnakeL₃X₁Iso D.shortExactV).hom ≫ restrictedNormCokerLegTransport' D := by
  rw [← Category.assoc,
      show (restrictedNormSnakeHomQ'' D hSEQ).f₃.τ₁ ≫
          (restrictedNormSnakeQL₃X₁Iso' D hSEQ).hom = _ from
        normSnakeCokerLeg_e_cok D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
          hSEQ,
      Category.assoc, ← restrictedNormCokerLegTransport_a_eq']
  rfl


end RestrictedNormCokerLegTransport'

/-! ### The transported kernel leg `kernel N_{subrep_V₃} ⟶ kernel N_{subrep_U₃}`

Item 1 of the kernel-leg construction crux (task `…-3-3-1-3-1-2`).  Exact
kernel-side mirror of `restrictedNormCokerLegTransport'`, at position 3.  As
recorded in the grandparent (`…-1-3`) and this task's `notes`, the LITERAL
single-`kernel.map` recipe (φ = coinvariants leg `restrictedH0CoeffNorm`, ψ =
invariants-domain leg `restrictedInvCoeffNormLE`, hφψ a subrepUD-level tie) is
UNFAITHFUL / IMPOSSIBLE — it is exactly the module-header `|Q|` obstruction (the
subrepUD tie is off by `|Q| = [U:V]`, and its right leg is not even well-typed).
The honest construction is a COMPOSITE of two honest steps:

* **step A** — the WHOLE-LAYER honest kernel leg
    `kernel.map N_{subrep_V₃} N_{(subrep_V₃)^Q} (h0CoeffNorm subrep_V₃ Q)
       (invariantsInclToFixed subrep_V₃ Q) _`,
  whose right leg is the plain identity inclusion `invariantsInclToFixed`
  (the norm is carried by the left leg `h0CoeffNorm`), so its tie
  `normCoinvariantsToInvariants_comp_invariantsInclToFixed` is honest
  (`N_{(G/V)/Q}∘N_Q = N_{G/V}`, NO `|Q|`).  Its target kernel is
  `kernel N_{(subrep_V₃)^Q}` with
  `(subrep_V₃)^Q = fixedRep subrep_V₃ Q = subrep_V₃.quotientToInvariants Q`.
* **step B** — `restrictedNormKerBridge' D`
  (`kernel N_{(subrep_V₃)^Q} ⟶ kernel N_{subrep_U₃}`, the BRIDGE of `…-3-1-3`).

Faithfulness: `subrep_V₃ ≠ subrep_U₃` and the composite is genuinely non-iso; no
fabricated isos are introduced. -/

section RestrictedNormKerLegTransport'

-- NOTE (fix-1, instance diamond): this section deliberately does NOT declare an
-- explicit `[Finite (G ⧸ V.toSubgroup)]` section variable.  The honest single-
-- `N_{U/V}` kernel leg below is built by `Limits.kernel.lift` from
-- `restrictedNormTransitionCoinv` (+ `_ker_le`), whose types were elaborated in
-- `RestrictedDeflation.lean` against the ambient (Mathlib/CompactSpace-derived)
-- `Fintype (G ⧸ V.toSubgroup)` instance — NOT an explicit section variable.  Baking
-- an explicit `[Finite …]` variable here produced a DISTINCT instance term, so the
-- `kernel.lift` well-definedness tie (`hx` vs `restrictedNormTransitionCoinv_ker_le`)
-- failed with an application-type mismatch (session-3 diagnosis).  Dropping the
-- variable makes the whole section resolve `Fintype (G ⧸ V.toSubgroup)` through the
-- same ambient path as `RestrictedDeflation.lean`.
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}

/-- **The transported kernel leg** `kernel N_{subrep_V₃} ⟶ kernel
N_{subrep_U₃}` (item 1 of the kernel-leg construction crux, position 3).

HONEST single-`N_{U/V}` form (fix-1): built directly by `Limits.kernel.lift` from
the coinvariant norm transition `restrictedNormTransitionCoinv` (which carries
`ker N_{G/V}` into `ker N_{G/U}` by `restrictedNormTransitionCoinv_ker_le`), NOT
via the old step-A `kernel.map ≫ restrictedNormKerBridge'` composite.  The old
route smuggled a SECOND coefficient norm (the bridge's `restrictedInvCoeffNormLE`)
to cross between `(subrep_V₃)^Q` and `subrepUD`, double-counting by `N_Q`
(refuted; see task `…-doublenorm-fix-1`).  This honest form applies `N_{U/V}`
exactly once and is the seam-native analogue used everywhere downstream. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (iii)
--   (transported kernel leg N_{subrep_V₃} → N_{subrep_U₃}, honest single N_{U/V})
noncomputable def restrictedNormKerLegTransport' (D : CompatibleRestrictedSES' (A₁ := A₁)
    (A₂ := A₂) (A₃ := A₃) h) :
    Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃)) ⟶
      Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup) D.SU₃ D.hU₃)) :=
  Limits.kernel.lift
    (normCoinvariantsToInvariants.{u, u}
      (Rep.subrepresentation (Rep.quotientToInvariants A₃ U.toSubgroup) D.SU₃ D.hU₃))
    (Limits.kernel.ι (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃))
      ≫ ModuleCat.ofHom
          (restrictedNormTransitionCoinv h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃))
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hx : (normCoinvariantsToInvariants.{u, u}
          (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup) D.SV₃ D.hV₃)).hom
            ((Limits.kernel.ι (normCoinvariantsToInvariants.{u, u}
              (Rep.subrepresentation (Rep.quotientToInvariants A₃ V.toSubgroup)
                  D.SV₃ D.hV₃))).hom x)
            = 0 := by
        simp
      have hmem := restrictedNormTransitionCoinv_ker_le h D.SV₃ D.SU₃ D.hV₃ D.hU₃
        D.hcompat₃ (LinearMap.mem_ker.mpr hx)
      rw [Submodule.mem_comap, LinearMap.mem_ker] at hmem
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply]
      exact hmem)

-- NOTE (fix-1): the OLD-route decls `restrictedNormKerLegTransport_a'`,
-- `restrictedNormKerLegTransport_a_eq'`, `restrictedNormSnakeQ_kerObjEq'`, and the
-- crux `restrictedNormSnakeKerLeg_subrepU'` were DELETED.  They existed only to
-- route the OLD `N_Q²` step-A `kernel.map ≫ bridge` leg through the presentation
-- iso.  Under the honest single-`N_{U/V}` `restrictedNormKerLegTransport'` above,
-- `restrictedNormSnakeKerLeg_subrepU'` becomes FALSE (its LHS is still the old
-- `N_Q²` composite, its RHS the corrected single-`N_Q` leg), so it cannot be a
-- faithful `sorry`; it is removed and the deg-(-1) transport≡δ chain that consumed
-- it (formerly slated for re-architecture in task
-- `class-formations-2-flexfamily-normkerleg-transport-doublenorm-fix-2`) was
-- subsequently REFUTED and DELETED wholesale: the honest single-`N_{U/V}` leg is
-- NOT `δ`-equal to the old `N_Q²` presentation leg (off-by-|Q|), so the entire
-- `RestrictedDeflationTateZeroCore` module was removed as dead code (task
-- `…-Qfactor-refute-1-classeq-Qbug-2-1-hyp-1-2`).  The faithful degree-0 boundary
-- `δ` is the snake `tateδZeroSnake`; the i≤-1 legs are kept (deflation (iii)).


end RestrictedNormKerLegTransport'

/-! ### Transported δ-naturality in the `subrep_U`/`G-U` picture (Q-leg-transport form)

Assembly of the second (final) covering child
`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-2`.  This lemma
assembles the two landed ingredients of sibling `…-3-3-1` (the transported
cokernel/kernel leg equalities `restrictedNormSnakeCokerLeg_subrepU'` /
`restrictedNormSnakeKerLeg_subrepU'`) with the raw `Q`-invariants δ-naturality
square `restrictedNormSnakeδ_naturalityQ'` (bullet 1 of the parent) into the
transported δ-naturality identity in the `subrep_U` presentation.

Concretely it moves the whole-layer template shape of
`CFT.ProfiniteCohomology.normSESδ_deflation_naturality` down to the restricted
setting: the `G/V`-layer norm-SES connecting map `normSESδ D.shortExactV`
post-composed with the transported cokernel leg
`restrictedNormCokerLegTransport' D` equals the kernel change-of-group map into
the honest `Q`-invariants presentation, followed by the `Q`-invariants-layer
norm-SES connecting map `normSESδ (restrictedShortExactQ' D)` and the cokernel
change-of-group BRIDGE `restrictedNormCokerBridge_a' D`.

This is the snake-transport half of the parent deliverable, machine-checked and
`sorry`-free.  The *remaining* half — reconciling the `Q`-invariants target
`normSESδ (restrictedShortExactQ' D)` (living over `(G/V)/Q = subrepUD`) with the
`G/U`-layer `tateδ` via the deflation-Tate identifications and the Tate-level
change-of-group transport `restrictedInfTransTateIso_δ_naturality` — is the
separate follow-up child `…-3-3-2-1` (see this task's notes). -/

section RestrictedNormSnakeδSubrepU'

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A₁ A₂ A₃ : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite (G ⧸ V.toSubgroup)]

-- blueprint.tex cf:flexibility / profinite-cohom:tate-les
--   (transported δ-naturality, subrep_U presentation, Q-leg-transport form)
-- Heartbeat bump + `respectTransparency false`: the `rw [← hcok, reassoc_of% hQ]`
-- unification navigates the heavy `normCoinvariantsToInvariants` cokernel/kernel
-- presentation object seam (`(quotientToInvariantsFunctor Q).obj subrep_V₁` ≡
-- `subrep_V₁.quotientToInvariants Q`) that the transport API does not cover
-- (ELABORATION.md meta-rule / technique 10), exactly as the module's
-- `normSESδ`/`normSnakeδ`/leg-transport defs manage it.
set_option maxHeartbeats 600000 in
-- MEASURED budget (hygiene-heartbeats-27-1): the transported δ-naturality proof times out at
-- `whnf` at 200000 and 400000, passes at 600000 (lowered from 800000). The residual cost is the
-- funcimg↔subrep_U↔G/U norm-spelling `isDefEq` seam (respectTransparency-false toggle below);
-- the transport API (TRANSPORT-API.md)
-- does not cover this cross-presentation δ-naturality junction.
set_option backward.isDefEq.respectTransparency false in
/-- **Transported δ-naturality in the `subrep_U` presentation** (Q-leg-transport
form).  Restricted analogue of the whole-layer
`CFT.ProfiniteCohomology.normSESδ_deflation_naturality`, assembled from
`restrictedNormSnakeδ_naturalityQ'` and the two outer-leg presentation-coherence
equalities `restrictedNormSnakeCokerLeg_subrepU'` /
`restrictedNormSnakeKerLeg_subrepU'`.  The right-hand side keeps the target in the
honest `Q`-invariants presentation (`normSESδ (restrictedShortExactQ' D)`), the
picture where the identity holds; the further transport to the `G/U`-layer
`tateδ` (the last mile of the parent deliverable) is the follow-up child
`…-3-3-2-1`. -/
theorem restrictedNormSnakeδ_naturality_QLegTransport'
    (D : CompatibleRestrictedSES' (A₁ := A₁) (A₂ := A₂) (A₃ := A₃) h)
    (hSEQ : D.QShortExact) :
    normSESδ D.shortExactV ≫ restrictedNormCokerLegTransport' D
      = ((normSnakeL₀X₃Iso D.shortExactV).inv
            ≫ (restrictedNormSnakeHomQ'' D hSEQ).f₀.τ₃ ≫ (restrictedNormSnakeQL₀X₃Iso' D hSEQ).hom)
          ≫ normSESδ hSEQ ≫ restrictedNormCokerBridge_a' D := by
  have hcok := restrictedNormSnakeCokerLeg_subrepU' D hSEQ
  have hQ := restrictedNormSnakeδ_naturalityQ' D hSEQ
  -- Align the `Q`-presentation isos of `hcok`/goal with the `normSnakeL…Iso …`
  -- primitives that `unfold normSESδ` produces on the `Q`-invariants target.
  simp only [restrictedNormSnakeQL₀X₃Iso', restrictedNormSnakeQL₃X₁Iso'] at hcok ⊢
  unfold normSESδ normSnakeδ
  simp only [Category.assoc]
  -- `← hcok`: rewrite the source cokernel leg `iV3.hom ≫ CLT` back to
  -- `f₃.τ₁ ≫ (L₃X₁Q).hom ≫ CB`; `reassoc_of% hQ`: apply the `Q`-square to move
  -- `(normSnakeInput V).δ ≫ f₃.τ₁` to `f₀.τ₃ ≫ (normSnakeInput Q).δ`.
  rw [← hcok, reassoc_of% hQ]
  -- cancel the `(L₀X₃Q).hom ≫ (L₀X₃Q).inv` inserted between the kernel leg and the
  -- `Q`-invariants connecting map.
  simp only [Iso.hom_inv_id_assoc]


end RestrictedNormSnakeδSubrepU'

end CFT.ClassFormations
