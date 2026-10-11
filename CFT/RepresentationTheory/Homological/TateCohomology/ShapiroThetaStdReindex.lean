/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Shapiro


/-!
# Foundations: ℤ→ℕ positive-degree reindex of `homologyMap (Theta)`

blueprint.tex `foundations:restr-complete` (Lemma 1.19); `foundations:shapiro`
(Prop. 1.13).

`Theta H B` (`CFT/Foundations/Shapiro.lean`) is the transported direct-side chain
map
`completeStandardHomComplex (coind H.subtype B) ⟶ completeStandardHomComplex B`,
both ℤ-graded complete-standard Hom complexes.  This module exposes the
ℕ-graded standard-complex-level cross-group transport `ThetaStd H B` that `Theta`
restricts to in positive degrees, and proves the ℤ→ℕ homology reindex
compatibility of `homologyMap (Theta H B)` with `csHomComplexHomologyIsoPos`.

This is the exact analog of `tateComplexStandardHomIso_hom_homologyMap_reindex`
(`CFT/Foundations/CompleteStandardHomConnectData.lean`), which performs the same
ℤ→ℕ reindex for the single-group Tate bridge.  Here `Theta` is given a
`CochainComplex.ConnectData.map` presentation (transported across
`csHomComplexIso`), whose positive part is `ThetaStd` and whose negative part is
`ThetaDualStd`, and the reindex handle
`CochainComplex.ConnectData.homologyMap_map_of_eq_succ` is applied.

## Main declarations

* `ThetaStd H B` — the positive-degree part of `Theta H B`, a chain map of the
  ℕ-graded standard-complex Hom complexes.
* `ThetaDualStd H B` — the negative-degree part of `Theta H B`.
* `homologyMap_Theta_reindex` — the ℤ→ℕ positive-degree reindex compatibility.
-/

@[expose] public section

attribute [local instance] Fintype.ofFinite

open CategoryTheory Rep Opposite

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- **Positive-degree part of `Theta`.**  The ℕ-graded standard-complex-level
cross-group transport `(Rep.standardComplex k G).linearYonedaObj k (coind B) ⟶
(Rep.standardComplex k ↥H).linearYonedaObj k B` that `Theta H B` restricts to in
non-negative degrees (degree `n ↦ (Theta H B).f (n : ℤ)`).  It is the object the
bar↔standard cross-group residual assembly consumes.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — positive part of Theta -/
noncomputable def ThetaStd (H : Subgroup G) [Finite ↥H] [DecidableEq G] [DecidableEq ↥H]
    (B : Rep k ↥H) :
    (Rep.standardComplex k G).linearYonedaObj k (Rep.coind H.subtype B : Rep.{u, u, u} k G) ⟶
      (Rep.standardComplex k ↥H).linearYonedaObj k B where
  f n := (Theta H B).f (n : ℤ)
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst hij
    exact (Theta H B).comm (i : ℤ) ((i : ℤ) + 1)

/-- **Negative-degree part of `Theta`.**  The dual-standard Hom chain map
`dualStandardComplexHomComplex (coind B) ⟶ dualStandardComplexHomComplex B` that
`Theta H B` restricts to in strictly-negative degrees
(degree `n ↦ (Theta H B).f (Int.negSucc n)`).
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — negative part of Theta -/
noncomputable def ThetaDualStd (H : Subgroup G) [Finite ↥H] [DecidableEq G] [DecidableEq ↥H]
    (B : Rep k ↥H) :
    dualStandardComplexHomComplex (Rep.coind H.subtype B : Rep.{u, u, u} k G) ⟶
      dualStandardComplexHomComplex B where
  f n := (Theta H B).f (Int.negSucc n)
  comm' i j hij := by
    rw [ComplexShape.down_Rel] at hij
    subst hij
    exact (Theta H B).comm (Int.negSucc (j + 1)) (Int.negSucc j)

/-- **`Theta` as a `ConnectData.map`.**  Transported across the reshape iso
`csHomComplexIso`, `Theta H B` is exactly the `ConnectData.map` of its
negative part `ThetaDualStd H B` and positive part `ThetaStd H B`, with the
seam-commutation supplied by `(Theta H B).comm (Int.negSucc 0) 0`.  Degreewise
the reshape iso is the identity, so the presentation is componentwise `rfl`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — Theta as ConnectData.map -/
lemma Theta_eq_connectMap (H : Subgroup G) [Finite ↥H] [DecidableEq G] [DecidableEq ↥H]
    (B : Rep k ↥H) :
    Theta H B
      = (csHomComplexIso (Rep.coind H.subtype B : Rep.{u, u, u} k G)).inv
          ≫ (csHomConnectData (Rep.coind H.subtype B : Rep.{u, u, u} k G)).map
              (csHomConnectData B) (ThetaDualStd H B) (ThetaStd H B)
              (by exact (Theta H B).comm (Int.negSucc 0) 0)
          ≫ (csHomComplexIso B).hom := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  simp only [HomologicalComplex.comp_f, csHomComplexIso,
    HomologicalComplex.Hom.isoOfComponents_inv_f, HomologicalComplex.Hom.isoOfComponents_hom_f]
  match i with
  | (n : ℕ) =>
      simp only [Iso.refl_inv, Iso.refl_hom]
      rfl
  | Int.negSucc n =>
      simp only [Iso.refl_inv, Iso.refl_hom]
      rfl

/-- **ℤ→ℕ positive-degree reindex compatibility of `homologyMap (Theta)`.**  For
`n ≥ 1`, stripping the transported positive reindex iso
`csHomComplexHomologyIsoPos` off `homologyMap (Theta H B) (n : ℤ)` exposes the
ℕ-graded standard-complex cross-group transport `homologyMap (ThetaStd H B) n`.

Direct application of `CochainComplex.ConnectData.homologyMap_map_of_eq_succ` to
the `ConnectData.map` presentation `Theta_eq_connectMap`, after transporting the
target `homologyIsoPos` across `csHomComplexIso` (as packaged in
`csHomComplexHomologyIsoPos`).  Exact analog of
`tateComplexStandardHomIso_hom_homologyMap_reindex`.
-- blueprint.tex foundations:restr-complete (Lemma 1.19); foundations:shapiro (Prop. 1.13) -/
theorem homologyMap_Theta_reindex (H : Subgroup G) [Finite ↥H] [DecidableEq G] [DecidableEq ↥H]
    (B : Rep k ↥H) (n : ℕ) [NeZero n] :
    HomologicalComplex.homologyMap (Theta H B) (n : ℤ) ≫ (csHomComplexHomologyIsoPos B n).hom
      = (csHomComplexHomologyIsoPos (Rep.coind H.subtype B : Rep.{u, u, u} k G) n).hom
          ≫ HomologicalComplex.homologyMap (ThetaStd H B) n := by
  have key := CochainComplex.ConnectData.homologyMap_map_of_eq_succ
    (h := csHomConnectData (Rep.coind H.subtype B : Rep.{u, u, u} k G))
    (h' := csHomConnectData B)
    (fK := ThetaDualStd H B) (fL := ThetaStd H B)
    (f_comm := by exact (Theta H B).comm (Int.negSucc 0) 0) n (n : ℤ) rfl
  rw [Theta_eq_connectMap, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, key, csHomComplexHomologyIsoPos,
    csHomComplexHomologyIsoPos, Iso.trans_hom, Iso.trans_hom,
    HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMapIso_hom,
    Iso.symm_hom, Iso.symm_hom]
  simp only [Category.assoc, ← HomologicalComplex.homologyMap_comp_assoc,
    Iso.hom_inv_id, HomologicalComplex.homologyMap_id, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

end TateCohomology
