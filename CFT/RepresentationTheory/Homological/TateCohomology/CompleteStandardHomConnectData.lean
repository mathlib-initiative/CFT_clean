/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridge

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeGroupIso


/-!
# Foundations: `ConnectData` packaging of the complete-standard Hom complex

blueprint.tex `foundations:tate-def` (Def. 1.11).

The full ℤ-graded Hom complex `completeStandardHomComplex M`
(`CFT/Foundations/CompleteResolutionTateBridge.lean`) is the contravariant
`Hom_Γ(-, M)` complex over the two-sided complete standard resolution.  Its
positive half (degrees `≥ 0`) is `(Rep.standardComplex k Γ).linearYonedaObj k M`
and its negative half (degrees `< 0`) is the dual-standard Hom chain complex
`dualStandardComplexHomComplex M`, glued at the norm seam `Hom_Γ(ε ≫ μ, M)`.

This module packages that gluing as a genuine `CochainComplex.ConnectData`
(Mathlib `Algebra/Homology/Embedding/Connect.lean`):

* `csHomConnectData M : CochainComplex.ConnectData (dualStandardComplexHomComplex M)
  ((Rep.standardComplex k Γ).linearYonedaObj k M)` — the seam datum.
* `csHomComplexIso M : (csHomConnectData M).cochainComplex ≅ completeStandardHomComplex M`
  — the (degreewise-identity) reshape iso identifying the packaged complex with
  the `reshape`-literal `completeStandardHomComplex M`.
* `tateComplexStandardHomIso` is exhibited as a `CochainComplex.ConnectData.map`
  (`tateComplexStandardHomIso_symm_eq_connectMap`).
* `tateComplexStandardHomIso_hom_homologyMap_reindex` — the positive-degree
  ℤ→ℕ reindex handle, obtained from `homologyMap_map_of_eq_succ`.

This supplies the single genuine obstruction that
`foundations-10-2-5-1-1-2-1-3-1-5-1` (and transitively `-5`) was blocked on: the
ℤ-graded → ℕ-graded reindex of the positive-degree homology map.
-/

@[expose] public section

-- Route P (gate p15-finite-refactor-1-2-gate): tier defs keep [Fintype]; supply it
-- automatically from the [Finite] binders below at the tier boundary
-- (Fintype.ofFinite; proof-irrelevance defeq).

open CategoryTheory Opposite

namespace TateCohomology

universe u

variable {k : Type u} [CommRing k]
variable {Γ : Type u} [Group Γ] [Finite Γ] [DecidableEq Γ]

attribute [local instance] Fintype.ofFinite in
/-- **`ConnectData` packaging of `completeStandardHomComplex`.**  The gluing datum
whose positive part is `(Rep.standardComplex k Γ).linearYonedaObj k M`, whose
negative part is the dual-standard Hom chain complex `dualStandardComplexHomComplex M`,
and whose seam differential `d₀` is the contravariant-Hom image of the norm seam
`ε ≫ μ` (definitionally `(completeStandardHomComplex M).d (-1) 0`).
-- blueprint.tex foundations:tate-def (Def. 1.11) — ConnectData packaging -/
noncomputable def csHomConnectData (M : Rep k Γ) :
    CochainComplex.ConnectData (dualStandardComplexHomComplex M)
      ((Rep.standardComplex k Γ).linearYonedaObj k M) where
  d₀ := (completeStandardHomComplex M).d (Int.negSucc 0) 0
  comp_d₀ := (completeStandardHomComplex M).d_comp_d (Int.negSucc 1) (Int.negSucc 0) 0
  d₀_comp := (completeStandardHomComplex M).d_comp_d (Int.negSucc 0) 0 1

-- PORT_STANDARD.md §3 rule 2 / §5 (task port-foundations-p15-seamtags): transparent wrapper — a
-- `ConnectData` structure literal whose three fields are the known differential/`d_comp_d` data of
-- `completeStandardHomComplex` (itself already `implicit_reducible`).  Written as a separate
-- `attribute` command rather than `@[...]` on the declaration, because `sig_set` in
-- scripts/port_gate_check.py folds an attribute prefix into the signature string (rule 5).
attribute [implicit_reducible] csHomConnectData

attribute [local instance] Fintype.ofFinite in
/-- **Reshape iso identifying the packaged complex with `completeStandardHomComplex`.**
Degreewise the objects agree definitionally (`completeStandardComplex.X_ofNat`/
`X_negSucc` transported through `linearYonedaObj`), and the differentials agree
by the `ConnectData.d` case split matching the reshaped `mapHomologicalComplex`
differential and the seam. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — packaged ≅ reshape literal
noncomputable def csHomComplexIso (M : Rep k Γ) :
    (csHomConnectData M).cochainComplex ≅ completeStandardHomComplex M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => match i with
      | (_ : ℕ) => Iso.refl _
      | Int.negSucc _ => Iso.refl _)
    (fun i j hij => by
      rw [ComplexShape.up_Rel] at hij
      subst hij
      match i with
      | (n : ℕ) => simp only [Iso.refl_hom]; rfl
      | Int.negSucc 0 => simp only [Iso.refl_hom]; rfl
      | Int.negSucc (n + 1) => simp only [Iso.refl_hom]; rfl)

-- PORT_STANDARD.md §3 rule 2 / §5: transparent wrapper — an `isoOfComponents` relabel whose
-- components are all `Iso.refl` (the objects agree definitionally); only the commutation proof is
-- content, and proofs are irrelevant for defeq.
attribute [implicit_reducible] csHomComplexIso

attribute [local instance] Fintype.ofFinite in
/-- **`tateComplexStandardHomIso` as a `ConnectData.map`.**  Composed with the
reshape iso `(csHomComplexIso M).symm`, the full Tate/complete-standard chain
isomorphism `tateComplexStandardHomIso M` is exactly the `ConnectData.map` of the
positive bridge `fL = (inhomogeneousCochainsStandardHomIso M).hom` and negative
bridge `fK = (inhomogeneousChainsDualHomIso M).hom`, with the seam-commutation
supplied by `tateComplexStandardXIso_comm_seam`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — bridge as ConnectData.map
lemma tateComplexStandardHomIso_symm_eq_connectMap (M : Rep k Γ) :
    (tateComplexStandardHomIso M ≪≫ (csHomComplexIso M).symm).hom
      = (tateComplexConnectData M).map (csHomConnectData M)
          (inhomogeneousChainsDualHomIso M).hom
          (inhomogeneousCochainsStandardHomIso M).hom
          (by exact tateComplexStandardXIso_comm_seam M) := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  rw [Iso.trans_hom, HomologicalComplex.comp_f, Iso.symm_hom]
  match i with
  | (n : ℕ) =>
      simp only [csHomComplexIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
        Iso.refl_inv]
      rfl
  | Int.negSucc n =>
      simp only [csHomComplexIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
        Iso.refl_inv]
      rfl

end TateCohomology

namespace TateCohomology

variable {k : Type u} [CommRing k]
variable {Γ : Type u} [Group Γ] [Finite Γ] [DecidableEq Γ]

attribute [local instance] Fintype.ofFinite in
/-- The positive-degree homology of `completeStandardHomComplex M`, transported
across `csHomComplexIso M` and reindexed by the `ConnectData.homologyIsoPos` of
`csHomConnectData M`, is the ordinary (ℕ-graded) homology of the positive part
`(Rep.standardComplex k Γ).linearYonedaObj k M`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — transported positive reindex iso
noncomputable def csHomComplexHomologyIsoPos (M : Rep k Γ) (n : ℕ) [NeZero n] :
    (completeStandardHomComplex M).homology (n : ℤ) ≅
      ((Rep.standardComplex k Γ).linearYonedaObj k M).homology n :=
  HomologicalComplex.homologyMapIso (csHomComplexIso M).symm (n : ℤ) ≪≫
    (csHomConnectData M).homologyIsoPos n (n : ℤ) rfl

attribute [local instance] Fintype.ofFinite in
/-- **Positive-degree ℤ→ℕ reindex handle.**  The homology map of the full
Tate/complete-standard bridge `tateComplexStandardHomIso M` in a positive degree
`n` factors as the Tate `ConnectData.homologyIsoPos` reindex, followed by the
homology map of the positive bridge `inhomogeneousCochainsStandardHomIso M`,
followed by the (transported) positive reindex iso of `csHomConnectData M`.

Direct application of `CochainComplex.ConnectData.homologyMap_map_of_eq_succ` to
the `ConnectData.map` presentation `tateComplexStandardHomIso_symm_eq_connectMap`,
after transporting the target `homologyIsoPos` across `csHomComplexIso M`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — positive reindex handle
theorem tateComplexStandardHomIso_hom_homologyMap_reindex (M : Rep k Γ) (n : ℕ) [NeZero n] :
    HomologicalComplex.homologyMap (tateComplexStandardHomIso M).hom (n : ℤ)
      = ((tateComplexConnectData M).homologyIsoPos n (n : ℤ) rfl).hom
          ≫ HomologicalComplex.homologyMap (inhomogeneousCochainsStandardHomIso M).hom n
          ≫ (csHomComplexHomologyIsoPos M n).inv := by
  have key := CochainComplex.ConnectData.homologyMap_map_of_eq_succ
    (h := tateComplexConnectData M) (h' := csHomConnectData M)
    (fK := (inhomogeneousChainsDualHomIso M).hom)
    (fL := (inhomogeneousCochainsStandardHomIso M).hom)
    (f_comm := by exact tateComplexStandardXIso_comm_seam M) n (n : ℤ) rfl
  rw [← tateComplexStandardHomIso_symm_eq_connectMap] at key
  -- key : homologyMap (tate ≪≫ csHomComplexIso.symm).hom ↑n
  --         = homologyIsoPos(tate).hom ≫ homologyMap fL n ≫ homologyIsoPos(cs).inv
  rw [csHomComplexHomologyIsoPos, ← Category.assoc, Iso.eq_comp_inv, Iso.trans_hom,
    HomologicalComplex.homologyMapIso_hom, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp, ← Iso.trans_hom, key, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

attribute [local instance] Fintype.ofFinite in
/-- The negative-degree homology of `completeStandardHomComplex M`, transported
across `csHomComplexIso M` and reindexed by the `ConnectData.homologyIsoNeg` of
`csHomConnectData M`, is the (ℕ-graded) homology of the negative part
`dualStandardComplexHomComplex M`.  Negative-degree analogue of
`csHomComplexHomologyIsoPos`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — transported negative reindex iso
noncomputable def csHomComplexHomologyIsoNeg (M : Rep k Γ) (n : ℕ) [NeZero n]
    (m : ℤ) (hm : m = -(n + 1 : ℕ)) :
    (completeStandardHomComplex M).homology m ≅
      (dualStandardComplexHomComplex M).homology n :=
  HomologicalComplex.homologyMapIso (csHomComplexIso M).symm m ≪≫
    (csHomConnectData M).homologyIsoNeg n m hm

attribute [local instance] Fintype.ofFinite in
/-- **Negative-degree ℤ→ℕ reindex handle.**  The homology map of the full
Tate/complete-standard bridge `tateComplexStandardHomIso M` in a negative degree
`m = -(n+1)` factors as the Tate `ConnectData.homologyIsoNeg` reindex, followed by
the homology map of the negative bridge `inhomogeneousChainsDualHomIso M`, followed
by the (transported) negative reindex iso of `csHomConnectData M`.

Direct application of `CochainComplex.ConnectData.homologyMap_map_of_eq_neg_succ` to
the `ConnectData.map` presentation `tateComplexStandardHomIso_symm_eq_connectMap`,
after transporting the target `homologyIsoNeg` across `csHomComplexIso M`.  This is
the negative-degree analogue of `tateComplexStandardHomIso_hom_homologyMap_reindex`,
the ConnectData peel that turns the residual's degree-`(-2)` Tate homology maps into
degree-`1` group-homology chains maps (`p15-degree-one-anchor-1-4-1-4` step (2)). -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — negative reindex handle
theorem tateComplexStandardHomIso_hom_homologyMap_reindex_neg (M : Rep k Γ) (n : ℕ) [NeZero n]
    (m : ℤ) (hm : m = -(n + 1 : ℕ)) :
    HomologicalComplex.homologyMap (tateComplexStandardHomIso M).hom m
      = ((tateComplexConnectData M).homologyIsoNeg n m hm).hom
          ≫ HomologicalComplex.homologyMap (inhomogeneousChainsDualHomIso M).hom n
          ≫ (csHomComplexHomologyIsoNeg M n m hm).inv := by
  have key := CochainComplex.ConnectData.homologyMap_map_of_eq_neg_succ
    (h := tateComplexConnectData M) (h' := csHomConnectData M)
    (fK := (inhomogeneousChainsDualHomIso M).hom)
    (fL := (inhomogeneousCochainsStandardHomIso M).hom)
    (f_comm := by exact tateComplexStandardXIso_comm_seam M) n m hm
  rw [← tateComplexStandardHomIso_symm_eq_connectMap] at key
  rw [csHomComplexHomologyIsoNeg, ← Category.assoc, Iso.eq_comp_inv, Iso.trans_hom,
    HomologicalComplex.homologyMapIso_hom, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp, ← Iso.trans_hom, key, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

end TateCohomology
