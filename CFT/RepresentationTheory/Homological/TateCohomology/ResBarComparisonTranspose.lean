/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.FreeDualTranspose

public import CFT.RepresentationTheory.Homological.TateCohomology.SubtypeBarComparison

public import CFT.RepresentationTheory.Homological.TateCohomology.RestrictedFree


/-!
# Foundations: the transposed comparison `res(bar_G) ⟶ bar_K` from the complete-standard lift

blueprint.tex `foundations:restr-complete` (Lemma 1.19), `foundations:shapiro` (Prop. 1.13).

Let `K ≤ G` be a subgroup of a finite group and `g = barCmpLift K` the explicit
identity-covering comparison `cs_K ⟶ res cs_G` between complete standard resolutions
(`SubtypeBarComparison.lean`).  Its negative components
`g_{-(n+1)} : (std_K n)^∨ ⟶ res (std_G n)^∨ = (res std_G n)^∨` are `Classical.choose`-opaque,
but they are `K`-maps between `k`-linear duals of finite free modules, so by the full
faithfulness of the dual on finite free modules (`FreeDualTranspose.lean`) each one is the
transpose of a *unique* `K`-map of the free modules themselves.  This module packages that
transposed map degreewise as a map from the restricted bar complex `res (barComplex k G)` to
the bar complex `barComplex k K`:

* `resBarDualComparison K n` — `g_{-(n+1)}` transported to a map of duals of free `K`-modules,
  `(free_K (Fin n → K))^∨ ⟶ (free_K ((Fin n → G) × K\G))^∨`, along the bar/standard iso
  `Rep.barComplex.isoStandardComplex` on both sides and the coset reindexing `resFreeIso`
  (with the `Quotient.out` section);
* `resBarToBarComponent K n : res(bar_G).X n ⟶ bar_K.X n` — its transpose, precomposed with
  `resFreeIso`;
* `kLinearDualFunctor_map_resBarToBarComponent` — the transpose of `resBarToBarComponent` is
  exactly `resBarDualComparison` (conjugated by `resFreeIso^∨`), the identity through which the
  duality-naturality square `freeTensorHomDuality_naturality` consumes `Hom(g, C)`;
* `resBarToBarComponent_comm` / `resBarToBar` — the components form a **chain map**
  `res(barComplex k G) ⟶ barComplex k K`.  Proved by faithfulness of the dual
  (`kLinearDualFunctor_map_op_injective_of_iso`): dualizing the square reduces it to the
  chain-map identity of `g` in negative degrees (`barCmpLiftNeg_comm`, i.e.
  `(barCmpLift K).comm`) and the chain-map identities of `isoStandardComplex`.

This is step (1) of the `p15-degree-one-anchor-1-4-1-4-1` route (see that task's notes).
`g` enters only through its components and `.comm`; no formula for it is used.
-/

@[expose] public section

open CategoryTheory

universe u

namespace TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G] (K : Subgroup G)
  [DecidableEq ↥K]

omit [Finite G] [DecidableEq G] [DecidableEq ↥K] in
/-- Adjacent images of the contravariant dual functor merge: `a^∨ ≫ b^∨ = (b ≫ a)^∨`. -/
lemma kLinearDualFunctor_map_op_comp {X Y Z : Rep k ↥K} (a : Y ⟶ Z) (b : X ⟶ Y) :
    (Rep.kLinearDualFunctor k ↥K).map a.op ≫ (Rep.kLinearDualFunctor k ↥K).map b.op
      = (Rep.kLinearDualFunctor k ↥K).map (b ≫ a).op := by
  rw [op_comp, Functor.map_comp]

omit [DecidableEq G] [DecidableEq ↥K] in
/-- **The negative component `g_{-(n+1)}` of the comparison `barCmpLift K`, retyped** as a map
`(std_K n)^∨ ⟶ (res std_G n)^∨` between `k`-linear duals (definitional:
`completeStandardComplex.X_negSucc`, `completeStandardComplexRestricted.X`,
`Rep.res_kLinearDualFunctor_obj`).  The retyping makes the intermediate objects syntactic so
that `Category.assoc`/`rw` work across the seam. -/
@[implicit_reducible]
noncomputable def barCmpLiftNeg (n : ℕ) :
    (Rep.kLinearDualFunctor k ↥K).obj (Opposite.op ((Rep.standardComplex k ↥K).X n)) ⟶
      (Rep.kLinearDualFunctor k ↥K).obj (Opposite.op
        ((Rep.resFunctor K.subtype).obj ((Rep.standardComplex k G).X n))) :=
  (barCmpLift K).f (Int.negSucc n)

omit [DecidableEq G] [DecidableEq ↥K] in
-- PORT: the `change` below retypes the components of `completeStandardComplex(Restricted)` to
-- their `dualStandardComplex` spellings.  Every CFT definition it needs is now
-- `@[implicit_reducible]` (the three resolution wrappers and `barCmpLiftNeg` here,
-- `completeStandardComplex` in `CompleteStandardComplex.lean`), so no seam marker is needed.
-- The residual `.implicit` failure seamcheck still reports is entirely Mathlib's `Rep.ihom` /
-- `MonoidalClosed` machinery behind `Rep.kLinearDualFunctor`: `upstream`, annotated under
-- `TateCohomology.ResBarComparisonTranspose::upstream::barCmpLiftNeg_comm`.
/-- **The chain-map identity of `g` in negative degrees**, in dual-functor form:
`g_{-(n+1)} ≫ (res ∂_G)^∨ = (∂_K)^∨ ≫ g_{-(n+2)}` where `∂ = standardComplex.d (n+1) n`.
This is `(barCmpLift K).comm (Int.negSucc n) (Int.negSucc (n+1))` with the differentials of
the complete standard complexes unfolded (`dualStandardComplex_d`, all `rfl`). -/
theorem barCmpLiftNeg_comm (n : ℕ) :
    barCmpLiftNeg K n
        ≫ (Rep.kLinearDualFunctor k ↥K).map
            ((Rep.resFunctor K.subtype).map ((Rep.standardComplex k G).d (n + 1) n)).op
      = (Rep.kLinearDualFunctor k ↥K).map ((Rep.standardComplex k ↥K).d (n + 1) n).op
          ≫ barCmpLiftNeg K (n + 1) := by
  have h := (barCmpLift (k := k) K).comm (Int.negSucc n) (Int.negSucc (n + 1))
  change (barCmpLift (k := k) K).f (Int.negSucc n)
      ≫ (completeStandardComplexRestricted (k := k) K).d (Int.negSucc n) (Int.negSucc (n + 1))
    = (completeStandardComplex k ↥K).d (Int.negSucc n) (Int.negSucc (n + 1))
      ≫ (barCmpLift (k := k) K).f (Int.negSucc (n + 1)) at h
  rw [completeStandardComplexRestricted.d, completeStandardComplex.d_negSucc,
    completeStandardComplex.d_negSucc, dualStandardComplex_d, dualStandardComplex_d] at h
  exact h

open scoped Classical in
/-- **The negative comparison component as a map of duals of free `K`-modules.**  The
component `g_{-(n+1)} = (barCmpLift K).f (Int.negSucc n) : (std_K n)^∨ ⟶ res (std_G n)^∨`
transported along `(isoStandardComplex k K).inv.f n : std_K n ⟶ bar_K n = free_K (Fin n → K)`
(dualized, on the left) and along `resFreeIso.inv ≫ res (isoStandardComplex k G).hom.f n :
free_K ((Fin n → G) × K\G) ⟶ res bar_G n ⟶ res std_G n` (dualized, on the right).  Uses that
`res (X^∨) = (res X)^∨` definitionally (`Rep.res_kLinearDualFunctor_obj`). -/
noncomputable def resBarDualComparison (n : ℕ) :
    (Rep.kLinearDualFunctor k ↥K).obj (Opposite.op (Rep.free k ↥K (Fin n → ↥K))) ⟶
      (Rep.kLinearDualFunctor k ↥K).obj (Opposite.op
        (Rep.free k ↥K ((Fin n → G) × Quotient (QuotientGroup.rightRel K)))) :=
  (Rep.kLinearDualFunctor k ↥K).map ((Rep.barComplex.isoStandardComplex k ↥K).inv.f n).op
    ≫ barCmpLiftNeg K n
    ≫ (Rep.kLinearDualFunctor k ↥K).map
        ((resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) (Fin n → G)).inv
          ≫ (Rep.resFunctor K.subtype).map ((Rep.barComplex.isoStandardComplex k G).hom.f n)).op

open scoped Classical in
/-- **The transposed comparison component** `ℓ_n : res(bar_G).X n ⟶ bar_K.X n`: the coset
reindexing `resFreeIso : res (free_G (Fin n → G)) ≅ free_K ((Fin n → G) × K\G)` followed by the
transpose (`freeDualTranspose`) of `resBarDualComparison K n`.  Its `k`-linear dual is the
transported `g_{-(n+1)}` (`kLinearDualFunctor_map_resBarToBarComponent`). -/
noncomputable def resBarToBarComponent (n : ℕ) :
    ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G)).complex.X n ⟶
      (Rep.barResolution k ↥K).complex.X n :=
  (resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) (Fin n → G)).hom
    ≫ freeDualTranspose (resBarDualComparison K n)

open scoped Classical in
/-- **The transpose of `resBarToBarComponent` is the transported comparison component:**
`ℓ_n^∨ = resBarDualComparison K n ≫ (resFreeIso.hom)^∨`. -/
theorem kLinearDualFunctor_map_resBarToBarComponent (n : ℕ) :
    (Rep.kLinearDualFunctor k ↥K).map (resBarToBarComponent K n).op
      = resBarDualComparison K n
        ≫ (Rep.kLinearDualFunctor k ↥K).map
            (resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) (Fin n → G)).hom.op := by
  rw [resBarToBarComponent]
  -- `rw` fails here: `op_comp`'s pattern `(? ≫ ?).op` does not match, because the source object
  -- of the composite (`(mapProjectiveResolution (barResolution k G)).complex.X n`) is only
  -- defeq — not syntactically equal — to `Rep.res K.subtype (Rep.free k G (Fin n → G))`
  -- (Mathlib's `Functor.mapProjectiveResolution`/`Rep.barResolution` must unfold).  `erw` kept.
  erw [op_comp]; rw [Functor.map_comp]; erw [kLinearDualFunctor_map_freeDualTranspose]
  rfl

omit [DecidableEq G] [DecidableEq ↥K] in
open scoped Classical in
/-- **The chain-map square for the transposed components, in dual form.**  Dualizing
`∂_P ≫ ℓ_n = ℓ_{n+1} ≫ ∂_bar` and inserting `ℓ^∨ = resBarDualComparison ≫ resFreeIso^∨`, the
square reduces to `barCmpLiftNeg_comm` (the chain-map identity of `g`) and the chain-map
identities of `Rep.barComplex.isoStandardComplex` on both sides. -/
theorem resBarDualComparison_comm (n : ℕ) :
    (resBarDualComparison K n ≫ (Rep.kLinearDualFunctor k ↥K).map
        (resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) (Fin n → G)).hom.op)
      ≫ (Rep.kLinearDualFunctor k ↥K).map
          ((Rep.resFunctor K.subtype).map ((Rep.barComplex k G).d (n + 1) n)).op
    = (Rep.kLinearDualFunctor k ↥K).map ((Rep.barComplex k ↥K).d (n + 1) n).op
      ≫ (resBarDualComparison K (n + 1) ≫ (Rep.kLinearDualFunctor k ↥K).map
        (resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) (Fin (n + 1) → G)).hom.op) := by
  simp only [resBarDualComparison, Category.assoc, kLinearDualFunctor_map_op_comp,
    Iso.hom_inv_id_assoc]
  -- refold the `simp`-unfolded `resFunctor.map`/`barComplex.d` (definitional)
  change (Rep.kLinearDualFunctor k ↥K).map ((Rep.barComplex.isoStandardComplex k ↥K).inv.f n).op
      ≫ barCmpLiftNeg K n
      ≫ (Rep.kLinearDualFunctor k ↥K).map
          ((Rep.resFunctor K.subtype).map ((Rep.barComplex k G).d (n + 1) n)
            ≫ (Rep.resFunctor K.subtype).map ((Rep.barComplex.isoStandardComplex k G).hom.f n)).op
    = (Rep.kLinearDualFunctor k ↥K).map ((Rep.barComplex k ↥K).d (n + 1) n).op
      ≫ (Rep.kLinearDualFunctor k ↥K).map
          ((Rep.barComplex.isoStandardComplex k ↥K).inv.f (n + 1)).op
      ≫ barCmpLiftNeg K (n + 1)
      ≫ (Rep.kLinearDualFunctor k ↥K).map
          ((Rep.resFunctor K.subtype).map
            ((Rep.barComplex.isoStandardComplex k G).hom.f (n + 1))).op
  rw [← Functor.map_comp, ← (Rep.barComplex.isoStandardComplex k G).hom.comm (n + 1) n,
    Functor.map_comp, op_comp, Functor.map_comp, ← Category.assoc (barCmpLiftNeg K n),
    barCmpLiftNeg_comm, ← Category.assoc, ← Category.assoc, kLinearDualFunctor_map_op_comp,
    ← (Rep.barComplex.isoStandardComplex k ↥K).inv.comm (n + 1) n,
    ← kLinearDualFunctor_map_op_comp]
  simp only [Category.assoc]

open scoped Classical in
/-- **The transposed components form a chain map:** `∂_P ≫ ℓ_n = ℓ_{n+1} ≫ ∂_bar`.  By
faithfulness of the `k`-linear dual on (modules isomorphic to) finite free modules, it suffices
to check the dualized square, which is `resBarDualComparison_comm`. -/
theorem resBarToBarComponent_comm (n : ℕ) :
    ((Rep.resFunctor K.subtype).mapProjectiveResolution
        (Rep.barResolution k G)).complex.d (n + 1) n ≫ resBarToBarComponent K n
      = resBarToBarComponent K (n + 1) ≫ (Rep.barResolution k ↥K).complex.d (n + 1) n := by
  refine kLinearDualFunctor_map_op_injective_of_iso
    (show ((Rep.resFunctor K.subtype).mapProjectiveResolution
        (Rep.barResolution k G)).complex.X (n + 1) ≅ _ from
      resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) (Fin (n + 1) → G))
    (Iso.refl ((Rep.barResolution k ↥K).complex.X n)) ?_
  dsimp only
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp,
    kLinearDualFunctor_map_resBarToBarComponent, kLinearDualFunctor_map_resBarToBarComponent]
  exact resBarDualComparison_comm K n

open scoped Classical in
/-- **The transposed comparison chain map** `ℓ : res(bar_G) ⟶ bar_K`, from the restricted bar
resolution `P := (resFunctor K.subtype).mapProjectiveResolution (barResolution k G)` to the bar
resolution of `K`, with components `resBarToBarComponent K n` (the transposes of the negative
components of `barCmpLift K`). -/
noncomputable def resBarToBar :
    ((Rep.resFunctor K.subtype).mapProjectiveResolution (Rep.barResolution k G)).complex ⟶
      (Rep.barResolution k ↥K).complex where
  f n := resBarToBarComponent K n
  comm' := by
    rintro i j (rfl : j + 1 = i)
    exact (resBarToBarComponent_comm (k := k) K j).symm

@[simp] lemma resBarToBar_f (n : ℕ) :
    (resBarToBar (k := k) K).f n = resBarToBarComponent K n := rfl

end TateCohomology

-- Port note (task port-foundations-p15-payload, PORT_STANDARD.md §3 rules 2-3): transparency
-- tag(s) for the transparent wrapper definition(s) named below.  Written as separate
-- `attribute` commands so the declaration signatures stay byte-identical to `port-source`
-- (rule 5, `sigdiff`).  Why each is a wrapper: see dashboard/definitions/<name>.json.
attribute [implicit_reducible] TateCohomology.resBarToBarComponent
-- Task port-debt-foundations-coindhomdualityleafassembly-1: `resBarDualComparison` is the composite
-- of three known maps (see dashboard/definitions/TateCohomology.resBarDualComparison.json).
attribute [implicit_reducible] TateCohomology.resBarDualComparison
