/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-1-3): migrating this
-- statement-level file cascades OUT of Foundations into ProfiniteCohomology consumers
-- (TateNegOneShapiroReadOff/Crux via CompleteResolutionTateBridgeCoindNegOne); kept
-- [Fintype] per operator STANDING generalization (commit 2343add70, 2026-07-25):
-- auto-justify measured cross-part defeq breaks, no per-batch gate.
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionInstances

public import CFT.RepresentationTheory.Homological.TateCohomology.RestrictedStandardComplex

public import CFT.RepresentationTheory.Homological.TateCohomology.DimensionShift


/-!
# Foundations: the restricted complete standard resolution `Res^G_H X_•(G)`

blueprint.tex `foundations:restr-complete` (Lemma 1.19) and `foundations:tate-def`
(Def. 1.11).

This module builds the **second motivating instance** of
`TateCohomology.CompleteResolution k ↥H` required by `foundations-10-1-3`: the
restriction to a subgroup `H ≤ G` of the two-sided complete standard resolution
of `G`,

  `Res^G_H X_•(G) : ChainComplex (Rep k ↥H) ℤ`.

The object is obtained by applying the restriction-of-scalars functor
`Rep.resFunctor H.subtype : Rep k G ⥤ Rep k ↥H` (which is additive, so acts on
chain complexes via `Functor.mapHomologicalComplex`) to the two-sided complete
standard resolution `completeStandardComplex k G` assembled in
`CompleteStandardComplex.lean`.  This is the two-sided analogue of the *positive*
restricted resolution `TateCohomology.restrictedStandardComplex`
(`TateChangeOfGroup.lean`); by construction it agrees with the latter in
non-negative degrees.

Because restriction of scalars leaves the underlying `k`-modules and the
differentials unchanged, the three completeness ingredients of
`foundations:tate-def` are inherited from the `G`-resolution, and the
augmentation / coaugmentation / norm seam transport verbatim.

## Main definitions

* `TateCohomology.completeStandardComplexRestricted k H : ChainComplex (Rep k ↥H) ℤ`
  — the object `Res^G_H X_•(G)`.
* `TateCohomology.completeStandardComplexRestricted.augmentation` /`coaugmentation`
  — the transported augmentation `ε` and coaugmentation `μ`.
* `TateCohomology.completeStandardResolutionRestricted k H : CompleteResolution k ↥H`
  — the restricted complete resolution packaged as a `CompleteResolution` term.

The deep completeness fields (degreewise `k[↥H]`-freeness across *all* degrees,
the contracting homotopy, and seam exactness) are deferred to the dedicated
proof children of `foundations-10-1-3-1-1-1-1-1-3`; see the module docstring of
`CompleteResolutionInstances.lean` for the analogous `G`-case wiring.
-/

@[expose] public section

open CategoryTheory

universe u

namespace TateCohomology

variable {k : Type u} [CommRing k] {G : Type u} [Group G] (H : Subgroup G)

/-- The **restricted complete standard resolution** `Res^G_H X_•(G)` as a
two-sided `ℤ`-indexed chain complex of `↥H`-representations, obtained by
restricting scalars along `k[↥H] → k[G]` (functorially, `Rep.resFunctor
H.subtype`) applied to the two-sided complete standard resolution
`completeStandardComplex k G`.

blueprint.tex `foundations:restr-complete` (Lemma 1.19). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
-- PORT (PORT_STANDARD.md rule 3 / §5): transparent wrapper — the image of the known object
-- `completeStandardComplex k G` under the functor composite
-- `(Rep.resFunctor H.subtype).mapHomologicalComplex _`; tagging removes the `ours` seams that
-- consumers (TateCorRestrictedRelabel, this file) otherwise carry.
-- Verdict: dashboard/definitions/TateCohomology.completeStandardComplexRestricted.json.
@[implicit_reducible]
noncomputable def completeStandardComplexRestricted : ChainComplex (Rep k ↥H) ℤ :=
  ((Rep.resFunctor H.subtype).mapHomologicalComplex _).obj (completeStandardComplex k G)

namespace completeStandardComplexRestricted

/-- Degreewise: `Res^G_H X_•(G)` in degree `n` is the restriction of the
`G`-resolution term `X_n`. -/
@[simp] lemma X (n : ℤ) :
    (completeStandardComplexRestricted (k := k) H).X n
      = (Rep.resFunctor H.subtype).obj ((completeStandardComplex k G).X n) := rfl

/-- The differentials of `Res^G_H X_•(G)` are the restrictions of the
differentials of `X_•(G)`. -/
@[simp] lemma d (i j : ℤ) :
    (completeStandardComplexRestricted (k := k) H).d i j
      = (Rep.resFunctor H.subtype).map ((completeStandardComplex k G).d i j) := rfl

/-- The **augmentation** `ε : (Res X)₀ ⟶ k` of the restricted complete standard
resolution, the restriction of the `G`-augmentation.  Note
`(resFunctor H.subtype).obj (Rep.trivial k G k) = Rep.trivial k ↥H k`
definitionally (restriction of the trivial module is trivial). -/
-- PORT (rule 3 / §5): transparent wrapper — the `resFunctor H.subtype`-image of the known map
-- `completeStandardComplex.augmentation k G`.
@[implicit_reducible]
noncomputable def augmentation :
    (completeStandardComplexRestricted (k := k) H).X 0 ⟶ Rep.trivial k ↥H k :=
  (Rep.resFunctor H.subtype).map (completeStandardComplex.augmentation k G)

/-- The **coaugmentation** `μ : k ⟶ (Res X)₋₁` (the restricted `G`-norm) of the
restricted complete standard resolution, the restriction of the
`G`-coaugmentation. -/
-- PORT (rule 3 / §5): transparent wrapper — the `resFunctor H.subtype`-image of the known map
-- `completeStandardComplex.coaugmentation k G`.
@[implicit_reducible]
noncomputable def coaugmentation :
    Rep.trivial k ↥H k ⟶ (completeStandardComplexRestricted (k := k) H).X (-1) :=
  (Rep.resFunctor H.subtype).map (completeStandardComplex.coaugmentation k G)

/-- The norm-seam identity `∂₀ = ε ≫ μ` for the restricted resolution: it is the
restriction of the `G`-seam identity `completeStandardComplex.d_zero_negOne_eq`,
using functoriality of `resFunctor`. -/
lemma d_zero_negOne_eq :
    (completeStandardComplexRestricted (k := k) H).d 0 (-1)
      = augmentation H ≫ coaugmentation H := by
  rw [d, completeStandardComplex.d_zero_negOne_eq, Functor.map_comp]
  rfl

/-- **Completeness ingredient 1** (`free` field) for the restricted resolution:
every term of `Res^G_H X_•(G)` is finitely generated free over `k[↥H]`.

Proof by the tautological case split on `n : ℤ`, transporting the `G`-term
identifications through the (additive) restriction functor `Rep.resFunctor
H.subtype`:

* **Positive part** `n = (m : ℕ)`.  The term is definitionally
  `(restrictedStandardComplex H).X m`, so reuse `restrictedStandardComplex_free`
  (`TateChangeOfGroup.lean`): `Fin (m+1) → G` is a free `↥H`-set.

* **Negative part** `n = Int.negSucc m`.  The term is the restriction of the
  `k[G]`-dual term `(dualStandardComplex k G).X m`, which
  `dualStandardComplex_xIso` identifies with the permutation module
  `k[G^{m+1}]`.  Transport that iso through `resFunctor` and transfer freeness
  (`free_finite_of_iso`); the restricted permutation module is f.g. `k[↥H]`-free
  by the same free-`↥H`-set mechanism (`ofMulAction_asModule_free_finite`),
  since `Fin (m+1) → G` is a free `↥H`-set.

blueprint.tex `foundations:restr-complete` (Lemma 1.19),
`foundations:tate-def` (Def. 1.11). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
theorem free_finite [Finite G] (n : ℤ) :
    Module.Free (MonoidAlgebra k ↥H)
        ((completeStandardComplexRestricted (k := k) H).X n).ρ.asModule ∧
      Module.Finite (MonoidAlgebra k ↥H)
        ((completeStandardComplexRestricted (k := k) H).X n).ρ.asModule := by
  classical
  have := Fintype.ofFinite G
  -- The free-`↥H`-set hypothesis for `Fin (m+1) → G` (translation on the first
  -- coordinate is free), reused in both branches.
  have hfree : ∀ (m : ℕ) (g : ↥H) (y : Fin (m + 1) → G), g • y = y → g = 1 := by
    intro m g y hy
    have h0 : (g : G) * y 0 = y 0 := congrFun hy 0
    exact Subtype.ext (mul_right_cancel (b := y 0) (h0.trans (one_mul (y 0)).symm))
  rcases n with m | m
  · -- positive part: definitionally the restricted positive resolution term.
    have hX : (completeStandardComplexRestricted (k := k) H).X (Int.ofNat m)
        = (restrictedStandardComplex (k := k) H).X m := rfl
    rw [hX]
    exact restrictedStandardComplex_free H m
  · -- negative part: restriction of the `k[G]`-dual term `(dualStandardComplex k G).X m`.
    have hX : (completeStandardComplexRestricted (k := k) H).X (Int.negSucc m)
        = (Rep.resFunctor H.subtype).obj ((dualStandardComplex k G).X m) := rfl
    rw [hX]
    -- Restriction of `X_{-1-m} ≅ k[G^{m+1}]` to `Rep k ↥H`.
    refine free_finite_of_iso
      ((Rep.resFunctor H.subtype).mapIso (dualStandardComplex_xIso k G m)) ?_
    -- The restricted permutation module is f.g. free over `k[↥H]`.
    exact ofMulAction_asModule_free_finite (k := k)
      (Γ := ↥H) (Y := Fin (m + 1) → G) (hfree m)

end completeStandardComplexRestricted

/-- The **restricted complete standard resolution** `Res^G_H X_•(G)` packaged as
a term of the abstract `CompleteResolution k ↥H` predicate: the two-sided complex
`completeStandardComplexRestricted k H` together with its augmentation `ε`,
coaugmentation `μ`, degreewise finitely generated `k[↥H]`-freeness, the norm seam
`∂₀ = ε ≫ μ`, and seam exactness at `k`.

blueprint.tex `foundations:restr-complete` (Lemma 1.19).

The `seam` field is the fully-proved restricted seam identity
(`completeStandardComplexRestricted.d_zero_negOne_eq`).  The three deep
completeness fields transport from the `G`-resolution (restriction of scalars
leaves the underlying `k`-module complex, the differentials, and surjectivity /
injectivity of `ε`, `μ` unchanged); their proofs are deferred to the dedicated
proof children of `foundations-10-1-3-1-1-1-1-1-3`:

* `free` — degreewise f.g. `k[↥H]`-freeness across all degrees
  (`foundations-10-1-3-1-1-1-1-1-3-1`);
* `contractible` — the two-sided contracting homotopy over `ModuleCat k`
  (`foundations-10-1-3-1-1-1-1-1-3-2`);
* `augmentation_epi` / `coaugmentation_mono` — seam exactness at `k`
  (`foundations-10-1-3-1-1-1-1-1-3-3`). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19)
@[implicit_reducible]
noncomputable def completeStandardResolutionRestricted [Finite G] : CompleteResolution k ↥H where
  complex := completeStandardComplexRestricted H
  augmentation := completeStandardComplexRestricted.augmentation H
  coaugmentation := completeStandardComplexRestricted.coaugmentation H
  free := completeStandardComplexRestricted.free_finite H
  -- Restriction of scalars leaves the underlying `k`-module complex and its
  -- differentials unchanged, so `forget₂ (Rep k ↥H) _ ∘ resFunctor H.subtype`
  -- applied to `completeStandardComplex k G` is *definitionally* the underlying
  -- `k`-complex of the `G`-resolution.  Hence the `G`-case contracting homotopy
  -- transports verbatim (proved in `foundations-10-1-3-1-1-1-1-1-1-3-2`).
  contractible := (completeStandardResolution k G).contractible
  seam := completeStandardComplexRestricted.d_zero_negOne_eq H
  augmentation_epi :=
    haveI : Epi (completeStandardComplex.augmentation k G) :=
      completeStandardComplex.augmentation_epi k G
    -- `resFunctor` preserves finite colimits, hence epimorphisms; the restricted
    -- augmentation is definitionally its image of the `G`-augmentation.
    (Rep.resFunctor H.subtype).map_epi (completeStandardComplex.augmentation k G)
  coaugmentation_mono :=
    haveI : Mono (completeStandardComplex.coaugmentation k G) :=
      completeStandardComplex.coaugmentation_mono k G
    -- `resFunctor` preserves finite limits, hence monomorphisms; the restricted
    -- coaugmentation is definitionally its image of the `G`-coaugmentation.
    (Rep.resFunctor H.subtype).map_mono (completeStandardComplex.coaugmentation k G)

end TateCohomology
