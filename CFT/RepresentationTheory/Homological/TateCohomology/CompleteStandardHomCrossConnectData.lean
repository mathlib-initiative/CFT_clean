/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.ShapiroNaturalityCoreComplete

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteStandardHomConnectData


/-!
# Foundations: cross-group `ConnectData.map` for the coind Hom-duality bridge

blueprint.tex `foundations:shapiro` (Prop. 1.13), `foundations:restr-complete`
(Lemma 1.19), `foundations:tate-def` (Def. 1.11).

Setting: a finite group `G`, a finite subgroup `K ≤ G`, `A : Rep k G`, and the
restricted coefficient `C := Rep.res K.subtype A : Rep k ↥K`.

This module packages the cross-resolution coind Hom-duality bridge
`crossResolutionBridge C` (`ShapiroNaturalityCoreComplete.lean`) — the chain map
from the coind `Hom`-complex over the complete standard resolution of `G` to the
`K`-Hom complex over the complete standard resolution of `↥K` — as a genuine
`CochainComplex.ConnectData.map` between the two `ConnectData` packagings

* `csHomConnectData (Coind C)` (over the group `G`, positive part
  `(standardComplex k G).linearYonedaObj k (Coind C)`, negative part
  `dualStandardComplexHomComplex (Coind C)`), and
* `csHomConnectData C` (over the group `↥K`).

The two connect-map legs are the negative-degree (`crossConnectFK`) and
positive-degree (`crossConnectFL`) restrictions of the reshaped/transported
bridge; both objects live in `ModuleCat k`, so — although the two `ConnectData`
sit over *different groups* — the cross-group `ConnectData.map` is well-typed.

## The scaffold (operator ruling 2026-07-26 ~17:55 CEST, `p15-degree-one-anchor-1-4-1-4`)

Session 1 (this file) lands the `ConnectData.map` structure with its two legs
`crossConnectFK`/`crossConnectFL` as compiling defs, leaving only the seam
commutation `crossConnectSeam`
(`fK.f 0 ≫ (csHomConnectData C).d₀ = (csHomConnectData (Coind C)).d₀ ≫ fL.f 0`)
as `sorry -- proof: p15-degree-one-anchor-1-4-1-4` (self-tag, policy-legal per the
grant). Session 2 discharges the seam and closes the intertwiner residual via
Mathlib's `CochainComplex.ConnectData.homologyMap_map_of_eq_neg_succ`
(`Algebra/Homology/Embedding/Connect.lean`) — which collapses the whole
degree-`(-2)` homology square to a single `homologyMap (crossConnectFK) 1` — plus
the degree-`1` group-homology generator match
(`coinvariantsTensorIndHom_mk_tmul_indVMk` ↔
`resCompletionRcyInvG_f`/`resCoindHomEquiv`).
-/

@[expose] public section

open CategoryTheory Opposite Rep

namespace TateCohomology

universe u

-- Route P (p15-finite-refactor-1): supply the `Fintype` an internal Mathlib API
-- may require locally from the ambient `[Finite]` binders (proof-irrelevance defeq).

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
variable (A : Rep.{u} k G) (K : Subgroup G) [Finite ↥K] [DecidableEq ↥K]

attribute [local instance] Fintype.ofFinite in
/-- **The reshaped cross-resolution bridge as a map of `completeStandardHomComplex`es.**
`crossResolutionBridge C` is a chain map between `mapHomologicalComplex`-typed
objects over the shape `(ComplexShape.down ℤ).symm`; reshaping it (a no-op on
objects/differentials/components, since `(down ℤ).symm = up ℤ` definitionally)
presents it directly as a morphism
`completeStandardHomComplex (Coind C) ⟶ completeStandardHomComplex C`, the exact
domain/codomain `csHomComplexIso` identifies with the `ConnectData` packagings. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19), foundations:shapiro (Prop. 1.13)
noncomputable def crossConnectChainMap :
    completeStandardHomComplex (Rep.coind K.subtype (Rep.res K.subtype A)) ⟶
      completeStandardHomComplex (Rep.res K.subtype A) :=
  HomologicalComplex.reshapeMap (rfl : (ComplexShape.down ℤ).symm = ComplexShape.up ℤ)
    (crossResolutionBridge (Rep.res K.subtype A))

-- PORT_STANDARD.md §3 rule 2 / §5 (task port-foundations-p15-seamtags): transparent wrapper —
-- `HomologicalComplex.reshapeMap` of the known map `crossResolutionBridge` along a `rfl` shape
-- equality, no data of its own.  Tagging it lets consumers' proof terms typecheck at `.implicit`
-- instead of declaring a seam.  Written as a separate `attribute` command, not `@[...]` on the
-- declaration: `sig_set` in scripts/port_gate_check.py folds an attribute prefix into the
-- signature string, so the `@[...]` form would read as a statement change (rule 5).
attribute [implicit_reducible] crossConnectChainMap

/-- **The cross-resolution bridge, transported onto the `ConnectData` cochain
complexes.**  Conjugating `crossConnectChainMap` by the reshape isos
`csHomComplexIso` presents the bridge as a chain map between the packaged
cochain complexes `(csHomConnectData (Coind C)).cochainComplex` and
`(csHomConnectData C).cochainComplex`, from which the two `ConnectData.map` legs
are read off by restriction to the positive/negative halves. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — packaged bridge
noncomputable def crossConnectCochainMap :
    (csHomConnectData (Rep.coind K.subtype (Rep.res K.subtype A))).cochainComplex ⟶
      (csHomConnectData (Rep.res K.subtype A)).cochainComplex :=
  (csHomComplexIso (Rep.coind K.subtype (Rep.res K.subtype A))).hom
    ≫ crossConnectChainMap A K
    ≫ (csHomComplexIso (Rep.res K.subtype A)).inv

-- PORT_STANDARD.md §3 rule 2 / §5: transparent wrapper — a composite of two known isos with the
-- known map `crossConnectChainMap` (iso relabel), no data of its own.
attribute [implicit_reducible] crossConnectCochainMap

/-- **The positive-degree leg (`fL`) of the cross-group `ConnectData.map`.**  The
restriction of the packaged bridge `crossConnectCochainMap` to degrees `≥ 0`
(via the `ConnectData` `restrictionGEIso`), a chain map of the positive halves
`(standardComplex k G).linearYonedaObj k (Coind C) ⟶
 (standardComplex k ↥K).linearYonedaObj k C`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13) — positive Shapiro generator leg
noncomputable def crossConnectFL :
    (Rep.standardComplex k G).linearYonedaObj k
        (Rep.coind K.subtype (Rep.res K.subtype A)) ⟶
      (Rep.standardComplex k ↥K).linearYonedaObj k (Rep.res K.subtype A) :=
  (csHomConnectData (Rep.coind K.subtype (Rep.res K.subtype A))).restrictionGEIso.inv
    ≫ HomologicalComplex.restrictionMap (crossConnectCochainMap A K)
        (ComplexShape.embeddingUpIntGE 0)
    ≫ (csHomConnectData (Rep.res K.subtype A)).restrictionGEIso.hom

-- PORT_STANDARD.md §3 rule 2 / §5: transparent wrapper — the `restrictionGEIso` conjugate of the
-- known map `crossConnectCochainMap`, the positive-half twin of `crossConnectFK`.
attribute [implicit_reducible] crossConnectFL

/-- **The negative-degree leg (`fK`) of the cross-group `ConnectData.map`.**  The
restriction of the packaged bridge `crossConnectCochainMap` to degrees `≤ -1`
(via the `ConnectData` `restrictionLEIso`), a chain map of the negative halves
`dualStandardComplexHomComplex (Coind C) ⟶ dualStandardComplexHomComplex C`.  Its
degree-`1` homology map is the sole residual obligation after the
`homologyMap_map_of_eq_neg_succ` collapse (session 2). -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — negative coind Hom-duality leg
noncomputable def crossConnectFK :
    dualStandardComplexHomComplex (Rep.coind K.subtype (Rep.res K.subtype A)) ⟶
      dualStandardComplexHomComplex (Rep.res K.subtype A) :=
  (csHomConnectData (Rep.coind K.subtype (Rep.res K.subtype A))).restrictionLEIso.inv
    ≫ HomologicalComplex.restrictionMap (crossConnectCochainMap A K)
        (ComplexShape.embeddingUpIntLE (-1))
    ≫ (csHomConnectData (Rep.res K.subtype A)).restrictionLEIso.hom

-- PORT_STANDARD.md §3 rule 2 / §5: transparent wrapper — the `restrictionLEIso` conjugate of the
-- known map `crossConnectCochainMap`, i.e. a composite of known morphisms.
attribute [implicit_reducible] crossConnectFK

omit [DecidableEq G] [DecidableEq ↥K] in
/-- **Seam commutation of the two cross-group `ConnectData.map` legs.**  The
compatibility of `crossConnectFK`/`crossConnectFL` at the ℤ→ℕ connect seam
(`fK.f 0 ≫ (csHomConnectData C).d₀ = (csHomConnectData (Coind C)).d₀ ≫ fL.f 0`),
the last datum needed to assemble the `ConnectData.map`.  This is the seam of the
reshaped/transported `crossConnectCochainMap` at the `(-1) → 0` boundary,
discharged in session 2 of the scaffold grant. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:restr-complete (Lemma 1.19)
lemma crossConnectSeam :
    (crossConnectFK A K).f 0 ≫ (csHomConnectData (Rep.res K.subtype A)).d₀
      = (csHomConnectData (Rep.coind K.subtype (Rep.res K.subtype A))).d₀
          ≫ (crossConnectFL A K).f 0 := by
  have key := (crossConnectCochainMap A K).comm (-1 : ℤ) 0
  simp only [CochainComplex.ConnectData.cochainComplex_d,
    CochainComplex.ConnectData.d_sub_one_zero] at key
  simp only [crossConnectFK, crossConnectFL, HomologicalComplex.comp_f,
    HomologicalComplex.restrictionMap_f,
    CochainComplex.ConnectData.restrictionLEIso_inv_f,
    CochainComplex.ConnectData.restrictionLEIso_hom_f,
    CochainComplex.ConnectData.restrictionGEIso_inv_f,
    CochainComplex.ConnectData.restrictionGEIso_hom_f,
    HomologicalComplex.restrictionXIso, eqToIso.inv, eqToIso.hom,
    ]
  exact key

/-- **The cross-group `ConnectData.map` for the coind Hom-duality bridge.**
Assembled from the two legs `crossConnectFK` (negative half) and `crossConnectFL`
(positive half) with the seam `crossConnectSeam`, this is the genuine
`CochainComplex.ConnectData.map` between `csHomConnectData (Coind C)` and
`csHomConnectData C`.  By construction (session 2) it equals the transported
bridge `crossConnectCochainMap`, so `homologyMap_map_of_eq_neg_succ` reduces its
degree-`(-2)` homology map to `homologyMap (crossConnectFK) 1`. -/
-- blueprint.tex foundations:shapiro (Prop. 1.13), foundations:restr-complete (Lemma 1.19)
noncomputable def crossConnectMap :
    (csHomConnectData (Rep.coind K.subtype (Rep.res K.subtype A))).cochainComplex ⟶
      (csHomConnectData (Rep.res K.subtype A)).cochainComplex :=
  (csHomConnectData (Rep.coind K.subtype (Rep.res K.subtype A))).map
    (csHomConnectData (Rep.res K.subtype A))
    (crossConnectFK A K) (crossConnectFL A K) (crossConnectSeam A K)

-- PORT_STANDARD.md §3 rule 2 / §5: transparent wrapper — `CochainComplex.ConnectData.map` applied
-- to the two known legs `crossConnectFK` / `crossConnectFL` and the seam proof; it packages, it
-- does not construct.  Removes the only remaining `ours` seam of
-- `CompleteStandardHomIntertwiner::crossResolutionBridge_homologyIsoNeg_bridge`.
attribute [implicit_reducible] crossConnectMap

/-- Conjugating a chain map's degree-`j` component by the object `eqToHom`s for an
index equality `i = j` recovers its degree-`i` component.  Used to identify the
restricted `ConnectData.map` legs with the transported bridge components, where
the restriction embeddings reindex `ℕ`-degrees to `ℤ`-degrees. -/
private lemma eqToHom_conj_f {C D : CochainComplex (ModuleCat.{u} k) ℤ} (φ : C ⟶ D)
    {i j : ℤ} (h : i = j) :
    eqToHom (by rw [h] : C.X i = C.X j) ≫ φ.f j ≫ eqToHom (by rw [h] : D.X j = D.X i)
      = φ.f i := by
  subst h; simp

omit [DecidableEq G] [DecidableEq ↥K] in
lemma crossConnectMap_eq_cochainMap :
    crossConnectMap A K = crossConnectCochainMap A K := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  match i with
  | Int.ofNat n =>
    change (crossConnectFL A K).f n = (crossConnectCochainMap A K).f (Int.ofNat n)
    simp only [crossConnectFL, HomologicalComplex.comp_f, HomologicalComplex.restrictionMap_f,
      CochainComplex.ConnectData.restrictionGEIso_inv_f,
      CochainComplex.ConnectData.restrictionGEIso_hom_f,
      HomologicalComplex.restrictionXIso, eqToIso.inv, eqToIso.hom]
    exact eqToHom_conj_f (crossConnectCochainMap A K)
      (i := Int.ofNat n) (j := (ComplexShape.embeddingUpIntGE 0).f n)
      (by simp [ComplexShape.embeddingUpIntGE])
  | Int.negSucc n =>
    change (crossConnectFK A K).f n = (crossConnectCochainMap A K).f (Int.negSucc n)
    simp only [crossConnectFK, HomologicalComplex.comp_f, HomologicalComplex.restrictionMap_f,
      CochainComplex.ConnectData.restrictionLEIso_inv_f,
      CochainComplex.ConnectData.restrictionLEIso_hom_f,
      HomologicalComplex.restrictionXIso, eqToIso.inv, eqToIso.hom]
    exact eqToHom_conj_f (crossConnectCochainMap A K)
      (i := Int.negSucc n) (j := (ComplexShape.embeddingUpIntLE (-1)).f n)
      (by rw [ComplexShape.embeddingUpIntLE_f]; omega)

omit [DecidableEq G] [DecidableEq ↥K] in
/-- **Concrete form of the negative leg `crossConnectFK` in `ℕ`-degree `n`.**
The restriction-packaged negative leg's degree-`n` component is exactly the
transported packaged bridge `crossConnectCochainMap` at ℤ-degree `Int.negSucc n`
(the reshape/`eqToHom` conjugation of the restriction embedding is a no-op on the
underlying component).  This extracts the `Int.negSucc` branch of
`crossConnectMap_eq_cochainMap` as a standalone reusable read-off so downstream
residuals (e.g. the degree-`1` coind Hom-duality intertwiner leaf) can concretize
the `crossConnectFK` RHS substrate without re-deriving the reshape. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — negative leg component read-off
lemma crossConnectFK_f (n : ℕ) :
    (crossConnectFK A K).f n = (crossConnectCochainMap A K).f (Int.negSucc n) := by
  simp only [crossConnectFK, HomologicalComplex.comp_f, HomologicalComplex.restrictionMap_f,
    CochainComplex.ConnectData.restrictionLEIso_inv_f,
    CochainComplex.ConnectData.restrictionLEIso_hom_f,
    HomologicalComplex.restrictionXIso, eqToIso.inv, eqToIso.hom]
  exact eqToHom_conj_f (crossConnectCochainMap A K)
    (i := Int.negSucc n) (j := (ComplexShape.embeddingUpIntLE (-1)).f n)
    (by rw [ComplexShape.embeddingUpIntLE_f]; omega)

omit [DecidableEq G] [DecidableEq ↥K] in
/-- **The degree-`1` negative leg `crossConnectFK` is the packaged bridge at
ℤ-degree `-2`.**  Specialization of `crossConnectFK_f` at `n = 1`
(`Int.negSucc 1 = -2`).  This is the RHS substrate the degree-`1` coind
Hom-duality intertwiner residual matches on generators: via
`crossConnectCochainMap` (`= csHomComplexIso.hom ≫ crossConnectChainMap ≫
csHomComplexIso.inv`) the RHS reduces to the reshaped `crossResolutionBridge`
component at ℤ-degree `-2`. -/
-- blueprint.tex foundations:restr-complete (Lemma 1.19) — degree-1 RHS substrate
lemma crossConnectFK_f_one :
    (crossConnectFK A K).f 1 = (crossConnectCochainMap A K).f (-2) := by
  simpa using crossConnectFK_f A K 1

end TateCohomology
