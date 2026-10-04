/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.Basic
import CFT.ProfiniteCohomology.TensorCoeffNaturality
import CFT.ProfiniteCup.CompatLeibnizCore
import CFT.ProfiniteCup.RestrictionNaturality
import CFT.ProfiniteCup.CorestrictionNaturality
import CFT.ProfiniteCup.LayerCorProjection
import CFT.Cup.ChangeOfGroup
import CFT.ProfiniteCohomology.TateRestriction
import CFT.ProfiniteCohomology.TateCorestrictionLimitAssembly
import CFT.ProfiniteCohomology.TateLES
import CFT.ClassFormations.TateLESBoundary
import CFT.ClassFormations.LayerUniversalNorms
import CFT.ClassFormations.LevelCompact
import CFT.ProfiniteCup.LayerColumnDeltaProfinitePi
import CFT.ProfiniteCup.LayerEvalPairingAssembly
import CFT.ProfiniteCup.LayerTerm2FirstFactor
import CFT.ClassFormations.UNSurjectivityColumnFiniteLayerBridgeZero

/-!
# Part 8: compatibilities of the profinite cup product — clauses (i)–(iii)

This module states the first three clauses of `prop:profinite-cup-compat`
(`blueprint.tex`, `\label{prop:profinite-cup-compat}`), the compatibility
properties of the profinite cup product `cor:profinite-cup-pairing`
(`CFT.ProfiniteCup.exists_profiniteCupPairing`). All three clauses live in the
degree range `q = i + m ≥ 1` with `i ≤ 0`, `m ≥ 1` (the profinite pairing places
a Tate factor `Ĥⁱ` with `i ≤ 0` first and a positive factor `Hᵐ`, `m ≥ 1`,
second, output degree `q = i + m ≥ 1`).

Because the profinite cup is produced by an *existence* statement
(`exists_profiniteCupPairing`), every clause is stated in the ∃-pairing style: it
quantifies over *any* pairing satisfying the finite-layer characterization of
`cor:profinite-cup-pairing` (mirroring `profiniteCupSwapped_graded_comm`). The
predicate `IsProfiniteCupPairing` packages that characterization.

* clause (i) — `profiniteCup_compat_inflation`: the profinite cup is *the* map
  induced on (co)limits by the finite-layer cups (compatibility with inflation
  from finite layers), in the sense of `profinite-cohom:functor-limit`. Rendered
  as uniqueness of the finite-layer descent.
* clause (ii) — `profiniteCup_compat_naturality`: functoriality/naturality of the
  pairing in `A, B, C` along `tateProfiniteMap`.
* clause (iii) — `profiniteCup_compat_res` (restriction is a cup homomorphism)
  and `profiniteCup_compat_cor` (the projection formula
  `cor(ξ ∪ res y) = cor ξ ∪ y`) for an OPEN subgroup `H ≤ G`, using
  `tateProfiniteRes` / `tateProfiniteCor` from `profinite-cohom:functor-limit`.

Proofs are deferred to `profinite-cup-8`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CFT.Foundations CFT.Cup CFT.ProfiniteCohomology

namespace CFT.ProfiniteCup

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency
-- (same idiom as `CFT/ProfiniteCohomology/TateShapiroNegDesc.lean`).
private noncomputable local instance instFintypeOfFiniteLocal (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

/-- **Finite-layer characterization** of the profinite cup product
(`cor:profinite-cup-pairing`): the predicate satisfied by the pairing produced by
`exists_profiniteCupPairing`. A pairing
`Ĥⁱ(G, A) ⊗ Hᵐ(G, B) ⟶ H^{i+m}(G, C)` satisfies it iff, for every open normal
`U`, precomposing with the level-`U` coprojection `tateProfiniteι` on the
positive factor equals the level-`U` cup `profiniteLayerCup` precomposed with the
limit projection `tateProfiniteπ` on the Tate factor and postcomposed with the
level-`U` coprojection into the target (the profinite reflection of
`x ∪ y = inf(x_U ∪ y_U)`). -/
-- blueprint.tex prop:profinite-cup-compat (i) (finite-layer characterization of the profinite cup)
-- `@[implicit_reducible]`: a transparent predicate abbreviation (a `∀ U, _ = _`); consumers
-- apply it to a layer `U`, which must unfold it.
@[implicit_reducible]
def IsProfiniteCupPairing {k G : Type u} [CommRing k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    (pairing : tateProfinite A i ⊗ tateProfinite B m ⟶ tateProfinite C (i + m)) : Prop :=
  ∀ U : OpenNormalSubgroup G,
    MonoidalCategory.tensorHom (𝟙 (tateProfinite A i))
          (tateProfiniteι B m (by omega) U) ≫ pairing =
      MonoidalCategory.tensorHom (tateProfiniteπ A i hi U)
          (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat)) ≫
        profiniteLayerCup A B C φ i m hm hq U ≫
          tateProfiniteι C (i + m) (by omega) U

/-- **General-degree finite-layer characterization of the evaluation cup**
used by `prop:profinite-cup-compat` clause (v)/(v′). Whereas clauses (i)–(iv)
place a Tate factor (`i ≤ 0`) first and a positive factor (`m ≥ 1`) second, the
two-sided evaluation-cup identity of clause (v) is evaluated at the fixed target
degree `m + q = 2` with `m` ranging over **all** integers, so the first factor
degree `p` can be `≤ 0`, `= 0`, or `≥ 1`. Since the target degree is `2 > 0`,
the pair `(p, q)` with `p + q = 2` always lands in exactly one of three regimes,
and this predicate pins the pairing down in each:

* `p ≤ 0`, `q ≥ 1` (Tate factor first): the finite-layer characterization
  `IsProfiniteCupPairing` (`cor:profinite-cup-pairing`);
* `p ≥ 1`, `q ≤ 0` (Tate factor second): the pairing is the swapped cup
  `profiniteCupSwapped` (`cor:profinite-cup-pairing-swapped`), pinned by its
  graded-commutativity characterization `profiniteCupSwapped_graded_comm`;
* `p ≥ 1`, `q ≥ 1` (both positive): the both-positive finite-layer
  characterization of `exists_profiniteCupPairingPos` (`profiniteLayerCupPos`).

The both-negative regime (`p ≤ 0`, `q ≤ 0`) cannot occur at target degree
`p + q = 2`, so no clause is needed for it. -/
-- blueprint.tex prop:profinite-cup-compat (v)/(v′)
-- (general-degree finite-layer characterization of the evaluation cup, m+q=2)
-- `@[implicit_reducible]`: a transparent predicate abbreviation (a conjunction of
-- layer clauses); consumers project and apply its clauses, which must unfold it.
@[implicit_reducible]
def IsProfiniteEvalCupPairing {k G : Type u} [CommRing k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (D M C : Rep k G) (φ : D ⊗ M ⟶ C) (p q : ℤ)
    (pairing : tateProfinite D p ⊗ tateProfinite M q ⟶ tateProfinite C (p + q)) : Prop :=
  (∀ (hp : p ≤ 0) (hq : 1 ≤ q) (hpq : 1 ≤ p + q),
      IsProfiniteCupPairing D M C φ p q hp hq hpq pairing) ∧
  (∀ (hp : 1 ≤ p) (hq : q ≤ 0) (hpq : 1 ≤ p + q),
      pairing = profiniteCupSwapped D M C φ p q hp hq hpq) ∧
  (∀ (hp : 1 ≤ p) (hq : 1 ≤ q) (U : OpenNormalSubgroup G),
      MonoidalCategory.tensorHom (tateProfiniteι D p (by omega) U)
            (tateProfiniteι M q (by omega) U) ≫ pairing =
          profiniteLayerCupPos D M C φ p q hp hq U ≫ tateProfiniteι C (p + q) (by omega) U)

/-- **Existence of an evaluation-cup pairing with a Tate first factor** (`p ≤ 0`).

When the first factor sits in Tate degree `p ≤ 0` (with `q ≥ 1`, `p + q ≥ 1`),
the profinite cup pairing of `cor:profinite-cup-pairing`
(`exists_profiniteCupPairing`) already supplies a map satisfying
`IsProfiniteEvalCupPairing`: clause 1 (the finite-layer characterization
`IsProfiniteCupPairing`) is *exactly* its defining spec, while clauses 2 and 3
(both of which require `1 ≤ p`) are vacuous under `p ≤ 0`, discharged by `omega`.

This is the wrapper the dual-4-4 ladder verticals
(`ThetaResolutionVerticals`, degrees `(i, 2-i)` with `i ≤ 0`) and the δ-rung
(`thetaDeltaLadderRung`, degrees `(m+1, 2-(m+1))` and `(m, 2-m)` with `m ≤ -1`)
consume: their first factor `Hom(-,C)` always sits in a Tate degree `≤ 0`, so no
case of the predicate outside clause 1 is ever non-vacuous. -/
-- blueprint.tex prop:profinite-cup-compat (v)/(v′)
-- (evaluation cup with a Tate first factor, p ≤ 0; only clause 1 is non-vacuous)
theorem exists_isProfiniteEvalCupPairing {k G : Type u} [CommRing k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (D M C : Rep k G) (φ : D ⊗ M ⟶ C) (p q : ℤ)
    (hp : p ≤ 0) (hq : 1 ≤ q) (hpq : 1 ≤ p + q) :
    ∃ pairing : tateProfinite D p ⊗ tateProfinite M q ⟶ tateProfinite C (p + q),
      IsProfiniteEvalCupPairing D M C φ p q pairing := by
  refine ⟨Classical.choose
      (exists_profiniteCupPairing (A := D) (B := M) C φ p q hp hq hpq), ?_, ?_, ?_⟩
  · -- clause 1: the finite-layer characterization is the `choose`-spec of the pairing
    intro _ _ _
    exact Classical.choose_spec
      (exists_profiniteCupPairing (A := D) (B := M) C φ p q hp hq hpq)
  · -- clause 2: vacuous, `1 ≤ p` contradicts `p ≤ 0`
    intro hp' _ _; exact absurd hp' (by omega)
  · -- clause 3: vacuous, `1 ≤ p` contradicts `p ≤ 0`
    intro hp' _ _; exact absurd hp' (by omega)

section CompatAux

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Factor a tensor with a composite second factor through the coprojection
`𝟙 ⊗ h`. Pure `MonoidalCategory` interchange; used to isolate the finite-layer
coprojection `𝟙 ⊗ tateProfiniteι` for the pairing characterizations. -/
theorem tensorHom_comp_id_snd {X Y Z W V : ModuleCat.{u} k}
    (f : X ⟶ Y) (g : Z ⟶ W) (h : W ⟶ V) :
    MonoidalCategory.tensorHom f (g ≫ h)
      = MonoidalCategory.tensorHom f g ≫ MonoidalCategory.tensorHom (𝟙 Y) h := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

/-- Factor a tensor with a composite second factor through the *first*-slot
coprojection `𝟙 ⊗ g`. Pure `MonoidalCategory` interchange; the mirror of
`tensorHom_comp_id_snd` used to isolate a first-slot identity coprojection. -/
theorem id_tensorHom_comp_snd {X Y Z W V : ModuleCat.{u} k}
    (f : X ⟶ Y) (g : Z ⟶ W) (h : W ⟶ V) :
    MonoidalCategory.tensorHom f (g ≫ h)
      = MonoidalCategory.tensorHom (𝟙 X) g ≫ MonoidalCategory.tensorHom f h := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]

/-- Factor a tensor with a composite first factor through the coprojection
`f ⊗ 𝟙`. Pure `MonoidalCategory` interchange. -/
theorem comp_tensorHom_id_fst {X Y Z W V : ModuleCat.{u} k}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : W ⟶ V) :
    MonoidalCategory.tensorHom (f ≫ g) h
      = MonoidalCategory.tensorHom f (𝟙 W) ≫ MonoidalCategory.tensorHom g h := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]

/-- **Slot interchange** of a second-slot coprojection past a first-slot map: both
sides equal `tensorHom f g`.  Pure `MonoidalCategory` interchange (the `tensorHom`
form of `whisker_exchange`), stated over generic `ModuleCat` objects so that it
elaborates without unfolding the giant profinite Tate limit/colimit objects (used
to interchange `(𝟙 ⊗ ι_B) ≫ ((δNeg ≫ e) ⊗ 𝟙)` in the first-variable δ-compat
assembly, where a direct `whisker_exchange` `whnf`-loops under
`respectTransparency false`). -/
theorem id_tensorHom_comp_tensorHom_id {X Y Z W : ModuleCat.{u} k}
    (f : X ⟶ Y) (g : Z ⟶ W) :
    MonoidalCategory.tensorHom (𝟙 X) g ≫ MonoidalCategory.tensorHom f (𝟙 W)
      = MonoidalCategory.tensorHom f (𝟙 Z) ≫ MonoidalCategory.tensorHom (𝟙 Y) g := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
-- `respectTransparency.types false`: Mathlib's `(groupCohomology.functor k Q n).obj Y` and
-- `groupCohomology Y n` are the same object only up to unfolding `groupCohomology.functor`, and
-- the `reassoc_of%`/`Category.assoc` rewrites must identify them (as in the source proofs).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Comparison-iso naturality with the positive degree cast, `H → Ĥ` direction.** For a
map `f : X ⟶ Y` of representations of a finite group and a positive degree `n`, the
ordinary cohomology map followed by the comparison iso `Hⁿ ≅ Ĥⁿ` and the degree cast
`↑n.toNat = n` equals the same comparison followed by the Tate cohomology map. -/
theorem groupCohomology_map_comp_tateCast {Q : Type u} [Group Q] [Finite Q] {X Y : Rep k Q}
    (f : X ⟶ Y) (n : ℤ) (hn : 1 ≤ n) [NeZero n.toNat] :
    (groupCohomology.functor k Q n.toNat).map f ≫
        ((tateCohomologyIsoGroupCohomology Y n.toNat).inv ≫
          eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)]))
      = ((tateCohomologyIsoGroupCohomology X n.toNat).inv ≫
          eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)])) ≫
        (tateCohomologyFunctor n).map f := by
  have hn' : ((n.toNat : ℤ)) = n := Int.toNat_of_nonneg (by omega)
  have hnat :
      (groupCohomology.functor k Q n.toNat).map f ≫
          (tateCohomologyIsoGroupCohomology Y n.toNat).inv
        = (tateCohomologyIsoGroupCohomology X n.toNat).inv ≫
          (tateCohomologyFunctor ((n.toNat : ℤ))).map f := by
    have h := (TateCohomology.isoGroupCohomology (R := k) (G := Q) n.toNat).inv.naturality f
    simp only [groupCohomology.functor_map] at h
    simp only [tateCohomologyIsoGroupCohomology, Iso.app_inv]
    exact h
  have heq :
      (tateCohomologyFunctor ((n.toNat : ℤ))).map f ≫
          eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)] :
            tateCohomology Y (n.toNat : ℤ) = tateCohomology Y n)
        = eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)] :
            tateCohomology X (n.toNat : ℤ) = tateCohomology X n) ≫
          (tateCohomologyFunctor n).map f := by
    rw [Functor.congr_hom (congrArg (tateCohomologyFunctor (R := k) (G := Q)) hn') f]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [reassoc_of% hnat]
  erw [Category.assoc]
  rw [heq]
  exact (Category.assoc _ _ _).symm

-- `respectTransparency.types false`: Mathlib's `(groupCohomology.functor k Q n).obj Y` and
-- `groupCohomology Y n` are the same object only up to unfolding `groupCohomology.functor`, and
-- the `reassoc_of%`/`Category.assoc` rewrites must identify them (as in the source proofs).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Comparison-iso naturality with the positive degree cast, `Ĥ → H` direction.** For a
map `f : X ⟶ Y` of representations of a finite group and a positive degree `n`, the Tate
cohomology map followed by the degree cast `n = ↑n.toNat` and the comparison iso
`Ĥⁿ ≅ Hⁿ` equals the same comparison followed by the ordinary cohomology map. -/
theorem tateCast_comp_groupCohomology_map {Q : Type u} [Group Q] [Finite Q] {X Y : Rep k Q}
    (f : X ⟶ Y) (n : ℤ) (hn : 1 ≤ n) [NeZero n.toNat] :
    (tateCohomologyFunctor n).map f ≫
        eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)]) ≫
          (tateCohomologyIsoGroupCohomology Y n.toNat).hom
      = eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)]) ≫
        (tateCohomologyIsoGroupCohomology X n.toNat).hom ≫
          (groupCohomology.functor k Q n.toNat).map f := by
  have hn' : ((n.toNat : ℤ)) = n := Int.toNat_of_nonneg (by omega)
  have hnat := tateCohomologyFunctor_map_comp_isoGroupCohomology f n.toNat
  have heq :
      (tateCohomologyFunctor n).map f ≫
          eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)] :
            tateCohomology Y n = tateCohomology Y (n.toNat : ℤ))
        = eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)] :
            tateCohomology X n = tateCohomology X (n.toNat : ℤ)) ≫
          (tateCohomologyFunctor ((n.toNat : ℤ))).map f := by
    rw [Functor.congr_hom (congrArg (tateCohomologyFunctor (R := k) (G := Q)) hn'.symm) f]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [reassoc_of% heq]
  rw [hnat]
  rfl


omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Positive-degree `ι`-compatibility of `tateProfiniteMap`** (`n ≥ 1`).

For the inflation-colimit (positive-degree) branch of the profinite Tate object,
the coprojection `tateProfiniteι` intertwines the coefficient-induced map
`tateProfiniteMap A B f n` with the finite-layer coefficient map
`Hⁿ(G/U, f^U)`. Dual to the limit-projection compatibility
`tateProfiniteMap_comp_π` (`i ≤ 0` branch). Derived from `tateProfiniteMap_of_pos`,
the colimit-cocone law `ι_colimMap`, and `finiteLayerSystemNatTrans_app`. -/
-- blueprint.tex profinite-cohom:tate-profinite (`tateProfiniteMap` compatible with the `ι`)
theorem tateProfiniteMap_comp_ι (A B : Rep k G) (f : A ⟶ B) (n : ℤ) (hn : ¬ n ≤ 0)
    (U : OpenNormalSubgroup G) :
    tateProfiniteι A n hn U ≫ tateProfiniteMap A B f n
      = (groupCohomology.functor k (G ⧸ (U : Subgroup G)) n.toNat).map
          (fixedRepMap A B f (U : Subgroup G)) ≫ tateProfiniteι B n hn U := by
  rw [tateProfiniteMap_of_pos A B f n hn, tateProfiniteι, tateProfiniteι]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [ι_colimMap_assoc]
  rw [finiteLayerSystemNatTrans_app]
  rfl

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Finite-layer coefficient naturality of `profiniteLayerCup`** (`cup:tate`(i)
functoriality at a finite layer `G/U`).

For compatible coefficient maps `fA, fB, fC` (`(fA ⊗ fB) ≫ φ' = φ ≫ fC`), the
level-`U` finite-layer cup `profiniteLayerCup` is natural in `A, B, C` along the
layer coefficient maps: the Tate map `Ĥⁱ(G/U, fA^U)` on the negative factor, the
ordinary cohomology map `Hᵐ(G/U, fB^U)` on the positive factor, and
`H^{i+m}(G/U, fC^U)` on the target. This is `IsTateCup.functorial` for the finite
group `G/U`, threaded through the comparison isos `Ĥ = H` in positive degrees. -/
-- blueprint.tex prop:profinite-cup-compat (ii) (finite-layer coefficient naturality)
-- Length (~60 lines): `IsTateCup.functorial` on `G/U` between the comparison-iso bridges;
-- the two bridges are extracted (`groupCohomology_map_comp_tateCast`,
-- `tateCast_comp_groupCohomology_map`, shared with `profiniteLayerCupPos_coeff_naturality`).
-- What remains is the leading tensor interchange `hlead` and the assembly. Not circular.
theorem profiniteLayerCup_coeff_naturality
    (A B C A' B' C' : Rep k G) (φ : A ⊗ B ⟶ C) (φ' : A' ⊗ B' ⟶ C')
    (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C')
    (hcompat : MonoidalCategory.tensorHom fA fB ≫ φ' = φ ≫ fC)
    (i m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ i + m) (U : OpenNormalSubgroup G) :
    MonoidalCategory.tensorHom
          ((tateCohomologyFunctor i).map
            (fixedRepMap A A' fA (U : Subgroup G)))
          ((groupCohomology.functor k (G ⧸ (U : Subgroup G)) m.toNat).map
            (fixedRepMap B B' fB (U : Subgroup G))) ≫
        profiniteLayerCup A' B' C' φ' i m hm hq U =
      profiniteLayerCup A B C φ i m hm hq U ≫
        (groupCohomology.functor k (G ⧸ (U : Subgroup G)) (i + m).toNat).map
          (fixedRepMap C C' fC (U : Subgroup G)) := by
  have hUn : (U : Subgroup G).Normal := U.isNormal'
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero (i + m).toNat := ⟨by omega⟩
  have hm' : ((m.toNat : ℤ)) = m := Int.toNat_of_nonneg (by omega)
  have hq' : (((i + m).toNat : ℤ)) = i + m := Int.toNat_of_nonneg (by omega)
  -- The layer coefficient pairings on `Rep k (G/U)`.
  -- The commuting square of pairings, from `tensorCoeff` naturality + `fixedRepMap` functoriality.
  have hsq : MonoidalCategory.tensorHom (fixedRepMap A A' fA (U : Subgroup G))
        (fixedRepMap B B' fB (U : Subgroup G)) ≫
        (tensorCoeff A' B' (U : Subgroup G) ≫ fixedRepMap (A' ⊗ B') C' φ' (U : Subgroup G))
      = (tensorCoeff A B (U : Subgroup G) ≫ fixedRepMap (A ⊗ B) C φ (U : Subgroup G)) ≫
          fixedRepMap C C' fC (U : Subgroup G) := by
    rw [← Category.assoc, tensorCoeff_naturality, Category.assoc, Category.assoc,
      ← fixedRepMap_comp, ← fixedRepMap_comp, hcompat, fixedRepMap_comp]
  -- `IsTateCup.functorial` for the finite group `G/U`, at the layer coefficient pairings.
  have hfun := (tateCup_isTateCup (k := k) (G := G ⧸ (U : Subgroup G))).functorial
    (fixedRepMap A A' fA (U : Subgroup G)) (fixedRepMap B B' fB (U : Subgroup G))
    (fixedRepMap C C' fC (U : Subgroup G))
    (tensorCoeff A B (U : Subgroup G) ≫ fixedRepMap (A ⊗ B) C φ (U : Subgroup G))
    (tensorCoeff A' B' (U : Subgroup G) ≫ fixedRepMap (A' ⊗ B') C' φ' (U : Subgroup G))
    hsq i m
  -- Bridge on the positive factor `B`: the `groupCohomology`-level coefficient map,
  -- threaded through `Ĥ = H` (`isoGroupCohomology`) and the degree bridge `↑m.toNat = m`,
  -- equals the Tate-level coefficient map. Inv-naturality of the comparison iso.
  have hbrB := groupCohomology_map_comp_tateCast (fixedRepMap B B' fB (U : Subgroup G)) m hm
  -- Bridge on the target `C`: transports the Tate-level target coefficient map to the
  -- `groupCohomology`-level target map, through the same comparison iso and degree bridge.
  have hbrC := tateCast_comp_groupCohomology_map (fixedRepMap C C' fC (U : Subgroup G))
    (i + m) hq
  -- Leading-tensor interchange: move the coefficient maps across the level-`U` prefix,
  -- combining the positive-factor bridge `hbrB` with the monoidal interchange.
  have hlead :
      MonoidalCategory.tensorHom
          ((tateCohomologyFunctor i).map (fixedRepMap A A' fA (U : Subgroup G)))
          ((groupCohomology.functor k (G ⧸ (U : Subgroup G)) m.toNat).map
            (fixedRepMap B B' fB (U : Subgroup G))) ≫
        MonoidalCategory.tensorHom
          (𝟙 (tateCohomology (Rep.quotientToInvariants A' (U : Subgroup G)) i))
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B' (U : Subgroup G))
              m.toNat).inv ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)]))
      = MonoidalCategory.tensorHom
          (𝟙 (tateCohomology (Rep.quotientToInvariants A (U : Subgroup G)) i))
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B (U : Subgroup G))
              m.toNat).inv ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
        MonoidalCategory.tensorHom
          ((tateCohomologyFunctor i).map (fixedRepMap A A' fA (U : Subgroup G)))
          ((tateCohomologyFunctor m).map (fixedRepMap B B' fB (U : Subgroup G))) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, hbrB]
    rfl
  -- Expand both finite-layer cups and reduce to `hfun` via the two bridges.
  rw [profiniteLayerCup, profiniteLayerCup]
  erw [reassoc_of% hlead]
  erw [Category.assoc]
  rw [reassoc_of% hfun]
  rw [hbrC]
  simp only [Category.assoc]
  rfl

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Finite-layer coefficient naturality of `profiniteLayerCupPos`**
(`prop:profinite-cup-compat` (ii) at a finite layer `G/U`, both-positive range).

The both-positive (`p ≥ 1`, `q ≥ 1`) analog of `profiniteLayerCup_coeff_naturality`.
For compatible coefficient maps `fA, fB, fC` (`(fA ⊗ fB) ≫ φ' = φ ≫ fC`), the
level-`U` both-positive finite-layer cup `profiniteLayerCupPos` is natural in
`A, B, C` along the ordinary group-cohomology layer coefficient maps
`Hᵖ(G/U, fA^U)`, `Hᵍ(G/U, fB^U)`, `H^{p+q}(G/U, fC^U)`.

Derived from `profiniteLayerCup_coeff_naturality` (which already carries the
finite-layer `IsTateCup.functorial` input) by threading the *first* positive
factor through the comparison iso `Ĥᵖ = Hᵖ` (`tateCohomologyIsoGroupCohomology`),
via the same coefficient-bridge used there for the second positive factor. -/
-- blueprint.tex prop:profinite-cup-compat (ii) (finite-layer coefficient naturality, both-positive)
-- Length (~42 lines): `IsTateCup.functorial` on `G/U` between the comparison-iso bridges
-- (`groupCohomology_map_comp_tateCast` on both factors). Necessary; not circular.
theorem profiniteLayerCupPos_coeff_naturality
    (A B C A' B' C' : Rep k G) (φ : A ⊗ B ⟶ C) (φ' : A' ⊗ B' ⟶ C')
    (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C')
    (hcompat : MonoidalCategory.tensorHom fA fB ≫ φ' = φ ≫ fC)
    (p q : ℤ) (hp : 1 ≤ p) (hq : 1 ≤ q) (U : OpenNormalSubgroup G) :
    MonoidalCategory.tensorHom
          ((groupCohomology.functor k (G ⧸ (U : Subgroup G)) p.toNat).map
            (fixedRepMap A A' fA (U : Subgroup G)))
          ((groupCohomology.functor k (G ⧸ (U : Subgroup G)) q.toNat).map
            (fixedRepMap B B' fB (U : Subgroup G))) ≫
        profiniteLayerCupPos A' B' C' φ' p q hp hq U =
      profiniteLayerCupPos A B C φ p q hp hq U ≫
        (groupCohomology.functor k (G ⧸ (U : Subgroup G)) (p + q).toNat).map
          (fixedRepMap C C' fC (U : Subgroup G)) := by
  have : NeZero p.toNat := ⟨by omega⟩
  have hp' : ((p.toNat : ℤ)) = p := Int.toNat_of_nonneg (by omega)
  -- Bridge on the *first* positive factor `A`: the `groupCohomology`-level
  -- coefficient map, threaded through `Ĥ = H` (`isoGroupCohomology`) and the
  -- degree bridge `↑p.toNat = p`, equals the Tate-level coefficient map. This is
  -- the `hbrB` bridge of `profiniteLayerCup_coeff_naturality` applied to `A`.
  have hbrA := groupCohomology_map_comp_tateCast (fixedRepMap A A' fA (U : Subgroup G)) p hp
  -- The negative-first (single positive-factor) coefficient naturality, with the
  -- Tate first factor at degree `p` and the positive second factor at degree `q`.
  have hcoeff := profiniteLayerCup_coeff_naturality A B C A' B' C' φ φ' fA fB fC hcompat p q hq
    (by omega) U
  -- Leading-tensor interchange: move the coefficient maps across the level-`U`
  -- prefix, combining the positive first-factor bridge `hbrA` with the monoidal
  -- interchange (mirror of the `hlead` step of `profiniteLayerCup_coeff_naturality`).
  have hlead :
      MonoidalCategory.tensorHom
          ((groupCohomology.functor k (G ⧸ (U : Subgroup G)) p.toNat).map
            (fixedRepMap A A' fA (U : Subgroup G)))
          ((groupCohomology.functor k (G ⧸ (U : Subgroup G)) q.toNat).map
            (fixedRepMap B B' fB (U : Subgroup G))) ≫
        MonoidalCategory.tensorHom
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A' (U : Subgroup G))
              p.toNat).inv ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ p)]))
          (𝟙 (groupCohomology (Rep.quotientToInvariants B' (U : Subgroup G)) q.toNat))
      = MonoidalCategory.tensorHom
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants A (U : Subgroup G))
              p.toNat).inv ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ p)]))
          (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) q.toNat)) ≫
        MonoidalCategory.tensorHom
          ((tateCohomologyFunctor p).map (fixedRepMap A A' fA (U : Subgroup G)))
          ((groupCohomology.functor k (G ⧸ (U : Subgroup G)) q.toNat).map
            (fixedRepMap B B' fB (U : Subgroup G))) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
    erw [Category.comp_id]
    rw [hbrA]
    rfl
  -- Expand `profiniteLayerCupPos` on both sides and reduce to `hcoeff` via `hlead`.
  simp only [profiniteLayerCupPos]
  erw [reassoc_of% hlead, Category.assoc]
  erw [hcoeff, ← Category.assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Layer transport of a pairing-compatibility square.** Given a square
`tensorHom (𝟙 A) fX ≫ φ = ψ ≫ fC` of `G`-module pairings, the induced
finite-layer coefficient pairings `tensorCoeff ≫ fixedRepMap φ` satisfy the
corresponding square on `G/U`. This transports the `delta_right` compatibility
hypotheses `_hφ'`, `_hφ''` down to each trivializing layer. -/
theorem tensorCoeff_pairing_compat {A X Y C₁ C₂ : Rep k G}
    (φ : A ⊗ Y ⟶ C₂) (ψ : A ⊗ X ⟶ C₁) (fX : X ⟶ Y) (fC : C₁ ⟶ C₂)
    (h : MonoidalCategory.tensorHom (𝟙 A) fX ≫ φ = ψ ≫ fC)
    (U : Subgroup G) [U.Normal] :
    MonoidalCategory.tensorHom (𝟙 (Rep.quotientToInvariants A U)) (fixedRepMap X Y fX U) ≫
        (tensorCoeff A Y U ≫ fixedRepMap (A ⊗ Y) C₂ φ U) =
      (tensorCoeff A X U ≫ fixedRepMap (A ⊗ X) C₁ ψ U) ≫ fixedRepMap C₁ C₂ fC U := by
  have hid : (𝟙 (Rep.quotientToInvariants A U)) = fixedRepMap A A (𝟙 A) U :=
      (fixedRepMap_id A U).symm
  rw [hid, ← Category.assoc, tensorCoeff_naturality A X A Y (𝟙 A) fX, Category.assoc,
    ← fixedRepMap_comp, h, fixedRepMap_comp, ← Category.assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Layer transport of the three two-sided pairing squares.** The three
compatibility squares of a two-sided pairing `φ : S.X₂ ⊗ T.X₂ ⟶ C` (annihilation of
`S.f ⊗ T.f`, and the left/right squares through `φ_left`, `φ_right`) induce the
corresponding squares of the finite-layer coefficient pairings
`tensorCoeff ≫ fixedRepMap φ` on the `U`-invariants: the hypotheses of the finite
two-sided δ-Leibniz `CFT.Cup.tateCup_delta_both` on a layer. -/
theorem layer_pairing_squares {S T : ShortComplex (Rep k G)} {C : Rep k G}
    {φ : S.X₂ ⊗ T.X₂ ⟶ C} {φ_right : S.X₁ ⊗ T.X₃ ⟶ C} {φ_left : S.X₃ ⊗ T.X₁ ⟶ C}
    (hann : MonoidalCategory.tensorHom S.f T.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (U : Subgroup G) [U.Normal] :
    MonoidalCategory.tensorHom (fixedRepMap S.X₁ S.X₂ S.f U) (fixedRepMap T.X₁ T.X₂ T.f U) ≫
        (tensorCoeff S.X₂ T.X₂ U ≫ fixedRepMap (S.X₂ ⊗ T.X₂) C φ U) = 0 ∧
    MonoidalCategory.tensorHom (𝟙 (Rep.quotientToInvariants S.X₂ U))
          (fixedRepMap T.X₁ T.X₂ T.f U) ≫
        (tensorCoeff S.X₂ T.X₂ U ≫ fixedRepMap (S.X₂ ⊗ T.X₂) C φ U)
      = MonoidalCategory.tensorHom (fixedRepMap S.X₂ S.X₃ S.g U)
          (𝟙 (Rep.quotientToInvariants T.X₁ U)) ≫
        (tensorCoeff S.X₃ T.X₁ U ≫ fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left U) ∧
    MonoidalCategory.tensorHom (fixedRepMap S.X₁ S.X₂ S.f U)
          (𝟙 (Rep.quotientToInvariants T.X₂ U)) ≫
        (tensorCoeff S.X₂ T.X₂ U ≫ fixedRepMap (S.X₂ ⊗ T.X₂) C φ U)
      = MonoidalCategory.tensorHom (𝟙 (Rep.quotientToInvariants S.X₁ U))
          (fixedRepMap T.X₂ T.X₃ T.g U) ≫
        (tensorCoeff S.X₁ T.X₃ U ≫ fixedRepMap (S.X₁ ⊗ T.X₃) C φ_right U) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Category.assoc, tensorCoeff_naturality, Category.assoc, ← fixedRepMap_comp,
      hann, fixedRepMap_zero, Limits.comp_zero]
  · rw [← fixedRepMap_id S.X₂ U, ← Category.assoc, tensorCoeff_naturality, Category.assoc,
      ← fixedRepMap_comp, hleft, ← fixedRepMap_id T.X₁ U, fixedRepMap_comp, ← Category.assoc,
      ← tensorCoeff_naturality, Category.assoc]
  · rw [← fixedRepMap_id T.X₂ U, ← Category.assoc, tensorCoeff_naturality, Category.assoc,
      ← fixedRepMap_comp, hright, ← fixedRepMap_id S.X₁ U, fixedRepMap_comp, ← Category.assoc,
      ← tensorCoeff_naturality, Category.assoc]

end CompatAux

section Compat

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A B : Rep k G)

/-- **`prop:profinite-cup-compat` (i)** — compatibility with inflation from finite
layers (`q = i + m ≥ 1`).

By construction `x̄ ∪ ȳ = inf(x̄_U ∪ ȳ_U)` for all sufficiently small open normal
`U`; equivalently the finite-layer cup products assemble, under deflation in the
first variable and inflation in the second and third, into the profinite cup.
In particular the profinite cup product is *the* map induced on (co)limits by the
finite-layer cup products, in the sense of `profinite-cohom:functor-limit`.

We render this "in particular …" as the uniqueness of the finite-layer descent:
any two pairings satisfying the finite-layer characterization
`IsProfiniteCupPairing` coincide. Combined with the existence statement
`exists_profiniteCupPairing`, this pins the profinite cup down as the unique map
induced on the (co)limits by the finite-layer cups. -/
-- blueprint.tex prop:profinite-cup-compat (i) (inflation compatibility; q = i+m ≥ 1)
theorem profiniteCup_compat_inflation (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    (pairing pairing' : tateProfinite A i ⊗ tateProfinite B m ⟶ tateProfinite C (i + m))
    (hpairing : IsProfiniteCupPairing A B C φ i m hi hm hq pairing)
    (hpairing' : IsProfiniteCupPairing A B C φ i m hi hm hq pairing') :
    pairing = pairing' := by
  -- The finite-layer coprojections `𝟙 ⊗ tateProfiniteι B m U` are jointly epic
  -- (`tensor_tateProfiniteι_hom_ext`, `tensorLeft` preserves the inflation
  -- colimit), and both pairings satisfy the *same* finite-layer characterization,
  -- so they agree after precomposition with every such coprojection.
  refine tensor_tateProfiniteι_hom_ext (A := B) m (by omega) pairing pairing' ?_
  intro U
  rw [hpairing U, hpairing' U]

set_option backward.isDefEq.respectTransparency.types false in
/-- **`prop:profinite-cup-compat` (ii)** — functoriality/naturality in `A, B, C`
(`q = i + m ≥ 1`).

For `G`-module maps `fA : A ⟶ A'`, `fB : B ⟶ B'`, `fC : C ⟶ C'` compatible with
the pairings (`(fA ⊗ fB) ≫ φ' = φ ≫ fC`), the profinite pairings for
`(A, B, C, φ)` and `(A', B', C', φ')` fit into the naturality square along the
induced maps `tateProfiniteMap`. This is inherited levelwise from `cup:tate` (i)
and the naturality of inflation. -/
-- blueprint.tex prop:profinite-cup-compat (ii) (naturality in A,B,C; q = i+m ≥ 1)
theorem profiniteCup_compat_naturality (C A' B' C' : Rep k G)
    (φ : A ⊗ B ⟶ C) (φ' : A' ⊗ B' ⟶ C')
    (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C')
    (hcompat : MonoidalCategory.tensorHom fA fB ≫ φ' = φ ≫ fC)
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    (pairing : tateProfinite A i ⊗ tateProfinite B m ⟶ tateProfinite C (i + m))
    (pairing' : tateProfinite A' i ⊗ tateProfinite B' m ⟶ tateProfinite C' (i + m))
    (hpairing : IsProfiniteCupPairing A B C φ i m hi hm hq pairing)
    (hpairing' : IsProfiniteCupPairing A' B' C' φ' i m hi hm hq pairing') :
    MonoidalCategory.tensorHom (tateProfiniteMap A A' fA i)
          (tateProfiniteMap B B' fB m) ≫ pairing' =
        pairing ≫ tateProfiniteMap C C' fC (i + m) := by
  -- The positive (`B`) factor's finite-layer coprojections `𝟙 ⊗ tateProfiniteι B m U`
  -- are jointly epic (`tensor_tateProfiniteι_hom_ext`), so it suffices to check the
  -- naturality square after precomposing with each of them.
  refine tensor_tateProfiniteι_hom_ext (A := B) m (by omega) _ _ ?_
  intro U
  have hπA := tateProfiniteMap_comp_π A A' fA i hi U
  have hιB := tateProfiniteMap_comp_ι B B' fB m (by omega) U
  have hιC := tateProfiniteMap_comp_ι C C' fC (i + m) (by omega) U
  have hcoeff := profiniteLayerCup_coeff_naturality A B C A' B' C' φ φ' fA fB fC hcompat i m hm hq U
  -- Right-hand side: apply the level-`U` characterization of `pairing`, then move the
  -- target coefficient map across the coprojection `tateProfiniteι C` via `hιC`.
  rw [reassoc_of% (hpairing U), hιC]
  -- Left-hand side: interchange `(𝟙 ⊗ ιB) ≫ (mapA ⊗ mapB)` to `mapA ⊗ (ιB ≫ mapB)`,
  -- push `mapB` past `ιB` with `hιB`, then split off the coprojection `𝟙 ⊗ ιB'`.
  rw [← Category.assoc (MonoidalCategory.tensorHom (𝟙 (tateProfinite A i))
        (tateProfiniteι B m (by omega) U)),
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hιB]
  erw [tensorHom_comp_id_snd]
  rw [Category.assoc]
  erw [hpairing' U]
  -- Combine `(mapA ⊗ layerB) ≫ (πA' ⊗ 𝟙)` into `(mapA ≫ πA') ⊗ layerB`, push `mapA`
  -- past `πA'` with `hπA`, re-split off `πA ⊗ 𝟙`, then finish with the finite-layer
  -- coefficient naturality `hcoeff`.
  erw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [hπA, comp_tensorHom_id_fst]
  rw [Category.assoc]
  erw [reassoc_of% hcoeff]
  erw [Category.assoc]

omit [TotallyDisconnectedSpace G] in
/-- **`prop:profinite-cup-compat` (ii), both-positive range** — functoriality /
naturality in `A, B, C` for the ordinary both-positive profinite cup (`1 ≤ p`,
`1 ≤ q`).

The both-positive analog of `profiniteCup_compat_naturality` (which is stated for a
Tate first factor `p ≤ 0`).  For `G`-module maps `fA : A ⟶ A'`, `fB : B ⟶ B'`,
`fC : C ⟶ C'` compatible with the pairings (`(fA ⊗ fB) ≫ φ' = φ ≫ fC`), two
both-positive pairings characterized by the double-colimit finite-layer descent
(clause 3 of `IsProfiniteEvalCupPairing`, i.e. the both-positive descent through
**both** inflation colimits, `profiniteLayerCupPos`) fit into the naturality square
along the induced maps `tateProfiniteMap`.  Inherited levelwise from `cup:tate` (i)
and the naturality of inflation, exactly like the negative-first version, but now
the joint epi is over **both** positive factors
(`tensor_tateProfiniteι_diag_hom_ext`). -/
-- blueprint.tex prop:profinite-cup-compat (ii) (naturality in A,B,C; both-positive 1 ≤ p, 1 ≤ q)
theorem profiniteCup_compat_naturalityPos (C A' B' C' : Rep k G)
    (φ : A ⊗ B ⟶ C) (φ' : A' ⊗ B' ⟶ C')
    (fA : A ⟶ A') (fB : B ⟶ B') (fC : C ⟶ C')
    (hcompat : MonoidalCategory.tensorHom fA fB ≫ φ' = φ ≫ fC)
    (p q : ℤ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (pairing : tateProfinite A p ⊗ tateProfinite B q ⟶ tateProfinite C (p + q))
    (pairing' : tateProfinite A' p ⊗ tateProfinite B' q ⟶ tateProfinite C' (p + q))
    (hpairing : ∀ U : OpenNormalSubgroup G,
        MonoidalCategory.tensorHom (tateProfiniteι A p (by omega) U)
              (tateProfiniteι B q (by omega) U) ≫ pairing =
          profiniteLayerCupPos A B C φ p q hp hq U ≫ tateProfiniteι C (p + q) (by omega) U)
    (hpairing' : ∀ U : OpenNormalSubgroup G,
        MonoidalCategory.tensorHom (tateProfiniteι A' p (by omega) U)
              (tateProfiniteι B' q (by omega) U) ≫ pairing' =
          profiniteLayerCupPos A' B' C' φ' p q hp hq U ≫ tateProfiniteι C' (p + q) (by omega) U) :
    MonoidalCategory.tensorHom (tateProfiniteMap A A' fA p)
          (tateProfiniteMap B B' fB q) ≫ pairing' =
        pairing ≫ tateProfiniteMap C C' fC (p + q) := by
  -- Both positive factors' finite-layer diagonal coprojections
  -- `tateProfiniteι A p U ⊗ tateProfiniteι B q U` are jointly epic
  -- (`tensor_tateProfiniteι_diag_hom_ext`), so it suffices to check the naturality
  -- square after precomposing with each of them.
  refine tensor_tateProfiniteι_diag_hom_ext A B p q (by omega) (by omega) _ _ ?_
  intro U
  have hιA := tateProfiniteMap_comp_ι A A' fA p (by omega) U
  have hιB := tateProfiniteMap_comp_ι B B' fB q (by omega) U
  have hιC := tateProfiniteMap_comp_ι C C' fC (p + q) (by omega) U
  have hcoeff :=
    profiniteLayerCupPos_coeff_naturality A B C A' B' C' φ φ' fA fB fC hcompat p q hp hq U
  -- Right-hand side: apply the level-`U` characterization of `pairing`, then move the
  -- target coefficient map across the coprojection `tateProfiniteι C` via `hιC`.
  rw [reassoc_of% (hpairing U), hιC]
  -- Left-hand side: combine the diagonal coprojection prefix with the coefficient
  -- maps on both factors, push each `mapX` past `ιX` with `hιA`/`hιB`, split off the
  -- primed diagonal coprojection via `hpairing'`, then finish with the finite-layer
  -- coefficient naturality `hcoeff`. (`erw` bridges the defeq object forms
  -- `functor.obj`/`groupCohomology` produced by the coefficient maps.)
  rw [← Category.assoc (MonoidalCategory.tensorHom (tateProfiniteι A p (by omega) U)
        (tateProfiniteι B q (by omega) U)),
    MonoidalCategory.tensorHom_comp_tensorHom, hιA, hιB]
  erw [← MonoidalCategory.tensorHom_comp_tensorHom]
  rw [Category.assoc]
  erw [hpairing' U]
  erw [← Category.assoc, hcoeff, Category.assoc]

/-- **Restricted pairing** for `prop:profinite-cup-compat` (iii): the pairing
`φ` restricted along an open subgroup `H ≤ G`, i.e. the pairing
`(res A) ⊗ (res B) ⟶ res C` of `H`-modules underlying `φ` (restriction is
monoidal, so it carries the same underlying `k`-linear map). -/
-- blueprint.tex prop:profinite-cup-compat (iii) (restriction of the pairing to H)
-- `@[implicit_reducible]`: a transparent wrapper — `Rep.ofHom` of the known underlying
-- linear map of `φ`.
@[implicit_reducible]
noncomputable def resCupPairing (H : Subgroup G) (C : Rep k G) (φ : A ⊗ B ⟶ C) :
    Rep.res H.subtype A ⊗ Rep.res H.subtype B ⟶ Rep.res H.subtype C :=
  Rep.ofHom ⟨φ.hom.toLinearMap, fun h => φ.hom.2 (H.subtype h)⟩

variable [TopologicalSpace k] [DiscreteTopology k]

-- **`prop:profinite-cup-compat` (iii), restriction part** — `profiniteCup_compat_res`
-- (for an OPEN subgroup `H ≤ G`, restriction is a cup homomorphism) is proved in
-- `CFT/ProfiniteCup/ResCupCompat.lean`. Its assembly consumes the finite-layer
-- res–cup compatibility `profiniteLayerCup_layerRes_compat` (profinite-cup-8-2-3),
-- which lives in `ResCupCompat.lean` and itself depends on the
-- `resCupPairing`/`IsProfiniteCupPairing` defined here; placing the theorem
-- downstream (rather than in this file) avoids the import cycle
-- `Compat → ResCupCompat → Compat`.
-- blueprint.tex prop:profinite-cup-compat (iii) (res is a cup homomorphism; q = i+m ≥ 1)

omit [TopologicalSpace k] [DiscreteTopology k] in
-- `respectTransparency false`: the H-side layer cup `hcup` identifies
-- `profiniteLayerCup (res A) (res B) (res C) (resCupPairing …) V` with `resLayerCup … H U`
-- definitionally, through the tactic-bodied `resLayerPairing` (api-lemma verdict) and
-- `V = restrictionONS H U` vs `U.subgroupOf H`; the ours-blocked check confirms the seam.
set_option backward.isDefEq.respectTransparency false in
/-- **`prop:profinite-cup-compat` (iii), projection formula** — for an OPEN
subgroup `H ≤ G`, `cor(ξ̄ ∪ res ȳ) = cor ξ̄ ∪ ȳ` for `ξ̄ ∈ Ĥⁱ(H, A)`,
`ȳ ∈ Hᵐ(G, B)` (`q = i + m ≥ 1`).

Categorically: restrict `y` to `H` (`tateProfiniteRes` on the second factor),
apply the restricted pairing `pairingH`, then corestrict to `G`
(`tateProfiniteCor` on the target) — this equals corestricting `ξ` to `G`
(`tateProfiniteCor` on the first factor) and applying the `G`-pairing. The
corestriction `tateProfiniteCor` is taken over the cofinal system of open normal
`U ◁ G` with `U ⊆ H`. -/
-- blueprint.tex prop:profinite-cup-compat (iii) (projection formula for cor; q = i+m ≥ 1)
-- Length (~140 lines): the projection formula is checked after precomposing with every
-- level-`U` coprojection (`core`, ~100 lines), then descended. `core` threads the corestriction
-- peels (`tateProfiniteι_comp_tateProfiniteCorPos`, `tateProfiniteCorNonpos_comp_tateProfiniteπ`)
-- through both pairing characterizations and the finite-layer projection formula; each step is one
-- rewrite with its object bookkeeping, so the length is intrinsic to the two-sided peel. The
-- construction cost is `tateProfiniteCor`'s two-branch definition (nonpositive / positive), which
-- forces separate peels on each factor. Not circular.
theorem profiniteCup_compat_cor (C : Rep k G) (φ : A ⊗ B ⟶ C)
    (H : Subgroup G) [CompactSpace H] [Finite (G ⧸ H)] (hH : IsOpen (H : Set G))
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    (pairing : tateProfinite A i ⊗ tateProfinite B m ⟶ tateProfinite C (i + m))
    (pairingH : tateProfinite (Rep.res H.subtype A) i ⊗ tateProfinite (Rep.res H.subtype B) m ⟶
        tateProfinite (Rep.res H.subtype C) (i + m))
    (hpairing : IsProfiniteCupPairing A B C φ i m hi hm hq pairing)
    (hpairingH : IsProfiniteCupPairing (Rep.res H.subtype A) (Rep.res H.subtype B)
        (Rep.res H.subtype C) (resCupPairing A B H C φ) i m hi hm hq pairingH) :
    MonoidalCategory.tensorHom (𝟙 (tateProfinite (Rep.res H.subtype A) i))
            (tateProfiniteRes B H m) ≫ pairingH ≫ tateProfiniteCor C H hH (i + m) =
        MonoidalCategory.tensorHom (tateProfiniteCor A H hH i)
            (𝟙 (tateProfinite B m)) ≫ pairing := by
  -- Interchange helpers: split a `f ⊗ g` through the two one-slot coprojections.
  have split1 : ∀ {X Y Z W : ModuleCat.{u} k} (f : X ⟶ Y) (g : Z ⟶ W),
      MonoidalCategory.tensorHom f g
        = MonoidalCategory.tensorHom f (𝟙 Z) ≫ MonoidalCategory.tensorHom (𝟙 Y) g := by
    intro X Y Z W f g
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  have : IsTopologicalGroup H := inferInstance
  have : TotallyDisconnectedSpace H := inferInstance
  have hm' : ¬ m ≤ 0 := by omega
  have hq' : ¬ (i + m) ≤ 0 := by omega
  -- **Per-layer core** (valid for open normal `U ⊆ H`): the projection-formula
  -- square holds after precomposing with the level-`U` coprojection on `B`.
  have core : ∀ (U : OpenNormalSubgroup G), (U : Subgroup G) ≤ H →
      MonoidalCategory.tensorHom (𝟙 (tateProfinite (Rep.res H.subtype A) i))
            (tateProfiniteι B m hm' U) ≫
          (MonoidalCategory.tensorHom (𝟙 (tateProfinite (Rep.res H.subtype A) i))
              (tateProfiniteRes B H m) ≫ pairingH ≫ tateProfiniteCor C H hH (i + m))
        = MonoidalCategory.tensorHom (𝟙 (tateProfinite (Rep.res H.subtype A) i))
            (tateProfiniteι B m hm' U) ≫
          (MonoidalCategory.tensorHom (tateProfiniteCor A H hH i)
              (𝟙 (tateProfinite B m)) ≫ pairing) := by
    intro U hUH
    have : (U : Subgroup G).Normal := U.isNormal'
    set V : OpenNormalSubgroup H := restrictionONS H U with hVdef
    -- Pin the `H ⧸ U.subgroupOf H` finite-quotient instance to the SAME one the
    -- goal carries (via `tateProfiniteπ (res A) i hi V`'s codomain), namely
    -- `instFintypeQuotientOpenNormal V`.  `(V : Subgroup H) = U.subgroupOf H` by
    -- `rfl` (`restrictionONS_toSubgroup`), so this ascription is defeq; declaring
    -- it as a local instance makes `profiniteLayerCup_cor_proj` (hence `hsq`) pick
    -- the identical `Fintype`, so the final square matches the goal syntactically.
    -- Finite refactor (FACT-1): the former `hVfin`/`hCLfin` `letI` pins forced
    -- non-canonical `Fintype` constructions to make `hsq`'s `layerCor` match the goal.
    -- With the uniform `Fintype.ofFinite` local instance both the goal and
    -- `profiniteLayerCup_cor_proj` synthesise the SAME ambient quotient `Fintype`, so
    -- the pins are removed and the square matches directly.
    have hpH := hpairingH V
    have hpG := hpairing U
    -- H-side per-layer cup coincides with `resLayerCup` (same coefficient data,
    -- `restrictionONS H U = U ∩ H` as a subgroup of `H`).
    have hcup : profiniteLayerCup (Rep.res H.subtype A) (Rep.res H.subtype B)
          (Rep.res H.subtype C) (resCupPairing A B H C φ) i m hm hq V
        = resLayerCup A B C φ H (U : Subgroup G) i m hm hq := rfl
    -- === LHS ===
    rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
      tateProfiniteι_comp_tateProfiniteRes B H m hm' U,
      tensorHom_comp_id_snd (𝟙 (tateProfinite (Rep.res H.subtype A) i))
        (layerRes B H (U : Subgroup G) m.toNat)
        (tateProfiniteι (Rep.res H.subtype B) m hm' V),
      Category.assoc]
    rw [reassoc_of% hpH]
    rw [tateProfiniteCor_of_pos C H hH (i + m) hq']
    rw [tateProfiniteι_comp_tateProfiniteCorPos C H (i + m) hq' hH U hUH]
    -- Normalise the H-side per-layer cup to `resLayerCup` (same `U ∩ H` indexing
    -- as `layerCor`), removing the `V`-vs-`U.subgroupOf H` defeq junction.
    rw [hcup]
    -- LHS is now
    --   (𝟙 ⊗ layerRes) ≫ (π(res A) V ⊗ 𝟙) ≫ resLayerCup ≫ layerCor C ≫ ι C U
    -- Move `(π(res A) V ⊗ 𝟙)` in front of `(𝟙 ⊗ layerRes)` (`erw`: `π`'s codomain
    -- `V` vs the square's `U ∩ H` indexing is only a defeq).
    erw [← Category.assoc (MonoidalCategory.tensorHom (𝟙 (tateProfinite (Rep.res H.subtype A) i))
          (layerRes B H (U : Subgroup G) m.toNat)),
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      split1 (tateProfiniteπ (Rep.res H.subtype A) i hi V)
        (layerRes B H (U : Subgroup G) m.toNat), Category.assoc]
    -- Projection-formula square, restated in the `V`/functor-object forms produced
    -- by the `H`-side pairing characterization (defeq to the `U ∩ H` statement).
    -- Finite refactor (FACT-1): the former explicit type ascription pinned the
    -- `layerCor` finiteness instance to the local `hCLfin` `letI`; with uniform
    -- `Fintype.ofFinite` the lemma's own instances already match the goal up to defeq,
    -- so we take `hsq` at the lemma's type and let `reassoc_of%`/`exact` bridge defeq.
    have hsq := profiniteLayerCup_cor_proj A B C φ H U hUH i m hm hq
    -- Finite refactor (p15-finite-refactor-6-2-1): `layerCor` now takes a `[Finite …]`
    -- (Prop) finiteness hypothesis on the layer coset space, obtaining its enumeration
    -- via `Fintype.ofFinite`. Both `hsq`'s `layerCor` leg and the goal's now carry
    -- proof-irrelevance-defeq `Finite` instances (no rival subsingleton `Fintype`s), so
    -- the former `rw [show corLayerFintype … = inferInstance from Subsingleton.elim]`
    -- alignment is unnecessary and removed; `exact` below bridges the residual defeq.
    -- === RHS ===
    rw [← Category.assoc (MonoidalCategory.tensorHom (𝟙 (tateProfinite (Rep.res H.subtype A) i))
          (tateProfiniteι B m hm' U)),
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      split1 (tateProfiniteCor A H hH i) (tateProfiniteι B m hm' U), Category.assoc]
    rw [hpG]
    rw [← Category.assoc (MonoidalCategory.tensorHom (tateProfiniteCor A H hH i)
          (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat))),
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
      tateProfiniteCor_of_nonpos A H hH i hi]
    rw [tateProfiniteCorNonpos_comp_tateProfiniteπ A H hH i hi U hUH]
    rw [comp_tensorHom_id_fst (tateProfiniteπ (Rep.res H.subtype A) i hi V)
        (tateLayerCor A H (U : Subgroup G) hUH i)
        (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat)), Category.assoc]
    -- Both sides now share the layer-projection prefix `(π ⊗ 𝟙)`; peel it and
    -- close by the projection-formula square postcomposed with `ι C U`.  `exact`
    -- crosses the residual `V`-vs-`U ∩ H` / functor-object defeq junction that
    -- `rw`/`erw` cannot.
    congr 1
    -- Remaining: apply the projection-formula square `hsq` (in scope) postcomposed
    -- with `ι C U`, i.e. `(reassoc_of% hsq) (tateProfiniteι C (i + m) hq' U)` up to
    -- `Category.assoc`.  With `hVfin` above pinning the `Fintype (H ⧸ U.subgroupOf H)`
    -- instance to the goal's `instFintypeQuotientOpenNormal V`, the `V`-vs-`subgroupOf`
    -- objects now coincide and `hsq` applies directly.
    -- Finite refactor (FACT-1 / S14): with the pins removed the goal's `layerCor`
    -- leg bakes `corLayerFintype` while `hsq` bakes the synthesized
    -- `instFintypeQuotientSubgroup_cFT_19`; these are rival subsingleton `Fintype`
    -- instances on the same finite quotient (not the single `ofFinite` term FACT-1
    -- assumes), so `exact` cannot bridge them. Align via `convert` + `Subsingleton.elim`
    -- (the established pattern in this file), letting defeq close the `V`-vs-`subgroupOf`
    -- object junction and proof-irrelevance the `hq'` leg.
    exact (reassoc_of% hsq) (tateProfiniteι C (i + m) hq' U)
  -- **Cofinal reduction.** The level-`U` coprojections on `B` are jointly epic;
  -- for a general `U`, refine to an open normal `W = W₀ ⊓ U ⊆ H` (with `W₀ ⊆ H`
  -- open normal, `H` open) and factor `ι U` through `ι W` via `colimit.w`.
  refine tensor_tateProfiniteι_hom_ext (A := B) m hm' _ _ ?_
  intro U
  obtain ⟨W₀, hW₀H⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hH H.one_mem
  have hW₀le : (W₀ : Subgroup G) ≤ H := fun x hx => hW₀H hx
  set W : OpenNormalSubgroup G := W₀ ⊓ U with hWdef
  have hWU : W ≤ U := inf_le_right
  have hWW₀ : W ≤ W₀ := inf_le_left
  have hWH : (W : Subgroup G) ≤ H :=
    le_trans (by exact_mod_cast hWW₀) hW₀le
  have hWUsub : (W : Subgroup G) ≤ (U : Subgroup G) := by exact_mod_cast hWU
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (W : Subgroup G).Normal := W.isNormal'
  -- Factor the level-`U` coprojection through the level-`W` one via the
  -- `groupCohomology`-typed inflation transition `inflationMap` (definitionally the
  -- `finiteLayerSystem` transition, but with a matching domain type).
  have hfact : tateProfiniteι B m hm' U
      = inflationMap (A := B) hWUsub m.toNat ≫ tateProfiniteι B m hm' W := by
    rw [show inflationMap (A := B) hWUsub m.toNat
          = (finiteLayerSystem B m.toNat).map (homOfLE hWU).op from rfl,
      tateProfiniteι, tateProfiniteι]
    exact (colimit.w_assoc (finiteLayerSystem B m.toNat) (homOfLE hWU).op _).symm
  rw [hfact,
    tensorHom_comp_id_snd (𝟙 (tateProfinite (Rep.res H.subtype A) i))
      (inflationMap (A := B) hWUsub m.toNat) (tateProfiniteι B m hm' W)]
  simp only [Category.assoc]
  rw [core W hWH]

end Compat

section CompatDelta

/-!
## `prop:profinite-cup-compat` clause (iv) — compatibility with connecting maps (`q ≥ 2`)

The two SES orientations of clause (iv) are stated separately, over `k = ℤ` and
`G : Type` (universe `0`): the positive-degree connecting maps involved
(`tateProfiniteδPos`, `TateLES.lean`) are developed integrally, so clause (iv) is
naturally an integral (`ℤ`-module) statement — the underlying abelian-group
content of the blueprint's "discrete `G`-modules".

We parametrise by the Tate degree `i ≤ 0` of the first factor and the positive
degree `m ≥ 1` of the moved second factor; the blueprint's output degree is
`q = i + m + 1`, and the `q ≥ 2` bookkeeping
(`rem:profinite-cup-delta-boundary`, excluding `q = 1`) is exactly the hypothesis
`1 ≤ i + m` that keeps every connecting map in the positive/non-positive range
where it is defined.

* clause (iv), second variable — `profiniteCup_compat_delta_snd`: for
  `0 → B' → B → B'' → 0` inducing `0 → C' → C → C'' → 0`,
  `(-1)^i δ(x ∪ y'') = x ∪ δ y''`.
* clause (iv), first variable, f.g. branch — `profiniteCup_compat_delta_fst_fg`:
  for `0 → A' → A → A'' → 0` inducing `0 → C' → C → C'' → 0` with the
  finitely-generated Tate sequence (`profinite-cohom:tate-les`,
  `tateProfiniteδNeg`), `δ(x'' ∪ y) = δ x'' ∪ y`.
* clause (iv), first variable, level-compact branch —
  `profiniteCup_compat_delta_fst_lc`: the same identity but with the
  first-variable connecting map furnished by the level-compact universal-norm
  sequence `cf:tate-les-lc` (`tateδLES`, under `UNSurjHyp`).

Proofs are deferred to `profinite-cup-8`.
-/

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Colimit-peel of the positive-degree profinite connecting map.** For an open
normal `U ≤ U₀` (with `U₀` a trivializing subgroup of the SES `S`), the level-`U`
inflation coprojection `tateProfiniteι S.X₃ m U` composed with the profinite
connecting map `tateProfiniteδPos S … m` equals the level-`U` finite-group
ordinary connecting map (the `⟨U, hU⟩`-component of `finiteLayerConnectingNatTrans`)
followed by the level-`U` coprojection into the target `tateProfiniteι S.X₁ (m+1) U`.

Since `tateProfiniteδPos = colimMap (finiteLayerConnectingNatTrans …)` conjugated
by the finality iso `Functor.Final.colimitIso (trivializingIncl U₀).op`, this is a
direct consequence of `colimit.ι_pre` (peeling the finality iso, using
`(trivializingIncl U₀).op.obj (op ⟨U, hU⟩) = op U`) and `ι_colimMap` (peeling the
colimit map). This is the profinite bookkeeping step (L1) of the second-variable
δ-compatibility proof of `prop:profinite-cup-compat` (iv). -/
-- blueprint.tex profinite-cohom:tate-les (i ≥ 1) (colimit peel of `tateProfiniteδPos`)
-- Length (~60 lines): the colimit-map peel through `colimit.ι_map` and the `tateProfinite_of_pos`
-- casts; one step per cast. Necessary; not circular.
lemma tateProfiniteι_comp_δPos
    (SB : ShortComplex (Rep ℤ G)) (hSB : SB.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy SB.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy SB.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy SB.X₃ (U₀ : Subgroup G))
    (m : ℤ) (hm : 1 ≤ m) (U : OpenNormalSubgroup G) (hU : U ≤ U₀) :
    tateProfiniteι SB.X₃ m (by omega) U ≫ tateProfiniteδPos SB hSB U₀ h₁ h₂ h₃ m hm =
      (finiteLayerConnectingNatTrans SB hSB U₀ h₁ h₂ h₃ m hm).app (Opposite.op ⟨U, hU⟩) ≫
        tateProfiniteι SB.X₁ (m + 1) (by omega) U := by
  -- Peel the finality isos with `colimit.ι_pre`.
  have hpre₃ : (Functor.Final.colimitIso (trivializingIncl U₀).op
        (finiteLayerSystem SB.X₃ m.toNat)).hom =
      colimit.pre (finiteLayerSystem SB.X₃ m.toNat) (trivializingIncl U₀).op := rfl
  have hpre₁ : (Functor.Final.colimitIso (trivializingIncl U₀).op
        (finiteLayerSystem SB.X₁ (m + 1).toNat)).hom =
      colimit.pre (finiteLayerSystem SB.X₁ (m + 1).toNat) (trivializingIncl U₀).op := rfl
  -- `colimit.ι F (op U) ≫ (finality iso).inv = colimit.ι (restricted) (op ⟨U, hU⟩)`.
  have hι₃ : colimit.ι (finiteLayerSystem SB.X₃ m.toNat) (Opposite.op U) ≫
        (Functor.Final.colimitIso (trivializingIncl U₀).op
          (finiteLayerSystem SB.X₃ m.toNat)).inv =
      colimit.ι ((trivializingIncl U₀).op ⋙ finiteLayerSystem SB.X₃ m.toNat)
        (Opposite.op ⟨U, hU⟩) := by
    rw [Iso.comp_inv_eq, hpre₃]
    exact (colimit.ι_pre (finiteLayerSystem SB.X₃ m.toNat) (trivializingIncl U₀).op
      (Opposite.op ⟨U, hU⟩)).symm
  -- (helpers below use the unfolded `(trivializingIncl U₀).op ⋙ finiteLayerSystem`
  -- form of `restrictedFiniteLayerSystem` so `colimMap`/`colimit.ι` match `δPos`.)
  have hι₁ : colimit.ι ((trivializingIncl U₀).op ⋙ finiteLayerSystem SB.X₁ (m + 1).toNat)
        (Opposite.op ⟨U, hU⟩) ≫
        (Functor.Final.colimitIso (trivializingIncl U₀).op
          (finiteLayerSystem SB.X₁ (m + 1).toNat)).hom =
      colimit.ι (finiteLayerSystem SB.X₁ (m + 1).toNat) (Opposite.op U) := by
    rw [hpre₁]
    exact colimit.ι_pre (finiteLayerSystem SB.X₁ (m + 1).toNat) (trivializingIncl U₀).op
      (Opposite.op ⟨U, hU⟩)
  -- Bridge helpers stated in terms of `tateProfiniteι` (whose domain is the
  -- "nice" `groupCohomology (Rep.quotientToInvariants …)` form used across the equation), so the
  -- subsequent `rw`s match syntactically — avoiding the `colimit.ι`-source motive
  -- mismatch. The bridging equalities are discharged by `exact` (defeq-tolerant).
  have hstart : tateProfiniteι SB.X₃ m (by omega) U ≫
      eqToHom (tateProfinite_of_pos SB.X₃ m (by omega)) ≫
      (Functor.Final.colimitIso (trivializingIncl U₀).op
        (finiteLayerSystem SB.X₃ m.toNat)).inv =
      colimit.ι ((trivializingIncl U₀).op ⋙ finiteLayerSystem SB.X₃ m.toNat)
        (Opposite.op ⟨U, hU⟩) := by
    rw [tateProfiniteι]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact hι₃
  have hend : colimit.ι ((trivializingIncl U₀).op ⋙ finiteLayerSystem SB.X₁ (m + 1).toNat)
        (Opposite.op ⟨U, hU⟩) ≫
      (Functor.Final.colimitIso (trivializingIncl U₀).op
        (finiteLayerSystem SB.X₁ (m + 1).toNat)).hom ≫
      eqToHom (tateProfinite_of_pos SB.X₁ (m + 1) (by omega)).symm =
      tateProfiniteι SB.X₁ (m + 1) (by omega) U := by
    rw [tateProfiniteι, ← Category.assoc]
    exact congrArg (· ≫ _) hι₁
  have hmid : colimit.ι ((trivializingIncl U₀).op ⋙ finiteLayerSystem SB.X₃ m.toNat)
        (Opposite.op ⟨U, hU⟩) ≫
      colimMap (finiteLayerConnectingNatTrans SB hSB U₀ h₁ h₂ h₃ m hm) =
      (finiteLayerConnectingNatTrans SB hSB U₀ h₁ h₂ h₃ m hm).app (Opposite.op ⟨U, hU⟩) ≫
        colimit.ι ((trivializingIncl U₀).op ⋙ finiteLayerSystem SB.X₁ (m + 1).toNat)
          (Opposite.op ⟨U, hU⟩) :=
    ι_colimMap _ _
  rw [tateProfiniteδPos]
  simp only [reassoc_of% hstart]
  refine ((reassoc_of% hmid) _).trans ?_
  rw [hend]

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Seam L1 peel of the integral seam connecting map** `tateProfiniteδSeam`
(`Ĥ⁰ → H¹`, `TateLES.lean`). Although `tateProfiniteδSeam S hS U₀ …` is *defined*
pinned to the trivializing layer `U₀` (its source projection is `tateProfiniteπ …
0 U₀` and its target coprojection is `colimit.ι … (op U₀)`), it can be recomputed
at any finer trivializing layer `W ≤ U₀`: reading the source off at `W`
(`tateProfiniteπ … 0 W`), applying the finite-group seam boundary
`tateδ (layerShortExact … W hW) 0` of the `W`-layer sequence, and coprojecting
from the `W`-layer `H¹` gives the same map.

This is the seam analogue of the positive peel `tateProfiniteι_comp_δPos` (above)
and the negative peel `tateProfiniteδNeg_comp_π` (`TateConnecting.lean`). It is the
micro-bridge consumed by both two-sided seam regime combinators
`profiniteCup_delta_both_seam_pos` (`m = 0`) and `profiniteCup_delta_both_pos_seam`
(`m = 1`), which must read the seam factor and the positive factor off at a common
finer layer `W ≤ US ⊓ UT`.

The layer-refinement holds *integrally* (contrary to the `⊗ ℤ_p` caveat flagged in
the `tateProfiniteδSeam` docstring, which concerns a different well-definedness
question): the source deflation `tateProfiniteπ … 0 W ≫ transition = π … 0 U₀`
(`tateProfiniteπ_comp_transition`), the finite-group deflate–boundary–inflate
identity `layerδ_eq_deflation_comp` (`tateδ_W = deflation ≫ tateδ_{U₀} ≫
tateInflationMapH1`, whose degree-`0/1` core is the sorry-free
`tateδ_comp_deflationTateZero_inflation`), the comparison-iso/inflation
compatibility (`tateInflationMapH1` is `inflationMap` conjugated by `Ĥ¹ ≅ H¹`), and
the target coprojection naturality `colimit.w` combine to move every layer down
from `U₀` to `W`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: L1 peel of `tateProfiniteδSeam`)
-- (de-privatized for the positive-lc SEAM `cupAlpha` peel `cupAlpha_layer_peel_seam` in
--  `CompatEvalDeltaDivisiblePosLC.lean`, task `dual-5-2-2-4-3-compat-lc-3-2-1`)
lemma tateProfiniteδSeam_peel
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (W : OpenNormalSubgroup G) (hW : (W : Subgroup G) ≤ (U₀ : Subgroup G)) :
    tateProfiniteδSeam S hS U₀ h₁ h₂ h₃
      = tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) W
        ≫ TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ W hW) 0
        ≫ (CFT.Foundations.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) 1).hom
        ≫ colimit.ι (finiteLayerSystem S.X₁ 1) (Opposite.op W)
        ≫ eqToHom (tateProfinite_of_pos S.X₁ 1 (by norm_num)).symm := by
  have : (U₀ : Subgroup G).Normal := U₀.isNormal'
  have : (W : Subgroup G).Normal := W.isNormal'
  -- Finite deflate–boundary–inflate square at layer `W`:
  --   `tateδ_W = layerDeflationTateZero ≫ (tateδ_{U₀} ≫ tateInflationMapH1)`.
  have hmor := layerδ_eq_deflation_comp S hS U₀ h₁ h₂ h₃ (Opposite.op ⟨W, hW⟩) hW
  -- Source leg: the level-`W` projection followed by the `Ĥ⁰` deflation
  -- transition (`= layerDeflationTateZero`, defeq) is the level-`U₀` projection.
  have hπ : tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) W
        ≫ layerDeflationTateZero S U₀ (Opposite.op ⟨W, hW⟩) hW
      = tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀ :=
    tateProfiniteπ_comp_transition S.X₃ 0 (le_refl (0 : ℤ)) hW
  -- Comparison-iso/inflation compatibility: `tateInflationMapH1` is the ordinary
  -- `H¹`-inflation conjugated by `Ĥ¹ ≅ H¹`, so it slides past the target iso.
  have hkey : tateInflationMapH1 (A := S.X₁) hW
        ≫ (CFT.Foundations.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) 1).hom
      = (CFT.Foundations.tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants S.X₁ (U₀ : Subgroup G)) 1).hom
        ≫ inflationMap (A := S.X₁) hW 1 := by
    rw [tateInflationMapH1, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  -- Target leg: the finite-layer inflation followed by the level-`W` coprojection
  -- is the level-`U₀` coprojection (`colimit.w` for `(homOfLE hW).op`).
  have hcol : inflationMap (A := S.X₁) hW 1
        ≫ colimit.ι (finiteLayerSystem S.X₁ 1) (Opposite.op W)
      = colimit.ι (finiteLayerSystem S.X₁ 1) (Opposite.op U₀) := by
    rw [show inflationMap (A := S.X₁) hW 1
          = (finiteLayerSystem S.X₁ 1).map (homOfLE (show W ≤ U₀ from hW)).op from rfl]
    exact colimit.w (finiteLayerSystem S.X₁ 1) (homOfLE (show W ≤ U₀ from hW)).op
  -- Unfold `δSeam` (at `U₀`), rewrite the `W`-layer `tateδ` via the finite square,
  -- right-associate, and slide every layer down from `U₀` to `W`.
  rw [tateProfiniteδSeam, hmor]
  simp only [Category.assoc]
  rw [reassoc_of% hkey, reassoc_of% hcol, reassoc_of% hπ]

/-- **Index-transport for the ordinary connecting map.** For a short exact
sequence `T` and `hj : a + 1 = b`, the connecting map `groupCohomology.δ hT a b hj`
equals the canonical `groupCohomology.δ hT a (a+1) rfl` followed by the degree
`eqToHom` identifying `groupCohomology T.X₁ (a+1)` with `groupCohomology T.X₁ b`.
Discharged by `subst`. -/
lemma groupCohomologyδ_index_transport {H : Type} [Group H]
    {T : ShortComplex (Rep ℤ H)}
    (hT : T.ShortExact) (a b : ℕ) (hj : a + 1 = b) :
    groupCohomology.δ hT a b hj =
      groupCohomology.δ hT a (a + 1) rfl ≫
        eqToHom (congrArg (groupCohomology T.X₁) hj) := by
  subst hj
  simp

/-- **Degree-cast naturality of the Tate connecting map.** For `hab : a = b` the
Tate connecting map `tateδ` at degrees `a` and `b` differ only by the degree
`eqToHom`s. Discharged by `subst`. -/
lemma tateδ_eqToHom_congr {H : Type} [Group H] [Finite H]
    {T : ShortComplex (Rep ℤ H)}
    (hT : T.ShortExact) {a b : ℤ} (hab : a = b) :
    eqToHom (congrArg (tateCohomology T.X₃) hab) ≫
        TateCohomology.δ hT b =
      TateCohomology.δ hT a ≫
        eqToHom (congrArg (tateCohomology T.X₁)
          (show a + 1 = b + 1 by rw [hab])) := by
  subst hab
  simp

omit [TotallyDisconnectedSpace G] in
/-- **Seam micro-bridge: target-layer descent of `tateProfiniteδSeam` (Ĥ⁰→H¹).**
For an open normal `W ≤ US` (with `US` a trivializing subgroup of the SES `S`),
the integral seam boundary `tateProfiniteδSeam S hS US … : Ĥ⁰(G,A'') ⟶ H¹(G,A')`
— defined *pinned* to the fixed trivializing layer `US` — factors through the
finer layer `W` **on the target (`H¹`) side only**: its target coprojection
`colimit.ι (finiteLayerSystem A' 1) (op US)` is descended to `op W` via the
inflation transition `(finiteLayerSystem A' 1).map (homOfLE hW).op`. The seam
*source* projection `tateProfiniteπ … US` and the finite-group seam boundary
`tateδ (layerShortExact … US le_rfl) 0` **stay at `US`**.

RELATION TO `tateProfiniteδSeam_peel` (single source of truth). The *canonical*
seam-peel helper is `tateProfiniteδSeam_peel` (above), which commits the **full**
integral layer-refinement (option (a)): it recomputes *both* the source
projection and the finite-group boundary `tateδ` at the finer layer `W`, not just
the target coprojection. Option (a) **is proved sorry-free and holds integrally**
(via `layerδ_eq_deflation_comp`, whose degree-`0/1` core
`tateδ_comp_deflationTateZero_inflation` is sorry-free): an earlier caveat feared
that the finite-group inflation/deflation compatibility of `tateδ` across layers
`W ≤ US` was norm-sensitive and might fail integrally, but this was refuted (see
the `tateProfiniteδSeam_peel` docstring and the `profinite-cup-9-1-5` notes); the
`⊗ ℤ_p` remark in the `tateProfiniteδSeam` docstring concerns the *separate*
question of whether `δSeam` equals the actual LES connecting map, not
layer-independence.

This lemma is retained as a strictly weaker **convenience corollary** of `peel`:
it is exactly the specialization that keeps the source projection and finite
boundary at `US` while descending only the target, for a consumer that already
holds the seam source at `US`. New consumers should prefer `tateProfiniteδSeam_peel`
(everything at the common finer layer `W`); use `target_descent` only when the
source-at-`US`/target-at-`W` shape is directly what the goal presents.

Proof: pure colimit bookkeeping — `colimit.ι (op US) =
(finiteLayerSystem A' 1).map (homOfLE hW).op ≫ colimit.ι (op W)` by `colimit.w`
of `(homOfLE hW).op`, applied to the definitional unfolding of
`tateProfiniteδSeam`. -/
-- blueprint.tex profinite-cohom:tate-les (seam `δ : Ĥ⁰ → H¹`, i = 0) (target-layer descent, W ≤ US)
private lemma tateProfiniteδSeam_target_descent
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (US : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (US : Subgroup G)) (h₂ : IsFixedBy S.X₂ (US : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (US : Subgroup G))
    (W : OpenNormalSubgroup G) (hW : W ≤ US) :
    tateProfiniteδSeam S hS US h₁ h₂ h₃
      = tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) US
        ≫ TateCohomology.δ (layerShortExact S hS US h₁ h₂ h₃ US le_rfl) 0
        ≫ (CFT.Foundations.tateCohomologyIsoGroupCohomology
              (Rep.quotientToInvariants S.X₁ (US : Subgroup G)) 1).hom
        ≫ (finiteLayerSystem S.X₁ 1).map (homOfLE hW).op
        ≫ colimit.ι (finiteLayerSystem S.X₁ 1) (Opposite.op W)
        ≫ eqToHom (tateProfinite_of_pos S.X₁ 1 (by norm_num)).symm := by
  rw [tateProfiniteδSeam]
  congr 1
  congr 1
  congr 1
  exact (colimit.w_assoc (finiteLayerSystem S.X₁ 1) (homOfLE hW).op _).symm

/-- **Degree-cast naturality of the comparison isomorphism `Ĥⁿ ≅ Hⁿ`.** For
`hab : a = b` (with `NeZero a`, `NeZero b`) the `.hom` legs of
`tateCohomologyIsoGroupCohomology` at degrees `a` and `b` differ only by the
degree `eqToHom`s. Discharged by `subst`. -/
lemma isoGroupCohomology_hom_eqToHom_congr {H : Type} [Group H] [Finite H]
    (A : Rep ℤ H) {a b : ℕ} (hab : a = b) [NeZero a] [NeZero b] :
    (CFT.Foundations.tateCohomologyIsoGroupCohomology A a).hom ≫
        eqToHom (congrArg (groupCohomology A) hab) =
      eqToHom (congrArg (fun j : ℕ => tateCohomology A (j : ℤ)) hab) ≫
        (CFT.Foundations.tateCohomologyIsoGroupCohomology A b).hom := by
  subst hab
  simp

omit [TotallyDisconnectedSpace G] in
/-- **Positive-degree bridge for the finite-layer connecting map.** At an open
normal `W ≤ U₀`, the `W`-component of `finiteLayerConnectingNatTrans`
(definitionally `groupCohomology.δ` of the genuinely exact layer SES
`layerShortExact … W`) agrees, through the comparison isomorphism `Ĥⁿ ≅ Hⁿ`
(`tateCohomologyIsoGroupCohomology`, `n ≥ 1`), with the Tate connecting map
`tateδ` of the same layer SES. This is `tateδ_comp_isoGroupCohomology`
(`foundations:tate-les`) applied to the layer group `G/W`, with the degree
`toNat`/`ℤ` bookkeeping worked out. -/
-- blueprint.tex profinite-cohom:tate-les (i ≥ 1) (Ĥ = H intertwines the layer connecting maps)
lemma finiteLayerConnecting_isoGroupCohomology
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (n : ℤ) (hn : 1 ≤ n) [NeZero n.toNat] [NeZero (n + 1).toNat]
    (W : OpenNormalSubgroup G) (hW : W ≤ U₀) :
    eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)] :
          tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) n =
            tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) (n.toNat : ℤ)) ≫
        (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₃
            (W : Subgroup G))
            n.toNat).hom ≫
          (finiteLayerConnectingNatTrans S hS U₀ h₁ h₂ h₃ n hn).app (Opposite.op ⟨W, hW⟩) =
      TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ W hW) n ≫
        eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n + 1)] :
            tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (n + 1) =
              tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                ((n + 1).toNat : ℤ)) ≫
          (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁
              (W : Subgroup G))
            (n + 1).toNat).hom := by
  have hj : n.toNat + 1 = (n + 1).toNat := by omega
  have hnn : ((n.toNat : ℤ)) = n := Int.toNat_of_nonneg (by omega)
  set SW := S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G)) with hSWdef
  -- Restate the goal in the canonical layer-SES (`SW`) form (definitionally equal): the
  -- `finiteLayerConnectingNatTrans` component is the ordinary layer connecting map, and the
  -- comparison isos are on `SW.Xⱼ` (`= Rep.quotientToInvariants S.Xⱼ W`).
  change eqToHom (by rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ n by omega)] :
        tateCohomology SW.X₃ n =
          tateCohomology SW.X₃ (n.toNat : ℤ)) ≫
      (CFT.Foundations.tateCohomologyIsoGroupCohomology SW.X₃ n.toNat).hom ≫
        groupCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ W hW) n.toNat (n + 1).toNat (by omega) =
      TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ W hW) n ≫
        eqToHom (by rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ n + 1 by omega)] :
            tateCohomology SW.X₁ (n + 1) =
              tateCohomology SW.X₁ ((n + 1).toNat : ℤ)) ≫
          (CFT.Foundations.tateCohomologyIsoGroupCohomology SW.X₁ (n + 1).toNat).hom
  rw [groupCohomologyδ_index_transport (layerShortExact S hS U₀ h₁ h₂ h₃ W hW) n.toNat
    (n + 1).toNat hj]
  -- Apply the finite-group Tate↔ordinary connecting-map bridge on `G/W`.
  have hbridge := CFT.Foundations.tateδ_comp_isoGroupCohomology
    (layerShortExact S hS U₀ h₁ h₂ h₃ W hW) n.toNat
  rw [reassoc_of% hbridge]
  -- Reconcile the `↑n.toNat` / `n` degree casts on the Tate connecting map.
  rw [reassoc_of% (tateδ_eqToHom_congr (layerShortExact S hS U₀ h₁ h₂ h₃ W hW) hnn.symm)]
  -- Reconcile the `n.toNat + 1` / `(n+1).toNat` index casts on the comparison iso.
  rw [isoGroupCohomology_hom_eqToHom_congr SW.X₁ hj]
  simp only [eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-! ### Degree-cast API for `profiniteLayerCup`

`profiniteLayerCup` reads its positive slots in `groupCohomology (·) n.toNat`, so every
δ-Leibniz bridge built on it used to move `toNat` casts past connecting maps and the `Ĥ ≅ H`
isos by hand.  The API below packages the casts once: `tateIsoGroupCohomologyOfPos` is the
comparison iso indexed by an integer degree, `profiniteLayerCup_eq_tateCup` states the layer cup
as a Tate cup conjugated by it, and the companion lemmas move the iso past degree equations
(`_hom_eqToHom`, by `subst`) and the finite-layer connecting map
(`tateIsoGroupCohomologyOfPos_hom_finiteLayerConnecting`).  A consumer rewrites with these and is
left with a pure Tate-degree identity (`tateCup_delta_left_seam`, `tateCup_degCast_left`,
`tateCup_map_left`). -/

section LayerCupDegreeCastAPI

variable {k : Type} [CommRing k]

/-- The comparison isomorphism `Ĥⁿ ≅ Hⁿ` of a finite group in a positive **integer** degree
`n`, with the degree cast `n = ↑n.toNat` built in: `eqToIso ≪≫ tateCohomologyIsoGroupCohomology`.
This is the shape in which `profiniteLayerCup` reads its positive slots. -/
-- PORT (PORT_STANDARD.md rule 3 / §5): `@[implicit_reducible]` — transparent wrapper, the
-- composite of a degree `eqToIso` and the Foundations comparison iso, no data of its own.
@[implicit_reducible]
noncomputable def tateIsoGroupCohomologyOfPos {Q : Type} [Group Q] [Finite Q] (X : Rep k Q)
    (n : ℤ) (hn : 1 ≤ n) : tateCohomology X n ≅ groupCohomology X n.toNat :=
  haveI : NeZero n.toNat := ⟨by omega⟩
  eqToIso (congrArg (tateCohomology X) (Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)).symm) ≪≫
    tateCohomologyIsoGroupCohomology X n.toNat

theorem tateIsoGroupCohomologyOfPos_hom {Q : Type} [Group Q] [Finite Q] (X : Rep k Q)
    (n : ℤ) (hn : 1 ≤ n) [NeZero n.toNat] :
    (tateIsoGroupCohomologyOfPos X n hn).hom =
      eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)]) ≫
        (tateCohomologyIsoGroupCohomology X n.toNat).hom := rfl

theorem tateIsoGroupCohomologyOfPos_inv {Q : Type} [Group Q] [Finite Q] (X : Rep k Q)
    (n : ℤ) (hn : 1 ≤ n) [NeZero n.toNat] :
    (tateIsoGroupCohomologyOfPos X n hn).inv =
      (tateCohomologyIsoGroupCohomology X n.toNat).inv ≫
        eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ n)]) := rfl

/-- Transport of `tateIsoGroupCohomologyOfPos` along a degree equation `n = n'`. -/
theorem tateIsoGroupCohomologyOfPos_hom_eqToHom {Q : Type} [Group Q] [Finite Q] (X : Rep k Q)
    {n n' : ℤ} (h : n = n') (hn : 1 ≤ n) (hn' : 1 ≤ n') :
    (tateIsoGroupCohomologyOfPos X n hn).hom ≫
        eqToHom (congrArg (fun d : ℤ => groupCohomology X d.toNat) h) =
      tateDegCast X h ≫ (tateIsoGroupCohomologyOfPos X n' hn').hom := by
  subst h
  simp

/-- `tateIsoGroupCohomologyOfPos` intertwines the Tate and the ordinary connecting maps of a
short exact sequence of a finite group (`tateδ_comp_isoGroupCohomology` with the degree casts
packaged). -/
theorem tateIsoGroupCohomologyOfPos_hom_δ {Q : Type} [Group Q] [Finite Q]
    {S : ShortComplex (Rep ℤ Q)} (hS : S.ShortExact) (n : ℤ) (hn : 1 ≤ n) :
    (tateIsoGroupCohomologyOfPos S.X₃ n hn).hom ≫
        groupCohomology.δ hS n.toNat (n + 1).toNat (by omega) =
      TateCohomology.δ hS n ≫ (tateIsoGroupCohomologyOfPos S.X₁ (n + 1) (by omega)).hom := by
  have : NeZero n.toNat := ⟨by omega⟩
  have : NeZero (n + 1).toNat := ⟨by omega⟩
  have hj : n.toNat + 1 = (n + 1).toNat := by omega
  have hnn : ((n.toNat : ℤ)) = n := Int.toNat_of_nonneg (by omega)
  rw [tateIsoGroupCohomologyOfPos_hom, tateIsoGroupCohomologyOfPos_hom, Category.assoc,
    groupCohomologyδ_index_transport hS n.toNat (n + 1).toNat hj,
    reassoc_of% (CFT.Foundations.tateδ_comp_isoGroupCohomology hS n.toNat),
    reassoc_of% (tateδ_eqToHom_congr hS hnn.symm), isoGroupCohomology_hom_eqToHom_congr S.X₁ hj]
  simp only [eqToHom_trans_assoc]

/-- The inverse form of `tateIsoGroupCohomologyOfPos_hom_δ`: the ordinary connecting map read
back in Tate degrees. -/
theorem groupCohomology_δ_tateIsoGroupCohomologyOfPos_inv {Q : Type} [Group Q] [Finite Q]
    {S : ShortComplex (Rep ℤ Q)} (hS : S.ShortExact) (n : ℤ) (hn : 1 ≤ n) :
    groupCohomology.δ hS n.toNat (n + 1).toNat (by omega) ≫
        (tateIsoGroupCohomologyOfPos S.X₁ (n + 1) (by omega)).inv =
      (tateIsoGroupCohomologyOfPos S.X₃ n hn).inv ≫ TateCohomology.δ hS n := by
  rw [Iso.comp_inv_eq, Category.assoc, ← tateIsoGroupCohomologyOfPos_hom_δ hS n hn,
    Iso.inv_hom_id_assoc]

/-- Source naturality of `tateCup` in the first slot only (`tateCup_map_comp` with `fB = 𝟙`). -/
theorem tateCup_map_left {Q : Type} [Group Q] [Finite Q] (A A' B C : Rep k Q) (fA : A ⟶ A')
    (φ' : A' ⊗ B ⟶ C) (p q : ℤ) :
    ((tateCohomologyFunctor p).map fA ⊗ₘ 𝟙 (tateCohomology B q)) ≫ tateCup A' B C φ' p q
      = tateCup A B C ((fA ⊗ₘ 𝟙 B) ≫ φ') p q := by
  have h := tateCup_map_comp A A' B B C fA (𝟙 B) φ' p q
  rwa [CategoryTheory.Functor.map_id] at h

/-- Pull a scalar of the `k`-module structure on `ModuleCat k` morphisms out of a composite,
stated at a generic ring so that it still matches after specialising `k := ℤ` (where instance
search for `Linear ℤ` picks the preadditive `ℤ`-structure and `Linear.comp_smul` no longer
rewrites the generic Tate-cup identities such as `tateCup_delta_both`). -/
theorem moduleCat_comp_smul_comp {k : Type} [CommRing k] {X Y Z W : ModuleCat k} (f : X ⟶ Y)
    (r : k) (g : Y ⟶ Z) (h : Z ⟶ W) : f ≫ (r • g) ≫ h = r • (f ≫ g ≫ h) := by
  rw [Linear.smul_comp, Linear.comp_smul]

/-- Interchange of a left-whiskered and a right-whiskered `tensorHom`, with a tail. -/
theorem tensorHom_id_comp_id_tensorHom_assoc {C : Type*} [Category C] [MonoidalCategory C]
    {P Q H H' Z : C} (f : P ⟶ Q) (e : H' ⟶ H) (T : Q ⊗ H ⟶ Z) :
    (f ⊗ₘ 𝟙 H') ≫ (𝟙 Q ⊗ₘ e) ≫ T = (𝟙 P ⊗ₘ e) ≫ (f ⊗ₘ 𝟙 H) ≫ T := by
  rw [← Category.assoc, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
    Category.id_comp, Category.comp_id]

end LayerCupDegreeCastAPI

omit [TotallyDisconnectedSpace G] in
/-- **`profiniteLayerCup` in Tate degrees**: the finite-layer pairing is the Tate cup `tateCup`
conjugated by the packaged comparison isos `tateIsoGroupCohomologyOfPos` on its positive slots. -/
theorem profiniteLayerCup_eq_tateCup {k : Type} [CommRing k] (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (i m : ℤ) (hm : 1 ≤ m) (hq : 1 ≤ i + m) (U : OpenNormalSubgroup G) :
    haveI : (U : Subgroup G).Normal := U.isNormal'
    profiniteLayerCup A B C φ i m hm hq U =
      (𝟙 _ ⊗ₘ
          (tateIsoGroupCohomologyOfPos (Rep.quotientToInvariants B (U : Subgroup G)) m hm).inv) ≫
        tateCup (Rep.quotientToInvariants A (U : Subgroup G))
          (Rep.quotientToInvariants B (U : Subgroup G))
          (Rep.quotientToInvariants C (U : Subgroup G))
          (tensorCoeff A B (U : Subgroup G) ≫ fixedRepMap (A ⊗ B) C φ (U : Subgroup G)) i m ≫
        (tateIsoGroupCohomologyOfPos (Rep.quotientToInvariants C (U : Subgroup G))
          (i + m) hq).hom :=
  rfl

omit [TotallyDisconnectedSpace G] in
/-- The finite-layer connecting map read through `tateIsoGroupCohomologyOfPos`:
`finiteLayerConnecting_isoGroupCohomology` with the degree casts packaged. -/
theorem tateIsoGroupCohomologyOfPos_hom_finiteLayerConnecting
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (n : ℤ) (hn : 1 ≤ n) (W : OpenNormalSubgroup G) (hW : W ≤ U₀) :
    haveI : (W : Subgroup G).Normal := W.isNormal'
    (tateIsoGroupCohomologyOfPos (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) n hn).hom ≫
        (finiteLayerConnectingNatTrans S hS U₀ h₁ h₂ h₃ n hn).app (Opposite.op ⟨W, hW⟩) =
      TateCohomology.δ (layerShortExact S hS U₀ h₁ h₂ h₃ W hW) n ≫
        (tateIsoGroupCohomologyOfPos (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (n + 1)
          (by omega)).hom := by
  have : NeZero n.toNat := ⟨by omega⟩
  have : NeZero (n + 1).toNat := ⟨by omega⟩
  have : (W : Subgroup G).Normal := W.isNormal'
  rw [tateIsoGroupCohomologyOfPos_hom, tateIsoGroupCohomologyOfPos_hom, Category.assoc]
  exact finiteLayerConnecting_isoGroupCohomology S hS U₀ h₁ h₂ h₃ n hn W hW


-- `respectTransparency false`: the finite-layer objects `Rep.quotientToInvariants S.Xⱼ W` and the
-- layer-SES objects `(S.map (quotientToInvariantsFunctor W)).Xⱼ` are definitionally—but not
-- syntactically—equal, and the `tateδ`/`isoGC` bridge straddles that boundary; the higher
-- defeq transparency (as in Mathlib's `quotientToInvariantsFunctor`) lets `rw`/`simp` see
-- through it.
omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Single-layer finite second-variable Tate δ-Leibniz for `profiniteLayerCup`**
(`prop:profinite-cup-compat` (iv), second variable, at one trivializing layer `W`).

This is the genuine finite-group content (L2) feeding
`profiniteCup_compat_delta_snd`: on the finite group `G/W`, the finite-layer cup
`profiniteLayerCup` satisfies the sign-twisted second-variable δ-Leibniz square
against the layer connecting maps `finiteLayerConnectingNatTrans … .app (op ⟨W,_⟩)`
(definitionally the ordinary `groupCohomology.δ` of the genuinely-exact layer SES).
Proved from the finite-group Tate δ-Leibniz `(tateCup_isTateCup).delta_right`,
bridging the ordinary and Tate connecting maps through
`finiteLayerConnecting_isoGroupCohomology`. -/
-- blueprint.tex prop:profinite-cup-compat (iv) (finite-layer second-variable δ-Leibniz)
-- blueprint.tex rem:profinite-cup-delta-boundary (`1 ≤ i+m` degree bookkeeping)
-- Length (~125 lines): mirror of `profiniteLayerCup_delta_fst` on the second factor
-- (`delta_right`, bridges `appB_eq`, `keyZ`); same answers.
private lemma profiniteLayerCup_delta_snd
    (A : Rep ℤ G) {SB SC : ShortComplex (Rep ℤ G)}
    (hSB : SB.ShortExact) (hSC : SC.ShortExact)
    (φ : A ⊗ SB.X₂ ⟶ SC.X₂) (φ' : A ⊗ SB.X₁ ⟶ SC.X₁) (φ'' : A ⊗ SB.X₃ ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom (𝟙 A) SB.f ≫ φ = φ' ≫ SC.f)
    (hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom (𝟙 A) SB.g ≫ φ'')
    (UB UC : OpenNormalSubgroup G)
    (hB₁ : IsFixedBy SB.X₁ (UB : Subgroup G)) (hB₂ : IsFixedBy SB.X₂ (UB : Subgroup G))
    (hB₃ : IsFixedBy SB.X₃ (UB : Subgroup G))
    (hC₁ : IsFixedBy SC.X₁ (UC : Subgroup G)) (hC₂ : IsFixedBy SC.X₂ (UC : Subgroup G))
    (hC₃ : IsFixedBy SC.X₃ (UC : Subgroup G))
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    (W : OpenNormalSubgroup G) (hWB : W ≤ UB) (hWC : W ≤ UC) :
    ((-1 : ℤ) ^ i.natAbs) •
        (profiniteLayerCup A SB.X₃ SC.X₃ φ'' i m hm hq W ≫
          (finiteLayerConnectingNatTrans SC hSC UC hC₁ hC₂ hC₃ (i + m) hq).app
              (Opposite.op ⟨W, hWC⟩) ≫
            eqToHom (show groupCohomology (Rep.quotientToInvariants SC.X₁ (W : Subgroup G))
                ((i + m) + 1).toNat =
                groupCohomology (Rep.quotientToInvariants SC.X₁ (W : Subgroup G))
                    (i + (m + 1)).toNat by
              rw [show ((i + m) + 1).toNat = (i + (m + 1)).toNat by omega])) =
      MonoidalCategory.tensorHom
          (𝟙 (tateCohomology (Rep.quotientToInvariants A (W : Subgroup G)) i))
          ((finiteLayerConnectingNatTrans SB hSB UB hB₁ hB₂ hB₃ m hm).app
            (Opposite.op ⟨W, hWB⟩)) ≫
        profiniteLayerCup A SB.X₁ SC.X₁ φ' i (m + 1) (by omega) (by omega) W := by
  -- Standing hypotheses of the port-source statement that this proof does not use;
  -- binder names are statement text, so they are kept and marked used here.
  have _ := hi
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero (i + m).toNat := ⟨by omega⟩
  have : NeZero (m + 1).toNat := ⟨by omega⟩
  have : NeZero (i + (m + 1)).toNat := ⟨by omega⟩
  have : NeZero ((i + m) + 1).toNat := ⟨by omega⟩
  have : (W : Subgroup G).Normal := W.isNormal'
  -- Layer short exact sequences (genuinely exact: `W ≤ U₀` fixes all three modules).
  have hSBWe := layerShortExact SB hSB UB hB₁ hB₂ hB₃ W hWB
  have hSCWe := layerShortExact SC hSC UC hC₁ hC₂ hC₃ W hWC
  -- Layer coefficient pairings and their compatibility squares.
  have hφ'L := tensorCoeff_pairing_compat φ φ' SB.f SC.f hφ' (W : Subgroup G)
  have hφ''L := (tensorCoeff_pairing_compat φ'' φ SB.g SC.g hφ''.symm (W : Subgroup G)).symm
  have key := (tateCup_isTateCup (k := ℤ) (G := G ⧸ (W : Subgroup G))).delta_right
    (Rep.quotientToInvariants A (W : Subgroup G)) hSBWe hSCWe
    (tensorCoeff A SB.X₂ (W : Subgroup G) ≫ fixedRepMap (A ⊗ SB.X₂) SC.X₂ φ (W : Subgroup G))
    (tensorCoeff A SB.X₁ (W : Subgroup G) ≫ fixedRepMap (A ⊗ SB.X₁) SC.X₁ φ' (W : Subgroup G))
    (tensorCoeff A SB.X₃ (W : Subgroup G) ≫ fixedRepMap (A ⊗ SB.X₃) SC.X₃ φ'' (W : Subgroup G))
    hφ'L hφ''L i m
  -- Unfold both finite-layer cups to `tensorHom ≫ tateCup ≫ eqToHom ≫ isoGC.hom`.
  -- Connecting-map ↔ Tate-δ bridges at the two layers.
  have brC := finiteLayerConnecting_isoGroupCohomology SC hSC UC hC₁ hC₂ hC₃ (i + m) hq W hWC
  have brB := finiteLayerConnecting_isoGroupCohomology SB hSB UB hB₁ hB₂ hB₃ m hm W hWB
  -- Solve the SB-layer bridge `brB` for the connecting map `appB` in terms of `tateδ`.
  have appB_eq :
      (finiteLayerConnectingNatTrans SB hSB UB hB₁ hB₂ hB₃ m hm).app (Opposite.op ⟨W, hWB⟩)
        = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants SB.X₃ (W : Subgroup G))
            m.toNat).inv ≫
            eqToHom (show tateCohomology (Rep.quotientToInvariants SB.X₃ (W : Subgroup G))
                  ((m.toNat : ℤ))
                = tateCohomology (Rep.quotientToInvariants SB.X₃ (W : Subgroup G)) m by
                rw [Int.toNat_of_nonneg (show (0:ℤ) ≤ m by omega)]) ≫
              TateCohomology.δ hSBWe m ≫
                eqToHom (show tateCohomology (Rep.quotientToInvariants SB.X₁ (W : Subgroup G))
                    (m + 1)
                    = tateCohomology (Rep.quotientToInvariants SB.X₁ (W : Subgroup G))
                        (((m + 1).toNat : ℤ)) by
                  rw [Int.toNat_of_nonneg (show (0:ℤ) ≤ m + 1 by omega)]) ≫
                  (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants SB.X₁
                      (W : Subgroup G))
                    (m + 1).toNat).hom := by
    rw [Iso.eq_inv_comp, ← brB]
    simp only [eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  -- Reduce the goal to the finite-group Tate δ-Leibniz square (`key`) via the
  -- `profiniteLayerCup` unfolds (`rw [profiniteLayerCup]`), the connecting-map ↔ Tate-δ bridges
  -- (`brB`/`brC`, folded through `appB_eq`) and the degree-cast congruence.  After these
  -- rewrites the goal is the pure categorical assembly `Lpre ≫ ((-1)^i • CORE) = …`; what
  -- remains is the SMul-instance bridge documented in this task's notes.
  rw [profiniteLayerCup, profiniteLayerCup]
  simp only [Category.assoc]
  rw [reassoc_of% brC]
  rw [isoGroupCohomology_hom_eqToHom_congr (Rep.quotientToInvariants SC.X₁ (W : Subgroup G))
      (show (i + m + 1).toNat = (i + (m + 1)).toNat by omega)]
  rw [appB_eq]
  simp only [eqToHom_trans_assoc]
  rw [← Preadditive.comp_zsmul]
  -- Combine the two whiskered SB-side factors on the RHS, cancel the `iso1B`
  -- round-trip and the `(m+1)`-degree `eqToHom`s, then peel the common leading
  -- whiskered prefix `A ◁ (iso3B.inv ≫ eqToHom)`.  The residual goal is exactly the
  -- finite-group Tate δ-Leibniz square (`key`) post-composed with the `SC.X₁`
  -- degree-cast + comparison iso.
  simp only [MonoidalCategory.id_tensorHom]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Iso.hom_inv_id_assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  congr 1
  congr 1
  -- Goal now: `(-1)^i.natAbs • (tateCup₃ ≫ tateδ_SC ≫ eqToHom ≫ isoGC.hom)
  --            = A ◁ tateδ_SB ≫ tateCup₁ ≫ eqToHom ≫ isoGC.hom`.
  -- `keyZ`: `key` transported to the goal's `ℤ`-zsmul instance (`ModuleCat.instSMulIntHom`)
  -- and the `Rep.quotientToInvariants` object forms.  The generic `SMul k` scalar of `key` and the
  -- zsmul of the goal are propositionally—but not definitionally—equal; bridge them
  -- at the underlying `LinearMap` level via `ModuleCat.hom_smul`/`hom_zsmul`.
  -- State `keyZ` with `key`'s exact object forms (the layer-SES `S.map QTI` objects,
  -- which are definitionally the `Rep.quotientToInvariants` objects); then the underlying
  -- `LinearMap` sides are literally identical and only the scalar instance is bridged.
  have keyZ :
      ((-1 : ℤ) ^ i.natAbs) •
          (tateCup (Rep.quotientToInvariants A (W : Subgroup G))
              (SB.map (Rep.quotientToInvariantsFunctor ℤ (W : Subgroup G))).X₃
              (SC.map (Rep.quotientToInvariantsFunctor ℤ (W : Subgroup G))).X₃
              (tensorCoeff A SB.X₃ (W : Subgroup G) ≫
                fixedRepMap (A ⊗ SB.X₃) SC.X₃ φ'' (W : Subgroup G)) i m ≫
            TateCohomology.δ hSCWe (i + m) ≫
              eqToHom (show tateCohomology
                    (SC.map (Rep.quotientToInvariantsFunctor ℤ (W : Subgroup G))).X₁ ((i + m) + 1)
                  = tateCohomology
                    (SC.map (Rep.quotientToInvariantsFunctor ℤ (W : Subgroup G))).X₁
                      (i + (m + 1)) by
                rw [show ((i + m) + 1 : ℤ) = i + (m + 1) by ring])) =
        MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (Rep.quotientToInvariants A (W : Subgroup G)) i))
            (TateCohomology.δ hSBWe m) ≫
          tateCup (Rep.quotientToInvariants A (W : Subgroup G))
            (SB.map (Rep.quotientToInvariantsFunctor ℤ (W : Subgroup G))).X₁
            (SC.map (Rep.quotientToInvariantsFunctor ℤ (W : Subgroup G))).X₁
            (tensorCoeff A SB.X₁ (W : Subgroup G) ≫
              fixedRepMap (A ⊗ SB.X₁) SC.X₁ φ' (W : Subgroup G)) i (m + 1) := by
    refine Eq.trans ?_ key
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_smul]
    -- Reduce to the underlying `ℤ`-action on the target module, where the generic
    -- `Module ℤ`-smul and the canonical `zsmul` coincide (`int_smul_eq_zsmul`).
    ext v
    exact (int_smul_eq_zsmul _ _ _).symm
  -- Match the RHS whiskering to `key`'s `tensorHom` form.
  rw [← MonoidalCategory.id_tensorHom]
  -- Post-compose `keyZ` with the `SC.X₁` degree cast and the comparison iso `Ĥ ≅ H`.
  have keyZ2 := congrArg (fun t => t ≫
      eqToHom (show tateCohomology
            (SC.map (Rep.quotientToInvariantsFunctor ℤ (W : Subgroup G))).X₁ (i + (m + 1))
          = tateCohomology
            (SC.map (Rep.quotientToInvariantsFunctor ℤ (W : Subgroup G))).X₁
              ((i + (m + 1)).toNat : ℤ) by
        rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ i + (m + 1) by omega)]) ≫
      (tateCohomologyIsoGroupCohomology
        (SC.map (Rep.quotientToInvariantsFunctor ℤ (W : Subgroup G))).X₁
        (i + (m + 1)).toNat).hom) keyZ
  rw [Preadditive.zsmul_comp] at keyZ2
  simp only [Category.assoc, eqToHom_trans_assoc] at keyZ2
  exact keyZ2

omit [TotallyDisconnectedSpace G] in
/-- **Degree-cast naturality of the inflation coprojection `tateProfiniteι`.** For
`a = b` (both positive), the coprojection at degree `a` postcomposed with the
target degree `eqToHom` on `tateProfinite` equals the source degree `eqToHom` on
the finite-layer `groupCohomology` precomposed with the coprojection at degree
`b`. Discharged by `subst`. Used to reconcile the `((i+m)+1)` vs `(i+(m+1))`
degree bookkeeping between the L1 colimit-peel (`tateProfiniteι_comp_δPos`) and
the finite-layer L2 δ-Leibniz (`profiniteLayerCup_delta_snd`) in the
second-variable δ-compatibility proof. -/
private lemma tateProfiniteι_deg_cast (X : Rep ℤ G) {a b : ℤ} (hab : a = b)
    (ha : ¬ a ≤ 0) (hb : ¬ b ≤ 0) (W : OpenNormalSubgroup G) :
    tateProfiniteι X a ha W ≫ eqToHom (congrArg (tateProfinite X) hab)
      = eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants X (W : Subgroup G)) d.toNat)
                hab)
          ≫ tateProfiniteι X b hb W := by
  subst hab
  simp

-- `respectTransparency false`: the L1 colimit-peel introduces `tateProfiniteι` whose
-- finite-layer domain `groupCohomology (Rep.quotientToInvariants …)` and the connecting map's
-- codomain `(restrictedFiniteLayerSystem …).obj` are definitionally—but not
-- syntactically—equal; the higher defeq transparency lets the subsequent `rw`s see
-- through that boundary (as in `profiniteLayerCup_delta_snd`).
set_option backward.isDefEq.respectTransparency false in
/-- **`prop:profinite-cup-compat` (iv), second-variable SES** — compatibility with
the connecting map in the second factor (`q = i + m + 1 ≥ 2`).

Let `SB : 0 → B' → B → B'' → 0` be a short exact sequence of discrete `G`-modules,
inducing `SC : 0 → C' → C → C'' → 0` via the pairing with `A` (the induced
coefficient pairings `φ'`, `φ''` on `B'`, `B''` are compatible with the SES maps).
For `x ∈ Ĥⁱ(G, A)` (`i ≤ 0`) and `y'' ∈ Hᵐ(G, B'')` (`m ≥ 1`, `1 ≤ i + m`),

  `(-1)^i · δ(x ∪ y'') = x ∪ (δ y'')  ∈ H^{i+m+1}(G, C')`,

`δ` being the positive-degree connecting map `tateProfiniteδPos` of the profinite
long exact sequence (`foundations:les` / `profinite-cohom:tate-les`) of `SB`
(resp. `SC`). Categorically this is the sign-twisted commuting square of the two
profinite pairings (for `(A, B'', C'', φ'')` at degrees `(i, m)` and for
`(A, B', C', φ')` at degrees `(i, m+1)`) with the connecting maps. -/
-- blueprint.tex prop:profinite-cup-compat (iv) (second-variable δ-compatibility; q = i+m+1 ≥ 2)
-- blueprint.tex rem:profinite-cup-delta-boundary (the `q ≥ 2` / `q ≠ 1` bookkeeping = `1 ≤ i+m`)
-- Length (~90 lines): layer representation of the positive factor, the colimit peel
-- `tateProfiniteι_comp_δPos`, the finite-layer bridge `profiniteLayerCup_delta_snd`, descent.
-- Each step is one lemma application with its object bookkeeping; necessary; not circular.
theorem profiniteCup_compat_delta_snd
    (A : Rep ℤ G) (SB SC : ShortComplex (Rep ℤ G))
    (hSB : SB.ShortExact) (hSC : SC.ShortExact)
    -- The middle pairing `φ : A ⊗ B ⟶ C` inducing the target SES `SC` from `SB`
    -- (blueprint.tex prop:profinite-cup-compat (iv): "inducing `0 → C' → C → C'' → 0`
    -- via the pairing with `A`"); `φ'`, `φ''` are its restrictions to the SES ends,
    -- compatible with the SES maps (`hφ'`, `hφ''`).  These make the finite-layer
    -- δ-Leibniz `profiniteLayerCup_delta_snd` applicable at each layer.
    (φ : A ⊗ SB.X₂ ⟶ SC.X₂) (φ' : A ⊗ SB.X₁ ⟶ SC.X₁) (φ'' : A ⊗ SB.X₃ ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom (𝟙 A) SB.f ≫ φ = φ' ≫ SC.f)
    (hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom (𝟙 A) SB.g ≫ φ'')
    -- connecting-map data: trivializing subgroups fixing the two sequences
    (UB UC : OpenNormalSubgroup G)
    (hB₁ : IsFixedBy SB.X₁ (UB : Subgroup G)) (hB₂ : IsFixedBy SB.X₂ (UB : Subgroup G))
    (hB₃ : IsFixedBy SB.X₃ (UB : Subgroup G))
    (hC₁ : IsFixedBy SC.X₁ (UC : Subgroup G)) (hC₂ : IsFixedBy SC.X₂ (UC : Subgroup G))
    (hC₃ : IsFixedBy SC.X₃ (UC : Subgroup G))
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    (pairing'' : tateProfinite A i ⊗ tateProfinite SB.X₃ m ⟶ tateProfinite SC.X₃ (i + m))
    (pairing' : tateProfinite A i ⊗ tateProfinite SB.X₁ (m + 1) ⟶
        tateProfinite SC.X₁ (i + (m + 1)))
    (hpairing'' : IsProfiniteCupPairing A SB.X₃ SC.X₃ φ'' i m hi hm hq pairing'')
    (hpairing' : IsProfiniteCupPairing A SB.X₁ SC.X₁ φ' i (m + 1) hi (by omega) (by omega)
        pairing') :
    ((-1 : ℤ) ^ i.natAbs) •
        (pairing'' ≫ tateProfiniteδPos SC hSC UC hC₁ hC₂ hC₃ (i + m) hq
          ≫ eqToHom (by rw [show (i + m) + 1 = i + (m + 1) from by ring])) =
      MonoidalCategory.tensorHom (𝟙 (tateProfinite A i))
          (tateProfiniteδPos SB hSB UB hB₁ hB₂ hB₃ m hm) ≫ pairing' := by
  have hm' : ¬ m ≤ 0 := by omega
  have hmm : ¬ (m + 1) ≤ 0 := by omega
  have him1 : ¬ ((i + m) + 1) ≤ 0 := by omega
  have himm : ¬ (i + (m + 1)) ≤ 0 := by omega
  -- **Clean per-layer core** (`W ≤ UB`, `W ≤ UC`): the sign-twisted δ-Leibniz square
  -- precomposed with the single level-`W` coprojection `𝟙 ⊗ tateProfiniteι SB.X₃ m W`.
  -- Reduce both sides to the finite-layer cups via the `IsProfiniteCupPairing`
  -- characterizations, peel both connecting maps with L1 (`tateProfiniteι_comp_δPos`),
  -- and close with the finite-group L2 (`profiniteLayerCup_delta_snd`).
  have core : ∀ (W : OpenNormalSubgroup G), W ≤ UB → W ≤ UC →
      MonoidalCategory.tensorHom (𝟙 (tateProfinite A i)) (tateProfiniteι SB.X₃ m hm' W) ≫
          (((-1 : ℤ) ^ i.natAbs) •
            (pairing'' ≫ tateProfiniteδPos SC hSC UC hC₁ hC₂ hC₃ (i + m) hq
              ≫ eqToHom (by rw [show (i + m) + 1 = i + (m + 1) from by ring]))) =
        MonoidalCategory.tensorHom (𝟙 (tateProfinite A i)) (tateProfiniteι SB.X₃ m hm' W) ≫
          (MonoidalCategory.tensorHom (𝟙 (tateProfinite A i))
              (tateProfiniteδPos SB hSB UB hB₁ hB₂ hB₃ m hm) ≫ pairing') := by
    intro W hWB hWC
    have : (W : Subgroup G).Normal := W.isNormal'
    -- === LHS ===: pull the scalar out, apply the `φ''` pairing characterization,
    -- then peel the target connecting map `tateProfiniteδPos SC` with L1.
    rw [Preadditive.comp_zsmul, reassoc_of% (hpairing'' W),
      reassoc_of% (tateProfiniteι_comp_δPos SC hSC UC hC₁ hC₂ hC₃ (i + m) hq W hWC)]
    -- === RHS ===: combine the two whiskered `SB.X₃` factors, peel the SB connecting
    -- map with L1, split, then apply the `φ'` pairing characterization.
    rw [← Category.assoc (MonoidalCategory.tensorHom (𝟙 (tateProfinite A i))
          (tateProfiniteι SB.X₃ m hm' W)),
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
      tateProfiniteι_comp_δPos SB hSB UB hB₁ hB₂ hB₃ m hm W hWB,
      tensorHom_comp_id_snd (𝟙 (tateProfinite A i))
        ((finiteLayerConnectingNatTrans SB hSB UB hB₁ hB₂ hB₃ m hm).app
          (Opposite.op ⟨W, hWB⟩))
        (tateProfiniteι SB.X₁ (m + 1) hmm W),
      Category.assoc, hpairing' W]
    -- Interchange `(𝟙 ⊗ appB_W) ≫ (π ⊗ 𝟙) = (π ⊗ 𝟙) ≫ (𝟙 ⊗ appB_W)` on the RHS,
    -- isolated in a defeq-tolerant `have` (both sides equal `π ⊗ appB_W`).
    have hinter :
        MonoidalCategory.tensorHom (𝟙 (tateProfinite A i))
            ((finiteLayerConnectingNatTrans SB hSB UB hB₁ hB₂ hB₃ m hm).app
              (Opposite.op ⟨W, hWB⟩)) ≫
          MonoidalCategory.tensorHom (tateProfiniteπ A i hi W)
            (𝟙 (groupCohomology (Rep.quotientToInvariants SB.X₁ (W : Subgroup G)) (m + 1).toNat)) =
        MonoidalCategory.tensorHom (tateProfiniteπ A i hi W)
            (𝟙 (groupCohomology (Rep.quotientToInvariants SB.X₃ (W : Subgroup G)) m.toNat)) ≫
          MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (Rep.quotientToInvariants A (W : Subgroup G)) i))
            ((finiteLayerConnectingNatTrans SB hSB UB hB₁ hB₂ hB₃ m hm).app
              (Opposite.op ⟨W, hWB⟩)) := by
      simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
      exact whisker_exchange (tateProfiniteπ A i hi W)
        ((finiteLayerConnectingNatTrans SB hSB UB hB₁ hB₂ hB₃ m hm).app
          (Opposite.op ⟨W, hWB⟩))
    rw [reassoc_of% hinter]
    -- Pull the scalar and the common leading `(π ⊗ 𝟙)` prefix out of the LHS, then
    -- peel that prefix with `congr 1`.
    rw [← Preadditive.comp_zsmul]
    congr 1
    -- Reconcile the `((i+m)+1)` vs `(i+(m+1))` degree cast between L1's coprojection
    -- and L2's finite-layer `eqToHom`, then close with the finite-group L2.
    rw [tateProfiniteι_deg_cast SC.X₁
        (show ((i + m) + 1 : ℤ) = i + (m + 1) from by ring) him1 himm W,
      ← reassoc_of% (profiniteLayerCup_delta_snd A hSB hSC φ φ' φ'' hφ' hφ'' UB UC
        hB₁ hB₂ hB₃ hC₁ hC₂ hC₃ i m hi hm hq W hWB hWC),
      Preadditive.zsmul_comp]
    simp only [Category.assoc]
  -- **Joint-epi descent.** The level-`U` coprojections `𝟙 ⊗ tateProfiniteι SB.X₃ m U`
  -- (m ≥ 1, inflation colimit) are jointly epic; for a general `U`, refine to
  -- `W = UB ⊓ UC ⊓ U ≤ UB, UC` and factor `ι U` through `ι W` via `colimit.w`, then
  -- apply the clean per-layer `core`.
  refine tensor_tateProfiniteι_hom_ext (A := SB.X₃) m hm' _ _ ?_
  intro U
  set W : OpenNormalSubgroup G := UB ⊓ UC ⊓ U with hWdef
  have hWU : W ≤ U := inf_le_right
  have hWUB : W ≤ UB := le_trans inf_le_left inf_le_left
  have hWUC : W ≤ UC := le_trans inf_le_left inf_le_right
  have hWUsub : (W : Subgroup G) ≤ (U : Subgroup G) := by exact_mod_cast hWU
  have : (U : Subgroup G).Normal := U.isNormal'
  have : (W : Subgroup G).Normal := W.isNormal'
  have hfact : tateProfiniteι SB.X₃ m hm' U
      = inflationMap (A := SB.X₃) hWUsub m.toNat ≫ tateProfiniteι SB.X₃ m hm' W := by
    rw [show inflationMap (A := SB.X₃) hWUsub m.toNat
          = (finiteLayerSystem SB.X₃ m.toNat).map (homOfLE hWU).op from rfl,
      tateProfiniteι, tateProfiniteι]
    exact (colimit.w_assoc (finiteLayerSystem SB.X₃ m.toNat) (homOfLE hWU).op _).symm
  rw [hfact,
    tensorHom_comp_id_snd (𝟙 (tateProfinite A i))
      (inflationMap (A := SB.X₃) hWUsub m.toNat) (tateProfiniteι SB.X₃ m hm' W)]
  simp only [Category.assoc]
  rw [core W hWUB hWUC]

omit [TotallyDisconnectedSpace G] in
/-- **Degree-cast naturality of the limit projection `tateProfiniteπ`.** For `a = b`
(both nonpositive), the source degree `eqToHom` on `tateProfinite X` postcomposed
with the projection at degree `b` equals the projection at degree `a` postcomposed
with the target degree `eqToHom` on the finite-layer Tate cohomology. The `π`-mirror
of `tateProfiniteι_deg_cast`; reconciles the `(i-1)+1` vs `i` degree bookkeeping
between the negative connecting-map peel (`tateProfiniteδNeg_comp_π`) and the
finite-layer first-variable δ-Leibniz in `profiniteCup_compat_delta_fst_fg_perU_fine`.
Discharged by `subst`. -/
private lemma tateProfiniteπ_deg_cast (X : Rep ℤ G) {a b : ℤ} (hab : a = b)
    (ha : a ≤ 0) (hb : b ≤ 0) (W : OpenNormalSubgroup G) :
    eqToHom (congrArg (tateProfinite X) hab) ≫ tateProfiniteπ X b hb W
      = tateProfiniteπ X a ha W ≫
        eqToHom (congrArg
          (fun d : ℤ => (_root_.tateCohomologyFunctor d).obj
              (Rep.quotientToInvariants X (W : Subgroup G)))
          hab) := by
  subst hab
  simp

omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Single-layer finite first-variable Tate δ-Leibniz for `profiniteLayerCup`**
(`prop:profinite-cup-compat` (iv), first variable, at one trivializing layer `W`).

This is the genuine finite-group content (L2) feeding the fine-level kernel
`profiniteCup_compat_delta_fst_fg_perU_fine`: on the finite group `G/W` (with `W`
fixing both SESs), the finite-layer cup `profiniteLayerCup` satisfies the
first-variable δ-Leibniz square `δ_pos(x'' ∪ y) = (δ_neg x'') ∪ y` against the
layer connecting maps.  On the SA (first) factor the connecting map is directly the
finite-group **Tate** connecting map `tateδ (layerShortExact SA … W) (i-1)` (at
negative degree `i-1 ≤ -1`), the shape produced by the profinite peel
`tateProfiniteδNeg_comp_π`; on the target the connecting map is
`finiteLayerConnectingNatTrans … .app (op ⟨W,_⟩)` (definitionally the ordinary
`groupCohomology.δ` of the genuinely-exact layer SES).

Proof route (child `profinite-cup-8-5-2-1-1-1`): mirror
`profiniteLayerCup_delta_snd`, but drive the finite-group content with the
first-variable clause `(tateCup_isTateCup).delta_left` (sign-free) instead of
`.delta_right`, bridging the ordinary target connecting map to `tateδ` through
`finiteLayerConnecting_isoGroupCohomology`.  (This is the map-level route; it is a
cleaner, equivalent substitute for the cochain-level `deflLayer_chainLeibniz_left`
named in the parent task's ROUTE — `IsTateCup.delta_left` already packages the
finite-group first-variable δ-Leibniz at all integer degrees.) -/
-- blueprint.tex prop:profinite-cup-compat (iv) (finite-layer first-variable δ-Leibniz)
-- Length (~135 lines): one application of the finite one-sided δ-Leibniz `delta_left` on
-- `G/W`, between the comparison-iso / degree-cast bridges (`hδ`, `hcast`, `keyF`) that move it to
-- the `profiniteLayerCup` shape. Same construction issue as `profiniteLayerCup_delta_both`
-- (`toNat` casts baked into `profiniteLayerCup`'s type); the bridges differ from the `_snd`
-- variant in which factor carries the connecting map, so they do not factor through one lemma
-- without a degree-cast API. Not circular.
private lemma profiniteLayerCup_delta_fst
    (B : Rep ℤ G) {SA SC : ShortComplex (Rep ℤ G)}
    (hSA : SA.ShortExact) (hSC : SC.ShortExact)
    (φ_mid : SA.X₂ ⊗ B ⟶ SC.X₂) (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ_mid = φ' ≫ SC.f)
    (hφ'' : φ_mid ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'')
    (UA UC : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (hC₁ : IsFixedBy SC.X₁ (UC : Subgroup G)) (hC₂ : IsFixedBy SC.X₂ (UC : Subgroup G))
    (hC₃ : IsFixedBy SC.X₃ (UC : Subgroup G))
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ (i - 1) + m)
    (W : OpenNormalSubgroup G) (hWA : W ≤ UA) (hWC : W ≤ UC) :
    profiniteLayerCup SA.X₃ B SC.X₃ φ'' (i - 1) m hm hq W ≫
        (finiteLayerConnectingNatTrans SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq).app
            (Opposite.op ⟨W, hWC⟩) ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants SC.X₁ (W : Subgroup G)) d.toNat)
            (show ((i - 1) + m) + 1 = i + m by ring)) =
      MonoidalCategory.tensorHom
          (TateCohomology.δ
              (layerShortExact SA hSA UA hA₁ hA₂ hA₃ W (by exact_mod_cast hWA)) (i - 1)
            ≫ eqToHom (show
                tateCohomology (Rep.quotientToInvariants SA.X₁ (W : Subgroup G)) ((i - 1) + 1)
                  = tateCohomology (Rep.quotientToInvariants SA.X₁ (W : Subgroup G)) i by
                rw [show (i - 1) + 1 = i from by ring]))
          (𝟙 (groupCohomology (Rep.quotientToInvariants B (W : Subgroup G)) m.toNat)) ≫
        profiniteLayerCup SA.X₁ B SC.X₁ φ' i m hm (by omega) W := by
  -- Standing hypotheses of the port-source statement that this proof does not use;
  -- binder names are statement text, so they are kept and marked used here.
  have _ := hi
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero ((i - 1) + m).toNat := ⟨by omega⟩
  have : NeZero (i + m).toNat := ⟨by omega⟩
  have : NeZero (((i - 1) + m) + 1).toNat := ⟨by omega⟩
  have : (W : Subgroup G).Normal := W.isNormal'
  -- Layer short exact sequences (genuinely exact: `W ≤ U₀` fixes all three modules).
  have hSAWe := layerShortExact SA hSA UA hA₁ hA₂ hA₃ W hWA
  have hSCWe := layerShortExact SC hSC UC hC₁ hC₂ hC₃ W hWC
  -- Layer coefficient pairing compatibility squares (FIRST variable), in the exact
  -- `tensorCoeff ≫ fixedRepMap` form used by the `profiniteLayerCup` unfolds.
  have hφ'L :
      MonoidalCategory.tensorHom (fixedRepMap SA.X₁ SA.X₂ SA.f (W : Subgroup G))
          (𝟙 (Rep.quotientToInvariants B (W : Subgroup G))) ≫
        (tensorCoeff SA.X₂ B (W : Subgroup G) ≫
          fixedRepMap (SA.X₂ ⊗ B) SC.X₂ φ_mid (W : Subgroup G))
      = (tensorCoeff SA.X₁ B (W : Subgroup G) ≫
          fixedRepMap (SA.X₁ ⊗ B) SC.X₁ φ' (W : Subgroup G)) ≫
        fixedRepMap SC.X₁ SC.X₂ SC.f (W : Subgroup G) :=
    fixedTensorPairing_sq_left B φ_mid φ' hφ' (W : Subgroup G)
  have hφ''L :
      (tensorCoeff SA.X₂ B (W : Subgroup G) ≫
          fixedRepMap (SA.X₂ ⊗ B) SC.X₂ φ_mid (W : Subgroup G)) ≫
        fixedRepMap SC.X₂ SC.X₃ SC.g (W : Subgroup G)
      = MonoidalCategory.tensorHom (fixedRepMap SA.X₂ SA.X₃ SA.g (W : Subgroup G))
          (𝟙 (Rep.quotientToInvariants B (W : Subgroup G))) ≫
        (tensorCoeff SA.X₃ B (W : Subgroup G) ≫
          fixedRepMap (SA.X₃ ⊗ B) SC.X₃ φ'' (W : Subgroup G)) :=
    fixedTensorPairing_sq_right B φ_mid φ'' hφ'' (W : Subgroup G)
  -- Finite-group first-variable Tate δ-Leibniz (`cup:tate` (iii), sign-free) at the
  -- layer group `G/W`, bidegree `(p, q) = (i - 1, m)`.
  have key := (tateCup_isTateCup (k := ℤ) (G := G ⧸ (W : Subgroup G))).delta_left
    hSAWe hSCWe (Rep.quotientToInvariants B (W : Subgroup G))
    (tensorCoeff SA.X₂ B (W : Subgroup G) ≫ fixedRepMap (SA.X₂ ⊗ B) SC.X₂ φ_mid (W : Subgroup G))
    (tensorCoeff SA.X₁ B (W : Subgroup G) ≫ fixedRepMap (SA.X₁ ⊗ B) SC.X₁ φ' (W : Subgroup G))
    (tensorCoeff SA.X₃ B (W : Subgroup G) ≫ fixedRepMap (SA.X₃ ⊗ B) SC.X₃ φ'' (W : Subgroup G))
    hφ'L hφ''L (i - 1) m
  -- Unfold both finite-layer cups to `tensorHom ≫ tateCup ≫ eqToHom ≫ isoGC.hom`.
  -- Connecting-map ↔ Tate-δ bridge on the target (`SC`) factor.
  have brC := finiteLayerConnecting_isoGroupCohomology SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq W hWC
  -- Reduce the target connecting map to the Tate connecting map and reconcile the
  -- comparison-iso degree casts.
  rw [profiniteLayerCup, profiniteLayerCup]
  simp only [Category.assoc]
  rw [reassoc_of% brC]
  rw [isoGroupCohomology_hom_eqToHom_congr (Rep.quotientToInvariants SC.X₁ (W : Subgroup G))
      (show ((((i - 1) + m) + 1).toNat) = (i + m).toNat by omega)]
  -- Combine the two whiskered `SA₁`/`B`-side factors on the RHS into a single `tensorHom`.
  rw [reassoc_of% MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.comp_id, Category.id_comp, eqToHom_trans_assoc]
  -- Expose the common `B`-bridge whiskered prefix on both sides and fold in the finite-group
  -- Tate δ-Leibniz `key`, reconciling the `(i-1)+1` vs `i` first-variable degree cast via
  -- `tateCup_degCast_left`.
  have hδ :
      MonoidalCategory.tensorHom
          (TateCohomology.δ hSAWe (i - 1) ≫
            eqToHom (show
                tateCohomology (Rep.quotientToInvariants SA.X₁ (W : Subgroup G)) ((i - 1) + 1)
                  = tateCohomology (Rep.quotientToInvariants SA.X₁ (W : Subgroup G)) i by
                rw [show (i - 1) + 1 = i from by ring]))
          ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B (W : Subgroup G))
              m.toNat).inv ≫
            eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)]))
      = MonoidalCategory.tensorHom
            (𝟙 (tateCohomology (Rep.quotientToInvariants SA.X₃ (W : Subgroup G)) (i - 1)))
            ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants B (W : Subgroup G))
                m.toNat).inv ≫
              eqToHom (by rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m)])) ≫
          MonoidalCategory.tensorHom
            (TateCohomology.δ hSAWe (i - 1) ≫
              eqToHom (show
                  tateCohomology (Rep.quotientToInvariants SA.X₁ (W : Subgroup G)) ((i - 1) + 1)
                    = tateCohomology (Rep.quotientToInvariants SA.X₁ (W : Subgroup G)) i by
                  rw [show (i - 1) + 1 = i from by ring]))
            (𝟙 (tateCohomology (Rep.quotientToInvariants B (W : Subgroup G)) m)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [hδ]
  simp only [Category.assoc]
  -- On the RHS split off the first-variable degree cast `eqSA = tateDegCast … ((i-1)+1 = i)`
  -- and push it past `tateCup₁` via `tateCup_degCast_left`.
  have hcast :
      MonoidalCategory.tensorHom
          (TateCohomology.δ hSAWe (i - 1) ≫
            eqToHom (show
                tateCohomology (Rep.quotientToInvariants SA.X₁ (W : Subgroup G)) ((i - 1) + 1)
                  = tateCohomology (Rep.quotientToInvariants SA.X₁ (W : Subgroup G)) i by
                rw [show (i - 1) + 1 = i from by ring]))
          (𝟙 (tateCohomology (Rep.quotientToInvariants B (W : Subgroup G)) m))
      = MonoidalCategory.tensorHom (TateCohomology.δ hSAWe (i - 1))
            (𝟙 (tateCohomology (Rep.quotientToInvariants B (W : Subgroup G)) m)) ≫
          MonoidalCategory.tensorHom
            (tateDegCast (Rep.quotientToInvariants SA.X₁ (W : Subgroup G))
              (show (i - 1) + 1 = i from by ring))
            (𝟙 (tateCohomology (Rep.quotientToInvariants B (W : Subgroup G)) m)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, tateDegCast]
  rw [hcast]
  simp only [Category.assoc]
  rw [reassoc_of% (tateCup_degCast_left (Rep.quotientToInvariants SA.X₁ (W : Subgroup G))
      (Rep.quotientToInvariants B (W : Subgroup G))
          (Rep.quotientToInvariants SC.X₁ (W : Subgroup G))
      (tensorCoeff SA.X₁ B (W : Subgroup G) ≫ fixedRepMap (SA.X₁ ⊗ B) SC.X₁ φ' (W : Subgroup G))
      (show (i - 1) + 1 = i from by ring) m)]
  -- Now fold in `key` (which lives at first-slot degree `(i-1)+1`) on the RHS.  Restate it in
  -- the `Rep.quotientToInvariants`-object form produced by the `profiniteLayerCup` unfolds
  -- (definitionally equal to `key`'s `S.map QTI` objects; bridged under `respectTransparency
  -- false`).
  have keyF :
      MonoidalCategory.tensorHom (TateCohomology.δ hSAWe (i - 1))
          (𝟙 (tateCohomology (Rep.quotientToInvariants B (W : Subgroup G)) m)) ≫
        tateCup (Rep.quotientToInvariants SA.X₁ (W : Subgroup G))
            (Rep.quotientToInvariants B (W : Subgroup G))
            (Rep.quotientToInvariants SC.X₁ (W : Subgroup G))
            (tensorCoeff SA.X₁ B (W : Subgroup G) ≫
              fixedRepMap (SA.X₁ ⊗ B) SC.X₁ φ' (W : Subgroup G)) ((i - 1) + 1) m
      = tateCup (Rep.quotientToInvariants SA.X₃ (W : Subgroup G))
          (Rep.quotientToInvariants B (W : Subgroup G))
            (Rep.quotientToInvariants SC.X₃ (W : Subgroup G))
            (tensorCoeff SA.X₃ B (W : Subgroup G) ≫
              fixedRepMap (SA.X₃ ⊗ B) SC.X₃ φ'' (W : Subgroup G)) (i - 1) m ≫
          TateCohomology.δ hSCWe ((i - 1) + m) ≫
            eqToHom (show
                tateCohomology (Rep.quotientToInvariants SC.X₁ (W : Subgroup G)) (((i - 1) + m) + 1)
                  = tateCohomology (Rep.quotientToInvariants SC.X₁ (W : Subgroup G))
                      (((i - 1) + 1) + m) by
              rw [show ((i - 1) + m) + 1 = ((i - 1) + 1) + m from by ring]) :=
    key
  rw [reassoc_of% keyF]
  -- Both sides are now `tensorHom (𝟙 A₃) bridge ≫ tateCup₃ ≫ tateδ_SC ≫ (eqToHom)`; the
  -- residual differs only by a composite of degree-cast `eqToHom`s on `Rep.quotientToInvariants
  -- SC.X₁ W`.
  simp only [tateDegCast, eqToHom_trans_assoc]

-- `respectTransparency false`: the two-sided assembly composes the `profiniteLayerCup` unfolds,
-- the finite-layer-connecting↔`tateδ` bridge and the finite two-sided
-- `CFT.Cup.tateCup_delta_both` across the finite-layer defeq boundary
-- (`Rep.quotientToInvariants S.Xⱼ W` vs `(S.map (quotientToInvariantsFunctor W)).Xⱼ`, as in
-- `profiniteLayerCup_delta_snd`/`_fst`).
omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Single-layer finite two-sided Tate δ-Leibniz for `profiniteLayerCup`**
(`cup:delta-both-tate`(a), neg/pos regime `m ≤ 0`, at one trivializing layer `W`).

The regime is `m ≤ 0` (so `q = 2 - m ≥ 2`, `q - 1 ≥ 1`): the `S` factor of the right
cup is the Tate connecting map `tateδ` at degree `m ≤ 0` (negative for `m < 0`, the
`Ĥ⁰ → H¹` *seam* at `m = 0`) and the `T` factor of the left cup is the positive layer
connecting map at degree `q - 1 ≥ 1`.  `hmreg` is not used in the proof (the finite
driver `CFT.Cup.tateCup_delta_both` holds for arbitrary bidegrees); it records the
regime and keeps `q - 1 ≥ 1` so the positive `T`-factor bridge applies.

The finite-layer (L2) bridge feeding the neg/pos regime combinator
`profiniteCup_delta_both_neg_pos` (`profinite-cup-9-1-1`).  Unlike the one-sided
`profiniteLayerCup_delta_snd`/`_fst`, this is the *two-sided* δ-Leibniz: δ on the
`S` factor of the right cup (negative, `tateδ` of the layer SES at degree `m ≤ -1`)
and δ on the `T` factor of the left cup (positive, the layer connecting map
`finiteLayerConnectingNatTrans … (q-1)`), coupled by the sign `(-1)^{|m|}`.  Proved
from the sorry-free finite two-sided `CFT.Cup.tateCup_delta_both` applied to the
layer sequences `S.map (quotientToInvariantsFunctor W)` / `T.map …` on `G/W`,
unfolding both `profiniteLayerCup`s and bridging the positive `T` connecting map
to `tateδ` through `finiteLayerConnecting_isoGroupCohomology`. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a) (finite-layer two-sided δ-Leibniz, m ≤ -1)
-- Length (~200 lines; Edison's three questions). Necessary: the finite two-sided δ-Leibniz
-- `CFT.Cup.tateCup_delta_both` lives on the Tate cohomology of the layer sequences, this statement
-- on the profinite-layer shapes (`profiniteLayerCup`, `finiteLayerConnectingNatTrans`,
-- `groupCohomology` with `toNat` degrees), so the proof is one application of `key` between two
-- object bridges (`hgoal1`, `hgoal2`). Extracted: the three pairing squares
-- (`layer_pairing_squares`, shared with `profiniteLayerCup_delta_both_pos_neg`); the
-- `profiniteLayerCup` unfolds are `rw`s. What remains is degree-cast bookkeeping: the construction
-- to fix is `profiniteLayerCup`, whose type bakes in `toNat` casts; a degree-cast naturality API
-- for it would shorten `hgoal2`. Not circular.
private lemma profiniteLayerCup_delta_both
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact)
    (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C)
    (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (hann : MonoidalCategory.tensorHom S.f T.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (US UT : OpenNormalSubgroup G)
    (hS₁ : IsFixedBy S.X₁ (US : Subgroup G)) (hS₂ : IsFixedBy S.X₂ (US : Subgroup G))
    (hS₃ : IsFixedBy S.X₃ (US : Subgroup G))
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hmreg : m ≤ 0)
    (W : OpenNormalSubgroup G) (hWS : W ≤ US) (hWT : W ≤ UT) :
    (MonoidalCategory.tensorHom
          (TateCohomology.δ (layerShortExact S hS US hS₁ hS₂ hS₃ W hWS) m)
          (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat)) ≫
        profiniteLayerCup S.X₁ T.X₃ C φ_right (m + 1) (q - 1) (by omega) (by omega) W ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show (m + 1) + (q - 1) = m + q by ring)) :
        tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m ⊗
            groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      + ((-1 : ℤ) ^ m.natAbs) •
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m))
              ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)).app
                  (Opposite.op ⟨W, hWT⟩) ≫
                eqToHom (congrArg
                  (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                      d.toNat)
                  (show (q - 1) + 1 = q by ring))) ≫
            profiniteLayerCup S.X₃ T.X₁ C φ_left m q (by omega) (by omega) W :
        tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m ⊗
            groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      = 0 := by
  have : NeZero (q - 1).toNat := ⟨by omega⟩
  have : NeZero q.toNat := ⟨by omega⟩
  have : NeZero (m + q).toNat := ⟨by omega⟩
  have : NeZero ((m + 1) + (q - 1)).toNat := ⟨by omega⟩
  have : NeZero ((q - 1) + 1).toNat := ⟨by omega⟩
  have : (W : Subgroup G).Normal := W.isNormal'
  have hSWe := layerShortExact S hS US hS₁ hS₂ hS₃ W hWS
  have hTWe := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT
  -- Finite-layer coefficient pairing squares for the two-sided finite δ-Leibniz.
  obtain ⟨hann_fin, hleft_fin, hright_fin⟩ :=
    layer_pairing_squares hann hleft hright (W : Subgroup G)
  -- The sorry-free finite two-sided δ-Leibniz on `G/W` (`CFT.Cup.tateCup_delta_both`).
  have key := CFT.Cup.tateCup_delta_both hSWe hTWe (Rep.quotientToInvariants C (W : Subgroup G))
    (tensorCoeff S.X₂ T.X₂ (W : Subgroup G) ≫ fixedRepMap (S.X₂ ⊗ T.X₂) C φ (W : Subgroup G))
    (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫ fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G))
    (tensorCoeff S.X₁ T.X₃ (W : Subgroup G) ≫ fixedRepMap (S.X₁ ⊗ T.X₃) C φ_right (W : Subgroup G))
    hann_fin hleft_fin hright_fin m (q - 1)
  -- Pre/post-composition bridging the profinite-layer shape to the finite `key`:
  -- `preT` converts the shared `T.X₃` input factor `H → Ĥ` (comparison iso);
  -- `postC` converts the `C` output factor `Ĥ → H` and reconciles the degree cast.
  set preT := MonoidalCategory.tensorHom
      (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m))
      ((CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₃
          (W : Subgroup G))
            (q - 1).toNat).inv ≫
        eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)))
          (Int.toNat_of_nonneg (show (0 : ℤ) ≤ q - 1 by omega)))) with hpreT
  set postC := eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
        (show m + ((q - 1) + 1) = ((m + q).toNat : ℤ) by
          rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ m + q by omega)]; ring)) ≫
      (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C
          (W : Subgroup G))
        (m + q).toNat).hom with hpostC
  have hgoal1 :
      MonoidalCategory.tensorHom
          (TateCohomology.δ (layerShortExact S hS US hS₁ hS₂ hS₃ W hWS) m)
          (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat)) ≫
        profiniteLayerCup S.X₁ T.X₃ C φ_right (m + 1) (q - 1) (by omega) (by omega) W ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show (m + 1) + (q - 1) = m + q by ring))
      = preT ≫
          (MonoidalCategory.tensorHom (TateCohomology.δ hSWe m)
              (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1))) ≫
            tateCup (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff S.X₁ T.X₃ (W : Subgroup G) ≫
                  fixedRepMap (S.X₁ ⊗ T.X₃) C φ_right (W : Subgroup G)) (m + 1) (q - 1) ≫
              eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
                (show (m + 1) + (q - 1) = m + ((q - 1) + 1) by ring))) ≫
          postC := by
    -- Object bridge (no δ-Leibniz content): unfold `profiniteLayerCup` (`rfl`), fold
    -- the leading `tensorHom` interchange (both sides collapse to
    -- `tateδ ⊗ (iso₃.inv ≫ eqToHom)`), then reconcile the trailing degree-cast
    -- `eqToHom`s and the comparison-iso label `((m+1)+(q-1)).toNat` vs `(m+q).toNat`.
    rw [profiniteLayerCup, hpreT, hpostC]
    -- Fold the two leading `tensorHom`s on each side to `tateδ ⊗ (iso₃.inv ≫ eqToHom)`.
    simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    simp only [Category.assoc]
    -- Peel the shared leading `tensorHom` and the shared `tateCup`.
    congr 1
    congr 1
    -- Residual: `eqB ≫ isoC'.hom ≫ eqFinal = eqCast ≫ eqPostC1 ≫ isoC.hom`, pure degree
    -- bookkeeping.  Recast the trailing `groupCohomology` degree-cast into the canonical
    -- `congrArg (groupCohomology …)` shape so the comparison-iso naturality lemma fires.
    rw [show eqToHom (congrArg
              (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
              (show (m + 1) + (q - 1) = m + q by ring))
          = eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
              (show ((m + 1) + (q - 1)).toNat = (m + q).toNat by omega)) from rfl,
      isoGroupCohomology_hom_eqToHom_congr (Rep.quotientToInvariants C (W : Subgroup G))
        (show ((m + 1) + (q - 1)).toNat = (m + q).toNat by omega)]
    simp only [eqToHom_trans_assoc]
  have hgoal2 :
      MonoidalCategory.tensorHom
          (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m))
          ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)).app
              (Opposite.op ⟨W, hWT⟩) ≫
            eqToHom (congrArg
              (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                  d.toNat)
              (show (q - 1) + 1 = q by ring))) ≫
          profiniteLayerCup S.X₃ T.X₁ C φ_left m q (by omega) (by omega) W
      = preT ≫
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m))
              (TateCohomology.δ hTWe (q - 1)) ≫
            tateCup (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫
                  fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G)) m ((q - 1) + 1)) ≫
          postC := by
    have hn : (1 : ℤ) ≤ q - 1 := by omega
    -- Unfold the finite-layer cup (`profiniteLayerCup`) to the `tensorHom ≫ tateCup ≫
    -- eqToHom ≫ isoGC.hom` normal form.
    -- Connecting-map ↔ Tate-δ bridge on the (positive) `T` factor, solved for the
    -- layer connecting map.
    have brT := finiteLayerConnecting_isoGroupCohomology T hT UT hT₁ hT₂ hT₃ (q - 1) hn W hWT
    have appT_eq :
        (finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)).app
              (Opposite.op ⟨W, hWT⟩)
          = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
              (q - 1).toNat).inv ≫
              eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)))
                (Int.toNat_of_nonneg (show (0 : ℤ) ≤ q - 1 by omega))) ≫
                TateCohomology.δ hTWe (q - 1) ≫
                  eqToHom (show tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                        ((q - 1) + 1)
                      = tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                          ((((q - 1) + 1).toNat : ℤ)) by
                    rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ (q - 1) + 1 by omega)]) ≫
                    (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₁
                        (W : Subgroup G))
                      ((q - 1) + 1).toNat).hom := by
      rw [Iso.eq_inv_comp, ← brT]
      simp only [eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    rw [profiniteLayerCup, hpreT, hpostC, appT_eq]
    simp only [MonoidalCategory.id_tensorHom]
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc]
    rw [show (eqToHom (congrArg
              (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                  d.toNat)
              (show (q - 1) + 1 = q by ring)))
          = eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
              (show ((q - 1) + 1).toNat = q.toNat by omega)) from rfl]
    rw [reassoc_of%
        (isoGroupCohomology_hom_eqToHom_congr (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
        (show ((q - 1) + 1).toNat = q.toNat by omega))]
    simp only [Iso.hom_inv_id_assoc, eqToHom_trans]
    -- Residual: the shared `iso₃T.inv ≫ eqToHom ≫ tateδ` prefix, then the second-slot
    -- degree cast `(q-1)+1 = q` pushed across `tateCup` (`tateCup_degCast_right`) and
    -- absorbed into the `C`-side degree cast.
    have he : (q - 1) + 1 = q := by omega
    have hmove := tateCup_degCast_right (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
      (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) (Rep.quotientToInvariants C (W : Subgroup G))
      (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫
        fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G)) m he
    have hfin :
        (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m) ◁
              tateDegCast (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) he ≫
            tateCup (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫
                  fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G)) m q ≫
              eqToHom (show tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q)
                  = tateCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                      ((m + q).toNat : ℤ) by
                rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + q)]) ≫
                (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                    (m + q).toNat).hom
          = tateCup (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
              (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff S.X₃ T.X₁ (W : Subgroup G) ≫
                  fixedRepMap (S.X₃ ⊗ T.X₁) C φ_left (W : Subgroup G)) m ((q - 1) + 1) ≫
              eqToHom (show tateCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                    (m + ((q - 1) + 1))
                  = tateCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                      ((m + q).toNat : ℤ) by
                  rw [show m + ((q - 1) + 1) = m + q by ring,
                    Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + q)]) ≫
                (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                    (m + q).toNat).hom := by
      rw [← MonoidalCategory.id_tensorHom, reassoc_of% hmove]
      simp only [tateDegCast, eqToHom_trans_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact congrArg (fun z => _ ≫ z) (congrArg (fun z => _ ≫ z)
      (congrArg (fun z => _ ≫ z) hfin))
  -- Transport `key` through the pre/post-composition and assemble, working pointwise
  -- on the underlying `ℤ`-linear maps so the two definitionally-compatible scalar
  -- actions (the `Linear ℤ` action of the goal vs. `ModuleCat.instSMulHom` of `key`)
  -- both normalise to the canonical `ℤ`-module action.
  have keyPC := congrArg (fun f => preT ≫ f ≫ postC) key
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    Limits.comp_zero, Limits.zero_comp] at keyPC
  rw [hgoal1, hgoal2]
  rw [← Linear.comp_smul, ← Linear.smul_comp]
  -- The only residual gap is the placement-matched scalar action: the goal's `Linear ℤ`
  -- action vs. the `ModuleCat.instSMulHom` action of `key`.  Both are the canonical
  -- ℤ-module action (`int_smul_eq_zsmul`); objects match up to the
  -- `Rep.quotientToInvariants`/layer defeq.
  convert keyPC using 2
  · -- First summand: endpoints agree up to reassociation and the
    -- `Rep.quotientToInvariants`/layer defeq.
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  · -- Second summand: reconcile the two ℤ-scalar actions pointwise.
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, LinearMap.comp_apply, LinearMap.smul_apply]
    congr 1
    exact (int_smul_eq_zsmul _ _ _).symm

-- `respectTransparency false`: the finite-layer defeq bridge to `profiniteLayerCup_delta_both`
-- (the `Ĥ = H` comparison-iso cancellation on the seam `S` factor) exceeds the default
-- `isDefEq` budget on the giant `Rep.quotientToInvariants`/layer-SES morphism types, exactly as in
-- the template it reduces to.  No transport-API route applies (finite-layer defeq boundary).
omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Single-layer finite two-sided Tate δ-Leibniz for `profiniteLayerCup`, seam/pos
regime** (`cup:delta-both-tate`(a), `Ĥ⁰ → H¹` seam, `m = 0`, so `q = 2`), at one
trivializing layer `W`.

The finite-layer (L2) bridge feeding the `m = 0` seam combinator
`profiniteCup_delta_both_seam_pos` (`profinite-cup-9-1-2`).  It is the seam-shaped
sibling of `profiniteLayerCup_delta_both`: the `S` factor of the right cup carries the
degree-`0` seam connecting map `tateδ (layer S) 0 : Ĥ⁰(S.X₃) ⟶ Ĥ¹(S.X₁)`, but — unlike
the neg/pos template, whose right cup keeps that factor in *Tate* form —
here it is post-composed with the comparison isomorphism `(Ĥ¹ ≅ H¹).hom` so the factor
lands in ordinary `groupCohomology`, exactly the shape the profinite seam peel
`tateProfiniteδSeam_peel` (`profinite-cup-9-1-5`) produces.  Accordingly the right cup
is the **both-positive** finite-layer cup `profiniteLayerCupPos S.X₁ T.X₃ C φ_right`
(bidegree `(1, 1)`), while the left cup stays the Tate-first `profiniteLayerCup S.X₃ T.X₁
C φ_left` (bidegree `(0, 2)`).  The `T` factor of the left cup carries the positive
layer connecting map `finiteLayerConnectingNatTrans T … (q-1)` at degree `q - 1 = 1`,
and the sign is `(-1)^{|m|} = 1`.

Proved by reduction to `profiniteLayerCup_delta_both` (`m ≤ 0` regime): the extra
`(Ĥ¹ ≅ H¹).hom` on the seam factor cancels against the `(Ĥ¹ ≅ H¹).inv` inside
`profiniteLayerCupPos`, collapsing the right cup back to the template's Tate-first
`profiniteLayerCup`; the left summands are literally identical. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a) (finite-layer two-sided δ-Leibniz, m = 0 seam)
private lemma profiniteLayerCup_delta_both_seam_pos
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact)
    (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C)
    (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (hann : MonoidalCategory.tensorHom S.f T.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (US UT : OpenNormalSubgroup G)
    (hS₁ : IsFixedBy S.X₁ (US : Subgroup G)) (hS₂ : IsFixedBy S.X₂ (US : Subgroup G))
    (hS₃ : IsFixedBy S.X₃ (US : Subgroup G))
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hmreg : m = 0) [NeZero (m + 1).toNat]
    (W : OpenNormalSubgroup G) (hWS : W ≤ US) (hWT : W ≤ UT) :
    (MonoidalCategory.tensorHom
          (TateCohomology.δ (layerShortExact S hS US hS₁ hS₂ hS₃ W hWS) m ≫
            eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G)))
              (show (m + 1) = ((m + 1).toNat : ℤ) by
                rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + 1)])) ≫
            (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁
                (W : Subgroup G))
              (m + 1).toNat).hom)
          (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat)) ≫
        profiniteLayerCupPos S.X₁ T.X₃ C φ_right (m + 1) (q - 1) (by omega) (by omega) W ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show (m + 1) + (q - 1) = m + q by ring)) :
        tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m ⊗
            groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      + ((-1 : ℤ) ^ m.natAbs) •
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m))
              ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)).app
                  (Opposite.op ⟨W, hWT⟩) ≫
                eqToHom (congrArg
                  (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                      d.toNat)
                  (show (q - 1) + 1 = q by ring))) ≫
            profiniteLayerCup S.X₃ T.X₁ C φ_left m q (by omega) (by omega) W :
        tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m ⊗
            groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      = 0 := by
  have : NeZero (m + 1).toNat := ⟨by omega⟩
  -- The seam factor's trailing `(Ĥ¹ ≅ H¹).hom` cancels the `(Ĥ¹ ≅ H¹).inv` inside
  -- `profiniteLayerCupPos`, collapsing the right cup to the neg/pos template shape.
  have key := profiniteLayerCup_delta_both S T hS hT C φ φ_right φ_left hann hleft hright
    US UT hS₁ hS₂ hS₃ hT₁ hT₂ hT₃ m q hmq (by omega) W hWS hWT
  -- The two second summands are literally identical; reduce to matching the first.
  refine Eq.trans ?_ key
  congr 1
  -- First summand: unfold `profiniteLayerCupPos`, fold the two leading `tensorHom`s, and
  -- cancel the comparison-iso round trip and its degree casts on the seam `S` factor.
  simp only [profiniteLayerCupPos]
  simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.comp_id]
  simp only [Category.assoc, Iso.hom_inv_id, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

-- `respectTransparency false`: mirrors the neg/pos template `profiniteLayerCup_delta_both`.
-- The proof composes `reassoc_of%` rewrites over the `Rep.quotientToInvariants`/layer-SES
-- morphism types (comparison-iso `Ĥ = H` casts, the finite-layer-connecting defeq bridge, and
-- the braiding-naturality steps for the swapped pairings), which straddle the finite-layer
-- defeq boundary.
omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Single-layer finite two-sided Tate δ-Leibniz for `profiniteLayerCup`, pos/neg
regime** (`cup:delta-both-tate`(a), `2 ≤ m`, so `q = 2 - m ≤ 0`, `q - 1 = 1 - m ≤ -1`),
at one trivializing layer `W`.

The finite-layer (L2) bridge feeding the pos/neg regime combinator
`profiniteCup_delta_both_pos_neg` (`profinite-cup-9-1-4`).  This is the **mirror** of the
neg/pos bridge `profiniteLayerCup_delta_both`, with the roles of the positive and
negative connecting maps **swapped** between the two factors:

* δ on the `S` factor of the right cup is **positive** — the layer connecting map
  `finiteLayerConnectingNatTrans S … m` (ordinary `groupCohomology.δ`, degree `m`),
  the shape produced downstream by `tateProfiniteι_comp_δPos`;
* δ on the `T` factor of the left cup is **negative** — `tateδ` of the layer SES at
  degree `q - 1 ≤ -1`, the shape produced downstream by `tateProfiniteδNeg_comp_π`.

Because both natural-order cups in this regime have a Tate (degree `≤ 0`) *second*
factor, neither is expressible in the Tate-first `profiniteLayerCup` form directly;
the finite cups here are therefore the **braided** cups `profiniteLayerCup T.Xⱼ S.Xₖ C
((β_ _ _).hom ≫ φ_·) …`, in Tate-first form — exactly what the swapped-cup
characterization `profiniteCupSwapped_graded_comm` (Basic.lean) produces when the
descent `profinite-cup-9-1-4` unfolds `cupRight`/`cupLeft`.

Proof route (deferred to `profinite-cup-9-1-4-1`): drive the sorry-free finite
two-sided `CFT.Cup.tateCup_delta_both` on the layer sequences with the SES roles
**swapped** vs the template (`SA := T`-layer carrying the negative factors, `SB :=
S`-layer; `p := q - 1`, `q_param := m`), which yields the Tate-first braided cups
automatically; the negative `T` factor is already `tateδ`, the positive `S` factor
bridges ordinary → Tate via `finiteLayerConnecting_isoGroupCohomology`.  The sign is
the native driver sign `(-1)^{|q-1|} = (-1)^{m-1}`; the descent `profinite-cup-9-1-4`
reconciles this against its coupled `(-1)^{|m|}` using the two swapped-cup
graded-commutativity signs it introduces via `profiniteCupSwapped_graded_comm`. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a) (finite-layer two-sided δ-Leibniz, m ≥ 2)
-- Length (~165 lines): the mirror of `profiniteLayerCup_delta_both` with the SES roles swapped
-- (braided pairings); same answers. Extracted: `layer_pairing_squares` (the braided hypotheses are
-- the three short `harg*` steps); remaining length is the two object bridges `hgoal1`/`hgoal2`
-- (comparison isos and `toNat` degree casts of `profiniteLayerCup`). Not circular.
private lemma profiniteLayerCup_delta_both_pos_neg
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact)
    (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C)
    (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (hann : MonoidalCategory.tensorHom S.f T.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (US UT : OpenNormalSubgroup G)
    (hS₁ : IsFixedBy S.X₁ (US : Subgroup G)) (hS₂ : IsFixedBy S.X₂ (US : Subgroup G))
    (hS₃ : IsFixedBy S.X₃ (US : Subgroup G))
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    -- `hmreg : 1 ≤ m` (widened from `2 ≤ m`, exactly as `profiniteLayerCup_delta_both`
    -- was widened from `m ≤ -1` to `m ≤ 0`): the proof never uses `hmreg`, and every
    -- omega side-condition holds down to `m = 1` (`q = 1`, `q - 1 = 0` the seam), so
    -- the seam reduction `profiniteLayerCup_delta_both_pos_seam` can consume it at `m = 1`.
    (m q : ℤ) (hmq : m + q = 2) (hmreg : 1 ≤ m)
    (W : OpenNormalSubgroup G) (hWS : W ≤ US) (hWT : W ≤ UT) :
    (MonoidalCategory.tensorHom
          (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT) (q - 1))
          (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat)) ≫
        profiniteLayerCup T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left)
            ((q - 1) + 1) m (by omega) (by omega) W ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show ((q - 1) + 1) + m = m + q by ring)) :
        tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1) ⊗
            groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      + ((-1 : ℤ) ^ (q - 1).natAbs) •
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1)))
              ((finiteLayerConnectingNatTrans S hS US hS₁ hS₂ hS₃ m (by omega)).app
                  (Opposite.op ⟨W, hWS⟩)) ≫
            profiniteLayerCup T.X₃ S.X₁ C ((β_ T.X₃ S.X₁).hom ≫ φ_right)
                (q - 1) (m + 1) (by omega) (by omega) W ≫
              eqToHom (congrArg
                (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
                (show (q - 1) + (m + 1) = m + q by ring)) :
        tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1) ⊗
            groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      = 0 := by
  have : NeZero m.toNat := ⟨by omega⟩
  have : NeZero (m + 1).toNat := ⟨by omega⟩
  have : NeZero (m + q).toNat := ⟨by omega⟩
  have : NeZero (((q - 1) + 1) + m).toNat := ⟨by omega⟩
  have : NeZero ((q - 1) + (m + 1)).toNat := ⟨by omega⟩
  have : (W : Subgroup G).Normal := W.isNormal'
  have hSWe := layerShortExact S hS US hS₁ hS₂ hS₃ W hWS
  have hTWe := layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT
  -- The finite-layer coefficient pairings for the SWAPPED driver (`SA := T`, `SB := S`),
  -- braided so the profinite descent's swapped cups appear in Tate-first form.
  -- Each square threads `braiding_naturality` to move the braid past the `S`/`T` maps so
  -- the original (unbraided) hypotheses `hann`/`hleft`/`hright` apply.
  have hargann' :
      MonoidalCategory.tensorHom T.f S.f ≫ ((β_ T.X₂ S.X₂).hom ≫ φ) = 0 := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc, hann,
      Limits.comp_zero]
  have hargleft :
      MonoidalCategory.tensorHom (𝟙 T.X₂) S.f ≫ ((β_ T.X₂ S.X₂).hom ≫ φ)
        = MonoidalCategory.tensorHom T.g (𝟙 S.X₁) ≫ ((β_ T.X₃ S.X₁).hom ≫ φ_right) := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc, hright,
      ← Category.assoc (MonoidalCategory.tensorHom T.g (𝟙 S.X₁)),
      BraidedCategory.braiding_naturality, Category.assoc]
  have hargright :
      MonoidalCategory.tensorHom T.f (𝟙 S.X₂) ≫ ((β_ T.X₂ S.X₂).hom ≫ φ)
        = MonoidalCategory.tensorHom (𝟙 T.X₁) S.g ≫ ((β_ T.X₁ S.X₃).hom ≫ φ_left) := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc, hleft,
      ← Category.assoc (MonoidalCategory.tensorHom (𝟙 T.X₁) S.g),
      BraidedCategory.braiding_naturality, Category.assoc]
  obtain ⟨hann_fin, hleft_fin, hright_fin⟩ :=
    layer_pairing_squares hargann' hargleft hargright (W : Subgroup G)
  -- The sorry-free finite two-sided δ-Leibniz on `G/W`, driven with the SES roles
  -- SWAPPED (`SA := T`-layer carrying the negative factors, `SB := S`-layer;
  -- `p := q - 1`, `q_param := m`), yielding the braided Tate-first cups automatically.
  have key := CFT.Cup.tateCup_delta_both hTWe hSWe (Rep.quotientToInvariants C (W : Subgroup G))
    (tensorCoeff T.X₂ S.X₂ (W : Subgroup G) ≫
      fixedRepMap (T.X₂ ⊗ S.X₂) C ((β_ T.X₂ S.X₂).hom ≫ φ) (W : Subgroup G))
    (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
      fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G))
    (tensorCoeff T.X₁ S.X₃ (W : Subgroup G) ≫
      fixedRepMap (T.X₁ ⊗ S.X₃) C ((β_ T.X₁ S.X₃).hom ≫ φ_left) (W : Subgroup G))
    hann_fin hleft_fin hright_fin (q - 1) m
  -- Pre/post-composition bridging the profinite-layer shape to the finite `key`:
  -- `preS` converts the shared `S.X₃` input factor (positive, `H = Ĥ`); `postC`
  -- converts the `C` output factor and reconciles the degree cast.
  set preS := MonoidalCategory.tensorHom
      (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1)))
      ((CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₃
          (W : Subgroup G))
            m.toNat).inv ≫
        eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)))
          (Int.toNat_of_nonneg (show (0 : ℤ) ≤ m by omega)))) with hpreS
  set postC := eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
        (show (q - 1) + (m + 1) = ((m + q).toNat : ℤ) by
          rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ m + q by omega)]; ring)) ≫
      (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants C
          (W : Subgroup G))
        (m + q).toNat).hom with hpostC
  have hgoal1 :
      MonoidalCategory.tensorHom
          (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT) (q - 1))
          (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat)) ≫
        profiniteLayerCup T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left)
            ((q - 1) + 1) m (by omega) (by omega) W ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show ((q - 1) + 1) + m = m + q by ring))
      = preS ≫
          (MonoidalCategory.tensorHom
              (TateCohomology.δ hTWe (q - 1))
              (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m)) ≫
            tateCup (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff T.X₁ S.X₃ (W : Subgroup G) ≫
                  fixedRepMap (T.X₁ ⊗ S.X₃) C ((β_ T.X₁ S.X₃).hom ≫ φ_left) (W : Subgroup G))
                ((q - 1) + 1) m ≫
              eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
                (show ((q - 1) + 1) + m = (q - 1) + (m + 1) by ring))) ≫
          postC := by
    rw [profiniteLayerCup, hpreS, hpostC]
    simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    simp only [Category.assoc]
    congr 1
    congr 1
    rw [show eqToHom (congrArg
              (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
              (show ((q - 1) + 1) + m = m + q by ring))
          = eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
              (show (((q - 1) + 1) + m).toNat = (m + q).toNat by omega)) from rfl,
      isoGroupCohomology_hom_eqToHom_congr (Rep.quotientToInvariants C (W : Subgroup G))
        (show (((q - 1) + 1) + m).toNat = (m + q).toNat by omega)]
    simp only [eqToHom_trans_assoc]
  have hgoal2 :
      MonoidalCategory.tensorHom
          (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1)))
          ((finiteLayerConnectingNatTrans S hS US hS₁ hS₂ hS₃ m (by omega)).app
              (Opposite.op ⟨W, hWS⟩)) ≫
        profiniteLayerCup T.X₃ S.X₁ C ((β_ T.X₃ S.X₁).hom ≫ φ_right)
            (q - 1) (m + 1) (by omega) (by omega) W ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show (q - 1) + (m + 1) = m + q by ring))
      = preS ≫
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1)))
              (TateCohomology.δ hSWe m) ≫
            tateCup (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                (Rep.quotientToInvariants C (W : Subgroup G))
                (tensorCoeff T.X₃ S.X₁ (W : Subgroup G) ≫
                  fixedRepMap (T.X₃ ⊗ S.X₁) C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (W : Subgroup G))
                (q - 1) (m + 1)) ≫
          postC := by
    have brS := finiteLayerConnecting_isoGroupCohomology S hS US hS₁ hS₂ hS₃ m
      (by omega : (1 : ℤ) ≤ m) W hWS
    have appS_eq :
        (finiteLayerConnectingNatTrans S hS US hS₁ hS₂ hS₃ m (by omega)).app
              (Opposite.op ⟨W, hWS⟩)
          = (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
              m.toNat).inv ≫
              eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)))
                (Int.toNat_of_nonneg (show (0 : ℤ) ≤ m by omega))) ≫
                TateCohomology.δ hSWe m ≫
                  eqToHom (show tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                        (m + 1)
                      = tateCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
                          (((m + 1).toNat : ℤ)) by
                    rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ m + 1 by omega)]) ≫
                    (tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁
                        (W : Subgroup G))
                      (m + 1).toNat).hom := by
      rw [Iso.eq_inv_comp, ← brS]
      simp only [eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    rw [profiniteLayerCup, hpreS, hpostC, appS_eq]
    simp only [MonoidalCategory.id_tensorHom]
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc]
    simp only [Iso.hom_inv_id_assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
    -- Reconcile the `C`-side comparison iso label `((q-1)+(m+1)).toNat` vs `(m+q).toNat`.
    rw [show eqToHom (congrArg
              (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
              (show (q - 1) + (m + 1) = m + q by ring))
          = eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)))
              (show ((q - 1) + (m + 1)).toNat = (m + q).toNat by omega)) from rfl,
      isoGroupCohomology_hom_eqToHom_congr (Rep.quotientToInvariants C (W : Subgroup G))
        (show ((q - 1) + (m + 1)).toNat = (m + q).toNat by omega)]
    simp only [eqToHom_trans_assoc]
  -- Transport `key` through the pre/post-composition and assemble.
  have keyPC := congrArg (fun f => preS ≫ f ≫ postC) key
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    Limits.comp_zero, Limits.zero_comp] at keyPC
  rw [hgoal1, hgoal2]
  rw [← Linear.comp_smul, ← Linear.smul_comp]
  convert keyPC using 2
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, LinearMap.comp_apply, LinearMap.smul_apply]
    congr 1
    exact (int_smul_eq_zsmul _ _ _).symm

-- `respectTransparency false`: the finite-layer defeq bridge to
-- `profiniteLayerCup_delta_both_pos_neg` (the `Ĥ = H` comparison-iso cancellation on the
-- seam `T` factor) exceeds the default `isDefEq` budget on the giant
-- `Rep.quotientToInvariants`/layer-SES morphism types, exactly as in the mirror
-- `profiniteLayerCup_delta_both_seam_pos`. No transport-API route applies (finite-layer defeq
-- boundary).
omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Single-layer finite two-sided Tate δ-Leibniz for `profiniteLayerCup`, pos/seam
regime** (`cup:delta-both-tate`(a), `Ĥ⁰ → H¹` seam on the `T` factor, `m = 1`, so `q = 1`),
at one trivializing layer `W`.

The finite-layer (L2) bridge feeding the `m = 1` seam combinator
`profiniteCup_delta_both_pos_seam` (`profinite-cup-9-1-3`).  It is the **mirror** of the
`m = 0` seam bridge `profiniteLayerCup_delta_both_seam_pos` with the roles of `S` and `T`
swapped, in the braided Tate-first form of the pos/neg template
`profiniteLayerCup_delta_both_pos_neg`:

* the `S` factor of the right cup carries the **positive** layer connecting map
  `finiteLayerConnectingNatTrans S … m` at degree `m = 1` (shape of
  `tateProfiniteι_comp_δPos`), kept in ordinary form as in the template;
* the `T` factor of the left cup carries the degree-`0` **seam** connecting map
  `tateδ (layer T) (q-1) : Ĥ⁰(T.X₃) ⟶ Ĥ¹(T.X₁)` — but, unlike the template whose left cup
  keeps that factor in *Tate* form — here it is post-composed with the comparison
  isomorphism `(Ĥ¹ ≅ H¹).hom` so the factor lands in ordinary `groupCohomology`, exactly
  the shape the profinite seam peel `tateProfiniteδSeam_peel` (`profinite-cup-9-1-5`)
  produces on the `T` factor.  Accordingly the left cup is the **both-positive**
  braided finite-layer cup `profiniteLayerCupPos T.X₁ S.X₃ C ((β_ _ _).hom ≫ φ_left)`
  (bidegree `((q-1)+1, m) = (1, 1)`), while the right cup stays the Tate-first braided
  `profiniteLayerCup T.X₃ S.X₁ C ((β_ _ _).hom ≫ φ_right)` (bidegree `(q-1, m+1) = (0, 2)`).

Proved by reduction to `profiniteLayerCup_delta_both_pos_neg` (`1 ≤ m` regime, widened
from `2 ≤ m` precisely for this reduction): the extra `(Ĥ¹ ≅ H¹).hom` on the seam `T`
factor cancels against the `(Ĥ¹ ≅ H¹).inv` inside `profiniteLayerCupPos`, collapsing the
left cup back to the template's Tate-first `profiniteLayerCup`; the right summands are
literally identical. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a) (finite-layer two-sided δ-Leibniz, m = 1 seam)
private lemma profiniteLayerCup_delta_both_pos_seam
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact)
    (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C)
    (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (hann : MonoidalCategory.tensorHom S.f T.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (US UT : OpenNormalSubgroup G)
    (hS₁ : IsFixedBy S.X₁ (US : Subgroup G)) (hS₂ : IsFixedBy S.X₂ (US : Subgroup G))
    (hS₃ : IsFixedBy S.X₃ (US : Subgroup G))
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hmreg : m = 1) [NeZero ((q - 1) + 1).toNat]
    (W : OpenNormalSubgroup G) (hWS : W ≤ US) (hWT : W ≤ UT) :
    (MonoidalCategory.tensorHom
          (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT) (q - 1) ≫
            eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
              (show ((q - 1) + 1) = ((((q - 1) + 1).toNat) : ℤ) by
                rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ (q - 1) + 1)])) ≫
            (CFT.Foundations.tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants T.X₁
                (W : Subgroup G))
              ((q - 1) + 1).toNat).hom)
          (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat)) ≫
        profiniteLayerCupPos T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left)
            ((q - 1) + 1) m (by omega) (by omega) W ≫
          eqToHom (congrArg
            (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show ((q - 1) + 1) + m = m + q by ring)) :
        tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1) ⊗
            groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      + ((-1 : ℤ) ^ (q - 1).natAbs) •
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1)))
              ((finiteLayerConnectingNatTrans S hS US hS₁ hS₂ hS₃ m (by omega)).app
                  (Opposite.op ⟨W, hWS⟩)) ≫
            profiniteLayerCup T.X₃ S.X₁ C ((β_ T.X₃ S.X₁).hom ≫ φ_right)
                (q - 1) (m + 1) (by omega) (by omega) W ≫
              eqToHom (congrArg
                (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
                (show (q - 1) + (m + 1) = m + q by ring)) :
        tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1) ⊗
            groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat ⟶
          groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) (m + q).toNat)
      = 0 := by
  have : NeZero ((q - 1) + 1).toNat := ⟨by omega⟩
  -- The seam factor's trailing `(Ĥ¹ ≅ H¹).hom` cancels the `(Ĥ¹ ≅ H¹).inv` inside
  -- `profiniteLayerCupPos`, collapsing the left cup to the pos/neg template shape.
  have key := profiniteLayerCup_delta_both_pos_neg S T hS hT C φ φ_right φ_left hann hleft hright
    US UT hS₁ hS₂ hS₃ hT₁ hT₂ hT₃ m q hmq (by omega) W hWS hWT
  -- The two second summands are literally identical; reduce to matching the first.
  refine Eq.trans ?_ key
  congr 1
  -- First summand: unfold `profiniteLayerCupPos`, fold the two leading `tensorHom`s, and
  -- cancel the comparison-iso round trip and its degree casts on the seam `T` factor.
  simp only [profiniteLayerCupPos]
  simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.comp_id]
  simp only [Category.assoc, Iso.hom_inv_id, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

-- `respectTransparency false`: the L1 colimit-peel and finite-layer-connecting bridges
-- straddle the colimit/limit ↔ finite-layer defeq boundary.
set_option backward.isDefEq.respectTransparency false in
/-- **`prop:profinite-cup-compat` (iv), first-variable SES — f.g. branch**
(`q = i + m + 1 ≥ 2`).

Let `SA : 0 → A' → A → A'' → 0` be a short exact sequence of discrete `G`-modules,
inducing `SC : 0 → C' → C → C'' → 0` via the pairing with `B`. When `A, A', A''`
are finitely generated (finite-layer finiteness) the first-variable connecting map
`δ : Ĥ^{i-1}(G, A'') ⟶ Ĥⁱ(G, A')` is the finitely-generated Tate sequence
(`profinite-cohom:tate-les`, `tateProfiniteδNeg` at degree `i - 1 ≤ -1`). Then for
`x'' ∈ Ĥ^{i-1}(G, A'')` and `y ∈ Hᵐ(G, B)` (`m ≥ 1`, inner cup landing in degree
`(i-1)+m = q-1 ≥ 1`),

  `δ(x'' ∪ y) = (δ x'') ∪ y  ∈ H^{i+m}(G, C')`.

Here the target connecting map is the positive-degree `tateProfiniteδPos` of `SC`
and the first-variable connecting map is `tateProfiniteδNeg` of `SA`. -/
-- blueprint.tex prop:profinite-cup-compat (iv)
-- (first-variable δ-compatibility, f.g. Tate LES; q ≥ 2)
-- **Per-layer kernel** of `profiniteCup_compat_delta_fst_fg`: the same identity
-- precomposed with a single level-`U` inflation coprojection `𝟙 ⊗ tateProfiniteι B m U`
-- on the positive (`B`) factor.  This is the target of the joint-epi descent
-- (`tensor_tateProfiniteι_hom_ext`) below: since `tateProfinite B m` (m ≥ 1) is the
-- inflation colimit and `tensorLeft` preserves it, the coprojections
-- `𝟙 ⊗ tateProfiniteι B m U` are jointly epic, so the morphism-level identity
-- follows from this per-`U` form.  The remaining content (route steps 2–4 of
-- `profinite-cup-8-5-2`: deflation-thread representation of the negative Tate
-- class, application of the level-`W` chain-Leibniz core `deflLayer_chainLeibniz_left`,
-- and the `W → limit` passage) is deferred to `profinite-cup-8-5-2-1`.
-- **Fine-level kernel** of `profiniteCup_compat_delta_fst_fg_perU`: the same
-- per-`U` identity, but with `U` assumed to trivialize *both* short exact
-- sequences (`U ≤ UA` and `U ≤ UC`).  At such a trivializing level the two
-- profinite connecting-map peels apply directly — `tateProfiniteι_comp_δPos`
-- needs `U ≤ UC`, and `tateProfiniteδNeg_comp_π` reads off at levels `≤ UA` —
-- so this is the level at which route steps 2–4 (deflation-thread representation
-- of the negative Tate class, the level-`W` chain-Leibniz core
-- `deflLayer_chainLeibniz_left`, and the `W → limit` passage) are carried out.
-- The general per-`U` form (`profiniteCup_compat_delta_fst_fg_perU`) is reduced
-- to this one below by refining `U` to `W = U ⊓ UA ⊓ UC` and factoring the
-- level-`U` coprojection `ι_B U` through `ι_B W` via the inflation transition.
-- Length (~60 lines): the negative peel `tateProfiniteδNeg_comp_π`, the finite-layer bridge
-- `profiniteLayerCup_delta_fst` and the degree casts; one rewrite per factor. Necessary.
theorem profiniteCup_compat_delta_fst_fg_perU_fine
    (B : Rep ℤ G) (SA SC : ShortComplex (Rep ℤ G))
    (hSA : SA.ShortExact) (hSC : SC.ShortExact)
    -- The middle pairing `φ_mid : A ⊗ B ⟶ C` inducing the target SES `SC` from `SA`
    -- (blueprint.tex prop:profinite-cup-compat (iv): the first-variable SES
    -- "inducing `0 → C' → C → C'' → 0`"); `φ'`, `φ''` are its restrictions to the SES
    -- ends, compatible with the SES maps (`hφ'`, `hφ''`).  These are the load-bearing
    -- "induced" hypothesis of the blueprint clause — without them the identity is false
    -- (`φ'` and `φ''` would be independent) — and they make the finite-layer
    -- first-variable δ-Leibniz `profiniteLayerCup_delta_fst` applicable at each layer.
    (φ_mid : SA.X₂ ⊗ B ⟶ SC.X₂)
    (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ_mid = φ' ≫ SC.f)
    (hφ'' : φ_mid ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'')
    (UA UC : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (hC₁ : IsFixedBy SC.X₁ (UC : Subgroup G)) (hC₂ : IsFixedBy SC.X₂ (UC : Subgroup G))
    (hC₃ : IsFixedBy SC.X₃ (UC : Subgroup G))
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ (i - 1) + m)
    (pairing'' : tateProfinite SA.X₃ (i - 1) ⊗ tateProfinite B m ⟶
        tateProfinite SC.X₃ ((i - 1) + m))
    (pairing' : tateProfinite SA.X₁ i ⊗ tateProfinite B m ⟶ tateProfinite SC.X₁ (i + m))
    (hpairing'' : IsProfiniteCupPairing SA.X₃ B SC.X₃ φ'' (i - 1) m (by omega) hm hq pairing'')
    (hpairing' : IsProfiniteCupPairing SA.X₁ B SC.X₁ φ' i m hi hm (by omega) pairing')
    (U : OpenNormalSubgroup G) (hUA : U ≤ UA) (hUC : U ≤ UC) :
    MonoidalCategory.tensorHom (𝟙 (tateProfinite SA.X₃ (i - 1)))
          (tateProfiniteι B m (by omega) U) ≫
        pairing'' ≫ tateProfiniteδPos SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq
          ≫ eqToHom (by rw [show ((i - 1) + m) + 1 = i + m from by ring]) =
      MonoidalCategory.tensorHom (𝟙 (tateProfinite SA.X₃ (i - 1)))
          (tateProfiniteι B m (by omega) U) ≫
        (MonoidalCategory.tensorHom
            (tateProfiniteδNeg SA hSA UA hA₁ hA₂ hA₃ (i - 1) (by omega)
              ≫ eqToHom (by rw [show (i - 1) + 1 = i from by ring]))
            (𝟙 (tateProfinite B m)) ≫ pairing') := by
  have hm' : ¬ m ≤ 0 := by omega
  have : (U : Subgroup G).Normal := U.isNormal'
  -- === LHS ===: apply the `φ''` pairing characterization at `U`, then peel the
  -- target connecting map `tateProfiniteδPos SC` with the positive colimit-peel L1
  -- (`tateProfiniteι_comp_δPos`, needs `U ≤ UC` = `hUC`).
  rw [reassoc_of% (hpairing'' U),
    reassoc_of% (tateProfiniteι_comp_δPos SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq U hUC)]
  -- === RHS ===: interchange `(𝟙 ⊗ ι_B) ≫ ((δNeg ≫ e) ⊗ 𝟙)` to expose the level-`U`
  -- coprojection on the positive factor, apply the `φ'` pairing characterization, then
  -- combine the two whiskered first-factor maps and peel the negative connecting map
  -- `tateProfiniteδNeg SA` with the limit-projection peel `tateProfiniteδNeg_comp_π`
  -- (reads off at level `≤ UA` = `hUA`).
  rw [reassoc_of% (id_tensorHom_comp_tensorHom_id
      (tateProfiniteδNeg SA hSA UA hA₁ hA₂ hA₃ (i - 1) (by omega)
        ≫ eqToHom (by rw [show (i - 1) + 1 = i from by ring]))
      (tateProfiniteι B m (by omega) U)),
    hpairing' U]
  -- Combine the two whiskered first-factor maps `((δNeg ≫ e) ⊗ 𝟙) ≫ (π ⊗ 𝟙)`.
  rw [← Category.assoc
      (MonoidalCategory.tensorHom
        (tateProfiniteδNeg SA hSA UA hA₁ hA₂ hA₃ (i - 1) (by omega)
          ≫ eqToHom (by rw [show (i - 1) + 1 = i from by ring]))
        (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat))),
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  -- Peel `(δNeg ≫ e) ≫ π_{SA.X₁ i}` into `π_{SA.X₃ (i-1)} ≫ tateδ_SA (i-1)` (with the
  -- `(i-1)+1 → i` degree cast) via the limit-projection peel.
  have hneg :
      (tateProfiniteδNeg SA hSA UA hA₁ hA₂ hA₃ (i - 1) (by omega)
            ≫ eqToHom (by rw [show (i - 1) + 1 = i from by ring])) ≫
          tateProfiniteπ SA.X₁ i (by omega) U
        = tateProfiniteπ SA.X₃ (i - 1) (by omega) U ≫
          (TateCohomology.δ
              (layerShortExact SA hSA UA hA₁ hA₂ hA₃ U (by exact_mod_cast hUA)) (i - 1)
            ≫ eqToHom (show
                tateCohomology (Rep.quotientToInvariants SA.X₁ (U : Subgroup G)) ((i - 1) + 1)
                  = tateCohomology (Rep.quotientToInvariants SA.X₁ (U : Subgroup G)) i by
                rw [show (i - 1) + 1 = i from by ring])) := by
    rw [Category.assoc,
      tateProfiniteπ_deg_cast SA.X₁ (show (i - 1) + 1 = i from by ring)
        (by omega) (by omega) U,
      ← Category.assoc,
      tateProfiniteδNeg_comp_π SA hSA UA hA₁ hA₂ hA₃ (i - 1) (by omega) ⟨U, hUA⟩,
      Category.assoc]
  rw [hneg,
    comp_tensorHom_id_fst (tateProfiniteπ SA.X₃ (i - 1) (by omega) U)
      (TateCohomology.δ
          (layerShortExact SA hSA UA hA₁ hA₂ hA₃ U (by exact_mod_cast hUA)) (i - 1)
        ≫ eqToHom (show
            tateCohomology (Rep.quotientToInvariants SA.X₁ (U : Subgroup G)) ((i - 1) + 1)
              = tateCohomology (Rep.quotientToInvariants SA.X₁ (U : Subgroup G)) i by
            rw [show (i - 1) + 1 = i from by ring]))
      (𝟙 (groupCohomology (Rep.quotientToInvariants B (U : Subgroup G)) m.toNat))]
  -- Both sides now begin with the common leading prefix `(π_{SA.X₃ (i-1)} ⊗ 𝟙)`; peel it.
  simp only [Category.assoc]
  congr 1
  -- Reconcile the `((i-1)+m)+1` vs `i+m` degree cast on the target coprojection
  -- (`tateProfiniteι_deg_cast`), then close with the finite-layer first-variable
  -- δ-Leibniz `profiniteLayerCup_delta_fst` at `W := U` (which trivializes both SESs).
  rw [tateProfiniteι_deg_cast SC.X₁
      (show ((i - 1) + m) + 1 = i + m from by ring) (by omega) (by omega) U,
    ← reassoc_of% (profiniteLayerCup_delta_fst B hSA hSC φ_mid φ' φ'' hφ' hφ'' UA UC
      hA₁ hA₂ hA₃ hC₁ hC₂ hC₃ i m hi hm hq U hUA hUC)]

theorem profiniteCup_compat_delta_fst_fg_perU
    (B : Rep ℤ G) (SA SC : ShortComplex (Rep ℤ G))
    (hSA : SA.ShortExact) (hSC : SC.ShortExact)
    (φ_mid : SA.X₂ ⊗ B ⟶ SC.X₂)
    (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ_mid = φ' ≫ SC.f)
    (hφ'' : φ_mid ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'')
    (UA UC : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (hC₁ : IsFixedBy SC.X₁ (UC : Subgroup G)) (hC₂ : IsFixedBy SC.X₂ (UC : Subgroup G))
    (hC₃ : IsFixedBy SC.X₃ (UC : Subgroup G))
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ (i - 1) + m)
    (pairing'' : tateProfinite SA.X₃ (i - 1) ⊗ tateProfinite B m ⟶
        tateProfinite SC.X₃ ((i - 1) + m))
    (pairing' : tateProfinite SA.X₁ i ⊗ tateProfinite B m ⟶ tateProfinite SC.X₁ (i + m))
    (hpairing'' : IsProfiniteCupPairing SA.X₃ B SC.X₃ φ'' (i - 1) m (by omega) hm hq pairing'')
    (hpairing' : IsProfiniteCupPairing SA.X₁ B SC.X₁ φ' i m hi hm (by omega) pairing')
    (U : OpenNormalSubgroup G) :
    MonoidalCategory.tensorHom (𝟙 (tateProfinite SA.X₃ (i - 1)))
          (tateProfiniteι B m (by omega) U) ≫
        pairing'' ≫ tateProfiniteδPos SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq
          ≫ eqToHom (by rw [show ((i - 1) + m) + 1 = i + m from by ring]) =
      MonoidalCategory.tensorHom (𝟙 (tateProfinite SA.X₃ (i - 1)))
          (tateProfiniteι B m (by omega) U) ≫
        (MonoidalCategory.tensorHom
            (tateProfiniteδNeg SA hSA UA hA₁ hA₂ hA₃ (i - 1) (by omega)
              ≫ eqToHom (by rw [show (i - 1) + 1 = i from by ring]))
            (𝟙 (tateProfinite B m)) ≫ pairing') := by
  -- **Refine to a trivializing level** `W = U ⊓ UA ⊓ UC ≤ U, UA, UC` (route step 2).
  -- `tateProfinite B m` is the inflation colimit, so the level-`U` coprojection
  -- `ι_B U` factors through `ι_B W` via the finite-layer inflation transition
  -- (`colimit.w`).  Precomposing both sides of the fine-level kernel
  -- `profiniteCup_compat_delta_fst_fg_perU_fine` (at `W`, which trivializes both
  -- SESs) with `𝟙 ⊗ inflationMap` therefore yields the general per-`U` identity.
  set W : OpenNormalSubgroup G := U ⊓ UA ⊓ UC with hWdef
  have hWU : W ≤ U := le_trans inf_le_left inf_le_left
  have hWUA : W ≤ UA := le_trans inf_le_left inf_le_right
  have hWUC : W ≤ UC := inf_le_right
  have hWUsub : (W : Subgroup G) ≤ (U : Subgroup G) := by exact_mod_cast hWU
  -- Factor `ι_B U` through `ι_B W` via the `groupCohomology`-typed inflation
  -- transition (definitionally the `finiteLayerSystem` transition map).
  have hfact : tateProfiniteι B m (by omega) U
      = inflationMap (A := B) hWUsub m.toNat ≫ tateProfiniteι B m (by omega) W := by
    rw [show inflationMap (A := B) hWUsub m.toNat
          = (finiteLayerSystem B m.toNat).map (homOfLE hWU).op from rfl,
      tateProfiniteι, tateProfiniteι]
    exact (colimit.w_assoc (finiteLayerSystem B m.toNat) (homOfLE hWU).op _).symm
  rw [hfact,
    tensorHom_comp_id_snd (𝟙 (tateProfinite SA.X₃ (i - 1)))
      (inflationMap (A := B) hWUsub m.toNat) (tateProfiniteι B m (by omega) W)]
  simp only [Category.assoc]
  rw [profiniteCup_compat_delta_fst_fg_perU_fine B SA SC hSA hSC φ_mid φ' φ'' hφ' hφ'' UA UC
    hA₁ hA₂ hA₃ hC₁ hC₂ hC₃ i m hi hm hq pairing'' pairing' hpairing'' hpairing' W hWUA hWUC]

theorem profiniteCup_compat_delta_fst_fg
    (B : Rep ℤ G) (SA SC : ShortComplex (Rep ℤ G))
    (hSA : SA.ShortExact) (hSC : SC.ShortExact)
    (φ_mid : SA.X₂ ⊗ B ⟶ SC.X₂)
    (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ_mid = φ' ≫ SC.f)
    (hφ'' : φ_mid ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'')
    (UA UC : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (hC₁ : IsFixedBy SC.X₁ (UC : Subgroup G)) (hC₂ : IsFixedBy SC.X₂ (UC : Subgroup G))
    (hC₃ : IsFixedBy SC.X₃ (UC : Subgroup G))
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ (i - 1) + m)
    (pairing'' : tateProfinite SA.X₃ (i - 1) ⊗ tateProfinite B m ⟶
        tateProfinite SC.X₃ ((i - 1) + m))
    (pairing' : tateProfinite SA.X₁ i ⊗ tateProfinite B m ⟶ tateProfinite SC.X₁ (i + m))
    (hpairing'' : IsProfiniteCupPairing SA.X₃ B SC.X₃ φ'' (i - 1) m (by omega) hm hq pairing'')
    (hpairing' : IsProfiniteCupPairing SA.X₁ B SC.X₁ φ' i m hi hm (by omega) pairing') :
    pairing'' ≫ tateProfiniteδPos SC hSC UC hC₁ hC₂ hC₃ ((i - 1) + m) hq
        ≫ eqToHom (by rw [show ((i - 1) + m) + 1 = i + m from by ring]) =
      MonoidalCategory.tensorHom
          (tateProfiniteδNeg SA hSA UA hA₁ hA₂ hA₃ (i - 1) (by omega)
            ≫ eqToHom (by rw [show (i - 1) + 1 = i from by ring]))
          (𝟙 (tateProfinite B m)) ≫ pairing' := by
  -- **Joint-epi descent over the positive factor** (route step 1). `tateProfinite B m`
  -- (m ≥ 1) is the inflation colimit and `tensorLeft _` preserves colimits, so the
  -- level-`U` coprojections `𝟙 ⊗ tateProfiniteι B m U` are jointly epic
  -- (`tensor_tateProfiniteι_hom_ext`); the identity therefore reduces to the
  -- per-layer kernel `profiniteCup_compat_delta_fst_fg_perU`.
  refine tensor_tateProfiniteι_hom_ext (A := B) m (by omega) _ _ ?_
  intro U
  exact profiniteCup_compat_delta_fst_fg_perU B SA SC hSA hSC φ_mid φ' φ'' hφ' hφ'' UA UC
    hA₁ hA₂ hA₃ hC₁ hC₂ hC₃ i m hi hm hq pairing'' pairing' hpairing'' hpairing' U

end CompatDelta

section CompatEvalDelta

/-!
## `prop:profinite-cup-compat` clause (v) — two-sided δ-compatibility for the
evaluation pairing, Z-free branch (target fixed, `m + q = 2`)

For a short exact sequence `SA : 0 → A' → A → A'' → 0` of finitely generated
`ℤ`-free discrete `G`-modules and a discrete `G`-module `C` with each of
`Hom(A'',C), Hom(A,C), Hom(A',C)` finitely generated or level-compact, the
evaluation pairing `Hom(M,C) × M → C` (`M = A, A', A''`,
`CFT.Cup.evalPairing`) satisfies, at the fixed target degree `m + q = 2` and
for **all** integers `m, q` with `m + q = 2`,

  `(δahat) ∪ α + (-1)^m · (ahat ∪ (δα)) = 0   in H²(G, C)`,

where `δahat ∈ Ĥ^{m+1}(G, Hom(A'',C))` is the connecting map of the **dual**
sequence `0 → Hom(A'',C) → Hom(A,C) → Hom(A',C) → 0` (`CFT.Cup.dualSC`,
first factor) and `δα ∈ Ĥ^q(G, A')` is the connecting map of the **original**
sequence `SA` (second factor). Both connecting maps are the unified integral
profinite Tate connecting map `tateProfiniteδ` (`profinite-cohom:tate-les`,
all integer degrees, `profinite-cohom-19`) of the respective sequence, and both
evaluation cups are quantified over `IsProfiniteEvalCupPairing`. The coupled
sign `(-1)^m` is rendered `(-1 : ℤ) ^ m.natAbs`, faithful for all integers `m`
since `(-1)^m = (-1)^|m|`.

Proof deferred to `profinite-cup-9`.
-/

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **L1 positive peel of the left cup over the `T` factor** (shared by the
`δ_T`-positive combinators `profiniteCup_delta_both_neg_pos` and
`profiniteCup_delta_both_seam_pos`). At a layer `W ≤ UT`, precomposing the
`T`-factor-peeled left cup with the coprojection `tateProfiniteι` on the `T.X₃` factor
equals the finite-layer connecting map followed by the finite-layer cup
`profiniteLayerCup`, read on the `S.X₃` factor through `tateProfiniteπ`: the colimit peel
`tateProfiniteι_comp_δPos` followed by the `φ_left` characterization `hcupLeft`. -/
private lemma cupLeft_pos_peel
    (S T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m q : ℤ) (hn₃ : ¬ (q - 1) ≤ 0) (hp_left : m ≤ 0) (hq_left : (1 : ℤ) ≤ q)
    (hpq_left : (1 : ℤ) ≤ m + q)
    (cupLeft : tateProfinite S.X₃ m ⊗ tateProfinite T.X₁ q ⟶ tateProfinite C (m + q))
    (hcupLeft : IsProfiniteEvalCupPairing S.X₃ T.X₁ C φ_left m q cupLeft)
    (W : OpenNormalSubgroup G) (hWT : W ≤ UT) :
    MonoidalCategory.tensorHom (𝟙 (tateProfinite S.X₃ m))
        (tateProfiniteι T.X₃ (q - 1) hn₃ W) ≫
      (((-1 : ℤ) ^ m.natAbs) •
        (MonoidalCategory.tensorHom (𝟙 (tateProfinite S.X₃ m))
            (tateProfiniteδPos T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega) ≫
              eqToHom (congrArg (tateProfinite T.X₁)
                (show (q - 1) + 1 = q from by ring))) ≫
          cupLeft))
    = ((-1 : ℤ) ^ m.natAbs) •
        (MonoidalCategory.tensorHom (tateProfiniteπ S.X₃ m hp_left W)
            (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                (q - 1).toNat)) ≫
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m))
              ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)).app
                  (Opposite.op ⟨W, hWT⟩) ≫
                eqToHom (congrArg
                  (fun d : ℤ => groupCohomology
                      (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) d.toNat)
                  (show (q - 1) + 1 = q from by ring))) ≫
            profiniteLayerCup S.X₃ T.X₁ C φ_left m q (by omega) (by omega) W)
          ≫ tateProfiniteι C (m + q) (by omega) W) := by
  rw [Preadditive.comp_zsmul]
  congr 1
  rw [← Category.assoc (MonoidalCategory.tensorHom (𝟙 (tateProfinite S.X₃ m))
        (tateProfiniteι T.X₃ (q - 1) hn₃ W)),
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
    ← Category.assoc (tateProfiniteι T.X₃ (q - 1) hn₃ W),
    tateProfiniteι_comp_δPos T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega) W hWT,
    Category.assoc,
    tateProfiniteι_deg_cast T.X₁ (show (q - 1) + 1 = q from by ring)
      (by omega) (by omega) W,
    ← Category.assoc ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (q - 1)
        (by omega)).app (Opposite.op ⟨W, hWT⟩)),
    tensorHom_comp_id_snd (𝟙 (tateProfinite S.X₃ m))
      ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)).app
          (Opposite.op ⟨W, hWT⟩) ≫
        eqToHom (congrArg
          (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
              d.toNat)
          (show (q - 1) + 1 = q from by ring)))
      (tateProfiniteι T.X₁ q (by omega) W),
    Category.assoc,
    (hcupLeft.1 hp_left hq_left hpq_left) W]
  rw [reassoc_of% (id_tensorHom_comp_tensorHom_id
      (tateProfiniteπ S.X₃ m hp_left W)
      ((finiteLayerConnectingNatTrans T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)).app
          (Opposite.op ⟨W, hWT⟩) ≫
        eqToHom (congrArg
          (fun d : ℤ => groupCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
              d.toNat)
          (show (q - 1) + 1 = q from by ring))))]
  simp only [Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Two-sided δ-cup combinator, `δ_S`-negative / `δ_T`-positive regime**
(`m ≤ -1`, so `q - 1 = 1 - m ≥ 2`).  This is the `m ≤ -1` branch of the machine-
checked regime case split inside `profiniteCup_delta_both`: the ambient integral
connecting maps `tateProfiniteδ S … m` and `tateProfiniteδ T … (q-1)` have been
resolved to their concrete branch forms `tateProfiniteδNeg S …` (degree `m ≤ -1`)
and `tateProfiniteδPos T …` (degree `q-1 ≥ 1`) by `tateProfiniteδ_neg` /
`tateProfiniteδ_pos`.  The residual is the single-regime element-level
peel/expand/close assembly: peel `δNeg` with `tateProfiniteδNeg_comp_π`, peel
`δPos` with `tateProfiniteι_comp_δPos`, expand both cups by their
`IsProfiniteEvalCupPairing` characterization, and close on each finite layer with
the sorry-free finite `CFT.Cup.tateCup_delta_both_eval`. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a) (regime δ_S neg / δ_T pos, m ≤ -1)
-- Length (~125 lines): L1 peels at a layer `W`, the finite L2 bridge
-- `profiniteLayerCup_delta_both`, joint-epi descent. Extracted: the positive `T`-factor peel
-- `cupLeft_pos_peel` (shared with `profiniteCup_delta_both_seam_pos`). The negative `S`-factor
-- peel is specific to this regime. Not circular.
theorem profiniteCup_delta_both_neg_pos
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C)
    (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (hann : MonoidalCategory.tensorHom S.f T.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (US : OpenNormalSubgroup G)
    (hS₁ : IsFixedBy S.X₁ (US : Subgroup G)) (hS₂ : IsFixedBy S.X₂ (US : Subgroup G))
    (hS₃ : IsFixedBy S.X₃ (US : Subgroup G))
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hmreg : m ≤ -1)
    (cupRight : tateProfinite S.X₁ (m + 1) ⊗ tateProfinite T.X₃ (q - 1) ⟶
        tateProfinite C ((m + 1) + (q - 1)))
    (cupLeft : tateProfinite S.X₃ m ⊗ tateProfinite T.X₁ q ⟶ tateProfinite C (m + q))
    (hcupRight : IsProfiniteEvalCupPairing S.X₁ T.X₃ C φ_right (m + 1) (q - 1) cupRight)
    (hcupLeft : IsProfiniteEvalCupPairing S.X₃ T.X₁ C φ_left m q cupLeft)
    (ahat : tateProfinite S.X₃ m)
    (α : tateProfinite T.X₃ (q - 1)) :
    (eqToHom (show tateProfinite C ((m + 1) + (q - 1)) = tateProfinite C (m + q) from by
          rw [show (m + 1) + (q - 1) = m + q from by ring])).hom
        (cupRight.hom
          (((tateProfiniteδNeg S hS US hS₁ hS₂ hS₃ m hmreg).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ m.natAbs) •
          cupLeft.hom
            (ahat ⊗ₜ[ℤ]
              (eqToHom (show tateProfinite T.X₁ ((q - 1) + 1) = tateProfinite T.X₁ q from by
                    rw [show (q - 1) + 1 = q from by ring])).hom
                ((tateProfiniteδPos T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)).hom α)) = 0 := by
  have hp_right : m + 1 ≤ 0 := by omega
  have hq_right : (1 : ℤ) ≤ q - 1 := by omega
  have hpq_right : (1 : ℤ) ≤ (m + 1) + (q - 1) := by omega
  have hp_left : m ≤ 0 := by omega
  have hq_left : (1 : ℤ) ≤ q := by omega
  have hpq_left : (1 : ℤ) ≤ m + q := by omega
  have hn₃ : ¬ (q - 1) ≤ 0 := by omega
  have hn₁ : ¬ q ≤ 0 := by omega
  -- **Morphism-level two-sided δ-Leibniz** `F = 0`; the element identity is
  -- `F.hom (ahat ⊗ₜ α) = 0` (reduced at the end).
  have hkey :
      MonoidalCategory.tensorHom (tateProfiniteδNeg S hS US hS₁ hS₂ hS₃ m hmreg)
            (𝟙 (tateProfinite T.X₃ (q - 1))) ≫
          cupRight ≫
            eqToHom (congrArg (tateProfinite C) (show (m + 1) + (q - 1) = m + q from by ring))
        + ((-1 : ℤ) ^ m.natAbs) •
            (MonoidalCategory.tensorHom (𝟙 (tateProfinite S.X₃ m))
                (tateProfiniteδPos T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega) ≫
                  eqToHom (congrArg (tateProfinite T.X₁)
                    (show (q - 1) + 1 = q from by ring))) ≫
              cupLeft) = 0 := by
    -- **Per-layer core** (`W ≤ US`, `W ≤ UT`): precompose with the level-`W`
    -- coprojection on the positive `T.X₃` factor and close with the finite L2
    -- `profiniteLayerCup_delta_both`.
    have core : ∀ (W : OpenNormalSubgroup G), W ≤ US → W ≤ UT →
        MonoidalCategory.tensorHom (𝟙 (tateProfinite S.X₃ m))
            (tateProfiniteι T.X₃ (q - 1) hn₃ W) ≫
          (MonoidalCategory.tensorHom (tateProfiniteδNeg S hS US hS₁ hS₂ hS₃ m hmreg)
                (𝟙 (tateProfinite T.X₃ (q - 1))) ≫
              cupRight ≫
                eqToHom (congrArg (tateProfinite C)
                  (show (m + 1) + (q - 1) = m + q from by ring))
            + ((-1 : ℤ) ^ m.natAbs) •
                (MonoidalCategory.tensorHom (𝟙 (tateProfinite S.X₃ m))
                    (tateProfiniteδPos T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega) ≫
                      eqToHom (congrArg (tateProfinite T.X₁)
                        (show (q - 1) + 1 = q from by ring))) ≫
                  cupLeft)) = 0 := by
      intro W hWS hWT
      have : (W : Subgroup G).Normal := W.isNormal'
      -- **L1 negative peel** on the right cup (S factor), then the `φ_right`
      -- characterization, giving the finite `tateδ_S` shape.
      have hS1eq :
          MonoidalCategory.tensorHom (𝟙 (tateProfinite S.X₃ m))
              (tateProfiniteι T.X₃ (q - 1) hn₃ W) ≫
            (MonoidalCategory.tensorHom (tateProfiniteδNeg S hS US hS₁ hS₂ hS₃ m hmreg)
                (𝟙 (tateProfinite T.X₃ (q - 1))) ≫
              cupRight ≫
                eqToHom (congrArg (tateProfinite C)
                  (show (m + 1) + (q - 1) = m + q from by ring)))
          = MonoidalCategory.tensorHom (tateProfiniteπ S.X₃ m hp_left W)
                (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                    (q - 1).toNat)) ≫
              (MonoidalCategory.tensorHom
                  (TateCohomology.δ (layerShortExact S hS US hS₁ hS₂ hS₃ W hWS) m)
                  (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                      (q - 1).toNat)) ≫
                profiniteLayerCup S.X₁ T.X₃ C φ_right (m + 1) (q - 1) (by omega) (by omega) W ≫
                  eqToHom (congrArg
                    (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                        d.toNat)
                    (show (m + 1) + (q - 1) = m + q from by ring)))
              ≫ tateProfiniteι C (m + q) (by omega) W := by
        rw [reassoc_of% (id_tensorHom_comp_tensorHom_id
            (tateProfiniteδNeg S hS US hS₁ hS₂ hS₃ m hmreg)
            (tateProfiniteι T.X₃ (q - 1) hn₃ W))]
        rw [reassoc_of% ((hcupRight.1 hp_right hq_right hpq_right) W)]
        rw [← Category.assoc (MonoidalCategory.tensorHom
              (tateProfiniteδNeg S hS US hS₁ hS₂ hS₃ m hmreg)
              (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat))),
          MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
          tateProfiniteδNeg_comp_π S hS US hS₁ hS₂ hS₃ m hmreg ⟨W, hWS⟩,
          comp_tensorHom_id_fst (tateProfiniteπ S.X₃ m (by omega) W)
            (TateCohomology.δ (layerShortExact S hS US hS₁ hS₂ hS₃ W hWS) m)
            (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat))]
        rw [tateProfiniteι_deg_cast C
            (show (m + 1) + (q - 1) = m + q from by ring) (by omega) (by omega) W]
        simp only [Category.assoc]
      -- **L1 positive peel** on the left cup (T factor), then the `φ_left`
      -- characterization, giving the finite layer connecting map shape.
      have hS2eq := cupLeft_pos_peel S T hT C φ_left UT hT₁ hT₂ hT₃ m q hn₃ hp_left hq_left
        hpq_left cupLeft hcupLeft W hWT
      -- **Close** by factoring the shared `(π_{S.X₃} ⊗ 𝟙)` prefix and `ι_C` suffix,
      -- then applying the sorry-free finite L2 two-sided δ-Leibniz.
      rw [Preadditive.comp_add, hS1eq, hS2eq]
      have hL2 := profiniteLayerCup_delta_both S T hS hT C φ φ_right φ_left hann hleft hright
        US UT hS₁ hS₂ hS₃ hT₁ hT₂ hT₃ m q hmq (by omega) W hWS hWT
      have hexpand := congrArg
        (fun z => MonoidalCategory.tensorHom (tateProfiniteπ S.X₃ m hp_left W)
              (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat)) ≫
            z ≫ tateProfiniteι C (m + q) (by omega) W) hL2
      simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
        Preadditive.zsmul_comp, Category.assoc, Limits.comp_zero, Limits.zero_comp] at hexpand
      simpa only [Category.assoc] using hexpand
    -- **Joint-epi descent** over the positive `T.X₃` factor.
    refine tensor_tateProfiniteι_hom_ext (A := T.X₃) (q - 1) hn₃ _ 0 ?_
    intro U
    set W : OpenNormalSubgroup G := US ⊓ UT ⊓ U with hWdef
    have hWU : W ≤ U := inf_le_right
    have hWUS : W ≤ US := le_trans inf_le_left inf_le_left
    have hWUT : W ≤ UT := le_trans inf_le_left inf_le_right
    have hWUsub : (W : Subgroup G) ≤ (U : Subgroup G) := by exact_mod_cast hWU
    have : (U : Subgroup G).Normal := U.isNormal'
    have : (W : Subgroup G).Normal := W.isNormal'
    have hfact : tateProfiniteι T.X₃ (q - 1) hn₃ U
        = inflationMap (A := T.X₃) hWUsub (q - 1).toNat ≫ tateProfiniteι T.X₃ (q - 1) hn₃ W := by
      rw [show inflationMap (A := T.X₃) hWUsub (q - 1).toNat
            = (finiteLayerSystem T.X₃ (q - 1).toNat).map (homOfLE hWU).op from rfl,
        tateProfiniteι, tateProfiniteι]
      exact (colimit.w_assoc (finiteLayerSystem T.X₃ (q - 1).toNat) (homOfLE hWU).op _).symm
    rw [Limits.comp_zero, hfact,
      tensorHom_comp_id_snd (𝟙 (tateProfinite S.X₃ m))
        (inflationMap (A := T.X₃) hWUsub (q - 1).toNat) (tateProfiniteι T.X₃ (q - 1) hn₃ W)]
    simp only [Category.assoc]
    rw [core W hWUS hWUT, Limits.comp_zero]
  -- **Element reduction**: apply `hkey` to `ahat ⊗ₜ α`.
  have happ := congrArg
    (fun f : tateProfinite S.X₃ m ⊗ tateProfinite T.X₃ (q - 1) ⟶ tateProfinite C (m + q) =>
      f.hom (ahat ⊗ₜ[ℤ] α)) hkey
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at happ
  exact happ

set_option backward.isDefEq.respectTransparency false in
/-- **Two-sided δ-cup combinator, `δ_S`-seam / `δ_T`-positive regime**
(`m = 0`, so `q - 1 = 1`).  This is the `m = 0` branch of the machine-checked
regime case split inside `profiniteCup_delta_both`.  Here `δ_S` at degree `0` is
the seam `Ĥ⁰(S.X₃) ⟶ H¹(S.X₁)` (`tateProfiniteδSeam`, reached by
`tateProfiniteδ_seam`) and `δ_T` at degree `q - 1 = 1` is positive
(`tateProfiniteδPos`).  The seam factor must be peeled at layer `W = US`
(`tateProfiniteδSeam` is pinned to `U₀ = US`) via the seam micro-bridge; the
positive factor peels with `tateProfiniteι_comp_δPos`; close on each layer with
the finite `CFT.Cup.tateCup_delta_both_eval` in the `Ĥ⁰ → H¹` seam. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a) (regime δ_S seam / δ_T pos, m = 0; Ĥ⁰→H¹)
-- Length (~170 lines): same shape as the sibling combinators (L1 peels at a layer `W`, then
-- the finite L2 seam bridge, then joint-epi descent). Extracted: the `T`-factor positive peel
-- `cupLeft_pos_peel` (shared with `profiniteCup_delta_both_neg_pos`). The remaining seam peel
-- of `cupRight` is specific to the seam degree. Not circular.
theorem profiniteCup_delta_both_seam_pos
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C)
    (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (hann : MonoidalCategory.tensorHom S.f T.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (US : OpenNormalSubgroup G)
    (hS₁ : IsFixedBy S.X₁ (US : Subgroup G)) (hS₂ : IsFixedBy S.X₂ (US : Subgroup G))
    (hS₃ : IsFixedBy S.X₃ (US : Subgroup G))
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hmreg : m = 0)
    (cupRight : tateProfinite S.X₁ (m + 1) ⊗ tateProfinite T.X₃ (q - 1) ⟶
        tateProfinite C ((m + 1) + (q - 1)))
    (cupLeft : tateProfinite S.X₃ m ⊗ tateProfinite T.X₁ q ⟶ tateProfinite C (m + q))
    (hcupRight : IsProfiniteEvalCupPairing S.X₁ T.X₃ C φ_right (m + 1) (q - 1) cupRight)
    (hcupLeft : IsProfiniteEvalCupPairing S.X₃ T.X₁ C φ_left m q cupLeft)
    (ahat : tateProfinite S.X₃ m)
    (α : tateProfinite T.X₃ (q - 1)) :
    (eqToHom (show tateProfinite C ((m + 1) + (q - 1)) = tateProfinite C (m + q) from by
          rw [show (m + 1) + (q - 1) = m + q from by ring])).hom
        (cupRight.hom
          (((tateProfiniteδ S hS US hS₁ hS₂ hS₃ m).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ m.natAbs) •
          cupLeft.hom
            (ahat ⊗ₜ[ℤ]
              (eqToHom (show tateProfinite T.X₁ ((q - 1) + 1) = tateProfinite T.X₁ q from by
                    rw [show (q - 1) + 1 = q from by ring])).hom
                ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (q - 1)).hom α)) = 0 := by
  -- Concretize the `δ_T` factor (degree `q-1 = 1`, positive) to `tateProfiniteδPos`;
  -- the `δ_S` factor (degree `m = 0`, seam) stays abstract and is resolved inside
  -- the L1 seam peel `hS1eq`.
  rw [tateProfiniteδ_pos T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)]
  have : NeZero (m + 1).toNat := ⟨by omega⟩
  have hp_right : (1 : ℤ) ≤ m + 1 := by omega
  have hq_right : (1 : ℤ) ≤ q - 1 := by omega
  have hp_left : m ≤ 0 := by omega
  have hq_left : (1 : ℤ) ≤ q := by omega
  have hpq_left : (1 : ℤ) ≤ m + q := by omega
  have hn₃ : ¬ (q - 1) ≤ 0 := by omega
  -- **Morphism-level two-sided δ-Leibniz** `F = 0`; the element identity is
  -- `F.hom (ahat ⊗ₜ α) = 0` (reduced at the end).
  have hkey :
      MonoidalCategory.tensorHom (tateProfiniteδ S hS US hS₁ hS₂ hS₃ m)
            (𝟙 (tateProfinite T.X₃ (q - 1))) ≫
          cupRight ≫
            eqToHom (congrArg (tateProfinite C)
              (show (m + 1) + (q - 1) = m + q from by ring))
        + ((-1 : ℤ) ^ m.natAbs) •
            (MonoidalCategory.tensorHom (𝟙 (tateProfinite S.X₃ m))
                (tateProfiniteδPos T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega) ≫
                  eqToHom (congrArg (tateProfinite T.X₁)
                    (show (q - 1) + 1 = q from by ring))) ≫
              cupLeft) = 0 := by
    -- **Per-layer core** (`W ≤ US`, `W ≤ UT`): precompose with the level-`W`
    -- coprojection on the positive `T.X₃` factor and close with the finite L2
    -- `profiniteLayerCup_delta_both_seam_pos`.
    have core : ∀ (W : OpenNormalSubgroup G), W ≤ US → W ≤ UT →
        MonoidalCategory.tensorHom (𝟙 (tateProfinite S.X₃ m))
            (tateProfiniteι T.X₃ (q - 1) hn₃ W) ≫
          (MonoidalCategory.tensorHom (tateProfiniteδ S hS US hS₁ hS₂ hS₃ m)
                (𝟙 (tateProfinite T.X₃ (q - 1))) ≫
              cupRight ≫
                eqToHom (congrArg (tateProfinite C)
                  (show (m + 1) + (q - 1) = m + q from by ring))
            + ((-1 : ℤ) ^ m.natAbs) •
                (MonoidalCategory.tensorHom (𝟙 (tateProfinite S.X₃ m))
                    (tateProfiniteδPos T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega) ≫
                      eqToHom (congrArg (tateProfinite T.X₁)
                        (show (q - 1) + 1 = q from by ring))) ≫
                  cupLeft)) = 0 := by
      intro W hWS hWT
      have : (W : Subgroup G).Normal := W.isNormal'
      -- **L1 seam peel** on the right cup (S factor): concretize `δ_S` to the seam
      -- (`tateProfiniteδ_seam`, `m = 0`), descend to layer `W` via
      -- `tateProfiniteδSeam_peel`, then apply the both-positive `φ_right`
      -- characterization (clause 3 of `IsProfiniteEvalCupPairing`).
      have hS1eq :
          MonoidalCategory.tensorHom (𝟙 (tateProfinite S.X₃ m))
              (tateProfiniteι T.X₃ (q - 1) hn₃ W) ≫
            (MonoidalCategory.tensorHom (tateProfiniteδ S hS US hS₁ hS₂ hS₃ m)
                (𝟙 (tateProfinite T.X₃ (q - 1))) ≫
              cupRight ≫
                eqToHom (congrArg (tateProfinite C)
                  (show (m + 1) + (q - 1) = m + q from by ring)))
          = MonoidalCategory.tensorHom (tateProfiniteπ S.X₃ m hp_left W)
                (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                    (q - 1).toNat)) ≫
              (MonoidalCategory.tensorHom
                  (TateCohomology.δ (layerShortExact S hS US hS₁ hS₂ hS₃ W hWS) m ≫
                    eqToHom (congrArg (tateCohomology
                        (Rep.quotientToInvariants S.X₁ (W : Subgroup G)))
                      (show (m + 1) = (((m + 1 : ℤ)).toNat : ℤ) from by
                        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + 1)])) ≫
                    (CFT.Foundations.tateCohomologyIsoGroupCohomology
                      (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1).toNat).hom)
                  (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
                      (q - 1).toNat)) ≫
                profiniteLayerCupPos S.X₁ T.X₃ C φ_right (m + 1) (q - 1)
                    (by omega) (by omega) W ≫
                  eqToHom (congrArg
                    (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                        d.toNat)
                    (show (m + 1) + (q - 1) = m + q from by ring)))
              ≫ tateProfiniteι C (m + q) (by omega) W := by
        subst hmreg
        rw [reassoc_of% (id_tensorHom_comp_tensorHom_id (tateProfiniteδ S hS US hS₁ hS₂ hS₃ 0)
            (tateProfiniteι T.X₃ (q - 1) hn₃ W)),
          tateProfiniteδ_seam S hS US hS₁ hS₂ hS₃,
          tateProfiniteδSeam_peel S hS US hS₁ hS₂ hS₃ W hWS]
        -- Recognize the peel's target coprojection as `tateProfiniteι S.X₁ (0+1)`.
        rw [show (colimit.ι (finiteLayerSystem S.X₁ 1) (Opposite.op W) ≫
              eqToHom (tateProfinite_of_pos S.X₁ 1 (by norm_num)).symm)
            = tateProfiniteι S.X₁ (0 + 1) (by norm_num) W from rfl]
        -- Left-associate the seam finite prefix so `comp_tensorHom_id_fst` peels off
        -- the coprojection `ι S.X₁` as the last factor.
        rw [show (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) W ≫
              TateCohomology.δ (layerShortExact S hS US hS₁ hS₂ hS₃ W hWS) 0 ≫
              (CFT.Foundations.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) 1).hom ≫
              tateProfiniteι S.X₁ (0 + 1) (by norm_num) W)
            = (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) W ≫
                TateCohomology.δ (layerShortExact S hS US hS₁ hS₂ hS₃ W hWS) 0 ≫
                (CFT.Foundations.tateCohomologyIsoGroupCohomology
                  (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) 1).hom) ≫
              tateProfiniteι S.X₁ (0 + 1) (by norm_num) W from by
            rw [Category.assoc, Category.assoc]]
        rw [comp_tensorHom_id_fst
            (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) W ≫
              TateCohomology.δ (layerShortExact S hS US hS₁ hS₂ hS₃ W hWS) 0 ≫
              (CFT.Foundations.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) 1).hom)
            (tateProfiniteι S.X₁ (0 + 1) (by norm_num) W)
            (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat))]
        simp only [Category.assoc]
        -- Interchange to fold the two coprojections into `ι S.X₁ ⊗ ι T.X₃`, then apply
        -- the both-positive `φ_right` characterization (clause 3).
        rw [← Category.assoc
            (MonoidalCategory.tensorHom (tateProfiniteι S.X₁ (0 + 1) (by norm_num) W)
              (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat))),
          MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
          reassoc_of% ((hcupRight.2.2 (by norm_num) hq_right W))]
        -- Reconcile the target coprojection degree cast.
        rw [tateProfiniteι_deg_cast C (show (0 + 1) + (q - 1) = 0 + q from by ring)
          (by omega) (by omega) W]
        -- Factor `π_{S.X₃}` out of the seam prefix; the residual seam finite factor
        -- (`t̂ateδ ≫ iso`) matches the target up to the `1 = (0+1).toNat` degree defeq.
        rw [comp_tensorHom_id_fst (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) W)
            (TateCohomology.δ (layerShortExact S hS US hS₁ hS₂ hS₃ W hWS) 0 ≫
              (CFT.Foundations.tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) 1).hom)
            (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat))]
        rfl
      -- **L1 positive peel** on the left cup (T factor), then the `φ_left`
      -- characterization, giving the finite layer connecting map shape.
      have hS2eq := cupLeft_pos_peel S T hT C φ_left UT hT₁ hT₂ hT₃ m q hn₃ hp_left hq_left
        hpq_left cupLeft hcupLeft W hWT
      -- **Close** by factoring the shared `(π_{S.X₃} ⊗ 𝟙)` prefix and `ι_C` suffix,
      -- then applying the sorry-free finite L2 seam/pos two-sided δ-Leibniz.
      rw [Preadditive.comp_add, hS1eq, hS2eq]
      have hL2 := profiniteLayerCup_delta_both_seam_pos S T hS hT C φ φ_right φ_left
        hann hleft hright US UT hS₁ hS₂ hS₃ hT₁ hT₂ hT₃ m q hmq hmreg W hWS hWT
      have hexpand := congrArg
        (fun z => MonoidalCategory.tensorHom (tateProfiniteπ S.X₃ m hp_left W)
              (𝟙 (groupCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1).toNat)) ≫
            z ≫ tateProfiniteι C (m + q) (by omega) W) hL2
      simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
        Preadditive.zsmul_comp, Category.assoc, Limits.comp_zero, Limits.zero_comp] at hexpand
      simpa only [Category.assoc] using hexpand
    -- **Joint-epi descent** over the positive `T.X₃` factor.
    refine tensor_tateProfiniteι_hom_ext (A := T.X₃) (q - 1) hn₃ _ 0 ?_
    intro U
    set W : OpenNormalSubgroup G := US ⊓ UT ⊓ U with hWdef
    have hWU : W ≤ U := inf_le_right
    have hWUS : W ≤ US := le_trans inf_le_left inf_le_left
    have hWUT : W ≤ UT := le_trans inf_le_left inf_le_right
    have hWUsub : (W : Subgroup G) ≤ (U : Subgroup G) := by exact_mod_cast hWU
    have : (U : Subgroup G).Normal := U.isNormal'
    have : (W : Subgroup G).Normal := W.isNormal'
    have hfact : tateProfiniteι T.X₃ (q - 1) hn₃ U
        = inflationMap (A := T.X₃) hWUsub (q - 1).toNat ≫ tateProfiniteι T.X₃ (q - 1) hn₃ W := by
      rw [show inflationMap (A := T.X₃) hWUsub (q - 1).toNat
            = (finiteLayerSystem T.X₃ (q - 1).toNat).map (homOfLE hWU).op from rfl,
        tateProfiniteι, tateProfiniteι]
      exact (colimit.w_assoc (finiteLayerSystem T.X₃ (q - 1).toNat) (homOfLE hWU).op _).symm
    rw [Limits.comp_zero, hfact,
      tensorHom_comp_id_snd (𝟙 (tateProfinite S.X₃ m))
        (inflationMap (A := T.X₃) hWUsub (q - 1).toNat) (tateProfiniteι T.X₃ (q - 1) hn₃ W)]
    simp only [Category.assoc]
    rw [core W hWUS hWUT, Limits.comp_zero]
  -- **Element reduction**: apply `hkey` to `ahat ⊗ₜ α`.
  have happ := congrArg
    (fun f : tateProfinite S.X₃ m ⊗ tateProfinite T.X₃ (q - 1) ⟶ tateProfinite C (m + q) =>
      f.hom (ahat ⊗ₜ[ℤ] α)) hkey
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at happ
  exact happ

omit [TotallyDisconnectedSpace G] in
-- `respectTransparency false`: as in the enclosing seam/positive combinator, the seam peel
-- `tateProfiniteδSeam_peel` and the `comp_tensorHom_id_fst` splits cross the finite-layer
-- `Rep.quotientToInvariants` / layer-SES defeq boundary.
set_option backward.isDefEq.respectTransparency false in
/-- **L1 seam peel of the braided left cup over the `S` factor** (step `hE2` of
`profiniteCup_delta_both_pos_seam`, `m = q = 1`). At a layer `W ≤ UT`, precomposing the
seam-`δ_T`-peeled braided both-positive cup `bswL` with the coprojection on the `S.X₃`
factor equals the finite-layer seam connecting map (read through the comparison iso
`Ĥ¹ = H¹`) followed by the finite-layer both-positive cup `profiniteLayerCupPos`: the seam
peel `tateProfiniteδSeam_peel` followed by the characterization `hbswL` of `bswL`. -/
private lemma bswL_seam_peel
    (S T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G)) (hn_s : ¬ (1 : ℤ) ≤ 0)
    (bswL : tateProfinite T.X₁ 1 ⊗ tateProfinite S.X₃ 1 ⟶ tateProfinite C (1 + 1))
    (hbswL : ∀ U : OpenNormalSubgroup G,
      MonoidalCategory.tensorHom (tateProfiniteι T.X₁ 1 (by norm_num) U)
          (tateProfiniteι S.X₃ 1 (by norm_num) U) ≫ bswL =
        profiniteLayerCupPos T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left) 1 1
            (by norm_num) (by norm_num) U ≫
          tateProfiniteι C (1 + 1) (by norm_num) U)
    (W : OpenNormalSubgroup G) (hWT : W ≤ UT) [NeZero (((1 : ℤ) - 1) + 1).toNat] :
    MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (1 - 1)))
        (tateProfiniteι S.X₃ 1 hn_s W) ≫
      (((-1 : ℤ) ^ (1 : ℤ).natAbs) • ((-1 : ℤ) ^ ((1 * 1 : ℤ).natAbs)) •
        (MonoidalCategory.tensorHom
            (tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (1 - 1) ≫
              eqToHom (congrArg (tateProfinite T.X₁) (show (1 - 1) + 1 = 1 from by ring)))
            (𝟙 (tateProfinite S.X₃ 1)) ≫
          bswL ≫ eqToHom (congrArg (tateProfinite C)
            (show 1 + 1 = 1 + 1 from by ring))))
    = ((-1 : ℤ) ^ (1 : ℤ).natAbs) • ((-1 : ℤ) ^ ((1 * 1 : ℤ).natAbs)) •
        (MonoidalCategory.tensorHom (tateProfiniteπ T.X₃ (1 - 1) (by norm_num) W)
            (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                (1 : ℤ).toNat)) ≫
          (MonoidalCategory.tensorHom
              (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT) (1 - 1) ≫
                eqToHom (congrArg
                  (tateCohomology (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
                  (show (((1 : ℤ) - 1) + 1) = (((((1 : ℤ) - 1) + 1).toNat) : ℤ) by
                    rw [Int.toNat_of_nonneg (by norm_num : (0 : ℤ) ≤ ((1 : ℤ) - 1) + 1)])) ≫
                (CFT.Foundations.tateCohomologyIsoGroupCohomology
                  (Rep.quotientToInvariants T.X₁ (W : Subgroup G))
                      (((1 : ℤ) - 1) + 1).toNat).hom)
              (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                  (1 : ℤ).toNat)) ≫
            profiniteLayerCupPos T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left)
                ((1 - 1) + 1) 1 (by norm_num) (by norm_num) W ≫
              eqToHom (congrArg
                (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                    d.toNat)
                (show ((1 - 1) + 1) + 1 = 1 + 1 from by ring))) ≫
            tateProfiniteι C (1 + 1) (by norm_num) W) := by
  rw [Preadditive.comp_zsmul, Preadditive.comp_zsmul]
  congr 1
  congr 1
  rw [← Category.assoc (MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (1 - 1)))
        (tateProfiniteι S.X₃ 1 hn_s W)),
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  simp only [Int.reduceSub]
  rw [tateProfiniteδ_seam T hT UT hT₁ hT₂ hT₃,
    tateProfiniteδSeam_peel T hT UT hT₁ hT₂ hT₃ W hWT,
    show colimit.ι (finiteLayerSystem T.X₁ 1) (Opposite.op W) ≫
        eqToHom (tateProfinite_of_pos T.X₁ 1 (by norm_num)).symm
        = tateProfiniteι T.X₁ 1 (by norm_num) W from rfl]
  simp only [Int.reduceAdd, Int.toNat_one, eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [comp_tensorHom_id_fst (tateProfiniteπ T.X₃ 0 (by norm_num) W) _
      (tateProfiniteι S.X₃ 1 hn_s W),
    comp_tensorHom_id_fst
      (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT) 0) _ _,
    comp_tensorHom_id_fst
      (CFT.Foundations.tateCohomologyIsoGroupCohomology
        (Rep.quotientToInvariants T.X₁ (W : Subgroup G)) 1).hom _ _,
    Category.assoc, Category.assoc, Category.assoc, hbswL W]
  simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Int.reduceAdd, Int.toNat_one]

-- `respectTransparency false`: mirrors the neg/pos template. The L1 peels compose the finite-layer
-- connecting map `finiteLayerConnectingNatTrans` (codomain `restrictedFiniteLayerSystem.obj`)
-- with `tateProfiniteι` (domain `groupCohomology (Rep.quotientToInvariants …)`), which are
-- definitionally but not syntactically equal, so the higher defeq transparency lets the peel `rw`s
-- see through that boundary (as in `profiniteLayerCup_delta_both_pos_seam` and the sibling
-- combinators).
set_option backward.isDefEq.respectTransparency false in
/-- **Two-sided δ-cup combinator, `δ_S`-positive / `δ_T`-seam regime**
(`m = 1`, so `q - 1 = 0`).  This is the `m = 1` branch of the machine-checked
regime case split inside `profiniteCup_delta_both`.  Here `δ_S` at degree `1` is
positive (`tateProfiniteδPos`) and `δ_T` at degree `q - 1 = 0` is the seam
`Ĥ⁰(T.X₃) ⟶ H¹(T.X₁)` (`tateProfiniteδSeam`, at `U₀ = UT`).  This is the parent
`i = 2` seam: `δ_S pos(1) + δ_T seam(0)`, handled as `Ĥ⁰ → H¹`.  Peel `δ_S` with
`tateProfiniteι_comp_δPos`, peel the seam factor at layer `W = UT` via the seam
micro-bridge, and close with the finite `CFT.Cup.tateCup_delta_both_eval`. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a)
-- (regime δ_S pos / δ_T seam, m = 1; parent i=2 seam)
-- Length (~170 lines): graded commutativity of both cups, then the braided morphism identity
-- `hG` by joint-epi descent (`tensor_tateProfiniteι_hom_ext`) to a per-layer `core`, closed by the
-- finite L2 bridge `profiniteLayerCup_delta_both_pos_seam`. Extracted: the seam peel of `bswL`
-- (`bswL_seam_peel`). The remaining per-layer peel of `bswR` and the sign algebra are specific to
-- the `m = q = 1` literals. The descent tail repeats in the sibling combinators; a generic descent
-- lemma would need the whole morphism as a parameter and buys little. Not circular.
theorem profiniteCup_delta_both_pos_seam
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C)
    (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (hann : MonoidalCategory.tensorHom S.f T.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (US : OpenNormalSubgroup G)
    (hS₁ : IsFixedBy S.X₁ (US : Subgroup G)) (hS₂ : IsFixedBy S.X₂ (US : Subgroup G))
    (hS₃ : IsFixedBy S.X₃ (US : Subgroup G))
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hmreg : m = 1)
    (cupRight : tateProfinite S.X₁ (m + 1) ⊗ tateProfinite T.X₃ (q - 1) ⟶
        tateProfinite C ((m + 1) + (q - 1)))
    (cupLeft : tateProfinite S.X₃ m ⊗ tateProfinite T.X₁ q ⟶ tateProfinite C (m + q))
    (hcupRight : IsProfiniteEvalCupPairing S.X₁ T.X₃ C φ_right (m + 1) (q - 1) cupRight)
    (hcupLeft : IsProfiniteEvalCupPairing S.X₃ T.X₁ C φ_left m q cupLeft)
    (ahat : tateProfinite S.X₃ m)
    (α : tateProfinite T.X₃ (q - 1)) :
    (eqToHom (show tateProfinite C ((m + 1) + (q - 1)) = tateProfinite C (m + q) from by
          rw [show (m + 1) + (q - 1) = m + q from by ring])).hom
        (cupRight.hom
          (((tateProfiniteδ S hS US hS₁ hS₂ hS₃ m).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ m.natAbs) •
          cupLeft.hom
            (ahat ⊗ₜ[ℤ]
              (eqToHom (show tateProfinite T.X₁ ((q - 1) + 1) = tateProfinite T.X₁ q from by
                    rw [show (q - 1) + 1 = q from by ring])).hom
                ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (q - 1)).hom α)) = 0 := by
  classical
  subst hmreg
  obtain rfl : q = 1 := by omega
  -- **Braided Tate-first profinite cups** for the two braided factors.  `cupRight`
  -- (`S.X₁(1+1) ⊗ T.X₃(1-1)`) is the SWAPPED case (positive first, Tate second), obtained
  -- from `exists_profiniteCupPairing` for the braided pairing `(β).hom ≫ φ_right`.
  -- `cupLeft` (`S.X₃(1) ⊗ T.X₁(1)`) is the POSITIVE-POSITIVE case, obtained from
  -- `exists_profiniteCupPairingPos` for the braided pairing `(β).hom ≫ φ_left`.
  obtain ⟨bswR, hbswR⟩ := exists_profiniteCupPairing T.X₃ S.X₁ C
      ((β_ T.X₃ S.X₁).hom ≫ φ_right) (1 - 1) (1 + 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨bswL, hbswL⟩ := exists_profiniteCupPairingPos T.X₁ S.X₃ C
      ((β_ T.X₁ S.X₃).hom ≫ φ_left) 1 1 (by norm_num) (by norm_num)
  -- **Graded-commutativity** of the two braided cups.  `cupRight` uses the swapped
  -- variant `profiniteCupSwapped_graded_comm` (second factor degree `0 ≤ 0`);
  -- `cupLeft` uses the NEW both-positive `profiniteCupPos_graded_comm`
  -- (`profinite-cup-9-1-3-1`), which is the only graded-comm available for the
  -- positive-positive `cupLeft` (the swapped variant's `q ≤ 0` hypothesis fails).
  have hcupRight_eq := (hcupRight.2.1 (by norm_num) (by norm_num) (by norm_num)).trans
    (profiniteCupSwapped_graded_comm S.X₁ T.X₃ C φ_right (1 + 1) (1 - 1)
      (by norm_num) (by norm_num) (by norm_num) bswR hbswR)
  have hcupLeft_eq := profiniteCupPos_graded_comm S.X₃ T.X₁ C φ_left 1 1
    (by norm_num) (by norm_num) cupLeft
    (fun U => hcupLeft.2.2 (by norm_num) (by norm_num) U) bswL hbswL
  -- **Braided morphism-level identity** `Gmor = 0` on `T.X₃(0) ⊗ S.X₃(1)` (T-first
  -- order).  This is the seam analogue of the pos/neg `hG`: the positive `δ_S` factor
  -- (now the SECOND slot) is descended by joint-epi `tensor_tateProfiniteι_hom_ext`;
  -- the seam `δ_T` is peeled by `tateProfiniteδSeam_peel` (`profinite-cup-9-1-5`) and
  -- the per-layer core closes with `profiniteLayerCup_delta_both_pos_seam`
  -- (`profinite-cup-9-1-6`).  Deferred to the dedicated descent child.
  have hG :
      (((-1 : ℤ) ^ (((1 + 1 : ℤ) * (1 - 1)).natAbs)) •
        (MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (1 - 1)))
            (tateProfiniteδ S hS US hS₁ hS₂ hS₃ 1) ≫
          bswR ≫ eqToHom (congrArg (tateProfinite C)
            (show (1 - 1) + (1 + 1) = 1 + 1 from by ring)))
      + ((-1 : ℤ) ^ (1 : ℤ).natAbs) • ((-1 : ℤ) ^ ((1 * 1 : ℤ).natAbs)) •
        (MonoidalCategory.tensorHom
            (tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (1 - 1) ≫
              eqToHom (congrArg (tateProfinite T.X₁) (show (1 - 1) + 1 = 1 from by ring)))
            (𝟙 (tateProfinite S.X₃ 1)) ≫
          bswL ≫ eqToHom (congrArg (tateProfinite C)
            (show 1 + 1 = 1 + 1 from by ring)))
        = 0) := by
    have hn_s : ¬ (1 : ℤ) ≤ 0 := by norm_num
    -- **Sign reconciliation** at `m = q = 1`: the coupled sign `(-1)^{(1+1)(1-1)}`
    -- equals the product of the two graded-comm signs `(-1)^1·(-1)^{1·1}` and the
    -- finite L2 sign `(-1)^{1-1}` (all `= 1` at these literals).
    have hsign : ((-1 : ℤ) ^ (((1 + 1 : ℤ) * (1 - 1)).natAbs))
        = ((-1 : ℤ) ^ (1 : ℤ).natAbs) * ((-1 : ℤ) ^ ((1 * 1 : ℤ).natAbs))
          * ((-1 : ℤ) ^ ((1 - 1 : ℤ).natAbs)) := by norm_num
    -- **Per-layer core** (`W ≤ US`, `W ≤ UT`): precompose with the level-`W` coprojection
    -- on the positive `S.X₃` factor (SECOND slot) and close with the finite L2 seam bridge
    -- `profiniteLayerCup_delta_both_pos_seam` (`profinite-cup-9-1-6`).
    have core : ∀ (W : OpenNormalSubgroup G), W ≤ US → W ≤ UT →
        MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (1 - 1)))
            (tateProfiniteι S.X₃ 1 hn_s W) ≫
          (((-1 : ℤ) ^ (((1 + 1 : ℤ) * (1 - 1)).natAbs)) •
            (MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (1 - 1)))
                (tateProfiniteδ S hS US hS₁ hS₂ hS₃ 1) ≫
              bswR ≫ eqToHom (congrArg (tateProfinite C)
                (show (1 - 1) + (1 + 1) = 1 + 1 from by ring)))
          + ((-1 : ℤ) ^ (1 : ℤ).natAbs) • ((-1 : ℤ) ^ ((1 * 1 : ℤ).natAbs)) •
            (MonoidalCategory.tensorHom
                (tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (1 - 1) ≫
                  eqToHom (congrArg (tateProfinite T.X₁) (show (1 - 1) + 1 = 1 from by ring)))
                (𝟙 (tateProfinite S.X₃ 1)) ≫
              bswL ≫ eqToHom (congrArg (tateProfinite C)
                (show 1 + 1 = 1 + 1 from by ring)))) = 0 := by
      intro W hWS hWT
      have : (W : Subgroup G).Normal := W.isNormal'
      -- Finite L2 two-sided δ-Leibniz at level `W` (m = 1 seam regime).
      have : NeZero (((1 : ℤ) - 1) + 1).toNat := ⟨by norm_num⟩
      have hL2 := profiniteLayerCup_delta_both_pos_seam S T hS hT C φ φ_right φ_left
        hann hleft hright US UT hS₁ hS₂ hS₃ hT₁ hT₂ hT₃ 1 1 (by norm_num) (by norm_num) W hWS hWT
      -- **L1 positive peel** of the right (braided) cup `bswR` over the `S.X₃` factor
      -- (SECOND slot), giving the finite-layer connecting-map shape of `hL2`'s B summand.
      have hE1 :
          MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (1 - 1)))
              (tateProfiniteι S.X₃ 1 hn_s W) ≫
            (((-1 : ℤ) ^ (((1 + 1 : ℤ) * (1 - 1)).natAbs)) •
              (MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (1 - 1)))
                  (tateProfiniteδ S hS US hS₁ hS₂ hS₃ 1) ≫
                bswR ≫ eqToHom (congrArg (tateProfinite C)
                  (show (1 - 1) + (1 + 1) = 1 + 1 from by ring))))
          = ((-1 : ℤ) ^ (((1 + 1 : ℤ) * (1 - 1)).natAbs)) •
              (MonoidalCategory.tensorHom (tateProfiniteπ T.X₃ (1 - 1) (by norm_num) W)
                  (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
                      (1 : ℤ).toNat)) ≫
                (MonoidalCategory.tensorHom
                    (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (1 - 1)))
                    ((finiteLayerConnectingNatTrans S hS US hS₁ hS₂ hS₃ 1 (by norm_num)).app
                        (Opposite.op ⟨W, hWS⟩)) ≫
                  profiniteLayerCup T.X₃ S.X₁ C ((β_ T.X₃ S.X₁).hom ≫ φ_right)
                      (1 - 1) (1 + 1) (by norm_num) (by norm_num) W ≫
                    eqToHom (congrArg
                      (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                          d.toNat)
                      (show (1 - 1) + (1 + 1) = 1 + 1 from by ring))) ≫
                  tateProfiniteι C (1 + 1) (by norm_num) W) := by
        rw [Preadditive.comp_zsmul]
        congr 1
        rw [tateProfiniteδ_pos S hS US hS₁ hS₂ hS₃ 1 (by norm_num),
          ← Category.assoc (MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (1 - 1)))
              (tateProfiniteι S.X₃ 1 hn_s W)),
          MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
          tateProfiniteι_comp_δPos S hS US hS₁ hS₂ hS₃ 1 (by norm_num) W hWS,
          tensorHom_comp_id_snd (𝟙 (tateProfinite T.X₃ (1 - 1))),
          Category.assoc, reassoc_of% (hbswR W),
          tateProfiniteι_deg_cast C (show (1 - 1) + (1 + 1) = 1 + 1 from by ring)
            (by norm_num) (by norm_num) W]
        simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
          Category.id_comp, Category.comp_id]
        erw [Category.comp_id]
      -- **L1 seam peel** of the left (braided) cup `bswL` over the `S.X₃` factor,
      -- feeding the seam `δ_T` through `tateProfiniteδSeam_peel` and reconciling the
      -- comparison-iso/degree casts of `hL2`'s A summand.
      have hE2 := bswL_seam_peel S T hT C φ_left UT hT₁ hT₂ hT₃ hn_s bswL hbswL W hWT
      rw [Preadditive.comp_add, hE1, hE2]
      -- Sandwich the finite L2 identity by the shared `(π_{T.X₃} ⊗ 𝟙)` prefix and `ι_C`
      -- suffix, then close by the sign algebra `hsign`.
      have hexpand := congrArg
        (fun z => ((-1 : ℤ) ^ (1 : ℤ).natAbs) • ((-1 : ℤ) ^ ((1 * 1 : ℤ).natAbs)) •
          (MonoidalCategory.tensorHom (tateProfiniteπ T.X₃ (1 - 1) (by norm_num) W)
              (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) (1 : ℤ).toNat)) ≫
            z ≫ tateProfiniteι C (1 + 1) (by norm_num) W)) hL2
      simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
        Preadditive.zsmul_comp, Category.assoc, Limits.comp_zero, Limits.zero_comp,
        smul_add, smul_zero] at hexpand
      rw [hsign, mul_smul, mul_smul]
      simp only [Category.assoc] at hexpand ⊢
      exact (add_comm _ _).trans hexpand
    -- **Descent** over the positive `S.X₃` factor (SECOND slot) via the right-slot joint
    -- epimorphism `tensor_tateProfiniteι_hom_ext`, factoring each coprojection through
    -- level `W = US ⊓ UT ⊓ U`.
    refine tensor_tateProfiniteι_hom_ext (A := S.X₃) 1 hn_s _ 0 ?_
    intro U
    set W : OpenNormalSubgroup G := US ⊓ UT ⊓ U with hWdef
    have hWU : W ≤ U := inf_le_right
    have hWUS : W ≤ US := le_trans inf_le_left inf_le_left
    have hWUT : W ≤ UT := le_trans inf_le_left inf_le_right
    have hWUsub : (W : Subgroup G) ≤ (U : Subgroup G) := by exact_mod_cast hWU
    have : (U : Subgroup G).Normal := U.isNormal'
    have : (W : Subgroup G).Normal := W.isNormal'
    have hfact : tateProfiniteι S.X₃ 1 hn_s U
        = inflationMap (A := S.X₃) hWUsub (1 : ℤ).toNat ≫ tateProfiniteι S.X₃ 1 hn_s W := by
      rw [show inflationMap (A := S.X₃) hWUsub (1 : ℤ).toNat
            = (finiteLayerSystem S.X₃ (1 : ℤ).toNat).map (homOfLE hWU).op from rfl,
        tateProfiniteι, tateProfiniteι]
      exact (colimit.w_assoc (finiteLayerSystem S.X₃ (1 : ℤ).toNat) (homOfLE hWU).op _).symm
    rw [Limits.comp_zero, hfact,
      tensorHom_comp_id_snd (𝟙 (tateProfinite T.X₃ (1 - 1)))
        (inflationMap (A := S.X₃) hWUsub (1 : ℤ).toNat) (tateProfiniteι S.X₃ 1 hn_s W)]
    simp only [Category.assoc]
    rw [core W hWUS hWUT, Limits.comp_zero]
  -- **Element reduction**: apply `hG` to `α ⊗ₜ ahat` and rewrite the two braided cups
  -- in the goal by their graded-commutativity forms; the domain braidings become the
  -- tensor swap (`braiding_hom_apply`), matching `hG` applied to `α ⊗ₜ ahat` term-by-term.
  have hGel := congrArg
    (fun f : tateProfinite T.X₃ (1 - 1) ⊗ tateProfinite S.X₃ 1 ⟶ tateProfinite C (1 + 1) =>
      f.hom (α ⊗ₜ[ℤ] ahat)) hG
  rw [hcupRight_eq, hcupLeft_eq]
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.MonoidalCategory.braiding_hom_apply, ModuleCat.id_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at hGel ⊢
  convert hGel using 2
  · rw [LinearMap.map_smul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, eqToHom_trans]
    congr!
    first | rfl | exact Subsingleton.elim _ _
  · congr!
    first | rfl | exact Subsingleton.elim _ _

omit [TotallyDisconnectedSpace G] in
/-- **L1 positive peel of the braided right cup over the `S` factor** (step `hE1` of
`profiniteCup_delta_both_pos_neg`). At a layer `W ≤ US`, precomposing the
`δPos_S`-peeled braided cup `bswR` with the coprojection on the `S.X₃` factor equals the
finite-layer connecting map followed by the braided finite-layer cup, read on the `T.X₃`
factor through `tateProfiniteπ`: the colimit peel `tateProfiniteι_comp_δPos` followed by
the finite-layer characterization `hbswR` of `bswR`. -/
-- Length (~50 lines): one peel; the `hbridgeEq`/`hbridgeEqDom` casts are the
-- `restrictedFiniteLayerSystem` object boundary documented below. Necessary; not circular.
private lemma bswR_pos_peel
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (C : Rep ℤ G)
    (φ_right : S.X₁ ⊗ T.X₃ ⟶ C) (US : OpenNormalSubgroup G)
    (hS₁ : IsFixedBy S.X₁ (US : Subgroup G)) (hS₂ : IsFixedBy S.X₂ (US : Subgroup G))
    (hS₃ : IsFixedBy S.X₃ (US : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hmreg : 2 ≤ m) (hn_s : ¬ m ≤ 0)
    (bswR : tateProfinite T.X₃ (q - 1) ⊗ tateProfinite S.X₁ (m + 1) ⟶
        tateProfinite C ((q - 1) + (m + 1)))
    (hbswR : ∀ U : OpenNormalSubgroup G,
      MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (q - 1)))
          (tateProfiniteι S.X₁ (m + 1) (by omega) U) ≫ bswR =
        MonoidalCategory.tensorHom (tateProfiniteπ T.X₃ (q - 1) (by omega) U)
            (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₁ (U : Subgroup G)) (m + 1).toNat)) ≫
          profiniteLayerCup T.X₃ S.X₁ C ((β_ T.X₃ S.X₁).hom ≫ φ_right) (q - 1) (m + 1)
              (by omega) (by omega) U ≫
            tateProfiniteι C ((q - 1) + (m + 1)) (by omega) U)
    (W : OpenNormalSubgroup G) (hWS : W ≤ US) :
    MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (q - 1)))
        (tateProfiniteι S.X₃ m hn_s W) ≫
      (((-1 : ℤ) ^ ((m + 1) * (q - 1)).natAbs) •
        (MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (q - 1)))
            (tateProfiniteδPos S hS US hS₁ hS₂ hS₃ m (by omega)) ≫
          bswR ≫ eqToHom (congrArg (tateProfinite C)
            (show (q - 1) + (m + 1) = m + q from by ring))))
    = ((-1 : ℤ) ^ ((m + 1) * (q - 1)).natAbs) •
        (MonoidalCategory.tensorHom (tateProfiniteπ T.X₃ (q - 1) (by omega) W)
            (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat)) ≫
          (MonoidalCategory.tensorHom
              (𝟙 (tateCohomology (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) (q - 1)))
              ((finiteLayerConnectingNatTrans S hS US hS₁ hS₂ hS₃ m (by omega)).app
                  (Opposite.op ⟨W, hWS⟩)) ≫
            profiniteLayerCup T.X₃ S.X₁ C ((β_ T.X₃ S.X₁).hom ≫ φ_right)
                (q - 1) (m + 1) (by omega) (by omega) W ≫
              eqToHom (congrArg
                (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                    d.toNat)
                (show (q - 1) + (m + 1) = m + q from by ring))) ≫
            tateProfiniteι C (m + q) (by omega) W) := by
  -- L1 positive peel `ι_{S.X₃} ≫ δPos_S = .app ≫ ι_{S.X₁ (m+1)}`
  -- (`tateProfiniteι_comp_δPos`), then split off the `.app` factor. The bare composite `.app
  -- ≫ ι_{S.X₁}` carries the intermediate object `(restrictedFiniteLayerSystem …).obj …`,
  -- defeq but NOT syntactically the `groupCohomology (Rep.quotientToInvariants S.X₁ W)
  -- (m+1).toNat` domain of the fresh `ι_{S.X₁}`, so a plain `rw`-split cannot match it and an
  -- `erw` defeq-split `whnf`-loops over the giant profinite objects.  We insert the genuine
  -- (defeq) equality `hbridgeEq` between the `.app` codomain and the `ι_{S.X₁}` domain
  -- as an `eqToHom` bridge: `.app ≫ eqToHom hbridgeEq` has codomain SYNTACTICALLY equal
  -- to `ι_{S.X₁}`'s domain, so the `tensorHom_comp_id_snd` / `id_tensorHom_comp_tensorHom_id`
  -- `rw`-splits match by cheap syntactic keying.  `eqToHom hbridgeEq` is a defeq cast, so
  -- the final `rfl` reconciles the `.app ≫ eqToHom` forms with the committed bare-`.app` RHS.
  have hbridgeEq :
      (restrictedFiniteLayerSystem S.X₁ US (m + 1).toNat).obj (Opposite.op ⟨W, hWS⟩)
        = groupCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) (m + 1).toNat :=
            rfl
  -- Companion domain-side bridge (`.app`'s domain vs the `ι_{S.X₃}` domain), so `hpeel`
  -- is an equation between morphisms with the SAME (syntactic) domain and codomain,
  -- keeping the ambient `tensorHom` well-keyed for the `rw`-split.
  have hbridgeEqDom :
      groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat
        = (restrictedFiniteLayerSystem S.X₃ US m.toNat).obj (Opposite.op ⟨W, hWS⟩) := rfl
  have hpeel : tateProfiniteι S.X₃ m hn_s W ≫
        tateProfiniteδPos S hS US hS₁ hS₂ hS₃ m (by omega)
      = (eqToHom hbridgeEqDom ≫
          (finiteLayerConnectingNatTrans S hS US hS₁ hS₂ hS₃ m (by omega)).app
            (Opposite.op ⟨W, hWS⟩) ≫ eqToHom hbridgeEq) ≫
          tateProfiniteι S.X₁ (m + 1) (by omega) W := by
    rw [tateProfiniteι_comp_δPos S hS US hS₁ hS₂ hS₃ m (by omega) W hWS]
    rfl
  rw [Preadditive.comp_zsmul]
  congr 1
  rw [← Category.assoc (MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (q - 1)))
        (tateProfiniteι S.X₃ m hn_s W)),
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hpeel,
    tensorHom_comp_id_snd (𝟙 (tateProfinite T.X₃ (q - 1)))
      (eqToHom hbridgeEqDom ≫
        (finiteLayerConnectingNatTrans S hS US hS₁ hS₂ hS₃ m (by omega)).app
          (Opposite.op ⟨W, hWS⟩) ≫ eqToHom hbridgeEq)
      (tateProfiniteι S.X₁ (m + 1) (by omega) W)]
  simp only [Category.assoc]
  rw [reassoc_of% (hbswR W)]
  rw [tateProfiniteι_deg_cast C (show (q - 1) + (m + 1) = m + q from by ring)
    (by omega) (by omega) W]
  rw [reassoc_of% (id_tensorHom_comp_tensorHom_id
    (tateProfiniteπ T.X₃ (q - 1) (by omega) W)
    (eqToHom hbridgeEqDom ≫
      (finiteLayerConnectingNatTrans S hS US hS₁ hS₂ hS₃ m (by omega)).app
        (Opposite.op ⟨W, hWS⟩) ≫ eqToHom hbridgeEq))]
  rfl

omit [TotallyDisconnectedSpace G] in
-- `respectTransparency false`: the peel composes `tateProfiniteπ` with the finite-layer Tate
-- connecting map across the `(tateCohomologyFunctor _).obj (Rep.quotientToInvariants _ W)` vs
-- `tateCohomology (T.map (quotientToInvariantsFunctor W)).Xⱼ` boundary, which the
-- `comp_tensorHom_id_fst` rewrites only match at default transparency.
set_option backward.isDefEq.respectTransparency false in
/-- **L1 negative peel of the braided left cup over the `T` factor** (step `hE2` of
`profiniteCup_delta_both_pos_neg`). At a layer `W ≤ UT`, precomposing the
`δNeg_T`-peeled braided cup `bswL` with the coprojection on the `S.X₃` factor equals the
finite-layer Tate connecting map followed by the braided finite-layer cup, read on the
`T.X₃` factor through `tateProfiniteπ`: the finite-layer characterization `hbswL`, the
limit peel `tateProfiniteδNeg_comp_π` and the degree-cast reconciliation of the cup. -/
-- Length (~70 lines): a single peel, each rewrite moving one factor (`hbswL`, the degree cast
-- `tateProfiniteπ_deg_cast`, `tateProfiniteδNeg_comp_π`, the cup degree cast `hcupL_cast`);
-- necessary. The degree cast of `profiniteLayerCup` (`hcupL_cast`) is the API gap noted at
-- `profiniteLayerCup_delta_both`. Not circular.
private lemma bswL_neg_peel
    (S T : ShortComplex (Rep ℤ G)) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hmreg : 2 ≤ m) (hn_s : ¬ m ≤ 0)
    (bswL : tateProfinite T.X₁ q ⊗ tateProfinite S.X₃ m ⟶ tateProfinite C (q + m))
    (hbswL : ∀ U : OpenNormalSubgroup G,
      MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₁ q))
          (tateProfiniteι S.X₃ m (by omega) U) ≫ bswL =
        MonoidalCategory.tensorHom (tateProfiniteπ T.X₁ q (by omega) U)
            (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (U : Subgroup G)) m.toNat)) ≫
          profiniteLayerCup T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left) q m
              (by omega) (by omega) U ≫
            tateProfiniteι C (q + m) (by omega) U)
    (W : OpenNormalSubgroup G) (hWT : W ≤ UT) :
    MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (q - 1)))
        (tateProfiniteι S.X₃ m hn_s W) ≫
      (((-1 : ℤ) ^ m.natAbs) • ((-1 : ℤ) ^ (m * q).natAbs) •
        (MonoidalCategory.tensorHom
            (tateProfiniteδNeg T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega) ≫
              eqToHom (congrArg (tateProfinite T.X₁) (show (q - 1) + 1 = q from by ring)))
            (𝟙 (tateProfinite S.X₃ m)) ≫
          bswL ≫ eqToHom (congrArg (tateProfinite C)
            (show q + m = m + q from by ring))))
    = ((-1 : ℤ) ^ m.natAbs) • ((-1 : ℤ) ^ (m * q).natAbs) •
        (MonoidalCategory.tensorHom (tateProfiniteπ T.X₃ (q - 1) (by omega) W)
            (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat)) ≫
          (MonoidalCategory.tensorHom
              (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT) (q - 1))
              (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat)) ≫
            profiniteLayerCup T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left)
                ((q - 1) + 1) m (by omega) (by omega) W ≫
              eqToHom (congrArg
                (fun d : ℤ => groupCohomology (Rep.quotientToInvariants C (W : Subgroup G))
                    d.toNat)
                (show ((q - 1) + 1) + m = m + q from by ring))) ≫
            tateProfiniteι C (m + q) (by omega) W) := by
  -- Peel the two graded-comm scalars `cm`, `cL`.
  rw [Preadditive.comp_zsmul, Preadditive.comp_zsmul]
  congr 2
  -- L1 interchange: move the coprojection `ι S.X₃` (second slot) past the
  -- first-slot `δNeg_T ≫ e_T`, so `(𝟙 ⊗ ι) ≫ ((δNeg ≫ e_T) ⊗ 𝟙)` becomes
  -- `((δNeg ≫ e_T) ⊗ 𝟙) ≫ (𝟙 ⊗ ι)`.
  rw [reassoc_of% (id_tensorHom_comp_tensorHom_id
      (tateProfiniteδNeg T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega) ≫
        eqToHom (congrArg (tateProfinite T.X₁) (show (q - 1) + 1 = q from by ring)))
      (tateProfiniteι S.X₃ m hn_s W))]
  -- Apply the braided cup L1 characterization `hbswL W` (Tate factor `T.X₁`
  -- first, positive factor `S.X₃` second).
  rw [reassoc_of% (hbswL W)]
  -- Fuse `((δNeg ≫ e_T) ⊗ 𝟙) ≫ (π_{T.X₁} ⊗ 𝟙)` into a single first-slot map.
  rw [← Category.assoc (MonoidalCategory.tensorHom
        (tateProfiniteδNeg T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega) ≫
          eqToHom (congrArg (tateProfinite T.X₁) (show (q - 1) + 1 = q from by ring)))
        (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat))),
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  -- Move `e_T` past the limit projection `π_{T.X₁}` (`tateProfiniteπ_deg_cast`):
  -- `e_T ≫ π_{T.X₁ q}` becomes `π_{T.X₁ ((q-1)+1)} ≫ e'`.
  rw [Category.assoc (tateProfiniteδNeg T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega))
        (eqToHom (congrArg (tateProfinite T.X₁) (show (q - 1) + 1 = q from by ring)))
        (tateProfiniteπ T.X₁ q (by omega) W),
    tateProfiniteπ_deg_cast T.X₁ (show (q - 1) + 1 = q from by ring)
      (by omega) (by omega) W]
  -- Peel `δNeg_T` against the projection: `δNeg_T ≫ π_{T.X₁ ((q-1)+1)}` becomes
  -- `π_{T.X₃ (q-1)} ≫ tateδ_T (q-1)` (`tateProfiniteδNeg_comp_π`).
  rw [reassoc_of% (tateProfiniteδNeg_comp_π T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)
      ⟨W, hWT⟩)]
  -- `reassoc_of%` leaves the first slot left-associated as `(π_{T.X₃} ≫ tateδ_T) ≫ e'`;
  -- split off the trailing `e'` first, then split `π_{T.X₃} ≫ tateδ_T`.
  rw [comp_tensorHom_id_fst (tateProfiniteπ T.X₃ (q - 1) (by omega) W)
      (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT) (q - 1) ≫
        eqToHom (congrArg (fun d : ℤ =>
          (_root_.tateCohomologyFunctor d).obj
              (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
          (show (q - 1) + 1 = q from by ring)))
      (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat)),
    comp_tensorHom_id_fst (TateCohomology.δ (layerShortExact T hT UT hT₁ hT₂ hT₃ W hWT)
        (q - 1))
      (eqToHom (congrArg (fun d : ℤ =>
        (_root_.tateCohomologyFunctor d).obj (Rep.quotientToInvariants T.X₁ (W : Subgroup G)))
        (show (q - 1) + 1 = q from by ring)))
      (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat))]
  -- Reconcile the braided cup degree `q` with the committed RHS degree
  -- `(q-1)+1`: absorb the residual `e'` degree cast into the cup.
  have hcupL_cast : ∀ (a : ℤ) (hae : (q - 1) + 1 = a) (hqa : 1 ≤ a + m),
      MonoidalCategory.tensorHom
          (eqToHom (congrArg (fun d : ℤ =>
            (_root_.tateCohomologyFunctor d).obj
                (Rep.quotientToInvariants T.X₁ (W : Subgroup G))) hae))
          (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat)) ≫
        profiniteLayerCup T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left) a m (by omega) hqa W
      = profiniteLayerCup T.X₁ S.X₃ C ((β_ T.X₁ S.X₃).hom ≫ φ_left) ((q - 1) + 1) m
            (by omega) (by omega) W ≫
          eqToHom (congrArg (fun d : ℤ =>
              groupCohomology (Rep.quotientToInvariants C (W : Subgroup G)) d.toNat)
            (show ((q - 1) + 1) + m = a + m from by rw [hae])) := by
    intro a hae hqa
    subst hae
    simp
  simp only [Category.assoc]
  rw [reassoc_of% (hcupL_cast q (show (q - 1) + 1 = q from by ring) (by omega))]
  -- Collapse the trailing target degree casts through `ι_C`.
  rw [tateProfiniteι_deg_cast C (show q + m = m + q from by ring)
      (by omega) (by omega) W]
  simp only [eqToHom_trans_assoc]

-- `respectTransparency false`: the negative L1 peel of `bswL` composes `tateProfiniteπ`
-- with the finite-layer `tateδ` across the `Ĥ = H` / `Rep.quotientToInvariants` vs `(T.map …)`
-- defeq boundary (same as the sibling `profiniteCup_delta_both_neg_pos`); the higher defeq
-- transparency lets the `comp_tensorHom_id_fst`/`hcupL_cast` rewrites see through it.
set_option backward.isDefEq.respectTransparency false in
/-- **Two-sided δ-cup combinator, `δ_S`-positive / `δ_T`-negative regime**
(`m ≥ 2`, so `q - 1 = 1 - m ≤ -1`).  This is the `m ≥ 2` branch of the machine-
checked regime case split inside `profiniteCup_delta_both`: `tateProfiniteδ S … m`
and `tateProfiniteδ T … (q-1)` are resolved to `tateProfiniteδPos S …` (degree
`m ≥ 1`) and `tateProfiniteδNeg T …` (degree `q-1 ≤ -1`) by `tateProfiniteδ_pos` /
`tateProfiniteδ_neg`.  Peel `δPos` with `tateProfiniteι_comp_δPos`, peel `δNeg`
with `tateProfiniteδNeg_comp_π`, expand both cups by their
`IsProfiniteEvalCupPairing` characterization, and close on each finite layer with
the sorry-free finite `CFT.Cup.tateCup_delta_both_eval`. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a) (regime δ_S pos / δ_T neg, m ≥ 2)
-- Length (~145 lines): graded commutativity of both swapped cups, the sign reconciliation
-- `hsign`, and the braided identity `hG` by joint-epi descent to a per-layer `core`. Extracted:
-- both L1 peels (`bswR_pos_peel`, `bswL_neg_peel`). What remains is the assembly of the finite L2
-- bridge with the two peels and the descent; necessary. Not circular.
theorem profiniteCup_delta_both_pos_neg
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C)
    (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (hann : MonoidalCategory.tensorHom S.f T.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (US : OpenNormalSubgroup G)
    (hS₁ : IsFixedBy S.X₁ (US : Subgroup G)) (hS₂ : IsFixedBy S.X₂ (US : Subgroup G))
    (hS₃ : IsFixedBy S.X₃ (US : Subgroup G))
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hmreg : 2 ≤ m)
    (cupRight : tateProfinite S.X₁ (m + 1) ⊗ tateProfinite T.X₃ (q - 1) ⟶
        tateProfinite C ((m + 1) + (q - 1)))
    (cupLeft : tateProfinite S.X₃ m ⊗ tateProfinite T.X₁ q ⟶ tateProfinite C (m + q))
    (hcupRight : IsProfiniteEvalCupPairing S.X₁ T.X₃ C φ_right (m + 1) (q - 1) cupRight)
    (hcupLeft : IsProfiniteEvalCupPairing S.X₃ T.X₁ C φ_left m q cupLeft)
    (ahat : tateProfinite S.X₃ m)
    (α : tateProfinite T.X₃ (q - 1)) :
    (eqToHom (show tateProfinite C ((m + 1) + (q - 1)) = tateProfinite C (m + q) from by
          rw [show (m + 1) + (q - 1) = m + q from by ring])).hom
        (cupRight.hom
          (((tateProfiniteδPos S hS US hS₁ hS₂ hS₃ m (by omega)).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ m.natAbs) •
          cupLeft.hom
            (ahat ⊗ₜ[ℤ]
              (eqToHom (show tateProfinite T.X₁ ((q - 1) + 1) = tateProfinite T.X₁ q from by
                    rw [show (q - 1) + 1 = q from by ring])).hom
                ((tateProfiniteδNeg T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)).hom α)) = 0 := by
  classical
  have hp_right : (1 : ℤ) ≤ m + 1 := by omega
  have hj_right : q - 1 ≤ 0 := by omega
  have hpj_right : (1 : ℤ) ≤ (m + 1) + (q - 1) := by omega
  have hp_left : (1 : ℤ) ≤ m := by omega
  have hj_left : q ≤ 0 := by omega
  have hpj_left : (1 : ℤ) ≤ m + q := by omega
  have hn_s : ¬ m ≤ 0 := by omega
  -- **Braided Tate-first profinite cups** for the two swapped factors: obtained from
  -- `exists_profiniteCupPairing` for the braided pairings `(β).hom ≫ φ_·`. These are the
  -- cups appearing in the graded-commutativity characterization of the two swapped cups.
  obtain ⟨bswR, hbswR⟩ := exists_profiniteCupPairing T.X₃ S.X₁ C
      ((β_ T.X₃ S.X₁).hom ≫ φ_right) (q - 1) (m + 1) (by omega) (by omega) (by omega)
  obtain ⟨bswL, hbswL⟩ := exists_profiniteCupPairing T.X₁ S.X₃ C
      ((β_ T.X₁ S.X₃).hom ≫ φ_left) q m (by omega) (by omega) (by omega)
  -- **Graded-commutativity** (`profiniteCupSwapped_graded_comm`): both cups are swapped
  -- (positive first, Tate second), so each is `(-1)^{p·j}` times the braided Tate-first cup.
  have hcupRight_eq := (hcupRight.2.1 hp_right hj_right hpj_right).trans
    (profiniteCupSwapped_graded_comm S.X₁ T.X₃ C φ_right (m + 1) (q - 1)
      hp_right hj_right hpj_right bswR hbswR)
  have hcupLeft_eq := (hcupLeft.2.1 hp_left hj_left hpj_left).trans
    (profiniteCupSwapped_graded_comm S.X₃ T.X₁ C φ_left m q
      hp_left hj_left hpj_left bswL hbswL)
  -- **Braided morphism-level identity** `Gmor = 0` on `T.X₃ ⊗ S.X₃` (T-first order).
  -- The domain braiding is factored out at the end; here we descend over the positive
  -- `S.X₃` factor (now the SECOND slot) exactly as the neg/pos template descends over `T.X₃`.
  have hG :
      (((-1 : ℤ) ^ ((m + 1) * (q - 1)).natAbs) •
        (MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (q - 1)))
            (tateProfiniteδPos S hS US hS₁ hS₂ hS₃ m (by omega)) ≫
          bswR ≫ eqToHom (congrArg (tateProfinite C)
            (show (q - 1) + (m + 1) = m + q from by ring)))
      + ((-1 : ℤ) ^ m.natAbs) • ((-1 : ℤ) ^ (m * q).natAbs) •
        (MonoidalCategory.tensorHom
            (tateProfiniteδNeg T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega) ≫
              eqToHom (congrArg (tateProfinite T.X₁) (show (q - 1) + 1 = q from by ring)))
            (𝟙 (tateProfinite S.X₃ m)) ≫
          bswL ≫ eqToHom (congrArg (tateProfinite C)
            (show q + m = m + q from by ring)))
        = 0) := by
    -- **Sign reconciliation**: the coupled sign `(-1)^{(m+1)(q-1)}` equals the product
    -- of the two graded-comm signs `(-1)^m · (-1)^{mq}` and the finite L2 sign `(-1)^{q-1}`.
    have hsign : ((-1 : ℤ) ^ ((m + 1) * (q - 1)).natAbs)
        = ((-1 : ℤ) ^ m.natAbs) * ((-1 : ℤ) ^ (m * q).natAbs) * ((-1 : ℤ) ^ (q - 1).natAbs) := by
      rcases Int.even_or_odd m with hm2 | hm2
      · have hqe : Even q := by rcases hm2 with ⟨t, ht⟩; exact ⟨1 - t, by omega⟩
        have h1 : Odd ((m + 1) * (q - 1)) := (hm2.add_one).mul (hqe.sub_odd odd_one)
        have h2 : Even (m * q) := hm2.mul_right q
        have h3 : Odd (q - 1) := hqe.sub_odd odd_one
        rw [(Int.natAbs_odd.mpr h1).neg_one_pow, (Int.natAbs_even.mpr hm2).neg_one_pow,
          (Int.natAbs_even.mpr h2).neg_one_pow, (Int.natAbs_odd.mpr h3).neg_one_pow]
        ring
      · have hqe : Odd q := by rcases hm2 with ⟨t, ht⟩; exact ⟨-t, by omega⟩
        have h1 : Even ((m + 1) * (q - 1)) := (hm2.add_one).mul_right (q - 1)
        have h2 : Odd (m * q) := hm2.mul hqe
        have h3 : Even (q - 1) := hqe.sub_odd odd_one
        rw [(Int.natAbs_even.mpr h1).neg_one_pow, (Int.natAbs_odd.mpr hm2).neg_one_pow,
          (Int.natAbs_odd.mpr h2).neg_one_pow, (Int.natAbs_even.mpr h3).neg_one_pow]
        ring
    -- **Per-layer core** (`W ≤ US`, `W ≤ UT`): precompose with the level-`W` coprojection on
    -- the positive `S.X₃` factor (SECOND slot) and close with the finite L2 bridge
    -- `profiniteLayerCup_delta_both_pos_neg` (child `profinite-cup-9-1-4-1`).
    have core : ∀ (W : OpenNormalSubgroup G), W ≤ US → W ≤ UT →
        MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (q - 1)))
            (tateProfiniteι S.X₃ m hn_s W) ≫
          (((-1 : ℤ) ^ ((m + 1) * (q - 1)).natAbs) •
            (MonoidalCategory.tensorHom (𝟙 (tateProfinite T.X₃ (q - 1)))
                (tateProfiniteδPos S hS US hS₁ hS₂ hS₃ m (by omega)) ≫
              bswR ≫ eqToHom (congrArg (tateProfinite C)
                (show (q - 1) + (m + 1) = m + q from by ring)))
          + ((-1 : ℤ) ^ m.natAbs) • ((-1 : ℤ) ^ (m * q).natAbs) •
            (MonoidalCategory.tensorHom
                (tateProfiniteδNeg T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega) ≫
                  eqToHom (congrArg (tateProfinite T.X₁) (show (q - 1) + 1 = q from by ring)))
                (𝟙 (tateProfinite S.X₃ m)) ≫
              bswL ≫ eqToHom (congrArg (tateProfinite C)
                (show q + m = m + q from by ring)))) = 0 := by
      intro W hWS hWT
      have : (W : Subgroup G).Normal := W.isNormal'
      -- Finite L2 two-sided δ-Leibniz at level `W` (pos/neg regime).
      have hL2 := profiniteLayerCup_delta_both_pos_neg S T hS hT C φ φ_right φ_left
        hann hleft hright US UT hS₁ hS₂ hS₃ hT₁ hT₂ hT₃ m q hmq (by omega) W hWS hWT
      -- **L1 positive peel** of the right (braided) cup `bswR` over the `S.X₁` factor.
      have hE1 := bswR_pos_peel S T hS C φ_right US hS₁ hS₂ hS₃ m q hmq hmreg hn_s bswR hbswR
        W hWS
      -- **L1 negative peel** of the left (braided) cup `bswL` over the `T.X₃` factor,
      -- reconciling the `(q-1)+1` vs `q` degree cast between `δNeg_T` and `bswL`.
      have hE2 := bswL_neg_peel S T hT C φ_left UT hT₁ hT₂ hT₃ m q hmq hmreg hn_s bswL hbswL
        W hWT
      rw [Preadditive.comp_add, hE1, hE2]
      -- Sandwich the finite L2 identity by the shared `(π_{T.X₃} ⊗ 𝟙)` prefix and `ι_C`
      -- suffix, then close by the sign algebra `hsign`.
      have hexpand := congrArg
        (fun z => ((-1 : ℤ) ^ m.natAbs) • ((-1 : ℤ) ^ (m * q).natAbs) •
          (MonoidalCategory.tensorHom (tateProfiniteπ T.X₃ (q - 1) (by omega) W)
              (𝟙 (groupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m.toNat)) ≫
            z ≫ tateProfiniteι C (m + q) (by omega) W)) hL2
      simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
        Preadditive.zsmul_comp, Category.assoc, Limits.comp_zero, Limits.zero_comp,
        smul_add, smul_zero] at hexpand
      rw [hsign, mul_smul, mul_smul]
      simp only [Category.assoc] at hexpand ⊢
      exact (add_comm _ _).trans hexpand
    -- **Descent** over the positive `S.X₃` factor (SECOND slot) via the right-slot joint
    -- epimorphism `tensor_tateProfiniteι_hom_ext`, factoring each coprojection through
    -- level `W = US ⊓ UT ⊓ U`.
    refine tensor_tateProfiniteι_hom_ext (A := S.X₃) m hn_s _ 0 ?_
    intro U
    set W : OpenNormalSubgroup G := US ⊓ UT ⊓ U with hWdef
    have hWU : W ≤ U := inf_le_right
    have hWUS : W ≤ US := le_trans inf_le_left inf_le_left
    have hWUT : W ≤ UT := le_trans inf_le_left inf_le_right
    have hWUsub : (W : Subgroup G) ≤ (U : Subgroup G) := by exact_mod_cast hWU
    have : (U : Subgroup G).Normal := U.isNormal'
    have : (W : Subgroup G).Normal := W.isNormal'
    have hfact : tateProfiniteι S.X₃ m hn_s U
        = inflationMap (A := S.X₃) hWUsub m.toNat ≫ tateProfiniteι S.X₃ m hn_s W := by
      rw [show inflationMap (A := S.X₃) hWUsub m.toNat
            = (finiteLayerSystem S.X₃ m.toNat).map (homOfLE hWU).op from rfl,
        tateProfiniteι, tateProfiniteι]
      exact (colimit.w_assoc (finiteLayerSystem S.X₃ m.toNat) (homOfLE hWU).op _).symm
    rw [Limits.comp_zero, hfact,
      tensorHom_comp_id_snd (𝟙 (tateProfinite T.X₃ (q - 1)))
        (inflationMap (A := S.X₃) hWUsub m.toNat) (tateProfiniteι S.X₃ m hn_s W)]
    simp only [Category.assoc]
    rw [core W hWUS hWUT, Limits.comp_zero]
  -- **Element reduction**: apply `hG` to `α ⊗ₜ ahat`, and rewrite the two swapped cups in the
  -- goal by their graded-commutativity forms.  The domain braidings become the tensor swap
  -- (`braiding_hom_apply`), so the goal matches `hG` applied to `α ⊗ₜ ahat` term-by-term.
  -- Element-level `simp` avoids the `Int.reduceNeg` simproc trip that blocks morphism-level
  -- `simp` on the graded-comm form.
  have hGel := congrArg
    (fun f : tateProfinite T.X₃ (q - 1) ⊗ tateProfinite S.X₃ m ⟶ tateProfinite C (m + q) =>
      f.hom (α ⊗ₜ[ℤ] ahat)) hG
  rw [hcupRight_eq, hcupLeft_eq]
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_smul, LinearMap.smul_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.MonoidalCategory.braiding_hom_apply, ModuleCat.id_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at hGel ⊢
  convert hGel using 2
  · rw [LinearMap.map_smul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, eqToHom_trans]
    congr!
    first | rfl | exact Subsingleton.elim _ _
  · congr!
    first | rfl | exact Subsingleton.elim _ _

/-- **General two-sided profinite δ-compatibility combinator** (fixed target
degree `m + q = 2`). This is the profinite element-level analog of the finite
morphism-level combinator `CFT.Cup.tateCup_delta_both` (`cup:delta-both-tate`(a)):
for two short exact sequences `S : 0 → S.X₁ → S.X₂ → S.X₃ → 0` and
`T : 0 → T.X₁ → T.X₂ → T.X₃ → 0` of discrete `G`-modules, a fixed target `C`, and
three coefficient pairings

* `φ  : S.X₂ ⊗ T.X₂ ⟶ C` (middle),
* `φ_right : S.X₁ ⊗ T.X₃ ⟶ C`,
* `φ_left  : S.X₃ ⊗ T.X₁ ⟶ C`,

satisfying the three commuting-square compatibilities `hann` (annihilation on the
kernel×image corner), `hleft` and `hright` (the two naturality squares relating
`φ` to `φ_left`/`φ_right` through the sequence maps), the two-sided δ-identity
`(δ_S ahat) ∪ α + (-1)^m (ahat ∪ δ_T α) = 0` holds in `H²(G, C)` for the cups
characterized by `IsProfiniteEvalCupPairing`, with `δ_S = tateProfiniteδ S` and
`δ_T = tateProfiniteδ T` the unified integral profinite connecting maps.

Clause (v) (`profiniteCup_compat_evalDelta`) is the specialization to
`S := dualSC SA C`, `T := SA`, and the evaluation pairings
`φ := evalPairing SA.X₂ C`, `φ_right := evalPairing SA.X₃ C`,
`φ_left := evalPairing SA.X₁ C`, discharging `hann`/`hleft`/`hright` from
`evalPairing_pre` and `(dualSC SA C).zero` — exactly mirroring how the finite
`tateCup_delta_both_eval` factors through `tateCup_delta_both`. The chain-level
two-sided core (independent of the pairings' provenance) is the residual proved by
`profinite-cup-9-1`. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a) (profinite element-level analog)
-- (general two-sided δ-cup combinator; target m+q=2; used by clause (v)/(v′))
theorem profiniteCup_delta_both
    (S T : ShortComplex (Rep ℤ G)) (hS : S.ShortExact) (hT : T.ShortExact) (C : Rep ℤ G)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C)
    (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (φ_left : S.X₃ ⊗ T.X₁ ⟶ C)
    (hann : MonoidalCategory.tensorHom S.f T.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ =
      MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (US : OpenNormalSubgroup G)
    (hS₁ : IsFixedBy S.X₁ (US : Subgroup G)) (hS₂ : IsFixedBy S.X₂ (US : Subgroup G))
    (hS₃ : IsFixedBy S.X₃ (US : Subgroup G))
    (UT : OpenNormalSubgroup G)
    (hT₁ : IsFixedBy T.X₁ (UT : Subgroup G)) (hT₂ : IsFixedBy T.X₂ (UT : Subgroup G))
    (hT₃ : IsFixedBy T.X₃ (UT : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2)
    (cupRight : tateProfinite S.X₁ (m + 1) ⊗ tateProfinite T.X₃ (q - 1) ⟶
        tateProfinite C ((m + 1) + (q - 1)))
    (cupLeft : tateProfinite S.X₃ m ⊗ tateProfinite T.X₁ q ⟶ tateProfinite C (m + q))
    (hcupRight : IsProfiniteEvalCupPairing S.X₁ T.X₃ C φ_right (m + 1) (q - 1) cupRight)
    (hcupLeft : IsProfiniteEvalCupPairing S.X₃ T.X₁ C φ_left m q cupLeft)
    (ahat : tateProfinite S.X₃ m)
    (α : tateProfinite T.X₃ (q - 1)) :
    (eqToHom (show tateProfinite C ((m + 1) + (q - 1)) = tateProfinite C (m + q) from by
          rw [show (m + 1) + (q - 1) = m + q from by ring])).hom
        (cupRight.hom
          (((tateProfiniteδ S hS US hS₁ hS₂ hS₃ m).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ m.natAbs) •
          cupLeft.hom
            (ahat ⊗ₜ[ℤ]
              (eqToHom (show tateProfinite T.X₁ ((q - 1) + 1) = tateProfinite T.X₁ q from by
                    rw [show (q - 1) + 1 = q from by ring])).hom
                ((tateProfiniteδ T hT UT hT₁ hT₂ hT₃ (q - 1)).hom α)) = 0 := by
  -- **Machine-checked regime case split over `m : ℤ`** (target degree `m + q = 2`).
  -- The unified integral connecting map `tateProfiniteδ` is a three-branch
  -- disjunction (`neg`/`seam`/`pos`), and at `m + q = 2` the pair `(δ_S @ m, δ_T @
  -- (q-1))` falls into exactly four qualitatively distinct regimes, each requiring a
  -- different finite-layer peel.  Split on `m`, resolving each abstract `tateProfiniteδ`
  -- to its concrete branch form (`tateProfiniteδ_neg`/`_pos`) in the non-seam regimes,
  -- and dispatch to the per-regime single-branch combinator.
  by_cases hneg : m ≤ -1
  · -- `m ≤ -1`: `δ_S` negative, `δ_T` positive (`q - 1 = 1 - m ≥ 2`).
    rw [tateProfiniteδ_neg S hS US hS₁ hS₂ hS₃ m hneg,
      tateProfiniteδ_pos T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)]
    exact profiniteCup_delta_both_neg_pos S T hS hT C φ φ_right φ_left hann hleft hright
      US hS₁ hS₂ hS₃ UT hT₁ hT₂ hT₃ m q hmq hneg cupRight cupLeft hcupRight hcupLeft ahat α
  · by_cases hz : m = 0
    · -- `m = 0`: `δ_S` seam (`Ĥ⁰ → H¹`), `δ_T` positive (`q - 1 = 1`).
      exact profiniteCup_delta_both_seam_pos S T hS hT C φ φ_right φ_left hann hleft hright
        US hS₁ hS₂ hS₃ UT hT₁ hT₂ hT₃ m q hmq hz cupRight cupLeft hcupRight hcupLeft ahat α
    · by_cases hone : m = 1
      · -- `m = 1` (parent `i = 2` seam): `δ_S` positive, `δ_T` seam (`Ĥ⁰ → H¹`).
        exact profiniteCup_delta_both_pos_seam S T hS hT C φ φ_right φ_left hann hleft hright
          US hS₁ hS₂ hS₃ UT hT₁ hT₂ hT₃ m q hmq hone cupRight cupLeft hcupRight hcupLeft ahat α
      · -- `m ≥ 2`: `δ_S` positive, `δ_T` negative (`q - 1 = 1 - m ≤ -1`).
        rw [tateProfiniteδ_pos S hS US hS₁ hS₂ hS₃ m (by omega),
          tateProfiniteδ_neg T hT UT hT₁ hT₂ hT₃ (q - 1) (by omega)]
        exact profiniteCup_delta_both_pos_neg S T hS hT C φ φ_right φ_left hann hleft hright
          US hS₁ hS₂ hS₃ UT hT₁ hT₂ hT₃ m q hmq (by omega) cupRight cupLeft hcupRight hcupLeft ahat
              α

set_option backward.isDefEq.respectTransparency.types false in
/-- **`prop:profinite-cup-compat` (v)** — two-sided δ-compatibility for the
evaluation pairing, `ℤ`-free branch (fixed target degree `m + q = 2`).

`SA : 0 → A' → A → A'' → 0` is a short exact sequence of finitely generated
`ℤ`-free discrete `G`-modules (`hX·free`/`hX·fin`); `C` is a discrete
`G`-module such that each of `Hom(A'',C) = (dualSC SA C).X₁`,
`Hom(A,C) = (dualSC SA C).X₂`, `Hom(A',C) = (dualSC SA C).X₃` is finitely
generated or level-compact (`hHom·`). In the `ℤ`-free branch the dual sequence
`dualSC SA C` is short exact; this is passed as the hypothesis `hSD` (it follows
from `A''` being `ℤ`-projective, i.e. `ℤ`-free f.g., but that derivation is not
performed here). For all integers `m, q` with `m + q = 2`, and all
`ahat ∈ Ĥ^m(G, Hom(A',C))`, `α ∈ Ĥ^{q-1}(G, A'')`,

  `(δahat) ∪ α + (-1)^m · (ahat ∪ (δα)) = 0   in H^{m+q}(G, C) = H²(G, C)`.

The degree bridge `(m+1)+(q-1) = m+q` on the first cup is carried by `eqToHom`. -/
-- blueprint.tex prop:profinite-cup-compat (v)
-- (two-sided δ-compatibility, evaluation pairing, ℤ-free branch; target m+q=2)
theorem profiniteCup_compat_evalDelta
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    -- dual SES exactness (ℤ-free branch: follows from A'' ℤ-projective; taken as hypothesis)
    (hSD : (Cup.dualSC SA C).ShortExact)
    -- SA is a sequence of finitely generated ℤ-free discrete G-modules
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hX₃free : Module.Free ℤ SA.X₃.V) (hX₃fin : Module.Finite ℤ SA.X₃.V)
    -- The blueprint's finiteness/divisibility condition on `C` (each of
    -- `Hom(A'',C), Hom(A,C), Hom(A',C)` finitely generated or level-compact) is the
    -- existence provenance for the two evaluation cups and the dual connecting map;
    -- here those data are supplied abstractly (`cupHat`, `cupAlpha`, `hSD`), so the
    -- identity is stated over that data. `IsLevelCompact` is `Type`-valued and
    -- cannot enter a `Prop`-level `f.g. ∨ level-compact` disjunction, so it is not
    -- carried as a hypothesis here; the consumer (`profinite-cup-9`) discharges it.
    -- connecting-map data: trivializing subgroups fixing the two sequences
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (UD : OpenNormalSubgroup G)
    (hD₁ : IsFixedBy (Cup.dualSC SA C).X₁ (UD : Subgroup G))
    (hD₂ : IsFixedBy (Cup.dualSC SA C).X₂ (UD : Subgroup G))
    (hD₃ : IsFixedBy (Cup.dualSC SA C).X₃ (UD : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2)
    -- the two evaluation cups, at bidegrees (m+1, q-1) and (m, q)
    (cupHat : tateProfinite (Cup.dualSC SA C).X₁ (m + 1) ⊗ tateProfinite SA.X₃ (q - 1) ⟶
        tateProfinite C ((m + 1) + (q - 1)))
    (cupAlpha : tateProfinite (Cup.dualSC SA C).X₃ m ⊗ tateProfinite SA.X₁ q ⟶
        tateProfinite C (m + q))
    (hcupHat : IsProfiniteEvalCupPairing (Cup.dualSC SA C).X₁ SA.X₃ C
        (Cup.evalPairing SA.X₃ C) (m + 1) (q - 1) cupHat)
    (hcupAlpha : IsProfiniteEvalCupPairing (Cup.dualSC SA C).X₃ SA.X₁ C
        (Cup.evalPairing SA.X₁ C) m q cupAlpha)
    (ahat : tateProfinite (Cup.dualSC SA C).X₃ m)
    (α : tateProfinite SA.X₃ (q - 1)) :
    (eqToHom (show tateProfinite C ((m + 1) + (q - 1)) = tateProfinite C (m + q) from by
          rw [show (m + 1) + (q - 1) = m + q from by ring])).hom
        (cupHat.hom
          (((tateProfiniteδ (Cup.dualSC SA C) hSD UD hD₁ hD₂ hD₃ m).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ m.natAbs) •
          cupAlpha.hom
            (ahat ⊗ₜ[ℤ]
              (eqToHom (show tateProfinite SA.X₁ ((q - 1) + 1) = tateProfinite SA.X₁ q from by
                    rw [show (q - 1) + 1 = q from by ring])).hom
                ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (q - 1)).hom α)) = 0 := by
  -- Standing hypotheses of the port-source statement that this proof does not use;
  -- binder names are statement text, so they are kept and marked used here.
  have _ := hX₁free
  have _ := hX₁fin
  have _ := hX₂free
  have _ := hX₂fin
  have _ := hX₃free
  have _ := hX₃fin
  -- Specialization of the general two-sided combinator `profiniteCup_delta_both`
  -- to `S := dualSC SA C`, `T := SA`, and the evaluation pairings; the three
  -- commuting-square hypotheses are discharged from `evalPairing_pre` and the
  -- complex identity `(dualSC SA C).zero`, exactly as the finite
  -- `tateCup_delta_both_eval` factors through `tateCup_delta_both`.
  refine profiniteCup_delta_both (Cup.dualSC SA C) SA hSD hSA C
    (Cup.evalPairing SA.X₂ C) (Cup.evalPairing SA.X₃ C) (Cup.evalPairing SA.X₁ C)
    ?_ ?_ ?_ UD hD₁ hD₂ hD₃ UA hA₁ hA₂ hA₃ m q hmq cupHat cupAlpha
    hcupHat hcupAlpha ahat α
  · -- hann: `((pre SA.g).app C ⊗ SA.f) ≫ evalPairing SA.X₂ C = 0`, from the
    -- complex identity of the dual short complex.
    have hz : (MonoidalClosed.pre SA.g).app C ≫ (MonoidalClosed.pre SA.f).app C = 0 :=
      (Cup.dualSC SA C).zero
    calc MonoidalCategory.tensorHom (Cup.dualSC SA C).f SA.f ≫ Cup.evalPairing SA.X₂ C
        = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C) (𝟙 SA.X₁)
            ≫ (MonoidalCategory.tensorHom (𝟙 ((ihom SA.X₂).obj C)) SA.f
              ≫ Cup.evalPairing SA.X₂ C) := by
          rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]; simp [Cup.dualSC]
      _ = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C) (𝟙 SA.X₁)
            ≫ (MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.f).app C) (𝟙 SA.X₁)
              ≫ Cup.evalPairing SA.X₁ C) := by rw [Cup.evalPairing_pre]
      _ = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C
              ≫ (MonoidalClosed.pre SA.f).app C) (𝟙 SA.X₁) ≫ Cup.evalPairing SA.X₁ C := by
          rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
      _ = 0 := by rw [hz]; simp
  · -- hleft
    exact Cup.evalPairing_pre C SA.f
  · -- hright
    exact (Cup.evalPairing_pre C SA.g).symm

/-!
## `prop:profinite-cup-compat` clause (v′-α) — two-sided δ-compatibility for the
evaluation pairing, free-resolution / torsion-`A''` branch, NEGATIVE regime
(`m ≤ -1`, reaching `Θ⁰`)

This is the negative branch of clause (v′)
(`\label{prop:profinite-cup-compat-divisible-neg}`, blueprint.tex ~6286): `A''`
is presented by a **free resolution** `0 → A' → A → A'' → 0` in which only the
*mapped* terms `A, A'` are finitely generated `ℤ`-free — the kernel-end term
`A''` may be torsion. The same fixed-target identity as clause (v) holds, but now
over the regime `m ≤ -1` (equivalently `q = 2 - m ≥ 3`) and under the divisibility
hypotheses on `C`:

* `C` is level-compact, and the per-layer universal-norm subgroup `N_U C`
  (`CFT.ClassFormations.layerUniversalNorms`) is **divisible** for every open
  normal `U` (`CFT.ClassFormations.LayerUniversalNormsDivisible C`).

Because `m + 1 ≤ 0`, the first-factor connecting map
`δα̂ ∈ Ĥ^{m+1}(G, Hom(A'',C))` is **not** an ordinary connecting map: it is the
universal-norm snake map of `cf:tate-les-lc`(i)
(`CFT.ClassFormations.tateδLES`), applied to the dual sequence
`dualSC SA C = 0 → Hom(A'',C) → Hom(A,C) → Hom(A',C) → 0`. The level-compactness /
surjectivity data required by `tateδLES` for that dual sequence are carried as
hypotheses (`hLCd₁, hLCd₃, hLCsurj`); they are the existence provenance the
consumer (`profinite-cup-10`) discharges from the divisibility of `N_U C`. The
second-factor `δα ∈ H^q(G, A')` (`q ≥ 3`) is an ordinary positive-degree
connecting map (`foundations:les`), here the integral profinite `tateProfiniteδ`
of the original sequence `SA`.

Proof deferred to `profinite-cup-10`.
-/

/-- **First-cup layer peel (`cupHat`) for the divisible-neg assembly.**

Step (3) of the mixed-regime layer→profinite assembly
`profiniteCup_compat_evalDelta_divisible_neg` (LAYER route,
`profinite-cup-10-5-3-2`): the direct per-layer reading of the FIRST (Tate/limit)
evaluation cup `cupHat`.  For a colimit layer `V` and a representative `α_V` of
the positive/colimit factor, precomposing the first-factor element `x` (in the
divisible-neg assembly this is `δα̂ = tateδLES(dualSC).hom ahat`) with the
coprojection `tateProfiniteι SA.X₃ (q-1) V` on the second factor reads through the
finite-layer cup `profiniteLayerCup` on `π_V x ⊗ α_V`, pushed to the target by
the coprojection `tateProfiniteι C ((m+1)+(q-1)) V`.

This is the element-level evaluation of the `IsProfiniteCupPairing` conjunct of
`hcupHat` (`cor:profinite-cup-pairing`) at `x ⊗ₜ α_V`, in the divisible-neg regime
`m ≤ -1`, `m + q = 2` (so `m + 1 ≤ 0`, `q - 1 ≥ 2`).  The finite FIRST factor is
left as `tateProfiniteπ (dualSC).X₁ (m+1) V x`; its further rewriting into the
finite universal-norm column boundary (block `10-5-1`, `x := δα̂`) is applied at
consumption in the finite per-layer identity (`profinite-cup-10-5-3-3`). -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (v′-α) (first-cup layer peel)
-- blueprint.tex cor:profinite-cup-pairing (finite-layer characterization IsProfiniteCupPairing)
-- blueprint.tex cf:tate-les-lc (i) (the first-factor δ is the universal-norm snake tateδLES)
private lemma cupHat_layer_peel_divisible_neg
    (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (m q : ℤ) (hmq : m + q = 2) (hm : m ≤ -1)
    (cupHat : tateProfinite (Cup.dualSC SA C).X₁ (m + 1) ⊗ tateProfinite SA.X₃ (q - 1) ⟶
        tateProfinite C ((m + 1) + (q - 1)))
    (hcupHat : IsProfiniteEvalCupPairing (Cup.dualSC SA C).X₁ SA.X₃ C
        (Cup.evalPairing SA.X₃ C) (m + 1) (q - 1) cupHat)
    (V : OpenNormalSubgroup G)
    (x : tateProfinite (Cup.dualSC SA C).X₁ (m + 1))
    (α_V : groupCohomology (Rep.quotientToInvariants SA.X₃ (V : Subgroup G)) (q - 1).toNat) :
    cupHat.hom (x ⊗ₜ[ℤ] (tateProfiniteι SA.X₃ (q - 1) (by omega) V).hom α_V)
      = (tateProfiniteι C ((m + 1) + (q - 1)) (by omega) V).hom
          ((profiniteLayerCup (Cup.dualSC SA C).X₁ SA.X₃ C (Cup.evalPairing SA.X₃ C)
              (m + 1) (q - 1) (by omega) (by omega) V).hom
            ((tateProfiniteπ (Cup.dualSC SA C).X₁ (m + 1) (by omega) V).hom x ⊗ₜ[ℤ] α_V)) := by
  -- The `IsProfiniteCupPairing` conjunct of `hcupHat` at `V` is an ARROW equation;
  -- evaluate it at the element `x ⊗ₜ α_V`.
  have h := hcupHat.1 (by omega) (by omega) (by omega) V
  have hev := congrArg (fun f => f.hom (x ⊗ₜ[ℤ] α_V)) h
  simpa only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] using hev

open CFT.ClassFormations in
/-- **First-cup layer peel (`cupHat`), STRICT branch (`m + 1 ≤ -1`), with the finite
first factor rewritten by block `10-5-1`** (STEP (3) of the LAYER route for
`prop:profinite-cup-compat-divisible-neg`).

This chains `cupHat_layer_peel_divisible_neg` (the finite-layer characterisation of
`cupHat`, `cor:profinite-cup-pairing`) at a layer `U` in the cofinal
`unNormImageSurjProperty`-full subcategory with the `π`-form of block `10-4`
(`tateδLES_comp_tateProfiniteπ`, `cf:tate-les-lc`(i)): the finite FIRST factor
`(tateProfiniteπ (dualSC).X₁ (m+1) U).hom (δα̂)` (with `δα̂ = tateδLES(dualSC).hom ahat`)
is rewritten into the finite universal-norm column boundary `unSurjColumnδFlex'` of the
flexibility/UN reading of `ahat`, included up to the full invariants `A'^U` via the
layerwise inclusion `A'(U) ⊆ A'^U`.

This is the divisible-neg regime `m ≤ -1`, `m + q = 2` (so `m + 1 ≤ 0`, `q - 1 ≥ 2`);
the STRICT branch requires `m + 1 ≤ -1` (i.e. `m ≤ -2`) so `cf:flexibility` identifies
the target degree `m + 1`.  The endpoint `m = -1` (target degree `0`) uses
`tateδLES_comp_tateProfiniteπ_neg_one` and is handled separately.

Indexed over `U : (unNormImageSurjProperty (dualSC).X₂ (dualSC).X₃ (dualSC).g).FullSubcategory`
because that is what block `10-5-1` delivers; the colimit-representation of `α` in the
final assembly (`profinite-cup-10-5-3-4`) refines its arbitrary layer into this cofinal
subcategory (`unNormImageSurjProperty_ι_initial`). -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (STEP (3), LAYER route, strict m ≤ -2)
-- blueprint.tex cor:profinite-cup-pairing (finite-layer characterization IsProfiniteCupPairing)
-- blueprint.tex cf:tate-les-lc (i) (tateδLES = lim_U of layer column δ's; π-form via 10-5-1)
private lemma cupHat_layer_peel_divisible_neg_strict
    (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (hSD : Cup.DualLeftExact SA C)
    (m q : ℤ) (hmq : m + q = 2) (hm : m ≤ -1) (hm2 : m + 1 ≤ -1)
    (hLCd₁ : IsLevelCompact (Cup.dualSC SA C).X₁)
    (hLCd₂ : IsLevelCompact (Cup.dualSC SA C).X₂)
    (hLCd₃ : IsLevelCompact (Cup.dualSC SA C).X₃)
    (hcfd : IsContinuousFixedMap hLCd₁ hLCd₂ (Cup.dualSC SA C).f)
    (hcgd : IsContinuousFixedMap hLCd₂ hLCd₃ (Cup.dualSC SA C).g)
    (hLCsurj : UNSurjHyp (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).g)
    (cupHat : tateProfinite (Cup.dualSC SA C).X₁ (m + 1) ⊗ tateProfinite SA.X₃ (q - 1) ⟶
        tateProfinite C ((m + 1) + (q - 1)))
    (hcupHat : IsProfiniteEvalCupPairing (Cup.dualSC SA C).X₁ SA.X₃ C
        (Cup.evalPairing SA.X₃ C) (m + 1) (q - 1) cupHat)
    (U : (unNormImageSurjProperty (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃
        (Cup.dualSC SA C).g).FullSubcategory)
    (ahat : tateProfinite (Cup.dualSC SA C).X₃ m)
    (α_V : groupCohomology (Rep.quotientToInvariants SA.X₃ (U.obj : Subgroup G)) (q - 1).toNat) :
    cupHat.hom
        ((tateδLES (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃
              (Cup.dualSC SA C).f (Cup.dualSC SA C).g (Cup.dualSC SA C).zero
              (hSD.exact)
              ((Rep.mono_iff_injective _).1 hSD.mono_f)
              hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj m hm).hom ahat
          ⊗ₜ[ℤ] (tateProfiniteι SA.X₃ (q - 1) (by omega) U.obj).hom α_V)
      = (tateProfiniteι C ((m + 1) + (q - 1)) (by omega) U.obj).hom
          ((profiniteLayerCup (Cup.dualSC SA C).X₁ SA.X₃ C (Cup.evalPairing SA.X₃ C)
              (m + 1) (q - 1) (by omega) (by omega) U.obj).hom
            (((flexibility hLCd₃ (univNormFamily (Cup.dualSC SA C).X₃)
                    (fun V => layerUniversalNorms_isClosed hLCd₃ V) hm).hom
                ≫ (unUnivNormFamily (Cup.dualSC SA C).X₃).flexibilityLimitπ m hm U.obj
                ≫ unSurjColumnδFlex' (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂
                    (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).f (Cup.dualSC SA C).g
                    (Cup.dualSC SA C).zero (hSD.exact)
                    ((Rep.mono_iff_injective _).1 hSD.mono_f) U.obj U.2 m
                ≫ (tateCohomologyFunctor (m + 1)).map
                    ((flexibleFamilyResidual (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂
                        (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).f (Cup.dualSC SA C).g
                        (Cup.dualSC SA C).zero
                        (hSD.exact)
                        ((Rep.mono_iff_injective _).1 hSD.mono_f)).inclusion U.obj)).hom ahat
              ⊗ₜ[ℤ] α_V)) := by
  -- Peel `cupHat` at the layer `U.obj` (finite-layer characterisation) with the
  -- first-factor element `x := δα̂ = tateδLES(dualSC).hom ahat`.
  rw [cupHat_layer_peel_divisible_neg SA C m q hmq hm cupHat hcupHat U.obj _ α_V]
  -- Rewrite the finite first factor `π_{U}(δα̂)` by the `π`-form of block `10-4`.
  -- `congrArg … (arrow eq)` at `ahat`, then unfold ONLY the LHS composite
  -- (`rw` fixes the leftmost `_ ≫ _` occurrence, leaving the RHS composite packed
  -- so it matches the goal's first factor verbatim).
  have hπ := congrArg (fun f => ModuleCat.Hom.hom f ahat)
    (tateδLES_comp_tateProfiniteπ (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂
      (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).f (Cup.dualSC SA C).g (Cup.dualSC SA C).zero
      (hSD.exact)
      ((Rep.mono_iff_injective _).1 hSD.mono_f)
      hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj m hm hm2 U)
  rw [ModuleCat.comp_apply] at hπ
  rw [hπ]

open CFT.ClassFormations in
/-- **First-cup layer peel (`cupHat`), ENDPOINT branch (`m = -1`), with the finite
first factor rewritten by block `10-5-1`** (STEP (3) of the LAYER route for
`prop:profinite-cup-compat-divisible-neg`, terminal segment).

The endpoint counterpart of `cupHat_layer_peel_divisible_neg_strict`: at `m = -1`
the target degree of the first factor is `m + 1 = 0`, which lies outside the range
of `cf:flexibility`, so block `10-5-1` supplies the terminal-segment form
`tateδLES_comp_tateProfiniteπ_neg_one` (`cf:tate-les-lc`(i)) instead.  This chains
`cupHat_layer_peel_divisible_neg` (the finite-layer characterisation of `cupHat`,
`cor:profinite-cup-pairing`) at a layer `U` in the cofinal
`unNormImageSurjProperty`-full subcategory with that terminal-segment `π`-form: the
finite FIRST factor `(tateProfiniteπ (dualSC).X₁ ((-1)+1) U).hom (δα̂)` (with
`δα̂ = tateδLES(dualSC).hom ahat`) is rewritten into the degree-`0` universal-norm
column boundary `unSnakeδFactored_U` of the flexibility/UN reading of `ahat`, pushed
to `layerTateZero (dualSC).X₁ U = A'^G / N_{G/U}A'^U` by the residual-to-full further
quotient `residualToLayerTate`, and transported back across the degree-`0` per-layer
Tate identification `profiniteLayerTateZeroIso (dualSC).X₁ U` (the residual `π 0` and
the target `π ((-1)+1)` coincide definitionally, `(-1) + 1 = 0`).

Stated with `m = -1` inlined (so `ahat : tateProfinite (dualSC).X₃ (-1)` and the
cup/layer degrees are `(-1)+1`); the divisible-neg case-split consumer supplies the
`m = -1` branch by substituting before applying.

Indexed over `U : (unNormImageSurjProperty (dualSC).X₂ (dualSC).X₃ (dualSC).g).FullSubcategory`
(as the strict branch): block `10-5-1` delivers exactly this cofinal subcategory, and
the final assembly (`profinite-cup-10-5-3-4`) refines its arbitrary layer into it
(`unNormImageSurjProperty_ι_initial`).  The exact endpoint first-factor shape is
flexible (`profinite-cup-10-5-3-3` is generic in the first factor); it is kept
consumable by the finite per-layer identity. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (STEP (3), LAYER route, endpoint m = -1)
-- blueprint.tex cor:profinite-cup-pairing (finite-layer characterization IsProfiniteCupPairing)
-- blueprint.tex cf:tate-les-lc (i) (tateδLES terminal segment δ⁻¹, target degree 0;
--   π-form via block 10-5-1)
private lemma cupHat_layer_peel_divisible_neg_endpoint
    (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (hSD : Cup.DualLeftExact SA C)
    (q : ℤ) (hmq : (-1 : ℤ) + q = 2)
    (hLCd₁ : IsLevelCompact (Cup.dualSC SA C).X₁)
    (hLCd₂ : IsLevelCompact (Cup.dualSC SA C).X₂)
    (hLCd₃ : IsLevelCompact (Cup.dualSC SA C).X₃)
    (hcfd : IsContinuousFixedMap hLCd₁ hLCd₂ (Cup.dualSC SA C).f)
    (hcgd : IsContinuousFixedMap hLCd₂ hLCd₃ (Cup.dualSC SA C).g)
    (hLCsurj : UNSurjHyp (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).g)
    (cupHat :
        tateProfinite (Cup.dualSC SA C).X₁ ((-1 : ℤ) + 1) ⊗ tateProfinite SA.X₃ (q - 1) ⟶
          tateProfinite C (((-1 : ℤ) + 1) + (q - 1)))
    (hcupHat : IsProfiniteEvalCupPairing (Cup.dualSC SA C).X₁ SA.X₃ C
        (Cup.evalPairing SA.X₃ C) ((-1 : ℤ) + 1) (q - 1) cupHat)
    (U : (unNormImageSurjProperty (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃
        (Cup.dualSC SA C).g).FullSubcategory)
    (ahat : tateProfinite (Cup.dualSC SA C).X₃ (-1))
    (α_V : groupCohomology (Rep.quotientToInvariants SA.X₃ (U.obj : Subgroup G)) (q - 1).toNat) :
    cupHat.hom
        ((tateδLES (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃
              (Cup.dualSC SA C).f (Cup.dualSC SA C).g (Cup.dualSC SA C).zero
              (hSD.exact)
              ((Rep.mono_iff_injective _).1 hSD.mono_f)
              hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj (-1) (le_refl _)).hom ahat
          ⊗ₜ[ℤ] (tateProfiniteι SA.X₃ (q - 1) (by omega) U.obj).hom α_V)
      = (tateProfiniteι C (((-1 : ℤ) + 1) + (q - 1)) (by omega) U.obj).hom
          ((profiniteLayerCup (Cup.dualSC SA C).X₁ SA.X₃ C (Cup.evalPairing SA.X₃ C)
              ((-1 : ℤ) + 1) (q - 1) (by omega) (by omega) U.obj).hom
            (((profiniteLayerTateZeroIso (Cup.dualSC SA C).X₁ U.obj).inv.hom
                  ((residualToLayerTate (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂
                        (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).f (Cup.dualSC SA C).g
                        (Cup.dualSC SA C).zero (hSD.exact)
                        ((Rep.mono_iff_injective _).1 hSD.mono_f) hLCd₁ U.obj).hom
                    ((unSnakeδFactored_U (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂
                          (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).f (Cup.dualSC SA C).g
                          (Cup.dualSC SA C).zero (hSD.exact)
                          ((Rep.mono_iff_injective _).1 hSD.mono_f) U.obj U.2).hom
                      (((univNormFamily (Cup.dualSC SA C).X₃).flexibilityLimitπ (-1)
                            (le_refl (-1)) U.obj).hom
                        ((tateδZeroSnakeSourceIso (Cup.dualSC SA C).X₃ hLCd₃).hom ahat)))))
              ⊗ₜ[ℤ] α_V)) := by
  -- Peel `cupHat` at the layer `U.obj` (finite-layer characterisation), first factor
  -- `x := δα̂ = tateδLES(dualSC).hom ahat`.
  rw [cupHat_layer_peel_divisible_neg SA C (-1) q hmq (le_refl _) cupHat hcupHat U.obj _ α_V]
  -- Reduce to the first-factor identity: `π_{U}((-1)+1)(δα̂)` = the 10-5-1 endpoint form.
  refine congrArg _ (congrArg _ (congrArg (fun z => z ⊗ₜ[ℤ] α_V) ?_))
  -- The terminal-segment `π`-form of block `10-4` (endpoint), an ARROW equation.
  have hne := tateδLES_comp_tateProfiniteπ_neg_one (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂
      (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).f (Cup.dualSC SA C).g (Cup.dualSC SA C).zero
      (hSD.exact)
      ((Rep.mono_iff_injective _).1 hSD.mono_f) hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj U
  -- Solve the projection `π ((-1)+1)` for the residual-form arrow by cancelling
  -- `pLTZIso.hom ∘ pLTZIso.inv`; the residual `π 0 (eqToHom …)` and the target
  -- `π ((-1)+1)` coincide definitionally (`(-1) + 1 = 0`).
  have harrow :
      (tateδLES (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃
            (Cup.dualSC SA C).f (Cup.dualSC SA C).g (Cup.dualSC SA C).zero
            (hSD.exact)
            ((Rep.mono_iff_injective _).1 hSD.mono_f)
            hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj (-1) (le_refl _))
          ≫ tateProfiniteπ (Cup.dualSC SA C).X₁ ((-1 : ℤ) + 1) (by omega) U.obj
        = ((tateδZeroSnakeSourceIso (Cup.dualSC SA C).X₃ hLCd₃).hom
            ≫ (univNormFamily (Cup.dualSC SA C).X₃).flexibilityLimitπ (-1) (le_refl (-1)) U.obj
            ≫ unSnakeδFactored_U (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂
                (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).f (Cup.dualSC SA C).g
                (Cup.dualSC SA C).zero (hSD.exact)
                ((Rep.mono_iff_injective _).1 hSD.mono_f) U.obj U.2
            ≫ residualToLayerTate (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂
                (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).f (Cup.dualSC SA C).g
                (Cup.dualSC SA C).zero (hSD.exact)
                ((Rep.mono_iff_injective _).1 hSD.mono_f) hLCd₁ U.obj)
          ≫ (profiniteLayerTateZeroIso (Cup.dualSC SA C).X₁ U.obj).inv := by
    rw [← hne]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    -- `π ((-1)+1)` and `eqToHom ≫ π 0` coincide definitionally (`(-1) + 1 = 0`,
    -- `eqToHom` is proof-irrelevantly the identity).
    rfl
  -- Apply the arrow identity at `ahat` and unfold the `≫`-composites element-wise.
  have h2 := congrArg (fun t => ModuleCat.Hom.hom t ahat) harrow
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  exact h2

-- `respectTransparency false`: the L1 colimit-peel introduces `tateProfiniteι` whose
-- domain `groupCohomology (Rep.quotientToInvariants …)` and the `finiteLayerConnectingNatTrans`
-- codomain `(restrictedFiniteLayerSystem …).obj` are definitionally—but not
-- syntactically—equal; the higher defeq transparency lets the `reassoc_of%`
-- rewrite see through that boundary (as in `profiniteCup_compat_delta_snd`).
set_option backward.isDefEq.respectTransparency false in
/-- **Second-cup layer peel (`cupAlpha`) for the divisible-neg assembly** (STEP
(2) of the LAYER route for `prop:profinite-cup-compat-divisible-neg`).

Given a colimit-layer representative `α_V` for the positive/colimit second factor
`α = tateProfiniteι SA.X₃ (q-1) V α_V` (`q - 1 ≥ 2 > 0`), this peels the SECOND
evaluation cup `cupAlpha` at the layer `V`: it rewrites
`cupAlpha (ahat ⊗ δα)` (the second summand of the two-sided identity, `m ≤ -1`,
`m + q = 2`) as the layer coprojection `tateProfiniteι C 2 V` applied to the
finite-layer cup `profiniteLayerCup` of `π_V(ahat)` against the finite-layer
connecting map `layerδ(α_V)`.

Route (all pieces landed): resolve `tateProfiniteδ SA … (q-1)` to `tateProfiniteδPos`
via `tateProfiniteδ_pos` (positive degree, `q - 1 ≥ 1`); peel the colimit factor
with `tateProfiniteι_comp_δPos` (arrow-level, `α = ι α_V`), reconciling the
`(q-1)+1 = q` degree with `tateProfiniteι_deg_cast`; then expand `cupAlpha` via
the finite-layer characterization `hcupAlpha.1 … V` (the `IsProfiniteCupPairing`
conjunct of `IsProfiniteEvalCupPairing`).

The finite-layer connecting output `layerδ(α_V)` lives at degree `((q-1)+1).toNat`;
it is transported to the `profiniteLayerCup` second-factor degree `q.toNat` by the
degree `eqToHom`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (STEP (2), LAYER route)
-- blueprint.tex foundations:les (positive-degree connecting map `tateProfiniteδPos`)
-- blueprint.tex cor:profinite-cup-pairing (finite-layer characterization of the cup)
-- Length (~42 lines): the layer peel of `cupAlpha` through its characterization and the
-- connecting-map peel; one rewrite per factor. Necessary; not circular.
private lemma cupAlpha_layer_peel
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hm : m ≤ -1)
    (cupAlpha : tateProfinite (Cup.dualSC SA C).X₃ m ⊗ tateProfinite SA.X₁ q ⟶
        tateProfinite C (m + q))
    (hcupAlpha : IsProfiniteEvalCupPairing (Cup.dualSC SA C).X₃ SA.X₁ C
        (Cup.evalPairing SA.X₁ C) m q cupAlpha)
    (ahat : tateProfinite (Cup.dualSC SA C).X₃ m)
    (V : OpenNormalSubgroup G) (hV : V ≤ UA)
    (α_V : groupCohomology (Rep.quotientToInvariants SA.X₃ (V : Subgroup G)) (q - 1).toNat)
    (α : tateProfinite SA.X₃ (q - 1))
    (hα : α = (tateProfiniteι SA.X₃ (q - 1) (by omega) V).hom α_V) :
    cupAlpha.hom
        (ahat ⊗ₜ[ℤ]
          (eqToHom (show tateProfinite SA.X₁ ((q - 1) + 1) = tateProfinite SA.X₁ q from by
                rw [show (q - 1) + 1 = q from by ring])).hom
            ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (q - 1)).hom α))
      = (tateProfiniteι C (m + q) (by omega) V).hom
          ((profiniteLayerCup (Cup.dualSC SA C).X₃ SA.X₁ C (Cup.evalPairing SA.X₁ C)
              m q (by omega) (by omega) V).hom
            ((tateProfiniteπ (Cup.dualSC SA C).X₃ m (by omega) V).hom ahat ⊗ₜ[ℤ]
              (eqToHom (show
                    groupCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G))
                        ((q - 1) + 1).toNat
                      = groupCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) q.toNat
                          from by
                  rw [show ((q - 1) + 1).toNat = q.toNat from by omega])).hom
                ((finiteLayerConnectingNatTrans SA hSA UA hA₁ hA₂ hA₃ (q - 1) (by omega)).app
                  (Opposite.op ⟨V, hV⟩) α_V))) := by
  -- The `(q-1)+1 = q` degree bridges, on `tateProfinite SA.X₁` and on the finite layer.
  have hcast : tateProfinite SA.X₁ ((q - 1) + 1) = tateProfinite SA.X₁ q := by
    rw [show (q - 1) + 1 = q from by ring]
  have hgc : groupCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) ((q - 1) + 1).toNat
      = groupCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) q.toNat := by
    rw [show ((q - 1) + 1).toNat = q.toNat from by omega]
  -- ARROW-level colimit peel of the second factor δ at layer `V`, resolving
  -- `tateProfiniteδ → tateProfiniteδPos` (`tateProfiniteδ_pos`), peeling with
  -- `tateProfiniteι_comp_δPos`, and reconciling the degree with `tateProfiniteι_deg_cast`.
  have harrow :
      tateProfiniteι SA.X₃ (q - 1) (by omega) V
            ≫ tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (q - 1) ≫ eqToHom hcast
        = (finiteLayerConnectingNatTrans SA hSA UA hA₁ hA₂ hA₃ (q - 1) (by omega)).app
              (Opposite.op ⟨V, hV⟩)
            ≫ eqToHom hgc ≫ tateProfiniteι SA.X₁ q (by omega) V := by
    rw [tateProfiniteδ_pos SA hSA UA hA₁ hA₂ hA₃ (q - 1) (by omega),
      reassoc_of% (tateProfiniteι_comp_δPos SA hSA UA hA₁ hA₂ hA₃ (q - 1) (by omega) V hV)]
    congr 1
    exact tateProfiniteι_deg_cast SA.X₁ (show (q - 1) + 1 = q from by ring)
      (by omega) (by omega) V
  -- Element-level second-factor peel: `(eqToHom).hom (δ.hom α) = (ι q).hom (layerδ)`.
  have hδelt : (eqToHom hcast).hom ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (q - 1)).hom α)
      = (tateProfiniteι SA.X₁ q (by omega) V).hom
          ((eqToHom hgc).hom
            ((finiteLayerConnectingNatTrans SA hSA UA hA₁ hA₂ hA₃ (q - 1) (by omega)).app
              (Opposite.op ⟨V, hV⟩) α_V)) := by
    have hc := ConcreteCategory.congr_hom harrow α_V
    simp only [ModuleCat.comp_apply] at hc
    rw [hα]
    exact hc
  rw [hδelt]
  -- Finite-layer characterization of `cupAlpha` at `V` (the `IsProfiniteCupPairing` conjunct).
  have hpair := hcupAlpha.1 (show m ≤ 0 from by omega) (show 1 ≤ q from by omega)
    (show 1 ≤ m + q from by omega) V
  have hp := ConcreteCategory.congr_hom hpair
    (ahat ⊗ₜ[ℤ]
      (eqToHom hgc).hom
        ((finiteLayerConnectingNatTrans SA hSA UA hA₁ hA₂ hA₃ (q - 1) (by omega)).app
          (Opposite.op ⟨V, hV⟩) α_V))
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.id_apply] at hp
  exact hp

omit [TotallyDisconnectedSpace G] in
open CFT.ClassFormations in
/-- **Common-layer refinement + colimit-representation of `α`** for the
divisible-neg final assembly `profiniteCup_compat_evalDelta_divisible_neg`
(`prop:profinite-cup-compat-divisible-neg`, LAYER route, STEP (1)).

Since `q - 1 ≥ 2 > 0`, `tateProfinite SA.X₃ (q - 1)` is the filtered `ModuleCat`
colimit of `finiteLayerSystem SA.X₃ (q-1).toNat` (`tateProfinite_of_pos`,
`profinite-cohom:colim`).  Transporting `α` across `eqToHom (tateProfinite_of_pos)`
and applying `Concrete.colimit_exists_rep` produces an open normal `V₀` and a
layer representative `α_{V₀}` with `α = tateProfiniteι SA.X₃ (q-1) V₀ α_{V₀}`
(`rem:profinite-cup-fingen`).  Refining `V₀` into a **single** layer `V` that
simultaneously (a) lies below `V₀`, (b) lies below the trivializing `UA`, and
(c) belongs to the cofinal `UNNormImageSurjAt` subsystem
(`exists_cofinal_unNormImageSurj`, `cf:tate-les-lc-surj`) — take `V` below
`V₀ ⊓ UA` in that cofinal system — and transporting `α_{V₀}` down along the
inflation transition map `(finiteLayerSystem SA.X₃ (q-1).toNat).map φ`
(`φ : op V₀ ⟶ op V`) to `α_V`, the colimit cone condition `colimit.w` preserves
the representation `α = tateProfiniteι SA.X₃ (q-1) V α_V`.

The output bundles every hypothesis the divisible-neg peels and the finite
per-layer identity consume:
* `V ≤ UA` (needed by `cupAlpha_layer_peel`);
* `UNNormImageSurjAt (dualSC).X₂ (dualSC).X₃ (dualSC).g V` (the cofinal
  full-subcategory membership needed by the two `cupHat` peels);
* the elementwise-fixed forms `hVfix1 : ∀ x g, SA.X₁.ρ g x = x`, `hVfix2` (from
  `V ≤ UA` and `hA₁, hA₂`);
* `hSA_V : (SA.map (quotientToInvariantsFunctor V)).ShortExact` (the finite layer
  SES, from `layerShortExact` below the trivializing `UA`); and
* `α = tateProfiniteι SA.X₃ (q-1) V α_V`.

The restriction/transition maps used to reproduce `α = ι(α_V)` verbatim: `α_V` is
`(finiteLayerSystem SA.X₃ (q-1).toNat).map (homOfLE (V ≤ V₀)).op` applied to the
colimit representative `α_{V₀}` (i.e. inflation `H^{q-1}(G⧸V₀, X₃^{V₀}) →
H^{q-1}(G⧸V, X₃^V)`); the identity `ι V₀ = (map φ) ≫ ι V` is `colimit.w`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (STEP (1), LAYER route)
-- blueprint.tex profinite-cohom:colim (positive-degree Tate = inflation colimit)
-- blueprint.tex rem:profinite-cup-fingen (colimit representative on a finite layer)
-- blueprint.tex cf:tate-les-lc-surj (cofinal `UNNormImageSurjAt` index for the peels)
-- Length (~45 lines): colimit representation, cofinal refinement, then the four layer facts;
-- each is one lemma. Necessary; not circular.
private lemma exists_common_layer_repr_divisible_neg
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (hLCsurj : UNSurjHyp (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).g)
    (m q : ℤ) (hmq : m + q = 2) (hm : m ≤ -1)
    (α : tateProfinite SA.X₃ (q - 1)) :
    ∃ (V : OpenNormalSubgroup G)
      (α_V : groupCohomology (Rep.quotientToInvariants SA.X₃ (V : Subgroup G)) (q - 1).toNat),
      V ≤ UA ∧
      UNNormImageSurjAt (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).g V ∧
      (∀ (x : SA.X₁) (g : (V.toSubgroup : Subgroup G)), SA.X₁.ρ g x = x) ∧
      (∀ (x : SA.X₂) (g : (V.toSubgroup : Subgroup G)), SA.X₂.ρ g x = x) ∧
      (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
        (V.toSubgroup : Subgroup G))).ShortExact ∧
      α = (tateProfiniteι SA.X₃ (q - 1) (by omega) V).hom α_V := by
  classical
  have : PreservesColimitsOfShape (OpenNormalSubgroup G)ᵒᵖ (forget (ModuleCat ℤ)) :=
    inferInstance
  have hpos : ¬ (q - 1) ≤ 0 := by omega
  -- COLIMIT-REPRESENT `α`: transport across `tateProfinite_of_pos` and split.
  obtain ⟨W, α_W, hW⟩ := Concrete.colimit_exists_rep (finiteLayerSystem SA.X₃ (q - 1).toNat)
    ((eqToHom (tateProfinite_of_pos SA.X₃ (q - 1) hpos)).hom α)
  -- REFINE into the cofinal `UNNormImageSurjAt` subsystem below `V₀ ⊓ UA`.
  obtain ⟨S, hcof, hsurj⟩ :=
    exists_cofinal_unNormImageSurj _ _ _ hLCsurj
  obtain ⟨V, hVS, hVle⟩ := hcof (W.unop ⊓ UA)
  have hV0 : V ≤ W.unop := hVle.trans inf_le_left
  have hVUA : V ≤ UA := hVle.trans inf_le_right
  have hVUAsub : (V : Subgroup G) ≤ (UA : Subgroup G) := hVUA
  -- The inflation transition morphism `op V₀ = W ⟶ op V`.
  let φ : W ⟶ Opposite.op V := (homOfLE hV0).op
  refine ⟨V, ((finiteLayerSystem SA.X₃ (q - 1).toNat).map φ).hom α_W, hVUA,
    hsurj V hVS, ?_, ?_, ?_, ?_⟩
  · exact fun x g => (hA₁.mono hVUAsub) x g g.2
  · exact fun x g => (hA₂.mono hVUAsub) x g g.2
  · exact layerShortExact SA hSA UA hA₁ hA₂ hA₃ V hVUAsub
  · -- `α = tateProfiniteι SA.X₃ (q-1) V α_V`, via `colimit.w` + `eqToHom` cancel.
    have hαV0 : α = (tateProfiniteι SA.X₃ (q - 1) (by omega) W.unop).hom α_W := by
      have hrep : (tateProfiniteι SA.X₃ (q - 1) (by omega) W.unop).hom α_W
          = (eqToHom (tateProfinite_of_pos SA.X₃ (q - 1) hpos).symm).hom
              (colimit.ι (finiteLayerSystem SA.X₃ (q - 1).toNat) W α_W) := by
        simp only [tateProfiniteι, ModuleCat.comp_apply]
      rw [hrep, hW, ← ModuleCat.comp_apply]
      simp
    -- Element form of the colimit cone condition `colimit.w`.
    have hw := colimit.w (finiteLayerSystem SA.X₃ (q - 1).toNat) φ
    have hwe := ConcreteCategory.congr_hom hw α_W
    simp only [ModuleCat.comp_apply] at hwe
    -- `hwe : ι (op V) ((map φ) α_W) = ι W α_W`.
    calc α
        = (tateProfiniteι SA.X₃ (q - 1) (by omega) W.unop).hom α_W := hαV0
      _ = (eqToHom (tateProfinite_of_pos SA.X₃ (q - 1) hpos).symm).hom
            (colimit.ι (finiteLayerSystem SA.X₃ (q - 1).toNat) W α_W) := rfl
      _ = (eqToHom (tateProfinite_of_pos SA.X₃ (q - 1) hpos).symm).hom
            ((colimit.ι (finiteLayerSystem SA.X₃ (q - 1).toNat) (Opposite.op V))
              (((finiteLayerSystem SA.X₃ (q - 1).toNat).map φ) α_W)) :=
          congrArg _ hwe.symm
      _ = (tateProfiniteι SA.X₃ (q - 1) (by omega) V).hom
            (((finiteLayerSystem SA.X₃ (q - 1).toNat).map φ).hom α_W) := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Second-factor δ reconciliation (R2)** for the mixed-regime layer→profinite
final assembly (`profinite-cup-10-5-3-4-3`, STEP (3) pull-out of the LAYER route
for `prop:profinite-cup-compat-divisible-neg`).

The `V`-component of the finite-layer connecting natural transformation
`finiteLayerConnectingNatTrans SA … (q-1)` (as produced by the second cup peel
`cupAlpha_layer_peel`), transported by the degree bridge `eqToHom hgc` from
cohomology degree `((q-1)+1).toNat` to `q.toNat`, equals the ordinary
group-cohomology connecting map `groupCohomology.δ hSA_V (q-1).toNat q.toNat` of
the layer SES `SA_V = SA.map (Rep.quotientToInvariantsFunctor V)` (as consumed by
the finite identity `profiniteLayerCup_evalDelta_two_term_sum_eq_zero`).

Both sides are the *same* Mathlib connecting map. The nat-transformation
component is definitionally `groupCohomology.δ (layerShortExact …) (q-1).toNat
((q-1)+1).toNat` (the `app` field of `finiteLayerConnectingNatTrans`), and
`layerShortExact …` and `hSA_V` are two proofs of the *same* `Prop`-valued
`ShortComplex.ShortExact` — hence definitionally equal by proof irrelevance. The
only genuine difference, the target degree index `((q-1)+1).toNat` vs `q.toNat`,
is folded by `eqToHom hgc` via the target-degree reindexing helper `key`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (STEP (3) pull-out, R2)
-- blueprint.tex foundations:les (connecting map δ)
private lemma finiteLayerConnectingNatTrans_app_eq_groupCohomologyδ
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact)
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hq : 2 ≤ q - 1)
    (V : OpenNormalSubgroup G) (hV : V ≤ UA)
    (hSA_V : (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V : Subgroup G))).ShortExact)
    (α_V : groupCohomology (Rep.quotientToInvariants SA.X₃ (V : Subgroup G)) (q - 1).toNat)
    (hgc : groupCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) ((q - 1) + 1).toNat
        = groupCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) q.toNat) :
    (eqToHom hgc).hom
        ((finiteLayerConnectingNatTrans SA hSA UA hA₁ hA₂ hA₃ (q - 1) (by omega)).app
          (Opposite.op ⟨V, hV⟩) α_V)
      = (groupCohomology.δ hSA_V (q - 1).toNat q.toNat (by omega)) α_V := by
  -- Standing hypotheses of the port-source statement that this proof does not use;
  -- binder names are statement text, so they are kept and marked used here.
  have _ := hmq
  -- The nat-transformation component is definitionally the ordinary layer
  -- connecting map `groupCohomology.δ` of `SA_V` at target degree `((q-1)+1).toNat`
  -- (`layerShortExact …` and `hSA_V` agree by proof irrelevance of `ShortExact`).
  have happ :
      (finiteLayerConnectingNatTrans SA hSA UA hA₁ hA₂ hA₃ (q - 1) (by omega)).app
          (Opposite.op ⟨V, hV⟩)
        = groupCohomology.δ hSA_V (q - 1).toNat ((q - 1) + 1).toNat (by omega) := rfl
  rw [happ]
  -- Target-degree reindexing: fold `((q-1)+1).toNat = q.toNat` through `eqToHom`.
  have key : ∀ {X : ShortComplex (Rep ℤ (G ⧸ (V : Subgroup G)))} (hX : X.ShortExact)
      (i j j' : ℕ) (hij : i + 1 = j) (hij' : i + 1 = j') (hjj : j = j')
      (hgc' : groupCohomology X.X₁ j = groupCohomology X.X₁ j')
      (x : groupCohomology X.X₃ i),
      (eqToHom hgc').hom (groupCohomology.δ hX i j hij x)
        = groupCohomology.δ hX i j' hij' x := by
    intro X hX i j j' hij hij' hjj hgc' x
    subst hjj
    rfl
  exact key hSA_V (q - 1).toNat ((q - 1) + 1).toNat q.toNat (by omega) (by omega)
    (by omega) hgc α_V

-- `respectTransparency false`: `unSnakeTarget … U` is *definitionally* the cokernel
-- `cokernel (ofHom (unResidualNorm … U))`, but the two are not syntactically equal, so
-- the `cokernelIsoRangeQuotient` rewrite (whose iso is typed on `cokernel f`) needs the
-- higher defeq transparency to see through that boundary.
omit [TotallyDisconnectedSpace G] in
set_option backward.isDefEq.respectTransparency false in
open CFT.ClassFormations in
/-- **Target-map reconciliation** for the endpoint (`m = -1`) first factor.
The endpoint peel's residual-to-full further quotient
`residualToLayerTate A' A A'' … U` (built from `cokernelIsoRangeQuotient` +
`Submodule.mapQ`) equals the comparison quotient
`unSnakeTargetLayerToTateZero A' A A'' … U` (built from `cokernel.desc`).  Both are
maps out of `unSnakeTarget … U = cokernel(unResidualNorm … U)` that send
`cokernel.π c ↦ [c]` in `layerTateZero A' U`, so they agree by `cokernel.hom_ext`.
This is exactly the target reconciliation needed to feed the peel's degree-`0`
snake target into the zero-branch bridge `unSnakeδFactored_zero_bridge_eq_tateδ`
(which is stated through `unSnakeTargetLayerToTateZero`). -/
-- blueprint.tex cf:tate-les-lc (i) (`coker(unResidualNorm) → layerTateZero`, two presentations
-- agree)
private lemma residualToLayerTate_eq_unSnakeTargetLayerToTateZero
    {k : Type} [CommRing k] (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
    (hij : i ≫ j = 0)
    (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
    (hmono : Function.Injective i.hom.toLinearMap) (hA' : IsLevelCompact A')
    (U : OpenNormalSubgroup G) :
    residualToLayerTate A' A A'' i j hij hexact hmono hA' U
      = unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono U := by
  apply Limits.coequalizer.hom_ext
  -- Re-present the coequalizer projection as `cokernel.π` (defeq) so the cokernel
  -- rewrite lemmas apply on the nose.
  change cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U)) ≫
      residualToLayerTate A' A A'' i j hij hexact hmono hA' U
    = cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U)) ≫
      unSnakeTargetLayerToTateZero A' A A'' i j hij hexact hmono U
  rw [residualToLayerTate,
    reassoc_of% (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom
      (f := ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono U))),
    unSnakeTargetLayerToTateZero, Limits.cokernel.π_desc]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply]

open CFT.ClassFormations in
/-- **Endpoint (`m = -1`) terminal-segment `cupHat` first-factor reconciliation**
(STEP (3), LAYER route for `prop:profinite-cup-compat-divisible-neg`, terminal
segment; blueprint `cf:tate-les-lc`(i), degree `0`).

At the endpoint `m = -1` the peel `cupHat_layer_peel_divisible_neg_endpoint`
presents the finite first factor through the degree-`0` snake maps
(`tateδZeroSnakeSourceIso` / `unSnakeδFactored_U` / `residualToLayerTate` /
`profiniteLayerTateZeroIso.inv`), whereas the finite per-layer two-cup identity
`profiniteLayerCup_evalDelta_two_term_sum_eq_zero` expects the strict-form first
factor `unSurjColumnδFlex' ≫ map inclusion` applied to
`(flexibility ≫ flexibilityLimitπ) ahat`.  These two presentations of the same
finite-layer universal-norm column connecting class agree, reconciling the two
cup terms so the endpoint branch can close exactly as the strict branch
(`m ≤ -2`).  Proved in `profinite-cup-10-5-3-4-5-1`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (STEP (3), LAYER route, endpoint m = -1)
-- blueprint.tex cf:tate-les-lc (i) (degree-0 snake vs abstract `tateδ` first-factor reconcile)
-- Length (~45 lines): degree-cast reconciliation at the endpoint `m = -1`; one rewrite per
-- cast. Necessary; not circular.
private lemma cupHat_endpoint_first_factor_reconcile
    (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G)
    (hSD : Cup.DualLeftExact SA C)
    (hLCd₁ : IsLevelCompact (Cup.dualSC SA C).X₁)
    (hLCd₃ : IsLevelCompact (Cup.dualSC SA C).X₃)
    (U : (unNormImageSurjProperty (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃
        (Cup.dualSC SA C).g).FullSubcategory)
    (ahat : tateProfinite (Cup.dualSC SA C).X₃ (-1)) :
    (profiniteLayerTateZeroIso (Cup.dualSC SA C).X₁ U.obj).inv.hom
        ((residualToLayerTate (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂
              (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).f (Cup.dualSC SA C).g
              (Cup.dualSC SA C).zero (hSD.exact)
              ((Rep.mono_iff_injective _).1 hSD.mono_f) hLCd₁ U.obj).hom
          ((unSnakeδFactored_U (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂
                (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).f (Cup.dualSC SA C).g
                (Cup.dualSC SA C).zero (hSD.exact)
                ((Rep.mono_iff_injective _).1 hSD.mono_f) U.obj U.2).hom
            (((univNormFamily (Cup.dualSC SA C).X₃).flexibilityLimitπ (-1)
                  (le_refl (-1)) U.obj).hom
              ((tateδZeroSnakeSourceIso (Cup.dualSC SA C).X₃ hLCd₃).hom ahat))))
      = (unSurjColumnδFlex' (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃
              (Cup.dualSC SA C).f (Cup.dualSC SA C).g (Cup.dualSC SA C).zero
              (hSD.exact)
              ((Rep.mono_iff_injective _).1 hSD.mono_f) U.obj U.2 (-1)
            ≫ (tateCohomologyFunctor ((-1 : ℤ) + 1)).map
                ((flexibleFamilyResidual (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂
                    (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).f (Cup.dualSC SA C).g
                    (Cup.dualSC SA C).zero (hSD.exact)
                    ((Rep.mono_iff_injective _).1 hSD.mono_f)).inclusion U.obj)).hom
          (((flexibility hLCd₃ (univNormFamily (Cup.dualSC SA C).X₃)
                  (fun W => layerUniversalNorms_isClosed hLCd₃ W) (le_refl (-1))).hom
              ≫ (unUnivNormFamily (Cup.dualSC SA C).X₃).flexibilityLimitπ (-1)
                  (le_refl (-1)) U.obj).hom ahat) := by
  -- The whole identity is a single ARROW equation applied to `ahat`.  Both sides are
  -- prefixed by `sourceIso ≫ flexibilityLimitπ`; the LHS continues through the degree-0
  -- snake target (`unSnakeδFactored_U ≫ residualToLayerTate ≫ profiniteLayerTateZeroIso.inv`)
  -- while the RHS continues through the abstract boundary leg
  -- (`unSurjColumnδFlex' ≫ map inclusion`).  Bridging the two:
  --   * `residualToLayerTate = unSnakeTargetLayerToTateZero` (target-map reconcile);
  --   * `unSnakeδFactored_zero_bridge_eq_tateδ` (zero-branch snake↔abstract `tateδ`
  --      identity, proof `profinite-cup-8-6-1-1-2-4`) on the LHS;
  --   * `unSurjColumnδFlex'_comp_inclusion_eq_tateδ'` on the RHS;
  -- leaving only the source flexibility reading `univNormFamily` vs `unUnivNormFamily`,
  -- whose limit projections are definitionally the same limit cone leg (`rfl`).
  have harrow :
      (tateδZeroSnakeSourceIso (Cup.dualSC SA C).X₃ hLCd₃).hom
          ≫ (univNormFamily (Cup.dualSC SA C).X₃).flexibilityLimitπ (-1) (le_refl (-1)) U.obj
          ≫ unSnakeδFactored_U (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃
              (Cup.dualSC SA C).f (Cup.dualSC SA C).g
              (Cup.dualSC SA C).zero (hSD.exact)
              ((Rep.mono_iff_injective _).1 hSD.mono_f) U.obj U.2
          ≫ residualToLayerTate (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃
              (Cup.dualSC SA C).f (Cup.dualSC SA C).g
              (Cup.dualSC SA C).zero (hSD.exact)
              ((Rep.mono_iff_injective _).1 hSD.mono_f) hLCd₁ U.obj
          ≫ (profiniteLayerTateZeroIso (Cup.dualSC SA C).X₁ U.obj).inv
        = (tateδZeroSnakeSourceIso (Cup.dualSC SA C).X₃ hLCd₃).hom
          ≫ (unUnivNormFamily (Cup.dualSC SA C).X₃).flexibilityLimitπ (-1) (le_refl (-1)) U.obj
          ≫ unSurjColumnδFlex' (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃
              (Cup.dualSC SA C).f (Cup.dualSC SA C).g
              (Cup.dualSC SA C).zero (hSD.exact)
              ((Rep.mono_iff_injective _).1 hSD.mono_f) U.obj U.2 (-1)
          ≫ (tateCohomologyFunctor ((-1 : ℤ) + 1)).map
              ((flexibleFamilyResidual (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂
                  (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).f (Cup.dualSC SA C).g
                  (Cup.dualSC SA C).zero (hSD.exact)
                  ((Rep.mono_iff_injective _).1 hSD.mono_f)).inclusion U.obj) := by
    rw [residualToLayerTate_eq_unSnakeTargetLayerToTateZero,
      unSnakeδFactored_zero_bridge_eq_tateδ,
      unSurjColumnδFlex'_comp_inclusion_eq_tateδ']
    -- Only the source flexibility reading `univNormFamily` vs `unUnivNormFamily`
    -- differs; the two limit-cone projections are definitionally equal.
    rfl
  -- Apply the arrow identity at `ahat` and unfold the `≫`-composites element-wise.
  have h := congrArg (fun t => ModuleCat.Hom.hom t ahat) harrow
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h ⊢
  exact h

open CFT.ClassFormations in
/-- **`prop:profinite-cup-compat` (v′-α)** — two-sided δ-compatibility for the
evaluation pairing, free-resolution / torsion-`A''` branch, NEGATIVE regime
(`m ≤ -1`, target degree `m + q = 2`).

`SA : 0 → A' → A → A'' → 0` is a **free resolution**: the mapped terms `A' = SA.X₁`
and `A = SA.X₂` are finitely generated `ℤ`-free (`hX₁free/fin`, `hX₂free/fin`);
the kernel-end term `A'' = SA.X₃` may be torsion (no freeness hypothesis on it).
`C` is a discrete `G`-module which is level-compact (`hCLC`) and whose per-layer
universal-norm subgroups `N_U C` are all divisible (`hCdiv`). For all integers
`m, q` with `m + q = 2` and `m ≤ -1`, and all `ahat ∈ Ĥ^m(G, Hom(A',C))`,
`α ∈ Ĥ^{q-1}(G, A'')`,

  `(δα̂) ∪ α + (-1)^m · (α̂ ∪ (δα)) = 0   in H^{m+q}(G, C) = H²(G, C)`,

where `δα̂ ∈ Ĥ^{m+1}(G, Hom(A'',C))` is the level-compact universal-norm snake
map `tateδLES` of the dual sequence `dualSC SA C` (first factor, `m + 1 ≤ 0`) and
`δα ∈ Ĥ^q(G, A')` is the ordinary connecting map `tateProfiniteδ` of `SA` (second
factor). The degree bridge `(m+1)+(q-1) = m+q` on the first cup is carried by
`eqToHom`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (v′-α)
-- (two-sided δ-compatibility, evaluation pairing, free-resolution branch; m ≤ -1, m+q=2)
-- blueprint.tex cf:tate-les-lc (i) (universal-norm snake map for the Hom(-,C)-side δ)
-- Length (~95 lines): common-layer representation, the finite two-term identity
-- `profiniteLayerCup_evalDelta_two_term_sum_eq_zero`, then the two branches (`m ≤ -2` and the
-- endpoint `m = -1`), each closing with its own peel lemma; the peels are already extracted
-- (`cupAlpha_layer_peel`, `cupHat_endpoint_first_factor_reconcile`). Necessary; not circular.
theorem profiniteCup_compat_evalDelta_divisible_neg
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    -- dual SES exactness (needed to derive the tateδLES left-exactness data)
    (hSD : Cup.DualLeftExact SA C)
    -- free resolution: ONLY the mapped terms A, A' are finitely generated ℤ-free;
    -- the kernel-end term A'' = SA.X₃ may be torsion (no freeness hypothesis).
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    -- C-hypotheses (negative branch): level-compact AND N_U C divisible for all U
    (hCLC : CFT.ClassFormations.IsLevelCompact C)
    (hCdiv : CFT.ClassFormations.LayerUniversalNormsDivisible C)
    -- level-compactness / surjectivity data of the DUAL sequence required by the
    -- universal-norm snake map `tateδLES`; existence provenance from the C-hyps,
    -- discharged by the consumer (profinite-cup-10).
    (hLCd₁ : CFT.ClassFormations.IsLevelCompact (Cup.dualSC SA C).X₁)
    (hLCd₂ : CFT.ClassFormations.IsLevelCompact (Cup.dualSC SA C).X₂)
    (hLCd₃ : CFT.ClassFormations.IsLevelCompact (Cup.dualSC SA C).X₃)
    (hcfd : CFT.ClassFormations.IsContinuousFixedMap hLCd₁ hLCd₂ (Cup.dualSC SA C).f)
    (hcgd : CFT.ClassFormations.IsContinuousFixedMap hLCd₂ hLCd₃ (Cup.dualSC SA C).g)
    (hLCsurj : CFT.ClassFormations.UNSurjHyp
        (Cup.dualSC SA C).X₂ (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).g)
    -- connecting-map data for the second (original-sequence) factor: trivializing
    -- subgroup fixing SA.
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (m q : ℤ) (hmq : m + q = 2) (hm : m ≤ -1)
    -- the two evaluation cups, at bidegrees (m+1, q-1) and (m, q)
    (cupHat : tateProfinite (Cup.dualSC SA C).X₁ (m + 1) ⊗ tateProfinite SA.X₃ (q - 1) ⟶
        tateProfinite C ((m + 1) + (q - 1)))
    (cupAlpha : tateProfinite (Cup.dualSC SA C).X₃ m ⊗ tateProfinite SA.X₁ q ⟶
        tateProfinite C (m + q))
    (hcupHat : IsProfiniteEvalCupPairing (Cup.dualSC SA C).X₁ SA.X₃ C
        (Cup.evalPairing SA.X₃ C) (m + 1) (q - 1) cupHat)
    (hcupAlpha : IsProfiniteEvalCupPairing (Cup.dualSC SA C).X₃ SA.X₁ C
        (Cup.evalPairing SA.X₁ C) m q cupAlpha)
    (ahat : tateProfinite (Cup.dualSC SA C).X₃ m)
    (α : tateProfinite SA.X₃ (q - 1)) :
    (eqToHom (show tateProfinite C ((m + 1) + (q - 1)) = tateProfinite C (m + q) from by
          rw [show (m + 1) + (q - 1) = m + q from by ring])).hom
        (cupHat.hom
          (((CFT.ClassFormations.tateδLES (Cup.dualSC SA C).X₁ (Cup.dualSC SA C).X₂
                (Cup.dualSC SA C).X₃ (Cup.dualSC SA C).f (Cup.dualSC SA C).g
                (Cup.dualSC SA C).zero
                (hSD.exact)
                ((Rep.mono_iff_injective _).1 hSD.mono_f)
                hLCd₁ hLCd₂ hLCd₃ hcfd hcgd hLCsurj m hm).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ m.natAbs) •
          cupAlpha.hom
            (ahat ⊗ₜ[ℤ]
              (eqToHom (show tateProfinite SA.X₁ ((q - 1) + 1) = tateProfinite SA.X₁ q from by
                    rw [show (q - 1) + 1 = q from by ring])).hom
                ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (q - 1)).hom α)) = 0 := by
  -- Standing hypotheses of the port-source statement that this proof does not use;
  -- binder names are statement text, so they are kept and marked used here.
  have _ := hCLC
  -- Decomposed (profinite-cup-10) into the layer/universal-norm-column route
  -- profinite-cup-10-1..10-5; the final assembly (profinite-cup-10-5-3-4) consumes
  -- the common-layer refinement (4-1), the two reconciliations (4-2 R1, 4-3 R2),
  -- the two cup peels, and the finite per-layer two-cup identity.
  classical
  -- Instances: X₁, X₂ are finitely generated free; X₃ is a quotient of the finite
  -- X₂ (surjection `SA.g`), hence finitely generated (needed by the finite identity).
  have : Module.Free ℤ SA.X₁ := hX₁free
  have : Module.Finite ℤ SA.X₁ := hX₁fin
  have : Module.Free ℤ SA.X₂ := hX₂free
  have : Module.Finite ℤ SA.X₂ := hX₂fin
  have : Module.Finite ℤ SA.X₃ :=
    Module.Finite.of_surjective (hM := hX₂fin) SA.g.hom.toLinearMap
      ((Rep.epi_iff_surjective SA.g).1 hSA.epi_g)
  -- STEP (1): common layer `V`, representative `α_V`, and the full hypothesis bundle.
  obtain ⟨V, α_V, hVUA, hVsurj, hVfix1, hVfix2, hSA_V, hα⟩ :=
    exists_common_layer_repr_divisible_neg SA hSA C UA hA₁ hA₂ hA₃ hLCsurj m q hmq hm α
  -- degree bridges `(q-1)+1 = q` and `(m+1)+(q-1) = m+q`
  have hgc : groupCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) ((q - 1) + 1).toNat
      = groupCohomology (Rep.quotientToInvariants SA.X₁ (V : Subgroup G)) q.toNat := by
    rw [show ((q - 1) + 1).toNat = q.toNat from by omega]
  have hgcC : groupCohomology (Rep.quotientToInvariants C (V : Subgroup G))
      ((m + 1) + (q - 1)).toNat
      = groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) (m + q).toNat := by
    rw [show (m + 1) + (q - 1) = m + q from by ring]
  -- STEP (4): the finite per-layer two-cup identity, at the SHARED residual first
  -- factor `ahat_fi := (flexibility ≫ flexibilityLimitπ) ahat`, LHS `= 0`.
  have hfin := profiniteLayerCup_evalDelta_two_term_sum_eq_zero
    hVfix1 hVfix2 hSD hVsurj hSA_V hCdiv m q hmq hm
    (((flexibility hLCd₃ (univNormFamily (Cup.dualSC SA C).X₃)
          (fun W => layerUniversalNorms_isClosed hLCd₃ W) hm).hom
        ≫ (unUnivNormFamily (Cup.dualSC SA C).X₃).flexibilityLimitπ m hm V) ahat) α_V
  -- Degree-cast coherence: pull `ι_C^{m+q}(V)` out of the degree-`(m+1)+(q-1)` term.
  have hcast : ∀
      (x : groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) ((m + 1) + (q - 1)).toNat),
      (eqToHom (show tateProfinite C ((m + 1) + (q - 1)) = tateProfinite C (m + q) from by
            rw [show (m + 1) + (q - 1) = m + q from by ring])).hom
          ((tateProfiniteι C ((m + 1) + (q - 1)) (by omega) V).hom x)
        = (tateProfiniteι C (m + q) (by omega) V).hom ((eqToHom hgcC).hom x) := by
    intro x
    have hh := ConcreteCategory.congr_hom
      (tateProfiniteι_deg_cast C (a := (m + 1) + (q - 1)) (b := m + q)
        (show (m + 1) + (q - 1) = m + q from by ring) (by omega) (by omega) V) x
    simpa only [ModuleCat.comp_apply] using hh
  -- STEP (2)+(3), second cup: peel `cupAlpha` at `V`, then reconcile the two finite
  -- factors (R1 term2 first factor, R2 second-factor δ) to the finite identity inputs.
  rw [cupAlpha_layer_peel SA hSA C UA hA₁ hA₂ hA₃ m q hmq hm cupAlpha hcupAlpha ahat V hVUA
        α_V α hα,
      tateProfiniteπ_eq_term2_first_factor hVfix1 hVfix2 hSA_V hCdiv hLCd₃ m hm ahat,
      finiteLayerConnectingNatTrans_app_eq_groupCohomologyδ SA hSA UA hA₁ hA₂ hA₃ m q hmq
        (by omega) V hVUA hSA_V α_V hgc,
      hα]
  -- STEP (2), first cup: peel `cupHat` at `V`; case-split the first-factor regime.
  rcases lt_or_eq_of_le hm with hlt | heq
  · -- STRICT branch `m ≤ -2` (so `m + 1 ≤ -1`): `cupHat` peel matches the finite
    -- identity's term1 first factor directly.
    have hm2 : m + 1 ≤ -1 := by omega
    rw [cupHat_layer_peel_divisible_neg_strict SA C hSD m q hmq hm hm2 hLCd₁ hLCd₂ hLCd₃
          hcfd hcgd hLCsurj cupHat hcupHat ⟨V, hVsurj⟩ ahat α_V, hcast]
    -- Both cup terms are now `ι_C^{m+q}(V)` of the two finite `profiniteLayerCup`
    -- summands, whose bracketed sum is exactly `hfin = 0` (up to defeq: `.obj`/`V`,
    -- composite splitting, `(dualSC).X₃ = homRep`).  Fold the sign scalar into `ι`.
    have hsm : ∀ (y : groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) (m + q).toNat),
        (-1 : ℤ) ^ m.natAbs • (tateProfiniteι C (m + q) (by omega) V).hom y
          = (tateProfiniteι C (m + q) (by omega) V).hom ((-1 : ℤ) ^ m.natAbs • y) :=
      fun y => (map_zsmul (tateProfiniteι C (m + q) (by omega) V).hom _ y).symm
    rw [hsm]
    have himg := congrArg (fun z => (tateProfiniteι C (m + q) (by omega) V).hom z) hfin
    simp only [map_add, map_zero] at himg
    exact himg
  · -- ENDPOINT branch `m = -1` (target degree `0`): the terminal-segment peel's term1
    -- first factor (`residualToLayerTate`/`profiniteLayerTateZeroIso` form) is a
    -- genuinely different (degree-0) presentation, NOT defeq to the finite identity's
    -- `unSurjColumnδFlex' ≫ map inclusion` form, so it is reconciled by
    -- `cupHat_endpoint_first_factor_reconcile` (proved in
    -- `profinite-cup-10-5-3-4-5-1`); the branch then closes as the strict branch does.
    subst heq
    rw [cupHat_layer_peel_divisible_neg_endpoint SA C hSD q hmq hLCd₁ hLCd₂ hLCd₃
          hcfd hcgd hLCsurj cupHat hcupHat ⟨V, hVsurj⟩ ahat α_V, hcast]
    -- Reconcile the terminal-segment (degree-0 snake) first factor with the strict
    -- `unSurjColumnδFlex' ≫ map inclusion` form expected by the finite identity.
    rw [cupHat_endpoint_first_factor_reconcile SA C hSD hLCd₁ hLCd₃ ⟨V, hVsurj⟩ ahat]
    -- Now identical to the strict branch: fold the sign scalar into `ι` and apply
    -- the finite two-cup identity `hfin` pushed through `ι_C^{-1+q}(V)`.
    have hsm : ∀
        (y : groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) ((-1 : ℤ) + q).toNat),
        (-1 : ℤ) ^ ((-1 : ℤ)).natAbs • (tateProfiniteι C ((-1 : ℤ) + q) (by omega) V).hom y
          = (tateProfiniteι C ((-1 : ℤ) + q) (by omega) V).hom
              ((-1 : ℤ) ^ ((-1 : ℤ)).natAbs • y) :=
      fun y => (map_zsmul (tateProfiniteι C ((-1 : ℤ) + q) (by omega) V).hom _ y).symm
    rw [hsm]
    have himg := congrArg (fun z => (tateProfiniteι C ((-1 : ℤ) + q) (by omega) V).hom z) hfin
    simp only [map_add, map_zero] at himg
    exact himg

end CompatEvalDelta

section CompatEvalDeltaDivisiblePos

/-!
## `prop:profinite-cup-compat` clause (v'-β) — two-sided δ-compatibility for the
evaluation pairing, free-resolution / torsion-`A''` branch, SEAM + POSITIVE regime
(`\label{prop:profinite-cup-compat-divisible-pos}`)

This is the seam-and-positive sub-branch of clause (v'). It presents the finitely
generated `A''` by a **free resolution** `0 → A' → A → A'' → 0` in which the two
*mapped* terms `A, A'` are finitely generated `ℤ`-free and only the kernel-end
term `A''` is possibly torsion. At the fixed target degree `m + q = 2` the same
identity as clause (v) holds,

  `(δα̂) ∪ α + (-1)^m · (α̂ ∪ (δα)) = 0   in H²(G, C)`,

for `α̂ ∈ Ĥ^m(G, Hom(A',C))`, `α ∈ Ĥ^{q-1}(G, A'')`, **under the seam-and-positive
regime** `m ≥ 0` (the seam `m = 0`, `Ĥ⁰ → H¹`, together with all `m ≥ 1`;
equivalently `q ≤ 2`) and under **both** of the following hypotheses on `C`
(blueprint.tex `prop:profinite-cup-compat-divisible-pos`):

* `C` is level-compact (`hClc`) and the universal-norm subgroup `N_U C`
  (`layerUniversalNorms C U`) is **divisible** for every open normal `U`
  (`hDiv : LayerUniversalNormsDivisible C`) — this supplies the negative segment
  reaching `Ĥ⁰`;
* `Ext¹_ℤ(A'', C) = 0`, i.e. `C / n_j C = 0` for every torsion order `n_j` of
  `A''` — the `p`-divisibility condition (`hExt`). This makes the **global** dual
  sequence `0 → Hom(A'',C) → Hom(A,C) → Hom(A',C) → 0` short exact, so that
  `cf:tate-les-lc`(ii)/(iii) extends it across the seam and turns the seam and
  positive-degree `Hom(-,C)`-side maps `δα̂ : Ĥ^m(G,Hom(A',C)) →
  Ĥ^{m+1}(G,Hom(A'',C))` into **ordinary** connecting maps.

Unlike clause (v'-α) (negative branch, `m ≤ -1`, universal-norm snake of
`cf:tate-les-lc`(i)), here both `δα̂` and `δα` are the unified integral profinite
Tate connecting map `tateProfiniteδ` of the (globally short-exact) dual sequence
`Cup.dualSC SA C` (first factor) and of the original sequence `SA` (second
factor), respectively — the same connecting maps as clause (v).

The global short-exactness of `Cup.dualSC SA C` is the concrete content of
`Ext¹_ℤ(A'',C) = 0`; it is passed as `hSD` (the consumer `profinite-cup-11`
discharges it from `hExt` per `rem:profinite-cup-formalization`). BOTH `C`
divisibility hypotheses are carried in force and are *not* merged with the
(v'-α) branch.

Proof deferred to `profinite-cup-11`.
-/

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

set_option backward.isDefEq.respectTransparency.types false in
/-- **`prop:profinite-cup-compat` (v'-β)** — two-sided δ-compatibility for the
evaluation pairing, free-resolution / torsion-`A''` branch, SEAM + POSITIVE regime.

`SA : 0 → A' → A → A'' → 0` is a free resolution: `A = SA.X₂` and `A' = SA.X₁`
are finitely generated `ℤ`-free (`hX₁free`/`hX₁fin`, `hX₂free`/`hX₂fin`) and only
the kernel-end term `A'' = SA.X₃` is possibly torsion (finitely generated,
`hX₃fin`, but *not* assumed `ℤ`-free). Both `C`-hypotheses are in force: `C`
level-compact (`hClc`), `N_U C` divisible for every open normal `U` (`hDiv`),
and `Ext¹_ℤ(A'',C) = 0` in the form `C / n_j C = 0` for every torsion order
`n_j` of `A''` (`hExt`). The global dual short-exactness furnished by that Ext
vanishing is passed as `hSD`. For the seam-and-positive regime `0 ≤ m` with
`m + q = 2`, and all `α̂ ∈ Ĥ^m(G, Hom(A',C))`, `α ∈ Ĥ^{q-1}(G, A'')`,

  `(δα̂) ∪ α + (-1)^m · (α̂ ∪ (δα)) = 0   in H^{m+q}(G, C) = H²(G, C)`.

The degree bridge `(m+1)+(q-1) = m+q` on the first cup is carried by `eqToHom`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-pos
-- (two-sided δ-compatibility, evaluation pairing, free-resolution/torsion-A'' branch,
--  seam m=0 + all m≥1; both N_U C divisible and Ext¹_ℤ(A'',C)=0 in force; target m+q=2)
-- blueprint.tex cf:tate-les-lc (ii)/(iii) (ordinary connecting maps of the globally
--  short-exact dual sequence across the seam and in positive degree)
-- blueprint.tex rem:profinite-cup-formalization (how the consumer discharges Ext¹=0)
-- Length (~50 lines): dispatch to the seam/positive regime lemmas plus the hypothesis
-- bookkeeping; necessary.
theorem profiniteCup_compat_evalDelta_divisiblePos
    (SA : ShortComplex (Rep ℤ G)) (hSA : SA.ShortExact) (C : Rep ℤ G)
    -- global dual SES exactness (seam+pos branch: the concrete content of
    -- `Ext¹_ℤ(A'',C)=0`; the consumer `profinite-cup-11` derives it from `hExt`)
    (hSD : (Cup.dualSC SA C).ShortExact)
    -- free resolution: A = SA.X₂ and A' = SA.X₁ finitely generated ℤ-free; A'' = SA.X₃
    -- finitely generated but only the kernel-end term, possibly torsion (NOT ℤ-free)
    (hX₁free : Module.Free ℤ SA.X₁.V) (hX₁fin : Module.Finite ℤ SA.X₁.V)
    (hX₂free : Module.Free ℤ SA.X₂.V) (hX₂fin : Module.Finite ℤ SA.X₂.V)
    (hX₃fin : Module.Finite ℤ SA.X₃.V)
    -- BOTH C-hypotheses of (v'-β), carried in force and NOT merged with (v'-α):
    -- (a) C level-compact and N_U C divisible for every open normal U;
    (hClc : CFT.ClassFormations.IsLevelCompact C)
    (hDiv : CFT.ClassFormations.LayerUniversalNormsDivisible C)
    -- (b) Ext¹_ℤ(A'',C)=0, rendered as `C/n_j C = 0` for every torsion order n_j of
    -- A'': for each finite-order element of A'' of (positive) additive order n,
    -- multiplication by n on C is surjective (n • · surjective ⟺ C/nC = 0). Requiring
    -- this for every torsion element's order is equivalent to Ext¹_ℤ(A'',C)=0 for
    -- finitely generated A''; it is the `p`-divisibility condition of the blueprint.
    (hExt : ∀ a : SA.X₃.V, 0 < addOrderOf a →
        Function.Surjective (fun c : C.V => (addOrderOf a) • c))
    -- connecting-map data: trivializing subgroups fixing the two sequences
    (UA : OpenNormalSubgroup G)
    (hA₁ : IsFixedBy SA.X₁ (UA : Subgroup G)) (hA₂ : IsFixedBy SA.X₂ (UA : Subgroup G))
    (hA₃ : IsFixedBy SA.X₃ (UA : Subgroup G))
    (UD : OpenNormalSubgroup G)
    (hD₁ : IsFixedBy (Cup.dualSC SA C).X₁ (UD : Subgroup G))
    (hD₂ : IsFixedBy (Cup.dualSC SA C).X₂ (UD : Subgroup G))
    (hD₃ : IsFixedBy (Cup.dualSC SA C).X₃ (UD : Subgroup G))
    -- SEAM + POSITIVE regime: `m ≥ 0` (the seam m = 0 and all m ≥ 1), m + q = 2
    (m q : ℤ) (hmq : m + q = 2) (hm : 0 ≤ m)
    -- the two evaluation cups, at bidegrees (m+1, q-1) and (m, q)
    (cupHat : tateProfinite (Cup.dualSC SA C).X₁ (m + 1) ⊗ tateProfinite SA.X₃ (q - 1) ⟶
        tateProfinite C ((m + 1) + (q - 1)))
    (cupAlpha : tateProfinite (Cup.dualSC SA C).X₃ m ⊗ tateProfinite SA.X₁ q ⟶
        tateProfinite C (m + q))
    (hcupHat : IsProfiniteEvalCupPairing (Cup.dualSC SA C).X₁ SA.X₃ C
        (Cup.evalPairing SA.X₃ C) (m + 1) (q - 1) cupHat)
    (hcupAlpha : IsProfiniteEvalCupPairing (Cup.dualSC SA C).X₃ SA.X₁ C
        (Cup.evalPairing SA.X₁ C) m q cupAlpha)
    (ahat : tateProfinite (Cup.dualSC SA C).X₃ m)
    (α : tateProfinite SA.X₃ (q - 1)) :
    (eqToHom (show tateProfinite C ((m + 1) + (q - 1)) = tateProfinite C (m + q) from by
          rw [show (m + 1) + (q - 1) = m + q from by ring])).hom
        (cupHat.hom
          (((tateProfiniteδ (Cup.dualSC SA C) hSD UD hD₁ hD₂ hD₃ m).hom ahat) ⊗ₜ[ℤ] α))
      + ((-1 : ℤ) ^ m.natAbs) •
          cupAlpha.hom
            (ahat ⊗ₜ[ℤ]
              (eqToHom (show tateProfinite SA.X₁ ((q - 1) + 1) = tateProfinite SA.X₁ q from by
                    rw [show (q - 1) + 1 = q from by ring])).hom
                ((tateProfiniteδ SA hSA UA hA₁ hA₂ hA₃ (q - 1)).hom α)) = 0 := by
  -- Standing hypotheses of the port-source statement that this proof does not use;
  -- binder names are statement text, so they are kept and marked used here.
  have _ := hX₁free
  have _ := hX₁fin
  have _ := hX₂free
  have _ := hX₂fin
  have _ := hX₃fin
  have _ := hClc
  have _ := hDiv
  have _ := hExt
  have _ := hm
  -- Seam + positive regime (`0 ≤ m`, i.e. `m + 1 ≥ 1`): with the GLOBAL dual
  -- sequence short-exact (`hSD`, the concrete content of `Ext¹_ℤ(A'',C)=0` supplied
  -- by the `p`-divisibility hypothesis `hExt`), the first-factor connecting map is the
  -- ordinary integral profinite Tate connecting map `tateProfiniteδ (Cup.dualSC SA C)`
  -- — exactly as in clause (v). Concretely, `cf:tate-les-lc`(ii)/(iii) identifies the
  -- seam/positive-degree `Hom(-,C)`-side connecting map computed on continuous
  -- cochains (`profinite-cup:cts-delta`) with `tateProfiniteδ` of the globally
  -- short-exact dual sequence. Hence the identity is the same instance of the general
  -- two-sided δ-cup combinator `profiniteCup_delta_both` (`profinite-cup-9-1`,
  -- `cup:delta-both-tate`(a)) used by clause (v): specialize to `S := dualSC SA C`,
  -- `T := SA`, with the evaluation pairings, and discharge the three commuting-square
  -- hypotheses from `evalPairing_pre` and `(dualSC SA C).zero`. The divisibility
  -- (`hClc`, `hDiv`) and Ext-vanishing (`hExt`) hypotheses are the provenance of
  -- `hSD` (the negative branch (v'-α) additionally needs them for the universal-norm
  -- snake map; here `m + 1 ≥ 1` puts the dual-side δ in the ordinary range, so they
  -- are not further consumed) — mirroring how the ℤ-freeness of `A''` is the
  -- provenance of `hSD` in clause (v).
  refine profiniteCup_delta_both (Cup.dualSC SA C) SA hSD hSA C
    (Cup.evalPairing SA.X₂ C) (Cup.evalPairing SA.X₃ C) (Cup.evalPairing SA.X₁ C)
    ?_ ?_ ?_ UD hD₁ hD₂ hD₃ UA hA₁ hA₂ hA₃ m q hmq cupHat cupAlpha
    hcupHat hcupAlpha ahat α
  · -- hann: `((pre SA.g).app C ⊗ SA.f) ≫ evalPairing SA.X₂ C = 0`, from the
    -- complex identity of the dual short complex.
    have hz : (MonoidalClosed.pre SA.g).app C ≫ (MonoidalClosed.pre SA.f).app C = 0 :=
      (Cup.dualSC SA C).zero
    calc MonoidalCategory.tensorHom (Cup.dualSC SA C).f SA.f ≫ Cup.evalPairing SA.X₂ C
        = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C) (𝟙 SA.X₁)
            ≫ (MonoidalCategory.tensorHom (𝟙 ((ihom SA.X₂).obj C)) SA.f
              ≫ Cup.evalPairing SA.X₂ C) := by
          rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]; simp [Cup.dualSC]
      _ = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C) (𝟙 SA.X₁)
            ≫ (MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.f).app C) (𝟙 SA.X₁)
              ≫ Cup.evalPairing SA.X₁ C) := by rw [Cup.evalPairing_pre]
      _ = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C
              ≫ (MonoidalClosed.pre SA.f).app C) (𝟙 SA.X₁) ≫ Cup.evalPairing SA.X₁ C := by
          rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
      _ = 0 := by rw [hz]; simp
  · -- hleft
    exact Cup.evalPairing_pre C SA.f
  · -- hright
    exact (Cup.evalPairing_pre C SA.g).symm

end CompatEvalDeltaDivisiblePos

end CFT.ProfiniteCup
