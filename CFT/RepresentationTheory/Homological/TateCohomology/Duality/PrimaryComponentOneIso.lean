/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponent

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TargetDualIdentificationPos

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Topology.CompactOpen
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Part 10: the `i = 1` `p`-primary iso `θ₁(p)`, split into its two conjuncts

This module supplies the two pieces the `i = 1` `p`-primary refinement
(`thetaOnePrimary_algebraic_iso`, blueprint `\label{dual:abstract}`(ii) /
`\label{dual:ii-content}`, degree `i = 1`) reduces to, isolating the *algebraic*
five-lemma content from the *genuinely topological* `i = 1` subtlety:

1. **Algebraic isomorphism + pairing compatibility**
   (`thetaOnePrimary_pairing_algEquiv`, `dual-5-3-1`): the pairing map
   `θ₁ = thetaOneCts` restricts to an `AddEquiv`
   `Ĥ¹(G,Hom(A,C))(p) ≃+ Ĥ¹(G,A)(p)^∨` on the `p`-primary components, inducing the
   pairing (`(e x) y = thetaOneCts … (↑x) (↑y)`).  This is the `p`-primary
   five-lemma re-run of blueprint Step 3 (deferred).

2. **The discrete↔profinite finiteness criterion** — the `i = 1` subtlety.  For the
   algebraic equiv `e`, the two directions of

       (∃ et : Ĥ¹(G,Hom(A,C))(p) ≃ₜ+ Ĥ¹(G,A)(p)^∨, ⇑et = ⇑e)
         ↔ Finite (Ĥ¹(G,A)(p))

   are split:
   * **reverse** (`thetaOnePrimary_topological_of_finite`, *proved here*): if the
     discrete `p`-primary group `Ĥ¹(G,A)(p)` is finite, its continuous `ℚ/ℤ`-dual is
     discrete (`discreteTopology_continuousAddMonoidHom_qmodzd`), so the algebraic
     equiv `e` between two discrete groups upgrades to a `ContinuousAddEquiv` for
     free;
   * **forward** (`thetaOnePrimary_finite_of_topological`, `dual-5-3-2`, deferred):
     if `e` underlies a homeomorphism onto the profinite dual, the discrete source
     forces the dual to be discrete, whence (a discrete compact-open `ℚ/ℤ`-dual is
     the dual of a finitely generated `p`-primary group, which — being torsion — is
     finite) `Ĥ¹(G,A)(p)` is finite.

The assembly of these into `thetaOnePrimary_algebraic_iso` lives in
`CFT/Duality/Abstract.lean` (`dual-5-3`), a `lake build`-verified glue proof that
completes the reverse direction of the criterion; only the algebraic five-lemma
(`dual-5-3-1`) and the forward finiteness direction (`dual-5-3-2`) remain as
strictly-smaller obligations.

## Reuse (do not redefine)

* `p`-primary component `AddCommGroup.primaryComponent` : Mathlib (via
  `TateCohomology.PrimaryComponent`).
* continuous adjoint pairing map `thetaOneCts`, coefficient object `QModZd`,
  discrete Tate incarnation `TateDisc` : `TateCohomology.TopologicalDual` (`dual-1-3`).
* `discreteTopology_continuousAddMonoidHom_qmodzd` (dual of a compact additive group
  is discrete) : `TateCohomology.TargetDualIdentificationPos`.
* `ContinuousAddEquiv` (`≃ₜ+`) : Mathlib.
-/

@[expose] public section

open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **`p^∞ ∣ #G`** (blueprint `dual:abstract`(ii)): the `p`-part of the profinite
order of `G` is infinite, i.e. `p^n` divides the (finite) order of some finite
quotient `G/U` for every `n`.  Expressed on the cofinal system of open normal
subgroups `U ⊴ G` on which the whole profinite Tate apparatus is indexed
(`dual:abstract-hypotheses`): for every `n` there is an open normal `U` with
`p^n ∣ #(G/U)`.  (No Mathlib notion of the supernatural order of an arbitrary
profinite group is available, so this predicate is stated directly.) -/
-- blueprint.tex dual:abstract (ii) (`p^∞ ∣ #G`, p-part of the profinite order of G)
def PInftyDvdCard (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (p : ℕ) : Prop :=
  ∀ n : ℕ, ∃ U : OpenNormalSubgroup G, (p ^ n : ℕ) ∣ Nat.card (G ⧸ U.toSubgroup)

/-- **`C` is `p`-divisible** (blueprint `dual:abstract`(ii)): multiplication by `p`
is surjective on `C`, i.e. `C = pC` (equivalently `C/pC = 0`).  This is the
hypothesis discharged in Step 3 of the proof via `Ext¹_ℤ(A,C) = 0`
(`dual:abstract-hypotheses`). -/
-- blueprint.tex dual:abstract (ii) / dual:abstract-hypotheses (`C` p-divisible, C = pC)
-- PORT (PORT_STANDARD.md rule 3): `@[implicit_reducible]` — a transparent wrapper, a named
-- `Prop` abbreviation for `∀ c, ∃ c', (p : ℤ) • c' = c` with no structure of its own; consumers
-- pass a hypothesis `h : IsPDivisible C p` where the unfolded statement is expected.
@[implicit_reducible]
def IsPDivisible (C : Rep ℤ G) (p : ℕ) : Prop :=
  ∀ c : C, ∃ c' : C, (p : ℤ) • c' = c

/-- **The restricted algebraic pairing map** underlying `θ₁(p)` (`dual:abstract`(ii)
/ `dual:ii-content`, degree `i = 1`).  The adjoint character `θ₁(↑x) = thetaOneCts A C … ↑x`
(a `TateDisc A 1 →ₜ+ QModZd`) restricted, by precomposition with the continuous subtype
inclusion of the `p`-primary component `AddCommGroup.primaryComponent (TateDisc A 1) p`,
to the `p`-primary target; the source is likewise restricted to the `p`-primary
component of `TateDisc (homRep A C) 1`.  Additivity is inherited from
`thetaOneCts_map_zero`/`thetaOneCts_map_add`.  This is the map whose algebraic
bijectivity is the mathematical content of `dual-5-3-1-1`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (underlying algebraic θ₁(p), i = 1)
noncomputable def thetaOnePrimaryMap (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (p : ℕ) :
    ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p) →+
      (↥(AddCommGroup.primaryComponent (TateDisc A 1) p) →ₜ+ QModZd) where
  toFun x :=
    (thetaOneCts A C fmC hCd (x : TateDisc (homRep A C) 1)).comp
      ⟨(AddCommGroup.primaryComponent (TateDisc A 1) p).subtype, continuous_subtype_val⟩
  map_zero' := by
    ext y
    simp only [AddSubgroup.coe_zero, thetaOneCts_map_zero,
      ContinuousAddMonoidHom.coe_comp, Function.comp_apply,
      ContinuousAddMonoidHom.coe_zero, Pi.zero_apply]
  map_add' x₁ x₂ := by
    ext y
    simp only [AddSubgroup.coe_add, thetaOneCts_map_add,
      ContinuousAddMonoidHom.coe_comp, Function.comp_apply,
      ContinuousAddMonoidHom.add_apply]

/-- **Value of the restricted map `thetaOnePrimaryMap`.**  Applied to a `p`-primary
source class `x` and a `p`-primary target class `y`, it is the adjoint pairing value
`θ₁(↑x)(↑y)`.  Definitional (the restriction is precomposition with the subtype
inclusion). -/
theorem thetaOnePrimaryMap_apply_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (p : ℕ)
    (x : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p))
    (y : ↥(AddCommGroup.primaryComponent (TateDisc A 1) p)) :
    thetaOnePrimaryMap A C fmC hCd p x y
      = thetaOneCts A C fmC hCd (↑x) (↑y) := rfl

omit [TotallyDisconnectedSpace G] in
/-- **Finiteness criterion, reverse direction** (`dual:ii-content`, degree `i = 1`):
if the discrete `p`-primary group `Ĥ¹(G,A)(p)` is **finite**, then any algebraic
equiv `e : Ĥ¹(G,Hom(A,C))(p) ≃+ Ĥ¹(G,A)(p)^∨` underlies a `ContinuousAddEquiv` with
the same underlying function.  Both sides are then finite discrete groups: the
source `Ĥ¹(G,Hom(A,C))(p)` is discrete (a subtype of the discrete `TateDisc`), and
the target `ℚ/ℤ`-dual of the now-compact `Ĥ¹(G,A)(p)` is discrete
(`discreteTopology_continuousAddMonoidHom_qmodzd`), so continuity of both `e` and its
inverse is automatic (`continuous_of_discreteTopology`).  Fully proved. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (i = 1 finiteness criterion, reverse)
theorem thetaOnePrimary_topological_of_finite (A C : Rep ℤ G) [Module.Finite ℤ A]
    (p : ℕ)
    (e : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p)
        ≃+ (↥(AddCommGroup.primaryComponent (TateDisc A 1) p) →ₜ+ QModZd))
    (hfin : Finite ↥(AddCommGroup.primaryComponent (TateDisc A 1) p)) :
    ∃ et : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p)
        ≃ₜ+ (↥(AddCommGroup.primaryComponent (TateDisc A 1) p) →ₜ+ QModZd),
      ⇑et = ⇑e := by
  have := hfin
  have : CompactSpace ↥(AddCommGroup.primaryComponent (TateDisc A 1) p) :=
    Finite.compactSpace
  have : DiscreteTopology
      (↥(AddCommGroup.primaryComponent (TateDisc A 1) p) →ₜ+ QModZd) :=
    discreteTopology_continuousAddMonoidHom_qmodzd
  exact ⟨{ toAddEquiv := e
           continuous_toFun := continuous_of_discreteTopology
           continuous_invFun := continuous_of_discreteTopology }, rfl⟩

/-- **Discreteness of the `ℚ/ℤ`-dual pins finitely many separating points.**  For a
*discrete* abelian group `P`, if its continuous compact-open `ℚ/ℤ`-dual
`P →ₜ+ QModZd` is discrete, there is a **finite** set `F ⊆ P` such that any
continuous character vanishing on `F` vanishes identically.

Proof: `{0}` is open in the discrete dual `Y := P →ₜ+ QModZd`, whose topology is
induced from the compact-open topology on `C(P, ℚ/ℤ)` (`isInducing_toContinuousMap`).
So `{0} = toContinuousMap ⁻¹' V` for an open `V` containing the zero map, and the
compact-open neighbourhood basis (`ContinuousMap.mem_nhds_iff`) yields a finite
collection of `(K, U)` (compact `K`, open `U ∋ 0`) whose common `MapsTo` set lies in
`V`.  As `P` is discrete each compact `K` is finite (`IsCompact.finite_of_discrete`),
so `F := ⋃ K` is finite; a character killing `F` maps every such `K` into `U` (both
contain `0`), hence lands in `V`, hence is `0`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (i = 1 criterion, discrete-dual core)
private theorem exists_finite_separating_of_discreteDual
    {P : Type*} [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    (hd : DiscreteTopology (P →ₜ+ QModZd)) :
    ∃ F : Set P, F.Finite ∧ ∀ f : P →ₜ+ QModZd, (∀ x ∈ F, f x = 0) → f = 0 := by
  classical
  have hiso := ContinuousAddMonoidHom.isInducing_toContinuousMap P QModZd
  have hopen : IsOpen ({(0 : P →ₜ+ QModZd)} : Set (P →ₜ+ QModZd)) := isOpen_discrete _
  obtain ⟨V, hVopen, hVpre⟩ := hiso.isOpen_iff.1 hopen
  have h0mem : (0 : P →ₜ+ QModZd).toContinuousMap ∈ V := by
    have hmem : (0 : P →ₜ+ QModZd) ∈ ContinuousAddMonoidHom.toContinuousMap ⁻¹' V := by
      rw [hVpre]; rfl
    exact hmem
  have hVnhds : V ∈ nhds ((0 : P →ₜ+ QModZd).toContinuousMap) := hVopen.mem_nhds h0mem
  obtain ⟨Sset, hSfin, hSmaps, hSsub⟩ := ContinuousMap.mem_nhds_iff.1 hVnhds
  refine ⟨⋃ KU ∈ Sset, (KU.1 : Set P), ?_, ?_⟩
  · refine hSfin.biUnion fun KU hKU => ?_
    exact (hSmaps KU.1 KU.2 hKU).1.finite_of_discrete
  · intro f hf
    have hpre : f ∈ ContinuousAddMonoidHom.toContinuousMap ⁻¹' V := by
      change f.toContinuousMap ∈ V
      apply hSsub
      intro K U hKU y hyK
      have hyF : y ∈ ⋃ KU ∈ Sset, (KU.1 : Set P) := Set.mem_biUnion hKU hyK
      have h0U : (0 : QModZd) ∈ U := by
        have hm := (hSmaps K U hKU).2.2 hyK
        simpa using hm
      have hfy : f.toContinuousMap y = 0 := by simpa using hf y hyF
      change f.toContinuousMap y ∈ U
      rw [hfy]; exact h0U
    rw [hVpre] at hpre
    exact Set.mem_singleton_iff.1 hpre

/-- **A discrete `p`-primary group with discrete `ℚ/ℤ`-dual is finite.**  For a
*discrete torsion* abelian group `P` whose continuous `ℚ/ℤ`-dual `P →ₜ+ QModZd` is
discrete, `P` is finite.

Proof: `exists_finite_separating_of_discreteDual` gives a finite `F` such that
characters vanishing on `F` vanish identically.  Then `AddSubgroup.closure F = ⊤`:
otherwise the quotient `P ⧸ closure F` is nonzero, and since `ℚ/ℤ` is an injective
cogenerator (`CharacterModule.exists_character_apply_ne_zero_of_ne_zero`) there is a
character of the quotient — pulled back to `P` it vanishes on `closure F ⊇ F` but not
identically, contradiction.  Hence `P` is generated by the finite `F`
(`AddGroup.fg_iff`), so being finitely generated **and** torsion it is finite
(`AddCommGroup.finite_of_fg_isAddTorsion`). -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (i = 1 finiteness criterion, algebraic core)
private theorem finite_of_discreteDual
    {P : Type*} [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
    (htor : IsAddTorsion P)
    (hd : DiscreteTopology (P →ₜ+ QModZd)) :
    Finite P := by
  obtain ⟨F, hFin, hsep⟩ := exists_finite_separating_of_discreteDual hd
  have htop : AddSubgroup.closure F = ⊤ := by
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x, x ∉ AddSubgroup.closure F := by
      by_contra hcon
      push Not at hcon
      exact hne (eq_top_iff.2 fun y _ => hcon y)
    set H := AddSubgroup.closure F with hH
    have hxne : (QuotientAddGroup.mk x : P ⧸ H) ≠ 0 := by
      rw [Ne, QuotientAddGroup.eq_zero_iff]; exact hx
    obtain ⟨c, hc⟩ :=
      CharacterModule.exists_character_apply_ne_zero_of_ne_zero (A := P ⧸ H) hxne
    set g : P →+ QModZ :=
      (c : (P ⧸ H) →+ AddCircle (1 : ℚ)).comp (QuotientAddGroup.mk' H) with hg
    set f : P →ₜ+ QModZd := ⟨QModZd.ofHom g, continuous_of_discreteTopology⟩ with hf
    have hfvanish : ∀ y ∈ F, f y = 0 := by
      intro y hy
      have hyH : y ∈ H := AddSubgroup.subset_closure hy
      have hmk : (QuotientAddGroup.mk' H) y = 0 := by
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; exact hyH
      change QModZd.ofHom g y = 0
      rw [QModZd.ofHom_apply, hg]
      -- `c : CharacterModule (P ⧸ H)` is a `def` for `P ⧸ H →+ AddCircle 1`, so a bare
      -- `AddMonoidHom.comp_apply` does not find the pattern; naming `g` as the coerced `c` does.
      rw [AddMonoidHom.comp_apply (g := (c : (P ⧸ H) →+ AddCircle (1 : ℚ))), hmk]
      exact map_zero _
    have hf0 : f = 0 := hsep f hfvanish
    apply hc
    -- `f x = QModZd.ofHom g x = (↑c) (mk x) = c ↑x` definitionally, and `f = 0`.
    have hfx : f x = 0 := by rw [hf0]; simp
    exact hfx
  have : AddGroup.FG P := AddGroup.fg_iff.2 ⟨F, htop, hFin⟩
  exact AddCommGroup.finite_of_fg_isAddTorsion P htor

omit [TotallyDisconnectedSpace G] in
/-- **Finiteness criterion, forward direction** (`dual:ii-content`, degree `i = 1`;
`dual-5-3-2`): if the algebraic equiv `e : Ĥ¹(G,Hom(A,C))(p) ≃+ Ĥ¹(G,A)(p)^∨`
underlies a `ContinuousAddEquiv` (a homeomorphism onto the profinite dual), then the
discrete `p`-primary group `Ĥ¹(G,A)(p)` is **finite**.  The discrete source forces
the compact-open `ℚ/ℤ`-dual to be discrete; a discrete compact-open dual of a
`p`-primary (hence torsion) group is finite (its `0`-neighbourhood pins the dual to
finitely many generators, and a finitely generated torsion abelian group is finite).

Proof: the source `S = Ĥ¹(G,Hom(A,C))(p)` is discrete (a subtype of the discrete
`TateDisc`), so the homeomorphism `et` (underlying `e`) transports discreteness onto
the dual `Y = Ĥ¹(G,A)(p) →ₜ+ QModZd` (`Homeomorph.discreteTopology`).  The target
group `P = Ĥ¹(G,A)(p)` is torsion: it is a subgroup of `Ĥ¹(G,A) = tateProfinite A 1`,
which is torsion in positive degree (`isTorsion_tateProfinite_general`).  Then
`finite_of_discreteDual` closes it. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (i = 1 finiteness criterion, forward)
theorem thetaOnePrimary_finite_of_topological (A C : Rep ℤ G) [Module.Finite ℤ A]
    (p : ℕ)
    (e : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p)
        ≃+ (↥(AddCommGroup.primaryComponent (TateDisc A 1) p) →ₜ+ QModZd))
    (h : ∃ et : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) 1) p)
        ≃ₜ+ (↥(AddCommGroup.primaryComponent (TateDisc A 1) p) →ₜ+ QModZd),
      ⇑et = ⇑e) :
    Finite ↥(AddCommGroup.primaryComponent (TateDisc A 1) p) := by
  obtain ⟨et, _⟩ := h
  have hdY : DiscreteTopology
      (↥(AddCommGroup.primaryComponent (TateDisc A 1) p) →ₜ+ QModZd) :=
    et.toHomeomorph.discreteTopology
  have htorAmb : IsAddTorsion (TateDisc A 1) :=
    isTorsion_tateProfinite_general A (le_refl (1 : ℤ))
  have htor : IsAddTorsion
      ↥(AddCommGroup.primaryComponent (TateDisc A 1) p) :=
    IsAddTorsion.addSubgroup htorAmb (AddCommGroup.primaryComponent (TateDisc A 1) p)
  exact finite_of_discreteDual htor hdY

end TateCohomology
