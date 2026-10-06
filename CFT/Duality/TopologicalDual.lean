/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.TopologicalPairing
import CFT.ProfiniteCup.Compat
import CFT.Duality.FiniteLayerC2Compact
import CFT.Duality.FiniteLayerCupCochainZeroHomology
import CFT.Duality.FiniteLayerCupNegOne
import CFT.Duality.FiniteLayerCupNegMap
import CFT.Duality.FiniteLayerCupNegContinuity
import Mathlib.Topology.Algebra.Group.CompactOpen

/-!
# Part 10: the topological (Pontryagin) dual and continuity of `θᵢ`

This module completes the second half of blueprint `dual:topological-pairing`(b)
(blueprint.tex ~8173–8320, skeleton "Part 10"): the **continuity** of the adjoint
pairing map `θᵢ : Ĥⁱ(G,Hom(A,C)) → Ĥ²⁻ⁱ(G,A)^∨` in the three degree regimes.

`dual-1-1` / `dual-1-2` built `θᵢ` (`thetaLeZero`, `thetaGeTwo`, `thetaOne`) as
*abstract* additive maps
`↥(tateProfinite (homRep A C) i) →+ (↥(tateProfinite A (2-i)) →+ QModZ)`, i.e. into
the **algebraic** dual `Ĥ²⁻ⁱ(G,A)^∨ = Hom(Ĥ²⁻ⁱ(G,A), ℚ/ℤ)`.  Here we equip the
targets with the genuine **topological** dual and state that `θᵢ` is continuous.

## The topological dual `X^∨ = Hom_cts(X, ℚ/ℤ)`

Faithful to the blueprint's `X^∨ = Hom_cts(X, ℚ/ℤ)` (continuous homomorphisms into
`ℚ/ℤ` with the compact-open topology), we take:

* `QModZd` — the project's `ℚ/ℤ` (`CFT.ClassFormations.QModZ`) endowed with the
  **discrete** topology.  This is a type synonym so the discrete-topology instance
  does not leak onto the bare `QModZ` (which the rest of the development keeps
  topology-free).  We deliberately do **not** use Mathlib `PontryaginDual` /
  `AddCircle`, whose coefficient object is `Circle = ℝ/ℤ`, not `ℚ/ℤ`.
* `X^∨ := X →ₜ+ QModZd`, Mathlib's `ContinuousAddMonoidHom` with its compact-open
  topology (`Mathlib.Topology.Algebra.Group.CompactOpen`) — this *is*
  `Hom_cts(X, ℚ/ℤ)`.

The Tate groups themselves carry topology only through the `dual-1` `ProfiniteGrp`
incarnations; there are no `TopologicalSpace` instances on `tateProfinite _ i`.
So each regime's `θᵢ` is expressed **through the incarnations**:

* `i ≤ 0`: the Hom-source `Ĥⁱ(G,Hom(A,C))` is **profinite** (compact) via
  `homRepProfiniteGrp` (`dual:topological-pairing`(a),
  `tateProfinite_homRep_profinite`); the `A`-target `Ĥ²⁻ⁱ(G,A)` has `2-i ≥ 2`,
  hence is **discrete** (`profinite-cohom:topology`), so its dual is profinite
  (compact).  Regime: **compact → compact**.
* `i ≥ 2`: the Hom-source has `i ≥ 1`, hence is **discrete**; the `A`-target has
  `2-i ≤ 0`, hence is **profinite** via `tateProfiniteProfiniteGrp`
  (`profinite-cohom:topology`(i)), so its dual is **discrete**.  Regime:
  **discrete → discrete**.
* `i = 1`: both `Ĥ¹(G,Hom(A,C))` and `Ĥ¹(G,A)` are **discrete**; the `A`-side
  dual is profinite.  Regime: **discrete → profinite**.

The `A`-side discrete incarnation is packaged as `TateDisc M j`
(`= ↥(tateProfinite M j)` with the discrete topology, `j ≥ 1`); the profinite
incarnations are `Additive ↥(…ProfiniteGrp)`.

## r6 precision (`dual:topological-pairing`)

The finite-layer group `Ĥⁱ(G/U, Hom(A,C)^U)` need **not be finite**: it is the Tate
cohomology of the *finite* group `G/U` acting on the *compact* module
`Hom(A,C)^U = Hom_ℤ(A, C^U)`, hence compact of bounded exponent (annihilated by
`#(G/U)`) and profinite, but `C^U` is compact and in general **not** finitely
generated, so the finiteness of `profinite-cohom:topology`(i) does **not** apply to
the `Hom`-layers.  This is why the `i ≤ 0` compact source is the profinite group
`homRepProfiniteGrp` assembled from the *compact bounded-exponent* layers, rather
than `tateProfiniteProfiniteGrp` (whose `Module.Finite ℤ` hypothesis fails for
`Hom(A,C)`).  By contrast the `A`-side layer `Ĥ²⁻ⁱ(G/U, A^U)` *is* finite, because
`A` is finitely generated.

## Projection-compatibility of the incarnation equivs (`dual-1-3-2`)

Continuity of the assembled `θᵢ` map (`i ≤ 0`) and of each value character `θᵢ x`
(`i ≥ 2`) is **false** for an *arbitrary* additive identification `eSrc` / `eTgt`
of the profinite incarnation with the abstract Tate group: the profinite groups
involved need not be topologically finitely generated, so a bare `≃+` may compose
the canonical continuous incarnation with a discontinuous abstract automorphism,
giving a non-open finite-index kernel.  So the continuity statements
(`thetaLeZero_continuous`, `thetaGeTwo_value_continuous`, and hence `thetaGeTwoCts`
/ `thetaGeTwo_continuous`) carry an explicit **projection-compatibility
hypothesis** constraining the incarnation equiv to the canonical one — it must
intertwine the `ModuleCat` layer projection `tateProfiniteπ` with the `ProfiniteGrp`
limit projection of the deflation diagram, mirroring
`CFT.ProfiniteCohomology.tateProfiniteTransportGrp.π_apply` /
`tateProfiniteπ_eq_limitπ_Grp` (module side, satisfied by `aSideAddEquiv`) and the
`homRepProfiniteGrpDiagram` cone-leg law (Hom side).  This is the correction of
`dual-1-3-2`; it restores the intended topological hypothesis without weakening any
conclusion.

## Deferred proofs

The task `dual-3` that originally owned these proofs is already `complete`; the two
genuinely non-trivial continuity obligations introduced here
(`thetaLeZeroCts` continuous, and `θᵢ x` continuous on the profinite `A`-side for
`i ≥ 2`) are deferred to the fresh open child `dual-1-3-1`.  The `i = 1` regime is
**fully proved** here: continuity is automatic on both legs (discrete source, and
each `θ₁ x` has discrete domain).

## Reuse

* `ℚ/ℤ` : `CFT.ClassFormations.QModZ`.
* Topological dual : Mathlib `ContinuousAddMonoidHom` (`→ₜ+`) + compact-open
  topology; **not** `PontryaginDual`.
* Profinite incarnations : `homRepProfiniteGrp` (`dual-1`),
  `tateProfiniteProfiniteGrp` (`profinite-cohom:topology`).
* Adjoint pairing maps : `thetaLeZero`, `thetaGeTwo`, `thetaOne`
  (`dual-1-1`/`dual-1-2`).
-/

open CFT.ClassFormations CFT.ProfiniteCohomology
open CategoryTheory CategoryTheory.Limits

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ### The discrete coefficient object `ℚ/ℤ` and the discrete Tate incarnations -/

/-- `ℚ/ℤ = CFT.ClassFormations.QModZ` with the **discrete** topology, the
coefficient object of the topological (Pontryagin) dual `Hom_cts(-, ℚ/ℤ)`.  A type
synonym so the discrete-topology instance does not leak onto the bare `QModZ`
(which the rest of the development keeps topology-free).  We deliberately avoid
Mathlib's `PontryaginDual`/`Circle`, whose coefficient object is `ℝ/ℤ`, not `ℚ/ℤ`. -/
-- blueprint.tex dual:topological-pairing (b) (coefficient object ℚ/ℤ of `X^∨`)
@[implicit_reducible]
def QModZd : Type := QModZ

namespace QModZd

instance : AddCommGroup QModZd := (inferInstance : AddCommGroup QModZ)
instance : TopologicalSpace QModZd := ⊥
instance : DiscreteTopology QModZd := ⟨rfl⟩

/-- The identity identification `QModZd ≃+ QModZ` (both are `ℚ/ℤ`; only the
topology differs). -/
@[implicit_reducible]
def equiv : QModZd ≃+ QModZ := AddEquiv.refl QModZ

/-- Reinterpret a `ℚ/ℤ`-valued hom as landing in the discrete `QModZd`. -/
@[implicit_reducible]
def ofHom {X : Type*} [AddZeroClass X] (f : X →+ QModZ) : X →+ QModZd := f

@[simp] theorem ofHom_apply {X : Type*} [AddZeroClass X] (f : X →+ QModZ) (x : X) :
    ofHom f x = f x := rfl

/-- `ofHom` respects `0` (both sides are the same map; only the target topology
differs, and the `AddCommGroup QModZd` structure is defeq to that of `QModZ`). -/
@[simp] theorem ofHom_zero {X : Type*} [AddZeroClass X] :
    ofHom (0 : X →+ QModZ) = (0 : X →+ QModZd) := rfl

/-- `ofHom` respects `+` (both sides are the same map; only the target topology
differs, and the `AddCommGroup QModZd` structure is defeq to that of `QModZ`). -/
@[simp] theorem ofHom_add {X : Type*} [AddZeroClass X] (f g : X →+ QModZ) :
    ofHom (f + g) = ofHom f + ofHom g := rfl

end QModZd

/-- The **discrete incarnation** of a positive-degree Tate group `Ĥʲ(G, M)`
(`profinite-cohom:topology`, `j ≥ 1`): `↥(tateProfinite M j)` equipped with the
discrete topology.  A type synonym so the discrete-topology instance does not leak
onto the bare `↥(tateProfinite M j)` (which for `j ≤ 0` carries instead the
profinite topology of its `ProfiniteGrp` incarnation). -/
-- blueprint.tex profinite-cohom:topology (i) (discrete topology on `Ĥʲ(G,M)`, j ≥ 1)
noncomputable def TateDisc (M : Rep ℤ G) (j : ℤ) : Type := ↥(tateProfinite M j)

namespace TateDisc

noncomputable instance (M : Rep ℤ G) (j : ℤ) : AddCommGroup (TateDisc M j) :=
  (inferInstance : AddCommGroup ↥(tateProfinite M j))
instance (M : Rep ℤ G) (j : ℤ) : TopologicalSpace (TateDisc M j) := ⊥
instance (M : Rep ℤ G) (j : ℤ) : DiscreteTopology (TateDisc M j) := ⟨rfl⟩

/-- The identity identification `TateDisc M j ≃+ ↥(tateProfinite M j)` (same group;
only the topology is fixed to discrete). -/
noncomputable def equiv (M : Rep ℤ G) (j : ℤ) : TateDisc M j ≃+ ↥(tateProfinite M j) :=
  AddEquiv.refl (TateDisc M j)

omit [TotallyDisconnectedSpace G] in
@[simp] theorem equiv_apply (M : Rep ℤ G) (j : ℤ) (x : TateDisc M j) :
    equiv M j x = x := rfl

end TateDisc

/-! ### Joint surjectivity of the inflation coprojection (positive degree)

Every whole-group class in a positive-degree Tate group `Ĥⁿ(G, M)` (`n ≥ 1`) is
inflated from some finite layer via `tateProfiniteι`; this is the filtered-colimit
joint surjectivity of `finiteLayerSystem`, and is what lets the finite-layer
reflections `dualityPairing_reflection` / `dualityPairing₂_reflection` be applied
to an arbitrary class.  (Same statement as
`CFT.ClassFormations.aColimitLayerιHom_jointly_surjective`, reproduced here
because that module is not in this file's import closure and `tateProfiniteι` and
`aColimitLayerιHom` are definitionally the same coprojection.) -/
private theorem eqToHom_hom_eqToHom_hom_gen {M N : ModuleCat.{0} ℤ} (h : M = N) (a : M) :
    (eqToHom h.symm).hom ((eqToHom h).hom a) = a := by
  rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]

/-- **Continuity from a product with a discrete second factor.**  If `β` is
discrete, then `f : α × β → γ` is continuous as soon as every slice
`a ↦ f (a, b)` is continuous: around any `(a, b)` the clopen `univ ×ˢ {b}` is a
neighbourhood on which `f` agrees with `slice_b ∘ fst`.  This is the topological
reduction turning continuity into the compact-open dual of a **discrete** group
(`Xᵛ = Hom_cts(X, ℚ/ℤ)` with `X` discrete: compact-open = pointwise) into
layerwise (per-`y`) slice continuity. -/
private theorem continuous_of_discrete_right {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [DiscreteTopology β] [TopologicalSpace γ] {f : α × β → γ}
    (h : ∀ b, Continuous fun a => f (a, b)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, b⟩
  have hb : ({b} : Set β) ∈ nhds b := (isOpen_discrete ({b} : Set β)).mem_nhds rfl
  have hmem : Set.univ ×ˢ ({b} : Set β) ∈ nhds (a, b) := prod_mem_nhds Filter.univ_mem hb
  have hcon : ContinuousOn f (Set.univ ×ˢ ({b} : Set β)) := by
    apply ContinuousOn.congr (((h b).comp continuous_fst).continuousOn)
    rintro ⟨a', b'⟩ ⟨-, hb'⟩
    simp only [Set.mem_singleton_iff] at hb'
    subst hb'
    rfl
  exact hcon.continuousAt hmem

omit [TotallyDisconnectedSpace G] in
-- blueprint.tex profinite-cohom:colim (inflation-colimit coprojections jointly epic)
theorem tateProfiniteι_jointly_surjective (M : Rep ℤ G) (n : ℤ) (hn : ¬ n ≤ 0)
    (a : ↥(tateProfinite M n)) :
    ∃ (U : OpenNormalSubgroup G)
      (y : ↥((finiteLayerSystem M n.toNat).obj (Opposite.op U))),
      ModuleCat.Hom.hom (CFT.ProfiniteCup.tateProfiniteι M n hn U) y = a := by
  obtain ⟨jj, y, hy⟩ := Concrete.colimit_exists_rep (finiteLayerSystem M n.toNat)
    ((eqToHom (tateProfinite_of_pos M n hn)).hom a)
  obtain ⟨U, rfl⟩ : ∃ U, Opposite.op U = jj := ⟨jj.unop, rfl⟩
  refine ⟨U, y, ?_⟩
  have hy2 : (colimit.ι (finiteLayerSystem M n.toNat) (Opposite.op U)).hom y
      = (eqToHom (tateProfinite_of_pos M n hn)).hom a := hy
  calc ModuleCat.Hom.hom (CFT.ProfiniteCup.tateProfiniteι M n hn U) y
      = (eqToHom (tateProfinite_of_pos M n hn).symm).hom
          ((colimit.ι (finiteLayerSystem M n.toNat) (Opposite.op U)).hom y) := rfl
    _ = (eqToHom (tateProfinite_of_pos M n hn).symm).hom
          ((eqToHom (tateProfinite_of_pos M n hn)).hom a) :=
        congrArg (ModuleCat.Hom.hom (eqToHom (tateProfinite_of_pos M n hn).symm)) hy2
    _ = a := eqToHom_hom_eqToHom_hom_gen (tateProfinite_of_pos M n hn) a

/-! ### Regime `i ≤ 0`: compact → compact

Source `Ĥⁱ(G,Hom(A,C))` profinite (`homRepProfiniteGrp`, `dual-1`), target dual of
the discrete `Ĥ²⁻ⁱ(G,A)` (`2-i ≥ 2`), which is profinite.  The value maps `θᵢ x`
are continuous automatically (discrete domain `TateDisc A (2-i)`); the non-trivial
content is continuity of the assembled map on the *compact* source. -/

/-- **The topological adjoint pairing map** `θᵢ` for `i ≤ 0`
(`dual:topological-pairing`(b)), as an honest map into the topological dual
`Hom_cts(Ĥ²⁻ⁱ(G,A), ℚ/ℤ)`.  On the source's profinite incarnation
`Additive ↥(homRepProfiniteGrp …)` (transported to `Ĥⁱ(G,Hom(A,C))` by the
`dual-1` incarnation equivalence `eSrc`), it sends `x` to the continuous character
`θᵢ(eSrc x)` on the discrete `A`-side incarnation `TateDisc A (2-i)`.  Continuity of
each character is automatic (`TateDisc` is discrete). -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ into Hom_cts, i ≤ 0)
@[implicit_reducible]
noncomputable def thetaLeZeroCts (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0)
    (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i)) :
    Additive ↥(homRepProfiniteGrp A C hlc i hi) → (TateDisc A (2 - i) →ₜ+ QModZd) :=
  fun x =>
    ⟨QModZd.ofHom
        ((thetaLeZero A C fmC hCd i hi (eSrc x)).comp (TateDisc.equiv A (2 - i)).toAddMonoidHom),
      continuous_of_discreteTopology⟩

@[simp] theorem thetaLeZeroCts_apply_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0)
    (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (x : Additive ↥(homRepProfiniteGrp A C hlc i hi)) (y : TateDisc A (2 - i)) :
    thetaLeZeroCts A C fmC hCd i hi hlc eSrc x y
      = QModZd.ofHom (thetaLeZero A C fmC hCd i hi (eSrc x)) (TateDisc.equiv A (2 - i) y) := rfl

open MonoidalCategory in
/-- **Whole-group `inv_G ∘ cup` form of the duality pairing** (`dual:topological-pairing`(b),
`i ≤ 0`).  The whole-group pairing `⟨x,y⟩ᵢ = dualityPairing … x y` equals
`inv_G ( x ∪_eval y )` for **any** profinite evaluation cup `cup` satisfying the
finite-layer characterization `IsProfiniteEvalCupPairing (homRep A C) A C
(evalPairing A C) i (2-i)`, cast from the output degree `i + (2-i)` to `2`.

`dualityPairing` is defined against the *chosen* cup `Classical.choose
(exists_profiniteCupPairing …)`; this lemma reconciles it with the global cup the
compat node (`prop:profinite-cup-compat`) quantifies over, using the uniqueness of
the finite-layer descent `profiniteCup_compat_inflation` (`p = i ≤ 0`, `q = 2-i ≥ 1`
regime, first conjunct of `IsProfiniteEvalCupPairing`).  This is what lets the
ladder-square children rewrite `θ`-of-a-map into a global cup in `H²(G,C)`. -/
-- blueprint.tex dual:topological-pairing (b) (⟨x,y⟩ᵢ = inv_G(x ∪ y) for the global cup, i ≤ 0)
theorem dualityPairing_eq_invG_cup (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0)
    (cup : tateProfinite (homRep A C) i ⊗ tateProfinite A (2 - i) ⟶
        tateProfinite C (i + (2 - i)))
    (hcup : CFT.ProfiniteCup.IsProfiniteEvalCupPairing (homRep A C) A C
        (evalPairing A C) i (2 - i) cup)
    (hdeg : tateProfinite C (i + (2 - i)) = tateProfinite C 2)
    (x : ↥(tateProfinite (homRep A C) i)) (y : ↥(tateProfinite A (2 - i))) :
    dualityPairing A C fmC hCd i hi x y
      = invG C fmC hCd (ModuleCat.Hom.hom (cup ≫ eqToHom hdeg) (x ⊗ₜ[ℤ] y)) := by
  classical
  have hm : (1 : ℤ) ≤ 2 - i := by omega
  have hq : (1 : ℤ) ≤ i + (2 - i) := by omega
  -- The finite-layer characterization of the chosen cup (its `choose_spec`), read as
  -- `IsProfiniteCupPairing` (definitionally the same ∀-U statement).
  have hchar : CFT.ProfiniteCup.IsProfiniteCupPairing (homRep A C) A C (evalPairing A C)
      i (2 - i) hi hm hq (Classical.choose (CFT.ProfiniteCup.exists_profiniteCupPairing
        (homRep A C) A C (evalPairing A C) i (2 - i) hi hm hq)) :=
    Classical.choose_spec (CFT.ProfiniteCup.exists_profiniteCupPairing
      (homRep A C) A C (evalPairing A C) i (2 - i) hi hm hq)
  -- Uniqueness of the finite-layer descent: the chosen cup equals `cup`.
  have huniq : Classical.choose (CFT.ProfiniteCup.exists_profiniteCupPairing
      (homRep A C) A C (evalPairing A C) i (2 - i) hi hm hq) = cup :=
    CFT.ProfiniteCup.profiniteCup_compat_inflation (homRep A C) A C (evalPairing A C)
      i (2 - i) hi hm hq _ cup hchar (hcup.1 hi hm hq)
  -- Unfold `dualityPairing` to the `invG ∘ (chosen cup cast)` form, then rewrite the cup.
  rw [dualityPairing_apply, huniq]

open MonoidalCategory in
/-- **Whole-group `inv_G ∘ cup` bridge for the vertical pairing map** `θ = thetaLeZeroCts`
(`dual:topological-pairing`(b) feeding `dual:abstract`(i) Step 2, `i ≤ 0`).

The vertical pairing map `θ = thetaLeZeroCts A C fmC hCd i hi hlc eSrc` (the adjoint
of the whole-group duality pairing) is the whole-group `inv_G ∘ (- ∪_eval -)` pairing:
for every `x` on the profinite source incarnation (transported to `Ĥⁱ(G,Hom(A,C))` by
`eSrc`) and every discrete `A`-side class `y : TateDisc A (2-i)`,
`θ x y = inv_G ( cup.hom (eSrc x ⊗ TateDisc.equiv y) )` for **any** global profinite
evaluation cup `cup` satisfying `IsProfiniteEvalCupPairing`, cast into `H²(G,C)`.

This pins `thetaLeZeroCts`'s finite-layer definition down as the *global* cup+invariant
form in which `profiniteCup_compat_evalDelta_divisible_neg` and the cup-functoriality
clauses are stated, so both naturality-square children reduce their ladder squares to
cup identities in `H²(G,C)`.  It is `thetaLeZeroCts_apply_apply` composed with
`dualityPairing_eq_invG_cup` (`thetaLeZero = dualityPairing`, `QModZd.equiv = id`). -/
-- blueprint.tex dual:topological-pairing (b) (θ x y = inv_G(eSrc x ∪ y) for the global cup, i ≤ 0)
theorem thetaLeZeroCts_eq_invG_cup (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0)
    (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (cup : tateProfinite (homRep A C) i ⊗ tateProfinite A (2 - i) ⟶
        tateProfinite C (i + (2 - i)))
    (hcup : CFT.ProfiniteCup.IsProfiniteEvalCupPairing (homRep A C) A C
        (evalPairing A C) i (2 - i) cup)
    (hdeg : tateProfinite C (i + (2 - i)) = tateProfinite C 2)
    (x : Additive ↥(homRepProfiniteGrp A C hlc i hi)) (y : TateDisc A (2 - i)) :
    QModZd.equiv (thetaLeZeroCts A C fmC hCd i hi hlc eSrc x y)
      = invG C fmC hCd (ModuleCat.Hom.hom (cup ≫ eqToHom hdeg)
          (eSrc x ⊗ₜ[ℤ] TateDisc.equiv A (2 - i) y)) := by
  rw [thetaLeZeroCts_apply_apply]
  exact dualityPairing_eq_invG_cup A C fmC hCd i hi cup hcup hdeg
    (eSrc x) (TateDisc.equiv A (2 - i) y)

open MonoidalCategory in
/-- **Cup functoriality of the profinite evaluation pairing along a coefficient map**
(`prop:profinite-cup-compat`(ii) for the evaluation cup, feeding `dual:abstract`(i)
Step 2's ι/j functoriality rungs).

For a `G`-module map `h : X ⟶ Y` and fixed target `C`, the induced contravariant
precomposition map `Hom(h,C) = (pre h).app C : Hom(Y,C) → Hom(X,C)` on the Hom-side
and the induced covariant map `h_* : Ĥᵐ(G,X) → Ĥᵐ(G,Y)` on the module side
intertwine the two profinite evaluation cups, i.e. the adjunction
`⟨(Hom h)_* ξ, x⟩ = ⟨ξ, h_* x⟩` holds:

    ((Hom h)_* ⊗ 𝟙) ≫ cupX = (𝟙 ⊗ h_*) ≫ cupY    :   Hom(Y,C) ⊗ X → C.

This is the categorical form of the non-connecting (functoriality) squares of the
dual-4-4 five-lemma ladder.  It is two applications of the profinite-cup naturality
`profiniteCup_compat_naturality` through the **middle** evaluation pairing
`mixed = (𝟙 ⊗ h) ≫ evalPairing Y C : Hom(Y,C) ⊗ X → C`; the two functorial squares
are (a) the definition of `mixed` and (b) the evaluation-pairing naturality in `A`,
`Cup.evalPairing_pre`.  Mirrors the finite-group analogue
`CFT.ClassFormations.nakayamaPairing_coeffModuleIso_eq`. -/
-- blueprint.tex prop:profinite-cup-compat (ii) / dual:abstract (i) Step 2 (eval-cup functoriality)
theorem profiniteEvalCup_functoriality {X Y : Rep ℤ G} (C : Rep ℤ G) (h : X ⟶ Y)
    (i m : ℤ) (hi : i ≤ 0) (hm : 1 ≤ m) (hq : 1 ≤ i + m)
    (cupX : tateProfinite (homRep X C) i ⊗ tateProfinite X m ⟶ tateProfinite C (i + m))
    (cupY : tateProfinite (homRep Y C) i ⊗ tateProfinite Y m ⟶ tateProfinite C (i + m))
    (hcupX : CFT.ProfiniteCup.IsProfiniteCupPairing (homRep X C) X C
        (evalPairing X C) i m hi hm hq cupX)
    (hcupY : CFT.ProfiniteCup.IsProfiniteCupPairing (homRep Y C) Y C
        (evalPairing Y C) i m hi hm hq cupY) :
    MonoidalCategory.tensorHom
          (tateProfiniteMap (homRep Y C) (homRep X C) ((MonoidalClosed.pre h).app C) i)
          (𝟙 (tateProfinite X m)) ≫ cupX
      = MonoidalCategory.tensorHom (𝟙 (tateProfinite (homRep Y C) i))
          (tateProfiniteMap X Y h m) ≫ cupY := by
  classical
  set fA := (MonoidalClosed.pre h).app C with hfA
  -- The middle pairing `Hom(Y,C) ⊗ X → C`, defined as the first functorial leg.
  set mixed : (homRep Y C) ⊗ X ⟶ C :=
    MonoidalCategory.tensorHom (𝟙 (homRep Y C)) h ≫ evalPairing Y C with hmixed
  obtain ⟨cupMid, hcupMid⟩ := CFT.ProfiniteCup.exists_profiniteCupPairing
    (A := homRep Y C) (B := X) C mixed i m hi hm hq
  -- App 1: relate `cupMid` to `cupY` via `fA = 𝟙`, `fB = h` (definition of `mixed`).
  have hApp1 := CFT.ProfiniteCup.profiniteCup_compat_naturality
    (A := homRep Y C) (B := X) C (homRep Y C) Y C mixed (evalPairing Y C)
    (𝟙 (homRep Y C)) h (𝟙 C) (by rw [Category.comp_id])
    i m hi hm hq cupMid cupY hcupMid hcupY
  -- App 2: relate `cupMid` to `cupX` via `fA = (Hom h)`, `fB = 𝟙` (`evalPairing_pre`).
  have hApp2 := CFT.ProfiniteCup.profiniteCup_compat_naturality
    (A := homRep Y C) (B := X) C (homRep X C) X C mixed (evalPairing X C)
    fA (𝟙 X) (𝟙 C)
    (by rw [Category.comp_id, hmixed, hfA]; exact (CFT.Cup.evalPairing_pre C h).symm)
    i m hi hm hq cupMid cupX hcupMid hcupX
  simp only [tateProfiniteMap_id, Category.comp_id] at hApp1 hApp2
  rw [hApp2]; exact hApp1.symm

/-- **The finite-layer cup character** `z ↦ z ∪ yV` at the layer `V` (`i ≤ 0`,
`dual:topological-pairing`(b)), the first leg of the finite-layer duality character
`finiteLayerDualityPairing A C fmC i hi V · yV`.  For a fixed finite-layer `A`-class
`yV`, it sends a Hom-layer class `z ∈ Ĥⁱ(G/V, Hom(A,C)^V)` to the degree-2 class
`z ∪ yV ∈ H²(G/V, C^V)`, via the finite-layer cup `profiniteLayerCup` for the
evaluation pairing (cast to degree `2`).  It is the residual analytic leg: the
second leg (the invariant map `inv_{G/V}`) lands in the **finite** class group
`H²(G/V, C^V)`, whose continuity is automatic. -/
-- blueprint.tex dual:topological-pairing (b) (finite-layer cup with fixed y, i ≤ 0)
@[implicit_reducible]
noncomputable def finiteLayerCupChar (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hlc : IsLevelCompact (homRep A C)) (i : ℤ) (hi : i ≤ 0) (V : OpenNormalSubgroup G)
    (yV : ↥(groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) (2 - i).toNat)) :
    ↥(homRepProfiniteGrpLayer A C hlc V i hi) →
      ↥(groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2) := by
  haveI : ((V.toOpenSubgroup : OpenSubgroup G) : Subgroup G).Normal := V.isNormal'
  have hm : (1 : ℤ) ≤ 2 - i := by omega
  have hq : (1 : ℤ) ≤ i + (2 - i) := by omega
  have hdeg : (i + (2 - i)).toNat = (2 : ℕ) := by omega
  have hobj : groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) (i + (2 - i)).toNat
      = groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2 := by rw [hdeg]
  exact fun z =>
    ModuleCat.Hom.hom
      (CFT.ProfiniteCup.profiniteLayerCup (homRep A C) A C (evalPairing A C) i (2 - i) hm hq V ≫
        eqToHom hobj)
      (Multiplicative.toAdd z ⊗ₜ[ℤ] yV)

omit [TotallyDisconnectedSpace G] in
/-- **Factorization of the finite-layer duality character** through the finite-layer
cup and the invariant map (`dual:topological-pairing`(b), `i ≤ 0`): for every
Hom-layer class `z`, `⟨z, yV⟩ = inv_{G/V}(z ∪ yV)`, unfolding
`finiteLayerDualityPairing` as the invariant map `invLayer C fmC V` applied to the
cup character `finiteLayerCupChar · yV`.  Holds by definition. -/
-- blueprint.tex dual:topological-pairing (b) (⟨z,yV⟩ = inv_{G/V}(z ∪ yV), i ≤ 0)
theorem finiteLayerDualityPairing_eq_inv_cupChar (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hlc : IsLevelCompact (homRep A C)) (i : ℤ) (hi : i ≤ 0)
    (V : OpenNormalSubgroup G)
    (yV : ↥(groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) (2 - i).toNat))
    (z : ↥(homRepProfiniteGrpLayer A C hlc V i hi)) :
    finiteLayerDualityPairing A C fmC i hi V (Multiplicative.toAdd z) yV
      = ((invLayer C fmC V.toOpenSubgroup
            (finiteLayerCupChar A C hlc i hi V yV z) : cyclicTarget _) : QModZ) :=
  rfl

omit [TotallyDisconnectedSpace G] in
-- Long proof (≈55 tactic lines), PORT_STANDARD rule 7.
-- * Necessary? Yes: four explicit steps (continuity on cycles, descent through the quotient
--   `Zⁱ/Bⁱ`, transport along the inducing `finiteLayerHomologyEquiv`, `toAdd` relabel), each
--   against a named non-instance topology (`let tCyc …`), so every ascription is spelled out.
-- * General lemma / construction? This theorem *is* the extracted generic descent, reused by the
--   three degree branches; no smaller reusable piece.
-- * Strategy? Direct and non-circular.
/-- **Generic topological descent for the finite-layer cup character continuity**
(`dual:topological-pairing`(b), `i ≤ 0`).  Given a *cochain-level* realization
`branchMap : Zⁱ(Hom(A,C)^V) → Z²(C^V)` of the cup with fixed `yV` that is
(1) continuous for the compact models `cyclesTopology`/`cocyclesTwoTopology`, and
(2) *homology-agrees* with `finiteLayerCupChar` on source Tate classes, i.e. its
composite with the class map `H2π` equals `finiteLayerCupChar` applied to the source
class `e⁻¹(mkQ z)`, the finite-layer cup character `finiteLayerCupChar` is continuous
into the finite discrete `H²(G/V, C^V)`.

This packages the entire topological descent (independent of the degree `i`): factor
`finiteLayerCupChar = Fadd ∘ toAdd`; transport `Fadd` across the inducing equiv
`finiteLayerHomologyEquiv` (domain topology is `induced` along it,
`continuous_induced_dom`); descend through the quotient universal property of
`Zⁱ/Bⁱ = finiteLayerQuot` (`Submodule.isQuotientMap_mkQ` + `IsQuotientMap.continuous_iff`)
to the cocycles `Zⁱ`; and there `Fadd ∘ e⁻¹ ∘ mkQ = H2π ∘ branchMap` by `hagree`,
continuous as the composite of the continuous cochain map `branchMap` (`hcont`) with
the continuous degree-2 class map (`cocyclesTwoClassMap_continuous`,
`dual-1-3-1-1-1-1`) into the discrete finite `H²`.  Mirrors the transport pattern of
`tateProfiniteTransition_continuous`.  Each regime `i ∈ {0, -1, ≤-2}` supplies
`branchMap`/`hcont`/`hagree` from its cochain module. -/
-- blueprint.tex dual:topological-pairing (b) (generic descent of the finite-layer cup character)
theorem finiteLayerCupChar_continuous_of_branch (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hC : IsLevelCompact C)
    (hlc : IsLevelCompact (homRep A C)) (i : ℤ) (hi : i ≤ 0) (V : OpenNormalSubgroup G)
    (yV : ↥(groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) (2 - i).toNat))
    (branchMap : ↥(finiteLayerCycles A C V i) →
      ↥(groupCohomology.cocycles₂ (Rep.quotientToInvariants C (V : Subgroup G))))
    (hcont : @Continuous _ _ (cyclesTopology A C hlc V i) (cocyclesTwoTopology C hC V) branchMap)
    (hagree : ∀ z : ↥(finiteLayerCycles A C V i),
        (groupCohomology.H2π (Rep.quotientToInvariants C (V : Subgroup G))).hom (branchMap z)
          = finiteLayerCupChar A C hlc i hi V yV
              (Multiplicative.ofAdd
                ((finiteLayerHomologyEquiv A C V i).symm
                  ((@Submodule.mkQ ℤ _ _ _ (finiteLayerCycles A C V i).module
                    (finiteLayerBoundaries A C V i)) z)))) :
    @Continuous _ _ _ (⊥ : TopologicalSpace ↥(groupCohomology (Rep.quotientToInvariants C
        (V : Subgroup G)) 2))
      (finiteLayerCupChar A C hlc i hi V yV) := by
  classical
  let := (finiteLayerCycles A C V i).module
  let tCyc : TopologicalSpace ↥(finiteLayerCycles A C V i) := cyclesTopology A C hlc V i
  let tQ : TopologicalSpace (finiteLayerQuot A C V i) := quotTopology A C hlc V i
  let tD : TopologicalSpace
      ((tateCohomologyFunctor i).obj (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))) :=
    finiteLayerHomologyTopology A C hlc V i
  let tZ2 : TopologicalSpace ↥(groupCohomology.cocycles₂ (Rep.quotientToInvariants C
      (V : Subgroup G))) :=
    cocyclesTwoTopology C hC V
  let tH2 : TopologicalSpace ↥(groupCohomology (Rep.quotientToInvariants C
      (V : Subgroup G)) 2) := ⊥
  -- The map `Fadd a = finiteLayerCupChar (ofAdd a)` on the abstract Tate layer.
  -- Step 1: `Fadd ∘ e⁻¹ ∘ mkQ = H2π ∘ branchMap`, continuous into discrete `H²`.
  have hGmk : @Continuous _ _ tCyc
      (⊥ : TopologicalSpace ↥(groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2))
      (fun z : ↥(finiteLayerCycles A C V i) =>
        finiteLayerCupChar A C hlc i hi V yV
          (Multiplicative.ofAdd
            ((finiteLayerHomologyEquiv A C V i).symm
              ((finiteLayerBoundaries A C V i).mkQ z)))) := by
    have hfun : (fun z : ↥(finiteLayerCycles A C V i) =>
          finiteLayerCupChar A C hlc i hi V yV
            (Multiplicative.ofAdd
              ((finiteLayerHomologyEquiv A C V i).symm ((finiteLayerBoundaries A C V i).mkQ z))))
        = (fun z => (groupCohomology.H2π (Rep.quotientToInvariants C (V : Subgroup G))).hom
            (branchMap z)) := by
      funext z; exact (hagree z).symm
    rw [hfun]
    exact (cocyclesTwoClassMap_continuous C hC fmC V).comp hcont
  -- Step 2: descend through the quotient `Zⁱ/Bⁱ` universal property.
  have hG : @Continuous _ _ tQ
      (⊥ : TopologicalSpace ↥(groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2))
      (fun q : finiteLayerQuot A C V i =>
        finiteLayerCupChar A C hlc i hi V yV
          (Multiplicative.ofAdd ((finiteLayerHomologyEquiv A C V i).symm q))) := by
    exact (Submodule.isQuotientMap_mkQ (finiteLayerBoundaries A C V i)).continuous_iff.mpr hGmk
  -- Step 3: transport across the inducing equiv `finiteLayerHomologyEquiv`.
  have hFadd : @Continuous _ _ tD
      (⊥ : TopologicalSpace ↥(groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2))
      (fun a : (tateCohomologyFunctor i).obj (Rep.quotientToInvariants (homRep A C)
          (V : Subgroup G)) =>
        finiteLayerCupChar A C hlc i hi V yV (Multiplicative.ofAdd a)) := by
    have he : @Continuous _ _ tD tQ ⇑(finiteLayerHomologyEquiv A C V i) := continuous_induced_dom
    have hcomp := hG.comp he
    refine hcomp.congr (fun a => ?_)
    simp only [Function.comp_apply, AddEquiv.symm_apply_apply]
  -- Step 4: `finiteLayerCupChar = Fadd ∘ toAdd`, `toAdd` continuous (topology defeq).
  have hcupeq : finiteLayerCupChar A C hlc i hi V yV
      = (fun a : (tateCohomologyFunctor i).obj (Rep.quotientToInvariants (homRep A C)
          (V : Subgroup G)) =>
          finiteLayerCupChar A C hlc i hi V yV (Multiplicative.ofAdd a))
        ∘ Multiplicative.toAdd := by
    funext z; rfl
  rw [hcupeq]
  exact hFadd.comp continuous_toAdd

omit [TotallyDisconnectedSpace G] in
/-- **Homology agreement of the `i = 0` finite-layer cup character** (branch input of
`finiteLayerCupChar_continuous`, `dual:topological-pairing`(b)).  The `H2π`-class of the
`i = 0` cup cochain `finiteLayerCupCochainMapZero A C V yVrep z` equals the finite-layer
cup character `finiteLayerCupChar` applied to the source Tate class of the cocycle `z`
(its `finiteLayerHomologyEquiv`-image of `mkQ z`) and the class `H2π yVrep`.  This is the
`hagree` hypothesis for the `i = 0` branch of the descent helper
`finiteLayerCupChar_continuous_of_branch`.  It combines the `i = 0` homology-agreement
lemma `finiteLayerCupCochainMapZero_H2π` with the source-class identification
`zeroSrcClass_eq_tateH0Class` (child `dual-1-3-1-1-1-3`) and collapses the trivial
degree cast `eqToHom` of `finiteLayerCupChar`. -/
-- blueprint.tex dual:topological-pairing (b) (i = 0 cup character homology agreement)
theorem finiteLayerCupChar_agree_zero (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hlc : IsLevelCompact (homRep A C)) (V : OpenNormalSubgroup G)
    (yVrep : groupCohomology.cocycles₂ (Rep.quotientToInvariants A (V : Subgroup G)))
    (z : ↥(finiteLayerCycles A C V 0)) :
    (groupCohomology.H2π (Rep.quotientToInvariants C (V : Subgroup G))).hom
        (finiteLayerCupCochainMapZero A C V yVrep z)
      = finiteLayerCupChar A C hlc 0 (by norm_num) V
          ((groupCohomology.H2π (Rep.quotientToInvariants A (V : Subgroup G))).hom yVrep)
          (Multiplicative.ofAdd ((finiteLayerHomologyEquiv A C V 0).symm
            ((@Submodule.mkQ ℤ _ _ _ (finiteLayerCycles A C V 0).module
              (finiteLayerBoundaries A C V 0)) z))) := by
  rw [finiteLayerCupCochainMapZero_H2π A C V yVrep z]
  -- The source Tate class `e⁻¹(mkQ z)` is `zeroSrcClass z = tateH0Class (deflZero z)`.
  have hsrc : (finiteLayerHomologyEquiv A C V 0).symm
        ((@Submodule.mkQ ℤ _ _ _ (finiteLayerCycles A C V 0).module
          (finiteLayerBoundaries A C V 0)) z)
      = CFT.Cup.tateH0Class (Rep.quotientToInvariants (homRep A C) (V : Subgroup G))
          ((deflZeroCyclesEquivIso A C V).hom.hom z) := by
    have := zeroSrcClass_eq_tateH0Class A C V z
    simpa only [zeroSrcClass] using this
  rw [hsrc]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Homology agreement of the `i = -1` finite-layer cup character** (branch input of
`finiteLayerCupChar_continuous`, `dual:topological-pairing`(b)).  The `H2π`-class of the
`i = -1` cup cochain `finiteLayerCupCochainNegOne A C V yRep hy z` equals
`finiteLayerCupChar` applied to the source Tate class of `z` and the degree-`3` class
`π (cocyclesMk yRep hy)`.  This is the `hagree` input of the `i = -1` branch of
`finiteLayerCupChar_continuous_of_branch`, combining
`finiteLayerCupCochainNegOne_homology_agreement` with the trivial degree cast collapse. -/
-- blueprint.tex dual:topological-pairing (b) (i = -1 cup character homology agreement)
theorem finiteLayerCupChar_agree_negOne (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hlc : IsLevelCompact (homRep A C)) (V : OpenNormalSubgroup G)
    (yRep : (Fin 3 → G ⧸ (V : Subgroup G)) → Rep.quotientToInvariants A (V : Subgroup G))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G)) 3 yRep = 0)
    (z : ↥(finiteLayerCycles A C V (-1))) :
    (groupCohomology.H2π (Rep.quotientToInvariants C (V : Subgroup G))).hom
        (finiteLayerCupCochainNegOne A C V yRep hy z)
      = finiteLayerCupChar A C hlc (-1) (by norm_num) V
          ((groupCohomology.π (Rep.quotientToInvariants A (V : Subgroup G)) 3).hom
            (groupCohomology.cocyclesMk yRep hy))
          (Multiplicative.ofAdd ((finiteLayerHomologyEquiv A C V (-1)).symm
            ((@Submodule.mkQ ℤ _ _ _ (finiteLayerCycles A C V (-1)).module
              (finiteLayerBoundaries A C V (-1)) z)))) := by
  rw [finiteLayerCupCochainNegOne_homology_agreement A C V yRep hy z]
  -- `negOneSrcClass z = e⁻¹(mkQ z)` by definition; the degree cast `eqToHom` is trivial.
  rfl

/-- **`i = 0` branch of `finiteLayerCupChar_continuous`** (`dual:topological-pairing`(b)).
Compact-source continuity of the finite-layer cup character in degree `0`, obtained from
the generic descent helper `finiteLayerCupChar_continuous_of_branch` fed the `i = 0`
cochain map `finiteLayerCupCochainMapZero` (continuous by
`finiteLayerCupCochainMapZero_continuous`) and its homology agreement
`finiteLayerCupChar_agree_zero`. -/
-- blueprint.tex dual:topological-pairing (b) (finite-layer cup character continuous, i = 0)
theorem finiteLayerCupChar_continuous_zero (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hA : IsDiscrete A) (hC : IsLevelCompact C)
    (hlc : IsLevelCompact (homRep A C))
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hC U)
    (V : OpenNormalSubgroup G)
    (yV : ↥(groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) (2 - (0 : ℤ)).toNat)) :
    @Continuous _ _ _ (⊥ : TopologicalSpace ↥(groupCohomology (Rep.quotientToInvariants C
        (V : Subgroup G)) 2))
      (finiteLayerCupChar A C hlc 0 (by norm_num) V yV) := by
  obtain ⟨yVrep, hyVrep⟩ :=
    (ModuleCat.epi_iff_surjective (groupCohomology.H2π (Rep.quotientToInvariants A
        (V : Subgroup G)))).1
      inferInstance yV
  refine finiteLayerCupChar_continuous_of_branch A C fmC hC hlc 0 (by norm_num) V yV
    (finiteLayerCupCochainMapZero A C V yVrep)
    (finiteLayerCupCochainMapZero_continuous A C V hA hC hlc hlctop yVrep) (fun z => ?_)
  rw [← hyVrep]
  exact finiteLayerCupChar_agree_zero A C hlc V yVrep z

/-- **`i = -1` branch of `finiteLayerCupChar_continuous`** (`dual:topological-pairing`(b)).
Compact-source continuity in degree `-1`, from the descent helper fed the `i = -1` cochain
map `finiteLayerCupCochainNegOne` (continuous by `finiteLayerCupCochainNegOne_continuous`)
and its agreement `finiteLayerCupChar_agree_negOne`.  The degree-`3` class `yV` is
represented by an inhomogeneous cocycle via `groupCohomology.π` (epi/surjective). -/
-- blueprint.tex dual:topological-pairing (b) (finite-layer cup character continuous, i = -1)
theorem finiteLayerCupChar_continuous_negOne (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hA : IsDiscrete A) (hC : IsLevelCompact C)
    (hlc : IsLevelCompact (homRep A C))
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hC U)
    (V : OpenNormalSubgroup G)
    (yV : ↥(groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) (2 - (-1 : ℤ)).toNat)) :
    @Continuous _ _ _ (⊥ : TopologicalSpace ↥(groupCohomology (Rep.quotientToInvariants C
        (V : Subgroup G)) 2))
      (finiteLayerCupChar A C hlc (-1) (by norm_num) V yV) := by
  have : Epi (groupCohomology.π (Rep.quotientToInvariants A (V : Subgroup G)) 3) := by
    change Epi ((groupCohomology.inhomogeneousCochains (Rep.quotientToInvariants A
        (V : Subgroup G))).homologyπ 3)
    infer_instance
  obtain ⟨c, hc⟩ :=
    (ModuleCat.epi_iff_surjective (groupCohomology.π (Rep.quotientToInvariants A
        (V : Subgroup G)) 3)).1
      inferInstance yV
  have hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G)) 3
      (groupCohomology.iCocycles (Rep.quotientToInvariants A (V : Subgroup G)) 3 c) = 0 := by
    have h := (groupCohomology.inhomogeneousCochains (Rep.quotientToInvariants A
        (V : Subgroup G))).iCycles_d
      (i := 3) (j := 3 + 1)
    have h2 := congrArg
      (fun m : groupCohomology.cocycles (Rep.quotientToInvariants A (V : Subgroup G)) 3 ⟶ _
          => m.hom c) h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, CochainComplex.of.d] at h2
    exact h2
  have hmk : groupCohomology.cocyclesMk
      (groupCohomology.iCocycles (Rep.quotientToInvariants A (V : Subgroup G)) 3 c) hy = c := by
    apply (ModuleCat.mono_iff_injective
      (groupCohomology.iCocycles (Rep.quotientToInvariants A (V : Subgroup G)) 3)).1 inferInstance
    rw [groupCohomology.iCocycles_mk]
  have hyV : (groupCohomology.π (Rep.quotientToInvariants A (V : Subgroup G)) 3).hom
      (groupCohomology.cocyclesMk
        (groupCohomology.iCocycles (Rep.quotientToInvariants A (V : Subgroup G)) 3 c) hy) = yV := by
    rw [hmk, hc]
  refine finiteLayerCupChar_continuous_of_branch A C fmC hC hlc (-1) (by norm_num) V yV
    (finiteLayerCupCochainNegOne A C V
      (groupCohomology.iCocycles (Rep.quotientToInvariants A (V : Subgroup G)) 3 c) hy)
    (finiteLayerCupCochainNegOne_continuous A C hlc V hA hC hlctop _ hy) (fun z => ?_)
  rw [← hyV]
  exact finiteLayerCupChar_agree_negOne A C hlc V _ hy z

omit [TotallyDisconnectedSpace G] in
/-- **Second-degree cast for `profiniteLayerCup` on elements.**  For `m = m'` (with
matching positivity witnesses and a common target `p = (i+m).toNat = (i+m').toNat`), the
finite-layer cup at second degree `m` — post-composed with the degree-`p` target cast —
agrees with the cup at `m'` fed the `B`-leg transported by the source degree cast.  Proof
by `subst`: once `m' = m` every `eqToHom` collapses.  This is the reconciliation used by
the `i ≤ -2` branch, where `2 - i` is symbolic and does not reduce to a literal (unlike
the `i = 0 / -1` branches, whose degree casts collapse by `rfl`). -/
-- blueprint.tex dual:topological-pairing (b) (second-degree cast of the finite-layer cup)
private lemma profiniteLayerCup_degree_cast_apply (A B C : Rep ℤ G)
    (φ : MonoidalCategory.tensorObj A B ⟶ C)
    (i : ℤ) (d : ℕ) {m' : ℤ} (h : (d : ℤ) = m')
    (hm : 1 ≤ (d : ℤ)) (hq : 1 ≤ i + (d : ℤ))
    (hm' : 1 ≤ m') (hq' : 1 ≤ i + m') (V : OpenNormalSubgroup G) {p : ℕ}
    (hp : (i + (d : ℤ)).toNat = p) (hp' : (i + m').toNat = p)
    (s : tateCohomology (Rep.quotientToInvariants A (V : Subgroup G)) i)
    (b : ↥(groupCohomology (Rep.quotientToInvariants B (V : Subgroup G)) d)) :
    (eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants C (V : Subgroup G))) hp)).hom
        ((CFT.ProfiniteCup.profiniteLayerCup A B C φ i (d : ℤ) hm hq V).hom (s ⊗ₜ[ℤ] b))
      = (eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants C (V : Subgroup G))) hp')).hom
          ((CFT.ProfiniteCup.profiniteLayerCup A B C φ i m' hm' hq' V).hom
            (s ⊗ₜ[ℤ] (eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants B
                (V : Subgroup G)))
              (h ▸ (Int.toNat_natCast d).symm))).hom b)) := by
  subst h
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **Homology agreement of the `i ≤ -2` finite-layer cup character** (branch input of
`finiteLayerCupChar_continuous`, `dual:topological-pairing`(b)), `i = Int.negSucc (n+1)`.
The `H2π`-class of the `i ≤ -2` cup cochain `finiteLayerCupNegMap A C V (n+1) yRep hy z`
equals `finiteLayerCupChar` applied to the source Tate class of `z` and the degree-cast
transport of `π (cocyclesMk yRep hy)` (degree `n+1+1+2`) into degree `(2 - i).toNat`.
This is the `hagree` input of the `i ≤ -2` branch of `finiteLayerCupChar_continuous_of_branch`,
combining `finiteLayerCupNegMap_homology_agreement` (child `dual-1-3-1-1-1-2-3-3`) with the
second-degree reconciliation `profiniteLayerCup_degree_cast_apply` — the source class
`e.symm (mkQ z)` is `negSuccSrcClass A C V (n+1) z` by definition. -/
-- blueprint.tex dual:topological-pairing (b) (i ≤ -2 cup character homology agreement)
theorem finiteLayerCupChar_agree_negSucc (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hlc : IsLevelCompact (homRep A C)) (V : OpenNormalSubgroup G) (n : ℕ)
    (yRep : (Fin (n + 1 + 1 + 2) → G ⧸ (V : Subgroup G)) → Rep.quotientToInvariants A
        (V : Subgroup G))
    (hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1 + 2)
        yRep = 0)
    (z : ↥(finiteLayerCycles A C V (Int.negSucc (n + 1)))) :
    (groupCohomology.H2π (Rep.quotientToInvariants C (V : Subgroup G))).hom
        (finiteLayerCupNegMap A C V (n + 1) yRep hy z)
      = finiteLayerCupChar A C hlc (Int.negSucc (n + 1)) (Int.negSucc_lt_zero (n + 1)).le V
          ((eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)))
              (show (2 - Int.negSucc (n + 1)).toNat = n + 1 + 1 + 2 by
                rw [Int.negSucc_eq]; push_cast; omega)).symm).hom
            ((groupCohomology.π (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1 + 2)).hom
              (groupCohomology.cocyclesMk yRep hy)))
          (Multiplicative.ofAdd ((finiteLayerHomologyEquiv A C V (Int.negSucc (n + 1))).symm
            ((@Submodule.mkQ ℤ _ _ _ (finiteLayerCycles A C V (Int.negSucc (n + 1))).module
              (finiteLayerBoundaries A C V (Int.negSucc (n + 1))) z)))) := by
  have : NeZero (n + 1) := ⟨n.succ_ne_zero⟩
  rw [finiteLayerCupNegMap_homology_agreement A C V (n + 1) yRep hy z]
  exact profiniteLayerCup_degree_cast_apply (homRep A C) A C (CFT.TateNakayama.evalPairing A C)
      (Int.negSucc (n + 1)) (n + 1 + 1 + 2)
      (show ((n + 1 + 1 + 2 : ℕ) : ℤ) = 2 - Int.negSucc (n + 1) by
        rw [Int.negSucc_eq]; push_cast; omega)
      (by push_cast; omega) (by rw [Int.negSucc_eq]; push_cast; omega)
      (by rw [Int.negSucc_eq]; push_cast; omega) (by rw [Int.negSucc_eq]; push_cast; omega) V
      (show (Int.negSucc (n + 1) + ((n + 1 + 1 + 2 : ℕ) : ℤ)).toNat = 2 by
        rw [Int.negSucc_eq]; push_cast; omega)
      (show (Int.negSucc (n + 1) + (2 - Int.negSucc (n + 1))).toNat = 2 by
        rw [Int.negSucc_eq]; push_cast; omega)
      (negSuccSrcClass A C V (n + 1) z)
      ((groupCohomology.π (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1 + 2)).hom
        (groupCohomology.cocyclesMk yRep hy))

/-- **`i ≤ -2` branch of `finiteLayerCupChar_continuous`** (`dual:topological-pairing`(b)),
`i = Int.negSucc (n+1)`.  Compact-source continuity in degrees `≤ -2`, from the descent
helper `finiteLayerCupChar_continuous_of_branch` fed the `finiteLayerCupNegMap` cochain map
(continuous by `finiteLayerCupNegMap_continuous`) and its homology agreement
`finiteLayerCupChar_agree_negSucc`.  The degree-`n+1+1+2` class `yV` (transported from
`(2 - i).toNat`) is represented by an inhomogeneous cocycle via `groupCohomology.π`
(epi/surjective); the transport back is cancelled by `eqToHom` composition. -/
-- Long proof (≈60 tactic lines), PORT_STANDARD rule 7.
-- * Necessary? Mostly: it picks a cocycle representative of the degree-cast class `yV`
--   (epi of `groupCohomology.π`), proves it is a cocycle and that the casts cancel, then feeds
--   `finiteLayerCupChar_continuous_of_branch`; the bulk is the `n + 1 + 1 + 2` degree bookkeeping.
-- * General lemma / construction? The representative-and-cast step is shared with the `i = -1`
--   branch only up to the degree; a common lemma would need the same casts as parameters and
--   would not be shorter. The descent itself is already extracted (`…_of_branch`).
-- * Strategy? Direct and non-circular.
-- blueprint.tex dual:topological-pairing (b) (finite-layer cup character continuous, i ≤ -2)
theorem finiteLayerCupChar_continuous_negSucc (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hA : IsDiscrete A) (hC : IsLevelCompact C)
    (hlc : IsLevelCompact (homRep A C))
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hC U)
    (V : OpenNormalSubgroup G) (n : ℕ)
    (yV : ↥(groupCohomology (Rep.quotientToInvariants A (V : Subgroup G))
      (2 - Int.negSucc (n + 1)).toNat)) :
    @Continuous _ _ _ (⊥ : TopologicalSpace ↥(groupCohomology (Rep.quotientToInvariants C
        (V : Subgroup G)) 2))
      (finiteLayerCupChar A C hlc (Int.negSucc (n + 1)) (Int.negSucc_lt_zero (n + 1)).le V yV) := by
  have : NeZero (n + 1) := ⟨n.succ_ne_zero⟩
  have hdd0 : (2 - Int.negSucc (n + 1)).toNat = n + 1 + 1 + 2 := by
    rw [Int.negSucc_eq]; push_cast; omega
  -- `eqToHom` cancellation for a round-trip degree transport.
  have cancel : ∀ {X Y : ModuleCat ℤ} (pfxy : X = Y) (w : X),
      (eqToHom pfxy.symm).hom ((eqToHom pfxy).hom w) = w := by
    rintro X Y rfl w; rfl
  -- `π` in degree `n+1+1+2` is epi, so the transported `yV` has a cocycle representative.
  have : Epi (groupCohomology.π (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1
      + 2)) := by
    change Epi ((groupCohomology.inhomogeneousCochains
      (Rep.quotientToInvariants A (V : Subgroup G))).homologyπ (n + 1 + 1 + 2))
    infer_instance
  obtain ⟨c, hc⟩ :=
    (ModuleCat.epi_iff_surjective
        (groupCohomology.π (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1
            + 2))).1 inferInstance
      ((eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)))
          hdd0)).hom yV)
  have hy : inhomogeneousCochains.d (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1 + 2)
      (groupCohomology.iCocycles (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1
          + 2) c) = 0 := by
    have h := (groupCohomology.inhomogeneousCochains (Rep.quotientToInvariants A
        (V : Subgroup G))).iCycles_d
      (i := n + 1 + 1 + 2) (j := (n + 1 + 1 + 2) + 1)
    have h2 := congrArg
      (fun m : groupCohomology.cocycles (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1
          + 2) ⟶ _ =>
        m.hom c) h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, CochainComplex.of.d] at h2
    exact h2
  have hmk : groupCohomology.cocyclesMk
      (groupCohomology.iCocycles (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1
          + 2) c) hy = c := by
    apply (ModuleCat.mono_iff_injective
      (groupCohomology.iCocycles (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1
          + 2))).1 inferInstance
    rw [groupCohomology.iCocycles_mk]
  have hyVd : (groupCohomology.π (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1 + 2)).hom
      (groupCohomology.cocyclesMk
        (groupCohomology.iCocycles (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1
            + 2) c) hy)
      = (eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)))
          hdd0)).hom yV := by
    rw [hmk, hc]
  have hyV : (eqToHom (congrArg (groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)))
      hdd0).symm).hom
      ((groupCohomology.π (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1 + 2)).hom
        (groupCohomology.cocyclesMk
          (groupCohomology.iCocycles (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1
              + 2) c) hy))
      = yV := by
    rw [hyVd]
    exact cancel _ yV
  refine finiteLayerCupChar_continuous_of_branch A C fmC hC hlc (Int.negSucc (n + 1))
    (Int.negSucc_lt_zero (n + 1)).le V yV
    (finiteLayerCupNegMap A C V (n + 1)
      (groupCohomology.iCocycles (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1
          + 2) c) hy)
    (finiteLayerCupNegMap_continuous A C hA hC hlc V (n + 1) hlctop _ hy) (fun z => ?_)
  rw [← hyV]
  exact finiteLayerCupChar_agree_negSucc A C hlc V n
    (groupCohomology.iCocycles (Rep.quotientToInvariants A (V : Subgroup G)) (n + 1 + 1 + 2) c) hy z

/-- **Continuity of the finite-layer cup character** (`dual:topological-pairing`(b),
regime `i ≤ 0`), the residual analytic obligation of the compact-source continuity of
`θᵢ`.  For a fixed finite-layer `A`-class `yV`, the cup character `z ↦ z ∪ yV`
(`finiteLayerCupChar`) is continuous from the **compact bounded-exponent** Hom-layer
`Ĥⁱ(G/V, Hom(A,C)^V) = homRepProfiniteGrpLayer A C hlc V i hi` (the
`finiteLayerHomologyTopology` compact topology, `dual:topological-pairing`(a)) into
the **finite** degree-2 class group `H²(G/V, C^V)` with the discrete topology
(`finiteLayerClassGroup_finite`).  This is equivalent to the cup character being
*locally constant* on the compact layer, i.e. the finite-index kernel of each
value being open — the descent of the concrete `Zⁱ/Bⁱ → Z²/B²` cochain-cup
continuity through `finiteLayerHomologyEquiv`.  Deferred to the follow-up child
`dual-1-3-1-1-1`. -/
--
-- **Eval-continuity threading (`dual-1-3-1-1-1-2-1-3-1`).**  The extra hypotheses
-- `hA : IsDiscrete A`, `hC : IsLevelCompact C`, and
-- `hlctop : ∀ U, hlc.topology U = homRepLayerTopology A C hA hC U` pin the *free*
-- structure field `hlc.topology` to the *actual* induced topology
-- `homRepLayerTopology` (`TopologicalPairing.lean`), the only topology under which
-- evaluation at `A`-points is continuous (`continuous_homRepEv_coord`).  Without
-- this the continuity target over an arbitrary `hlc` is unprovable — an arbitrary
-- `IsLevelCompact` structure guarantees only `continuous_sigmaMap`, not evaluation
-- continuity (additive homs between compact groups need not be continuous).  The
-- instantiation via `homRep_isLevelCompact` (`TopologicalPairing.lean:780`)
-- discharges `hlctop` by `rfl` (its `topology` field IS `homRepLayerTopology`), so
-- no genuine generality is lost and no blueprint hypothesis is added: this is the
-- Lean-level de-over-generalization, not a strengthening of the blueprint claim.
-- blueprint.tex dual:topological-pairing (b) (finite-layer cup character continuous, i ≤ 0)
theorem finiteLayerCupChar_continuous (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C)
    (hA : IsDiscrete A) (hC : IsLevelCompact C)
    (hlc : IsLevelCompact (homRep A C))
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hC U)
    (i : ℤ) (hi : i ≤ 0) (V : OpenNormalSubgroup G)
    (yV : ↥(groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) (2 - i).toNat)) :
    @Continuous _ _ _ (⊥ : TopologicalSpace ↥(groupCohomology (Rep.quotientToInvariants C
        (V : Subgroup G)) 2))
      (finiteLayerCupChar A C hlc i hi V yV) := by
  -- Dispatch the `i ≤ 0` trichotomy `{0, -1, ≤ -2}` to the three branch theorems; the
  -- `Int.ofNat (m+1)` case (`i > 0`) is excluded by `hi`.
  match i, hi, yV with
  | Int.ofNat (m + 1), hi, yV =>
    rw [Int.ofNat_eq_natCast] at hi
    exact absurd hi (by omega)
  | Int.ofNat 0, hi, yV =>
    exact finiteLayerCupChar_continuous_zero A C fmC hA hC hlc hlctop V yV
  | Int.negSucc 0, hi, yV =>
    exact finiteLayerCupChar_continuous_negOne A C fmC hA hC hlc hlctop V yV
  | Int.negSucc (n + 1), hi, yV =>
    exact finiteLayerCupChar_continuous_negSucc A C fmC hA hC hlc hlctop V n yV

/-- **Continuity of the finite-layer duality character on the compact Hom-layer**
(`dual:topological-pairing`(b), regime `i ≤ 0`), the residual analytic obligation of
the compact-source continuity of `θᵢ`.  For a fixed finite-layer `A`-class `yV`, the
character `z ↦ inv_{G/V}(z ∪ yV) = finiteLayerDualityPairing A C fmC i hi V z yV`
is continuous on the **compact bounded-exponent** Hom-layer
`Ĥⁱ(G/V, Hom(A,C)^V) = homRepProfiniteGrpLayer A C hlc V i hi` (the
`finiteLayerHomologyTopology` compact topology, `dual:topological-pairing`(a)) into
the discrete `ℚ/ℤ`.

Machine-checked reduction (this run): the character factors as
`inv_{G/V} ∘ (z ↦ z ∪ yV)` (`finiteLayerDualityPairing_eq_inv_cupChar`) through the
degree-2 class group `H²(G/V, C^V)`, which for a class formation is **finite**
(`finiteLayerClassGroup_finite`, `inv_{G/V} ≃ (1/[G:V])ℤ/ℤ`).  Giving `H²` the
discrete topology, the invariant-map leg `inv_{G/V} : H² → ℚ/ℤ` is continuous
automatically (finite discrete domain), so continuity of the whole character reduces
to continuity of the cup leg `finiteLayerCupChar_continuous` (child `dual-1-3-1-1-1`). -/
-- blueprint.tex dual:topological-pairing (b) (finite-layer character continuous, i ≤ 0)
theorem finiteLayerDualityCharacter_continuous (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hA : IsDiscrete A) (hC : IsLevelCompact C)
    (i : ℤ) (hi : i ≤ 0)
    (hlc : IsLevelCompact (homRep A C))
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hC U)
    (V : OpenNormalSubgroup G)
    (yV : ↥(groupCohomology (Rep.quotientToInvariants A (V : Subgroup G)) (2 - i).toNat)) :
    Continuous (fun z : ↥(homRepProfiniteGrpLayer A C hlc V i hi) =>
      QModZd.equiv.symm
        (finiteLayerDualityPairing A C fmC i hi V (Multiplicative.toAdd z) yV)) := by
  have hfin : Finite ↥(groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2) :=
    finiteLayerClassGroup_finite A C fmC V
  let tH2 : TopologicalSpace ↥(groupCohomology (Rep.quotientToInvariants C
      (V : Subgroup G)) 2) := ⊥
  have : DiscreteTopology ↥(groupCohomology (Rep.quotientToInvariants C
      (V : Subgroup G)) 2) := ⟨rfl⟩
  have heq :
      (fun z : ↥(homRepProfiniteGrpLayer A C hlc V i hi) =>
          QModZd.equiv.symm (finiteLayerDualityPairing A C fmC i hi V (Multiplicative.toAdd z) yV))
        = (fun w : ↥(groupCohomology (Rep.quotientToInvariants C (V : Subgroup G)) 2) =>
            QModZd.equiv.symm ((invLayer C fmC V.toOpenSubgroup w : cyclicTarget _) : QModZ))
          ∘ (finiteLayerCupChar A C hlc i hi V yV) := by
    funext z
    simp only [Function.comp_apply]
    rw [finiteLayerDualityPairing_eq_inv_cupChar A C fmC hlc i hi V yV z]
  rw [heq]
  exact continuous_of_discreteTopology.comp
    (finiteLayerCupChar_continuous A C fmC hA hC hlc hlctop i hi V yV)

/-- **Continuity of `θᵢ` for `i ≤ 0`** (`dual:topological-pairing`(b)): the adjoint
pairing map is continuous as a map from the compact source `Ĥⁱ(G,Hom(A,C))`
(profinite incarnation) to the compact topological dual `Ĥ²⁻ⁱ(G,A)^∨`
(**compact → compact**).

Machine-checked reduction (`dual-1-3-1`): the compact-open dual of the **discrete**
`A`-side (`compact-open = pointwise`, `continuous_of_continuous_uncurry` +
`continuous_of_discrete_right`) reduces this to per-`y` slice continuity; for each
`y`, joint surjectivity (`tateProfiniteι_jointly_surjective`) inflates `y` from a
finite layer `V`, the finite-layer reflection `dualityPairing_reflection` factors
the slice through the deflation `tateProfiniteπ (homRep A C) i hi V ∘ eSrc`, which by
the projection-compatibility hypothesis `hSrcπ` is the continuous `ProfiniteGrp`
limit projection onto the compact Hom-layer; the residual finite-layer character
continuity is `finiteLayerDualityCharacter_continuous` (child `dual-1-3-1-1`). -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ continuous, i ≤ 0, compact→compact)
theorem thetaLeZero_continuous (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (hA : IsDiscrete A)
    (hC : IsLevelCompact C) (i : ℤ) (hi : i ≤ 0)
    (hlc : IsLevelCompact (homRep A C))
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hC U)
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    -- `eSrc` must be the **canonical projection-compatible** incarnation equiv:
    -- it intertwines the `ModuleCat` layer projection `tateProfiniteπ (homRep A C)`
    -- with the `ProfiniteGrp` limit projection of `homRepProfiniteGrpDiagram`, exactly
    -- as `tateProfiniteTransportGrp.π_apply` /
    -- `CFT.ProfiniteCohomology.tateProfiniteπ_eq_limitπ_Grp` do on the module side.
    -- Without this, the assembled-map continuity is unprovable (and generically
    -- false) — a bare `≃+` may compose the canonical incarnation with a
    -- discontinuous abstract automorphism of the profinite group. See dual-1-3-2.
    (hSrcπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlc i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eSrc (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlc i hi) U a) :
    Continuous (thetaLeZeroCts A C fmC hCd i hi hlc eSrc) := by
  -- (1) compact-open into the discrete `A`-side dual = pointwise: reduce to slices.
  apply ContinuousAddMonoidHom.continuous_of_continuous_uncurry
  apply continuous_of_discrete_right
  intro y
  -- (2) fix `y`; inflate it from a finite layer `V` (positive degree `2-i ≥ 1`).
  obtain ⟨V, yV, hyV⟩ := tateProfiniteι_jointly_surjective A (2 - i) (by omega)
    (TateDisc.equiv A (2 - i) y)
  -- (3) the slice factors as (finite-layer character) ∘ (deflation of `eSrc •`).
  have hfun :
      (fun x : Additive ↥(homRepProfiniteGrp A C hlc i hi) =>
          Function.uncurry (fun x y => thetaLeZeroCts A C fmC hCd i hi hlc eSrc x y) (x, y))
        = (fun z : ↥(homRepProfiniteGrpLayer A C hlc V i hi) =>
            QModZd.equiv.symm (finiteLayerDualityPairing A C fmC i hi V
                (Multiplicative.toAdd z) yV))
          ∘ (fun x => (limit.π (homRepProfiniteGrpDiagram A C hlc i hi) V) (Additive.toMul x)) := by
    funext x
    have hsrc : ModuleCat.Hom.hom (tateProfiniteπ (homRep A C) i hi V) (eSrc x)
        = Multiplicative.toAdd ((limit.π (homRepProfiniteGrpDiagram A C hlc i hi) V)
            (Additive.toMul x)) := hSrcπ V (Additive.toMul x)
    simp only [Function.comp_apply, thetaLeZeroCts_apply_apply,
      QModZd.ofHom_apply]
    change QModZd.equiv.symm (dualityPairing A C fmC hCd i hi (eSrc x) (TateDisc.equiv A (2 - i) y))
      = _
    rw [← hyV, dualityPairing_reflection A C fmC hCd i hi V (eSrc x) yV]
    exact congrArg (fun z => QModZd.equiv.symm (finiteLayerDualityPairing A C fmC i hi V z yV)) hsrc
  rw [hfun]
  refine Continuous.comp ?_ ?_
  · exact finiteLayerDualityCharacter_continuous A C fmC hA hC i hi hlc hlctop
      V yV
  · exact (ProfiniteGrp.Hom.hom (limit.π (homRepProfiniteGrpDiagram A C hlc
      i hi) V)).continuous.comp
      continuous_toMul

/-! ### Regime `i ≥ 2`: discrete → discrete

Source `Ĥⁱ(G,Hom(A,C))` discrete (`i ≥ 1`); target dual of the profinite
`Ĥ²⁻ⁱ(G,A)` (`2-i ≤ 0`, `tateProfiniteProfiniteGrp`), which is discrete.  The
assembled map is continuous automatically (discrete source); the non-trivial
content is that each `θᵢ x` is continuous on the *profinite* `A`-side. -/

/-- **Continuity of the value characters `θᵢ x` for `i ≥ 2`**
(`dual:topological-pairing`(b)): for a fixed source class `x`, the character
`θᵢ(x) : Ĥ²⁻ⁱ(G,A) →+ ℚ/ℤ` is continuous on the profinite incarnation
`Additive ↥(tateProfiniteProfiniteGrp A (2-i) hj)` of `Ĥ²⁻ⁱ(G,A)` (transported by
the `profinite-cohom:topology` incarnation equivalence `eTgt`), i.e. `θᵢ x` lies in
the topological dual `Hom_cts(Ĥ²⁻ⁱ(G,A), ℚ/ℤ)`.  This is the well-definedness half
of `θᵢ : Ĥⁱ(G,Hom(A,C)) → Ĥ²⁻ⁱ(G,A)^∨` for `i ≥ 2`. -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ x continuous on profinite Ĥ²⁻ⁱ(G,A), i ≥ 2)
theorem thetaGeTwo_value_continuous (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    -- `eTgt` must be the **canonical projection-compatible** incarnation equiv:
    -- it intertwines the layer projection `tateProfiniteπ A (2-i)` with the
    -- `ProfiniteGrp` limit projection of `tateProfiniteFiniteDiagram A (2-i)`, exactly
    -- as `CFT.ProfiniteCohomology.tateProfiniteTransportGrp.π_apply` /
    -- `tateProfiniteπ_eq_limitπ_Grp` (satisfied by the canonical `aSideAddEquiv`).
    -- With a bare `≃+` the character `θᵢ x` need not be continuous on the profinite
    -- incarnation (`θᵢ x` factors through a finite layer, but a finite-index kernel of
    -- a non-topologically-f.g. profinite group need not be open). See dual-1-3-2.
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (x : TateDisc (homRep A C) i) :
    Continuous
      (⇑(QModZd.ofHom
        ((thetaGeTwo A C fmC hCd i hi (TateDisc.equiv (homRep A C) i x)).comp
          eTgt.toAddMonoidHom))
        : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) → QModZd) := by
  -- The source class `x` is inflated from some finite layer `U`
  -- (`tateProfiniteι_jointly_surjective`, `i ≥ 1`); then the value character
  -- `y ↦ θᵢ x y` factors through the deflation `tateProfiniteπ A (2-i) U y`
  -- (`dualityPairing₂_reflection`), which by the projection-compatibility
  -- hypothesis `hTgtπ` is the continuous `ProfiniteGrp` limit projection into the
  -- **finite** (discrete) `A`-layer `Ĥ²⁻ⁱ(G/U, A^U)`.  The finite-layer pairing
  -- character out of a discrete space is continuous, so the composite is. -/
  classical
  obtain ⟨U, xU, hxU⟩ := tateProfiniteι_jointly_surjective (homRep A C) i (by omega)
    (TateDisc.equiv (homRep A C) i x)
  set F' := tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp with hF'
  have hfin : Finite ↥(F'.obj U) :=
    (finite_tateProfiniteLayer A U (2 - i) :
      Finite ↥((tateProfiniteDiagram A (2 - i) hj).obj U))
  have hdisc : DiscreteTopology ↥(F'.obj U) := Finite.instDiscreteTopology
  have hfun :
      (⇑(QModZd.ofHom ((thetaGeTwo A C fmC hCd i hi (TateDisc.equiv (homRep A C) i x)).comp
          eTgt.toAddMonoidHom))
        : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) → QModZd)
      = (fun z : ↥(F'.obj U) =>
          (((-1 : ℤ) ^ (i * (2 - i)).natAbs) • finiteLayerDualityPairing₂ A C fmC i hi U z xU
            : QModZd))
        ∘ (fun w => (limit.π F' U) (Additive.toMul w)) := by
    funext w
    simp only [Function.comp_apply, QModZd.ofHom_apply, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom]
    have hpi : ModuleCat.Hom.hom (tateProfiniteπ A (2 - i) hj U) (eTgt w)
        = (limit.π F' U) (Additive.toMul w) := hTgtπ U (Additive.toMul w)
    rw [thetaGeTwo_eq_dualityPairing₂, ← hxU,
      dualityPairing₂_reflection A C fmC hCd i hi U xU (eTgt w), ← hpi]
  rw [hfun]
  exact continuous_of_discreteTopology.comp
    ((ProfiniteGrp.Hom.hom (limit.π F' U)).continuous.comp continuous_toMul)

/-- **The topological adjoint pairing map** `θᵢ` for `i ≥ 2`
(`dual:topological-pairing`(b)), into the topological dual
`Hom_cts(Ĥ²⁻ⁱ(G,A), ℚ/ℤ)`.  On the discrete source incarnation
`TateDisc (homRep A C) i` it sends `x` to the character `θᵢ(x)` on the profinite
`A`-side incarnation, continuous by `thetaGeTwo_value_continuous`. -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ into Hom_cts, i ≥ 2)
@[implicit_reducible]
noncomputable def thetaGeTwoCts (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    -- `eTgt` is the canonical projection-compatible incarnation equiv (see
    -- `thetaGeTwo_value_continuous` / dual-1-3-2): needed so each character `θᵢ x`
    -- is continuous on the profinite `A`-side, i.e. lands in the topological dual.
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    TateDisc (homRep A C) i →
      (Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) →ₜ+ QModZd) :=
  fun x =>
    ⟨QModZd.ofHom
        ((thetaGeTwo A C fmC hCd i hi (TateDisc.equiv (homRep A C) i x)).comp
          eTgt.toAddMonoidHom),
      thetaGeTwo_value_continuous A C fmC hCd i hi hj eTgt hTgtπ x⟩

/-- **Continuity of `θᵢ` for `i ≥ 2`** (`dual:topological-pairing`(b)): the adjoint
pairing map is continuous from the discrete source `Ĥⁱ(G,Hom(A,C))` to the discrete
topological dual `Ĥ²⁻ⁱ(G,A)^∨` (**discrete → discrete**).  Automatic from the
discrete source topology. -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ continuous, i ≥ 2, discrete→discrete)
theorem thetaGeTwo_continuous (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    Continuous (thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ) :=
  continuous_of_discreteTopology

/-! ### Regime `i = 1`: discrete → profinite

Both `Ĥ¹(G,Hom(A,C))` and `Ĥ¹(G,A)` are discrete; the `A`-side topological dual is
profinite.  Both continuity legs are automatic (discrete source, and each `θ₁ x`
has discrete domain), so this regime is **fully proved** here. -/

/-- **The topological adjoint pairing map** `θ₁` for `i = 1`
(`dual:topological-pairing`(b)), into the topological dual
`Hom_cts(Ĥ¹(G,A), ℚ/ℤ)`.  On the discrete source incarnation
`TateDisc (homRep A C) 1` it sends `x` to the character `θ₁(x)` on the discrete
`A`-side incarnation `TateDisc A 1`; continuity of each character is automatic. -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ into Hom_cts, i = 1)
@[implicit_reducible]
noncomputable def thetaOneCts (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) :
    TateDisc (homRep A C) 1 → (TateDisc A 1 →ₜ+ QModZd) :=
  fun x =>
    ⟨QModZd.ofHom
        ((thetaOne A C fmC hCd (TateDisc.equiv (homRep A C) 1 x)).comp
          (TateDisc.equiv A 1).toAddMonoidHom),
      continuous_of_discreteTopology⟩

/-- **Continuity of `θ₁` for `i = 1`** (`dual:topological-pairing`(b)): the adjoint
pairing map is continuous from the discrete source `Ĥ¹(G,Hom(A,C))` to the profinite
topological dual `Ĥ¹(G,A)^∨` (**discrete → profinite**).  Automatic from the
discrete source topology. -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ continuous, i = 1, discrete→profinite)
theorem thetaOne_continuous (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) :
    Continuous (thetaOneCts A C fmC hCd) :=
  continuous_of_discreteTopology

/-! ### Additivity / bundling of the `θᵢ` continuous adjoint maps

(`dual:topological-pairing`(b), prerequisite plumbing for `dual:abstract`(i).)

Each `θᵢ` continuous adjoint map (`thetaLeZeroCts`, `thetaGeTwoCts`,
`thetaOneCts`) is currently a *bare function* `X → (Y →ₜ+ QModZd)`.  Here we prove
that each such map respects `0` and `+` — inherited from `thetaLeZero` /
`thetaGeTwo` / `thetaOne` being `AddMonoidHom`s, the incarnation equivalences
(`eSrc`, `TateDisc.equiv`) being additive, and `QModZd.ofHom` being additive — and
bundle each as an honest `AddMonoidHom` into the topological dual group
`Y →ₜ+ QModZd` (which is an `AddCommGroup` with pointwise `+`, `ContinuousAddMonoidHom`
's `add_apply`/`zero_apply`).  This is what lets `dual-4` package each `θᵢ` as a
topological isomorphism `≃ₜ+` once continuity is supplied.

We only need `AddMonoidHom` bundling here (not `ContinuousAddMonoidHom`): the
continuity of the *assembled* `thetaLeZeroCts` is the separate obligation
`dual-1-3-1`, so bundling as `→ₜ+` cannot yet be done for the `i ≤ 0` regime
without that proof.  The `i ≥ 2` and `i = 1` regimes are continuous unconditionally
(discrete source), but for uniformity we bundle all three as `AddMonoidHom`. -/

-- apply lemmas for the remaining regimes (mirroring `thetaLeZeroCts_apply_apply`)

@[simp] theorem thetaGeTwoCts_apply_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (x : TateDisc (homRep A C) i) (y : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj)) :
    thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ x y
      = QModZd.ofHom (thetaGeTwo A C fmC hCd i hi (TateDisc.equiv (homRep A C) i x))
          (eTgt y) := rfl

@[simp] theorem thetaOneCts_apply_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    (x : TateDisc (homRep A C) 1) (y : TateDisc A 1) :
    thetaOneCts A C fmC hCd x y
      = QModZd.ofHom (thetaOne A C fmC hCd (TateDisc.equiv (homRep A C) 1 x))
          (TateDisc.equiv A 1 y) := rfl

/-! #### `i ≤ 0` -/

/-- `thetaLeZeroCts` respects `0` (`dual:topological-pairing`(b)). -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ additive, i ≤ 0)
theorem thetaLeZeroCts_map_zero (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0)
    (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i)) :
    thetaLeZeroCts A C fmC hCd i hi hlc eSrc 0 = 0 := by
  ext y
  simp only [thetaLeZeroCts_apply_apply, map_zero, QModZd.ofHom_zero, AddMonoidHom.zero_apply,
    ContinuousAddMonoidHom.coe_zero, Pi.zero_apply]

/-- `thetaLeZeroCts` respects `+` (`dual:topological-pairing`(b)). -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ additive, i ≤ 0)
theorem thetaLeZeroCts_map_add (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0)
    (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (x₁ x₂ : Additive ↥(homRepProfiniteGrp A C hlc i hi)) :
    thetaLeZeroCts A C fmC hCd i hi hlc eSrc (x₁ + x₂)
      = thetaLeZeroCts A C fmC hCd i hi hlc eSrc x₁
        + thetaLeZeroCts A C fmC hCd i hi hlc eSrc x₂ := by
  ext y
  simp only [thetaLeZeroCts_apply_apply, ContinuousAddMonoidHom.add_apply, map_add,
    QModZd.ofHom_add, AddMonoidHom.add_apply]

/-- **Bundled `AddMonoidHom` incarnation** of the `i ≤ 0` topological adjoint
pairing map `θᵢ` (`dual:topological-pairing`(b)).  The bare function
`thetaLeZeroCts` packaged as `Ĥⁱ(G,Hom(A,C)) →+ Ĥ²⁻ⁱ(G,A)^∨`, ready to be promoted
to `≃ₜ+` once `dual-1-3-1` supplies continuity. -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ as AddMonoidHom, i ≤ 0)
noncomputable def thetaLeZeroCtsHom (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0)
    (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i)) :
    Additive ↥(homRepProfiniteGrp A C hlc i hi) →+ (TateDisc A (2 - i) →ₜ+ QModZd) where
  toFun := thetaLeZeroCts A C fmC hCd i hi hlc eSrc
  map_zero' := thetaLeZeroCts_map_zero A C fmC hCd i hi hlc eSrc
  map_add' := thetaLeZeroCts_map_add A C fmC hCd i hi hlc eSrc

@[simp] theorem thetaLeZeroCtsHom_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : i ≤ 0)
    (hlc : IsLevelCompact (homRep A C))
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (x : Additive ↥(homRepProfiniteGrp A C hlc i hi)) :
    thetaLeZeroCtsHom A C fmC hCd i hi hlc eSrc x
      = thetaLeZeroCts A C fmC hCd i hi hlc eSrc x := rfl

/-! #### `i ≥ 2` -/

/-- `thetaGeTwoCts` respects `0` (`dual:topological-pairing`(b)). -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ additive, i ≥ 2)
theorem thetaGeTwoCts_map_zero (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ 0 = 0 := by
  ext y
  simp only [thetaGeTwoCts_apply_apply, map_zero, QModZd.ofHom_zero, AddMonoidHom.zero_apply,
    ContinuousAddMonoidHom.coe_zero, Pi.zero_apply]

/-- `thetaGeTwoCts` respects `+` (`dual:topological-pairing`(b)). -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ additive, i ≥ 2)
theorem thetaGeTwoCts_map_add (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (x₁ x₂ : TateDisc (homRep A C) i) :
    thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ (x₁ + x₂)
      = thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ x₁
        + thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ x₂ := by
  ext y
  simp only [thetaGeTwoCts_apply_apply, ContinuousAddMonoidHom.add_apply, map_add,
    QModZd.ofHom_add, AddMonoidHom.add_apply]

/-- **Bundled `AddMonoidHom` incarnation** of the `i ≥ 2` topological adjoint
pairing map `θᵢ` (`dual:topological-pairing`(b)).  Since the assembled map is
continuous unconditionally (discrete source), this can be promoted directly to
`≃ₜ+` in the `dual-4` assembly. -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ as AddMonoidHom, i ≥ 2)
noncomputable def thetaGeTwoCtsHom (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    TateDisc (homRep A C) i →+
      (Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) →ₜ+ QModZd) where
  toFun := thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ
  map_zero' := thetaGeTwoCts_map_zero A C fmC hCd i hi hj eTgt hTgtπ
  map_add' := thetaGeTwoCts_map_add A C fmC hCd i hi hj eTgt hTgtπ

@[simp] theorem thetaGeTwoCtsHom_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (i : ℤ) (hi : 2 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (x : TateDisc (homRep A C) i) :
    thetaGeTwoCtsHom A C fmC hCd i hi hj eTgt hTgtπ x
      = thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ x := rfl

/-! #### `i = 1` -/

/-- `thetaOneCts` respects `0` (`dual:topological-pairing`(b)). -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ additive, i = 1)
theorem thetaOneCts_map_zero (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) :
    thetaOneCts A C fmC hCd 0 = 0 := by
  ext y
  simp only [thetaOneCts_apply_apply, map_zero, QModZd.ofHom_zero, AddMonoidHom.zero_apply,
    ContinuousAddMonoidHom.coe_zero, Pi.zero_apply]

/-- `thetaOneCts` respects `+` (`dual:topological-pairing`(b)). -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ additive, i = 1)
theorem thetaOneCts_map_add (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C)
    (x₁ x₂ : TateDisc (homRep A C) 1) :
    thetaOneCts A C fmC hCd (x₁ + x₂)
      = thetaOneCts A C fmC hCd x₁ + thetaOneCts A C fmC hCd x₂ := by
  ext y
  simp only [thetaOneCts_apply_apply, ContinuousAddMonoidHom.add_apply, map_add,
    QModZd.ofHom_add, AddMonoidHom.add_apply]

/-- **Bundled `AddMonoidHom` incarnation** of the `i = 1` topological adjoint
pairing map `θ₁` (`dual:topological-pairing`(b)).  Continuous unconditionally
(discrete source), so promotable directly to `≃ₜ+` in the `dual-4` assembly. -/
-- blueprint.tex dual:topological-pairing (b) (θᵢ as AddMonoidHom, i = 1)
noncomputable def thetaOneCtsHom (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) :
    TateDisc (homRep A C) 1 →+ (TateDisc A 1 →ₜ+ QModZd) where
  toFun := thetaOneCts A C fmC hCd
  map_zero' := thetaOneCts_map_zero A C fmC hCd
  map_add' := thetaOneCts_map_add A C fmC hCd

@[simp] theorem thetaOneCtsHom_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (x : TateDisc (homRep A C) 1) :
    thetaOneCtsHom A C fmC hCd x = thetaOneCts A C fmC hCd x := rfl

end CFT.Duality
