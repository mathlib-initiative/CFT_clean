/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.HomRepCokerTateVanish
import CFT.Duality.HomRepLayerSES
import CFT.ProfiniteCohomology.TatePositiveExact
import CFT.ClassFormations.ProfinitePSylow
import CFT.Foundations.SylowTransfer

/-!
# Part 10: the coefficient-side `p`-primary iso via `q*`, discrete regime `i ≥ 1`

Coefficient-side companion of `CFT/Duality/PrimeToPTorsionPPartIsoDisc.lean`
(the A-side sibling `dual-5-1-2-3-3-2`'s partner).  This module proves the
discrete-torsion half of Step 3 of the abstract duality theorem (blueprint.tex
`\label{dual:abstract}` (ii) Step 3, lines ~8574–8580): for a finitely generated
discrete `A : Rep ℤ G`, a coefficient rep `C`, and a prime `p`, the coefficient
pullback map `q* : Hom(A ⧸ T_{p'}, C) ⟶ Hom(A,C)` (`CFT.Duality.qStar`) induces a
`p`-primary **isomorphism**
`Ĥⁱ(G, Hom(A ⧸ T_{p'}, C))(p) ≅ Ĥⁱ(G, Hom(A,C))(p)` in every degree `i ≥ 1`,
where `X(p)` is the `AddCommGroup.primaryComponent`.

## Route (mirror the A-side, with the flanking terms on the `coker q*` side)

The coefficient short exact sequence
`0 → Hom(A ⧸ T_{p'}, C) --q*--> Hom(A,C) --cokerQStarMk--> coker q* → 0`
(`homRepLayerBaseSES` / `homRepLayerBaseSES_shortExact`,
`CFT/Duality/HomRepLayerSES.lean`) is a genuine `ShortExact` of **discrete** reps;
its flanking term `coker q*` has trivial `p`-part in every degree
(`cokerQStar_tate_primaryComponent_eq_bot`, `CFT/Duality/HomRepCokerTateVanish.lean`).
Feeding it into the positive profinite Tate LES:

* **surjectivity** (all `i ≥ 1`): exactness at `Ĥⁱ(Hom(A,C))`
  (`tateProfiniteLES_exact₂_pos_general`), whose next term `Ĥⁱ(coker q*)` has
  trivial `p`-part, forces `q*` surjective on `p`-parts;
* **injectivity** (`i ≥ 2`): exactness at `Ĥⁱ(Hom(A ⧸ T_{p'}, C))`
  (`tateProfiniteLES_exact₁_pos_general` at `n = i - 1 ≥ 1`), whose previous term
  `Ĥⁱ⁻¹(coker q*)` has trivial `p`-part, forces `q*` injective on `p`-parts.

Both are bridged `ShortComplex.Exact → Function.Exact` via
`ShortComplex.Exact.moduleCat_range_eq_ker` + `LinearMap.exact_iff`, and descended
to `p`-parts by `exact_primaryComponentMap` (positive Tate groups are torsion,
`isTorsion_tateProfinite_general`).

The boundary **`i = 1` injectivity** avoids the `p`-primary `0/1` *seam* altogether
via the `n`-**section route** (`repNSMulSection`): the coefficient cokernel is
killed by an integer `n` prime to `p`, so `n • 𝟙_{Hom(A,C)}` factors through the
mono `q*` as a `Rep ℤ G`-section `s` with `q* ≫ s = n • 𝟙`.  Functoriality of
`tateProfiniteMap` gives `s_* ∘ q*_* = n • id` on `Ĥⁱ` in **every** degree, and `n`
prime to `p` acts injectively on the `p`-primary component; this settles `i = 1`
uniformly with `i ≥ 2` without any seam connecting map (task
`dual-5-1-2-3-3-1-1`, now discharged).

## Reuse

* `homRepLayerBaseSES` / `homRepLayerBaseSES_shortExact`
  (`CFT/Duality/HomRepLayerSES.lean`) — the coefficient SES.
* `tateProfiniteLES_exact₁_pos_general` / `tateProfiniteLES_exact₂_pos_general`
  (`CFT/ProfiniteCohomology/TatePositiveExact.lean`).
* `exact_primaryComponentMap` / `primaryComponentMap`
  (`CFT/ClassFormations/ProfinitePSylow.lean`).
* `isTorsion_tateProfinite_general` (`CFT/ProfiniteCohomology/Tate.lean`).
* `cokerQStar_tate_primaryComponent_eq_bot`
  (`CFT/Duality/HomRepCokerTateVanish.lean`) and the discreteness bookkeeping in
  `CFT/Duality/HomRepPrimeToPTorsion.lean`.
-/

open CategoryTheory CategoryTheory.Limits
open CFT.ClassFormations CFT.ProfiniteCohomology

namespace CFT.Duality

universe u

-- NB: we do *not* pin `Rep.hV2` here.  Both the coefficient vanishing lemma
-- (`cokerQStar_tate_primaryComponent_eq_bot`, `[Module.Finite ℤ A.V]`) and the
-- discreteness lemmas (`isDiscrete_homRep_ambient`, `[Module.Finite ℤ A]`) resolve
-- their finiteness against the *default* `Module ℤ` instance on `↑A = ↥A.V`, so the
-- single ambient hypothesis `[Module.Finite ℤ A]` feeds both; pinning `Rep.hV2`
-- would shadow that instance and break the discreteness calls.

section ExactHelpers

variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- **Injectivity from exactness with a trivial source.** If `Function.Exact F Q`
and the domain of `F` is subsingleton, then `Q` is injective. -/
theorem injective_of_exact_subsingleton_left' (F : X →+ Y) (Q : Y →+ Z)
    (h : Function.Exact F Q) [Subsingleton X] : Function.Injective Q := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, hx⟩ := (h y).mp hy
  rw [← hx, Subsingleton.elim x 0, map_zero]

/-- **Surjectivity from exactness with a trivial subsequent target.** If
`Function.Exact Q D` and the codomain of `D` is subsingleton, then `Q` is
surjective. -/
theorem surjective_of_exact_subsingleton_right' (Q : X →+ Y) (D : Y →+ Z)
    (h : Function.Exact Q D) [Subsingleton Z] : Function.Surjective Q := by
  intro y
  exact (h y).mp (Subsingleton.elim _ _)

end ExactHelpers

section DiscreteQuotient

-- Inside this helper the submodule `W` and the `Rep.quotient` share the
-- `Rep`-carried module `Rep.hV2`; pin it locally so `Submodule ℤ A.V` elaborates
-- against the same instance `Rep.quotient`/`A.ρ` use (the qStarRange submodule fed
-- in downstream is likewise over `hV2`).
attribute [local instance 100000] Rep.hV2

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Discreteness is inherited by quotient representations.**  If `A` is a
discrete `G`-module and `W` is a `G`-stable submodule, then `A ⧸ W` is discrete:
the stabiliser of a coset `mkQ x` contains the open stabiliser of `x`, translated,
and is a union of left cosets thereof (mirrors
`CFT.Duality.isDiscrete_quotientByPrimeToPTorsion`). -/
theorem isDiscrete_repQuotient {A : Rep ℤ G} (W : Submodule ℤ A.V)
    (le_comap : ∀ g, W ≤ W.comap (A.ρ g)) (hA : IsDiscrete A) :
    IsDiscrete (Rep.quotient A W le_comap) := by
  have hrho : ∀ (g : G) (y : A.V),
      (Rep.quotient A W le_comap).ρ g (W.mkQ y) = W.mkQ (A.ρ g y) := fun _ _ => rfl
  intro a
  obtain ⟨x, rfl⟩ := W.mkQ_surjective a
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have hsub : (fun g => s * g) '' {h : G | A.ρ h x = x}
      ⊆ {g : G | (Rep.quotient A W le_comap).ρ g (W.mkQ x) = W.mkQ x} := by
    rintro _ ⟨h, hh, rfl⟩
    simp only [Set.mem_ofPred_eq] at hh ⊢
    rw [hrho, map_mul, Module.End.mul_apply, hh, ← hrho]
    simpa only [Set.mem_ofPred_eq] using hs
  refine Filter.mem_of_superset ?_ hsub
  refine IsOpen.mem_nhds ?_ ⟨1, by simp, by simp⟩
  exact (Homeomorph.mulLeft s).isOpen_image.2 (hA x)

end DiscreteQuotient

/-! ### A section of a mono up to `n • 𝟙` (base-ring generic, diamond-free)

Given a mono `q : Q ⟶ A` in `Rep k G` whose underlying map is injective and an
integer `n` with `n • (A.V) ⊆ range q`, the map `f ↦ q⁻¹(n • f)` is a well-defined
`Rep k G`-section `s : A ⟶ Q` with `q ≫ s = n • 𝟙_Q`.  Stating this over a variable
base ring `k` (as with `precompHomRep`/`repQuotientLift`) avoids the `Module ℤ`
diamond on internal-hom carriers entirely, since for variable `k` each carrier has
a unique `Module k` instance. -/
section RepNSMulSection

variable {k : Type*} [CommRing k] {G : Type*} [Group G]

/-- The underlying `k`-linear section `s : A.V →ₗ Q.V`, `f ↦ q⁻¹(n • f)`, via
`codRestrictOfInjective` (well defined since `q` is injective and `n • f ∈ range q`). -/
noncomputable def repNSMulSectionLM {Q A : Rep k G} (q : Q ⟶ A)
    (hq : Function.Injective q.hom.toLinearMap) (n : ℕ)
    (hmem : ∀ f : A.V, n • f ∈ LinearMap.range q.hom.toLinearMap) :=
  LinearMap.codRestrictOfInjective (n • LinearMap.id) q.hom.toLinearMap hq
    (fun x => by simpa using hmem x)

/-- `q ∘ s = n • 𝟙` on `A` (the defining property). -/
theorem hom_repNSMulSectionLM {Q A : Rep k G} (q : Q ⟶ A) (hq) (n : ℕ) (hmem) (x : A.V) :
    q.hom.toLinearMap (repNSMulSectionLM q hq n hmem x) = n • x := by
  rw [repNSMulSectionLM, LinearMap.codRestrictOfInjective_comp_apply]
  simp

/-- `s ∘ q = n • 𝟙` on `Q`, deduced from `q ∘ s = n • 𝟙` and `q` injective. -/
theorem repNSMulSectionLM_hom {Q A : Rep k G} (q : Q ⟶ A) (hq) (n : ℕ) (hmem) (y : Q.V) :
    repNSMulSectionLM q hq n hmem (q.hom y) = n • y := by
  apply hq
  rw [hom_repNSMulSectionLM]
  exact (map_nsmul q.hom.toLinearMap n y).symm

/-- The section is `G`-equivariant, descending from equivariance of `q` by
injectivity of `q`. -/
theorem repNSMulSectionLM_equiv {Q A : Rep k G} (q : Q ⟶ A) (hq) (n : ℕ) (hmem)
    (g : G) (v : A.V) :
    repNSMulSectionLM q hq n hmem (A.ρ g v) = Q.ρ g (repNSMulSectionLM q hq n hmem v) := by
  apply hq
  rw [hom_repNSMulSectionLM]
  rw [show q.hom.toLinearMap (Q.ρ g (repNSMulSectionLM q hq n hmem v))
        = A.ρ g (q.hom.toLinearMap (repNSMulSectionLM q hq n hmem v))
      from Rep.hom_comm_apply q g (repNSMulSectionLM q hq n hmem v)]
  rw [hom_repNSMulSectionLM, map_nsmul]

/-- **The `Rep k G`-section `s : A ⟶ Q` of the mono `q` up to `n • 𝟙`.** -/
-- blueprint.tex dual:abstract (ii) Step 3 (n-section of a mono, avoids the Tate 0/1 seam)
noncomputable def repNSMulSection {Q A : Rep k G} (q : Q ⟶ A)
    (hq : Function.Injective q.hom.toLinearMap) (n : ℕ)
    (hmem : ∀ f : A.V, n • f ∈ LinearMap.range q.hom.toLinearMap) : A ⟶ Q :=
  Rep.ofHom ⟨repNSMulSectionLM q hq n hmem, fun g =>
    LinearMap.ext fun v => repNSMulSectionLM_equiv q hq n hmem g v⟩

/-- The underlying map of `repNSMulSection` is `repNSMulSectionLM`. -/
@[simp] theorem repNSMulSection_hom_apply {Q A : Rep k G} (q : Q ⟶ A) (hq) (n : ℕ) (hmem)
    (x : A.V) : (repNSMulSection q hq n hmem).hom x = repNSMulSectionLM q hq n hmem x :=
  rfl

/-- `q ≫ s = n • 𝟙_Q` in `Rep k G`. -/
theorem comp_repNSMulSection {Q A : Rep k G} (q : Q ⟶ A) (hq) (n : ℕ) (hmem) :
    q ≫ repNSMulSection q hq n hmem = n • 𝟙 Q := by
  apply Rep.hom_ext
  refine DFunLike.ext _ _ fun y => ?_
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, repNSMulSection_hom_apply,
    repNSMulSectionLM_hom, Rep.nsmul_hom, Representation.IntertwiningMap.coe_nsmul,
    Pi.smul_apply, Rep.hom_id, Representation.IntertwiningMap.id_apply]

end RepNSMulSection

section IsoDisc

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The categorical middle-node `ShortComplex.Exact` gives `Function.Exact` of the
underlying additive maps.  Same bridge as
`CFT/Duality/PrimeToPTorsionPPartIsoDisc.lean`. -/
private theorem exact_bridge' {M N P : ModuleCat.{0} ℤ} (f : M ⟶ N) (g : N ⟶ P)
    (hz : f ≫ g = 0) (hE : (ShortComplex.mk f g hz).Exact) :
    Function.Exact f.hom.toAddMonoidHom g.hom.toAddMonoidHom :=
  (LinearMap.exact_iff).mpr (ShortComplex.Exact.moduleCat_range_eq_ker hE).symm

variable (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- A map with a left inverse up to `n • id`, `n` prime to `p`, is injective on `p`-primary
components. -/
theorem primaryComponentMap_injective_of_comp_eq_nsmul {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] [Fact p.Prime] (f : X →+ Y) (s : Y →+ X) {n : ℕ} (hnp : ¬ p ∣ n)
    (h : ∀ x, s (f x) = n • x) : Function.Injective (primaryComponentMap f p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hfx : f x = 0 := by simpa [primaryComponentMap] using congrArg Subtype.val hx
  refine Subtype.ext (CFT.eq_zero_of_smul_eq_zero_of_mem_primaryComponent p x.2 hnp ?_)
  rw [← h, hfx, map_zero]

/-- **`coker q*` is discrete** (needed as the third node of the coefficient SES for
the discrete positive Tate LES). -/
-- blueprint.tex dual:abstract (ii) Step 3 (coker q* discrete)
theorem isDiscrete_cokerQStar [Module.Finite ℤ A] (hA : IsDiscrete A)
    (hC : IsDiscrete C) : IsDiscrete (cokerQStar p hp A C) :=
  isDiscrete_repQuotient _ _ (isDiscrete_homRep_ambient A C hA hC)

/-- The additive map `q_* : Ĥⁱ(G, Hom(A ⧸ T_{p'}, C)) →+ Ĥⁱ(G, Hom(A,C))`
underlying the profinite Tate functoriality of `q*`, restricted to `p`-primary
components. -/
-- blueprint.tex dual:abstract (ii) Step 3 (coefficient `q_*` on `p`-parts, discrete regime)
-- PORT (PORT_STANDARD.md rule 2): `@[implicit_reducible]`, the tagged `primaryComponentMap`
-- applied to a known map.
@[implicit_reducible]
noncomputable def coeffPrimaryComponentQMap (i : ℤ) :
    ↥(AddCommGroup.primaryComponent
        ↥(tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) i) p) →+
      ↥(AddCommGroup.primaryComponent ↥(tateProfinite (homRep A C) i) p) :=
  primaryComponentMap
    (tateProfiniteMap (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
      (qStar p hp A C) i).hom.toAddMonoidHom p

/-- **Surjectivity of `q_*` on `p`-primary components** (`i ≥ 1`).  Exactness at
`Ĥⁱ(Hom(A,C))` (`tateProfiniteLES_exact₂_pos_general`) gives
`Function.Exact q_* (coker q*)_*`; the target of the `p`-primary `(coker q*)_*` is
`primaryComponent (Ĥⁱ(coker q*)) p = ⊥`
(`cokerQStar_tate_primaryComponent_eq_bot`), so `q_*` is surjective on `p`-parts. -/
-- blueprint.tex dual:abstract (ii) Step 3 (coefficient `q_*` surjective on `p`-parts, i ≥ 1)
theorem coeffPrimaryComponentQMap_surjective [Module.Finite ℤ A] (hA : IsDiscrete A)
    (hC : IsDiscrete C) (i : ℤ) (hi : 1 ≤ i) :
    Function.Surjective (coeffPrimaryComponentQMap p hp A C i) := by
  -- the coefficient vanishing lemma needs the `hV2`-pinned finiteness on `A`
  have := homRep_finite_hV2 A
  have hSE : (homRepLayerBaseSES p hp A C).ShortExact := homRepLayerBaseSES_shortExact p hp A C
  have hd₁ : IsDiscrete (homRep (quotientByPrimeToPTorsion p hp A) C) :=
    isDiscrete_homRep_quotientByPrimeToPTorsion p hp A C hA hC
  have hd₂ : IsDiscrete (homRep A C) := isDiscrete_homRep_ambient A C hA hC
  have hd₃ : IsDiscrete (cokerQStar p hp A C) := isDiscrete_cokerQStar p hp A C hA hC
  -- `Function.Exact q_* (coker q*)_*` on the underlying additive groups.
  have hexact := exact_bridge' _ _ _
    (tateProfiniteLES_exact₂_pos_general (homRepLayerBaseSES p hp A C) hSE hd₁ hd₂ hd₃ i hi)
  -- Pass to `p`-primary components (source `Ĥⁱ(Hom(A ⧸ T_{p'}, C))` is torsion).
  have hpexact := exact_primaryComponentMap
    (isTorsion_tateProfinite_general (homRep (quotientByPrimeToPTorsion p hp A) C) hi) hp _ _ hexact
  -- The target `p`-primary component `primaryComponent (Ĥⁱ(coker q*)) p` is `⊥`.
  have hbot : AddCommGroup.primaryComponent
      ↥(tateProfinite (cokerQStar p hp A C) i) p = ⊥ :=
    cokerQStar_tate_primaryComponent_eq_bot p hp A C i
  have hbot' : AddCommGroup.primaryComponent
      ↥(tateProfinite (homRepLayerBaseSES p hp A C).X₃ i) p = ⊥ := hbot
  have : Subsingleton
      ↥(AddCommGroup.primaryComponent
        ↥(tateProfinite (homRepLayerBaseSES p hp A C).X₃ i) p) := by
    rw [hbot']; infer_instance
  exact surjective_of_exact_subsingleton_right' _ _ hpexact

-- Long proof (≈44 lines incl. comments), the three questions. Necessary? Yes: three independent
-- inputs (the killing integer of `Hom(T_{p'}, C)`, the `Rep`-section `s` of `q*` up to `n`, the
-- functoriality `s_* ∘ q*_* = n • id` on `Ĥⁱ`), plus three `let`s pinning `Rep.hV2` against the
-- `Module ℤ` diamond. Extracted: the group-theoretic final step is
-- `primaryComponentMap_injective_of_comp_eq_nsmul`, and the section is `repNSMulSection`. Not
-- suboptimal or circular: the section route avoids the Tate `0/1` seam the LES route would cross.
omit [TotallyDisconnectedSpace G] in
/-- **Injectivity of `q_*` on `p`-primary components** (`i ≥ 1`).  `coker q*` is
killed by an integer `n` prime to `p`, so `n • 𝟙_{Hom(A,C)}` factors through the
mono `q*`, giving a `Rep ℤ G`-section `s` with `q* ≫ s = n • 𝟙`.  By functoriality
of `tateProfiniteMap`, `s_* ∘ q*_* = n • id` on `Ĥⁱ` in every degree; restricting
to the `p`-primary component (where `n` prime to `p` acts injectively) shows
`q*_*` injective on `p`-parts.  This route avoids the Tate `0/1` seam entirely, so
it covers the boundary case `i = 1` uniformly with `i ≥ 2`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (coefficient `q_*` injective on `p`-parts, i ≥ 1)
theorem coeffPrimaryComponentQMap_injective [Module.Finite ℤ A] (hA : IsDiscrete A)
    (hC : IsDiscrete C) (i : ℤ) (hi : 1 ≤ i) :
    Function.Injective (coeffPrimaryComponentQMap p hp A C i) := by
  -- `hA hC hi` are kept from `port-source`'s statement; the section-route proof needs none.
  have _ := hA; have _ := hC; have _ := hi
  have := homRep_finite_hV2 A
  have : Fact p.Prime := ⟨hp⟩
  -- Pin `Rep.hV2` on the internal-hom carriers so `n • f` uses the same `Module ℤ`
  -- instance as `q*.hom.toLinearMap`/its range (tames the `Module ℤ` diamond).
  let : Module ℤ ↑(homRep A C) := (homRep A C).hV2
  let : Module ℤ ↑(homRep (quotientByPrimeToPTorsion p hp A) C) :=
    (homRep (quotientByPrimeToPTorsion p hp A) C).hV2
  let : Module ℤ ↑(homRep (primeToPTorsionSubrep p hp A) C) :=
    (homRep (primeToPTorsionSubrep p hp A) C).hV2
  -- `n` prime to `p` kills `Hom(T_{p'},C)`, so `n • f ∈ range q*` for all `f`.
  obtain ⟨n, _hn0, hnp, hkillT⟩ := homRepPrimeToPTorsion_killedBy p hp A C
  have hmem : ∀ f : ↑(homRep A C),
      n • f ∈ LinearMap.range (qStar p hp A C).hom.toLinearMap := by
    intro f
    have hz : (iStar p hp A C).hom.toLinearMap (n • f) = 0 := by
      rw [map_nsmul]; exact hkillT _
    exact (homRep_exact_qStar_iStar p hp A C _).mp hz
  -- The section `s` and the functorial composite `s_* ∘ q*_* = n • id` on `Ĥⁱ`.
  have hcomp := comp_repNSMulSection (qStar p hp A C) (qStar_injective p hp A C) n hmem
  have htate : tateProfiniteMap (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
        (qStar p hp A C) i
      ≫ tateProfiniteMap (homRep A C) (homRep (quotientByPrimeToPTorsion p hp A) C)
        (repNSMulSection (qStar p hp A C) (qStar_injective p hp A C) n hmem) i
      = n • 𝟙 (tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) i) := by
    rw [← tateProfiniteMap_comp, hcomp, tateProfiniteMap_nsmul]
  -- Read off the underlying additive composite `S (F x) = n • x`.
  have hcompadd : ∀ x : ↥(tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) i),
      (tateProfiniteMap (homRep A C) (homRep (quotientByPrimeToPTorsion p hp A) C)
          (repNSMulSection (qStar p hp A C) (qStar_injective p hp A C) n hmem) i).hom
        ((tateProfiniteMap (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
          (qStar p hp A C) i).hom x) = n • x := by
    intro x
    have hx := congrArg (fun m : tateProfinite (homRep (quotientByPrimeToPTorsion p hp A) C) i
        ⟶ _ => m.hom x) htate
    simpa using hx
  -- Injectivity on the `p`-primary component (`n` prime to `p`).
  exact primaryComponentMap_injective_of_comp_eq_nsmul p
    (tateProfiniteMap (homRep (quotientByPrimeToPTorsion p hp A) C) (homRep A C)
      (qStar p hp A C) i).hom.toAddMonoidHom
    (tateProfiniteMap (homRep A C) (homRep (quotientByPrimeToPTorsion p hp A) C)
      (repNSMulSection (qStar p hp A C) (qStar_injective p hp A C) n hmem) i).hom.toAddMonoidHom
    hnp hcompadd

/-- **The coefficient-side `p`-primary isomorphism via `q*`, discrete regime
`i ≥ 1`.**  For a finitely generated discrete `A : Rep ℤ G`, a coefficient rep `C`,
and a prime `p`, the pullback `q* : Hom(A ⧸ T_{p'}, C) ⟶ Hom(A,C)` induces a
`p`-primary isomorphism
`Ĥⁱ(G, Hom(A ⧸ T_{p'}, C))(p) ≃+ Ĥⁱ(G, Hom(A,C))(p)` in every degree `i ≥ 1`.
Packaged as an `AddEquiv` from the bijective `primaryComponentMap q_*` via
`AddEquiv.ofBijective`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (coefficient-side p-primary iso via q*, disc. regime i≥1)
noncomputable def coeffPPrimaryIsoDisc [Module.Finite ℤ A] (hA : IsDiscrete A)
    (hC : IsDiscrete C) (i : ℤ) (hi : 1 ≤ i) :
    AddCommGroup.primaryComponent (TateDisc (homRep (quotientByPrimeToPTorsion p hp A) C) i) p ≃+
      AddCommGroup.primaryComponent (TateDisc (homRep A C) i) p :=
  AddEquiv.ofBijective (coeffPrimaryComponentQMap p hp A C i)
    ⟨coeffPrimaryComponentQMap_injective p hp A C hA hC i hi,
     coeffPrimaryComponentQMap_surjective p hp A C hA hC i hi⟩

end IsoDisc

end CFT.Duality
