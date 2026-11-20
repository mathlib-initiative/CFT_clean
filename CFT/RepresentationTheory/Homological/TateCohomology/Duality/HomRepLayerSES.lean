/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRepPrimeToPTorsion

public import CFT.RepresentationTheory.Homological.ContCohomology.InvariantsLeftExact

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerShortExact


/-!
# Part 10: the `U`-fixed-point layer short exact sequence and `Q_U` killed by `n`

Setup rung of the abstract duality theorem (blueprint.tex `\label{dual:abstract}`
(ii) Step 3, lines ~8560–8574).  Building on `CFT/Duality/HomRepPrimeToPTorsion.lean`
(the `Rep ℤ G` map `q* : Hom(A ⧸ T_{p'}, C) ⟶ Hom(A, C)`, its cokernel
`coker q*` killed by a prime-to-`p` integer `n`), this module packages the
per-open-normal-subgroup layer plumbing that the `p`-primary LES core
(`dual-5-1-2-3-2-2`) consumes.

## Main declarations (namespace `TateCohomology`)

* `TateCohomology.homRepLayerBaseSES` / `homRepLayerBaseSES_shortExact` — the
  `Rep ℤ G` short exact sequence
  `0 → Hom(A/T_{p'},C) →^{q*} Hom(A,C) →^{cokerQStarMk} coker q* → 0`.
* `TateCohomology.qStarU U` — `q*^U := (quotientToInvariantsFunctor U).map q*`, the
  induced `Rep ℤ (G ⧸ U)` map `Hom(A/T_{p'},C)^U ⟶ Hom(A,C)^U`.
* `TateCohomology.layerQ U` — the honest cokernel `Q_U := coker(q*^U)` in
  `Rep ℤ (G ⧸ U)`.
* `TateCohomology.homRepLayerSES` / `homRepLayerSES_shortExact` — the `G/U`-layer
  short exact sequence `0 → Hom(A/T_{p'},C)^U →^{q*^U} Hom(A,C)^U → Q_U → 0`,
  short exact by construction (the cokernel sequence of the mono `q*^U`).
* `TateCohomology.layerQ_exists_killedBy` — `Q_U` is killed by the same prime-to-`p`
  integer `n` as `coker q*`.

## Reuse

* Left-exactness of `(·)^U` (mono preservation) from
  `CFT/ProfiniteCohomology/InvariantsLeftExact.lean`
  (`quotientToInvariantsFunctor_map_mono`).
* The `Rep ℤ G` cokernel-of-a-mono short exact sequence from Mathlib
  (`ShortComplex.cokernelSequence` / `cokernelSequence_exact`); `Rep` is abelian.

`Q_U` is defined as the *honest* cokernel of `q*^U` (so the layer sequence is
short exact by construction), **not** as `(coker q*)^U`: right-exactness of
`(·)^U` fails, so `(coker q*)^U` would break short-exactness on the right.  The
`Q_U` killed-by-`n` bound is proved by the direct argument (lifting an
`n`-multiple through `q*` and transporting `U`-fixedness across the equivariant
injective `q*`), avoiding the deferred `coker q* ↪ Hom(T_{p'},C)` `Rep` morphism
(ℤ-module diamond).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep Representation ContinuousCohomology

namespace TateCohomology

universe u

section BaseSES

variable {G : Type} [Group G] (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

/-- The composite `q* ≫ cokerQStarMk` is zero (`range q* = qStarRange = ker mkQ`). -/
theorem qStar_comp_cokerQStarMk_eq_zero :
    qStar p hp A C ≫ cokerQStarMk p hp A C = 0 := by
  -- Prove the morphism vanishes through the faithful `forget₂` to `ModuleCat ℤ`
  -- (staying at the `.hom.toLinearMap` level dodges the `Module ℤ` diamond that
  -- breaks `Rep.hom_ext`/`IntertwiningMap.ext` under the pinned `Rep.hV2`).
  apply (forget₂ (Rep ℤ G) (ModuleCat ℤ)).map_injective
  rw [Functor.map_comp, Functor.map_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩

/-- **The base `Rep ℤ G` short exact sequence**
`0 → Hom(A/T_{p'},C) →^{q*} Hom(A,C) →^{cokerQStarMk} coker q* → 0`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (SES `0 → Hom(A/T)C → Hom(A,C) → coker q* → 0`)
@[implicit_reducible]
noncomputable def homRepLayerBaseSES : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (qStar p hp A C) (cokerQStarMk p hp A C)
    (qStar_comp_cokerQStarMk_eq_zero p hp A C)

/-- **The base sequence is short exact.** Mono of `q*` (`qStar_mono`), epi of the
quotient projection, exact at the middle since `ker mkQ = qStarRange = range q*`
(definitional). -/
-- blueprint.tex dual:abstract (ii) Step 3 (base SES short exact)
theorem homRepLayerBaseSES_shortExact :
    (homRepLayerBaseSES p hp A C).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply Functor.reflects_exact_of_faithful (forget₂ (Rep ℤ G) (ModuleCat ℤ))
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    have hex : Function.Exact (qStar p hp A C).hom.toLinearMap
        (qStarRange p hp A C).mkQ := by
      intro w
      refine ⟨fun hw => ?_, ?_⟩
      · obtain ⟨g0, hg0⟩ := (Submodule.Quotient.mk_eq_zero _).mp hw
        exact ⟨g0, hg0⟩
      · rintro ⟨g0, hg0⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨g0, hg0⟩
    exact hex
  · exact qStar_mono p hp A C
  · rw [Rep.epi_iff_surjective]
    exact (qStarRange p hp A C).mkQ_surjective

end BaseSES

section Layer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable (p : ℕ) (hp : p.Prime) (A C : Rep ℤ G)

/-- **`q*^U`.** The `Rep ℤ (G ⧸ U)` map `Hom(A/T_{p'},C)^U ⟶ Hom(A,C)^U` induced by
`q*` on `U`-fixed points. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q*` on the `U`-fixed-point layer)
@[implicit_reducible]
noncomputable def qStarU (U : OpenNormalSubgroup G) :
    (Rep.quotientToInvariantsFunctor (k := ℤ) (U : Subgroup G)).obj
        (homRep (quotientByPrimeToPTorsion p hp A) C) ⟶
      (Rep.quotientToInvariantsFunctor (k := ℤ) (U : Subgroup G)).obj (homRep A C) :=
  (Rep.quotientToInvariantsFunctor (k := ℤ) (U : Subgroup G)).map (qStar p hp A C)

/-- `q*^U` is a monomorphism (invariants preserve monos). -/
-- blueprint.tex dual:abstract (ii) Step 3 (`q*^U` mono)
instance qStarU_mono (U : OpenNormalSubgroup G) : Mono (qStarU p hp A C U) := by
  have := qStar_mono p hp A C
  exact quotientToInvariantsFunctor_map_mono (qStar p hp A C) (U : Subgroup G)

/-- **`Q_U`** — the honest cokernel of `q*^U` in `Rep ℤ (G ⧸ U)`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (`Q_U` = coker of the layer map)
@[implicit_reducible]
noncomputable def layerQ (U : OpenNormalSubgroup G) : Rep ℤ (G ⧸ (U : Subgroup G)) :=
  cokernel (qStarU p hp A C U)

/-- **The `G/U`-layer short exact sequence**
`0 → Hom(A/T_{p'},C)^U →^{q*^U} Hom(A,C)^U → Q_U → 0`, the cokernel sequence of the
mono `q*^U`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (U-fixed-point layer SES)
@[implicit_reducible]
noncomputable def homRepLayerSES (U : OpenNormalSubgroup G) :
    ShortComplex (Rep ℤ (G ⧸ (U : Subgroup G))) :=
  ShortComplex.cokernelSequence (qStarU p hp A C U)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **The layer sequence is short exact** (kernel/cokernel sequence of a mono). -/
-- blueprint.tex dual:abstract (ii) Step 3 (layer SES short exact)
theorem homRepLayerSES_shortExact (U : OpenNormalSubgroup G) :
    (homRepLayerSES p hp A C U).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact ShortComplex.cokernelSequence_exact (qStarU p hp A C U)
  · exact (inferInstance : Mono (qStarU p hp A C U))
  · exact (inferInstance : Epi (cokernel.π (qStarU p hp A C U)))

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The underlying value of `q*^U` is `q*` applied to the underlying value: an
element of `Hom(A/T_{p'},C)^U` is a `U`-fixed vector, and `q*^U` acts by `q*`. -/
theorem qStarU_hom_val (U : OpenNormalSubgroup G)
    (z : (Rep.quotientToInvariantsFunctor (k := ℤ) (U : Subgroup G)).obj
        (homRep (quotientByPrimeToPTorsion p hp A) C)) :
    ((qStarU p hp A C U).hom z).val = (qStar p hp A C).hom z.val :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`Q_U` is killed by `n`.**  Same prime-to-`p` integer `n` as `coker q*`
(`cokerQStar_exists_killedBy`).  For `[f] ∈ Q_U` with `f ∈ Hom(A,C)^U`, `n • f`
lies in `range q*` (as `coker q*` is killed by `n`); write `n • f = q* g` with `g`
unique by injectivity; since `n • f` is `U`-fixed and `q*` is `U`-equivariant and
injective, `g` is `U`-fixed, so `n • f ∈ range q*^U` and `n • [f] = 0`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (Q_U killed by n prime to p)
theorem layerQ_exists_killedBy [Module.Finite ℤ A.V] (U : OpenNormalSubgroup G) :
    ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ∀ x : layerQ p hp A C U, n • x = 0 := by
  -- Length (48 lines, a third comments): an element chase, necessary as written. The general
  -- lemma to extract would be "the cokernel of `F.map f` for an injective equivariant `f` with
  -- `n`-killed cokernel is `n`-killed" for `F = quotientToInvariantsFunctor`; no second consumer
  -- yet, so not extracted. Strategy direct, not circular.
  obtain ⟨n, hn0, hnp, hkill⟩ := cokerQStar_exists_killedBy p hp A C
  refine ⟨n, hn0, hnp, fun x => ?_⟩
  -- Surjectivity of the cokernel projection: `x = π y`.
  obtain ⟨y, rfl⟩ :=
    (Rep.epi_iff_surjective (cokernel.π (qStarU p hp A C U))).mp inferInstance x
  -- Underlying vector `yv := y.1` and its `U`-invariance (`y.2`); `y` itself is
  -- kept folded so the `n • y` in the goal keeps its `(F.obj (Hom A C))` type.
  set yv : (homRep A C).V := y.val with hyv_def
  have hyfix : ∀ u : (U : Subgroup G), (homRep A C).ρ (u : G) yv = yv :=
    fun u => y.property u
  -- `n • yv ∈ range q*` because `coker q*` is killed by `n`.
  have hmem : n • yv ∈ qStarRange p hp A C := by
    have h0 : (n • (Submodule.Quotient.mk yv : cokerQStar p hp A C)) = 0 := hkill _
    rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  obtain ⟨g, hg⟩ := hmem
  -- `g` is `U`-fixed: `q*` is `U`-equivariant injective and `n • yv` is fixed.
  have hg_inv : g ∈ Representation.invariants
      ((homRep (quotientByPrimeToPTorsion p hp A) C).ρ.comp (U : Subgroup G).subtype) := by
    intro u
    apply qStar_injective p hp A C
    have hcomm := hom_comm_apply (qStar p hp A C) (u : G) g
    -- `qStar.hom (ρ u g) = ρ u (qStar.hom g) = ρ u (n • yv) = n • yv = qStar.hom g`.
    calc (qStar p hp A C).hom.toLinearMap
            ((homRep (quotientByPrimeToPTorsion p hp A) C).ρ (u : G) g)
          = (homRep A C).ρ (u : G) ((qStar p hp A C).hom.toLinearMap g) := hcomm
        _ = (homRep A C).ρ (u : G) (n • yv) := by rw [hg]
        _ = n • ((homRep A C).ρ (u : G) yv) := by rw [map_nsmul]
        _ = n • yv := by rw [hyfix u]
        _ = (qStar p hp A C).hom.toLinearMap g := hg.symm
  -- Package `g` as `z : Hom(A/T_{p'},C)^U` with `q*^U z = n • y`.
  set z : (Rep.quotientToInvariantsFunctor (k := ℤ) (U : Subgroup G)).obj
      (homRep (quotientByPrimeToPTorsion p hp A) C) := ⟨g, hg_inv⟩ with hz
  have hzeq : (qStarU p hp A C U).hom z = n • y := by
    apply Subtype.ext
    have hl : ((qStarU p hp A C U).hom z).val = (qStar p hp A C).hom.toLinearMap g :=
      qStarU_hom_val p hp A C U z
    have hr : (n • y).val = n • yv := by
      rw [hyv_def]
      exact AddSubmonoidClass.coe_nsmul y n
    rw [hl, hr, hg]
  -- `π (n • y) = π (q*^U z) = 0`, hence `n • (π y) = 0`.
  have key : (cokernel.π (qStarU p hp A C U)).hom.toLinearMap (n • y) = 0 := by
    rw [← hzeq]
    simp
  rw [map_nsmul] at key
  exact key

end Layer

end TateCohomology
