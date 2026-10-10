/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimeToPTorsion

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimeToPTorsionVanish

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual


/-!
# Part 10: the `p`-part of `Ĥ*(G, T_{p'})` vanishes (Step 3 of `dual:abstract`)

This module carries out Step 3 of the abstract duality theorem
(blueprint.tex `\label{dual:abstract}` (ii) Step 3, lines ~8531–8541): the
`T_{p'}`-terms of the Tate long exact sequence,

  `Ĥʲ(G, T_{p'})`,

have trivial `p`-part, so `q_*` induces `p`-primary isomorphisms
`Ĥ²⁻ⁱ(G,A)(p) ≅ Ĥ²⁻ⁱ(G, A ⧸ T_{p'})(p)`.

The argument has two halves:

* **Functoriality of `n • 𝟙`.**  The prime-to-`p` torsion module `T_{p'}` is
  killed by an integer `n` prime to `p` (`primeToPTorsion_exists_killedBy`,
  `CFT/Duality/PrimeToPTorsion.lean`), so `n • 𝟙 : T_{p'} ⟶ T_{p'}` is the zero
  morphism in `Rep ℤ G`.  Applying the (additive) profinite Tate functor
  `tateProfiniteMap` and using that it preserves the scalar `n • 𝟙`
  (`tateProfiniteMap_nsmul`, proved here), the induced map `n • 𝟙` on
  `Ĥʲ(G,T_{p'})` is therefore `0`; i.e. `Ĥʲ(G,T_{p'})` is killed by `n`.

* **Vanishing of the `p`-part.**  Feeding `killed by n prime to p` into the
  purely group-theoretic helpers `abelianProfinitePSylow_eq_bot_of_killedBy` /
  `primaryComponent_eq_bot_of_killedBy` (`CFT/Duality/PrimeToPTorsionVanish.lean`)
  gives, for every degree `j`,
  * `abelianProfinitePSylow p ↥(tateProfinite (T_{p'}) j) = ⊥` (the `j ≤ 0`,
    profinite regime), and
  * `AddCommGroup.primaryComponent (TateDisc (T_{p'}) j) p = ⊥` (the `j ≥ 1`,
    discrete-torsion regime).

## Reuse

* `tateProfiniteMap` / `tateProfiniteMap_id` / `tateProfiniteMap_zero_all`
  (`CFT/ProfiniteCohomology/TateFunctor.lean`) — coefficient functoriality of the
  profinite Tate object and the functor laws we build `tateProfiniteMap_nsmul` on.
* `primeToPTorsionSubrep` / `primeToPTorsion_exists_killedBy`
  (`CFT/Duality/PrimeToPTorsion.lean`).
* `abelianProfinitePSylow_eq_bot_of_killedBy` /
  `primaryComponent_eq_bot_of_killedBy`
  (`CFT/Duality/PrimeToPTorsionVanish.lean`).
* `TateDisc` (`CFT/Duality/TopologicalDual.lean`) — the discrete incarnation
  `↥(tateProfinite M j)` used in degrees `≥ 1`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology

namespace TateCohomology

universe u

-- (The source boosted `Rep.hV2` with a file-level `attribute [local instance 100000]`;
-- PORT_STANDARD.md rule 1 forbids file-level attributes. Since Mathlib #44219 `Rep.hV2`
-- already outranks `AddCommGroup.toIntModule` (TechDebt.md §C17, "the `Rep ℤ` diamond").)

section LimColimNsmul

variable {J : Type*} [Category J] {C : Type*} [Category C] [Preadditive C]

/-- **`limMap` preserves the scalar endomorphism `n • 𝟙`.** In a preadditive
category with the relevant limits, the induced map of the natural transformation
`n • 𝟙 F` is `n • 𝟙 (limit F)`. Proved by the universal property: post-composing
with each limit projection `π j` turns both sides into `n • π j`. -/
theorem limMap_nsmul_id {F : J ⥤ C} [HasLimit F] (n : ℕ) :
    limMap (n • 𝟙 F) = n • 𝟙 (limit F) := by
  apply limit.hom_ext
  intro j
  rw [limMap_π, NatTrans.app_nsmul, NatTrans.id_app, Preadditive.nsmul_comp,
    Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

/-- **`colimMap` preserves the scalar endomorphism `n • 𝟙`.** Dual of
`limMap_nsmul_id`, via the colimit injections `ι j`. -/
theorem colimMap_nsmul_id {F : J ⥤ C} [HasColimit F] (n : ℕ) :
    colimMap (n • 𝟙 F) = n • 𝟙 (colimit F) := by
  apply colimit.hom_ext
  intro j
  rw [ι_colimMap, NatTrans.app_nsmul, NatTrans.id_app, Preadditive.nsmul_comp,
    Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

end LimColimNsmul

section TateNsmul

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **The layer coefficient map preserves `n • 𝟙`.** Additivity of the
coefficient functor `quotientToInvariantsFunctor` sends `n • 𝟙 A` on `A^U` to
`n • 𝟙 (A^U)`. -/
theorem fixedRepMap_nsmul_id (M : Rep k G) (n : ℕ) (U : Subgroup G) [U.Normal] :
    fixedRepMap M M (n • 𝟙 M) U = n • 𝟙 (Rep.quotientToInvariants M U) := by
  have : (Rep.quotientToInvariantsFunctor (k := k) U).Additive :=
    ⟨fun {_ _ _ _} => rfl⟩
  rw [fixedRepMap, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

omit [TotallyDisconnectedSpace G] in
/-- **`tateProfiniteMap` preserves the scalar endomorphism `n • 𝟙`.** For a
discrete `G`-module `M`, the profinite Tate functoriality carries `n • 𝟙 M` to
`n • 𝟙` on `Ĥʲ(G,M)`.  This is additivity of the Tate functor: on each layer the
finite-group Tate functor `tateCohomologyFunctor` and the coefficient functor
`quotientToInvariantsFunctor` are additive, so send `n • 𝟙` to `n • 𝟙`, and
`limMap`/`colimMap` preserve `n • 𝟙` (`limMap_nsmul_id`/`colimMap_nsmul_id`). -/
-- blueprint.tex profinite-cohom:tate-profinite (additivity: `Ĥⁱ(G, n • 𝟙) = n • 𝟙`)
theorem tateProfiniteMap_nsmul (M : Rep k G) (n : ℕ) (i : ℤ) :
    tateProfiniteMap M M (n • 𝟙 M) i = n • 𝟙 (tateProfinite M i) := by
  by_cases hi : i ≤ 0
  · rw [tateProfiniteMap_of_nonpos M M (n • 𝟙 M) i hi]
    have hnt : tateProfiniteDiagramNatTrans M M (n • 𝟙 M) i hi
        = n • 𝟙 (tateProfiniteDiagram M i hi) := by
      apply NatTrans.ext
      funext U
      have : (_root_.tateCohomologyFunctor (R := k)
          (G := G ⧸ (U : Subgroup G)) i).Additive := by
        unfold _root_.tateCohomologyFunctor
        infer_instance
      rw [tateProfiniteDiagramNatTrans_app, NatTrans.app_nsmul, NatTrans.id_app,
        fixedRepMap_nsmul_id, Functor.map_nsmul, CategoryTheory.Functor.map_id]
      rfl
    rw [hnt, limMap_nsmul_id]
    simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp,
      eqToHom_trans, eqToHom_refl]
  · rw [tateProfiniteMap_of_pos M M (n • 𝟙 M) i hi]
    have hnt : finiteLayerSystemNatTrans M M (n • 𝟙 M) i.toNat
        = n • 𝟙 (finiteLayerSystem M i.toNat) := by
      apply NatTrans.ext
      funext U
      have : (groupCohomology.functor k (G ⧸ (U.unop : Subgroup G)) i.toNat).Additive := by
        infer_instance
      rw [finiteLayerSystemNatTrans_app, NatTrans.app_nsmul, NatTrans.id_app,
        fixedRepMap_nsmul_id, Functor.map_nsmul, CategoryTheory.Functor.map_id]
      rfl
    rw [hnt, colimMap_nsmul_id]
    simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp,
      eqToHom_trans, eqToHom_refl]

omit [TotallyDisconnectedSpace G] in
/-- **A discrete `G`-module killed by `n` has Tate groups killed by `n`.** If
`n • x = 0` for every `x : M.V`, then `n • 𝟙 M = 0` in `Rep k G`, so its Tate
image `n • 𝟙` on `Ĥʲ(G,M)` is `0`; i.e. `n • ξ = 0` for every Tate class `ξ`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (Ĥ*(G,T_{p'}) killed by n)
theorem tateProfinite_nsmul_eq_zero_of_killedBy (M : Rep k G) {n : ℕ}
    (hkill : ∀ x : M.V, n • x = 0) (i : ℤ) (ξ : ↥(tateProfinite M i)) :
    n • ξ = 0 := by
  have hz : (n • 𝟙 M : M ⟶ M) = 0 := by
    apply Rep.hom_ext
    ext x
    change (n • 𝟙 M : M ⟶ M).hom x = (0 : M ⟶ M).hom x
    rw [Rep.nsmul_hom, Rep.hom_id, Representation.IntertwiningMap.coe_nsmul, Pi.smul_apply]
    simpa using hkill x
  have hmap : tateProfiniteMap M M (n • 𝟙 M) i = 0 := by
    rw [hz]; exact tateProfiniteMap_zero_all M M i
  rw [tateProfiniteMap_nsmul] at hmap
  have := congrArg (fun (f : tateProfinite M i ⟶ tateProfinite M i) => f.hom ξ) hmap
  simpa using this

end TateNsmul

section Vanishing

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **The Tate groups `Ĥʲ(G, T_{p'})` are killed by `n` (prime to `p`).** The
prime-to-`p` torsion module `T_{p'}` is killed by an integer `n` prime to `p`, so
by functoriality every Tate group `Ĥʲ(G, T_{p'})` is killed by `n` as well. -/
-- blueprint.tex dual:abstract (ii) Step 3 (T_{p'}-terms killed by n prime to p)
theorem primeToPTorsion_tate_killedBy (p : ℕ) (hp : p.Prime) (A : Rep ℤ G)
    [Module.Finite ℤ A.V] :
    ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧
      ∀ (j : ℤ) (ξ : ↥(tateProfinite (primeToPTorsionSubrep p hp A) j)), n • ξ = 0 := by
  obtain ⟨n, hn0, hnp, hkill⟩ := primeToPTorsion_exists_killedBy p hp A
  exact ⟨n, hn0, hnp, fun j ξ =>
    tateProfinite_nsmul_eq_zero_of_killedBy (primeToPTorsionSubrep p hp A) hkill j ξ⟩

omit [TotallyDisconnectedSpace G] in
/-- **The profinite `p`-Sylow of `Ĥʲ(G, T_{p'})` vanishes** (`j ≤ 0` regime).
`Ĥʲ(G, T_{p'})` is killed by `n` prime to `p`, so its profinite `p`-Sylow is
trivial (`abelianProfinitePSylow_eq_bot_of_killedBy`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (Ĥ*(G,T_{p'})(p) = 0, profinite p-Sylow half)
theorem primeToPTorsion_tate_abelianProfinitePSylow_eq_bot (p : ℕ) (hp : p.Prime)
    (A : Rep ℤ G) [Module.Finite ℤ A.V] (j : ℤ) :
    ClassFieldTheory.abelianProfinitePSylow p
        ↥(tateProfinite (primeToPTorsionSubrep p hp A) j) = ⊥ := by
  obtain ⟨n, hn0, hnp, hkill⟩ := primeToPTorsion_tate_killedBy p hp A
  exact abelianProfinitePSylow_eq_bot_of_killedBy hn0 hnp (hkill j)

omit [TotallyDisconnectedSpace G] in
/-- **The discrete `p`-primary component of `Ĥʲ(G, T_{p'})` vanishes** (`j ≥ 1`
regime).  Same input `killed by n prime to p`, fed through
`primaryComponent_eq_bot_of_killedBy`.  Stated on the discrete incarnation
`TateDisc _ j` (definitionally `↥(tateProfinite _ j)`). -/
-- blueprint.tex dual:abstract (ii) Step 3 (Ĥ*(G,T_{p'})(p) = 0, discrete p-primary half)
theorem primeToPTorsion_tate_primaryComponent_eq_bot (p : ℕ) (hp : p.Prime)
    (A : Rep ℤ G) [Module.Finite ℤ A.V] (j : ℤ) :
    AddCommGroup.primaryComponent (TateDisc (primeToPTorsionSubrep p hp A) j) p = ⊥ := by
  obtain ⟨n, hn0, hnp, hkill⟩ := primeToPTorsion_tate_killedBy p hp A
  exact primaryComponent_eq_bot_of_killedBy hp hn0 hnp (hkill j)

end Vanishing

end TateCohomology
