/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESDefs

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LevelCompact

public import CFT.RepresentationTheory.Homological.ContCohomology.TatePositiveExact


/-!
# Positive-range connecting map of the level-compact Tate LES, general `k`

`\label{cf:tate-les-lc}`(ii) and `\label{profinite-cohom:tate-les}` (`i ≥ 1`).

For `n ≥ 1`, `tateProfinite A n = Hⁿ(G, A)` is the *continuous* cohomology of the
discrete `G`-module `A` (`tateProfinite_of_pos` / `profinite-cohom:colim`).  Its
positive range therefore coincides with the ordinary profinite (continuous)
group-cohomology long exact sequence of the short exact sequence
`0 → A' →ⁱ A →ʲ A'' → 0` of level-compact — hence discrete (`cf:level-compact`) —
`G`-modules.  We build the positive connecting map by

* identifying each Tate endpoint with a forgotten continuous-cohomology group via
  `tateProfiniteForgottenContIso` (`CFT/ProfiniteCohomology/TatePositiveExact.lean`),
  the general-`k` colimit bridge that needs only `IsDiscrete`; and
* transporting the continuous-cochain connecting map
  `ContinuousCohomology.δ` (`ContinuousDimensionShiftLES.lean`) — whose
  surjectivity-on-the-right rests on lifting locally constant cochains valued in
  the *discrete* module `A'' `, **not** on any invariants-column surjectivity —
  across those endpoint isomorphisms.

This is the finiteness-free replacement for the `Rep ℤ G`, single-trivializing-`U₀`
positive template (`tateProfiniteδPos` / `finiteLayerConnectingNatTrans` in
`CFT/ProfiniteCohomology/TateLES.lean`), which does not apply in the two-sided
level-compact setting (level-compact modules are not finitely generated, so no
single `U₀` trivialises all three and the per-layer fixed-point sequence
`0 → (A')^U → A^U → (A'')^U → 0` is only left exact — blueprint
`cf:tate-les-lc`(ii) explicitly avoids the invariants columns).

## Discreteness of `k`

The positive-range machinery (`TatePositiveExact.lean`, `Colimit.lean`,
`ContinuousDimensionShiftLES.lean`) lives under `[TopologicalSpace k]
[DiscreteTopology k]`.  As documented there, this is no mathematical restriction:
every coefficient ring carries its discrete topology, and the consumer supplies
it by `letI : TopologicalSpace k := ⊥; haveI : DiscreteTopology k := ⟨rfl⟩`.  The
Tate objects `tateProfinite _ _` and the coefficient maps `tateLESMapι`,
`tateLESMapj` do not depend on any topology on `k`, so the resulting connecting
map and composite-zero certificates are statements about the topology-free
objects.

## Main results

* `tateδPosGen` — the positive connecting map `Θⁿ(G,A'') ⟶ Θⁿ⁺¹(G,A')` for
  `n ≥ 1`, as genuine data (no `sorry`, no `Classical.choice`).
* `tateLESMapj_comp_tateδPosGen` — `tateLESMapj … n ≫ tateδPosGen … n = 0`.
* `tateδPosGen_comp_tateLESMapι` — `tateδPosGen … n ≫ tateLESMapι … (n+1) = 0`.

-- blueprint.tex cf:tate-les-lc (ii) / profinite-cohom:tate-les (i ≥ 1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

variable {A' A A'' : Rep k G} (i : A' ⟶ A) (j : A ⟶ A'') (hij : i ≫ j = 0)
  (hA' : IsLevelCompact A') (hA : IsLevelCompact A) (hA'' : IsLevelCompact A'')
  (hSE : (ShortComplex.mk i j hij).ShortExact)

/-- **Positive-range connecting map of the level-compact Tate LES**
(blueprint `cf:tate-les-lc`(ii) / `profinite-cohom:tate-les`, `n ≥ 1`).

`Θⁿ(G,A'') ⟶ Θⁿ⁺¹(G,A')` for `n ≥ 1`, built as genuine data: the endpoint
identification `tateProfinite A'' n ≅ Hⁿ_cont(G,A'')`, followed by the
continuous-cochain connecting map `δ` of the short exact sequence
`0 → A' → A → A'' → 0` of discrete modules, followed by the endpoint
identification `Hⁿ⁺¹_cont(G,A') ≅ tateProfinite A' (n+1)`.  No `sorry` and no
`Classical.choice` appear in the map. -/
-- blueprint.tex cf:tate-les-lc (ii) / profinite-cohom:tate-les (positive connecting map, general k)
@[implicit_reducible]
noncomputable def tateδPosGen (n : ℤ) (hn : 1 ≤ n) :
    tateProfinite A'' n ⟶ tateProfinite A' (n + 1) :=
  (tateProfiniteForgottenContIso A'' hA''.isDiscrete n hn).hom ≫
    ContinuousCohomology.δ hSE hA.isDiscrete n.toNat (n + 1).toNat (by omega) ≫
    (tateProfiniteForgottenContIso A' hA'.isDiscrete (n + 1) (by omega)).inv

/-- **Composite-zero at `A''`.** `Θⁿ(G,A) → Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A')` is zero:
after transporting `tateLESMapj = tateProfiniteMap … j` across the endpoint
bridge, this is the LES composite `Hⁿ(g) ≫ δ = 0`
(`ShortComplex.ShortExact.comp_δ`). -/
-- blueprint.tex cf:tate-les-lc (ii) (composite `j ≫ δ` vanishes)
theorem tateLESMapj_comp_tateδPosGen (n : ℤ) (hn : 1 ≤ n) :
    tateLESMapj A A'' j n ≫ tateδPosGen i j hij hA' hA hA'' hSE n hn = 0 := by
  have hSEc := map_forgottenContCochainComplex_shortExact hSE hA.isDiscrete
  have nat := tateProfiniteForgottenContIso_naturality A A'' hA.isDiscrete hA''.isDiscrete j n hn
  -- `(forgottenContCohomologyFunctor n.toNat).map j ≫ δ = 0` (LES composite `H(g) ≫ δ`).
  have h0 : (forgottenContCohomologyFunctor (k := k) (H := G) n.toNat).map j ≫
        ContinuousCohomology.δ hSE hA.isDiscrete n.toNat (n + 1).toNat (by omega) = 0 :=
    hSEc.comp_δ n.toNat (n + 1).toNat (show n.toNat + 1 = (n + 1).toNat by omega)
  rw [tateLESMapj, tateδPosGen, ← Category.assoc, nat, Category.assoc,
    ← Category.assoc ((forgottenContCohomologyFunctor (k := k) (H := G) n.toNat).map j),
    h0, zero_comp, comp_zero]

/-- **Composite-zero at `A'`.** `Θⁿ(G,A'') →ᵟ Θⁿ⁺¹(G,A') → Θⁿ⁺¹(G,A)` is zero:
after transporting `tateLESMapι = tateProfiniteMap … i` across the endpoint
bridge, this is the LES composite `δ ≫ Hⁿ⁺¹(f) = 0`
(`ShortComplex.ShortExact.δ_comp`). -/
-- blueprint.tex cf:tate-les-lc (ii) (composite `δ ≫ i` vanishes)
theorem tateδPosGen_comp_tateLESMapι (n : ℤ) (hn : 1 ≤ n) :
    tateδPosGen i j hij hA' hA hA'' hSE n hn ≫ tateLESMapι A' A i (n + 1) = 0 := by
  have hSEc := map_forgottenContCochainComplex_shortExact hSE hA.isDiscrete
  have nat := tateProfiniteForgottenContIso_naturality A' A hA'.isDiscrete hA.isDiscrete i (n + 1)
    (by omega)
  -- `δ ≫ (forgottenContCohomologyFunctor (n+1).toNat).map i = 0` (LES composite `δ ≫ H(f)`).
  have h0 : ContinuousCohomology.δ hSE hA.isDiscrete n.toNat (n + 1).toNat (by omega) ≫
        (forgottenContCohomologyFunctor (k := k) (H := G) (n + 1).toNat).map i = 0 :=
    hSEc.δ_comp n.toNat (n + 1).toNat (show n.toNat + 1 = (n + 1).toNat by omega)
  -- Move the endpoint inverse past the coefficient map: `iso_A'.inv ≫ H(f) map = H(f) ≫ iso_A.inv`.
  have nat' :
      (tateProfiniteForgottenContIso A' hA'.isDiscrete (n + 1) (by omega)).inv ≫
          tateProfiniteMap A' A i (n + 1) =
        (forgottenContCohomologyFunctor (k := k) (H := G) (n + 1).toNat).map i ≫
          (tateProfiniteForgottenContIso A hA.isDiscrete (n + 1) (by omega)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← nat, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [tateLESMapι, tateδPosGen, Category.assoc, Category.assoc, nat',
    ← Category.assoc (ContinuousCohomology.δ hSE hA.isDiscrete n.toNat (n + 1).toNat (by omega)),
    h0, zero_comp, comp_zero]

end ClassFieldTheory
