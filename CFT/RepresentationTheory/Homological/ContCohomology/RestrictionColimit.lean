/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.RestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideColimit


/-!
# Part 7: `res^G_H` is the colimit of finite-layer restrictions

(`profinite-cohom:functor-limit` clause (b), step 3)

This module packages the per-layer restriction content and the two finite-layer
colimit identifications into the precise assertion of clause (b) of
`blueprint.tex \label{profinite-cohom:functor-limit}`:

> under `Hⁿ(G,A) = varinjlim_U Hⁿ(G/U, A^U)` and
> `Hⁿ(H,A) = varinjlim_U Hⁿ(H/(H∩U), A^{H∩U})`, restriction `res^G_H` is the
> colimit over `U` of the finite-layer restrictions `layerRes A H U n`.

The ingredients are already on `main`:

* `finiteLayerCocone A n` / `isColimit_finiteLayerCocone` — the `G`-side colimit
  `Hⁿ(G,A) = varinjlim_U Hⁿ(G/U, A^U)` (clause (a), `Colimit.lean`).
* `isColimit_whisker_finiteLayerCocone` — the `H`-side colimit reindexed along
  `U ↦ H∩U` (`profinite-cohom-1-3-2-1-1`, `HSideColimit.lean`).
* `layerResNatTrans A H n : finiteLayerSystem A n ⟶ reindexedResSystem A H n` —
  the natural transformation assembled from the `layerRes A H U n`
  (`profinite-cohom-1-3-2-1-2`, `RestrictionLimit.lean`).
* `layerRes_comp_canonicalInf` — the load-bearing cocone-morphism squares
  (`RestrictionLimit.lean`).

## Main results

* `ContinuousCohomology.isColimitMap_layerResNatTrans_eq_res` — the
  characterisation: for any colimit witness `hcolG` of the `G`-side finite-layer
  cocone, the induced map on colimits `IsColimit.map hcolG _ (layerResNatTrans …)`
  from `Hⁿ(G,A)` to the `H`-side cocone equals `res^G_H`. This is clause (b),
  stated so that it is `sorry`-free (it does not depend on the still-open
  `isColimit_finiteLayerCocone` proof).
The packaged form (plugging in the two colimit identifications) has been
deferred: those identifications were re-based onto **continuous** cohomology
(`profinite-cohom-1-2-2`), so the packaged statement needs a *continuous*
finite-layer restriction natural transformation; see `profinite-cohom-1-3-2-1-3-1`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology

namespace ContinuousCohomology

universe u

section

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Clause (b), colimit characterisation of restriction** (core form).
For any colimit witness `hcolG` of the `G`-side finite-layer cocone
`finiteLayerCocone A n`, the map on colimits induced by the restriction natural
transformation `layerResNatTrans A H n` — from `Hⁿ(G,A)` into the `H`-side
finite-layer cocone whose apex is `Hⁿ(H, A)` — is exactly `res^G_H`.

This is the precise assertion of clause (b): `res^G_H = varinjlim_U layerRes`.
The proof uses that the `G`-side colimit coprojections `canonicalInf A U n` are
jointly epic (`hcolG.hom_ext`) together with the cocone-morphism squares
`layerRes_comp_canonicalInf`. The statement is `sorry`-free — it does not depend
on the still-open colimit proof `isColimit_finiteLayerCocone`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (res is the colimit of layer res)
theorem isColimitMap_layerResNatTrans_eq_res (n : ℕ)
    (hcolG : IsColimit (finiteLayerCoconeDiscrete A n)) :
    IsColimit.map hcolG
        ((finiteLayerCoconeDiscrete (Rep.res H.subtype A) n).whisker (restrictionIndexFunctor H))
        (layerResNatTrans A H n)
      = TateCohomology.res A H n := by
  refine hcolG.hom_ext (fun U => ?_)
  rw [IsColimit.ι_map]
  -- LHS: `(layerResNatTrans A H n).app U ≫ (whisker cocone).ι.app U`
  --    = `layerRes A H U.unop n ≫ canonicalInf (Rep.res H.subtype A) (U.unop ∩ H) n`.
  -- RHS: `(finiteLayerCoconeDiscrete A n).ι.app U ≫ res`
  --    = `canonicalInf A U.unop n ≫ res A H n`.
  -- These agree by the load-bearing square `layerRes_comp_canonicalInf`.
  simp only [finiteLayerCoconeDiscrete_ι_app, Cocone.whisker_ι]
  change layerRes A H (U.unop : Subgroup G) n
      ≫ canonicalInf (Rep.res H.subtype A) ((U.unop : Subgroup G).subgroupOf H) n
    = canonicalInf A (U.unop : Subgroup G) n ≫ TateCohomology.res A H n
  exact layerRes_comp_canonicalInf (A := A) (H := H) (U := (U.unop : Subgroup G)) n

-- blueprint.tex profinite-cohom:functor-limit (b) (packaged form) — DEFERRED.
-- The previous packaged statement `res_eq_isColimitMap_layerRes` plugged the two
-- finite-layer colimit *identifications* into `isColimitMap_layerResNatTrans_eq_res`.
-- Those identifications (`isColimit_finiteLayerCocone` / `isColimit_whisker_
-- finiteLayerCocone`) have since been re-based onto **continuous** cohomology
-- (`profinite-cohom-1-2-2`): the blueprint's `Hⁿ(G,A)` for a profinite `G` is
-- continuous cohomology, and the discrete/abstract-group colimit identification is
-- false (see the `ẑ/(ℚ/ℤ)` counterexample). Re-stating the packaged form therefore
-- requires the *continuous* finite-layer restriction natural transformation (a
-- continuous analogue of `layerResNatTrans`), which does not exist yet. It is
-- deferred to `profinite-cohom-1-3-2-1-3-1`.
--
-- The mathematical content of clause (b) — that restriction *is* the map on
-- colimits induced by the finite-layer restrictions — is retained above in the
-- hypothesis-guarded, `sorry`-free `isColimitMap_layerResNatTrans_eq_res`, which
-- asserts no (false) colimit identification.

end

end ContinuousCohomology
