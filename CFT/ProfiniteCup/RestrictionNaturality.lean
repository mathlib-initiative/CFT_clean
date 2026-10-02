/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.Basic
import CFT.ProfiniteCohomology.TateRestriction

/-!
# Part 8: ι-restriction naturality for `tateProfiniteRes` (positive/colimit regime)

This module proves the finite-layer naturality lemma relating the level-`U`
coprojection `tateProfiniteι` (`CFT/ProfiniteCup/Basic.lean`) with the
positive-degree (colimit-regime) profinite restriction `tateProfiniteRes`
(`CFT/ProfiniteCohomology/TateRestriction.lean`), for an open subgroup
`H ≤ G` (`[CompactSpace H]`) and a degree `n ≥ 1`:

`tateProfiniteι X n hn U ≫ tateProfiniteRes X H n
  = layerRes X H (U : Subgroup G) n.toNat
    ≫ tateProfiniteι (Rep.res H.subtype X) n hn (restrictionONS H U)`.

This is the positive-degree half of clause (iii) of `prop:profinite-cup-compat`
(`blueprint.tex`), consumed by the assembly of `profiniteCup_compat_res`
(`profinite-cup-8-2`) for both the positive factor `B` and the target `C`.

## Reuse

`tateProfiniteResPos` (`TateRestrictionColimit.lean`) is
`eqToHom ≫ colimMap (layerResNatTrans X H n.toNat) ≫ (Functor.Final.colimitIso
(restrictionIndexFunctor H) _).hom ≫ eqToHom`, and `tateProfiniteι` is (up to
`eqToHom`) `colimit.ι (finiteLayerSystem X n.toNat) (op U)`. The proof is
`ι_colimMap` (Mathlib) followed by the finality-iso coprojection compatibility
`Functor.Final.ι_colimitIso_hom` (Mathlib), which sends
`colimit.ι (restrictionIndexFunctor H ⋙ finiteLayerSystem (res X) n.toNat) (op U)`
to `colimit.ι (finiteLayerSystem (res X) n.toNat)` at
`restrictionIndexFunctor.obj (op U) = op (restrictionONS H U)`, i.e. the H-side ι
at `restrictionONS H U`. No new definitions are introduced.
-/

open CategoryTheory CategoryTheory.Limits Rep
open CFT.ProfiniteCohomology

namespace CFT.ProfiniteCup

universe u

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **ι-restriction naturality (positive/colimit regime).** For a discrete
`G`-module `X`, an open subgroup `H ≤ G` (`[CompactSpace H]`), a degree `n ≥ 1`
(`hn : ¬ n ≤ 0`), and every open normal `U ⊴ G`, the level-`U` coprojection
`tateProfiniteι X n hn U` followed by the profinite restriction
`tateProfiniteRes X H n` factors as the finite-layer restriction
`layerRes X H (U : Subgroup G) n.toNat` followed by the H-side coprojection
`tateProfiniteι (Rep.res H.subtype X) n hn (restrictionONS H U)`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) / prop:profinite-cup-compat (iii)
--   (ι-res naturality, positive-degree colimit regime); reused by profinite-cup-8-2.
theorem tateProfiniteι_comp_tateProfiniteRes (X : Rep k G) (H : Subgroup G)
    [CompactSpace H] (n : ℤ) (hn : ¬ n ≤ 0) (U : OpenNormalSubgroup G) :
    tateProfiniteι X n hn U ≫ tateProfiniteRes X H n
      = layerRes X H (U : Subgroup G) n.toNat
        ≫ tateProfiniteι (Rep.res H.subtype X) n hn (restrictionONS H U) := by
  rw [tateProfiniteRes_of_pos X H n hn, tateProfiniteResPos]
  -- Fold the head coprojection `tateProfiniteι X n hn U` against the leading
  -- `eqToHom` of `tateProfiniteResPos` into the bare `colimit.ι`.
  have e1 : tateProfiniteι X n hn U ≫ eqToHom (tateProfinite_of_pos X n hn)
      = colimit.ι (finiteLayerSystem X n.toNat) (Opposite.op U) := by
    simp only [tateProfiniteι, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  -- Expand the target coprojection on the RHS.
  have e2 : tateProfiniteι (Rep.res H.subtype X) n hn (restrictionONS H U)
      = colimit.ι (finiteLayerSystem (Rep.res H.subtype X) n.toNat)
          (Opposite.op (restrictionONS H U))
        ≫ eqToHom (tateProfinite_of_pos (Rep.res H.subtype X) n hn).symm := rfl
  rw [e2, ← Category.assoc (tateProfiniteι X n hn U)]
  rw [e1]
  -- Peel the coprojection through `colimMap` (Mathlib `ι_colimMap`).
  rw [ι_colimMap_assoc]
  -- The finality-iso coprojection compatibility, stated on the composite functor,
  -- transported to `reindexedResSystem` by defeq.
  have hbase :
      colimit.ι (reindexedResSystem X H n.toNat) (Opposite.op U)
        ≫ (Functor.Final.colimitIso (restrictionIndexFunctor H)
            (finiteLayerSystem (Rep.res H.subtype X) n.toNat)).hom
        ≫ eqToHom (tateProfinite_of_pos (Rep.res H.subtype X) n hn).symm
      = colimit.ι (finiteLayerSystem (Rep.res H.subtype X) n.toNat)
          (Opposite.op (restrictionONS H U))
        ≫ eqToHom (tateProfinite_of_pos (Rep.res H.subtype X) n hn).symm :=
    Functor.Final.ι_colimitIso_hom_assoc (restrictionIndexFunctor H)
      (finiteLayerSystem (Rep.res H.subtype X) n.toNat) (Opposite.op U) _
  rw [hbase]
  -- `(layerResNatTrans X H n.toNat).app (op U)` is `layerRes X H (U : Subgroup G) n.toNat`
  -- definitionally; rewrite it explicitly to make both sides syntactically equal.
  rw [show (layerResNatTrans X H n.toNat).app (Opposite.op U)
        = layerRes X H (U : Subgroup G) n.toNat from rfl]

end CFT.ProfiniteCup
