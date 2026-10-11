/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateRestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.HSideLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.TateDeflationRestrictionCompat


/-!
# Part 7: profinite restriction on `tateProfinite` — deflation-limit regime (`i ≤ 0`)

This module assembles Deliverable 2 of `profinite-cohom-18-2`: the **profinite
restriction morphism** on the profinite Tate object in the non-positive
(deflation-limit) regime,

  `tateProfiniteRes A H i : tateProfinite A i ⟶ tateProfinite (Rep.res H.subtype A) i`
  (`i ≤ 0`, `H ≤ G` open),

faithful to clause (b) of `blueprint.tex \label{profinite-cohom:functor-limit}`
and the res clause of `prop:profinite-cup-compat` (iii) where the first cup factor
has Tate degree `i ≤ 0`.

For `i ≤ 0`, `tateProfinite A i = limit (tateProfiniteDiagram A i hi)`
(`tateProfinite_of_nonpos`, `Tate.lean`) is a cofiltered limit over
`OpenNormalSubgroup G`, and the `H`-side target is the analogous deflation limit
over `OpenNormalSubgroup H`.

The restriction morphism is built, mirroring the assembly template of
`tateProfiniteMap` (`TateFunctor.lean`) and its colimit-regime counterpart
`tateProfiniteResPos` (`TateRestrictionColimit.lean`), as:

* the **natural transformation of deflation inverse systems**
  `tateProfiniteResNatTrans A H i hi : tateProfiniteDiagram A i hi ⟶
     restrictionIndexFunctorLim H ⋙ tateProfiniteDiagram (Rep.res H.subtype A) i hi`
  whose `U`-component is the per-layer Tate restriction `tateLayerRes A H U i hi`
  (`profinite-cohom-18-2-1`). Its deflation-compatibility naturality field is the
  substantive obligation, deferred to `profinite-cohom-18-2-4`;
* followed by `limMap` of that natural transformation and the `H`-side
  deflation-limit identification iso `tateProfiniteReindexLimIso`
  (`profinite-cohom-18-2-2`), with `eqToHom` from `tateProfinite_of_nonpos` on
  both ends.

## Main definitions

* `ContinuousCohomology.tateProfiniteResNatTrans A H i hi` — the natural
  transformation of deflation inverse systems with components `tateLayerRes`.
* `ContinuousCohomology.tateProfiniteResNonpos A H i hi` — the profinite restriction
  `tateProfinite A i ⟶ tateProfinite (Rep.res H.subtype A) i` for `i ≤ 0`.

## Reuse

`tateLayerRes` (`TateRestrictionLimit.lean`, 18-2-1); `restrictionIndexFunctorLim`
/ `tateProfiniteReindexLimIso` (`HSideLimit.lean`, 18-2-2); `tateProfiniteDiagram`
/ `tateProfiniteTransition` / `tateProfinite_of_nonpos` (`Tate.lean`). No deflation
or transition piece is redefined here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology

namespace ContinuousCohomology

universe u

section TateRestrictionLim

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) [CompactSpace H]

/-- **Natural transformation of deflation inverse systems** underlying the
deflation-limit profinite restriction (`profinite-cohom:functor-limit` (b),
`i ≤ 0`). Its `U`-component is the per-layer Tate restriction
`tateLayerRes A H U i hi` (`profinite-cohom-18-2-1`)

  `Ĥⁱ(G/U, A^U) ⟶ Ĥⁱ(H/(H∩U), A^{H∩U})`,

targeting the `H`-side deflation system reindexed along the covariant functor
`U ↦ H ∩ U` (`restrictionIndexFunctorLim H`, `profinite-cohom-18-2-2`). The
naturality field is the **deflation-compatibility square** (commutation with
`tateProfiniteTransition` on both sides, reindexed by `H ∩ V ≤ H ∩ U`), the
substantive obligation deferred to `profinite-cohom-18-2-4`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (natTrans of deflation systems, i ≤ 0)
noncomputable def tateProfiniteResNatTrans (i : ℤ) (hi : i ≤ 0) :
    tateProfiniteDiagram A i hi ⟶
      restrictionIndexFunctorLim H ⋙ tateProfiniteDiagram (Rep.res H.subtype A) i hi where
  app U := tateLayerRes A H U i hi
    ≫ eqToHom (show (_root_.tateCohomologyFunctor i).obj
            (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H))
          = (_root_.tateCohomologyFunctor i).obj
              (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H U : Subgroup H)) by
        -- the codomain of `tateLayerRes` and the composite-diagram object at `U`
        -- agree up to the (subsingleton) `Fintype` instance on `H/(H∩U)`
        congr 1)
  naturality := by
    -- The naturality square is exactly the finite-quotient deflation-compatibility
    -- lemma `tateProfiniteTransition_comp_tateLayerRes` (profinite-cohom-18-2-4-1):
    -- the source diagram map is `tateProfiniteTransition A hVU`, the composite target
    -- map is `tateProfiniteTransition (res A) (restrictionONS_mono H hVU)`, and the
    -- inline `eqToHom` casts are definitionally `tateLayerResCast` (same object
    -- equality, proof-irrelevant). blueprint.tex profinite-cohom:functor-limit (b)
    intro V U φ
    exact tateProfiniteTransition_comp_tateLayerRes A H (leOfHom φ) i hi

omit [TotallyDisconnectedSpace G] in
/-- Component API of `tateProfiniteResNatTrans` (its intended unfolding point): at `U` it is the
per-layer restriction `tateLayerRes` followed by the `Fintype`-instance relabel `eqToHom`. -/
theorem tateProfiniteResNatTrans_app (i : ℤ) (hi : i ≤ 0) (U : OpenNormalSubgroup G)
    (h : (_root_.tateCohomologyFunctor i).obj
            (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H))
          = (_root_.tateCohomologyFunctor i).obj
              (Rep.quotientToInvariants (Rep.res H.subtype A) (restrictionONS H U : Subgroup H))) :
    (tateProfiniteResNatTrans A H i hi).app U = tateLayerRes A H U i hi ≫ eqToHom h :=
  rfl

/-- **Profinite restriction morphism, deflation-limit regime** (`i ≤ 0`).
For an open (hence closed, hence compact `[CompactSpace H]`) subgroup `H ≤ G` of a
profinite group `G` and `i ≤ 0`, the profinite restriction
`res^G_H : Ĥⁱ(G, A) ⟶ Ĥⁱ(H, res A)` on the profinite Tate object.

In degree `i ≤ 0`, `tateProfinite _ i` is the cofiltered limit of the deflation
inverse system, and restriction is the map on limits induced by the per-layer
Tate restrictions `tateLayerRes A H U i hi` (packaged as the natural transformation
`tateProfiniteResNatTrans A H i hi` into the reindexed `H`-side system
`restrictionIndexFunctorLim H ⋙ tateProfiniteDiagram (res A) i hi`), post-composed
with the initiality identification `tateProfiniteReindexLimIso` of that reindexed
limit with the genuine `H`-side deflation limit.

This mirrors `tateProfiniteMap` (`TateFunctor.lean`, `limMap` + `eqToHom`) and the
colimit-regime `tateProfiniteResPos` (`TateRestrictionColimit.lean`, `colimMap` +
finality iso).

`@[implicit_reducible]`: a transparent wrapper — the composite of two `eqToHom` object casts,
`limMap` of a known natural transformation and the `.hom` of a known iso. -/
-- blueprint.tex profinite-cohom:functor-limit (b) / prop:profinite-cup-compat (iii)
--   (profinite restriction on `tateProfinite`, deflation-limit regime, i ≤ 0)
@[implicit_reducible]
noncomputable def tateProfiniteResNonpos (i : ℤ) (hi : i ≤ 0) :
    tateProfinite A i ⟶ tateProfinite (Rep.res H.subtype A) i :=
  eqToHom (tateProfinite_of_nonpos A i hi)
    ≫ limMap (tateProfiniteResNatTrans A H i hi)
    ≫ (tateProfiniteReindexLimIso A H i hi).hom
    ≫ eqToHom (tateProfinite_of_nonpos (Rep.res H.subtype A) i hi).symm

end TateRestrictionLim

end ContinuousCohomology
