/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Duality.ProfiniteAssembly
import CFT.ClassFormations.TateProfiniteTopologyLC

/-!
# Duality — agreement of the two `Hom(-,C)`-side profinite structures (`i ≤ 0`)

The `i ≤ 0` `Hom(-,C)` source Tate group `Ĥⁱ(G,Hom(A,C)) = tateProfinite (homRep A C) i`
carries **two** independently-built profinite structures, both from the same
level-compact datum `hlc : IsLevelCompact (homRep A C)`:

* `homRepProfiniteGrp A C hlc i hi` (`CFT/Duality/ProfiniteAssembly.lean`,
  `dual-3-2-3`), the cofiltered limit of the layers `homRepProfiniteGrpLayer`
  carrying `finiteLayerHomologyTopology` (`CFT/Duality/FiniteLayerCompact.lean`);
* `tateProfiniteProfiniteGrpLC (homRep A C) hlc i hi`
  (`CFT/ClassFormations/TateProfiniteGrpLC.lean`, `cf:universal-norms-lc`), the
  cofiltered limit of the layers `layerTateProfiniteGrpLC` carrying
  `wholeLayerTopology` (`CFT/ClassFormations/WholeLayerCompact.lean`), whose
  transported topology on `tateProfinite (homRep A C) i` is
  `tateProfiniteTopologyLC (homRep A C) hlc i hi`
  (`CFT/ClassFormations/TateProfiniteTopologyLC.lean`).

Blueprint `dual:topological-pairing`(a) requires these to be the SAME profinite
topology.  The two towers are in fact **definitionally identical** once the
`whole`-side coefficient rep is specialised to `homRep A C`: with
`A := homRep A C` the finite-layer datum reduces to the whole-layer datum term by
term (`coeffTopology = wholeCoeffTopology = hlc.topology U`, same short complex,
same cocycles/coboundaries/quotient), so

  `finiteLayerHomologyTopology A C hlc U i = wholeLayerTopology (A := homRep A C) hlc U i`

by `rfl`, and hence

  `homRepProfiniteGrpDiagram A C hlc i hi = tateProfiniteDiagramLC (homRep A C) hlc i hi`

by `rfl` (`homRepDiagram_eq_tateProfiniteDiagramLC`).  This module records those
identifications and derives the deliverable of `dual-5-1-3-2-2`: for any source
incarnation `eM` satisfying the cone-leg law `hSrc`, `eM` is a homeomorphism onto
`tateProfiniteTopologyLC`.

`lake build` green; no new `sorry`/`axiom`.  Faithful to blueprint
`dual:topological-pairing`(a).
-/

open CategoryTheory CategoryTheory.Limits Rep CFT.ProfiniteCohomology CFT.ClassFormations

namespace CFT.Duality

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A C : Rep ℤ G) [Module.Finite ℤ A]
  (hlc : IsLevelCompact (homRep A C))

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Layer-topology agreement** (`dual:topological-pairing`(a)).  The source
finite-layer topology `finiteLayerHomologyTopology` and the level-compact
whole-layer topology `wholeLayerTopology` of the fixed rep `homRep A C` are the
*same* topology on the layer `Ĥⁱ(G/U, Hom(A,C)^U)`: both are the compact
Hausdorff quotient topology `Zⁱ/Bⁱ` of the identical level-compact chain complex,
transported across the identical homology iso, and with `A := homRep A C` the two
towers reduce to each other term by term (`coeffTopology = wholeCoeffTopology =
hlc.topology U`), so the equality holds by `rfl`. -/
-- blueprint.tex dual:topological-pairing (a) (the two layer topologies agree, i ≤ 0)
theorem finiteLayerHomologyTopology_eq_wholeLayerTopology
    (U : OpenNormalSubgroup G) (i : ℤ) :
    finiteLayerHomologyTopology A C hlc U i
      = wholeLayerTopology (A := homRep A C) hlc U i :=
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Diagram agreement** (`dual:topological-pairing`(a)).  The source
`ProfiniteGrp`-valued deflation inverse system `homRepProfiniteGrpDiagram` and the
level-compact profinite Tate diagram `tateProfiniteDiagramLC` of the fixed rep
`homRep A C` are the *same* functor: same underlying multiplicative layer groups
(the layer-topology agreement above), same deflation transitions
`tateProfiniteTransition`, so the equality holds by `rfl`. -/
-- blueprint.tex dual:topological-pairing (a) (the two ProfiniteGrp diagrams agree, i ≤ 0)
theorem homRepDiagram_eq_tateProfiniteDiagramLC (i : ℤ) (hi : i ≤ 0) :
    homRepProfiniteGrpDiagram A C hlc i hi
      = tateProfiniteDiagramLC (homRep A C) hlc i hi :=
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
/-- **Profinite-group agreement** (`dual:topological-pairing`(a)).  The source
profinite group `homRepProfiniteGrp` is the *same* profinite group as the
level-compact `tateProfiniteProfiniteGrpLC` of the fixed rep `homRep A C`: both
are the cofiltered `limit` of the identical diagram, so equal by `rfl`. -/
-- blueprint.tex dual:topological-pairing (a) (the two ProfiniteGrps agree, i ≤ 0)
theorem homRepProfiniteGrp_eq_tateProfiniteProfiniteGrpLC (i : ℤ) (hi : i ≤ 0) :
    homRepProfiniteGrp A C hlc i hi
      = tateProfiniteProfiniteGrpLC (homRep A C) hlc i hi :=
  rfl

section SourceIncarnation

variable (i : ℤ) (hi : i ≤ 0)
  (eM : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
  (hSrc : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlc i hi)),
    (tateProfiniteπ (homRep A C) i hi U) (eM (Additive.ofMul a))
      = limit.π (homRepProfiniteGrpDiagram A C hlc i hi) U a)

/-- The chosen level-compact transport equivalence, on the fixed rep `homRep A C`,
viewed as an equivalence with the *same* domain as `eM` (the two profinite groups
being definitionally equal). -/
-- Transparent wrapper (a retyping of `tateProfiniteAddEquivLC`): `implicit_reducible`
-- (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
private noncomputable def eLC :
    Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i) :=
  tateProfiniteAddEquivLC (homRep A C) hlc i hi

set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
include hSrc in
/-- **The source incarnation `eM` agrees with the level-compact transport equiv**
(`dual:topological-pairing`(a)).  Both `eM` and the level-compact transport
`tateProfiniteAddEquivLC` send `x` to the unique element of `Ĥⁱ(G,Hom(A,C))` whose
every layer projection `tateProfiniteπ U` equals the `U`-thread of the shared
`ProfiniteGrp` limit (`hSrc` for `eM`; `tateProfiniteπ_eq_limitπ_LC` for the
transport), and the two limit diagrams coincide
(`homRepDiagram_eq_tateProfiniteDiagramLC`); since the layer projections jointly
separate points of the Tate limit, `eM x = eLC x`. -/
-- blueprint.tex dual:topological-pairing (a) (source incarnation = LC transport)
theorem eSrc_eq_eLC (x : Additive ↥(homRepProfiniteGrp A C hlc i hi)) :
    eM x = eLC A C hlc i hi x := by
  -- point-separation of `tateProfinite` via the `eqToHom` identification with `limit D`
  let eqE : ↥(tateProfinite (homRep A C) i)
      ≃+ ↥(limit (tateProfiniteDiagram (homRep A C) i hi)) :=
    (eqToIso (tateProfinite_of_nonpos (homRep A C) i hi)).toLinearEquiv.toAddEquiv
  apply eqE.injective
  apply Concrete.limit_ext (tateProfiniteDiagram (homRep A C) i hi)
  intro U
  -- `limit.π D U (eqE v) = tateProfiniteπ U v`
  have hπ : ∀ v : ↥(tateProfinite (homRep A C) i),
      limit.π (tateProfiniteDiagram (homRep A C) i hi) U (eqE v)
        = tateProfiniteπ (homRep A C) i hi U v := by
    intro v
    simp only [eqE, tateProfiniteπ, LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply,
      Iso.toLinearEquiv_apply, eqToIso.hom, ConcreteCategory.comp_apply]
    rfl
  rw [hπ, hπ]
  -- LHS via `hSrc`; RHS via the level-compact projection law `tateProfiniteπ_eq_limitπ_LC`;
  -- the two shared limit diagrams coincide (`homRepDiagram_eq_tateProfiniteDiagramLC`), which
  -- is visible at implicit transparency since every layer wrapper is `implicit_reducible`.
  change tateProfiniteπ (homRep A C) i hi U (eM x)
    = tateProfiniteπ (homRep A C) i hi U (tateProfiniteAddEquivLC (homRep A C) hlc i hi x)
  have hL := hSrc U (Additive.toMul x)
  rw [ofMul_toMul] at hL
  rw [hL, tateProfiniteπ_eq_limitπ_LC (homRep A C) hlc i hi U, AddEquiv.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
include hSrc in
/-- **Source incarnation is continuous onto the level-compact topology**
(`dual:topological-pairing`(a), the two `Hom(-,C)` profinite structures agree,
`i ≤ 0`).  Since `eM` agrees pointwise with the level-compact transport equiv
(`eSrc_eq_eLC`), and that transport is the homeomorphism
`tateProfiniteHomeomorphProfiniteGrpLC` onto `tateProfiniteTopologyLC`, `eM` is
continuous. -/
-- blueprint.tex dual:topological-pairing (a)
theorem eSrc_continuous_toLC :
    @Continuous _ _ _ (tateProfiniteTopologyLC (homRep A C) hlc i hi) ⇑eM := by
  let _ := tateProfiniteTopologyLC (homRep A C) hlc i hi
  have h :=
    (tateProfiniteHomeomorphProfiniteGrpLC (homRep A C) hlc i hi).symm.continuous
  refine h.congr ?_
  intro w
  -- `h.symm w = eLC w = eM w`
  change (tateProfiniteAddEquivLC (homRep A C) hlc i hi) w = eM w
  exact (eSrc_eq_eLC A C hlc i hi eM hSrc w).symm

set_option backward.isDefEq.respectTransparency false in
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ A] in
include hSrc in
/-- **Inverse of the source incarnation is continuous out of the level-compact
topology** (`dual:topological-pairing`(a)).  The corollary of `eSrc_continuous_toLC`
via the transport homeomorphism `tateProfiniteHomeomorphProfiniteGrpLC`. -/
-- blueprint.tex dual:topological-pairing (a)
theorem eSrc_symm_continuous_ofLC :
    @Continuous _ _ (tateProfiniteTopologyLC (homRep A C) hlc i hi) _ ⇑eM.symm := by
  let _ := tateProfiniteTopologyLC (homRep A C) hlc i hi
  have h := (tateProfiniteHomeomorphProfiniteGrpLC (homRep A C) hlc i hi).continuous
  refine h.congr ?_
  intro v
  -- `h v = eLC.symm v = eM.symm v`
  change (tateProfiniteAddEquivLC (homRep A C) hlc i hi).symm v = eM.symm v
  have hv : eM.symm v = (eLC A C hlc i hi).symm v := by
    have hforward : eLC A C hlc i hi (eM.symm v) = v := by
      rw [← eSrc_eq_eLC A C hlc i hi eM hSrc]; exact eM.apply_symm_apply v
    calc eM.symm v
        = (eLC A C hlc i hi).symm (eLC A C hlc i hi (eM.symm v)) :=
            ((eLC A C hlc i hi).symm_apply_apply _).symm
      _ = (eLC A C hlc i hi).symm v := by rw [hforward]
  rw [hv]
  rfl

end SourceIncarnation

end CFT.Duality
