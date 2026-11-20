/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalLayerHomTNNonpos


/-!
# `f2` residual `N = U.map(mk'U) = ⊥` collapse: Rep-isos and canonical cocycle transport

This module supplies the **reusable Rep-level identifications** that collapse the
residual layer
`N = (U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))` over
`Γ = G ⧸ U`, used by the middle factor `f2` of STEP B
(`class-formations-10-1-2-2-3`).

Key fact (Mathlib): `QuotientGroup.map_mk'_self` gives `N = ⊥` as a subgroup of
`G ⧸ U` (every element of `U` maps to the trivial coset), so the residual
projection `(G/U) ↠ (G/U)/N` is an isomorphism.  Rather than route through the
propositional equality `N = ⊥`, we reuse the reciprocity third-isomorphism
machinery specialised to `K = U`:

* the group iso `Γ ⧸ N ≃* Γ` is exactly `reciprocityQuotientEquiv U U (𝟙 U)`
  (`ReciprocityInflationBridge.lean`), since `reciprocityDelta U U = N`;
* the D-side layer collapse `(C^U)^N ≅ C^U` (over `Γ ⧸ N` vs `Γ`) is exactly
  `layerQuotientInvariantsIso C (U ≤ U)` (`ReciprocityLayerTransport.lean`);
* the A-side collapse for the trivial module `ℤ` composes that layer collapse with
  the trivial-invariants identification `(ℤ)^H ≅ ℤ`, landing on `Zrep`;
* the canonical residual cocycle `cofinalResidualCocycleLayer fm U`
  (`CofinalLayerHomTNNonpos.lean`) is, *by definition*, the
  `reciprocityCocycleLayer fm U U (𝟙 U)` transport of the canonical
  `fundamentalCocycleLayer fm U` down the same isos — so the cocycle transport
  identity is definitional here.

These are the Rep-iso inputs consumed by
`class-formations-10-1-2-2-3-2` (the `nakayamaTatePontryaginEquiv` congruence).

blueprint.tex: `tn:nakayama-tate`, `cf:rec`, `eq:finrec-infl-gamma`.
-/

@[expose] public section

open CategoryTheory Rep groupCohomology

namespace ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Deliverable 1: the residual group iso `Γ ⧸ N ≅ Γ` -/

/-- **The residual group iso `(G/U) ⧸ N ≃* G/U`** induced by `N = ⊥`, where
`N = (U : Subgroup G).map (mk' U)` is the image of `U` in `G ⧸ U`.  This is the
`K = U` case of the reciprocity third-isomorphism iso `reciprocityQuotientEquiv`;
its underlying map sends the double coset `⟦⟦g⟧⟧` to `⟦g⟧`.  Since
`reciprocityDelta U U = N`, its type collapses `Γ ⧸ N` down to `Γ`. -/
-- blueprint.tex eq:finrec-infl-gamma (residual group iso, Δ = N = U/U ≅ ⊥)
@[implicit_reducible]
noncomputable def cofinalResidualQuotientEquiv (U : OpenNormalSubgroup G) :
    (G ⧸ (U : Subgroup G)) ⧸ ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))
      ≃* G ⧸ (U : Subgroup G) :=
  reciprocityQuotientEquiv U U (𝟙 U)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The residual group iso sends the double coset `⟦⟦g⟧⟧` to `⟦g⟧` (API lemma: consumers rewrite
with this instead of unfolding `cofinalResidualQuotientEquiv` and `reciprocityQuotientEquiv`). -/
theorem cofinalResidualQuotientEquiv_mk (U : OpenNormalSubgroup G) (g : G) :
    cofinalResidualQuotientEquiv U (QuotientGroup.mk (QuotientGroup.mk g)) =
      (QuotientGroup.mk g : G ⧸ (U : Subgroup G)) :=
  rfl

/-! ## Deliverable 3: the D-side layer collapse `(C^U)^N ≅ C^U` -/

variable {C : Rep ℤ G}

/-- **D-side layer collapse.**  For the class module `C^U = Rep.quotientToInvariants C U`, the
iterated fixed layer `(C^U)^N` over `Γ ⧸ N` is identified, along the residual group
iso `cofinalResidualQuotientEquiv`, with `C^U` over `Γ`:

  `(C^U).quotientToInvariants N ≅ Rep.res (cofinalResidualQuotientEquiv U) C^U`, where
  `C^U = Rep.quotientToInvariants C U`.

This is the `K = U` case of `layerQuotientInvariantsIso`, the identity on
underlying `C`-vectors (both sides are
`Rep.quotientToInvariants` layers of `C`, definitionally). -/
-- blueprint.tex cf:rec (D-side residual layer collapse, N = U/U)
@[implicit_reducible]
noncomputable def cofinalResidualLayerCollapseIso (C : Rep ℤ G) (U : OpenNormalSubgroup G) :
    Rep.quotientToInvariants (Rep.quotientToInvariants C (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))) ≅
      Rep.res (cofinalResidualQuotientEquiv U).toMonoidHom
        (Rep.quotientToInvariants C (U : Subgroup G)) :=
  layerQuotientInvariantsIso C (reciprocity_le_toSubgroup U U (𝟙 U))

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Underlying-vector action of `cofinalResidualLayerCollapseIso` (forward).**  The
layer collapse `(C^U)^N → C^U` is the identity on the underlying `C`-vector
(`layerQuotientInvariantsLinearEquiv`). -/
lemma cofinalResidualLayerCollapseIso_hom_apply_coe (D : Rep ℤ G) (U : OpenNormalSubgroup G)
    (aa : (Rep.quotientToInvariants (Rep.quotientToInvariants D (U : Subgroup G))
      ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G)))).V) :
    (((cofinalResidualLayerCollapseIso D U).hom.hom aa).val : D) = (aa.val.val : D) := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Underlying-vector action of `cofinalResidualLayerCollapseIso.symm` (inverse).**
The inverse `C^U → (C^U)^N` is the identity on the underlying `C`-vector. -/
lemma cofinalResidualLayerCollapseIso_symm_hom_apply_coe (D : Rep ℤ G)
    (U : OpenNormalSubgroup G)
    (w : (Rep.res (cofinalResidualQuotientEquiv U).toMonoidHom
      (Rep.quotientToInvariants D (U : Subgroup G))).V) :
    ((((cofinalResidualLayerCollapseIso D U).symm.hom.hom w).val).val : D) = (w.val : D) := rfl

/-! ## Deliverable 2: the A-side `Zrep` collapse -/

section Aside

variable {H : Type} [Group H]

/-- The underlying linear equivalence `(ℤ)^M ≃ₗ ℤ`: invariants of the trivial
`H`-module `ℤ` under a subgroup `M` are all of `ℤ` (mirrors
`ClassFieldTheory.zrepInvEquiv`, but with **no** finiteness hypotheses so it
applies to the profinite base group `G`). -/
-- blueprint.tex rem:finrec-inflation-lean ((ℤ)^M = ℤ, module level, general base)
@[implicit_reducible]
noncomputable def trivialQuotInvLinearEquiv (M : Subgroup H) :
    Representation.invariants ((Rep.trivial ℤ H ℤ).ρ.comp M.subtype) ≃ₗ[ℤ] ℤ :=
  haveI : Representation.IsTrivial ((Rep.trivial ℤ H ℤ).ρ.comp M.subtype) :=
    ⟨fun g => by ext; simp⟩
  (LinearEquiv.ofEq _ _
      (Representation.invariants_eq_top ((Rep.trivial ℤ H ℤ).ρ.comp M.subtype))).trans
    Submodule.topEquiv

/-- **Trivial-invariants identification** `(ℤ)^M ≅ ℤ` as an iso of `H ⧸ M`-reps
(general base group, mirrors `ClassFieldTheory.zrepQuotInvIso` without
finiteness): `(Rep.trivial ℤ H ℤ).quotientToInvariants M ≅ Rep.trivial ℤ (H ⧸ M) ℤ`.
The `M`-invariants of the trivial module are all of `ℤ` and the induced
`H ⧸ M`-action is again trivial. -/
-- blueprint.tex rem:finrec-inflation-lean ((ℤ)^M = ℤ, general base)
noncomputable def trivialQuotInvIso (M : Subgroup H) [M.Normal] :
    (Rep.trivial ℤ H ℤ).quotientToInvariants M ≅ Rep.trivial ℤ (H ⧸ M) ℤ :=
  Rep.mkIso <| Representation.Equiv.mk (trivialQuotInvLinearEquiv M) (fun g => by
    refine QuotientGroup.induction_on g fun a => ?_
    ext x
    rfl)

/-- The forward map of `trivialQuotInvIso` is `trivialQuotInvLinearEquiv` (API lemma: consumers
rewrite with it instead of unfolding the `Rep.mkIso`). -/
theorem trivialQuotInvIso_hom_hom_apply (M : Subgroup H) [M.Normal]
    (x : (Rep.trivial ℤ H ℤ).quotientToInvariants M) :
    (trivialQuotInvIso M).hom.hom x = trivialQuotInvLinearEquiv M x :=
  rfl

/-- The inverse map of `trivialQuotInvIso` is the inverse of `trivialQuotInvLinearEquiv` (API
lemma, inverse direction of `trivialQuotInvIso_hom_hom_apply`). -/
theorem trivialQuotInvIso_symm_hom_hom_apply (M : Subgroup H) [M.Normal]
    (y : Rep.trivial ℤ (H ⧸ M) ℤ) :
    (trivialQuotInvIso M).symm.hom.hom y = (trivialQuotInvLinearEquiv M).symm y :=
  rfl

/-- The inverse of `trivialQuotInvLinearEquiv` is the inclusion `z ↦ z` of `ℤ` into its
`M`-invariants (API lemma: consumers rewrite with it instead of unfolding the equivalence). -/
theorem trivialQuotInvLinearEquiv_symm_apply_coe (M : Subgroup H) (z : ℤ) :
    ((trivialQuotInvLinearEquiv M).symm z : ℤ) = z :=
  rfl

end Aside

/-- **A-side `Zrep` collapse.**  For `A = ℤ` trivial over `G`, the iterated fixed
layer `((ℤ)^U)^N` over `Γ ⧸ N` is identified, along the residual group iso
`cofinalResidualQuotientEquiv`, with the trivial `Γ`-module `ℤ = Zrep`:

  `Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) U) N ≅
     Rep.res (cofinalResidualQuotientEquiv U) (Rep.trivial ℤ (G/U) ℤ)`.

It composes the `K = U` layer collapse `layerQuotientInvariantsIso` (identity on
vectors) with the trivial-invariants identification `(ℤ)^U ≅ ℤ = Zrep` over
`Γ = G ⧸ U`, transported along the residual group iso. -/
-- blueprint.tex tn:nakayama-tate (A-side Zrep collapse, A = ℤ trivial, N = U/U)
-- `@[implicit_reducible]`: a transparent wrapper (a `≪≫` composite of `layerQuotientInvariantsIso`
-- and a `resFunctor` `mapIso`), so consumers see through it at `.implicit` (PORT_STANDARD rule 3).
@[implicit_reducible]
noncomputable def cofinalResidualZrepCollapseIso (U : OpenNormalSubgroup G) :
    Rep.quotientToInvariants (Rep.quotientToInvariants (Rep.trivial ℤ G ℤ) (U : Subgroup G))
        ((U : Subgroup G).map (QuotientGroup.mk' (U : Subgroup G))) ≅
      Rep.res (cofinalResidualQuotientEquiv U).toMonoidHom
        (Rep.trivial ℤ (G ⧸ (U : Subgroup G)) ℤ) :=
  layerQuotientInvariantsIso (Rep.trivial ℤ G ℤ) (reciprocity_le_toSubgroup U U (𝟙 U)) ≪≫
    (Rep.resFunctor (cofinalResidualQuotientEquiv U).toMonoidHom).mapIso
      (trivialQuotInvIso (U : Subgroup G))

/-! ## Deliverable 4: canonical cocycle transport `cofinalResidualCocycleLayer ↔
fundamentalCocycleLayer` -/

omit [TotallyDisconnectedSpace G] in
/-- **Canonical residual cocycle transport (`eq:finrec-infl-gamma` at `K = U`).**
The canonical residual layer cocycle `cofinalResidualCocycleLayer fm U`
(`CofinalLayerHomTNNonpos.lean`) is *definitionally* the transport of the canonical
layer fundamental cocycle `fundamentalCocycleLayer fm U` down the residual group iso
`cofinalResidualQuotientEquiv` and the D-side layer collapse
`cofinalResidualLayerCollapseIso`:

  `cofinalResidualCocycleLayer fm U =
     (mapCocycles₂ (cofinalResidualQuotientEquiv U) (cofinalResidualLayerCollapseIso C U).inv)
       (fundamentalCocycleLayer fm U)`.

This is exactly the `reciprocityCocycleLayer fm U U (𝟙 U)` transport read
backwards from the residual layer to the layer, and is the cocycle input the
`class-formations-10-1-2-2-3-2` group-iso NT congruence
(`ClassFieldTheory.invTop_naturality_groupIso`) consumes. -/
-- blueprint.tex eq:finrec-infl-gamma (canonical residual cocycle transport, N = U/U)
theorem cofinalResidualCocycleLayer_eq_transport (fm : FormationModule C)
    (U : OpenNormalSubgroup G) :
    cofinalResidualCocycleLayer (C := C) fm U
      = (groupCohomology.mapCocycles₂ (cofinalResidualQuotientEquiv U).toMonoidHom
          (cofinalResidualLayerCollapseIso C U).inv).hom
        (fundamentalCocycleLayer fm U.toOpenSubgroup) :=
  rfl

end ClassFieldTheory
