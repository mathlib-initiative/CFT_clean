/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CorestrictionTransferShapiro

public import CFT.RepresentationTheory.Homological.TateCohomology.CorestrictionResolutionMap


/-!
# Foundations: assembly of `cor = transfer` under Shapiro (`foundations:tate-cor-res`)

Final assembly discharging the Route-A corestriction identity.  This leaf module
combines the two verified halves

* **H1** (`groupCohomologyIso_hom_eq_corBarTauPrecomp`, `CorestrictionResolutionMap.lean`):
  the comparison isomorphism `groupCohomologyIso B n (shRes H)` is realised on
  `homologyMap` by the coset-comparison precomposition chain map
  `Ψ = (inhomogeneousCochainsIso B).hom ≫ corBarTauPrecomp`; and
* **H2core** (`coindResShapiroCochain_eq_corHomNormComplex`,
  `CorestrictionTransferShapiro.lean`): the strict cochain identity
  `coindResShapiroCochain A H = corHomNormComplex A H (corRep H) (corRep_spec H)
    ≫ (inhomogeneousCochainsIso A).inv`

with the bridge `corResolutionMap = corBarTauPrecomp ≫ corHomNormComplex` and the
identifications `corResolutionMap_eq_corCochainMap'` /
`corCochainMap_eq_corCochainMap'` to prove `coindResTrace_realizes_cor_chain`
(the sole substantive content behind `coindResTrace_realizes_cor`), and thence the
`n ≥ 1` Tate-corestriction agreement `tateCor_comp_iso_hom` (Prop. 1.20).

The declarations `coindResTrace_realizes_cor_chain` and `coindResTrace_realizes_cor`
were relocated here from `TateChangeOfGroup.lean` because the assembly proof consumes
`coindResShapiroCochain` (`Shapiro`-downstream), which cannot be imported into
`TateChangeOfGroup.lean` (`Shapiro.lean` imports that file).  The bridges
`tateCor_iso_bridge` and `tateCor_comp_iso_hom` now live in
`CFT/Foundations/TateResCorBridge.lean` (they rest on
`tateCohomologyCoindIso_comp_isoGroupCohomology`, whose proof needs the Shapiro
resolution comparison).

Blueprint: `foundations:tate-cor-res` (Prop. 1.20).
-/

@[expose] public section

open CategoryTheory Rep Representation

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

attribute [local instance] Fintype.ofFinite in
/-- **Chain/homology-level core of corestriction = transfer under Shapiro**
(`foundations:tate-cor-res`, Prop. 1.20 — Route A core, `foundations-10-2-5-2-1-1-1-2-1-1`).

This is the sole substantive content behind `coindResTrace_realizes_cor`: once it
lands, that lemma follows by pure `HomologicalComplex.homologyMap`/`Functor.mapIso`
bookkeeping (unfolding `groupCohomology.coindIso` and `groupCohomology.functor`).

Write `B := Rep.res H.subtype A` and
`R := (resFunctor H.subtype).mapProjectiveResolution (barResolution k G)` (the
restricted bar resolution).  Unfolding Mathlib's
`groupCohomology.coindIso B n = (homologyFunctor _ _ n).mapIso (inhomIso (coind B)
≪≫ (linearYonedaObjResProjectiveResolutionIso (barResolution k G) B).symm) ≪≫
(groupCohomologyIso B n R).symm` gives
`(coindIso B n).inv = (groupCohomologyIso B n R).hom ≫ homologyMap (…).inv n`, and
`(functor k G n).map (coindResTrace A H) = homologyMap (cochainsMap (id G)
(coindResTrace A H)) n`, `cor A H n = homologyMap (corCochainMap A H) n`.  This
lemma is exactly the resulting three-piece identity.

The genuinely hard middle input is the projective-resolution comparison
`groupCohomologyIso B n R` between the bar model computing `groupCohomology B` and
the Hom-complex of the *restricted* bar resolution `R`; the identity is only
chain-level "up to that comparison chain-homotopy", so the pointwise
"Shapiro-inverse-then-trace = right-coset sum" computation matching
`corCochain`'s coset-transversal formula is isolated and deferred to
`foundations-10-2-5-2-1-1-1-2-1-1-1`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — Route A core, chain/homology identity
theorem coindResTrace_realizes_cor_chain (A : Rep k G) (H : Subgroup G)
    [Finite ↥H] [Finite (G ⧸ H)] (n : ℕ) :
    (groupCohomologyIso (Rep.res H.subtype A) n
          ((resFunctor H.subtype).mapProjectiveResolution (barResolution k G))).hom
        ≫ HomologicalComplex.homologyMap
            ((groupCohomology.inhomogeneousCochainsIso
                (coind H.subtype (Rep.res H.subtype A)) ≪≫
              (groupCohomology.linearYonedaObjResProjectiveResolutionIso
                (barResolution k G) (Rep.res H.subtype A)).symm).inv) n
        ≫ HomologicalComplex.homologyMap
            (groupCohomology.cochainsMap (MonoidHom.id G) (coindResTrace A H)) n
      = HomologicalComplex.homologyMap (TateCohomology.corCochainMap A H) n := by
  -- `coindResShapiroCochain`/H2core need `Fintype G`; derive it from `Fintype ↥H`
  -- and the finite index `Fintype (G ⧸ H)`.
  have : Finite G :=
    Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := H)).symm
  have : Fintype G := Fintype.ofFinite G
  -- **H1**, restated at the unfolded resolution `(resFunctor).mapProjectiveResolution`
  -- (defeq to `shRes H`) so it matches the goal syntactically.
  have H1 :
      (groupCohomologyIso (Rep.res H.subtype A) n
            ((resFunctor H.subtype).mapProjectiveResolution (barResolution k G))).hom
        = HomologicalComplex.homologyMap
            ((groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype A)).hom
              ≫ corBarTauPrecomp A H (corRep H) (corRep_spec H)) n :=
    groupCohomologyIso_hom_eq_corBarTauPrecomp A H n
  -- Chain-level identity: `Ψ ≫ coindResShapiroCochain = corCochainMap`, obtained by
  -- H2core plus folding `corResolutionMap = corBarTauPrecomp ≫ corHomNormComplex`
  -- and `corResolutionMap_eq_corCochainMap'` / `corCochainMap_eq_corCochainMap'`.
  have key :
      (groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype A)).hom
          ≫ (corBarTauPrecomp A H (corRep H) (corRep_spec H)
              ≫ coindResShapiroCochain A H)
        = TateCohomology.corCochainMap A H := by
    have hdef : corResolutionMap A H (corRep H) (corRep_spec H)
        = corBarTauPrecomp A H (corRep H) (corRep_spec H)
            ≫ corHomNormComplex A H (corRep H) (corRep_spec H) := rfl
    rw [coindResShapiroCochain_eq_corHomNormComplex A H,
      ← Category.assoc (corBarTauPrecomp A H (corRep H) (corRep_spec H))
        (corHomNormComplex A H (corRep H) (corRep_spec H)),
      ← hdef, corResolutionMap_eq_corCochainMap', ← corCochainMap_eq_corCochainMap']
  -- Homology-level identity in the `shRes H` vocabulary: rewrite the comparison
  -- iso by H1, combine with the strict Shapiro-trace map, and apply `key`.  The
  -- functoriality split `homologyMap (Ψ ≫ coindResShapiroCochain) = homologyMap Ψ
  -- ≫ homologyMap coindResShapiroCochain` is taken as an explicit term (`hcomp`)
  -- so the defeq between `corBarTauPrecomp`'s codomain and
  -- `coindResShapiroCochain`'s domain is resolved at elaboration rather than by a
  -- fragile `rw` motive.
  have hcomp := HomologicalComplex.homologyMap_comp
    ((groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype A)).hom
        ≫ corBarTauPrecomp A H (corRep H) (corRep_spec H))
    (coindResShapiroCochain A H) n
  -- `Ψ ≫ coindResShapiroCochain = corCochainMap` (`key` after reassociation).
  have hΨ :
      ((groupCohomology.inhomogeneousCochainsIso (Rep.res H.subtype A)).hom
            ≫ corBarTauPrecomp A H (corRep H) (corRep_spec H))
          ≫ coindResShapiroCochain A H
        = TateCohomology.corCochainMap A H := (Category.assoc _ _ _).trans key
  have keyH :
      (groupCohomologyIso (Rep.res H.subtype A) n (shRes H)).hom
          ≫ HomologicalComplex.homologyMap (coindResShapiroCochain A H) n
        = HomologicalComplex.homologyMap (TateCohomology.corCochainMap A H) n := by
    rw [groupCohomologyIso_hom_eq_corBarTauPrecomp A H n]
    exact hcomp.symm.trans
      (congrArg (fun f => HomologicalComplex.homologyMap f n) hΨ)
  -- Combine the last two `homologyMap` factors of the goal (their middle object is
  -- consistently `inhomogeneousCochains (coind (res A))`), then `keyH` closes the
  -- goal up to the `shRes H` ↔ raw `mapProjectiveResolution` and `Φ.inv ≫ cochainsMap`
  -- ↔ `coindResShapiroCochain` defeqs.
  rw [← HomologicalComplex.homologyMap_comp]
  exact keyH

attribute [local instance] Fintype.ofFinite in
/-- **The finite-index trace realizes corestriction under Shapiro**
(`foundations:tate-cor-res`, Prop. 1.20).  STEP 2b of the `tateCor_iso_bridge`
proof: the pure *ordinary* group-cohomology identity that the finite-index
trace/counit map `coindResTrace A H : Coind^{↥H}_G (Res^G_H A) ⟶ A`
(`foundations-10-1-1`) induces the classical corestriction
`TateCohomology.cor` (`foundations-8-3-2`,
`= HomologicalComplex.homologyMap corCochainMap`,
`CFT/Foundations/Corestriction.lean`) across Mathlib's group-cohomology Shapiro
isomorphism `groupCohomology.coindIso`
(`Mathlib/RepresentationTheory/Homological/GroupCohomology/Shapiro.lean`):

  `(groupCohomology.coindIso (Rep.res H.subtype A) n).inv`
  `    ≫ (groupCohomology.functor k G n).map (coindResTrace A H)`
  `  = TateCohomology.cor A H n`.

Here `(coindIso _ n).inv : Hⁿ(H, Res A) ⟶ Hⁿ(G, Coind (Res A))` is the inverse
Shapiro iso and `(functor k G n).map (coindResTrace A H) = groupCohomology.map
(MonoidHom.id G) (coindResTrace A H) n : Hⁿ(G, Coind (Res A)) ⟶ Hⁿ(G, A)` is the
map induced by the trace, so the composite is a map `Hⁿ(H, Res A) ⟶ Hⁿ(G, A)`,
exactly the type of `TateCohomology.cor A H n`.  This is the classical
"corestriction = transfer" fact: identifying the counit/trace-induced map on
`Hⁿ(G, Coind)` with the coset-sum transfer `corCochainMap` on inhomogeneous
cochains under Shapiro.

No `NeZero n` side condition is needed here (this is a statement purely inside
ordinary group cohomology, where both `coindIso` and `cor` are defined for every
`n : ℕ`); the `n ≥ 1` restriction only enters the Tate comparison in the
assembly step (STEP 2c, `foundations-10-2-5-2-1-1-1-3`).

The proof reduces to a cochain-level identity comparing `corCochainMap` on
inhomogeneous cochains with the trace-composed-with-Shapiro chain map; that
cochain-level identity is deferred to `foundations-10-2-5-2-1-1-1-2-1`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — STEP 2b: trace realizes cor under Shapiro
theorem coindResTrace_realizes_cor (A : Rep k G) (H : Subgroup G)
    [Finite ↥H] [Finite (G ⧸ H)] (n : ℕ) :
    (groupCohomology.coindIso (Rep.res H.subtype A) n).inv
        ≫ (groupCohomology.functor k G n).map (coindResTrace A H)
      = TateCohomology.cor A H n := by
  -- Pure `homologyMap`/`mapIso` bookkeeping reducing to the Route-A core
  -- `coindResTrace_realizes_cor_chain`.  Unfold `cor`, `functor.map`, and
  -- `coindIso.inv`, then the goal is definitionally the chain identity.
  rw [TateCohomology.cor, ← coindResTrace_realizes_cor_chain A H n]
  simp only [groupCohomology.coindIso,
    groupCohomology.functor_map, groupCohomology.map,
    ]
  rfl

end TateCohomology
