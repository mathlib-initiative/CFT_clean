/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TateRestrictionLimit
import CFT.ProfiniteCohomology.HomologyIndIsoCoinf
import CFT.ProfiniteCohomology.TransportTailNormalForm
-- The coinvariants-side intermediate short complexes `corLayerCoinvShortComplex` /
-- `corLayerCoinvIndShortComplex` (formerly defined here) were relocated to the
-- cycle-free `CorLayerCoinvShortComplex.lean` so the RHS homology-δ tail squares can
-- reuse them without importing this cycle-carrier module; re-imported here for the
-- (unchanged) downstream references.
import CFT.ProfiniteCohomology.CorLayerCoinvShortComplex
-- Rep-level factorisation data (`transportTailNormalForm_eq_map_coeffR`,
-- `transportTailCoeffR`, `transportTailTailShared`) consumed by the
-- coefficient-normal-form checkpoint of
-- `corLayerCoeff_transport_tail_lhs_eq_normalForm`.  ACYCLIC: `CorLayerCoeffTransportRep`
-- does not import this cycle-carrier module (see its header note).
import CFT.ProfiniteCohomology.CorLayerCoeffTransportRep

/-!
# Homology-level invariants ↔ coinvariants coefficient transport across `L`

This module states the **homology-level** compatibility that feeds the final
assembly of `deflationHomology_comp_homologyRes_layer`
(`HomologyDeflationRestrictionLayer.lean`, task
`profinite-cohom-18-2-4-1-1-1-3-2-1-2-2`), gap step (ii).

Fix `A : Rep k G`, `U ⊴ G` normal, `K ≤ G`, and write `C := Rep.res K.subtype A`,
`U' := U.subgroupOf K`, `L := corLayerSubgroup K U`,
`e := corLayerEquiv K U : K ⧸ U' ≃* L`.

The assembly's goal-LHS is the **invariants**-side coefficient chain

```
deflationHomology A U n
  ≫ homologyRes (Rep.quotientToInvariants A U) L n
  ≫ (groupHomologyIsoOfCompatiblePair e (tateLayerRelabelIso A K) n).inv
  ≫ (groupHomology.functor k (K ⧸ U') n).map fixedInclRes
```

phrased entirely on `A` and its `U`-invariants `A^U`.  The Shapiro lemma
`indIso_coinflation_corLayer_compat` (`HomologyIndIsoCoinf.lean`) is phrased on
the **coinvariants** side, on the *induced* module `Rep.ind K.subtype C` and its
corLayer coinvariants coefficient `corLayerCoinvCoeff A U K`.

There is **no** coefficient-level (`Rep`) isomorphism bridging the two sides:
the norm `coeffNorm A U : A_U ⟶ A^U` is *not* invertible as a morphism of
representations (Mackey / cohomological triviality fails in general).  The
identification becomes true **only after passing to group homology**, where
finite-group Tate acyclicity of induced modules makes the norm invertible.  Hence
the bridge below is genuinely homological, not a coefficient morphism.

The RHS coefficient transport `corLayerCoeffHomologyTransport` re-uses only
existing infrastructure: the `corLayerEquiv` relabel iso `corLayerCoinvCompatIso`
and the coefficient norm `coeffNorm C U'` (through the group-homology functor);
its being an isomorphism is exactly the substantive homological content.

## Reuse

`deflationHomology` / `coinflationHomology` / `coeffNorm` (`Deflation.lean`),
`homologyRes` (`HomologyRestriction.lean`), `fixedInclRes`
(`RestrictionLimit.lean`), `tateLayerRelabelIso` (`TateRestrictionLimit.lean`),
`groupHomologyIsoOfCompatiblePair` (`Foundations/HomologyGroupIso.lean`),
`groupHomology.indIso` (Mathlib), `quotientToCoinvariantsIndCorLayerIso` /
`corLayerCoinvCoeff` / `corLayerCoinvCompatIso` / `indIso_coinflation_corLayer_compat`
(`CoinvariantsIndCorLayer.lean`, `HomologyIndIsoCoinf.lean`),
`resCoindAdjunction` / `indCoindIso` (`Foundations/Induced.lean`).

-- blueprint.tex profinite-cohom:functor-limit (b)
-- (homology-level invariants↔coinvariants coefficient transport across L)
-/

open CategoryTheory Rep CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite U] [DecidableEq (G ⧸ U)]
  (K : Subgroup G) [Finite K]

omit [DecidableEq G] [Finite U] in
/-- **Coinvariants-side identification of the transport-tail residual with the
common `K`-level Shapiro normal form** (`transportTailNormalForm`).

The RHS of `corLayerCoeff_homology_transport_tail` equals `transportTailNormalForm`.
Proof: collapse the two leading `groupHomology.map (id)` factors
(`map_id_comp`), then push the `indMap`-tail of
`quotientToCoinvariantsIndCorLayerIso` through Shapiro's iso via
`groupHomology.indIso_naturality`; the two `indEquivRes`-relabel factors
(`.inv` then `.hom`) cancel through `map_id`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coinvariants-side normal form)
theorem corLayerCoeff_transport_tail_rhs_eq_normalForm (n : ℕ) [NeZero n] :
    haveI : Fintype ↥(U.subgroupOf K) := Fintype.ofFinite _
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    haveI : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
    transportTailPrefix A U K n
        ≫ (groupHomology.indIso (corLayerSubgroup K U)
            (corLayerCoinvCoeff A U K) n).hom
        ≫ corLayerCoeffHomologyTransport A U K n
      = transportTailNormalForm A U K n := by
  have : Fintype ↥(U.subgroupOf K) := Fintype.ofFinite _
  have : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  have : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
  -- Unfold `transportTailNormalForm` (RHS) and the semireducible coefficient name
  -- `corLayerCoinvCoeff` (so the goal's `indIso` coefficient is syntactically
  -- `Rep.res e.symm D₀`, matching the codomain of `(indEquivRes e D₀).symm`),
  -- then relabel the single Shapiro `indIso` factor on the LHS via the
  -- coefficient-abstract helper `indIso_hom_relabel` at `ψ := (indEquivRes …).symm`
  -- (`ψ.hom = (indEquivRes …).inv`, `ψ.inv = (indEquivRes …).hom`).  The leading
  -- `map(F.map uA') ≫ map(J.hom)` factors and the trailing transport `T` are
  -- shared, so `Category.assoc` normalisation closes the goal.
  -- Unfold the sealed Shapiro codomain of `transportTailPrefix` too, so the comp
  -- junction-object annotations (`groupHomology (corLayerShapiroCoeff …) n`) are
  -- normalised to the literal `Rep.ind …` on both sides before `Category.assoc`.
  simp only [transportTailNormalForm, transportTailPrefix, corLayerShapiroCoeff,
    corLayerCoinvCoeff]
  rw [indIso_hom_relabel (corLayerSubgroup K U)
      (indEquivRes (corLayerEquiv K U)
        (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).symm n]
  simp only [Iso.symm_hom, Iso.symm_inv, Category.assoc]

open Classical in
/-- **Tate-free coefficient naturality of the homology restriction map**
`homologyRes`.

For a finite group `H`, a subgroup `S ≤ H`, and a morphism `f : X ⟶ Y` of
`H`-representations, the coefficient corestriction `groupHomology.map (id H) f`
commutes with `homologyRes _ S`, sliding to the restricted coefficient
corestriction `groupHomology.map (id S) (Res_S f)` on the target `Hₙ(S, ·)`:

    map (id H) f n ≫ homologyRes Y S n
      = homologyRes X S n ≫ map (id S) ((resFunctor S.subtype).map f) n.

This is a pure naturality fact with **no** homological Tate content: it follows
from the naturality of the `Res ⊣ Ind` adjunction unit
(`Rep.resIndAdjunction_unit_app`, whose components are exactly the
`(resCoindAdjunction).unit ≫ (indCoindIso).inv` composite that
`homologyRes_eq_map_unit_indIso` exposes) together with the coefficient
naturality of Shapiro's iso (`groupHomology.indIso_naturality`) and
functoriality of `groupHomology.map` (`map_id_comp`).

It is the Tate-free half of the transport-tail residual
(`corLayerCoeff_transport_tail_lhs_eq_normalForm`): applied at
`H := G ⧸ U`, `S := corLayerSubgroup K U`, `f := coeffNorm A U`, it slides the
front factor `map (id) (coeffNorm A U)` rightward across the shared Shapiro
chain, landing the norm on the induced coefficient.  The remaining
invariants↔coinvariants Tate-norm reconciliation is deferred to sibling
`…-3-2`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (Tate-free norm-naturality slide)
theorem homologyRes_naturality {H : Type u} [Group H] [Finite H]
    {X Y : Rep.{u} k H} (f : X ⟶ Y) (S : Subgroup H) (n : ℕ) :
    groupHomology.map (MonoidHom.id H) f n ≫ homologyRes Y S n
      = homologyRes X S n
        ≫ groupHomology.map (MonoidHom.id S) ((Rep.resFunctor S.subtype).map f) n := by
  classical
  -- Unfold both `homologyRes` factors to `map (id) (unit.app _) ≫ (homologyCoindIso _).hom`.
  -- The only *homological* naturality used is `homologyCoindIso_naturality` (coefficient
  -- naturality of Shapiro's `Coind` iso — a clean `coindMap`/`indMap` fact, no `𝟭` seam).
  -- The residual coefficient equation `f ≫ unit_Y = unit_X ≫ Coind(Res f)` is the
  -- naturality of the `Res ⊣ Coind` adjunction unit; it is discharged by `congrArg`
  -- through `groupHomology.map` (which resolves the `𝟭`-vs-`Rep.res id` / coind
  -- functor-application typing seam by defeq) rather than by an `rw`, which would fail
  -- to match the seamed coefficient carrier.
  rw [homologyRes, homologyRes]
  conv_rhs => rw [Category.assoc, ← homologyCoindIso_naturality, ← Category.assoc,
    ← groupHomology.map_id_comp]
  conv_lhs => rw [← Category.assoc, ← groupHomology.map_id_comp]
  congr 1
  exact congrArg (fun c => groupHomology.map (MonoidHom.id H) c n)
    ((Rep.resCoindAdjunction k S.subtype).unit.naturality f)

omit [DecidableEq G] in
/-- **Invariants-side identification of the transport-tail residual with the
common `K`-level Shapiro normal form** (`transportTailNormalForm`).

The LHS of `corLayerCoeff_homology_transport_tail` (the invariants-side
coefficient chain: `coeffNorm A U`, `homologyRes` on `Rep.quotientToInvariants A U` induced from
`L = corLayerSubgroup K U`, the `corLayerEquiv` relabel `tateLayerRelabelIso` and
the inclusion `fixedInclRes`) equals `transportTailNormalForm`.  Its `homologyRes`
factor is put into Shapiro `indIso` normal form via
`homologyRes_eq_map_unit_indIso` to expose the shared Shapiro `indIso` step.

This is the genuinely homological content of the tail: the coefficient norm
`coeffNorm A U : A_U ⟶ A^U` (invariants side) is *not* invertible as a
representation morphism, and matching the invariants-side Shapiro chain against
the coinvariants-side chain `transportTailNormalForm` (whose norm is
`coeffNorm C U'` inside `corLayerCoeffHomologyTransport`) uses finite-group Tate
acyclicity of induced modules together with the naturality of the norm under
Shapiro induction and the `corLayerEquiv` relabel.  Proof deferred. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (invariants-side normal form)
-- Proof length (62 lines, 11 of them tactics): the length is the commentary that pins the
-- frontier of the licensed `OPERATOR-ACCEPTED` hole for whoever fills it (TechDebt.md §22);
-- the tactic part is a short Tate-free normalisation. Nothing to extract until the hole is
-- filled; the strategy is not circular (it consumes only `homologyRes_naturality` and the
-- `CorLayerCoeffTransportRep` factorisation, neither of which depends on this theorem).
theorem corLayerCoeff_transport_tail_lhs_eq_normalForm (n : ℕ) [NeZero n] :
    haveI : Fintype ↥(U.subgroupOf K) := Fintype.ofFinite _
    haveI : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
    haveI : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
    groupHomology.map (MonoidHom.id (G ⧸ U)) (coeffNorm A U) n
        ≫ homologyRes (Rep.quotientToInvariants A U) (corLayerSubgroup K U) n
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (tateLayerRelabelIso A K) n).inv
        ≫ (groupHomology.functor k (K ⧸ U.subgroupOf K) n).map
            (fixedInclRes (A := A) (H := K) (U := U))
      = transportTailNormalForm A U K n := by
  have : Fintype ↥(U.subgroupOf K) := Fintype.ofFinite _
  have : Fintype ↥(corLayerSubgroup K U) := Fintype.ofFinite _
  have : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
  -- Consume the Tate-free sibling `…-3-1` slide: push the front norm factor
  -- `map (id) (coeffNorm A U)` across `homologyRes` onto the restricted
  -- coefficient `Res_L (coeffNorm A U)` on `Hₙ(L, ·)` (VERIFIED to compile).
  -- STEP 1 (Tate-free): push the front norm `map (id) (coeffNorm A U)` across
  -- `homologyRes` onto the restricted coefficient `Res_L (coeffNorm A U)` on
  -- `Hₙ(L, ·)` (`homologyRes_naturality`).
  rw [← Category.assoc,
      homologyRes_naturality (coeffNorm A U) (corLayerSubgroup K U) n]
  -- STEP 2 (Tate-free normalisation, checkpoint under CHECKPOINT-MODE grant
  -- 2026-07-26): bring BOTH sides to the coefficient-normal shape
  -- `map (id) · n ≫ <shared-Shapiro-tail>`.
  --  * RHS → `map (id) (transportTailCoeffR) n ≫ transportTailTailShared`
  --    (`transportTailNormalForm_eq_map_coeffR`, `CorLayerCoeffTransportRep`).
  --  * LHS `homologyRes` → Shapiro normal form exposing `indIso L (Res_L Q)`
  --    (`homologyRes_eq_map_unit_indIso`).
  rw [transportTailNormalForm_eq_map_coeffR,
      homologyRes_eq_map_unit_indIso]
  -- Slide the exposed Shapiro `indIso` past the restricted norm coefficient
  -- (`groupHomology.indIso_naturality`), then fold the two leading `map (id)`
  -- coefficient factors into one (`groupHomology.map_id_comp`).  Both are
  -- Tate-free bookkeeping; `slice_lhs` handles the re-association.
  slice_lhs 2 3 => rw [← groupHomology.indIso_naturality]
  slice_lhs 1 2 => rw [← groupHomology.map_id_comp]
  -- MAXIMAL Tate-free frontier.  Residual goal (both sides now
  -- `map (id_{G⧸U}) <coeff> n ≫ <shared Shapiro tail>`, the two `indIso` steps
  -- side by side):
  --   map (id) ψ n ≫ (indIso L (Res_L (Rep.quotientToInvariants A U)) n).hom
  --     ≫ (groupHomologyIsoOfCompatiblePair e (tateLayerRelabelIso A K) n).inv
  --     ≫ (functor k (K⧸U') n).map fixedInclRes
  --   = map (id) (transportTailCoeffR A U K) n ≫ transportTailTailShared A U K n,
  -- with ψ := (unit_Q ≫ indCoindIso.inv) ≫ indMap L.subtype (Res_L (coeffNorm A U)).
  -- The two side-by-side Shapiro tails differ ONLY in their L-coefficient module
  -- (LHS invariants `Res_L (A^U)`, ending in `fixedInclRes`; RHS coinvariants/
  -- induced, ending in the norm `coeffNorm C U'` inside `transportTailTailShared`);
  -- reconciling them is the irreducibly homological finite-group Tate acyclicity
  -- step (blueprint audit row 5), deferred.
  --
  -- ATOMS-LEVEL FRONTIER (checkpoint under CHECKPOINT-MODE grant 2026-07-26, coda S2):
  -- unfold the two RHS shared tails `transportTailTailShared` and
  -- `corLayerCoeffHomologyTransport` so the residual is expressed purely in the
  -- atoms the Tate mirror targets — in particular the trailing coefficient maps of
  -- the two side-by-side chains are now exposed side by side:
  --   LHS ends in `(functor k (K⧸U') n).map fixedInclRes`      (invariants inclusion),
  --   RHS ends in `(functor k (K⧸U') n).map (coeffNorm C U')`   (norm N_{U'}),
  -- with `C = Rep.res K.subtype A`, and each preceded by an
  -- `(groupHomologyIsoOfCompatiblePair e ·).inv` relabel — LHS `tateLayerRelabelIso A K`,
  -- RHS `corLayerCoinvCompatIso A U K`.  This is EXACTLY the isolated frontier of the
  -- audit-row-5 reconciliation; the next move (S8/S9/coda-S1 plan) is to route the RHS
  -- norm through the induced-ambient identification `quotientToCoinvariantsIndCorLayerIso`
  -- (`CoinvariantsIndCorLayer.lean`), then MIRROR `isIso_tateH0Norm_of_isInduced`
  -- (`Foundations/Induced.lean:819`) at the `n = 0` anchor `mackeyBase_match` and
  -- telescope up via `isIso_tateδ_of_acyclic_middle` fed `isZero_tateCohomology_ind_full`,
  -- transported to Tate degree `-(n+1)` via `tateCohomologyIsoGroupHomology`
  -- (`Foundations/Tate.lean:114`).  Tate content deferred.
  simp only [transportTailTailShared, corLayerCoeffHomologyTransport]
  -- Gate profinite-cohom-transport-tail-crux-OPERATOR-DECISION-GATE, 2026-07-20:
  -- transport-tail Tate-norm reconciliation.
  sorry -- OPERATOR-ACCEPTED

omit [DecidableEq G] in
/-- **Coefficient tail of `corLayerCoeff_homology_transport`, past the shared
coinflation prefix `coinflationHomology A U n`.**

Strictly-smaller obligation obtained after the machine-checked coinflation
naturality reduction in `corLayerCoeff_homology_transport`: both sides of that
identity factor through `coinflationHomology A U n`, and this lemma is the
equality of the two tails, as morphisms out of
`groupHomology (quotientToCoinvariants A U) n` (`Hₙ(G/U, A_U)`).  The norm
`coeffNorm A U` becomes invertible only after passing to homology (finite-group
Tate acyclicity of induced modules), so this residual identity carries the
genuinely homological content; its proof is deferred to a child task. -/
-- blueprint.tex profinite-cohom:functor-limit (b)
-- (coefficient tail past the shared coinflation prefix)
theorem corLayerCoeff_homology_transport_tail (n : ℕ) [NeZero n] :
    haveI : Fintype ↑(U.subgroupOf K) := Fintype.ofFinite _
    haveI : Fintype ↑(corLayerSubgroup K U) := Fintype.ofFinite _
    haveI : DecidableRel ⇑(QuotientGroup.rightRel K) := Classical.decRel _
    groupHomology.map (MonoidHom.id (G ⧸ U)) (coeffNorm A U) n
        ≫ homologyRes (Rep.quotientToInvariants A U) (corLayerSubgroup K U) n
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (tateLayerRelabelIso A K) n).inv
        ≫ (groupHomology.functor k (K ⧸ U.subgroupOf K) n).map
            (fixedInclRes (A := A) (H := K) (U := U))
      = transportTailPrefix A U K n
        ≫ (groupHomology.indIso (corLayerSubgroup K U)
            (corLayerCoinvCoeff A U K) n).hom
        ≫ corLayerCoeffHomologyTransport A U K n := by
  -- Both sides equal the common `K`-level Shapiro normal form
  -- `transportTailNormalForm A U K n`: the invariants-side chain via
  -- `corLayerCoeff_transport_tail_lhs_eq_normalForm` (sibling `…-3`, the
  -- Tate-norm content) and the coinvariants-side chain via
  -- `corLayerCoeff_transport_tail_rhs_eq_normalForm` (sibling `…-2`, the
  -- Shapiro/coinflation square).  `LHS = NF = RHS`.
  rw [corLayerCoeff_transport_tail_lhs_eq_normalForm,
      corLayerCoeff_transport_tail_rhs_eq_normalForm]

end CFT.ProfiniteCohomology
