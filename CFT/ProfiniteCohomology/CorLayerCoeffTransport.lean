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
  -- Slide both trailing `corLayerEquiv` relabels past their coefficient maps onto the
  -- common relabelled invariants coefficient `M := Res_{e⁻¹}(C^{U'})` on `L`
  -- (`groupHomologyIsoOfCompatiblePair_inv_naturality`); the compatibility squares are
  -- identities on carriers.
  -- The inclusion `ι : Res_L(A^U) ⟶ M = Res_{e⁻¹}(C^{U'})` (`A^U ⊆ A^{K∩U}`), abstracted
  -- behind its carrier equation so its equivariance proof stays out of the goal.
  obtain ⟨ι, hι⟩ : ∃ ι : Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U) ⟶
        Rep.res (corLayerEquiv K U).symm.toMonoidHom
          (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)),
      ∀ x, Subtype.val (ι.hom x) = Subtype.val x :=
    ⟨(Rep.ofHom ⟨Submodule.inclusion (invariants_le_res (A := A) (H := K) (U := U)),
        fun g => by
          have key : ∀ q : K ⧸ U.subgroupOf K,
              (Submodule.inclusion (invariants_le_res (A := A) (H := K) (U := U)))
                  ∘ₗ (Rep.res (corLayerSubgroup K U).subtype
                    (Rep.quotientToInvariants A U)).ρ (corLayerEquiv K U q)
                = (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).ρ q
                  ∘ₗ Submodule.inclusion (invariants_le_res (A := A) (H := K) (U := U)) := by
            intro q
            refine QuotientGroup.induction_on q ?_
            intro h
            ext a
            rfl
          have := key ((corLayerEquiv K U).symm g)
          simpa using this⟩ :
        Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U) ⟶
          Rep.res (corLayerEquiv K U).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))), fun _ => rfl⟩
  have hL : (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U) (tateLayerRelabelIso A K) n).inv
        ≫ (groupHomology.functor k (K ⧸ U.subgroupOf K) n).map
            (fixedInclRes (A := A) (H := K) (U := U))
      = groupHomology.map (MonoidHom.id (corLayerSubgroup K U))
          ι n
        ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
            (resSymmResSelfIso (corLayerEquiv K U)
              (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))) n).inv := by
    rw [groupHomology.functor_map]
    refine groupHomologyIsoOfCompatiblePair_inv_naturality _ _ _ _ _ ?_ n
    ext x
    exact hι x
  rw [Category.assoc, hL]
  simp only [groupHomology.functor_map]
  rw [groupHomologyIsoOfCompatiblePair_inv_naturality (corLayerEquiv K U)
      (corLayerCoinvCompatIso A U K)
      (resSymmResSelfIso (corLayerEquiv K U)
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)))
      ((Rep.resFunctor (corLayerEquiv K U).symm.toMonoidHom).map
        (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K))) _ (by rfl) n]
  -- Push both trailing `L`-coefficient maps back through Shapiro's iso and fold the
  -- coefficient corestrictions, so both sides read `map (id) Ψ n ≫ indIso L M ≫ relabel`.
  have hnat : ∀ {X Y : Rep.{u} k (corLayerSubgroup K U)} (f : X ⟶ Y),
      groupHomology.map (MonoidHom.id (G ⧸ U)) (Rep.indMap (corLayerSubgroup K U).subtype f) n
          ≫ (groupHomology.indIso (corLayerSubgroup K U) Y n).hom
        = (groupHomology.indIso (corLayerSubgroup K U) X n).hom
          ≫ groupHomology.map (MonoidHom.id (corLayerSubgroup K U)) f n := fun f => by
    convert groupHomology.indIso_naturality (corLayerSubgroup K U) f n using 10
  slice_rhs 3 4 => rw [← groupHomology.map_id_comp]
  slice_rhs 2 3 => rw [← hnat]
  slice_rhs 1 2 => rw [← groupHomology.map_id_comp]
  have key : ∀ (Ψ : (Rep.quotientToCoinvariantsFunctor (k := k) U).obj A ⟶
        Rep.ind (corLayerSubgroup K U).subtype
          (Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U)))
      (Ψ' : (Rep.quotientToCoinvariantsFunctor (k := k) U).obj A ⟶
        Rep.ind (corLayerSubgroup K U).subtype
          (Rep.res (corLayerEquiv K U).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)))),
      Ψ ≫ Rep.indMap (corLayerSubgroup K U).subtype ι = Ψ' →
      (groupHomology.map (MonoidHom.id (G ⧸ U)) Ψ n
          ≫ (@groupHomology.indIso k (G ⧸ U) _ _ (corLayerSubgroup K U)
              (fun a b => Classical.propDecidable (a = b))
              (Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U)) n).hom)
          ≫ groupHomology.map (MonoidHom.id (corLayerSubgroup K U)) ι n
        = groupHomology.map (MonoidHom.id (G ⧸ U)) Ψ' n
          ≫ (groupHomology.indIso (corLayerSubgroup K U)
              (Rep.res (corLayerEquiv K U).symm.toMonoidHom
                (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))) n).hom := by
    intro Ψ Ψ' hΨ
    rw [Category.assoc, ← groupHomology.indIso_naturality, ← Category.assoc,
      ← groupHomology.map_id_comp, hΨ]
    rw [show (fun a b => Classical.propDecidable (a = b) : DecidableEq (G ⧸ U)) = ‹_› from
      Subsingleton.elim _ _]
  refine Eq.trans ?_ (congrArg (fun x => x ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
      (resSymmResSelfIso (corLayerEquiv K U)
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))) n).inv)
      (key (open Classical in
        ((Rep.resCoindAdjunction k (corLayerSubgroup K U).subtype).unit.app
          (Rep.quotientToCoinvariants A U)
          ≫ (Rep.indCoindIso (Rep.res (corLayerSubgroup K U).subtype
            (Rep.quotientToCoinvariants A U))).inv)
          ≫ Rep.indMap (corLayerSubgroup K U).subtype
            ((Rep.resFunctor (corLayerSubgroup K U).subtype).map (coeffNorm A U))) _ ?hc))
  · exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
  case hc =>
  have hLx : ∀ x : A.V,
      ((open Classical in
        ((Rep.resCoindAdjunction k (corLayerSubgroup K U).subtype).unit.app
          (Rep.quotientToCoinvariants A U)
          ≫ (Rep.indCoindIso (Rep.res (corLayerSubgroup K U).subtype
            (Rep.quotientToCoinvariants A U))).inv)
          ≫ Rep.indMap (corLayerSubgroup K U).subtype
            ((Rep.resFunctor (corLayerSubgroup K U).subtype).map (coeffNorm A U)))
          ≫ Rep.indMap (corLayerSubgroup K U).subtype ι).hom
          (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x)
        = ∑ p : rightCosets (corLayerSubgroup K U),
            Representation.IndV.mk (corLayerSubgroup K U).subtype
              (Rep.res (corLayerEquiv K U).symm.toMonoidHom
                (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
              (Quotient.out p)
              (ι.hom ((coeffNorm A U).hom
                ((Rep.quotientToCoinvariants A U).ρ (Quotient.out p)
                  (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x)))) := by
    intro x
    have hu := indUnitCoeff_hom_apply (Rep.quotientToCoinvariants A U) (corLayerSubgroup K U)
      (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x)
    rw [indUnitCoeff] at hu
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hu ⊢
    rw [hu, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Rep.indMap_mk, Rep.indMap_mk]
    rfl
  have hRx : ∀ x : A.V,
      (transportTailCoeffR A U K ≫ Rep.indMap (corLayerSubgroup K U).subtype
          ((indEquivRes (corLayerEquiv K U)
              (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).hom
            ≫ (Rep.resFunctor (corLayerEquiv K U).symm.toMonoidHom).map
              (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)))).hom
          (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x)
        = ∑ q : rightCosets K,
            Representation.IndV.mk (corLayerSubgroup K U).subtype
              (Rep.res (corLayerEquiv K U).symm.toMonoidHom
                (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
              (QuotientGroup.mk' U (Quotient.out q))
              ((coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)).hom
                (Representation.Coinvariants.mk
                  ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype)
                  (A.ρ (Quotient.out q) x))) := by
    intro x
    refine (congrArg (fun v => (Rep.indMap (corLayerSubgroup K U).subtype
          ((indEquivRes (corLayerEquiv K U)
              (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).hom
            ≫ (Rep.resFunctor (corLayerEquiv K U).symm.toMonoidHom).map
              (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)))).hom v)
        (transportTailCoeffR_hom_mk A U K x)).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Rep.indMap_mk]
    have hi : ∀ v, (indEquivRes (corLayerEquiv K U)
          (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).hom.hom
          (Representation.IndV.mk (corLayerEquiv K U).toMonoidHom
            (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K)).ρ 1 v) = v := by
      intro v
      rw [indEquivRes_hom_mk, map_one, inv_one, map_one, Module.End.one_apply]
    exact congrArg _ (congrArg (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)).hom (hi _))
  have ext' : ∀ f g : (Rep.quotientToCoinvariantsFunctor (k := k) U).obj A ⟶
      Rep.ind (corLayerSubgroup K U).subtype
        (Rep.res (corLayerEquiv K U).symm.toMonoidHom
          (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))),
      (∀ x : A.V, f.hom (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x)
        = g.hom (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x)) → f = g := by
    intro f g h
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun z => ?_))
    induction z using Representation.Coinvariants.induction_on with | h x => exact h x
  refine ext' _ _ fun x => ?_
  rw [hRx]
  refine (hLx x).trans ?_
  clear hLx hRx hL key hnat ext'
  -- the `Ind` relation `⟦(l h) ⊗ l·m⟧ = ⟦h ⊗ m⟧`
  have hrel : ∀ (l : corLayerSubgroup K U) (h : G ⧸ U)
      (m : (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).V),
      Representation.IndV.mk (corLayerSubgroup K U).subtype
          (Rep.res (corLayerEquiv K U).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
          ((corLayerSubgroup K U).subtype l * h)
          ((Rep.res (corLayerEquiv K U).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ l m)
        = Representation.IndV.mk (corLayerSubgroup K U).subtype
          (Rep.res (corLayerEquiv K U).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ h m := by
    intro l h m
    have hgen : ∀ {Δ V : Type u} [Group Δ] (φ : corLayerSubgroup K U →* Δ) [AddCommGroup V]
        [Module k V] (ρ : Representation k (corLayerSubgroup K U) V) (g : corLayerSubgroup K U)
        (h : Δ) (a : V),
        Representation.IndV.mk φ ρ (φ g * h) (ρ g a) = Representation.IndV.mk φ ρ h a := by
      intro Δ V _ φ _ _ ρ g h a
      have := Representation.Coinvariants.mk_self_apply
        (Representation.tprod ((Representation.leftRegular k Δ).comp φ) ρ) g
        (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] a)
      simpa [Representation.tprod_apply, Representation.ofMulAction_single] using this
    exact hgen _ _ l h m
  -- the `K`-left-invariant summand `F g = ⟦ḡ ⊗ N_{U'}(g x)⟧`
  obtain ⟨F, hF⟩ : ∃ F : G → Representation.IndV (corLayerSubgroup K U).subtype
        (Rep.res (corLayerEquiv K U).symm.toMonoidHom
          (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ,
      ∀ g, F g = Representation.IndV.mk (corLayerSubgroup K U).subtype
          (Rep.res (corLayerEquiv K U).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
          (QuotientGroup.mk' U g)
          ((coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)).hom
            (Representation.Coinvariants.mk
              ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype) (A.ρ g x))) :=
    ⟨_, fun _ => rfl⟩
  have hFK : ∀ (κ : K) (g : G), F (κ * g) = F g := by
    intro κ g
    rw [hF, hF]
    conv_rhs => rw [← hrel (corLayerEquiv K U (QuotientGroup.mk κ))]
    congr 1
    rw [Rep.coe_res_obj_ρ', MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    refine Subtype.ext ?_
    change normEndo (Rep.res K.subtype A) (U.subgroupOf K) (A.ρ (κ * g) x)
      = A.ρ κ (normEndo (Rep.res K.subtype A) (U.subgroupOf K) (A.ρ g x))
    rw [map_mul, Module.End.mul_apply]
    exact (rho_comp_normEndo (Rep.res K.subtype A) (U.subgroupOf K) κ _).symm
  -- `F` only depends on the `K`-coset, and is computed at `u · g` (`u ∈ U`) by the class of `g`
  have hFout : ∀ g : G, F (Quotient.out (Quotient.mk (QuotientGroup.rightRel K) g)) = F g := by
    intro g
    have hmk : (Quotient.mk (QuotientGroup.rightRel K)
        (Quotient.out (Quotient.mk (QuotientGroup.rightRel K) g)) : rightCosets K)
        = Quotient.mk _ g := Quotient.out_eq _
    have hmem := QuotientGroup.rightRel_apply.mp (Quotient.exact hmk)
    have := hFK (⟨_, hmem⟩ : K)⁻¹ g
    rw [← this]
    congr 1
    simp
  have hFU : ∀ (u : U) (g : G), F ((u : G) * g)
      = Representation.IndV.mk (corLayerSubgroup K U).subtype
          (Rep.res (corLayerEquiv K U).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
          (QuotientGroup.mk' U g)
          ((coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)).hom
            (Representation.Coinvariants.mk
              ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype) (A.ρ ((u : G) * g) x))) := by
    intro u g
    rw [hF, map_mul, show QuotientGroup.mk' U (u : G) = 1 from (QuotientGroup.eq_one_iff _).mpr u.2,
      one_mul]
  simp only [← hF]
  classical
  rw [← Fintype.sum_fiberwise (corLayerRefine K U) (fun q => F (Quotient.out q))]
  refine Fintype.sum_equiv (corLayerRightCosetEquiv K U) _ _ fun c => ?_
  rw [← Fintype.sum_equiv (corLayerFiberEquiv K U (corLayerRightCosetEquiv K U c))
    (fun u => F (Quotient.out ((corLayerFiberEquiv K U (corLayerRightCosetEquiv K U c) u :
      { q : rightCosets K // corLayerRefine K U q = corLayerRightCosetEquiv K U c }) :
        rightCosets K))) _ (fun _ => rfl)]
  have hfib : ∀ u : rightCosets (K.subgroupOf U),
      F (Quotient.out ((corLayerFiberEquiv K U (corLayerRightCosetEquiv K U c) u :
        { q : rightCosets K // corLayerRefine K U q = corLayerRightCosetEquiv K U c }) :
          rightCosets K))
        = F (((Quotient.out u : U) : G) * Quotient.out (corLayerRightCosetEquiv K U c)) := by
    intro u
    rw [corLayerFiberEquiv_apply_coe]
    conv_lhs => rw [← Quotient.out_eq u]
    rw [corLayerFiberFun_mk, hFout]
  -- match the single `L`-coset term: `w := out (E c)` and `g₀ := out (out c)` differ by `K·U`
  obtain ⟨g₀, hg₀, hmem⟩ : ∃ g₀ : G, QuotientGroup.mk' U g₀ = Quotient.out c ∧
      Quotient.out (corLayerRightCosetEquiv K U c) * g₀⁻¹ ∈ K ⊔ U :=
    ⟨corLayerLiftToG K U c, QuotientGroup.out_eq' _, corLayerRightCosetEquiv_out_mem K U c⟩
  rw [← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at hmem
  obtain ⟨kk, hk, uu, hu, hku⟩ := hmem
  have hw : Quotient.out (corLayerRightCosetEquiv K U c) = kk * uu * g₀ := by
    rw [hku]; group
  have hinv : normEndo A U (A.ρ g₀ x) ∈
      Representation.invariants ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype) := by
    rw [Representation.mem_invariants]
    intro s
    exact (Representation.mem_invariants _ _).1 (normEndo_mem_invariants A U _)
      ⟨_, Subgroup.mem_subgroupOf.mp s.2⟩
  obtain ⟨m0, hm0⟩ : ∃ m0 : (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)).V,
      (m0 : A.V) = normEndo A U (A.ρ g₀ x) := ⟨⟨_, hinv⟩, rfl⟩
  have hblock : (∑ u : rightCosets (K.subgroupOf U),
      F (Quotient.out ((corLayerFiberEquiv K U (corLayerRightCosetEquiv K U c) u :
        { q : rightCosets K // corLayerRefine K U q = corLayerRightCosetEquiv K U c }) :
          rightCosets K)))
      = Representation.IndV.mk (corLayerSubgroup K U).subtype
          (Rep.res (corLayerEquiv K U).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
          (QuotientGroup.mk' U (Quotient.out (corLayerRightCosetEquiv K U c)))
          ((Rep.res (corLayerEquiv K U).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
            (corLayerEquiv K U (QuotientGroup.mk (⟨kk, hk⟩ : K))) m0) := by
    simp only [hfib, hFU]
    rw [← map_sum]
    congr 1
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    have hc := canonMid_eq_normEndo A K U c x
    rw [canonMid] at hc
    convert hc using 1
    · exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl
    · have h1 : normEndo A U (A.ρ kk (A.ρ uu (A.ρ g₀ x))) = A.ρ kk (normEndo A U (A.ρ g₀ x)) := by
        rw [← rho_comp_normEndo, normEndo_comp_rho A U ⟨uu, hu⟩]
      rw [hw, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, ← hm0]
      rfl
  have hmk : QuotientGroup.mk' U (Quotient.out (corLayerRightCosetEquiv K U c))
      = (corLayerSubgroup K U).subtype (corLayerEquiv K U (QuotientGroup.mk (⟨kk, hk⟩ : K)))
        * Quotient.out c := by
    conv_lhs => rw [hw]
    rw [map_mul, map_mul,
      show QuotientGroup.mk' U uu = 1 from (QuotientGroup.eq_one_iff _).mpr hu, mul_one, hg₀]
    rfl
  rw [hblock]
  refine Eq.trans ?_ ((congrArg (fun h => Representation.IndV.mk (corLayerSubgroup K U).subtype
      (Rep.res (corLayerEquiv K U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ h
      ((Rep.res (corLayerEquiv K U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
        (corLayerEquiv K U (QuotientGroup.mk (⟨kk, hk⟩ : K))) m0)) hmk).trans
    (hrel (corLayerEquiv K U (QuotientGroup.mk (⟨kk, hk⟩ : K))) (Quotient.out c) m0)).symm
  congr 1
  refine Subtype.ext ?_
  rw [hι, hm0, ← hg₀]
  rfl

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
