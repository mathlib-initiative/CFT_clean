/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyMackeyCoinvariantsBase

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyIndIsoBaseCoinvariants


/-!
# Base-degree (`n = 0`) `H0Iso` characterization of the coinvariants Mackey side

SIDE-B half of the base-degree homology Mackey bridge (parent
`…-1-2-1-2`, child `…-2`).  Fix a finite group `G`, `A : Rep k G`, a normal
subgroup `U ⊴ G`, and a subgroup `K ≤ G`; write `C := Rep.res K.subtype A`,
`U' := U.subgroupOf K`, `L := corLayerSubgroup K U`, and
`T := Rep.quotientToInvariants C U' = A^{K∩U}`.

The base value of the coinvariants Mackey side
`homologyMackeyCoinvariantsSide A U K 0`, after the `groupHomology.H0Iso`
coinvariants↔`H₀` identifications on both ends, is a *composite of coinvariants
coefficient maps* (`restrictNormCoeffComposite`): coinflation
(`A.toCoinvariantsMkQ`), the adjunction unit `indUnitCoeff`, the cross-quotient
base change `quotientToCoinvariantsIndCorLayerIso`, the Shapiro coset-sum trace
`indTraceCoinv` (`HomologyIndIsoBaseCoinvariants.lean`, prerequisite
`…-h2`), the `corLayerEquiv` relabel `coinvRelabelCorLayer` (built from the H1
handle `groupHomologyIsoOfCompatiblePair_inv_H0π`, prerequisite `…-h1`), and the
coefficient norm `coeffNorm C U'`.

This module discharges the **entire homological transport** at `n = 0`
(`homologyMackeyCoinvariantsSide_zero_H0π_push`, sorry-free): pushing
`groupHomology.H0π A` through all six factors via `groupHomology.H0π_comp_map`,
`map_id_comp_H0Iso_hom`, and the two landed base-degree handles.  The remaining
obligation is the *pure coinvariants-level* double-coset identity
`restrictNormCoeffComposite_apply` — that this composite coefficient map sends
`Coinvariants.mk A.ρ x` to `Coinvariants.mk _ (invLiftRestrictNormSumK A U K x)`
(the ∑-over-`rightCosets K` of `U'`-norms of restrictions) — deferred to the
child proof task; it carries no homology, only representation-level algebra.

## Reuse

`homologyMackeyCoinvariantsSide` / `coinvTransportPrefix` /
`transportTailPrefix` (`HomologyMackeySides.lean`, `CorLayerCoeffTransport.lean`),
`indTraceCoinv` / `H0π_comp_indIso_zero_hom_comp_H0Iso_hom`
(`HomologyIndIsoBaseCoinvariants.lean`),
`groupHomologyIsoOfCompatiblePair_inv_H0π` (`Foundations/HomologyGroupIso.lean`),
`coeffNorm` / `coinflationHomology` (`Deflation.lean`),
`invLiftRestrictNormSumK` (`HomologyMackeyCoinvariantsBase.lean`),
`groupHomology.H0π` / `H0Iso` / `H0π_comp_map` / `map_id_comp_H0Iso_hom`
(Mathlib `GroupHomology.LowDegree` / `Functoriality`).

-- blueprint.tex profinite-cohom:functor-limit (b) (base-degree coinvariants Mackey side)
-/

@[expose] public section

open CategoryTheory Rep Representation TateCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]
  (A : Rep k G) (U : Subgroup G) [U.Normal]
  (K : Subgroup G) [Finite K]

/-- **The `corLayerEquiv` relabel on `H₀`/coinvariants** `(corLayerCoinvCoeff)_L ⟶
(C_{U'})_{K⧸U'}`, the coinvariants-level shadow of the compatible-pair relabel iso
`groupHomologyIsoOfCompatiblePair (corLayerEquiv K U) (corLayerCoinvCompatIso …)`
(its `.inv`), conjugated by `groupHomology.H0Iso` on both ends.  Characterised on
representatives by the H1 base-degree handle
`groupHomologyIsoOfCompatiblePair_inv_H0π`
(`Foundations/HomologyGroupIso.lean`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (corLayerEquiv relabel on coinvariants)
@[implicit_reducible]
noncomputable def coinvRelabelCorLayer :
    (coinvariantsFunctor k (corLayerSubgroup K U)).obj (corLayerCoinvCoeff A U K) ⟶
      (coinvariantsFunctor k (↥K ⧸ U.subgroupOf K)).obj
        (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K)) :=
  (groupHomology.H0Iso (corLayerCoinvCoeff A U K)).inv
    ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
        (corLayerCoinvCompatIso A U K) 0).inv
    ≫ (groupHomology.H0Iso
        (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).hom

/-- **Composite coinvariants coefficient map** `A ⟶ T_{K⧸U'}` (`T := A^{K∩U}`) that
the base value of the coinvariants Mackey side reduces to under `H0Iso`.  Composite
of: coinflation (`toCoinvariantsMkQ`), the adjunction unit `indUnitCoeff`, the
cross-quotient base change, the Shapiro coset-sum trace `indTraceCoinv`, the
`corLayerEquiv` relabel `coinvRelabelCorLayer`, and the coefficient norm
`coeffNorm C U'`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (composite coinvariants coefficient map)
@[implicit_reducible]
noncomputable def restrictNormCoeffComposite :
    ModuleCat.of k A.V ⟶ (coinvariantsFunctor k (↥K ⧸ U.subgroupOf K)).obj
      (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)) :=
  (A.toCoinvariantsMkQ U).toModuleCatHom
    ≫ ((quotientToCoinvariantsFunctor k U).map (indUnitCoeff A K)).toModuleCatHom
    ≫ (quotientToCoinvariantsIndCorLayerIso A U K).hom.toModuleCatHom
    ≫ (coinvariantsMk k (G ⧸ U)).app
        (Rep.ind (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K))
    ≫ indTraceCoinv (corLayerSubgroup K U) (corLayerCoinvCoeff A U K)
    ≫ coinvRelabelCorLayer A U K
    ≫ (coinvariantsFunctor k (↥K ⧸ U.subgroupOf K)).map
        (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K))

set_option backward.isDefEq.respectTransparency false in
/-- **Machine-checked homological push (`n = 0`).**  Pushing `groupHomology.H0π A`
through the coinvariants Mackey side and the target `H0Iso` collapses the entire
six-factor homological transport to the composite coinvariants coefficient map
`restrictNormCoeffComposite`.  Sorry-free: it uses only `groupHomology.H0π_comp_map`
(coinflation and the two `transportTailPrefix` factors), `map_id_comp_H0Iso_hom`
(`coeffNorm` tail), and the two landed base-degree handles
`H0π_comp_indIso_zero_hom_comp_H0Iso_hom` (Shapiro) and
`groupHomologyIsoOfCompatiblePair_inv_H0π` (relabel, via `coinvRelabelCorLayer`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (base-degree homological push)
theorem homologyMackeyCoinvariantsSide_zero_H0π_push :
    groupHomology.H0π A ≫ homologyMackeyCoinvariantsSide A U K 0
        ≫ (groupHomology.H0Iso
          (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).hom
      = restrictNormCoeffComposite A U K := by
  -- Match the `DecidableEq (G ⧸ U)` instance used by `coinvTransportPrefix`
  -- (`Classical.decEq`), transparently so the `indIso` occurrences unify.
  let : DecidableEq (G ⧸ U) := Classical.decEq _
  -- `H0π(ind) ≫ indIso.hom = coinvariantsMk(ind) ≫ indTraceCoinv ≫ H0Iso(cc).inv`
  -- (from the landed Shapiro base-degree handle `H0π_comp_indIso…`).
  have h2' : groupHomology.H0π (Rep.ind (corLayerSubgroup K U).subtype
        (corLayerCoinvCoeff A U K)) ≫ (groupHomology.indIso (corLayerSubgroup K U)
          (corLayerCoinvCoeff A U K) 0).hom
      = ((coinvariantsMk k (G ⧸ U)).app _ ≫ indTraceCoinv (corLayerSubgroup K U)
          (corLayerCoinvCoeff A U K)) ≫ (groupHomology.H0Iso (corLayerCoinvCoeff A U K)).inv := by
    rw [Iso.eq_comp_inv, Category.assoc,
      H0π_comp_indIso_zero_hom_comp_H0Iso_hom (corLayerSubgroup K U) (corLayerCoinvCoeff A U K)]
  -- `transportTailPrefix`'s codomain is now the sealed Shapiro core `corLayerShapiroCoeff`;
  -- unfold it here so the `H0π` carrier reads the literal `Rep.ind …` matching `h2'`.
  simp only [homologyMackeyCoinvariantsSide, coinvTransportPrefix, transportTailPrefix,
    corLayerShapiroCoeff, corLayerCoeffHomologyTransport, coinflationHomology]
  simp only [groupHomology.coinfNatTrans_app, groupHomology.functor_map, Category.assoc]
  rw [groupHomology.H0π_comp_map_assoc, groupHomology.H0π_comp_map_assoc,
    groupHomology.H0π_comp_map_assoc, groupHomology.map_id_comp_H0Iso_hom]
  rw [restrictNormCoeffComposite, coinvRelabelCorLayer]
  simp only [Category.assoc]
  rw [← reassoc_of% h2']

omit [Finite ↥K] in
/-- **Coset-sum formula for the adjunction unit `indUnitCoeff`.**  The `Res⊣Coind`
adjunction unit at `A`, transported to `Ind` via the finite-index `indCoindIso`,
spreads `x` over the right cosets of `K`. -/
-- blueprint.tex foundations:tate-cor-res (Prop 1.20) (unit spreads over the K-cosets)
theorem indUnitCoeff_hom_apply (x : A.V) :
    (indUnitCoeff A K).hom x
      = ∑ q : rightCosets K,
          Representation.IndV.mk K.subtype (Rep.res K.subtype A).ρ (Quotient.out q)
            (A.ρ (Quotient.out q) x) := by
  classical
  rw [indUnitCoeff]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  simp only [← Representation.IntertwiningMap.coe_toLinearMap]
  change Rep.coindToInd (Rep.res K.subtype A)
      ((Rep.Hom.hom ((Rep.resCoindAdjunction k K.subtype).unit.app A)).toLinearMap x) = _
  rw [Rep.coindToInd_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => rw [← Quotient.out_eq q]
  rw [Quotient.liftOn_mk]
  have hv : (((Rep.resCoindAdjunction k K.subtype).unit.app A).hom x).1 (Quotient.out q)
      = A.ρ (Quotient.out q) x := by
    simp only [Adjunction.mkOfHomEquiv_unit_app]
    rfl
  exact congrArg _ hv

set_option linter.unusedDecidableInType false in
open MonoidalCategory in
/-- **The induced-side right-unitor inverse on a coinvariants generator.**
`⟦x⟧ ↦ ⟦x ⊗ₜ 1⟧`, phrased through `coinvariantsTensorMk` so the `⊗`/`tprod`
normal form matches Mathlib's coinvariants-tensor lemmas without forcing the
induced representation's `whnf`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (right-unitor inverse on coinvariants)
lemma coinvTensorTrivialIso_inv_mk {Γ : Type u} [Group Γ] [DecidableEq Γ]
    (A : Rep.{u} k Γ) (x : A.V) :
    (coinvTensorTrivialIso A).inv.hom (Representation.Coinvariants.mk A.ρ x)
      = coinvariantsTensorMk A (Rep.trivial k Γ k) x 1 := by
  change Representation.Coinvariants.map A.ρ (A ⊗ Rep.trivial k Γ k).ρ ((ρ_ A).inv.hom)
      (Representation.Coinvariants.mk A.ρ x) = _
  rw [Representation.Coinvariants.map_mk]
  rfl

set_option linter.unusedDecidableInType false in
open MonoidalCategory in
/-- **The base-side right-unitor on a coinvariants-tensor generator.**
`⟦w ⊗ₜ 1⟧ ↦ ⟦w⟧`, again in `coinvariantsTensorMk`/`tprod` normal form. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (right-unitor on coinvariants)
lemma coinvTensorTrivialIso_hom_coinvariantsTensorMk {Γ : Type u} [Group Γ] [DecidableEq Γ]
    (A : Rep.{u} k Γ) (w : A.V) :
    (coinvTensorTrivialIso A).hom.hom (coinvariantsTensorMk A (Rep.trivial k Γ k) w 1)
      = Representation.Coinvariants.mk A.ρ w := by
  change Representation.Coinvariants.map (A ⊗ Rep.trivial k Γ k).ρ A.ρ ((ρ_ A).hom.hom)
      (Representation.Coinvariants.mk (A ⊗ Rep.trivial k Γ k).ρ (w ⊗ₜ[k] (1 : k))) = _
  rw [Representation.Coinvariants.map_mk]
  change Representation.Coinvariants.mk A.ρ ((1 : k) • w) = _
  rw [one_smul]

open scoped Classical in
-- BUMP: A.1 — `indTraceCoinv` is *defined* through the `Rep.res S.subtype (Rep.trivial k H k)`
-- ≡ `Rep.trivial k S k` seam, so `ModuleCat.hom_comp` cannot split the composite at `implicit`.
attribute [local implicit_reducible] Representation.trivial in
set_option linter.unusedDecidableInType false in
-- blueprint.tex profinite-cohom:functor-limit (b) (Shapiro base-degree trace on generators)
/-- **The Shapiro trace `indTraceCoinv` on an induced-module generator.**  On the
coinvariants class of `IndV.mk h a`, the genuine degree-`0` Shapiro coinvariants
trace `(Ind_S^G C)_G ⟶ C_S` drops the group representative `h` and returns the
coinvariants class of `a`.

The proof threads the three `indTraceCoinv` factors while keeping everything in
the `coinvariantsTensorMk`/`Representation.tprod` normal form, so the
`⊗`-vs-`tprod` defeq is never discharged with the induced representation
unfolded (which used to blow up `whnf`): the induced-side right-unitor inverse
(`coinvTensorTrivialIso_inv_mk`) lands on a `coinvariantsTensorMk` generator, the
Shapiro map `Rep.coinvariantsTensorIndHom_mk_tmul_indVMk` drops `h`, and the
base-side right-unitor (`coinvTensorTrivialIso_hom_coinvariantsTensorMk`) returns
`⟦a⟧`. -/
theorem indTraceCoinv_mk_indVMk {H : Type u} [Group H]
    (S : Subgroup H) (D : Rep.{u} k S) (h : H) (a : D.V) :
    (indTraceCoinv S D).hom
        (Representation.Coinvariants.mk (Rep.ind S.subtype D).ρ
          (Representation.IndV.mk S.subtype D.ρ h a))
      = Representation.Coinvariants.mk D.ρ a := by
  rw [indTraceCoinv]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Factor 1: the induced-side right-unitor inverse.  Factors 1 and 3 keep `erw`: the goal
  -- carries the `Rep.res S.subtype (Rep.trivial k H k)` spelling of the trivial factor, which
  -- `rw` cannot match against the lemmas' `Rep.trivial` (`sweep_erw.py run`: 0 of 2 demotable).
  erw [coinvTensorTrivialIso_inv_mk (Rep.ind S.subtype D)
    (Representation.IndV.mk S.subtype D.ρ h a)]
  -- Factor 2: the coinvariants Shapiro map drops the representative `h`.
  rw [Rep.coinvariantsTensorIndHom_mk_tmul_indVMk S.subtype h a 1]
  rw [Rep.trivial_ρ_apply]
  -- Factor 3: the base-side right-unitor returns the class of `a`.
  erw [coinvTensorTrivialIso_hom_coinvariantsTensorMk D a]

omit [Finite G] [Finite ↥K] in
/-- **The `corLayerEquiv` relabel `coinvRelabelCorLayer` on representatives.**  Since
the underlying relabel iso `corLayerCoinvCompatIso` is carried by the identity linear
map (`resSymmResSelfIso`), the relabel acts as the identity on coinvariant
representatives. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (corLayerEquiv relabel on representatives)
theorem coinvRelabelCorLayer_mk (b : (corLayerCoinvCoeff A U K).V) :
    (coinvRelabelCorLayer A U K).hom
        (Representation.Coinvariants.mk (corLayerCoinvCoeff A U K).ρ b)
      = Representation.Coinvariants.mk
          (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K)).ρ b := by
  rw [coinvRelabelCorLayer]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- factor 1: `(H0Iso _).inv (mk b) = H0π b`
  have hinv : (groupHomology.H0Iso (corLayerCoinvCoeff A U K)).inv.hom
        (Representation.Coinvariants.mk (corLayerCoinvCoeff A U K).ρ b)
      = (groupHomology.H0π (corLayerCoinvCoeff A U K)).hom b := by
    have h := congrArg (fun f => ModuleCat.Hom.hom f b)
      (groupHomology.coinvariantsMk_comp_H0Iso_inv (A := corLayerCoinvCoeff A U K))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  rw [hinv]
  -- factor 2: push `H0π` through the compat-pair `.inv` via the H1 handle
  have hpush := congrArg (fun f => ModuleCat.Hom.hom f b)
    (TateCohomology.groupHomologyIsoOfCompatiblePair_inv_H0π (corLayerEquiv K U)
      (corLayerCoinvCompatIso A U K))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hpush
  rw [hpush]
  -- factor 3: `(H0Iso _).hom (H0π y) = mk y`
  have hfin : ∀ y, (groupHomology.H0Iso
        (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).hom.hom
        ((groupHomology.H0π
          (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).hom y)
      = Representation.Coinvariants.mk
          (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K)).ρ y := by
    intro y
    have h := congrArg (fun f => ModuleCat.Hom.hom f y)
      (groupHomology.H0π_comp_H0Iso_hom
        (A := quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K)))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  rw [hfin]
  -- the relabel iso is carried by the identity linear map
  rfl

/-- **`Hom.toModuleCatHom` on an element = underlying `Rep.Hom.hom`.**  Definitional
bridge (`rfl`) stated with *general* representations `X Y` so that its use as a
rewrite/`erw` on the composite of `restrictNormCoeffComposite` never forces the
induced-coinvariants `whnf` of the specialised `ind`/coinvariants carrier types. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (toModuleCatHom coe bridge)
private lemma hom_toModuleCatHom_apply {H : Type u} [Group H] {X Y : Rep k H}
    (f : X ⟶ Y) (v : X.V) :
    (ModuleCat.Hom.hom (Hom.toModuleCatHom f)) v = f.hom v := rfl

/-- **`quotientToCoinvariantsFunctor` on a coinvariant generator.**  Definitional
(`rfl`) but stated with *general* representations `X Y` (mirrors
`quotientToCoinvariantsFunctor_hom_mk` in `HomologyMackeySidesDelta.lean`, not imported
here) so the specialised `Rep.ind` carrier is never `whnf`'d during the assembly. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (coinvariants functoriality on generators)
private lemma quotientToCoinvariantsFunctor_map_mk_gen {H : Type u} [Group H]
    (S : Subgroup H) [S.Normal] {X Y : Rep k H} (ψ : X ⟶ Y) (v : X) :
    ((Rep.quotientToCoinvariantsFunctor (k := k) S).map ψ).hom
        (Representation.Coinvariants.mk (X.ρ.comp S.subtype) v)
      = Representation.Coinvariants.mk (Y.ρ.comp S.subtype) (ψ.hom v) := rfl

-- BUMP: A.1 — `restrictNormCoeffComposite` is *defined* through the
-- `(quotientToCoinvariantsFunctor k U).obj A` ≡ `Coinvariants (A.ρ.comp U.subtype)` seam.
-- With `restrictNormCoeffComposite`, `coinvRelabelCorLayer`, `indTraceCoinv` all
-- `@[implicit_reducible]` the marker is still needed: without it `simp only [ModuleCat.hom_comp,
-- LinearMap.comp_apply]` stops at that junction and the `erw` below finds no pattern (2026-10).
set_option backward.isDefEq.respectTransparency.types false in
-- blueprint.tex profinite-cohom:functor-limit (b) (base-degree double-coset coefficient identity)
/-- **Base-degree coinvariants double-coset identity** (crux; deferred to the
assembly child `…-2`).  The composite coinvariants coefficient map
`restrictNormCoeffComposite` sends the `U`-coinvariants class `Coinvariants.mk A.ρ x`
to the coinvariants class of the canonical `A^{K∩U}`-lift `invLiftRestrictNormSumK
A U K x` of the `U'`-norm side `restrictNormSumK A K U x` (∑ over `rightCosets K` of
`U'`-norms of restrictions).  This carries the double-coset/Mackey correction at the
*representation* level.

The factor-by-factor reduction route is: factor 1 = `A.toCoinvariantsMkQ U`
(`Coinvariants.mk`), factor 2 = `quotientToCoinvariantsFunctor_map_mk_gen` +
`indUnitCoeff_hom_apply` (the coset sum), factor 3 =
`quotientToCoinvariantsIndCorLayerIso_hom_mk`, factor 4 = `coinvariantsMk_app_hom`
(`Coinvariants.mk`), factor 5 = `indTraceCoinv_mk_indVMk` (Shapiro), factor 6 =
`coinvRelabelCorLayer_mk` (relabel), factor 7 = `Coinvariants.map_mk` +
`coeffNorm`/`Coinvariants.lift` ↦ `normToInvariants`.

The defeq obstruction (the induced-coinvariants `⊗`/`Representation.tprod` `whnf`
blow-up flagged in the parent notes) is dodged in two ways: (i) the
`Hom.toModuleCatHom` coe forms of factors 1–3 are normalised to `Rep.Hom.hom` via
the general `rfl` bridge `hom_toModuleCatHom_apply` (`erw`, cheap because the carrier
types stay variables); (ii) the tail factors 5–7 are chained on the per-coset
generator via `congrArg`/`Eq.trans` in *term* mode — where function application
absorbs the raw-`Coinvariants`-vs-`coinvariantsFunctor.obj` defeq automatically —
rather than via `rw`, whose motive re-check fails at `instances` transparency across
that boundary. -/
theorem restrictNormCoeffComposite_apply (x : A.V) :
    (restrictNormCoeffComposite A U K).hom x
      = Representation.Coinvariants.mk _ (invLiftRestrictNormSumK A U K x) := by
  -- Length (≈60 lines): necessary — seven factors, each evaluated on a generator.  The per-factor
  -- lemmas are already extracted (`indUnitCoeff_hom_apply`, `quotientToCoinvariantsIndCorLayerIso_
  -- hom_mk`, `indTraceCoinv_mk_indVMk`, `coinvRelabelCorLayer_mk`); what remains is spelling the
  -- `h5`–`h7` instances so the tail chains in term mode (a `rw` motive fails across the
  -- coinvariants-carrier boundary).  Construction: `restrictNormCoeffComposite` is a `ModuleCat`
  -- composite of `toModuleCatHom` coercions, which is what forces the `erw` normalisation; a
  -- `Rep`-level definition would remove it, but its statement is fixed by port-source.  Strategy:
  -- direct factor-by-factor evaluation, not circular.
  classical
  rw [restrictNormCoeffComposite]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  -- Normalise the `Hom.toModuleCatHom` coe forms of factors 1–3 to `Rep.Hom.hom`.
  -- factor 1 matches syntactically; factors 2–3 carry the `(quotientToCoinvariantsFunctor k U).obj`
  -- / `Rep.ind` carrier spellings, where `rw` fails (`sweep_erw.py run`, 2026-10): `erw` kept.
  rw [hom_toModuleCatHom_apply]
  erw [hom_toModuleCatHom_apply, hom_toModuleCatHom_apply]
  -- Factor 1: coinflation `toCoinvariantsMkQ` = `Coinvariants.mk`.  Mathlib has no apply lemma
  -- for the abbrev `Rep.toCoinvariantsMkQ` (a `Rep.ofHom` of a structure literal); `Rep.hom_ofHom`
  -- + unfolding the abbrev + `IntertwiningMap.coe_mk` leaves the literal's `FunLike` coe, which
  -- `coe_mk` does not match (tried, 2026-10), so the reducible `rfl` stays.
  rw [show (Hom.hom (A.toCoinvariantsMkQ U)) x
        = Representation.Coinvariants.mk (A.ρ.comp U.subtype) x from rfl]
  -- Factor 2: `quotientToCoinvariantsFunctor` functoriality + the `indUnitCoeff` coset sum.
  rw [quotientToCoinvariantsFunctor_map_mk_gen, indUnitCoeff_hom_apply]
  -- Distribute all the (linear) factors over the coset sum, and expand the target lift.
  simp only [map_sum]
  rw [invLiftRestrictNormSumK, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  -- Factor 3: the cross-quotient base change on the induction generator.
  rw [quotientToCoinvariantsIndCorLayerIso_hom_mk]
  set a₀ := Representation.Coinvariants.mk
      ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype) ((A.ρ (Quotient.out q)) x) with ha₀
  -- Factor 5 (with factor 4 `coinvariantsMk` folded in): Shapiro trace drops the representative.
  have h5 :
      (ModuleCat.Hom.hom (indTraceCoinv (corLayerSubgroup K U) (corLayerCoinvCoeff A U K)))
        ((ModuleCat.Hom.hom ((coinvariantsMk k (G ⧸ U)).app
            (Rep.ind (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K))))
          (Representation.IndV.mk (corLayerSubgroup K U).subtype (corLayerCoinvCoeff A U K).ρ
            ((QuotientGroup.mk' U) (Quotient.out q)) a₀))
        = Representation.Coinvariants.mk (corLayerCoinvCoeff A U K).ρ a₀ :=
    indTraceCoinv_mk_indVMk (corLayerSubgroup K U) (corLayerCoinvCoeff A U K)
      ((QuotientGroup.mk' U) (Quotient.out q)) a₀
  -- Factor 6: the `corLayerEquiv` relabel is the identity on representatives.
  have h6 :
      (ModuleCat.Hom.hom (coinvRelabelCorLayer A U K))
        (Representation.Coinvariants.mk (corLayerCoinvCoeff A U K).ρ a₀)
        = Representation.Coinvariants.mk
            (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K)).ρ a₀ :=
    coinvRelabelCorLayer_mk A U K a₀
  -- Factor 7: the coefficient norm `coeffNorm` on the coinvariant generator = `normToInvariants`.
  have h7 :
      (ModuleCat.Hom.hom ((coinvariantsFunctor k (↥K ⧸ U.subgroupOf K)).map
          (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K))))
        (Representation.Coinvariants.mk
            (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K)).ρ a₀)
        = Representation.Coinvariants.mk
            (Representation.quotientToInvariants (MonoidHom.comp A.ρ K.subtype)
              (U.subgroupOf K))
            ((normToInvariants (Rep.res K.subtype A) (U.subgroupOf K))
              ((A.ρ (Quotient.out q)) x)) :=
    (Representation.Coinvariants.map_mk
        ((coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)).hom) a₀).trans
      (congrArg (Representation.Coinvariants.mk _) (Subtype.ext
        ((coeffNorm_hom_apply_mk (Rep.res K.subtype A) (U.subgroupOf K) _).trans
          (normToInvariants_coe (Rep.res K.subtype A) (U.subgroupOf K) _).symm)))
  -- Chain factors 5–7 in term mode (defeq across the coinvariants-carrier boundary).
  exact (congrArg (fun z =>
      (ModuleCat.Hom.hom ((coinvariantsFunctor k (↥K ⧸ U.subgroupOf K)).map
          (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K))))
        ((ModuleCat.Hom.hom (coinvRelabelCorLayer A U K)) z)) h5).trans
    ((congrArg (fun z =>
      (ModuleCat.Hom.hom ((coinvariantsFunctor k (↥K ⧸ U.subgroupOf K)).map
          (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)))) z) h6).trans h7)

/-- **Base-degree (`n = 0`) `H0Iso` characterization of the coinvariants Mackey
side** (THE deliverable).  Transporting `homologyMackeyCoinvariantsSide A U K 0`
through `groupHomology.H0Iso` sends the `H₀`-class of `x` to the coinvariants class
of the canonical `A^{K∩U}`-lift `invLiftRestrictNormSumK A U K x` of the `U'`-norm
side `restrictNormSumK A K U x`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (base-degree coinvariants Mackey side value)
theorem homologyMackeyCoinvariantsSide_zero_H0Iso (x : A.V) :
    (groupHomology.H0Iso (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).hom.hom
        ((homologyMackeyCoinvariantsSide A U K 0).hom
          ((groupHomology.H0Iso A).inv.hom (Representation.Coinvariants.mk A.ρ x)))
      = Representation.Coinvariants.mk _ (invLiftRestrictNormSumK A U K x) := by
  have hx : (groupHomology.H0Iso A).inv.hom (Representation.Coinvariants.mk A.ρ x)
      = (groupHomology.H0π A).hom x := by
    have h := congrArg (fun f : (forget₂ (Rep k G) (ModuleCat k)).obj A ⟶ groupHomology.H0 A
        => f.hom x) (groupHomology.coinvariantsMk_comp_H0Iso_inv (A := A))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  rw [hx]
  have hpush := congrArg (fun f : ModuleCat.of k A.V ⟶ _ => f.hom x)
    (homologyMackeyCoinvariantsSide_zero_H0π_push A U K)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hpush
  rw [hpush, restrictNormCoeffComposite_apply]

end ContinuousCohomology
