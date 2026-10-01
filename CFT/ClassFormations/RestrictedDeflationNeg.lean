/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESDefs
import CFT.ClassFormations.DeflationNormBridge
import CFT.ClassFormations.RestrictedDeflation

/-!
# Part 9: coefficient pieces of the restricted degree-`(≤ -2)` deflation

This module builds the **coefficient-level pieces** of the restricted (modified)
deflation transition in degrees `i ≤ -2` of the flexibility lemma
(`\label{cf:flexibility}`, blueprint.tex ~7358–7405) /
`\label{profinite-cohom:deflation}` clause (i).

For `A : Rep k G` (level-compact), `V ≤ U` open normal, we work over the layer
`B := Rep.quotientToInvariants A V` (a `G/V`-representation) with the finite normal subgroup
`Q := quotOfQuot V U = U/V ⊆ G/V`.  Given invariant submodules
`S_V ⊆ A^V` (`G/V`-invariant), `S_U ⊆ A^U` (`G/U`-invariant) with the
norm-transition compatibility `Norm_{U/V}(S_V) ⊆ S_U`
(`(S_V).map (layerNormTransition h) ≤ S_U`), the degree-`(≤ -2)` deflation is
assembled (in the sibling assembly task) from the layer coinflation homology of
`subrep_V` and the layer coefficient norm `coeffNorm B Q`, threaded through the
subrepresentations.

Unlike the degree-`(-1)` clause (`RestrictedDeflation.lean`), the coefficient
norm here is `CFT.ProfiniteCohomology.coeffNorm B Q : (B)_Q ⟶ B^Q`, *not* the
plain norm transition.  It must be corestricted to land in the pulled-back
submodule `S_U_down ⊆ (B^Q).V` (the preimage of `S_U` under the
third-isomorphism coefficient identification `(A^V)^{U/V} ≃ A^U`), rather than in
`Rep.quotientToInvariants(subrep_V, Q)` (all `Q`-invariants of `S_V`).

## Main definitions

* `SUdown` — the pullback `S_U.comap (infTransCoeffLinearEquiv A V U h)`, a
  submodule of `(Rep.quotientToInvariants B Q).V` (deliverable 1).
* `SUdown_invariant` — its `(G/V)/Q`-invariance (deliverable 2); the residual
  subrepresentation is `subrepUD`.
* `restrictedCoeffNormLE` — the honest restricted coefficient norm
  `(subrep_V)_Q ⟶ subrepUD` (deliverable 3): the coinvariants inclusion
  `(subrep_V)_Q ⟶ (B)_Q` followed by `coeffNorm B Q`, corestricted onto
  `SUdown` via the bridge lemma `normEndo_quotOfQuot_coe` + `hcompat`.
* `restrictedInfTransCoeffIso` — the corestricted third-isomorphism coefficient
  iso `res e.symm subrepUD ≅ subrep_U`.
* `restrictedDeflationHomologyLE` / `restrictedDeflationTateNegLayer` — the
  restricted layer deflation on homology resp. Tate cohomology
  `Θ⁻ⁿ⁻¹(G/V, S_V) ⟶ Θ⁻ⁿ⁻¹((G/V)/Q, S_U_down)`.
* `restrictedInfTransTateIso` — the restricted transport iso
  `Θⁱ((G/V)/Q, S_U_down) ≅ Θⁱ(G/U, S_U)`.
* `restrictedDeflationTateNeg` — the assembled honest restricted degree-`(≤ -2)`
  deflation `Θⁱ(G/V, S_V) ⟶ Θⁱ(G/U, S_U)`, `i ≤ -2`.

## Reuse

`CFT.ProfiniteCohomology.coeffNorm` / `coeffNorm_hom_apply_mk`,
`Representation.quotientToCoinvariantsFunctor` (functoriality of coinvariants in
the coefficient), `Rep.subrepresentation` / `Rep.subtype`,
`CFT.Foundations.infTransCoeffLinearEquiv` (the identity-on-`A`-vectors
coefficient identification `(A^V)^{U/V} ≃ A^U`), and the deflation ↔
norm-transition bridge `CFT.ClassFormations.normEndo_quotOfQuot_coe`.
-/

open CategoryTheory Representation CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.ClassFormations

/-- `Fintype` from `Finite`, module-local: Mathlib's Tate API binds `[Fintype _]`, while this
module binds `[Finite _]` (`port-source`'s signatures; replaces its file-level
`attribute [local instance] Fintype.ofFinite`, PORT_STANDARD.md rule 1). -/
private noncomputable local instance instFintypeOfFiniteRestrictedDeflationNeg (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

-- Route P (p15-finite-refactor-8-2): Fintype hypothesis binders generalized to
-- [Finite _]; enumerations needed by definition bodies / Mathlib APIs are supplied
-- locally via Fintype.ofFinite (proof-irrelevance defeq, Route-P idiom).

universe u

section RestrictedDeflNeg

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup))
      (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)

omit [IsTopologicalGroup G] [CompactSpace G] [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- `V.toSubgroup ≤ U.toSubgroup` from `h : V ≤ U`. -/
lemma toSubgroup_le (h : V ≤ U) : V.toSubgroup ≤ U.toSubgroup := h

/-- **Deliverable 1: the pulled-back coefficient submodule** `S_U_down ⊆ (B^Q).V`
for `B = Rep.quotientToInvariants A V`, `Q = U/V`.  It is the preimage of `S_U ⊆ A^U` under the
third-isomorphism coefficient identification `(A^V)^{U/V} ≃ A^U`
(`infTransCoeffLinearEquiv`, the identity on underlying `A`-vectors). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (restricted degree-(≤ -2) coefficient submodule `S_U` pulled to the layer `B^Q`)
noncomputable def SUdown :
    Submodule k (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)).V :=
  SU.comap
    (infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup (toSubgroup_le h)).toLinearMap

omit [IsTopologicalGroup G] [CompactSpace G] [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- Membership in `SUdown` is preimage-membership in `S_U` under
`infTransCoeffLinearEquiv`. -/
lemma mem_SUdown_iff
    (v : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)).V) :
    v ∈ SUdown h SU ↔
      infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup (toSubgroup_le h) v ∈ SU :=
  Iff.rfl

omit [IsTopologicalGroup G] [CompactSpace G] [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
include hU in
/-- **Deliverable 2: `(G/V)/Q`-invariance of `SUdown`.**  The coefficient
identification `infTransCoeffLinearEquiv` intertwines the `(G/V)/Q`-action on
`(A^V)^{U/V}` with the `G/U`-action on `A^U` via
`(QuotientGroup.quotientQuotientEquivQuotient V U h).symm`
(this is exactly the equivariance packaged in `infTransCoeffIso`), so pulling
back the `G/U`-invariant `S_U` gives a `(G/V)/Q`-invariant submodule. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (`S_U` invariant ⟹ its layer pullback `S_U_down` is invariant)
lemma SUdown_invariant :
    ∀ g, SUdown h SU ≤ (SUdown h SU).comap
      ((Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)).ρ g) := by
  intro g v hv
  rw [Submodule.mem_comap, mem_SUdown_iff]
  rw [mem_SUdown_iff] at hv
  -- transport the invariance of `S_U` along the equivariance of `infTransCoeffIso`.
  have key := Rep.hom_comm_apply
    (infTransCoeffIso A V.toSubgroup U.toSubgroup (toSubgroup_le h)).hom
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup (toSubgroup_le h) g) v
  simp only [infTransCoeffIso, Rep.res_obj_ρ, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at key
  rw [show (infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup (toSubgroup_le h))
      ((Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)).ρ g v) = _ from key]
  exact hU _ hv

/-- The residual `(G/V)/Q`-subrepresentation of `B^Q` cut out by `SUdown`. -/
@[implicit_reducible] noncomputable def subrepUD :
    Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) :=
  Rep.subrepresentation (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
    (quotOfQuot V.toSubgroup U.toSubgroup)) (SUdown h SU) (SUdown_invariant h SU hU)

/-- **The unrestricted layer coefficient norm on the subrepresentation coinvariants**
`(subrep_V)_Q ⟶ B^Q`: the coinvariants inclusion `(subrep_V)_Q ⟶ (B)_Q`
(functoriality of `Rep.quotientToCoinvariants` along `subrep_V ↪ B`) followed by
the layer coefficient norm `coeffNorm B Q`.  Its underlying `B`-vector on a class
`⟦x⟧` is `normEndo B Q x` (`restrictedCoeffNormPre_coe`). -/
-- blueprint.tex profinite-cohom:deflation (i) (layer coefficient norm on `S_V`-coinvariants)
noncomputable def restrictedCoeffNormPre :
    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).quotientToCoinvariants
        (quotOfQuot V.toSubgroup U.toSubgroup) ⟶
      Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup) :=
  (Rep.quotientToCoinvariantsFunctor k (quotOfQuot V.toSubgroup U.toSubgroup)).map
      (Rep.subtype (Rep.quotientToInvariants A V.toSubgroup) SV hV) ≫
    coeffNorm (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V.toSubgroup U.toSubgroup)

omit [IsTopologicalGroup G] [CompactSpace G] in
@[simp]
lemma restrictedCoeffNormPre_coe
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    (((restrictedCoeffNormPre SV hV).hom (Coinvariants.mk _ x) :
        (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup)).V) : Rep.quotientToInvariants A V.toSubgroup)
      = normEndo (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V.toSubgroup U.toSubgroup)
          (x : Rep.quotientToInvariants A V.toSubgroup) := by
  rfl

include hcompat in
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (image of the layer coefficient norm lands in the pulled-back `S_U`)
lemma restrictedCoeffNormPre_mem_SUdown
    (c : ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV
        hV).quotientToCoinvariants
          (quotOfQuot V.toSubgroup U.toSubgroup)).V) :
    (restrictedCoeffNormPre SV hV).hom c ∈ SUdown h SU := by
  refine Coinvariants.induction_on c fun x => ?_
  rw [mem_SUdown_iff]
  have hval :
      infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup (toSubgroup_le h)
          ((restrictedCoeffNormPre SV hV).hom (Coinvariants.mk _ x))
        = layerNormTransition (A := A) h (x : Rep.quotientToInvariants A V.toSubgroup) := by
    apply Subtype.ext
    have e1 :
        ((infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup (toSubgroup_le h)
            ((restrictedCoeffNormPre SV hV).hom (Coinvariants.mk _ x))
            : Rep.quotientToInvariants A U.toSubgroup) : A)
          = ((((restrictedCoeffNormPre SV hV).hom (Coinvariants.mk _ x) :
              (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
                (quotOfQuot V.toSubgroup U.toSubgroup)).V)
                : Rep.quotientToInvariants A V.toSubgroup) : A) := rfl
    rw [e1, restrictedCoeffNormPre_coe SV hV x, normEndo_quotOfQuot_coe]
  rw [hval]
  exact hcompat (Submodule.mem_map_of_mem x.2)

include hcompat in
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i) (restricted layer coefficient norm)
noncomputable def restrictedCoeffNormLE :
    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).quotientToCoinvariants
        (quotOfQuot V.toSubgroup U.toSubgroup) ⟶ subrepUD h SU hU :=
  Rep.ofHom
    { toLinearMap :=
        (restrictedCoeffNormPre SV hV).hom.toLinearMap.codRestrict (SUdown h SU)
          (fun c => restrictedCoeffNormPre_mem_SUdown h SV SU hV hcompat c)
      isIntertwining' := fun g => by
        refine LinearMap.ext fun c => ?_
        apply Subtype.ext
        exact Rep.hom_comm_apply (restrictedCoeffNormPre SV hV) g c }

@[simp]
lemma restrictedCoeffNormLE_coe
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    ((((restrictedCoeffNormLE h SV SU hV hU hcompat).hom (Coinvariants.mk _ x)).val
        : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)).V) : Rep.quotientToInvariants A V.toSubgroup)
      = normEndo (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V.toSubgroup U.toSubgroup)
          (x : Rep.quotientToInvariants A V.toSubgroup) :=
  rfl

/-- **The restricted third-isomorphism coefficient linear equivalence**
`S_U_down ≃ₗ S_U`.  It is the corestriction of the identity-on-`A`-vectors
coefficient identification `infTransCoeffLinearEquiv` to the pulled-back submodule
`S_U_down = S_U.comap infTransCoeffLinearEquiv`; the codomain is `S_U` because
`infTransCoeffLinearEquiv` is a bijection, so
`(S_U.comap L).map L = S_U`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (restricted coefficient identification `(A^V)^{U/V} ⊇ S_U_down ≃ S_U ⊆ A^U`)
noncomputable def restrictedInfTransCoeffLinearEquiv :
    ↥(SUdown h SU) ≃ₗ[k] ↥SU :=
  (LinearEquiv.submoduleMap
      (infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup (toSubgroup_le h))
      (SUdown h SU)).trans
    (LinearEquiv.ofEq _ _ (by
      rw [SUdown]
      exact Submodule.map_comap_eq_of_surjective
        (infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup
          (toSubgroup_le h)).surjective SU))

omit [IsTopologicalGroup G] [CompactSpace G] [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
@[simp]
lemma restrictedInfTransCoeffLinearEquiv_coe (x : ↥(SUdown h SU)) :
    ((restrictedInfTransCoeffLinearEquiv h SU x : ↥SU) :
        (Rep.quotientToInvariants A U.toSubgroup).V)
      = infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup (toSubgroup_le h)
          (x : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)).V) :=
  rfl

-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (restricted third-isomorphism coefficient iso, corestriction of `infTransCoeffIso`)
-- As with `infTransCoeffIso` itself, the nested `res`/`quotientToInvariants`
-- layers make instance search and defeq checking heavy here, so we raise the
-- heartbeat limits for this single equivariance proof.
-- heavy nested `res`/`quotientToInvariants` defeq (see comment above); raise the synthInstance
-- limit.
-- maxHeartbeats override RETIRED (hygiene-heartbeats-27-1): builds at the 200000 default
-- (measured).
include hU in
/-- **Deliverable: the restricted third-isomorphism coefficient iso.**  Transports
the restricted degree-(`i ≤ -2`) layer from the `(G/V)/Q` picture to `G/U`,
corestricting `infTransCoeffIso` to the subrepresentations `subrepUD ↔ subrep_U`.
With `e := (QuotientGroup.quotientQuotientEquivQuotient V U h).symm`, this is an iso of
`Rep k (G/U)`:
`res e.toMonoidHom subrepUD ≅ subrep_U`.  The equivariance is inherited from the
equivariance of `infTransCoeffIso`. -/
@[implicit_reducible] noncomputable def restrictedInfTransCoeffIso :
    Rep.res (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
        (toSubgroup_le h)).symm.toMonoidHom
        (subrepUD h SU hU) ≅
      Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU :=
  Rep.mkIso <| Representation.Equiv.mk (restrictedInfTransCoeffLinearEquiv h SU) <| by
    intro g
    refine LinearMap.ext fun v => ?_
    apply Subtype.ext
    -- the underlying-vector goal is exactly the ambient equivariance of
    -- `infTransCoeffIso` (its `hom` is `infTransCoeffLinearEquiv` on `A`-vectors,
    -- and the subrepresentation/`res` actions restrict the ambient ones), so it
    -- holds definitionally from `Rep.hom_comm_apply`.
    change (infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup (toSubgroup_le h))
        (((Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)).ρ
          ((QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              (toSubgroup_le h)).symm.toMonoidHom g))
          (v.val))
      = ((Rep.quotientToInvariants A U.toSubgroup).ρ g)
          ((infTransCoeffLinearEquiv A V.toSubgroup U.toSubgroup (toSubgroup_le h)) (v.val))
    exact Rep.hom_comm_apply
      (infTransCoeffIso A V.toSubgroup U.toSubgroup (toSubgroup_le h)).hom g
      (v.val : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)).V)

/-! ## Assembly of the restricted degree-`(≤ -2)` deflation

With the coefficient pieces in place (`restrictedCoeffNormLE`, `subrepUD`,
`restrictedInfTransCoeffIso`), we assemble the honest restricted (modified)
deflation `Θⁱ(G/V, S_V) ⟶ Θⁱ(G/U, S_U)` in degrees `i ≤ -2`, mirroring
`CFT.ProfiniteCohomology.deflationTateNeg` / `deflation`'s `i ≤ -2` branch on the
layer `G/V` with subgroup `Q = U/V`, but threaded through the subrepresentations. -/

-- The finite layer `G/V` (open normal `V` in compact `G`) and its further
-- quotient `(G/V)/Q`; both finite via `OpenSubgroup`'s `Finite (G ⧸ ·)` instance.
noncomputable instance instFintypeQuotV : Fintype (G ⧸ V.toSubgroup) :=
  Fintype.ofFinite _

noncomputable instance instFintypeQuotVQ :
    Fintype ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) :=
  Fintype.ofFinite _

include hcompat in
/-- **Deliverable 1: the restricted layer deflation on homology**
`Hₙ(G/V, S_V) ⟶ Hₙ((G/V)/Q, S_U_down)`: the layer coinflation on homology of
`subrep_V` followed by the induced map of the restricted layer coefficient norm
`restrictedCoeffNormLE`.  Mirror of `CFT.ProfiniteCohomology.deflationHomology`
with `coeffNorm` replaced by the corestricted `restrictedCoeffNormLE`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (restricted layer deflation on homology)
@[implicit_reducible] noncomputable def restrictedDeflationHomologyLE (n : ℕ) :
    groupHomology (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) n ⟶
      groupHomology (subrepUD h SU hU) n :=
  coinflationHomology (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
      (quotOfQuot V.toSubgroup U.toSubgroup) n ≫
    (groupHomology.functor k
        ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) n).map
      (restrictedCoeffNormLE h SV SU hV hU hcompat)

include hcompat in
/-- `restrictedDeflationHomologyLE` folded into a single `groupHomology.map`,
mirroring `CFT.ProfiniteCohomology.deflationHomology_as_map`: the coinflation and
the restricted-coefficient-norm functoriality map combine, via
`groupHomology.map_comp`, into one change-of-group map along `id ∘ mk' Q` with
coefficient morphism
`toCoinvariantsMkQ subrep_V Q ≫ (resFunctor (mk' Q)).map (restrictedCoeffNormLE …)`. -/
-- blueprint.tex profinite-cohom:def-comp-def (restricted deflation on homology as a single map)
lemma restrictedDeflationHomologyLE_as_map (n : ℕ) :
    restrictedDeflationHomologyLE h SV SU hV hU hcompat n
      = groupHomology.map
          ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).comp
            (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup)))
          (Rep.toCoinvariantsMkQ (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup)
              SV hV)
              (quotOfQuot V.toSubgroup U.toSubgroup)
            ≫ (Rep.resFunctor
                (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))).map
                (restrictedCoeffNormLE h SV SU hV hU hcompat)) n := by
  unfold restrictedDeflationHomologyLE
  rw [coinflationHomology_eq, groupHomology.functor_map]
  exact (@groupHomology.map_comp k _ (G ⧸ V.toSubgroup)
    ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)
    ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup) _ _ _
    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
    ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).quotientToCoinvariants
      (quotOfQuot V.toSubgroup U.toSubgroup))
    (subrepUD h SU hU)
    (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
    (MonoidHom.id _)
    (Rep.toCoinvariantsMkQ (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
      (quotOfQuot V.toSubgroup U.toSubgroup))
    (restrictedCoeffNormLE h SV SU hV hU hcompat) n).symm

/-! ## The restricted degree-`0` norm-kernel coefficient map and the H₀-mono square

These are the restricted (submodule) analogues of
`CFT.ProfiniteCohomology.coeffNormNormKer` /
`coeffNormNormKer_augmentation_le` and the whole-layer H₀-mono naturality lemma
`CFT.ProfiniteCohomology.modifiedHomologyZeroToHomologyZero_comp_deflationHomology`
(`CFT/ProfiniteCohomology/Deflation.lean`).  They provide the coefficient-level
bridge used by the parent restricted deg `-1/0` assembly
`restrictedDeflationTateNegOne_comp_modifiedHomologyZeroToHomologyZero`. -/

/-- Membership in the norm kernel of a subrepresentation is detected by the
ambient norm kernel: `y ∈ {}_{N_H}(Rep.subrepresentation C W) ↔ (y : C) ∈ {}_{N_H}C`.
Both sides say the ambient `Representation.norm` of the underlying vector vanishes
(`norm_subrepresentation_coe`). -/
lemma mem_normKer_subrepresentation {H : Type u} [Group H] [Finite H]
    (C : Rep k H) (W : Submodule k C.V) (hW : ∀ g, W ≤ W.comap (C.ρ g))
    (y : (Rep.subrepresentation C W hW).V) :
    y ∈ ProfiniteCohomology.normKer (Rep.subrepresentation C W hW)
      ↔ (y : C.V) ∈ ProfiniteCohomology.normKer C := by
  rw [ProfiniteCohomology.normKer, LinearMap.mem_ker,
    ProfiniteCohomology.normKer, LinearMap.mem_ker]
  constructor
  · intro hy
    rw [← norm_subrepresentation_coe C W hW y, hy, ZeroMemClass.coe_zero]
  · intro hy
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, norm_subrepresentation_coe, hy]

include hcompat in
/-- The underlying linear map `S_V → S_U_down` of the restricted degree-`0`
coefficient norm: the coinvariants inclusion `Coinvariants.mk` on `S_V` followed
by the restricted layer coefficient norm `restrictedCoeffNormLE` (into `subrepUD`).
On underlying vectors it is `normEndo (Rep.quotientToInvariants A V) Q` corestricted to
`S_U_down` (`restrictedCoeffNormLEVal_coe`), i.e. exactly the honest layer
coefficient norm `normToInvariants (Rep.quotientToInvariants A V) Q`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i) (restricted deg-0 coeff norm)
@[implicit_reducible] noncomputable def restrictedCoeffNormLEVal :
    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V →ₗ[k]
      (subrepUD h SU hU).V :=
  (restrictedCoeffNormLE h SV SU hV hU hcompat).hom.toLinearMap ∘ₗ
    Coinvariants.mk ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ.comp
      (quotOfQuot V.toSubgroup U.toSubgroup).subtype)

@[simp]
lemma restrictedCoeffNormLEVal_coe
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    ((((restrictedCoeffNormLEVal h SV SU hV hU hcompat x).val)
        : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)).V) : Rep.quotientToInvariants A V.toSubgroup)
      = normEndo (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V.toSubgroup U.toSubgroup)
          (x : Rep.quotientToInvariants A V.toSubgroup) :=
  restrictedCoeffNormLE_coe h SV SU hV hU hcompat x

/-- On the whole layer `B = Rep.quotientToInvariants A V`, the restricted degree-`0` coefficient
map agrees with the honest layer coefficient norm `normToInvariants B Q` on
underlying `B^Q`-vectors. -/
lemma restrictedCoeffNormLEVal_val
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    (((restrictedCoeffNormLEVal h SV SU hV hU hcompat x).val)
        : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)).V)
      = normToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup) (x : Rep.quotientToInvariants A V.toSubgroup) := by
  apply Subtype.ext
  rw [restrictedCoeffNormLEVal_coe, normToInvariants_coe]

include hcompat in
/-- The restricted degree-`0` coefficient map carries the norm kernel
`{}_{N_{G/V}}S_V` into the norm kernel `{}_{N_{(G/V)/Q}}S_U_down`.  On underlying
vectors it is `normToInvariants (Rep.quotientToInvariants A V) Q`, and norm transitivity
`N_{(G/V)/Q} ∘ N_Q = N_{G/V}` (`normToInvariants_mem_normKer`) turns a
`{}_{N_{G/V}}S_V` element into a `{}_{N_{(G/V)/Q}}` element. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (iii) (restricted N_Q on norm kernels)
lemma restrictedCoeffNormLEVal_mem_normKer
    (c : ProfiniteCohomology.normKer (Rep.subrepresentation
        (Rep.quotientToInvariants A V.toSubgroup) SV hV)) :
    restrictedCoeffNormLEVal h SV SU hV hU hcompat
        (c : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V)
      ∈ ProfiniteCohomology.normKer (subrepUD h SU hU) := by
  refine (mem_normKer_subrepresentation
    (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup))
    (SUdown h SU) (SUdown_invariant h SU hU) _).2 ?_
  rw [restrictedCoeffNormLEVal_val]
  -- the ambient `B`-vector `c` lies in the norm kernel of `B = Rep.quotientToInvariants A V`
  have hc' : ((c : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V)
        : Rep.quotientToInvariants A V.toSubgroup) ∈ ProfiniteCohomology.normKer
            (Rep.quotientToInvariants A V.toSubgroup) :=
    (mem_normKer_subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV c).1 c.2
  exact normToInvariants_mem_normKer (Rep.quotientToInvariants A V.toSubgroup)
    (quotOfQuot V.toSubgroup U.toSubgroup)
    ⟨((c : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V)
      : Rep.quotientToInvariants A V.toSubgroup), hc'⟩

include hcompat in
/-- **Deliverable 1: the restricted degree-`0` norm-kernel coefficient map**
`restrictedCoeffNormLEKer : {}_{N_{G/V}}S_V → {}_{N_{(G/V)/Q}}S_U_down`, the
corestriction (to the norm kernel of `subrepUD`) of the restricted degree-`0`
coefficient norm `restrictedCoeffNormLEVal`.  Restricted analogue of
`CFT.ProfiniteCohomology.coeffNormNormKer`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (iii) (restricted deg-0 norm on kernels)
@[implicit_reducible] noncomputable def restrictedCoeffNormLEKer :
    ProfiniteCohomology.normKer (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV
        hV) →ₗ[k]
      ProfiniteCohomology.normKer (subrepUD h SU hU) :=
  LinearMap.codRestrict (ProfiniteCohomology.normKer (subrepUD h SU hU))
    ((restrictedCoeffNormLEVal h SV SU hV hU hcompat).comp
      (ProfiniteCohomology.normKer (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup)
          SV hV)).subtype)
    (fun c => restrictedCoeffNormLEVal_mem_normKer h SV SU hV hU hcompat c)

@[simp]
lemma restrictedCoeffNormLEKer_coe
    (c : ProfiniteCohomology.normKer (Rep.subrepresentation
        (Rep.quotientToInvariants A V.toSubgroup) SV hV)) :
    ((restrictedCoeffNormLEKer h SV SU hV hU hcompat c :
          ProfiniteCohomology.normKer (subrepUD h SU hU))
        : (subrepUD h SU hU).V)
      = restrictedCoeffNormLEVal h SV SU hV hU hcompat
          (c : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :=
  rfl

include hcompat in
/-- The restricted degree-`0` coefficient map carries the augmentation
`I_{G/V}S_V` into `I_{(G/V)/Q}S_U_down`.  On a generator `σ̄·s - s` the
equivariance of `normEndo` (`rho_comp_normEndo`) yields a generator of
`I_{(G/V)/Q}S_U_down`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (iii) (restricted N_Q on augmentation)
lemma restrictedCoeffNormLEVal_coinvariantsKer_le :
    Representation.Coinvariants.ker
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ ≤
      (Representation.Coinvariants.ker (subrepUD h SU hU).ρ).comap
        (restrictedCoeffNormLEVal h SV SU hV hU hcompat) := by
  rw [Representation.Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨g, v⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  obtain ⟨gg, rfl⟩ := QuotientGroup.mk_surjective g
  have key : restrictedCoeffNormLEVal h SV SU hV hU hcompat
        ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ
            (QuotientGroup.mk gg) v - v)
      = (subrepUD h SU hU).ρ (QuotientGroup.mk (QuotientGroup.mk gg))
            (restrictedCoeffNormLEVal h SV SU hV hU hcompat v)
          - restrictedCoeffNormLEVal h SV SU hV hU hcompat v := by
    rw [map_sub]
    congr 1
    -- the composite `Coinvariants.mk ≫ restrictedCoeffNormLE` is a change-of-group
    -- `G/V → (G/V)/Q` morphism, so it intertwines `subrep_V.ρ ḡ` with
    -- `subrepUD.ρ (mk ḡ)` (`Rep.hom_comm_apply` + `toCoinvariants_mk`).
    simp only [restrictedCoeffNormLEVal, LinearMap.coe_comp, Function.comp_apply]
    rw [show Coinvariants.mk _
            ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ
                (QuotientGroup.mk gg) v)
          = ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV
              hV).quotientToCoinvariants
                (quotOfQuot V.toSubgroup U.toSubgroup)).ρ
              (QuotientGroup.mk (QuotientGroup.mk gg)) (Coinvariants.mk _ v) from rfl]
    exact Rep.hom_comm_apply (restrictedCoeffNormLE h SV SU hV hU hcompat)
      (QuotientGroup.mk (QuotientGroup.mk gg)) (Coinvariants.mk _ v)
  rw [key]
  exact Representation.Coinvariants.sub_mem_ker _ _

include hcompat in
/-- **Deliverable 1: `Submodule.mapQ` well-definedness for the restricted
degree-`0` H₀ map.**  `restrictedCoeffNormLEKer` carries the augmentation part
`(I_{G/V}S_V).comap {}_{N}S_V` into `(I S_U_down).comap {}_{N}S_U_down`, so it
descends to the modified-homology quotients.  Restricted analogue of
`CFT.ProfiniteCohomology.coeffNormNormKer_augmentation_le`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (iii) (restricted deg-0 mapQ)
theorem restrictedCoeffNormLEKer_augmentation_le :
    (Representation.Coinvariants.ker
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ).comap
        (ProfiniteCohomology.normKer
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).subtype ≤
      ((Representation.Coinvariants.ker (subrepUD h SU hU).ρ).comap
          (ProfiniteCohomology.normKer (subrepUD h SU hU)).subtype).comap
        (restrictedCoeffNormLEKer h SV SU hV hU hcompat) := by
  intro c hc
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hc
  rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
    restrictedCoeffNormLEKer_coe]
  exact restrictedCoeffNormLEVal_coinvariantsKer_le h SV SU hV hU hcompat hc

include hcompat in
/-- **Deliverable 2: the restricted H₀-mono naturality square.**  The restricted
degree-`0` norm-kernel coefficient map (as a `mapQ` on the modified-homology
quotients) followed by the natural mono `modifiedHomologyZeroToHomologyZero`
equals the mono into full `H₀` followed by the restricted layer homology
deflation `restrictedDeflationHomologyLE … 0`.  Restricted analogue of
`CFT.ProfiniteCohomology.modifiedHomologyZeroToHomologyZero_comp_deflationHomology`.
Proof route: fold `restrictedDeflationHomologyLE` to a single `groupHomology.map`
(`restrictedDeflationHomologyLE_as_map`), evaluate on a norm-kernel class `mk c`,
and reduce both legs to `H0π (subrepUD) (restrictedCoeffNormLEVal c)` via
`modifiedHomologyZeroToHomologyZero_mk` and `groupHomology.H0π_comp_map_apply`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (restricted H₀ mono naturality, deg 0)
theorem modifiedHomologyZeroToHomologyZero_comp_restrictedDeflationHomologyLE :
    ModuleCat.ofHom (Submodule.mapQ _ _ (restrictedCoeffNormLEKer h SV SU hV hU hcompat)
        (restrictedCoeffNormLEKer_augmentation_le h SV SU hV hU hcompat))
      ≫ modifiedHomologyZeroToHomologyZero (subrepUD h SU hU)
    = modifiedHomologyZeroToHomologyZero
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
      ≫ restrictedDeflationHomologyLE h SV SU hV hU hcompat 0 := by
  rw [restrictedDeflationHomologyLE_as_map]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change (modifiedHomologyZeroToHomologyZero (subrepUD h SU hU)).hom
      (Submodule.Quotient.mk (restrictedCoeffNormLEKer h SV SU hV hU hcompat c))
    = (groupHomology.map
        ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).comp
          (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup)))
        (Rep.toCoinvariantsMkQ (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV
            hV)
            (quotOfQuot V.toSubgroup U.toSubgroup)
          ≫ (Rep.resFunctor
              (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))).map
              (restrictedCoeffNormLE h SV SU hV hU hcompat)) 0).hom
        ((modifiedHomologyZeroToHomologyZero
            (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom
          (Submodule.Quotient.mk c))
  rw [modifiedHomologyZeroToHomologyZero_mk (subrepUD h SU hU)
      (restrictedCoeffNormLEKer h SV SU hV hU hcompat c),
    modifiedHomologyZeroToHomologyZero_mk
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) c,
    groupHomology.H0π_comp_map_apply]
  rfl

include hcompat in
/-- **Deliverable 2: the restricted layer deflation on Tate cohomology**
`Θᵐ(G/V, S_V) ⟶ Θᵐ((G/V)/Q, S_U_down)` for `m = -(n+1)`, `n ≥ 1`.  Under the
homology–duality identification `Θᵐ ≅ Hₙ` (`tateNegIsoHomology`) on both sides it
is `restrictedDeflationHomologyLE`.  Mirror of
`CFT.ProfiniteCohomology.deflationTateNeg`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i) (restricted layer deflation on Tate)
@[implicit_reducible]
noncomputable def restrictedDeflationTateNegLayer (m : ℤ) (n : ℕ) (hmn : m = -(n + 1))
    [NeZero n] :
    (tateCohomologyFunctor m).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) ⟶
      (tateCohomologyFunctor m).obj (subrepUD h SU hU) :=
  (tateNegIsoHomology (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) m n
      hmn).hom ≫
    restrictedDeflationHomologyLE h SV SU hV hU hcompat n ≫
    (tateNegIsoHomology (subrepUD h SU hU) m n hmn).inv

/-- **Deliverable 3: the restricted transport iso**
`Θⁱ((G/V)/Q, S_U_down) ≅ Θⁱ(G/U, S_U)`.  This is the compatible-pair Tate
isomorphism (`Foundations.tateCohomologyIsoOfCompatiblePair`) for the group
relabeling `e = (QuotientGroup.quotientQuotientEquivQuotient V U h).symm : G/U ≃* (G/V)/Q` and the
restricted
coefficient iso `restrictedInfTransCoeffIso`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i) (restricted third-iso transport)
@[implicit_reducible] noncomputable def restrictedInfTransTateIso (i : ℤ) :
    (tateCohomologyFunctor i).obj (subrepUD h SU hU) ≅
      (tateCohomologyFunctor i).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) :=
  CFT.Foundations.tateCohomologyIsoOfCompatiblePair
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup (toSubgroup_le h)).symm
    (restrictedInfTransCoeffIso h SU hU) i

/-! ### Term-level (degree-`i`) chain realization of `restrictedInfTransTateIso`

`restrictedInfTransTateIso h SU hU i` is, by definition,
`tateCohomologyIsoOfCompatiblePair e φ i =
(homologyFunctor i).mapIso (tateComplexIsoOfCompatiblePair e φ)` for the group
relabeling `e = (QuotientGroup.quotientQuotientEquivQuotient V U h).symm` and the coefficient iso
`φ = restrictedInfTransCoeffIso`.  Its underlying degree-`i` *Tate-complex term*
is therefore simply the degree-`i` component `.f i` of the chain isomorphism
`tateComplexIsoOfCompatiblePair e φ`, and the induced map on the concrete
`Zⁱ/Bⁱ` homology model is `restrictedInfTransTateIso.hom` (task
`class-formations-5-2-2-1-3-2-4-2-2`, route step 2).  We expose that term map and
the induced-homology identity that pins it to the actual
`restrictedInfTransTateIso`. -/

/-- **The degree-`i` term-level chain isomorphism underlying
`restrictedInfTransTateIso`.**  It is
`tateComplexIsoOfCompatiblePair e φ : tateComplex (subrepUD …) ≅
tateComplex (subrep_U)` for the group relabeling `e = (QuotientGroup.quotientQuotientEquivQuotient V
U h).symm`
and coefficient iso `φ = restrictedInfTransCoeffIso`.  Applying
`(homologyFunctor i).mapIso` to this chain iso is, definitionally,
`restrictedInfTransTateIso h SU hU i`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i) (restricted third-iso, chain level)
noncomputable def restrictedInfTransTateComplexIso :
    tateComplex (subrepUD h SU hU) ≅
      tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) :=
  CFT.Foundations.tateComplexIsoOfCompatiblePair
    (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup (toSubgroup_le h)).symm
    (restrictedInfTransCoeffIso h SU hU)

/-- **Deliverable 1 (task -2): the degree-`i` Tate-term map** realizing
`restrictedInfTransTateIso.hom` at the Tate term `(tateComplex ·).X i`.  It is the
degree-`i` component of the chain isomorphism `restrictedInfTransTateComplexIso`.
As a group-relabeling-plus-coefficient map, its coefficient part is
`restrictedInfTransCoeffIso.hom` (whose action on `A`-vectors is
`infTransCoeffLinearEquiv`, the identity-on-`A`-vectors third-iso; the
`layerNormTransition` factor enters only once composed with `restrictedCoeffNormLE`
via `restrictedCoeffNormLE_step`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i) (restricted third-iso, deg-i term)
@[implicit_reducible] noncomputable def restrictedInfTransTateTerm (i : ℤ) :
    (tateComplex (subrepUD h SU hU)).X i ⟶
      (tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).X i :=
  (restrictedInfTransTateComplexIso h SU hU).hom.f i

omit [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Deliverable 2 (task -2): the concrete coefficient action of
`restrictedInfTransTateTerm` on a chain generator** (negative degree
`i = -(n+1)`, the range relevant to the `i ≤ -2` flexibility deflation).

`restrictedInfTransTateTerm` is a group-relabeling-plus-coefficient chain map, so
on a chain generator `Finsupp.single x a` (with `x : Fin n → (G/V)/Q` a tuple and
`a` an `S_U_down`-coefficient) it reindexes the tuple `x` along the group
relabeling `(QuotientGroup.quotientQuotientEquivQuotient V U h)` and transports the coefficient `a`
by the
third-isomorphism coefficient iso `restrictedInfTransCoeffIso.hom`.

**FAITHFULNESS NOTE.** The coefficient factor here is
`restrictedInfTransCoeffIso.hom`, whose action on underlying `A`-vectors is
`infTransCoeffLinearEquiv` (the *identity-on-`A`-vectors* third-isomorphism
identification; `restrictedInfTransCoeffLinearEquiv_coe`) — it is **not**
`layerNormTransition h`.  `layerNormTransition` is the action of
`restrictedCoeffNormLE` (`restrictedCoeffNormLE_step`), the *other* coefficient
factor of the composite `restrictedDeflationTateNegLayer`; the assembly task
`-3` obtains `layerNormTransition` from that factor combined with the
induced-homology identity `restrictedInfTransTateIso_hom_mkQ`, not from this
term map alone.  Stating this term action with `layerNormTransition` would be
unfaithful, so the coefficient is (correctly) `restrictedInfTransCoeffIso.hom`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (restricted third-iso, deg-i term coefficient action on `A`-vectors)
lemma restrictedInfTransTateTerm_negSucc_single (n : ℕ)
    (x : Fin n → ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))
    (a : (subrepUD h SU hU).V) :
    (restrictedInfTransTateTerm h SU hU (Int.negSucc n)) (Finsupp.single x a)
      = Finsupp.single
          (fun i => QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              (toSubgroup_le h) (x i))
          ((restrictedInfTransCoeffIso h SU hU).hom.hom a) := by
  -- `restrictedInfTransTateTerm (negSucc n)` is the degree-`(negSucc n)` component
  -- of `tateComplexIsoOfCompatiblePair e φ = relabelTateIso e B ≪≫ (tateComplexFunctor).mapIso φ`,
  -- i.e. the composite of the group relabel and the coefficient map at chain degree `n`.
  -- BUMP: A.1 — `Iso.trans_hom` no longer fires on the `tateComplex ≡ tateComplexFunctor.obj`
  -- seam inside `tateComplexIsoOfCompatiblePair`; the split is definitional (translation 4).
  have h1 : (CFT.Foundations.tateComplexIsoOfCompatiblePair
        (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
            (toSubgroup_le h)).symm
        (restrictedInfTransCoeffIso h SU hU)).hom
      = CFT.Foundations.relabelTate
          (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              (toSubgroup_le h)).symm (subrepUD h SU hU)
        ≫ tateComplex.map (restrictedInfTransCoeffIso h SU hU).hom := rfl
  rw [restrictedInfTransTateTerm, restrictedInfTransTateComplexIso, h1,
    HomologicalComplex.comp_f]
  -- `ModuleCat.comp_apply` no longer fires across the same seam; state the pointwise composite.
  change ((tateComplex.map (restrictedInfTransCoeffIso h SU hU).hom).f (Int.negSucc n))
      (((CFT.Foundations.relabelTate
        (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
            (toSubgroup_le h)).symm
        (subrepUD h SU hU)).f (Int.negSucc n)) (Finsupp.single x a)) = _
  -- both halves are `groupHomology.chainsMap` in negative degree (defeq `.f (negSucc n) = .f n`),
  -- and `chainsMap_f_single` computes each on the chain generator `single x a`.
  rw [show (CFT.Foundations.relabelTate
        (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
            (toSubgroup_le h)).symm
        (subrepUD h SU hU)).f (Int.negSucc n) (Finsupp.single x a)
      = (groupHomology.chainsMap
          (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              (toSubgroup_le h)).symm.symm.toMonoidHom
          (CFT.Foundations.resSymmResHom
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                (toSubgroup_le h)).symm
            (subrepUD h SU hU))).f n (Finsupp.single x a) from rfl,
    groupHomology.chainsMap_f_single]
  -- the relabel-coefficient (`resSymmResHom`) is the identity on `A`-vectors,
  -- and the tuple reindex collapses along
  -- `e.symm.symm = QuotientGroup.quotientQuotientEquivQuotient`.
  simp only [MulEquiv.symm_symm,
    MulEquiv.coe_toMonoidHom, Function.comp_def]
  -- the outer coefficient factor is `chainsMap (id) φ.hom` at chain degree `n`
  -- (defeq `(tateComplexFunctor.map φ.hom).f (negSucc n) = (chainsMap id φ.hom).f n`);
  -- convert it (definitionally) and evaluate on the generator via `chainsMap_f_single`.
  change (groupHomology.chainsMap (MonoidHom.id (G ⧸ U.toSubgroup))
      (restrictedInfTransCoeffIso h SU hU).hom).f n
      (Finsupp.single
        (fun i => QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
            (toSubgroup_le h) (x i)) a)
    = Finsupp.single
        (fun i => QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
            (toSubgroup_le h) (x i))
        ((restrictedInfTransCoeffIso h SU hU).hom.hom a)
  rw [groupHomology.chainsMap_f_single]
  rfl

-- BUMP: A.1 — the `↥(S.g.hom).ker ≡ ↑S.moduleCatLeftHomologyData.K` carrier seam is baked into
-- the statement, so the `rw`s on `moduleCatCyclesIso_inv_iCycles_apply`/`_inv_π` only unify at
-- `default` transparency (BUMP.md A.1, translation 5; same as `DeflationChainsTerm`).
set_option backward.isDefEq.respectTransparency.types false in
/-- **The concrete `Zⁱ/Bⁱ` description of `ShortComplex.homologyMap`** for a
morphism `γ` of module short complexes.  Local copy of the private helper
`moduleCatHomologyIso_hom_homologyMap_mkQ` in `WholeLayerCompact.lean` (that file
is downstream of this one, so the helper is re-derived here).  It states that
transporting a cocycle class `mk z` back through `moduleCatHomologyIso.inv`,
applying `homologyMap γ`, and re-identifying with the concrete model of `S'` via
`moduleCatHomologyIso.hom` yields the class of the term map `γ.τ₂` on cocycles. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
private lemma moduleCatHomologyIso_hom_homologyMap_mkQ'
    {S S' : ShortComplex (ModuleCat k)} [S.HasHomology] [S'.HasHomology]
    (γ : S ⟶ S') (z : LinearMap.ker S.g.hom)
    (hz : γ.τ₂.hom z.val ∈ LinearMap.ker S'.g.hom) :
    S'.moduleCatHomologyIso.hom.hom
        ((ShortComplex.homologyMap γ).hom
          (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
  have hcyceq : (ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)
      = S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom) := by
    apply (ModuleCat.mono_iff_injective S'.iCycles).1 inferInstance
    rw [← ModuleCat.comp_apply, ShortComplex.cyclesMap_i, ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
    rfl
  have hBrel : S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)
      = S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  have hnat : (ShortComplex.homologyMap γ).hom
        (S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z))
      = S'.homologyπ.hom ((ShortComplex.cyclesMap γ).hom (S.moduleCatCyclesIso.inv.hom z)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ShortComplex.homologyπ_naturality,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  have hDrel : S'.homologyπ.hom
        (S'.moduleCatCyclesIso.inv.hom (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom))
      = S'.moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk (⟨γ.τ₂.hom z.val, hz⟩ : LinearMap.ker S'.g.hom)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  rw [hBrel, hnat, hcyceq, hDrel, ← ModuleCat.comp_apply, Iso.inv_hom_id,
    ModuleCat.id_apply]

omit [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Deliverable 3 (task -2): the induced-homology identity pinning
`restrictedInfTransTateTerm` to `restrictedInfTransTateIso`.**  On the concrete
`Zⁱ/Bⁱ` homology models `((tateComplex ·).sc i).moduleCatHomologyIso`, the map
induced by the degree-`i` term map `restrictedInfTransTateTerm` (via the
`moduleCatHomologyIso_hom_homologyMap_mkQ` pattern) equals
`restrictedInfTransTateIso.hom` conjugated by the two models.  This uses that
`restrictedInfTransTateIso.hom = homologyMap (restrictedInfTransTateComplexIso).hom i`
(definitional), so faithfulness is pinned: the term map genuinely realizes the
actual `restrictedInfTransTateIso`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i) (restricted third-iso, induced hom.)
lemma restrictedInfTransTateIso_hom_mkQ (i : ℤ)
    (z : LinearMap.ker ((tateComplex (subrepUD h SU hU)).sc i).g.hom)
    (hz : (restrictedInfTransTateTerm h SU hU i).hom z.val ∈
        LinearMap.ker ((tateComplex
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).sc i).g.hom) :
    ((tateComplex (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).sc
          i).moduleCatHomologyIso.hom.hom
        ((restrictedInfTransTateIso h SU hU i).hom.hom
          (((tateComplex (subrepUD h SU hU)).sc i).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk (⟨(restrictedInfTransTateTerm h SU hU i).hom z.val, hz⟩ :
          LinearMap.ker ((tateComplex
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).sc i).g.hom) :=
  moduleCatHomologyIso_hom_homologyMap_mkQ'
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℤ) i).map
      (restrictedInfTransTateComplexIso h SU hU).hom) z hz

include hcompat in
/-- **Deliverable 4: the restricted degree-`(≤ -2)` deflation**
(`\label{cf:flexibility}` / `\label{profinite-cohom:deflation}` clause (i)):

  `Θⁱ(G/V, S_V) ⟶ Θⁱ(G/U, S_U)`,   `i ≤ -2`.

With `n = (-i-1).toNat ≥ 1` it is the layer deflation on Tate cohomology
(`restrictedDeflationTateNegLayer`) into the `(G/V)/Q` picture, transported to
`G/U` by the restricted third-isomorphism iso `restrictedInfTransTateIso`.
Mirror of `deflation`'s `i ≤ -2` branch, threaded through the subrepresentations. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i) (restricted deflation, i ≤ -2)
@[implicit_reducible] noncomputable def restrictedDeflationTateNeg (i : ℤ) (hi2 : i ≤ -2) :
    (tateCohomologyFunctor i).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) ⟶
      (tateCohomologyFunctor i).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU) :=
  have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
  have hmn : i = -(((-i - 1).toNat : ℕ) + 1) := by push_cast [hcast]; omega
  haveI : NeZero ((-i - 1).toNat) := ⟨by omega⟩
  restrictedDeflationTateNegLayer h SV SU hV hU hcompat i ((-i - 1).toNat) hmn ≫
    (restrictedInfTransTateIso h SU hU i).hom

include hcompat in
/-- `restrictedDeflationTateNeg` at degree `i ≤ -2` re-expressed with **any**
explicit homology degree `n` satisfying `i = -(n+1)` (necessarily
`n = (-i-1).toNat`): it is the layer deflation on Tate cohomology
(`restrictedDeflationTateNegLayer`) transported to `G/U` by
`restrictedInfTransTateIso`.  This frees the degree bookkeeping from the internal
`(-i-1).toNat`, so callers assembling the δ-naturality square may supply the `n`
that lines up with their `tateNegIsoHomology` factors. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
theorem restrictedDeflationTateNeg_eq_layer (i : ℤ) (hi2 : i ≤ -2) (n : ℕ)
    (hmn : i = -((n : ℤ) + 1)) [NeZero n] :
    restrictedDeflationTateNeg h SV SU hV hU hcompat i hi2
      = restrictedDeflationTateNegLayer h SV SU hV hU hcompat i n hmn
        ≫ (restrictedInfTransTateIso h SU hU i).hom := by
  have hn : n = (-i - 1).toNat := by omega
  subst hn
  rfl

include hcompat in
/-- **`restrictedDeflationTateNeg` with a caller-chosen homology degree** (restricted
analogue of `CFT.ProfiniteCohomology.deflationTateNeg_eq`).  For any `n : ℕ` with
`i = -(n+1)` and `NeZero n`, the degree-`(≤ -2)` restricted deflation is the layer
deflation `restrictedDeflationTateNegLayer` at homology degree `n` followed by the
restricted third-isomorphism transport.  This lets downstream δ-naturality proofs
normalise the internally-baked `(-i-1).toNat` to a syntactically chosen `n`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
lemma restrictedDeflationTateNeg_eq (i : ℤ) (hi2 : i ≤ -2) (n : ℕ) (hmn : i = -((n : ℤ) + 1))
    [NeZero n] :
    restrictedDeflationTateNeg h SV SU hV hU hcompat i hi2
      = restrictedDeflationTateNegLayer h SV SU hV hU hcompat i n hmn
        ≫ (restrictedInfTransTateIso h SU hU i).hom := by
  have hn : n = (-i - 1).toNat := by omega
  subst hn
  rfl

include hcompat in
/-- **Factor (2) chain-level term of `restrictedDeflationHomologyLE`.**  By
`restrictedDeflationHomologyLE_as_map`, this deflation is a single
`groupHomology.map f φ n = HomologicalComplex.homologyMap (chainsMap f φ) n`, so
it is `homologyMap` of ONE chain map on `inhomogeneousChains`.  This is that
chain map's degree-`n` term:
`(groupHomology.chainsMap f φ).f n : (inhomogeneousChains subrep_V).X n ⟶
(inhomogeneousChains subrepUD).X n`, with
`f = id ∘ mk' Q`,
`φ = toCoinvariantsMkQ … ≫ (resFunctor (mk' Q)).map (restrictedCoeffNormLE …)`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (restricted layer deflation, chain-level degree-`n` term)
@[implicit_reducible] noncomputable def restrictedDeflationChainsTerm (n : ℕ) :
    (groupHomology.inhomogeneousChains
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).X n ⟶
      (groupHomology.inhomogeneousChains (subrepUD h SU hU)).X n :=
  (groupHomology.chainsMap
      ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).comp
        (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup)))
      (Rep.toCoinvariantsMkQ (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
          (quotOfQuot V.toSubgroup U.toSubgroup)
        ≫ (Rep.resFunctor
            (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))).map
            (restrictedCoeffNormLE h SV SU hV hU hcompat))).f n

include hcompat in
/-- **Factor (2) induced-homology `mkQ` identity pinning `restrictedDeflationChainsTerm`
to `restrictedDeflationHomologyLE`.**  On the concrete `Zₙ/Bₙ` homology models
`((inhomogeneousChains ·).sc n).moduleCatHomologyIso`, transporting a chains cocycle
class `mk z` back through the source model's `moduleCatHomologyIso.inv`, applying
`restrictedDeflationHomologyLE n`, and re-identifying with the target model yields
the class of `restrictedDeflationChainsTerm n z`.  Proof: `restrictedDeflationHomologyLE`
folds to `groupHomology.map f φ n = HomologicalComplex.homologyMap (chainsMap f φ) n`
(`restrictedDeflationHomologyLE_as_map`), which on the `.sc n` model is
`ShortComplex.homologyMap` of `(shortComplexFunctor _ _ n).map (chainsMap f φ)`, so the
single-`γ` helper `moduleCatHomologyIso_hom_homologyMap_mkQ'` applies directly. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (restricted layer deflation, induced homology mkQ identity)
lemma restrictedDeflationHomologyLE_mkQ (n : ℕ) [NeZero n]
    (z : LinearMap.ker ((groupHomology.inhomogeneousChains
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).sc n).g.hom)
    (hz : (restrictedDeflationChainsTerm h SV SU hV hU hcompat n).hom z.val ∈
        LinearMap.ker ((groupHomology.inhomogeneousChains (subrepUD h SU hU)).sc n).g.hom) :
    ((groupHomology.inhomogeneousChains (subrepUD h SU hU)).sc
          n).moduleCatHomologyIso.hom.hom
        ((restrictedDeflationHomologyLE h SV SU hV hU hcompat n).hom
          (((groupHomology.inhomogeneousChains
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).sc
                n).moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨(restrictedDeflationChainsTerm h SV SU hV hU hcompat n).hom z.val, hz⟩ :
            LinearMap.ker
              ((groupHomology.inhomogeneousChains (subrepUD h SU hU)).sc n).g.hom) := by
  rw [restrictedDeflationHomologyLE_as_map]
  exact moduleCatHomologyIso_hom_homologyMap_mkQ'
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.down ℕ) n).map
      (groupHomology.chainsMap
        ((MonoidHom.id ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).comp
          (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup)))
        (Rep.toCoinvariantsMkQ (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV
            hV)
            (quotOfQuot V.toSubgroup U.toSubgroup)
          ≫ (Rep.resFunctor
              (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))).map
              (restrictedCoeffNormLE h SV SU hV hU hcompat)))) z hz

include hcompat in
/-- **Coefficient-level norm transitivity (child `-1-1`).**  On underlying
layer vectors the restricted degree-`0` coefficient map `restrictedCoeffNormLEVal`
acts as the finite norm `N_Q` (`Q = (G/V)/(G/U)`), and the two Tate seam norms
are `N_{G/V} = ∑_{G/V}` and `N_{(G/V)/Q} = ∑_{(G/V)/Q}`.  Norm transitivity
`∑_{(G/V)/Q} ∘ N_Q = ∑_{G/V}` therefore carries `ker (Representation.norm B.ρ)`
into `ker (Representation.norm C.ρ)`.  This is the genuinely representation-
theoretic content isolated from the homological plumbing of the seam lemma. -/
-- blueprint.tex cf:flexibility / cf:universal-norms (seam norm transitivity, deg 0)
lemma restrictedCoeffNormLEVal_norm_ker
    (w : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V)
    (hw : (Representation.norm
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ) w = 0) :
    (Representation.norm (subrepUD h SU hU).ρ)
        (restrictedCoeffNormLEVal h SV SU hV hU hcompat w) = 0 := by
  -- `w` lies in `{}_{N_{G/V}}S_V = ker (Representation.norm B.ρ)`.
  have hw' : w ∈ ProfiniteCohomology.normKer
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) :=
          LinearMap.mem_ker.2 hw
  -- Norm transitivity (`restrictedCoeffNormLEVal_mem_normKer`, itself
  -- `normToInvariants_mem_normKer` for the layer `B = Rep.quotientToInvariants A V`) carries the
  -- norm kernel of `B` into the norm kernel of `C = subrepUD`.
  have hmem := restrictedCoeffNormLEVal_mem_normKer h SV SU hV hU hcompat ⟨w, hw'⟩
  rwa [ProfiniteCohomology.normKer, LinearMap.mem_ker] at hmem

include hcompat in
/-- **Seam norm-compatibility of `restrictedDeflationChainsTerm` at chain degree
`0`** (task `-1-2-1-1`).  The middle modified-deflation chains map at degree `0`
carries the Tate seam cocycles `ker (Rep.tateNorm B)` into `ker (Rep.tateNorm C)`
(`B = subrepresentation (Rep.quotientToInvariants A V) S_V`, `C = subrepUD h S_U`).  Proof: via
`tateNorm_eq'` the seam differential factors as `chainsIso₀ ≫ norm ≫
cochainsIso₀.inv`, so (the injective `cochainsIso₀.inv` stripped) the statement
reduces to the `Representation.norm` kernels; `chainsMap_f_0_comp_chainsIso₀`
identifies `chainsIso₀ ∘ restrictedDeflationChainsTerm 0` with the coefficient
map `restrictedCoeffNormLEVal` on `chainsIso₀`-transported vectors, and the norm
transitivity `restrictedCoeffNormLEVal_norm_ker` closes it. -/
-- blueprint.tex cf:flexibility (ψ seam norm-compatibility, deg-0 chains term)
lemma restrictedDeflationChainsTerm_zero_tateNorm_ker
    (z : (groupHomology.inhomogeneousChains
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).X 0)
    (hz : (Rep.tateNorm
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom z = 0) :
    (Rep.tateNorm (subrepUD h SU hU)).hom
        ((restrictedDeflationChainsTerm h SV SU hV hU hcompat 0).hom z) = 0 := by
  -- Strip the injective `cochainsIso₀.inv` on the source, extracting the `norm`-kernel.
  have hnormV : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ.norm
      ((groupHomology.chainsIso₀
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom.hom z)
          = 0 := by
    have h2 := hz
    rw [CFT.Foundations.tateNorm_eq'] at h2
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at h2
    have hinj := (ModuleCat.mono_iff_injective (groupCohomology.cochainsIso₀
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).inv).1 inferInstance
    exact hinj (h2.trans (map_zero _).symm)
  -- Reduce the target to the `norm`-kernel via the same factorisation.
  rw [CFT.Foundations.tateNorm_eq']
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  -- `chainsIso₀ ∘ restrictedDeflationChainsTerm 0` is the coefficient map on
  -- `chainsIso₀`-transported vectors, so norm transitivity closes it.
  have hstep : (subrepUD h SU hU).ρ.norm
      ((groupHomology.chainsIso₀ (subrepUD h SU hU)).hom.hom
        ((restrictedDeflationChainsTerm h SV SU hV hU hcompat 0).hom z)) = 0 := by
    have hnat : (groupHomology.chainsIso₀ (subrepUD h SU hU)).hom.hom
          ((restrictedDeflationChainsTerm h SV SU hV hU hcompat 0).hom z)
        = restrictedCoeffNormLEVal h SV SU hV hU hcompat
            ((groupHomology.chainsIso₀
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom.hom z)
          := by
      unfold restrictedDeflationChainsTerm
      rw [groupHomology.chainsMap_f_0_comp_chainsIso₀_apply]
      rfl
    rw [hnat, restrictedCoeffNormLEVal_norm_ker h SV SU hV hU hcompat _ hnormV]
  rw [hstep, map_zero]

end RestrictedDeflNeg

section RestrictedDeflNegComp

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U W : OpenNormalSubgroup G} (hVU : V ≤ U) (hUW : U ≤ W)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite ↥(quotOfQuot U.toSubgroup W.toSubgroup)]
  [Finite ↥(quotOfQuot V.toSubgroup W.toSubgroup)]
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup))
  (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (SW : Submodule k (Rep.quotientToInvariants A W.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hW : ∀ g, SW ≤ SW.comap ((Rep.quotientToInvariants A W.toSubgroup).ρ g))
  (hcompatVU : SV.map (layerNormTransition (A := A) hVU) ≤ SU)
  (hcompatUW : SU.map (layerNormTransition (A := A) hUW) ≤ SW)
  (hcompatVW : SV.map (layerNormTransition (A := A) (hVU.trans hUW)) ≤ SW)

/-- **Helper: one restricted layer coefficient norm on underlying vectors is the
norm transition `N_{U/V}`.**  Composing the restricted coefficient norm
`restrictedCoeffNormLE` (into `subrepUD`) with the restricted coefficient
identification `restrictedInfTransCoeffLinearEquiv` (down to `S_U ⊆ A^U`) yields,
on underlying `A^V`-vectors, exactly `layerNormTransition`.  Reduces to the bridge
`normEndo_quotOfQuot_coe` via the two `_coe` lemmas (`restrictedCoeffNormLE_coe`,
`restrictedInfTransCoeffLinearEquiv_coe`). -/
-- blueprint.tex profinite-cohom:def-comp-def / cf:universal-norms
private lemma restrictedCoeffNormLE_step {V U : OpenNormalSubgroup G} (h : V ≤ U)
    [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
    (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup))
        (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
    (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
    (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
    (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)
    (y : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    ((restrictedInfTransCoeffLinearEquiv h SU
        ((restrictedCoeffNormLE h SV SU hV hU hcompat).hom (Coinvariants.mk _ y)) : ↥SU)
        : (Rep.quotientToInvariants A U.toSubgroup).V)
      = layerNormTransition (A := A) h (y : (Rep.quotientToInvariants A V.toSubgroup).V) := by
  apply Subtype.ext
  -- BUMP: A.1 — the argument lives in `↑(subrepUD h SU hU)` while the lemma expects
  -- `↥(SUdown h SU)` (defeq only at `default`); instantiate the lemma as a term (translation 1).
  refine (congrArg Subtype.val (restrictedInfTransCoeffLinearEquiv_coe h SU
    ((restrictedCoeffNormLE h SV SU hV hU hcompat).hom (Coinvariants.mk _ y)))).trans ?_
  rw [← normEndo_quotOfQuot_coe h, ← restrictedCoeffNormLE_coe h SV SU hV hU hcompat y]
  rfl

include hcompatVU hcompatUW hcompatVW in
/-- **Deliverable 2: restricted coefficient-norm three-layer multiplicativity.**
On underlying `A`-vectors, the two-step restricted coefficient norm composed
through `restrictedInfTransCoeffLinearEquiv` equals the one-step restricted
coefficient norm.  Reduces (via `restrictedCoeffNormLE_step`) to the general
norm-transition transitivity `layerNormTransition_comp`
(`N_{W/U} ∘ N_{U/V} = N_{W/V}`). -/
-- blueprint.tex profinite-cohom:def-comp-def (restricted layer norm multiplicativity)
private lemma restrictedCoeffNormLE_layer_mul
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    (restrictedInfTransCoeffLinearEquiv hUW SW
        ((restrictedCoeffNormLE hUW SU SW hU hW hcompatUW).hom
          (Coinvariants.mk _
            (restrictedInfTransCoeffLinearEquiv hVU SU
              ((restrictedCoeffNormLE hVU SV SU hV hU hcompatVU).hom
                (Coinvariants.mk _ x))))) : ↥SW)
      = restrictedInfTransCoeffLinearEquiv (hVU.trans hUW) SW
          ((restrictedCoeffNormLE (hVU.trans hUW) SV SW hV hW hcompatVW).hom
            (Coinvariants.mk _ x)) := by
  apply Subtype.ext
  -- reduce both sides to `layerNormTransition` on `A^V`
  have hL := restrictedCoeffNormLE_step hUW SU SW hU hW hcompatUW
    (restrictedInfTransCoeffLinearEquiv hVU SU
      ((restrictedCoeffNormLE hVU SV SU hV hU hcompatVU).hom (Coinvariants.mk _ x)))
  have hInner := restrictedCoeffNormLE_step hVU SV SU hV hU hcompatVU x
  have hR := restrictedCoeffNormLE_step (hVU.trans hUW) SV SW hV hW hcompatVW x
  -- `restrictedCoeffNormLE_step` uses `Coinvariants.mk` of a plain vector; the
  -- middle `S_U`-vector is `restrictedInfTransCoeffLinearEquiv hVU SU (…)`.
  rw [hL]
  rw [show ((restrictedInfTransCoeffLinearEquiv hVU SU
        ((restrictedCoeffNormLE hVU SV SU hV hU hcompatVU).hom (Coinvariants.mk _ x)) : ↥SU)
          : (Rep.quotientToInvariants A U.toSubgroup).V)
      = layerNormTransition (A := A) hVU (x : (Rep.quotientToInvariants A V.toSubgroup).V) from
          hInner]
  rw [hR, layerNormTransition_comp hVU hUW]

include hcompatVU hcompatUW hcompatVW in
/-- **Deliverable 3: homology-level three-layer transitivity of
`restrictedDeflationHomologyLE`** across `V ≤ U ≤ W`.  Restricted analogue of
`CFT.ProfiniteCohomology.deflationHomology_comp_layer`.

Proof: fold every factor to a single `groupHomology.map`
(`restrictedDeflationHomologyLE_as_map`), fuse all the `groupHomology.map`s with
`← groupHomology.map_comp`, then close with `groupHomology.map_congr`: the
group-hom compatibility is the two-layer third-isomorphism collapse
(`infTransEquiv_comp_mk'_mk'`) and the coefficient compatibility is deliverable 2
(`restrictedCoeffNormLE_layer_mul`). -/
-- blueprint.tex cf:flexibility / profinite-cohom:def-comp-def (restricted deflation, homology core)
theorem restrictedDeflationHomologyLE_comp_layer (n : ℕ) [NeZero n] :
    restrictedDeflationHomologyLE hVU SV SU hV hU hcompatVU n
        ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              (toSubgroup_le hVU)).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                (toSubgroup_le hVU)).symm
                (subrepUD hVU SU hU)
              ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup
                  U.toSubgroup
                    (toSubgroup_le hVU)).symm.symm.toMonoidHom).map
                  (restrictedInfTransCoeffIso hVU SU hU).hom) n
        ≫ restrictedDeflationHomologyLE hUW SU SW hU hW hcompatUW n
        ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup W.toSubgroup
              (toSubgroup_le hUW)).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup W.toSubgroup
                (toSubgroup_le hUW)).symm
                (subrepUD hUW SW hW)
              ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup
                  W.toSubgroup
                    (toSubgroup_le hUW)).symm.symm.toMonoidHom).map
                  (restrictedInfTransCoeffIso hUW SW hW).hom) n
      = restrictedDeflationHomologyLE (hVU.trans hUW) SV SW hV hW hcompatVW n
        ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup W.toSubgroup
              (toSubgroup_le (hVU.trans hUW))).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup W.toSubgroup
                  (toSubgroup_le (hVU.trans hUW))).symm
                (subrepUD (hVU.trans hUW) SW hW)
              ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup
                  W.toSubgroup
                    (toSubgroup_le (hVU.trans hUW))).symm.symm.toMonoidHom).map
                  (restrictedInfTransCoeffIso (hVU.trans hUW) SW hW).hom) n := by
  classical
  rw [restrictedDeflationHomologyLE_as_map, restrictedDeflationHomologyLE_as_map,
    restrictedDeflationHomologyLE_as_map, ← groupHomology.map_comp,
    ← groupHomology.map_comp, ← groupHomology.map_comp, ← groupHomology.map_comp]
  refine groupHomology.map_congr ?_ ?_ n
  · ext x
    have h1 := DFunLike.congr_fun
      (infTransEquiv_comp_mk'_mk' V.toSubgroup U.toSubgroup (toSubgroup_le hVU)) x
    have h2 := DFunLike.congr_fun
      (infTransEquiv_comp_mk'_mk' U.toSubgroup W.toSubgroup (toSubgroup_le hUW)) x
    have h3 := DFunLike.congr_fun
      (infTransEquiv_comp_mk'_mk' V.toSubgroup W.toSubgroup (toSubgroup_le (hVU.trans hUW))) x
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_symm, QuotientGroup.mk'_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  · refine LinearMap.ext fun x => ?_
    exact restrictedCoeffNormLE_layer_mul hVU hUW SV SU SW hV hU hW
      hcompatVU hcompatUW hcompatVW x

include hV hU hW hcompatVU hcompatUW hcompatVW in
/-- **Deliverable: the transitivity (composition) law for the restricted
degree-`(i ≤ -2)` deflation** across `V ≤ U ≤ W` open normal, with the compatible
triple `S_V, S_U, S_W`.  Restricted analogue of
`CFT.ProfiniteCohomology.tateProfiniteTransition_comp`.

Proof: unfold both deflations to `restrictedDeflationTateNegLayer ≫
restrictedInfTransTateIso.hom` and post-compose with `tateNegIsoHomology`
(`subrep_W`); descend each `restrictedInfTransTateIso.hom ≫ tateNegIsoHomology.hom`
to the homology change-of-group map via the general descent lemma
`CFT.Foundations.tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology`
(recall `tateNegIsoHomology` is defeq to `tateCohomologyIsoGroupHomology`); cancel
the `tateNegIsoHomology` inv–hom pairs; and close the residual homology identity
with the three-layer transitivity `restrictedDeflationHomologyLE_comp_layer`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:def-comp-def (restricted deflation, i ≤ -2)
theorem restrictedDeflationTateNeg_comp (i : ℤ) (hi2 : i ≤ -2) :
    restrictedDeflationTateNeg hVU SV SU hV hU hcompatVU i hi2
        ≫ restrictedDeflationTateNeg hUW SU SW hU hW hcompatUW i hi2
      = restrictedDeflationTateNeg (hVU.trans hUW) SV SW hV hW hcompatVW i hi2 := by
  have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
  have hmn : i = -(((-i - 1).toNat : ℕ) + 1) := by push_cast [hcast]; omega
  have : NeZero ((-i - 1).toNat) := ⟨by omega⟩
  -- Descent of each restricted third-iso transport past the homology-duality iso.
  have hdVU :
      (restrictedInfTransTateIso hVU SU hU i).hom
        ≫ (tateNegIsoHomology (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU
            hU) i (-i - 1).toNat hmn).hom
      = (tateNegIsoHomology (subrepUD hVU SU hU) i (-i - 1).toNat hmn).hom
        ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
              (toSubgroup_le hVU)).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                (toSubgroup_le hVU)).symm
                (subrepUD hVU SU hU)
              ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup
                  U.toSubgroup
                    (toSubgroup_le hVU)).symm.symm.toMonoidHom).map
                  (restrictedInfTransCoeffIso hVU SU hU).hom) (-i - 1).toNat :=
    tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
          (toSubgroup_le hVU)).symm
      (restrictedInfTransCoeffIso hVU SU hU) i (-i - 1).toNat hmn
  have hdUW :
      (restrictedInfTransTateIso hUW SW hW i).hom
        ≫ (tateNegIsoHomology (Rep.subrepresentation (Rep.quotientToInvariants A W.toSubgroup) SW
            hW) i (-i - 1).toNat hmn).hom
      = (tateNegIsoHomology (subrepUD hUW SW hW) i (-i - 1).toNat hmn).hom
        ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup W.toSubgroup
              (toSubgroup_le hUW)).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup W.toSubgroup
                (toSubgroup_le hUW)).symm
                (subrepUD hUW SW hW)
              ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup
                  W.toSubgroup
                    (toSubgroup_le hUW)).symm.symm.toMonoidHom).map
                  (restrictedInfTransCoeffIso hUW SW hW).hom) (-i - 1).toNat :=
    tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology
      (QuotientGroup.quotientQuotientEquivQuotient U.toSubgroup W.toSubgroup
          (toSubgroup_le hUW)).symm
      (restrictedInfTransCoeffIso hUW SW hW) i (-i - 1).toNat hmn
  have hdVW :
      (restrictedInfTransTateIso (hVU.trans hUW) SW hW i).hom
        ≫ (tateNegIsoHomology (Rep.subrepresentation (Rep.quotientToInvariants A W.toSubgroup) SW
            hW) i (-i - 1).toNat hmn).hom
      = (tateNegIsoHomology (subrepUD (hVU.trans hUW) SW hW) i (-i - 1).toNat hmn).hom
        ≫ groupHomology.map (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup W.toSubgroup
              (toSubgroup_le (hVU.trans hUW))).symm.symm.toMonoidHom
            (resSymmResHom (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup W.toSubgroup
                  (toSubgroup_le (hVU.trans hUW))).symm
                (subrepUD (hVU.trans hUW) SW hW)
              ≫ (Rep.resFunctor (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup
                  W.toSubgroup
                    (toSubgroup_le (hVU.trans hUW))).symm.symm.toMonoidHom).map
                  (restrictedInfTransCoeffIso (hVU.trans hUW) SW hW).hom) (-i - 1).toNat :=
    tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup W.toSubgroup
          (toSubgroup_le (hVU.trans hUW))).symm
      (restrictedInfTransCoeffIso (hVU.trans hUW) SW hW) i (-i - 1).toNat hmn
  -- Unfold both deflations and their layer/transport pieces.
  simp only [restrictedDeflationTateNeg, restrictedDeflationTateNegLayer]
  rw [← cancel_mono (tateNegIsoHomology
    (Rep.subrepresentation (Rep.quotientToInvariants A W.toSubgroup) SW hW) i (-i - 1).toNat
        hmn).hom]
  simp only [Category.assoc]
  rw [hdUW, hdVW, reassoc_of% hdVU]
  simp only [Iso.inv_hom_id_assoc]
  -- Cancel the leading homology-duality iso and close with layer transitivity.
  rw [cancel_epi (tateNegIsoHomology
    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) i (-i - 1).toNat
        hmn).hom]
  simpa only [Category.assoc] using
    restrictedDeflationHomologyLE_comp_layer hVU hUW SV SU SW hV hU hW
      hcompatVU hcompatUW hcompatVW ((-i - 1).toNat)

end RestrictedDeflNegComp

section TateNegTerm

variable {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)

/-- Deliverable 1 (task -2-1): degree-Int.negSucc n Tate-term map underlying
tateNegIsoHomology.hom. -/
@[implicit_reducible] noncomputable def tateNegTermHom (n : ℕ) :
    ((tateComplexConnectData A).cochainComplex.restriction
        (ComplexShape.embeddingUpIntLE (-1))).X n ⟶ (groupHomology.inhomogeneousChains A).X n :=
  ((tateComplexConnectData A).restrictionLEIso).hom.f n

/-- Inverse term map underlying `tateNegIsoHomology.inv`: the degree-`n`
component of `restrictionLEIso.inv`. -/
-- blueprint.tex profinite-cohom:homology (modified homology, deg-i term)
@[implicit_reducible] noncomputable def tateNegTermInv (n : ℕ) :
    (groupHomology.inhomogeneousChains A).X n ⟶
      ((tateComplexConnectData A).cochainComplex.restriction
        (ComplexShape.embeddingUpIntLE (-1))).X n :=
  ((tateComplexConnectData A).restrictionLEIso).inv.f n

/-- `(embeddingUpIntLE (-1)).f n = Int.negSucc n`: the degree bookkeeping of the
`≤ -1` embedding. -/
private lemma embLE_f_negSucc (n : ℕ) :
    (ComplexShape.embeddingUpIntLE (-1)).f n = Int.negSucc n := by
  simp only [ComplexShape.embeddingUpIntLE_f]; omega

-- BUMP: A.1 — same `↥(S.g.hom).ker ≡ ↑S.moduleCatLeftHomologyData.K` statement-level seam as
-- `moduleCatHomologyIso_hom_homologyMap_mkQ'` above (translation 5).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Element-level bridge from a `homologyπ`-naturality identity to the `mkQ`
form.**  If a homology map `φ : S.homology ⟶ S'.homology` sends the class of a
cocycle `z` (in the abstract `homologyπ`/`moduleCatCyclesIso` model) to the class
of a cocycle `w`, then in the concrete `Zⁱ/Bⁱ` (`moduleCatHomologyIso`/`mkQ`)
model it sends `mk z` to `mk w`.  This is the ψ-free generalisation of
`moduleCatHomologyIso_hom_homologyMap_mkQ'`: it accepts *any* `φ` (not just a
single `ShortComplex.homologyMap`), so it applies to the shape-crossing
`tateNegIsoHomology`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:homology (mkQ bridge)
private lemma moduleCatHomologyIso_hom_mkQ_of_π
    {S S' : ShortComplex (ModuleCat k)} [S.HasHomology] [S'.HasHomology]
    (φ : S.homology ⟶ S'.homology)
    (z : LinearMap.ker S.g.hom) (w : LinearMap.ker S'.g.hom)
    (h : φ.hom (S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z))
        = S'.homologyπ.hom (S'.moduleCatCyclesIso.inv.hom w)) :
    S'.moduleCatHomologyIso.hom.hom
        (φ.hom (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk w := by
  have hBrel : S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)
      = S.homologyπ.hom (S.moduleCatCyclesIso.inv.hom z) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]
    rfl
  rw [hBrel, h]
  rw [show S'.homologyπ.hom (S'.moduleCatCyclesIso.inv.hom w)
      = S'.moduleCatHomologyIso.inv.hom (S'.moduleCatLeftHomologyData.π.hom w) from by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        ShortComplex.moduleCatCyclesIso_inv_π, ModuleCat.hom_comp, LinearMap.comp_apply]]
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Cocycle preservation for `tateNegTermHom`.**  The degree-`n` term map
`tateNegTermHom A n`, precomposed with the shape-crossing conversion
`restrictionXIso.inv`, carries a Tate cocycle `z ∈ ker ((tateComplex A).sc
(negSucc n)).g` into the chains cocycles `ker ((inhomogeneousChains A).sc n).g`.
The composite is (the term-`n` component of) the cycles-level map `ψ`
underlying `tateNegIsoHomology`, so its value on `z` equals
`(inhomogeneousChains A).iCycles n` applied to a cycle, hence lies in `ker g`
by `ShortComplex.iCycles_g`.  Reuses the `ψ`/`key` construction of
`tateNegIsoHomology_hom_mkQ`. -/
-- blueprint.tex profinite-cohom:homology (term map preserves cocycles)
lemma tateNegTermHom_mem_ker (n : ℕ) [NeZero n]
    (z : LinearMap.ker ((tateComplex A).sc (Int.negSucc n)).g.hom) :
    (tateNegTermHom A n).hom
        (((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
            (i := n) (i' := Int.negSucc n) (embLE_f_negSucc n)).inv.hom z.val)
      ∈ LinearMap.ker ((groupHomology.inhomogeneousChains A).sc n).g.hom := by
  -- The connecting-data cycles map underlying `tateNegIsoHomology` at this degree.
  set ψ : (tateComplex A).cycles (Int.negSucc n) ⟶
      (groupHomology.inhomogeneousChains A).cycles n :=
    ((tateComplex A).restrictionCyclesIso (ComplexShape.embeddingUpIntLE (-1)) n (n - 1)
        (by cases n <;> simp) (embLE_f_negSucc n)
        (k' := Int.negSucc n + 1)
        (by have := NeZero.ne n; simp only [ComplexShape.embeddingUpIntLE_f]; omega)
        (by simp)).inv ≫
      HomologicalComplex.cyclesMap (tateComplexConnectData A).restrictionLEIso.hom n with hψ
  -- `ψ` composed with the target cycles-inclusion equals the term composite.
  have key : ((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv ≫ ψ ≫
        (groupHomology.inhomogeneousChains A).iCycles n
      = ((tateComplex A).sc (Int.negSucc n)).moduleCatLeftHomologyData.i ≫
          ((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
              (i := n) (i' := Int.negSucc n) (embLE_f_negSucc n)).inv ≫ tateNegTermHom A n := by
    rw [hψ]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.restrictionCyclesIso_inv_iCycles_assoc]
    simp only [HomologicalComplex.iCycles, ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
    rfl
  rw [LinearMap.mem_ker]
  -- The term composite on `z.val` factors through `iCycles`, hence is a cocycle.
  have hval : (tateNegTermHom A n).hom
        (((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
            (i := n) (i' := Int.negSucc n) (embLE_f_negSucc n)).inv.hom z.val)
      = ((groupHomology.inhomogeneousChains A).iCycles n).hom
          (ψ.hom (((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv.hom z)) := by
    have hk : (((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv ≫ ψ ≫
          (groupHomology.inhomogeneousChains A).iCycles n).hom z
        = (((tateComplex A).sc (Int.negSucc n)).moduleCatLeftHomologyData.i ≫
            ((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
                (i := n) (i' := Int.negSucc n) (embLE_f_negSucc n)).inv
              ≫ tateNegTermHom A n).hom z := by rw [key]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hk
    exact hk.symm
  rw [hval]
  -- `iCycles ≫ g = 0`, evaluated on the cycle `ψ (cyclesIso.inv z)`.
  have he : ((groupHomology.inhomogeneousChains A).iCycles n ≫
        ((groupHomology.inhomogeneousChains A).sc n).g) = 0 :=
    ((groupHomology.inhomogeneousChains A).sc n).iCycles_g
  have hcomp := congrArg
    (fun m : (groupHomology.inhomogeneousChains A).cycles n ⟶
        ((groupHomology.inhomogeneousChains A).sc n).X₃ =>
      ModuleCat.Hom.hom m
        (ψ.hom (((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv.hom z))) he
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using hcomp

set_option backward.isDefEq.respectTransparency false in
/-- **Deliverable 2 (task -2-1): the induced-homology identity pinning
`tateNegTermHom` to `tateNegIsoHomology`.**  On the concrete `Zⁱ/Bⁱ` homology
models, transporting a Tate cocycle class `mk z` (at degree `Int.negSucc n` of
`tateComplex A`) back through `((tateComplex A).sc _).moduleCatHomologyIso.inv`,
applying `tateNegIsoHomology.hom`, and re-identifying with the chains-`n` model
`((inhomogeneousChains A).sc n).moduleCatHomologyIso` yields the class of the
degree-term map `tateNegTermHom A n` on `z`.  Unlike the same-shape sibling
`restrictedInfTransTateIso_hom_mkQ`, this identity crosses complex shapes
(`tateComplex` over `ComplexShape.up ℤ` at degree `Int.negSucc n` ↔
`inhomogeneousChains` over `ComplexShape.down ℕ` at degree `n`); via the bridge
lemma `tateNegIsoHomology_eq_homologyIsoNeg` it factors as the two term-induced
factors `(restrictionHomologyIso …).symm` and `homologyMapIso restrictionLEIso`.
The identity pins the term map to the actual iso — no faithfulness risk. -/
-- blueprint.tex profinite-cohom:homology (modified homology, deg-i term; induced hom.)
lemma tateNegIsoHomology_hom_mkQ (n : ℕ) [NeZero n]
    (z : LinearMap.ker ((tateComplex A).sc (Int.negSucc n)).g.hom)
    (hz : (tateNegTermHom A n).hom
          (((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
              (i := n) (i' := Int.negSucc n) (embLE_f_negSucc n)).inv.hom z.val) ∈
        LinearMap.ker ((groupHomology.inhomogeneousChains A).sc n).g.hom) :
    ((groupHomology.inhomogeneousChains A).sc n).moduleCatHomologyIso.hom.hom
        ((tateNegIsoHomology A (Int.negSucc n) n (Int.negSucc_eq n ▸ rfl)).hom.hom
          (((tateComplex A).sc (Int.negSucc n)).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨(tateNegTermHom A n).hom
              (((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
                  (i := n) (i' := Int.negSucc n) (embLE_f_negSucc n)).inv.hom z.val), hz⟩ :
            LinearMap.ker ((groupHomology.inhomogeneousChains A).sc n).g.hom) := by
  -- The target cocycle.
  set w : LinearMap.ker ((groupHomology.inhomogeneousChains A).sc n).g.hom :=
    ⟨(tateNegTermHom A n).hom
      (((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
          (i := n) (i' := Int.negSucc n) (embLE_f_negSucc n)).inv.hom z.val), hz⟩ with hw
  -- The connecting-data cycles map underlying `tateNegIsoHomology` at this degree.
  set ψ : (tateComplex A).cycles (Int.negSucc n) ⟶
      (groupHomology.inhomogeneousChains A).cycles n :=
    ((tateComplex A).restrictionCyclesIso (ComplexShape.embeddingUpIntLE (-1)) n (n - 1)
        (by cases n <;> simp) (embLE_f_negSucc n)
        (k' := Int.negSucc n + 1)
        (by have := NeZero.ne n; simp only [ComplexShape.embeddingUpIntLE_f]; omega)
        (by simp)).inv ≫
      HomologicalComplex.cyclesMap (tateComplexConnectData A).restrictionLEIso.hom n with hψ
  -- Naturality: `homologyπ ≫ tateNegIsoHomology.hom = ψ ≫ homologyπ`.
  have hnat : (tateComplex A).homologyπ (Int.negSucc n) ≫
        (tateNegIsoHomology A (Int.negSucc n) n (Int.negSucc_eq n ▸ rfl)).hom
      = ψ ≫ (groupHomology.inhomogeneousChains A).homologyπ n := by
    rw [show (tateNegIsoHomology A (Int.negSucc n) n (Int.negSucc_eq n ▸ rfl))
          = (tateComplexConnectData A).homologyIsoNeg n (Int.negSucc n)
              (by exact_mod_cast Int.negSucc_eq n) from rfl,
      CochainComplex.ConnectData.homologyIsoNeg]
    simp only [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.homologyMapIso_hom]
    rw [HomologicalComplex.homologyπ_restrictionHomologyIso_inv_assoc,
      HomologicalComplex.homologyπ_naturality]
    rfl
  -- The cycles-model identity: `ψ` sends the underlying cocycle of `z` to `w`.
  -- First as a morphism identity `cycIso.inv ≫ ψ ≫ iCycles = i ≫ restrictionXIso.inv ≫ term`.
  -- `ψ` composed with the target cycles-inclusion, as a morphism (proved at HomologicalComplex
  -- level with the RestrictionHomology `_assoc` simp lemmas).
  have key : ((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv ≫ ψ ≫
        (groupHomology.inhomogeneousChains A).iCycles n
      = ((tateComplex A).sc (Int.negSucc n)).moduleCatLeftHomologyData.i ≫
          ((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
              (i := n) (i' := Int.negSucc n) (embLE_f_negSucc n)).inv ≫ tateNegTermHom A n := by
    rw [hψ]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.restrictionCyclesIso_inv_iCycles_assoc]
    simp only [HomologicalComplex.iCycles, ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
    rfl
  have hψc : ψ.hom (((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv.hom z)
      = ((groupHomology.inhomogeneousChains A).sc n).moduleCatCyclesIso.inv.hom w := by
    apply (ModuleCat.mono_iff_injective
      ((groupHomology.inhomogeneousChains A).iCycles n)).1 inferInstance
    have e1 : ((groupHomology.inhomogeneousChains A).iCycles n)
          (ψ (((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv z))
        = (((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv ≫ ψ ≫
            (groupHomology.inhomogeneousChains A).iCycles n) z := rfl
    have e2 : ((groupHomology.inhomogeneousChains A).iCycles n)
          (((groupHomology.inhomogeneousChains A).sc n).moduleCatCyclesIso.inv w)
        = (((groupHomology.inhomogeneousChains A).sc n).moduleCatCyclesIso.inv ≫
            ((groupHomology.inhomogeneousChains A).sc n).iCycles) w := rfl
    rw [e1, e2, key, ShortComplex.moduleCatCyclesIso_inv_iCycles]
    rfl
  -- The `homologyπ`-level identity feeding the mkQ bridge.
  have hmain : (tateNegIsoHomology A (Int.negSucc n) n (Int.negSucc_eq n ▸ rfl)).hom.hom
        (((tateComplex A).sc (Int.negSucc n)).homologyπ.hom
          (((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv.hom z))
      = ((groupHomology.inhomogeneousChains A).sc n).homologyπ.hom
          (((groupHomology.inhomogeneousChains A).sc n).moduleCatCyclesIso.inv.hom w) := by
    have hev : ((tateComplex A).homologyπ (Int.negSucc n) ≫
          (tateNegIsoHomology A (Int.negSucc n) n (Int.negSucc_eq n ▸ rfl)).hom).hom
            (((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv.hom z)
        = (ψ ≫ (groupHomology.inhomogeneousChains A).homologyπ n).hom
            (((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv.hom z) := by
      rw [hnat]
      rfl
    rw [← hψc]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hev
    exact hev
  -- Assemble via the mkQ bridge.
  exact moduleCatHomologyIso_hom_mkQ_of_π _ z w hmain

set_option backward.isDefEq.respectTransparency false in
/-- **Deliverable (task -2-3-1): the induced-homology identity pinning
`tateNegTermInv` to `tateNegIsoHomology.inv`.**  Mirror of
`tateNegIsoHomology_hom_mkQ` for the *inverse* direction (chains-`n` model →
Tate-`negSucc n` model): transporting a chains cocycle class `mk z` back through
`((inhomogeneousChains A).sc n).moduleCatHomologyIso.inv`, applying
`tateNegIsoHomology.inv`, and re-identifying with the Tate-`negSucc n` model
`((tateComplex A).sc (Int.negSucc n)).moduleCatHomologyIso.hom` yields the class
of `restrictionXIso.hom (tateNegTermInv A n z)`.  Via `homologyIsoNeg` the inverse
factors as `homologyMap restrictionLEIso.inv ≫ (restrictionHomologyIso …).hom`,
using the `_hom` (rather than `_inv`) `restrictionCyclesIso`/`restrictionXIso`
simp lemmas.  Pins the term map to the actual iso — no faithfulness risk. -/
-- blueprint.tex profinite-cohom:homology (modified homology, deg-i term; induced inv.)
lemma tateNegIsoHomology_inv_mkQ (n : ℕ) [NeZero n]
    (z : LinearMap.ker ((groupHomology.inhomogeneousChains A).sc n).g.hom)
    (hz : ((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
              (i := n) (i' := Int.negSucc n) (embLE_f_negSucc n)).hom.hom
          ((tateNegTermInv A n).hom z.val) ∈
        LinearMap.ker ((tateComplex A).sc (Int.negSucc n)).g.hom) :
    ((tateComplex A).sc (Int.negSucc n)).moduleCatHomologyIso.hom.hom
        ((tateNegIsoHomology A (Int.negSucc n) n (Int.negSucc_eq n ▸ rfl)).inv.hom
          (((groupHomology.inhomogeneousChains A).sc n).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk z)))
      = Submodule.Quotient.mk
          (⟨((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
                  (i := n) (i' := Int.negSucc n) (embLE_f_negSucc n)).hom.hom
              ((tateNegTermInv A n).hom z.val), hz⟩ :
            LinearMap.ker ((tateComplex A).sc (Int.negSucc n)).g.hom) := by
  -- The target cocycle (in the Tate `negSucc n` model).
  set w : LinearMap.ker ((tateComplex A).sc (Int.negSucc n)).g.hom :=
    ⟨((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
          (i := n) (i' := Int.negSucc n) (embLE_f_negSucc n)).hom.hom
      ((tateNegTermInv A n).hom z.val), hz⟩ with hw
  -- The connecting-data cycles map underlying `tateNegIsoHomology.inv` at this degree.
  set ψ : (groupHomology.inhomogeneousChains A).cycles n ⟶
      (tateComplex A).cycles (Int.negSucc n) :=
    HomologicalComplex.cyclesMap (tateComplexConnectData A).restrictionLEIso.inv n ≫
      ((tateComplex A).restrictionCyclesIso (ComplexShape.embeddingUpIntLE (-1)) n (n - 1)
        (by cases n <;> simp) (embLE_f_negSucc n)
        (k' := Int.negSucc n + 1)
        (by have := NeZero.ne n; simp only [ComplexShape.embeddingUpIntLE_f]; omega)
        (by simp)).hom with hψ
  -- Naturality: `homologyπ ≫ tateNegIsoHomology.inv = ψ ≫ homologyπ`.
  have hnat : (groupHomology.inhomogeneousChains A).homologyπ n ≫
        (tateNegIsoHomology A (Int.negSucc n) n (Int.negSucc_eq n ▸ rfl)).inv
      = ψ ≫ (tateComplex A).homologyπ (Int.negSucc n) := by
    rw [show (tateNegIsoHomology A (Int.negSucc n) n (Int.negSucc_eq n ▸ rfl))
          = (tateComplexConnectData A).homologyIsoNeg n (Int.negSucc n)
              (by exact_mod_cast Int.negSucc_eq n) from rfl,
      CochainComplex.ConnectData.homologyIsoNeg]
    simp only [Iso.trans_inv, Iso.symm_inv, HomologicalComplex.homologyMapIso_inv]
    rw [HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.homologyπ_restrictionHomologyIso_hom]
    rfl
  -- The cycles-model morphism identity for `ψ`.
  have key : ((groupHomology.inhomogeneousChains A).sc n).moduleCatCyclesIso.inv ≫ ψ ≫
        (tateComplex A).iCycles (Int.negSucc n)
      = ((groupHomology.inhomogeneousChains A).sc n).moduleCatLeftHomologyData.i ≫
          tateNegTermInv A n ≫
          ((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
              (i := n) (i' := Int.negSucc n) (embLE_f_negSucc n)).hom := by
    rw [hψ]
    simp only [Category.assoc, HomologicalComplex.restrictionCyclesIso_hom_iCycles,
      HomologicalComplex.cyclesMap_i_assoc]
    simp only [HomologicalComplex.iCycles, ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
    rfl
  have hψc : ψ.hom (((groupHomology.inhomogeneousChains A).sc n).moduleCatCyclesIso.inv.hom z)
      = ((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv.hom w := by
    apply (ModuleCat.mono_iff_injective
      ((tateComplex A).iCycles (Int.negSucc n))).1 inferInstance
    have e1 : ((tateComplex A).iCycles (Int.negSucc n))
          (ψ (((groupHomology.inhomogeneousChains A).sc n).moduleCatCyclesIso.inv z))
        = (((groupHomology.inhomogeneousChains A).sc n).moduleCatCyclesIso.inv ≫ ψ ≫
            (tateComplex A).iCycles (Int.negSucc n)) z := rfl
    have e2 : ((tateComplex A).iCycles (Int.negSucc n))
          (((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv w)
        = (((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv ≫
            ((tateComplex A).sc (Int.negSucc n)).iCycles) w := rfl
    rw [e1, e2, key, ShortComplex.moduleCatCyclesIso_inv_iCycles]
    rfl
  -- The `homologyπ`-level identity feeding the mkQ bridge.
  have hmain : (tateNegIsoHomology A (Int.negSucc n) n (Int.negSucc_eq n ▸ rfl)).inv.hom
        (((groupHomology.inhomogeneousChains A).sc n).homologyπ.hom
          (((groupHomology.inhomogeneousChains A).sc n).moduleCatCyclesIso.inv.hom z))
      = ((tateComplex A).sc (Int.negSucc n)).homologyπ.hom
          (((tateComplex A).sc (Int.negSucc n)).moduleCatCyclesIso.inv.hom w) := by
    have hev : ((groupHomology.inhomogeneousChains A).homologyπ n ≫
          (tateNegIsoHomology A (Int.negSucc n) n (Int.negSucc_eq n ▸ rfl)).inv).hom
            (((groupHomology.inhomogeneousChains A).sc n).moduleCatCyclesIso.inv.hom z)
        = (ψ ≫ (tateComplex A).homologyπ (Int.negSucc n)).hom
            (((groupHomology.inhomogeneousChains A).sc n).moduleCatCyclesIso.inv.hom z) := by
      rw [hnat]
      rfl
    rw [← hψc]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hev
    exact hev
  -- Assemble via the mkQ bridge.
  exact moduleCatHomologyIso_hom_mkQ_of_π _ z w hmain

set_option backward.isDefEq.respectTransparency false in
/-- **Cocycle preservation for `restrictionXIso.hom ∘ tateNegTermInv`** (task -2-3-3).
The inverse term map `tateNegTermInv A n` (= `restrictionLEIso.inv.f n`) followed
by the shape-crossing degree conversion `restrictionXIso.hom` carries a chains-`n`
cocycle (`ker ((inhomogeneousChains A).sc n).g`) into the Tate-`Int.negSucc n`
cocycles (`ker ((tateComplex A).sc (Int.negSucc n)).g`).  These maps are
chain-map / degree-iso components, so — via the cycles-level morphism identity
`key` (mirror of the one inside `tateNegIsoHomology_inv_mkQ`) — the composite of
`z.val` equals `iCycles (…)`, which lands in `ker g` by `ShortComplex.iCycles_g`. -/
-- blueprint.tex profinite-cohom:homology (modified homology, deg-i term; cocycle preservation)
lemma tateNegTermInv_restrictionXIso_mem_cycles (n : ℕ) [NeZero n]
    (z : LinearMap.ker ((groupHomology.inhomogeneousChains A).sc n).g.hom) :
    ((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
            (i := n) (i' := Int.negSucc n) (embLE_f_negSucc n)).hom.hom
        ((tateNegTermInv A n).hom z.val)
      ∈ LinearMap.ker ((tateComplex A).sc (Int.negSucc n)).g.hom := by
  -- The connecting-data cycles map underlying `tateNegIsoHomology.inv` at this degree.
  set ψ : (groupHomology.inhomogeneousChains A).cycles n ⟶
      (tateComplex A).cycles (Int.negSucc n) :=
    HomologicalComplex.cyclesMap (tateComplexConnectData A).restrictionLEIso.inv n ≫
      ((tateComplex A).restrictionCyclesIso (ComplexShape.embeddingUpIntLE (-1)) n (n - 1)
        (by cases n <;> simp) (embLE_f_negSucc n)
        (k' := Int.negSucc n + 1)
        (by have := NeZero.ne n; simp only [ComplexShape.embeddingUpIntLE_f]; omega)
        (by simp)).hom with hψ
  -- The cycles-model morphism identity for `ψ`.
  have key : ((groupHomology.inhomogeneousChains A).sc n).moduleCatCyclesIso.inv ≫ ψ ≫
        (tateComplex A).iCycles (Int.negSucc n)
      = ((groupHomology.inhomogeneousChains A).sc n).moduleCatLeftHomologyData.i ≫
          tateNegTermInv A n ≫
          ((tateComplex A).restrictionXIso (ComplexShape.embeddingUpIntLE (-1))
              (i := n) (i' := Int.negSucc n) (embLE_f_negSucc n)).hom := by
    rw [hψ]
    simp only [Category.assoc, HomologicalComplex.restrictionCyclesIso_hom_iCycles,
      HomologicalComplex.cyclesMap_i_assoc]
    simp only [HomologicalComplex.iCycles, ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
    rfl
  -- Evaluate `key` at the cocycle element `z`.
  have happ := congrArg (fun m : _ ⟶ _ => ModuleCat.Hom.hom m z) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ShortComplex.moduleCatLeftHomologyData_i_hom] at happ
  -- `iCycles ≫ g = 0`, so the composite lands in `ker g`.
  have hg : (tateComplex A).iCycles (Int.negSucc n) ≫
      ((tateComplex A).sc (Int.negSucc n)).g = 0 :=
    ((tateComplex A).sc (Int.negSucc n)).iCycles_g
  have hg2 : ((tateComplex A).sc (Int.negSucc n)).g.hom.comp
      ((tateComplex A).iCycles (Int.negSucc n)).hom = 0 := by
    have hh := congrArg ModuleCat.Hom.hom hg
    rwa [ModuleCat.hom_comp, ModuleCat.hom_zero] at hh
  rw [LinearMap.mem_ker]
  exact happ ▸ LinearMap.congr_fun hg2
    (ψ.hom (((groupHomology.inhomogeneousChains A).sc n).moduleCatCyclesIso.inv.hom z))

/-- **Bridge lemma.**  The project-level natural iso `tateNegIsoHomology`
(= `TateCohomology.isoGroupHomology m n hmn |>.app A`) is, on the nose, the
`ConnectData` homology iso `homologyIsoNeg`, exposing that it factors as
`(restrictionHomologyIso …).symm ≪≫ homologyMapIso restrictionLEIso` — both
factors induced by the term maps `tateNegTermHom`/`tateNegTermInv`. -/
-- blueprint.tex profinite-cohom:homology (modified homology, deg-i term)
lemma tateNegIsoHomology_eq_homologyIsoNeg (m : ℤ) (n : ℕ) (hmn : m = -(n + 1))
    [NeZero n] :
    (CFT.ProfiniteCohomology.tateNegIsoHomology A m n hmn)
      = (tateComplexConnectData A).homologyIsoNeg n m hmn :=
  rfl

end TateNegTerm

end CFT.ClassFormations
