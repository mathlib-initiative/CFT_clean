/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.CorestrictionLimit
import CFT.ProfiniteCohomology.Tate
import CFT.ProfiniteCohomology.HSideColimit
import CFT.Foundations.TateChangeOfGroup
import CFT.ProfiniteCohomology.TateCohomologyZeroCoind
import CFT.Foundations.TateGroupIso
import CFT.Foundations.TateCorGroupIso
import CFT.ProfiniteCohomology.DeflationCompatiblePair
import CFT.ProfiniteCohomology.TateCorInvariants
import CFT.ProfiniteCohomology.HomologyDeflationTransitionBridgeCorLayer
import CFT.ProfiniteCohomology.TateNegOneCorestriction
import CFT.ProfiniteCohomology.CoeffNormCoindBridge
import CFT.ProfiniteCohomology.HomologyCoindIsoCoinf

/-!
# Part 7: the per-layer **Tate** corestriction (deflation-limit regime, `i ≤ 0`)

This module builds the Tate-cohomology analogue of the finite-layer corestriction
`layerCor` (`CorestrictionLimit.lean`, ordinary cohomology) needed for the
non-positive (deflation-limit) regime of the profinite corestriction morphism
`tateProfiniteCor A H i` for `i ≤ 0` (blueprint
`\label{profinite-cohom:functor-limit}` clause (c), Tate form, consumed by
`prop:profinite-cup-compat` (iii)/(iv)).

For an open normal `U ⊴ G` with `U ⊆ H`, the layer subgroup `H/U = corLayerSubgroup H U`
is a finite-index subgroup of `G/U` sharing the coefficient module `A^U`
(`corLayerCoeff`: `A^{U∩H} = A^U` since `U ⊆ H`).  The per-layer Tate
corestriction

  `Ĥⁱ(H/(U∩H), (A↓H)^{U∩H}) ⟶ Ĥⁱ(G/U, A^U)`

is the domain-matching compatible-pair isomorphism `corLayerCoeffIso` (transporting
along the group iso `corLayerEquiv`) followed by the finite-group Tate
corestriction `CFT.Foundations.tateCor` of `foundations:tate-cor-res` (Prop. 1.20).

## Main definitions

* `CFT.ProfiniteCohomology.invariants_res_eq` — `A^{U∩H} = A^U` inside `A` when
  `U ⊆ H` (both inclusions `invariants_res_le`, `invariants_le_res`).
* `CFT.ProfiniteCohomology.corLayerCoeffIso` — the compatible-pair coefficient
  *isomorphism* upgrading `corLayerCoeff` (the inclusion is a bijection since
  `U ⊆ H`).
* `CFT.ProfiniteCohomology.tateLayerCor A H U hUH i` — the finite-layer Tate
  corestriction (deliverable 1 of `profinite-cohom-18-5`).

## Reuse

`corLayerEquiv` / `corLayerCoeff` / `corLayerSubgroup` (CorestrictionLimit.lean);
`invariants_res_le` / `invariants_le_res` (RestrictionLimit.lean); the finite-group
Tate corestriction `CFT.Foundations.tateCor` (TateChangeOfGroup.lean); the
compatible-pair Tate group-relabeling isomorphism
`tateCohomologyIsoOfCompatiblePair` (TateGroupIso.lean).  No deflation, `cor`, or
transition piece is redefined.
-/

open CategoryTheory Rep Representation groupCohomology CFT.Foundations

namespace CFT.ProfiniteCohomology

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so the statements below stay
-- defeq-interchangeable with the `Fintype.ofFinite _` spelling (TechDebt.md Part II, rule 1 idiom).
private noncomputable local instance instFintypeOfFiniteTateCorestrictionLimit (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

universe u

section TateLayer

variable {k G : Type u} [CommRing k] [Group G] {A : Rep k G} {H : Subgroup G}

/-- `A^{U∩H} = A^U` inside `A` when `U ⊆ H` (Tate-layer coefficient identification):
the two fixed submodules coincide, by `invariants_res_le` (needs `U ⊆ H`) and
`invariants_le_res` (general). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (`A^U` common to both layers)
theorem invariants_res_eq {U : Subgroup G} (hUH : U ≤ H) :
    invariants ((Rep.res H.subtype A).ρ.comp (U.subgroupOf H).subtype)
      = invariants (A.ρ.comp U.subtype) :=
  le_antisymm (invariants_res_le A H hUH) invariants_le_res

/-- The **reverse** coefficient morphism to `corLayerCoeff`: the
`↥(corLayerSubgroup H U)`-equivariant inclusion `A^U ↪ A^{U∩H}`
(`invariants_le_res`), transported to a morphism of `↥(corLayerSubgroup H U)`-reps
via `corLayerEquiv`. Together with `corLayerCoeff` it exhibits both maps as
mutually inverse (the underlying inclusions are equal submodules, `invariants_res_eq`). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (coefficient identification `A^U = A^{U∩H}`)
noncomputable def corLayerCoeffInv {U : Subgroup G} [U.Normal] (hUH : U ≤ H) :
    Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U) ⟶
      Rep.res (corLayerEquiv H U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H)) :=
  Rep.ofHom ⟨Submodule.inclusion (invariants_le_res (A := A) (H := H)), fun g => by
    have key : ∀ k : H ⧸ U.subgroupOf H,
        (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H)).ρ k
            ∘ₗ (Submodule.inclusion (invariants_le_res (A := A) (H := H)))
          = (Submodule.inclusion (invariants_le_res (A := A) (H := H)))
            ∘ₗ (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U)).ρ
                (corLayerEquiv H U k) := by
      intro k
      refine QuotientGroup.induction_on k ?_
      intro h
      ext a
      rfl
    -- `hUH` is part of port-source's signature (it fixes the layer), but the inclusion
    -- `A^U ↪ A^{U∩H}` does not need it; a use keeps the binder name (TechDebt.md Part II).
    have _ := hUH
    have := key ((corLayerEquiv H U).symm g)
    simpa using this.symm⟩

/-- The **compatible-pair coefficient isomorphism** for the Tate corestriction
layer: `corLayerCoeff` (`A^{U∩H} ↪ A^U`) is an isomorphism since `U ⊆ H` forces
`A^{U∩H} = A^U`; its inverse is `corLayerCoeffInv`. This is the coefficient half
`φ` of the compatible pair `(corLayerEquiv⁻¹, φ)` fed to
`tateCohomologyIsoOfCompatiblePair`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (coefficient identification, iso form)
noncomputable def corLayerCoeffIso {U : Subgroup G} [U.Normal] (hUH : U ≤ H) :
    Rep.res (corLayerEquiv H U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res H.subtype A) (U.subgroupOf H)) ≅
      Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U) where
  hom := corLayerCoeff hUH
  inv := corLayerCoeffInv hUH
  hom_inv_id := by apply Rep.hom_ext; ext x; rfl
  inv_hom_id := by apply Rep.hom_ext; ext x; rfl

@[simp]
theorem corLayerCoeffIso_hom {U : Subgroup G} [U.Normal] (hUH : U ≤ H) :
    (corLayerCoeffIso (A := A) hUH).hom = corLayerCoeff hUH :=
  rfl

@[simp]
theorem corLayerCoeffIso_inv {U : Subgroup G} [U.Normal] (hUH : U ≤ H) :
    (corLayerCoeffIso (A := A) hUH).inv = corLayerCoeffInv hUH :=
  rfl

/-- **The per-layer Tate corestriction** (deliverable 1 of `profinite-cohom-18-5`):
`Ĥⁱ(H/(U∩H), (A↓H)^{U∩H}) ⟶ Ĥⁱ(G/U, A^U)` for an open normal `U ⊴ G` with
`U ⊆ H` and `i ≤ 0` — the Tate analogue of `layerCor`.

It is the domain-matching compatible-pair isomorphism `corLayerCoeffIso`
(transporting along the group iso `corLayerEquiv H U` between `H/(U∩H)` and the
finite-index layer subgroup `H/U = corLayerSubgroup H U ⊆ G/U`) followed by the
finite-group Tate corestriction `CFT.Foundations.tateCor` (`foundations:tate-cor-res`,
Prop. 1.20). This is `cor^{G/U}_{H/U}` on Tate cohomology, the `U`-th component of
the deflation-limit regime of `tateProfiniteCor`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (finite-layer Tate corestriction)
@[implicit_reducible]
noncomputable def tateLayerCor (A : Rep k G) (H : Subgroup G) (U : Subgroup G) [U.Normal]
    [Finite (G ⧸ U)] [Finite (H ⧸ U.subgroupOf H)] [Finite ↥(corLayerSubgroup H U)]
    (hUH : U ≤ H) (i : ℤ) :
    (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants (Rep.res H.subtype A)
        (U.subgroupOf H)) ⟶
      (_root_.tateCohomologyFunctor i).obj (Rep.quotientToInvariants A U) :=
  (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
      (corLayerCoeffIso (A := A) (H := H) hUH) i).hom ≫
    CFT.Foundations.tateCor (Rep.quotientToInvariants A U) (corLayerSubgroup H U) i

/-- **Definitional unfolding** of `tateLayerCor` into its two atoms (the
compatible-pair group-relabel iso `corLayerEquiv`, followed by the finite Tate
corestriction).  A cheap `rfl` equation for rewriting without forcing whnf. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (finite-layer Tate corestriction, unfolding)
theorem tateLayerCor_eq (A : Rep k G) (H U : Subgroup G) [U.Normal]
    [Finite (G ⧸ U)] [Finite (H ⧸ U.subgroupOf H)] [Finite ↥(corLayerSubgroup H U)]
    (hUH : U ≤ H) (i : ℤ) :
    tateLayerCor A H U hUH i
      = (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
          (corLayerCoeffIso (A := A) (H := H) hUH) i).hom
        ≫ CFT.Foundations.tateCor (Rep.quotientToInvariants A U) (corLayerSubgroup H U) i := rfl

end TateLayer

section FiniteCrux

open CategoryTheory

section DeflationHomologyCoeff

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

omit [Finite G] in
/-- **Coefficient naturality of `deflationHomology` in `groupHomology.map (id)` form.**
For any coefficient morphism `f : A ⟶ B` in `Rep k G` and a normal subgroup
`U ⊴ G` (finite), the homology deflation `deflationHomology` (coinflation followed
by the coefficient norm `N_U`) commutes with the change-of-group-free
`groupHomology.map (MonoidHom.id …)` of `f` on the source and of the induced
invariants morphism `f^U = (quotientToInvariantsFunctor U).map f` on the quotient:

  `deflationHomology A U n ≫ groupHomology.map (id_{G/U}) f^U n`
  ` = groupHomology.map (id_G) f n ≫ deflationHomology B U n`.

This is the `groupHomology.map`-oriented reading of the naturality of the
deflation natural transformation `coinfNatTrans ≫ (coeffNorm)_*` (`coeffNorm`
coefficient naturality is `coeffNorm_naturality`, Deflation.lean).  It is the
deflation-side input to the trace-factor of
`tateCorHomologyNeg_comp_deflationHomology_neg`: applied to `f = coindResTrace B K`
it says the coset-sum trace commutes with the `Q`-side homology deflation.
Generic restatement of the local `hDH` inside `deflationTateNeg_naturality`
(Deflation.lean). -/
-- blueprint.tex profinite-cohom:deflation (deflationHomology coefficient naturality,
-- groupHomology.map form)
theorem deflationHomology_map_id_naturality {A B : Rep k G} (f : A ⟶ B)
    (U : Subgroup G) [U.Normal] [Finite U] (n : ℕ) :
    deflationHomology A U n
        ≫ groupHomology.map (MonoidHom.id (G ⧸ U))
            ((Rep.quotientToInvariantsFunctor (k := k) U).map f) n
      = groupHomology.map (MonoidHom.id G) f n ≫ deflationHomology B U n := by
  classical
  -- Package `deflationHomology` as the natural transformation
  -- `coinfNatTrans ≫ (coeffNorm)_*` and read off its naturality square, exactly
  -- as in the local `hDH` step of `deflationTateNeg_naturality`.
  let coeffNormNat : Rep.quotientToCoinvariantsFunctor (k := k) U
      ⟶ Rep.quotientToInvariantsFunctor (k := k) U :=
    { app := fun X => coeffNorm X U
      naturality := fun _ _ φ => coeffNorm_naturality φ U }
  let dHNat : groupHomology.functor k G n
      ⟶ Rep.quotientToInvariantsFunctor (k := k) U ⋙ groupHomology.functor k (G ⧸ U) n :=
    groupHomology.coinfNatTrans (k := k) U n
      ≫ Functor.whiskerRight coeffNormNat (groupHomology.functor k (G ⧸ U) n)
  -- Read `deflationHomology` through its API `deflationHomology_eq` (coinflation, the
  -- tagged `coinflationHomology`, then `(coeffNorm)_*`) instead of unfolding it.
  have hDHf : (coinflationHomology A U n
          ≫ (groupHomology.functor k (G ⧸ U) n).map (coeffNorm A U))
        ≫ (groupHomology.functor k (G ⧸ U) n).map
            ((Rep.quotientToInvariantsFunctor (k := k) U).map f)
      = (groupHomology.functor k G n).map f
          ≫ coinflationHomology B U n ≫ (groupHomology.functor k (G ⧸ U) n).map (coeffNorm B U) :=
    (dHNat.naturality f).symm
  rw [deflationHomology_eq, deflationHomology_eq]
  simp only [groupHomology.functor_map] at hDHf ⊢
  exact hDHf

end DeflationHomologyCoeff

section CorNormKerInclusion

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- **The degree-`(-1)` corestriction on norm kernels is the underlying inclusion**
`{}_{N_H}(A↓H) ↪ {}_{N_G}A`.  On underlying vectors `corNormKerMap A H`
(`= N_{G/H} ∘ (Tate–Shapiro concentration)`) is the identity: the concentrated
function `shapiroCoeff (A↓H) a` is supported on `H`, so the coset-sum trace
`coindResTrace A H = ∑_{c ∈ H\G} c̄⁻¹ · f(c̄)` picks up only the identity coset
(whose representative lies in `H`), returning `a` itself.  (It is a genuine
transfer only after passing to the augmentation quotient — the coset-sum shows up
via the `N_G = (∑_c ρ(c)) ∘ N_H` factorisation, not at the cycle level.) -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-(-1) corestriction is the
-- norm-kernel inclusion
theorem corNormKerMap_coe (A : Rep k G) (H : Subgroup G) [Finite ↥H]
    (x : normKer (Rep.res H.subtype A)) :
    (corNormKerMap A H x : A.V) = (x : A.V) := by
  classical
  rw [corNormKerMap, LinearMap.comp_apply, coeffMapNormKer_coe, shapiroNegOneNormKer_coe,
    coindResTrace_hom_apply]
  rw [Finset.sum_eq_single (Quotient.mk (QuotientGroup.rightRel H) (1 : G))]
  · -- identity coset: representative lies in `H`, term is `ρ(c̄)⁻¹ ρ(c̄) x = x`.
    rw [shapiroCoeff_coe_apply]
    have hmem : (Quotient.mk (QuotientGroup.rightRel H) (1 : G)).out ∈ H := by
      have heq : Quotient.mk (QuotientGroup.rightRel H)
            ((Quotient.mk (QuotientGroup.rightRel H) (1 : G)).out) = Quotient.mk _ (1 : G) :=
        Quotient.out_eq _
      have hrel := QuotientGroup.rightRel_apply.mp (Quotient.exact heq)
      simpa using hrel
    rw [dite_eq_left hmem]
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply]
  · -- every other coset: representative avoids `H`, so the concentrated value is `0`.
    intro q _ hq
    rw [shapiroCoeff_coe_apply, dite_eq_right]
    · simp
    · intro hmem
      apply hq
      rw [← q.out_eq]
      apply Quotient.sound
      exact QuotientGroup.rightRel_apply.mpr (by simpa using H.inv_mem hmem)
  · simp

end CorNormKerInclusion

/-!
## Finite crux: Tate corestriction commutes with deflation (`profinite-cohom-18-5-2-1-1`)

The genuinely-new finite-group content behind the deflation-naturality of the
per-layer Tate corestriction (`tateLayerCorNatTrans`, `DeflationCompat` above): for
a **finite** group `Q`, a subgroup `K ⊆ Q`, and a normal subgroup `N ⊴ Q` with
`N ≤ K`, the finite Tate corestriction commutes with the finite deflation.

This is the Tate/deflation analogue of the ordinary-cohomology cochain/homology
crux `cor_comp_inflation` (`CorestrictionLimit.lean`, blueprint
`profinite-cohom:functor-limit` (c)), transported to the non-positive Tate degree
`i ≤ 0` (deflation) regime.  It is stated over a single finite group so that the
four corners of the square close **on the nose** (with bare `deflation`s, no
third-isomorphism transport): the parent inter-layer naturality square of
`profinite-cohom-18-5-2-1` is recovered by instantiating

  `Q := G ⧸ V`,   `B := Rep.quotientToInvariants A V`,   `N := quotOfQuot V U`,
  `K := corLayerSubgroup H V`,

for open normal `V ≤ U` in `G` both `⊆ H`, and then transporting the
iterated-quotient corners `(G/V)/(U/V) ≅ G/U`, `(H/V)/… ≅ H/(U∩H)` along the
third-isomorphism / `corLayerEquiv` compatible-pair isos — that transport step is
the *separate* obligation `profinite-cohom-18-5-2-1-2`.  Under that
instantiation:
  * `deflation B N i hi = deflation (Rep.quotientToInvariants A V) (quotOfQuot V U) i hi` is the
    task's **G-side finite deflation**;
  * `tateCor B K i = tateCor (Rep.quotientToInvariants A V) (corLayerSubgroup H V) i` is the
    layer corestriction `cor^{G/V}_{H/V}`;
  * `deflation (Rep.res K.subtype B) (N.subgroupOf K) i hi` is the task's
    **H-side finite deflation** (up to the `corLayerEquiv` identification
    `corLayerSubgroup H V ≅ H/(V∩H)`, handled by the transport step);
  * `tateLayerCor B K N hNK i` is the layer corestriction at the iterated
    quotient, i.e. `cor^{G/U}_{H/U}` after transport.

The main square is assembled degreewise by case split on `i ≤ 0`, mirroring
`deflation_naturality` and its clauses `deflation_naturality_zero/_negOne/_neg`;
the three clause lemmas are stated here and their proofs deferred to the proof
children `profinite-cohom-18-5-2-1-1-2`, `-1-1-3`, `-1-1-4`.
-/

variable {k Q : Type u} [CommRing k] [Group Q] [Finite Q]
  (B : Rep k Q) (K N : Subgroup Q) [N.Normal] (hNK : N ≤ K)

-- `Q` is finite, so all the subgroups/quotients in sight are finite; declared as
-- canonical local instances so `deflation`/`tateCor`/`tateLayerCor` resolve.
-- (FACT-1/P7) removed six `local instance : Fintype _ := Fintype.ofFinite _`
-- lines; the file-wide `attribute [local instance] Fintype.ofFinite` supplies
-- the same canonical term as an app (avoids the fvar-vs-app defeq diamond).
local instance : (N.subgroupOf K).Normal := (‹N.Normal›).subgroupOf K

/-- **The finite Tate-corestriction/deflation square** (`\label{profinite-cohom:functor-limit}`
(c), Tate/deflation form; finite crux behind `tateLayerCorNatTrans`), degree-generic
in `i ≤ 0`.  For a finite group `Q`, subgroup `K` and normal `N ⊴ Q` with `N ≤ K`,
and coefficients `B : Rep k Q`: deflating `Ĥⁱ(K, B↓K)` onto the layer
`Ĥⁱ(K/(N∩K), (B↓K)^{N∩K})` and then corestricting up to `Ĥⁱ(Q/N, B^N)` agrees
with first corestricting `K → Q` and then deflating `Ĥⁱ(Q, B) → Ĥⁱ(Q/N, B^N)`.

This is the Tate analogue of `DeflationNaturalitySquare` / of the ordinary
`cor_comp_inflation`; the transport that identifies the parent's honest corners
(`G/U`, `H/(U∩H)`) with the iterated quotients here is the separate step
`profinite-cohom-18-5-2-1-2`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (Tate cor commutes with deflation, finite crux)
@[implicit_reducible]
def TateCorDeflationSquare (i : ℤ) (hi : i ≤ 0) : Prop :=
    deflation (Rep.res K.subtype B) (N.subgroupOf K) i hi ≫ tateLayerCor B K N hNK i
      = tateCor B K i ≫ deflation B N i hi

omit [Finite Q] in
/-- **Per-coset term** of `corInvariants_deflation_square_zero`: on a `K`-invariant vector
`w` of `B^N`, acting by the inverse of the representative of the coset
`corCosetEquiv K N hNK q ∈ (K/N)\(Q/N)` agrees with acting by the inverse of the representative
of `q ∈ K\Q`.  Extracted from that proof (PORT_STANDARD.md §3 rule 6). -/
theorem corCosetEquiv_out_inv_coe (q : Quotient (QuotientGroup.rightRel K))
    (w : (Rep.quotientToInvariants B N).V) (hw : ∀ g : Q, g ∈ K → B.ρ g (w : B.V) = w) :
    B.ρ (q.out)⁻¹ (w : B.V) =
      (((Rep.quotientToInvariants B N).ρ ((corCosetEquiv K N hNK q).out)⁻¹ w :
        (Rep.quotientToInvariants B N).V) : B.V) := by
  set c := corCosetEquiv K N hNK q with hc
  -- Pick a representative `gc : Q` of the chosen coset representative `c.out ∈ Q/N`.
  obtain ⟨gc, hgc⟩ := QuotientGroup.mk_surjective (c.out)
  -- Membership: `q.out * gc⁻¹ ∈ K`, from `N ⊴ Q`, `N ≤ K`.
  have hce : corCosetEquiv K N hNK q
      = Quotient.mk _ (QuotientGroup.mk' N q.out) := by
    conv_lhs => rw [← q.out_eq]
    rw [corCosetEquiv_mk]
  have hcoset : (Quotient.mk (QuotientGroup.rightRel (corLayerSubgroup K N)) c.out)
      = Quotient.mk _ (QuotientGroup.mk' N q.out) := by
    rw [c.out_eq, hc, hce]
  have hrel : ((QuotientGroup.mk' N q.out : Q ⧸ N) * (c.out)⁻¹) ∈ corLayerSubgroup K N :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact hcoset)
  have hrel' : ((QuotientGroup.mk (q.out * gc⁻¹) : Q ⧸ N)) ∈ corLayerSubgroup K N := by
    rw [← hgc] at hrel
    simpa [QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hrel
  obtain ⟨h, hh, hmap⟩ := hrel'
  have hu : h⁻¹ * (q.out * gc⁻¹) ∈ N := QuotientGroup.eq.1 hmap
  have hmem : q.out * gc⁻¹ ∈ K := by
    have he : q.out * gc⁻¹ = h * (h⁻¹ * (q.out * gc⁻¹)) := by group
    rw [he]; exact mul_mem hh (hNK hu)
  -- Compute the LHS coset term through `fixedRep_rho_coe`, using `gc` as a lift.
  have hlift : (c.out)⁻¹ = (QuotientGroup.mk (gc⁻¹) : Q ⧸ N) := by
    rw [← hgc]; rfl
  have hterm : (((Rep.quotientToInvariants B N).ρ (c.out)⁻¹ w :
      (Rep.quotientToInvariants B N).V) : B.V) = B.ρ gc⁻¹ (w : B.V) := by
    rw [hlift, fixedRep_rho_coe]
  rw [hterm]
  -- Both terms agree by `K`-invariance of `w`.
  have hinj : Function.Injective (B.ρ (q.out)) := by
    intro a b hab
    have := congrArg (B.ρ (q.out)⁻¹) hab
    simpa [← Module.End.mul_apply, ← map_mul] using this
  apply hinj
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
    ← Module.End.mul_apply, ← map_mul]
  exact (hw _ hmem).symm

/-- **Invariants-level coset-sum reconciliation** underlying the degree-`0`
finite Tate-cor/deflation square.  All four legs of the square are, at degree
`0`, `tateZeroπ`-induced maps on invariants (`deflation = deflationTateZero`
via `invariantsInclToFixed`, `tateLayerCor`/`tateCor` via `corInvariants`,
compatible-pair iso via `compatibleInvariantsMap`), so the square reduces to this
equality of the underlying invariants maps:

  `(A↓K)^K --incl--> ((A↓K)^{N∩K})^{K/(N∩K)} --compat--> (B^N↓)^{K/N}`
  `  --N_{(Q/N)/(K/N)}--> (B^N)^{Q/N}`

equals

  `(A↓K)^K --N_{Q/K}--> B^Q --incl--> (B^N)^{Q/N}`.

Both are the coset sum over `K\Q ≅ (K/N)\(Q/N)`; this identifies the two coset
transversals.  This is the Tate/deflation analogue of the degree-`0` case of
`corCochainMap_comp_inflation` (CorestrictionLimit.lean). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (finite crux, degree 0 invariants reconciliation)
-- Length (rule 6, ~55 lines): necessary — two coset sums over different transversals are
-- unfolded (`corInvariants_coe_apply'`) and reindexed along `corCosetEquiv`.  Extracted: the
-- per-coset identity `corCosetEquiv_out_inv_coe` (was ~35 lines inline; the proof was 104).
-- Constructions fine; direct strategy, not circular.
theorem corInvariants_deflation_square_zero :
    (ModuleCat.ofHom (invariantsInclToFixed (Rep.res K.subtype B) (N.subgroupOf K)) ≫
        ModuleCat.ofHom (compatibleInvariantsMap (corLayerEquiv K N).symm
          (corLayerCoeffIso (A := B) (H := K) hNK))) ≫
        ModuleCat.ofHom (CFT.Foundations.corInvariants (Rep.quotientToInvariants B N)
            (corLayerSubgroup K N))
      = ModuleCat.ofHom (CFT.Foundations.corInvariants B K) ≫
          ModuleCat.ofHom (invariantsInclToFixed B N) := by
  classical
  -- Canonical `Fintype` instances for the two right-coset spaces being reindexed.
  let iK : Fintype (Quotient (QuotientGroup.rightRel K)) := Fintype.ofFinite _
  let iL : Fintype (Quotient (QuotientGroup.rightRel (corLayerSubgroup K N))) :=
    Fintype.ofFinite _
  -- Reduce to an equality of underlying `B.V`-vectors.
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
  apply Subtype.ext
  apply Subtype.ext
  -- `xv`: the underlying (a priori only `K`-invariant) vector of `x`.
  set xv : B.V := (x : B.V) with hxv
  have hxinv : ∀ g : Q, g ∈ K → B.ρ g xv = xv := by
    intro g hg
    have := (Representation.mem_invariants _ _).1 x.2 ⟨g, hg⟩
    simpa [hxv, Rep.coe_res_obj_ρ'] using this
  -- The composite invariants element `w` on the LHS, with underlying vector `xv`.
  set w := compatibleInvariantsMap (corLayerEquiv K N).symm
      (corLayerCoeffIso (A := B) (H := K) hNK)
      (invariantsInclToFixed (Rep.res K.subtype B) (N.subgroupOf K) x) with hw
  have hwv : ((w : (Rep.quotientToInvariants B N).V) : B.V) = xv := by
    -- `compatibleInvariantsMap` is `φ.hom.hom` on vectors, `φ.hom = corLayerCoeff` is the
    -- inclusion; the closing `rfl` only unfolds the tagged `invariantsInclToFixed`.
    rw [hw, compatibleInvariantsMap_coe, corLayerCoeffIso_hom, corLayerCoeff, Rep.hom_ofHom,
      IntertwiningMap.coe_mk, Submodule.coe_inclusion]
    rfl
  -- Unfold the two coset sums (`corInvariants` is a `codRestrict` of a sum).
  have hcoeR : ((CFT.Foundations.corInvariants B K x : B.V))
      = ∑ q : Quotient (QuotientGroup.rightRel K), B.ρ (q.out)⁻¹ xv :=
    CFT.Foundations.corInvariants_coe_apply' B K x
  have hcoeL : (((CFT.Foundations.corInvariants (Rep.quotientToInvariants B N)
        (corLayerSubgroup K N) w : (Rep.quotientToInvariants B N).V)) : B.V)
      = ∑ c : Quotient (QuotientGroup.rightRel (corLayerSubgroup K N)),
          (((Rep.quotientToInvariants B N).ρ (c.out)⁻¹ (w : (Rep.quotientToInvariants B N).V) :
              (Rep.quotientToInvariants B N).V) : B.V) := by
    rw [CFT.Foundations.corInvariants_coe_apply', AddSubmonoidClass.coe_finsetSum]
  -- Rewrite both underlying vectors as coset sums.
  change (((CFT.Foundations.corInvariants (Rep.quotientToInvariants B N) (corLayerSubgroup K N) w :
        (Rep.quotientToInvariants B N).V)) : B.V)
      = ((invariantsInclToFixed B N (CFT.Foundations.corInvariants B K x) :
        (Rep.quotientToInvariants B N).V) : B.V)
  rw [hcoeL]
  have hRHS : ((invariantsInclToFixed B N (CFT.Foundations.corInvariants B K x) :
        (Rep.quotientToInvariants B N).V) : B.V)
      = ∑ q : Quotient (QuotientGroup.rightRel K), B.ρ (q.out)⁻¹ xv := by
    rw [show ((invariantsInclToFixed B N (CFT.Foundations.corInvariants B K x) :
        (Rep.quotientToInvariants B N).V) : B.V) =
          (CFT.Foundations.corInvariants B K x : B.V) from rfl, hcoeR]
  rw [hRHS]
  -- Reindex the `(corLayerSubgroup K N)\(Q/N)`-sum onto the `K\Q`-sum.
  refine (Fintype.sum_equiv (corCosetEquiv K N hNK)
    (fun q => B.ρ (q.out)⁻¹ xv)
    (fun c => (((Rep.quotientToInvariants B N).ρ (c.out)⁻¹
        (w : (Rep.quotientToInvariants B N).V) : (Rep.quotientToInvariants B N).V) : B.V))
    ?_).symm
  intro q
  rw [← hwv]
  exact corCosetEquiv_out_inv_coe B K N hNK q w (by rw [hwv]; exact hxinv)

/-- **Degree `0` clause** of the finite Tate-corestriction/deflation square
(`i = 0`; deflation is `deflationTateZero`, the identity on invariants). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (finite crux, degree 0 clause)
theorem tateCor_comp_deflation_zero (i : ℤ) (hi : i ≤ 0) (h0 : i = 0) :
    TateCorDeflationSquare B K N hNK i hi := by
  subst h0
  unfold TateCorDeflationSquare tateLayerCor
  rw [deflation_apply_zero, deflation_apply_zero]
  -- Cancel the epimorphism `tateZeroπ (B↓K)` on the source `Ĥ⁰(K, B↓K)`.
  have : Epi (CFT.ProfiniteCohomology.tateZeroπ (Rep.res K.subtype B)) :=
    (ModuleCat.epi_iff_surjective _).2 (CFT.ProfiniteCohomology.tateZeroπ_surjective _)
  rw [← cancel_epi (CFT.ProfiniteCohomology.tateZeroπ (Rep.res K.subtype B))]
  -- Push `tateZeroπ` through each degree-0 leg, converting to invariants maps.
  rw [reassoc_of% (CFT.ProfiniteCohomology.tateZeroπ_comp_deflationTateZero
        (Rep.res K.subtype B) (N.subgroupOf K)),
    reassoc_of% (CFT.ProfiniteCohomology.tateZeroπ_comp_tateCohomologyIsoOfCompatiblePair
        (corLayerEquiv K N).symm (corLayerCoeffIso (A := B) (H := K) hNK)),
    CFT.Foundations.tateZeroπ_comp_tateCor_zero (Rep.quotientToInvariants B N)
        (corLayerSubgroup K N),
    reassoc_of% (CFT.Foundations.tateZeroπ_comp_tateCor_zero B K),
    CFT.ProfiniteCohomology.tateZeroπ_comp_deflationTateZero B N]
  -- Both sides are now `(invariants composite) ≫ tateZeroπ (Rep.quotientToInvariants B N)`;
  -- the two invariants composites agree by the coset-sum reconciliation.
  simp only [← Category.assoc]
  rw [corInvariants_deflation_square_zero]

/-- **Trace factor commutes with the `Q`-side homology deflation**
(`\label{profinite-cohom:functor-limit}`
(c), trace-side ingredient of `tateCorHomologyNeg_comp_deflationHomology_neg`).

This is the coefficient-naturality of `deflationHomology` at the coset-sum trace
`coindResTrace B K : Coind_K^Q(Res_K B) ⟶ B` (`foundations:tate-cor-res`, Prop.
1.20): the trace map, passed to homology by `groupHomology.map (id_Q)`, commutes
with the `Q`-side homology deflation `deflationHomology _ N` (coinflation followed
by the coefficient norm `N_N`):

  `deflationHomology (Coind_K^Q(Res_K B)) N n`
  `  ≫ groupHomology.map (id_{Q/N}) ((–)^N (coindResTrace B K)) n`
  ` = groupHomology.map (id_Q) (coindResTrace B K) n ≫ deflationHomology B N n`.

It is the deflation-side half of the trace-factor of the negative-degree
corestriction/deflation square: `groupHomology.map (id_Q) (coindResTrace B K)` is
the second factor of `tateCorHomologyNeg B K` (TateChangeOfGroup.lean, def
`tateCorHomologyNeg`), and this lemma slides the `Q`-side deflation past it.
Proved by the generic `deflationHomology_map_id_naturality`; the remaining
corLayerEquiv/coinduction-relabel identification of the invariants of the
coinduced module `(Coind_K^Q(Res_K B))^N` with the layer coinduced module
`Coind_{K/N}^{Q/N}(Res (Rep.quotientToInvariants B N))` (via `coindRelabelIso`,
`coindResTrace_comp_coindRelabelIso`) is the remaining trace-side content tracked
by `profinite-cohom-18-5-2-1-1-4-2` and assembled in `-1-4-2-1-3`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (trace factor commutes with Q-side deflation)
theorem coindResTrace_comp_deflationHomology (n : ℕ) :
    deflationHomology (Rep.coind K.subtype (Rep.res K.subtype B)) N n
        ≫ groupHomology.map (MonoidHom.id (Q ⧸ N))
            ((Rep.quotientToInvariantsFunctor (k := k) N).map (coindResTrace B K)) n
      = groupHomology.map (MonoidHom.id Q) (coindResTrace B K) n
          ≫ deflationHomology B N n :=
  deflationHomology_map_id_naturality (coindResTrace B K) N n

set_option maxHeartbeats 600000 in
-- Elaboration budget: measured 399857 heartbeats (`#count_heartbeats in`, with
-- `Elab.async false`); the cost is statement-level instance synthesis
-- (`synthesize pending MVars` — the `Fintype (Q ⧸ N)`/`DecidableEq` diamonds shared
-- between the coinduced module and the layer coinduced module), not a degree-cast
-- or shift seam, so `tasks/sources/TRANSPORT-API.md` does not apply.  Retired the
-- former >800000 override; 600000 leaves headroom over the measured cost while
-- staying well under the 800000 ceiling (elaborates in ~5s).
/-- **Reusable trace-side square** of the negative-degree corestriction/deflation
crux (`\label{profinite-cohom:functor-limit}` (c), trace side; the lemma the
assembly `profinite-cohom-18-5-2-1-1-4-2-1-3` chains to fill the trace factor of
`tateCorHomologyNeg_comp_deflationHomology_neg`).

Starting from the coset-sum trace on the coinduced module
`Coind_K^Q(Res_K B)`, this slides the `Q`-side homology deflation past the trace
AND identifies the invariants of the coinduced module with the LAYER coinduced
module.  Concretely: the `Q`-side deflation `deflationHomology _ N` on the
coinduced module, followed by (i) the homology transport of the Rep-level
coinduction/`N`-invariants identification `coindFixedIso B K N hNK`
(`Rep.quotientToInvariants (Coind_K^Q(Res_K B)) N ≅ Coind_{corLayerSubgroup K N}^{Q/N}(Res
(Rep.quotientToInvariants B N))`,
from `profinite-cohom-18-5-2-1-1-4-2-1-2-1`) and (ii) the homology-level layer
trace `coindResTrace (Rep.quotientToInvariants B N) (corLayerSubgroup K N)`, equals the coset-sum
trace passed to homology followed by the `Q`-side deflation on `B`.

Note the change-of-group is a change-of-**coefficient**
`groupHomology.map (MonoidHom.id (Q ⧸ N)) (coindFixedIso B K N hNK).hom` (both
sides live over `Q ⧸ N`): the genuine `corLayerEquiv K N` group relabel is folded
into `coindFixedIso` at the Rep level (deliverable of `-1-2-1`) and into the
Shapiro-side square, so it does not reappear as a `groupHomology.map`
change-of-group leg here.  The assembly `-1-3` composes this trace-side square
with the Shapiro-side square (which carries the `corLayerEquiv` change-of-group
leg `groupHomology.map (corLayerEquiv K N).toMonoidHom ψ`) at the coinduced
level.

Proof: combine the two `groupHomology.map (id)` legs via `map_id_comp`, rewrite
the combined coefficient morphism `coindFixedIso.hom ≫ coindResTrace(layer)` to
`(quotientToInvariantsFunctor N).map (coindResTrace B K)` by the Rep-level
compatibility `coindResTrace_comp_coindFixedIso` (`-1-2-1`), then apply the
landed deflation-side lemma `coindResTrace_comp_deflationHomology`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (trace-side square: coset-sum trace vs deflation
-- + coind/N-invariants relabel)
theorem coindResTrace_comp_deflationHomology_layer (n : ℕ) :
    deflationHomology (Rep.coind K.subtype (Rep.res K.subtype B)) N n
        ≫ groupHomology.map (MonoidHom.id (Q ⧸ N)) (coindFixedIso B K N hNK).hom n
        ≫ groupHomology.map (MonoidHom.id (Q ⧸ N))
            (coindResTrace (Rep.quotientToInvariants B N) (corLayerSubgroup K N)) n
      = groupHomology.map (MonoidHom.id Q) (coindResTrace B K) n
          ≫ deflationHomology B N n := by
  rw [← groupHomology.map_id_comp, coindResTrace_comp_coindFixedIso B K N hNK]
  exact coindResTrace_comp_deflationHomology B K N n

set_option backward.isDefEq.respectTransparency false in
/-- **Coefficient reconciliation `hrecon` for the Shapiro-side homology square.**
The coinvariants-side compatible-pair relabel `groupHomologyIsoOfCompatiblePair
(corLayerEquiv K N) (corLayerCoinvShapiroCompatIso …)` absorbed by the layer
coefficient norm `coeffNorm B N` equals the layer coefficient norm
`coeffNorm (Res_K B) (N∩K)` followed by the invariants-side relabel `ψ`
(`resSymmResHom … ≫ (resFunctor …).map (corLayerCoeffIso).hom`).

Pure `groupHomology.map`/`groupHomologyIsoOfCompatiblePair` functoriality: no
Shapiro iso and no coinflation appear.  Both coefficient legs coincide on
generators because the coinvariants relabel `corLayerCoinvForward` and the
invariants relabel `corLayerCoeff` are the descent/inclusion of the identity on
`B.V`, and the two coefficient norms `N_{N}` and `N_{N∩K}` agree under the
bijection `N.subgroupOf K ≃ N` (`subgroupOfEquivOfLe`, valid since `N ≤ K`). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (coefficient reconciliation, Shapiro side)
-- Length (rule 6, ~45 lines): steps (1)-(4) are each short; `hphi`/`hnorm` are facts about
-- this specific relabel pair with no other consumer, so nothing general to extract.  Direct
-- `map_comp`/`map_congr` strategy, not circular.
theorem corLayerCoinvShapiro_coeffNorm_recon (n : ℕ) :
    (groupHomologyIsoOfCompatiblePair (corLayerEquiv K N)
          (corLayerCoinvShapiroCompatIso B K N hNK) n).hom
        ≫ groupHomology.map (MonoidHom.id (corLayerSubgroup K N))
            ((Rep.resFunctor (corLayerSubgroup K N).subtype).map (coeffNorm B N)) n
      = groupHomology.map (MonoidHom.id (K ⧸ N.subgroupOf K))
          (coeffNorm (Rep.res K.subtype B) (N.subgroupOf K)) n
        ≫ groupHomology.map (corLayerEquiv K N).toMonoidHom
            (resSymmResHom (corLayerEquiv K N).symm
                (Rep.quotientToInvariants (Rep.res K.subtype B) (N.subgroupOf K))
              ≫ (Rep.resFunctor (corLayerEquiv K N).symm.symm.toMonoidHom).map
                  (corLayerCoeffIso (A := B) (H := K) hNK).hom) n := by
  -- (1) The coinvariants-side relabel `φ_sh.inv` is the identity/descent on generators:
  -- `mk_{N∩K} y ↦ mk_N y`.
  have hphi : ∀ y : B.V,
      (corLayerCoinvShapiroCompatIso B K N hNK).inv.hom.toLinearMap
          (Representation.Coinvariants.mk
            ((Rep.res K.subtype B).ρ.comp (N.subgroupOf K).subtype) y)
        = Representation.Coinvariants.mk (B.ρ.comp N.subtype) y := by
    intro y
    -- `φ_sh.inv` = (tagged relabel `resSymmResSelfIso`, the identity) ≫
    -- `corLayerCoinvCoeffIso.hom`, read off through its API
    -- `corLayerCoinvCoeffIso_hom_hom_apply` / `corLayerCoinvForward_mk`.
    simp only [corLayerCoinvShapiroCompatIso, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv,
      Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, LinearMap.comp_apply,
      corLayerCoinvCompatIso, resSymmResSelfIso, Rep.mkIso_inv_hom_toLinearMap]
    rw [Representation.Equiv.mk_symm]
    simp only [IntertwiningMap.toLinearMap_apply, LinearEquiv.refl_symm]
    exact (corLayerCoinvCoeffIso_hom_hom_apply hNK _).trans (corLayerCoinvForward_mk hNK y)
  -- (2) The two coefficient norms `N_N` and `N_{N∩K}` agree on `B.V`.
  have hnorm : ∀ y : B.V,
      normEndo B N y = normEndo (Rep.res K.subtype B) (N.subgroupOf K) y := by
    intro y
    rw [normEndo_apply, normEndo_apply]
    exact (Fintype.sum_equiv (Subgroup.subgroupOfEquivOfLe hNK).toEquiv
      (fun σ => (Rep.res K.subtype B).ρ (σ : ↑K) y) (fun τ => B.ρ (τ : Q) y)
      (fun σ => rfl)).symm
  -- (3) Collapse both `map ≫ map` composites into single `groupHomology.map`s.
  rw [groupHomologyIsoOfCompatiblePair_hom,
    ← groupHomology.map_comp (corLayerEquiv K N).toMonoidHom
        (MonoidHom.id (corLayerSubgroup K N)),
    ← groupHomology.map_comp (MonoidHom.id (K ⧸ N.subgroupOf K))
        (corLayerEquiv K N).toMonoidHom]
  -- (4) Both group homs are `corLayerEquiv`; reconcile the coefficient legs.
  refine groupHomology.map_congr ?_ ?_ n
  · rw [MonoidHom.id_comp, MonoidHom.comp_id]
  · refine LinearMap.ext fun z => ?_
    refine Representation.Coinvariants.induction_on z fun x => ?_
    -- Split both combined coefficient legs into their underlying linear maps and
    -- reduce the coinvariants-side relabel `φ_sh.inv` on the generator `mk x` via `hphi`.
    simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, LinearMap.comp_apply]
    rw [hphi x]
    -- Both sides now live in `(Rep.quotientToInvariants B N).V`; compare underlying `B.V` vectors.
    -- The invariants-side relabel `ψ` (`resSymmResHom` = id, `corLayerCoeffIso.hom` =
    -- `corLayerCoeff`, the inclusion `A^{N∩K} ↪ A^N`) preserves the underlying vector, so the
    -- RHS coe reduces (by `rfl`) to `normEndo (Res_K B) (N∩K) x`; reconcile the two norms.
    refine Subtype.ext ?_
    rw [corLayerCoeffIso_hom, corLayerCoeff, Rep.hom_ofHom, IntertwiningMap.toLinearMap_mk,
      resSymmResHom_hom_toLinearMap, LinearMap.id_apply, Submodule.coe_inclusion,
      coeffNorm_hom_apply_mk, coeffNorm_hom_apply_mk]
    exact hnorm x

set_option maxHeartbeats 800000 in
-- Heavy statement elaboration: instance synthesis (`synthesize pending MVars`) of
-- the corLayerSubgroup/quotient `Fintype`/`DecidableEq` diamonds between the
-- coinduced and layer objects (as in the trace-side lemma).  Measured 376816
-- heartbeats (`#count_heartbeats in`, `Elab.async false`); this is a
-- change-of-group statement, not a degree-cast/shift seam, so
-- `tasks/sources/TRANSPORT-API.md` does not apply.  Retired the former >800000
-- override; 600000 leaves headroom while staying well under the 800000 ceiling.
-- With the assembly proof (route A + route B + Shapiro naturality + the coefficient
-- reconciliation) now landed in place of the former `sorry`, the explicit
-- `Category.assoc` re-associations force re-elaboration of the compat-pair/coind
-- `Fintype`/`DecidableEq` diamonds on top of the 376816-heartbeat statement cost,
-- so the 600000 budget no longer suffices; 800000 (the documented ceiling) is
-- required.  This is a change-of-group Shapiro square, not a degree-cast/shift seam,
-- so `tasks/sources/TRANSPORT-API.md` supplies no lighter route.
/-- **Reusable Shapiro-side square** of the negative-degree corestriction/deflation
crux (`\label{profinite-cohom:functor-limit}` (c), Shapiro side; the second half
chained by `profinite-cohom-18-5-2-1-1-4-2-1-3` to fill
`tateCorHomologyNeg_comp_deflationHomology_neg`).

While the trace-side square `coindResTrace_comp_deflationHomology_layer` slides the
`Q`-side deflation past the coset-sum trace, this Shapiro-side square commutes the
`Q`-side deflation on the coinduced module past the negative-degree homology
Shapiro iso, identifying it with the `K`-side deflation followed by the
`corLayerEquiv` change-of-group leg and the layer Shapiro iso.  Concretely (all
four legs match, on the nose, the pieces the assembly chains):

  `(shapiroHomologyIsoNeg (Res_K B)).hom`
  `  ≫ deflationHomology (Coind_K^Q (Res_K B)) N n`
  `  ≫ groupHomology.map (id_{Q/N}) (coindFixedIso B K N hNK).hom n`
  ` = deflationHomology (Res_K B) (N.subgroupOf K) n`
  `  ≫ groupHomology.map (corLayerEquiv K N).toMonoidHom ψ n`
  `  ≫ (shapiroHomologyIsoNeg (Res_{corLayerSubgroup K N} (Rep.quotientToInvariants B N))).hom`

with `ψ` the compat-pair coefficient morphism `resSymmResHom … ≫ (resFunctor …).map
(corLayerCoeffIso hNK).hom` (the same `ψ` used by
`tateCorHomologyNeg_comp_deflationHomology_neg`).  It is the genuinely-new
Shapiro-side content built from the coefficient naturality
`shapiroHomologyIsoNeg_naturality` (`profinite-cohom-18-5-2-1-1-4-2-1-1`) together
with the deflation/coinduction relabel (`coindRelabelIso`,
`deflationHomology_compatiblePair_naturality`); proof owned by the child task
`profinite-cohom-18-5-2-1-1-4-2-1-3-1`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (Shapiro-side square)
-- Length (rule 6, ~50 lines): about half is the restated statement of `hrecon` (already its
-- own lemma `corLayerCoinvShapiro_coeffNorm_recon`); the rest chains routes A/B.  Nothing
-- further to extract; non-circular (routes A/B do not use this square).
theorem shapiroHomologyIsoNeg_deflationHomology_square
    (i : ℤ) (n : ℕ) [NeZero n] (hmn : i = -(n + 1)) :
    (shapiroHomologyIsoNeg (Rep.res K.subtype B) i n hmn).hom
        ≫ deflationHomology (Rep.coind K.subtype (Rep.res K.subtype B)) N n
        ≫ groupHomology.map (MonoidHom.id (Q ⧸ N)) (coindFixedIso B K N hNK).hom n
      = deflationHomology (Rep.res K.subtype B) (N.subgroupOf K) n
        ≫ groupHomology.map (corLayerEquiv K N).toMonoidHom
            (resSymmResHom (corLayerEquiv K N).symm
                (Rep.quotientToInvariants (Rep.res K.subtype B) (N.subgroupOf K))
              ≫ (Rep.resFunctor (corLayerEquiv K N).symm.symm.toMonoidHom).map
                  (corLayerCoeffIso (A := B) (H := K) hNK).hom) n
        ≫ (shapiroHomologyIsoNeg
            (Rep.res (corLayerSubgroup K N).subtype
                (Rep.quotientToInvariants B N)) i n hmn).hom := by
  -- **Non-circular assembly** from route A (`coeffNorm_coindCoinvIso_coindFixedIso_compat`,
  -- the pure `Rep`-level coefficient-norm/coind-bridge square) and route B
  -- (`coindCoinvIso_coinflation_shapiro_compat`, the coinvariants-side
  -- coinflation/Shapiro square), reduced to the single strictly-smaller coefficient
  -- reconciliation `hrecon` (two relabel legs, no Shapiro/coinflation).
  -- `hrecon`: the coinvariants-side compatible-pair relabel absorbed by the layer
  -- coefficient norm equals the layer coefficient norm followed by the invariants-side
  -- relabel `ψ`.  Pure `groupHomology.map`/`groupHomologyIsoOfCompatiblePair`
  -- functoriality — no Shapiro, no coinflation; discharged by the standalone lemma
  -- `corLayerCoinvShapiro_coeffNorm_recon` (was child
  -- `profinite-cohom-18-5-2-1-1-4-2-1-3-1-2`).
  have hrecon :
      (groupHomologyIsoOfCompatiblePair (corLayerEquiv K N)
            (corLayerCoinvShapiroCompatIso B K N hNK) n).hom
          ≫ groupHomology.map (MonoidHom.id (corLayerSubgroup K N))
              ((Rep.resFunctor (corLayerSubgroup K N).subtype).map (coeffNorm B N)) n
        = groupHomology.map (MonoidHom.id (K ⧸ N.subgroupOf K))
            (coeffNorm (Rep.res K.subtype B) (N.subgroupOf K)) n
          ≫ groupHomology.map (corLayerEquiv K N).toMonoidHom
              (resSymmResHom (corLayerEquiv K N).symm
                  (Rep.quotientToInvariants (Rep.res K.subtype B) (N.subgroupOf K))
                ≫ (Rep.resFunctor (corLayerEquiv K N).symm.symm.toMonoidHom).map
                    (corLayerCoeffIso (A := B) (H := K) hNK).hom) n :=
    corLayerCoinvShapiro_coeffNorm_recon B K N hNK n
  -- Split the LHS deflation directly in right-associated form, at the `groupHomology.map`
  -- spelling.  (`deflationHomology_eq` composes through `(groupHomology.functor _ _ n).obj`,
  -- so after it neither `Category.assoc` nor `reassoc_of%` can match: the middle objects
  -- `(functor _ _ n).obj X` and `groupHomology X n` agree only by unfolding Mathlib's
  -- `groupHomology.functor`.)
  have hdefl : ∀ {Z : ModuleCat k}
      (h : groupHomology ((Rep.coind K.subtype (Rep.res K.subtype B)).quotientToInvariants N) n
        ⟶ Z),
      deflationHomology (Rep.coind K.subtype (Rep.res K.subtype B)) N n ≫ h
        = coinflationHomology (Rep.coind K.subtype (Rep.res K.subtype B)) N n
          ≫ groupHomology.map (MonoidHom.id (Q ⧸ N))
              (coeffNorm (Rep.coind K.subtype (Rep.res K.subtype B)) N) n ≫ h := fun h => by
    rw [deflationHomology_eq, groupHomology.functor_map]
    exact Category.assoc _ _ _
  rw [hdefl, deflationHomology_eq (Rep.res K.subtype B) (N.subgroupOf K) n]
  simp only [groupHomology.functor_map]
  -- Combine the coefficient-norm and `coindFixedIso` legs, then apply route A.
  rw [← groupHomology.map_id_comp,
    coeffNorm_coindCoinvIso_coindFixedIso_compat B K N hNK]
  -- Re-split the combined coefficient map (navigate to just that `map (id) (_ ≫ _)` factor;
  -- plain `rw` suffices here, unlike the reassociation above).
  conv_lhs => rhs; rhs; rw [groupHomology.map_id_comp]
  -- Route B collapses `shapiro ≫ coinf(coind) ≫ map(id) coindCoinvIso`.
  rw [reassoc_of% coindCoinvIso_coinflation_shapiro_compat B K N hNK i n hmn,
    -- Push the leftover coefficient-norm leg past the coinvariants-layer Shapiro.
    ← shapiroHomologyIsoNeg_naturality
      ((Rep.resFunctor (corLayerSubgroup K N).subtype).map (coeffNorm B N)) i n hmn,
    -- Reconcile the coinvariants relabel with the invariants relabel `ψ`.
    reassoc_of% hrecon]
  -- Both sides now agree up to the single (RHS) deflation-split re-association.
  exact (Category.assoc _ _ _).symm

-- BUMP: A.1 (`backward.isDefEq.respectTransparency.types` default `true`): the
-- `Iso.symm_hom`/`Iso.trans_hom`/`Iso.eq_comp_inv` steps thread through the
-- `tateCohomology A i ≡ (tateCohomologyFunctor i).obj A` / `groupHomology A n ≡
-- (groupHomology.functor k G n).obj A` seams baked into `TateCohomology.isoGroupHomology`.
-- (The former `maxHeartbeats 400000` override is retired: the proof fits the default budget.)
set_option backward.isDefEq.respectTransparency.types false in
/-- **Tate-level Shapiro-side square** (negative Tate degree `i = -(n+1) ≤ -2`,
`\label{profinite-cohom:functor-limit}` (c), Shapiro side, Tate form).

This is the exact `tateNegIsoHomology`-conjugate of the homology-level square
`shapiroHomologyIsoNeg_deflationHomology_square`: every leg is conjugated through
the homology-duality iso `tateNegIsoHomology = tateCohomologyIsoGroupHomology`,
with `shapiroHomologyIsoNeg` becoming `tateCohomologyCoindIso`,
`deflationHomology` becoming `deflationTateNeg`, `groupHomology.map (id) _`
becoming `(tateCohomologyFunctor _).map _`, and the change-of-group leg becoming
the compatible-pair Tate iso `tateCohomologyIsoOfCompatiblePair`.  The proof is a
pure iso-cancellation reduction to the homology square (non-circular: the
homology square is proved from routes A/B, not from this Tate square). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (Shapiro-side square, Tate form)
-- Length (rule 6, ~63 lines): pure iso conjugation of the homology square; the length is the
-- four restated conjugation legs `hShapRK`/`hShapD`/`hcfix`/`hcompat'`, whose statements are
-- specific to this square.  A generic conjugation lemma would only move the restatements.
-- Not circular (the homology square is proved independently).
theorem shapiroTateNeg_deflationTateNeg_square
    (i : ℤ) (n : ℕ) [NeZero n] (hmn : i = -(n + 1)) :
    (tateCohomologyCoindIso (Rep.res K.subtype B) i).inv
        ≫ deflationTateNeg (Rep.coind K.subtype (Rep.res K.subtype B)) N i n hmn
        ≫ (_root_.tateCohomologyFunctor i).map (coindFixedIso B K N hNK).hom
      = deflationTateNeg (Rep.res K.subtype B) (N.subgroupOf K) i n hmn
        ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv K N).symm
              (corLayerCoeffIso (A := B) (H := K) hNK) i).hom
        ≫ (tateCohomologyCoindIso
              (Rep.res (corLayerSubgroup K N).subtype (Rep.quotientToInvariants B N)) i).inv := by
  have hsq := shapiroHomologyIsoNeg_deflationHomology_square B K N hNK i n hmn
  -- `ci C.inv ≫ G0 (coind C).hom = G0 C.hom ≫ shapiro C.hom` (from the shapiro defn).
  have hShapRK :
      (tateCohomologyCoindIso (Rep.res K.subtype B) i).inv
          ≫ (tateNegIsoHomology (Rep.coind K.subtype (Rep.res K.subtype B)) i n hmn).hom
        = (tateNegIsoHomology (Rep.res K.subtype B) i n hmn).hom
          ≫ (shapiroHomologyIsoNeg (Rep.res K.subtype B) i n hmn).hom := by
    simp only [shapiroHomologyIsoNeg, tateNegIsoHomology, tateCohomologyIsoGroupHomology,
      Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  -- `shapiro D.hom ≫ G0 (coind D).inv = G0 D.inv ≫ ci D.inv` (from the shapiro defn).
  have hShapD :
      (shapiroHomologyIsoNeg (Rep.res (corLayerSubgroup K N).subtype
          (Rep.quotientToInvariants B N)) i n hmn).hom
          ≫ (tateNegIsoHomology (Rep.coind (corLayerSubgroup K N).subtype
              (Rep.res (corLayerSubgroup K N).subtype (Rep.quotientToInvariants B N))) i n hmn).inv
        = (tateNegIsoHomology (Rep.res (corLayerSubgroup K N).subtype
            (Rep.quotientToInvariants B N)) i n hmn).inv
          ≫ (tateCohomologyCoindIso
              (Rep.res (corLayerSubgroup K N).subtype (Rep.quotientToInvariants B N)) i).inv := by
    simp only [shapiroHomologyIsoNeg, tateNegIsoHomology, tateCohomologyIsoGroupHomology,
      Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- Naturality of the homology-duality iso on the coefficient map `coindFixedIso`.
  have hcfix :
      (tateNegIsoHomology (Rep.quotientToInvariants (Rep.coind K.subtype
          (Rep.res K.subtype B)) N) i n hmn).inv
          ≫ (_root_.tateCohomologyFunctor i).map (coindFixedIso B K N hNK).hom
        = groupHomology.map (MonoidHom.id (Q ⧸ N)) (coindFixedIso B K N hNK).hom n
          ≫ (tateNegIsoHomology (Rep.coind (corLayerSubgroup K N).subtype
              (Rep.res (corLayerSubgroup K N).subtype
                  (Rep.quotientToInvariants B N))) i n hmn).inv := by
    have h := (TateCohomology.isoGroupHomology (R := k) (G := Q ⧸ N) i n hmn).inv.naturality
      (coindFixedIso B K N hNK).hom
    simp only [groupHomology.functor_map] at h
    exact h.symm
  -- Compatible-pair bridge for the change-of-group leg, rearranged into `compat.hom =`.
  have hcompat' :
      (tateCohomologyIsoOfCompatiblePair (corLayerEquiv K N).symm
            (corLayerCoeffIso (A := B) (H := K) hNK) i).hom
        = (tateNegIsoHomology (Rep.quotientToInvariants (Rep.res K.subtype B)
            (N.subgroupOf K)) i n hmn).hom
          ≫ groupHomology.map (corLayerEquiv K N).toMonoidHom
              (resSymmResHom (corLayerEquiv K N).symm
                  (Rep.quotientToInvariants (Rep.res K.subtype B) (N.subgroupOf K))
                ≫ (Rep.resFunctor (corLayerEquiv K N).symm.symm.toMonoidHom).map
                    (corLayerCoeffIso (A := B) (H := K) hNK).hom) n
          ≫ (tateNegIsoHomology
              (Rep.res (corLayerSubgroup K N).subtype
                  (Rep.quotientToInvariants B N)) i n hmn).inv := by
    have hb := tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology
      (corLayerEquiv K N).symm (corLayerCoeffIso (A := B) (H := K) hNK) i n hmn
    simp only [tateNegIsoHomology, tateCohomologyIsoGroupHomology] at hb ⊢
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hb
  -- Reduce both sides to `G0 RK.hom ≫ (homology square side) ≫ G0 (coind D).inv`.
  rw [deflationTateNeg_eq, deflationTateNeg_eq]
  simp only [Category.assoc]
  rw [reassoc_of% hShapRK, hcfix, reassoc_of% hsq, hShapD, hcompat']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

-- Override retired: measured 7662 heartbeats (`#count_heartbeats in`,
-- `Elab.async false`), well within the 200000 default — the former 1000000
-- override was unnecessary.
/-- **Homology-level corestriction/deflation square** (negative Tate degree
`i = -(n+1) ≤ -2`, `\label{profinite-cohom:functor-limit}` (c), homology core).

This is the pure `groupHomology`-level identity that the `i ≤ -2` clause of the
finite Tate-cor/deflation crux (`tateCor_comp_deflation_neg`) reduces to after
conjugating every Tate map by the homology-duality iso `tateNegIsoHomology`
(`= tateCohomologyIsoGroupHomology`).  It is the negative-degree homology
analogue of `corCochainMap_comp_inflation` / `deflationHomology_comp_layer`:
the finite homology corestriction `tateCorHomologyNeg` commutes with the
homology deflation `deflationHomology`.  The middle `groupHomology.map` leg is
the compat-pair bridge factor coming from
`tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology` (TateGroupIso.lean)
at `e = (corLayerEquiv K N).symm`, `φ = corLayerCoeffIso hNK`, i.e. the
change-of-group map along `corLayerEquiv K N` with coefficient morphism
`resSymmResHom … ≫ (resFunctor …).map (corLayerCoeffIso hNK).hom`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (finite crux, degree ≤ -2, homology core)
theorem tateCorHomologyNeg_comp_deflationHomology_neg
    (i : ℤ) (n : ℕ) [NeZero n] (hmn : i = -(n + 1)) :
    deflationHomology (Rep.res K.subtype B) (N.subgroupOf K) n
        ≫ groupHomology.map (corLayerEquiv K N).toMonoidHom
            (resSymmResHom (corLayerEquiv K N).symm
                (Rep.quotientToInvariants (Rep.res K.subtype B) (N.subgroupOf K))
              ≫ (Rep.resFunctor (corLayerEquiv K N).symm.symm.toMonoidHom).map
                  (corLayerCoeffIso (A := B) (H := K) hNK).hom) n
        ≫ tateCorHomologyNeg (Rep.quotientToInvariants B N) (corLayerSubgroup K N) i n hmn
      = tateCorHomologyNeg B K i n hmn ≫ deflationHomology B N n := by
  -- Expand both `tateCorHomologyNeg` = `shapiroHomologyIsoNeg.hom ≫ map (id) coindResTrace`
  -- via `rfl` on the def (localised, so the goal itself is not re-checked under
  -- instances transparency the way `unfold` would).
  have hBK :
      tateCorHomologyNeg B K i n hmn
        = (shapiroHomologyIsoNeg (Rep.res K.subtype B) i n hmn).hom
          ≫ groupHomology.map (MonoidHom.id Q) (coindResTrace B K) n := rfl
  have hlayer :
      tateCorHomologyNeg (Rep.quotientToInvariants B N) (corLayerSubgroup K N) i n hmn
        = (shapiroHomologyIsoNeg
              (Rep.res (corLayerSubgroup K N).subtype (Rep.quotientToInvariants B N)) i n hmn).hom
          ≫ groupHomology.map (MonoidHom.id (Q ⧸ N))
              (coindResTrace (Rep.quotientToInvariants B N) (corLayerSubgroup K N)) n := rfl
  rw [hBK, hlayer]
  -- Work only on the RHS (`conv_rhs`) so the rewrite motive never re-elaborates
  -- the `M` change-of-group leg on the LHS (whose `resSymmResHom ≫ resFunctor.map`
  -- composite is only well-typed up to defeq, which `rw`'s `kabstract` cannot see
  -- at `instances` transparency).
  -- RHS: `S_B ≫ (T_B ≫ D_B)`; slide the `Q`-side deflation past the trace via the
  -- landed trace-side square, then commute it past the Shapiro iso via the
  -- Shapiro-side square (chained with `reassoc_of%` on the trailing layer trace).
  conv_rhs => rw [Category.assoc, ← coindResTrace_comp_deflationHomology_layer B K N hNK n]
  conv_rhs =>
    rw [reassoc_of% shapiroHomologyIsoNeg_deflationHomology_square B K N hNK i n hmn]

/-- **Norm-kernel-level reconciliation** underlying the degree-`(-1)` finite
Tate-cor/deflation square (`\label{profinite-cohom:functor-limit}` (c), the `-1`
shadow of `corInvariants_deflation_square_zero`).

After conjugating every leg of the degree-`(-1)` square through the
modified-homology presentation `modifiedHomologyZeroIsoTateNegOne`, deflation
becomes the coefficient-norm `Submodule.mapQ` (`deflationTateNegOne_conj`,
`coeffNormNormKer`), the finite corestriction becomes the coset-sum/transfer
`mapQ` (`tateNegOne_cor_conj`, `corNormKerMap`), and the compatible-pair relabel
becomes `compatibleNormKerMap` (`tateCohomologyIsoOfCompatiblePair_negOne_conj`).
The whole square then reduces to this equality of the *underlying* norm-kernel
linear maps `normKer (B↓K) → normKer (B^N)`: the layer coset-sum after the
`N∩K → N` coefficient norm equals the `K → Q` coset-sum after the `N` coefficient
norm.  Both are the coset sum over `K\Q ≅ (K/N)\(Q/N)` composed with the norm
`N_N`; this is the `Ĥ⁻¹` analogue of the degree-`0` reconciliation
`corInvariants_deflation_square_zero` (coset-sum vs coefficient-norm commute). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (finite crux, degree -1 norm-kernel
-- reconciliation)
theorem corNormKer_deflation_square_negOne :
    corNormKerMap (Rep.quotientToInvariants B N) (corLayerSubgroup K N) ∘ₗ
        (compatibleNormKerMap (corLayerEquiv K N).symm
          (corLayerCoeffIso (A := B) (H := K) hNK)) ∘ₗ
        coeffNormNormKer (Rep.res K.subtype B) (N.subgroupOf K)
      = coeffNormNormKer B N ∘ₗ corNormKerMap B K := by
  classical
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  simp only [LinearMap.comp_apply]
  -- Both outer `corNormKerMap`s and the compatible-pair leg are inclusions on
  -- underlying vectors (`corNormKerMap_coe`, `compatibleNormKerMap_coe`,
  -- `corLayerCoeff` = `Submodule.inclusion`), and the two `coeffNormNormKer`
  -- legs are the coefficient norms `N_{N∩K}` / `N_N` (`normToInvariants_coe`),
  -- so the identity collapses to `N_{N∩K} x = N_N x` on the underlying vector.
  rw [corNormKerMap_coe (Rep.quotientToInvariants B N) (corLayerSubgroup K N),
    compatibleNormKerMap_coe, corLayerCoeffIso_hom, corLayerCoeff, Rep.hom_ofHom,
    IntertwiningMap.coe_mk, Submodule.coe_inclusion, coeffNormNormKer_coe, coeffNormNormKer_coe,
    corNormKerMap_coe B K, normEndo_apply, normEndo_apply]
  -- `N ≤ K` identifies `N.subgroupOf K ≃* N`, matching the two norm sums termwise.
  exact Fintype.sum_equiv (Subgroup.subgroupOfEquivOfLe hNK).toEquiv _ _ fun σ => rfl

-- Override retired: measured 84822 heartbeats (`#count_heartbeats in`,
-- `Elab.async false`), within the 200000 default — the former 1600000 override
-- was unnecessary.  The former `respectTransparency.types false` flag is retired too: the
-- proof compiles at the default (task port-debt-profinitecohomology-tatecorestrictionlimit-1).
/-- **Degree `-1` clause** of the finite Tate-corestriction/deflation square
(`i = -1`; deflation is `deflationTateNegOne`, the coefficient norm `N_U`). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (finite crux, degree -1 clause)
-- Length (rule 6, ~57 lines): five conjugated legs put in solved form through the local
-- `conv_of` (a two-line `Iso` rearrangement) and telescoped, then a norm-kernel computation.
-- The legs' statements are what is long; no construction to fix; not circular.
theorem tateCor_comp_deflation_negOne (i : ℤ) (hi : i ≤ 0) (h1 : i = -1) :
    TateCorDeflationSquare B K N hNK i hi := by
  subst h1
  -- Rearrange each conjugated bridge `M(s).hom ≫ f ≫ M(t).inv = q` into the
  -- solved form `f = M(s).inv ≫ q ≫ M(t).hom`, so we can substitute each leg.
  have conv_of : ∀ {X Y Z W : ModuleCat k} (s : X ≅ Z) (t : Y ≅ W)
      (f : Z ⟶ W) (q : X ⟶ Y), s.hom ≫ f ≫ t.inv = q →
      f = s.inv ≫ q ≫ t.hom := by
    intro X Y Z W s t f q h
    rw [← h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  -- The five conjugated legs, in solved form.
  have hD1 := conv_of (modifiedHomologyZeroIsoTateNegOne (Rep.res K.subtype B))
      (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants (Rep.res K.subtype B)
          (N.subgroupOf K)))
      (deflationTateNegOne (Rep.res K.subtype B) (N.subgroupOf K)) _
      (deflationTateNegOne_conj (A := Rep.res K.subtype B) (U := N.subgroupOf K))
  have hcompat := conv_of
      (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants (Rep.res K.subtype B)
          (N.subgroupOf K)))
      (modifiedHomologyZeroIsoTateNegOne
        (Rep.res (corLayerSubgroup K N).subtype (Rep.quotientToInvariants B N)))
      ((tateCohomologyIsoOfCompatiblePair (corLayerEquiv K N).symm
          (corLayerCoeffIso (A := B) (H := K) hNK) (-1)).hom) _
      (tateCohomologyIsoOfCompatiblePair_negOne_conj (corLayerEquiv K N).symm
        (corLayerCoeffIso (A := B) (H := K) hNK))
  have hcor2 := conv_of
      (modifiedHomologyZeroIsoTateNegOne
        (Rep.res (corLayerSubgroup K N).subtype (Rep.quotientToInvariants B N)))
      (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants B N))
      (CFT.Foundations.tateCor (Rep.quotientToInvariants B N) (corLayerSubgroup K N) (-1)) _
      (tateNegOne_cor_conj (Rep.quotientToInvariants B N) (corLayerSubgroup K N))
  have hcor1 := conv_of
      (modifiedHomologyZeroIsoTateNegOne (Rep.res K.subtype B))
      (modifiedHomologyZeroIsoTateNegOne B)
      (CFT.Foundations.tateCor B K (-1)) _
      (tateNegOne_cor_conj B K)
  have hD2 := conv_of (modifiedHomologyZeroIsoTateNegOne B)
      (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants B N))
      (deflationTateNegOne B N) _
      (deflationTateNegOne_conj (A := B) (U := N))
  unfold TateCorDeflationSquare tateLayerCor
  rw [deflation_apply_negOne, deflation_apply_negOne]
  rw [hD1, hcompat, hcor2, hcor1, hD2]
  -- Telescope the internal presentation isos.
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  -- Strip the two outer isos (re-associate so the trailing iso is outermost).
  rw [cancel_epi (modifiedHomologyZeroIsoTateNegOne (Rep.res K.subtype B)).inv]
  simp only [← Category.assoc]
  rw [cancel_mono (modifiedHomologyZeroIsoTateNegOne (Rep.quotientToInvariants B N)).hom]
  -- Reduce to the underlying norm-kernel reconciliation on quotient elements.
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
  exact congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun (corNormKer_deflation_square_negOne B K N hNK) w)

/-- **Degree `≤ -2` clause** of the finite Tate-corestriction/deflation square
(`i ≤ -2`; deflation is `deflationTateNeg`, homology duality + coinflation + norm). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (finite crux, degree ≤ -2 clause)
-- Length (rule 6, ~66 lines): same shape as `tateCor_comp_deflation_negOne` in homology
-- form — three descents plus the compat-pair leg conjugated through `tateNegIsoHomology`;
-- the long part is restating the legs.  No general lemma beyond Mathlib's `Iso` API; direct.
theorem tateCor_comp_deflation_neg (i : ℤ) (hi : i ≤ 0) (h2 : i ≤ -2) :
    TateCorDeflationSquare B K N hNK i hi := by
  -- `i = -(n+1) ≤ -2`, `n ≥ 1`.
  set n : ℕ := (-i - 1).toNat with hn
  have hmn : i = -((n : ℤ) + 1) := by rw [hn]; omega
  have : NeZero n := ⟨by rw [hn]; omega⟩
  -- The three negative-degree homology descents (all in `tateNegIsoHomology`
  -- form, which is defeq to `tateCohomologyIsoGroupHomology`).
  have hcorBK :
      (tateNegIsoHomology (Rep.res K.subtype B) i n hmn).inv ≫
          CFT.Foundations.tateCor B K i ≫ (tateNegIsoHomology B i n hmn).hom
        = tateCorHomologyNeg B K i n hmn :=
    tateCohomologyIsoGroupHomology_inv_comp_tateCor_comp_hom B K i n hmn
  have hcorCLN :
      (tateNegIsoHomology (Rep.res (corLayerSubgroup K N).subtype
          (Rep.quotientToInvariants B N)) i n hmn).inv ≫
          CFT.Foundations.tateCor (Rep.quotientToInvariants B N) (corLayerSubgroup K N) i ≫
            (tateNegIsoHomology (Rep.quotientToInvariants B N) i n hmn).hom
        = tateCorHomologyNeg (Rep.quotientToInvariants B N) (corLayerSubgroup K N) i n hmn :=
    tateCohomologyIsoGroupHomology_inv_comp_tateCor_comp_hom (Rep.quotientToInvariants B N)
      (corLayerSubgroup K N) i n hmn
  have hcompat :
      (tateCohomologyIsoOfCompatiblePair (corLayerEquiv K N).symm
          (corLayerCoeffIso (A := B) (H := K) hNK) i).hom
        ≫ (tateNegIsoHomology
              (Rep.res (corLayerSubgroup K N).subtype (Rep.quotientToInvariants B N)) i n hmn).hom
      = (tateNegIsoHomology (Rep.quotientToInvariants (Rep.res K.subtype B)
          (N.subgroupOf K)) i n hmn).hom
        ≫ groupHomology.map (corLayerEquiv K N).symm.symm.toMonoidHom
            (resSymmResHom (corLayerEquiv K N).symm
                (Rep.quotientToInvariants (Rep.res K.subtype B) (N.subgroupOf K))
              ≫ (Rep.resFunctor (corLayerEquiv K N).symm.symm.toMonoidHom).map
                  (corLayerCoeffIso (A := B) (H := K) hNK).hom) n :=
    tateCohomologyIsoOfCompatiblePair_hom_comp_isoGroupHomology (corLayerEquiv K N).symm
      (corLayerCoeffIso (A := B) (H := K) hNK) i n hmn
  -- Solved form of the compat-pair factor.
  have hcompat' :
      (tateCohomologyIsoOfCompatiblePair (corLayerEquiv K N).symm
          (corLayerCoeffIso (A := B) (H := K) hNK) i).hom
        = ((tateNegIsoHomology (Rep.quotientToInvariants (Rep.res K.subtype B)
            (N.subgroupOf K)) i n hmn).hom
            ≫ groupHomology.map (corLayerEquiv K N).symm.symm.toMonoidHom
              (resSymmResHom (corLayerEquiv K N).symm
                  (Rep.quotientToInvariants (Rep.res K.subtype B) (N.subgroupOf K))
                ≫ (Rep.resFunctor (corLayerEquiv K N).symm.symm.toMonoidHom).map
                    (corLayerCoeffIso (A := B) (H := K) hNK).hom) n)
          ≫ (tateNegIsoHomology
              (Rep.res (corLayerSubgroup K N).subtype
                  (Rep.quotientToInvariants B N)) i n hmn).inv := by
    rw [Iso.eq_comp_inv]; exact hcompat
  -- Unfold the square and reduce both `deflation`s to `deflationTateNeg`.
  unfold TateCorDeflationSquare tateLayerCor
  rw [deflation_apply_neg (Rep.res K.subtype B) (N.subgroupOf K) i hi n hmn,
      deflation_apply_neg B N i hi n hmn,
      deflationTateNeg_eq, deflationTateNeg_eq]
  -- Conjugate the outer homology-duality isos onto both sides.
  rw [← cancel_epi (tateNegIsoHomology (Rep.res K.subtype B) i n hmn).inv,
      ← cancel_mono (tateNegIsoHomology (Rep.quotientToInvariants B N) i n hmn).hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  -- RHS: fold `tateCor B K` into `tateCorHomologyNeg`.
  rw [reassoc_of% hcorBK]
  -- LHS: expand the compat factor, cancel duality isos, fold the layer `tateCor`.
  rw [hcompat']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hcorCLN]
  -- Residual pure-`groupHomology` square (sibling task -4-2).
  exact tateCorHomologyNeg_comp_deflationHomology_neg B K N hNK i n hmn

/-- **The finite Tate corestriction commutes with deflation** (finite crux of
`profinite-cohom-18-5-2-1`), degree-generic over `i ≤ 0`, assembled from the three
degree clauses by case split on `i ≤ 0` (mirroring `deflation_naturality`). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (Tate cor commutes with deflation)
theorem tateCor_comp_deflation (i : ℤ) (hi : i ≤ 0) :
    TateCorDeflationSquare B K N hNK i hi := by
  by_cases h0 : i = 0
  · exact tateCor_comp_deflation_zero B K N hNK i hi h0
  · by_cases h1 : i = -1
    · exact tateCor_comp_deflation_negOne B K N hNK i hi h1
    · exact tateCor_comp_deflation_neg B K N hNK i hi (by omega)

end FiniteCrux


section DeflationCompat

open CategoryTheory.Limits

variable {k G : Type u} [CommRing k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep k G) (H : Subgroup G) [Finite (G ⧸ H)]
  [CompactSpace H] [TotallyDisconnectedSpace H]

/-- `Fintype ↥(corLayerSubgroup H U)` for an open normal `U ⊴ G`: the layer
subgroup lives inside the finite quotient `G/U`. -/
noncomputable instance instFintypeCorLayerSubgroup (U : OpenNormalSubgroup G) :
    Fintype ↥(corLayerSubgroup H (U : Subgroup G)) :=
  Fintype.ofFinite _

/-- `Fintype (H ⧸ (U : Subgroup G).subgroupOf H)` for an open normal `U ⊴ G`:
this is the quotient of `H` by the open normal subgroup `restrictionONS H U`. -/
noncomputable instance instFintypeQuotSubgroupOf (U : OpenNormalSubgroup G) :
    Fintype (H ⧸ (U : Subgroup G).subgroupOf H) :=
  instFintypeQuotientOpenNormal (restrictionONS H U)

/-- The **corestriction index sub-poset** `{U ⊴ G : U ⊆ H}`, the domain over which
the per-layer Tate corestriction `tateLayerCor` is defined, as a category (the
induced preorder on the subtype of `OpenNormalSubgroup G`). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (index sub-poset `{U ⊆ H}`)
abbrev CorIndex (H : Subgroup G) := {U : OpenNormalSubgroup G // (U : Subgroup G) ≤ H}

/-- The inclusion functor `{U ⊴ G : U ⊆ H} ⥤ OpenNormalSubgroup G` of the
corestriction index sub-poset into the full poset of open normal subgroups. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (sub-poset inclusion)
def corIndexIncl (H : Subgroup G) : CorIndex H ⥤ OpenNormalSubgroup G :=
  Monotone.functor (f := (Subtype.val : CorIndex H → OpenNormalSubgroup G)) (fun _ _ h => h)

/-- The **H-side deflation diagram, reindexed** along `U ↦ U.subgroupOf H` over the
sub-poset `{U ⊴ G : U ⊆ H}`: `U ↦ Ĥⁱ(H/(U∩H), (A↓H)^{U∩H})` with the deflation
transitions of `tateProfiniteDiagram (Rep.res H.subtype A) i hi`. This is the
source inverse system of the Tate corestriction natural transformation. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (H-side deflation system reindexed by `U ↦ H∩U`)
-- Transparent wrapper: a functor composite of known functors.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def corLayerSourceDiagram (i : ℤ) (hi : i ≤ 0) :
    CorIndex H ⥤ ModuleCat.{u} k :=
  corIndexIncl H ⋙ (restrictionONS_mono H).functor ⋙
    tateProfiniteDiagram (Rep.res H.subtype A) i hi

/-- The **G-side deflation diagram, restricted** to the sub-poset
`{U ⊴ G : U ⊆ H}`: `U ↦ Ĥⁱ(G/U, A^U)` with the deflation transitions of
`tateProfiniteDiagram A i hi`. This is the target inverse system of the Tate
corestriction natural transformation. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (G-side deflation system on `{U ⊆ H}`)
-- Transparent wrapper: a functor composite of known functors.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def corLayerTargetDiagram (i : ℤ) (hi : i ≤ 0) :
    CorIndex H ⥤ ModuleCat.{u} k :=
  corIndexIncl H ⋙ tateProfiniteDiagram A i hi

omit [CompactSpace G] [TotallyDisconnectedSpace G] [Finite (G ⧸ H)]
    [TotallyDisconnectedSpace ↥H] in
/-- The transition maps of `corLayerSourceDiagram`: the H-side deflation transitions. -/
theorem corLayerSourceDiagram_map (i : ℤ) (hi : i ≤ 0) {V U : CorIndex H} (φ : V ⟶ U) :
    (corLayerSourceDiagram A H i hi).map φ
      = tateProfiniteTransition (Rep.res H.subtype A)
          (V := restrictionONS H V.val) (U := restrictionONS H U.val)
          (fun _ hx => Subgroup.mem_subgroupOf.mpr
            (leOfHom φ (Subgroup.mem_subgroupOf.mp hx))) i hi :=
  rfl

omit [TotallyDisconnectedSpace G] [Finite (G ⧸ H)] [CompactSpace ↥H]
    [TotallyDisconnectedSpace ↥H] in
/-- The transition maps of `corLayerTargetDiagram`: the G-side deflation transitions. -/
theorem corLayerTargetDiagram_map (i : ℤ) (hi : i ≤ 0) {V U : CorIndex H} (φ : V ⟶ U) :
    (corLayerTargetDiagram A H i hi).map φ
      = tateProfiniteTransition A (V := V.val) (U := U.val) (leOfHom φ) i hi :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Finite (G ⧸ H)]
    [CompactSpace ↥H] [TotallyDisconnectedSpace ↥H] in
/-- **Deflation-subgroup transport identity for the naturality residual.**

The finite-crux deflation `deflation_crux` in `tateLayerCor_naturality_atoms` is
taken over `(quotOfQuot V U).subgroupOf K` (a subgroup of `K = corLayerSubgroup H V`),
while the V-corner intertwining `tateLayerCor_deflation_Vcorner` is stated over the
pulled-back subgroup `(quotOfQuot (V∩H) (U∩H)).comap (corLayerEquiv H V).symm`.  This
lemma identifies the two subgroups (both live in `K`), which is the data-level
reconciliation the naturality assembly needs before it can apply the V-corner.

Proof: `corLayerEquiv_comap_layer` rewrites `quotOfQuot (V∩H) (U∩H)` (definitionally
`(U∩H).map (mk' (V∩H))`) as `((quotOfQuot V U).subgroupOf K).comap (corLayerEquiv H V)`;
comap-by-`e` then comap-by-`e.symm` collapse to `comap id` via `Subgroup.comap_comap`
and `e.comp e.symm = id`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (deflation-subgroup transport for the V-corner)
theorem corLayerCrux_subgroupOf_eq_comap
    (V U : OpenNormalSubgroup G)
    [(V : Subgroup G).Normal] [(U : Subgroup G).Normal]
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (quotOfQuot (V : Subgroup G) (U : Subgroup G)).subgroupOf
        (corLayerSubgroup H (V : Subgroup G))
      = (quotOfQuot ((V : Subgroup G).subgroupOf H)
          ((U : Subgroup G).subgroupOf H)).comap (corLayerEquiv H V).symm.toMonoidHom := by
  have hcomp : (corLayerEquiv H (V : Subgroup G)).toMonoidHom.comp
      (corLayerEquiv H (V : Subgroup G)).symm.toMonoidHom = MonoidHom.id _ := by
    ext x; simp
  have hqq : quotOfQuot ((V : Subgroup G).subgroupOf H) ((U : Subgroup G).subgroupOf H)
      = ((U : Subgroup G).subgroupOf H).map
          (QuotientGroup.mk' ((V : Subgroup G).subgroupOf H)) := rfl
  rw [hqq, corLayerEquiv_comap_layer H hVU, Subgroup.comap_comap, hcomp, Subgroup.comap_id]

omit [TotallyDisconnectedSpace G] [Finite (G ⧸ H)] [CompactSpace ↥H]
    [TotallyDisconnectedSpace ↥H] in
/-- **V-corner (deflation-side) transport-compatibility** of the Tate
corestriction deflation square (`profinite-cohom-18-5-2-1-2-3`).

For open normal `V ⊆ U` in `G`, both `⊆ H`, the finite Tate `deflation` on the
`H`-quotient side intertwines with the `corLayerEquiv` group-relabeling isomorphism
`tateCohomologyIsoOfCompatiblePair`.  This is the deflation-side of the two
intertwining squares that the naturality assembly `profinite-cohom-18-5-2-1-3`
consumes: the compatible-pair transport `isoCorV = (corLayerEquiv H V).symm`-relabel
carries the `H`-quotient deflation `deflation_H` (over `H/(V∩H)`, layer
`(H/(V∩H))/((U∩H)/(V∩H))`) to the layer-subgroup deflation `deflation_HK` (over
`K = corLayerSubgroup H V`), with the quotient corner relabeled by
`ē = quotRelabelEquiv (corLayerEquiv H V).symm _` and coefficients by
`fixedRepCompatIso`.

This is exactly the general library square
`DeflationCompatiblePairSquare` (`DeflationCompatiblePair.lean`) instantiated at the
compatible pair `((corLayerEquiv H V).symm, corLayerCoeffIso hVH)` and the normal
subgroup `U₂ = quotOfQuot ((V:G).subgroupOf H) ((U:G).subgroupOf H)`.  Note the
well-typed orientation (mirroring the L1 typing correction): the layer-subgroup
deflation is over the *pulled-back* subgroup `U₂.comap (corLayerEquiv H V).symm`,
which the assembly identifies with `(quotOfQuot V U).subgroupOf K` via the
`corLayerEquiv`/`infTransEquiv` third-isomorphism relabeling (a group-iso chase +
`Rep.hom_ext; ext; rfl` carrier equality on the `Submodule.inclusion` coefficient
maps). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (V-corner deflation-side intertwining)
theorem tateLayerCor_deflation_Vcorner (V U : OpenNormalSubgroup G)
    (hVH : (V : Subgroup G) ≤ H) (i : ℤ) (hi : i ≤ 0) :
    (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H V).symm
          (corLayerCoeffIso (A := A) (H := H) hVH) i).hom
        ≫ deflation
            (Rep.res (corLayerSubgroup H V).subtype (Rep.quotientToInvariants A V))
            ((quotOfQuot ((V : Subgroup G).subgroupOf H)
                ((U : Subgroup G).subgroupOf H)).comap
              (corLayerEquiv H V).symm.toMonoidHom) i hi
      = deflation
            (Rep.quotientToInvariants (Rep.res H.subtype A) ((V : Subgroup G).subgroupOf H))
            (quotOfQuot ((V : Subgroup G).subgroupOf H)
              ((U : Subgroup G).subgroupOf H)) i hi
          ≫ (tateCohomologyIsoOfCompatiblePair
              (quotRelabelEquiv (corLayerEquiv H V).symm
                (quotOfQuot ((V : Subgroup G).subgroupOf H)
                  ((U : Subgroup G).subgroupOf H)))
              (fixedRepCompatIso (corLayerEquiv H V).symm
                (quotOfQuot ((V : Subgroup G).subgroupOf H)
                  ((U : Subgroup G).subgroupOf H))
                (corLayerCoeffIso (A := A) (H := H) hVH)) i).hom :=
  deflation_compatiblePair_naturality _ _ _ i hi

omit [TotallyDisconnectedSpace G] [Finite (G ⧸ H)] [CompactSpace ↥H]
    [TotallyDisconnectedSpace ↥H] in
/-- **U-corner (corestriction-side) transport-compatibility square** of the Tate
corestriction deflation square (`profinite-cohom-18-5-2-1-2-4`).  This is the
corestriction-side companion of `tateLayerCor_deflation_Vcorner`: the finite Tate
corestriction on the `H`-quotient side intertwines with the `corLayerEquiv`
group-relabeling isomorphism `tateCohomologyIsoOfCompatiblePair`.

Concretely it is the general library lemma
`CFT.Foundations.tateCor_comp_tateCohomologyIsoOfCompatiblePair` instantiated at the
compatible pair `((corLayerEquiv H U).symm, corLayerCoeffIso hUH)` used to build
`tateLayerCor A H U hUH i`.  The transport `isoCorU.hom` (the `.hom` of
`tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm (corLayerCoeffIso hUH) i`)
carries the finite corestriction `tateCor` over the pulled-back subgroup
`H₂.comap (corLayerEquiv H U).symm` (on the layer-subgroup `corLayerSubgroup H U`
side) to the finite corestriction over `H₂` (on the `H ⧸ (U ∩ H)` side).

The well-typed orientation (mirroring the L2 typing correction and the
`tateLayerCor_deflation_Vcorner` `.comap` orientation): the layer-subgroup
corestriction is over the *pulled-back* subgroup `H₂.comap (corLayerEquiv H U).symm`,
and the source transport uses the restricted group iso `compatiblePairSubEquiv`.
The assembly `profinite-cohom-18-5-2-1-3` reconciles this with the honest corners
(the iterated corLayer `K/(N∩K) ≅ H/(U∩H)` identification and the `infTransEquiv`
codomain transport). -/
-- blueprint.tex profinite-cohom:functor-limit (c) (U-corner corestriction-side intertwining)
theorem tateLayerCor_cor_Ucorner (U : OpenNormalSubgroup G)
    (hUH : (U : Subgroup G) ≤ H)
    (H₂ : Subgroup (H ⧸ (U : Subgroup G).subgroupOf H))
    [Finite ↥H₂] [Finite ↥(H₂.comap (corLayerEquiv H U).symm.toMonoidHom)]
    (i : ℤ) :
    (tateCohomologyIsoOfCompatiblePair
          (compatiblePairSubEquiv (corLayerEquiv H U).symm H₂)
          (compatiblePairSubCoeffIso (corLayerEquiv H U).symm
            (corLayerCoeffIso (A := A) (H := H) hUH) H₂) i).hom
        ≫ CFT.Foundations.tateCor
            (Rep.res (corLayerSubgroup H U).subtype (Rep.quotientToInvariants A U))
            (H₂.comap (corLayerEquiv H U).symm.toMonoidHom) i
      = CFT.Foundations.tateCor
            (Rep.quotientToInvariants (Rep.res H.subtype A) ((U : Subgroup G).subgroupOf H)) H₂ i
          ≫ (tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
              (corLayerCoeffIso (A := A) (H := H) hUH) i).hom :=
  tateCor_comp_tateCohomologyIsoOfCompatiblePair (corLayerEquiv H U).symm
    (corLayerCoeffIso (A := A) (H := H) hUH) H₂ i

end DeflationCompat


end CFT.ProfiniteCohomology
