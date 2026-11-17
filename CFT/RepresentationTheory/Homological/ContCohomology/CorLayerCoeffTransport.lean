/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateRestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.HomologyIndIsoCoinf

public import CFT.RepresentationTheory.Homological.ContCohomology.TransportTailNormalForm

-- The coinvariants-side intermediate short complexes `corLayerCoinvShortComplex` /
-- `corLayerCoinvIndShortComplex` (formerly defined here) were relocated to the
-- cycle-free `CorLayerCoinvShortComplex.lean` so the RHS homology-δ tail squares can
-- reuse them without importing this cycle-carrier module; re-imported here for the
-- (unchanged) downstream references.
public import CFT.RepresentationTheory.Homological.ContCohomology.CorLayerCoinvShortComplex

-- Rep-level factorisation data (`transportTailNormalForm_eq_map_coeffR`,
-- `transportTailCoeffR`, `transportTailTailShared`) consumed by the
-- coefficient-normal-form checkpoint of
-- `corLayerCoeff_transport_tail_lhs_eq_normalForm`.  ACYCLIC: `CorLayerCoeffTransportRep`
-- does not import this cycle-carrier module (see its header note).
public import CFT.RepresentationTheory.Homological.ContCohomology.CorLayerCoeffTransportRep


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

@[expose] public section

open CategoryTheory Rep TateCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]
  (A : Rep k G) (U : Subgroup G) [U.Normal] [Finite U] [DecidableEq (G ⧸ U)]
  (K : Subgroup G) [Finite K]

omit [DecidableEq (G ⧸ U)] in
open scoped Classical in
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
invariants↔coinvariants reconciliation is the coefficient identity
`transportTail_coeff_eq` (a coset regrouping into the invariants `C^{U'}`). -/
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

/-! ### The transport-tail coefficient identity

The transport tail reduces (see `corLayerCoeff_transport_tail_lhs_eq_normalForm`) to an
identity of `G ⧸ U`-representation morphisms `A_U ⟶ Ind_L^{G/U} M`, where
`M := Res_{e⁻¹}(C^{U'})`, `L := corLayerSubgroup K U`, `e := corLayerEquiv K U`,
`C := Rep.res K.subtype A`, `U' := U.subgroupOf K`: the invariants-side coefficient
`⟦x⟧ ↦ Σ_{p ∈ L\(G/U)} ⟦p ⊗ N_U(p·x)⟧` equals the coinvariants-side one
`⟦x⟧ ↦ Σ_{q ∈ K\G} ⟦q̄ ⊗ N_{U'}(q·x)⟧`.  The `K\G`-sum is regrouped along the double
cosets `L\(G/U) ≃ (K ⊔ U)\G` (`corLayerRightCosetEquiv`, `corLayerFiberEquiv`), and on each
block `Σ_{(U∩K)\U} N_{U'}(u·w·x) = N_U(w·x)` (`canonMid_eq_normEndo`).  The target is the
`L`-*invariants* `C^{U'}`: into the coinvariants `C_{U'}` the two sides differ by the factor
`|U ∩ K|` (the refuted route recorded in `CorLayerCoeffTransportRep.lean`). -/

omit [DecidableEq G] in
/-- The induction relation `⟦(φ g · h) ⊗ g • a⟧ = ⟦h ⊗ a⟧` on `Representation.IndV`
generators (the defining coinvariance of `IndV`). -/
-- blueprint.tex foundations:shapiro (Prop 1.13) (induction generators)
private theorem indV_mk_map_mul_rho {Γ Δ V : Type*} [Group Γ] [Group Δ] (φ : Γ →* Δ)
    [AddCommGroup V] [Module k V] (ρ : Representation k Γ V) (g : Γ) (h : Δ) (a : V) :
    Representation.IndV.mk φ ρ (φ g * h) (ρ g a) = Representation.IndV.mk φ ρ h a := by
  have := Representation.Coinvariants.mk_self_apply
    (Representation.tprod ((Representation.leftRegular k Δ).comp φ) ρ) g
    (MonoidAlgebra.single h (1 : k) ⊗ₜ[k] a)
  simpa [Representation.tprod_apply, Representation.ofMulAction_single] using this

omit [DecidableEq G] [Finite G] [Finite ↥U] [DecidableEq (G ⧸ U)] in
/-- The coinvariants-side summand `F g = ⟦ḡ ⊗ N_{U'}(g·x)⟧` only depends on the right
`K`-coset of `g`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coinvariants-side summand on K-cosets)
private theorem transportTail_summand_out (x : A.V)
    (F : G → Representation.IndV (corLayerSubgroup K U).subtype
      (Rep.res (corLayerEquiv K U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ)
    (hF : ∀ g, F g = Representation.IndV.mk (corLayerSubgroup K U).subtype
      (Rep.res (corLayerEquiv K U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
      (QuotientGroup.mk' U g)
      ((coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)).hom
        (Representation.Coinvariants.mk
          ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype) (A.ρ g x)))) (g : G) :
    F (Quotient.out (Quotient.mk (QuotientGroup.rightRel K) g)) = F g := by
  have hrel := indV_mk_map_mul_rho (k := k) (corLayerSubgroup K U).subtype
    (Rep.res (corLayerEquiv K U).symm.toMonoidHom
      (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
  have hFK : ∀ (κ : K) (g : G), F (κ * g) = F g := by
    intro κ g
    rw [hF, hF]
    conv_rhs => rw [← hrel (corLayerEquiv K U (QuotientGroup.mk κ))]
    congr 1
    rw [Rep.coe_res_obj_ρ', MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    refine Subtype.ext ?_
    simp only [← Representation.IntertwiningMap.toLinearMap_apply]
    rw [coeffNorm_hom_apply_mk, Representation.ofQuotient_coe_apply,
      Representation.subrepresentation_apply, LinearMap.coe_restrict_apply,
      coeffNorm_hom_apply_mk, MonoidHom.comp_apply, Subgroup.coe_subtype, map_mul,
      mul_apply_eq_comp]
    exact (rho_comp_normEndo (Rep.res K.subtype A) (U.subgroupOf K) κ _).symm
  have hmk : (Quotient.mk (QuotientGroup.rightRel K)
      (Quotient.out (Quotient.mk (QuotientGroup.rightRel K) g)) : rightCosets K)
      = Quotient.mk _ g := Quotient.out_eq _
  have hmem := QuotientGroup.rightRel_apply.mp (Quotient.exact hmk)
  have := hFK (⟨_, hmem⟩ : K)⁻¹ g
  rw [← this]
  congr 1
  simp

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
/-- **Per-`L`-coset block** of the transport-tail coefficient identity: the invariants-side
term at `c : L\(G/U)` equals the coinvariants-side sum over the `K`-cosets in the double
coset of `c`, reindexed by `(U ∩ K)\U` (`corLayerFiberEquiv`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (per-double-coset block)
-- Proof length (~83 lines): is it necessary? The steps are the fibre reparametrisation
-- (`hfib`), the norm regrouping on the block (`hblock`, via `canonMid_eq_normEndo`), and the
-- `K·U`-shift between the two coset representatives (`hmk`, `indV_mk_map_mul_rho`); most lines
-- are the explicit `IndV` coefficient `Res_{e⁻¹}(C^{U'})` restated in each `have`.  Extract?
-- The coset-independence of the summand is already `transportTail_summand_out`; the remaining
-- steps are single-use computations.  Strategy: direct (no detour through coinvariants or Tate
-- cohomology) and not circular — it uses only the helpers above, not the main theorem.
private theorem transportTail_block_eq
    (ι : Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U) ⟶
      Rep.res (corLayerEquiv K U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)))
    (hι : ∀ x, Subtype.val (ι.hom x) = Subtype.val x) (x : A.V)
    (F : G → Representation.IndV (corLayerSubgroup K U).subtype
      (Rep.res (corLayerEquiv K U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ)
    (hF : ∀ g, F g = Representation.IndV.mk (corLayerSubgroup K U).subtype
      (Rep.res (corLayerEquiv K U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
      (QuotientGroup.mk' U g)
      ((coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)).hom
        (Representation.Coinvariants.mk
          ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype) (A.ρ g x))))
    (c : rightCosets (corLayerSubgroup K U)) {_ : Fintype (rightCosets (K.subgroupOf U))} :
    Representation.IndV.mk (corLayerSubgroup K U).subtype
        (Rep.res (corLayerEquiv K U).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
        (Quotient.out c)
        (ι.hom ((coeffNorm A U).hom
          ((Rep.quotientToCoinvariants A U).ρ (Quotient.out c)
            (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x))))
      = ∑ u : rightCosets (K.subgroupOf U),
          F (Quotient.out ((corLayerFiberEquiv K U (corLayerRightCosetEquiv K U c) u :
            { q : rightCosets K // corLayerRefine K U q = corLayerRightCosetEquiv K U c }) :
              rightCosets K)) := by
  have hrel := indV_mk_map_mul_rho (k := k) (corLayerSubgroup K U).subtype
    (Rep.res (corLayerEquiv K U).symm.toMonoidHom
      (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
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
  have hfib : ∀ u : rightCosets (K.subgroupOf U),
      F (Quotient.out ((corLayerFiberEquiv K U (corLayerRightCosetEquiv K U c) u :
        { q : rightCosets K // corLayerRefine K U q = corLayerRightCosetEquiv K U c }) :
          rightCosets K))
        = F (((Quotient.out u : U) : G) * Quotient.out (corLayerRightCosetEquiv K U c)) := by
    intro u
    rw [corLayerFiberEquiv_apply_coe]
    conv_lhs => rw [← Quotient.out_eq u]
    rw [corLayerFiberFun_mk, transportTail_summand_out A U K x F hF]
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
      rw [hw, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h1, ← hm0]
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

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
/-- **The transport-tail coefficient identity on generators**: the invariants-side coset sum
equals the coinvariants-side one (see the section docstring). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (coefficient identity on generators)
private theorem transportTail_sum_eq
    (ι : Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U) ⟶
      Rep.res (corLayerEquiv K U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)))
    (hι : ∀ x, Subtype.val (ι.hom x) = Subtype.val x) (x : A.V)
    {_ : Fintype (rightCosets (corLayerSubgroup K U))} {_ : Fintype (rightCosets K)} :
    ∑ p : rightCosets (corLayerSubgroup K U),
        Representation.IndV.mk (corLayerSubgroup K U).subtype
          (Rep.res (corLayerEquiv K U).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
          (Quotient.out p)
          (ι.hom ((coeffNorm A U).hom
            ((Rep.quotientToCoinvariants A U).ρ (Quotient.out p)
              (Representation.Coinvariants.mk (A.ρ.comp U.subtype) x))))
      = ∑ q : rightCosets K,
          Representation.IndV.mk (corLayerSubgroup K U).subtype
            (Rep.res (corLayerEquiv K U).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))).ρ
            (QuotientGroup.mk' U (Quotient.out q))
            ((coeffNorm (Rep.res K.subtype A) (U.subgroupOf K)).hom
              (Representation.Coinvariants.mk
                ((Rep.res K.subtype A).ρ.comp (U.subgroupOf K).subtype)
                (A.ρ (Quotient.out q) x))) := by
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
  simp only [← hF]
  classical
  rw [← Fintype.sum_fiberwise (corLayerRefine K U) (fun q => F (Quotient.out q))]
  refine Fintype.sum_equiv (corLayerRightCosetEquiv K U) _ _ fun c => ?_
  rw [← Fintype.sum_equiv (corLayerFiberEquiv K U (corLayerRightCosetEquiv K U c))
    (fun u => F (Quotient.out ((corLayerFiberEquiv K U (corLayerRightCosetEquiv K U c) u :
      { q : rightCosets K // corLayerRefine K U q = corLayerRightCosetEquiv K U c }) :
        rightCosets K))) _ (fun _ => rfl)]
  exact transportTail_block_eq A U K ι hι x F hF c

omit [DecidableEq G] [DecidableEq (G ⧸ U)] in
/-- **The transport-tail coefficient identity** in `Rep (G ⧸ U)`: the invariants-side
coefficient (adjunction unit, norm `N_U`, inclusion `ι : A^U ⊆ A^{U∩K}`) equals the
coinvariants-side coefficient `transportTailCoeffR` followed by the norm `N_{U'}`, as morphisms
`A_U ⟶ Ind_L^{G/U}(Res_{e⁻¹} C^{U'})`. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (transport-tail coefficient identity)
-- Proof length (~73 lines): is it necessary? Two generator formulas (`hLx`, `hRx`, each a
-- `map_sum`/`indMap_mk` computation) and the coinvariants extensionality `ext'`; the lines are
-- mostly the explicit composite morphisms.  Extract? The combinatorics is already
-- `transportTail_sum_eq`; nothing further.  Strategy: the standard reduction of a morphism
-- identity out of coinvariants to generators; not circular (uses only the helpers above).
private theorem transportTail_coeff_eq
    (ι : Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U) ⟶
      Rep.res (corLayerEquiv K U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K)))
    (hι : ∀ x, Subtype.val (ι.hom x) = Subtype.val x) :
    (open Classical in
      (((Rep.resCoindAdjunction k (corLayerSubgroup K U).subtype).unit.app
          (Rep.quotientToCoinvariants A U)
          ≫ (Rep.indCoindIso (Rep.res (corLayerSubgroup K U).subtype
            (Rep.quotientToCoinvariants A U))).inv)
        ≫ Rep.indMap (corLayerSubgroup K U).subtype
          ((Rep.resFunctor (corLayerSubgroup K U).subtype).map (coeffNorm A U)))
        ≫ Rep.indMap (corLayerSubgroup K U).subtype ι)
      = transportTailCoeffR A U K ≫ Rep.indMap (corLayerSubgroup K U).subtype
          ((indEquivRes (corLayerEquiv K U)
              (quotientToCoinvariants (Rep.res K.subtype A) (U.subgroupOf K))).hom
            ≫ (Rep.resFunctor (corLayerEquiv K U).symm.toMonoidHom).map
              (coeffNorm (Rep.res K.subtype A) (U.subgroupOf K))) := by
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
      rw [indEquivRes_hom_mk, map_one, inv_one, map_one, one_apply_eq_self]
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
  exact transportTail_sum_eq A U K ι hι x

omit [DecidableEq G] [Finite G] [Finite ↥U] [DecidableEq (G ⧸ U)] [Finite ↥K] in
/-- The inclusion `ι : Res_L(A^U) ⟶ Res_{e⁻¹}(C^{U'})` (`A^U ⊆ A^{K∩U}`), packaged behind its
carrier equation so that its equivariance proof never enters a goal. -/
-- blueprint.tex profinite-cohom:functor-limit (b) (invariants inclusion `A^U ⊆ A^{K∩U}` on `L`)
private theorem exists_transportTail_incl :
    ∃ ι : Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U) ⟶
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

omit [DecidableEq (G ⧸ U)] in
omit [DecidableEq G] [Finite G] [Finite ↥U] [Finite ↥K] in
/-- **Shapiro slide of the inclusion `ι`**: pushing the trailing `L`-coefficient map `ι` back
through Shapiro's iso turns the invariants-side chain into a single coefficient corestriction
followed by Shapiro's iso on `Res_{e⁻¹}(C^{U'})`. -/
-- blueprint.tex foundations:shapiro (Prop 1.13) (Shapiro naturality, transport tail)
private theorem transportTail_shapiro_slide
    (ι : Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants (A : Rep.{u} k G) U) ⟶
      Rep.res (corLayerEquiv K U).symm.toMonoidHom
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))) (n : ℕ)
    (Ψ : (Rep.quotientToCoinvariantsFunctor (k := k) U).obj A ⟶
        Rep.ind (corLayerSubgroup K U).subtype
          (Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U)))
      (Ψ' : (Rep.quotientToCoinvariantsFunctor (k := k) U).obj A ⟶
        Rep.ind (corLayerSubgroup K U).subtype
          (Rep.res (corLayerEquiv K U).symm.toMonoidHom
            (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))))
    (hΨ : Ψ ≫ Rep.indMap (corLayerSubgroup K U).subtype ι = Ψ') :
      (groupHomology.map (MonoidHom.id (G ⧸ U)) Ψ n
          ≫ (@groupHomology.indIso k (G ⧸ U) _ _ (corLayerSubgroup K U)
              (Rep.res (corLayerSubgroup K U).subtype (Rep.quotientToInvariants A U)) n).hom)
          ≫ groupHomology.map (MonoidHom.id (corLayerSubgroup K U)) ι n
        = groupHomology.map (MonoidHom.id (G ⧸ U)) Ψ' n
          ≫ (groupHomology.indIso (corLayerSubgroup K U)
              (Rep.res (corLayerEquiv K U).symm.toMonoidHom
                (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))) n).hom := by
  rw [Category.assoc, ← groupHomology.indIso_naturality, ← Category.assoc,
    ← groupHomology.map_id_comp, hΨ]

omit [DecidableEq (G ⧸ U)] in
open scoped Classical in
omit [DecidableEq G] in
/-- **Invariants-side identification of the transport-tail residual with the
common `K`-level Shapiro normal form** (`transportTailNormalForm`).

The LHS of `corLayerCoeff_homology_transport_tail` (the invariants-side
coefficient chain: `coeffNorm A U`, `homologyRes` on `Rep.quotientToInvariants A U` induced from
`L = corLayerSubgroup K U`, the `corLayerEquiv` relabel `tateLayerRelabelIso` and
the inclusion `fixedInclRes`) equals `transportTailNormalForm`.  Its `homologyRes`
factor is put into Shapiro `indIso` normal form via
`homologyRes_eq_map_unit_indIso` to expose the shared Shapiro `indIso` step.

Proof: after the Tate-free normalisation (`homologyRes_naturality`,
`transportTailNormalForm_eq_map_coeffR`, `homologyRes_eq_map_unit_indIso`), both trailing
`corLayerEquiv` relabels are slid past their coefficient maps onto the common relabelled
*invariants* coefficient `M := Res_{e⁻¹}(C^{U'})`
(`groupHomologyIsoOfCompatiblePair_inv_naturality`), both trailing `L`-coefficient maps are
pushed back through Shapiro's iso (`groupHomology.indIso_naturality`), and the two sides then
differ only by their coefficient morphisms `A_U ⟶ Ind_L^{G/U} M`, which agree:
`transportTail_coeff_eq` (no Tate acyclicity is needed — the norm identity holds on the nose
once the target is the invariants `C^{U'}` rather than the coinvariants `C_{U'}`). -/
-- blueprint.tex profinite-cohom:functor-limit (b) (invariants-side normal form)
-- Proof length (~77 lines): is it necessary? The tactic part is a chain of naturality squares
-- (Tate-free normalisation, two compatible-pair slides, two Shapiro slides); most lines are the
-- explicit coefficient objects the slides need, because the goal's junction objects are typed
-- `(groupHomology.functor _ n).obj _` and `rw` cannot see through them (hence the `key`/`hL`
-- statements and the final `Eq.trans`).  The combinatorial content is extracted
-- (`transportTail_coeff_eq` and its helpers above); the strategy is not circular.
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
  -- STEP 1 (Tate-free): push the front norm `map (id) (coeffNorm A U)` across
  -- `homologyRes` onto the restricted coefficient `Res_L (coeffNorm A U)` on
  -- `Hₙ(L, ·)` (`homologyRes_naturality`).
  rw [← Category.assoc,
      homologyRes_naturality (coeffNorm A U) (corLayerSubgroup K U) n]
  -- STEP 2 (Tate-free normalisation): bring BOTH sides to the coefficient-normal shape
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
  -- STEP 3: expose the two trailing relabel/coefficient pairs on both sides.
  simp only [transportTailTailShared, corLayerCoeffHomologyTransport]
  -- Slide both trailing `corLayerEquiv` relabels past their coefficient maps onto the
  -- common relabelled invariants coefficient `M := Res_{e⁻¹}(C^{U'})` on `L`
  -- (`groupHomologyIsoOfCompatiblePair_inv_naturality`); the compatibility squares are
  -- identities on carriers.
  -- The inclusion `ι : Res_L(A^U) ⟶ M = Res_{e⁻¹}(C^{U'})` (`A^U ⊆ A^{K∩U}`), abstracted
  -- behind its carrier equation so its equivariance proof stays out of the goal.
  obtain ⟨ι, hι⟩ := exists_transportTail_incl A U K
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
    -- unfold the identity-on-vectors relabel by its equation lemma (verdict `difficult` on
    -- `tateLayerRelabelIso`: never let it unfold by defeq)
    rw [tateLayerRelabelIso]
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
  refine Eq.trans ?_ (congrArg (fun x => x ≫ (groupHomologyIsoOfCompatiblePair (corLayerEquiv K U)
      (resSymmResSelfIso (corLayerEquiv K U)
        (Rep.quotientToInvariants (Rep.res K.subtype A) (U.subgroupOf K))) n).inv)
      (transportTail_shapiro_slide A U K ι n (open Classical in
        ((Rep.resCoindAdjunction k (corLayerSubgroup K U).subtype).unit.app
          (Rep.quotientToCoinvariants A U)
          ≫ (Rep.indCoindIso (Rep.res (corLayerSubgroup K U).subtype
            (Rep.quotientToCoinvariants A U))).inv)
          ≫ Rep.indMap (corLayerSubgroup K U).subtype
            ((Rep.resFunctor (corLayerSubgroup K U).subtype).map (coeffNorm A U))) _ ?hc))
  -- Mathlib v4.36: the explicit `(Category.assoc …).symm.trans (Category.assoc …).symm` term no
  -- longer infers its metavariables (the two composites are defeq only up to the now
  -- `implicit_reducible` `resMap` vs `resFunctor.map` spelling, which the stricter default unifier
  -- will not bridge inside an `exact`).  Re-associate structurally instead; the residual spelling
  -- difference closes by `rfl` at reducible transparency.
  · simp only [Category.assoc]
  case hc => exact transportTail_coeff_eq A U K ι hι

omit [DecidableEq (G ⧸ U)] in
open scoped Classical in
omit [DecidableEq G] in
/-- **Coefficient tail of `corLayerCoeff_homology_transport`, past the shared
coinflation prefix `coinflationHomology A U n`.**

Strictly-smaller obligation obtained after the machine-checked coinflation
naturality reduction in `corLayerCoeff_homology_transport`: both sides of that
identity factor through `coinflationHomology A U n`, and this lemma is the
equality of the two tails, as morphisms out of
`groupHomology (quotientToCoinvariants A U) n` (`Hₙ(G/U, A_U)`).  Both tails reduce to
the common normal form `transportTailNormalForm A U K n`; on the invariants side this is a
coefficient-level identity (`transportTail_coeff_eq`), with no Tate acyclicity needed. -/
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
  -- `corLayerCoeff_transport_tail_lhs_eq_normalForm` (the coset-regrouping
  -- coefficient identity) and the coinvariants-side chain via
  -- `corLayerCoeff_transport_tail_rhs_eq_normalForm` (sibling `…-2`, the
  -- Shapiro/coinflation square).  `LHS = NF = RHS`.
  rw [corLayerCoeff_transport_tail_lhs_eq_normalForm,
      corLayerCoeff_transport_tail_rhs_eq_normalForm]

end ContinuousCohomology
