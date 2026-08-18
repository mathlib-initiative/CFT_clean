/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Foundations.CochainComplex
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Coinvariants

/-!
# Foundations: change-of-group maps — restriction and inflation

This module exposes the change-of-group maps on group cohomology that do **not**
require corestriction (which is built separately in `CFT/Foundations/Corestriction.lean`):

* `CFT.Foundations.res` — restriction `res^G_H : Hⁿ(G, A) → Hⁿ(H, A)` along a
  subgroup `H ⊆ G`, with transitivity.
  -- blueprint.tex foundations:res (Def. 1.14)
* `CFT.Foundations.inf` — inflation `inf^{G/H}_G : Hⁿ(G/H, Aᴴ) → Hⁿ(G, A)` for a
  normal subgroup `H ⊴ G`, with transitivity.
  -- blueprint.tex foundations:inf (Def. 1.15)

The third change-of-group node of this part — `foundations:conj`
(conjugation `σ_* : Hⁿ(H, A) → Hⁿ(σHσ⁻¹, A)`, the triviality of the inner action
for a normal `H`, and `σ_* = id` on `Hⁿ(G, A)`) — is genuinely `build` and its
triviality statement is proved by dimension shifting
(`foundations:dim-shift`, `CFT/Foundations/DimensionShift.lean`). It is therefore
developed in the follow-up task `foundations-7-1`, which depends on the dimension
shifting module; no placeholder is introduced here (a weak stand-in for the real
conjugation object would pollute the double-coset and res∘cor consumers).

## Reuse

Per `skeleton.md` both nodes are `reuse` over
`Mathlib/RepresentationTheory/Homological/GroupCohomology/Functoriality.lean`:

* restriction is `groupCohomology.map f (𝟙 _)` along the subgroup inclusion
  `f = H.subtype` (equivalently the natural transformation `resNatTrans`);
* inflation is `groupCohomology.map (QuotientGroup.mk' H) (Aᴴ ↪ A)` (equivalently
  `infNatTrans`), the cohomology map along `G ↠ G/H` paired with the coefficient
  inclusion `A^H ↪ A`.

We do **not** re-define these maps; we expose a thin, well-namespaced API with the
blueprint's transitivity statements.
-/

open CategoryTheory Rep Representation

namespace CFT.Foundations

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- **Additivity of `Hⁿ(G', -)` in the coefficient morphism.** For a fixed group
`G'`, the coefficient-functor `groupCohomology.functor k G' n` (`φ ↦ map id φ n`)
is additive: it is `cochainsFunctor`-then-`homologyMap`, both additive. This lets
`groupCohomology.map (id) (m • φ) n` be computed as `m • groupCohomology.map (id) φ n`
(`Functor.map_nsmul`), turning retraction identities into `m • id`.

Single home for this instance; downstream modules (`ResSylow`,
`FiniteLayerCoeffTrace`) consume it rather than redeclaring it. -/
instance groupCohomologyFunctor_additive {G' : Type u} [Group G'] (n : ℕ) :
    (groupCohomology.functor k G' n).Additive where
  map_add {X Y f g} := by
    have h := Functor.map_add (groupCohomology.cochainsFunctor k G') (f := f) (g := g)
    exact (congrArg (fun c => HomologicalComplex.homologyMap c n) h).trans
      (HomologicalComplex.homologyMap_add _ _ _)

/-! ## Restriction (`foundations:res`) -/

/-- Restriction `res^G_H : Hⁿ(G, A) → Hⁿ(H, A)` along a subgroup `H ⊆ G`,
induced by the compatible pair `(H ↪ G, id_A)`. The target coefficients are the
`H`-representation `Rep.res H.subtype A`, i.e. `A` regarded as an `H`-module.

Thin wrapper over `groupCohomology.map` for the inclusion `H.subtype : H →* G`. -/
-- blueprint.tex foundations:res (Def. 1.14)
noncomputable abbrev res (A : Rep k G) (H : Subgroup G) (n : ℕ) :
    groupCohomology A n ⟶ groupCohomology (Rep.res H.subtype A) n :=
  groupCohomology.map H.subtype (𝟙 _) n

/-- Restriction is transitive: `res^H_F ∘ res^G_H = res^G_F` for
`F ⊆ H ⊆ G` (with coefficients transported along the corresponding restrictions).
This is `groupCohomology.map_comp` for the factorisation of the inclusion
`F ↪ G` through `F ↪ H ↪ G`. -/
-- blueprint.tex foundations:res (Def. 1.14) — transitivity
theorem res_trans (A : Rep k G) {H F : Subgroup G} (hFH : F ≤ H) (n : ℕ) :
    res A F n =
      res A H n ≫ groupCohomology.map (Subgroup.inclusion hFH) (𝟙 _) n := by
  rw [res, res, ← groupCohomology.map_comp]
  rfl

/-! ## Inflation (`foundations:inf`) -/

/-- Inflation `inf^{G/H}_G : Hⁿ(G/H, A^H) → Hⁿ(G, A)` for a normal subgroup
`H ⊴ G`, induced by the compatible pair `(G ↠ G/H, A^H ↪ A)`.

Thin wrapper over `groupCohomology.map` for the quotient map `QuotientGroup.mk' H`
paired with the coefficient inclusion `A^H ↪ A` (`quotientToInvariants_lift`);
this is exactly the map underlying `groupCohomology.infNatTrans`. -/
-- blueprint.tex foundations:inf (Def. 1.15)
noncomputable abbrev inf (A : Rep k G) (H : Subgroup G) [H.Normal] (n : ℕ) :
    groupCohomology (A.quotientToInvariants H) n ⟶ groupCohomology A n :=
  groupCohomology.map (QuotientGroup.mk' H) (ofHom <| A.ρ.quotientToInvariants_lift H) n

/-!
Transitivity of inflation (`inf^{G/H}_G ∘ inf^{G/F}_{G/H} = inf^{G/F}_G` for normal
`H ⊆ F`) requires the third-isomorphism-theorem identification
`(G/H)/(F/H) ≅ G/F` together with the coefficient identification
`(A^H)^{F/H} ≅ A^F`. Those two identifications are provided below
(`foundations-7-2-1`); the transitivity theorem itself, transported along them,
is developed in `foundations-7-2-2`.
-/

/-! ## Identifications for inflation transitivity (`foundations:inf`)

For closed normal `H ≤ F ≤ G` we record the two identifications that let
inflation transitivity be *stated* faithfully — one on groups, one on
coefficients — without specialising to `H = 1`.

* The group identification is Noether's third isomorphism theorem
  `QuotientGroup.quotientQuotientEquivQuotient : (G ⧸ H) ⧸ (F ⧸ H) ≃* G ⧸ F`,
  reused verbatim from Mathlib, together with the compatibility of the two
  quotient maps.
* The coefficient identification says that, inside `A`, the elements of `Aᴴ`
  fixed by `F/H` are exactly `A^F`; this is packaged as an isomorphism of
  `G ⧸ F`-representations `res e.symm ((Aᴴ)^{F/H}) ≅ A^F`, whose underlying
  linear map is the identity on the underlying vectors of `A`. -/

/-- Shared bookkeeping helper: if two group homomorphisms are equal and two
coefficient morphisms have equal underlying linear maps, the induced maps on group
cohomology agree. Sidesteps the transport that `groupCohomology.congr` produces.
This is the single home for the lemma; downstream modules (e.g.
`CFT.ProfiniteCohomology.FiniteLayers`) consume it rather than redefining it. -/
theorem map_hom_congr {H' : Type u} [Group H'] {B : Rep k H'} {C : Rep k G}
    {f₁ f₂ : G →* H'} (hf : f₁ = f₂) (φ : Rep.res f₁ B ⟶ C) (ψ : Rep.res f₂ B ⟶ C)
    (hφ : φ.hom.toLinearMap = ψ.hom.toLinearMap) (n : ℕ) :
    groupCohomology.map f₁ φ n = groupCohomology.map f₂ ψ n := by
  subst hf
  exact congrArg (fun θ => groupCohomology.map f₁ θ n)
    (Rep.hom_ext (IntertwiningMap.ext hφ))

section InfTransitivity

variable (A : Rep k G) (H F : Subgroup G) [H.Normal] [F.Normal] (h : H ≤ F)

/-- The quotient `F/H` of the quotient group `G/H`, i.e. the image of `F` under
`G ↠ G/H`. It is normal in `G/H` (Mathlib `QuotientGroup.map_normal`). -/
-- blueprint.tex foundations:inf (Def. 1.15) — the group `F/H ⊴ G/H`
abbrev quotOfQuot : Subgroup (G ⧸ H) := F.map (QuotientGroup.mk' H)

/-- The **trivial layer**: `quotOfQuot N N = ⊥` in `G/N`. The image of `N`
under `G ↠ G/N` is trivial because `mk' N` kills `N`. Used for the identity
layer (`map_id`) of the profinite Tate deflation inverse system. -/
-- blueprint.tex foundations:inf (Def. 1.15) — trivial layer N/N = 1
lemma quotOfQuot_self (N : Subgroup G) [N.Normal] : quotOfQuot N N = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨u, hu, rfl⟩
  rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hu

/-- Compatibility of the iterated quotient maps with `G ↠ G/F`:
`e ∘ (mk' (F/H) ∘ mk' H) = mk' F` as a `MonoidHom` equality. -/
-- blueprint.tex foundations:inf (Def. 1.15) — quotient-map compatibility
theorem infTransEquiv_comp_mk'_mk' :
    ((QuotientGroup.quotientQuotientEquivQuotient H F h).toMonoidHom.comp
        ((QuotientGroup.mk' (quotOfQuot H F)).comp (QuotientGroup.mk' H))) =
      QuotientGroup.mk' F := by
  ext x
  exact QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk H F h x

include h

omit [H.Normal] [F.Normal] in
/-- If `y ∈ A^F` then, since `H ≤ F`, also `y ∈ Aᴴ`. -/
lemma mem_invariants_H_of_mem_invariants_F
    (y : Representation.invariants (A.ρ.comp F.subtype)) :
    y.1 ∈ Representation.invariants (A.ρ.comp H.subtype) :=
  fun s => y.2 ⟨s.1, h s.2⟩

omit [F.Normal] h in
/-- The elements of `Aᴴ` fixed by `F/H` are exactly the elements of `A^F`
(forward inclusion): an `(Aᴴ)`-element fixed by all of `F/H` is fixed by all of
`F`. -/
-- blueprint.tex foundations:inf (Def. 1.15) — coefficient submodule equality (⊆)
lemma mem_invariants_F_of_mem_invariants_quotOfQuot
    (x : Representation.invariants
      ((A.quotientToInvariants H).ρ.comp (quotOfQuot H F).subtype)) :
    x.1.1 ∈ Representation.invariants (A.ρ.comp F.subtype) := by
  intro (f : F)
  have hx := x.2 ⟨QuotientGroup.mk' H f.1, Subgroup.mem_map_of_mem _ f.2⟩
  have := congrArg Subtype.val hx
  simpa [Rep.quotientToInvariants, QuotientGroup.mk'_apply,
    Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
    LinearMap.coe_restrict_apply] using this

omit [F.Normal] in
/-- The elements of `Aᴴ` fixed by `F/H` are exactly the elements of `A^F`
(reverse inclusion): an `A^F`-element, viewed inside `Aᴴ`, is fixed by all of
`F/H`. -/
-- blueprint.tex foundations:inf (Def. 1.15) — coefficient submodule equality (⊇)
lemma mem_invariants_quotOfQuot_of_mem_invariants_F
    (y : Representation.invariants (A.ρ.comp F.subtype)) :
    (⟨y.1, mem_invariants_H_of_mem_invariants_F A H F h y⟩ :
        Representation.invariants (A.ρ.comp H.subtype)) ∈
      Representation.invariants
        ((A.quotientToInvariants H).ρ.comp (quotOfQuot H F).subtype) := by
  intro s
  obtain ⟨f, hf, hfs⟩ := s.2
  apply Subtype.ext
  have hy := y.2 ⟨f, hf⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← hfs,
    Rep.quotientToInvariants, QuotientGroup.mk'_apply,
    Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
    LinearMap.coe_restrict_apply]
  exact hy

/-- The coefficient linear identification `(Aᴴ)^{F/H} ≃ₗ A^F`, given on
underlying vectors of `A` by the identity. -/
-- blueprint.tex foundations:inf (Def. 1.15) — coefficient linear identification
noncomputable def infTransCoeffLinearEquiv :
    (Representation.invariants
        ((A.quotientToInvariants H).ρ.comp (quotOfQuot H F).subtype)) ≃ₗ[k]
      (Representation.invariants (A.ρ.comp F.subtype)) where
  toFun x := ⟨x.1.1, mem_invariants_F_of_mem_invariants_quotOfQuot A H F x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨⟨y.1, mem_invariants_H_of_mem_invariants_F A H F h y⟩,
    mem_invariants_quotOfQuot_of_mem_invariants_F A H F h y⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

-- blueprint.tex foundations:inf (Def. 1.15) — coefficient Rep iso.
-- The identifications through the third-isomorphism iso and the two nested
-- `quotientToInvariants` layers make instance search and defeq checking heavy,
-- so we raise the heartbeat limits for this single equivariance proof.
set_option synthInstance.maxHeartbeats 800000 in
-- see the comment above: heavy defeq/instance search in this equivariance proof.
-- maxHeartbeats override retired (hygiene-heartbeats-27-3): builds green at the
-- 200000 default; only the synthInstance override (out of scope) is retained.
/-- The coefficient identification as an isomorphism of `G ⧸ F`-representations:
`res e.symm ((Aᴴ)^{F/H}) ≅ A^F`, where `e = QuotientGroup.quotientQuotientEquivQuotient`. Its
underlying linear
map is `infTransCoeffLinearEquiv`, i.e. the identity on underlying vectors of
`A`. This is the coefficient input to `groupCohomology.map` for inflation
transitivity. -/
noncomputable def infTransCoeffIso :
    Rep.res (QuotientGroup.quotientQuotientEquivQuotient H F h).symm.toMonoidHom
        ((A.quotientToInvariants H).quotientToInvariants (quotOfQuot H F)) ≅
      A.quotientToInvariants F :=
  Rep.mkIso <| Representation.Equiv.mk (infTransCoeffLinearEquiv A H F h) <| by
    intro g
    refine QuotientGroup.induction_on g fun a => ?_
    ext x
    have he : (QuotientGroup.quotientQuotientEquivQuotient H F h).symm (a : G ⧸ F)
        = ((a : G ⧸ H) : (G ⧸ H) ⧸ quotOfQuot H F) := by
      simp [QuotientGroup.quotientQuotientEquivQuotient,
        QuotientGroup.quotientQuotientEquivQuotient]
    simp [infTransCoeffLinearEquiv, Rep.quotientToInvariants, he,
      Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
      LinearMap.coe_restrict_apply]

/-- **Underlying-vector action of `infTransCoeffIso`.**  On underlying vectors of
`A`, `infTransCoeffIso` is the identity (it peels the two nested invariants layers):
`((infTransCoeffIso A H F h).hom.hom x).1 = x.1.1`. -/
lemma infTransCoeffIso_hom_hom_apply_coe
    (x : ((A.quotientToInvariants H).quotientToInvariants (quotOfQuot H F)).V) :
    ((infTransCoeffIso A H F h).hom.hom x).1 = x.1.1 := rfl

/-- **Transitivity of inflation** (blueprint.tex `foundations:inf`, Def. 1.15):
for closed normal `H ≤ F ≤ G`,
`inf^{G/H}_G ∘ inf^{G/F}_{G/H} = inf^{G/F}_G`, once the two sides are matched up
through the third-isomorphism-theorem identifications of `foundations-7-2-1`.

The left-hand composite has type
`groupCohomology ((A^H)^{F/H}) n ⟶ groupCohomology A n`;
the right-hand side transports `inf A F n` along the cohomology isomorphism `ε`
induced by the group iso `e = QuotientGroup.quotientQuotientEquivQuotient` and the coefficient Rep
iso
`infTransCoeffIso`. -/
-- blueprint.tex foundations:inf (Def. 1.15) — transitivity of inflation
theorem inf_trans (n : ℕ) :
    inf (A.quotientToInvariants H) (quotOfQuot H F) n ≫ inf A H n
      = groupCohomology.map (QuotientGroup.quotientQuotientEquivQuotient H F h).symm.toMonoidHom
          (infTransCoeffIso A H F h).hom n ≫ inf A F n := by
  -- Group-hom compatibility: `mk'(F/H) ∘ mk' H = e.symm ∘ mk' F`.
  have hf : (QuotientGroup.mk' (quotOfQuot H F)).comp (QuotientGroup.mk' H)
      = (QuotientGroup.quotientQuotientEquivQuotient H F h).symm.toMonoidHom.comp
        (QuotientGroup.mk' F) := by
    rw [← infTransEquiv_comp_mk'_mk' H F h]
    ext x
    simp
  -- Fold both composites into single `groupCohomology.map`s, then match them up.
  rw [inf, inf, inf, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  exact map_hom_congr hf _ _ (by ext x; rfl) n

end InfTransitivity

section CoinfTransitivity

/-! ## Coinvariants third-isomorphism coefficient identification

The homology-level coinflation-composition helper (`profinite-cohom-3-4-3-3-1-2`)
transports the two-step coinflation output `groupHomology ((A_W)_{V/W}) n`
(over `(G/W)/(V/W)`) across `QuotientGroup.quotientQuotientEquivQuotient W V h : (G/W)/(V/W) ≃* G/V`
and a
*coefficient* identification `(A_W)_{V/W} ≅ A_V`. This is the coinvariants
analogue of `infTransCoeffIso` above (which only exists for *invariants*).

On underlying vectors the identification `A_V ≃ (A_W)_{V/W}` is
`x ↦ mk_{V/W} (mk_W x)`, with inverse the descent of the `W`-lift
`A_W → A_V` through the `V/W`-coinvariants (both well defined since `W ≤ V`). -/

variable (A : Rep k G) (W V : Subgroup G) [W.Normal] [V.Normal] (h : W ≤ V)

/-- Pushforward of a `W`-coinvariant class along a group element `g`, computed
via the `G ⧸ W`-action on `A_W = A.quotientToCoinvariants W`. -/
-- blueprint.tex foundations:inf (Def. 1.15)
lemma quotientToCoinvariants_mk_apply (g : G) (x : A.V) :
    (A.quotientToCoinvariants W).ρ (QuotientGroup.mk' W g)
        (Coinvariants.mk (A.ρ.comp W.subtype) x)
      = Coinvariants.mk (A.ρ.comp W.subtype) (A.ρ g x) := by
  simp [Rep.quotientToCoinvariants, Rep.toCoinvariants, Rep.ofQuotient,
    Representation.ofQuotient_coe_apply, Representation.toCoinvariants_mk,
    QuotientGroup.mk'_apply]

/-- The forward coefficient map `A_V → (A_W)_{V/W}`, `x ↦ mk_{V/W} (mk_W x)`.
Well defined on `A_V` since for `v ∈ V`, `mk_W (ρ v x)` is the `V/W`-action of
`v̄` on `mk_W x`, killed in the `V/W`-coinvariants. -/
-- blueprint.tex foundations:inf (Def. 1.15) — coefficient forward map
noncomputable def infCoinvForward :
    Coinvariants (A.ρ.comp V.subtype) →ₗ[k]
      Coinvariants ((A.quotientToCoinvariants W).ρ.comp (quotOfQuot W V).subtype) :=
  Coinvariants.lift (A.ρ.comp V.subtype)
    (Coinvariants.mk _ ∘ₗ Coinvariants.mk (A.ρ.comp W.subtype))
    (fun v => by
      refine LinearMap.ext fun x => ?_
      change Coinvariants.mk _ (Coinvariants.mk (A.ρ.comp W.subtype) (A.ρ v.1 x))
        = Coinvariants.mk _ (Coinvariants.mk (A.ρ.comp W.subtype) x)
      have hmem : (QuotientGroup.mk' W v.1) ∈ quotOfQuot W V :=
        Subgroup.mem_map_of_mem _ v.2
      rw [← quotientToCoinvariants_mk_apply A W v.1 x]
      exact Coinvariants.mk_self_apply
        ((A.quotientToCoinvariants W).ρ.comp (quotOfQuot W V).subtype)
        ⟨QuotientGroup.mk' W v.1, hmem⟩ _)

/-- The `W`-lift `A_W → A_V`, `mk_W x ↦ mk_V x`. Well defined since `W ≤ V`. -/
-- blueprint.tex foundations:inf (Def. 1.15)
noncomputable def infCoinvWLift :
    Coinvariants (A.ρ.comp W.subtype) →ₗ[k] Coinvariants (A.ρ.comp V.subtype) :=
  Coinvariants.lift (A.ρ.comp W.subtype) (Coinvariants.mk (A.ρ.comp V.subtype))
    (fun w => by
      refine LinearMap.ext fun x => ?_
      change Coinvariants.mk (A.ρ.comp V.subtype) (A.ρ w.1 x)
        = Coinvariants.mk (A.ρ.comp V.subtype) x
      exact Coinvariants.mk_self_apply (A.ρ.comp V.subtype) ⟨w.1, h w.2⟩ x)

/-- The inverse coefficient map `(A_W)_{V/W} → A_V`, descent of `infCoinvWLift`
through the `V/W`-coinvariants. Well defined since `infCoinvWLift` is invariant
under the `V/W`-action. -/
-- blueprint.tex foundations:inf (Def. 1.15) — coefficient inverse map
noncomputable def infCoinvInverse :
    Coinvariants ((A.quotientToCoinvariants W).ρ.comp (quotOfQuot W V).subtype) →ₗ[k]
      Coinvariants (A.ρ.comp V.subtype) :=
  Coinvariants.lift ((A.quotientToCoinvariants W).ρ.comp (quotOfQuot W V).subtype)
    (infCoinvWLift A W V h)
    (fun s => by
      refine LinearMap.ext fun y => ?_
      refine Coinvariants.induction_on y fun x => ?_
      obtain ⟨v, hvV, hv⟩ := s.2
      change infCoinvWLift A W V h
            ((A.quotientToCoinvariants W).ρ (s : G ⧸ W)
              (Coinvariants.mk (A.ρ.comp W.subtype) x))
          = infCoinvWLift A W V h (Coinvariants.mk (A.ρ.comp W.subtype) x)
      rw [← hv, quotientToCoinvariants_mk_apply A W v x]
      change Coinvariants.mk (A.ρ.comp V.subtype) (A.ρ v x)
        = Coinvariants.mk (A.ρ.comp V.subtype) x
      exact Coinvariants.mk_self_apply (A.ρ.comp V.subtype) ⟨v, hvV⟩ x)

omit [V.Normal] in
@[simp]
lemma infCoinvForward_mk (x : A.V) :
    infCoinvForward A W V (Coinvariants.mk (A.ρ.comp V.subtype) x)
      = Coinvariants.mk _ (Coinvariants.mk (A.ρ.comp W.subtype) x) := rfl

omit [V.Normal] in
@[simp]
lemma infCoinvInverse_mk_mk (x : A.V) :
    infCoinvInverse A W V h
        (Coinvariants.mk _ (Coinvariants.mk (A.ρ.comp W.subtype) x))
      = Coinvariants.mk (A.ρ.comp V.subtype) x := rfl

/-- The coefficient linear identification `A_V ≃ₗ (A_W)_{V/W}`, the coinvariants
analogue of `infTransCoeffLinearEquiv`. Forward: `x ↦ mk_{V/W} (mk_W x)`. -/
-- blueprint.tex foundations:inf (Def. 1.15) — coefficient linear identification
noncomputable def infCoinvCoeffLinearEquiv :
    Coinvariants (A.ρ.comp V.subtype) ≃ₗ[k]
      Coinvariants ((A.quotientToCoinvariants W).ρ.comp (quotOfQuot W V).subtype) where
  toFun := infCoinvForward A W V
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := infCoinvInverse A W V h
  left_inv z := by
    refine Coinvariants.induction_on z fun x => ?_
    rfl
  right_inv y := by
    refine Coinvariants.induction_on y fun yw => ?_
    refine Coinvariants.induction_on yw fun x => ?_
    rfl

omit [V.Normal] in
@[simp]
lemma infCoinvCoeffLinearEquiv_apply (z : Coinvariants (A.ρ.comp V.subtype)) :
    infCoinvCoeffLinearEquiv A W V h z = infCoinvForward A W V z := rfl

omit [V.Normal] in
@[simp]
lemma infCoinvCoeffLinearEquiv_symm_apply
    (y : Coinvariants ((A.quotientToCoinvariants W).ρ.comp (quotOfQuot W V).subtype)) :
    (infCoinvCoeffLinearEquiv A W V h).symm y = infCoinvInverse A W V h y := rfl

-- blueprint.tex foundations:inf (Def. 1.15) — coefficient Rep iso (coinvariants).
-- The two nested `quotientToCoinvariants` layers and the third-isomorphism iso
-- make instance search and defeq checking heavy, so we raise the heartbeat
-- limits for this single equivariance proof (as `infTransCoeffIso` does).
-- Direction note: we build `res e.toMonoidHom (A_V) ≅ (A_W)_{V/W}` with
-- `e = QuotientGroup.quotientQuotientEquivQuotient W V h`, matching the `φ : res e.toMonoidHom B ≅
-- A`
-- convention of `groupHomologyIsoOfCompatiblePair` used by the consumer
-- `coinflationHomology_comp` (`profinite-cohom-3-4-3-3-1-2`). The opposite
-- orientation is `(infCoinvCoeffIso …).symm`.
set_option synthInstance.maxHeartbeats 800000 in
-- maxHeartbeats override retired (hygiene-heartbeats-27-3): builds green at the
-- 200000 default; only the synthInstance override (out of scope) is retained.
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient identification as an isomorphism of `(G/W)/(V/W)`-representations:
`res e.toMonoidHom (A_V) ≅ (A_W)_{V/W}`, where `e = QuotientGroup.quotientQuotientEquivQuotient W V
h`. Its
underlying linear map is `infCoinvCoeffLinearEquiv`. Coinvariants analogue of
`infTransCoeffIso`. -/
noncomputable def infCoinvCoeffIso :
    Rep.res (QuotientGroup.quotientQuotientEquivQuotient W V h).toMonoidHom
      (A.quotientToCoinvariants V) ≅
      (A.quotientToCoinvariants W).quotientToCoinvariants (quotOfQuot W V) :=
  Rep.mkIso <| Representation.Equiv.mk (infCoinvCoeffLinearEquiv A W V h) <| by
    intro g
    refine QuotientGroup.induction_on g fun b => ?_
    refine QuotientGroup.induction_on b fun a => ?_
    refine LinearMap.ext fun z => ?_
    refine Coinvariants.induction_on z fun x => ?_
    have he : (QuotientGroup.quotientQuotientEquivQuotient W V h)
        ((QuotientGroup.mk' W a : G ⧸ W) : (G ⧸ W) ⧸ quotOfQuot W V)
        = (QuotientGroup.mk' V a : G ⧸ V) := by
      simp [QuotientGroup.quotientQuotientEquivQuotient,
        QuotientGroup.quotientQuotientEquivQuotient,
        QuotientGroup.mk'_apply]
    -- LHS: forward of the `A_V`-action; RHS: the `V/W`-action of the forward.
    change infCoinvForward A W V
          ((A.quotientToCoinvariants V).ρ
            ((QuotientGroup.quotientQuotientEquivQuotient W V h)
              ((QuotientGroup.mk' W a : G ⧸ W) : (G ⧸ W) ⧸ quotOfQuot W V))
            (Coinvariants.mk (A.ρ.comp V.subtype) x))
        = ((A.quotientToCoinvariants W).quotientToCoinvariants (quotOfQuot W V)).ρ
            ((QuotientGroup.mk' W a : G ⧸ W) : (G ⧸ W) ⧸ quotOfQuot W V)
            (infCoinvForward A W V (Coinvariants.mk (A.ρ.comp V.subtype) x))
    rw [he, quotientToCoinvariants_mk_apply A V a x, infCoinvForward_mk,
      infCoinvForward_mk]
    -- Both sides are `mk_{V/W} (mk_W (ρ a x))`.
    rw [show ((A.quotientToCoinvariants W).quotientToCoinvariants (quotOfQuot W V)).ρ
          ((QuotientGroup.mk' W a : G ⧸ W) : (G ⧸ W) ⧸ quotOfQuot W V)
        = _ from rfl]
    simp only [Rep.quotientToCoinvariants, Rep.toCoinvariants, Rep.ofQuotient,
      Representation.ofQuotient_coe_apply, Representation.toCoinvariants_mk,
      QuotientGroup.mk'_apply]

end CoinfTransitivity

/-! ## Identifications for the `res∘inf` change-compat clause (`foundations:change-compat`)

For a closed normal `V ◁ G` and `V ⊆ U ⊆ G` we record the two identifications
needed to *state* clause (3) of `foundations:change-compat`
(blueprint.tex:1023) faithfully:

* a **group** identification of the abstract quotient `U ⧸ V.subgroupOf U`
  (the source group of `inf^{U/V}_U`) with the subgroup `U/V = quotOfQuot V U`
  of `G/V` (the target group of `res^{G/V}_{U/V}`);
* a **coefficient** identification of `(A^V)|_{U/V}` with `(A|_U)^V`.

These are the subgroup-analogues of `QuotientGroup.quotientQuotientEquivQuotient` /
`infTransCoeffIso` above:
there `H ≤ F` are *both* normal and one uses Noether's third isomorphism
theorem; here only `V` is normal and `U` is an arbitrary intermediate subgroup,
so the group identification is Noether's *first* isomorphism theorem for
`(mk' V) ∘ U.subtype : U →* G/V`. -/

section ResInfCompat

variable (A : Rep k G) (V U : Subgroup G) [V.Normal] (hVU : V ≤ U)

/-- The homomorphism `U →* G/V`, `u ↦ [u]`, i.e. `(mk' V) ∘ U.subtype`. Its
first-isomorphism data (kernel `V.subgroupOf U`, range `quotOfQuot V U`)
identifies `U ⧸ V.subgroupOf U` with `U/V = quotOfQuot V U`. -/
-- blueprint.tex foundations:change-compat (Prop.) — the map `U →* G/V`
abbrev quotSubgroupHom : U →* G ⧸ V := (QuotientGroup.mk' V).comp U.subtype

/-- The kernel of `U →* G/V` is `V.subgroupOf U`. -/
-- blueprint.tex foundations:change-compat (Prop.) — kernel identification
theorem quotSubgroupHom_ker : (quotSubgroupHom V U).ker = V.subgroupOf U := by
  ext u
  simp only [quotSubgroupHom, MonoidHom.mem_ker, MonoidHom.comp_apply,
    Subgroup.coe_subtype, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf]

/-- The range of `U →* G/V` is `quotOfQuot V U = U/V`. -/
-- blueprint.tex foundations:change-compat (Prop.) — range identification
theorem quotSubgroupHom_range : (quotSubgroupHom V U).range = quotOfQuot V U := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact Subgroup.mem_map_of_mem _ u.2
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩

/-- **Group identification** (Noether's first isomorphism theorem): the source
group `U ⧸ V.subgroupOf U` of `inf^{U/V}_U` is canonically isomorphic to the
subgroup `U/V = quotOfQuot V U ⊆ G/V`. This is the subgroup-analogue of
`QuotientGroup.quotientQuotientEquivQuotient`. -/
-- blueprint.tex foundations:change-compat (Prop.) — group identification U/V ≅ quotOfQuot V U
noncomputable def quotEquivQuotOfQuot : U ⧸ V.subgroupOf U ≃* ↥(quotOfQuot V U) :=
  (QuotientGroup.quotientMulEquivOfEq (quotSubgroupHom_ker V U).symm).trans
    ((QuotientGroup.quotientKerEquivRange (quotSubgroupHom V U)).trans
      (MulEquiv.subgroupCongr (quotSubgroupHom_range V U)))

/-- The group iso sends `[u]` to the class of `u` in `G/V` (on underlying
elements of `G/V`). -/
-- blueprint.tex foundations:change-compat (Prop.) — value of the group identification
@[simp]
theorem quotEquivQuotOfQuot_coe_mk (u : U) :
    ((quotEquivQuotOfQuot V U (QuotientGroup.mk u) : ↥(quotOfQuot V U)) : G ⧸ V)
      = ((u : G) : G ⧸ V) := rfl

/-- Quotient-map compatibility (analogue of `infTransEquiv_comp_mk'_mk'`):
`(quotOfQuot V U).subtype ∘ e ∘ mk'(V.subgroupOf U) = (mk' V) ∘ U.subtype`. -/
-- blueprint.tex foundations:change-compat (Prop.) — quotient-map compatibility
theorem quotEquivQuotOfQuot_comp :
    (quotOfQuot V U).subtype.comp
        ((quotEquivQuotOfQuot V U).toMonoidHom.comp
          (QuotientGroup.mk' (V.subgroupOf U)))
      = (QuotientGroup.mk' V).comp U.subtype := by
  ext u
  exact quotEquivQuotOfQuot_coe_mk V U u

/-! ### Coefficient identification `(A^V)|_{U/V} ≅ (A|_U)^V` -/

omit [V.Normal] in
/-- An element of `A^V` (fixed by all of `V`), viewed inside `A`, is fixed by
`V.subgroupOf U` acting through `A|_U`; i.e. it lies in `(A|_U)^V`. -/
-- blueprint.tex foundations:change-compat (Prop.) — coefficient submodule (⊆)
lemma mem_invariants_subgroupOf_of_mem_invariants_V
    (x : Representation.invariants (A.ρ.comp V.subtype)) :
    (x.1 : A) ∈ Representation.invariants
      ((Rep.res U.subtype A).ρ.comp (V.subgroupOf U).subtype) := by
  intro s
  have hx := x.2 ⟨((s.1 : U) : G), Subgroup.mem_subgroupOf.mp s.2⟩
  simpa [Rep.res_obj_ρ] using hx

-- blueprint.tex foundations:change-compat (Prop.) — coefficient submodule (⊇)
omit [V.Normal] in
include hVU in
/-- Conversely, an element of `(A|_U)^V` (fixed by `V.subgroupOf U`), viewed
inside `A`, is fixed by all of `V`; i.e. it lies in `A^V`. Uses `V ≤ U`. -/
lemma mem_invariants_V_of_mem_invariants_subgroupOf
    (y : Representation.invariants
      ((Rep.res U.subtype A).ρ.comp (V.subgroupOf U).subtype)) :
    (y.1 : A) ∈ Representation.invariants (A.ρ.comp V.subtype) := by
  intro v
  have hy := y.2 ⟨⟨(v : G), hVU v.2⟩, Subgroup.mem_subgroupOf.mpr v.2⟩
  simpa [Rep.res_obj_ρ] using hy

omit [V.Normal] in
/-- The coefficient linear identification `(A^V)|_{U/V} ≃ₗ (A|_U)^V`, given on
underlying vectors of `A` by the identity. Subgroup-analogue of
`infTransCoeffLinearEquiv`. -/
-- blueprint.tex foundations:change-compat (Prop.) — coefficient linear identification
noncomputable def resInfCoeffLinearEquiv :
    (Representation.invariants (A.ρ.comp V.subtype)) ≃ₗ[k]
      (Representation.invariants
        ((Rep.res U.subtype A).ρ.comp (V.subgroupOf U).subtype)) where
  toFun x := ⟨x.1, mem_invariants_subgroupOf_of_mem_invariants_V A V U x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.1, mem_invariants_V_of_mem_invariants_subgroupOf A V U hVU y⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- blueprint.tex foundations:change-compat (Prop.) — coefficient Rep iso.
-- As with `infTransCoeffIso`, the nested `res`/`quotientToInvariants` layers make
-- instance search and defeq checking heavy, so we raise the heartbeat limits for
-- this single equivariance proof.
set_option synthInstance.maxHeartbeats 800000 in
-- see the comment above: heavy defeq/instance search in this equivariance proof.
-- maxHeartbeats override retired (hygiene-heartbeats-27-3): builds green at the
-- 200000 default; only the synthInstance override (out of scope) is retained.
/-- **Coefficient identification** as an isomorphism of `U ⧸ V.subgroupOf U`-
representations: `(A^V)|_{U/V} ≅ (A|_U)^V`, where the left side is pulled back
along the group iso `e = quotEquivQuotOfQuot`. Its underlying linear map is
`resInfCoeffLinearEquiv`, i.e. the identity on underlying vectors of `A`.
Subgroup-analogue of `infTransCoeffIso`. -/
noncomputable def resInfCoeffIso :
    Rep.res (quotEquivQuotOfQuot V U).toMonoidHom
        (Rep.res (quotOfQuot V U).subtype (A.quotientToInvariants V)) ≅
      (Rep.res U.subtype A).quotientToInvariants (V.subgroupOf U) :=
  Rep.mkIso <| Representation.Equiv.mk (resInfCoeffLinearEquiv A V U hVU) <| by
    intro g
    refine QuotientGroup.induction_on g fun u => ?_
    ext x
    -- On underlying vectors both actions are `A.ρ ↑u`: the group iso sends `[u]`
    -- to the class of `u` (`quotEquivQuotOfQuot_coe_mk`, defeq) and the
    -- coefficient identity is `resInfCoeffLinearEquiv` (identity on vectors), so
    -- the intertwining square closes definitionally.
    rfl

end ResInfCompat

/-! ## Conjugation (`foundations:conj`) — the map and its composition laws

For `σ ∈ G`, a subgroup `H ⊆ G` and coefficients coming from a `G`-representation
`A : Rep k G`, conjugation is the contravariant change-of-group map
`σ_* : Hⁿ(H, A|_H) → Hⁿ(σHσ⁻¹, A|_(σHσ⁻¹))` induced by the compatible pair
consisting of the group homomorphism `σHσ⁻¹ →* H`, `τ' ↦ σ⁻¹τ'σ` (opposite to the
map on cohomology, as contravariant functoriality requires), paired with the
coefficient map `a ↦ σ·a`. On inhomogeneous cochains this is
`(σ_* x)(τ₁,…,τₙ) = σ · x(σ⁻¹τ₁σ,…,σ⁻¹τₙσ)`.

The conjugate subgroup `σHσ⁻¹` is `H.map (MulAut.conj σ)` (`MulAut.conj σ x = σxσ⁻¹`),
and the group homomorphism `τ' ↦ σ⁻¹τ'σ` is
`((MulAut.conj σ).subgroupMap H).symm.toMonoidHom : σHσ⁻¹ →* H`.

The triviality statement of `foundations:conj` (a normal `H` acts trivially, and
`σ_* = id` on `Hⁿ(G, A)`) is proved by dimension shifting and lives in the sibling
task `foundations-7-1-2`.
-/

variable (A : Rep k G) (H : Subgroup G) (σ : G)

/-- The conjugate subgroup `σHσ⁻¹`, as `H.map (MulAut.conj σ)`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
abbrev conjSubgroup : Subgroup G := H.map (MulAut.conj σ : G →* G)

/-- The group homomorphism `σHσ⁻¹ →* H`, `τ' ↦ σ⁻¹τ'σ`, underlying conjugation
(in the direction opposite to the induced map on cohomology). It is the inverse of
the conjugation isomorphism `H ≃* σHσ⁻¹` (`MulEquiv.subgroupMap`). -/
-- blueprint.tex foundations:conj (Prop. 1.18)
noncomputable abbrev conjHom : conjSubgroup H σ →* H :=
  ((MulAut.conj σ).subgroupMap H).symm.toMonoidHom

@[simp]
theorem coe_conjHom_apply (τ' : conjSubgroup H σ) :
    (conjHom H σ τ' : G) = σ⁻¹ * (τ' : G) * σ := by
  simp [conjHom, MulEquiv.subgroupMap_symm_apply, MulAut.conj_symm_apply]

/-- The coefficient morphism `a ↦ σ·a`, packaged as a morphism of
`σHσ⁻¹`-representations `Rep.res (conjHom H σ) (A|_H) ⟶ A|_(σHσ⁻¹)`.

Equivariance is `ρ(σ)·ρ(σ⁻¹τ'σ) = ρ(τ'σ) = ρ(τ')·ρ(σ)` for `τ' ∈ σHσ⁻¹`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
noncomputable def conjCoeff :
    Rep.res (conjHom H σ) (Rep.res H.subtype A) ⟶
      Rep.res (conjSubgroup H σ).subtype A :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (A.ρ σ) <| by
    intro τ' v
    simp only [MonoidHom.comp_apply]
    rw [show H.subtype (conjHom H σ τ') = σ⁻¹ * (τ' : G) * σ from by simp,
      ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    congr 2
    simp only [Subgroup.coe_subtype]
    group

/-- Conjugation `σ_* : Hⁿ(H, A|_H) → Hⁿ(σHσ⁻¹, A|_(σHσ⁻¹))`, the contravariant
change-of-group map induced by the compatible pair `(conjHom H σ, conjCoeff A H σ)`.

Thin wrapper over `groupCohomology.map`. On inhomogeneous cochains it is
`(σ_* x)(τ₁,…,τₙ) = σ · x(σ⁻¹τ₁σ,…,σ⁻¹τₙσ)`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
noncomputable abbrev conj (n : ℕ) :
    groupCohomology (Rep.res H.subtype A) n ⟶
      groupCohomology (Rep.res (conjSubgroup H σ).subtype A) n :=
  groupCohomology.map (conjHom H σ) (conjCoeff A H σ) n

/-! ### Composition laws for conjugation (`foundations:conj`, Prop. 1.18)

The two composition laws `1_* = id` and `(στ)_* = σ_* ∘ τ_*` require *type
transport*: both sides of each law land in cohomology over `↥(conjSubgroup …)`,
and the relevant subgroups are only propositionally (not definitionally) equal, so
the equalities are stated up to an explicit `eqToHom`. The underlying engine is
`groupCohomology.map_id` / `groupCohomology.map_comp`. -/

/-- Conjugation by `1` fixes every subgroup: `1·H·1⁻¹ = H`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
theorem conjSubgroup_one (H : Subgroup G) : conjSubgroup H 1 = H := by
  rw [conjSubgroup, map_one]
  rw [show ((1 : MulAut G) : G →* G) = MonoidHom.id G from rfl, Subgroup.map_id]

/-- Composing conjugation subgroups: `σ(τHτ⁻¹)σ⁻¹ = (στ)H(στ)⁻¹`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
theorem conjSubgroup_conjSubgroup (H : Subgroup G) (σ τ : G) :
    conjSubgroup (conjSubgroup H τ) σ = conjSubgroup H (σ * τ) := by
  simp only [conjSubgroup, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj]
  group

/-- At `σ = 1` the conjugation homomorphism `conjHom H 1 : σHσ⁻¹ →* H` is the
inclusion `H = 1·H·1⁻¹ ↪ H` (as `1⁻¹·τ'·1 = τ'`). -/
theorem conjHom_one (H : Subgroup G) :
    conjHom H 1 = Subgroup.inclusion (conjSubgroup_one H).le := by
  ext τ'; rw [coe_conjHom_apply]; simp

/-- Composing the conjugation homomorphisms: `τ' ↦ τ⁻¹(σ⁻¹τ'σ)τ = (στ)⁻¹τ'(στ)`,
so the composite factors through `conjHom H (σ*τ)` and the subgroup inclusion. -/
theorem conjHom_comp (H : Subgroup G) (σ τ : G) :
    (conjHom H τ).comp (conjHom (conjSubgroup H τ) σ)
      = (conjHom H (σ * τ)).comp (Subgroup.inclusion (conjSubgroup_conjSubgroup H σ τ).le) := by
  ext τ''
  simp only [MonoidHom.comp_apply, coe_conjHom_apply, Subgroup.coe_inclusion]
  group

/-- The cohomology map induced by the inclusion of two *equal* subgroups (paired
with the canonical coefficient identification) is the corresponding `eqToHom`. -/
theorem map_inclusion_eqToHom {K₁ K₂ : Subgroup G} (h : K₁ = K₂) (A : Rep k G) (n : ℕ) :
    groupCohomology.map (Subgroup.inclusion h.le)
        (eqToHom (by subst h; rfl) :
          Rep.res (Subgroup.inclusion h.le) (Rep.res K₂.subtype A) ⟶ Rep.res K₁.subtype A) n
      = eqToHom (by subst h; rfl) := by
  subst h
  refine Eq.trans (groupCohomology.map_congr (A := Rep.res K₁.subtype A)
    (B := Rep.res K₁.subtype A) (g := MonoidHom.id _)
    (ψ := 𝟙 (Rep.res K₁.subtype A)) ?_ ?_ n) ?_
  · ext x; rfl
  · rfl
  · simp

/-- Underlying-map computation: an `eqToHom` of representations acts as the
identity (up to `HEq`) on carriers. -/
theorem hom_eqToHom_apply {X Y : Rep k G} (h : X = Y) (x : X) :
    (Hom.hom (eqToHom h)).toLinearMap x ≍ x := by
  subst h; simp

/-- Transporting a compatible coefficient morphism along an equality of the
underlying group homomorphisms is conjugation by an `eqToHom`. -/
theorem res_transport {G' H' : Type u} [Group G'] [Group H'] {f f' : G' →* H'}
    {A' : Rep k H'} {B' : Rep k G'} (h : f = f') (φ : Rep.res f A' ⟶ B') :
    h ▸ φ = eqToHom (by rw [h]) ≫ φ := by
  subst h; simp

/-- An `eqToHom` between two restrictions of the same representation along equal
group homomorphisms acts as the identity on carriers. -/
theorem hom_eqToHom_res_apply {G' H' : Type u} [Group G'] [Group H']
    {A' : Rep k H'} {f g : G' →* H'} (h : Rep.res f A' = Rep.res g A') (x : Rep.res f A') :
    (Hom.hom (eqToHom h)) x = x :=
  eq_of_heq (hom_eqToHom_apply h x)

/-- The coefficient `eqToHom` produced by `map_inclusion_eqToHom` acts as the
identity on carriers. -/
theorem hom_eqToHom_incl_apply {K₁ K₂ : Subgroup G} (h : K₁ = K₂) (A : Rep k G)
    (x : Rep.res (Subgroup.inclusion h.le) (Rep.res K₂.subtype A)) :
    (Hom.hom (eqToHom (show Rep.res (Subgroup.inclusion h.le) (Rep.res K₂.subtype A)
        = Rep.res K₁.subtype A by subst h; rfl))) x = x := by
  subst h; exact eq_of_heq (hom_eqToHom_apply _ x)

/-- At `σ = 1` the restricted representations agree: `A|_H` viewed via `conjHom H 1`
equals `A|_(1·H·1⁻¹)`. -/
theorem res_eq_one (A : Rep k G) (H : Subgroup G) :
    Rep.res (conjHom H 1) (Rep.res H.subtype A) = Rep.res (conjSubgroup H 1).subtype A := by
  rw [conjHom_one]; rfl

/-- At `σ = 1` the conjugation coefficient morphism `a ↦ 1·a` is the identity
(up to the `eqToHom` coming from `res_eq_one`). -/
theorem conjCoeff_one (A : Rep k G) (H : Subgroup G) :
    conjCoeff A H 1 = eqToHom (res_eq_one A H) := by
  ext x
  simp only [conjCoeff, LinearMap.intertwiningMap_of_isIntertwiningMap, map_one]
  exact (eq_of_heq (hom_eqToHom_apply (res_eq_one A H) x)).symm

/-- **Identity law** `1_* = id` for conjugation, transported along the subgroup
identity `conjSubgroup H 1 = H`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
theorem conj_one (A : Rep k G) (H : Subgroup G) (n : ℕ) :
    conj A H 1 n = eqToHom (by rw [conjSubgroup_one]) := by
  rw [conj, groupCohomology.congr (conjHom_one H) (fun f φ => groupCohomology.map f φ n)]
  rw [← map_inclusion_eqToHom (conjSubgroup_one H) A n]
  congr 1
  rw [res_transport, conjCoeff_one, eqToHom_trans]

set_option maxHeartbeats 1600000 in
-- heavy `whnf` on the three-fold conjugation-transport composite; measured >200000
/-- **Composition law** `(στ)_* = σ_* ∘ τ_*` for conjugation, transported along
the subgroup identity `σ(τHτ⁻¹)σ⁻¹ = (στ)H(στ)⁻¹`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
theorem conj_mul (A : Rep k G) (H : Subgroup G) (σ τ : G) (n : ℕ) :
    conj A H τ n ≫ conj A (conjSubgroup H τ) σ n
      = conj A H (σ * τ) n ≫ eqToHom (by rw [conjSubgroup_conjSubgroup]) := by
  rw [conj, conj, conj, ← groupCohomology.map_comp,
    ← map_inclusion_eqToHom (conjSubgroup_conjSubgroup H σ τ) A n, ← groupCohomology.map_comp,
    groupCohomology.congr (conjHom_comp H σ τ) (fun f φ => groupCohomology.map f φ n)]
  congr 1
  rw [res_transport]
  ext x
  simp only [MulEquiv.toMonoidHom_eq_coe, res_obj_ρ, conjCoeff,
    ConcreteCategory.hom_ofHom, Rep.hom_comp, IntertwiningMap.comp_toLinearMap,
    LinearMap.coe_comp, IntertwiningMap.coe_toLinearMap, Function.comp_apply, map_mul,
    ]
  erw [hom_eqToHom_res_apply, hom_eqToHom_incl_apply]
  -- `resFunctor.map` is now the named `Rep.resMap`, so the composite no longer closes by `rfl`;
  -- `Rep.resMap_hom_apply` (new upstream `@[simp]` lemma) sends it back to `A.ρ σ (A.ρ τ x)`.
  · -- `resMap` leaves the underlying map alone; both sides are `A.ρ σ (A.ρ τ x)`.
    change (A.ρ σ) ((A.ρ τ) x) = (A.ρ σ * A.ρ τ) x
    rw [Module.End.mul_apply]
  -- side goal left by the `hom_eqToHom_incl_apply` rewrite: the subgroup equality itself
  · exact conjSubgroup_conjSubgroup H σ τ

/-! ### Conjugation is an isomorphism on cohomology (`foundations:conj`, Prop. 1.18)

The conjugation map `σ_*` is an **isomorphism** `Hⁿ(H, A|_H) ≅ Hⁿ(σHσ⁻¹, A|_(σHσ⁻¹))`,
with inverse conjugation by `σ⁻¹`. The proof is purely formal from the composition
laws `conj_one`/`conj_mul`: conjugation by `σ` followed by conjugation by `σ⁻¹`
lands back on `H` (as `σ⁻¹(σHσ⁻¹)σ = H`) and equals the identity transport. This is
needed downstream by Sylow-conjugacy arguments (e.g. `triviality-2-2`), which use
that cohomological vanishing is invariant under conjugating the subgroup. -/

/-- Conjugating `σHσ⁻¹` back by `σ⁻¹` recovers `H`: `σ⁻¹(σHσ⁻¹)σ = H`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
theorem conjSubgroup_conj_inv (H : Subgroup G) (σ : G) :
    conjSubgroup (conjSubgroup H σ) σ⁻¹ = H := by
  rw [conjSubgroup_conjSubgroup, inv_mul_cancel, conjSubgroup_one]

/-- Conjugation by `σ` followed by conjugation by `σ⁻¹` is the identity transport
`Hⁿ(H) ≅ Hⁿ(σ⁻¹(σHσ⁻¹)σ) = Hⁿ(H)`. This is `conj_mul` at `σ⁻¹ * σ = 1` combined
with the identity law `conj_one`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
theorem conj_eq_eqToHom_of_eq_one (A : Rep k G) (H : Subgroup G) {t : G} (ht : t = 1) (n : ℕ)
    (p : groupCohomology (Rep.res H.subtype A) n
      = groupCohomology (Rep.res (conjSubgroup H t).subtype A) n) :
    conj A H t n = eqToHom p := by
  subst ht; rw [conj_one]

theorem conj_conj_inv (A : Rep k G) (H : Subgroup G) (σ : G) (n : ℕ) :
    conj A H σ n ≫ conj A (conjSubgroup H σ) σ⁻¹ n
      = eqToHom (by rw [conjSubgroup_conj_inv]) := by
  rw [conj_mul A H σ⁻¹ σ n,
    conj_eq_eqToHom_of_eq_one A H (inv_mul_cancel σ) n (by rw [inv_mul_cancel, conjSubgroup_one]),
    eqToHom_trans]

/-- **Conjugation is an isomorphism on cohomology** (blueprint.tex `foundations:conj`,
Prop. 1.18): `σ_* : Hⁿ(H, A|_H) → Hⁿ(σHσ⁻¹, A|_(σHσ⁻¹))` is invertible, its inverse
being conjugation by `σ⁻¹`. Formal consequence of the composition laws. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
instance isIso_conj (A : Rep k G) (H : Subgroup G) (σ : G) (n : ℕ) :
    IsIso (conj A H σ n) := by
  set f := conj A H σ n with hf
  set g := conj A (conjSubgroup H σ) σ⁻¹ n with hg
  set g' := conj A (conjSubgroup (conjSubgroup H σ) σ⁻¹) σ⁻¹⁻¹ n with hg'
  have h1 : f ≫ g = _ := conj_conj_inv A H σ n
  have h2 : g ≫ g' = _ := conj_conj_inv A (conjSubgroup H σ) σ⁻¹ n
  have hfg : IsIso (f ≫ g) := by rw [h1]; infer_instance
  have hgg : IsIso (g ≫ g') := by rw [h2]; infer_instance
  have : IsSplitEpi g :=
    IsSplitEpi.mk' ⟨inv (f ≫ g) ≫ f, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  have : IsSplitMono g :=
    IsSplitMono.mk' ⟨g' ≫ inv (g ≫ g'), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have : Mono g := inferInstance
  have : IsIso g := isIso_of_mono_of_isSplitEpi g
  have hfe : f = (f ≫ g) ≫ inv g := by
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hfe]; infer_instance

/-- **Cohomological vanishing is conjugation-invariant** (used by `triviality-2-2`):
for a subgroup `K ⊆ G` and `σ : G`, `Hⁿ(K, A|_K)` vanishes iff `Hⁿ(σKσ⁻¹, A|_(σKσ⁻¹))`
vanishes, since conjugation by `σ` is an isomorphism between them. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
theorem isZero_cohomology_conjSubgroup_iff (A : Rep k G) (K : Subgroup G) (σ : G) (n : ℕ) :
    CategoryTheory.Limits.IsZero (groupCohomology (Rep.res K.subtype A) n) ↔
      CategoryTheory.Limits.IsZero (groupCohomology (Rep.res (conjSubgroup K σ).subtype A) n) := by
  constructor
  · intro h; exact h.of_iso (asIso (conj A K σ n)).symm
  · intro h; exact h.of_iso (asIso (conj A K σ n))

/-! ## Conjugation on quotient-group cohomology (`foundations:conj` / `foundations:inf`)

The `inf` half of clause (5) of `foundations:change-compat` (blueprint.tex:1023)
requires a conjugation map on the *inflation domain* `Hⁿ(G/H, Aᴴ)` — the source of
`inf A H n` — that makes the naturality square with `inf` and `conj` commute. This
mirrors the subgroup-cohomology conjugation `conj`/`conjHom`/`conjCoeff` above, but
with domain the quotient-group cohomology that `inf` acts on.

We develop the *whole-group* form `inf^{G/H}_G` (`H ⊴ G`). This is the faithful
reading of the blueprint square: the two-subgroup shape `inf^{U/V}_U` (with `V ⊴ G`,
`V ≤ U`, `U` open) is recovered as an *instance* of the whole-group construction with
`G := U` and `A := A|_U` (`Rep.res U.subtype A`), since inflation for the pair `V ⊴ U`
is literally the whole-group inflation of the `U`-representation `A|_U` along `V ⊴ U`.
No separate two-subgroup construction is therefore needed here. -/

section ConjQuot

variable (A : Rep k G) (H : Subgroup G) [H.Normal] (σ : G)

/-- The conjugate `σHσ⁻¹` of a normal subgroup is again normal: it is the image of
`H` under the surjective automorphism `MulAut.conj σ` (`Subgroup.Normal.map`). -/
-- blueprint.tex foundations:conj (Prop. 1.18)
instance conjSubgroup_normal : (conjSubgroup H σ).Normal :=
  ‹H.Normal›.map (MulAut.conj σ : G →* G) (MulAut.conj σ).surjective

/-- The quotient-group homomorphism `(G ⧸ σHσ⁻¹) →* (G ⧸ H)` covering `τ' ↦ σ⁻¹τ'σ`,
obtained by descending `MulAut.conj σ⁻¹` (which carries `σHσ⁻¹` into `H`) to quotients
via `QuotientGroup.map`. It is the quotient-level analogue of `conjHom`, in the
direction opposite to the induced map on cohomology (contravariant functoriality). -/
-- blueprint.tex foundations:conj (Prop. 1.18) / foundations:inf (Def. 1.15)
noncomputable def conjQuotHom : (G ⧸ conjSubgroup H σ) →* (G ⧸ H) :=
  QuotientGroup.map (conjSubgroup H σ) H (MulAut.conj σ⁻¹ : G →* G) <| by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := hx
    rw [Subgroup.mem_comap]
    have hcalc : (MulAut.conj σ⁻¹ : G →* G) ((MulAut.conj σ : G →* G) h) = h := by
      change σ⁻¹ * (σ * h * σ⁻¹) * σ⁻¹⁻¹ = h; group
    rw [hcalc]; exact hh

@[simp]
theorem conjQuotHom_coe (g : G) :
    conjQuotHom H σ (g : G ⧸ conjSubgroup H σ) = ((σ⁻¹ * g * σ : G) : G ⧸ H) := by
  rw [conjQuotHom, QuotientGroup.map_mk]
  congr 1
  change σ⁻¹ * g * σ⁻¹⁻¹ = σ⁻¹ * g * σ; group

omit [H.Normal] in
/-- `a ↦ σ·a` carries `Aᴴ` into `A^{σHσ⁻¹}`: if `a` is `H`-invariant then, for
`s = σhσ⁻¹ ∈ σHσ⁻¹`, `ρ(s)(σ·a) = ρ(σhσ⁻¹σ)a = ρ(σh)a = σ·(ρ(h)a) = σ·a`. -/
-- blueprint.tex foundations:conj (Prop. 1.18)
lemma conjQuot_smul_mem
    (x : Representation.invariants (A.ρ.comp H.subtype)) :
    A.ρ σ x.1 ∈ Representation.invariants (A.ρ.comp (conjSubgroup H σ).subtype) := by
  intro s
  obtain ⟨h, hh, hs⟩ := s.2
  have hx := x.2 ⟨h, hh⟩
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hx ⊢
  rw [← hs]
  change A.ρ (σ * h * σ⁻¹) (A.ρ σ x.1) = A.ρ σ x.1
  rw [← Module.End.mul_apply, ← map_mul,
    show σ * h * σ⁻¹ * σ = σ * h from by group, map_mul, Module.End.mul_apply, hx]

/-- The coefficient linear map `a ↦ σ·a` from `Aᴴ` to `A^{σHσ⁻¹}` (the quotient-level
analogue of the underlying map of `conjCoeff`). -/
-- blueprint.tex foundations:conj (Prop. 1.18)
noncomputable def conjQuotCoeffLinear :
    (Representation.invariants (A.ρ.comp H.subtype)) →ₗ[k]
      (Representation.invariants (A.ρ.comp (conjSubgroup H σ).subtype)) :=
  ((A.ρ σ).comp (Submodule.subtype _)).codRestrict _ (conjQuot_smul_mem A H σ)

omit [H.Normal] in
@[simp]
theorem conjQuotCoeffLinear_val
    (x : Representation.invariants (A.ρ.comp H.subtype)) :
    (conjQuotCoeffLinear A H σ x).1 = A.ρ σ x.1 := rfl

/-- The coefficient morphism of `(G ⧸ σHσ⁻¹)`-representations underlying quotient
conjugation: `Rep.res (conjQuotHom H σ) (Aᴴ over G/H) ⟶ (A^{σHσ⁻¹} over G/(σHσ⁻¹))`,
with underlying linear map `a ↦ σ·a` (`conjQuotCoeffLinear`).

Equivariance: for a representative `g`, `conjQuotHom (mk g) = mk (σ⁻¹gσ)`, and both
sides reduce (on underlying vectors of `A`) to `ρ(g)·ρ(σ) a = ρ(gσ) a = ρ(σ)·ρ(σ⁻¹gσ) a`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) / foundations:inf (Def. 1.15)
noncomputable def conjQuotCoeff :
    Rep.res (conjQuotHom H σ) (A.quotientToInvariants H) ⟶
      A.quotientToInvariants (conjSubgroup H σ) :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (conjQuotCoeffLinear A H σ) <| by
    intro g v
    refine QuotientGroup.induction_on g fun g => ?_
    apply Subtype.ext
    simp only [MonoidHom.comp_apply, conjQuotCoeffLinear_val,
      conjQuotHom_coe, Rep.quotientToInvariants, Representation.ofQuotient_coe_apply,
      Representation.subrepresentation_apply, LinearMap.coe_restrict_apply]
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
      show σ * (σ⁻¹ * g * σ) = g * σ from by group]

/-- **Conjugation on the inflation domain** `σ_* : Hⁿ(G/H, Aᴴ) → Hⁿ(G/(σHσ⁻¹), A^{σHσ⁻¹})`,
the change-of-group map induced by the compatible pair `(conjQuotHom, conjQuotCoeff)`.

Thin wrapper over `groupCohomology.map`; this is the prerequisite for the `inf` part
of clause (5) of `foundations:change-compat`. -/
-- blueprint.tex foundations:conj (Prop. 1.18) / foundations:inf (Def. 1.15)
noncomputable abbrev conjQuot (n : ℕ) :
    groupCohomology (A.quotientToInvariants H) n ⟶
      groupCohomology (A.quotientToInvariants (conjSubgroup H σ)) n :=
  groupCohomology.map (conjQuotHom H σ) (conjQuotCoeff A H σ) n

end ConjQuot

/-! ## Group-iso bridges: `groupCohomology.map` of a `MulEquiv` is an iso -/

section IsoMap

/-- **Reusable Foundations infra.** For a group isomorphism `e : G ≃* H` and an
isomorphism `φ : Res(e)(A) ⟶ B` of representations, the induced map on group
cohomology `groupCohomology.map e.toMonoidHom φ n` is an isomorphism.

The chain map `groupCohomology.cochainsMap e.toMonoidHom φ` is a *degreewise*
isomorphism: in degree `i` its underlying linear map is
`φ.hom.toLinearMap.compLeft _ ∘ₗ LinearMap.funLeft k A (e ∘ ·)`, a composite of
two linear isos — `φ.hom` is a linear equivalence (as `IsIso φ`), and
`x ↦ e ∘ x : (Fin i → G) → (Fin i → H)` is a bijection (`e` is a `MulEquiv`).
A degreewise-iso chain map is a `HomologicalComplex` iso
(`HomologicalComplex.isIso_of_components`), and `homologyMap`
(`HomologicalComplex.homologyMapIso`) sends isos to isos. Since
`groupCohomology.map f φ n = HomologicalComplex.homologyMap (cochainsMap f φ) n`
by definition, the result follows.

This is the single home for the lemma; the several group-iso "bridges" in
`CFT/Foundations/ChangeCompat.lean` (`inf_trans`, `inf_res`, the
`quotEquivQuotOfQuot`/`resInfCoeffIso` bridges) consume it rather than
redefining it. -/
-- blueprint.tex foundations:res / foundations:inf (Def. 1.14/1.15) — iso transport infra
theorem isIso_groupCohomology_map_of_mulEquiv
    {k G H : Type u} [CommRing k] [Group G] [Group H]
    {A : Rep k H} {B : Rep k G} (e : G ≃* H)
    (φ : Rep.res e.toMonoidHom A ⟶ B) [IsIso φ] (n : ℕ) :
    IsIso (groupCohomology.map e.toMonoidHom φ n) := by
  -- The coefficient morphism as a linear equivalence (via the forgetful functor).
  let φE : (Rep.res e.toMonoidHom A) ≃ₗ[k] B :=
    ((forget₂ (Rep k G) (ModuleCat k)).mapIso (asIso φ)).toLinearEquiv
  -- The cochain map is a degreewise isomorphism, hence a complex isomorphism.
  have hcm : IsIso (groupCohomology.cochainsMap e.toMonoidHom φ) := by
    have : ∀ i, IsIso ((groupCohomology.cochainsMap e.toMonoidHom φ).f i) := by
      intro i
      -- reindexing `(Fin i → G) ≃ (Fin i → H)` induced by `e`
      let ε : (Fin i → G) ≃ (Fin i → H) := Equiv.piCongrRight (fun _ => e.toEquiv)
      -- the degree-`i` component as a linear equivalence
      let E : ((Fin i → H) → A) ≃ₗ[k] ((Fin i → G) → B) :=
        (LinearEquiv.funCongrLeft k A ε).trans
          (LinearEquiv.piCongrRight (fun _ : (Fin i → G) => φE))
      have hf : (groupCohomology.cochainsMap e.toMonoidHom φ).f i = E.toModuleIso.hom := by
        apply ModuleCat.hom_ext
        ext x j
        rfl
      rw [hf]
      infer_instance
    exact HomologicalComplex.Hom.isIso_of_components _
  -- `map = homologyMap ∘ cochainsMap`, and `homologyMap` preserves isos.
  change IsIso (HomologicalComplex.homologyMap
    (groupCohomology.cochainsMap e.toMonoidHom φ) n)
  exact (HomologicalComplex.homologyMapIso
    (asIso (groupCohomology.cochainsMap e.toMonoidHom φ)) n).isIso_hom

end IsoMap

end CFT.Foundations
