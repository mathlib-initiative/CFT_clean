/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.TateCorGroupIso

public import CFT.RepresentationTheory.Homological.ContCohomology.CorestrictionLimit

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers


/-!
# Coinduction commutes with `N`-invariants (coset-sum trace form)

For a **finite** group `Q`, a subgroup `K : Subgroup Q`, a normal subgroup
`N : Subgroup Q` with `N ≤ K`, and coefficients `B : Rep k Q`, the `N`-invariants
of the coinduced module `Coind_K^Q(Res_K B)` are identified with the *layer*
coinduced module `Coind_{corLayerSubgroup K N}^{Q/N}(Res(Rep.quotientToInvariants B N))`.

Concretely an element of `Coind_K^Q(Res_K B)` is a `K`-equivariant function
`f : Q → B` (`f(k·g) = k·f(g)`); being `N`-fixed (the `N`-action being right
translation) forces `f` to be right-`N`-invariant, hence to descend to a
function `Q/N → B`, and its values then automatically lie in `B^N` (using
`N ⊴ Q`, `N ≤ K`).  This descent is a `corLayerSubgroup K N`-equivariant function
`Q/N → B^N`, i.e. an element of the layer coinduced module.

## Main declarations

* `ContinuousCohomology.coindFixedEquiv` — the underlying `Representation.Equiv`.
* `ContinuousCohomology.coindFixedIso` — the iso of `Q/N`-representations
  `Rep.quotientToInvariants (Coind_K^Q(Res_K B)) N ≅
  Coind_{corLayerSubgroup K N}^{Q/N}(Res(Rep.quotientToInvariants B N))`.
* `ContinuousCohomology.coindResTrace_comp_coindFixedIso` — the compatibility:
  under this iso, the `N`-invariants of the coset-sum trace `coindResTrace B K`
  correspond to the layer coset-sum trace
  `coindResTrace (Rep.quotientToInvariants B N) (corLayerSubgroup K N)`.

## Reuse

`Rep.coind` / `Representation.mem_coindV` (Mathlib `Coinduced.lean`);
`Rep.quotientToInvariants` / `quotientToInvariantsFunctor` (Mathlib
`Invariants.lean`); `TateCohomology.coindResTrace` (`TateChangeOfGroup.lean`);
`corLayerSubgroup` and the compatible-transversal bijection `corCosetEquiv`
(`CorestrictionLimit.lean`); `Rep.quotientToInvariants` (`FiniteLayers.lean`).
-/

@[expose] public section

open CategoryTheory Rep Representation TateCohomology

namespace ContinuousCohomology

universe u

variable {k Q : Type u} [CommRing k] [Group Q] [Finite Q]
  (B : Rep k Q) (K N : Subgroup Q) [N.Normal] (hNK : N ≤ K)

namespace CoindFixed

/-- Abbreviation for the coinduced `Q`-module `Coind_K^Q(Res_K B)`. -/
noncomputable abbrev Wmod : Rep k Q := Rep.coind K.subtype (Rep.res K.subtype B)

/-- The layer coinduced `Q/N`-module
`Coind_{corLayerSubgroup K N}^{Q/N}(Res(Rep.quotientToInvariants B N))`. -/
noncomputable abbrev Tmod : Rep k (Q ⧸ N) :=
  Rep.coind (corLayerSubgroup K N).subtype
    (Rep.res (corLayerSubgroup K N).subtype (Rep.quotientToInvariants B N))

variable {B K N}

omit [Finite Q] in
/-- For an `N`-fixed element `x` of `W` and any `g : Q`, the value `f g` lies in
`B^N`: right-`N`-invariance plus `N ≤ K` gives `B.ρ n (f g) = f g` for `n ∈ N`. -/
theorem value_mem_invariants (hNK : N ≤ K) (x : (Rep.quotientToInvariants (Wmod B K) N).V)
    (g : Q) :
    x.val.val g ∈ invariants (B.ρ.comp N.subtype) := by
  intro m
  have hcoind := (Representation.mem_coindV K.subtype (Rep.res K.subtype B).ρ x.val.val).1
      x.val.property
    ⟨(m : Q), hNK m.property⟩ g
  have hinvfun : ∀ n : N, x.val.val (g * (n : Q)) = x.val.val g := by
    intro n
    have := x.property n
    exact congrFun (congrArg (fun w : (Wmod B K).V => (w : Q → B)) this) g
  have hconj : g⁻¹ * (m : Q) * g ∈ N := by
    have := ‹N.Normal›.conj_mem (m : Q) m.property g⁻¹
    simpa [mul_assoc] using this
  have hg : x.val.val ((m : Q) * g) = x.val.val g := by
    have := hinvfun ⟨g⁻¹ * (m : Q) * g, hconj⟩
    simpa [mul_assoc] using this
  have h := hcoind
  simp only [Subgroup.coe_subtype] at h
  rw [hg] at h
  simpa [Rep.coe_res_obj_ρ'] using h.symm

omit [Finite Q] in
/-- Right-`N`-invariance of the underlying function of an `N`-fixed element of `W`. -/
theorem rightN_inv (x : (Rep.quotientToInvariants (Wmod B K) N).V) (g : Q) (n : N) :
    x.val.val (g * (n : Q)) = x.val.val g := by
  have := x.property n
  exact congrFun (congrArg (fun w : (Wmod B K).V => (w : Q → B)) this) g

omit [Finite Q] in
/-- Coinduction property of the underlying function of an element of `W`. -/
theorem coind_apply' (x : (Rep.quotientToInvariants (Wmod B K) N).V) (a : K) (g : Q) :
    x.val.val ((a : Q) * g) = B.ρ (a : Q) (x.val.val g) := by
  have := (Representation.mem_coindV K.subtype (Rep.res K.subtype B).ρ x.val.val).1 x.val.property a
      g
  simpa [Rep.coe_res_obj_ρ'] using this

end CoindFixed

open CoindFixed

/-- **Coinduction commutes with `N`-invariants**, as an equivalence of the
underlying `Q/N`-representations: `(Coind_K^Q(Res_K B))^N ≃ Coind_{K/N}^{Q/N}(Res(B^N))`.
The forward map descends an `N`-fixed `K`-equivariant function `f : Q → B` to the
`corLayerSubgroup K N`-equivariant function `Q/N → B^N`, `\bar g ↦ f g`. -/
-- Length (≈70 lines, a term-mode `Representation.Equiv.mk`): each field is a short
-- well-definedness/equivariance/inverse check of the descent `f ↦ (\bar g ↦ f g)`; the reusable
-- facts (`value_mem_invariants`, `rightN_inv`, `coind_apply'`) are already extracted above.
-- Necessary, direct, not circular.
noncomputable def coindFixedEquiv (hNK : N ≤ K) :
    (Rep.quotientToInvariants (Wmod B K) N).ρ.Equiv (Tmod B K N).ρ :=
  Representation.Equiv.mk
    { toFun := fun x =>
        ⟨fun xb => Quotient.liftOn' xb
            (fun g => (⟨x.val.val g, value_mem_invariants hNK x g⟩ :
              (Rep.quotientToInvariants B N).V))
            (by
              intro a b hab
              refine Subtype.ext ?_
              have hn : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.mp hab
              have := rightN_inv x a ⟨a⁻¹ * b, hn⟩
              simpa [mul_assoc] using this.symm),
          by
            intro kb hb
            obtain ⟨k, hk, hkmap⟩ := kb.property
            refine QuotientGroup.induction_on hb (fun h => ?_)
            have hval : (↑kb : Q ⧸ N) = QuotientGroup.mk k := hkmap.symm
            refine Subtype.ext ?_
            simp only [Subgroup.coe_subtype]
            rw [hval, ← QuotientGroup.mk_mul]
            change (x.val.val (k * h) : B) = _
            rw [coind_apply' x ⟨k, hk⟩ h]
            simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
            rw [hval]
            simp [Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
              LinearMap.coe_restrict_apply]⟩
      invFun := fun y =>
        ⟨⟨fun g => ((y.val (QuotientGroup.mk g)).val : B), by
            intro a h
            have hmem : (QuotientGroup.mk (a : Q) : Q ⧸ N) ∈ corLayerSubgroup K N :=
              ⟨(a : Q), a.property, rfl⟩
            have hy := (Representation.mem_coindV (corLayerSubgroup K N).subtype
              (Rep.res (corLayerSubgroup K N).subtype (Rep.quotientToInvariants B N)).ρ y.val).1
                  y.property
              ⟨QuotientGroup.mk (a : Q), hmem⟩ (QuotientGroup.mk h)
            change ((y.val (QuotientGroup.mk ((a : Q) * h))).val : B) = _
            rw [QuotientGroup.mk_mul]
            have h2 := congrArg (fun w : (Rep.quotientToInvariants B N).V => (w : B)) hy
            simpa [Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
              LinearMap.coe_restrict_apply] using h2⟩, by
            intro n
            refine Subtype.ext (funext fun g => ?_)
            change ((y.val (QuotientGroup.mk (g * (n : Q)))).val : B) = _
            rw [show (QuotientGroup.mk (g * (n : Q)) : Q ⧸ N) = QuotientGroup.mk g from
              QuotientGroup.eq.2 (by simp)]⟩
      map_add' := fun x y => by
        refine Subtype.ext (funext fun xb => ?_)
        refine QuotientGroup.induction_on xb (fun g => ?_)
        rfl
      map_smul' := fun c x => by
        refine Subtype.ext (funext fun xb => ?_)
        refine QuotientGroup.induction_on xb (fun g => ?_)
        rfl
      left_inv := fun x => by
        refine Subtype.ext (Subtype.ext (funext fun g => ?_))
        rfl
      right_inv := fun y => by
        refine Subtype.ext (funext fun xb => ?_)
        refine QuotientGroup.induction_on xb (fun h => ?_)
        refine Subtype.ext ?_
        rfl }
    (by
      intro gb
      refine QuotientGroup.induction_on gb (fun g => ?_)
      refine LinearMap.ext fun x => ?_
      refine Subtype.ext (funext fun xb => ?_)
      refine QuotientGroup.induction_on xb (fun h => ?_)
      refine Subtype.ext ?_
      change (x.val.val (h * g) : B) = _
      rfl)

/-- **Coinduction commutes with `N`-invariants** (iso of `Q/N`-representations):
`Rep.quotientToInvariants (Coind_K^Q(Res_K B)) N ≅
Coind_{corLayerSubgroup K N}^{Q/N}(Res(Rep.quotientToInvariants B N))`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (coind commutes with N-invariants)
noncomputable def coindFixedIso (hNK : N ≤ K) :
    Rep.quotientToInvariants (Wmod B K) N ≅ Tmod B K N :=
  Rep.mkIso (coindFixedEquiv B K N hNK)

omit [Finite Q] in
/-- **The value of `coindFixedIso`** on an element: the descended function
`\bar g ↦ ⟨x g, _⟩` — the API at the definition's intended unfolding point, so that consumers
never unfold `coindFixedIso`/`coindFixedEquiv` themselves. -/
theorem coindFixedIso_hom_apply_mk (hNK : N ≤ K) (x : (Rep.quotientToInvariants (Wmod B K) N).V)
    (g : Q) :
    ((coindFixedIso B K N hNK).hom.hom x).val (QuotientGroup.mk g) =
      ⟨x.val.val g, value_mem_invariants hNK x g⟩ :=
  rfl

attribute [local instance] Fintype.ofFinite

omit [Finite Q] in
variable {K N} in
/-- **The compatible transversal, on representatives.** If `gc : Q` lifts the chosen
representative of the layer coset `corCosetEquiv K N hNK q`, then `q.out` and `gc` lie in the same
right `K`-coset: `q.out * gc⁻¹ ∈ K` (from `N ⊴ Q`, `N ≤ K`). -/
theorem out_mul_inv_mem_of_mk_eq_corCosetEquiv_out (hNK : N ≤ K)
    (q : Quotient (QuotientGroup.rightRel K)) {gc : Q}
    (hgc : (QuotientGroup.mk gc : Q ⧸ N) = (corCosetEquiv K N hNK q).out) :
    q.out * gc⁻¹ ∈ K := by
  have hce : corCosetEquiv K N hNK q = Quotient.mk _ (QuotientGroup.mk' N q.out) := by
    conv_lhs => rw [← q.out_eq]
    rw [corCosetEquiv_mk]
  have hcoset : (Quotient.mk (QuotientGroup.rightRel (corLayerSubgroup K N))
      (corCosetEquiv K N hNK q).out) = Quotient.mk _ (QuotientGroup.mk' N q.out) := by
    rw [Quotient.out_eq, hce]
  have hrel : ((QuotientGroup.mk' N q.out : Q ⧸ N) * ((corCosetEquiv K N hNK q).out)⁻¹) ∈
      corLayerSubgroup K N :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact hcoset)
  have hrel' : ((QuotientGroup.mk (q.out * gc⁻¹) : Q ⧸ N)) ∈ corLayerSubgroup K N := by
    rw [← hgc] at hrel
    simpa [QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hrel
  obtain ⟨h, hh, hmap⟩ := hrel'
  have hu : h⁻¹ * (q.out * gc⁻¹) ∈ N := QuotientGroup.eq.1 hmap
  have he : q.out * gc⁻¹ = h * (h⁻¹ * (q.out * gc⁻¹)) := by group
  rw [he]; exact mul_mem hh (hNK hu)

/-- **Compatibility of `coindFixedIso` with the coset-sum trace** (deliverable 2).
Under the identification `coindFixedIso`, the `N`-invariants of the coset-sum trace
`coindResTrace B K` (i.e. its image under the invariants functor) correspond to the
layer coset-sum trace `coindResTrace (Rep.quotientToInvariants B N) (corLayerSubgroup K N)`.  The
codomain of `(quotientToInvariantsFunctor N).map (coindResTrace B K)` is exactly
`Rep.quotientToInvariants B N`, the coefficient of the layer trace's codomain, so the right leg is
the identity. -/
-- blueprint.tex profinite-cohom:functor-limit (c)
-- (coset-sum trace commutes with the invariants identification)
-- Length (≈50 lines): necessary — two coset sums over different index sets are matched term by
-- term along `corCosetEquiv`. The group-theoretic core (representatives of matched cosets lie in
-- one right `K`-coset) is extracted as `out_mul_inv_mem_of_mk_eq_corCosetEquiv_out`, and both
-- coset-sum values come from the API lemmas `coindResTrace_hom_apply` /
-- `coindFixedIso_hom_apply_mk` instead of unfolding the definitions. The strategy (evaluate
-- both sides pointwise, reindex) is the direct one; nothing circular.
theorem coindResTrace_comp_coindFixedIso (hNK : N ≤ K) :
    (coindFixedIso B K N hNK).hom
        ≫ coindResTrace (Rep.quotientToInvariants B N) (corLayerSubgroup K N)
      = (Rep.quotientToInvariantsFunctor (k := k) N).map (coindResTrace B K) := by
  classical
  let iK : Fintype (Quotient (QuotientGroup.rightRel K)) := Fintype.ofFinite _
  let iL : Fintype (Quotient (QuotientGroup.rightRel (corLayerSubgroup K N))) :=
    Fintype.ofFinite _
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
  -- Reduce the `(Rep.quotientToInvariants B N).V`-valued equality to an equality of underlying
  -- `B.V`-vectors.
  refine Subtype.ext ?_
  -- Unfold the composite LHS: descend `x` under `coindFixedIso`, then coset-sum.
  rw [Rep.hom_comp_toLinearMap, LinearMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply, coindResTrace_hom_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  set F : (Tmod B K N).V := (coindFixedIso B K N hNK).hom.hom x
  -- The descended function value: `F (mk g) = ⟨x.1.1 g, _⟩`.
  have hF : ∀ g : Q,
      F.val (QuotientGroup.mk g) =
        (⟨x.val.val g, value_mem_invariants hNK x g⟩ : (Rep.quotientToInvariants B N).V) :=
    coindFixedIso_hom_apply_mk B K N hNK x
  rw [AddSubmonoidClass.coe_finsetSum]
  -- The RHS invariants-functor value coerces to `(coindResTrace B K)` applied to `x.1`.
  change _ = ((coindResTrace B K).hom.toLinearMap x.val : B.V)
  rw [Representation.IntertwiningMap.toLinearMap_apply, coindResTrace_hom_apply]
  -- Reindex the `K\Q`-sum onto the layer `(corLayerSubgroup K N)\(Q/N)`-sum.
  refine (Fintype.sum_equiv (corCosetEquiv K N hNK)
    (fun q => B.ρ (q.out)⁻¹ (x.val.val q.out))
    (fun c => (((Rep.quotientToInvariants B N).ρ (c.out)⁻¹ (F.val c.out) :
      (Rep.quotientToInvariants B N).V) : B.V))
    ?_).symm
  intro q
  set c := corCosetEquiv K N hNK q
  -- Pick a representative `gc : Q` of `c.out ∈ Q/N`; it lies in the right `K`-coset of `q.out`.
  obtain ⟨gc, hgc⟩ := QuotientGroup.mk_surjective (c.out)
  have hmem : q.out * gc⁻¹ ∈ K := out_mul_inv_mem_of_mk_eq_corCosetEquiv_out hNK q hgc
  -- Compute the layer term through `hF`/`fixedRep_rho_coe`, using `gc` as a lift of `c.out`.
  have hlift : (c.out)⁻¹ = (QuotientGroup.mk (gc⁻¹) : Q ⧸ N) := by
    rw [← hgc, QuotientGroup.mk_inv]
  have hFval : F.val c.out =
      (⟨x.val.val gc, value_mem_invariants hNK x gc⟩ : (Rep.quotientToInvariants B N).V) := by
    rw [← hgc]; exact hF gc
  have hterm : (((Rep.quotientToInvariants B N).ρ (c.out)⁻¹ (F.val c.out) :
      (Rep.quotientToInvariants B N).V) : B.V)
      = B.ρ gc⁻¹ (x.val.val gc) := by
    rw [hlift, hFval]; rfl
  rw [hterm]
  -- Absorb the `K`-coset twist between `q.out` and `gc` using `K`-equivariance of `x`.
  have hxq : x.val.val q.out = B.ρ (q.out * gc⁻¹) (x.val.val gc) := by
    have := coind_apply' x ⟨q.out * gc⁻¹, hmem⟩ gc
    simpa [mul_assoc] using this
  rw [hxq, ← mul_apply_eq_comp, ← map_mul]
  have hcoe : q.out⁻¹ * (q.out * gc⁻¹) = gc⁻¹ := by group
  rw [hcoe]

end ContinuousCohomology
