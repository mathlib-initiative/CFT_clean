/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.ProfiniteInverseLimit
import CFT.ClassFormations.FinitePSylowProjector

/-!
# The canonical `p`-Sylow retraction of a profinite abelian group

For a profinite abelian group `X` the blueprint (`\label{cf:tate-les-lc}`(iii),
blueprint.tex ~7560–7575) constructs a canonical continuous idempotent
projection `pSylowRetraction p X : X →+ X` onto the `p`-Sylow subgroup
`abelianProfinitePSylow p X`, obtained by assembling the functorial finite-layer
projectors `finitePSylowProjector p (X ⧸ U)` along the inverse-limit
presentation `X ≃ₜ+ varprojlim (X ⧸ U)`.

## Construction

* `X ≃ₜ+ Additive (quotientLimit X)` is the inverse-limit presentation from
  `ProfiniteInverseLimit.lean` (task `class-formations-6-5-5-1-1-1`).
* On each finite layer `(quotientDiagram X).obj U`, the projector is
  multiplication by the Bézout integer `projConst p _` from
  `FinitePSylowProjector.lean` (task `class-formations-6-5-5-1-1-2`). We record
  it multiplicatively as the exponent `layerConst X p U : ℤ`, so the layer map is
  `g ↦ g ^ (layerConst X p U)`.
* These layer maps **commute with the transition maps** (`retVal_compat`), by the
  naturality lemma `projConst_smul_eq`: the transition image `l.val j` has order
  dividing the exponent of layer `i`, on which `projConst` of layers `i` and `j`
  agree. Hence they assemble into `retLimitHom p X : quotientLimit X →* quotientLimit X`.
* Transporting through the type-tag adjunction and the presentation gives
  `pSylowRetraction p X : X →+ X`.

The idempotent / range / retraction / continuity statements are stated faithfully
here; their proofs are scaffolded with `sorry -- proof: class-formations-6-5-5-1-1-3`.
Naturality is the separate child `class-formations-6-5-5-1-1-4`.
-/

open CategoryTheory

namespace CFT.ClassFormations

universe u

variable (X : Type u) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

/-- The abelian profinite group `X`, viewed multiplicatively via
`asProfiniteGrp X`, is commutative. -/
noncomputable instance asProfiniteGrpCommGroup :
    CommGroup (asProfiniteGrp X).toProfinite.toTop where
  __ := (inferInstance : Group (asProfiniteGrp X))
  mul_comm a b := mul_comm (G := Multiplicative X) a b

/-- Each finite quotient layer `(quotientDiagram X).obj U` is commutative (it is a
quotient of the abelian group `Multiplicative X`). Provided explicitly because the
`ProfiniteGrp` object only advertises a bare `Group` instance. -/
noncomputable instance layerCommGroup (U : OpenNormalSubgroup (asProfiniteGrp X)) :
    CommGroup ((quotientDiagram X).obj U) where
  __ := (inferInstance : Group ((quotientDiagram X).obj U))
  mul_comm a b := mul_comm (G := Multiplicative X ⧸ U.toSubgroup) a b

/-- Each finite quotient layer is finite. -/
noncomputable instance layerFinite (U : OpenNormalSubgroup (asProfiniteGrp X)) :
    Finite ((quotientDiagram X).obj U) :=
  inferInstanceAs (Finite (Multiplicative X ⧸ U.toSubgroup))

/-- The finite-layer `p`-Sylow projector exponent: the Bézout integer `projConst`
of the (additive) layer `X ⧸ U`, so that multiplication by it is the finite
projector `finitePSylowProjector p (X ⧸ U)`. Multiplicatively, the layer map is
`g ↦ g ^ (layerConst X p U)`. -/
-- blueprint.tex cf:tate-les-lc(iii) (~7570-7580): finite-layer Sylow projector exponent
@[implicit_reducible]
noncomputable def layerConst (p : ℕ) (U : OpenNormalSubgroup (asProfiniteGrp X)) : ℤ :=
  projConst p (Additive ((quotientDiagram X).obj U))

/-- **Finite-group criterion for the `p`-primary component.** In a finite
abelian group, an element that is `m`-divisible for every positive `m` coprime
to `p` lies in the `p`-primary component. (Its prime-to-`p` part `(1 - a) • z`
vanishes, where `a = projConst`; concretely, writing `z = m • w` with
`m = ordCompl[p] (exp H)`, one gets `(projConst - 1) • z = t • (exp H • w) = 0`.) -/
theorem mem_primaryComponent_of_coprime_dvd {p : ℕ} {H : Type*} [AddCommGroup H] [Finite H]
    (hp : p.Prime) {z : H}
    (hz : ∀ m : ℕ, 0 < m → ¬ p ∣ m → ∃ w, m • w = z) :
    z ∈ AddCommGroup.primaryComponent H p := by
  set n := AddMonoid.exponent H with hn
  set k := n.factorization p with hk
  set m := ordCompl[p] n with hm
  have hn0 : n ≠ 0 := AddMonoid.exponent_ne_zero_of_finite
  have hmpos : 0 < m := Nat.ordCompl_pos p hn0
  have hmcop : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  obtain ⟨w, hw⟩ := hz m hmpos hmcop
  obtain ⟨t, ht⟩ := (projConst_spec (H := H) hp).2
  -- `ht : projConst p H - 1 = (p:ℤ)^k * t`
  have hnfac : (n : ℤ) = (p : ℤ) ^ k * (m : ℤ) := by
    have h : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    calc (n : ℤ) = ((p ^ k * m : ℕ) : ℤ) := by rw [h]
      _ = (p : ℤ) ^ k * (m : ℤ) := by push_cast; ring
  have hsub : (projConst p H - 1) • z = 0 := by
    rw [ht, ← hw, ← natCast_zsmul (n := m) w, smul_smul]
    have : (p : ℤ) ^ k * t * (m : ℤ) = t * (n : ℤ) := by rw [hnfac]; ring
    rw [this, mul_smul, natCast_zsmul, AddMonoid.exponent_nsmul_eq_zero, smul_zero]
  have hkey : projConst p H • z = z := by
    rw [sub_smul, one_smul, sub_eq_zero] at hsub; exact hsub
  have := projConst_smul_mem (H := H) hp z
  rwa [hkey] at this

variable {X}

/-- The underlying family of the assembled retraction: on layer `U`, raise the
`U`-component to the power `layerConst X p U`. -/
@[implicit_reducible]
noncomputable def retVal (p : ℕ) (l : quotientLimit X) :
    Π U : OpenNormalSubgroup (asProfiniteGrp X), (quotientDiagram X).obj U :=
  fun U => (l.val U) ^ (layerConst X p U)

omit [T2Space X] in
/-- **The layer projectors commute with the transition maps.** For a compatible
family `l`, the powered family `retVal p l` is again compatible: the transition
map `F π` of layers `i → j` sends `(l.val i) ^ (layerConst i)` to
`(l.val j) ^ (layerConst j)`. Uses `projConst_smul_eq`: `l.val j` (a transition
image) has order dividing the exponent of layer `i`, on which the two Bézout
constants agree. -/
-- blueprint.tex cf:tate-les-lc(iii): layer projectors assemble on varprojlim
theorem retVal_compat (p : ℕ) (hp : p.Prime) (l : quotientLimit X)
    ⦃i j : OpenNormalSubgroup (asProfiniteGrp X)⦄ (π : i ⟶ j) :
    (quotientDiagram X).map π (retVal p l i) = retVal p l j := by
  have hval : (quotientDiagram X).map π (l.val i) = l.val j := l.2 π
  simp only [retVal]
  rw [map_zpow, hval]
  set y : Additive ((quotientDiagram X).obj j) := Additive.ofMul (l.val j) with hy
  have hord : addOrderOf y ∣ AddMonoid.exponent (Additive ((quotientDiagram X).obj i)) := by
    have h1 : orderOf (l.val j) ∣ orderOf (l.val i) := by
      rw [← hval]; exact orderOf_map_dvd _ _
    have h2 : orderOf (l.val i) ∣ Monoid.exponent ((quotientDiagram X).obj i) :=
      Monoid.order_dvd_exponent _
    calc addOrderOf y = orderOf (l.val j) := addOrderOf_ofMul_eq_orderOf _
      _ ∣ orderOf (l.val i) := h1
      _ ∣ Monoid.exponent ((quotientDiagram X).obj i) := h2
      _ = AddMonoid.exponent (Additive ((quotientDiagram X).obj i)) := rfl
  have hpc := projConst_smul_eq (H := Additive ((quotientDiagram X).obj i))
    (K := Additive ((quotientDiagram X).obj j)) hp (y := y) hord
  have := congrArg Additive.toMul hpc
  simpa [layerConst, y] using this

variable (X)

/-- **The assembled `p`-Sylow projector on the inverse limit**
`varprojlim (X ⧸ U)`, as a group homomorphism.  On each layer it is the
finite-abelian projector `g ↦ g ^ (layerConst X p U)`; compatibility across
layers is `retVal_compat`. -/
-- blueprint.tex cf:tate-les-lc(iii): limit of the finite-layer Sylow projectors
@[implicit_reducible]
noncomputable def retLimitHom (p : ℕ) (hp : p.Prime) :
    quotientLimit X →* quotientLimit X where
  toFun l := ⟨retVal p l, fun _ _ π => retVal_compat p hp l π⟩
  map_one' := by
    apply ProfiniteGrp.limit_ext
    intro U
    change ((1 : quotientLimit X).val U) ^ layerConst X p U = (1 : quotientLimit X).val U
    have h1 : (1 : quotientLimit X).val U = 1 := rfl
    rw [h1, one_zpow]
  map_mul' x y := by
    apply ProfiniteGrp.limit_ext
    intro U
    change ((x * y).val U) ^ layerConst X p U
        = (x.val U) ^ layerConst X p U * (y.val U) ^ layerConst X p U
    have hm : (x * y).val U = x.val U * y.val U := rfl
    rw [hm, mul_zpow]

/-- The assembled projector as an additive homomorphism on the additive type-tag
of the inverse limit. -/
@[implicit_reducible]
noncomputable def retAddHom (p : ℕ) (hp : p.Prime) :
    Additive (quotientLimit X) →+ Additive (quotientLimit X) :=
  (retLimitHom X p hp).toAdditive

/-- **The canonical `p`-Sylow retraction of a profinite abelian group**
(blueprint `\label{cf:tate-les-lc}`(iii), blueprint.tex ~7560–7575).  The limit of
the finite-layer projectors `finitePSylowProjector p (X ⧸ U)`, transported to `X`
through the inverse-limit presentation `X ≃ₜ+ varprojlim (X ⧸ U)`. A canonical,
choice-free, continuous idempotent endomorphism of `X` with image
`abelianProfinitePSylow p X`. -/
-- blueprint.tex cf:tate-les-lc(iii): the profinite p-Sylow retraction
@[implicit_reducible]
noncomputable def pSylowRetraction (p : ℕ) (hp : p.Prime) : X →+ X :=
  (presentation X).toAddEquiv.symm.toAddMonoidHom.comp
    ((retAddHom X p hp).comp (presentation X).toAddEquiv.toAddMonoidHom)

omit [T2Space X] in
/-- The layerwise assembled projector on the inverse limit is **idempotent**:
`(g ^ c) ^ c = g ^ c` on each layer, where `c = layerConst X p U`, transported
from `finitePSylowProjector_idem`. -/
theorem retLimitHom_idem (p : ℕ) (hp : p.Prime) (l : quotientLimit X) :
    retLimitHom X p hp (retLimitHom X p hp l) = retLimitHom X p hp l := by
  apply ProfiniteGrp.limit_ext
  intro U
  change ((l.val U) ^ layerConst X p U) ^ layerConst X p U = (l.val U) ^ layerConst X p U
  have hidem := finitePSylowProjector_idem (H := Additive ((quotientDiagram X).obj U)) hp
    (Additive.ofMul (l.val U))
  simp only [finitePSylowProjector_apply] at hidem
  have := congrArg Additive.toMul hidem
  simpa [layerConst] using this

omit [T2Space X] in
/-- The additive type-tag of the assembled projector is idempotent. -/
theorem retAddHom_idem (p : ℕ) (hp : p.Prime) (a : Additive (quotientLimit X)) :
    retAddHom X p hp (retAddHom X p hp a) = retAddHom X p hp a := by
  simp only [retAddHom, MonoidHom.coe_toAdditive, Function.comp_apply]
  exact congrArg Additive.ofMul (retLimitHom_idem X p hp (Additive.toMul a))

omit [T2Space X] in
/-- Pointwise form of `pSylowRetraction`, matching the definition. -/
theorem pSylowRetraction_apply (p : ℕ) (hp : p.Prime) (x : X) :
    pSylowRetraction X p hp x
      = (presentation X).toAddEquiv.symm
          (retAddHom X p hp ((presentation X).toAddEquiv x)) := rfl

-- `p` is kept for `port-source`'s signature (rule 5); the statement does not use it.
set_option linter.unusedVariables false in
omit [T2Space X] in
/-- The `U`-component of the inverse-limit image of `x` under the presentation is
the quotient class of `x` in the layer `X ↧ U`. -/
theorem presentation_toMul_val (p : ℕ) (x : X) (U : OpenNormalSubgroup (asProfiniteGrp X)) :
    (Additive.toMul ((presentation X).toAddEquiv x)).val U
      = QuotientGroup.mk (Multiplicative.ofAdd x) := rfl

-- `p` is kept for `port-source`'s signature (rule 5); the definition does not use it.
set_option linter.unusedVariables false in
/-- The additive quotient homomorphism `X →+ Additive (X ↧ U)` onto the finite
layer, sending `x` to the `U`-component of `presentation X x`. -/
@[implicit_reducible]
noncomputable def layerQuotHom (p : ℕ) (U : OpenNormalSubgroup (asProfiniteGrp X)) :
    X →+ Additive ((quotientDiagram X).obj U) where
  toFun a := Additive.ofMul (QuotientGroup.mk (Multiplicative.ofAdd a))
  map_zero' := rfl
  map_add' _ _ :=
    -- `ofAdd_add`, `QuotientGroup.mk_mul` and `ofMul_mul` are all `rfl`; re-elaborating the
    -- goal with `show` no longer finds `Add` on `Additive (Multiplicative X ⧸ U)` post-bump.
    rfl

omit [T2Space X] in
/-- **The retraction is idempotent** (blueprint `cf:tate-les-lc`(iii)). -/
-- blueprint.tex cf:tate-les-lc(iii): pSylowRetraction idempotent
theorem pSylowRetraction_idem (p : ℕ) (hp : p.Prime) (x : X) :
    pSylowRetraction X p hp (pSylowRetraction X p hp x) = pSylowRetraction X p hp x := by
  rw [pSylowRetraction_apply X p hp (pSylowRetraction X p hp x), pSylowRetraction_apply X p hp x,
    AddEquiv.apply_symm_apply, retAddHom_idem]

omit [T2Space X] in
/-- The `U`-component of an `n`-th power in the inverse limit is the `n`-th power
of the `U`-component. -/
private theorem quotientLimit_pow_val (g : quotientLimit X) (n : ℕ)
    (U : OpenNormalSubgroup (asProfiniteGrp X)) : (g ^ n).val U = (g.val U) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; rfl

-- `hm` is kept for `port-source`'s signature (rule 5); the proof does not use it.
set_option linter.unusedVariables false in
omit [T2Space X] in
/-- **`m`-divisibility of the assembled projector's image**, for `m` coprime to
`p`: `retLimitHom l` is an `m`-th power in `varprojlim (X ↧ U)`.  On each layer
`retLimitHom l` is `(l.val U) ^ layerConst`, which lies in the layer's `p`-primary
component (`p`-power order); since `m` is coprime to `p`, multiplication by `m`
is a bijection there, so a unique `m`-th root exists on each layer, and these roots
are compatible across the transition maps (they lie in the primary components and
`m`-division is natural), hence assemble into an element of the limit. -/
-- blueprint.tex cf:tate-les-lc(iii): X(p) is m-divisible for m coprime to p
theorem retLimitHom_mdvd (p : ℕ) (hp : p.Prime) {m : ℕ} (hm : 0 < m) (hpm : ¬ p ∣ m)
    (l : quotientLimit X) : ∃ g : quotientLimit X, g ^ m = retLimitHom X p hp l := by
  -- Layerwise `m`-th root of `R := retLimitHom l`: raise each `p`-primary
  -- component `R.val U` to the Bézout exponent `mrootConst p m (Additive layer)`.
  set R := retLimitHom X p hp l with hRdef
  have hRU : ∀ U, R.val U = (l.val U) ^ (layerConst X p U) := fun _ => rfl
  -- each component lies in the layer's `p`-primary component
  have hmem : ∀ U, Additive.ofMul (R.val U)
      ∈ AddCommGroup.primaryComponent (Additive ((quotientDiagram X).obj U)) p := by
    intro U
    rw [hRU]
    have hof : Additive.ofMul ((l.val U) ^ (layerConst X p U))
        = projConst p (Additive ((quotientDiagram X).obj U)) • Additive.ofMul (l.val U) := rfl
    rw [hof]
    exact projConst_smul_mem hp (Additive.ofMul (l.val U))
  refine ⟨⟨fun U => (R.val U) ^ (mrootConst p m (Additive ((quotientDiagram X).obj U))), ?_⟩, ?_⟩
  · -- compatibility across transition maps
    intro i j π
    change (quotientDiagram X).map π
          ((R.val i) ^ (mrootConst p m (Additive ((quotientDiagram X).obj i))))
        = (R.val j) ^ (mrootConst p m (Additive ((quotientDiagram X).obj j)))
    have hval : (quotientDiagram X).map π (R.val i) = R.val j := R.2 π
    rw [map_zpow, hval]
    set y : Additive ((quotientDiagram X).obj j) := Additive.ofMul (R.val j) with hy
    have hord : addOrderOf y ∣ AddMonoid.exponent (Additive ((quotientDiagram X).obj i)) := by
      have h1 : orderOf (R.val j) ∣ orderOf (R.val i) := by
        rw [← hval]; exact orderOf_map_dvd _ _
      have h2 : orderOf (R.val i) ∣ Monoid.exponent ((quotientDiagram X).obj i) :=
        Monoid.order_dvd_exponent _
      calc addOrderOf y = orderOf (R.val j) := addOrderOf_ofMul_eq_orderOf _
        _ ∣ orderOf (R.val i) := h1
        _ ∣ Monoid.exponent ((quotientDiagram X).obj i) := h2
        _ = AddMonoid.exponent (Additive ((quotientDiagram X).obj i)) := rfl
    have hpc := mrootConst_smul_eq (H := Additive ((quotientDiagram X).obj i))
      (K := Additive ((quotientDiagram X).obj j)) hp hpm (y := y) hord
    have := congrArg Additive.toMul hpc
    simpa [y] using this
  · -- `g ^ m = R` layerwise
    apply ProfiniteGrp.limit_ext
    intro U
    refine (quotientLimit_pow_val X _ m U).trans ?_
    change ((R.val U) ^ (mrootConst p m (Additive ((quotientDiagram X).obj U)))) ^ m = R.val U
    have hroot := nsmul_mrootConst_smul_of_mem
      (H := Additive ((quotientDiagram X).obj U)) hp hpm (hmem U)
    have := congrArg Additive.toMul hroot
    simpa using this

omit [T2Space X] in
/-- **`pᵏ`-divisibility of the assembled projector's kernel** (the dual of
`retLimitHom_mdvd`): if `retLimitHom l = 1` — i.e. `l` lies in the prime-to-`p`
part of every finite layer — then `l` is a `pᵏ`-th power in `varprojlim (X ⇧ U)`.
On each layer `l.val U` is prime-to-`p` (`(l.val U) ^ layerConst = 1`, so its
`p`-primary projection vanishes), on which multiplication by `pᵏ` is a bijection;
the canonical layerwise `pᵏ`-th root `(l.val U) ^ (pkrootConst p k …)` exists and is
compatible across the transition maps (prime-to-`p` naturality of `pkrootConst`),
hence assembles into an element of the limit. -/
-- blueprint.tex cf:tate-les-lc(iii): ker ρ is pᵏ-divisible (~7620-7642)
theorem retLimitHom_pkdvd (p : ℕ) (hp : p.Prime) (k : ℕ) {l : quotientLimit X}
    (hl : retLimitHom X p hp l = 1) : ∃ g : quotientLimit X, g ^ (p ^ k) = l := by
  -- Each layer component is prime-to-`p`: its `p`-primary projection vanishes.
  have hz : ∀ U, projConst p (Additive ((quotientDiagram X).obj U))
      • Additive.ofMul (l.val U) = 0 := by
    intro U
    have hcomp : (retLimitHom X p hp l).val U = (1 : quotientLimit X).val U :=
      congrArg (fun r : quotientLimit X => r.val U) hl
    have hlhs : (retLimitHom X p hp l).val U = (l.val U) ^ (layerConst X p U) := rfl
    have hrhs : (1 : quotientLimit X).val U = 1 := rfl
    rw [hlhs, hrhs] at hcomp
    have h2 := congrArg Additive.ofMul hcomp
    rw [ofMul_zpow, ofMul_one] at h2
    exact h2
  refine ⟨⟨fun U => (l.val U) ^ (pkrootConst p k (Additive ((quotientDiagram X).obj U))), ?_⟩, ?_⟩
  · -- compatibility across transition maps
    intro i j π
    change (quotientDiagram X).map π
          ((l.val i) ^ (pkrootConst p k (Additive ((quotientDiagram X).obj i))))
        = (l.val j) ^ (pkrootConst p k (Additive ((quotientDiagram X).obj j)))
    have hval : (quotientDiagram X).map π (l.val i) = l.val j := l.2 π
    rw [map_zpow, hval]
    set y : Additive ((quotientDiagram X).obj j) := Additive.ofMul (l.val j) with hy
    have hyp : ¬ p ∣ addOrderOf y :=
      not_dvd_addOrderOf_of_projConst_smul_eq_zero hp (hz j)
    have hord : addOrderOf y ∣ AddMonoid.exponent (Additive ((quotientDiagram X).obj i)) := by
      have h1 : orderOf (l.val j) ∣ orderOf (l.val i) := by
        rw [← hval]; exact orderOf_map_dvd _ _
      have h2 : orderOf (l.val i) ∣ Monoid.exponent ((quotientDiagram X).obj i) :=
        Monoid.order_dvd_exponent _
      calc addOrderOf y = orderOf (l.val j) := addOrderOf_ofMul_eq_orderOf _
        _ ∣ orderOf (l.val i) := h1
        _ ∣ Monoid.exponent ((quotientDiagram X).obj i) := h2
        _ = AddMonoid.exponent (Additive ((quotientDiagram X).obj i)) := rfl
    have hpc := pkrootConst_smul_eq (H := Additive ((quotientDiagram X).obj i))
      (K := Additive ((quotientDiagram X).obj j)) (k := k) hp hyp hord
    have := congrArg Additive.toMul hpc
    simpa [y] using this
  · -- `g ^ (p^k) = l` layerwise
    apply ProfiniteGrp.limit_ext
    intro U
    refine (quotientLimit_pow_val X _ (p ^ k) U).trans ?_
    change ((l.val U) ^ (pkrootConst p k (Additive ((quotientDiagram X).obj U)))) ^ (p ^ k)
        = l.val U
    have hroot := nsmul_pkrootConst_smul_of_projConst_smul_eq_zero
      (H := Additive ((quotientDiagram X).obj U)) (k := k) hp (hz U)
    have := congrArg Additive.toMul hroot
    simpa using this

omit [T2Space X] in
/-- **`ker ρ` is `pᵏ`-divisible** (blueprint `\label{cf:tate-les-lc}`(iii),
blueprint.tex ~7620–7642): if `y` lies in the kernel of the canonical profinite
`p`-Sylow retraction `ρ = pSylowRetraction X p hp` then `y` is `pᵏ`-divisible for
every `k`.  Transport `y` to the inverse-limit presentation, where `ρ y = 0` says
the limit element is fixed to the identity by `retLimitHom` (prime-to-`p` on every
layer); `retLimitHom_pkdvd` produces a `pᵏ`-th root there, which transports back
to a `pᵏ`-divisibility witness for `y`. -/
-- blueprint.tex cf:tate-les-lc(iii): ker ρ is pᵏ-divisible (~7620-7642)
theorem exists_pk_nsmul_of_ker_pSylowRetraction (p : ℕ) (hp : p.Prime) {y : X}
    (hy : pSylowRetraction X p hp y = 0) (k : ℕ) :
    ∃ y₀ : X, (p ^ k) • y₀ = y := by
  have hrl : retLimitHom X p hp (Additive.toMul ((presentation X).toAddEquiv y)) = 1 := by
    have h' : retAddHom X p hp ((presentation X).toAddEquiv y) = 0 := by
      have key : (presentation X).toAddEquiv.symm
          (retAddHom X p hp ((presentation X).toAddEquiv y)) = 0 := by
        rw [← pSylowRetraction_apply]; exact hy
      calc retAddHom X p hp ((presentation X).toAddEquiv y)
          = (presentation X).toAddEquiv ((presentation X).toAddEquiv.symm
              (retAddHom X p hp ((presentation X).toAddEquiv y))) :=
            ((presentation X).toAddEquiv.apply_symm_apply _).symm
        _ = (presentation X).toAddEquiv 0 := by rw [key]
        _ = 0 := map_zero _
    have h2 := congrArg Additive.toMul h'
    simpa [retAddHom, MonoidHom.coe_toAdditive] using h2
  obtain ⟨g, hg⟩ := retLimitHom_pkdvd X p hp k hrl
  refine ⟨(presentation X).toAddEquiv.symm (Additive.ofMul g), ?_⟩
  rw [← map_nsmul, ← ofMul_pow, hg]
  simp

omit [T2Space X] in
/-- **The retraction lands in the `p`-Sylow subgroup** (blueprint
`cf:tate-les-lc`(iii)). -/
-- blueprint.tex cf:tate-les-lc(iii): range of pSylowRetraction ⊆ X(p)
theorem pSylowRetraction_mem (p : ℕ) (hp : p.Prime) (x : X) :
    pSylowRetraction X p hp x ∈ abelianProfinitePSylow p X := by
  rw [mem_abelianProfinitePSylow]
  intro m hm hpm
  obtain ⟨g, hg⟩ :=
    retLimitHom_mdvd X p hp hm hpm (Additive.toMul ((presentation X).toAddEquiv x))
  refine ⟨(presentation X).toAddEquiv.symm (Additive.ofMul g), ?_⟩
  rw [pSylowRetraction_apply, ← map_nsmul, ← ofMul_pow, hg]
  rfl

omit [T2Space X] in
/-- **The retraction is the identity on the `p`-Sylow subgroup** (blueprint
`cf:tate-les-lc`(iii)): a genuine retraction onto `abelianProfinitePSylow p X`. -/
-- blueprint.tex cf:tate-les-lc(iii): pSylowRetraction retracts onto X(p)
theorem pSylowRetraction_of_mem (p : ℕ) (hp : p.Prime) {x : X}
    (hx : x ∈ abelianProfinitePSylow p X) : pSylowRetraction X p hp x = x := by
  have hfix : retLimitHom X p hp (Additive.toMul ((presentation X).toAddEquiv x))
      = Additive.toMul ((presentation X).toAddEquiv x) := by
    apply ProfiniteGrp.limit_ext
    intro U
    change ((Additive.toMul ((presentation X).toAddEquiv x)).val U) ^ layerConst X p U
        = (Additive.toMul ((presentation X).toAddEquiv x)).val U
    -- The `U`-component lies in the layer's `p`-primary component, on which the
    -- projector `finitePSylowProjector = (· ^ layerConst)` is the identity.
    have hmem : Additive.ofMul ((Additive.toMul ((presentation X).toAddEquiv x)).val U)
        ∈ AddCommGroup.primaryComponent (Additive ((quotientDiagram X).obj U)) p := by
      have hzeq : Additive.ofMul ((Additive.toMul ((presentation X).toAddEquiv x)).val U)
          = layerQuotHom X p U x := rfl
      rw [hzeq]
      apply mem_primaryComponent_of_coprime_dvd hp
      intro m hm hpm
      obtain ⟨y, hy⟩ := (mem_abelianProfinitePSylow.mp hx) m hm hpm
      exact ⟨layerQuotHom X p U y, by rw [← map_nsmul, hy]⟩
    have hid := finitePSylowProjector_idem_on_range
      (H := Additive ((quotientDiagram X).obj U)) hp hmem
    simp only [finitePSylowProjector_apply] at hid
    have := congrArg Additive.toMul hid
    simpa [layerConst] using this
  rw [pSylowRetraction_apply]
  have hR : retAddHom X p hp ((presentation X).toAddEquiv x) = (presentation X).toAddEquiv x := by
    simp only [retAddHom, MonoidHom.coe_toAdditive, Function.comp_apply]
    rw [hfix]; rfl
  rw [hR, AddEquiv.symm_apply_apply]

omit [T2Space X] in
/-- **The retraction is continuous** (blueprint `cf:tate-les-lc`(iii)). -/
-- blueprint.tex cf:tate-les-lc(iii): pSylowRetraction continuous
theorem continuous_pSylowRetraction (p : ℕ) (hp : p.Prime) :
    Continuous (pSylowRetraction X p hp) := by
  -- The limit carries the subspace topology of `Π U, (X ⧸ U)`, so continuity of
  -- `retLimitHom` reduces to continuity of each component `l ↦ (l.val U) ^ c`:
  -- the projection `l ↦ l.val U` is continuous, and the zpow map on the finite
  -- discrete layer `(X ⧸ U)` is continuous (discrete domain).
  have hret : Continuous (retLimitHom X p hp) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro U
    exact (continuous_of_discreteTopology (β := (quotientDiagram X).obj U)).comp
      ((continuous_apply U).comp continuous_induced_dom)
  -- `retAddHom` is `retLimitHom` through the type-tag adjunction: same function,
  -- same topology, hence continuous.
  have hadd : Continuous (retAddHom X p hp) := hret
  -- Assemble with the two continuous legs of the presentation isomorphism.
  change Continuous (⇑((presentation X).toAddEquiv.symm.toAddMonoidHom.comp
    ((retAddHom X p hp).comp (presentation X).toAddEquiv.toAddMonoidHom)))
  simp only [AddMonoidHom.coe_comp]
  exact ((presentation X).continuous_invFun).comp
    (hadd.comp (presentation X).continuous_toFun)

section Naturality

variable {Y : Type u} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]

/-- The preimage open normal subgroup `f⁻¹(V) ≤ X` of an open normal subgroup
`V ≤ Y`, for a continuous `f : X →+ Y` (packaged multiplicatively). Open because
`f` is continuous and `V` is open; normal because `Multiplicative X` is
commutative. This is the index-map underlying inverse-limit functoriality. -/
-- blueprint.tex cf:tate-les-lc(iii) (~7575-7583): f⁻¹(V) as a finite-layer index
@[implicit_reducible]
noncomputable def inducedIndex (f : X →+ Y) (hf : Continuous f)
    (V : OpenNormalSubgroup (asProfiniteGrp Y)) : OpenNormalSubgroup (asProfiniteGrp X) where
  toOpenSubgroup := V.toOpenSubgroup.comap f.toMultiplicative hf
  isNormal' := inferInstance

/-- The induced finite-layer map `X ⧸ f⁻¹(V) → Y ⧸ V` (`QuotientGroup.map` of the
multiplicative `f`). -/
-- blueprint.tex cf:tate-les-lc(iii): induced map of finite layers
@[implicit_reducible]
noncomputable def inducedLayerHom (f : X →+ Y) (hf : Continuous f)
    (V : OpenNormalSubgroup (asProfiniteGrp Y)) :
    (quotientDiagram X).obj (inducedIndex X f hf V) →* (quotientDiagram Y).obj V :=
  QuotientGroup.map (inducedIndex X f hf V).toSubgroup V.toSubgroup f.toMultiplicative le_rfl

/-- The underlying compatible family of the induced limit map: on layer `V`,
apply `inducedLayerHom` to the `f⁻¹(V)`-component. -/
-- blueprint.tex cf:tate-les-lc(iii): value of the induced limit map
@[implicit_reducible]
noncomputable def inducedLimitVal (f : X →+ Y) (hf : Continuous f) (l : quotientLimit X) :
    Π V : OpenNormalSubgroup (asProfiniteGrp Y), (quotientDiagram Y).obj V :=
  fun V => inducedLayerHom X f hf V (l.val (inducedIndex X f hf V))

omit [T2Space X] [T2Space Y] in
/-- **The induced family is compatible across the transition maps.** The layer
squares commute (`QuotientGroup.map_map`), using monotonicity of `f⁻¹(·)`. -/
-- blueprint.tex cf:tate-les-lc(iii): induced maps form a morphism of the systems
theorem inducedLimitVal_compat (f : X →+ Y) (hf : Continuous f) (l : quotientLimit X)
    ⦃i j : OpenNormalSubgroup (asProfiniteGrp Y)⦄ (π : i ⟶ j) :
    (quotientDiagram Y).map π (inducedLimitVal X f hf l i) = inducedLimitVal X f hf l j := by
  have hij : inducedIndex X f hf i ≤ inducedIndex X f hf j :=
    Subgroup.comap_mono (leOfHom π)
  simp only [inducedLimitVal]
  have hl : (quotientDiagram X).map (homOfLE hij) (l.val (inducedIndex X f hf i))
      = l.val (inducedIndex X f hf j) := l.2 _
  rw [← hl]
  generalize l.val (inducedIndex X f hf i) = z
  induction z using QuotientGroup.induction_on with
  | H a => rfl

/-- **The induced homomorphism on inverse limits** `g : varprojlim (X ⧸ U) →*
varprojlim (Y ⧸ V)`, assembled from the layer maps `inducedLayerHom`. -/
-- blueprint.tex cf:tate-les-lc(iii): passage to the limit of the induced maps
@[implicit_reducible]
noncomputable def inducedLimitHom (f : X →+ Y) (hf : Continuous f) :
    quotientLimit X →* quotientLimit Y where
  toFun l := ⟨inducedLimitVal X f hf l, fun _ _ π => inducedLimitVal_compat X f hf l π⟩
  map_one' := by
    apply ProfiniteGrp.limit_ext
    intro V
    change inducedLayerHom X f hf V ((1 : quotientLimit X).val (inducedIndex X f hf V)) = 1
    rw [show (1 : quotientLimit X).val (inducedIndex X f hf V) = 1 from rfl, map_one]
  map_mul' l l' := by
    apply ProfiniteGrp.limit_ext
    intro V
    change inducedLayerHom X f hf V ((l * l').val (inducedIndex X f hf V))
      = inducedLayerHom X f hf V (l.val (inducedIndex X f hf V))
        * inducedLayerHom X f hf V (l'.val (inducedIndex X f hf V))
    rw [show (l * l').val (inducedIndex X f hf V)
        = l.val (inducedIndex X f hf V) * l'.val (inducedIndex X f hf V) from rfl, map_mul]

omit [T2Space X] [T2Space Y] in
/-- **The induced map on inverse-limit presentations.** A *continuous* additive
homomorphism `f : X →+ Y` induces, via the layerwise maps `X ⧸ f⁻¹(V) → Y ⧸ V`
(well defined because `f⁻¹(V)` is an open subgroup), a continuous homomorphism
`g` on the inverse limits that is compatible with the presentation isomorphisms
(`g ∘ presentation X = presentation Y ∘ f`) and commutes with the assembled
layer projectors (`g ∘ retAddHom X = retAddHom Y ∘ g`).

The second property is the passage-to-the-limit of the finite-layer naturality
`finitePSylowProjector_naturality` / `projConst_smul_eq`: on layer `V` the image
`f̄ (l.val (f⁻¹ V))` lies in `Y ⧸ V` with order dividing the exponent of the
source layer `X ⧸ f⁻¹(V)`, so the two Bézout exponents `layerConst` agree on it.

This existential packages exactly the inverse-limit functoriality content that
the naturality theorem consumes; its proof is deferred to the follow-up task. -/
-- blueprint.tex cf:tate-les-lc(iii) (~7575-7583): continuous f induces compatible
-- maps of finite layers; each layer square commutes; pass to the limit.
theorem exists_inducedLimitHom (p : ℕ) (hp : p.Prime) (f : X →+ Y)
    (hf : Continuous f) :
    ∃ g : Additive (quotientLimit X) →+ Additive (quotientLimit Y),
      (∀ x : X, g ((presentation X).toAddEquiv x)
          = (presentation Y).toAddEquiv (f x)) ∧
      (∀ a, g (retAddHom X p hp a) = retAddHom Y p hp (g a)) := by
  refine ⟨(inducedLimitHom X f hf).toAdditive, ?_, ?_⟩
  · -- Presentation compatibility: canonicity of `toLimit`.
    intro x
    simp only [MonoidHom.coe_toAdditive, Function.comp_apply]
    refine congrArg Additive.ofMul ?_
    apply ProfiniteGrp.limit_ext
    intro V
    change inducedLayerHom X f hf V
        ((Additive.toMul ((presentation X).toAddEquiv x)).val (inducedIndex X f hf V))
      = (Additive.toMul ((presentation Y).toAddEquiv (f x))).val V
    rw [presentation_toMul_val (X := X) p x, presentation_toMul_val (X := Y) p (f x)]
    rfl
  · -- Commutation with the assembled projectors: layerwise `projConst_smul_eq`.
    intro a
    simp only [retAddHom, MonoidHom.coe_toAdditive, Function.comp_apply]
    refine congrArg Additive.ofMul ?_
    set l : quotientLimit X := Additive.toMul a with hl
    apply ProfiniteGrp.limit_ext
    intro V
    set U : OpenNormalSubgroup (asProfiniteGrp X) := inducedIndex X f hf V with hU
    -- LHS component: `f̄_V ((l.val U) ^ layerConst X p U)`.
    change inducedLayerHom X f hf V ((l.val U) ^ layerConst X p U)
      = ((inducedLimitHom X f hf) l).val V ^ layerConst Y p V
    rw [map_zpow]
    set w : (quotientDiagram Y).obj V := inducedLayerHom X f hf V (l.val U) with hw
    have hval : ((inducedLimitHom X f hf) l).val V = w := rfl
    rw [hval]
    -- `w` has order dividing the exponent of the source layer `X ⧸ U`.
    have hord : addOrderOf (Additive.ofMul w)
        ∣ AddMonoid.exponent (Additive ((quotientDiagram X).obj U)) := by
      have h1 : orderOf w ∣ orderOf (l.val U) := by
        rw [hw]; exact orderOf_map_dvd _ _
      have h2 : orderOf (l.val U) ∣ Monoid.exponent ((quotientDiagram X).obj U) :=
        Monoid.order_dvd_exponent _
      calc addOrderOf (Additive.ofMul w) = orderOf w := addOrderOf_ofMul_eq_orderOf _
        _ ∣ orderOf (l.val U) := h1
        _ ∣ Monoid.exponent ((quotientDiagram X).obj U) := h2
        _ = AddMonoid.exponent (Additive ((quotientDiagram X).obj U)) := rfl
    have hpc := projConst_smul_eq (H := Additive ((quotientDiagram X).obj U))
      (K := Additive ((quotientDiagram Y).obj V)) hp (y := Additive.ofMul w) hord
    have := congrArg Additive.toMul hpc
    simpa [layerConst] using this

omit [T2Space X] [T2Space Y] in
/-- **Naturality of the canonical `p`-Sylow retraction** (blueprint
`\label{cf:tate-les-lc}`(iii), blueprint.tex ~7575–7583): for every *continuous*
additive homomorphism `f : X →+ Y` of profinite abelian groups,
`pSylowRetraction p Y ∘ f = f ∘ pSylowRetraction p X`. This is the property that
makes the `p`-Sylow functor exact.

The proof is the iso-cancellation glue: `pSylowRetraction` is conjugation of the
assembled limit projector `retAddHom` by the presentation isomorphism, so
naturality follows from the induced map `g` of `exists_inducedLimitHom` being
compatible with the presentations and commuting with `retAddHom`. -/
-- blueprint.tex cf:tate-les-lc(iii): naturality of the profinite p-Sylow retraction
theorem pSylowRetraction_naturality (p : ℕ) (hp : p.Prime) (f : X →+ Y)
    (hf : Continuous f) :
    (pSylowRetraction Y p hp).comp f = f.comp (pSylowRetraction X p hp) := by
  obtain ⟨g, hc, hn⟩ := exists_inducedLimitHom (X := X) p hp f hf
  ext x
  simp only [AddMonoidHom.comp_apply, pSylowRetraction, AddEquiv.coe_toAddMonoidHom]
  -- Goal: eY.symm (rY (eY (f x))) = f (eX.symm (rX (eX x)))
  have hcx := hc x
  have hnx := hn ((presentation X).toAddEquiv x)
  have h1 := hc ((presentation X).toAddEquiv.symm
    (retAddHom X p hp ((presentation X).toAddEquiv x)))
  rw [AddEquiv.apply_symm_apply, hnx, hcx] at h1
  -- h1 : rY (eY (f x)) = eY (f (eX.symm (rX (eX x))))
  rw [h1, AddEquiv.symm_apply_apply]

end Naturality

end CFT.ClassFormations
