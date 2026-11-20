/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneCounit

public import CFT.RepresentationTheory.Homological.ContCohomology.CorestrictionLimit


/-!
# Double-coset index infrastructure: the `K`-coset refinement over `(K ⊔ U)`-cosets

This module supplies the pure finite/discrete group-theoretic index-set facts used to
partition the two composite sums appearing in the `hmem` transversal matching over the
double cosets `(K ⊔ U) \ G` (see `profinite-cohom-18-2-4-1-1-1-2-4-1`).

For `[Group G]`, a normal subgroup `U ⊴ G` and an arbitrary subgroup `K ≤ G` we build:

* `corLayerRefine K U` — the **refinement map** `rightCosets K → rightCosets (K ⊔ U)`
  sending the `K`-right-coset `K·g` to the `(K ⊔ U)`-right-coset `(K ⊔ U)·g`
  (well defined because `K ≤ K ⊔ U`).
* `corLayerFiberEquiv c` — for a fixed `(K ⊔ U)`-right-coset `c`, an **explicit bijection**
  between the fiber `{q // corLayerRefine K U q = c}` of the refinement map over `c` and
  the right-coset quotient `rightCosets (K.subgroupOf U)` (the cosets of `K ⊓ U`, viewed
  inside `U`, i.e. `(U ∩ K) \ U`, of size `|U| / |U ∩ K|`).  This is the right-coset
  incarnation of the second-isomorphism-theorem coset count `K \ (K U) ≃ (K ∩ U) \ U`.
* `corLayerFiber_nat_card` — the resulting fiber-cardinality identity.

`rightCosets H` and the transversal machinery are reused from
`CFT/ProfiniteCohomology/TateNegOneCounit.lean`.

Note on the `subgroupOf` orientation: the parent task writes the fiber as
`(U.subgroupOf K) \ U`; the mathematically correct object (right cosets *inside `U`* of
the intersection `K ∩ U`, count `|U| / |U ∩ K|`) is `rightCosets (K.subgroupOf U)`, and
that is what is provided here.  Both subgroups have the same order `|K ∩ U|`.
-/

@[expose] public section


namespace ContinuousCohomology

universe u

variable {G : Type u} [Group G] (K U : Subgroup G) [U.Normal]

-- === Deliverable 1 (right-coset third-iso descent for the corestriction layer) ===

/-- The comap of the finite corestriction layer `corLayerSubgroup K U = KU/U`
along `mk' U : G → G/U` is exactly `K ⊔ U = KU`.  This is
`(K.map f).comap f = K ⊔ f.ker` for `f = mk' U`, whose kernel is `U`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — `π⁻¹(KU/U) = KU`
theorem comap_mk'_corLayerSubgroup :
    (corLayerSubgroup K U).comap (QuotientGroup.mk' U) = K ⊔ U := by
  change (K.map (QuotientGroup.mk' U)).comap (QuotientGroup.mk' U) = K ⊔ U
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']

/-- **Right-coset bijection** `rightCosets (corLayerSubgroup K U) ≃ rightCosets (K ⊔ U)`.

A right coset of the layer `KU/U` in `G/U`, represented by `gU`, corresponds to
the double coset `KU·g` in `G`.  The forward map lifts a class through
`Quotient.out : G/U → G`; the inverse pushes a representative down through
`mk' U : G → G/U`.  Well-definedness both ways uses
`comap_mk'_corLayerSubgroup`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — right-coset third-iso descent
noncomputable def corLayerRightCosetEquiv :
    rightCosets (corLayerSubgroup K U) ≃ rightCosets (K ⊔ U) where
  toFun :=
    Quotient.map (Quotient.out : G ⧸ U → G) (by
      intro a b hab
      simp only [QuotientGroup.rightRel_apply] at hab ⊢
      rw [← comap_mk'_corLayerSubgroup K U, Subgroup.mem_comap, map_mul, map_inv]
      have ha : (QuotientGroup.mk' U) (Quotient.out a) = a := by
        rw [QuotientGroup.mk'_apply]; exact Quotient.out_eq a
      have hb : (QuotientGroup.mk' U) (Quotient.out b) = b := by
        rw [QuotientGroup.mk'_apply]; exact Quotient.out_eq b
      rw [ha, hb]; exact hab)
  invFun :=
    Quotient.map (QuotientGroup.mk : G → G ⧸ U) (by
      intro a b hab
      simp only [QuotientGroup.rightRel_apply] at hab ⊢
      change (QuotientGroup.mk' U) b * ((QuotientGroup.mk' U) a)⁻¹ ∈ corLayerSubgroup K U
      rw [← map_inv, ← map_mul]
      rw [← comap_mk'_corLayerSubgroup K U, Subgroup.mem_comap] at hab
      exact hab)
  left_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | h x =>
      change Quotient.mk _ (QuotientGroup.mk (Quotient.out x)) = Quotient.mk _ x
      congr 1
      exact Quotient.out_eq x
  right_inv := by
    intro d
    induction d using Quotient.inductionOn with
    | h g =>
      change Quotient.mk _ (Quotient.out (QuotientGroup.mk g : G ⧸ U)) = Quotient.mk _ g
      apply Quotient.sound
      simp only [QuotientGroup.rightRel_apply]
      set a : G := Quotient.out (QuotientGroup.mk g : G ⧸ U) with ha
      have hu : a⁻¹ * g ∈ U := by
        rw [← QuotientGroup.eq]
        rw [ha]; exact (Quotient.out_eq (QuotientGroup.mk g : G ⧸ U))
      have hconj : g * a⁻¹ ∈ U := by
        have hc := (‹U.Normal›).conj_mem _ hu g
        have heq : g * (a⁻¹ * g) * g⁻¹ = g * a⁻¹ := by group
        rwa [heq] at hc
      exact Subgroup.mem_sup_right hconj

theorem corLayerRightCosetEquiv_mk (x : G ⧸ U) :
    corLayerRightCosetEquiv K U
        (Quotient.mk (QuotientGroup.rightRel (corLayerSubgroup K U)) x)
      = Quotient.mk (QuotientGroup.rightRel (K ⊔ U)) (Quotient.out x) := rfl

/-- The double-`Quotient.out` lift `rightCosets (corLayerSubgroup K U) → G`:
first `Quotient.out` to the layer representative in `G/U`, then `Quotient.out`
to `G`.

`@[implicit_reducible]`: a transparent wrapper — a composite of two `Quotient.out`s. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — double-out transversal lift
@[implicit_reducible]
noncomputable def corLayerLiftToG (c : rightCosets (corLayerSubgroup K U)) : G :=
  Quotient.out (Quotient.out c : G ⧸ U)

/-- The double-out lift represents the same `(K⊔U)`-right coset as the chosen
image class. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — out-compatibility (class form)
theorem corLayerRightCosetEquiv_liftToG
    (c : rightCosets (corLayerSubgroup K U)) :
    (Quotient.mk _ (corLayerLiftToG K U c) : rightCosets (K ⊔ U))
      = corLayerRightCosetEquiv K U c := by
  conv_rhs => rw [← Quotient.out_eq c, corLayerRightCosetEquiv_mk]
  rfl

/-- **`Quotient.out`-compatibility (element form).**  The chosen
`(K⊔U)`-transversal representative `Quotient.out (corLayerRightCosetEquiv c)` and
the double-`out` lift `corLayerLiftToG c` differ by a left `(K⊔U)`-multiple:
`Quotient.out (corLayerRightCosetEquiv c) * (corLayerLiftToG c)⁻¹ ∈ K ⊔ U`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — out-compatibility (element form)
theorem corLayerRightCosetEquiv_out_mem
    (c : rightCosets (corLayerSubgroup K U)) :
    Quotient.out (corLayerRightCosetEquiv K U c) * (corLayerLiftToG K U c)⁻¹ ∈ K ⊔ U := by
  have h : (Quotient.mk _ (corLayerLiftToG K U c) : rightCosets (K ⊔ U))
      = Quotient.mk _ (Quotient.out (corLayerRightCosetEquiv K U c)) := by
    rw [corLayerRightCosetEquiv_liftToG, Quotient.out_eq]
  have hex := Quotient.exact h
  simp only [QuotientGroup.rightRel_apply] at hex
  exact hex


-- === Deliverable 2 (K-coset refinement over (K ⊔ U)-cosets and fiber bijection) ===

/-- **Coset refinement map** `rightCosets K → rightCosets (K ⊔ U)`, `K·g ↦ (K ⊔ U)·g`.
Well defined because `K ≤ K ⊔ U`, so a `K`-right-coset lies in a unique `(K ⊔ U)`-coset. -/
-- blueprint.tex foundations:tate-cor-res — K-cosets refine (K⊔U)-cosets
def corLayerRefine (q : rightCosets K) : rightCosets (K ⊔ U) :=
  Quotient.liftOn q (fun g => Quotient.mk (QuotientGroup.rightRel (K ⊔ U)) g)
    (fun _ _ hab => Quotient.sound (QuotientGroup.rightRel_apply.mpr
      (Subgroup.mem_sup_left (QuotientGroup.rightRel_apply.mp hab))))

omit [U.Normal] in
@[simp]
lemma corLayerRefine_mk (g : G) :
    corLayerRefine K U (Quotient.mk (QuotientGroup.rightRel K) g)
      = Quotient.mk (QuotientGroup.rightRel (K ⊔ U)) g := rfl

/-- Underlying map of the fiber bijection: sends the `(K ⊓ U)`-in-`U` right-coset of `u`
to the `K`-right-coset of `u · c.out`. -/
-- blueprint.tex foundations:tate-cor-res — fiber map (K∩U)\U → K\G
noncomputable def corLayerFiberFun (c : rightCosets (K ⊔ U)) :
    rightCosets (K.subgroupOf U) → rightCosets K :=
  fun x => Quotient.liftOn x
    (fun u => Quotient.mk (QuotientGroup.rightRel K) ((↑u : G) * c.out))
    (fun a b hab => Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
      have hmem : ((↑b : G) * (↑a : G)⁻¹) ∈ K := by
        simpa using Subgroup.mem_subgroupOf.mp (QuotientGroup.rightRel_apply.mp hab)
      have hgoal : ((↑b : G) * c.out) * ((↑a : G) * c.out)⁻¹ = (↑b : G) * (↑a : G)⁻¹ := by
        group
      rw [hgoal]; exact hmem)))

omit [U.Normal] in
@[simp]
lemma corLayerFiberFun_mk (c : rightCosets (K ⊔ U)) (u : ↥U) :
    corLayerFiberFun K U c (Quotient.mk (QuotientGroup.rightRel (K.subgroupOf U)) u)
      = Quotient.mk (QuotientGroup.rightRel K) ((↑u : G) * c.out) := rfl

omit [U.Normal] in
/-- The fiber map really does land in the fiber over `c`. -/
lemma corLayerRefine_corLayerFiberFun (c : rightCosets (K ⊔ U))
    (x : rightCosets (K.subgroupOf U)) :
    corLayerRefine K U (corLayerFiberFun K U c x) = c := by
  induction x using Quotient.inductionOn with
  | _ u =>
    rw [corLayerFiberFun_mk, corLayerRefine_mk]
    conv_rhs => rw [← Quotient.out_eq c]
    refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
    have heq : c.out * ((↑u : G) * c.out)⁻¹ = ((↑u : G))⁻¹ := by group
    rw [heq]
    exact Subgroup.mem_sup_right (U.inv_mem u.property)

/-- **Fiber bijection.** For a fixed `(K ⊔ U)`-right-coset `c`, the `K`-right-cosets lying
inside `c` are in bijection with `rightCosets (K.subgroupOf U) = (K ⊓ U) \ U`.  This is the
right-coset second-isomorphism count `K \ (K U) ≃ (K ∩ U) \ U`. -/
-- blueprint.tex foundations:tate-cor-res — fiber ≃ (U∩K)\U
noncomputable def corLayerFiberEquiv (c : rightCosets (K ⊔ U)) :
    rightCosets (K.subgroupOf U) ≃ { q : rightCosets K // corLayerRefine K U q = c } :=
  Equiv.ofBijective
    (fun x => ⟨corLayerFiberFun K U c x, corLayerRefine_corLayerFiberFun K U c x⟩)
    ⟨by
      -- injective
      intro x y hxy
      have hxy' : corLayerFiberFun K U c x = corLayerFiberFun K U c y :=
        congrArg Subtype.val hxy
      clear hxy
      revert hxy'
      refine Quotient.inductionOn₂ x y ?_
      intro u₁ u₂ hxy'
      rw [corLayerFiberFun_mk, corLayerFiberFun_mk] at hxy'
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      rw [Subgroup.mem_subgroupOf]
      have hr : ((↑u₂ : G) * c.out) * ((↑u₁ : G) * c.out)⁻¹ ∈ K :=
        QuotientGroup.rightRel_apply.mp (Quotient.exact hxy')
      have heq : ((↑u₂ : G) * c.out) * ((↑u₁ : G) * c.out)⁻¹ = (↑u₂ : G) * (↑u₁ : G)⁻¹ := by
        group
      rw [heq] at hr
      simpa using hr, by
      -- surjective
      rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn with
      | _ g =>
        have hq2 : Quotient.mk (QuotientGroup.rightRel (K ⊔ U)) g = c := by
          rw [← corLayerRefine_mk K U g]; exact hq
        -- g * c.out⁻¹ ∈ K ⊔ U
        have h1 : c.out * g⁻¹ ∈ (K ⊔ U) :=
          QuotientGroup.rightRel_apply.mp
            (Quotient.exact (hq2.trans (Quotient.out_eq c).symm))
        have hr : g * (c.out)⁻¹ ∈ (K ⊔ U) := by
          simpa using (K ⊔ U).inv_mem h1
        rw [← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at hr
        obtain ⟨k, hk, u, hu, hku⟩ := hr
        refine ⟨Quotient.mk (QuotientGroup.rightRel (K.subgroupOf U)) ⟨u, hu⟩, ?_⟩
        apply Subtype.ext
        change corLayerFiberFun K U c (Quotient.mk _ ⟨u, hu⟩)
          = Quotient.mk (QuotientGroup.rightRel K) g
        rw [corLayerFiberFun_mk]
        refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
        have hgoal : g * (((⟨u, hu⟩ : ↥U) : G) * c.out)⁻¹ = (g * (c.out)⁻¹) * u⁻¹ := by
          group
        rw [hgoal, ← hku]
        have hkk : (k * u) * u⁻¹ = k := by group
        rw [hkk]; exact hk⟩

/-- The underlying `K`-coset of `corLayerFiberEquiv c x` is `corLayerFiberFun c x` (API lemma:
consumers rewrite with it instead of unfolding `corLayerFiberEquiv`). -/
lemma corLayerFiberEquiv_apply_coe (c : rightCosets (K ⊔ U)) (x : rightCosets (K.subgroupOf U)) :
    ((corLayerFiberEquiv K U c x : { q : rightCosets K // corLayerRefine K U q = c }) :
      rightCosets K) = corLayerFiberFun K U c x :=
  rfl

/-- **Fiber cardinality.** The fiber of the refinement map over any `(K ⊔ U)`-coset has the
same cardinality as `(K ⊓ U) \ U`, namely `|U| / |U ∩ K|`. -/
-- blueprint.tex foundations:tate-cor-res — fiber count |U|/|U∩K|
lemma corLayerFiber_nat_card (c : rightCosets (K ⊔ U)) :
    Nat.card { q : rightCosets K // corLayerRefine K U q = c }
      = Nat.card (rightCosets (K.subgroupOf U)) :=
  Nat.card_congr (corLayerFiberEquiv K U c).symm


-- === Deliverable 3 (cardinality / fiber-count identities) ===

omit [U.Normal] in
/-- Positivity of a subgroup's finite cardinality: the identity inhabits `↥H`. -/
lemma card_subgroup_pos {H : Subgroup G} [Finite ↥H] : 0 < Nat.card ↥H :=
  Nat.card_pos_iff.2 ⟨⟨⟨1, H.one_mem⟩⟩, ‹_›⟩

omit [U.Normal] in
/-- Positivity of a right-coset quotient's finite cardinality: the trivial coset
    inhabits `rightCosets H`. -/
lemma card_rightCosets_pos {H : Subgroup G} [Finite (rightCosets H)] :
    0 < Nat.card (rightCosets H) :=
  Nat.card_pos_iff.2 ⟨⟨Quotient.mk _ (1 : G)⟩, ‹_›⟩

/-- **Lagrange right-coset count.**  For a finite group, the number of right cosets of
`H` equals `|G| / |H|`.  Reuses the right transversal bijection
`↥H × rightCosets H ≃ G`. -/
-- blueprint.tex foundations:tate-cor-res — |H\G| = |G|/|H|
theorem card_rightCosets_eq {G' : Type*} [Group G'] [Finite G'] (H : Subgroup G') :
    Nat.card (rightCosets H) = Nat.card G' / Nat.card ↥H := by
  have h : Nat.card ↥H * Nat.card (rightCosets H) = Nat.card G' := by
    have := Nat.card_congr (rightTransversalEquiv H)
    rwa [Nat.card_prod] at this
  rw [← h, Nat.mul_div_cancel_left _ (card_subgroup_pos (H := H))]

/-- **Corestriction-layer coset count** (Deliverable 1 card form):
`|(KU/U) \ (G/U)| = |G| / |KU|`, via the deliverable-1 equiv
`rightCosets (corLayerSubgroup K U) ≃ rightCosets (K ⊔ U)` and the Lagrange count. -/
-- blueprint.tex profinite-cohom:functor-limit (c) — |corLayer cosets| = |G|/|KU|
theorem card_rightCosets_corLayerSubgroup [Finite G] :
    Nat.card (rightCosets (corLayerSubgroup K U))
      = Nat.card G / Nat.card ↥(K ⊔ U) := by
  rw [Nat.card_congr (corLayerRightCosetEquiv K U), card_rightCosets_eq]

/-- **`K`-coset count** (Deliverable 2 card form): `|K \ G| = |G| / |K|`. -/
-- blueprint.tex foundations:tate-cor-res — |K\G| = |G|/|K|
theorem card_rightCosets_K [Finite G] :
    Nat.card (rightCosets K) = Nat.card G / Nat.card ↥K :=
  card_rightCosets_eq K

/-- **Fiber-count consistency identity.**  The total number of `K`-right-cosets equals the
number of `(K ⊔ U)`-right-cosets times the common fiber size
`|rightCosets (K.subgroupOf U)| = |U| / |U ∩ K|`.  Proved by summing the deliverable-2
fiber bijection over the Sigma decomposition of `rightCosets K` by the refinement map. -/
-- blueprint.tex foundations:tate-cor-res — fiber-count consistency
theorem card_rightCosets_K_eq_mul [Finite G] :
    Nat.card (rightCosets K)
      = Nat.card (rightCosets (K ⊔ U))
          * Nat.card (rightCosets (K.subgroupOf U)) := by
  have := Fintype.ofFinite (rightCosets (K ⊔ U))
  have e : rightCosets K ≃ Σ c : rightCosets (K ⊔ U), { q // corLayerRefine K U q = c } :=
    (Equiv.sigmaFiberEquiv (corLayerRefine K U)).symm
  have hf : ∀ c : rightCosets (K ⊔ U),
      Nat.card { q : rightCosets K // corLayerRefine K U q = c }
        = Nat.card (rightCosets (K.subgroupOf U)) :=
    fun c => Nat.card_congr (corLayerFiberEquiv K U c).symm
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [hf]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

omit [U.Normal] in
/-- `|K.subgroupOf U| = |K ⊓ U|` (right coset intersection inside `U`). -/
lemma card_subgroupOf_left :
    Nat.card ↥(K.subgroupOf U) = Nat.card ↥(K ⊓ U) := by
  have e1 : ↥(K.subgroupOf U) ≃ ↥((K ⊓ U).subgroupOf U) :=
    Equiv.subtypeEquivRight (fun x => by rw [Subgroup.inf_subgroupOf_right])
  exact (Nat.card_congr e1).trans
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right)).toEquiv)

omit [U.Normal] in
/-- `|U.subgroupOf K| = |U ⊓ K|` (right coset intersection inside `K`). -/
lemma card_subgroupOf_right :
    Nat.card ↥(U.subgroupOf K) = Nat.card ↥(U ⊓ K) := by
  have e1 : ↥(U.subgroupOf K) ≃ ↥((U ⊓ K).subgroupOf K) :=
    Equiv.subtypeEquivRight (fun x => by rw [Subgroup.inf_subgroupOf_right])
  exact (Nat.card_congr e1).trans
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right)).toEquiv)

omit [U.Normal] in
/-- The two orientations of the intersection-subgroup have equal cardinality:
`|U.subgroupOf K| = |K.subgroupOf U|` (both count `|U ∩ K| = |K ∩ U|`). -/
lemma card_subgroupOf_comm :
    Nat.card ↥(U.subgroupOf K) = Nat.card ↥(K.subgroupOf U) := by
  rw [card_subgroupOf_left, card_subgroupOf_right]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by rw [inf_comm]))

/-- **Product formula for `|KU|`** (Deliverable 3 card form).  For `U` normal,
`|K ⊔ U| = |K| · |U| / |U ∩ K|`, where `|U ∩ K| = |U.subgroupOf K|`.  Derived from the
coset counts and the fiber-count consistency identity by cancellation. -/
-- blueprint.tex foundations:tate-cor-res — |KU| = |K||U|/|U∩K|
theorem card_sup_eq [Finite G] :
    Nat.card ↥(K ⊔ U)
      = Nat.card ↥K * Nat.card ↥U / Nat.card ↥(U.subgroupOf K) := by
  have hA : Nat.card ↥K * Nat.card (rightCosets K) = Nat.card G := by
    have := Nat.card_congr (rightTransversalEquiv K); rwa [Nat.card_prod] at this
  have hB : Nat.card ↥(K ⊔ U) * Nat.card (rightCosets (K ⊔ U)) = Nat.card G := by
    have := Nat.card_congr (rightTransversalEquiv (K ⊔ U)); rwa [Nat.card_prod] at this
  have hC : Nat.card ↥(K.subgroupOf U)
        * Nat.card (rightCosets (K.subgroupOf U)) = Nat.card ↥U := by
    have := Nat.card_congr (rightTransversalEquiv (K.subgroupOf U))
    rwa [Nat.card_prod] at this
  have hD := card_rightCosets_K_eq_mul K U
  have hcancel : Nat.card ↥(K ⊔ U)
      = Nat.card ↥K * Nat.card (rightCosets (K.subgroupOf U)) := by
    have hpos : 0 < Nat.card (rightCosets (K ⊔ U)) := card_rightCosets_pos
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc Nat.card ↥(K ⊔ U) * Nat.card (rightCosets (K ⊔ U))
        = Nat.card G := hB
      _ = Nat.card ↥K * Nat.card (rightCosets K) := hA.symm
      _ = Nat.card ↥K * (Nat.card (rightCosets (K ⊔ U))
            * Nat.card (rightCosets (K.subgroupOf U))) := by rw [hD]
      _ = Nat.card ↥K * Nat.card (rightCosets (K.subgroupOf U))
            * Nat.card (rightCosets (K ⊔ U)) := by ring
  have hprod : Nat.card ↥(K ⊔ U) * Nat.card ↥(U.subgroupOf K)
      = Nat.card ↥K * Nat.card ↥U := by
    rw [card_subgroupOf_comm, hcancel]
    calc Nat.card ↥K * Nat.card (rightCosets (K.subgroupOf U))
            * Nat.card ↥(K.subgroupOf U)
        = Nat.card ↥K * (Nat.card ↥(K.subgroupOf U)
            * Nat.card (rightCosets (K.subgroupOf U))) := by ring
      _ = Nat.card ↥K * Nat.card ↥U := by rw [hC]
  rw [← hprod, Nat.mul_div_cancel _ (card_subgroup_pos (H := U.subgroupOf K))]

end ContinuousCohomology
