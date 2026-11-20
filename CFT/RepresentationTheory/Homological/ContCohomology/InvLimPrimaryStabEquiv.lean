/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.InvLimPrimaryFiniteSylow

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroPadicBridge

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylow

public import CFT.RepresentationTheory.Homological.ContCohomology.TateProfiniteNormMult


/-!
# Stabilisation `AddEquiv` for `invLimPrimary` (finite pro-`p`-Sylow branch)
(`dual-5-3-1-1-2-2-1-1-1-2-1-1`)

Coefficient-dependent completion of deliverables 2 and 3 of the parent
`dual-5-3-1-1-2-2-1-1-1-2-1`. The group-theoretic backbone is proved in
`CFT/ProfiniteCohomology/InvLimPrimaryFiniteSylow.lean`:

* `exists_bound_pow_not_dvd` — the `p`-part bound `N`;
* `exists_stabilising_openNormal` — an open normal `U₁` with, for every open
  normal `V ≤ U₁`, `¬ p ∣ [U₁ : V]` (relative index prime to `p`).

This module turns that backbone into the **stabilisation `AddEquiv`**
`invLimPrimary (normFiltration A) p ≃+ (A^G / B_{U₁})(p)` (evaluation at the
stabilising layer `U₁`).

## Design note (module-instance diamond)

The invariants carrier is spelled `(Rep.invariantsFunctor ℤ G).obj A`
throughout — **not** the bare `A.ρ.invariants` — so that the `Module ℤ`
instance on the quotients `A^G / B_l` matches the one carried by
`normFiltration A` and by the components of `invLimPrimary (normFiltration A) p`.
Writing `↥A.ρ.invariants` instead re-synthesises `AddCommGroup.toIntModule`,
which is not definitionally the `A.hV2` instance the filtration uses, and the
`AddEquiv` fails to typecheck (cf. the same choice in
`TateProfiniteSeamZeroDeltaBridgeCompat.lean` l.197 and
`TateProfiniteZeroPadicBridge.lean` l.318).

## Contents

* `normFiltrationQuotAddHom` — the additive transition map `A^G/B_V →+ A^G/B_U`
  for `V ≤ U` (the `qm` transition of `invLim`, phrased purely additively).
* `normFiltrationPrimaryTransition_bijective` — **step 1** (deferred to child
  `dual-5-3-1-1-2-2-1-1-1-2-1-1-1`): for `V ≤ U₁` with `p ∤ [U₁:V]`, the induced
  map on `p`-primary components is a bijection. The SES
  `0 → B_{U₁}/B_V → A^G/B_V → A^G/B_{U₁} → 0` has prime-to-`p` (finite) kernel,
  and `AddCommGroup.primaryComponent · p` is an exact functor on finite abelian
  groups (`exact_primaryComponentMap`), so the induced map on `(·)(p)` is iso.
* `evalPrimaryHom` — the evaluation homomorphism `g ↦ g U₁`.
* `evalPrimaryHom_bijective` — **step 2** (deferred to child
  `dual-5-3-1-1-2-2-1-1-1-2-1-1-2`): the evaluation is bijective, using the
  transition isos below `U₁` and cofinality of `{V ≤ U₁}` in the directed set of
  all open normals (`V ⊓ U₁ ≤ V, U₁`).
* `invLimPrimaryStabEquiv` — the packaged evaluation `AddEquiv`.
* `exists_invLimPrimaryStabEquiv` — existence of a stabilising `U₁` together with
  the equiv, given the finite pro-`p`-Sylow hypothesis `hG`.

The naturality clause of deliverable 3 is the sibling child
`dual-5-3-1-1-2-2-1-1-1-2-1-2`.

-- blueprint.tex profinite-cohom:topology (ii)
-- (invLimPrimary stabilises when the pro-p-Sylow is finite)
-/

@[expose] public section

open ClassFieldTheory

namespace ContinuousCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- The **additive transition map** `A^G / B_V →+ A^G / B_U` for `V ≤ U`, induced
by the identity of `A^G` and the filtration inclusion `normFiltration_mono`. This
is the additive shadow of `normFiltrationQuotientMap` and the `qm` transition
cutting out `invLim (normFiltration A)`.
-- blueprint.tex profinite-cohom:topology (ii) (quotient transition A^G/B_V → A^G/B_U) -/
noncomputable def normFiltrationQuotAddHom (A : Rep ℤ G) {V U : OpenNormalSubgroup G}
    (hVU : (V : Subgroup G) ≤ (U : Subgroup G)) :
    (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A V) →+
      (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A U) :=
  QuotientAddGroup.map (normFiltration A V) (normFiltration A U) (AddMonoidHom.id _)
    (by rw [AddSubgroup.comap_id]; exact normFiltration_mono A hVU)

-- `normFiltrationQuotAddHom` is the transparent wrapper
-- `QuotientAddGroup.map _ _ (AddMonoidHom.id _) _` (the same shape as `qm`, which is tagged);
-- tagging it keeps its consumers free of transparency seams (PORT_STANDARD §2).
attribute [implicit_reducible] normFiltrationQuotAddHom

/-- **Prime-to-order vanishing of a `p`-primary component.** If a group `X` is
annihilated by some `n` prime to `p`, then its `p`-primary component `X(p)` is
trivial: an element `z ∈ X(p)` has `p^k • z = 0` and `n • z = 0`, and `gcd(p^k, n) = 1`
forces `addOrderOf z = 1`, i.e. `z = 0`. -/
theorem primaryComponent_subsingleton_of_smul {X : Type*} [AddCommGroup X]
    {p n : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) (hn : ∀ x : X, n • x = 0) :
    Subsingleton (AddCommGroup.primaryComponent X p) := by
  refine ⟨fun a b => ?_⟩
  suffices h : ∀ z : ↥(AddCommGroup.primaryComponent X p), (z : X) = 0 by
    exact Subtype.ext ((h a).trans (h b).symm)
  intro z
  obtain ⟨k, hk⟩ := (AddCommGroup.mem_primaryComponent).mp z.property
  have h1 : addOrderOf (z : X) ∣ p ^ k := addOrderOf_dvd_of_nsmul_eq_zero hk
  have h2 : addOrderOf (z : X) ∣ n := addOrderOf_dvd_of_nsmul_eq_zero (hn _)
  have hcop : Nat.Coprime (p ^ k) n :=
    Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpn)
  have hdvd1 : addOrderOf (z : X) ∣ 1 := hcop ▸ Nat.dvd_gcd h1 h2
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1)

/-- **A surjection with `p`-primary-trivial kernel is bijective on `p`-primary components.**
For a surjective `f : X →+ Y` of torsion groups whose kernel has trivial `p`-primary component,
`f(p) : X(p) → Y(p)` is bijective: injective by exactness of `K(p) → X(p) → Y(p)` with `K(p) = 0`,
surjective by right exactness of `·(p)` (`exact_primaryComponentMap` against `Y → 0`). -/
theorem primaryComponentMap_bijective_of_surjective {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] (f : X →+ Y) {p : ℕ} (hp : p.Prime) (htorK : IsAddTorsion f.ker)
    (htorX : IsAddTorsion X) (hsurj : Function.Surjective f)
    (hker : Subsingleton (AddCommGroup.primaryComponent f.ker p)) :
    Function.Bijective (primaryComponentMap f p) := by
  refine ⟨?_, ?_⟩
  · -- **Injective.** Exactness of `K(p) → X(p) → Y(p)` with `K(p) = 0`.
    have hexactK : Function.Exact f.ker.subtype f := by
      intro y
      constructor
      · intro hy; exact ⟨⟨y, AddMonoidHom.mem_ker.mpr hy⟩, rfl⟩
      · rintro ⟨⟨z, hz⟩, rfl⟩; exact AddMonoidHom.mem_ker.mp hz
    have hpc := exact_primaryComponentMap htorK hp f.ker.subtype f hexactK
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨t, ht⟩ := (hpc w).mp hw
    rw [← ht, Subsingleton.elim t 0, map_zero]
  · -- **Surjective.** `f` is surjective, so `f(p)` is surjective (right exactness of `·(p)`).
    have : Subsingleton (↥(AddCommGroup.primaryComponent PUnit.{1} p)) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    have hex0 : Function.Exact f (0 : Y →+ PUnit.{1}) := by
      intro z
      constructor
      · intro _; exact hsurj z
      · intro _; exact Subsingleton.elim _ _
    have hpc0 := exact_primaryComponentMap htorX hp f (0 : Y →+ PUnit.{1}) hex0
    intro y
    exact (hpc0 y).mp (Subsingleton.elim _ _)

/-- **Step 1 — the transition map is an iso on `p`-primary components below the
stabilising layer.** For `V ≤ U₁` with `[U₁ : V] = V.relIndex U₁` prime to `p`,
the induced map on `p`-primary components of the quotient transition
`A^G/B_V → A^G/B_{U₁}` is bijective.

The SES `0 → B_{U₁}/B_V → A^G/B_V → A^G/B_{U₁} → 0` has finite kernel
`B_{U₁}/B_V = B_{U₁}/[U₁:V]·B_{U₁}` whose order divides a power of `[U₁:V]` (prime
to `p`), so its `p`-primary component is trivial; the `p`-primary functor being
exact on finite abelian groups (`exact_primaryComponentMap`) then makes the
induced map both injective and surjective. Proof deferred to
`dual-5-3-1-1-2-2-1-1-1-2-1-1-1`.
-- blueprint.tex profinite-cohom:topology (ii) (transition isos below U₁; eq norm-mult-U0) -/
-- The module universe is pinned to `0` (as for `finite_tateProfiniteLayer`, which is
-- monomorphic on `Rep.{0} ℤ G`); the blueprint's coefficients are discrete f.g. `ℤ`-modules.
theorem normFiltrationPrimaryTransition_bijective (A : Rep.{0} ℤ G) [Module.Finite ℤ A]
    (hd : IsDiscrete A) (p : ℕ) [Fact p.Prime]
    {V U₁ : OpenNormalSubgroup G} (hVU : (V : Subgroup G) ≤ (U₁ : Subgroup G))
    (hp : ¬ p ∣ (V : Subgroup G).relIndex (U₁ : Subgroup G)) :
    Function.Bijective (primaryComponentMap (normFiltrationQuotAddHom A hVU) p) := by
  classical
  -- `hd` is part of the `port-source` statement but not needed by this proof.
  have _ := hd
  -- Each layer `A^G / B_l ≅ Ĥ⁰(G/l, A^l)` is finite (as in `tateProfiniteZeroPSylow_padic_bridge`).
  have hfin : ∀ l : OpenNormalSubgroup G,
      Finite (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A l) := by
    intro W
    have := finite_tateProfiniteLayer A W 0
    exact Finite.of_equiv _ (tateProfiniteLayerZeroIso A W).toLinearEquiv.toEquiv
  have hfinV := hfin V
  have hfinU := hfin U₁
  set qm := normFiltrationQuotAddHom A hVU with hqm
  have hmk : ∀ a, qm (QuotientAddGroup.mk a) = QuotientAddGroup.mk a := fun _ => rfl
  set d := (V : Subgroup G).relIndex (U₁ : Subgroup G) with hd_def
  have hpp : p.Prime := Fact.out
  have : Finite (↥qm.ker) := inferInstance
  -- The underlying quotient transition `qm` is surjective (both are quotients of `A^G`).
  have hsurj : Function.Surjective qm := by
    intro y
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨QuotientAddGroup.mk a, hmk a⟩
  -- The kernel `B_{U₁}/B_V` of `qm` is annihilated by `d = [U₁ : V]` (`norm-mult-U0`).
  have hann : ∀ x : ↥(qm.ker), d • x = 0 := by
    rintro ⟨x, hx⟩
    rw [AddMonoidHom.mem_ker] at hx
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hmk] at hx
    have ha : a ∈ normFiltration A U₁ := (QuotientAddGroup.eq_zero_iff a).mp hx
    have hda : d • a ∈ normFiltration A V := normFiltration_relIndex_smul_mem A U₁ V hVU ha
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_nsmul, ZeroMemClass.coe_zero]
    change d • (QuotientAddGroup.mk a) = 0
    exact (map_nsmul (QuotientAddGroup.mk' (normFiltration A V)) d a).symm.trans
      ((QuotientAddGroup.eq_zero_iff (d • a)).mpr hda)
  -- Since `p ∤ d` and `d` annihilates the kernel, its `p`-primary component is trivial.
  exact primaryComponentMap_bijective_of_surjective qm hpp isAddTorsion_of_finite
    isAddTorsion_of_finite hsurj (primaryComponent_subsingleton_of_smul hpp hp hann)

set_option synthInstance.maxHeartbeats 200000 in
-- The `p`-primary inverse limit `↥(invLimPrimary (normFiltration A) p)` nests
-- `primaryComponent`, `QuotientAddGroup`, `normFiltration`, and the invariants
-- submodule of a profinite `Rep`; instance search for its `AddCommGroup`
-- structure exceeds the default `synthInstance` budget (as for `invLimPrimaryMap`).
/-- The **evaluation homomorphism** `g ↦ g U₁` from the `p`-primary inverse limit
to the `p`-primary component of the single layer `A^G / B_{U₁}`. This is the map
packaged as the stabilisation `AddEquiv` once its bijectivity is established.
-- blueprint.tex profinite-cohom:topology (ii) (evaluation at the stabilising layer) -/
noncomputable def evalPrimaryHom (A : Rep ℤ G) (p : ℕ) (U₁ : OpenNormalSubgroup G) :=
  (Pi.evalAddMonoidHom
      (fun l => ↥(AddCommGroup.primaryComponent
        (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A l) p)) U₁).comp
    (invLimPrimary (normFiltration A) p).subtype

-- `evalPrimaryHom` is the transparent composite `Pi.evalAddMonoidHom _ U₁ ∘ subtype` of two
-- Mathlib maps; tagging it keeps its consumers free of transparency seams (PORT_STANDARD §2).
attribute [implicit_reducible] evalPrimaryHom

@[simp] theorem evalPrimaryHom_coe (A : Rep ℤ G) (p : ℕ) (U₁ : OpenNormalSubgroup G)
    (g : ↥(invLimPrimary (normFiltration A) p)) :
    evalPrimaryHom A p U₁ g = g.val U₁ := rfl

/-- Composition of the quotient transition maps: `normFiltrationQuotAddHom hbc ∘
normFiltrationQuotAddHom hab = normFiltrationQuotAddHom (hab.trans hbc)`. -/
theorem normFiltrationQuotAddHom_comp_apply (A : Rep ℤ G) {a b c : OpenNormalSubgroup G}
    (hab : (a : Subgroup G) ≤ (b : Subgroup G)) (hbc : (b : Subgroup G) ≤ (c : Subgroup G))
    (x : ↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A a) :
    normFiltrationQuotAddHom A hbc (normFiltrationQuotAddHom A hab x)
      = normFiltrationQuotAddHom A (hab.trans hbc) x := by
  induction x using QuotientAddGroup.induction_on with
  | _ w => rfl

/-- `normFiltrationQuotAddHom_comp_apply` on `p`-primary components. -/
theorem primaryComponentMap_normFiltrationQuotAddHom_comp_apply (A : Rep ℤ G) (p : ℕ)
    {a b c : OpenNormalSubgroup G}
    (hab : (a : Subgroup G) ≤ (b : Subgroup G)) (hbc : (b : Subgroup G) ≤ (c : Subgroup G))
    (x : ↥(AddCommGroup.primaryComponent
      (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A a) p)) :
    primaryComponentMap (normFiltrationQuotAddHom A hbc) p
        (primaryComponentMap (normFiltrationQuotAddHom A hab) p x)
      = primaryComponentMap (normFiltrationQuotAddHom A (hab.trans hbc)) p x := by
  apply Subtype.ext
  simp only [primaryComponentMap_coe, normFiltrationQuotAddHom_comp_apply]

/-- Compatibility of a thread `g` of `invLimPrimary (normFiltration A) p`, stated on the
`p`-primary transition maps `primaryComponentMap (normFiltrationQuotAddHom A hlm) p`. -/
theorem primaryComponentMap_normFiltrationQuotAddHom_val (A : Rep ℤ G) (p : ℕ)
    (g : ↥(invLimPrimary (normFiltration A) p)) {l m : OpenNormalSubgroup G}
    (hlm : (l : Subgroup G) ≤ (m : Subgroup G)) :
    primaryComponentMap (normFiltrationQuotAddHom A hlm) p (g.val l) = g.val m := by
  apply Subtype.ext
  rw [primaryComponentMap_coe]
  exact (mem_invLimPrimary_iff_qm _ p _).mp g.property l m (normFiltration_mono A hlm)

/-- **Injectivity half of Step 2.** If every transition map below `U₁` is bijective on
`p`-primary components, a thread is determined by its value at `U₁`: every `V` has the
common lower bound `V ⊓ U₁` with `U₁`, where the transition to `U₁` is injective. -/
theorem evalPrimaryHom_injective_of_bijective (A : Rep ℤ G) (p : ℕ) (U₁ : OpenNormalSubgroup G)
    (bij : ∀ (l : OpenNormalSubgroup G) (hl : (l : Subgroup G) ≤ (U₁ : Subgroup G)),
      Function.Bijective (primaryComponentMap (normFiltrationQuotAddHom A hl) p)) :
    Function.Injective (evalPrimaryHom A p U₁) := by
  intro g h hgh
  apply Subtype.ext
  funext V
  rw [evalPrimaryHom_coe, evalPrimaryHom_coe] at hgh
  have hWU : ((V ⊓ U₁ : OpenNormalSubgroup G) : Subgroup G) ≤ (U₁ : Subgroup G) := inf_le_right
  have hWV : ((V ⊓ U₁ : OpenNormalSubgroup G) : Subgroup G) ≤ (V : Subgroup G) := inf_le_left
  have hWeq : g.val (V ⊓ U₁) = h.val (V ⊓ U₁) := by
    apply (bij _ hWU).1
    rw [primaryComponentMap_normFiltrationQuotAddHom_val A p g hWU,
      primaryComponentMap_normFiltrationQuotAddHom_val A p h hWU]
    exact hgh
  rw [← primaryComponentMap_normFiltrationQuotAddHom_val A p g hWV,
    ← primaryComponentMap_normFiltrationQuotAddHom_val A p h hWV, hWeq]

-- Is this length necessary? The 60 lines are the construction of the extended thread
-- (`belowVal`, `gVal`) and the check of its compatibility, which needs a common lower bound
-- of `l ⊓ U₁` and `m ⊓ U₁` and six inclusions between them; the injectivity half and the
-- three transition-map identities are already extracted above. No construction is wrong
-- (`invLimPrimary` is the standard thread subgroup), and the strategy (pull `z` back along the
-- transition isos below `U₁`, push it up to `l`) is the direct one.
/-- **Surjectivity half of Step 2.** If every transition map below `U₁` is bijective on
`p`-primary components, a `p`-primary class `z` at `U₁` extends to a compatible thread:
pull it back to `l ⊓ U₁` along the inverse transition iso and push it up to `l`. -/
theorem evalPrimaryHom_surjective_of_bijective (A : Rep ℤ G) (p : ℕ) (U₁ : OpenNormalSubgroup G)
    (bij : ∀ (l : OpenNormalSubgroup G) (hl : (l : Subgroup G) ≤ (U₁ : Subgroup G)),
      Function.Bijective (primaryComponentMap (normFiltrationQuotAddHom A hl) p)) :
    Function.Surjective (evalPrimaryHom A p U₁) := by
  intro z
  -- The inverse image of `z` under the transition iso below `U₁`.
  let belowVal : ∀ (l : OpenNormalSubgroup G) (hl : (l : Subgroup G) ≤ (U₁ : Subgroup G)),
      ↥(AddCommGroup.primaryComponent
        (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A l) p) :=
    fun l hl => (Equiv.ofBijective _ (bij l hl)).symm z
  have hbelow : ∀ (l : OpenNormalSubgroup G) (hl : (l : Subgroup G) ≤ (U₁ : Subgroup G)),
      primaryComponentMap (normFiltrationQuotAddHom A hl) p (belowVal l hl) = z :=
    fun l hl => (Equiv.ofBijective _ (bij l hl)).apply_symm_apply z
  -- The below-`U₁` family is compatible along `l ≤ l' ≤ U₁` (injectivity of the transition).
  have hcompat_below : ∀ (l l' : OpenNormalSubgroup G)
      (hl : (l : Subgroup G) ≤ (U₁ : Subgroup G)) (hl' : (l' : Subgroup G) ≤ (U₁ : Subgroup G))
      (hll' : (l : Subgroup G) ≤ (l' : Subgroup G)),
      primaryComponentMap (normFiltrationQuotAddHom A hll') p (belowVal l hl)
        = belowVal l' hl' := by
    intro l l' hl hl' hll'
    apply (bij l' hl').1
    rw [primaryComponentMap_normFiltrationQuotAddHom_comp_apply A p hll' hl', hbelow l hl,
      hbelow l' hl']
  -- The candidate thread: transport the below-`U₁` value at `l ⊓ U₁` up to `l`.
  let gVal : ∀ (l : OpenNormalSubgroup G),
      ↥(AddCommGroup.primaryComponent
        (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A l) p) :=
    fun l => primaryComponentMap
      (normFiltrationQuotAddHom A
        (inf_le_left : ((l ⊓ U₁ : OpenNormalSubgroup G) : Subgroup G) ≤ (l : Subgroup G))) p
      (belowVal (l ⊓ U₁) inf_le_right)
  -- Coercion of `gVal l`, pushed down through any common lower bound `N' ≤ l ⊓ U₁`.
  have gVal_below : ∀ (l N' : OpenNormalSubgroup G)
      (hN'l : (N' : Subgroup G) ≤ (l : Subgroup G))
      (hN'U : (N' : Subgroup G) ≤ (U₁ : Subgroup G))
      (hN'Wl : (N' : Subgroup G) ≤ ((l ⊓ U₁ : OpenNormalSubgroup G) : Subgroup G)),
      (↑(gVal l) : ↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A l)
        = normFiltrationQuotAddHom A hN'l (↑(belowVal N' hN'U)) := by
    intro l N' hN'l hN'U hN'Wl
    rw [primaryComponentMap_coe, ← hcompat_below N' (l ⊓ U₁) hN'U inf_le_right hN'Wl,
      primaryComponentMap_coe, normFiltrationQuotAddHom_comp_apply]
  have hmem : gVal ∈ invLimPrimary (normFiltration A) p := by
    rw [mem_invLimPrimary_iff_qm]
    intro l m hlm
    set N := (l ⊓ U₁) ⊓ (m ⊓ U₁) with hN
    have hN_Wl : (N : Subgroup G) ≤ ((l ⊓ U₁ : OpenNormalSubgroup G) : Subgroup G) := inf_le_left
    have hN_Wm : (N : Subgroup G) ≤ ((m ⊓ U₁ : OpenNormalSubgroup G) : Subgroup G) := inf_le_right
    have hN_l : (N : Subgroup G) ≤ (l : Subgroup G) := hN_Wl.trans inf_le_left
    have hN_m : (N : Subgroup G) ≤ (m : Subgroup G) := hN_Wm.trans inf_le_left
    have hN_U : (N : Subgroup G) ≤ (U₁ : Subgroup G) := hN_Wl.trans inf_le_right
    rw [gVal_below l N hN_l hN_U hN_Wl, gVal_below m N hN_m hN_U hN_Wm]
    -- Both sides collapse to `qm (normFiltration N ≤ normFiltration m) [b]`.
    induction (↑(belowVal N hN_U) : ↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A N)
      using QuotientAddGroup.induction_on with
    | _ w => rfl
  refine ⟨⟨gVal, hmem⟩, ?_⟩
  rw [evalPrimaryHom_coe]
  exact hbelow (U₁ ⊓ U₁) inf_le_right

/-- **Step 2 — the evaluation is bijective.** With `U₁` a stabilising layer
(`p ∤ [U₁ : V]` for every open normal `V ≤ U₁`), the evaluation `g ↦ g U₁` is a
bijection.

*Injective*: a thread is determined below `U₁` by its value at `U₁` (the
transition maps below `U₁` are isos, `normFiltrationPrimaryTransition_bijective`),
and every `V` has a common lower bound `V ⊓ U₁` with `U₁`, so the value at any `V`
is forced. *Surjective*: a `p`-primary class at `U₁` extends uniquely to a
compatible thread via the inverse transition isos below `U₁` and the (prime-to-`p`)
transition above; cofinality of `{V ≤ U₁}` in the directed set of all open normals
makes the extension well-defined and compatible. Proof deferred to
`dual-5-3-1-1-2-2-1-1-1-2-1-1-2`.
-- blueprint.tex profinite-cohom:topology (ii) (thread ↔ value at U₁; cofinality of {V ≤ U₁}) -/
-- The module universe is pinned to `0` (as for `normFiltrationPrimaryTransition_bijective`, which
-- is monomorphic on `Rep.{0} ℤ G` and is consumed here); the blueprint's coefficients are discrete
-- f.g. `ℤ`-modules (Type 0), so this is faithful. See sibling `dual-…-1-1`'s hand-off note.
theorem evalPrimaryHom_bijective (A : Rep.{0} ℤ G) [Module.Finite ℤ A] (hd : IsDiscrete A)
    (p : ℕ) [Fact p.Prime] (U₁ : OpenNormalSubgroup G)
    (hU₁ : ∀ V : OpenNormalSubgroup G, (V : Subgroup G) ≤ (U₁ : Subgroup G) →
      ¬ p ∣ (V : Subgroup G).relIndex (U₁ : Subgroup G)) :
    Function.Bijective (evalPrimaryHom A p U₁) := by
  have bij : ∀ (l : OpenNormalSubgroup G) (hl : (l : Subgroup G) ≤ (U₁ : Subgroup G)),
      Function.Bijective (primaryComponentMap (normFiltrationQuotAddHom A hl) p) :=
    fun l hl => normFiltrationPrimaryTransition_bijective A hd p hl (hU₁ l hl)
  exact ⟨evalPrimaryHom_injective_of_bijective A p U₁ bij,
    evalPrimaryHom_surjective_of_bijective A p U₁ bij⟩

/-- **Deliverables 2 + 3 — the stabilisation `AddEquiv`.** For a stabilising layer
`U₁` (`p ∤ [U₁ : V]` for all `V ≤ U₁`), evaluation `g ↦ g U₁` is an additive
equivalence `invLimPrimary (normFiltration A) p ≃+ (A^G / B_{U₁})(p)`.

`@[implicit_reducible]`: a transparent wrapper — `AddEquiv.ofBijective` of the known
`evalPrimaryHom`, the bijectivity being a `Prop` argument.
-- blueprint.tex profinite-cohom:topology (ii)
-- (invLimPrimary stabilises to the finite layer U₁) -/
@[implicit_reducible]
noncomputable def invLimPrimaryStabEquiv (A : Rep.{0} ℤ G) [Module.Finite ℤ A]
    (hd : IsDiscrete A) (p : ℕ) [Fact p.Prime] (U₁ : OpenNormalSubgroup G)
    (hU₁ : ∀ V : OpenNormalSubgroup G, (V : Subgroup G) ≤ (U₁ : Subgroup G) →
      ¬ p ∣ (V : Subgroup G).relIndex (U₁ : Subgroup G)) :=
  AddEquiv.ofBijective (evalPrimaryHom A p U₁) (evalPrimaryHom_bijective A hd p U₁ hU₁)

/-- **Existence of the stabilisation `AddEquiv` in the finite pro-`p`-Sylow
regime.** Combining the group-theoretic backbone `exists_stabilising_openNormal`
(a stabilising layer `U₁` exists) with `invLimPrimaryStabEquiv`, there is an open
normal `U₁` and an additive equivalence
`invLimPrimary (normFiltration A) p ≃+ (A^G / B_{U₁})(p)`.
-- blueprint.tex profinite-cohom:topology (ii)
-- (invLimPrimary stabilises when the pro-p-Sylow is finite) -/
theorem exists_invLimPrimaryStabEquiv (A : Rep.{0} ℤ G) [Module.Finite ℤ A]
    (hd : IsDiscrete A) (p : ℕ) [Fact p.Prime]
    (hG : ¬ ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    ∃ U₁ : OpenNormalSubgroup G,
      Nonempty (↥(invLimPrimary (normFiltration A) p) ≃+
        ↥(AddCommGroup.primaryComponent
          (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A U₁) p)) := by
  obtain ⟨U₁, hU₁⟩ := exists_stabilising_openNormal (G := G) p hG
  exact ⟨U₁, ⟨invLimPrimaryStabEquiv A hd p U₁ hU₁⟩⟩

-- The evaluation homs on both sides nest `primaryComponent`, `QuotientAddGroup`,
-- `normFiltration`, and the invariants submodule of a profinite `Rep`; instance
-- search for the `AddCommGroup` structure on the primary-component inverse limits
-- exceeds the default `synthInstance` budget (as for `evalPrimaryHom` /
-- `invLimPrimaryMap`).
/-- **Naturality of the stabilisation evaluation `AddEquiv`.** For a coefficient
map `f : A ⟶ B` and any layer `U₁`, the evaluation homomorphisms `g ↦ g U₁` (the
underlying maps of the stabilisation `AddEquiv`s of `dual-…-1-1`) intertwine
`invLimPrimaryMap A B f p` with the layerwise `primaryComponentMap` of
`invLimLayerMap (normFiltration A) (normFiltration B) …` at `U₁`.  I.e. the square

```
  invLimPrimary (normFiltration A) p --evalA--> primaryComponent(A^G/B_{U₁}) p
            |                                            |
    invLimPrimaryMap A B f p               primaryComponentMap (layer f at U₁) p
            v                                            v
  invLimPrimary (normFiltration B) p --evalB--> primaryComponent(B^G/B_{U₁}) p
```

commutes.  The stabilising layer `U₁` supplied by `exists_stabilising_openNormal`
depends only on `p`, `G` and `hG` (not on the coefficients), so a single `U₁` is
shared by `A` and `B` and no common lower bound is needed.  Both `invLimPrimaryMap`
and the evaluation act by the same componentwise layer maps, so after `ext` the
square is a componentwise identity holding definitionally
(`invLimInducedPrimaryHom_coe`).
-- blueprint.tex profinite-cohom:topology (ii) (naturality of invLimPrimary stabilisation) -/
theorem evalPrimaryHom_naturality (A B : Rep ℤ G) (f : A ⟶ B) (p : ℕ) [Fact p.Prime]
    (U₁ : OpenNormalSubgroup G) :
    (evalPrimaryHom B p U₁).comp (invLimPrimaryMap A B f p)
      = (primaryComponentMap (invLimLayerMap (normFiltration A) (normFiltration B)
            ((Rep.invariantsFunctor ℤ G).map f).hom.toAddMonoidHom
            (fun V => normFiltration_map_le A B f V) U₁) p).comp
          (evalPrimaryHom A p U₁) := by
  -- `ext` descends through the `AddMonoidHom` and the `invLimPrimary` subtype,
  -- leaving a componentwise identity in `primaryComponent (B^G/B_{U₁}) p`.
  ext x
  rfl

-- Same nested `primaryComponent`/`QuotientAddGroup`/`normFiltration`/invariants
-- instance search as `evalPrimaryHom_naturality`; the packaged `AddEquiv`
-- spelling exceeds the default `synthInstance` budget.
/-- **Naturality as a commuting square of the stabilisation `AddEquiv`s.** The
same content as `evalPrimaryHom_naturality`, phrased through the packaged
`invLimPrimaryStabEquiv`s at a shared stabilising layer `U₁`: for any two layers
satisfying the stabilisation hypothesis, the evaluation `AddEquiv`s intertwine
`invLimPrimaryMap A B f p` with the layerwise `primaryComponentMap` of
`invLimLayerMap … U₁`.
-- blueprint.tex profinite-cohom:topology (ii) (naturality of invLimPrimary stabilisation) -/
theorem invLimPrimaryStabEquiv_naturality (A B : Rep.{0} ℤ G) [Module.Finite ℤ A]
    [Module.Finite ℤ B] (hdA : IsDiscrete A) (hdB : IsDiscrete B) (f : A ⟶ B)
    (p : ℕ) [Fact p.Prime] (U₁ : OpenNormalSubgroup G)
    (hU₁ : ∀ V : OpenNormalSubgroup G, (V : Subgroup G) ≤ (U₁ : Subgroup G) →
      ¬ p ∣ (V : Subgroup G).relIndex (U₁ : Subgroup G)) :
    ((invLimPrimaryStabEquiv B hdB p U₁ hU₁).toAddMonoidHom).comp
        (invLimPrimaryMap A B f p)
      = (primaryComponentMap (invLimLayerMap (normFiltration A) (normFiltration B)
            ((Rep.invariantsFunctor ℤ G).map f).hom.toAddMonoidHom
            (fun V => normFiltration_map_le A B f V) U₁) p).comp
          ((invLimPrimaryStabEquiv A hdA p U₁ hU₁).toAddMonoidHom) :=
  evalPrimaryHom_naturality A B f p U₁

end ContinuousCohomology
