/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-6-1; operator STANDING
-- generalization commit 2343add70): this file is in the irreducible Tate-norm defeq cone
-- anchored by the kept-[Fintype] Foundations bridges CompleteResolutionTateBridge{Zero,NegOne};
-- migrating it to [Finite]+ofFinite breaks those defeq consumers in-session (machine-checked
-- 2026, TateCohomologyZero->CompleteResolutionTateBridgeZero:93,185). Collected by -6-4/-10 sweep.
module

public import CFT.RepresentationTheory.Homological.ContCohomology.ModifiedHomologyZero

public import CFT.RepresentationTheory.Homological.TateCohomology.TateChangeOfGroup

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.GroupTheory.Coset.Card

/-!
# Degree-`(-1)` counit / coset-sum norm-kernel map (transversal-fixed)

This module supplies the concrete degree-`(-1)` (`H₀`) action of the *forward*
counit / evaluation direction of the Tate-Shapiro / resolution-independence
isomorphism `Ĥ⁻¹(G, Coind^{↥H}_G B) ≅ Ĥ⁻¹(H, B)` on the modified-homology
presentation `{}_{N}(-)/I(-)` of `ModifiedHomologyZero.lean`.

Unlike the *inverse* Shapiro concentration map `shapiroCoeff`
(`CFT/ProfiniteCohomology/TateNegOneShapiro.lean`), which is a canonical
transversal-free `k[H]`-linear section, the forward read-off on the norm-kernel
presentation is a **coset-sum (trace)** map and is **only** canonical modulo the
augmentation `I_H B`.  To obtain a genuine `k`-linear map at cycle level we
therefore **fix a left transversal** of `↥H` in `G` — concretely the family of
`Quotient.out` representatives of the right-coset quotient
`Quotient (QuotientGroup.rightRel H)` — and sum the values of `w : G → B.V` over
those representatives.

For `B : Rep k ↥H` (with `H : Subgroup G`, `G` finite, `↥H` finite) the map is
`cosetSumCoeff B : (Rep.coind H.subtype B).V →ₗ[k] B.V`,
`w ↦ ∑_q w(q.out)` (the trace over coset representatives).  Because for `g : G`
the `G`-action on `Coind` is right translation and `N_G w` is the constant
function `x ↦ ∑_{y : G} w(y)`, the coset structure `G = ⊔_q H·(q.out)` and the
coinduction left-equivariance `w(↑h·x) = B.ρ h (w x)` give the **norm identity**
`N_H (cosetSumCoeff B w) = ∑_{y : G} w(y)`, i.e. the constant value ("shadow") of
`N_G w`.  In particular `N_G w = 0 ⟹ N_H (cosetSumCoeff B w) = 0`, so the map
descends to the norm kernels.

## Nodes

* `cosetSumCoeff B` — the coset-sum map `(Coind B).V →ₗ[k] B.V`, `w ↦ ∑_q w(q.out)`.
* `cosetSumCoeff_apply` — its explicit value.
* `cosetSumCoeff_norm` — the norm identity `N_H (cosetSumCoeff B w) = ∑_{y} w(y)`.
* `coind_norm_apply` — `(N_G w)(x) = ∑_{y} w(y)` (constant value of the `G`-norm).
* `cosetSumNormKer B` — the induced `k`-linear map
  `normKer (Coind B) →ₗ[k] normKer B` (via `codRestrict`).
* `cosetSumNormKer_coe` — its explicit value.
* `rightMulCosetEquiv g` — the right-coset reindexing bijection `H\G ≃ H\G`.
* `cosetSumCoeff_coinvariantsKer_le` — `cosetSumCoeff` carries `I_G (Coind B)` into `I_H B`.
* `cosetSumNormKer_augmentation_le` — the `Submodule.mapQ` augmentation side condition.
* `cosetSumModHomZero B` — the induced (transversal-independent) modified-homology map.
  -- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-(-1) counit read-off
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology groupHomology
open TateCohomology


namespace ContinuousCohomology

universe u

variable {k : Type u} {G : Type u} [CommRing k] [Group G] [Fintype G]
variable {H : Subgroup G} [Fintype ↥H]

/-- The right-coset quotient `H \ G` of representatives; a choice of transversal
is `Quotient.out`.  Its elements index the right cosets `H·(q.out)`, giving the
partition `G = ⊔_q H·(q.out)`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — coset index type
abbrev rightCosets (H : Subgroup G) := Quotient (QuotientGroup.rightRel H)

/-- **Fixed left transversal / coset partition bijection** `↥H × (H \ G) ≃ G`,
`(h, q) ↦ ↑h * q.out`.  This realises the disjoint decomposition
`G = ⊔_q H·(q.out)` and is the choice of transversal that makes the coset-sum a
genuine `k`-linear map. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — G = ⊔ H·t_i
noncomputable def rightTransversalEquiv (H : Subgroup G) :
    ↥H × rightCosets H ≃ G :=
  letI : Setoid G := QuotientGroup.rightRel H
  { toFun := fun p => (p.1 : G) * p.2.out
    invFun := fun y =>
      (⟨y * (Quotient.mk'' y : rightCosets H).out⁻¹, by
        have h : (QuotientGroup.rightRel H) (Quotient.mk'' y : rightCosets H).out y :=
          Quotient.mk_out (s := QuotientGroup.rightRel H) y
        exact (QuotientGroup.rightRel_apply).1 h⟩, Quotient.mk'' y)
    left_inv := by
      rintro ⟨h, q⟩
      have hrel : (QuotientGroup.rightRel H) ((h : G) * q.out) q.out := by
        rw [QuotientGroup.rightRel_apply]
        have : q.out * ((h : G) * q.out)⁻¹ = (h : G)⁻¹ := by group
        rw [this]; exact H.inv_mem h.property
      have hq : (Quotient.mk'' ((h : G) * q.out) : rightCosets H) = q :=
        (Quotient.sound hrel).trans (Quotient.out_eq q)
      refine Prod.ext ?_ hq
      apply Subtype.ext
      simp only [hq]
      have : (h : G) * q.out * q.out⁻¹ = (h : G) := by group
      exact this
    right_inv := by
      intro y
      set t : G := (Quotient.mk'' y : rightCosets H).out with ht
      change (y * t⁻¹) * t = y
      group }

omit [Fintype G] in
@[simp]
lemma rightTransversalEquiv_apply (H : Subgroup G) (p : ↥H × rightCosets H) :
    rightTransversalEquiv H p = (p.1 : G) * p.2.out := rfl

open scoped Classical in
/-- **The coset-sum (trace) map** `(Coind^{↥H}_G B).V → B.V`.

`w ↦ ∑_q w(q.out)`: the sum of the values of the equivariant function `w` over
the fixed transversal `{q.out}` of right cosets.  This is the counit/evaluation
direction dual to the Shapiro concentration `shapiroCoeff`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — coset-sum counit
noncomputable def cosetSumCoeff (B : Rep k ↥H) :
    (Rep.coind H.subtype B).V →ₗ[k] B.V where
  toFun w := ∑ q : rightCosets H, (w : G → B.V) q.out
  map_add' w w' := by
    simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]

open scoped Classical in
omit [Fintype ↥H] in
@[simp]
lemma cosetSumCoeff_apply (B : Rep k ↥H) (w : (Rep.coind H.subtype B).V) :
    cosetSumCoeff B w = ∑ q : rightCosets H, (w : G → B.V) q.out := rfl

open scoped Classical in
/-- **The norm identity for the coset-sum map.**

`N_H (cosetSumCoeff B w) = ∑_{y : G} w(y)`: the `↥H`-norm of the coset-sum equals
the total sum over `G` (the constant "shadow" value of `N_G w`).  The proof
regroups `G = ⊔_q H·(q.out)` via `rightTransversalEquiv` and uses the coinduction
left-equivariance `w(↑h · q.out) = B.ρ h (w q.out)`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — N_H(T w) = shadow of N_G w
lemma cosetSumCoeff_norm (B : Rep k ↥H) (w : (Rep.coind H.subtype B).V) :
    Representation.norm B.ρ (cosetSumCoeff B w) = ∑ y : G, (w : G → B.V) y := by
  rw [Representation.norm, LinearMap.sum_apply]
  calc ∑ h : ↥H, B.ρ h (cosetSumCoeff B w)
      = ∑ h : ↥H, ∑ q : rightCosets H, B.ρ h ((w : G → B.V) q.out) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [cosetSumCoeff_apply, map_sum]
    _ = ∑ h : ↥H, ∑ q : rightCosets H, (w : G → B.V) ((H.subtype h) * q.out) := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun q _ => ?_
        exact (w.property h q.out).symm
    _ = ∑ p : ↥H × rightCosets H, (w : G → B.V) ((H.subtype p.1) * p.2.out) :=
        (Fintype.sum_prod_type
          (fun p : ↥H × rightCosets H => (w : G → B.V) ((H.subtype p.1) * p.2.out))).symm
    _ = ∑ y : G, (w : G → B.V) y :=
        -- the reindexing summand identity goes through the `@[simp]` API lemma
        -- `rightTransversalEquiv_apply`, so the transversal equiv is not unfolded here
        Fintype.sum_equiv (rightTransversalEquiv H)
          (fun p => (w : G → B.V) ((H.subtype p.1) * p.2.out))
          (fun y => (w : G → B.V) y)
          (fun p => by rw [rightTransversalEquiv_apply, Subgroup.coe_subtype])

omit [Fintype ↥H] in
/-- **The `G`-norm of an equivariant function is constant equal to the total sum.**

`(N_G w)(x) = ∑_{y : G} w(y)` for every `x : G`: the `G`-action on `Coind` is
right translation, so `N_G` sends `w` to the constant function `x ↦ ∑_y w(y)`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — N_G w is the constant sum
lemma coind_norm_apply (B : Rep k ↥H) (w : (Rep.coind H.subtype B).V) (x : G) :
    ((Representation.norm (Rep.coind H.subtype B).ρ) w : G → B.V) x
      = ∑ y : G, (w : G → B.V) y := by
  have hsum : (Representation.norm (Rep.coind H.subtype B).ρ) w
      = ∑ g : G, (Rep.coind H.subtype B).ρ g w := by
    rw [Representation.norm, LinearMap.sum_apply]
  rw [hsum, Submodule.coe_sum, Finset.sum_apply]
  have hterm : ∀ g : G,
      ((Rep.coind H.subtype B).ρ g w : G → B.V) x = (w : G → B.V) (x * g) := fun g => rfl
  rw [Finset.sum_congr rfl (fun g _ => hterm g)]
  rw [Fintype.sum_bijective (x * ·) (Group.mulLeft_bijective x)
    (fun g => (w : G → B.V) (x * g)) (fun y => (w : G → B.V) y) (fun g => rfl)]

/-- **The degree-`(-1)` counit norm-kernel map** `{}_{N_G}(Coind B) → {}_{N_H}B`.

The coset-sum map `cosetSumCoeff B` carries the `G`-norm kernel into the
`↥H`-norm kernel: if `N_G w = 0` then, evaluating the norm at `1`,
`∑_{y} w(y) = 0` (`coind_norm_apply`), hence
`N_H (cosetSumCoeff B w) = 0` (`cosetSumCoeff_norm`).  This is the concrete
cycle-level action of the *forward* Tate-Shapiro / counit map on the
modified-homology presentation, for the fixed transversal above. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-(-1) counit read-off
noncomputable def cosetSumNormKer (B : Rep k ↥H) :
    normKer (Rep.coind H.subtype B) →ₗ[k] normKer B :=
  (cosetSumCoeff B ∘ₗ (normKer (Rep.coind H.subtype B)).subtype).codRestrict (normKer B)
    (fun w => by
      have hw : Representation.norm (Rep.coind H.subtype B).ρ (w : (Rep.coind H.subtype B).V) = 0 :=
        LinearMap.mem_ker.1 w.property
      change cosetSumCoeff B (w : (Rep.coind H.subtype B).V)
        ∈ LinearMap.ker (Representation.norm B.ρ)
      rw [LinearMap.mem_ker, cosetSumCoeff_norm]
      have h0 : ((Representation.norm (Rep.coind H.subtype B).ρ
          (w : (Rep.coind H.subtype B).V)) : G → B.V) 1 = 0 := by
        rw [hw]; rfl
      rw [coind_norm_apply] at h0
      exact h0)

@[simp]
lemma cosetSumNormKer_coe (B : Rep k ↥H) (w : normKer (Rep.coind H.subtype B)) :
    (cosetSumNormKer B w : B.V) = cosetSumCoeff B (w : (Rep.coind H.subtype B).V) := rfl

/-- **Right multiplication descends to a bijection of right cosets** `H\G ≃ H\G`,
`Hx ↦ H(xg)`.  This is the reindexing bijection that expresses the
transversal-dependence of the coset-sum: changing the representatives `t_i` by
right-translation permutes the cosets, which is what makes `cosetSumCoeff`
canonical only modulo the augmentation `I_H B`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — H\G ≃ H\G, Hx ↦ H(xg)
noncomputable def rightMulCosetEquiv (g : G) : rightCosets H ≃ rightCosets H :=
  letI : Setoid G := QuotientGroup.rightRel H
  { toFun := Quotient.map' (· * g) (fun a b hab => by
      rw [QuotientGroup.rightRel_apply] at hab ⊢
      have : (b * g) * (a * g)⁻¹ = b * a⁻¹ := by group
      rw [this]; exact hab)
    invFun := Quotient.map' (· * g⁻¹) (fun a b hab => by
      rw [QuotientGroup.rightRel_apply] at hab ⊢
      have : (b * g⁻¹) * (a * g⁻¹)⁻¹ = b * a⁻¹ := by group
      rw [this]; exact hab)
    left_inv := fun q => by
      induction q using Quotient.inductionOn' with
      | h x => simp only [Quotient.map'_mk'', mul_inv_cancel_right]
    right_inv := fun q => by
      induction q using Quotient.inductionOn' with
      | h x => simp only [Quotient.map'_mk'', inv_mul_cancel_right] }

-- Transparent wrapper: `rightMulCosetEquiv g` is the `Equiv` bundling `Quotient.map' (· * g)`
-- with its inverse `Quotient.map' (· * g⁻¹)` (the remaining fields are proofs). Tagging it lets
-- its own API lemma `rightMulCosetEquiv_apply` and `cosetSumCoeff_coinvariantsKer_le` typecheck
-- without a defeq seam (PORT_STANDARD §2).
attribute [implicit_reducible] rightMulCosetEquiv

omit [Fintype G] [Fintype ↥H] in
lemma rightMulCosetEquiv_apply (g : G) (q : rightCosets H) :
    rightMulCosetEquiv g q = Quotient.mk'' (q.out * g) := by
  let : Setoid G := QuotientGroup.rightRel H
  conv_lhs => rw [← Quotient.out_eq q]
  simp only [rightMulCosetEquiv, Equiv.coe_fn_mk, Quotient.map'_mk'']

open scoped Classical in
omit [Fintype ↥H] in
/-- **The coset-sum map carries the `G`-augmentation into the `↥H`-augmentation.**

A generator `(Coind B).ρ g w - w` of `I_G (Coind B)` maps under `cosetSumCoeff`
to an element of `I_H B`.  Writing `q.out * g = ↑(hh q) * (rmc g q).out` (where
`rmc g` is the right-coset reindexing bijection and `hh q ∈ ↥H`), the difference
of coset-sums equals `∑_q (B.ρ (hh q) (w (rmc g q).out) - w (rmc g q).out)`, a sum
of augmentation generators.  This is the augmentation-into-augmentation lemma
mirroring `shapiroCoeff_coinvariantsKer_le` but in the counit/evaluation
direction. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — coset-sum carries I_G into I_H
-- Length (46 lines, PORT_STANDARD rule 6): necessary. (1) yes — the generator `ρ g w - w` is sent
-- to a telescoping sum over the cosets, so the proof has to produce the reindexing witness
-- (`rightMulCosetEquiv g` plus the membership `hmemH`) before the sum manipulation; (2) the
-- reindexing bijection and its `_apply` lemma are already extracted above, and `rightMulCosetEquiv`
-- is now tagged `implicit_reducible` so no unfolding happens here; (3) the strategy (regroup along
-- the coset partition, then `Finset.sum_bij`) is the standard one and not circular.
lemma cosetSumCoeff_coinvariantsKer_le (B : Rep k ↥H) :
    Representation.Coinvariants.ker (Rep.coind H.subtype B).ρ ≤
      Submodule.comap (cosetSumCoeff B) (Representation.Coinvariants.ker B.ρ) := by
  rw [Representation.Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨g, w⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub]
  -- membership witnesses `hh q ∈ ↥H` with `q.out * g = ↑(hh q) * (rmc g q).out`
  have hmemH : ∀ q : rightCosets H,
      (q.out * g) * ((rightMulCosetEquiv g q).out)⁻¹ ∈ H := fun q => by
    have hval : rightMulCosetEquiv g q = Quotient.mk'' (q.out * g) :=
      rightMulCosetEquiv_apply g q
    have hrel : (QuotientGroup.rightRel H) (rightMulCosetEquiv g q).out (q.out * g) := by
      rw [hval]; exact Quotient.mk_out (s := QuotientGroup.rightRel H) (q.out * g)
    exact (QuotientGroup.rightRel_apply).1 hrel
  set hh : rightCosets H → ↥H :=
    fun q => ⟨(q.out * g) * ((rightMulCosetEquiv g q).out)⁻¹, hmemH q⟩ with hhdef
  have hmul : ∀ q : rightCosets H,
      (H.subtype (hh q)) * (rightMulCosetEquiv g q).out = q.out * g := fun q => by
    change ((q.out * g) * ((rightMulCosetEquiv g q).out)⁻¹) * (rightMulCosetEquiv g q).out
        = q.out * g
    group
  -- coset-sum of `ρ g w` as a sum over the reindexed transversal
  have e1 : cosetSumCoeff B ((Rep.coind H.subtype B).ρ g w)
      = ∑ q : rightCosets H, B.ρ (hh q) ((w : G → B.V) (rightMulCosetEquiv g q).out) := by
    rw [cosetSumCoeff_apply]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    have hev : ((Rep.coind H.subtype B).ρ g w : G → B.V) q.out
        = (w : G → B.V) (q.out * g) := rfl
    rw [hev, ← hmul q]
    exact w.property (hh q) (rightMulCosetEquiv g q).out
  -- coset-sum of `w`, reindexed along the same bijection
  have e2 : cosetSumCoeff B w
      = ∑ q : rightCosets H, (w : G → B.V) (rightMulCosetEquiv g q).out := by
    rw [cosetSumCoeff_apply]
    exact (Equiv.sum_comp (rightMulCosetEquiv g) (fun p => (w : G → B.V) p.out)).symm
  rw [e1, e2, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ (fun q _ =>
    Representation.Coinvariants.sub_mem_ker (hh q) ((w : G → B.V) (rightMulCosetEquiv g q).out))

/-- **`Submodule.mapQ` well-definedness for the degree-`(-1)` counit bridge.**

The coset-sum norm-kernel map `cosetSumNormKer B` carries the augmentation part
`(I_G (Coind B)).comap {}_{N_G}(Coind B)` into `(I_H B).comap {}_{N_H}B`, so it
descends via `Submodule.mapQ` to the modified-homology quotients
`{}_{N_G}(Coind B) / I_G (Coind B) → {}_{N_H}B / I_H B`.  Being the descent to the
quotient, the induced map is automatically **transversal-independent**: any two
choices of representatives differ by an element of `I_H B`, which is quotiented
out. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — mapQ well-definedness
lemma cosetSumNormKer_augmentation_le (B : Rep k ↥H) :
    (Representation.Coinvariants.ker (Rep.coind H.subtype B).ρ).comap
        (normKer (Rep.coind H.subtype B)).subtype ≤
      Submodule.comap (cosetSumNormKer B)
        ((Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype) := by
  intro x hx
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
  rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
    cosetSumNormKer_coe]
  exact cosetSumCoeff_coinvariantsKer_le B hx

/-- **The induced degree-`(-1)` counit map on modified homology.**

`cosetSumModHomZero B : Ĥ₀(G, Coind B) → Ĥ₀(H, B)` obtained from
`cosetSumNormKer B` by `Submodule.mapQ`, using the augmentation side condition
`cosetSumNormKer_augmentation_le`.  This is the well-defined,
transversal-independent forward (counit/evaluation) direction of the
Tate-Shapiro isomorphism on the `{}_N(-)/I(-)` presentation. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — induced modified-homology map
@[implicit_reducible]
noncomputable def cosetSumModHomZero (B : Rep k ↥H) :
    (↥(normKer (Rep.coind H.subtype B)) ⧸
        (Representation.Coinvariants.ker (Rep.coind H.subtype B).ρ).comap
          (normKer (Rep.coind H.subtype B)).subtype) →ₗ[k]
      (↥(normKer B) ⧸ (Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype) :=
  Submodule.mapQ
    ((Representation.Coinvariants.ker (Rep.coind H.subtype B).ρ).comap
      (normKer (Rep.coind H.subtype B)).subtype)
    ((Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype)
    (cosetSumNormKer B)
    (cosetSumNormKer_augmentation_le B)

end ContinuousCohomology
