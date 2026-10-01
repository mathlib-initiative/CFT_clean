/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.Basic
import CFT.Cup.Properties
import CFT.Cup.Tate
import CFT.Foundations.LongExactSequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Cohomology-descent infrastructure for the cup product

This module builds the reusable homological-algebra machinery needed to descend
the cochain-level cup product of `CFT/Cup/Basic.lean` to group cohomology
(blueprint `\label{cup:leibniz}`, Prop. 2.3). It is pure homological algebra over
the existing Mathlib group-cohomology / short-complex APIs and does **not** depend
on the still-`sorry` Leibniz identities, so it can land independently and is
`#print axioms`-clean.

## Main definitions and results

* `CFT.Cup.bilinearQuotient` — a fully generic **bilinear-descent helper**: given a
  `k`-bilinear map `φ : M →ₗ N →ₗ P` and submodules `Z_• / B_•` (with `B_•` a
  submodule of the *cocycle* subtype `↥Z_•`) such that `φ` maps
  `Z × Z → Z`, `B × Z → B` and `Z × B → B`, it produces the descended bilinear map
  `(↥Zᴹ ⧸ Bᴹ) →ₗ (↥Zᴺ ⧸ Bᴺ) →ₗ (↥Zᴾ ⧸ Bᴾ)`, together with
  `bilinearQuotient_mk_mk` computing it on `Quotient.mk`/`Quotient.mk`.

* `CFT.Cup.Zcoc A n`, `CFT.Cup.Bcoc A n` — the `n`-cocycles `Zⁿ = ker dₙ` (as a
  submodule of the cochain carrier `(Fin n → G) → A`) and the `n`-coboundaries
  `Bⁿ = im dₙ₋₁` (corestricted to `↥Zⁿ`), read off the Mathlib short complex
  `(inhomogeneousCochains A).sc n`.

* `CFT.Cup.cohomologyQuotEquiv A n` — the concrete quotient description
  `groupCohomology A n ≃ₗ[k] (↥(Zcoc A n) ⧸ Bcoc A n)`.

* `CFT.Cup.cohomologyQuotEquiv_π` — `π ↔ mkQ` compatibility: under the equivalence,
  `groupCohomology.π A n z` is the class of the underlying cocycle.

* `CFT.Cup.groupCohomology_π_eq_iff` — two cocycles have equal cohomology class iff
  their difference is a coboundary.
-/

open CategoryTheory Limits

namespace CFT.Cup

universe u

/-! ## Generic bilinear-descent helper

Pure linear algebra: descend a bilinear map to quotients of cocycle submodules by
coboundary submodules in each variable. This is the boilerplate that
`cup-3-1-1-2` will feed `cupCochain` + the cocycle/coboundary lemmas into. -/

section BilinearDescent

variable {k : Type*} [CommRing k]
  {M N P : Type*}
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]

/-- Corestrict a bilinear map `φ : M →ₗ N →ₗ P` to cocycle submodules
`ZM, ZN, ZP` given that `φ` maps `ZM × ZN` into `ZP`. -/
noncomputable def restrictBilin
    (φ : M →ₗ[k] N →ₗ[k] P) (ZM : Submodule k M) (ZN : Submodule k N) (ZP : Submodule k P)
    (hZ : ∀ x ∈ ZM, ∀ y ∈ ZN, φ x y ∈ ZP) : ZM →ₗ[k] ZN →ₗ[k] ZP where
  toFun x :=
    { toFun := fun y => ⟨φ x.1 y.1, hZ x.1 x.2 y.1 y.2⟩
      map_add' := fun a b => by apply Subtype.ext; simp
      map_smul' := fun c a => by apply Subtype.ext; simp }
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

@[simp]
theorem restrictBilin_apply_coe
    (φ : M →ₗ[k] N →ₗ[k] P) (ZM : Submodule k M) (ZN : Submodule k N) (ZP : Submodule k P)
    (hZ : ∀ x ∈ ZM, ∀ y ∈ ZN, φ x y ∈ ZP) (x : ZM) (y : ZN) :
    (restrictBilin φ ZM ZN ZP hZ x y : P) = φ x.1 y.1 := rfl

variable (φ : M →ₗ[k] N →ₗ[k] P)
  (ZM : Submodule k M) (BM : Submodule k ZM)
  (ZN : Submodule k N) (BN : Submodule k ZN)
  (ZP : Submodule k P) (BP : Submodule k ZP)
  (hZ : ∀ x ∈ ZM, ∀ y ∈ ZN, φ x y ∈ ZP)

/-- For fixed cocycle `x`, the map `↥ZN → ↥ZP → ↥ZP ⧸ BP` descends through `↥ZN ⧸ BN`. -/
noncomputable def bilinearQuotientInner
    (hBN : ∀ x : ZM, ∀ y : ZN, y ∈ BN → restrictBilin φ ZM ZN ZP hZ x y ∈ BP)
    (x : ZM) :
    (ZN ⧸ BN) →ₗ[k] (ZP ⧸ BP) :=
  BN.liftQ (BP.mkQ ∘ₗ restrictBilin φ ZM ZN ZP hZ x)
    (fun y hy => by
      simpa using (Submodule.Quotient.mk_eq_zero _).2 (hBN x y hy))

/-- The bilinear-descent helper: descend a bilinear cocycle-preserving map to
cohomology quotients in both variables (blueprint `cup:leibniz`). -/
noncomputable def bilinearQuotient
    (hBM : ∀ x : ZM, x ∈ BM → ∀ y : ZN, restrictBilin φ ZM ZN ZP hZ x y ∈ BP)
    (hBN : ∀ x : ZM, ∀ y : ZN, y ∈ BN → restrictBilin φ ZM ZN ZP hZ x y ∈ BP) :
    (ZM ⧸ BM) →ₗ[k] (ZN ⧸ BN) →ₗ[k] (ZP ⧸ BP) :=
  BM.liftQ
    { toFun := fun x => bilinearQuotientInner φ ZM ZN BN ZP BP hZ hBN x
      map_add' := fun x y => by
        ext z
        refine (Submodule.Quotient.eq _).2 ?_
        simp [map_add]
      map_smul' := fun c x => by
        ext z
        refine (Submodule.Quotient.eq _).2 ?_
        simp [map_smul] }
    (fun x hx => by
      ext z
      simp only [bilinearQuotientInner, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero _).2 (hBM x hx z))

@[simp]
theorem bilinearQuotient_mk_mk
    (hBM : ∀ x : ZM, x ∈ BM → ∀ y : ZN, restrictBilin φ ZM ZN ZP hZ x y ∈ BP)
    (hBN : ∀ x : ZM, ∀ y : ZN, y ∈ BN → restrictBilin φ ZM ZN ZP hZ x y ∈ BP)
    (x : ZM) (y : ZN) :
    bilinearQuotient φ ZM BM ZN BN ZP BP hZ hBM hBN
        (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
      = Submodule.Quotient.mk (restrictBilin φ ZM ZN ZP hZ x y) := rfl

end BilinearDescent

/-! ## Concrete quotient description of group cohomology

We read off `groupCohomology A n` as `Zⁿ ⧸ Bⁿ = ker dₙ ⧸ im dₙ₋₁` from the Mathlib
short complex `(inhomogeneousCochains A).sc n` and its explicit module-level left
homology data. The incoming differential of `sc n` is `dₙ₋₁` (for `n = 0` it is the
zero map, so `Bⁿ` is `⊥`); the outgoing differential is `dₙ`. -/

section GroupCohomology

open groupCohomology inhomogeneousCochains

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G) (n : ℕ)

/-- The degree-`n` short complex `Cⁿ⁻¹ → Cⁿ → Cⁿ⁺¹` of inhomogeneous cochains,
whose homology is `groupCohomology A n`. -/
noncomputable abbrev cochainSC : ShortComplex (ModuleCat k) :=
  (inhomogeneousCochains A).sc n

/-- The `n`-cocycles `Zⁿ(G, A) = ker dₙ`, as a submodule of the cochain carrier
`(Fin n → G) → A`. -/
noncomputable abbrev Zcoc : Submodule k ((Fin n → G) → A) :=
  LinearMap.ker (cochainSC A n).g.hom

/-- The `n`-coboundaries `Bⁿ(G, A) = im dₙ₋₁`, corestricted to `↥Zⁿ` (they are a
submodule of the cocycles because `dₙ ∘ dₙ₋₁ = 0`). For `n = 0` the incoming
differential is `0`, so `Bⁿ = ⊥`. -/
noncomputable abbrev Bcoc : Submodule k (Zcoc A n) :=
  LinearMap.range (cochainSC A n).moduleCatToCycles

/-- Concrete quotient description of group cohomology:
`groupCohomology A n ≃ₗ[k] (Zⁿ ⧸ Bⁿ)`. -/
noncomputable def cohomologyQuotEquiv :
    groupCohomology A n ≃ₗ[k] (Zcoc A n ⧸ Bcoc A n) :=
  (cochainSC A n).moduleCatHomologyIso.toLinearEquiv

/-- The class in `↥Zⁿ` of a cocycle `z`, i.e. the cocycle inclusion transported
through Mathlib's `moduleCatCyclesIso`. Typed as an element of `↥(Zcoc A n)` so
that quotient instances line up. -/
noncomputable def cocycleClass (z : groupCohomology.cocycles A n) : Zcoc A n :=
  (cochainSC A n).moduleCatCyclesIso.hom z

/-- The underlying cochain of `cocycleClass A n z` is the cocycle inclusion
`iCocycles A n z`. -/
theorem cocycleClass_coe (z : groupCohomology.cocycles A n) :
    (cocycleClass A n z : (Fin n → G) → A) = groupCohomology.iCocycles A n z := by
  have h := congrArg (fun f : _ ⟶ _ => ModuleCat.Hom.hom f z)
    (cochainSC A n).moduleCatCyclesIso_hom_i
  exact h

set_option backward.isDefEq.respectTransparency.types false in
/-- `π ↔ mkQ` compatibility: under `cohomologyQuotEquiv`, the cohomology class
`groupCohomology.π A n z` of a cocycle `z` corresponds to the quotient class of the
underlying cocycle. -/
theorem cohomologyQuotEquiv_π (z : groupCohomology.cocycles A n) :
    cohomologyQuotEquiv A n (groupCohomology.π A n z)
      = Submodule.Quotient.mk (cocycleClass A n z) := by
  have h := congrArg (fun f : _ ⟶ _ => (ConcreteCategory.hom f) z)
    (cochainSC A n).π_moduleCatCyclesIso_hom
  simp only [ModuleCat.comp_apply] at h
  exact h

/-- Two cocycles have equal cohomology class iff their difference is a coboundary
(`Submodule.Quotient.eq`). -/
theorem groupCohomology_π_eq_iff (z w : groupCohomology.cocycles A n) :
    groupCohomology.π A n z = groupCohomology.π A n w ↔
      cocycleClass A n z - cocycleClass A n w ∈ Bcoc A n := by
  rw [← (cohomologyQuotEquiv A n).injective.eq_iff, cohomologyQuotEquiv_π,
    cohomologyQuotEquiv_π, Submodule.Quotient.eq]

end GroupCohomology

/-! ## The cohomology-level cup product `cupH`

We descend the cochain-level cup product `cupCochain` (blueprint `cup:leibniz`,
Prop. 2.3) to group cohomology, using the generic bilinear-descent helper
`bilinearQuotient` fed with the cocycle/coboundary lemmas of
`CFT/Cup/Properties.lean`. The result is the genuine bilinear map
`cupH A B p q : Hᵖ(G,A) →ₗ Hᵍ(G,B) →ₗ H^{p+q}(G, A⊗B)`.

The well-definedness inputs are the descent lemmas `cupCochain_cocycle`,
`cupCochain_coboundary_left`, `cupCochain_coboundary_right`. The left-coboundary
case carries the `(p+1)+q` vs `p+q+1` reindexing (`coboundary_mem_Bcoc'`), while
the right-coboundary case is cast-free since `p+(q+1)` is definitionally
`p+q+1`. -/

section CupH

open groupCohomology inhomogeneousCochains MonoidalCategory TensorProduct

variable {k G : Type u} [CommRing k] [Group G]

set_option backward.isDefEq.respectTransparency.types false in
/-- Membership in the cocycles `Zⁿ` is exactly the cocycle equation `dₙ f = 0`. The
outgoing differential of `sc n` is `d n (next n)`; via `XIsoOfEq` it agrees, up to a
linear isomorphism of the (defeq) target objects, with `d n (n+1) = d A n`. -/
theorem mem_Zcoc_iff (A : Rep k G) (n : ℕ) (f : (Fin n → G) → A) :
    f ∈ Zcoc A n ↔ (inhomogeneousCochains.d A n).hom f = 0 := by
  set e := (inhomogeneousCochains A).XIsoOfEq (CochainComplex.next ℕ n).symm with he
  have hgc : (cochainSC A n).g = (inhomogeneousCochains A).d n (n + 1) ≫ e.hom :=
    (HomologicalComplex.d_comp_XIsoOfEq_hom (inhomogeneousCochains A)
      (CochainComplex.next ℕ n).symm n).symm
  have hcomp : (cochainSC A n).g.hom (f : (cochainSC A n).X₂)
      = e.hom.hom (((inhomogeneousCochains A).d n (n + 1)).hom f) := by
    conv_lhs => rw [hgc]
    rfl
  have hdd : ((inhomogeneousCochains A).d n (n + 1)).hom f
      = (inhomogeneousCochains.d A n).hom f :=
    congrArg
      (fun φ : (inhomogeneousCochains A).X n ⟶ (inhomogeneousCochains A).X (n + 1) => φ.hom f)
      (inhomogeneousCochains.d_def A n)
  rw [Zcoc, LinearMap.mem_ker]
  change (cochainSC A n).g.hom (f : (cochainSC A n).X₂) = 0 ↔
    (inhomogeneousCochains.d A n).hom f = 0
  rw [hcomp, hdd]
  have hinj : Function.Injective e.hom.hom :=
    Function.LeftInverse.injective (g := e.inv.hom) (fun x => by
      rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply])
  constructor
  · intro h; exact hinj (h.trans (map_zero e.hom.hom).symm)
  · intro h; rw [h]; exact map_zero _

/-- The cochain underlying any cohomology cocycle is a genuine cocycle: `d (iCocycles c) = 0`.
Canonical shared lemma reused by `CFT/Cup/Functorial.lean` and `CFT/Cup/ChangeOfGroup.lean`. -/
theorem d_iCocycles_eq_zero (A : Rep k G) (n : ℕ) (c : groupCohomology.cocycles A n) :
    (inhomogeneousCochains.d A n).hom (groupCohomology.iCocycles A n c) = 0 :=
  (mem_Zcoc_iff A n _).mp (cocycleClass_coe A n c ▸ (cocycleClass A n c).2)

set_option backward.isDefEq.respectTransparency.types false in
/-- The incoming differential of the degree-`m+1` short complex is `d_m`, up to the
`prev (m+1) = m` reindexing of its source object; hence its range (a submodule of
the degree-`m+1` cochains) agrees with the range of `d_m`. -/
theorem range_cochainSC_f_succ (A : Rep k G) (m : ℕ) :
    LinearMap.range (cochainSC A (m + 1)).f.hom
      = LinearMap.range ((inhomogeneousCochains A).d m (m + 1)).hom := by
  set e := (inhomogeneousCochains A).XIsoOfEq (CochainComplex.prev_nat_succ m) with he
  -- The incoming differential of `sc (m+1)` is `d (prev (m+1)) (m+1)`; via `XIsoOfEq`
  -- it factors as `e.hom ≫ d m (m+1)`, all within the ambient complex (no `X₂` mismatch).
  have hd : ∀ v : ((Fin ((ComplexShape.up ℕ).prev (m + 1)) → G) → A),
      ((inhomogeneousCochains A).d ((ComplexShape.up ℕ).prev (m + 1)) (m + 1)).hom v
        = ((inhomogeneousCochains A).d m (m + 1)).hom (e.hom.hom v) := by
    intro v
    rw [he, show (inhomogeneousCochains A).d ((ComplexShape.up ℕ).prev (m + 1)) (m + 1)
        = ((inhomogeneousCochains A).XIsoOfEq (CochainComplex.prev_nat_succ m)).hom
            ≫ (inhomogeneousCochains A).d m (m + 1) from
      (HomologicalComplex.XIsoOfEq_hom_comp_d (inhomogeneousCochains A)
        (CochainComplex.prev_nat_succ m) (m + 1)).symm, ModuleCat.comp_apply]
  have e1 : ∀ v, e.hom.hom (e.inv.hom v) = v := by
    intro v; rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact ⟨e.hom.hom v, (hd v).symm⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨e.inv.hom v, ?_⟩
    calc (cochainSC A (m + 1)).f.hom (e.inv.hom v)
        = ((inhomogeneousCochains A).d m (m + 1)).hom (e.hom.hom (e.inv.hom v)) := hd _
      _ = ((inhomogeneousCochains A).d m (m + 1)).hom v := by rw [e1]

/-- Membership in the coboundaries `Bⁿ` (as a submodule of `↥Zⁿ`) is preimage under
`Zⁿ.subtype` of the range of the incoming differential `dₙ₋₁`. -/
theorem mem_Bcoc_iff (A : Rep k G) (n : ℕ) (z : Zcoc A n) :
    z ∈ Bcoc A n ↔ (z : (Fin n → G) → A) ∈ LinearMap.range (cochainSC A n).f.hom := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, Subtype.ext hw⟩

/-- The degree-`0` coboundaries vanish (`B⁰ = ⊥`), since the incoming differential
of `sc 0` has source `prev 0 = 0` and is the zero map. -/
theorem Bcoc_zero (A : Rep k G) : Bcoc A 0 = ⊥ := by
  have hf : (cochainSC A 0).f = 0 := (inhomogeneousCochains A).shape _ _ (by simp)
  have hf0 : (cochainSC A 0).f.hom = 0 := by rw [hf]; rfl
  rw [eq_bot_iff]
  intro z hz
  rw [mem_Bcoc_iff] at hz
  obtain ⟨w, hw⟩ := hz
  rw [Submodule.mem_bot]
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, ← hw, hf0]
  rfl

/-- Constructor for coboundary membership in degree `m+1`: if the underlying cochain
of `z` is `d_m w`, then `z ∈ Bᵐ⁺¹`. -/
theorem coboundary_mem_Bcoc (A : Rep k G) (m : ℕ) (w : (Fin m → G) → A)
    (z : Zcoc A (m + 1))
    (h : (z : (Fin (m + 1) → G) → A) = (inhomogeneousCochains.d A m).hom w) :
    z ∈ Bcoc A (m + 1) := by
  rw [mem_Bcoc_iff, range_cochainSC_f_succ]
  refine ⟨w, ?_⟩
  rw [inhomogeneousCochains.d_def]
  exact h.symm

omit [Group G] in
/-- Transport of a cochain along an equality of degrees is precomposition with the
corresponding `Fin.cast` reindexing. -/
theorem eqRec_cochain {X : Type u} {a b : ℕ} (h : a = b) (f : (Fin a → G) → X) :
    (h ▸ f) = fun g : Fin b → G => f (fun i => g (Fin.cast h i)) := by
  subst h; rfl

/-- The underlying cochain of a degree-transported cocycle is the transport of the
underlying cochain. -/
theorem coe_eqRec_Zcoc (A : Rep k G) {a b : ℕ} (h : a = b) (z : Zcoc A a) :
    ((h ▸ z : Zcoc A b) : (Fin b → G) → A) = h ▸ (z : (Fin a → G) → A) := by
  subst h; rfl

/-- Coboundary membership is preserved under transport along an equality of degrees. -/
theorem mem_Bcoc_cast (A : Rep k G) {a b : ℕ} (h : a = b) (z : Zcoc A a) :
    z ∈ Bcoc A a ↔ (h ▸ z : Zcoc A b) ∈ Bcoc A b := by
  subst h; rfl

/-! ### Well-definedness inputs for the descent -/

/-- Cocycles cup to cocycles (`hZ` input to `bilinearQuotient`). -/
theorem cupH_hZ (A B : Rep k G) (p q : ℕ) :
    ∀ x ∈ Zcoc A p, ∀ y ∈ Zcoc B q,
      cupCochain A B p q x y ∈ Zcoc (A ⊗ B) (p + q) := by
  intro x hx y hy
  rw [mem_Zcoc_iff] at hx hy ⊢
  exact cupCochain_cocycle A B p q x y hx hy

/-- A coboundary cupped with a cocycle is a coboundary (`hBM` input). -/
theorem cupH_hBM (A B : Rep k G) (p q : ℕ) :
    ∀ x : Zcoc A p, x ∈ Bcoc A p → ∀ y : Zcoc B q,
      restrictBilin (cupCochain A B p q) (Zcoc A p) (Zcoc B q) (Zcoc (A ⊗ B) (p + q))
        (cupH_hZ A B p q) x y ∈ Bcoc (A ⊗ B) (p + q) := by
  intro x hx y
  rcases p with _ | m
  · rw [Bcoc_zero, Submodule.mem_bot] at hx
    subst hx
    rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · rw [mem_Bcoc_iff, range_cochainSC_f_succ] at hx
    obtain ⟨w, hw⟩ := hx
    rw [inhomogeneousCochains.d_def] at hw
    have hy : (inhomogeneousCochains.d B q).hom (y : (Fin q → G) → B) = 0 :=
      (mem_Zcoc_iff B q _).mp y.2
    have he : (m + 1) + q = m + q + 1 := by omega
    rw [mem_Bcoc_cast (A ⊗ B) he]
    refine coboundary_mem_Bcoc (A ⊗ B) (m + q) (cupCochain A B m q w (y : _)) _ ?_
    rw [coe_eqRec_Zcoc, eqRec_cochain, restrictBilin_apply_coe, ← hw]
    exact cupCochain_coboundary_left A B m q w (y : _) hy

/-- A cocycle cupped with a coboundary is a coboundary (`hBN` input). Cast-free,
since `p + (q + 1)` is definitionally `p + q + 1`. -/
theorem cupH_hBN (A B : Rep k G) (p q : ℕ) :
    ∀ x : Zcoc A p, ∀ y : Zcoc B q, y ∈ Bcoc B q →
      restrictBilin (cupCochain A B p q) (Zcoc A p) (Zcoc B q) (Zcoc (A ⊗ B) (p + q))
        (cupH_hZ A B p q) x y ∈ Bcoc (A ⊗ B) (p + q) := by
  intro x y hy
  rcases q with _ | m
  · rw [Bcoc_zero, Submodule.mem_bot] at hy
    subst hy
    rw [map_zero]
    exact Submodule.zero_mem _
  · rw [mem_Bcoc_iff, range_cochainSC_f_succ] at hy
    obtain ⟨w, hw⟩ := hy
    rw [inhomogeneousCochains.d_def] at hw
    have hx : (inhomogeneousCochains.d A p).hom (x : (Fin p → G) → A) = 0 :=
      (mem_Zcoc_iff A p _).mp x.2
    refine coboundary_mem_Bcoc (A ⊗ B) (p + m)
      ((-1 : k) ^ p • cupCochain A B p m (x : _) w) _ ?_
    rw [restrictBilin_apply_coe, ← hw, map_smul]
    exact cupCochain_coboundary_right A B p m (x : _) w hx

/-! ### The cohomology-level cup product -/

/-- **The cohomology-level cup product** (blueprint `cup:leibniz`, Prop. 2.3):
`∪ : Hᵖ(G,A) × Hᵍ(G,B) → H^{p+q}(G, A⊗B)`, obtained by descending the cochain-level
`cupCochain` through the concrete quotient description `cohomologyQuotEquiv`. This
is a genuine bilinear `def`; it contains no `sorry`, and becomes axioms-clean once
the upstream Leibniz `sorry` (`cup-4-1-1`) is discharged. -/
noncomputable def cupH (A B : Rep k G) (p q : ℕ) :
    groupCohomology A p →ₗ[k] groupCohomology B q →ₗ[k] groupCohomology (A ⊗ B) (p + q) :=
  ((bilinearQuotient (cupCochain A B p q) (Zcoc A p) (Bcoc A p) (Zcoc B q) (Bcoc B q)
        (Zcoc (A ⊗ B) (p + q)) (Bcoc (A ⊗ B) (p + q)) (cupH_hZ A B p q)
        (cupH_hBM A B p q) (cupH_hBN A B p q)).compr₂
      (cohomologyQuotEquiv (A ⊗ B) (p + q)).symm.toLinearMap).compl₁₂
    (cohomologyQuotEquiv A p).toLinearMap (cohomologyQuotEquiv B q).toLinearMap

/-- Computation of `cupH` on explicit cocycle representatives: the cup of the classes
of cocycles `a`, `b` is the class of the cochain-level cup `cupCochain A B p q a b`.
This lets downstream consumers compute `cupH` on `π ∘ cocyclesMk` representatives. -/
theorem cupH_π_π (A B : Rep k G) (p q : ℕ)
    (a : (Fin p → G) → A) (ha : (inhomogeneousCochains.d A p).hom a = 0)
    (b : (Fin q → G) → B) (hb : (inhomogeneousCochains.d B q).hom b = 0) :
    cupH A B p q (groupCohomology.π A p (cocyclesMk a ha))
        (groupCohomology.π B q (cocyclesMk b hb))
      = groupCohomology.π (A ⊗ B) (p + q)
          (cocyclesMk (cupCochain A B p q a b) (cupCochain_cocycle A B p q a b ha hb)) := by
  have key :
      restrictBilin (cupCochain A B p q) (Zcoc A p) (Zcoc B q) (Zcoc (A ⊗ B) (p + q))
          (cupH_hZ A B p q) (cocycleClass A p (cocyclesMk a ha))
          (cocycleClass B q (cocyclesMk b hb))
        = cocycleClass (A ⊗ B) (p + q)
            (cocyclesMk (cupCochain A B p q a b) (cupCochain_cocycle A B p q a b ha hb)) := by
    apply Subtype.ext
    rw [restrictBilin_apply_coe, cocycleClass_coe, cocycleClass_coe, cocycleClass_coe,
      iCocycles_mk, iCocycles_mk, iCocycles_mk]
  rw [cupH, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, cohomologyQuotEquiv_π, cohomologyQuotEquiv_π,
    bilinearQuotient_mk_mk, key, ← cohomologyQuotEquiv_π, LinearEquiv.symm_apply_apply]

/-! ### Degree-`(0,0)` cup product and its compatibility with `cupH`

Blueprint `\label{cup:leibniz}` at degree `0` together with the degree-`0`
identification `H⁰(G, -) ≅ (-)ᴳ` (`groupCohomology.H0Iso`, blueprint
`\label{foundations:H0}`). At degree `(0, 0)` the cup product is the elementary
tensor map `(a, b) ↦ a ⊗ₜ b` on invariants. -/

/-- **The degree-`(0,0)` cup identification** (blueprint `cup:leibniz` at degree `0`,
`foundations:H0`): the `k`-bilinear map `Aᴳ × Bᴳ → (A ⊗ B)ᴳ`, `(a, b) ↦ a ⊗ₜ b`.
Well-definedness is `σ • (a ⊗ b) = (σ • a) ⊗ (σ • b) = a ⊗ b` for the tensor action
`A.ρ.tprod B.ρ`. Genuine `def`, no `sorry`. -/
noncomputable def cup00 (A B : Rep k G) :
    A.ρ.invariants →ₗ[k] B.ρ.invariants →ₗ[k] (A ⊗ B : Rep k G).ρ.invariants :=
  LinearMap.mk₂ k
    (fun a b => ⟨(a : A) ⊗ₜ[k] (b : B), by
      rw [Representation.mem_invariants]
      intro g
      rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul, a.2 g, b.2 g]⟩)
    (fun a₁ a₂ b => by apply Subtype.ext; simp [TensorProduct.add_tmul])
    (fun r a b => by apply Subtype.ext; simp [TensorProduct.smul_tmul'])
    (fun a b₁ b₂ => by apply Subtype.ext; simp [TensorProduct.tmul_add])
    (fun r a b => by apply Subtype.ext; simp [TensorProduct.tmul_smul])

@[simp]
theorem cup00_apply_coe (A B : Rep k G) (a : A.ρ.invariants) (b : B.ρ.invariants) :
    ((cup00 A B a b : (A ⊗ B : Rep k G).ρ.invariants) : (A ⊗ B : Rep k G))
      = (a : A) ⊗ₜ[k] (b : B) := rfl

/-- The degree-`0` cocycle equation is automatic for the constant `0`-cochain
`(cochainsIso₀ A).inv a` attached to an invariant `a`: `d₀` of it vanishes because
`A.ρ (g 0) a = a`. -/
theorem d_cochainsIso₀_inv_invariant (A : Rep k G) (a : A.ρ.invariants) :
    (inhomogeneousCochains.d A 0).hom ((cochainsIso₀ A).inv.hom (a : A)) = 0 := by
  ext g
  simp [cochainsIso₀, a.2 (g 0), inhomogeneousCochains.d,
    Pi.zero_apply (M := fun _ => A)]

/-- `(H0Iso A).inv` on an invariant `a` is the cohomology class of the constant
`0`-cochain `(cochainsIso₀ A).inv a`. This transports `H0Iso` back to the explicit
cocycle representatives that `cupH_π_π` computes on. -/
theorem H0Iso_inv_eq_π (A : Rep k G) (a : A.ρ.invariants) :
    (groupCohomology.H0Iso A).inv.hom a
      = groupCohomology.π A 0
          (cocyclesMk ((cochainsIso₀ A).inv.hom (a : A))
            (d_cochainsIso₀_inv_invariant A a)) := by
  have hmk : cocyclesMk ((cochainsIso₀ A).inv.hom (a : A))
        (d_cochainsIso₀_inv_invariant A a) = (cocyclesIso₀ A).inv a := by
    rw [← cocyclesMk₀_eq]
  rw [hmk]
  -- Apply the injective `(H0Iso A).hom` and cancel via `π_comp_H0Iso_hom`.
  apply (ModuleCat.mono_iff_injective (groupCohomology.H0Iso A).hom).1 inferInstance
  rw [groupCohomology.π_comp_H0Iso_hom_apply]
  simp

/-- **Degree-`(0,0)` compatibility square** (blueprint `cup:leibniz`, `foundations:H0`):
under the degree-`0` identification `groupCohomology.H0Iso` (`H⁰(G, -) ≅ (-)ᴳ`), the
cohomology-level cup product `cupH A B 0 0` corresponds to the elementary tensor map
`cup00 A B` on invariants. Stated through `(H0Iso _).inv`, i.e. the downward
direction of the square (equivalent to the `H0Iso.hom` form since `H0Iso` is an
iso). Note `0 + 0 = 0`. -/
theorem cupH_zero_zero (A B : Rep k G) (a : A.ρ.invariants) (b : B.ρ.invariants) :
    cupH A B 0 0 ((groupCohomology.H0Iso A).inv.hom a) ((groupCohomology.H0Iso B).inv.hom b)
      = (groupCohomology.H0Iso (A ⊗ B)).inv.hom (cup00 A B a b) := by
  rw [H0Iso_inv_eq_π A a, H0Iso_inv_eq_π B b, H0Iso_inv_eq_π (A ⊗ B) (cup00 A B a b),
    cupH_π_π]
  -- Reduce to equality of the underlying `0`-cochains.
  apply congrArg (groupCohomology.π (A ⊗ B) 0)
  apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles (A ⊗ B) 0)).1 inferInstance
  rw [iCocycles_mk, iCocycles_mk]
  -- `cupCochain A B 0 0 α β = (cochainsIso₀ (A⊗B)).inv (a ⊗ₜ b)`, both constant `a ⊗ₜ b`.
  funext g
  rw [cupCochain_apply, cup00_apply_coe,
    show cupPrefix 0 0 g = 1 from by simp [cupPrefix, List.ofFn_zero], map_one,
    Module.End.one_apply]
  rfl

end CupH

/-! ## The pairing-composed cup product `cupHPairing`

Given a `Rep k G` morphism `φ : A ⊗ B ⟶ C` (a `G`-equivariant pairing), we
post-compose the cohomology-level cup product `cupH A B p q` with the functorial
map on group cohomology induced by `φ` along the identity of `G`,
`groupCohomology.map (MonoidHom.id G) φ (p+q) : H^{p+q}(G, A⊗B) ⟶ H^{p+q}(G, C)`
(Mathlib `RepresentationTheory/.../GroupCohomology/Functoriality.lean`). The
result is the paired cup product
`Hᵖ(G,A) ×ₖ Hᵍ(G,B) → H^{p+q}(G, C)` (blueprint `cup:leibniz`). -/

section CupHPairing

open groupCohomology MonoidalCategory

variable {k G : Type u} [CommRing k] [Group G]

/-- **The pairing-composed cup product** (blueprint `cup:leibniz`): post-compose
`cupH A B p q` with the cohomology map functorially induced by a `G`-module
pairing `φ : A ⊗ B ⟶ C`. Genuine bilinear `def`; contains no `sorry`, and is
axioms-clean once the upstream Leibniz `sorry` (`cup-4-1-1`) — through which
`cupH` flows — is discharged. -/
noncomputable def cupHPairing (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℕ) :
    groupCohomology A p →ₗ[k] groupCohomology B q →ₗ[k] groupCohomology C (p + q) :=
  (cupH A B p q).compr₂ (groupCohomology.map (MonoidHom.id G) φ (p + q)).hom

/-- `cupHPairing` on explicit representatives: it is the functorial image under `φ`
of the plain cup `cupH A B p q x y`. -/
@[simp]
theorem cupHPairing_apply (A B C : Rep k G) (φ : A ⊗ B ⟶ C) (p q : ℕ)
    (x : groupCohomology A p) (y : groupCohomology B q) :
    cupHPairing A B C φ p q x y
      = (groupCohomology.map (MonoidHom.id G) φ (p + q)).hom (cupH A B p q x y) :=
  rfl

/-- Naturality of `cupHPairing` in the pairing: composing the pairing with a further
`G`-module map `ψ : C ⟶ D` composes the paired cup with the functorial map of `ψ`. -/
theorem cupHPairing_comp (A B C D : Rep k G) (φ : A ⊗ B ⟶ C) (ψ : C ⟶ D) (p q : ℕ)
    (x : groupCohomology A p) (y : groupCohomology B q) :
    cupHPairing A B D (φ ≫ ψ) p q x y
      = (groupCohomology.map (MonoidHom.id G) ψ (p + q)).hom
          (cupHPairing A B C φ p q x y) := by
  rw [cupHPairing_apply, cupHPairing_apply, groupCohomology.map_id_comp]
  rfl

/-! ### Cochain-representative computation of `cupHPairing`

Shared substrate for the `cup:delta` / `cup:delta-both` sign chases: both
`cupHPairing` and the functorial map `groupCohomology.map (𝟙 G) φ` must be computed
on explicit `π ∘ cocyclesMk` representatives. -/

open groupCohomology in
/-- The cochain chain-map rule `CFT.Foundations.d_comp_cochain`, phrased with the
`ModuleCat.Hom.hom` of `inhomogeneousCochains.d`: `d (ψ ∘ w) = ψ ∘ d w`. -/
theorem d_hom_comp_cochain {A B : Rep.{u} k G} (ψ : A ⟶ B) {n : ℕ} (w : (Fin n → G) → A) :
    (inhomogeneousCochains.d B n).hom (ψ.hom ∘ w)
      = ψ.hom ∘ (inhomogeneousCochains.d A n).hom w := by
  have h := CFT.Foundations.d_comp_cochain ψ w
  rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def] at h
  exact h

/-- Pointwise reading of a commuting square of `G`-module maps: `f ≫ g = f' ≫ g'`
gives `g (f x) = g' (f' x)`. -/
theorem hom_apply_of_comp_eq {X Y Y' Z : Rep.{u} k G} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (h : f ≫ g = f' ≫ g') (x : X) :
    g.hom (f.hom x) = g'.hom (f'.hom x) := by
  have h2 := congr(($h).hom x)
  rwa [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.comp_apply] at h2

open MonoidalCategory TensorProduct in
/-- Pointwise reading of a commuting square of pairings: if
`(f₁ ⊗ g₁) ≫ φ = (f₂ ⊗ g₂) ≫ ψ`, then `φ (f₁ u ⊗ g₁ v) = ψ (f₂ u ⊗ g₂ v)`. Turns the
pairing-compatibility hypotheses of `cup:delta-both` into element-level identities. -/
theorem tensorHom_comp_hom_tmul {X₁ X₂ Y₁ Y₂ Z₁ Z₂ C : Rep.{u} k G}
    {f₁ : X₁ ⟶ Y₁} {g₁ : X₂ ⟶ Y₂} {f₂ : X₁ ⟶ Z₁} {g₂ : X₂ ⟶ Z₂}
    {φ : Y₁ ⊗ Y₂ ⟶ C} {ψ : Z₁ ⊗ Z₂ ⟶ C} (h : tensorHom f₁ g₁ ≫ φ = tensorHom f₂ g₂ ≫ ψ)
    (u : X₁) (v : X₂) :
    φ.hom (f₁.hom u ⊗ₜ[k] g₁.hom v) = ψ.hom (f₂.hom u ⊗ₜ[k] g₂.hom v) := by
  have h3 := hom_apply_of_comp_eq h (u ⊗ₜ[k] v)
  rwa [Rep.hom_tensorHom, Rep.hom_tensorHom, Representation.IntertwiningMap.tensor_apply,
    Representation.IntertwiningMap.tensor_apply] at h3

open groupCohomology CFT.Foundations in
/-- Post-composition by a `G`-module map `φ` sends an `n`-cocycle to an `n`-cocycle:
if `d z = 0` then `d (φ.hom ∘ z) = φ.hom ∘ d z = 0`. This is the cocycle side
condition packaged for `cocyclesMk (φ.hom ∘ z)`. -/
-- blueprint.tex cup:delta: φ preserves the cocycle condition (chain-map property)
theorem d_cochain_comp_eq_zero {A B : Rep.{u} k G} (φ : A ⟶ B) {n : ℕ}
    (z : (Fin n → G) → A) (hz : (inhomogeneousCochains.d A n).hom z = 0) :
    (inhomogeneousCochains.d B n).hom (φ.hom ∘ z) = 0 := by
  have h := d_comp_cochain φ z
  rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def] at h
  have hz' : (inhomogeneousCochains.d A n) z = 0 := hz
  rw [show (inhomogeneousCochains.d B n).hom (φ.hom ∘ z)
        = (inhomogeneousCochains.d B n) (φ.hom ∘ z) from rfl, h, hz']
  ext c
  exact map_zero _

open groupCohomology CFT.Foundations in
/-- **Representative computation of the functorial map on cohomology.** For a
`G`-module map `φ : A ⟶ B` and an `n`-cocycle `z`, the functorial map
`groupCohomology.map (𝟙 G) φ n` sends the class of `z` to the class of the
post-composed cocycle `φ.hom ∘ z`. Route: naturality `π_map` reduces this to the
corresponding statement for `cocyclesMap`, computed via `cyclesMap_i` and
`cochainsMap_id_f_apply`. -/
-- blueprint.tex cup:delta: groupCohomology.map on cocycle representatives
theorem map_id_π_cocyclesMk {A B : Rep.{u} k G} (φ : A ⟶ B) {n : ℕ}
    (z : (Fin n → G) → A) (hz : (inhomogeneousCochains.d A n).hom z = 0) :
    (groupCohomology.map (MonoidHom.id G) φ n).hom
        (groupCohomology.π A n (cocyclesMk z hz))
      = groupCohomology.π B n
          (cocyclesMk (φ.hom ∘ z) (d_cochain_comp_eq_zero φ z hz)) := by
  -- `cocyclesMap` on the explicit cocycle is the explicit post-composed cocycle.
  have hcm : groupCohomology.cocyclesMap (MonoidHom.id G) φ n (cocyclesMk z hz)
      = cocyclesMk (φ.hom ∘ z) (d_cochain_comp_eq_zero φ z hz) := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles B n)).1 inferInstance
    rw [iCocycles_mk, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i,
      ModuleCat.comp_apply, iCocycles_mk, cochainsMap_id_f_apply]
  -- Naturality of `π` under the functorial maps.
  have h := congr($(groupCohomology.π_map (MonoidHom.id G) φ n) (cocyclesMk z hz))
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hcm] at h
  exact h

/-- **Representative computation of `cupHPairing`.** The paired cup product of the
classes of cocycles `a`, `b` is the class of the post-composed cochain-level cup
`φ.hom ∘ cupCochain A B p q a b`. This is the shared substrate that the
`cup:delta` / `cup:delta-both` chases (`cup-5-2`, `cup-5-3`) compute against.
Combines `cupH_π_π` with `map_id_π_cocyclesMk`. -/
-- blueprint.tex cup:delta: cupHPairing on cocycle representatives
theorem cupHPairing_π_π {A B C : Rep.{u} k G} (φ : A ⊗ B ⟶ C) (p q : ℕ)
    (a : (Fin p → G) → A) (ha : (inhomogeneousCochains.d A p).hom a = 0)
    (b : (Fin q → G) → B) (hb : (inhomogeneousCochains.d B q).hom b = 0) :
    cupHPairing A B C φ p q
        (groupCohomology.π A p (cocyclesMk a ha))
        (groupCohomology.π B q (cocyclesMk b hb))
      = groupCohomology.π C (p + q)
          (cocyclesMk (φ.hom ∘ cupCochain A B p q a b)
            (d_cochain_comp_eq_zero φ _ (cupCochain_cocycle A B p q a b ha hb))) := by
  rw [cupHPairing_apply, cupH_π_π, map_id_π_cocyclesMk]

open MonoidalCategory in
/-- **Naturality of the cochain-level cup product in both module arguments.** For
`G`-module maps `fA : A ⟶ A'` and `fB : B ⟶ B'`, post-composing the cup cochain
`a ∪ b` with `fA ⊗ fB` equals the cup cochain of the post-composed cochains
`fA.hom ∘ a` and `fB.hom ∘ b`. Termwise this is
`(fA ⊗ fB)(x ⊗ ρ(σ)y) = fA x ⊗ fB(ρ(σ)y) = fA x ⊗ ρ'(σ)(fB y)`, the last step by
`G`-equivariance of `fB` (`Rep.hom_comm_apply`). This is the cochain substrate for
the `cup:delta` chases. -/
-- blueprint.tex cup:delta / cup:functorial: cochain cup is natural in both slots
theorem cupCochain_tensorHom_comp {A A' B B' : Rep.{u} k G}
    (fA : A ⟶ A') (fB : B ⟶ B') (p q : ℕ)
    (a : (Fin p → G) → A) (b : (Fin q → G) → B) :
    (MonoidalCategory.tensorHom fA fB).hom ∘ cupCochain A B p q a b
      = cupCochain A' B' p q (fA.hom ∘ a) (fB.hom ∘ b) := by
  funext g
  simp only [Function.comp_apply, cupCochain_apply, Rep.hom_tensorHom]
  rw [Representation.IntertwiningMap.tensor_apply, Rep.hom_comm_apply fB]

end CupHPairing

/-! ## Cohomology-level cup propositions (`cup:delta`, `cup:delta-both`,
`cup:assoc-comm`, `cup:hom-pairing`)

Faithful statements of the four cohomology-level cup propositions of blueprint
Part 2, phrased **elementwise** against the bilinear cup maps `cupH` / `cupHPairing`
of this module and the connecting homomorphisms `groupCohomology.δ` of
`CFT.Foundations.LongExactSequence` (blueprint `foundations:les`). All proofs are
deferred; nothing new is defined here. A pairing `A × B → C` is a morphism
`φ : A ⊗ B ⟶ C` in `Rep k G`, and "the pairing induces `A′ × B → C′`" is encoded as
the commuting-square hypotheses relating `φ` to the inclusion/projection maps of the
short exact sequences, exactly as in `CFT.Cup.tateCup_delta_both`. -/

section CupCohomologyProps

open groupCohomology MonoidalCategory CFT.Foundations

variable {k G : Type u} [CommRing k] [Group G]

/-- `cocyclesMk` is compatible with scalar multiplication. -/
theorem cocyclesMk_smul {A : Rep k G} {n : ℕ} (c : k) (v : (Fin n → G) → A)
    (hv : (inhomogeneousCochains.d A n).hom v = 0)
    (hcv : (inhomogeneousCochains.d A n).hom (c • v) = 0) :
    cocyclesMk (c • v) hcv = c • cocyclesMk v hv := by
  apply (ModuleCat.mono_iff_injective (iCocycles A n)).1 inferInstance
  rw [map_smul, iCocycles_mk, iCocycles_mk]

/-- Any cohomology cocycle is `cocyclesMk` of its underlying cochain. -/
theorem exists_cocyclesMk {A : Rep k G} {n : ℕ} (z : cocycles A n) :
    ∃ (v : (Fin n → G) → A) (hv : (inhomogeneousCochains.d A n).hom v = 0),
      cocyclesMk v hv = z := by
  refine ⟨iCocycles A n z, ?_, ?_⟩
  · rw [← inhomogeneousCochains.d_def]
    exact congr($((inhomogeneousCochains A).iCycles_d n (n + 1)) z)
  · apply (ModuleCat.mono_iff_injective (iCocycles A n)).1 inferInstance
    rw [iCocycles_mk]

/-- The cochain `x` of a `δ`-representative (`f ∘ x = d y`, as produced by
`CFT.Foundations.exists_δ_cochain_repr`) is a cocycle. -/
theorem d_hom_eq_zero_of_comp_eq_d {S : ShortComplex (Rep k G)} (hS : S.ShortExact) {n : ℕ}
    {y : (Fin n → G) → S.X₂} {x : (Fin (n + 1) → G) → S.X₁}
    (hx : S.f.hom ∘ x = (inhomogeneousCochains S.X₂).d n (n + 1) y) :
    (inhomogeneousCochains.d S.X₁ (n + 1)).hom x = 0 := by
  have hh : (inhomogeneousCochains.d S.X₁ (n + 1)).hom
      (iCocycles S.X₁ (n + 1) (cocyclesMkOfCompEqD hS hx)) = 0 := by
    rw [← inhomogeneousCochains.d_def]
    exact congr($((inhomogeneousCochains S.X₁).iCycles_d (n + 1) (n + 2))
      (cocyclesMkOfCompEqD hS hx))
  rwa [iCocycles_mk] at hh

/-- Transport of the inhomogeneous differential across a degree equality on the
target: for `h : n + 1 = m`, applying the (non-adjacent) differential `d n m` to a
cochain `u` equals the `Fin.cast`-transport (`h ▸`) of the native `d n (n+1) u`.
Used to relate the `δ hSC (p+q) (p+1+q)` degree bookkeeping of `cup:delta`(i) to
the native `(p+q)+1` differential (which is not syntactically `p+1+q`). -/
theorem inhomogeneousCochains_d_cast {A : Rep k G} {n m : ℕ} (h : n + 1 = m)
    (u : (Fin n → G) → A) :
    (inhomogeneousCochains A).d n m u = h ▸ (inhomogeneousCochains.d A n).hom u := by
  subst h
  rw [inhomogeneousCochains.d_def]

/-- **Compatibility with connecting maps, part (i)** (blueprint `cup:delta`(i)).
For short exact sequences `SA : 0 → A′ → A → A″ → 0` and `SC : 0 → C′ → C → C″ → 0`,
a `G`-module `B`, and a pairing `φ : A ⊗ B ⟶ C` inducing `φ' : A′ ⊗ B ⟶ C′`
(`hφ'`) and `φ'' : A″ ⊗ B ⟶ C″` (`hφ''`), the connecting maps satisfy
`δ(α″ ∪_{φ''} β) = (δα″) ∪_{φ'} β` in `Hᵖ⁺ᵍ⁺¹(G, C′)`. -/
-- Long proof (≈70 tactic lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Mostly: it is the explicit `δ` sign chase through
--   `groupCohomology.δ_apply` — cocycle representatives, a `δ`-lift (`ya`, `xa`), the image of the
--   lifted cup under `g` (`hylift`), the coboundary identity `f ∘ xw = d (φ ∘ (ya ∪ b))` (`hxSC`).
-- * A general lemma to extract, or a construction to fix? Done in the port: the pointwise reading
--   of the squares `hφ'`/`hφ''` is `hom_apply_of_comp_eq`, the `.hom` form of the chain-map rule
--   is `d_hom_comp_cochain`, the cocycle property of a `δ`-representative is
--   `d_hom_eq_zero_of_comp_eq_d` — all three shared with `cupH_delta_right`/`cupH_delta_both`.
--   What remains is specific to this degree bookkeeping (`p + q + 1 = p + 1 + q`).
-- * Suboptimal or circular? No: the representative chase is the blueprint's own proof; a route
--   through naturality of `δ` would first need the cup product as a morphism of complexes, which
--   this module does not construct. Nothing here is proved from the theorem it serves.
-- blueprint.tex cup:delta (Prop. after cup:functorial): δ(α″ ∪ β) = δα″ ∪ β
theorem cupH_delta_left
    {SA SC : ShortComplex (Rep k G)} (hSA : SA.ShortExact) (hSC : SC.ShortExact)
    (B : Rep k G)
    (φ : SA.X₂ ⊗ B ⟶ SC.X₂) (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ = φ' ≫ SC.f)
    (hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'')
    (p q : ℕ) (α'' : groupCohomology SA.X₃ p) (β : groupCohomology B q) :
    (groupCohomology.δ hSC (p + q) (p + 1 + q) (by omega)).hom
        (cupHPairing SA.X₃ B SC.X₃ φ'' p q α'' β)
      = cupHPairing SA.X₁ B SC.X₁ φ' (p + 1) q
          ((groupCohomology.δ hSA p (p + 1) rfl).hom α'') β := by
  induction α'' using groupCohomology_induction_on with
  | h za =>
  induction β using groupCohomology_induction_on with
  | h zb =>
  obtain ⟨a'', ha'', rfl⟩ := exists_cocyclesMk za
  obtain ⟨b, hb, rfl⟩ := exists_cocyclesMk zb
  have hidB : (𝟙 B : B ⟶ B).hom ∘ b = b := by funext i; simp
  have hcomm_g : ∀ w, SC.g.hom (φ.hom w)
      = φ''.hom ((tensorHom SA.g (𝟙 B)).hom w) :=
    hom_apply_of_comp_eq hφ''
  have hcomm_f : ∀ v, φ.hom ((tensorHom SA.f (𝟙 B)).hom v)
      = SC.f.hom (φ'.hom v) :=
    hom_apply_of_comp_eq hφ'
  obtain ⟨ya, xa, hya, hxa, hδa⟩ := exists_δ_cochain_repr hSA a'' ha''
  have hxa0 : (inhomogeneousCochains.d SA.X₁ (p + 1)).hom xa = 0 :=
    d_hom_eq_zero_of_comp_eq_d hSA hxa
  have hxa' : SA.f.hom ∘ xa = (inhomogeneousCochains.d SA.X₂ p).hom ya := by
    rw [← inhomogeneousCochains.d_def]; exact hxa
  rw [hδa]
  have hxaeq : (cocyclesMkOfCompEqD hSA hxa : cocycles SA.X₁ (p + 1))
      = cocyclesMk xa hxa0 := rfl
  rw [hxaeq, cupHPairing_π_π, cupHPairing_π_π]
  set xw : (Fin (p + 1 + q) → G) → SC.X₁ :=
    φ'.hom ∘ cupCochain SA.X₁ B (p + 1) q xa b with hxw_def
  have hz0 : (inhomogeneousCochains SC.X₃).d (p + q) (p + 1 + q)
      (φ''.hom ∘ cupCochain SA.X₃ B p q a'' b) = 0 := by
    rw [inhomogeneousCochains_d_cast (show p + q + 1 = p + 1 + q by omega),
      d_cochain_comp_eq_zero φ'' _ (cupCochain_cocycle SA.X₃ B p q a'' b ha'' hb),
      eqRec_cochain]
    rfl
  have hylift : (cochainsMap (MonoidHom.id G) SC.g).f (p + q)
        (φ.hom ∘ cupCochain SA.X₂ B p q ya b)
      = φ''.hom ∘ cupCochain SA.X₃ B p q a'' b := by
    rw [cochainsMap_id_f_apply]
    funext c
    simp only [Function.comp_apply, hcomm_g]
    have hg : (tensorHom SA.g (𝟙 B)).hom ∘ cupCochain SA.X₂ B p q ya b
        = cupCochain SA.X₃ B p q a'' b := by
      rw [cupCochain_tensorHom_comp, hidB, hya]
    congr 1
    exact congr($hg c)
  have hxSC : SC.f.hom ∘ xw
      = (inhomogeneousCochains SC.X₂).d (p + q) (p + 1 + q)
          (φ.hom ∘ cupCochain SA.X₂ B p q ya b) := by
    rw [inhomogeneousCochains_d_cast (show p + q + 1 = p + 1 + q by omega)]
    have hdc : (inhomogeneousCochains.d SC.X₂ (p + q)).hom
          (φ.hom ∘ cupCochain SA.X₂ B p q ya b)
        = φ.hom ∘ (inhomogeneousCochains.d (SA.X₂ ⊗ B) (p + q)).hom
            (cupCochain SA.X₂ B p q ya b) :=
      d_hom_comp_cochain φ _
    rw [hdc, ← cupCochain_coboundary_left SA.X₂ B p q ya b hb, hxw_def]
    funext g
    simp only [eqRec_cochain, Function.comp_apply]
    rw [← hcomm_f]
    have hnat : (tensorHom SA.f (𝟙 B)).hom ∘ cupCochain SA.X₁ B (p + 1) q xa b
        = cupCochain SA.X₂ B (p + 1) q ((inhomogeneousCochains.d SA.X₂ p).hom ya) b := by
      rw [cupCochain_tensorHom_comp, hidB, hxa']
    rw [show (tensorHom SA.f (𝟙 B)).hom (cupCochain SA.X₁ B (p + 1) q xa b g)
          = cupCochain SA.X₂ B (p + 1) q ((inhomogeneousCochains.d SA.X₂ p).hom ya) b g
        from congr($hnat g)]
    congr 1
  have hδSC := groupCohomology.δ_apply hSC (i := p + q) (j := p + 1 + q)
    (show p + q + 1 = p + 1 + q by omega)
    (φ''.hom ∘ cupCochain SA.X₃ B p q a'' b) hz0
    (φ.hom ∘ cupCochain SA.X₂ B p q ya b) hylift
    xw hxSC
  have hLHS : (groupCohomology.δ hSC (p + q) (p + 1 + q) (by omega)).hom
        (π SC.X₃ (p + q) (cocyclesMk (φ''.hom ∘ cupCochain SA.X₃ B p q a'' b)
          (d_cochain_comp_eq_zero φ'' _ (cupCochain_cocycle SA.X₃ B p q a'' b ha'' hb))))
      = π SC.X₁ (p + 1 + q) (cocyclesMkOfCompEqD hSC hxSC) := hδSC
  rw [hLHS]

/-- **Compatibility with connecting maps, part (ii)** (blueprint `cup:delta`(ii)).
For short exact sequences `SB : 0 → B′ → B → B″ → 0` and `SC : 0 → C′ → C → C″ → 0`,
a `G`-module `A`, and a pairing `φ : A ⊗ B ⟶ C` inducing `φ' : A ⊗ B′ ⟶ C′`
(`hφ'`) and `φ'' : A ⊗ B″ ⟶ C″` (`hφ''`), one has
`(-1)ᵖ δ(α ∪_{φ''} β″) = α ∪_{φ'} (δβ″)` in `Hᵖ⁺ᵍ⁺¹(G, C′)`. -/
-- Long proof (≈80 tactic lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Mostly: the mirror image of `cupH_delta_left`, plus the Koszul sign
--   `(-1)ᵖ` coming from the Leibniz rule in the second slot (`hleib`, the `pow_add` bookkeeping).
-- * A general lemma to extract, or a construction to fix? The shared steps were extracted in the
--   port (`hom_apply_of_comp_eq`, `d_hom_comp_cochain`, `d_hom_eq_zero_of_comp_eq_d`). Merging the
--   two halves into one lemma would need a slot-generic cup product, which is a construction
--   change out of scope for a port.
-- * Suboptimal or circular? No; same route as part (i), nothing proved from itself.
-- blueprint.tex cup:delta (Prop.): (-1)^p δ(α ∪ β″) = α ∪ δβ″
theorem cupH_delta_right
    {SB SC : ShortComplex (Rep k G)} (hSB : SB.ShortExact) (hSC : SC.ShortExact)
    (A : Rep k G)
    (φ : A ⊗ SB.X₂ ⟶ SC.X₂) (φ' : A ⊗ SB.X₁ ⟶ SC.X₁) (φ'' : A ⊗ SB.X₃ ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom (𝟙 A) SB.f ≫ φ = φ' ≫ SC.f)
    (hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom (𝟙 A) SB.g ≫ φ'')
    (p q : ℕ) (α : groupCohomology A p) (β'' : groupCohomology SB.X₃ q) :
    ((-1 : k) ^ p) • (groupCohomology.δ hSC (p + q) (p + q + 1) rfl).hom
        (cupHPairing A SB.X₃ SC.X₃ φ'' p q α β'')
      = cupHPairing A SB.X₁ SC.X₁ φ' p (q + 1) α
          ((groupCohomology.δ hSB q (q + 1) rfl).hom β'') := by
  induction α using groupCohomology_induction_on with
  | h za =>
  induction β'' using groupCohomology_induction_on with
  | h zb =>
  obtain ⟨a, ha, rfl⟩ := exists_cocyclesMk za
  obtain ⟨b'', hb'', rfl⟩ := exists_cocyclesMk zb
  have hidA : (𝟙 A : A ⟶ A).hom ∘ a = a := by funext i; simp
  have hcomm_g : ∀ w, SC.g.hom (φ.hom w)
      = φ''.hom ((tensorHom (𝟙 A) SB.g).hom w) :=
    hom_apply_of_comp_eq hφ''
  have hcomm_f : ∀ v, φ.hom ((tensorHom (𝟙 A) SB.f).hom v)
      = SC.f.hom (φ'.hom v) :=
    hom_apply_of_comp_eq hφ'
  obtain ⟨yb, x, hyb, hxb, hδb⟩ := exists_δ_cochain_repr hSB b'' hb''
  have hx0 : (inhomogeneousCochains.d SB.X₁ (q + 1)).hom x = 0 :=
    d_hom_eq_zero_of_comp_eq_d hSB hxb
  have hxb' : SB.f.hom ∘ x = (inhomogeneousCochains.d SB.X₂ q).hom yb := by
    rw [← inhomogeneousCochains.d_def]; exact hxb
  set w : (Fin (p + (q + 1)) → G) → SC.X₁ :=
    φ'.hom ∘ cupCochain A SB.X₁ p (q + 1) a x with hw_def
  have hw0 : (inhomogeneousCochains.d SC.X₁ (p + (q + 1))).hom w = 0 :=
    d_cochain_comp_eq_zero φ' _ (cupCochain_cocycle A SB.X₁ p (q + 1) a x ha hx0)
  rw [hδb]
  have hxeq : (cocyclesMkOfCompEqD hSB hxb : cocycles SB.X₁ (q + 1)) = cocyclesMk x hx0 := rfl
  rw [hxeq, cupHPairing_π_π]
  rw [cupHPairing_π_π]
  have hleib : (inhomogeneousCochains.d (A ⊗ SB.X₂) (p + q)).hom
        (cupCochain A SB.X₂ p q a yb)
      = (-1 : k) ^ p • cupCochain A SB.X₂ p (q + 1) a
          ((inhomogeneousCochains.d SB.X₂ q).hom yb) := by
    have h := cupCochain_coboundary_right A SB.X₂ p q a yb ha
    rw [h, smul_smul, ← pow_add, show p + p = 2 * p by ring, pow_mul]
    simp
  have hdc : (inhomogeneousCochains.d SC.X₂ (p + q)).hom
        (φ.hom ∘ cupCochain A SB.X₂ p q a yb)
      = φ.hom ∘ (inhomogeneousCochains.d (A ⊗ SB.X₂) (p + q)).hom
          (cupCochain A SB.X₂ p q a yb) :=
    d_hom_comp_cochain φ _
  have hxSC : SC.f.hom ∘ ((-1 : k) ^ p • w)
      = (inhomogeneousCochains SC.X₂).d (p + q) (p + q + 1)
          (φ.hom ∘ cupCochain A SB.X₂ p q a yb) := by
    rw [inhomogeneousCochains.d_def, hdc, hleib]
    have hnat : cupCochain A SB.X₂ p (q + 1) a ((inhomogeneousCochains.d SB.X₂ q).hom yb)
        = (tensorHom (𝟙 A) SB.f).hom ∘ cupCochain A SB.X₁ p (q + 1) a x := by
      rw [← hxb', cupCochain_tensorHom_comp, hidA]
    funext c
    simp only [Function.comp_apply, Pi.smul_apply, map_smul]
    congr 1
    rw [hnat, Function.comp_apply, hcomm_f, hw_def, Function.comp_apply]
  have hz0 : (inhomogeneousCochains SC.X₃).d (p + q) (p + q + 1)
      (φ''.hom ∘ cupCochain A SB.X₃ p q a b'') = 0 := by
    rw [inhomogeneousCochains.d_def]
    exact d_cochain_comp_eq_zero φ'' _ (cupCochain_cocycle A SB.X₃ p q a b'' ha hb'')
  have hylift : (cochainsMap (MonoidHom.id G) SC.g).f (p + q)
        (φ.hom ∘ cupCochain A SB.X₂ p q a yb)
      = φ''.hom ∘ cupCochain A SB.X₃ p q a b'' := by
    rw [cochainsMap_id_f_apply]
    funext c
    simp only [Function.comp_apply, hcomm_g]
    have hg : (tensorHom (𝟙 A) SB.g).hom ∘ cupCochain A SB.X₂ p q a yb
        = cupCochain A SB.X₃ p q a b'' := by
      rw [cupCochain_tensorHom_comp, hidA, hyb]
    congr 1
    exact congr($hg c)
  have hδSC := groupCohomology.δ_apply hSC (i := p + q) (j := p + q + 1) rfl
    (φ''.hom ∘ cupCochain A SB.X₃ p q a b'') hz0
    (φ.hom ∘ cupCochain A SB.X₂ p q a yb) hylift
    ((-1 : k) ^ p • w) hxSC
  have hcw0 : (inhomogeneousCochains.d SC.X₁ (p + (q + 1))).hom ((-1 : k) ^ p • w) = 0 := by
    rw [map_smul, hw0, smul_zero]
  have hLHS : (groupCohomology.δ hSC (p + q) (p + q + 1) rfl).hom
        (π SC.X₃ (p + q) (cocyclesMk (φ''.hom ∘ cupCochain A SB.X₃ p q a b'')
          (d_cochain_comp_eq_zero φ'' _ (cupCochain_cocycle A SB.X₃ p q a b'' ha hb''))))
      = π SC.X₁ (p + q + 1) (cocyclesMkOfCompEqD hSC hxSC) := hδSC
  rw [hLHS]
  have hxSCeq : (cocyclesMkOfCompEqD hSC hxSC : cocycles SC.X₁ (p + q + 1))
      = cocyclesMk ((-1 : k) ^ p • w) hcw0 := rfl
  rw [hxSCeq, cocyclesMk_smul ((-1 : k) ^ p) w hw0 hcw0, map_smul, smul_smul,
    ← pow_add, show p + p = 2 * p by ring, pow_mul]
  simp only [neg_one_sq, one_pow, one_smul, hw_def]
  rfl

open groupCohomology in
/-- Degree-transport of the cohomology class of an explicit cocycle: transporting
`π C a [c]` along `e : a = b` is the class of the transported cochain `e ▸ c`. Used
to align the first summand of `cup:delta-both` (native degree `(p+1)+m`) with the
second (degree `p+(m+1)`). -/
theorem pi_eqRec_transport {C : Rep k G} {a b : ℕ} (e : a = b)
    (c : (Fin a → G) → C) (hc : inhomogeneousCochains.d C a c = 0) :
    e ▸ groupCohomology.π C a (cocyclesMk c hc)
      = groupCohomology.π C b (cocyclesMk (e ▸ c) (by subst e; exact hc)) := by
  subst e; rfl

open groupCohomology in
/-- The cohomology class of a coboundary vanishes: for any `n`-cochain `p`, the
`(n+1)`-cocycle `d p` maps to `0` under `π`. (At `port-source` this lemma lived in
`CFT/Foundations/LongExactSequence.lean`; `CFT_clean` golfed it away there in 7c8a0b8fa,
and this module is its only consumer, so it is restated here as a private helper.) -/
private lemma π_coboundary_eq_zero {A : Rep k G} {n : ℕ} (p : (Fin n → G) → A)
    (h : inhomogeneousCochains.d A (n + 1) (inhomogeneousCochains.d A n p) = 0) :
    π A (n + 1) (cocyclesMk (inhomogeneousCochains.d A n p) h) = 0 := by
  have hmono : Function.Injective (iCocycles A (n + 1)) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have key : cocyclesMk (inhomogeneousCochains.d A n p) h = toCocycles A n (n + 1) p := by
    apply hmono
    rw [iCocycles_mk]
    have := congr($((inhomogeneousCochains A).toCycles_i n (n + 1)) p)
    rw [ModuleCat.comp_apply] at this
    rw [this, inhomogeneousCochains.d_def]
  rw [key]
  exact congr($((inhomogeneousCochains A).toCycles_comp_homologyπ n (n + 1)) p)

-- `hann` is part of the `port-source` statement (the blueprint's annihilation hypothesis),
-- but the proof only needs the induced pairings `hleft`/`hright` (see the comment in the proof).
set_option linter.unusedVariables false in
open groupCohomology CFT.Foundations in
/-- **Two-sided `δ`-compatibility for an annihilating pairing** (blueprint
`cup:delta-both`). For `SA : 0 → A′ → A → A″ → 0`, `SB : 0 → B′ → B → B″ → 0` and a
pairing `φ : A ⊗ B ⟶ C` annihilating `A′ ⊗ B′` (`hann`), inducing pairings
`φ_left : A″ ⊗ B′ ⟶ C` (`hleft`) and `φ_right : A′ ⊗ B″ ⟶ C` (`hright`), one has
`(δα) ∪_{φ_right} β + (-1)ᵖ α ∪_{φ_left} (δβ) = 0` in `Hᵖ⁺ᵐ⁺¹(G, C)`. The blueprint's
`q ≥ 1`, `β ∈ Hᵍ⁻¹` is captured by taking `β ∈ Hᵐ(G, B″)` (so `q = m + 1`). Consumes
`foundations:les`. -/
-- Long proof (≈80 tactic lines), PORT_STANDARD rule 7.
-- * Is the length necessary? The core (`HEART`: the two representative cochains sum to the
--   coboundary of `φ ∘ (ya ∪ yb)`, via the Leibniz rule and the squares `hleft`/`hright`) is
--   ≈20 lines; the rest is representative bookkeeping.
-- * A general lemma to extract, or a construction to fix? Done in the port: the pointwise squares
--   are `tensorHom_comp_hom_tmul`, the `.hom` chain-map rule is `d_hom_comp_cochain`, the
--   representatives come from `exists_cocyclesMk` (≈35 lines removed; the reshaped `hright'`/
--   `hleft'` also made the proof's seam row capturable — its load-bearing set is Mathlib-only).
-- * Suboptimal or circular? No: it consumes `cupHPairing_π_π` and `exists_δ_cochain_repr`,
--   neither of which depends on this theorem.
-- blueprint.tex cup:delta-both: (δα) ∪ β + (-1)^p α ∪ (δβ) = 0
theorem cupH_delta_both
    {SA SB : ShortComplex (Rep k G)} (hSA : SA.ShortExact) (hSB : SB.ShortExact)
    (C : Rep k G)
    (φ : SA.X₂ ⊗ SB.X₂ ⟶ C)
    (φ_left : SA.X₃ ⊗ SB.X₁ ⟶ C) (φ_right : SA.X₁ ⊗ SB.X₃ ⟶ C)
    (hann : MonoidalCategory.tensorHom SA.f SB.f ≫ φ = 0)
    (hleft : MonoidalCategory.tensorHom (𝟙 SA.X₂) SB.f ≫ φ =
      MonoidalCategory.tensorHom SA.g (𝟙 SB.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom SA.f (𝟙 SB.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 SA.X₁) SB.g ≫ φ_right)
    (p m : ℕ) (α : groupCohomology SA.X₃ p) (β : groupCohomology SB.X₃ m) :
    (show (p + 1) + m = p + (m + 1) by omega) ▸
        cupHPairing SA.X₁ SB.X₃ C φ_right (p + 1) m
          ((groupCohomology.δ hSA p (p + 1) rfl).hom α) β
      + ((-1 : k) ^ p) • cupHPairing SA.X₃ SB.X₁ C φ_left p (m + 1) α
          ((groupCohomology.δ hSB m (m + 1) rfl).hom β) = 0 := by
  -- Pointwise consequences of the pairing-compatibility squares `hleft`/`hright`.
  have hright' : ∀ (u : SA.X₁) (v : SB.X₂),
      φ.hom (SA.f.hom u ⊗ₜ[k] v) = φ_right.hom (u ⊗ₜ[k] SB.g.hom v) := fun u v => by
    have h := tensorHom_comp_hom_tmul hright u v
    rwa [Rep.hom_id, Rep.hom_id, Representation.IntertwiningMap.id_apply,
      Representation.IntertwiningMap.id_apply] at h
  have hleft' : ∀ (u : SA.X₂) (v : SB.X₁),
      φ.hom (u ⊗ₜ[k] SB.f.hom v) = φ_left.hom (SA.g.hom u ⊗ₜ[k] v) := fun u v => by
    have h := tensorHom_comp_hom_tmul hleft u v
    rwa [Rep.hom_id, Rep.hom_id, Representation.IntertwiningMap.id_apply,
      Representation.IntertwiningMap.id_apply] at h
  -- Reduce to explicit cocycle representatives of `α` and `β`.
  induction α using groupCohomology_induction_on with
  | h za =>
  induction β using groupCohomology_induction_on with
  | h zb =>
  obtain ⟨a, ha, rfl⟩ := exists_cocyclesMk za
  obtain ⟨b, hb, rfl⟩ := exists_cocyclesMk zb
  -- Explicit `δ`-representatives.
  obtain ⟨ya, xa, hya, hxa, hδa⟩ := CFT.Foundations.exists_δ_cochain_repr hSA a ha
  obtain ⟨yb, xb, hyb, hxb, hδb⟩ := CFT.Foundations.exists_δ_cochain_repr hSB b hb
  -- The cochain-level differentials of the lifts, read through `f`.
  have hdya : (inhomogeneousCochains.d SA.X₂ p).hom ya = SA.f.hom ∘ xa := by
    have h := hxa; rw [inhomogeneousCochains.d_def] at h; exact h.symm
  have hdyb : (inhomogeneousCochains.d SB.X₂ m).hom yb = SB.f.hom ∘ xb := by
    have h := hxb; rw [inhomogeneousCochains.d_def] at h; exact h.symm
  -- Naturality of the cochain cup in each slot, combined with `hright`/`hleft`.
  have R : ∀ g : Fin ((p + 1) + m) → G,
      φ.hom (cupCochain SA.X₂ SB.X₂ (p + 1) m (SA.f.hom ∘ xa) yb g)
        = φ_right.hom (cupCochain SA.X₁ SB.X₃ (p + 1) m xa b g) := by
    intro g
    simp only [cupCochain_apply, Function.comp_apply]
    rw [hright', Rep.hom_comm_apply, ← hyb]
    simp only [Function.comp_apply]
  have Lft : ∀ g : Fin (p + (m + 1)) → G,
      φ.hom (cupCochain SA.X₂ SB.X₂ p (m + 1) ya (SB.f.hom ∘ xb) g)
        = φ_left.hom (cupCochain SA.X₃ SB.X₁ p (m + 1) a xb g) := by
    intro g
    simp only [cupCochain_apply, Function.comp_apply]
    rw [← Rep.hom_comm_apply, hleft', ← hya]
    simp only [Function.comp_apply]
  -- Degree-equality used both in the statement `▸` and in the Leibniz reindex.
  have e : (p + 1) + m = p + (m + 1) := by omega
  -- The heart of the argument: the sum of the two representative cochains is the
  -- coboundary of `φ ∘ (ya ∪ yb)` (Leibniz + `hright`/`hleft`; `hann` unneeded).
  have HEART :
      (e ▸ (φ_right.hom ∘ cupCochain SA.X₁ SB.X₃ (p + 1) m xa b))
        + ((-1 : k) ^ p) • (φ_left.hom ∘ cupCochain SA.X₃ SB.X₁ p (m + 1) a xb)
      = (inhomogeneousCochains.d C (p + m)).hom
          (φ.hom ∘ cupCochain SA.X₂ SB.X₂ p m ya yb) := by
    rw [d_hom_comp_cochain, cupCochain_leibniz, hdya, hdyb]
    funext g'
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, map_add, map_smul]
    rw [eqRec_cochain]
    simp only [Function.comp_apply]
    congr 1
    · rw [R]
    · congr 1
      exact (Lft g').symm
  -- Compute both cohomology terms on representatives.
  have hδa' : (groupCohomology.δ hSA p (p + 1) rfl).hom
        (π SA.X₃ p (cocyclesMk a ha))
      = groupCohomology.δ hSA p (p + 1) rfl (π SA.X₃ p (cocyclesMk a ha)) := rfl
  have hδb' : (groupCohomology.δ hSB m (m + 1) rfl).hom
        (π SB.X₃ m (cocyclesMk b hb))
      = groupCohomology.δ hSB m (m + 1) rfl (π SB.X₃ m (cocyclesMk b hb)) := rfl
  rw [hδa', hδb', hδa, hδb, cupHPairing_π_π, cupHPairing_π_π, pi_eqRec_transport]
  -- Combine into a single class and recognise it as a coboundary.
  have hdd : inhomogeneousCochains.d C (p + m + 1)
      ((inhomogeneousCochains.d C (p + m)).hom
        (φ.hom ∘ cupCochain SA.X₂ SB.X₂ p m ya yb)) = 0 := by
    have hz : inhomogeneousCochains.d C (p + m) ≫ inhomogeneousCochains.d C (p + m + 1) = 0 :=
      inhomogeneousCochains.d_comp_d _ _
    rw [← ModuleCat.comp_apply, hz]
    rfl
  rw [← map_smul, ← map_add]
  refine Eq.trans (congrArg (groupCohomology.π C (p + (m + 1))) ?_)
    (π_coboundary_eq_zero (φ.hom ∘ cupCochain SA.X₂ SB.X₂ p m ya yb) hdd)
  apply (ModuleCat.mono_iff_injective (iCocycles C (p + (m + 1)))).1 inferInstance
  rw [map_add, map_smul, iCocycles_mk, iCocycles_mk, iCocycles_mk]
  exact HEART

/-- **Evaluation pairing `Hom(A, C) × A → C`** (blueprint `cup:hom-pairing`). The
evaluation pairing `evalPairing SA.X₃ C` etc. induces the cup product via
`cupHPairing`; for a short exact sequence `SA : 0 → A′ → A → A″ → 0` whose
contravariant dual `dualSC SA C : 0 → Hom(A″,C) → Hom(A,C) → Hom(A′,C) → 0` is
assumed exact (`hSD`, carried as the blueprint's hypothesis), one has
`(δαhat) ∪ α + (-1)ᵖ αhat ∪ (δα) = 0` in `Hᵖ⁺ᵐ⁺¹(G, C)`. This is the specialization of
`cup:delta-both` to the evaluation pairing (blueprint's `q ≥ 1`, `α ∈ Hᵍ⁻¹`
captured by `α ∈ Hᵐ(G, A″)`, `m = q - 1`). -/
-- blueprint.tex cup:hom-pairing (Cor.): evaluation pairing Hom(A,C) × A → C
theorem cupH_hom_pairing
    (SA : ShortComplex (Rep k G)) (C : Rep k G) (hSA : SA.ShortExact)
    (hSD : (dualSC SA C).ShortExact)
    (p m : ℕ)
    (αhat : groupCohomology (dualSC SA C).X₃ p) (α : groupCohomology SA.X₃ m) :
    (show (p + 1) + m = p + (m + 1) by omega) ▸
        cupHPairing (dualSC SA C).X₁ SA.X₃ C (evalPairing SA.X₃ C) (p + 1) m
          ((groupCohomology.δ hSD p (p + 1) rfl).hom αhat) α
      + ((-1 : k) ^ p) •
          cupHPairing (dualSC SA C).X₃ SA.X₁ C (evalPairing SA.X₁ C) p (m + 1) αhat
            ((groupCohomology.δ hSA m (m + 1) rfl).hom α) = 0 := by
  -- Specialization of `cup:delta-both` (`cupH_delta_both`) to `SA := dualSC SA C`,
  -- `SB := SA`, the constant target sequence `C`, and the evaluation pairing.
  -- The three commuting-square hypotheses are the naturality of `evalPairing`
  -- along `MonoidalClosed.pre` (`evalPairing_pre`) and the complex identity of
  -- the dual short complex (`(dualSC SA C).zero`); no hypotheses are added.
  refine cupH_delta_both (SA := dualSC SA C) (SB := SA) hSD hSA C
    (evalPairing SA.X₂ C) (evalPairing SA.X₁ C) (evalPairing SA.X₃ C)
    ?_ ?_ ?_ p m αhat α
  · -- hann: `((pre SA.g).app C ⊗ SA.f) ≫ evalPairing SA.X₂ C = 0`, from the
    -- complex identity of the dual short complex.
    have hz : (MonoidalClosed.pre SA.g).app C ≫ (MonoidalClosed.pre SA.f).app C = 0 :=
      (dualSC SA C).zero
    calc MonoidalCategory.tensorHom (dualSC SA C).f SA.f ≫ evalPairing SA.X₂ C
        = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C) (𝟙 SA.X₁)
            ≫ (MonoidalCategory.tensorHom (𝟙 ((ihom SA.X₂).obj C)) SA.f
              ≫ evalPairing SA.X₂ C) := by
          rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]; simp [dualSC]
      _ = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C) (𝟙 SA.X₁)
            ≫ (MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.f).app C) (𝟙 SA.X₁)
              ≫ evalPairing SA.X₁ C) := by rw [evalPairing_pre]
      _ = MonoidalCategory.tensorHom ((MonoidalClosed.pre SA.g).app C
              ≫ (MonoidalClosed.pre SA.f).app C) (𝟙 SA.X₁) ≫ evalPairing SA.X₁ C := by
          rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
      _ = 0 := by rw [hz]; simp
  · -- hleft
    exact evalPairing_pre C SA.f
  · -- hright
    exact (evalPairing_pre C SA.g).symm

/-- Degree-transport commutes with the cocycle-representative description of a
cohomology class: for `h : a = b`, transporting `π M a [z]` along `h` gives the
class of the `Fin.cast`-reindexed cochain in degree `b`. Both sides collapse to
`rfl` after `subst h`. -/
theorem eqRec_π (M : Rep k G) {a b : ℕ} (h : a = b) (z : (Fin a → G) → M)
    (hz : (inhomogeneousCochains.d M a).hom z = 0) :
    (h ▸ groupCohomology.π M a (cocyclesMk z hz) : groupCohomology M b)
      = groupCohomology.π M b (cocyclesMk (h ▸ z) (by subst h; exact hz)) := by
  subst h; rfl

open TensorProduct in
/-- **Cochain-level associativity of the cup product** (blueprint `cup:assoc-comm`).
Associativity holds *strictly* at the cochain level: applying the associator
`(α_ A B D).hom` pointwise to the doubly-nested cup
`cupCochain (A⊗B) D (p+q) r (cupCochain A B p q a b) c`, precomposed with the
`Fin.cast` reindexing of `(p+q)+r = p+(q+r)`, yields exactly
`cupCochain A (B⊗D) p (q+r) a (cupCochain B D q r b c)`. The `a`-block matches by a
value-preserving reindexing, the `b`-twist `cupPrefix` agrees termwise, and the
`D`-twist splits as `cupPrefix (p+q) r = cupPrefix p (q+r) · cupPrefix q r`, absorbed
by `ρ`-multiplicativity of `D.ρ`. -/
theorem cupCochain_assoc_apply (A B D : Rep k G) (p q r : ℕ)
    (a : (Fin p → G) → A) (b : (Fin q → G) → B) (c : (Fin r → G) → D)
    (h : (p + q) + r = p + (q + r)) (g : Fin (p + (q + r)) → G) :
    (α_ A B D).hom.hom
        (cupCochain (A ⊗ B) D (p + q) r (cupCochain A B p q a b) c
          (fun i => g (Fin.cast h i)))
      = cupCochain A (B ⊗ D) p (q + r) a (cupCochain B D q r b c) g := by
  -- Value-preserving reindexing: `g̃ X = g Y` whenever `X` and `Y` have equal value.
  have hgc : ∀ (X : Fin ((p + q) + r)) (Y : Fin (p + (q + r))), (X : ℕ) = (Y : ℕ) →
      g (Fin.cast h X) = g Y := by
    intro X Y hXY; congr 1; apply Fin.ext; rw [Fin.val_cast]; exact hXY
  -- The associator on an elementary tensor (strictly `rfl`).
  have assoc_tmul : ∀ (x : A) (y : B) (z : D),
      (α_ A B D).hom.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = x ⊗ₜ[k] (y ⊗ₜ[k] z) := fun _ _ _ => rfl
  -- The `b`-twisting prefactor agrees (ordered product; `G` need not be commutative).
  have hpb : cupPrefix p q (fun i => g (Fin.cast h (Fin.castAdd r i)))
      = cupPrefix p (q + r) g := by
    have hf : (fun i : Fin p => g (Fin.cast h (Fin.castAdd r (Fin.castAdd q i))))
        = (fun i : Fin p => g (Fin.castAdd (q + r) i)) := by
      funext i; apply hgc; simp
    simp only [cupPrefix, hf]
  -- Splitting of the `D`-twisting prefactor into the first `p` and next `q` factors.
  have hL : (fun i : Fin (p + q) => g (Fin.cast h (Fin.castAdd r i)))
      = Fin.append (fun i : Fin p => g (Fin.castAdd (q + r) i))
          (fun j : Fin q => g (Fin.natAdd p (Fin.castAdd r j))) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; apply hgc; simp
    · rw [Fin.append_right]; apply hgc; simp
  have hpd : cupPrefix (p + q) r (fun t => g (Fin.cast h t))
      = cupPrefix p (q + r) g * cupPrefix q r (fun j => g (Fin.natAdd p j)) := by
    simp only [cupPrefix]
    rw [hL, List.ofFn_fin_append, List.prod_append]
  -- Argument reindexings for the three tensor blocks.
  have argA : (fun i : Fin p => g (Fin.cast h (Fin.castAdd r (Fin.castAdd q i))))
      = fun i : Fin p => g (Fin.castAdd (q + r) i) := by funext i; apply hgc; simp
  have argB : (fun j : Fin q => g (Fin.cast h (Fin.castAdd r (Fin.natAdd p j))))
      = fun j : Fin q => g (Fin.natAdd p (Fin.castAdd r j)) := by funext j; apply hgc; simp
  have argC : (fun kk : Fin r => g (Fin.cast h (Fin.natAdd (p + q) kk)))
      = fun kk : Fin r => g (Fin.natAdd p (Fin.natAdd q kk)) := by
    funext kk; apply hgc; simp; omega
  simp only [cupCochain_apply]
  rw [assoc_tmul, hpb, hpd, map_mul, Module.End.mul_apply, argA, argB, argC]
  rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul]

/-- **Associativity of the cup product** (blueprint `cup:assoc-comm`). For
`α ∈ Hᵖ(G,A)`, `β ∈ Hᵍ(G,B)`, `γ ∈ Hʳ(G,D)`, `(α ∪ β) ∪ γ = α ∪ (β ∪ γ)` under the
monoidal associator identification `(A ⊗ B) ⊗ D = A ⊗ (B ⊗ D)`; the associator
`α_ A B D` in `Rep k G` is transported to cohomology by `groupCohomology.map`, and the
degree reassociation `(p + q) + r = p + (q + r)` by the transport `▸`. -/
-- blueprint.tex cup:assoc-comm: (α ∪ β) ∪ γ = α ∪ (β ∪ γ)
theorem cupH_assoc (A B D : Rep k G) (p q r : ℕ)
    (α : groupCohomology A p) (β : groupCohomology B q) (γ : groupCohomology D r) :
    (show (p + q) + r = p + (q + r) by omega) ▸
        (groupCohomology.map (MonoidHom.id G) (α_ A B D).hom ((p + q) + r)).hom
          (cupH (A ⊗ B) D (p + q) r (cupH A B p q α β) γ)
      = cupH A (B ⊗ D) p (q + r) α (cupH B D q r β γ) := by
  set h : (p + q) + r = p + (q + r) := by omega with hh
  -- Present each class by a cocycle representative.
  induction α using groupCohomology_induction_on with
  | h za =>
  induction β using groupCohomology_induction_on with
  | h zb =>
  induction γ using groupCohomology_induction_on with
  | h zc =>
    obtain ⟨a, ha, rfl⟩ := exists_cocyclesMk za
    obtain ⟨b, hb, rfl⟩ := exists_cocyclesMk zb
    obtain ⟨c, hc, rfl⟩ := exists_cocyclesMk zc
    -- Compute both cup products on the explicit representatives, and the functorial
    -- image of the associator, as a concrete equation (avoids matching under `▸`).
    have hcup_zero : (inhomogeneousCochains.d ((A ⊗ B) ⊗ D) ((p + q) + r)).hom
        (cupCochain (A ⊗ B) D (p + q) r (cupCochain A B p q a b) c) = 0 :=
      cupCochain_cocycle (A ⊗ B) D (p + q) r _ c
        (cupCochain_cocycle A B p q a b ha hb) hc
    have Hmap : (groupCohomology.map (MonoidHom.id G) (α_ A B D).hom (p + q + r)).hom
          (cupH (A ⊗ B) D (p + q) r
            (cupH A B p q (groupCohomology.π A p (cocyclesMk a ha))
              (groupCohomology.π B q (cocyclesMk b hb)))
            (groupCohomology.π D r (cocyclesMk c hc)))
        = groupCohomology.π (A ⊗ (B ⊗ D)) (p + q + r)
            (cocyclesMk ((α_ A B D).hom.hom ∘
                cupCochain (A ⊗ B) D (p + q) r (cupCochain A B p q a b) c)
              (d_cochain_comp_eq_zero (α_ A B D).hom _ hcup_zero)) := by
      rw [cupH_π_π, cupH_π_π]
      exact map_id_π_cocyclesMk (α_ A B D).hom _ _
    rw [Hmap, cupH_π_π, cupH_π_π, eqRec_π]
    -- Reduce to equality of the underlying cochains.
    apply congrArg (groupCohomology.π (A ⊗ (B ⊗ D)) (p + (q + r)))
    apply (ModuleCat.mono_iff_injective
      (groupCohomology.iCocycles (A ⊗ (B ⊗ D)) (p + (q + r)))).1 inferInstance
    rw [iCocycles_mk, iCocycles_mk, eqRec_cochain]
    funext g
    exact cupCochain_assoc_apply A B D p q r a b c h g

/-- **Graded-commutativity, degree-`(0,0)` base case** (blueprint `cup:assoc-comm`,
"For `p=q=0` it is the obvious symmetry `a ⊗ b = b ⊗ a` on `(A⊗B)ᴳ`"). The sign is
`(-1)^{0·0} = 1` and the degree transport `0+0 = 0+0` is the identity; the content is
that the braiding `β_ B A` on `Rep k G` sends `b ⊗ₜ a ↦ a ⊗ₜ b` on invariants, i.e.
`cup00 A B a b = (β_ B A).hom (cup00 B A b a)`. -/
-- blueprint.tex cup:assoc-comm (p = q = 0): a ⊗ b = b ⊗ a on invariants
theorem cupH_graded_comm_zero_zero (A B : Rep k G) (α : groupCohomology A 0)
    (β : groupCohomology B 0) :
    cupH A B 0 0 α β
      = ((-1 : k) ^ (0 * 0)) • (show 0 + 0 = 0 + 0 by omega) ▸
          (groupCohomology.map (MonoidHom.id G) (β_ B A).hom (0 + 0)).hom
            (cupH B A 0 0 β α) := by
  -- Trivial sign `(-1)^0 = 1` and identity degree transport `0+0 = 0+0`.
  have hcast : ((show (0 : ℕ) + 0 = 0 + 0 by omega) ▸
      (groupCohomology.map (MonoidHom.id G) (β_ B A).hom (0 + 0)).hom
        (cupH B A 0 0 β α))
      = (groupCohomology.map (MonoidHom.id G) (β_ B A).hom (0 + 0)).hom
          (cupH B A 0 0 β α) := rfl
  rw [Nat.mul_zero, pow_zero, one_smul, hcast]
  -- Write `α`, `β` as `H0Iso.inv` of invariants `a`, `b`.
  obtain ⟨a, rfl⟩ : ∃ a, (groupCohomology.H0Iso A).inv.hom a = α :=
    ⟨(groupCohomology.H0Iso A).hom.hom α, by
      rw [← ModuleCat.comp_apply, Iso.hom_inv_id]; rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, (groupCohomology.H0Iso B).inv.hom b = β :=
    ⟨(groupCohomology.H0Iso B).hom.hom β, by
      rw [← ModuleCat.comp_apply, Iso.hom_inv_id]; rfl⟩
  rw [cupH_zero_zero, cupH_zero_zero,
    H0Iso_inv_eq_π (A ⊗ B) (cup00 A B a b),
    H0Iso_inv_eq_π (B ⊗ A) (cup00 B A b a)]
  simp only [Nat.add_zero]
  rw [show (groupCohomology.map (MonoidHom.id G) (β_ B A).hom 0).hom
        (groupCohomology.π (B ⊗ A) 0
          (cocyclesMk ((cochainsIso₀ (B ⊗ A)).inv.hom (cup00 B A b a))
            (d_cochainsIso₀_inv_invariant (B ⊗ A) (cup00 B A b a))))
      = groupCohomology.π (A ⊗ B) 0
          (cocyclesMk ((β_ B A).hom.hom ∘
              (cochainsIso₀ (B ⊗ A)).inv.hom (cup00 B A b a))
            (d_cochain_comp_eq_zero (β_ B A).hom _
              (d_cochainsIso₀_inv_invariant (B ⊗ A) (cup00 B A b a))))
      from map_id_π_cocyclesMk (β_ B A).hom _ _]
  -- Reduce to equality of the underlying constant `0`-cochains.
  apply congrArg (groupCohomology.π (A ⊗ B) 0)
  apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles (A ⊗ B) 0)).1 inferInstance
  rw [iCocycles_mk, iCocycles_mk]
  funext g
  -- Both cochains are constant; on invariants the braiding sends `b ⊗ₜ a ↦ a ⊗ₜ b`.
  rw [Function.comp_apply, cup00_apply_coe, cup00_apply_coe]
  simp only [cochainsIso₀,
    LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom,
    Rep.hom_braiding, Representation.TensorProduct.comm]
  simp [TensorProduct.comm_tmul]

-- **Graded-commutativity of the cup product** (blueprint `cup:assoc-comm`): the
-- terminal statement `cupH_graded_comm` is proved in `CFT/Cup/GradedCommShift.lean`
-- by dimension-shift descent.  Its proof needs the tensor-exactness / descent
-- machinery of that module, and `GradedCommShift` imports this file, so the
-- theorem cannot be placed here without an import cycle.  The `(0,0)` base case
-- `cupH_graded_comm_zero_zero` lives above; the descent steps and the final
-- assembly live in `GradedCommShift`.

end CupCohomologyProps

end CFT.Cup
