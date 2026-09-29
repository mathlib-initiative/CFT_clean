/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# Contravariant internal-hom `Hom(-, V)` of a short complex (`triviality:p-elementary`)

For `V : Rep k G` fixed, the internal hom `M ↦ (Rep.ihom M).obj V` is **contravariant**
in `M`: precomposition `f ↦ f ∘ₗ i` turns a morphism `i : N ⟶ M` into a morphism
`(Rep.ihom M).obj V ⟶ (Rep.ihom N).obj V`. This is exactly `MonoidalClosed.pre`.

Applying this to a short complex `X : X₁ →f X₂ →g X₃` in `Rep k G` produces the
**reversed** short complex
`ihom(X₃,V) → ihom(X₂,V) → ihom(X₁,V)` (`ihomShortComplex`).

`Hom_k(-, V)` is always left exact; the reversed complex is again `ShortExact`
precisely when the original SES is `k`-linearly split (splits as a sequence of the
underlying `k`-modules). We carry the split hypothesis explicitly as a `k`-linear
retraction of `X.f`. This is the infrastructure needed by the triviality lift
(`triviality:p-elementary`, Step 2), where `k = ℤ` and `p • X.X₂ = 0` makes
`0 → A^G → A → A/A^G → 0` `ℤ`-linearly split.

## Main declarations

* `CFT.Foundations.ihomPrecomp` — contravariant precomposition morphism
  `(Rep.ihom M).obj V ⟶ (Rep.ihom N).obj V` for `i : N ⟶ M`, i.e.
  `(MonoidalClosed.pre i).app V`.
* `CFT.Foundations.ihomShortComplex` — the reversed complex.
* `CFT.Foundations.ihomShortComplex_shortExact` — the reversed complex is short
  exact when the original is short exact and `k`-linearly split.

blueprint.tex triviality:p-elementary (Step 2, Hom(-,V) of the ambient SES)
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed

namespace CFT.Foundations

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- **Contravariant internal-hom precomposition morphism.** Given `i : N ⟶ M` in
`Rep k G`, this is the morphism `(Rep.ihom M).obj V ⟶ (Rep.ihom N).obj V` induced on
internal homs by precomposition `f ↦ f ∘ₗ i` (with `G`-equivariance handled by the
Mathlib construction `MonoidalClosed.pre`). We reuse `MonoidalClosed.pre` rather than
building a stand-in; `(Rep.ihom M).obj V = (ihom M).obj V` definitionally. -/
-- blueprint.tex triviality:p-elementary (Step 2, Hom(-,V) of the ambient SES)
noncomputable def ihomPrecomp {N M : Rep k G} (i : N ⟶ M) (V : Rep k G) :
    (Rep.ihom M).obj V ⟶ (Rep.ihom N).obj V :=
  (MonoidalClosed.pre i).app V

lemma ihomPrecomp_id (M V : Rep k G) :
    ihomPrecomp (𝟙 M) V = 𝟙 ((Rep.ihom M).obj V) := by
  rw [ihomPrecomp, MonoidalClosed.pre_id]; rfl

lemma ihomPrecomp_hom {N M : Rep k G} (i : N ⟶ M) (V : Rep k G) (φ : M.V →ₗ[k] V.V) :
    (ihomPrecomp i V).hom.toLinearMap φ = φ ∘ₗ i.hom.toLinearMap := by
  apply LinearMap.ext
  intro n
  have h := MonoidalClosed.uncurry_pre (C := Rep k G) i V
  rw [MonoidalClosed.uncurry_eq] at h
  have h2 : (MonoidalCategory.whiskerLeft N ((MonoidalClosed.pre i).app V)
        ≫ (ihom.ev N).app V).hom.toLinearMap (n ⊗ₜ[k] φ)
      = (i ▷ (ihom M).obj V ≫ (ihom.ev M).app V).hom.toLinearMap (n ⊗ₜ[k] φ) := by
    rw [h]
  simp only [Rep.hom_comp_toLinearMap, Rep.hom_whiskerLeft, Rep.hom_whiskerRight,
    Representation.IntertwiningMap.toLinearMap_lTensor,
    Representation.IntertwiningMap.toLinearMap_rTensor,
    LinearMap.coe_comp, Function.comp_apply] at h2
  -- `lTensor_tmul`/`rTensor_tmul` are `rfl`; `exact` absorbs them definitionally.
  simp only [ihomPrecomp]
  exact h2

set_option backward.isDefEq.respectTransparency false in
/-- **Contravariance / functoriality on composition.** Precomposition reverses
composition: for `i : N ⟶ M` and `j : P ⟶ N`, `ihomPrecomp i V ≫ ihomPrecomp j V
= ihomPrecomp (j ≫ i) V`. Proved by carrier extensionality using `ihomPrecomp_hom`. -/
lemma ihomPrecomp_comp {N M P : Rep k G} (i : N ⟶ M) (j : P ⟶ N) (V : Rep k G) :
    ihomPrecomp i V ≫ ihomPrecomp j V = ihomPrecomp (j ≫ i) V := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun φ => ?_))
  rw [Rep.hom_comp_toLinearMap, LinearMap.comp_apply, ihomPrecomp_hom, ihomPrecomp_hom,
    ihomPrecomp_hom, Rep.hom_comp_toLinearMap, ← LinearMap.comp_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- **Additivity: zero.** `ihomPrecomp` sends the zero morphism to the zero morphism. -/
lemma ihomPrecomp_zero (N M V : Rep k G) :
    ihomPrecomp (0 : N ⟶ M) V = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun φ => ?_))
  rw [ihomPrecomp_hom, Rep.zero_hom, Representation.IntertwiningMap.zero_toLinearMap,
    LinearMap.comp_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Additivity: sum of two morphisms.** `ihomPrecomp` is additive in its morphism
argument. -/
lemma ihomPrecomp_add {N M : Rep k G} (i i' : N ⟶ M) (V : Rep k G) :
    ihomPrecomp (i + i') V = ihomPrecomp i V + ihomPrecomp i' V := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun φ => ?_))
  rw [ihomPrecomp_hom, Rep.add_hom, Representation.IntertwiningMap.add_toLinearMap,
    LinearMap.comp_add, Rep.add_hom, Representation.IntertwiningMap.add_toLinearMap,
    LinearMap.add_apply, ihomPrecomp_hom, ihomPrecomp_hom]

/-- **Additivity: finite sum of morphisms.** `ihomPrecomp` commutes with finite
sums in its morphism argument. -/
lemma ihomPrecomp_sum {J : Type*} {N M : Rep k G} (s : Finset J) (m : J → (N ⟶ M))
    (V : Rep k G) :
    ihomPrecomp (∑ j ∈ s, m j) V = ∑ j ∈ s, ihomPrecomp (m j) V := by
  classical
  induction s using Finset.induction with
  | empty => simp [ihomPrecomp_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ihomPrecomp_add, ih]

/-! ## `ℤ`-additivity of `MonoidalClosed.pre` as a natural transformation

Whereas `ihomPrecomp` records additivity of `MonoidalClosed.pre` *evaluated* at a
fixed `V`, we also need the additivity of the whole natural transformation
`MonoidalClosed.pre f : ihom M ⟶ ihom N` (for `f : N ⟶ M`).  Mathlib supplies its
functoriality (`pre_id`, `pre_map`) but not its additivity in the morphism
argument.  These lemmas package `pre` as additive (`pre_add`, `pre_zero`,
`preHom`), register the internal-hom bifunctor `Cᵒᵖ ⥤ C ⥤ C` as `Additive`, and
deduce `pre (m • f) = m • pre f` for `m : ℤ` (`pre_zsmul`).

This is the single-source-of-truth home for `pre` additivity on `Rep k G`.  The
cohomology–homology duality dualisation
(`profinite-cohom:homology-duality`, `CFT/ProfiniteCohomology/HomologyDuality.lean`)
consumes it. -/

/-- **`MonoidalClosed.pre` sends the zero morphism to the zero natural
transformation.** -/
theorem pre_zero (M N : Rep k G) : MonoidalClosed.pre (0 : N ⟶ M) = 0 := by
  refine NatTrans.ext (funext fun C => MonoidalClosed.uncurry_injective ?_)
  rw [MonoidalClosed.uncurry_pre, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
    NatTrans.app_zero, MonoidalClosed.uncurry_eq, MonoidalPreadditive.whiskerLeft_zero,
    Limits.zero_comp]

/-- **`MonoidalClosed.pre` is additive in the morphism argument** (as a natural
transformation).  Proved by adjoint transpose (`uncurry_injective`) together with
bilinearity of the monoidal whiskerings (`MonoidalPreadditive`). -/
theorem pre_add {M N : Rep k G} (u v : N ⟶ M) :
    MonoidalClosed.pre (u + v) = MonoidalClosed.pre u + MonoidalClosed.pre v := by
  ext X : 2
  rw [NatTrans.app_add]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq,
    MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.add_comp, Preadditive.add_comp]
  congr 1 <;> rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]

/-- **`MonoidalClosed.pre` packaged as an additive group homomorphism**
`(N ⟶ M) →+ (ihom M ⟶ ihom N)`. -/
noncomputable def preHom (M N : Rep k G) : (N ⟶ M) →+ ((ihom M) ⟶ (ihom N)) where
  toFun := MonoidalClosed.pre
  map_zero' := pre_zero M N
  map_add' := pre_add

/-- The contravariant internal-hom bifunctor `Cᵒᵖ ⥤ C ⥤ C` on `Rep k G` is
additive. -/
instance : (MonoidalClosed.internalHom (C := Rep k G)).Additive where
  map_add := fun {_ _} f g => pre_add f.unop g.unop

/-- **`MonoidalClosed.pre` commutes with `ℤ`-scalar multiplication of morphisms.** -/
theorem pre_zsmul {M N : Rep k G} (m : ℤ) (u : N ⟶ M) :
    MonoidalClosed.pre (m • u) = m • MonoidalClosed.pre u :=
  map_zsmul (preHom M N) m u

/-- **Contravariant internal-hom dual of a short complex.** Applying `Hom(-, V)` to
`X : X₁ →f X₂ →g X₃` yields the reversed short complex
`ihom(X₃,V) → ihom(X₂,V) → ihom(X₁,V)`, with maps `ihomPrecomp X.g` and
`ihomPrecomp X.f`. The complex identity `f ≫ g = 0` follows from `pre` reversing
composition (`MonoidalClosed.pre_map`) and `X.zero`. -/
-- blueprint.tex triviality:p-elementary (Step 2, Hom(-,V) of the ambient SES)
noncomputable def ihomShortComplex (X : ShortComplex (Rep k G)) (V : Rep k G) :
    ShortComplex (Rep k G) where
  X₁ := (Rep.ihom X.X₃).obj V
  X₂ := (Rep.ihom X.X₂).obj V
  X₃ := (Rep.ihom X.X₁).obj V
  f := ihomPrecomp X.g V
  g := ihomPrecomp X.f V
  zero := by
    change (MonoidalClosed.pre X.g).app V ≫ (MonoidalClosed.pre X.f).app V = 0
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, X.zero]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq]
    simp

@[simp] lemma ihomShortComplex_X₁ (X : ShortComplex (Rep k G)) (V : Rep k G) :
    (ihomShortComplex X V).X₁ = (Rep.ihom X.X₃).obj V := rfl

@[simp] lemma ihomShortComplex_X₂ (X : ShortComplex (Rep k G)) (V : Rep k G) :
    (ihomShortComplex X V).X₂ = (Rep.ihom X.X₂).obj V := rfl

@[simp] lemma ihomShortComplex_X₃ (X : ShortComplex (Rep k G)) (V : Rep k G) :
    (ihomShortComplex X V).X₃ = (Rep.ihom X.X₁).obj V := rfl

/-- **Right-exactness of `Hom(-, V)` on a `k`-linearly split SES.** If `X` is short
exact and the underlying `k`-module SES splits — carried as a `k`-linear retraction
`r` of the underlying map of `X.f`, `X.f.hom ≫ r = 𝟙` — then the reversed short
complex `ihomShortComplex X V` is again short exact.

The `k`-linear splitting is exactly what makes the always-left-exact functor
`Hom_k(-, V)` also right exact, so the reversed complex is short exact. In the
triviality application (`k = ℤ`, `p • X.X₂ = 0`) the ambient SES `0 → A^G → A →
A/A^G → 0` is `ℤ`-linearly split (`A` is an `𝔽_p`-vector space), meeting this
hypothesis. -/
-- blueprint.tex triviality:p-elementary (Step 2, Hom(-,V) of the ambient SES)
theorem ihomShortComplex_shortExact {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    (V : Rep k G) (r : X.X₂ →ₗ[k] X.X₁)
    (hr : r ∘ₗ X.f.hom.toLinearMap = LinearMap.id) :
    (ihomShortComplex X V).ShortExact := by
  have hXm := (hX.map_of_exact (forget₂ (Rep k G) (ModuleCat k)))
  let sM : (X.map (forget₂ (Rep k G) (ModuleCat k))).Splitting :=
    ShortComplex.Splitting.ofExactOfRetraction _ hXm.exact
      (ModuleCat.ofHom r) (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact LinearMap.congr_fun hr x)
      hXm.epi_g
  let s0 : X.X₃.V →ₗ[k] X.X₂.V := sM.s.hom
  have hs : X.g.hom.toLinearMap ∘ₗ s0 = LinearMap.id := by
    have h := congrArg ModuleCat.Hom.hom sM.s_g
    rw [ModuleCat.hom_comp, ModuleCat.hom_id] at h; exact h
  have hsz : ∀ z, X.g.hom.toLinearMap (s0 z) = z := fun z => by
    have h := LinearMap.congr_fun hs z; rw [LinearMap.comp_apply] at h; exact h
  have hrz : ∀ x, r (X.f.hom.toLinearMap x) = x := fun x => by
    have h := LinearMap.congr_fun hr x; rw [LinearMap.comp_apply] at h; exact h
  have hidz : ∀ w : X.X₂.V,
      (show X.X₂.V from s0 (X.g.hom.toLinearMap w)) + X.f.hom.toLinearMap (r w) = w := by
    intro w
    have h := congrArg (fun t => t.hom w) sM.id
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, 
      ] at h
    rw [add_comm]; exact h
  have hzero : X.g.hom.toLinearMap ∘ₗ X.f.hom.toLinearMap = 0 := by
    rw [← Rep.hom_comp_toLinearMap, X.zero]; rfl
  have hzeroz : ∀ w, X.g.hom.toLinearMap (X.f.hom.toLinearMap w) = 0 := fun w => by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun hzero w
  -- the clean underlying reversed complex, with honest function-space objects
  let C : ShortComplex (ModuleCat k) :=
    ShortComplex.mk (ModuleCat.ofHom (LinearMap.lcomp k V.V X.g.hom.toLinearMap))
      (ModuleCat.ofHom (LinearMap.lcomp k V.V X.f.hom.toLinearMap)) (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply LinearMap.ext; intro w
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
          LinearMap.comp_apply, LinearMap.lcomp_apply, LinearMap.zero_apply, hzeroz, map_zero])
  let e : (ihomShortComplex X V).map (forget₂ (Rep k G) (ModuleCat k)) ≅ C :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.refl_hom]
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
          exact (ihomPrecomp_hom X.g V φ).symm)
      (by simp only [Iso.refl_hom]
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
          exact (ihomPrecomp_hom X.f V φ).symm)
  let sC : C.Splitting :=
    { r := ModuleCat.ofHom (LinearMap.lcomp k V.V s0)
      s := ModuleCat.ofHom (LinearMap.lcomp k V.V r)
      f_r := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply LinearMap.ext; intro z
        change LinearMap.lcomp k V.V s0
            (LinearMap.lcomp k V.V X.g.hom.toLinearMap φ) z = φ z
        rw [LinearMap.lcomp_apply, LinearMap.lcomp_apply, hsz]
      s_g := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro ψ; apply LinearMap.ext; intro x
        change LinearMap.lcomp k V.V X.f.hom.toLinearMap
            (LinearMap.lcomp k V.V r ψ) x = ψ x
        rw [LinearMap.lcomp_apply, LinearMap.lcomp_apply, hrz]
      id := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro χ; apply LinearMap.ext; intro w
        change LinearMap.lcomp k V.V X.g.hom.toLinearMap
              (LinearMap.lcomp k V.V s0 χ) w
            + LinearMap.lcomp k V.V r (LinearMap.lcomp k V.V X.f.hom.toLinearMap χ) w = χ w
        rw [LinearMap.lcomp_apply, LinearMap.lcomp_apply, LinearMap.lcomp_apply,
          LinearMap.lcomp_apply, ← map_add, hidz] }
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep k G) (ModuleCat k))
  exact (sC.ofIso e.symm).shortExact

/-- **Exactness of `Hom(-, V)` on a SES with `V` an injective `k`-module.** If `X`
is short exact and the target `V` has an injective underlying `k`-module
(`hV : Module.Injective k V.V`), then the reversed short complex
`ihomShortComplex X V` — the contravariant internal-Hom dual
`0 → Hom(X₃,V) → Hom(X₂,V) → Hom(X₁,V) → 0` — is again short exact.

This is the injective-target analogue of `ihomShortComplex_shortExact` (which
assumes a `k`-linear splitting of `X`). Left-exactness of `Hom_k(-, V)` is
automatic (mono at `Hom(X₃,V)` from `X.g` epi, exactness at `Hom(X₂,V)` from the
original exactness); injectivity of `V` supplies the missing right-exactness,
i.e. surjectivity of precomposition `Hom(X₂,V) → Hom(X₁,V)` along the mono `X.f`
(the extension property `Module.Injective.out`).

This is the `N_U C` divisible ⟹ `ℤ`-injective ⟹ dual columns short-exact input of
the layer / universal-norm-column route (`k = ℤ`, `V = layerUniversalNormsRep C U`). -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg
-- (N_U C divisible ⇒ k-injective ⇒ Hom(-,N_U C) dual columns are short exact)
theorem ihomShortComplex_shortExact_of_injective {X : ShortComplex (Rep k G)}
    (hX : X.ShortExact) (V : Rep k G) (hV : Module.Injective k V.V) :
    (ihomShortComplex X V).ShortExact := by
  have hXm := (hX.map_of_exact (forget₂ (Rep k G) (ModuleCat k)))
  -- underlying-module data of the original SES
  have hf : Function.Injective X.f.hom.toLinearMap :=
    (Rep.mono_iff_injective X.f).1 hX.mono_f
  have hg : Function.Surjective X.g.hom.toLinearMap :=
    (Rep.epi_iff_surjective X.g).1 hX.epi_g
  have hex : ∀ y, X.g.hom.toLinearMap y = 0 → ∃ z, X.f.hom.toLinearMap z = y := by
    intro y hy
    exact (ShortComplex.moduleCat_exact_iff _).1 hXm.exact y hy
  have hzeroz : ∀ w, X.g.hom.toLinearMap (X.f.hom.toLinearMap w) = 0 := fun w => by
    have hzero : X.g.hom.toLinearMap ∘ₗ X.f.hom.toLinearMap = 0 := by
      rw [← Rep.hom_comp_toLinearMap, X.zero]; rfl
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun hzero w
  -- the clean underlying reversed complex, with honest function-space objects
  let C : ShortComplex (ModuleCat k) :=
    ShortComplex.mk (ModuleCat.ofHom (LinearMap.lcomp k V.V X.g.hom.toLinearMap))
      (ModuleCat.ofHom (LinearMap.lcomp k V.V X.f.hom.toLinearMap)) (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply LinearMap.ext; intro w
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
          LinearMap.comp_apply, LinearMap.lcomp_apply, LinearMap.zero_apply, hzeroz, map_zero])
  let e : (ihomShortComplex X V).map (forget₂ (Rep k G) (ModuleCat k)) ≅ C :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.refl_hom]
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
          exact (ihomPrecomp_hom X.g V φ).symm)
      (by simp only [Iso.refl_hom]
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
          exact (ihomPrecomp_hom X.f V φ).symm)
  -- `C` is short exact: left-exactness of `Hom(-, V)` plus injectivity of `V`
  have hCf : Function.Injective (LinearMap.lcomp k V.V X.g.hom.toLinearMap) := by
    intro φ ψ h
    ext x3
    obtain ⟨x2, rfl⟩ := hg x3
    simpa only [LinearMap.lcomp_apply] using LinearMap.congr_fun h x2
  have hCg : Function.Surjective (LinearMap.lcomp k V.V X.f.hom.toLinearMap) := by
    intro ψ
    obtain ⟨φ, hφ⟩ := hV.out X.f.hom.toLinearMap hf ψ
    exact ⟨φ, by ext x; simpa only [LinearMap.lcomp_apply] using hφ x⟩
  have hCSE : C.ShortExact := by
    have hexact : C.Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro χ hχ
      -- `hχ : C.g χ = 0`, i.e. `χ ∘ₗ X.f = 0`
      have hχf : ∀ z, χ (X.f.hom.toLinearMap z) = 0 := by
        intro z
        have h : LinearMap.lcomp k V.V X.f.hom.toLinearMap χ = 0 := hχ
        simpa only [LinearMap.lcomp_apply, LinearMap.zero_apply] using LinearMap.congr_fun h z
      -- `χ` vanishes on `ker X.g = range X.f`, so it factors through `X.X₃`
      have hle : LinearMap.ker X.g.hom.toLinearMap ≤ LinearMap.ker χ := by
        intro y hy
        simp only [LinearMap.mem_ker] at hy ⊢
        obtain ⟨z, rfl⟩ := hex y hy
        exact hχf z
      refine ⟨(Submodule.liftQ _ χ hle).comp
          (X.g.hom.toLinearMap.quotKerEquivOfSurjective hg).symm.toLinearMap, ?_⟩
      apply LinearMap.ext; intro w
      change LinearMap.lcomp k V.V X.g.hom.toLinearMap _ w = χ w
      rw [LinearMap.lcomp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
    exact { exact := hexact
            mono_f := (ModuleCat.mono_iff_injective _).2 hCf
            epi_g := (ModuleCat.epi_iff_surjective _).2 hCg }
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep k G) (ModuleCat k))
  exact ShortComplex.shortExact_of_iso e.symm hCSE

set_option backward.isDefEq.respectTransparency false in
/-- **Left-exactness of `Hom(-, V)`, mono half (unconditional in the target).**
For `X` short exact and any target `V`, the first map of the contravariant
internal-Hom dual `ihomShortComplex X V` is a monomorphism. This is the
`Hom_k(-, V)`-left-exactness input that holds with **no** injectivity/divisibility
hypothesis on `V` (only surjectivity of `X.g`, i.e. `X.epi_g`, is used):
precomposition by the epi `X.g` is injective. Extracted from the mono half of
`ihomShortComplex_shortExact_of_injective` so that consumers needing only the
left-exact content of the dual sequence do not have to assume it short exact. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (v′-α): Hom(-,C) is left exact,
-- so the dual sequence is mono + middle-exact with no divisibility hypothesis.
theorem ihomShortComplex_mono_f {X : ShortComplex (Rep k G)} (hX : X.ShortExact)
    (V : Rep k G) : CategoryTheory.Mono (ihomShortComplex X V).f := by
  have hg : Function.Surjective X.g.hom.toLinearMap :=
    (Rep.epi_iff_surjective X.g).1 hX.epi_g
  have hmono : CategoryTheory.Mono (ihomPrecomp X.g V) := by
    rw [Rep.mono_iff_injective]
    intro φ ψ h
    have hh : (ihomPrecomp X.g V).hom.toLinearMap φ
        = (ihomPrecomp X.g V).hom.toLinearMap ψ := h
    rw [ihomPrecomp_hom X.g V φ, ihomPrecomp_hom X.g V ψ] at hh
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hg y
    simpa using LinearMap.congr_fun hh x
  exact hmono

/-- **Middle-exactness of `Hom(-, V)` (unconditional in the target).** For `X`
short exact and any target `V`, the contravariant internal-Hom dual
`ihomShortComplex X V` is exact at the middle term. Like `ihomShortComplex_mono_f`
this is left-exactness of `Hom_k(-, V)` and needs **no** injectivity/divisibility
hypothesis on `V`. Extracted from the middle-exactness half of
`ihomShortComplex_shortExact_of_injective`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg (v′-α): middle exactness, no divisibility.
theorem ihomShortComplex_functionExact {X : ShortComplex (Rep k G)}
    (hX : X.ShortExact) (V : Rep k G) :
    Function.Exact (ihomShortComplex X V).f.hom (ihomShortComplex X V).g.hom := by
  have hXm := (hX.map_of_exact (forget₂ (Rep k G) (ModuleCat k)))
  have hg : Function.Surjective X.g.hom.toLinearMap :=
    (Rep.epi_iff_surjective X.g).1 hX.epi_g
  have hex : ∀ y, X.g.hom.toLinearMap y = 0 → ∃ z, X.f.hom.toLinearMap z = y := by
    intro y hy
    exact (ShortComplex.moduleCat_exact_iff _).1 hXm.exact y hy
  have hzeroz : ∀ w, X.g.hom.toLinearMap (X.f.hom.toLinearMap w) = 0 := fun w => by
    have hzero : X.g.hom.toLinearMap ∘ₗ X.f.hom.toLinearMap = 0 := by
      rw [← Rep.hom_comp_toLinearMap, X.zero]; rfl
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun hzero w
  -- the clean underlying reversed complex, with honest function-space objects
  let C : ShortComplex (ModuleCat k) :=
    ShortComplex.mk (ModuleCat.ofHom (LinearMap.lcomp k V.V X.g.hom.toLinearMap))
      (ModuleCat.ofHom (LinearMap.lcomp k V.V X.f.hom.toLinearMap)) (by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; apply LinearMap.ext; intro w
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
          LinearMap.comp_apply, LinearMap.lcomp_apply, LinearMap.zero_apply, hzeroz, map_zero])
  let e : (ihomShortComplex X V).map (forget₂ (Rep k G) (ModuleCat k)) ≅ C :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.refl_hom]
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
          exact (ihomPrecomp_hom X.g V φ).symm)
      (by simp only [Iso.refl_hom]
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ
          exact (ihomPrecomp_hom X.f V φ).symm)
  have hexact : C.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro χ hχ
    have hχf : ∀ z, χ (X.f.hom.toLinearMap z) = 0 := by
      intro z
      have h : LinearMap.lcomp k V.V X.f.hom.toLinearMap χ = 0 := hχ
      simpa only [LinearMap.lcomp_apply, LinearMap.zero_apply] using LinearMap.congr_fun h z
    have hle : LinearMap.ker X.g.hom.toLinearMap ≤ LinearMap.ker χ := by
      intro y hy
      simp only [LinearMap.mem_ker] at hy ⊢
      obtain ⟨z, rfl⟩ := hex y hy
      exact hχf z
    refine ⟨(Submodule.liftQ _ χ hle).comp
        (X.g.hom.toLinearMap.quotKerEquivOfSurjective hg).symm.toLinearMap, ?_⟩
    apply LinearMap.ext; intro w
    change LinearMap.lcomp k V.V X.g.hom.toLinearMap _ w = χ w
    rw [LinearMap.lcomp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  have hSE : ((ihomShortComplex X V).map (forget₂ (Rep k G) (ModuleCat k))).Exact :=
    ShortComplex.exact_of_iso e.symm hexact
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (S := (ihomShortComplex X V).map (forget₂ (Rep k G) (ModuleCat k)))).1 hSE

end CFT.Foundations

-- Port note (task port-foundations-p15-payload, PORT_STANDARD.md §3 rules 2-3): transparency
-- tags for the transparent wrapper definitions above.  They are written as a separate
-- `attribute` command so that the declaration signatures stay byte-identical to `port-source`
-- (rule 5, `sigdiff`).
attribute [implicit_reducible] CFT.Foundations.ihomPrecomp CFT.Foundations.ihomShortComplex
