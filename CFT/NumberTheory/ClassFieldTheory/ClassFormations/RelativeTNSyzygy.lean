/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNCoinduced

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# The syzygy short exact sequence `0 → ΩA → P → A → 0`

This module supplies the **free-cover / syzygy short exact sequence** used as the
reusable dimension-shift infrastructure of the route-1 relative Tate–Nakayama
base-case assembly `ClassFieldTheory.finite_relativeHomFixedLayer` (task
`foundations-tate-hs-invariants-dimshift-3-1`).

For a finite group `Γ` and a finitely generated `ℤ`-free `Γ`-representation
`A : Rep ℤ Γ` we construct a short exact sequence of `Γ`-representations

  `0 → ΩA → P → A → 0`

where

* `P = ⨁ (Fin n) ↦ Rep.leftRegular ℤ Γ` is a finitely generated **free**
  `ℤ[Γ]`-module (`n` = the number of `ℤ`-generators of `A`), so
  `ClassFieldTheory.isInduced_leftRegular_biprod` gives `IsInduced P`;
* the cover `P ⟶ A` is `Limits.biproduct.desc` of the `n` maps
  `Rep.leftRegularHom A (xᵢ)` induced by a chosen `ℤ`-generating family
  `x : Fin n → A`; it is an **epimorphism** because the `xᵢ` `ℤ`-generate `A`,
  a fortiori `ℤ[Γ]`-generate it;
* `ΩA = kernel (cover)` is the syzygy module, a `ℤ`-submodule of the f.g.
  `ℤ`-free module `P` (`ℤ`-free of rank `n·|Γ|`), hence itself f.g. `ℤ`-free
  since `ℤ` is a PID.

The sequence is `ℤ`-split (it splits as `ℤ`-modules because `A` is `ℤ`-free),
which is what lets the contravariant Hom-functor `(Rep.ihom -).obj D` be applied
downstream while staying short exact.

## Main declarations

* `ClassFieldTheory.syzygyModule n` — the free cover `P = ℤ[Γ]^n`.
* `ClassFieldTheory.syzygyCover x` — the cover `P ⟶ A`.
* `ClassFieldTheory.epi_syzygyCover` — the cover is an epimorphism when `x`
  `ℤ`-generates `A`.
* `ClassFieldTheory.isInduced_syzygyModule` — `P` is induced.
* `ClassFieldTheory.syzygyShortExact` — the syzygy short complex
  `ΩA ⟶ P ⟶ A` is short exact.

blueprint.tex foundations:ind-acyclic (Prop. 1.10); tn:nakayama-tate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep TateCohomology

namespace ClassFieldTheory

universe u

-- Route P (p15-finite-refactor-8-1): Fintype hypothesis binders generalized to `[Finite _]`.
-- The source carried a file-level `attribute [local instance] Fintype.ofFinite` for the
-- enumerations Mathlib's APIs used to need; nothing in this module needs it any more, so it
-- is dropped rather than re-declared (PORT_STANDARD.md rule 1 forbids the file-level form).

variable {Γ : Type} [Group Γ] [Finite Γ]

-- `Rep k G` has finite products, hence finite biproducts; Mathlib does not register the
-- derivation as an instance, so the `⨁`s below need it locally (a narrow named instance
-- instead of the source's file-level `attribute [local instance]`, PORT_STANDARD.md rule 1;
-- same idiom as `instHasFiniteBiproductsRepTNCoind` in `RelativeTNCoinduced.lean`).
local instance instHasFiniteBiproductsRepTNSyzygy {k : Type*} [Ring k] {G : Type*} [Monoid G] :
    Limits.HasFiniteBiproducts (Rep k G) :=
  Limits.HasFiniteBiproducts.of_hasFiniteProducts


/-- **Free cover module** `P = ℤ[Γ]^n`, the finite biproduct of `n` copies of the
group ring `Rep.leftRegular ℤ Γ`.  A finitely generated free `ℤ[Γ]`-module. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); free `Γ`-module cover term.
noncomputable abbrev syzygyModule (n : ℕ) : Rep ℤ Γ :=
  ⨁ fun _ : Fin n => Rep.leftRegular ℤ Γ

/-- `P = ℤ[Γ]^n` is an induced `Γ`-module (reuse of `isInduced_leftRegular_biprod`). -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10).
theorem isInduced_syzygyModule (n : ℕ) : IsInduced (syzygyModule (Γ := Γ) n) :=
  isInduced_leftRegular_biprod n

variable {A : Rep ℤ Γ}

/-- **The free cover map** `P ⟶ A` associated with a family `x : Fin n → A`.  It is
`Limits.biproduct.desc` of the `n` group-ring maps `Rep.leftRegularHom A (xᵢ)`
(each sending `single g r ↦ r • ρ g xᵢ`; in particular `single 1 1 ↦ xᵢ`). -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); `ℤ[Γ]`-linear free cover.
@[implicit_reducible]
noncomputable def syzygyCover {n : ℕ} (x : Fin n → A) : syzygyModule (Γ := Γ) n ⟶ A :=
  Limits.biproduct.desc fun i => Rep.leftRegularHom A (x i)

omit [Finite Γ] in
theorem syzygyCover_ι_single {n : ℕ} (x : Fin n → A) (i : Fin n) :
    (syzygyCover x).hom
        ((Limits.biproduct.ι (fun _ : Fin n => Rep.leftRegular ℤ Γ) i).hom
          (MonoidAlgebra.single (1 : Γ) (1 : ℤ))) = x i := by
  have hcomp :
      (Limits.biproduct.ι (fun _ : Fin n => Rep.leftRegular ℤ Γ) i ≫ syzygyCover x)
        = Rep.leftRegularHom A (x i) :=
    Limits.biproduct.ι_desc _ i
  have h := congrArg
    (fun φ : Rep.leftRegular ℤ Γ ⟶ A => φ.hom (MonoidAlgebra.single (1 : Γ) (1 : ℤ))) hcomp
  simp only [Rep.hom_comp] at h
  refine h.trans ?_
  rw [Rep.leftRegularHom_hom_single, map_one]
  simp only [Module.End.one_apply]
  exact @one_smul ℤ ↑A _ A.hV2.toMulAction (x i)

omit [Finite Γ] in
/-- **The free cover is an epimorphism** when `x` `ℤ`-generates `A`.  Its `ℤ`-linear
range contains every `xᵢ` (image of `single 1 1` under the `i`-th summand), hence
contains `span ℤ (range x) = ⊤`. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); surjectivity of the cover.
theorem epi_syzygyCover {n : ℕ} {x : Fin n → A}
    (hx : Submodule.span ℤ (Set.range x) = ⊤) : Epi (syzygyCover x) := by
  rw [Rep.epi_iff_surjective]
  intro a
  have ha : a ∈ Submodule.span ℤ (Set.range x) := by rw [hx]; exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨_, syzygyCover_ι_single x i⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
      obtain ⟨py, hpy⟩ := hy; obtain ⟨pz, hpz⟩ := hz
      exact ⟨py + pz, by simp [map_add, hpy, hpz]⟩
  | smul c y _ hy =>
      obtain ⟨py, hpy⟩ := hy
      exact ⟨c • py, by simp only [map_zsmul, hpy]; exact (Int.cast_smul_eq_zsmul ℤ c y).symm⟩

/-- **The syzygy short complex** `ΩA ⟶ P ⟶ A`, with `ΩA = kernel (cover)` and the
mono the kernel inclusion. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); syzygy SES.
noncomputable abbrev syzygyShortComplex {n : ℕ} (x : Fin n → A) : ShortComplex (Rep ℤ Γ) :=
  ShortComplex.kernelSequence (syzygyCover x)

omit [Finite Γ] in
/-- **The syzygy short exact sequence** `0 → ΩA → P → A → 0`.  Exactness at the
middle and monomorphy of the kernel inclusion are structural
(`ShortComplex.kernelSequence`); the epimorphy of the cover is `epi_syzygyCover`. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); tn:nakayama-tate.
theorem syzygyShortExact {n : ℕ} {x : Fin n → A}
    (hx : Submodule.span ℤ (Set.range x) = ⊤) :
    (syzygyShortComplex x).ShortExact := by
  have := epi_syzygyCover hx
  refine ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact (syzygyCover x)) ?_ ?_
  · exact (inferInstance : Mono (ShortComplex.kernelSequence (syzygyCover x)).f)
  · exact (inferInstance : Epi (syzygyCover x))

/-- **The syzygy module** `ΩA = kernel (cover)`. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); syzygy submodule of `P`.
noncomputable abbrev syzygyKernel {n : ℕ} (x : Fin n → A) : Rep ℤ Γ :=
  Limits.kernel (syzygyCover x)

/-- **Auxiliary (general ring):** the finite biproduct `⨁ (Fin n) ↦ Rep.leftRegular k G`
of copies of the group ring is finitely generated over `k` when `G` is finite.  The
general `[CommRing k]` ring variable is what lets `forget₂ (Rep k G) (ModuleCat k)`
elaborate in term position (at the concrete ring `ℤ` the `ConcreteCategory`
`FunLike` family fails to synthesise, its `Rep` universe being unpinned).  The
additive `forget₂` preserves the finite biproduct (`Functor.mapBiproduct`), and
`ModuleCat.biproductIsoPi` identifies the resulting `ModuleCat` biproduct with the
finite product `Fin n → ↑(leftRegular)`, a finite product of f.g. modules. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); f.g. of the free cover `P`.
theorem finite_leftRegular_biprod {k : Type} [CommRing k] {G : Type} [Group G]
    [Finite G] (n : ℕ) :
    Module.Finite k ↑(⨁ fun _ : Fin n => Rep.leftRegular k G) := by
  have le1 := ((forget₂ (Rep k G) (ModuleCat k)).mapBiproduct
    (fun _ : Fin n => Rep.leftRegular k G)).toLinearEquiv
  have le2 := (ModuleCat.biproductIsoPi
    (fun _ : Fin n => (forget₂ (Rep k G) (ModuleCat k)).obj (Rep.leftRegular k G))).toLinearEquiv
  have hs : Module.Finite k ↥((forget₂ (Rep k G) (ModuleCat k)).obj (Rep.leftRegular k G)) :=
    inferInstanceAs (Module.Finite k ↑(Rep.leftRegular k G))
  have : Module.Finite k (∀ _ : Fin n, ↥((forget₂ (Rep k G) (ModuleCat k)).obj
      (Rep.leftRegular k G))) := Module.Finite.pi
  exact Module.Finite.equiv (le1.trans le2).symm

theorem finite_syzygyModule (n : ℕ) : Module.Finite ℤ ↑(syzygyModule (Γ := Γ) n) := by
  exact finite_leftRegular_biprod (k := ℤ) (G := Γ) n

/-- **`ℤ`-linear splitting equivalence for the free cover carrier**, stated for a
general commutative base ring `k` so that the term-level `forget₂ (Rep k G)
(ModuleCat k)` elaborates (at a concrete ring the `ConcreteCategory` `FunLike`
family `(X Y) → FunLike (X.ρ.IntertwiningMap Y.ρ) ↑X ↑Y` fails to synthesize).
The carrier `↑(⨁ fun _ : Fin n => Rep.leftRegular k G)` is `k`-linearly the
product `Fin n → ↑(leftRegular k G)`: apply the additive `forget₂` (`mapBiproduct`)
and `ModuleCat.biproductIsoPi`. -/
noncomputable def freeCoverLinearEquiv {k : Type u} [CommRing k] {G : Type}
    [Group G] [Finite G] (n : ℕ) :
    ↑(⨁ fun _ : Fin n => Rep.leftRegular k G) ≃ₗ[k]
      (Fin n → ↑((forget₂ (Rep k G) (ModuleCat k)).obj (Rep.leftRegular k G))) :=
  ((forget₂ (Rep k G) (ModuleCat k)).mapBiproduct
      (fun _ : Fin n => Rep.leftRegular k G)).toLinearEquiv ≪≫ₗ
    (ModuleCat.biproductIsoPi _).toLinearEquiv

/-- **The free cover carrier is `k`-free**, for a general commutative base ring `k`
(kept general so `forget₂ (Rep k G) (ModuleCat k)` inside `freeCoverLinearEquiv`
elaborates — it fails `FunLike` synthesis at a concrete ring). -/
theorem free_leftRegular_biprod {k : Type u} [CommRing k] {G : Type}
    [Group G] [Finite G] (n : ℕ) :
    Module.Free k ↑(⨁ fun _ : Fin n => Rep.leftRegular k G) := by
  have : ∀ _ : Fin n,
      Module.Free k ↑((forget₂ (Rep k G) (ModuleCat k)).obj (Rep.leftRegular k G)) :=
    fun _ => inferInstanceAs (Module.Free k ↑(Rep.leftRegular k G))
  have : Module.Free k
      (Fin n → ↑((forget₂ (Rep k G) (ModuleCat k)).obj (Rep.leftRegular k G))) :=
    inferInstance
  exact Module.Free.of_equiv (freeCoverLinearEquiv n).symm

/-- **The free cover module `P = ℤ[Γ]^n` is `ℤ`-free.**  Its carrier is the finite
direct sum `⊕ (Fin n) (Γ →₀ ℤ)` of copies of the group ring, `ℤ`-free of rank
`n·|Γ|`.  Transfer `Module.Free` along `freeCoverLinearEquiv`: each summand carrier
`↑(leftRegular ℤ Γ) = Γ →₀ ℤ` is `ℤ`-free (Finsupp), hence so is the finite product,
hence so is the carrier by `Module.Free.of_equiv`. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); `ℤ`-freeness of the cover `P`.
theorem free_syzygyModule (n : ℕ) : Module.Free ℤ ↑(syzygyModule (Γ := Γ) n) := by
  exact free_leftRegular_biprod (k := ℤ) (G := Γ) n

/-- **`ΩA` is finitely generated over `ℤ`.**  `ΩA = kernel (cover)` includes, via the
kernel inclusion `ΩA ⟶ P` (a monomorphism, hence `ℤ`-linearly injective by
`Rep.mono_iff_injective`), as a `ℤ`-submodule of the free module `P = ℤ[Γ]^n`, which
is f.g. over the Noetherian ring `ℤ` (`finite_syzygyModule`, rank `n·|Γ|`); hence
`ΩA` is f.g. (`Module.Finite.of_injective` over the Noetherian ring `ℤ`).  (The port
dropped the `convert … <;> exact Subsingleton.elim _ _` bridges of the `hV2` vs
`AddCommGroup.toIntModule` `ℤ`-module diamond that the source carried: the local
`Module ℤ` pins below already make both sides agree, so the terms apply directly.) -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); tn:nakayama-tate.
theorem finite_syzygyKernel {n : ℕ} (x : Fin n → A) [Module.Finite ℤ A] :
    Module.Finite ℤ (syzygyKernel x) := by
  let hk : Module ℤ ↑(syzygyKernel x) := (syzygyKernel x).hV2
  let hp : Module ℤ ↑(syzygyModule (Γ := Γ) n) := (syzygyModule (Γ := Γ) n).hV2
  have hinj0 : Function.Injective (Limits.kernel.ι (syzygyCover x)).hom :=
    (Rep.mono_iff_injective _).1 inferInstance
  have hfinP : Module.Finite ℤ ↑(syzygyModule (Γ := Γ) n) := finite_syzygyModule (Γ := Γ) n
  have hnoeth : IsNoetherian ℤ ↑(syzygyModule (Γ := Γ) n) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have hfin :=
    Module.Finite.of_injective (Limits.kernel.ι (syzygyCover x)).hom.toLinearMap hinj0
  exact hfin

/-- **`ΩA` is `ℤ`-free.**  A finitely generated (`finite_syzygyKernel`) `ℤ`-submodule
of the free module `P` (via the injective kernel inclusion), hence torsion-free;
over the PID `ℤ` a finitely generated torsion-free module is free
(`Module.free_of_finite_type_torsion_free'`).  Torsion-freeness is inherited from
`P` through the injection (`Function.Injective.moduleIsTorsionFree`); the local `Module ℤ`
pins on the two carriers make the `hV2` / `AddCommGroup.toIntModule` structures agree, so no
`Subsingleton.elim` bridging is needed. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); tn:nakayama-tate.
theorem free_syzygyKernel {n : ℕ} (x : Fin n → A) [Module.Finite ℤ A] :
    Module.Free ℤ (syzygyKernel x) := by
  let hk : Module ℤ ↑(syzygyKernel x) := (syzygyKernel x).hV2
  let hp : Module ℤ ↑(syzygyModule (Γ := Γ) n) := (syzygyModule (Γ := Γ) n).hV2
  have hinj0 : Function.Injective (Limits.kernel.ι (syzygyCover x)).hom :=
    (Rep.mono_iff_injective _).1 inferInstance
  have hfreeP : Module.Free ℤ ↑(syzygyModule (Γ := Γ) n) := free_syzygyModule (Γ := Γ) n
  have htfP : Module.IsTorsionFree ℤ ↑(syzygyModule (Γ := Γ) n) := inferInstance
  have hfinK : Module.Finite ℤ ↑(syzygyKernel x) := finite_syzygyKernel x
  have htfK : Module.IsTorsionFree ℤ ↑(syzygyKernel x) :=
    Function.Injective.moduleIsTorsionFree
      (Limits.kernel.ι (syzygyCover x)).hom.toLinearMap hinj0 (fun r m => by simp)
  exact Module.free_of_finite_type_torsion_free' (R := ℤ) (M := ↑(syzygyKernel x))

/-!
### `ℤ`-split datum

Because `A` is `ℤ`-free, the cover `P ⟶ A` admits a `ℤ`-linear section, equivalently
the kernel inclusion `ΩA ⟶ P` admits a `ℤ`-linear retraction.  This is precisely the
split datum consumed by `TateCohomology.ihomShortComplex_shortExact` when the
contravariant Hom-functor `(Rep.ihom -).obj D` is applied to `syzygyShortComplex`
downstream (on `foundations-tate-hs-invariants-dimshift-3-1`).
-/

/-- **`k`-linear retraction from a projective quotient (generic ring).**  For any short
exact sequence `X : 0 → X₁ → X₂ → X₃ → 0` of `k`-representations whose quotient `X₃` is
a *projective* `k`-module, the underlying `k`-module SES splits, so the kernel inclusion
`X.f` admits a `k`-linear retraction `r` with `r ∘ₗ X.f.hom.toLinearMap = LinearMap.id`.

The proof passes through the forgetful functor `forget₂ (Rep k G) (ModuleCat k)` to the
underlying `k`-module SES, lifts `𝟙 X₃` through the (epi) cover via projectivity to get
a categorical section, and splits via `ShortComplex.Splitting.ofExactOfSection`.

We keep the ring `k` **generic**: the `forget₂ (Rep k G) (ModuleCat k)` /
`ConcreteCategory` universe synthesis and the underlying-`k`-module structure are both
unambiguous for a generic `k`, whereas the literal ring `ℤ` triggers a
`HasForget₂`/`ConcreteCategory` universe-synthesis failure and an
`AddCommGroup.toIntModule` vs `hV2` `ℤ`-module diamond.  This statement is `forget₂`-free,
so it can safely be instantiated at `k = ℤ` (see `exists_syzygy_retraction`). -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); tn:nakayama-tate.
theorem exists_retraction_of_shortExact {k : Type u} [CommRing k] {G : Type u} [Group G]
    {X : ShortComplex (Rep k G)} (hX : X.ShortExact) (hproj : Module.Projective k X.X₃.V) :
    ∃ r : X.X₂.V →ₗ[k] X.X₁.V, r ∘ₗ X.f.hom.toLinearMap = LinearMap.id := by
  have := hproj
  have hM := hX.map_of_exact (forget₂ (Rep k G) (ModuleCat k))
  set M := X.map (forget₂ (Rep k G) (ModuleCat k)) with hMdef
  have : Module.Projective k (↑M.X₃) := inferInstanceAs (Module.Projective k X.X₃.V)
  have : CategoryTheory.Projective M.X₃ :=
    ModuleCat.projective_of_categoryTheory_projective M.X₃
  have : Epi M.g := hM.epi_g
  let sp : M.Splitting :=
    ShortComplex.Splitting.ofExactOfSection _ hM.exact
      (CategoryTheory.Projective.factorThru (𝟙 M.X₃) M.g)
      (CategoryTheory.Projective.factorThru_comp _ _)
      hM.mono_f
  -- rebundle `sp.r.hom` as a linear map for `X.X₂.V →ₗ[k] X.X₁.V` (the *canonical*
  -- `Rep` module structures), which are defeq to the `ModuleCat` carriers of `M` for a
  -- generic ring `k`.  Pinning to the `Rep` canonical structures here is what makes a
  -- later `k := ℤ` instantiation land on the representation's own `ℤ`-module structure
  -- (avoiding the `AddCommGroup.toIntModule` diamond on the categorical kernel).
  refine ⟨(show X.X₂.V →ₗ[k] X.X₁.V from
      { toFun := fun w => sp.r.hom w
        map_add' := fun a b => map_add sp.r.hom a b
        map_smul' := fun c w => by
          simp only [RingHom.id_apply]; exact map_smul sp.r.hom c w }), ?_⟩
  have h := congrArg ModuleCat.Hom.hom sp.f_r
  rw [ModuleCat.hom_comp, ModuleCat.hom_id] at h
  apply LinearMap.ext; intro w; exact LinearMap.congr_fun h w

omit [Finite Γ] in
/-- **The syzygy SES is `ℤ`-linearly split.**  When `A` is `ℤ`-free (a fortiori
projective over the PID `ℤ`), the kernel inclusion `(syzygyShortComplex x).f : ΩA ⟶ P`
admits a `ℤ`-linear retraction `r` with `r ∘ₗ f.hom.toLinearMap = LinearMap.id`.  This
is exactly the split datum consumed by `TateCohomology.ihomShortComplex_shortExact`
when the contravariant Hom-functor `(Rep.ihom -).obj D` is applied to `syzygyShortComplex`
downstream (on `foundations-tate-hs-invariants-dimshift-3-1`).

The retraction is produced by the generic, `forget₂`-free split-datum lemma
`exists_retraction_of_shortExact` (whose statement is *exactly* the retraction interface
of `ihomShortComplex_shortExact`), applied to `syzygyShortExact` with the `ℤ`-projectivity
of the quotient `X₃ = A` (immediate from `A` being `ℤ`-free).  The projectivity witness is
supplied over the module structure the generic lemma expects (`convert … <;> rfl` on the
`hV2` / `AddCommGroup.toIntModule` spellings of `↑A`).

Note that the conclusion below is stated by *reusing* the generic lemma's instantiated
conclusion type (via `exists_retraction_of_shortExact ..`), rather than by re-writing the
`∃`-type by hand: at the literal ring `ℤ` the categorical kernel `X₁` carries two
`Subsingleton`-equal but non-defeq `ℤ`-module structures (the `ModuleCat` carrier's
`AddCommGroup.toIntModule` used by `f.hom.toLinearMap`, and the representation field
`hV2`), so a hand-written `X₁.V →ₗ[ℤ] …` binder would pick `hV2` and clash with the
`toIntModule` used by `f.hom.toLinearMap` in the same statement.  Reusing the generic
conclusion keeps a single, coherent choice throughout. -/
-- blueprint.tex foundations:ind-acyclic (Prop. 1.10); tn:nakayama-tate.
theorem exists_syzygy_retraction {n : ℕ} {x : Fin n → A}
    (hx : Submodule.span ℤ (Set.range x) = ⊤) [Module.Free ℤ A] :
    letI := (syzygyShortComplex x).X₁.hV2
    letI := (syzygyShortComplex x).X₂.hV2
    ∃ r : (syzygyShortComplex x).X₂.V →ₗ[ℤ] (syzygyShortComplex x).X₁.V,
      r ∘ₗ (syzygyShortComplex x).f.hom.toLinearMap = LinearMap.id := by
  have : Epi (syzygyCover x) := epi_syzygyCover hx
  exact exists_retraction_of_shortExact (k := ℤ) (G := Γ)
    (X := syzygyShortComplex x) (syzygyShortExact hx)
    (by
      have hA : Module.Projective ℤ A.V := inferInstance
      convert hA using 3 <;> rfl)

end ClassFieldTheory
