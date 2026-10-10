/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RepresentationTheory.Coinvariants

/-!
# Mid-complex short exact sequence for the two-factor Shapiro homology δ split

Foundational piece #1 of the two-factor decomposition of the homology-side Shapiro
`indIso` δ-naturality theorem (`groupHomology.indIso_naturality_δ`).

Fix a subgroup `S : Subgroup G` and write
`P' := (Rep.resFunctor S.subtype).mapProjectiveResolution (barResolution k G)`,
a projective resolution of `Rep.trivial k S k` over `S`; each `P'.complex.X i` is a
projective (hence flat) `k[S]`-module, being `Res(barResolution.X i)`.

Given a short exact sequence `S₀ : ShortComplex (Rep k S)`, we build the short complex

  `midShortComplex S S₀ : ShortComplex (HomologicalComplex (ModuleCat k) (.down ℕ))`

whose objects are `P'.complex.coinvariantsTensorObj S₀.Xᵢ`, and prove

  `midShortComplex_shortExact : (midShortComplex S S₀).ShortExact`.

Degreewise this is `0 → (X₁ ⊗ P'ₙ)_S → (X₂ ⊗ P'ₙ)_S → (X₃ ⊗ P'ₙ)_S → 0`.  Since `P'ₙ`
is a projective (flat) `k[S]`-module, the functor `A ↦ (A ⊗ P'ₙ)_S` is exact, so each
degree is short exact; the mid short complex is short exact by
`HomologicalComplex.shortExact_of_degreewise_shortExact`.

-- blueprint.tex foundations:shapiro (Prop 1.13)
-/

@[expose] public section

universe u

open CategoryTheory Rep Representation Limits MonoidalCategory

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G)

/-- The restricted bar projective resolution of `Rep.trivial k S k` over `S`.
Each `P'.complex.X i` is `Res(barComplex.X i)`, a projective `Rep k S`. -/
noncomputable abbrev resBarResolution : ProjectiveResolution (Rep.trivial k S k) :=
  (Rep.resFunctor S.subtype).mapProjectiveResolution (barResolution k G)

/-- **Preservation of finite limits is stable under retracts of functors.**
If `ι : F₀ ⟶ G` and `π : G ⟶ F₀` exhibit `F₀` as a retract of `G` (`ι ≫ π = 𝟙 F₀`) and
`G` preserves the limit of a diagram `K`, then so does `F₀`: the comparison map
`limit.post K F₀` is a retract of the isomorphism `limit.post K G`, hence itself an
isomorphism.  This is the categorical core of the flatness/retract argument below and is
fully general (no representation theory involved). -/
lemma preservesLimit_of_retract {C D : Type*} [Category C] [Category D]
    {F₀ F : C ⥤ D} (ι : F₀ ⟶ F) (π : F ⟶ F₀) (hπ : ι ≫ π = 𝟙 F₀)
    {J : Type*} [Category J] (K : J ⥤ C)
    [HasLimit K] [HasLimit (K ⋙ F₀)] [HasLimit (K ⋙ F)] [PreservesLimit K F] :
    PreservesLimit K F₀ := by
  have sq1 : ι.app (limit K) ≫ limit.post K F
      = limit.post K F₀ ≫ limMap (Functor.whiskerLeft K ι) := by
    apply limit.hom_ext; intro j
    simp only [Category.assoc, limit.post_π, limMap_π, Functor.whiskerLeft_app]
    rw [limit.post_π_assoc]; exact (ι.naturality (limit.π K j)).symm
  have sq2 : π.app (limit K) ≫ limit.post K F₀
      = limit.post K F ≫ limMap (Functor.whiskerLeft K π) := by
    apply limit.hom_ext; intro j
    simp only [Category.assoc, limit.post_π, limMap_π, Functor.whiskerLeft_app]
    rw [limit.post_π_assoc]; exact (π.naturality (limit.π K j)).symm
  have : IsIso (limit.post K F₀) := by
    refine ⟨limMap (Functor.whiskerLeft K ι) ≫ inv (limit.post K F) ≫ π.app (limit K), ?_, ?_⟩
    · slice_lhs 1 2 => rw [← sq1]
      slice_lhs 2 3 => rw [IsIso.hom_inv_id]
      rw [Category.id_comp, ← NatTrans.comp_app, hπ, NatTrans.id_app]
    · slice_lhs 3 4 => rw [sq2]
      rw [IsIso.inv_hom_id_assoc]
      have hcomp : limMap (Functor.whiskerLeft K ι) ≫ limMap (Functor.whiskerLeft K π)
          = limMap (Functor.whiskerLeft K ι ≫ Functor.whiskerLeft K π) := by
        apply limit.hom_ext; intro j
        simp [limMap_π, NatTrans.comp_app]
      rw [hcomp, ← Functor.whiskerLeft_comp, hπ]
      apply limit.hom_ext; intro j
      simp [limMap_π]
  exact preservesLimit_of_isIso_post F₀ K

/-- Value of the free-coinvariants identification `(A ⊗ free)_S ≅ A ⊗ (α →₀ k)` on a generator
`⟦a ⊗ single i (single g r)⟧ ↦ (r • A.ρ g⁻¹ a) ⊗ single i 1`.  Isolated so the underlying
`coinvariantsTensorFreeToFinsupp` defeq is checked once. -/
private lemma coinvariantsTensorFreeFinsupp_apply_gen (A : Rep.{u} k S) (α : Type u)
    [DecidableEq α] (x : A) (i : α) (g : S) (r : k) :
    (coinvariantsTensorFreeLEquiv A α ≪≫ₗ (TensorProduct.finsuppScalarRight k k A α).symm)
        (Coinvariants.mk (A.ρ.tprod (Representation.free k S α))
          (TensorProduct.tmul k x (Finsupp.single i (MonoidAlgebra.single g r))))
      = TensorProduct.tmul k (r • A.ρ g⁻¹ x) (Finsupp.single i (1 : k)) := by
  simp only [LinearEquiv.trans_apply, coinvariantsTensorFreeLEquiv, LinearEquiv.coe_ofLinearMap]
  -- `coinvariantsTensorFreeLEquiv_apply` is Mathlib's `rfl` bridge between the `(A ⊗ free).ρ`
  -- and the `A.ρ.tprod (free).ρ` presentation of the same coinvariants module; rewriting with it
  -- backwards puts the goal in the form the `@[simp]` lemma below is stated in, so plain `rw`
  -- suffices (the source needed `erw` here).
  rw [← coinvariantsTensorFreeLEquiv_apply, coinvariantsTensorFreeToFinsupp_mk_tmul_single,
    TensorProduct.finsuppScalarRight_symm_apply_single]

-- Long proof (~36 tactic lines; PORT_STANDARD rule 7).  Is the length necessary?  Yes: the
-- naturality square of a natural iso between functors into `ModuleCat k` can only be attacked
-- after `coinvariantsTensor_hom_ext` + two `LinearMap.ext` expose a pure tensor `⟦a ⊗ y⟧`, and
-- `y : α →₀ k[S]` then has to be reduced to a generator `single i (single g r)`.  Is there a lemma
-- to extract?  It is already extracted: the value of the free-coinvariants identification on a
-- generator is the private lemma `coinvariantsTensorFreeFinsupp_apply_gen` above (used twice here,
-- for `X` and for `Y`), and it does not depend on this theorem.  Is the strategy suboptimal?  No:
-- the functor is only *isomorphic* to `forget₂ ⋙ tensorRight (α →₀ k)`, not equal, so
-- `preservesFiniteLimits_of_natIso` with an explicit component iso is the available route.
-- PORT/SEAM: the source carried `set_option backward.isDefEq.respectTransparency false in`,
-- `set_option maxHeartbeats 400000 in` and three `erw`s here; all are gone.  The proof now
-- typechecks at `.implicit` transparency (`dashboard/tools/seamcheck.py`: OK, ~4 s), which is what
-- removed the 8-minute seamcheck cost of this module (task
-- `port-profinitecohomology-l01-4-1`).  Three changes did it, and each is load-bearing:
--   * the reduction of `(coinvariantsTensorMk X _).compr₂ h a y` is done with explicit
--     `rw [LinearMap.compr₂_apply, TensorProduct.mk_apply, ModuleCat.hom_comp,
--     LinearMap.comp_apply]` steps instead of `simp only`, which discharged them as
--     *definitional* `id`-casts through `LinearMap.mk₂`/`compr₂`/`TensorProduct.mk`;
--   * `Rep.tensor_ρ` in the `simp only` set rewrites `((tensorRight (free k S α)).obj X).ρ` to
--     `X.ρ.tprod (free k S α).ρ`, so `Representation.Coinvariants.map_mk`, `Rep.hom_whiskerRight`
--     and `Representation.IntertwiningMap.rTensor_apply` all apply as plain `rw` (the source
--     needed `erw` for them), and `LinearEquiv.coe_coe` normalises the `⇑↑e` coercion so the
--     generator lemma applies as plain `rw` too;
--   * `y` is reduced by `Finsupp.induction_linear` / `MonoidAlgebra.induction_linear` rather than
--     by `Finsupp.lhom_ext'` + `MonoidAlgebra.lhom_ext'`, which had pulled `MonoidAlgebra.lsingle`,
--     `MonoidAlgebra.coeffEquiv`, `coeffAddEquiv`, `Finsupp.singleAddHom`, `AddEquiv.linearEquiv`
--     and `Equiv.addEquiv` into the load-bearing set.
/-- **Free case of tensor-coinvariants left-exactness.**  For any index type `α`, the functor
`A ↦ (A ⊗ free k S α)_S = (coinvariantsTensor k S).flip.obj (free k S α)` preserves finite
limits.  Mathematically `(A ⊗ free k S α)_S ≅ (α →₀ A)` naturally in `A`
(`Representation.coinvariantsTensorFreeLEquiv`), i.e. this functor is `forget₂` composed with
the exact `α`-indexed direct-sum (`Finsupp`) functor, which is left exact. -/
theorem coinvariantsTensor_flip_free_preservesFiniteLimits (α : Type u) :
    PreservesFiniteLimits ((Rep.coinvariantsTensor k S).flip.obj (Rep.free k S α)) := by
  classical
  have : PreservesFiniteLimits
      (forget₂ (Rep k S) (ModuleCat k) ⋙ MonoidalCategory.tensorRight (ModuleCat.of k (α →₀ k))) :=
    comp_preservesFiniteLimits _ _
  suffices h : (MonoidalCategory.tensorRight (Rep.free k S α) ⋙ Rep.coinvariantsFunctor k S) ≅
      forget₂ (Rep k S) (ModuleCat k) ⋙
        MonoidalCategory.tensorRight (ModuleCat.of k (α →₀ k)) from
    preservesFiniteLimits_of_natIso h.symm
  refine NatIso.ofComponents
    (fun A => (coinvariantsTensorFreeLEquiv A α ≪≫ₗ
      (TensorProduct.finsuppScalarRight k k A α).symm).toModuleIso) ?_
  intro X Y f
  simp only [Functor.comp_map, LinearEquiv.toModuleIso_hom]
  apply coinvariantsTensor_hom_ext
  refine LinearMap.ext fun a => LinearMap.ext fun y => ?_
  -- Split both composites into elementwise applications *propositionally* (see the note above):
  -- two `compr₂` layers per side (`coinvariantsTensorMk = (TensorProduct.mk _).compr₂ mk`).
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.compr₂_apply, LinearMap.compr₂_apply,
    LinearMap.compr₂_apply, LinearMap.compr₂_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
    LinearMap.comp_apply]
  simp only [ConcreteCategory.hom_ofHom, LinearEquiv.coe_coe, Rep.coinvariantsFunctor_map_hom,
    Functor.flip_obj_obj, Functor.flip_obj_map, MonoidalCategory.curriedTensor_obj_obj,
    MonoidalCategory.curriedTensor_map_app, Rep.tensor_ρ]
  rw [Representation.Coinvariants.map_mk, Rep.hom_whiskerRight,
    Representation.IntertwiningMap.rTensor_apply]
  induction y using Finsupp.induction_linear with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
  | single i b =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp only [Finsupp.single_zero, TensorProduct.tmul_zero, map_zero]
    | add u v hu hv => simp only [Finsupp.single_add, TensorProduct.tmul_add, map_add, hu, hv]
    | single g r =>
      rw [coinvariantsTensorFreeFinsupp_apply_gen (A := Y) (x := Hom.hom f a) (i := i) (g := g)
          (r := r),
        coinvariantsTensorFreeFinsupp_apply_gen (A := X) (x := a) (i := i) (g := g) (r := r),
        ModuleCat.MonoidalCategory.whiskerRight_apply]
      -- Goal: `(r • Y.ρ g⁻¹ (f.hom a)) ⊗ single i 1 = f.hom (r • X.ρ g⁻¹ a) ⊗ single i 1`.
      congr 1
      rw [map_smul]
      congr 1
      exact (Rep.hom_comm_apply f g⁻¹ a).symm

/-- **Right-exactness of tensor-coinvariants (all `B`).**  `A ↦ (A ⊗ B)_S` is the composite
`tensorRight B ⋙ coinvariantsFunctor k S`; both factors are left adjoints (`tensorRight B` in
the braided monoidal-closed category `Rep k S`, `coinvariantsFunctor` by `coinvariantsAdjunction`),
so the composite preserves finite colimits. -/
instance coinvariantsTensor_flip_preservesFiniteColimits (B : Rep k S) :
    PreservesFiniteColimits ((Rep.coinvariantsTensor k S).flip.obj B) := by
  change PreservesFiniteColimits (MonoidalCategory.tensorRight B ⋙ Rep.coinvariantsFunctor k S)
  infer_instance

/-- **Left-exactness (flatness) of tensor-coinvariants against a projective.**  A projective
`B : Rep k S` is a retract of the free representation `free k S B` (the free-forgetful counit
`freeLift id` is epi and splits since `B` is projective).  Since `(coinvariantsTensor k S).flip`
is a functor in `B`, the functor `A ↦ (A ⊗ B)_S` is a retract of the free-case functor, whose
finite-limit preservation transfers by `preservesLimit_of_retract`. -/
theorem coinvariantsTensor_flip_projective_preservesFiniteLimits
    (B : Rep k S) [Projective B] :
    PreservesFiniteLimits ((Rep.coinvariantsTensor k S).flip.obj B) := by
  obtain ⟨s, p, hsp⟩ : ∃ (s : B ⟶ Rep.free k S B) (p : Rep.free k S B ⟶ B), s ≫ p = 𝟙 B := by
    have hp : Epi (Rep.freeLift (A := B) (f := (id : B → B))) := by
      rw [Rep.epi_iff_surjective]; intro b
      exact ⟨Finsupp.single b (MonoidAlgebra.single (1 : ↥S) (1 : k)), by simp⟩
    exact ⟨Projective.factorThru (𝟙 B) (Rep.freeLift (A := B) (f := (id : B → B))),
      Rep.freeLift (A := B) (f := (id : B → B)), Projective.factorThru_comp _ _⟩
  have : PreservesFiniteLimits ((Rep.coinvariantsTensor k S).flip.obj (Rep.free k S B)) :=
    coinvariantsTensor_flip_free_preservesFiniteLimits S B
  set F := (Rep.coinvariantsTensor k S).flip with hF
  refine ⟨fun J _ _ => ⟨fun {K} => ?_⟩⟩
  exact preservesLimit_of_retract (F.map s) (F.map p)
    (by rw [← Functor.map_comp, hsp]; exact F.map_id B) K

/-- **Exactness of tensor-coinvariants against a projective (the only real content).**
For a projective `B : Rep k S` and a short exact sequence `T`, the functor
`A ↦ (A ⊗ B)_S` (i.e. `(coinvariantsTensor k S).flip.obj B`) preserves short exactness.
Mathematically: a projective `Rep k S` is a flat `k[S]`-module and
`(A ⊗ B)_S ≅ A ⊗_{k[S]} B`, so `- ⊗_{k[S]} B` is exact.  Formally this is `ShortExact.map_of_exact`
applied to finite-limit preservation
(`coinvariantsTensor_flip_projective_preservesFiniteLimits`, flatness, needs `[Projective B]`)
and finite-colimit preservation
(`coinvariantsTensor_flip_preservesFiniteColimits`, right-exactness). -/
theorem coinvariantsTensor_flip_projective_map_shortExact
    (B : Rep k S) [Projective B] {T : ShortComplex (Rep k S)} (hT : T.ShortExact) :
    (T.map ((Rep.coinvariantsTensor k S).flip.obj B)).ShortExact := by
  have := coinvariantsTensor_flip_projective_preservesFiniteLimits S B
  exact hT.map_of_exact _

variable {S}

/-- **The mid short complex** used by the two-factor Shapiro `indIso` δ split.

Degreewise `0 → (X₁ ⊗ P'ₙ)_S → (X₂ ⊗ P'ₙ)_S → (X₃ ⊗ P'ₙ)_S → 0`, obtained by applying the
`coinvariantsTensor` of the restricted bar resolution `P'` to the short exact coefficient
sequence `S₀`. -/
noncomputable def midShortComplex (S₀ : ShortComplex (Rep k S)) :
    ShortComplex (HomologicalComplex (ModuleCat k) (ComplexShape.down ℕ)) :=
  ShortComplex.mk
    ((NatTrans.mapHomologicalComplex ((Rep.coinvariantsTensor k S).map S₀.f)
        (ComplexShape.down ℕ)).app (resBarResolution S).complex)
    ((NatTrans.mapHomologicalComplex ((Rep.coinvariantsTensor k S).map S₀.g)
        (ComplexShape.down ℕ)).app (resBarResolution S).complex)
    (by
      rw [← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp, ← Functor.map_comp,
        S₀.zero, Functor.map_zero]
      refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
      rw [NatTrans.mapHomologicalComplex_app_f, zero_app]
      rfl)

-- Transparent wrapper (`ShortComplex.mk` of two known chain maps): tagged for the
-- downstream FB δ-square in `HomologyRestrictionShapiroFBDelta` (PORT_STANDARD.md §3 rule 3,
-- §5 — the tag belongs in the defining module even when it already exists here).
attribute [implicit_reducible] midShortComplex

/-- Degreewise evaluation of `midShortComplex` at homological degree `i` is exactly the image
of `S₀` under the exact functor `A ↦ (A ⊗ P'ᵢ)_S`. -/
lemma midShortComplex_map_eval (S₀ : ShortComplex (Rep k S)) (i : ℕ) :
    (midShortComplex S₀).map
        (HomologicalComplex.eval (ModuleCat k) (ComplexShape.down ℕ) i)
      = S₀.map ((Rep.coinvariantsTensor k S).flip.obj ((resBarResolution S).complex.X i)) :=
  rfl

/-- **Mid short complex is short exact.**  Reduces degreewise (via
`HomologicalComplex.shortExact_of_degreewise_shortExact`) to the exactness of the
tensor-coinvariants functor against the projective `P'ᵢ`. -/
theorem midShortComplex_shortExact (S₀ : ShortComplex (Rep k S)) (hS₀ : S₀.ShortExact) :
    (midShortComplex S₀).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  rw [midShortComplex_map_eval]
  have : Projective ((resBarResolution (k := k) S).complex.X i) :=
    (resBarResolution (k := k) S).projective i
  exact coinvariantsTensor_flip_projective_map_shortExact S _ hS₀

end ContinuousCohomology
