/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology

public import CFT.RepresentationTheory.Homological.GroupCohomology.Triviality.SubmoduleFree

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Triviality: the canonical free `ℤ[G]`-resolution `0 → R → F → A → 0`

This module builds the reusable free-resolution setup, sequence `(∗)`, used by the
blueprint proof of `\label{triviality:two-degree}` (skeleton "Part 4", Steps 1–2):

> Choose a free `ℤ[G]`-module `F = ℤ[G]^{(A)}` surjecting onto `A`, with kernel
> `R`; then `0 → R → F → A → 0` is a short exact sequence of `G`-modules and `R`
> is `ℤ`-free.

## Construction

Following the blueprint identification of free `ℤ[G]`-modules with induced
modules (`foundations:ind`), we take (working over a general coefficient ring
`k`, specialised to `k = ℤ` for the resolution proper — this genericity also
avoids the `Module ℤ`-diamond that arises when working with concrete `ℤ`):

* `N = k^{(A)}`, the *free `k`-module on the underlying set of `A`*, with trivial
  `G`-action: `N := Rep.trivial k G (A →₀ k)`;
* `F = k[G]^{(A)} = Ind_G(N) = TateCohomology.ind N`;
* the surjection `π : F ↠ A`, `x ↦ Σ_{τ∈G} τ · φ(x τ)`, where
  `φ : (A →₀ k) →ₗ[k] A` is the free-module map `δ_a ↦ a`
  (`Finsupp.linearCombination`). Surjectivity is witnessed by the single-point
  function supported at `1 : G`: for `a : A`, `π (δ_1 ↦ δ_a) = a`.

`π` is `G`-equivariant by the reindexing `τ ↦ g τ`, exactly as for the norm map
`TateCohomology.normHom` (`foundations:dim-shift`).

The kernel `R = ker π` is `ℤ`-free (for `k = ℤ`) because it embeds as a submodule
of the `ℤ`-free module `F.V = (G → (A →₀ ℤ))`
(`groupCohomology.free_submodule_of_free`, `triviality:submodule-free`), which is
free as a finite product of copies of the free module `A →₀ ℤ`.

## Reuse

* `TateCohomology.ind` (`foundations:ind`) for `F`;
* `A →₀ k` (Mathlib `Finsupp`) as the free `k`-module on the set `A`;
* `Finsupp.linearCombination` (Mathlib) for the map `φ : k^{(A)} ↠ A`;
* `groupCohomology.free_submodule_of_free` (`triviality:submodule-free`) for
  `ℤ`-freeness of the kernel.
-/

@[expose] public section

-- blueprint.tex triviality:two-degree (sequence ∗)

open CategoryTheory Limits

namespace groupCohomology

-- p15-finite-refactor-4: enumerations obtained from `[Finite G]` via the
-- proof-irrelevant `Fintype.ofFinite` local instance (Route-P idiom). The source carried this as a
-- file-level `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1)
-- forbids; a named `local instance` is `instanceReducible`, so it unfolds at `.implicit`
-- transparency and the statements below stay defeq-interchangeable with the `Fintype.ofFinite _`
-- spelling of the neighbouring modules (same idiom as `CFT/Triviality/PElementary.lean`).
noncomputable local instance instFintypeOfFiniteFreeResolution (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {k : Type} {G : Type} [CommRing k] [Group G] [Finite G]

section FreeModule

variable (A : Rep k G)

/-- The free `k`-module on the underlying set of `A`, with trivial `G`-action:
`N = k^{(A)}`. This is the `N` for which `F = Ind_G(N) = k[G]^{(A)}`.
-- blueprint.tex triviality:two-degree (sequence ∗) -/
noncomputable abbrev freeBase : Rep k G := Rep.trivial k G (A →₀ k)

/-- The free-`k`-module map `φ : k^{(A)} → A`, `δ_a ↦ a`
(`Finsupp.linearCombination`). It is surjective. -/
@[implicit_reducible]
noncomputable def baseMap : (A →₀ k) →ₗ[k] A :=
  Finsupp.linearCombination k (fun a : A => a)

omit [Finite G] in
@[simp] lemma baseMap_single (a : A) (n : k) :
    baseMap A (Finsupp.single a n) = n • a := by
  simp [baseMap, Finsupp.linearCombination_single]

omit [Finite G] in
lemma baseMap_surjective : Function.Surjective (baseMap A) := by
  intro a
  refine ⟨Finsupp.single a 1, ?_⟩
  simp

end FreeModule

section Surjection

variable (A : Rep k G)

/-- The underlying linear map of the surjection `π : Ind_G(k^{(A)}) → A`,
`x ↦ Σ_{τ∈G} τ · φ(x τ)`. -/
@[implicit_reducible]
noncomputable def freeResLinearMap :
    (G → (freeBase A)) →ₗ[k] A where
  toFun x := ∑ τ : G, A.ρ τ (baseMap A (x τ))
  map_add' x y := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] lemma freeResLinearMap_apply (x : G → (freeBase A)) :
    freeResLinearMap A x = ∑ τ : G, A.ρ τ (baseMap A (x τ)) := rfl

/-- The canonical surjection `π : F = k[G]^{(A)} = Ind_G(k^{(A)}) ↠ A` of the
free resolution `(∗)`, `x ↦ Σ_{τ∈G} τ · φ(x τ)`. `G`-equivariance uses the
reindexing `τ ↦ g τ`, as for the norm map `TateCohomology.normHom`.
-- blueprint.tex triviality:two-degree (sequence ∗) -/
@[implicit_reducible]
noncomputable def freeResPi : TateCohomology.ind (freeBase A) ⟶ A :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap
    (TateCohomology.indRep (freeBase A)) A.ρ (freeResLinearMap A) (by
      intro g x
      change ∑ τ : G, A.ρ τ (baseMap A ((TateCohomology.indRep (freeBase A) g x) τ))
        = A.ρ g (∑ τ : G, A.ρ τ (baseMap A (x τ)))
      rw [map_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun τ => ?_)).symm
      simp only [Equiv.coe_mulLeft, TateCohomology.indRep_apply]
      -- `freeBase` has trivial action: `(freeBase A).ρ g = id`
      have htriv : (freeBase A).ρ g (x (g⁻¹ * (g * τ))) = x τ := by
        rw [inv_mul_cancel_left]; rfl
      rw [htriv, ← Module.End.mul_apply, ← map_mul])

@[simp] lemma freeResPi_hom_apply (x : G → (freeBase A)) :
    (freeResPi A).hom x = ∑ τ : G, A.ρ τ (baseMap A (x τ)) := rfl

lemma freeResPi_surjective : Function.Surjective (freeResPi A).hom := by
  intro a
  classical
  refine ⟨fun τ => if τ = 1 then Finsupp.single a 1 else 0, ?_⟩
  simp only [freeResPi_hom_apply]
  rw [Finset.sum_eq_single (1 : G)]
  · simp
  · intro τ _ hτ; simp [hτ]
  · intro h; exact absurd (Finset.mem_univ 1) h

instance : Epi (freeResPi A) :=
  (Rep.epi_iff_surjective _).2 (freeResPi_surjective A)

end Surjection

section ShortExact

variable (A : Rep k G)

/-- The kernel `R` of `π : F ↠ A`, the left-hand term of the resolution `(∗)`.
-- blueprint.tex triviality:two-degree (sequence ∗) -/
@[implicit_reducible]
noncomputable def freeResKernel : Rep k G := kernel (freeResPi A)

/-- The short exact sequence `(∗)`: `0 → R → F → A → 0`, packaged as a
`ShortComplex (Rep k G)` for the Tate LES machinery.
-- blueprint.tex triviality:two-degree (sequence ∗) -/
@[implicit_reducible]
noncomputable def freeResShortComplex : ShortComplex (Rep k G) :=
  ShortComplex.kernelSequence (freeResPi A)

/-- `0 → R → F → A → 0` is short exact: exactness at `F` is the kernel-sequence
exactness, `mono_f` is the built-in mono of `kernel.ι`, and `epi_g` is
`freeResPi` being epi (surjective).
-- blueprint.tex triviality:two-degree (sequence ∗) -/
lemma freeResShortComplex_shortExact : (freeResShortComplex A).ShortExact where
  exact := ShortComplex.kernelSequence_exact _
  mono_f := by dsimp [freeResShortComplex, ShortComplex.kernelSequence]; infer_instance
  epi_g := by dsimp [freeResShortComplex, ShortComplex.kernelSequence]; infer_instance

end ShortExact

section MulByP

variable (M : Rep k G) (p : ℕ)

/-- Multiplication by `p : ℕ` on a representation `M`, as a `G`-endomorphism
(scalar multiplication commutes with the `G`-action). This is the map `M →ᵖ M`
of the mult-by-`p` sequence `(‡)`.
-- blueprint.tex triviality:two-degree (sequence ‡) -/
@[implicit_reducible]
noncomputable def mulByP : M ⟶ M := (p : k) • 𝟙 M

/-- The mod-`p` reduction `M/pM` of a representation `M`, as the cokernel of
multiplication by `p`. When `M` is `ℤ`-free (so `M →ᵖ M` is injective) this is
the right-hand term of the short exact sequence `(‡) 0 → M →ᵖ M → M/pM → 0`.
-- blueprint.tex triviality:two-degree (sequence ‡) -/
@[implicit_reducible]
noncomputable def modP : Rep k G := cokernel (mulByP M p)

/-- The mult-by-`p` complex `M →ᵖ M → M/pM`, packaged as a
`ShortComplex (Rep k G)` for the Tate LES machinery. Its exactness/short-exactness
(over `k = ℤ` with `M` `ℤ`-free) is `(‡)`.
-- blueprint.tex triviality:two-degree (sequence ‡) -/
@[implicit_reducible]
noncomputable def mulByPShortComplex : ShortComplex (Rep k G) :=
  ShortComplex.cokernelSequence (mulByP M p)

omit [Finite G] in
@[simp] lemma mulByP_hom_apply (x : M.V) :
    (mulByP M p).hom x = (p : k) • x := by
  simp only [mulByP]
  rfl

omit [Finite G] in
/-- `p` annihilates the mod-`p` reduction `M/pM = cokernel(M →ᵖ M)`: every element
of `modP M p` is killed by `p`, since it is the image of some `b : M` under the
cokernel projection and `p·b = (M →ᵖ M) b` maps to `0`.
-- blueprint.tex triviality:two-degree (sequence ‡): `p·(R/pR) = 0`. -/
lemma smul_modP_eq_zero (a : (modP M p).V) : (p : k) • a = 0 := by
  obtain ⟨b, rfl⟩ :=
    (Rep.epi_iff_surjective (cokernel.π (mulByP M p))).1 inferInstance a
  have h0 : (mulByP M p ≫ cokernel.π (mulByP M p)) = 0 := cokernel.condition _
  calc (p : k) • (cokernel.π (mulByP M p)).hom b
      = (cokernel.π (mulByP M p)).hom ((mulByP M p).hom b) := by
        rw [mulByP_hom_apply]; exact (map_smul _ _ _).symm
    _ = (mulByP M p ≫ cokernel.π (mulByP M p)).hom b := by rw [Rep.hom_comp]; rfl
    _ = 0 := by rw [h0]; rfl

end MulByP

section MulByPExact

variable (M : Rep ℤ G) (p : ℕ)

omit [Finite G] in
/-- Multiplication by a prime `p` is injective on a `ℤ`-free representation
`M` (a `ℤ`-free module is torsion-free, so `p·(-)` is injective for `p ≠ 0`),
hence a monomorphism of `G`-modules. This is the `mono_f` of the mult-by-`p`
short exact sequence `(‡)`.
-- blueprint.tex triviality:two-degree (sequence ‡) -/
lemma mulByP_mono [Module.Free ℤ M.V] (hp : p ≠ 0) : Mono (mulByP M p) := by
  -- `isTorsionFree_int_iff_isAddTorsionFree` is over `AddCommGroup.toIntModule`; `M.V` is
  -- torsion-free over `M.hV2` (from `Module.Free`); the two `ℤ`-module structures agree.
  have : IsAddTorsionFree M.V :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.mp
      (by
        convert (inferInstance : Module.IsTorsionFree ℤ M.V) using 2
        exact Subsingleton.elim _ _)
  rw [Rep.mono_iff_injective]
  intro x y hxy
  simp only [mulByP_hom_apply] at hxy
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hxy
  exact IsAddTorsionFree.nsmul_right_injective hp hxy

omit [Finite G] in
/-- **The mult-by-`p` short exact sequence `(‡)`** `0 → M →ᵖ M → M/pM → 0` for a
`ℤ`-free representation `M` and a prime `p`: `mono_f` is injectivity of `p·(-)`
on the torsion-free `M` (`mulByP_mono`), while `epi_g` and exactness are the
built-in cokernel-sequence facts.
-- blueprint.tex triviality:two-degree (sequence ‡) -/
lemma mulByPShortComplex_shortExact [Module.Free ℤ M.V] (hp : p ≠ 0) :
    (mulByPShortComplex M p).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := by
    dsimp [mulByPShortComplex, ShortComplex.cokernelSequence]
    exact mulByP_mono M p hp
  epi_g := by
    dsimp [mulByPShortComplex, ShortComplex.cokernelSequence]; infer_instance

end MulByPExact

section FreeKernel

variable (A : Rep ℤ G)

/-- `F = Ind_G(ℤ^{(A)})` is `ℤ`-free: its underlying module is `G → (A →₀ ℤ)`, a
finite product of copies of the free module `A →₀ ℤ`. -/
instance freeResF_free : Module.Free ℤ (TateCohomology.ind (freeBase A)).V := by
  have : Module.Free ℤ (↑A →₀ ℤ) := inferInstance
  dsimp [TateCohomology.ind, freeBase]
  exact Module.Free.pi ℤ _

/-- **The kernel `R` is `ℤ`-free** (`triviality:submodule-free`). `R = ker π`
embeds as a `ℤ`-submodule of the free module `F.V = (G → (A →₀ ℤ))`, and a
submodule of a free `ℤ`-module (a PID) is free
(`groupCohomology.free_submodule_of_free`).

The mathematical content is exactly `free_submodule_of_free` applied to
`LinearMap.range (kernel.ι (freeResPi A)).hom.toLinearMap` (a submodule of the
`ℤ`-free module `F.V`), transported along `LinearEquiv.ofInjective`. The proof is
deferred to `triviality-5-1-1-1` only because `Module.Free.of_equiv` must be made
to target the representation `ℤ`-module instance `Rep.hV2` rather than the generic
`AddCommGroup.toIntModule` (the two agree by
`AddCommMonoid.subsingletonIntModule`).
-- blueprint.tex triviality:two-degree (sequence ∗) -/
instance freeResKernel_free : Module.Free ℤ (freeResKernel A).V := by
  -- We work at the level of *additive* groups to sidestep the `Module ℤ`-diamond
  -- between the representation instance `Rep.hV2` and the generic
  -- `AddCommGroup.toIntModule` used by the goal: an additive equivalence between
  -- commutative groups upgrades to a `ℤ`-linear one via `AddEquiv.toIntLinearEquiv`,
  -- which is stated with respect to the *generic* `Module ℤ`-instances (the ones the
  -- goal was elaborated with), so no diamond arises.
  -- The mono `kernel.ι` is injective (`Rep.mono_iff_injective`).
  have hinj : Function.Injective ⇑(kernel.ι (freeResPi A)).hom :=
    (Rep.mono_iff_injective (kernel.ι (freeResPi A))).1 inferInstance
  -- View that mono as an additive-group hom `g : R.V →+ F.V` (via its
  -- `AddMonoidHomClass` structure), avoiding any reference to the `ℤ`-linear map.
  let g : (freeResKernel A).V →+ (TateCohomology.ind (freeBase A)).V :=
    AddMonoidHom.ofClass (kernel.ι (freeResPi A)).hom
  have hgi : Function.Injective g := hinj
  -- `g.range` is an additive subgroup of the `ℤ`-free module `F.V`; as a
  -- `ℤ`-submodule it is free (`free_submodule_of_free`, PID).
  -- `toIntSubmodule` lives over `AddCommGroup.toIntModule`; restate the ambient freeness there.
  have : @Module.Free ℤ (TateCohomology.ind (freeBase A)).V _ _ (AddCommGroup.toIntModule _) := by
    convert (inferInstance : Module.Free ℤ (TateCohomology.ind (freeBase A)).V) using 2
    exact Subsingleton.elim _ _
  have hfree : Module.Free ℤ (↑↑g.range : Type _) :=
    free_submodule_of_free g.range.toIntSubmodule
  -- `R.V ≃+ g.range` since `g` is injective; upgrade to a `ℤ`-linear equiv.
  let e : (freeResKernel A).V ≃+ g.range := AddMonoidHom.ofInjective hgi
  convert Module.Free.of_equiv e.toIntLinearEquiv.symm using 2

end FreeKernel

section IhomFreeRes

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed

-- The closed-monoidal structure on `Rep k G` requires the module universe to match
-- the coefficient universe, so we pin `A` to `Rep.{0} ℤ G` (finite `G`, `ℤ` at `Type`).
variable (A : Rep.{0} ℤ G)

/-- `Hom(A,-)` is an additive functor (post-composition is `ℤ`-linear), hence
preserves zero morphisms — needed to form `ShortComplex.map (Rep.ihom A)` and to
apply the left-exactness criterion. -/
noncomputable instance ihom_additive_gen {k : Type} [CommRing k] {H : Type} [Group H]
    (B : Rep.{0} k H) : Functor.Additive.{0, 1, 0, 1} (Rep.ihom B) :=
  (ihom.adjunction B).right_adjoint_additive

/-- **Generic `Hom`-exactness (diamond-safe).** For any commutative ring `k` and
`A : Rep k H` with `A.V` a projective `k`-module, `Hom(A, -)` sends a short exact
sequence of `Rep k H` to a short exact sequence.  The proof reflects short
exactness through the faithful, exact `forget₂ (Rep k H) (ModuleCat k)`, using
projectivity of `A.V` for the lift and the surjectivity; stated generically in `k`
so that instantiating at `k = ℤ` below does not re-trigger the `ℤ`-module diamond.
-- blueprint.tex triviality:two-degree (Step 2, Hom(A,-) exact) -/
-- Long proof (≈44 tactic lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Mostly: the goal is a three-field structure (`exact`, `mono_f`,
--   `epi_g`) and each field is a separate argument; only the `exact` field is long, because
--   reflecting exactness through `forget₂` has to re-package an element-level lift
--   (`liftFromProjective`) as a `ModuleCat` morphism and back.
-- * A general lemma to extract, or a construction to fix? The extractable statement is exactly
--   this theorem — it *is* the general lemma (stated over an arbitrary `k` and `H` precisely so
--   that the `ℤ`-specialisation `shortExact_ihom_of_free` below is a two-line wrapper rather
--   than a second copy). No construction of ours is at fault: the seam is Mathlib's
--   `Rep.ihom` / `LinearMap.lcomp` packaging.
-- * Suboptimal or circular strategy? The alternative, deducing `mono_f`/`exact` abstractly from
--   `ihom.adjunction` (right adjoints preserve limits), still leaves `epi_g` to projectivity and
--   forces the same `forget₂` reflection for the element-level lift, so it is not shorter.
--   Nothing invoked here depends on this theorem.
theorem ihom_mapShortComplex_shortExact_of_projective
    {k : Type} [CommRing k] {H : Type} [Group H]
    (B : Rep.{0} k H) (hprojB : Module.Projective k B.V)
    {S : ShortComplex (Rep.{0} k H)} (hS : S.ShortExact) :
    ((Rep.ihom B).mapShortComplex.obj S).ShortExact := by
  have : Module.Projective k B.V := hprojB
  have hmono : Mono ((forget₂ (Rep k H) (ModuleCat k)).map S.f) := by
    have := hS.mono_f; exact (forget₂ (Rep k H) (ModuleCat k)).map_mono S.f
  have hepi : Epi ((forget₂ (Rep k H) (ModuleCat k)).map S.g) := by
    have := hS.epi_g; exact (forget₂ (Rep k H) (ModuleCat k)).map_epi S.g
  have hSfinj : Function.Injective ((forget₂ (Rep k H) (ModuleCat k)).map S.f).hom :=
    (ModuleCat.mono_iff_injective _).1 hmono
  have hSgsurj : Function.Surjective ((forget₂ (Rep k H) (ModuleCat k)).map S.g).hom :=
    (ModuleCat.epi_iff_surjective _).1 hepi
  refine
  { exact := (forget₂ (Rep k H) (ModuleCat k)).reflects_exact_of_faithful _ ?_
    mono_f := (Rep.mono_iff_injective _).2 ?_
    epi_g := (Rep.epi_iff_surjective _).2 ?_ }
  · have hS'exact : (S.map (forget₂ (Rep k H) (ModuleCat k))).Exact :=
      hS.exact.map (forget₂ (Rep k H) (ModuleCat k))
    have : CategoryTheory.Projective ((forget₂ (Rep k H) (ModuleCat k)).obj B) :=
      inferInstanceAs (CategoryTheory.Projective (ModuleCat.of k B.V))
    rw [ShortComplex.moduleCat_exact_iff]
    intro φ hφ
    let φm : (forget₂ (Rep k H) (ModuleCat k)).obj B ⟶
        (forget₂ (Rep k H) (ModuleCat k)).obj S.X₂ := ModuleCat.ofHom φ
    have hfcomp : φm ≫ (S.map (forget₂ (Rep k H) (ModuleCat k))).g = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      have hφ' : ((forget₂ (Rep k H) (ModuleCat k)).map S.g).hom.comp φ = 0 := hφ
      exact LinearMap.congr_fun hφ' a
    refine ⟨(hS'exact.liftFromProjective φm hfcomp).hom, ?_⟩
    have hlift := hS'exact.liftFromProjective_comp φm hfcomp
    apply LinearMap.ext
    intro a
    exact congrFun (congrArg (fun m => (ModuleCat.Hom.hom m : _ → _)) hlift) a
  · exact hSfinj.injective_linearMapComp_left
  · intro ψ
    obtain ⟨φ, hφ⟩ := Module.projective_lifting_property
      ((forget₂ (Rep k H) (ModuleCat k)).map S.g).hom ψ hSgsurj
    exact ⟨φ, hφ⟩

omit [Finite G] in
/-- **`ℤ`-free specialization of `Hom`-exactness.** When `A.V` is `ℤ`-free it is
`ℤ`-projective, so `Hom(A,-)` sends any short exact sequence of `Rep.{0} ℤ G` to a
short exact sequence.  Thin wrapper over `ihom_mapShortComplex_shortExact_of_projective`
(the single source of truth); the cast transports `Module.Projective.of_free`
(stated for the generic `AddCommGroup.toIntModule`) to the `Rep`/`ModuleCat`
`ℤ`-module instance via `Subsingleton (Module ℤ _)`.  Reused downstream
(`HomTensor`, `TateNakayama`) rather than re-derived.
-- blueprint.tex triviality:two-degree (Step 2, Hom(A,-) exact) -/
theorem shortExact_ihom_of_free (hfreeA : Module.Free ℤ A.V)
    {S : ShortComplex (Rep.{0} ℤ G)} (hS : S.ShortExact) :
    ((Rep.ihom A).mapShortComplex.obj S).ShortExact := by
  have := hfreeA
  exact ihom_mapShortComplex_shortExact_of_projective A Module.Projective.of_free hS

/-- **Step 2, application of `Hom(A,-)`.** The short complex obtained by applying the
internal-hom functor `Hom(A,-) = (Rep.ihom A)` to the free resolution
`(∗) 0 → R → F → A → 0`, i.e.
`0 → Hom(A,R) → Hom(A,F) → Hom(A,A) → 0`.
-- blueprint.tex triviality:two-degree (Step 2, Hom(A,-) exact) -/
noncomputable def ihomFreeResShortComplex : ShortComplex (Rep ℤ G) :=
  (Rep.ihom A).mapShortComplex.obj (freeResShortComplex A)

-- Transparent wrapper (a functor's `mapShortComplex` applied to `freeResShortComplex A`): tagged so
-- consumers see its `X₁`/`g` at `.implicit` transparency
-- (`groupCohomology.freeResPi_postcomp_surjective`).
attribute [implicit_reducible] ihomFreeResShortComplex

/-- **The internal-hom sequence `0 → Hom(A,R) → Hom(A,F) → Hom(A,A) → 0` is short
exact** when `A` is `ℤ`-free.  `Hom(A,-)` is a right adjoint (in the closed
monoidal structure `A ⊗ - ⊣ Hom(A,-)`), so it is left exact: it preserves the
monomorphism `R ↪ F` and the exactness at `F` (the `mono_f` and `exact` clauses).
The surjectivity at the right end (`epi_g`) is where `ℤ`-freeness enters: `A` is
`ℤ`-projective, so post-composition `(A ⟶ F) → (A ⟶ A), x ↦ π ∘ x` is surjective
(`Function.Surjective.surjective_linearMapComp_left`).
-- blueprint.tex triviality:two-degree (Step 2, Hom(A,-) exact) -/
lemma ihomFreeResShortComplex_shortExact [Module.Free ℤ A.V] :
    (ihomFreeResShortComplex A).ShortExact :=
  shortExact_ihom_of_free A ‹Module.Free ℤ A.V› (freeResShortComplex_shortExact A)

end IhomFreeRes

end groupCohomology
