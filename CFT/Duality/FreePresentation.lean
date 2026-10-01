/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.RelativeTNSyzygy
import CFT.ProfiniteCohomology.LayerShortExact
import Mathlib.RepresentationTheory.Rep.Res

/-!
# `G`-equivariant f.g. `ℤ`-free presentation of a discrete f.g. module (dual-4-4 input)

Blueprint `\label{dual:abstract}` part (i), **general case**, blueprint Step 2
setup (~L8437–8449).  The five-lemma engine of `dual-4-4`
(`CFT/Duality/GeneralBijectivityNonpos.lean`) runs on the `Hom(-,C)` rows of a
free presentation

  `0 → R → F → A → 0`   in `Rep ℤ G`

of an **arbitrary** finitely generated *discrete* module `A` over a profinite
group `G`, where `F` and `R` are finitely generated `ℤ`-free, all three modules
are discrete, and there is a common open normal subgroup `U₀` trivializing all
three.  The existing finite-group free presentation `exists_freePresentation`
(`CFT/Triviality/HomTensor.lean`) is not usable here: it assumes `[Fintype G]`
and its cover `F = Ind_G(ℤ^{(A)})` is not finitely generated over `ℤ`.

## Construction

The construction descends to the finite quotient `H = G ⧸ U₀`:

* pick a trivializing open normal `U₀` fixing `A`
  (`ProfiniteCohomology.exists_openNormal_isFixedBy` — intersect the finitely
  many open stabilizers of a finite `ℤ`-generating set);
* since `U₀` acts trivially on `A`, `A` factors through `H = G ⧸ U₀` as
  `Ā = A.ofQuotient U₀ : Rep ℤ H`, with the *same* carrier `A.V` (so `Ā` is
  finitely generated over `ℤ`);
* over the **finite** group `H` build the reusable syzygy free presentation
  `0 → ΩĀ → P → Ā → 0` with `P = ℤ[H]^n` and `ΩĀ = ker(P ↠ Ā)`, both f.g.
  `ℤ`-free (`CFT.ClassFormations` syzygy machinery, PID submodule-of-free);
* restrict the whole sequence along the quotient map `G ↠ H` (`Rep.resFunctor`),
  which preserves the underlying `ℤ`-modules and maps, hence f.g.-ness,
  `ℤ`-freeness, and short-exactness; and by `Rep.resOfQuotientIso` the restricted
  quotient `res (mk' U₀) Ā` is **definitionally** `A`, so the restricted
  presentation is a genuine presentation `0 → R → F → A → 0` in `Rep ℤ G`;
* every restricted module is fixed by `U₀` (the action factors through `H`), so
  all three are trivialized by the common `U₀` and hence discrete.

## Main declarations

* `CFT.Duality.ProfiniteFreePresentation A` — the bundled interface `dual-4-4`
  consumes: the SES `sa : ShortComplex (Rep ℤ G)` with `sa.X₃ = A`, its
  `ShortExact` witness (hence `hmono := hse.mono_f`), the finiteness/freeness of
  the two `ℤ`-free corners `sa.X₂ = F` and `sa.X₁ = R`, all three
  `IsDiscrete`, and the common trivializing `U₀ : OpenNormalSubgroup G` with
  `IsFixedBy` for all three.
* `CFT.Duality.exists_profiniteFreePresentation` — existence of such a
  presentation for every finitely generated discrete `A`.
-/

open CategoryTheory CategoryTheory.Limits Rep Representation
open CFT.ProfiniteCohomology CFT.ClassFormations

namespace CFT.Duality

universe u

section Fixed

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **A module fixed by an open subgroup is discrete.** If the open subgroup `U`
acts trivially on `A`, then for every `a` the stabiliser `{g | ρ g a = a}`
contains the open subgroup `U`, and being a union of left cosets of `U` it is
open. -/
-- blueprint.tex sec:profinite-cohom (discrete modules); profinite-cohom:tate-les
theorem isDiscrete_of_isFixedBy {A : Rep ℤ G} (U : OpenSubgroup G)
    (h : IsFixedBy A (U : Subgroup G)) : CFT.ProfiniteCohomology.IsDiscrete A := by
  intro a
  -- The stabiliser set contains `U` and, for each of its points `s`, the open
  -- left coset `s • U`; hence it is a neighbourhood of each of its points.
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have hsub : (fun g => s * g) '' (U : Set G) ⊆ {g : G | A.ρ g a = a} := by
    rintro _ ⟨u, hu, rfl⟩
    have huFix : A.ρ u a = a := h a u hu
    have : A.ρ (s * u) a = A.ρ s (A.ρ u a) := by rw [map_mul]; rfl
    simp only [Set.mem_ofPred_eq, this, huFix]
    exact hs
  refine Filter.mem_of_superset ?_ hsub
  refine (IsOpen.mem_nhds ?_ ?_)
  · exact (Homeomorph.mulLeft s).isOpen_image.2 U.isOpen'
  · exact ⟨1, U.one_mem', by simp⟩

end Fixed

section Restrict

variable {k : Type u} [CommRing k] {G H : Type} [Group G] [Group H]

/-- **Restriction preserves short exactness.** For a group homomorphism
`φ : G →* H`, the restriction functor `Rep.resFunctor φ` maps a short exact
sequence of `H`-representations to a short exact sequence of `G`-representations
(the underlying `k`-modules and maps are unchanged by restriction).  Stated at a
general commutative base ring `k` so `forget₂ (Rep k ·) (ModuleCat k)` elaborates
(its `ConcreteCategory` `FunLike` synthesis fails at a concrete ring). -/
theorem resFunctor_shortExact (φ : G →* H) {S : ShortComplex (Rep k H)}
    (hS : S.ShortExact) : (S.map (Rep.resFunctor φ)).ShortExact := by
  have hSM : (S.map (forget₂ (Rep k H) (ModuleCat k))).ShortExact :=
    hS.map_of_exact _
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful
    (forget₂ (Rep k G) (ModuleCat k))
  exact hSM

end Restrict

section Existence

variable {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Bundled `G`-equivariant f.g. `ℤ`-free presentation** of a discrete
finitely generated module `A : Rep ℤ G` over a profinite group — the interface
consumed by the `dual-4-4` five-lemma wiring.

`sa : 0 → R → F → A → 0` is a short exact sequence in `Rep ℤ G` (with
`sa.X₃ = A`), whose kernel `R = sa.X₁` and cover `F = sa.X₂` are finitely
generated `ℤ`-free, all three modules are discrete, and there is a common open
normal subgroup `U₀` trivializing all three (`IsFixedBy`).  The monomorphism
`hmono` of the SES is `hse.mono_f`. -/
-- blueprint.tex dual:abstract (i) Step 2 setup (~L8437–8449)
-- `Rep.{0}`: the module carriers live in universe 0, matching the universe-0
-- syzygy free-presentation machinery reused over the finite quotient `G ⧸ U₀`.
structure ProfiniteFreePresentation (A : Rep.{0} ℤ G) where
  /-- The presentation short complex `0 → R → F → A → 0`. -/
  sa : ShortComplex (Rep.{0} ℤ G)
  /-- The quotient of the presentation is `A`. -/
  hX₃ : sa.X₃ = A
  /-- The presentation is short exact. -/
  hse : sa.ShortExact
  /-- The cover `F = sa.X₂` is finitely generated over `ℤ`. -/
  finF : Module.Finite ℤ sa.X₂.V
  /-- The cover `F = sa.X₂` is `ℤ`-free. -/
  freeF : Module.Free ℤ sa.X₂.V
  /-- The kernel `R = sa.X₁` is finitely generated over `ℤ`. -/
  finR : Module.Finite ℤ sa.X₁.V
  /-- The kernel `R = sa.X₁` is `ℤ`-free. -/
  freeR : Module.Free ℤ sa.X₁.V
  /-- The common trivializing open normal subgroup. -/
  U₀ : OpenNormalSubgroup G
  /-- `A` is discrete. -/
  hAd : CFT.ProfiniteCohomology.IsDiscrete A
  /-- The cover `F = sa.X₂` is discrete. -/
  hFd : CFT.ProfiniteCohomology.IsDiscrete sa.X₂
  /-- The kernel `R = sa.X₁` is discrete. -/
  hRd : CFT.ProfiniteCohomology.IsDiscrete sa.X₁
  /-- `U₀` fixes `A`. -/
  hfixA : IsFixedBy A (U₀ : Subgroup G)
  /-- `U₀` fixes the cover `F = sa.X₂`. -/
  hfixF : IsFixedBy sa.X₂ (U₀ : Subgroup G)
  /-- `U₀` fixes the kernel `R = sa.X₁`. -/
  hfixR : IsFixedBy sa.X₁ (U₀ : Subgroup G)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Every module `res (mk' U₀) M` (`M` a `G ⧸ U₀`-representation) is trivialized
by the normal subgroup `U₀`: its action factors through `G ⧸ U₀`, so `U₀` acts
as the identity. -/
theorem isFixedBy_res_mk' (U₀' : OpenNormalSubgroup G)
    {M : Rep ℤ (G ⧸ (U₀' : Subgroup G))} :
    IsFixedBy (Rep.res (QuotientGroup.mk' (U₀' : Subgroup G)) M) (U₀' : Subgroup G) := by
  intro a g hg
  change M.ρ (QuotientGroup.mk' (U₀' : Subgroup G) g) a = a
  have : QuotientGroup.mk' (U₀' : Subgroup G) g = 1 := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hg
  rw [this, map_one]; rfl

/-- **Existence of a `G`-equivariant f.g. `ℤ`-free presentation** for a finitely
generated discrete module `A : Rep ℤ G` over a profinite group.  See
`ProfiniteFreePresentation`. -/
-- blueprint.tex dual:abstract (i) Step 2 setup (~L8437–8449)
theorem exists_profiniteFreePresentation (A : Rep.{0} ℤ G) (hA : IsDiscrete A)
    [Module.Finite ℤ A.V] : Nonempty (ProfiniteFreePresentation A) := by
  classical
  -- A trivializing open normal subgroup `U₀` fixing `A`.
  obtain ⟨U₀, hfixA⟩ := exists_openNormal_isFixedBy A hA
    (by convert ‹Module.Finite ℤ A.V› using 2; exact Subsingleton.elim _ _)
  -- `A` is trivial on `U₀`, hence factors through `H = G ⧸ U₀`.
  have hUnorm : (U₀ : Subgroup G).Normal := inferInstance
  -- `A.ρ` restricted to `U₀` is trivial.  The `ℤ`-module instance is pinned to
  -- `A.hV2` via `@` so synthesis does not pick the competing
  -- `AddCommGroup.toIntModule` (`ℤ`-module diamond) when stating the class.
  have hItr : @Representation.IsTrivial ℤ (↥(U₀ : Subgroup G)) (↑A) _ _ _ A.hV2
      (A.ρ.comp (U₀ : Subgroup G).subtype) := by
    let := A.hV2
    refine ⟨fun g => ?_⟩
    ext a
    exact hfixA a g.1 g.2
  set H := G ⧸ (U₀ : Subgroup G) with hH
  have : Finite H := Subgroup.quotient_finite_of_isOpen _ U₀.isOpen
  have : Fintype H := Fintype.ofFinite H
  -- `Ā = A.ofQuotient U₀ : Rep ℤ H` with the same carrier `A.V`.
  set Abar : Rep ℤ H := A.ofQuotient (U₀ : Subgroup G) with hAbar
  have hfinAbar : Module.Finite ℤ Abar.V := by
    have h : Module.Finite ℤ A.V := ‹Module.Finite ℤ A.V›
    convert h using 2
  -- A finite `ℤ`-generating family of `Ā`.
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ Abar.V
  set x : Fin n → Abar := fun i => f (Pi.single i 1) with hx
  have hxspan : Submodule.span ℤ (Set.range x) = ⊤ := by
    have hrng : Set.range x = f '' Set.range ⇑(Pi.basisFun ℤ (Fin n)) := by
      rw [← Set.range_comp]
      refine congrArg Set.range ?_
      funext i
      simp only [hx, Function.comp_apply, Pi.basisFun_apply]
    rw [hrng, ← Submodule.map_span, (Pi.basisFun ℤ (Fin n)).span_eq, Submodule.map_top]
    exact LinearMap.range_eq_top.2 hf
  -- The syzygy free presentation over the finite group `H`.
  set φ : G →* H := QuotientGroup.mk' (U₀ : Subgroup G) with hφ
  set S : ShortComplex (Rep ℤ H) := syzygyShortComplex x with hS
  have hSE : S.ShortExact := syzygyShortExact hxspan
  -- Restrict along `φ : G ↠ H`.
  set SG : ShortComplex (Rep ℤ G) := S.map (Rep.resFunctor φ) with hSG
  -- `SG.X₃ = res φ Ā = A` definitionally (`Rep.resOfQuotientIso`).
  have hX₃ : SG.X₃ = A := by rw [hSG, hS]; rfl
  -- Short-exactness of `SG` (restriction preserves short exactness).
  have hSGse : SG.ShortExact := resFunctor_shortExact φ hSE
  -- Finiteness/freeness of the corners (carriers preserved by restriction).
  have finF : Module.Finite ℤ SG.X₂.V := finite_syzygyModule (Γ := H) n
  have freeF : Module.Free ℤ SG.X₂.V := free_syzygyModule (Γ := H) n
  have finR : Module.Finite ℤ SG.X₁.V := finite_syzygyKernel x
  have freeR : Module.Free ℤ SG.X₁.V := free_syzygyKernel x
  -- Trivialization by `U₀` (restricted modules factor through `H`).
  have hfixF : IsFixedBy SG.X₂ (U₀ : Subgroup G) := isFixedBy_res_mk' U₀
  have hfixR : IsFixedBy SG.X₁ (U₀ : Subgroup G) := isFixedBy_res_mk' U₀
  exact ⟨{
    sa := SG
    hX₃ := hX₃
    hse := hSGse
    finF := finF
    freeF := freeF
    finR := finR
    freeR := freeR
    U₀ := U₀
    hAd := hA
    hFd := isDiscrete_of_isFixedBy U₀.toOpenSubgroup hfixF
    hRd := isDiscrete_of_isFixedBy U₀.toOpenSubgroup hfixR
    hfixA := hfixA
    hfixF := hfixF
    hfixR := hfixR }⟩

end Existence

end CFT.Duality
