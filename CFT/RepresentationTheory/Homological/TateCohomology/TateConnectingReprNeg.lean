/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.TateConnectingRepr


/-!
# Concrete representative bottom map for `TateCohomology.δ (-1)` at the negative seam

This module provides deliverable 1 of the negative-seam interface
`finrec-3-2-1-3-1-1`: a *concrete, non-vacuous* description of the "bottom" map

    kernel (tateH0Norm S.X₃) ⟶ cokernel (tateH0Norm S.X₁)

realising the blueprint `δ₃` recipe (blueprint.tex `\label{thm:finrec-explicit}`,
§sec:finrec, cochain identity `∂⁰(1⊗ā) = N_G(1⊗ā) = Σ_τ (τ-1)⊗ā`).

For a class `[ā] ∈ ₙ(S.X₃)/I_G(S.X₃)` — i.e. `ā ∈ (S.X₃)_G` with `N_G ā = 0`
in `(S.X₃)ᴳ`, the concrete kernel exposed by `tateCohomologyNegOneIsoKerNorm` and
`normCoinvariantsToInvariants` — the map is built directly from the diagram
chase, **not** as the conjugate of `TateCohomology.δ (-1)` by the representative isos:

1. lift `ā` along a chosen set-theoretic section of `S.g : X₂ → X₃` to
   `c ∈ S.X₂` (`negSeamSection`, `negSeamLift`);
2. apply the seam differential `∂⁰`, which at the Tate seam `-1 → 0` is the norm
   `N_G = Σ_{τ∈G} ρ τ` (`Representation.norm`), to `c`, yielding
   `N_G c ∈ (S.X₂)ᴳ` (`negSeamNorm`);
3. since `S.g (N_G c) = N_G ā = 0`, `N_G c` lies in the image of the mono `S.f`
   (exactness `hS.exact`), so pull back to `a ∈ (S.X₁)ᴳ` (`negSeamPullback`);
4. the class `[a] ∈ (S.X₁)ᴳ/N_G(S.X₁) = cokernel (tateH0Norm S.X₁)` is the image
   (`negSeamBottomMap`, `negSeamBottom`).

The well-definedness (independence of the choices of representative, section and
pull-back) and `k`-linearity obligations are the genuine mathematical content of
this recipe and are discharged here via `negSeam_pullback_diff_mem_norm_range`
(the δ₃ diagram chase) and `negSeam_cokernel_pi_norm_range`. The *construction*
itself, and the supporting facts `negSeamNorm_g_eq_zero` and
`negSeamPullback_mem_invariants`, are the honest diagram chase above and are
fully proved.

This feeds the commuting-square lemma of `finrec-3-2-1-3-1-1-2`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits groupCohomology

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

attribute [local instance] Fintype.ofFinite in
/-- A morphism of representations commutes with the norm `N_G` on elements
(the elementwise form of `Rep.norm_comm`). -/
lemma repHom_norm_apply {A B : Rep k G} (f : A ⟶ B) (x : A.V) :
    f.hom (A.ρ.norm x) = B.ρ.norm (f.hom x) := by
  simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun σ _ => Rep.hom_comm_apply f σ x

section NegSeam

variable {S : ShortComplex (Rep k G)} (hS : S.ShortExact)

include hS

/-- **Set-theoretic section of `S.g`.** Since `S.g` is an epimorphism its
underlying `k`-linear map is surjective (`Rep.epi_iff_surjective`); a
`Classical`-chosen preimage gives a (generally non-linear, non-equivariant)
section `S.X₃ → S.X₂` of `S.g`. This realises step 1 of the `δ₃` recipe. -/
noncomputable def negSeamSection (x : S.X₃) : S.X₂ :=
  (((Rep.epi_iff_surjective S.g).1 hS.epi_g) x).choose

omit [Finite G] in
@[simp]
lemma negSeamSection_spec (x : S.X₃) : S.g.hom (negSeamSection hS x) = x :=
  (((Rep.epi_iff_surjective S.g).1 hS.epi_g) x).choose_spec

omit [Finite G] in
/-- Underlying-module exactness of `hS`: for `y ∈ S.X₂` with `S.g y = 0` there is
a preimage `x ∈ S.X₁` with `S.f x = y`. Used to pull `N_G c` back along the mono
`S.f` in step 3 of the recipe. -/
lemma negSeam_exact {y : S.X₂} (hy : S.g.hom y = 0) :
    ∃ x : S.X₁, S.f.hom x = y := by
  have h := (ShortComplex.moduleCat_exact_iff _).1
    (hS.exact.map (forget₂ (Rep k G) (ModuleCat k)))
  exact h y hy

attribute [local instance] Fintype.ofFinite in
/-- An element of `S.X₁` whose image under the mono `S.f` is a norm `N_G c` is
`G`-invariant (`N_G c` is invariant and `S.f` is an injective `G`-hom). -/
lemma negSeam_mem_invariants_of_f_eq_norm {x : S.X₁} {c : S.X₂}
    (h : S.f.hom x = S.X₂.ρ.norm c) : x ∈ S.X₁.ρ.invariants := by
  rw [Representation.mem_invariants]
  intro g
  have hinj : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
  apply hinj
  rw [Rep.hom_comm_apply S.f g x, h]
  exact S.X₂.ρ.self_norm_apply g c

/-- **Lift of a coinvariant class to `S.X₂`.** For `ā ∈ (S.X₃)_G` we first pick a
representative `x₃ ∈ S.X₃` (`Representation.Coinvariants.mk_surjective`) and then
lift it along the chosen section of `S.g`. Step 1 of the recipe. -/
noncomputable def negSeamLift (ā : (Rep.coinvariantsFunctor k G).obj S.X₃) : S.X₂ :=
  negSeamSection hS (Representation.Coinvariants.mk_surjective S.X₃.ρ ā).choose

attribute [local instance] Fintype.ofFinite in
/-- **Norm applied to the lift.** `N_G c = Σ_{τ∈G} ρ τ c` for `c` the lift of
`ā`. This is the seam differential `∂⁰` at the Tate seam `-1 → 0`
(blueprint `\label{foundations:cochain-complex}`); it lands in `(S.X₂)ᴳ`
(`Representation.self_norm_apply`). Step 2 of the recipe. -/
noncomputable def negSeamNorm (ā : (Rep.coinvariantsFunctor k G).obj S.X₃) : S.X₂ :=
  S.X₂.ρ.norm (negSeamLift hS ā)

attribute [local instance] Fintype.ofFinite in
lemma negSeamNorm_mem_invariants (ā : (Rep.coinvariantsFunctor k G).obj S.X₃) :
    negSeamNorm hS ā ∈ S.X₂.ρ.invariants := fun g =>
  S.X₂.ρ.self_norm_apply g (negSeamLift hS ā)

attribute [local instance] Fintype.ofFinite in
/-- The norm of the lift maps to `0` under `S.g`, i.e. `S.g (N_G c) = 0`, provided
`ā ∈ ker (N_G : (S.X₃)_G → (S.X₃)ᴳ)`. This is the hypothesis that unlocks the
pull-back along `S.f` in step 3: `S.g (N_G c) = N_G (S.g c) = N_G x₃ = 0` since
`N_G ā = 0`. -/
lemma negSeamNorm_g_eq_zero
    (ā : LinearMap.ker (normCoinvariantsToInvariants S.X₃).hom) :
    S.g.hom (negSeamNorm hS ā.val) = 0 := by
  set x₃ := (Representation.Coinvariants.mk_surjective S.X₃.ρ ā.val).choose with hx₃
  have hmk : Representation.Coinvariants.mk S.X₃.ρ x₃ = ā.val :=
    (Representation.Coinvariants.mk_surjective S.X₃.ρ ā.val).choose_spec
  -- `N_G x₃ = 0`, read off from `ā ∈ ker N_G` since `(N_G (mk y)).1 = ρ.norm y`.
  have hzero : S.X₃.ρ.norm x₃ = 0 := by
    have h : (normCoinvariantsToInvariants S.X₃).hom ā.val = 0 :=
      LinearMap.mem_ker.1 ā.property
    have h2 : ((normCoinvariantsToInvariants S.X₃).hom ā.val).val = 0 := by rw [h]; rfl
    rw [← hmk] at h2
    exact h2
  -- The section lifts `x₃`, and `S.g` commutes with the norm.
  have hg : S.g.hom (negSeamLift hS ā.val) = x₃ := by
    rw [negSeamLift]
    exact negSeamSection_spec hS x₃
  have hnat : S.g.hom (S.X₂.ρ.norm (negSeamLift hS ā.val))
      = S.X₃.ρ.norm (S.g.hom (negSeamLift hS ā.val)) := repHom_norm_apply S.g _
  calc S.g.hom (negSeamNorm hS ā.val)
      = S.g.hom (S.X₂.ρ.norm (negSeamLift hS ā.val)) := by rw [negSeamNorm]
    _ = S.X₃.ρ.norm (S.g.hom (negSeamLift hS ā.val)) := hnat
    _ = S.X₃.ρ.norm x₃ := by rw [hg]
    _ = 0 := hzero

/-- **Pull-back along `S.f`.** Since `N_G c` is killed by `S.g` it lies in the
image of the mono `S.f` (`negSeam_exact`); a `Classical`-chosen preimage gives
`a ∈ S.X₁` with `S.f a = N_G c`. Step 3 of the recipe. -/
noncomputable def negSeamPullback
    (ā : LinearMap.ker (normCoinvariantsToInvariants S.X₃).hom) : S.X₁ :=
  (negSeam_exact hS (negSeamNorm_g_eq_zero hS ā)).choose

@[simp]
lemma negSeamPullback_spec
    (ā : LinearMap.ker (normCoinvariantsToInvariants S.X₃).hom) :
    S.f.hom (negSeamPullback hS ā) = negSeamNorm hS ā.val :=
  (negSeam_exact hS (negSeamNorm_g_eq_zero hS ā)).choose_spec

/-- The pull-back `a` is `G`-invariant: `S.f` is an injective `G`-hom and
`S.f a = N_G c` is invariant, so `a` is invariant. -/
lemma negSeamPullback_mem_invariants
    (ā : LinearMap.ker (normCoinvariantsToInvariants S.X₃).hom) :
    negSeamPullback hS ā ∈ S.X₁.ρ.invariants :=
  negSeam_mem_invariants_of_f_eq_norm hS (by rw [negSeamPullback_spec, negSeamNorm])

/-- The pull-back packaged as an element of `(S.X₁)ᴳ = groupCohomology.H0`, via the
representative iso `groupCohomology.H0Iso`. Step 4 preparation. -/
noncomputable def negSeamPullbackH0
    (ā : LinearMap.ker (normCoinvariantsToInvariants S.X₃).hom) :
    groupCohomology.H0 S.X₁ :=
  (groupCohomology.H0Iso S.X₁).inv.hom
    ⟨negSeamPullback hS ā, negSeamPullback_mem_invariants hS ā⟩

omit [Finite G] in
/-- **The lift recovers the class.** `mk (S.g c) = ā` where `c = negSeamLift ā`,
since the section `negSeamSection` splits `S.g` and the chosen representative has
class `ā`. This is the compatibility of steps 1–2 of the recipe with the
coinvariant projection. -/
lemma negSeamLift_g_mk (ā : (Rep.coinvariantsFunctor k G).obj S.X₃) :
    Representation.Coinvariants.mk S.X₃.ρ (S.g.hom (negSeamLift hS ā)) = ā := by
  rw [negSeamLift, negSeamSection_spec]
  exact (Representation.Coinvariants.mk_surjective S.X₃.ρ ā).choose_spec

attribute [local instance] Fintype.ofFinite in
/-- **Core diagram-chase lemma for well-definedness.** If `d₁ ∈ S.X₁` and
`c ∈ S.X₂` satisfy `S.f d₁ = N_G c` and `mk (S.g c) = 0` (so `S.g c` lies in the
augmentation submodule `I_G(S.X₃)`), then `d₁` is a norm: `∃ w, N_G w = d₁`.

This is the blueprint `\label{thm:finrec-explicit}` δ₃ well-definedness chase:
choose `e ∈ I_G(S.X₂)` with `S.g e = S.g c` (surjectivity+equivariance of `S.g`),
so `c - e ∈ ker S.g = im S.f`, say `c - e = S.f w`; since `N_G` kills `I_G`,
`N_G c = N_G (c - e) = N_G (S.f w) = S.f (N_G w)`, whence `S.f d₁ = S.f (N_G w)`
and injectivity of `S.f` gives `d₁ = N_G w`. -/
lemma negSeam_pullback_diff_mem_norm_range {d₁ : S.X₁} {c : S.X₂}
    (hf : S.f.hom d₁ = S.X₂.ρ.norm c)
    (hg : Representation.Coinvariants.mk S.X₃.ρ (S.g.hom c) = 0) :
    ∃ w : S.X₁, S.X₁.ρ.norm w = d₁ := by
  -- `S.g c` lies in the augmentation submodule of `S.X₃`.
  have hgker : S.g.hom c ∈ Representation.Coinvariants.ker S.X₃.ρ :=
    (Representation.Coinvariants.mk_eq_zero _).1 hg
  -- `S.g` maps the augmentation submodule of `S.X₂` onto that of `S.X₃`.
  have hmap : Representation.Coinvariants.ker S.X₃.ρ ≤
      Submodule.map S.g.hom.toLinearMap (Representation.Coinvariants.ker S.X₂.ρ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, v⟩, rfl⟩
    obtain ⟨u, rfl⟩ := (Rep.epi_iff_surjective S.g).1 hS.epi_g v
    rw [SetLike.mem_coe]
    refine Submodule.mem_map.2 ⟨S.X₂.ρ g u - u,
      Representation.Coinvariants.sub_mem_ker (ρ := S.X₂.ρ) g u, ?_⟩
    change S.g.hom (S.X₂.ρ g u - u) = S.X₃.ρ g (S.g.hom u) - S.g.hom u
    rw [map_sub, Rep.hom_comm_apply S.g g u]
  -- `N_G` kills the augmentation submodule of `S.X₂`.
  have hkernorm : Representation.Coinvariants.ker S.X₂.ρ ≤
      LinearMap.ker S.X₂.ρ.norm := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, v⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub,
      Representation.norm_self_apply, sub_self]
  -- Pull `S.g c` back into the augmentation submodule of `S.X₂`.
  obtain ⟨e, he_ker, he_eq⟩ := Submodule.mem_map.1 (hmap hgker)
  have he_eq' : S.g.hom e = S.g.hom c := he_eq
  have hnorm_e : S.X₂.ρ.norm e = 0 := LinearMap.mem_ker.1 (hkernorm he_ker)
  -- `c - e ∈ ker S.g = im S.f`.
  have hce : S.g.hom (c - e) = 0 := by rw [map_sub, he_eq', sub_self]
  obtain ⟨w, hw⟩ := negSeam_exact hS hce
  -- `N_G` commutes with the equivariant `S.f`.
  have hfnorm : S.X₂.ρ.norm (S.f.hom w) = S.f.hom (S.X₁.ρ.norm w) := by
    simp only [Representation.norm, LinearMap.coe_sum, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun σ _ => (Rep.hom_comm_apply S.f σ w).symm
  have hinj : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
  refine ⟨w, hinj ?_⟩
  rw [hf, ← hfnorm, hw, map_sub, hnorm_e, sub_zero]

omit hS in
attribute [local instance] Fintype.ofFinite in
/-- **The bottom-map class kills norms.** For `p ∈ (S.X₁)ᴳ` of the form
`p = N_G w`, the class `cokernel.π (tateH0Norm S.X₁) [p]` vanishes, because
`[p]` is the image of `tateH0Norm S.X₁` (transported along the representative
isos) and `cokernel.π ∘ tateH0Norm = 0`. -/
lemma negSeam_cokernel_pi_norm_range (p : S.X₁)
    (hp : p ∈ S.X₁.ρ.invariants) {w : S.X₁} (hw : S.X₁.ρ.norm w = p) :
    (cokernel.π (tateH0Norm S.X₁)).hom
      ((groupCohomology.H0Iso S.X₁).inv.hom ⟨p, hp⟩) = 0 := by
  have hpair : (normCoinvariantsToInvariants S.X₁).hom
          (Representation.Coinvariants.mk S.X₁.ρ w)
      = (⟨p, hp⟩ : S.X₁.ρ.invariants) := by
    apply Subtype.ext
    rw [normCoinvariantsToInvariants, ModuleCat.hom_ofHom, Representation.Coinvariants.lift_mk,
      LinearMap.codRestrict_apply]
    exact hw
  set u := (groupHomology.H0Iso S.X₁).inv.hom
    (Representation.Coinvariants.mk S.X₁.ρ w) with hu
  have hcancel : (groupHomology.H0Iso S.X₁).hom.hom u
      = Representation.Coinvariants.mk S.X₁.ρ w := by
    rw [hu, ← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  have hval : (groupCohomology.H0Iso S.X₁).inv.hom ⟨p, hp⟩
      = (tateH0Norm S.X₁).hom u := by
    rw [← hpair, tateH0Norm, ModuleCat.comp_apply, ModuleCat.comp_apply, hcancel]
  rw [hval, ← ModuleCat.comp_apply, cokernel.condition]
  simp

/-- **Concrete negative-seam bottom map (linear-map form).**
`ker (N_G : (S.X₃)_G → (S.X₃)ᴳ) → cokernel (tateH0Norm S.X₁) = (S.X₁)ᴳ/N_G(S.X₁)`,
`[ā] ↦ [a]`, the genuine `δ₃` diagram chase of `\label{thm:finrec-explicit}`.

The underlying set-map is the honest recipe (section → lift → norm → pull-back →
class); `k`-linearity (`map_add'`, `map_smul'`) — which packages the
independence of the map on the `Classical` choices — is discharged via the
diagram-chase lemmas `negSeam_pullback_diff_mem_norm_range` and
`negSeam_cokernel_pi_norm_range`. -/
-- blueprint.tex thm:finrec-explicit (δ₃, deg -1 → 0); foundations:cochain-complex (∂⁰ = N_G)
noncomputable def negSeamBottomMap :
    LinearMap.ker (normCoinvariantsToInvariants S.X₃).hom →ₗ[k]
      (cokernel (tateH0Norm S.X₁) : ModuleCat k) where
  toFun ā := (cokernel.π (tateH0Norm S.X₁)).hom (negSeamPullbackH0 hS ā)
  map_add' := by
    intro x y
    -- The difference of the pull-backs is a norm (core diagram chase).
    obtain ⟨w, hw⟩ := negSeam_pullback_diff_mem_norm_range hS
      (d₁ := negSeamPullback hS (x + y) - negSeamPullback hS x - negSeamPullback hS y)
      (c := negSeamLift hS (x + y).val - negSeamLift hS x.val - negSeamLift hS y.val)
      (by simp only [map_sub, negSeamPullback_spec, negSeamNorm])
      (by
        simp only [map_sub, negSeamLift_g_mk]
        change (x + y).val - x.val - y.val = 0
        rw [AddSubmonoid.coe_add]; abel)
    have hmem : (negSeamPullback hS (x + y) - negSeamPullback hS x
        - negSeamPullback hS y) ∈ S.X₁.ρ.invariants :=
      sub_mem (sub_mem (negSeamPullback_mem_invariants hS _)
        (negSeamPullback_mem_invariants hS _)) (negSeamPullback_mem_invariants hS _)
    have hkey := negSeam_cokernel_pi_norm_range _ hmem hw
    have hlin : (cokernel.π (tateH0Norm S.X₁)).hom (negSeamPullbackH0 hS (x + y))
        - (cokernel.π (tateH0Norm S.X₁)).hom (negSeamPullbackH0 hS x)
        - (cokernel.π (tateH0Norm S.X₁)).hom (negSeamPullbackH0 hS y)
        = (cokernel.π (tateH0Norm S.X₁)).hom
            ((groupCohomology.H0Iso S.X₁).inv.hom ⟨_, hmem⟩) := by
      rw [← map_sub, ← map_sub]
      congr 1
      rw [negSeamPullbackH0, negSeamPullbackH0, negSeamPullbackH0, ← map_sub, ← map_sub]
      congr 1
    rw [hkey, sub_sub, sub_eq_zero] at hlin
    exact hlin
  map_smul' := by
    intro r x
    obtain ⟨w, hw⟩ := negSeam_pullback_diff_mem_norm_range hS
      (d₁ := negSeamPullback hS (r • x) - r • negSeamPullback hS x)
      (c := negSeamLift hS (r • x).val - r • negSeamLift hS x.val)
      (by simp only [map_sub, map_smul, negSeamPullback_spec, negSeamNorm])
      (by
        simp only [map_sub, map_smul, negSeamLift_g_mk]
        change (r • x).val - r • x.val = 0
        rw [SetLike.val_smul]; abel)
    have hmem : (negSeamPullback hS (r • x) - r • negSeamPullback hS x)
        ∈ S.X₁.ρ.invariants :=
      sub_mem (negSeamPullback_mem_invariants hS _)
        (Submodule.smul_mem _ _ (negSeamPullback_mem_invariants hS _))
    have hkey := negSeam_cokernel_pi_norm_range _ hmem hw
    have hlin : (cokernel.π (tateH0Norm S.X₁)).hom (negSeamPullbackH0 hS (r • x))
        - r • (cokernel.π (tateH0Norm S.X₁)).hom (negSeamPullbackH0 hS x)
        = (cokernel.π (tateH0Norm S.X₁)).hom
            ((groupCohomology.H0Iso S.X₁).inv.hom ⟨_, hmem⟩) := by
      rw [← map_smul, ← map_sub]
      congr 1
      rw [negSeamPullbackH0, negSeamPullbackH0, ← map_smul, ← map_sub]
      congr 1
    rw [hkey, sub_eq_zero] at hlin
    rw [RingHom.id_apply]
    exact hlin

/-- **Concrete negative-seam bottom map (ModuleCat-morphism form),** on the
concrete kernel `ModuleCat.of k (ker N_G)`. -/
@[implicit_reducible]
noncomputable def negSeamBottom :
    ModuleCat.of k (LinearMap.ker (normCoinvariantsToInvariants S.X₃).hom) ⟶
      cokernel (tateH0Norm S.X₁) :=
  ModuleCat.ofHom (negSeamBottomMap hS)

/-- The underlying recipe of `negSeamBottomMap`: `[ā] ↦ [negSeamPullbackH0 ā]`. The intended
unfolding point of the definition; consumers rewrite with it instead of unfolding. -/
lemma negSeamBottomMap_apply
    (ā : LinearMap.ker (normCoinvariantsToInvariants S.X₃).hom) :
    negSeamBottomMap hS ā = (cokernel.π (tateH0Norm S.X₁)).hom (negSeamPullbackH0 hS ā) :=
  rfl

/-- `negSeamBottom` on an element is the recipe `[ā] ↦ [negSeamPullbackH0 ā]`. -/
lemma negSeamBottom_hom_apply
    (ā : LinearMap.ker (normCoinvariantsToInvariants S.X₃).hom) :
    (negSeamBottom hS).hom ā = (cokernel.π (tateH0Norm S.X₁)).hom (negSeamPullbackH0 hS ā) :=
  rfl

end NegSeam

/-- **`kernel (tateH0Norm A) ≅ ModuleCat.of k (ker N_G)`.** Transports the
abstract kernel of `tateH0Norm : H₀ → H⁰` onto the concrete kernel of the norm
`N_G : A_G → Aᴳ` (`normCoinvariantsToInvariants`), peeling off the
`H₀ ≅ A_G`/`H⁰ ≅ Aᴳ` bookkeeping. The public companion of the private
`kernelTateToNorm1` used inside `Tate.lean`; mirrors the tail of
`tateCohomologyNegOneIsoKerNorm`. -/
@[implicit_reducible]
noncomputable def kernelTateToKerNorm (A : Rep k G) :
    kernel (tateH0Norm A) ≅
      ModuleCat.of k (LinearMap.ker (normCoinvariantsToInvariants A).hom) :=
  kernelIsIsoComp (groupHomology.H0Iso A).hom
      (normCoinvariantsToInvariants A ≫ (groupCohomology.H0Iso A).inv) ≪≫
    kernelCompMono (normCoinvariantsToInvariants A) (groupCohomology.H0Iso A).inv ≪≫
    ModuleCat.kernelIsoKer (normCoinvariantsToInvariants A)

-- blueprint.tex foundations:tate-def (Def. 1.11): source-side value of the
-- representative iso on a norm-kernel cycle (finrec-3-2-1-3-1-1-2-1-2-1).
/-- **The concrete-kernel form is the source iso followed by `kernelTateToKerNorm`.**
`tateCohomologyNegOneIsoKerNorm A = tateCohomologyNegOneIso A ≪≫ kernelTateToKerNorm A`;
the two `≪≫` chains agree definitionally. -/
lemma tateCohomologyNegOneIso_trans_kernelTateToKerNorm (A : Rep k G) :
    (tateCohomologyNegOneIso A).hom ≫ (kernelTateToKerNorm A).hom
      = (tateCohomologyNegOneIsoKerNorm A).hom := rfl

/-- **Concrete-kernel inclusion is the tying map.** Postcomposing
`tateCohomologyNegOneIsoKerNorm A` with the concrete-kernel inclusion
`ker (N_G : A_G → Aᴳ) ↪ A_G` recovers the tying map `tateNegOneToH0 A` followed by
the `H₀ ≅ A_G` identification. (Local re-derivation of the identity used inside
`ContinuousCohomology.Deflation`.) -/
lemma tateCohomologyNegOneIsoKerNorm_hom_subtype (A : Rep k G) :
    (tateCohomologyNegOneIsoKerNorm A).hom
        ≫ ModuleCat.ofHom (LinearMap.ker (normCoinvariantsToInvariants A).hom).subtype
      = tateNegOneToH0 A ≫ (groupHomology.H0Iso A).hom := by
  unfold tateCohomologyNegOneIsoKerNorm tateNegOneToH0 tateH0Norm
  simp only [Iso.trans_hom, Category.assoc, kernelCompMono_hom, kernelIsIsoComp_hom]
  rw [ModuleCat.kernelIsoKer_hom_ker_subtype, kernel.lift_ι, kernel.lift_ι]

attribute [local instance] Fintype.ofFinite in
-- blueprint.tex foundations:tate-def (Def. 1.11); thm:finrec-explicit (δ₃, deg -1 → 0)
/-- **Source-side value lemma for the `-1 → 0` bridge square.** For `a : A.V`
with `N_G a = 0` (`Representation.norm A.ρ a = 0`), the explicit degree-`(-1)`
cycle `(chainsIso₀ A).inv a` of the Tate complex, whose homology class is
transported into `Ĥ⁻¹(G,A)` by `homologyIsoSc'` (packaged concretely through
`ShortComplex.moduleCatHomologyIso`), is sent by
`(tateCohomologyNegOneIso A).hom ≫ (kernelTateToKerNorm A).hom` to the concrete
norm-kernel element `⟨[a], _⟩ ∈ ker (N_G : A_G → Aᴳ)`.

This is the inverse-direction companion of
`tateNegOneToH0_moduleCatHomologyClass` (`Tate.lean`): the composite iso is
exactly `tateCohomologyNegOneIsoKerNorm A`
(`tateCohomologyNegOneIso_trans_kernelTateToKerNorm`), whose postcomposition with
the concrete-kernel inclusion is `tateNegOneToH0 A ≫ H0Iso.hom`
(`tateCohomologyNegOneIsoKerNorm_hom_subtype`); feeding in the reference lemma and
cancelling `H0Iso` finishes it. Consumed by the assembly
`finrec-3-2-1-3-1-1-2-1-2-3`. -/
lemma tateCohomologyNegOneIsoKerNorm_moduleCatHomologyClass (A : Rep k G) (a : A.V)
    (ha : Representation.norm A.ρ a = 0) :
    ((tateCohomologyNegOneIso A).hom ≫ (kernelTateToKerNorm A).hom).hom
        (((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom
          (((tateComplex A).sc' (-2) (-1) 0).moduleCatHomologyIso.inv.hom
            (Submodule.Quotient.mk
              ⟨(groupHomology.chainsIso₀ A).inv.hom a, by
                have h : (Rep.tateNorm A).hom ((groupHomology.chainsIso₀ A).inv.hom a) = 0 := by
                  rw [tateNorm_eq', ModuleCat.hom_comp, ModuleCat.hom_comp,
                    ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.comp_apply,
                    ModuleCat.hom_inv_apply, ha, map_zero]
                exact LinearMap.mem_ker.mpr h⟩)))
      = ⟨((Rep.coinvariantsMk k G).app A).hom a,
          LinearMap.mem_ker.mpr (by
            apply Subtype.ext
            rw [normCoinvariantsToInvariants_coinvariantsMk]
            exact ha)⟩ := by
  set cls : tateCohomology A (-1) :=
      ((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom
        (((tateComplex A).sc' (-2) (-1) 0).moduleCatHomologyIso.inv.hom
          (Submodule.Quotient.mk
            ⟨(groupHomology.chainsIso₀ A).inv.hom a, by
              have h : (Rep.tateNorm A).hom ((groupHomology.chainsIso₀ A).inv.hom a) = 0 := by
                rw [tateNorm_eq', ModuleCat.hom_comp, ModuleCat.hom_comp,
                  ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.comp_apply,
                  ModuleCat.hom_inv_apply, ha, map_zero]
              exact LinearMap.mem_ker.mpr h⟩)) with hcls
  apply Subtype.ext
  -- The composite iso, postcomposed with the concrete-kernel inclusion, is the
  -- tying map into `H₀` followed by `H₀ ≅ A_G`.
  have hsub : ((tateCohomologyNegOneIso A).hom ≫ (kernelTateToKerNorm A).hom)
        ≫ ModuleCat.ofHom (LinearMap.ker (normCoinvariantsToInvariants A).hom).subtype
      = tateNegOneToH0 A ≫ (groupHomology.H0Iso A).hom := by
    rw [tateCohomologyNegOneIso_trans_kernelTateToKerNorm]
    exact tateCohomologyNegOneIsoKerNorm_hom_subtype A
  have happ := congrArg (fun m => m.hom cls) hsub
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  rw [hcls, tateNegOneToH0_moduleCatHomologyClass A a ha] at happ
  rw [← ModuleCat.comp_apply (groupHomology.H0Iso A).inv (groupHomology.H0Iso A).hom,
    Iso.inv_hom_id, ModuleCat.id_apply] at happ
  -- `happ : ↑((composite).hom cls) = [a]`, which is the `Subtype.ext` goal.
  exact happ

/-- **Concrete negative-seam bottom map, on the abstract kernel/cokernel** as
required by the interface: `kernel (tateH0Norm S.X₃) ⟶ cokernel (tateH0Norm S.X₁)`.
It is `negSeamBottom` precomposed with the transport `kernelTateToKerNorm`; the
recipe is the genuine `δ₃` diagram chase, not a conjugate of `TateCohomology.δ (-1)`. -/
-- blueprint.tex thm:finrec-explicit (δ₃, deg -1 → 0)
-- PORT (PORT_STANDARD rule 3): `@[implicit_reducible]` — a transparent wrapper, the composite
-- `(kernelTateToKerNorm S.X₃).hom ≫ negSeamBottom hS` of two known maps.
@[implicit_reducible]
noncomputable def tateNegSeamBottom {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    kernel (tateH0Norm S.X₃) ⟶ cokernel (tateH0Norm S.X₁) :=
  (kernelTateToKerNorm S.X₃).hom ≫ negSeamBottom hS

attribute [local instance] Fintype.ofFinite in
/-- **Native-coordinate `δ_eq` formula for the Tate snake at the `-1 → 0` seam.**

Instantiates Mathlib's `ShortComplex.ShortExact.δ_eq`
(`Mathlib/Algebra/Homology/HomologySequence.lean`) for the Tate snake
`TateCohomology.map_tateComplexFunctor_shortExact hS` at the negative seam `i = -1`,
`j = 0`. Given a representative cochain `x₃` in degree `-1` of `tateComplex S.X₃` that is a
cocycle (`x₃ ≫ ∂⁻¹ = 0`, i.e. `N_G x₃ = 0`), a lift `x₂` along `g` (`x₂ ≫ g⁻¹ = x₃`), and a
pull-back `x₁` along `f` (`x₁ ≫ f⁰ = x₂ ≫ ∂⁻¹`, i.e. `f a = N_G c`), the abstract connecting
map `TateCohomology.δ hS (-1)` sends the class of `x₃` to the class of `x₁` in the snake's *native*
homology/cycles coordinates — before any transport through `tateCohomologyNegOneIso` /
`tateCohomologyIsoNormQuotient`.

The intermediate lifts `x₂ = c` and `x₁ = a` and the two hypotheses `hx₂`, `hx₁` are exactly
what the concrete negative-seam recipe of this file provides
(`negSeamSection_spec`/`negSeamLift`, `negSeamPullback_spec`, `negSeamNorm_g_eq_zero`); this
lemma is consumed by `finrec-3-2-1-3-1-1-2-1-2` to transport the identity through the
representative isos and discharge `tateCohomologyNegOneIso_comp_tateNegSeamBottom`.

`hx₁'` is the (automatically satisfied) cocycle condition on the pull-back `x₁`: it follows
from `hx₁` and the mono chain map `f`, and is exposed as an explicit argument only to name
the cycle `liftCycles x₁ 1 …`; a caller supplying `hx₁` discharges it trivially. -/
-- blueprint.tex thm:finrec-explicit (δ₃, deg -1 → 0); foundations:tate-les (Thm. 1.12)
theorem tateδ_negOne_δ_eq {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    {A : ModuleCat k}
    (x₃ : A ⟶ (tateComplex S.X₃).X (-1))
    (hx₃ : x₃ ≫ (tateComplex S.X₃).d (-1) 0 = 0)
    (x₂ : A ⟶ (tateComplex S.X₂).X (-1))
    (hx₂ : x₂ ≫ ((tateComplexFunctor k G).map S.g).f (-1) = x₃)
    (x₁ : A ⟶ (tateComplex S.X₁).X 0)
    (hx₁ : x₁ ≫ ((tateComplexFunctor k G).map S.f).f 0
        = x₂ ≫ (tateComplex S.X₂).d (-1) 0)
    (hx₁' : x₁ ≫ (tateComplex S.X₁).d 0 1 = 0) :
    (tateComplex S.X₃).liftCycles x₃ 0 ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₃
        ≫ (tateComplex S.X₃).homologyπ (-1) ≫ TateCohomology.δ hS (-1)
      = (tateComplex S.X₁).liftCycles x₁ 1 ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₁'
          ≫ (tateComplex S.X₁).homologyπ 0 :=
  (TateCohomology.map_tateComplexFunctor_shortExact hS).δ_eq (-1) 0 (by rfl) x₃ hx₃ x₂ hx₂ x₁ hx₁ 1
    ((ComplexShape.up ℤ).next_eq' (by rfl))

attribute [local instance] Fintype.ofFinite in
-- blueprint.tex thm:finrec-explicit (δ₃, deg -1 → 0): source value lemma, liftCycles form.
/-- **Source value lemma, `liftCycles`/`homologyπ` representative form.**
Repackages `tateCohomologyNegOneIsoKerNorm_moduleCatHomologyClass` on the
`liftCycles x₃ 0 _ hx₃ ≫ homologyπ (-1)` representative of the norm-kernel cycle
`x₃ t = (chainsIso₀ A).inv a` (for `a : A.V` with `N_G a = 0`), so that the
assembly can pair the source representative iso with the `liftCycles`-keyed
native connecting map `tateδ_negOne_δ_eq`.  The proof is the *bridge* identifying
the abstract `moduleCatHomologyIso` packaging of the class with the concrete
`liftCycles ≫ homologyπ` packaging: both represent the same cycle `v`, which is
detected by the mono `iCycles`. -/
lemma tateCohomologyNegOneIso_kernelTateToKerNorm_liftCycles (A : Rep k G)
    {A' : ModuleCat k} (a : A.V) (ha : Representation.norm A.ρ a = 0)
    (x₃ : A' ⟶ (tateComplex A).X (-1)) (t : A')
    (hxt : x₃.hom t
      = (show ↑((tateComplex A).X (-1)) from (groupHomology.chainsIso₀ A).inv.hom a))
    (hx₃ : x₃ ≫ (tateComplex A).d (-1) 0 = 0) :
    ((tateCohomologyNegOneIso A).hom ≫ (kernelTateToKerNorm A).hom).hom
        (((tateComplex A).liftCycles x₃ 0 ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₃
            ≫ (tateComplex A).homologyπ (-1)).hom t)
      = ⟨((Rep.coinvariantsMk k G).app A).hom a,
          LinearMap.mem_ker.mpr (by
            apply Subtype.ext
            rw [normCoinvariantsToInvariants_coinvariantsMk]
            exact ha)⟩ := by
  have hmemproof : (Rep.tateNorm A).hom ((groupHomology.chainsIso₀ A).inv.hom a) = 0 := by
    rw [tateNorm_eq', ModuleCat.hom_comp, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.comp_apply,
      ModuleCat.hom_inv_apply, ha, map_zero]
  set cyc : LinearMap.ker ((tateComplex A).sc' (-2) (-1) 0).g.hom :=
    ⟨(groupHomology.chainsIso₀ A).inv.hom a, LinearMap.mem_ker.mpr hmemproof⟩ with hcycdef
  -- The bridge: the `liftCycles` cycle equals the abstract cycle of the class.
  have hcyc :
      ((tateComplex A).liftCycles x₃ 0 ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₃).hom t
        = ((tateComplex A).cyclesIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom
            (((tateComplex A).sc' (-2) (-1) 0).moduleCatCyclesIso.inv.hom cyc) := by
    have hmono : Function.Injective ((tateComplex A).iCycles (-1)).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    apply hmono
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.liftCycles_i, hxt,
      ← LinearMap.comp_apply ((tateComplex A).iCycles (-1)).hom, ← ModuleCat.hom_comp,
      HomologicalComplex.cyclesIsoSc'_inv_iCycles]
    -- Default-level closer (upstream seam, see the `::upstream::` annotation): `cyc : ↥ker` is
    -- read as an element of `moduleCatLeftHomologyData.K`, a Mathlib plain-def unfolding.
    exact (ShortComplex.moduleCatCyclesIso_inv_iCycles_apply _ cyc).symm
  -- Rewrite the `liftCycles ≫ homologyπ` representative into the abstract class form.
  have hclass :
      ((tateComplex A).liftCycles x₃ 0 ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₃
          ≫ (tateComplex A).homologyπ (-1)).hom t
        = ((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom
            (((tateComplex A).sc' (-2) (-1) 0).moduleCatHomologyIso.inv.hom
              (Submodule.Quotient.mk cyc)) := by
    rw [ModuleCat.comp_apply, hcyc,
      ← ModuleCat.comp_apply ((tateComplex A).cyclesIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv
        ((tateComplex A).homologyπ (-1)),
      ← HomologicalComplex.π_homologyIsoSc'_inv, ModuleCat.comp_apply]
    congr 1
  rw [hclass]
  exact tateCohomologyNegOneIsoKerNorm_moduleCatHomologyClass A a ha

attribute [local instance] Fintype.ofFinite in
set_option backward.isDefEq.respectTransparency false in
/-- **Commuting-square lemma for `TateCohomology.δ (-1)` at the negative seam.**

The Tate connecting map `TateCohomology.δ hS (-1) : Ĥ⁻¹(S.X₃) ⟶ Ĥ⁰(S.X₁)`, read through the
representative isomorphisms `tateCohomologyNegOneIso S.X₃`
(`Ĥ⁻¹ ≅ kernel (tateH0Norm S.X₃) = ₙA/I_G A`) on the source and
`tateCohomologyIsoNormQuotient S.X₁` (`Ĥ⁰ ≅ cokernel (tateH0Norm S.X₁) = Aᴳ/N_G A`)
on the target, is the concrete negative-seam bottom map `tateNegSeamBottom hS`
built directly from the `δ₃` diagram chase (section of `S.g` → lift → seam
`∂⁰ = N_G` → pull back along `S.f` → class).

This is the negative-seam companion of `cokernelπ_comp_tateδ_zero`: it intertwines
the abstract snake connecting map (the definition of `TateCohomology.δ`, coming from
`TateCohomology.map_tateComplexFunctor_shortExact hS`) with the concrete recipe
of `finrec-3-2-1-3-1-1-1`, and unblocks the `δ₃` clause of `finrec-3-2-1-3`.

The substantive proof identifies the snake connecting map with the concrete
recipe: it represents a class by the `liftCycles`/`homologyπ` generator of an
explicit norm-kernel cycle, reads the left-hand `tateNegSeamBottom` value through
the source bridge lemma `tateCohomologyNegOneIso_kernelTateToKerNorm_liftCycles`,
computes `TateCohomology.δ` in native coordinates via `tateδ_negOne_δ_eq` and reads the
right-hand value through `tateCohomologyIsoNormQuotient_hom_liftCycles`, and
finally reconciles the two cokernel classes via the diagram-chase well-definedness
lemmas `negSeam_pullback_diff_mem_norm_range` and `negSeam_cokernel_pi_norm_range`.
(finrec-3-2-1-3-1-1-2-2.) -/
-- blueprint.tex thm:finrec-explicit (δ₃, deg -1 → 0); foundations:tate-les (Thm. 1.12)
-- Length (~190 lines): necessary in substance — it is the whole δ₃ chase (generator cochain,
-- lift, seam norm, pull-back, two cokernel classes). Extracted so far: `repHom_norm_apply`
-- and `negSeam_mem_invariants_of_f_eq_norm` (shared with the recipe lemmas above), plus the
-- earlier `tateδ_negOne_δ_eq` / `_liftCycles` / `tateCohomologyIsoNormQuotient_hom_liftCycles`.
-- The remaining blocks (`hx₂`, `hx₁'`, `hx₁`) are the `(tateComplex _).X n` vs
-- `(inhomogeneous(Co)chains _).X m` naturality squares: extracting them would give each its
-- own copy of the upstream `respectTransparency` seam, so they stay here under the one flag.
-- The strategy is not circular and the constructions are not at fault (the friction is the
-- Mathlib `CochainComplex.ConnectData` spelling, see `dashboard/annotations.json`).
theorem tateCohomologyNegOneIso_comp_tateNegSeamBottom
    {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (tateCohomologyNegOneIso S.X₃).hom ≫ tateNegSeamBottom hS
      = TateCohomology.δ hS (-1) ≫ (tateCohomologyIsoNormQuotient S.X₁).hom := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun z => ?_
  -- Represent `z` by a cycle `c` in degree `-1`.
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((tateComplex S.X₃).homologyπ (-1))).1 inferInstance z
  -- The underlying cycle vector `v` and its image `a` in `S.X₃.V`.
  set v : (tateComplex S.X₃).X (-1) := ((tateComplex S.X₃).iCycles (-1)).hom c with hv
  set a : S.X₃.V := (groupHomology.chainsIso₀ S.X₃).hom.hom v with ha_def
  -- `v` is a cycle: `∂⁻¹ v = 0`, i.e. `N_G a = 0`.
  have hvd : ((tateComplex S.X₃).d (-1) 0).hom v = 0 := by
    rw [hv, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]; simp
  have ha : Representation.norm S.X₃.ρ a = 0 := by
    have h0 : ((groupHomology.chainsIso₀ S.X₃).hom ≫ ModuleCat.ofHom (Representation.norm S.X₃.ρ)
        ≫ (cochainsIso₀ S.X₃).inv).hom v = 0 := by
      rw [← tateNorm_eq']; exact hvd
    have h1 : (cochainsIso₀ S.X₃).inv.hom (Representation.norm S.X₃.ρ a) = 0 := by
      simpa [ha_def, ModuleCat.comp_apply] using h0
    have h2 := congrArg (cochainsIso₀ S.X₃).hom.hom h1
    rwa [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply, map_zero] at h2
  -- The explicit generator cochain `x₃`.
  set x₃ : ModuleCat.of k k ⟶ (tateComplex S.X₃).X (-1) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ v) with hx₃def
  have hx₃1 : x₃.hom (1 : k) = v := by
    rw [hx₃def]; exact LinearMap.toSpanSingleton_apply_one k _ v
  have hxt : x₃.hom (1 : k)
      = (show ↑((tateComplex S.X₃).X (-1)) from (groupHomology.chainsIso₀ S.X₃).inv.hom a) := by
    rw [hx₃1, ha_def, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  have hx₃ : x₃ ≫ (tateComplex S.X₃).d (-1) 0 = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    change ((tateComplex S.X₃).d (-1) 0).hom (x₃.hom (1 : k)) = 0
    rw [hx₃1, hvd]
  -- `z` equals the `liftCycles ≫ homologyπ` representative at `1`.
  have hlc1 : ((tateComplex S.X₃).liftCycles x₃ 0
        ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₃).hom (1 : k) = c := by
    apply (ModuleCat.mono_iff_injective ((tateComplex S.X₃).iCycles (-1))).1 inferInstance
    rw [← ModuleCat.comp_apply, HomologicalComplex.liftCycles_i, hx₃1, hv]
  have hz : ((tateComplex S.X₃).homologyπ (-1)).hom c
      = ((tateComplex S.X₃).liftCycles x₃ 0 ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₃
          ≫ (tateComplex S.X₃).homologyπ (-1)).hom (1 : k) := by
    rw [ModuleCat.comp_apply, hlc1]
  -- The concrete recipe data driven by the section of `S.g` at `a`.
  set c₂ : S.X₂ := negSeamSection hS a with hc₂
  have hgc₂ : S.g.hom c₂ = a := negSeamSection_spec hS a
  -- `S.g (N_G c₂) = 0`.
  have hgNorm : S.g.hom (S.X₂.ρ.norm c₂) = 0 := by
    rw [repHom_norm_apply, hgc₂, ha]
  -- Pull `N_G c₂` back along the mono `S.f`.
  set a₁val : S.X₁ := (negSeam_exact hS hgNorm).choose with ha₁def
  have ha₁spec : S.f.hom a₁val = S.X₂.ρ.norm c₂ := (negSeam_exact hS hgNorm).choose_spec
  have ha₁inv : a₁val ∈ S.X₁.ρ.invariants := negSeam_mem_invariants_of_f_eq_norm hS ha₁spec
  -- The `x₂`, `x₁`, `a₁` data for `tateδ_negOne_δ_eq`.
  set x₂ :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ ((groupHomology.chainsIso₀ S.X₂).inv.hom c₂))
    with hx₂def
  have hx₂1 : x₂.hom (1 : k) = (groupHomology.chainsIso₀ S.X₂).inv.hom c₂ := by
    rw [hx₂def]; exact LinearMap.toSpanSingleton_apply_one k _ _
  have hchain : (groupHomology.chainsIso₀ S.X₂).hom.hom (x₂.hom (1 : k)) = c₂ :=
    (congrArg (groupHomology.chainsIso₀ S.X₂).hom.hom hx₂1).trans (by
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply])
  have hnatg : ((tateComplexFunctor k G).map S.g).f (-1) ≫ (groupHomology.chainsIso₀ S.X₃).hom
      = (groupHomology.chainsIso₀ S.X₂).hom ≫ S.g.toModuleCatHom :=
    groupHomology.chainsMap_f_0_comp_chainsIso₀ (MonoidHom.id G) S.g
  set a₁ : ModuleCat.of k k ⟶ ModuleCat.of k S.X₁.ρ.invariants :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (⟨a₁val, ha₁inv⟩ : S.X₁.ρ.invariants))
    with ha₁mapdef
  have ha₁1 : a₁.hom (1 : k) = (⟨a₁val, ha₁inv⟩ : S.X₁.ρ.invariants) := by
    rw [ha₁mapdef]; exact LinearMap.toSpanSingleton_apply_one k _ _
  set x₁ :=
    a₁ ≫ ModuleCat.ofHom S.X₁.ρ.invariants.subtype ≫ (cochainsIso₀ S.X₁).inv with hx₁def
  -- `hx₂ : x₂ ≫ g = x₃`.
  have hx₂ : x₂ ≫ ((tateComplexFunctor k G).map S.g).f (-1) = x₃ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    apply (ModuleCat.mono_iff_injective (groupHomology.chainsIso₀ S.X₃).hom).1 inferInstance
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    have hL2 : (groupHomology.chainsIso₀ S.X₃).hom.hom
          ((((tateComplexFunctor k G).map S.g).f (-1)).hom (x₂.hom (1 : k))) = a := by
      have hh := congrArg (fun m => (ModuleCat.Hom.hom m) (x₂.hom (1 : k))) hnatg
      refine hh.trans ?_
      change S.g.toModuleCatHom.hom ((groupHomology.chainsIso₀ S.X₂).hom.hom (x₂.hom (1 : k))) = a
      rw [hchain]
      exact hgc₂
    erw [hL2, hx₃1]
  -- `hx₁' : x₁ ≫ ∂⁰ = 0` (invariant cocycle): invariants are killed by `d₀₁`.
  have hsub0 : ModuleCat.ofHom S.X₁.ρ.invariants.subtype ≫ groupCohomology.d₀₁ S.X₁ = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    simp
  have hd01 : (cochainsIso₀ S.X₁).inv ≫ (tateComplex S.X₁).d 0 1
      = groupCohomology.d₀₁ S.X₁ ≫ (cochainsIso₁ S.X₁).inv :=
    groupCohomology.eq_d₀₁_comp_inv S.X₁
  have hx₁' : x₁ ≫ (tateComplex S.X₁).d 0 1 = 0 := by
    rw [hx₁def]
    simp only [Category.assoc]
    rw [hd01, ← Category.assoc (ModuleCat.ofHom S.X₁.ρ.invariants.subtype), hsub0]
    simp
  -- `hx₁ : x₁ ≫ f = x₂ ≫ ∂⁻¹`.  Compared through the mono `cochainsIso₀ S.X₂ .hom`.
  -- The intermediate `chainsIso₀`/`cochainsIso₀`-of-generator values are pinned by `congrArg`
  -- helpers (`hchain`, `hcochain`) to dodge the `tateComplex.X` / `inhomogeneous*.X`
  -- defeq friction under `instances` transparency.
  have ht : (tateComplex S.X₂).d (-1) 0 ≫ (cochainsIso₀ S.X₂).hom
      = (groupHomology.chainsIso₀ S.X₂).hom ≫ ModuleCat.ofHom (Representation.norm S.X₂.ρ) :=
    tateNorm_cochains S.X₂
  have hnatf : ((tateComplexFunctor k G).map S.f).f 0 ≫ (cochainsIso₀ S.X₂).hom
      = (cochainsIso₀ S.X₁).hom ≫ S.f.toModuleCatHom :=
    groupCohomology.cochainsMap_f_0_comp_cochainsIso₀ (MonoidHom.id G) S.f
  have hx₁1v : x₁.hom (1 : k) = (cochainsIso₀ S.X₁).inv.hom a₁val := by
    rw [hx₁def]
    change (cochainsIso₀ S.X₁).inv.hom (S.X₁.ρ.invariants.subtype (a₁.hom (1 : k))) = _
    rw [ha₁1]
    rfl
  have hcochain : (cochainsIso₀ S.X₁).hom.hom (x₁.hom (1 : k)) = a₁val :=
    (congrArg (cochainsIso₀ S.X₁).hom.hom hx₁1v).trans (by
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply])
  have hx₁ : x₁ ≫ ((tateComplexFunctor k G).map S.f).f 0
      = x₂ ≫ (tateComplex S.X₂).d (-1) 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    apply (ModuleCat.mono_iff_injective (cochainsIso₀ S.X₂).hom).1 inferInstance
    -- Left side value.
    have hL : (cochainsIso₀ S.X₂).hom.hom
          ((((tateComplexFunctor k G).map S.f).f 0).hom (x₁.hom (1 : k))) = S.X₂.ρ.norm c₂ := by
      have hh := congrArg (fun m => (ModuleCat.Hom.hom m) (x₁.hom (1 : k))) hnatf
      refine hh.trans ?_
      change S.f.toModuleCatHom.hom ((cochainsIso₀ S.X₁).hom.hom (x₁.hom (1 : k)))
          = S.X₂.ρ.norm c₂
      rw [hcochain]
      exact ha₁spec
    -- Right side value.
    have hR : (cochainsIso₀ S.X₂).hom.hom
          (((tateComplex S.X₂).d (-1) 0).hom (x₂.hom (1 : k))) = S.X₂.ρ.norm c₂ := by
      have hh := congrArg (fun m => (ModuleCat.Hom.hom m) (x₂.hom (1 : k))) ht
      refine hh.trans ?_
      change (Representation.norm S.X₂.ρ)
          ((groupHomology.chainsIso₀ S.X₂).hom.hom (x₂.hom (1 : k))) = S.X₂.ρ.norm c₂
      rw [hchain]
    erw [hL, hR]
  -- === LHS ===
  set ā : LinearMap.ker (normCoinvariantsToInvariants S.X₃).hom :=
    ⟨((Rep.coinvariantsMk k G).app S.X₃).hom a,
      LinearMap.mem_ker.mpr (by apply Subtype.ext; change S.X₃.ρ.norm a = 0; exact ha)⟩ with hā
  have hLHS : ((tateCohomologyNegOneIso S.X₃).hom ≫ tateNegSeamBottom hS).hom
        (((tateComplex S.X₃).homologyπ (-1)).hom c)
      = (cokernel.π (tateH0Norm S.X₁)).hom (negSeamPullbackH0 hS ā) := by
    rw [hz, tateNegSeamBottom]
    simp only [ModuleCat.comp_apply]
    rw [← ModuleCat.comp_apply ((tateCohomologyNegOneIso S.X₃).hom)
        ((kernelTateToKerNorm S.X₃).hom)]
    rw [tateCohomologyNegOneIso_kernelTateToKerNorm_liftCycles S.X₃ a ha x₃ (1 : k) hxt hx₃]
    exact negSeamBottom_hom_apply hS ā
  -- === RHS ===
  have hRHS : (TateCohomology.δ hS (-1) ≫ (tateCohomologyIsoNormQuotient S.X₁).hom).hom
        (((tateComplex S.X₃).homologyπ (-1)).hom c)
      = (cokernel.π (tateH0Norm S.X₁)).hom
          ((groupCohomology.H0Iso S.X₁).inv.hom ⟨a₁val, ha₁inv⟩) := by
    have hmor : (tateComplex S.X₃).liftCycles x₃ 0 ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₃
          ≫ (tateComplex S.X₃).homologyπ (-1) ≫ TateCohomology.δ hS (-1)
            ≫ (tateCohomologyIsoNormQuotient S.X₁).hom
        = a₁ ≫ (groupCohomology.H0Iso S.X₁).inv ≫ cokernel.π (tateH0Norm S.X₁) := by
      rw [reassoc_of% (tateδ_negOne_δ_eq hS x₃ hx₃ x₂ hx₂ x₁ hx₁ hx₁')]
      exact tateCohomologyIsoNormQuotient_hom_liftCycles S.X₁ x₁ a₁ hx₁def hx₁'
    have key := congrArg (fun m => (ModuleCat.Hom.hom m) (1 : k)) hmor
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp,
      LinearMap.comp_apply] at key
    rw [hz, ModuleCat.hom_comp ((tateComplex S.X₃).liftCycles x₃ 0
        ((ComplexShape.up ℤ).next_eq' (by rfl)) hx₃) ((tateComplex S.X₃).homologyπ (-1)),
      LinearMap.comp_apply]
    refine key.trans ?_
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply, ha₁1]
  -- === Reconcile the two cokernel classes ===
  rw [hLHS, hRHS]
  -- The two pull-backs differ by a norm.
  obtain ⟨w, hw⟩ := negSeam_pullback_diff_mem_norm_range hS
    (d₁ := negSeamPullback hS ā - a₁val)
    (c := negSeamLift hS ā.val - c₂)
    (by
      rw [map_sub, negSeamPullback_spec hS ā, ha₁spec, negSeamNorm, map_sub])
    (by
      have hc₂mk : Representation.Coinvariants.mk S.X₃.ρ (S.g.hom c₂) = ā.val := by
        rw [hgc₂, hā]; rfl
      rw [map_sub, map_sub, negSeamLift_g_mk, hc₂mk, sub_self])
  have hmem : (negSeamPullback hS ā - a₁val) ∈ S.X₁.ρ.invariants :=
    sub_mem (negSeamPullback_mem_invariants hS ā) ha₁inv
  have hkey := negSeam_cokernel_pi_norm_range _ hmem hw
  have hpb : negSeamPullbackH0 hS ā = (groupCohomology.H0Iso S.X₁).inv.hom
      ⟨negSeamPullback hS ā, negSeamPullback_mem_invariants hS ā⟩ := by
    rw [negSeamPullbackH0]
  rw [hpb, ← sub_eq_zero, ← map_sub]
  have hcongr : (groupCohomology.H0Iso S.X₁).inv.hom ⟨negSeamPullback hS ā,
        negSeamPullback_mem_invariants hS ā⟩
      - (groupCohomology.H0Iso S.X₁).inv.hom ⟨a₁val, ha₁inv⟩
      = (groupCohomology.H0Iso S.X₁).inv.hom ⟨negSeamPullback hS ā - a₁val, hmem⟩ := by
    rw [← map_sub]; rfl
  rw [hcongr, hkey]

end TateCohomology
