/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateProfiniteSeamZeroDelta

/-!
# Bridge compatibility of the integral degree-`0` seam map `δ⁰` with `tateProfiniteδPSeamZero`

This module records the **bridge-compatibility commuting square** (Route A,
step 2b of the degree-`0` seam exactness `dual-5-1-2-2-2-2-3-1`) relating the
integral `p`-Sylow seam map `tateProfiniteSeamZeroDelta`
(`TateProfiniteSeamZeroDelta.lean`) to the `⊗ ℤ_p` seam map
`tateProfiniteδPSeamZero` (`TateConnecting.lean`) through the degree-`0`
`p`-adic bridge iso `tateProfiniteZeroPSylow_padic_bridge`
(`TateProfiniteZeroPadicBridge.lean`):

```
  p-Sylow(Ĥ⁰(G,S.X₃)) --δ⁰(=tateProfiniteSeamZeroDelta)--> Ĥ¹(G,S.X₁) = tateProfinite S.X₁ 1
      | bridge iso (S.X₃)                                       | ⊗ℤ_p unit (m ↦ 1⊗m)
      v                                                         v
  tateProfinitePadicZero S.X₃ p --tateProfiniteδPSeamZero-->  tateProfinitePadic S.X₁ p 1
```

## Route

Both `δ⁰` and `tateProfiniteδPSeamZero` factor through the *same* fixed-layer
boundary `tateProfiniteδPSeamFixedLayer`; the compatibility reduces to the
**source square** (`tateProfiniteSeamZeroDelta_bridge_sourceSquare`): under the
bridge, the `⊗ ℤ_p` image of the integral layer projection
`tateProfiniteZeroLayerProj S.X₃ U₀` sends `bridge y` to the pure tensor
`1 ⊗ (layerZeroIso.hom (π_{U₀} y))`.

Given the source square, the full square is a mechanical collapse of the
`extendScalars` functoriality and the `⊗ ℤ_p` unit naturality
(`ModuleCat.ExtendScalars.map_tmul`): the `layerZeroIso.hom` / `layerZeroIso.inv`
round-trip cancels (`Iso.hom_inv_id_apply`), leaving exactly the `⊗ ℤ_p` unit
`m ↦ 1 ⊗ m` applied to `δ⁰ y = δfixed (π_{U₀} y)`.

The **downstream-usable corollary** (consumed by `dual-5-1-2-2-2-2-3-1-3`
step 2) is the implication form: `δ⁰ y = 0 ⇒ tateProfiniteδPSeamZero (bridge y) = 0`
(the `⊗ ℤ_p` unit of `0` is `0`).
-- blueprint.tex dual:abstract (ii) Step 3 (degree-0 seam connecting map, bridge compat)
-- blueprint.tex profinite-cohom:tate-les (seam i = 0)
-- blueprint.tex profinite-cohom:topology (ii)
-/

open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace CFT.ProfiniteCohomology

open CFT.ClassFormations CFT.Foundations

section SeamZeroDeltaBridgeCompat

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Generic `p`-adic tensor bridge.** For a `ℤ`-module `M`, the extension of
scalars `(extendScalars(ℤ→ℤ_[p])).obj M = ℤ_[p] ⊗_ℤ M` is additively identified
with `M ⊗_ℤ ℤ_[p]` by swapping the tensor factors (`TensorProduct.comm`) and
transporting the `ℤ_[p]` factor from the `restrictScalars` `Module ℤ` structure to
the plain one (`TensorProduct.congr` with the `ℤ`-linear identity `AddEquiv.refl`).
This is the `M`-general form of `padicZeroTensorBridge`
(`TateProfiniteZeroPadicBridge.lean`, there fixed to `M = A^G`), needed to peel the
tensor-bridge plumbing off the layer-projection third-iso identity. -/
-- blueprint.tex profinite-cohom:topology (ii) (generic `⊗ ℤ_p` tensor bridge)
-- `@[implicit_reducible]`: a transparent wrapper — the composite `TensorProduct.comm` then
-- `TensorProduct.congr (refl) (restrictScalars relabel)`, as for `padicZeroTensorBridge`.
@[implicit_reducible]
noncomputable def padicTensorBridgeGen (M : ModuleCat ℤ) (p : ℕ) [Fact p.Prime] :
    ((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj M) ≃+
      TensorProduct ℤ M ℤ_[p] := by
  letI iT : Module ℤ (TensorProduct ℤ M ℤ_[p]) := TensorProduct.instModule
  letI iTr : Module ℤ (TensorProduct ℤ M
      ((ModuleCat.restrictScalars (Int.castRingHom ℤ_[p])).obj (ModuleCat.of ℤ_[p] ℤ_[p]))) :=
    TensorProduct.instModule
  exact ((TensorProduct.comm ℤ
        ((ModuleCat.restrictScalars (Int.castRingHom ℤ_[p])).obj (ModuleCat.of ℤ_[p] ℤ_[p]))
        M).trans
    (TensorProduct.congr
      (LinearEquiv.refl ℤ M)
      (show ((ModuleCat.restrictScalars (Int.castRingHom ℤ_[p])).obj
              (ModuleCat.of ℤ_[p] ℤ_[p])) ≃ₗ[ℤ] ℤ_[p]
        from AddEquiv.toIntLinearEquiv (AddEquiv.refl ℤ_[p])))).toAddEquiv

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- **Naturality of the generic tensor bridge against a layer/quotient projection.**
For a `ℤ`-linear `φ : A^G ⟶ M`, the `⊗ ℤ_p` image `extendScalars.map φ` corresponds,
under the bridges `padicZeroTensorBridge A p` (source) and `padicTensorBridgeGen M p`
(target), to the base change `rTensor ℤ_[p] φ.hom`. This is the exact same substance
as `padicZeroTensorBridge_naturality`, generalised from `φ = (invariantsFunctor).map f`
to an arbitrary projection (the `tmul` case is again `rfl`); it is the tensor-bridge
plumbing peeled off the layer-projection third-iso identity below. -/
-- blueprint.tex profinite-cohom:topology (ii) (naturality of the generic tensor bridge)
theorem padicTensorBridgeGen_naturality (A : Rep ℤ G)
    (M : ModuleCat ℤ) (φ : (Rep.invariantsFunctor ℤ G).obj A ⟶ M) (p : ℕ) [Fact p.Prime]
    (y : tateProfinitePadicZero A p) :
    padicTensorBridgeGen M p
        ((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map φ y)
      = LinearMap.rTensor ℤ_[p] φ.hom (padicZeroTensorBridge A p y) := by
  induction y using TensorProduct.inductionOn with
  | add x z hx hz =>
    erw [map_add ((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map φ).hom]
    rw [map_add (padicTensorBridgeGen M p)]
    erw [map_add (padicZeroTensorBridge A p) x z]
    rw [hx, hz]
    exact (map_add (LinearMap.rTensor ℤ_[p] φ.hom)
      (padicZeroTensorBridge A p x) (padicZeroTensorBridge A p z)).symm
  | tmul s a =>
    rfl

/-- `padicIntAddEquivAdicCompletion` is the additive equivalence underlying the ring
equivalence `padicIntEquivAdicCompletion`; consumers rewrite with this lemma instead of
unfolding the definition. -/
theorem padicIntAddEquivAdicCompletion_apply (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    padicIntAddEquivAdicCompletion p x = padicIntEquivAdicCompletion p x :=
  rfl

/-- **`Type 0` pure-tensor component.** The `Type 0` `p`-adic bridge
`tensorPadic_equiv_invLim_padic` sends a pure tensor `x ⊗ 1` to the constant family
whose `n`-th component is the class `[x]` in `B ⧸ pⁿB`. Unfolding the four-step
composition: `comm` sends `x ⊗ 1 ↦ 1 ⊗ x`, `congr` sends `1 ⊗ x ↦ (1 : ℤ̂_p) ⊗ x`
(since the ring equiv fixes `1`), `ofTensorProduct` sends `1 ⊗ x ↦ of x`, and
`adicCompletionEquivInvLim` reads off the class `[x]` at each level. -/
private theorem tensorPadic_equiv_invLim_padic_tmul_one_coe
    (B : Type) [AddCommGroup B] [Module.Finite ℤ B] (p : ℕ) [Fact p.Prime]
    (x : B) (n : ℕ) :
    ((tensorPadic_equiv_invLim_padic p (x ⊗ₜ[ℤ] (1 : ℤ_[p]))).1 n)
      = (QuotientAddGroup.mk x : B ⧸ padicRange p B n) := by
  have key : tensorPadic_equiv_invLim_padic p (x ⊗ₜ[ℤ] (1 : ℤ_[p]))
      = adicCompletionEquivInvLim p (AdicCompletion.of (Ideal.span {(p : ℤ)}) B x) := by
    change adicCompletionEquivInvLim p
        (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (Ideal.span {(p : ℤ)}) B
          (TensorProduct.congr (padicIntAddEquivAdicCompletion p).toIntLinearEquiv
            (LinearEquiv.refl ℤ B)
            (TensorProduct.comm ℤ B ℤ_[p] (x ⊗ₜ[ℤ] (1 : ℤ_[p]))))) = _
    congr 1
    rw [TensorProduct.comm_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_apply,
      AdicCompletion.ofTensorProduct_tmul, AddEquiv.coe_toIntLinearEquiv,
      padicIntAddEquivAdicCompletion_apply, map_one, one_smul]
  rw [key, adicCompletionEquivInvLim_coe, AdicCompletion.of_apply]
  exact qm_mk _ x

-- BUMP: `Module.Finite.shrink` (at `Shrink.instModule`) vs the statement's
-- `AddCommGroup.toIntModule (Shrink M)` instance path is `default`-defeq only (A.1).
set_option backward.isDefEq.respectTransparency.types false in
/-- **Pure-tensor component of the universe-general `p`-adic bridge.** For a
finitely generated abelian group `M` and `m : M`, the bridge
`tensorPadic_equiv_invLim_padic'` sends the pure tensor `m ⊗ 1` to the *constant*
compatible family whose `n`-th component (in `M ⧸ pⁿM`) is the class `[m]`. This
is the `s = 1` case of the general behaviour of the bridge on `m ⊗ s`; a small,
reusable computation on the `AdicCompletion` model underlying
`tensorPadic_equiv_invLim_padic'`. -/
-- blueprint.tex profinite-cohom:norm-padic-cofinal (pure-tensor value of `B ⊗ ℤ_p`)
theorem tensorPadic_equiv_invLim_padic'_tmul_one_coe
    (M : Type) [AddCommGroup M] [Module.Finite ℤ M] (p : ℕ) [Fact p.Prime]
    (m : M) (n : ℕ) :
    ((tensorPadic_equiv_invLim_padic' p (m ⊗ₜ[ℤ] (1 : ℤ_[p]))).1 n)
      = (QuotientAddGroup.mk m : M ⧸ padicRange p M n) := by
  have : Small.{0} M := Module.Finite.small ℤ M
  rw [tensorPadic_equiv_invLim_padic'_coe]
  rw [show (TensorProduct.congr (Shrink.linearEquiv ℤ M).symm (LinearEquiv.refl ℤ ℤ_[p])
        (m ⊗ₜ[ℤ] (1 : ℤ_[p])))
        = ((Shrink.linearEquiv ℤ M).symm m) ⊗ₜ[ℤ] (1 : ℤ_[p]) from by
      rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply]; rfl]
  rw [tensorPadic_equiv_invLim_padic_tmul_one_coe]
  change (QuotientAddGroup.mk ((Shrink.linearEquiv ℤ M) ((Shrink.linearEquiv ℤ M).symm m))
      : M ⧸ padicRange p M n) = QuotientAddGroup.mk m
  rw [LinearEquiv.apply_symm_apply]

/-- Post-composing `LinearMap.rTensor _ φ` with the transport
`TensorProduct.congr e (LinearEquiv.refl ℤ ℤ_[p])` is base change along `φ ∘ₗ e`.
Used to fold the `Module ℤ`-transport internal to `tateProfiniteZero_padic_addEquiv`
into the layer projection, so the base-change naturality of the bridge applies over
the `AddCommGroup.toIntModule` structure it forces on the source. -/
theorem rTensor_congr_refl_comp {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Module ℤ X] [Module ℤ Y] [Module ℤ Z] (p : ℕ) [Fact p.Prime]
    (e : X ≃ₗ[ℤ] Y) (φ : Y →ₗ[ℤ] Z) (y : X ⊗[ℤ] ℤ_[p]) :
    LinearMap.rTensor ℤ_[p] φ ((TensorProduct.congr e (LinearEquiv.refl ℤ ℤ_[p])) y)
      = LinearMap.rTensor ℤ_[p] (φ ∘ₗ e.toLinearMap) y := by
  induction y using TensorProduct.inductionOn with
  | tmul a s =>
    simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
  | add u v hu hv => simp only [map_add, hu, hv]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] in
/-- `A^G` is a finitely generated `ℤ`-module for the `AddCommGroup.toIntModule` structure that
`normPadicCofinalEquiv` and the base-change naturality of the `p`-adic bridge use on it: it is a
submodule of the Noetherian `A.V`, transported along the identity from the `Submodule.module`
copy. -/
theorem invariants_moduleFinite_toIntModule (A : Rep ℤ G) [Module.Finite ℤ A] :
    @Module.Finite ℤ ↥A.ρ.invariants _ _ (AddCommGroup.toIntModule _) := by
  have hnoeth : IsNoetherian ℤ A.V := isNoetherian_of_isNoetherianRing_of_finite ℤ A.V
  exact @Module.Finite.equiv ℤ (↥A.ρ.invariants) (↥A.ρ.invariants) _ _
    A.ρ.invariants.module _ (AddCommGroup.toIntModule _)
    (Module.Finite.iff_fg.mpr (hnoeth.noetherian _))
    (@AddEquiv.toIntLinearEquiv (↥A.ρ.invariants) (↥A.ρ.invariants) _ _
      A.ρ.invariants.module (AddCommGroup.toIntModule _) (AddEquiv.refl (↥A.ρ.invariants)))

/-- Membership in `invLimPrimary B_ p` is the transition-compatibility of the components;
consumers rewrite with this lemma instead of unfolding the definition. -/
theorem mem_invLimPrimary_iff {B : Type*} [AddCommGroup B] {Λ : Type*}
    (B_ : Λ → AddSubgroup B) (p : ℕ) (g : ∀ l, ↥(AddCommGroup.primaryComponent (B ⧸ B_ l) p)) :
    g ∈ invLimPrimary B_ p ↔ ∀ l m (h : B_ l ≤ B_ m),
      QuotientAddGroup.map (B_ l) (B_ m) (AddMonoidHom.id B)
        (by rw [AddSubgroup.comap_id]; exact h) (g l : B ⧸ B_ l) = (g m : B ⧸ B_ m) :=
  Iff.rfl

/-- **Layer-component residual of `tateProfiniteZero_padic_addEquiv`.** After
peeling the `tensorPadic` bridge off the finite target `(A^G/B_{U₀}) ⊗ ℤ_p` by
injectivity, the `n`-th component of the bridge value of
`rTensor (layerProj U₀) (tateProfiniteZero_padic_addEquiv A g)` equals the class
`[g U₀]` of the `U₀`-layer coordinate in `(A^G/B_{U₀}) ⧸ pⁿ`.

This is the genuinely smaller (per-index `n`, choice-witnessed) core of the
layer-component identity: peel `rTensor φ` (`φ = layerProj U₀`) through the
existing base-change naturality of the bridge
(`tensorPadic_equiv_invLim_padic'_naturality_coe`), then evaluate the componentwise
value of the cofinal equiv `normPadicCofinalEquiv` (its three factors
`invLimPrimary_equiv_invLim_ker` / `invLimEquivOfCofinal` /
`tensorPadic_equiv_invLim_padic'`) specialised to the single layer coordinate
`U₀`, together with the `Subsingleton`-equal `Module ℤ` transport internal to
`tateProfiniteZero_padic_addEquiv`. -/
-- blueprint.tex profinite-cohom:norm-padic-cofinal (componentwise evaluation of the cofinal equiv)
theorem tateProfiniteZero_padic_addEquiv_layerComponent_evalAux
    (A : Rep ℤ G) [Module.Finite ℤ A]
    (hd : IsDiscrete A) (p : ℕ) [Fact p.Prime]
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (U₀ : OpenNormalSubgroup G)
    [Finite ↥(tateProfiniteZeroLayer A U₀)]
    (g : ↥(invLimPrimary (normFiltration A) p)) (n : ℕ) :
    ((tensorPadic_equiv_invLim_padic' p
        (LinearMap.rTensor ℤ_[p] (tateProfiniteZeroLayerProj A U₀).hom
          (tateProfiniteZero_padic_addEquiv A hd p hG g))).1 n)
      = QuotientAddGroup.mk
          (↑(g.val U₀) : ↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A U₀) := by
  classical
  have hBfin := invariants_moduleFinite_toIntModule A
  have hfin := finite_invariants_quot_normFiltration A
  let iL : Module ℤ ↥(tateProfiniteZeroLayer A U₀) := (tateProfiniteZeroLayer A U₀).isModule
  have hLmod : Module.Finite ℤ ↥(tateProfiniteZeroLayer A U₀) := Module.Finite.of_finite
  -- Downward directedness of the norm filtration, and its cofinality in the `p`-adic one.
  have hdir : ∀ V U : OpenNormalSubgroup G,
      ∃ W : OpenNormalSubgroup G,
        normFiltration A W ≤ normFiltration A V ∧ normFiltration A W ≤ normFiltration A U :=
    fun V U => ⟨V ⊓ U, normFiltration_mono A inf_le_left, normFiltration_mono A inf_le_right⟩
  have hcof := exists_normFiltration_le_smulRange A hd p hG
  rw [tateProfiniteZero_padic_addEquiv_apply A hd p hG hfin hdir hcof,
    normPadicCofinalEquiv_apply p _ hfin hdir hcof hdir (kerPrimary_directed _ p hdir)
      (smulRange_pow_directed p) (smulRange_pow_le_kerPrimary _ p)
      (kerPrimary_le_smulRange_pow _ p hcof)]
  erw [rTensor_congr_refl_comp p _ (tateProfiniteZeroLayerProj A U₀).hom]
  refine (tensorPadic_equiv_invLim_padic'_naturality_coe p _ _ n).trans ?_
  rw [AddEquiv.apply_symm_apply]
  -- Reduced (peeled) goal:
  --   `QuotientAddGroup.map (padicRange p A^G n) (padicRange p L n) (mk'_{B_{U₀}} ∘ₗ e_{A^G}) _
  --      ((invLimEquivOfCofinal (kerPrimary (normFiltration A) p) (p-adic filtration) …
  --        (invLimPrimary_equiv_invLim_ker (normFiltration A) p … g)).1 n)`
  --     `= QuotientAddGroup.mk (↑(g.val U₀))`.
  -- The `rTensor φ` on the layer side has been peeled through the base-change naturality
  -- of the bridge; what remains is the componentwise evaluation of the cofinal equiv at
  -- the single index `n` (choosing a cofinality witness `k` with
  -- `kerPrimary … k ≤ pⁿ·A^G` and `normFiltration A k ≤ normFiltration A U₀`) together with the
  -- coset identity `[a]_{B_{U₀}} ≡ ↑(g.val U₀)  (mod pⁿ·L)`.
  -- === Step 3: cofinality witness `k` dominating `U₀` with `K_ k ≤ pⁿ·A^G` ===
  -- `K_l ≤ pⁿ·A^G` for some `l` (`kerPrimary_le_smulRange_pow`, fed by the cofinality of the
  -- norm filtration), then pass to `k = l ⊓ U₀`, which also dominates `U₀`.
  have := hfin
  obtain ⟨l, hl⟩ := kerPrimary_le_smulRange_pow (normFiltration A) p
    (exists_normFiltration_le_smulRange A hd p hG) n
  set k : OpenNormalSubgroup G := l ⊓ U₀ with hk_def
  have hBk_U0 : normFiltration A k ≤ normFiltration A U₀ := normFiltration_mono A inf_le_right
  have hK_pad : kerPrimary (normFiltration A) p k
      ≤ AddMonoidHom.range ((smulAddHom ℤ (↥A.ρ.invariants)) ((p : ℤ) ^ n)) :=
    (kerPrimary_mono (normFiltration A) p (normFiltration_mono A inf_le_left)).trans hl
  -- === Step 4: evaluate the cofinal-equiv component at witness `k`, then close ===
  rw [invLimEquivOfCofinal_apply_coe (kerPrimary (normFiltration A) p)
      (fun m => ((smulAddHom ℤ (↥A.ρ.invariants)) ((p : ℤ) ^ m)).range)
      _ _ _ _ _ n k hK_pad]
  -- The `k`-component of `invLimPrimary_equiv_invLim_ker` is `(kerPrimaryQuotEquiv …).symm (g k)`.
  rw [invLimPrimary_equiv_invLim_ker_apply_coe]
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective
    ((kerPrimaryQuotEquiv (normFiltration A) p k).symm (g.val k))
  rw [← ha, qm_mk]
  -- The outer `QuotientAddGroup.map … ↑a` is definitionally the class of the applied
  -- layer map `(layerProj ∘ e) a = [a]_{B_{U₀}}`; rephrase the goal as a coset equality
  -- in `(A^G/B_{U₀}) ⧸ pⁿ·(A^G/B_{U₀})`.
  change (QuotientAddGroup.mk (QuotientAddGroup.mk a : ↥A.ρ.invariants ⧸ normFiltration A U₀)
        : (↥A.ρ.invariants ⧸ normFiltration A U₀)
            ⧸ padicRange p (↥A.ρ.invariants ⧸ normFiltration A U₀) n)
      = QuotientAddGroup.mk ↑(g.val U₀)
  rw [QuotientAddGroup.eq_iff_sub_mem]
  -- `[a]_{B_k}` maps under `kerPrimaryQuotEquiv` to `g k`, so its `p`-primary
  -- projection coincides with `g k` in `B ⧸ B_k`.
  have hgk : kerPrimaryQuotEquiv (normFiltration A) p k (QuotientAddGroup.mk a) = g.val k := by
    rw [ha]; exact (kerPrimaryQuotEquiv (normFiltration A) p k).apply_symm_apply (g.val k)
  have hproj : (↑(primaryProj (↥A.ρ.invariants ⧸ normFiltration A k) p (QuotientAddGroup.mk a)) :
        ↥A.ρ.invariants ⧸ normFiltration A k) = ↑(g.val k) := by
    rw [← hgk]; rfl
  -- `w := [a]_{B_k} − primaryProj([a]_{B_k})` lies in `ker primaryProj ⊆ pⁿ·(A^G/B_k)`.
  have hwker : primaryProj (↥A.ρ.invariants ⧸ normFiltration A k) p
        ((QuotientAddGroup.mk a : ↥A.ρ.invariants ⧸ normFiltration A k)
          - ↑(primaryProj (↥A.ρ.invariants ⧸ normFiltration A k) p (QuotientAddGroup.mk a)))
      = 0 := by
    rw [map_sub, primaryProj_retraction, sub_self]
  have hw : (QuotientAddGroup.mk a : ↥A.ρ.invariants ⧸ normFiltration A k)
        - ↑(primaryProj (↥A.ρ.invariants ⧸ normFiltration A k) p (QuotientAddGroup.mk a))
      ∈ padicRange p (↥A.ρ.invariants ⧸ normFiltration A k) n :=
    primaryProj_ker_le _ p n (AddMonoidHom.mem_ker.2 hwker)
  -- The transition `qm (B_k ≤ B_{U₀})` carries `w` to `[a]_{B_{U₀}} − ↑(g U₀)`.
  have hqmw : qm hBk_U0
        ((QuotientAddGroup.mk a : ↥A.ρ.invariants ⧸ normFiltration A k)
          - ↑(primaryProj (↥A.ρ.invariants ⧸ normFiltration A k) p (QuotientAddGroup.mk a)))
      = (QuotientAddGroup.mk a : ↥A.ρ.invariants ⧸ normFiltration A U₀) - ↑(g.val U₀) := by
    rw [map_sub, qm_mk]
    congr 1
    rw [hproj]
    exact (mem_invLimPrimary_iff _ p g.1).1 g.2 k U₀ hBk_U0
  rw [← hqmw]
  have hmem := padicRange_le_comap p (qm hBk_U0) n hw
  rwa [AddSubgroup.mem_comap] at hmem

/-- **Layer component of `tateProfiniteZero_padic_addEquiv`.** The degree-`0`
`p`-adic equiv `A^G ⊗ ℤ_p ≅ varprojlim (A^G/N_{G/V}A^V)(p)` intertwines the
`U₀`-layer projection with the `⊗ ℤ_p` image of the integral layer projection: for
a compatible primary family `g`, the base change `rTensor ℤ_[p] (layerProj U₀).hom`
applied to `tateProfiniteZero_padic_addEquiv A g` extracts exactly the pure tensor
`(g U₀) ⊗ 1` — the `U₀`-component of `g` embedded in `(A^G/B_{U₀}) ⊗ ℤ_p`.

**Machine-checked reduction.** Since the target `(A^G/B_{U₀}) ⊗ ℤ_p` is finite
(`B_{U₀}` is finite index), the universe-general bridge
`tensorPadic_equiv_invLim_padic'` is an injective `≃+` onto `varprojlim (L/pⁿL)`;
by injectivity and componentwise (`Subtype.ext`/`funext`) it suffices to compare
components. The RHS pure tensor `(g U₀) ⊗ 1` maps to the constant class `[g U₀]`
(`tensorPadic_equiv_invLim_padic'_tmul_one_coe`); the LHS `rTensor φ` is peeled by
the existing base-change naturality of the bridge
(`tensorPadic_equiv_invLim_padic'_naturality_coe`, `φ = layerProj U₀`) to the
induced quotient map, whose value is discharged by
`tateProfiniteZero_padic_addEquiv_layerComponent_evalAux`. -/
-- blueprint.tex profinite-cohom:topology (ii) (layer-component of Ĥ⁰(G,A)(p) ≅ A^G ⊗ ℤ_p)
-- blueprint.tex profinite-cohom:norm-padic-cofinal
theorem tateProfiniteZero_padic_addEquiv_layerComponent
    (A : Rep ℤ G) [Module.Finite ℤ A] (hd : IsDiscrete A) (p : ℕ) [Fact p.Prime]
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (U₀ : OpenNormalSubgroup G)
    (g : ↥(invLimPrimary (normFiltration A) p)) :
    LinearMap.rTensor ℤ_[p] (tateProfiniteZeroLayerProj A U₀).hom
        (tateProfiniteZero_padic_addEquiv A hd p hG g)
      = (↑(g.val U₀) : ↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A U₀)
          ⊗ₜ[ℤ] (1 : ℤ_[p]) := by
  have hXfin : Module.Finite ℤ ↥((Rep.invariantsFunctor ℤ G).obj A) :=
    invariantsFunctor_moduleFinite A
  -- Pin the `Module ℤ` structure on the finite layer `L = A^G / B_{U₀}` to the
  -- `ModuleCat` instance `.isModule` (the one carried by `rTensor (layerProj).hom`),
  -- so every `tensorPadic_equiv_invLim_padic'`/naturality synthesis on `L` uses the
  -- SAME instance and the tensor carriers unify (default synthesis would pick the
  -- `Subsingleton`-equal `AddCommGroup.toIntModule`, creating a diamond).
  let iL : Module ℤ ↥(tateProfiniteZeroLayer A U₀) :=
    (tateProfiniteZeroLayer A U₀).isModule
  have hLfin : Finite ↥(tateProfiniteZeroLayer A U₀) := by
    have := finite_tateProfiniteLayer A U₀ 0
    exact Finite.of_equiv _ (tateProfiniteLayerZeroIso A U₀).toLinearEquiv.toEquiv
  -- Apply the (injective) universe-general bridge `tensorPadic_equiv_invLim_padic'`
  -- to both sides. The equiv is written *applied* to each side so its `Module ℤ`
  -- instance on `L` is driven by the argument type (`.isModule`), not by default TC.
  refine (tensorPadic_equiv_invLim_padic' p).injective
    (a₁ := LinearMap.rTensor ℤ_[p] (tateProfiniteZeroLayerProj A U₀).hom
        (tateProfiniteZero_padic_addEquiv A hd p hG g))
    (a₂ := (↑(g.val U₀) : ↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A U₀)
        ⊗ₜ[ℤ] (1 : ℤ_[p])) ?_
  apply Subtype.ext
  funext n
  -- RHS: the pure tensor `(g U₀) ⊗ 1 ↦ [g U₀]` (`tensorPadic'` on the finite layer).
  rw [tensorPadic_equiv_invLim_padic'_tmul_one_coe
      (↥(tateProfiniteZeroLayer A U₀)) p
      (↑(g.val U₀) : ↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A U₀) n]
  -- LHS: the layer-component residual.
  exact tateProfiniteZero_padic_addEquiv_layerComponent_evalAux A hd p hG U₀ g n

/-- **Residual layer-component of the degree-`0` `p`-adic third iso.** Under the
third iso `tateProfinitePadicZero_invLimPrimary_addEquiv A` of the degree-`0`
`p`-adic bridge, the `⊗ ℤ_p` image of the integral layer projection
`tateProfiniteZeroLayerProj A U₀` sends the inverse image `padicEquiv.symm g` of a
compatible primary family `g : invLimPrimary (normFiltration A) p` to the pure
tensor `1 ⊗ (g U₀)`, i.e. it extracts exactly the `U₀`-layer component of `g`.

This is the `U₀`-component naturality of the third iso against the profinite-limit
projection `invLimEval U₀` — the deep residual obligation of the source square,
involving the cofinal-filtration machinery `normPadicCofinalEquiv`
(`invLimPrimary_equiv_invLim_ker` / `invLimEquivOfCofinal` /
`tensorPadic_equiv_invLim_padic'`). It is the same substance as the factor-3 square
`dual-5-1-2-2-2-2-3-1-1-1-4` (base-change naturality of
`tateProfinitePadicZero_invLimPrimary_addEquiv`), specialised to the single-layer
projection instead of a coefficient map `f : A ⟶ B`. -/
-- blueprint.tex profinite-cohom:topology (ii) (third-iso layer-component naturality)
-- blueprint.tex dual:abstract (ii) Step 3 (degree-0 seam, bridge compat, source square residual)
theorem tateProfinitePadicZero_invLimPrimary_addEquiv_symm_layerProj
    (A : Rep ℤ G) [Module.Finite ℤ A] (hd : IsDiscrete A) (p : ℕ) [Fact p.Prime]
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (U₀ : OpenNormalSubgroup G)
    (g : ↥(invLimPrimary (normFiltration A) p)) :
    ((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
        (tateProfiniteZeroLayerProj A U₀))
        ((tateProfinitePadicZero_invLimPrimary_addEquiv A hd p hG).symm g)
      = (1 : ℤ_[p]) ⊗ₜ[ℤ, Int.castRingHom ℤ_[p]]
          (↑(g.val U₀) : ↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A U₀) := by
  -- Unfold the third iso to the tensor-bridge composite: `padicEquiv.symm g`
  -- is `padicZeroTensorBridge.symm (tateProfiniteZero_padic_addEquiv g)`.
  rw [tateProfinitePadicZero_invLimPrimary_addEquiv_eq (A := A) (p := p) (hd := hd) (hG := hG),
    AddEquiv.symm_trans_apply, AddEquiv.symm_symm]
  -- Peel the tensor-bridge plumbing via the generic-bridge naturality, expressing the
  -- layer projection of `padicEquiv.symm g` through `padicTensorBridgeGen.symm` and
  -- `rTensor (layerProj)`.
  have hglue : ((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
        (tateProfiniteZeroLayerProj A U₀))
        ((padicZeroTensorBridge A p).symm
          (tateProfiniteZero_padic_addEquiv A hd p hG g))
      = (padicTensorBridgeGen (tateProfiniteZeroLayer A U₀) p).symm
          (LinearMap.rTensor ℤ_[p] (tateProfiniteZeroLayerProj A U₀).hom
            (tateProfiniteZero_padic_addEquiv A hd p hG g)) := by
    rw [AddEquiv.eq_symm_apply, padicTensorBridgeGen_naturality A (tateProfiniteZeroLayer A U₀)
      (tateProfiniteZeroLayerProj A U₀) p
      ((padicZeroTensorBridge A p).symm (tateProfiniteZero_padic_addEquiv A hd p hG g)),
      AddEquiv.apply_symm_apply]
  rw [hglue, tateProfiniteZero_padic_addEquiv_layerComponent A hd p hG U₀ g]
  -- The bridge inverse on the pure tensor `(g U₀) ⊗ 1` swaps back to `1 ⊗ (g U₀)`.
  rfl

/-- **Source square of the bridge compatibility.** Under the degree-`0` `p`-adic
bridge `tateProfiniteZeroPSylow_padic_bridge S.X₃`, the `⊗ ℤ_p` image of the
integral layer projection `tateProfiniteZeroLayerProj S.X₃ U₀` sends `bridge y`
to the pure tensor `1 ⊗ (layerZeroIso.hom (π_{U₀} y))`.

This is a naturality identity of the bridge's third iso
(`tateProfinitePadicZero_invLimPrimary_addEquiv` / `tateProfiniteZero_padic_iso`)
against the profinite limit projection `invLimEval U₀`
(`tateProfiniteπ_layerZeroIso_hom_apply`, `TateProfiniteZeroInvLim.lean`) — the
same substance as the `q_*`-naturality square `dual-5-1-2-2-2-2-3-1-1-1`. It is
the residual obligation of the bridge-compatibility reduction; the surrounding
`extendScalars` collapse is discharged in
`tateProfiniteSeamZeroDelta_bridge_square` below. -/
-- blueprint.tex profinite-cohom:topology (ii) (source square: bridge vs layer projection)
-- blueprint.tex dual:abstract (ii) Step 3 (degree-0 seam, bridge compat, source square)
theorem tateProfiniteSeamZeroDelta_bridge_sourceSquare (S : ShortComplex (Rep ℤ G))
    (U₀ : OpenNormalSubgroup G) (p : ℕ) [Fact p.Prime]
    [Module.Finite ℤ S.X₃] (hd₃ : IsDiscrete S.X₃)
    (hp : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (y : ↥(abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0))) :
    ((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
        (tateProfiniteZeroLayerProj S.X₃ U₀))
        (tateProfiniteZeroPSylow_padic_bridge S.X₃ hd₃ p hp y)
      = (1 : ℤ_[p]) ⊗ₜ[ℤ, Int.castRingHom ℤ_[p]]
          ((tateProfiniteLayerZeroIso S.X₃ U₀).hom
            ((tateProfiniteπ (A := S.X₃) 0 (le_refl (0 : ℤ)) U₀)
              (y : ↥(tateProfinite S.X₃ 0)))) := by
  -- Finiteness of the norm-filtration layers (as in the bridge definition), needed to
  -- typecheck the third-iso `padicEquiv` while unfolding the bridge.
  have hfin : ∀ l : OpenNormalSubgroup G,
      Finite (↥(@Representation.invariants ℤ _ ↑S.X₃ _ _ _ S.X₃.hV2 S.X₃.ρ) ⧸
        normFiltration S.X₃ l) := by
    intro V
    have := finite_tateProfiniteLayer S.X₃ V 0
    exact Finite.of_equiv _ (tateProfiniteLayerZeroIso S.X₃ V).toLinearEquiv.toEquiv
  -- Extract exactly the `U₀`-layer via the residual third-iso component lemma, then
  -- identify that component with `layerZeroIso.hom (π_{U₀} y)` via
  -- `tateProfiniteπ_layerZeroIso_hom_apply`.
  have hby := tateProfiniteZeroPSylow_padic_bridge_apply S.X₃ hd₃ p hp y
  rw [hby, tateProfinitePadicZero_invLimPrimary_addEquiv_symm_layerProj S.X₃ hd₃ p hp U₀,
    tateProfiniteπ_layerZeroIso_hom_apply]
  simp only [invLimEval_apply]
  -- Both sides are now `1 ⊗ (U₀-component of the invLim image of y)`, defeq via the
  -- unfoldings of `abelianProfinitePSylow_congr` / `invLimPSylow_addEquiv_invLimPrimary`
  -- / `invLimEval`.
  rfl

/-- **The bridge-compatibility commuting square** relating `δ⁰`
(`tateProfiniteSeamZeroDelta`) on the profinite `p`-Sylow to the `⊗ ℤ_p` seam
map `tateProfiniteδPSeamZero` through the degree-`0` `p`-adic bridge iso.

For `y` in the `p`-Sylow of `Ĥ⁰(G, S.X₃)`,

    tateProfiniteδPSeamZero (bridge y) = 1 ⊗ (δ⁰ y)

where the RHS is the `extendScalars` unit `m ↦ 1 ⊗ m` of the integral seam value
`tateProfiniteSeamZeroDelta … y ∈ tateProfinite S.X₁ 1`. Reduces to the source
square `tateProfiniteSeamZeroDelta_bridge_sourceSquare` by an `extendScalars`
functoriality collapse: both maps share the fixed-layer boundary
`tateProfiniteδPSeamFixedLayer`, so the `layerZeroIso` round-trip cancels
(`Iso.hom_inv_id_apply`) and `ModuleCat.ExtendScalars.map_tmul` pushes the seam
value through the `⊗ ℤ_p` unit. -/
-- blueprint.tex dual:abstract (ii) Step 3 (degree-0 seam connecting map, bridge compat)
-- blueprint.tex profinite-cohom:tate-les (seam i = 0)
theorem tateProfiniteSeamZeroDelta_bridge_square (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    [Module.Finite ℤ S.X₃] (hd₃ : IsDiscrete S.X₃)
    (hp : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (y : ↥(abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0))) :
    (tateProfiniteδPSeamZero S hS U₀ h₁ h₂ h₃ p)
        (tateProfiniteZeroPSylow_padic_bridge S.X₃ hd₃ p hp y)
      = (1 : ℤ_[p]) ⊗ₜ[ℤ, Int.castRingHom ℤ_[p]]
          (tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p y : ↥(tateProfinite S.X₁ 1)) := by
  -- Peel only the first factor `⊗ℤ_p(layerProj)`; keep `⊗ℤ_p(iso.inv ≫ δfixed)`
  -- as a single `extendScalars.map` so `map_tmul` fires exactly once on the pure
  -- tensor produced by the source square.
  have hmap : tateProfiniteδPSeamZero S hS U₀ h₁ h₂ h₃ p
      = (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (tateProfiniteZeroLayerProj S.X₃ U₀)
        ≫ (ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            ((tateProfiniteLayerZeroIso S.X₃ U₀).inv
              ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃) := by
    rw [tateProfiniteδPSeamZero, Functor.map_comp]
  rw [hmap]
  rw [ModuleCat.comp_apply, tateProfiniteSeamZeroDelta_bridge_sourceSquare S U₀ p hd₃ hp y]
  erw [ModuleCat.ExtendScalars.map_tmul]
  rw [ModuleCat.comp_apply, Iso.hom_inv_id_apply]
  rw [tateProfiniteSeamZeroDelta_apply]
  rfl

/-- **Downstream-usable corollary (implication form)** consumed by
`dual-5-1-2-2-2-2-3-1-3` step 2: if the integral degree-`0` seam value
`tateProfiniteSeamZeroDelta … y` vanishes, then the `⊗ ℤ_p` seam map
`tateProfiniteδPSeamZero` also vanishes on the bridge image of `y`.

Immediate from the commuting square `tateProfiniteSeamZeroDelta_bridge_square`:
the RHS is the `⊗ ℤ_p` unit `1 ⊗ (δ⁰ y)`, and `1 ⊗ 0 = 0`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (degree-0 seam connecting map, bridge compat, ⇒ form)
theorem tateProfiniteSeamZeroDelta_bridge_eq_zero (S : ShortComplex (Rep ℤ G))
    (hS : S.ShortExact) (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) [Fact p.Prime]
    [Module.Finite ℤ S.X₃] (hd₃ : IsDiscrete S.X₃)
    (hp : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (y : ↥(abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)))
    (hy : tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p y = 0) :
    (tateProfiniteδPSeamZero S hS U₀ h₁ h₂ h₃ p)
        (tateProfiniteZeroPSylow_padic_bridge S.X₃ hd₃ p hp y) = 0 := by
  rw [tateProfiniteSeamZeroDelta_bridge_square S hS U₀ h₁ h₂ h₃ p hd₃ hp y]
  have hcoe : (tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p y : ↥(tateProfinite S.X₁ 1))
      = 0 := by rw [hy]
  rw [hcoe]
  exact TensorProduct.tmul_zero _ _

end SeamZeroDeltaBridgeCompat

end CFT.ProfiniteCohomology
