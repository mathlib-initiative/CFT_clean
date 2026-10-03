/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.InvLimPrimaryStabEquiv

/-!
# The finite-Sylow stabilisation transport carrier for the degree-`0` seam
(`dual-5-3-1-1-2-2-1-1-1-2-2-2`)

In the **finite pro-`p`-Sylow regime** (`hG : ¬ ∀ n, ∃ V, p^n ∣ #(G/V)`) the
`p`-primary inverse system `invLimPrimary (normFiltration A) p` stabilises at a
finite layer `U₁` (the `invLimPrimaryStabEquiv` of `dual-…-2-1-1`).  Chaining that
stabilisation `AddEquiv` after the two *unconditional* degree-`0` bridge equivs

* `tateProfinite_zero_addEquiv_invLim`
  (`Ĥ⁰(G,A) ≃+ varprojlim_V A^G/B_V`), transported to the `p`-Sylow via
  `abelianProfinitePSylow_congr`;
* `invLimPSylow_addEquiv_invLimPrimary`
  (`(varprojlim_V A^G/B_V)(p) ≃+ invLimPrimary (normFiltration A) p`);

yields the **finite-Sylow transport carrier**

    tateProfiniteZeroPSylow_stab_bridge :
      ↥(abelianProfinitePSylow p ↥(tateProfinite A 0))
        ≃+ ↥(AddCommGroup.primaryComponent (A^G / B_{U₁}) p) .

This is the exact finite-Sylow analogue of the `⊗ ℤ_p` carrier
`tateProfiniteZeroPSylow_padic_bridge`
(`CFT/ClassFormations/TateProfiniteZeroPadicBridge.lean`), with the stabilisation
`AddEquiv` `invLimPrimaryStabEquiv` replacing the `p`-adic identification
`tateProfinitePadicZero_invLimPrimary_addEquiv`.  It is the transport carrier
Deliverable 2 of the parent `dual-5-3-1-1-2-2-1-1-1-2` uses to turn the integral
`p`-Sylow seam data into finite-layer Tate data at the stabilised layer.

-- blueprint.tex profinite-cohom:tate-les (seam i = 0, finite-regime transport)
-- blueprint.tex profinite-cohom:topology (ii) (invLimPrimary stabilises to the finite layer)
-/

open CategoryTheory
open CFT.ClassFormations

namespace CFT.ProfiniteCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The finite-Sylow stabilisation transport carrier** for the degree-`0`
profinite Tate `p`-Sylow.  For a finitely generated discrete `A : Rep ℤ G`, a
prime `p`, and a stabilising layer `U₁` (`p ∤ [U₁ : V]` for every open normal
`V ≤ U₁`), the `p`-Sylow of `Ĥ⁰(G,A)` is additively identified with the
`p`-primary component of the single finite layer `A^G / B_{U₁}`:

    ↥(abelianProfinitePSylow p ↥(tateProfinite A 0))
      ≃+ ↥(AddCommGroup.primaryComponent (A^G / normFiltration A U₁) p) .

Chaining the two unconditional bridge equivs (`tateProfinite_zero_addEquiv_invLim`
transported via `abelianProfinitePSylow_congr`, then
`invLimPSylow_addEquiv_invLimPrimary`) with the stabilisation `AddEquiv`
`invLimPrimaryStabEquiv`.  Finite-Sylow analogue of
`tateProfiniteZeroPSylow_padic_bridge`. -/
-- blueprint.tex profinite-cohom:topology (ii) (`Ĥ⁰(G,A)(p) ≅ (A^G/B_{U₁})(p)` at the stab layer)
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, finite-regime transport carrier)
-- `@[implicit_reducible]`: a transparent wrapper — the `AddEquiv.trans` composite of the three
-- factor equivs `e₁.trans (e₂.trans e₃)` (the `haveI` only supplies a `Finite` proof); consumers
-- rewrite through it factor by factor.
@[implicit_reducible]
noncomputable def tateProfiniteZeroPSylow_stab_bridge
    (A : Rep.{0} ℤ G) [Module.Finite ℤ A] (hd : IsDiscrete A) (p : ℕ) [Fact p.Prime]
    (U₁ : OpenNormalSubgroup G)
    (hU₁ : ∀ V : OpenNormalSubgroup G, (V : Subgroup G) ≤ (U₁ : Subgroup G) →
      ¬ p ∣ (V : Subgroup G).relIndex (U₁ : Subgroup G)) :
    ↥(CFT.ClassFormations.abelianProfinitePSylow p ↥(tateProfinite A 0))
      ≃+ ↥(AddCommGroup.primaryComponent
        (↥((Rep.invariantsFunctor ℤ G).obj A) ⧸ normFiltration A U₁) p) := by
  -- Each finite layer `A^G / B_V` is finite (`finite_tateProfiniteLayer` transported
  -- through `tateProfiniteLayerZeroIso`), as needed by
  -- `invLimPSylow_addEquiv_invLimPrimary`; mirror of `tateProfiniteZeroPSylow_padic_bridge`.
  haveI hfin : ∀ l : OpenNormalSubgroup G,
      Finite (↥(@Representation.invariants ℤ _ ↑A _ _ _ A.hV2 A.ρ) ⧸ normFiltration A l) := by
    intro V
    have := finite_tateProfiniteLayer A V 0
    exact Finite.of_equiv _ (tateProfiniteLayerZeroIso A V).toLinearEquiv.toEquiv
  exact (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim A)).trans
    ((invLimPSylow_addEquiv_invLimPrimary (normFiltration A) p).trans
      (invLimPrimaryStabEquiv A hd p U₁ hU₁))

-- The two factor squares (`e₁`–`e₂` corner and the `e₃` corner) below each carry
-- their own heartbeat budget: composed together in one declaration they exceed the
-- 400k policy over the deeply nested
-- `abelianProfinitePSylow`/`invLim`/`invLimPrimary`/`primaryComponent` carriers
-- (the same carrier heaviness documented on the `p`-adic factor squares), so we
-- isolate each factor and combine cheap equalities in the final assembly.
section Factor12

variable (S : ShortComplex (Rep ℤ G))
  [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃] (p : ℕ) [Fact p.Prime]
  [∀ l : OpenNormalSubgroup G,
    Finite (↥(@Representation.invariants ℤ _ ↑S.X₂ _ _ _ S.X₂.hV2 S.X₂.ρ) ⧸
      normFiltration S.X₂ l)]
  [∀ l : OpenNormalSubgroup G,
    Finite (↥(@Representation.invariants ℤ _ ↑S.X₃ _ _ _ S.X₃.hV2 S.X₃.ρ) ⧸
      normFiltration S.X₃ l)]

set_option maxHeartbeats 400000 in
-- The closing `exact hF2` unifies the factor-2 square against the goal through the nested
-- `abelianProfinitePSylow`/`invLim`/`invLimPrimary` subtype carriers: over the 200k default.
omit [TotallyDisconnectedSpace G] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃] in
/-- **Factors 1+2 of the g-square.** Composite of the factor-1 (`p`-Sylow-restricted)
and factor-2 naturality squares: through `e₂ ∘ e₁` the `p`-Sylow-restricted
`tateProfiniteMap S.X₂ S.X₃ S.g 0` corresponds to `invLimPrimaryMap S.X₂ S.X₃ S.g p`.
Exactly the `step12` corner of `tateProfiniteZeroPSylow_padic_bridge_naturality`. -/
-- blueprint.tex profinite-cohom:topology (ii) (g-naturality, e₁–e₂ corner)
theorem tateProfiniteZeroPSylow_stab_bridge_factor12
    (w : ↥(CFT.ClassFormations.abelianProfinitePSylow p ↥(tateProfinite S.X₂ 0))) :
    (invLimPSylow_addEquiv_invLimPrimary (normFiltration S.X₃) p)
        (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim S.X₃)
          ⟨(tateProfiniteMap S.X₂ S.X₃ S.g 0).hom (w : ↥(tateProfinite S.X₂ 0)),
            CFT.ClassFormations.map_mem_abelianProfinitePSylow
              (tateProfiniteMap S.X₂ S.X₃ S.g 0).hom.toAddMonoidHom p w.2⟩)
      = invLimPrimaryMap S.X₂ S.X₃ S.g p
          ((invLimPSylow_addEquiv_invLimPrimary (normFiltration S.X₂) p)
            (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim S.X₂) w)) := by
  -- Factor-1, restricted to the `p`-Sylow: `abelianProfinitePSylow_congr` of the
  -- factor-1 whole-group square (both underlying values agree by the square).
  have hF1 :
      abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim S.X₃)
          ⟨(tateProfiniteMap S.X₂ S.X₃ S.g 0).hom (w : ↥(tateProfinite S.X₂ 0)),
            CFT.ClassFormations.map_mem_abelianProfinitePSylow
              (tateProfiniteMap S.X₂ S.X₃ S.g 0).hom.toAddMonoidHom p w.2⟩
        = (((invLimNormMap S.X₂ S.X₃ S.g).comp
              (CFT.ClassFormations.abelianProfinitePSylow p
                ↥(invLim (normFiltration S.X₂))).subtype).codRestrict
            _ (fun y => CFT.ClassFormations.map_mem_abelianProfinitePSylow
                (invLimNormMap S.X₂ S.X₃ S.g) p y.2))
          (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim S.X₂) w) := by
    apply Subtype.ext
    exact DFunLike.congr_fun (tateProfinite_zero_addEquiv_invLim_naturality S.X₂ S.X₃ S.g) w.1
  -- Factor-2 square applied to the `p`-Sylow image of `w`.
  have hF2 := DFunLike.congr_fun
    (invLimPSylow_addEquiv_invLimPrimary_naturality
      (A := S.X₂) (B := S.X₃) (f := S.g) (p := p))
    (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim S.X₂) w)
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hF2
  rw [hF1]; exact hF2

end Factor12

-- Factor-3 corner: the componentwise identity through the stabilisation `AddEquiv`.
-- Isolated for its own heartbeat budget over the nested primary-component carriers.
omit [TotallyDisconnectedSpace G] in
/-- **Factor 3 of the g-square.** The forward factor-3 square
(`invLimPrimaryStabEquiv_naturality`) applied at a point: through the
stabilisation `AddEquiv` `e₃`, `invLimPrimaryMap S.X₂ S.X₃ S.g p` corresponds to the
layerwise `primaryComponentMap (invLimLayerMap … U₁)`. -/
-- blueprint.tex profinite-cohom:topology (ii) (g-naturality, e₃ corner)
theorem tateProfiniteZeroPSylow_stab_bridge_factor3
    (S : ShortComplex (Rep ℤ G))
    [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃) (p : ℕ) [Fact p.Prime]
    (U₁ : OpenNormalSubgroup G)
    (hU₁ : ∀ V : OpenNormalSubgroup G, (V : Subgroup G) ≤ (U₁ : Subgroup G) →
      ¬ p ∣ (V : Subgroup G).relIndex (U₁ : Subgroup G))
    (z : ↥(invLimPrimary (normFiltration S.X₂) p)) :
    primaryComponentMap
        (invLimLayerMap (normFiltration S.X₂) (normFiltration S.X₃)
           ((Rep.invariantsFunctor ℤ G).map S.g).hom.toAddMonoidHom
           (fun V => normFiltration_map_le S.X₂ S.X₃ S.g V) U₁) p
        (invLimPrimaryStabEquiv S.X₂ hd₂ p U₁ hU₁ z)
      = invLimPrimaryStabEquiv S.X₃ hd₃ p U₁ hU₁ (invLimPrimaryMap S.X₂ S.X₃ S.g p z) := by
  have hF3 := DFunLike.congr_fun
    (invLimPrimaryStabEquiv_naturality S.X₂ S.X₃ hd₂ hd₃ S.g p U₁ hU₁) z
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hF3
  exact hF3.symm

-- The final assembly chains the factor-3 corner with `e₃` of the factors-1+2 corner; the
-- carrier unfolds to its factors through its `@[implicit_reducible]` tag.
omit [TotallyDisconnectedSpace G] in
/-- **The finite-Sylow g-transport square** (`profinite-cohom:topology` (ii),
`profinite-cohom:tate-les` seam `i = 0`).  Through the stabilisation transport
carrier `tateProfiniteZeroPSylow_stab_bridge`, the `p`-Sylow-restricted degree-`0`
coefficient map `tateProfiniteMap S.X₂ S.X₃ S.g 0` corresponds to the finite-layer
`g(p)` at `U₁` (`primaryComponentMap` of the layer coefficient map
`invLimLayerMap … U₁`).  Finite-Sylow analogue of
`tateProfiniteZeroPSylow_padic_bridge_map_naturality`
(`CFT/ProfiniteCohomology/SeamPSylowForward.lean`), with the stabilisation carrier
replacing the `p`-adic bridge and `primaryComponentMap (invLimLayerMap …)` replacing
`tateProfiniteMapPZero`.  Assembled from the three factor squares of the carrier
`e₁.trans (e₂.trans e₃)`:
* factor-1 `tateProfinite_zero_addEquiv_invLim_naturality` (its `p`-Sylow
  restriction, via `abelianProfinitePSylow_congr = pSylowRestrict`);
* factor-2 `invLimPSylow_addEquiv_invLimPrimary_naturality`;
* factor-3 `invLimPrimaryStabEquiv_naturality`. -/
-- blueprint.tex profinite-cohom:topology (ii) (g-naturality of the finite-regime stab carrier)
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, finite-Sylow g-square)
theorem tateProfiniteZeroPSylow_stab_bridge_map_naturality
    (S : ShortComplex (Rep ℤ G))
    [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃) (p : ℕ) [Fact p.Prime]
    (U₁ : OpenNormalSubgroup G)
    (hU₁ : ∀ V : OpenNormalSubgroup G, (V : Subgroup G) ≤ (U₁ : Subgroup G) →
      ¬ p ∣ (V : Subgroup G).relIndex (U₁ : Subgroup G))
    (w : ↥(CFT.ClassFormations.abelianProfinitePSylow p ↥(tateProfinite S.X₂ 0))) :
    primaryComponentMap
        (invLimLayerMap (normFiltration S.X₂) (normFiltration S.X₃)
           ((Rep.invariantsFunctor ℤ G).map S.g).hom.toAddMonoidHom
           (fun V => normFiltration_map_le S.X₂ S.X₃ S.g V) U₁) p
        (tateProfiniteZeroPSylow_stab_bridge S.X₂ hd₂ p U₁ hU₁ w)
      = tateProfiniteZeroPSylow_stab_bridge S.X₃ hd₃ p U₁ hU₁
          ⟨(tateProfiniteMap S.X₂ S.X₃ S.g 0).hom (w : ↥(tateProfinite S.X₂ 0)),
            CFT.ClassFormations.map_mem_abelianProfinitePSylow
              (tateProfiniteMap S.X₂ S.X₃ S.g 0).hom.toAddMonoidHom p w.2⟩ := by
  have hfinA : ∀ l : OpenNormalSubgroup G,
      Finite (↥(@Representation.invariants ℤ _ ↑S.X₂ _ _ _ S.X₂.hV2 S.X₂.ρ) ⧸
        normFiltration S.X₂ l) := by
    intro V
    have := finite_tateProfiniteLayer S.X₂ V 0
    exact Finite.of_equiv _ (tateProfiniteLayerZeroIso S.X₂ V).toLinearEquiv.toEquiv
  have hfinB : ∀ l : OpenNormalSubgroup G,
      Finite (↥(@Representation.invariants ℤ _ ↑S.X₃ _ _ _ S.X₃.hV2 S.X₃.ρ) ⧸
        normFiltration S.X₃ l) := by
    intro V
    have := finite_tateProfiniteLayer S.X₃ V 0
    exact Finite.of_equiv _ (tateProfiniteLayerZeroIso S.X₃ V).toLinearEquiv.toEquiv
  -- Reify the carrier `= e₁.trans (e₂.trans e₃)` as the composite of its three
  -- factors, so the two factor lemmas can be rewritten in turn.  The `rfl` holds
  -- because the factor equivs do not reference the `Finite` instance the carrier
  -- `def` establishes internally.
  have hbA : ∀ y, tateProfiniteZeroPSylow_stab_bridge S.X₂ hd₂ p U₁ hU₁ y
      = (invLimPrimaryStabEquiv S.X₂ hd₂ p U₁ hU₁)
          ((invLimPSylow_addEquiv_invLimPrimary (normFiltration S.X₂) p)
            (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim S.X₂) y)) :=
    fun _ => rfl
  have hbB : ∀ y, tateProfiniteZeroPSylow_stab_bridge S.X₃ hd₃ p U₁ hU₁ y
      = (invLimPrimaryStabEquiv S.X₃ hd₃ p U₁ hU₁)
          ((invLimPSylow_addEquiv_invLimPrimary (normFiltration S.X₃) p)
            (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim S.X₃) y)) :=
    fun _ => rfl
  rw [hbA, hbB]
  -- Factor-3 corner at `z = e₂A (e₁A w)`, then `e₃B` of the factors-1+2 corner.
  exact (tateProfiniteZeroPSylow_stab_bridge_factor3 S hd₂ hd₃ p U₁ hU₁
      ((invLimPSylow_addEquiv_invLimPrimary (normFiltration S.X₂) p)
        (abelianProfinitePSylow_congr p (tateProfinite_zero_addEquiv_invLim S.X₂) w))).trans
    (congrArg (fun t => (invLimPrimaryStabEquiv S.X₃ hd₃ p U₁ hU₁) t)
      (tateProfiniteZeroPSylow_stab_bridge_factor12 S p w).symm)

end CFT.ProfiniteCohomology
