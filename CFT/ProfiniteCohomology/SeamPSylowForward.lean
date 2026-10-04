/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TateLES
import CFT.ClassFormations.ProfinitePSylow
import CFT.ClassFormations.TateProfiniteSeamZeroDeltaBridgeCompat
import CFT.ProfiniteCohomology.SeamStabBridgeDelta
import CFT.ProfiniteCohomology.SeamLayerPrimaryExact
import CFT.ProfiniteCohomology.InvLimPrimaryFiniteSylow

/-!
# Integral profinite `p`-Sylow seam forward inclusion (`dual-5-3-1-1-2-2-1-1-1`)

This module isolates the genuinely-hard core sublemma of the pre-dual seam Tate
LES exactness (`exact_seamPSylowComapCtsMap_at_A`, `dual-5-3-1-1-2-2-1-1`),
stated **directly** on the integral profinite `p`-Sylow
`abelianProfinitePSylow p (tateProfinite S.X₃ 0)` of the degree-`0` Tate group,
with **no** Pontryagin/`comap`/`eTgt`/discrete-`primaryComponent` dual transport
(that transport is the parent's routine remaining glue) and — crucially — **no**
`p`-divisibility hypothesis on `G`.

## Statement

`tateProfiniteδSeam_pSylow_ker_le_range`: on `abelianProfinitePSylow`,
`ker(tateProfiniteδSeam) ⊆ range(tateProfiniteMap S.g 0)`.

## Why this is TRUE without `hp` (the case split performed here)

The `p`-Sylow of the profinite `Ĥ⁰` is `invLimPrimary(normFiltration)`
**unconditionally** (`invLimPSylow_addEquiv_invLimPrimary`). The
`p`-divisibility hypothesis `hp : ∀ n, ∃ V, p^n ∣ #(G/V)` enters only in the
further identification `invLimPrimary ≅ A^G ⊗ ℤ_p`. So the result must be proved
directly on `invLimPrimary`. The dichotomy (both branches give the result
without assuming `hp` in the statement):

* **pro-`p`-Sylow(`G`) infinite** ⟺ `hp` **holds automatically**; reuse the
  `⊗ ℤ_p` padic seam exactness `tateProfinitePadicLES_exact₃_seam` transported
  through the bridge `tateProfiniteZeroPSylow_padic_bridge` (`hp` available
  in-branch). Handled by `tateProfiniteδSeam_pSylow_ker_le_range_of_pDivisible`.
* **pro-`p`-Sylow(`G`) finite** ⟹ the `p`-part of `#(G/V)` is bounded and
  `invLimPrimary` stabilises at a finite layer; reduce to the **unconditional**
  finite-layer Tate exactness `seamLayerTate_exact₃` (`p`-primary component being
  an exact functor on finite abelian groups). Handled by
  `tateProfiniteδSeam_pSylow_ker_le_range_of_finiteSylow`.

The top-level theorem performs this dichotomy via `Classical.em` on the
`hp`-statement; each branch is discharged by its own child task
(`dual-5-3-1-1-2-2-1-1-1-1`, `dual-5-3-1-1-2-2-1-1-1-2`).
-/

open CategoryTheory CategoryTheory.Limits Rep CFT.Foundations
open CFT.ClassFormations

namespace CFT.ProfiniteCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **A module fixed by an open (normal) subgroup is discrete.** If the open
normal subgroup `U₀` acts trivially on `A`, then for every `a` the stabiliser
`{g | ρ g a = a}` contains the open subgroup `U₀` (being a union of its left
cosets), hence is open.  Upstream mirror of `CFT.Duality.isDiscrete_of_isFixedBy`
(the `Duality` copy is downstream of `ProfiniteCohomology`, so cannot be imported
here). -/
-- blueprint.tex sec:profinite-cohom (discrete modules); profinite-cohom:tate-les
theorem isDiscrete_of_isFixedBy_openNormal {A : Rep ℤ G} (U₀ : OpenNormalSubgroup G)
    (h : IsFixedBy A (U₀ : Subgroup G)) : IsDiscrete A := by
  intro a
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have hsub : (fun g => s * g) '' ((U₀.toOpenSubgroup : Subgroup G) : Set G)
      ⊆ {g : G | A.ρ g a = a} := by
    rintro _ ⟨u, hu, rfl⟩
    have huFix : A.ρ u a = a := h a u hu
    have hmul : A.ρ (s * u) a = A.ρ s (A.ρ u a) := by rw [map_mul]; rfl
    simp only [Set.mem_ofPred_eq, hmul, huFix]
    exact hs
  refine Filter.mem_of_superset ?_ hsub
  refine IsOpen.mem_nhds ?_ ?_
  · exact (Homeomorph.mulLeft s).isOpen_image.2 U₀.toOpenSubgroup.isOpen'
  · exact ⟨1, U₀.toOpenSubgroup.one_mem', by simp⟩

/-- **`g`-naturality of the degree-`0` `p`-adic bridge on the profinite
`p`-Sylow** (`profinite-cohom:topology` (ii)).  For `w` in the `p`-Sylow of
`Ĥ⁰(G, S.X₂)`, the re-homed padic coefficient map `g(p) = tateProfiniteMapPZero`
intertwines the two degree-`0` bridges `tateProfiniteZeroPSylow_padic_bridge`
(source `S.X₂`, target `S.X₃`) with the integral degree-`0` coefficient map
`tateProfiniteMap S.X₂ S.X₃ S.g 0` (which preserves the `p`-Sylow by
`map_mem_abelianProfinitePSylow`).

This is the coefficient-map naturality square of the three-equiv bridge chain
(`tateProfinite_zero_addEquiv_invLim` / `invLimPSylow_addEquiv_invLimPrimary` /
`tateProfinitePadicZero_invLimPrimary_addEquiv`), the analogue for the induced
map `g` of the seam source square
`tateProfiniteSeamZeroDelta_bridge_sourceSquare`; its base-change core is
`tateProfinitePadicZero_invLimPrimary_addEquiv_naturality`.  Proof deferred to
`dual-5-3-1-1-2-2-1-1-1-1-1`. -/
-- blueprint.tex profinite-cohom:topology (ii) (g-naturality of the degree-0 p-adic bridge)
-- blueprint.tex dual:abstract (ii) Step 3 (seam A-side p-part exactness, g-bridge compat)
theorem tateProfiniteZeroPSylow_padic_bridge_map_naturality
    (S : ShortComplex (Rep ℤ G))
    [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (hd₂ : IsDiscrete S.X₂) (hd₃ : IsDiscrete S.X₃) (p : ℕ) [Fact p.Prime]
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    (w : ↥(abelianProfinitePSylow p ↥(tateProfinite S.X₂ 0))) :
    (tateProfiniteMapPZero S.X₂ S.X₃ S.g p)
        (tateProfiniteZeroPSylow_padic_bridge S.X₂ hd₂ p hG w)
      = tateProfiniteZeroPSylow_padic_bridge S.X₃ hd₃ p hG
          ⟨(tateProfiniteMap S.X₂ S.X₃ S.g 0).hom (w : ↥(tateProfinite S.X₂ 0)),
            map_mem_abelianProfinitePSylow
              (tateProfiniteMap S.X₂ S.X₃ S.g 0).hom.toAddMonoidHom p w.2⟩ := by
  -- The naturality is exactly the fully-proved `AddMonoidHom` square
  -- `tateProfiniteZeroPSylow_padic_bridge_naturality` applied to `w`: its LHS
  -- `bridge₃ (pSylowRestrict g w) = bridge₃ ⟨g w, _⟩` and RHS `g(p) (bridge₂ w)`
  -- are the two sides here (up to `.hom`/`comp_apply` glue).
  have h := DFunLike.congr_fun
    (tateProfiniteZeroPSylow_padic_bridge_naturality
      (A := S.X₂) (B := S.X₃) (f := S.g) (p := p) hd₂ hd₃ hG) w
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    LinearMap.toAddMonoidHom_coe, pSylowRestrict, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- **The `p`-divisible (infinite pro-`p`-Sylow) branch.** When
`hG : ∀ n, ∃ V, p^n ∣ #(G/V)` holds (equivalently the pro-`p`-Sylow of `G` is
infinite), the seam forward inclusion follows from the `⊗ ℤ_p` padic seam
exactness `tateProfinitePadicLES_exact₃_seam` transported through the profinite
`p`-Sylow ↔ `⊗ ℤ_p` bridge `tateProfiniteZeroPSylow_padic_bridge` (both of which
consume exactly this `hG`). -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: p-primary exactness, p-divisible branch)
-- Length (~40 lines). Necessary: a four-step chase (seam value vanishes, bridge carries it to
-- the `⊗ ℤ_p` seam, padic exactness lifts, transport back), each step one extracted lemma.
-- No general lemma beyond the step-A identification shared with the finite-Sylow branch; the
-- strategy is direct, not circular.
theorem tateProfiniteδSeam_pSylow_ker_le_range_of_pDivisible
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) (hp : p.Prime)
    (hG : ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    {x : ↥(tateProfinite S.X₃ 0)}
    (hx : x ∈ abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0))
    (hδ : (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom x = 0) :
    ∃ w : ↥(tateProfinite S.X₂ 0),
      w ∈ abelianProfinitePSylow p ↥(tateProfinite S.X₂ 0) ∧
      (tateProfiniteMap S.X₂ S.X₃ S.g 0).hom w = x := by
  have : Fact p.Prime := ⟨hp⟩
  -- `S.X₂`, `S.X₃` are discrete (fixed by the open normal `U₀`), enabling the bridge.
  have hd₂ : IsDiscrete S.X₂ := isDiscrete_of_isFixedBy_openNormal U₀ h₂
  have hd₃ : IsDiscrete S.X₃ := isDiscrete_of_isFixedBy_openNormal U₀ h₃
  -- Package `x` as an element of the `p`-Sylow.
  set y : ↥(abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)) := ⟨x, hx⟩ with hy
  -- Step A: the integral degree-`0` seam value on `y` vanishes.  Both
  -- `tateProfiniteSeamZeroDeltaHom` and `tateProfiniteδSeam` unfold to
  -- `π ≫ tateProfiniteδPSeamFixedLayer`, so they are equal.
  have hEq : tateProfiniteSeamZeroDeltaHom S hS U₀ h₁ h₂ h₃
      = tateProfiniteδSeam S hS U₀ h₁ h₂ h₃ := by
    rw [tateProfiniteSeamZeroDeltaHom, tateProfiniteδPSeamFixedLayer, tateProfiniteδSeam]
  have hzeroA : tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p y = 0 := by
    rw [tateProfiniteSeamZeroDelta_apply, hEq]
    exact hδ
  -- Step B: bridge compatibility carries this to the `⊗ ℤ_p` seam map.
  have hzeroB := tateProfiniteSeamZeroDelta_bridge_eq_zero S hS U₀ h₁ h₂ h₃ p hd₃ hG y hzeroA
  -- Step C: `⊗ ℤ_p` padic seam exactness at `Ĥ⁰(A'')(p)` lifts `bridge y` along `g(p)`.
  have hexact := tateProfinitePadicLES_exact₃_seam S hS U₀ h₁ h₂ h₃ p hG
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 hexact
    (tateProfiniteZeroPSylow_padic_bridge S.X₃ hd₃ p hG y) hzeroB
  -- Step D: transport the lift back through the source (`S.X₂`) bridge.
  set w : ↥(abelianProfinitePSylow p ↥(tateProfinite S.X₂ 0)) :=
    (tateProfiniteZeroPSylow_padic_bridge S.X₂ hd₂ p hG).symm z with hw
  refine ⟨(w : ↥(tateProfinite S.X₂ 0)), w.2, ?_⟩
  -- `g`-naturality of the bridge, at `w`.
  have hnat := tateProfiniteZeroPSylow_padic_bridge_map_naturality S hd₂ hd₃ p hG w
  have hbw : tateProfiniteZeroPSylow_padic_bridge S.X₂ hd₂ p hG w = z := by
    rw [hw]; exact (tateProfiniteZeroPSylow_padic_bridge S.X₂ hd₂ p hG).apply_symm_apply z
  rw [hbw] at hnat
  -- `bridge₃ y = bridge₃ ⟨g(w), _⟩`, then cancel the injective bridge.
  have hbeq : tateProfiniteZeroPSylow_padic_bridge S.X₃ hd₃ p hG y
      = tateProfiniteZeroPSylow_padic_bridge S.X₃ hd₃ p hG
          ⟨(tateProfiniteMap S.X₂ S.X₃ S.g 0).hom (w : ↥(tateProfinite S.X₂ 0)),
            map_mem_abelianProfinitePSylow
              (tateProfiniteMap S.X₂ S.X₃ S.g 0).hom.toAddMonoidHom p w.2⟩ :=
    hz.symm.trans hnat
  have hyeq := (tateProfiniteZeroPSylow_padic_bridge S.X₃ hd₃ p hG).injective hbeq
  have := congrArg Subtype.val hyeq
  exact this.symm

omit [TotallyDisconnectedSpace G] in
/-- **Stabilising layer below the trivialising subgroup.** In the finite
pro-`p`-Sylow regime there is a stabilising open normal `L ≤ U₀` (`p ∤ [L : V]`
for every open normal `V ≤ L`).  Intersect the stabilising layer `U₁` supplied by
`exists_stabilising_openNormal` with `U₀`: for `V ≤ U₁ ⊓ U₀` the relative index
multiplicativity `[V : U₁] = [V : L] · [L : U₁]` and `p ∤ [V : U₁]` force
`p ∤ [V : L]`. -/
-- blueprint.tex profinite-cohom:topology (ii) (stabilising layer below U₀)
private theorem exists_stabilising_openNormal_le (p : ℕ) [Fact p.Prime]
    (U₀ : OpenNormalSubgroup G)
    (hG : ¬ ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) :
    ∃ L : OpenNormalSubgroup G, (L : Subgroup G) ≤ (U₀ : Subgroup G) ∧
      ∀ V : OpenNormalSubgroup G, (V : Subgroup G) ≤ (L : Subgroup G) →
        ¬ p ∣ (V : Subgroup G).relIndex (L : Subgroup G) := by
  obtain ⟨U₁, hU₁⟩ := exists_stabilising_openNormal (G := G) p hG
  refine ⟨U₁ ⊓ U₀, inf_le_right, ?_⟩
  intro V hVL hdvd
  -- `V ≤ L ≤ U₁` as subgroups (OpenNormalSubgroup order is defeq to the subgroup order).
  have hLU₁ : ((U₁ ⊓ U₀ : OpenNormalSubgroup G) : Subgroup G) ≤ (U₁ : Subgroup G) := inf_le_left
  have hVU₁ : (V : Subgroup G) ≤ (U₁ : Subgroup G) := le_trans hVL hLU₁
  have hmul := Subgroup.relIndex_mul_relIndex (V : Subgroup G)
      ((U₁ ⊓ U₀ : OpenNormalSubgroup G) : Subgroup G) (U₁ : Subgroup G) hVL hLU₁
  exact hU₁ V hVU₁ (hmul ▸ hdvd.mul_right _)

set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] in
/-- **Coordinate bridge for the finite-layer `g`-map.** The abstract layer map
`invLimLayerMap (normFiltration S.X₂) (normFiltration S.X₃) g^G` on
`A₂^G/B_L → A₃^G/B_L` is the `tateProfiniteLayerZeroIso`-conjugate of the
finite-group Tate coefficient map `Ĥ⁰(G/L, A₂^L) → Ĥ⁰(G/L, A₃^L)`.  This is the
reconciliation between the `invLimLayerMap` coordinates of the `g`-transport
square `tateProfiniteZeroPSylow_stab_bridge_map_naturality` and the
`(tateCohomologyFunctor 0).map (fixedRepMap …)` coordinates of the finite-layer
exactness `seamLayerTate_primaryComponent_exact₃`.  Proof: `QuotientAddGroup`
induction, then the layer-identification naturality
`tateProfiniteZeroLayerProj_layerIso_naturality` applied at a representative.

The underlying naturality is `tateProfiniteZeroLayerProj_layerIso_naturality`
(a `QuotientAddGroup.induction_on` plus an `li₃` round-trip closes it); the
remaining friction is purely the `↥((invariantsFunctor).obj A)` vs `↥A.ρ.invariants`
`AddCommGroup`-instance reconciliation between the raw `invLimLayerMap`
(built from `normFiltration`, over `A.ρ.invariants`) and the layer-iso
coordinates (over `(invariantsFunctor).obj A`). -/
-- blueprint.tex profinite-cohom:topology (ii) (layer g-map coordinate reconciliation)
private theorem invLimLayerMap_normFiltration_apply
    (S : ShortComplex (Rep ℤ G)) (L : OpenNormalSubgroup G)
    (c : ↥(tateProfiniteZeroLayer S.X₂ L)) :
    (invLimLayerMap (normFiltration S.X₂) (normFiltration S.X₃)
        ((Rep.invariantsFunctor ℤ G).map S.g).hom.toAddMonoidHom
        (fun V => normFiltration_map_le S.X₂ S.X₃ S.g V) L :
        (↥((Rep.invariantsFunctor ℤ G).obj S.X₂) ⧸ normFiltration S.X₂ L) →+
          (↥((Rep.invariantsFunctor ℤ G).obj S.X₃) ⧸ normFiltration S.X₃ L)) c
      = (tateProfiniteLayerZeroIso S.X₃ L).hom.hom
          (((_root_.tateCohomologyFunctor 0).map
              (fixedRepMap S.X₂ S.X₃ S.g (L : Subgroup G))).hom
            ((tateProfiniteLayerZeroIso S.X₂ L).inv.hom c)) := by
  -- Round-trip cancellation `li₃.hom ∘ li₃.inv = id`.
  have hround3 : ∀ z, (tateProfiniteLayerZeroIso S.X₃ L).hom.hom
      ((tateProfiniteLayerZeroIso S.X₃ L).inv.hom z) = z := by
    intro z
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id,
      ModuleCat.hom_id, LinearMap.id_apply]
  induction c using QuotientAddGroup.induction_on with
  | H b =>
    -- The layer-identification naturality applied at the representative `b`.
    have key : (tateProfiniteLayerZeroIso S.X₃ L).inv.hom
          ((tateProfiniteZeroLayerProj S.X₃ L).hom
            (((Rep.invariantsFunctor ℤ G).map S.g).hom b))
        = ((_root_.tateCohomologyFunctor 0).map
              (fixedRepMap S.X₂ S.X₃ S.g (L : Subgroup G))).hom
            ((tateProfiniteLayerZeroIso S.X₂ L).inv.hom
              ((tateProfiniteZeroLayerProj S.X₂ L).hom b)) := by
      have h := congrArg (fun m => ModuleCat.Hom.hom m b)
        (tateProfiniteZeroLayerProj_layerIso_naturality S L)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
      exact h
    -- `invLimLayerMap … (mk b) = mk (g^G b)` holds by defeq (`invLimLayerMap_mk`),
    -- and `mk (g^G b) = proj₃ (g^G b)` by defeq; `show` bridges the raw/obj
    -- `AddCommGroup`-instance carriers at *default* transparency, avoiding the
    -- `rw [invLimLayerMap_mk]` re-check under `instances` transparency.
    change QuotientAddGroup.mk (((Rep.invariantsFunctor ℤ G).map S.g).hom b)
        = (tateProfiniteLayerZeroIso S.X₃ L).hom.hom
            (((_root_.tateCohomologyFunctor 0).map
                (fixedRepMap S.X₂ S.X₃ S.g (L : Subgroup G))).hom
              ((tateProfiniteLayerZeroIso S.X₂ L).inv.hom
                ((tateProfiniteZeroLayerProj S.X₂ L).hom b)))
    rw [← key, hround3]
    rfl

-- Measured budget: the default 200000 times out (deterministic `whnf` timeout)
-- on the deeply nested `abelianProfinitePSylow`/`invLim`/`invLimPrimary`/
-- `primaryComponent` carriers of the stabilising-layer transport squares; 400000
-- is the smallest 100k-step budget that compiles this chase.
set_option maxHeartbeats 400000 in -- the nested Sylow/inverse-limit carriers (comment above)
set_option backward.isDefEq.respectTransparency.types false in
omit [TotallyDisconnectedSpace G] in
/-- **The finite pro-`p`-Sylow branch.** When `hG` fails (the pro-`p`-Sylow of
`G` is finite), the `p`-part of `#(G/V)` is bounded, so the `p`-primary inverse
system `invLimPrimary(normFiltration)` stabilises at a finite layer `L ≤ U₀`
(`exists_stabilising_openNormal_le`).  The seam boundary at `L` vanishes
(δSeam transport square), the finite-group `p`-primary Tate exactness
`seamLayerTate_primaryComponent_exact₃` lifts the transported class along `g`, and
the `g`-transport square carries the lift back to a `p`-Sylow preimage of `x`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: p-primary exactness, finite-Sylow branch)
-- Length (~85 lines). Necessary: it is a five-step diagram chase (seam value vanishes, finite
-- layer boundary vanishes, strip the injective `H¹` factor, lift by the finite-layer
-- `p`-primary exactness, transport back along the `g`-square), each step a call to an
-- already-extracted lemma; what remains is coordinate glue between the `invLimLayerMap` and
-- `tateProfiniteLayerZeroIso` presentations. Extractable: the step-A seam identification is
-- shared with the `p`-divisible branch, and the two `hround` round-trips are generic `Iso`
-- facts; neither shortens the chase materially. Construction: the glue exists because the
-- inverse-limit layer maps are built on `A.ρ.invariants` while the layer isos use
-- `(invariantsFunctor).obj A` (see `invLimLayerMap_normFiltration_apply`). Not circular.
theorem tateProfiniteδSeam_pSylow_ker_le_range_of_finiteSylow
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) (hp : p.Prime)
    (hG : ¬ ∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G)))
    {x : ↥(tateProfinite S.X₃ 0)}
    (hx : x ∈ abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0))
    (hδ : (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom x = 0) :
    ∃ w : ↥(tateProfinite S.X₂ 0),
      w ∈ abelianProfinitePSylow p ↥(tateProfinite S.X₂ 0) ∧
      (tateProfiniteMap S.X₂ S.X₃ S.g 0).hom w = x := by
  have : Fact p.Prime := ⟨hp⟩
  have hd₂ : IsDiscrete S.X₂ := isDiscrete_of_isFixedBy_openNormal U₀ h₂
  have hd₃ : IsDiscrete S.X₃ := isDiscrete_of_isFixedBy_openNormal U₀ h₃
  set y : ↥(abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)) := ⟨x, hx⟩ with hy
  -- Step A: the integral degree-`0` seam value on `y` vanishes.
  have hEq : tateProfiniteSeamZeroDeltaHom S hS U₀ h₁ h₂ h₃
      = tateProfiniteδSeam S hS U₀ h₁ h₂ h₃ := by
    rw [tateProfiniteSeamZeroDeltaHom, tateProfiniteδPSeamFixedLayer, tateProfiniteδSeam]
  have hzeroA : tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p y = 0 := by
    rw [tateProfiniteSeamZeroDelta_apply, hEq]
    exact hδ
  -- A stabilising layer `L ≤ U₀` (finite pro-`p`-Sylow regime).
  obtain ⟨L, hL, hLstab⟩ := exists_stabilising_openNormal_le (G := G) p U₀ hG
  -- Step B: the finite-layer seam boundary at `L` vanishes (δSeam transport square).
  have hδlayer := tateProfiniteSeamZeroDelta_stab_bridge_eq_zero
    S hS U₀ h₁ h₂ h₃ hd₃ p L hL hLstab y hzeroA
  -- Step B': strip the injective `H¹`-target factor to get `tateδ (…) v = 0`.
  have htate0 :
      (TateCohomology.δ
          (layerShortExact S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL) L le_rfl) 0)
        ((tateProfiniteLayerZeroIso S.X₃ L).inv
          (↑(tateProfiniteZeroPSylow_stab_bridge S.X₃ hd₃ p L hLstab y))) = 0 := by
    have hmono := (ModuleCat.mono_iff_injective _).mp (tateProfiniteδPSeam_target_mono S L)
    have h := hδlayer
    rw [tateProfiniteδPSeamFixedLayer, ModuleCat.comp_apply] at h
    exact hmono (h.trans (map_zero _).symm)
  -- Step C: finite-layer `p`-primary Tate exactness lifts the transported seam element.
  have hexact := seamLayerTate_primaryComponent_exact₃ S hS U₀ h₁ h₂ h₃ p L hL
  -- The seam element in `primaryComponent (Ĥ⁰(G/L, A₃^L)) p`.
  set a := primaryComponentMap (tateProfiniteLayerZeroIso S.X₃ L).inv.hom.toAddMonoidHom p
    (tateProfiniteZeroPSylow_stab_bridge S.X₃ hd₃ p L hLstab y) with ha
  have hga : primaryComponentMap
      (ShortComplex.mk _ _ (TateCohomology.map_δ
        (layerShortExact S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL) L le_rfl)
          0)).g.hom.toAddMonoidHom
        p a
      = 0 := by
    apply Subtype.ext
    exact htate0
  obtain ⟨b, hb⟩ := (hexact a).mp hga
  -- Transport `b` to the `A₂^G/B_L` coordinates matching the `g`-transport square.
  set b' := primaryComponentMap (tateProfiniteLayerZeroIso S.X₂ L).hom.hom.toAddMonoidHom p b
    with hb'def
  set w := (tateProfiniteZeroPSylow_stab_bridge S.X₂ hd₂ p L hLstab).symm b' with hwdef
  refine ⟨(w : ↥(tateProfinite S.X₂ 0)), w.2, ?_⟩
  -- Round-trip cancellations for `li₂`, `li₃`.
  have hround2 : ∀ z, (tateProfiniteLayerZeroIso S.X₂ L).inv.hom
      ((tateProfiniteLayerZeroIso S.X₂ L).hom.hom z) = z := by
    intro z
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id,
      ModuleCat.hom_id, LinearMap.id_apply]
  have hround3 : ∀ z, (tateProfiniteLayerZeroIso S.X₃ L).hom.hom
      ((tateProfiniteLayerZeroIso S.X₃ L).inv.hom z) = z := by
    intro z
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id,
      ModuleCat.hom_id, LinearMap.id_apply]
  -- `g`-transport square at `w`.
  have hgsq := tateProfiniteZeroPSylow_stab_bridge_map_naturality S hd₂ hd₃ p L hLstab w
  have hb2 : tateProfiniteZeroPSylow_stab_bridge S.X₂ hd₂ p L hLstab w = b' :=
    (tateProfiniteZeroPSylow_stab_bridge S.X₂ hd₂ p L hLstab).apply_symm_apply b'
  rw [hb2] at hgsq
  -- The layer `g`-map on `b'` lands exactly on `stab₃ y` (bridge + exactness lift).
  have hclaim : primaryComponentMap (invLimLayerMap (normFiltration S.X₂) (normFiltration S.X₃)
      ((Rep.invariantsFunctor ℤ G).map S.g).hom.toAddMonoidHom
      (fun V => normFiltration_map_le S.X₂ S.X₃ S.g V) L) p b'
      = tateProfiniteZeroPSylow_stab_bridge S.X₃ hd₃ p L hLstab y := by
    apply Subtype.ext
    change invLimLayerMap (normFiltration S.X₂) (normFiltration S.X₃)
        ((Rep.invariantsFunctor ℤ G).map S.g).hom.toAddMonoidHom
        (fun V => normFiltration_map_le S.X₂ S.X₃ S.g V) L
        ((tateProfiniteLayerZeroIso S.X₂ L).hom.hom b.1)
      = (↑(tateProfiniteZeroPSylow_stab_bridge S.X₃ hd₃ p L hLstab y) : _)
    rw [invLimLayerMap_normFiltration_apply, hround2]
    -- `mapf (↑b) = li₃.inv (↑stab₃ y)` by the exactness lift `hb`.
    have hbval : ((_root_.tateCohomologyFunctor 0).map
        (fixedRepMap S.X₂ S.X₃ S.g (L : Subgroup G))).hom b.1
        = (tateProfiniteLayerZeroIso S.X₃ L).inv.hom
            (↑(tateProfiniteZeroPSylow_stab_bridge S.X₃ hd₃ p L hLstab y)) :=
      congrArg Subtype.val hb
    rw [hbval, hround3]
  -- Conclude: `stab₃ ⟨g(↑w),_⟩ = stab₃ y`, cancel the injective bridge.
  have hyeq := (tateProfiniteZeroPSylow_stab_bridge S.X₃ hd₃ p L hLstab).injective
    (hclaim.symm.trans hgsq)
  have := congrArg Subtype.val hyeq
  exact this.symm

/-- **Integral profinite `p`-Sylow seam forward inclusion**
(`profinite-cohom:tate-les`, seam `i = 0`; `dual:abstract`(ii) Step 3 pre-dual
`A`-side `p`-part exactness at the seam node).  On the integral profinite
`p`-Sylow `abelianProfinitePSylow p (Ĥ⁰(G,A''))`, every `x` in the kernel of the
seam boundary `tateProfiniteδSeam` lifts along `g` to a `p`-Sylow element of
`Ĥ⁰(G,A)`: `ker(δSeam)|_{p-Sylow} ⊆ range(tateProfiniteMap S.g 0)`.

**No `p`-divisibility hypothesis on `G`** is required.  The proof performs the
`hp`-dichotomy (`Classical.em`) settled in `dual-5-3-1-1-2-2-1-1`: the infinite
pro-`p`-Sylow branch reuses the `⊗ ℤ_p` padic route (where `hp` is automatic),
and the finite pro-`p`-Sylow branch reduces to the unconditional finite-layer
exactness `seamLayerTate_exact₃`.  Each branch is discharged by
`tateProfiniteδSeam_pSylow_ker_le_range_of_pDivisible` /
`tateProfiniteδSeam_pSylow_ker_le_range_of_finiteSylow`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0: p-primary exactness at Ĥ⁰(G,A''), no p^∞|#G)
-- blueprint.tex profinite-cohom:topology (ii) (invLimPrimary = p-Sylow of the profinite limit)
theorem tateProfiniteδSeam_pSylow_ker_le_range
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) (hp : p.Prime)
    {x : ↥(tateProfinite S.X₃ 0)}
    (hx : x ∈ abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0))
    (hδ : (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom x = 0) :
    ∃ w : ↥(tateProfinite S.X₂ 0),
      w ∈ abelianProfinitePSylow p ↥(tateProfinite S.X₂ 0) ∧
      (tateProfiniteMap S.X₂ S.X₃ S.g 0).hom w = x := by
  -- Dichotomy on the `p`-divisibility of `#(G/·)` (⟺ pro-`p`-Sylow finiteness).
  rcases Classical.em (∀ n : ℕ, ∃ V : OpenNormalSubgroup G,
      (p ^ n : ℕ) ∣ Nat.card (G ⧸ (V : Subgroup G))) with hG | hG
  · -- Infinite pro-`p`-Sylow: `hp` holds, use the padic route.
    exact tateProfiniteδSeam_pSylow_ker_le_range_of_pDivisible
      S hS U₀ h₁ h₂ h₃ p hp hG hx hδ
  · -- Finite pro-`p`-Sylow: reduce to unconditional finite-layer exactness.
    exact tateProfiniteδSeam_pSylow_ker_le_range_of_finiteSylow
      S hS U₀ h₁ h₂ h₃ p hp hG hx hδ

end CFT.ProfiniteCohomology
