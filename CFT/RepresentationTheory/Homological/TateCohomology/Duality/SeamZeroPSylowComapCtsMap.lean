/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityPosPrimary

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteSeamZeroDelta

public import CFT.RepresentationTheory.Homological.ContCohomology.TateConnecting


/-!
# The continuous `p`-part seam connecting map `φ` (deg `0 → 1`) — substrate for `g₂`
(`dual-5-2-2-5-1-1-1`)

Task `dual-5-2-2-5-1-1-1`.  Build the genuinely seam-crossing continuous `p`-part
connecting map

    φ : ↥((abelianProfinitePSylow p ↥(tateProfinite A 0)).comap eTgtA.toAddMonoidHom)
          →ₜ+ ↥(AddCommGroup.primaryComponent (TateDisc R 1) p)

for the `ℤ`-free presentation `0 → R → F → A → 0` (`S = ShortComplex.mk ρ π`,
`A = S.X₃`, `R = S.X₁`).  Its topological `ℚ/ℤ`-dual is the `i = 2` boundary
connecting rung `g₂` (`dual-5-2-2-5-1-1`).  Because the source is the compact
profinite `p`-Sylow of `Ĥ⁰(G,A)` and the target the **discrete** `p`-primary
component of `Ĥ¹(G,R)`, `φ` cannot reuse the profinite `pSylowComapConnectingCtsMap`
(both degrees `≤ 0`): it is the degree-`0 → 1` `p`-primary seam substrate.

## Route (both "genuinely missing pieces" are assembleable from existing substrate)

The underlying additive map is the integral (`⊗ℤ_p`-free) degree-`0` seam
`tateProfiniteSeamZeroDelta` (`TateProfiniteSeamZeroDelta.lean`), the realization of
`tateProfiniteδPSeam`/`…SeamZero`, restricted to the `p`-Sylow.

* **Membership in `primaryComponent` (not just `abelianProfinitePSylow`).**  The
  KEY observation: `tateProfiniteSeamZeroDeltaHom` factors as
  `tateProfiniteπ A 0 le_rfl U₀ ≫ tateProfiniteδPSeamFixedLayer` — the limit
  projection onto the **fixed finite layer** `Ĥ⁰(G/U₀, A^{U₀})`, then the
  finite-group Tate boundary into `Ĥ¹(G,R)`.  The layer is finite
  (`finite_tateProfiniteLayer`), so on it `abelianProfinitePSylow = primaryComponent`
  (`abelianProfinitePSylow_eq_primaryComponent`).  Since `π` is an `AddMonoidHom` it
  carries the `p`-Sylow of `Ĥ⁰(G,A)` into the `p`-Sylow `= primaryComponent` of the
  finite layer (`map_mem_abelianProfinitePSylow`), and `δ_fixed` then preserves
  `primaryComponent` (`map_mem_primaryComponent`).  Hence `δ⁰` lands in
  `primaryComponent (Ĥ¹(G,R)) p` WITHOUT any `IsLevelCompact` hypothesis (which
  would be false for the `ℤ`-free `R`, `F`).
* **Continuity (compact source → discrete target = open kernel).**  Through the
  cone-leg law `hTgtπA`, `π ∘ eTgtA` equals the `ProfiniteGrp` limit projection
  `limit.π F U₀ ∘ Additive.toMul`, which is continuous into the finite (hence
  discrete) layer; the fixed-layer boundary out of a discrete finite group is
  automatically continuous, and `TateDisc R 1` carries the discrete topology.  So
  `φ` is continuous, exactly the SEAM-SCOPE GUARD "open kernel" fact.

## Reuse

* `tateProfiniteSeamZeroDelta`, `tateProfiniteSeamZeroDeltaHom` (`TateProfiniteSeamZeroDelta.lean`);
* `tateProfiniteδPSeamFixedLayer` (`TateConnecting.lean`);
* `tateProfiniteπ`, `tateProfiniteFiniteDiagram`, `tateProfiniteProfiniteGrp`,
  `finite_tateProfiniteLayer` (`Tate.lean`);
* `abelianProfinitePSylow`, `map_mem_abelianProfinitePSylow`,
  `abelianProfinitePSylow_eq_primaryComponent`, `map_mem_primaryComponent`,
  `AddCommGroup.primaryComponent` (`ProfinitePSylow.lean`);
* `TateDisc`, `ContinuousAddMonoidHom` (`TopologicalDual.lean`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ClassFieldTheory ContinuousCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

section SeamZeroComap

variable (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
  [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
  (U₀ : OpenNormalSubgroup G)
  (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
  (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] in
/-- **The seam boundary `δ⁰` carries `p`-Sylow into `primaryComponent`** (`dual:abstract`(ii)
Step 3, degree-`0` seam, `ℤ`-free presentation).  For `y` in the profinite `p`-Sylow of
`Ĥ⁰(G, S.X₃)`, the integral degree-`0` seam value `tateProfiniteSeamZeroDelta … y` lies in
the *discrete* `p`-primary component of `Ĥ¹(G, S.X₁)`.

Proof: `tateProfiniteSeamZeroDeltaHom = tateProfiniteπ … U₀ ≫ tateProfiniteδPSeamFixedLayer`
factors through the FIXED finite layer `Ĥ⁰(G/U₀, S.X₃^{U₀})` (`finite_tateProfiniteLayer`),
where `abelianProfinitePSylow = primaryComponent` (`abelianProfinitePSylow_eq_primaryComponent`).
`π` carries the source `p`-Sylow into the layer `p`-Sylow `= primaryComponent`
(`map_mem_abelianProfinitePSylow`), and `δ_fixed` preserves `primaryComponent`
(`map_mem_primaryComponent`).  No `IsLevelCompact` hypothesis is needed. -/
-- blueprint.tex dual:abstract (ii) Step 3 (δ⁰ sends Ĥ⁰(G,A)(p) into primaryComponent Ĥ¹(G,R)(p))
theorem tateProfiniteSeamZeroDelta_mem_primaryComponent (hp : p.Prime)
    (y : ↥(abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0))) :
    (tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p y : ↥(tateProfinite S.X₁ 1))
      ∈ AddCommGroup.primaryComponent ↥(tateProfinite S.X₁ 1) p := by
  have hfin : Finite ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
      (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) := finite_tateProfiniteLayer S.X₃ U₀ 0
  -- `π(y)` lands in the layer `p`-Sylow, which `= primaryComponent` on the finite layer.
  have hπ : (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom.toAddMonoidHom
        (y : ↥(tateProfinite S.X₃ 0))
      ∈ AddCommGroup.primaryComponent
          ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
            (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) p := by
    rw [← abelianProfinitePSylow_eq_primaryComponent hp]
    exact map_mem_abelianProfinitePSylow _ p y.property
  -- The seam value equals `δ_fixed(π(y))`.
  have hval : (tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p y : ↥(tateProfinite S.X₁ 1))
      = (tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃).hom.toAddMonoidHom
          ((tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom.toAddMonoidHom
            (y : ↥(tateProfinite S.X₃ 0))) := by
    rw [tateProfiniteSeamZeroDelta_apply, tateProfiniteSeamZeroDeltaHom, ModuleCat.hom_comp]
    rfl
  rw [hval]
  exact map_mem_primaryComponent _ p hπ

/-- **The `p`-part seam connecting map `φ` as an `AddMonoidHom`** (underlying map of the
`ContinuousAddMonoidHom` below).  From the `p`-Sylow comap subgroup of the `ProfiniteGrp`
incarnation of `Ĥ⁰(G, S.X₃)` into the discrete `p`-primary component of `Ĥ¹(G, S.X₁)`:
restrict `eTgtA` to the comap subgroup (landing in the `p`-Sylow by `AddSubgroup.mem_comap`),
apply the integral degree-`0` seam `tateProfiniteSeamZeroDelta`, and corestrict to
`primaryComponent` by `tateProfiniteSeamZeroDelta_mem_primaryComponent`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (p-part seam connecting map φ, underlying hom)
noncomputable def seamZeroPSylowComapHom (hp : p.Prime)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))) ≃+
        ↥(tateProfinite S.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgtA.toAddMonoidHom)
      →+ ↥(AddCommGroup.primaryComponent (TateDisc S.X₁ 1) p) :=
  have _ := hTgtπA
  ((tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p).comp
    ((eTgtA.toAddMonoidHom.comp
        ((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap
          eTgtA.toAddMonoidHom).subtype).codRestrict
        (abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0))
        (fun x => AddSubgroup.mem_comap.mp x.property))).codRestrict
    (AddCommGroup.primaryComponent (TateDisc S.X₁ 1) p)
    (fun _ => tateProfiniteSeamZeroDelta_mem_primaryComponent S hS U₀ h₁ h₂ h₃ p hp _)

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] in
/-- **Unfolding API for `seamZeroPSylowComapHom`** (the intended unfolding point, `rfl`):
its value at `x`, coerced into `TateDisc S.X₁ 1`, is the integral degree-`0` seam
`tateProfiniteSeamZeroDelta` at `eTgtA x` (in the `p`-Sylow by `AddSubgroup.mem_comap`). -/
theorem seamZeroPSylowComapHom_apply_coe (hp : p.Prime)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))) ≃+
        ↥(tateProfinite S.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (x : ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgtA.toAddMonoidHom)) :
    ((seamZeroPSylowComapHom S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA x : TateDisc S.X₁ 1))
      = tateProfiniteSeamZeroDelta S hS U₀ h₁ h₂ h₃ p
          ⟨eTgtA (x : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
            AddSubgroup.mem_comap.mp x.property⟩ :=
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] in
/-- **Coercion of the underlying seam hom.**  Definitional: the value of
`seamZeroPSylowComapHom` at `x`, coerced into `TateDisc S.X₁ 1 = ↥(tateProfinite S.X₁ 1)`,
equals the fixed-layer boundary applied to the layer projection of `eTgtA x`. -/
theorem seamZeroPSylowComapHom_coe (hp : p.Prime)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))) ≃+
        ↥(tateProfinite S.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (x : ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgtA.toAddMonoidHom)) :
    ((seamZeroPSylowComapHom S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA x : TateDisc S.X₁ 1))
      = (tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃).hom.toAddMonoidHom
          ((tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom.toAddMonoidHom
            (eTgtA (x : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))))) := by
  rw [seamZeroPSylowComapHom_apply_coe, tateProfiniteSeamZeroDelta_apply,
    tateProfiniteSeamZeroDeltaHom, ModuleCat.hom_comp]
  rfl

/-- **The continuous `p`-part seam connecting map `φ`** (`dual-5-2-2-5-1-1-1`, blueprint
`dual:abstract`(ii) Step 3).  The degree-`0 → 1` `p`-primary seam substrate: a
`ContinuousAddMonoidHom` from the compact `p`-Sylow comap subgroup of the `ProfiniteGrp`
incarnation of `Ĥ⁰(G, S.X₃)` into the **discrete** `p`-primary component of `Ĥ¹(G, S.X₁)`.

Underlying map `seamZeroPSylowComapHom` (the integral degree-`0` seam
`tateProfiniteSeamZeroDelta` restricted to `p`-parts).  Continuity (the SEAM-SCOPE GUARD
open-kernel fact) holds because, via the cone-leg law `hTgtπA`, the composite factors as
the `ProfiniteGrp` limit projection `limit.π F U₀ ∘ Additive.toMul` (continuous) into the
finite (discrete) fixed layer, followed by the fixed-layer boundary out of a discrete group
(automatically continuous) into the discrete `TateDisc S.X₁ 1`. -/
-- blueprint.tex dual:abstract (ii) Step 3 (continuous p-part seam connecting map φ, deg 0 → 1)
noncomputable def seamZeroPSylowComapCtsMap (hp : p.Prime)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))) ≃+
        ↥(tateProfinite S.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgtA.toAddMonoidHom)
      →ₜ+ ↥(AddCommGroup.primaryComponent (TateDisc S.X₁ 1) p) :=
  ⟨seamZeroPSylowComapHom S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA, by
    -- Continuity into the discrete `primaryComponent` subtype: reduce (`continuous_induced_rng`)
    -- to continuity of the coercion into `TateDisc S.X₁ 1` (discrete `⊥`).
    set F := tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ)) ⋙ forget₂ FiniteGrp ProfiniteGrp
      with hF
    have hfin : Finite ↥(F.obj U₀) :=
      (finite_tateProfiniteLayer S.X₃ U₀ 0 :
        Finite ↥((tateProfiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))).obj U₀))
    have hdisc : DiscreteTopology ↥(F.obj U₀) := Finite.instDiscreteTopology
    -- (1) `limit.π F U₀` is continuous (a `ProfiniteGrp` morphism), into the discrete layer.
    have hcont' : @Continuous _ _ _ (⊥ : TopologicalSpace ↥(F.obj U₀)) (⇑(limit.π F U₀)) := by
      rw [← DiscreteTopology.eq_bot (α := ↥(F.obj U₀))]
      exact (ProfiniteGrp.Hom.hom (limit.π F U₀)).continuous
    -- (2) The middle map `π ∘ eTgtA ∘ (·).val`, on the comap subtype, equals
    -- `limit.π F U₀ ∘ Additive.toMul ∘ (·).val` (cone-leg law `hTgtπA`).
    let tL : TopologicalSpace
        ↥((_root_.tateCohomologyFunctor (0 : ℤ)).obj
          (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) := ⊥
    have hmid : @Continuous _ _ _ tL
        (fun x : ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgtA.toAddMonoidHom) =>
          (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom.toAddMonoidHom
            (eTgtA (x : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))))) :=
      ((hcont'.comp continuous_toMul).comp continuous_subtypeVal).congr fun x =>
        (hTgtπA U₀ (Additive.toMul x.val)).symm
    -- (3) The fixed-layer boundary out of the discrete layer is continuous.
    have : @DiscreteTopology
        ↥((_root_.tateCohomologyFunctor (0 : ℤ)).obj
          (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) tL :=
      ⟨rfl⟩
    have hδ : @Continuous _ (TateDisc S.X₁ 1) tL _
        (⇑(tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃).hom.toAddMonoidHom) :=
      continuous_of_discreteTopology
    -- Assemble: coercion of `seamZeroPSylowComapHom` equals `δ_fixed ∘ π ∘ eTgtA ∘ (·).val`.
    exact continuous_induced_rng.mpr <| (hδ.comp hmid).congr fun x =>
      (seamZeroPSylowComapHom_coe S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA x).symm⟩

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] in
/-- **Unfolding API for `seamZeroPSylowComapCtsMap`** (the intended unfolding point, `rfl`):
the continuous map has the underlying additive map `seamZeroPSylowComapHom`. -/
theorem seamZeroPSylowComapCtsMap_apply (hp : p.Prime)
    (eTgtA : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))) ≃+
        ↥(tateProfinite S.X₃ 0))
    (hTgtπA : ∀ (U : OpenNormalSubgroup G)
        (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
        (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgtA (Additive.ofMul a))
          = limit.π (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))
              ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (x : ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgtA.toAddMonoidHom)) :
    seamZeroPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA x
      = seamZeroPSylowComapHom S hS U₀ h₁ h₂ h₃ p hp eTgtA hTgtπA x :=
  rfl

end SeamZeroComap

end TateCohomology
