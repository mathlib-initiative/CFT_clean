/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.SeamConnectingPrimary

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TateProfiniteOnePadicPrimaryBridge


/-!
# Seam range identification for the `Ĥ¹(R)(p)` node (`dual-5-3-1-1-2-2-2-1-2`)

The source-side half of the pre-dual seam exactness at `Ĥ¹(R)(p)`
(`dual-5-3-1-1-2-2-2-1`): identify the image of the mixed profinite/discrete seam
map `seamPSylowComapCtsMap` (`CFT/Duality/SeamConnectingPrimary.lean`) with the
image of the packaged `p`-only `p`-adic seam boundary
`tateProfiniteδPSeam` (`CFT/ProfiniteCohomology/TateConnecting.lean`), transported
through the target degree-`1` bridge
`e₁ = tateProfinitePadicOnePrimary_addEquiv S.X₁ p`
(`CFT/Duality/TateProfiniteOnePadicPrimaryBridge.lean`).

## Main declarations

* `TateCohomology.tateProfiniteδPSeam_range_eq_oneTmul_pSylow` — the profinite crux:
  the image of the `⊗ ℤ_p` seam boundary equals the set of simple tensors
  `1 ⊗ δSeam(w)` for `w` in the profinite `p`-Sylow of `Ĥ⁰(G,A'')`.  This is the
  make-or-break finite-layer localization (surjective `π₃` onto the finite fixed
  layer carries the `p`-Sylow onto the `p`-primary part), `hp`-free.  Proof
  deferred to `dual-5-3-1-1-2-2-2-1-2-1`.
* `TateCohomology.seamPSylowComapCtsMap_range_eq` — the deliverable range identity
  `range(seamPSylowComapCtsMap) = e₁ '' range(tateProfiniteδPSeam)`.

The reduction from the deliverable to the crux is machine-checked here: it
consumes the target bridge `e₁`'s `symm`-on-simple-tensors computation
(`tensor` factor `1 ⊗ y ↦ y` on the `p`-primary component, via
`torsionTensorPadicEquiv_symm_apply` and the carrier bridge), the
`abelianProfinitePSylow`-comap bijection carried by `eTgt₃`, and the identity
`TateDisc.equiv = AddEquiv.refl`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open ClassFieldTheory ContinuousCohomology TateCohomology

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- The statement's simple tensor has the plain `ℤ_[p] ⊗[ℤ] _` type, not the `extendScalars`
-- carrier of `tateProfinitePadic A p 1`; the two agree only by unfolding Mathlib's
-- `ModuleCat.restrictScalars`/`extendScalars` (annotated `upstream`).  Hence the proof goes
-- forward through `e₁.injective`, and `z` is pinned so `rw` need not assign it across carriers.
omit [TotallyDisconnectedSpace G] in
/-- The target degree-`1` bridge `e₁` on the `p`-primary component: its inverse
sends `y` to the simple tensor `1 ⊗ (y : Ĥ¹(G,A))` in `tateProfinitePadic A p 1`.
Follows from `torsionTensorPadicEquiv_symm_apply` (`.symm y = 1 ⊗ (y : X)`) and
the carrier bridge on simple tensors (`tateProfinitePadicOneCarrierEquiv_symm_tmul`). -/
theorem tateProfinitePadicOnePrimary_addEquiv_symm_apply
    (A : Rep ℤ G) [Module.Finite ℤ A] (p : ℕ) [Fact p.Prime]
    (y : ↥(AddCommGroup.primaryComponent (TateDisc A 1) p)) :
    (tateProfinitePadicOnePrimary_addEquiv A p).symm y
      = ((1 : ℤ_[p]) ⊗ₜ[ℤ] ((y : TateDisc A 1) : ↥(tateProfinite A 1))
            : ↥(tateProfinitePadic A p 1)) := by
  apply (tateProfinitePadicOnePrimary_addEquiv A p).injective
  rw [AddEquiv.apply_symm_apply, tateProfinitePadicOnePrimary_addEquiv_apply
      (z := ((1 : ℤ_[p]) ⊗ₜ[ℤ] ((y : TateDisc A 1) : ↥(tateProfinite A 1))
            : ↥(tateProfinitePadic A p 1))),
    tateProfinitePadicOneCarrierEquiv_tmul, ← AddEquiv.symm_apply_eq,
    torsionTensorPadicEquiv_symm_apply]

/-- **Generic `⊗ ℤ_p` carrier bridge.** For any `M : ModuleCat ℤ`, the carrier of
`(⊗ℤ_p).obj M` is `TensorProduct ℤ ((restrictScalars f).obj (of ℤ_p ℤ_p)) ↥M`
(`ModuleCat.extendScalars`); this additive equivalence transports the
`ℤ_[p]`-factor's `restrictScalars` `ℤ`-module structure to the canonical one,
identifying it with `ℤ_[p] ⊗[ℤ] ↥M` (the source of the abstract torsion bridge
`torsionTensorPadicEquiv`).  Generic mirror of `tateProfinitePadicOneCarrierEquiv`,
kept generic so the finite-layer localization can apply the torsion base-change
bridge to the fixed layer `L = Ĥ⁰(G/U₀, A''^{U₀})`. -/
noncomputable def extendScalarsPadicCarrierEquiv (M : ModuleCat.{0} ℤ) (p : ℕ)
    [Fact p.Prime] :
    ↥((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj M) ≃+
      (@TensorProduct ℤ _ ℤ_[p] ↥M _ _ _ (AddCommGroup.toIntModule ↥M)) :=
  ((TensorProduct.congr
    (show ((ModuleCat.restrictScalars (Int.castRingHom ℤ_[p])).obj
          (ModuleCat.of ℤ_[p] ℤ_[p])) ≃ₗ[ℤ] ℤ_[p]
        from AddEquiv.toIntLinearEquiv (AddEquiv.refl ℤ_[p]))
    (LinearEquiv.refl ℤ ↥M)).toAddEquiv).trans
      (tensorRightModCast p ↥M M.isModule (AddCommGroup.toIntModule _))

/-- The generic carrier bridge is the identity on simple tensors. -/
@[simp]
theorem extendScalarsPadicCarrierEquiv_tmul (M : ModuleCat.{0} ℤ) (p : ℕ) [Fact p.Prime]
    (s : ℤ_[p]) (x : ↥M) :
    extendScalarsPadicCarrierEquiv M p
        (s ⊗ₜ[ℤ] x : ↥((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj M))
      = @TensorProduct.tmul ℤ _ ℤ_[p] ↥M _ _ _ (AddCommGroup.toIntModule _) s x := by
  rfl

/-- The inverse generic carrier bridge on simple tensors. -/
@[simp]
theorem extendScalarsPadicCarrierEquiv_symm_tmul (M : ModuleCat.{0} ℤ) (p : ℕ)
    [Fact p.Prime] (s : ℤ_[p]) (x : ↥M) :
    (extendScalarsPadicCarrierEquiv M p).symm
        (@TensorProduct.tmul ℤ _ ℤ_[p] ↥M _ _ _ (AddCommGroup.toIntModule _) s x)
      = (s ⊗ₜ[ℤ] x : ↥((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj M)) := by
  apply (extendScalarsPadicCarrierEquiv M p).injective
  rw [AddEquiv.apply_symm_apply, extendScalarsPadicCarrierEquiv_tmul]

variable (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
  [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
  (U₀ : OpenNormalSubgroup G)
  (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
  (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G)) (p : ℕ) (hp : p.Prime) [Fact p.Prime]
  (eTgt₃ : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))
      ≃+ ↥(tateProfinite S.X₃ 0))
  (hTgtπ₃ : ∀ (U : OpenNormalSubgroup G)
      (a : ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ)))),
      (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U) (eTgt₃ (Additive.ofMul a))
        = limit.π
            (tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ)) ⋙ forget₂ FiniteGrp ProfiniteGrp)
            U a)

omit [TotallyDisconnectedSpace G] [Fact (Nat.Prime p)] in
/-- The coercion of a value of the seam connecting map: `seamPSylowComapCtsMap y`,
as an element of `Ĥ¹(G,A')`, is `δSeam(eTgt₃ y)` (the `TateDisc.equiv` recasting is
the identity). Definitional. -/
theorem seamPSylowComapCtsMap_apply_coe
    (y : ↥((abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgt₃.toAddMonoidHom)) :
    ((seamPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgt₃ hTgtπ₃ y :
        ↥(AddCommGroup.primaryComponent (TateDisc S.X₁ 1) p)) : TateDisc S.X₁ 1)
      = (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom (eTgt₃ (y : _)) := rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑S.X₁] [Module.Finite ℤ ↑S.X₂]
  [Fact (Nat.Prime p)] in
include hp in
/-- **Finite-layer `p`-Sylow lift** (deferred to `dual-5-3-1-1-2-2-2-1-2-1-1`).
The integral limit projection `π₃ = tateProfiniteπ S.X₃ 0 le_rfl U₀` from the
profinite degree-`0` Tate group `Ĥ⁰(G, A'')` onto the finite fixed layer
`L = Ĥ⁰(G/U₀, A''^{U₀})` carries the profinite `p`-Sylow
`abelianProfinitePSylow p Ĥ⁰(G, A'')` **onto** the `p`-primary component `L(p)`:
every `y ∈ L(p)` is `π₃ w` for some `w` in the `p`-Sylow.  This is the standard
profinite-abelian structure fact (compact `p`-Sylow lift `exists_mem_pSylow_map_eq`
through the continuous surjection `π₃`, `tateProfiniteπ_zero_surjective`); on the
finite layer `abelianProfinitePSylow = primaryComponent`
(`abelianProfinitePSylow_eq_primaryComponent`).  No `p^∞ ∣ #(G/V)` hypothesis is
needed (`hp`-free). -/
-- blueprint.tex profinite-cohom:tate-les (p-primary seam, source `p`-Sylow lift, i = 0)
-- blueprint.tex profinite-cohom:topology (ii) (limit projection onto a finite layer)
-- Length (~70 lines): necessary as written.  The mathematics is one call to the extracted
-- compact lift `exists_mem_pSylow_map_eq`; the rest is plumbing it forces: the discrete
-- topology/compactness/topological-group instances on the finite fixed layer and the
-- continuity of `π₃ ∘ eTgtA` read off the cone-leg law `T.π_apply`.  That continuity block is
-- the same argument as the continuity field of `seamZeroPSylowComapCtsMap`
-- (`SeamZeroPSylowComapCtsMap.lean`), which takes the leg law as a hypothesis instead of the
-- `tateProfiniteTransportGrp` datum; a shared "layer projection is continuous into `⊥`" lemma
-- next to `tateProfiniteTransportGrp` is the extraction to make when a third consumer appears.
-- The strategy is direct (surjective `π₃` + compact `p`-Sylow lift), not circular.
theorem tateProfiniteπ_zero_pSylow_lift
    (y : AddCommGroup.primaryComponent
        ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
          (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) p) :
    ∃ w ∈ abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0),
      (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom w
        = (y : (_root_.tateCohomologyFunctor (0 : ℤ)).obj
              (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) := by
  -- Abbreviation for the finite fixed layer `L = Ĥ⁰(G/U₀, A''^{U₀})`.  We keep it a
  -- transparent `let` (via `show`) rather than `set`, to avoid reverting `y`.
  have hfin : Finite ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
      (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) := finite_tateProfiniteLayer S.X₃ U₀ 0
  -- Canonical projection-compatible transport datum for the profinite structure on
  -- `Ĥ⁰(G, A'')` (`tateProfiniteTransportGrp`): supplies the `AddEquiv` `eTgtA` from the
  -- compact `ProfiniteGrp` incarnation together with the cone-leg law `π_apply`.
  set T := tateProfiniteTransportGrp S.X₃ 0 (le_refl (0 : ℤ)) with hT
  set eTgtA := T.addEquiv with heTgtA
  -- Discrete topology on the finite fixed layer (compact Hausdorff abelian, as a
  -- finite space) so the compact `p`-Sylow lift applies.
  let tL : TopologicalSpace ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
      (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) := ⊥
  have : DiscreteTopology ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
      (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) := ⟨rfl⟩
  have : CompactSpace ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
      (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) := Finite.compactSpace
  have : IsTopologicalAddGroup ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
      (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  -- The continuous additive map `f = π₃ ∘ eTgtA` from the compact incarnation onto
  -- the finite discrete layer.
  set f : Additive ↥(tateProfiniteProfiniteGrp S.X₃ 0 (le_refl (0 : ℤ))) →+
      ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
        (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) :=
    (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom.toAddMonoidHom.comp
      eTgtA.toAddMonoidHom with hfdef
  set F := tateProfiniteFiniteDiagram S.X₃ 0 (le_refl (0 : ℤ)) ⋙ forget₂ FiniteGrp ProfiniteGrp
    with hF
  have hfinF : Finite ↥(F.obj U₀) :=
    (finite_tateProfiniteLayer S.X₃ U₀ 0 :
      Finite ↥((tateProfiniteDiagram S.X₃ 0 (le_refl (0 : ℤ))).obj U₀))
  have hdiscF : DiscreteTopology ↥(F.obj U₀) := Finite.instDiscreteTopology
  -- Continuity of `f`: via `π_apply`, `f = limit.π F U₀ ∘ Additive.toMul` into the
  -- finite (discrete) layer, and `limit.π F U₀` is a `ProfiniteGrp` morphism.
  have hcont : Continuous (⇑(limit.π F U₀)) := (ProfiniteGrp.Hom.hom (limit.π F U₀)).continuous
  have hcont' : @Continuous _ _ _ (⊥ : TopologicalSpace ↥(F.obj U₀)) (⇑(limit.π F U₀)) := by
    rw [← DiscreteTopology.eq_bot (α := ↥(F.obj U₀))]; exact hcont
  have hfcont : Continuous ⇑f := by
    have hfun : (⇑f) = (fun a => limit.π F U₀ (Additive.toMul a)) := by
      funext a
      exact T.π_apply U₀ (Additive.toMul a)
    rw [hfun]
    exact hcont'.comp continuous_toMul
  -- `y` lies in `pSylow(L)` (= `primaryComponent` on the finite layer) …
  have hyS : (y : (_root_.tateCohomologyFunctor (0 : ℤ)).obj
      (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G)))
      ∈ abelianProfinitePSylow p ((_root_.tateCohomologyFunctor (0 : ℤ)).obj
          (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G))) :=
    (abelianProfinitePSylow_eq_primaryComponent hp _).ge y.property
  -- … and in `range f` (`π₃` surjective, `eTgtA` an `AddEquiv`).
  have hyR : (y : (_root_.tateCohomologyFunctor (0 : ℤ)).obj
      (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G)))
      ∈ Set.range ⇑f := by
    obtain ⟨s, hs⟩ := tateProfiniteπ_zero_surjective S.X₃ U₀ (y : _)
    refine ⟨eTgtA.symm s, ?_⟩
    rw [hfdef]
    change (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom.toAddMonoidHom
        (eTgtA (eTgtA.symm s)) = (y : _)
    rw [eTgtA.apply_symm_apply]
    exact hs
  -- The compact `p`-Sylow lift produces a `p`-Sylow preimage `m₁`.
  obtain ⟨m₁, hm₁mem, hm₁eq⟩ := exists_mem_pSylow_map_eq f hfcont hp hyS hyR
  refine ⟨eTgtA m₁, ?_, ?_⟩
  · -- `eTgtA m₁ ∈ pSylow(Ĥ⁰(G, A''))`, via `comap_abelianProfinitePSylow_addEquiv`.
    have hcomap := comap_abelianProfinitePSylow_addEquiv eTgtA p
    rw [← hcomap] at hm₁mem
    exact AddSubgroup.mem_comap.mp hm₁mem
  · -- `π₃ (eTgtA m₁) = f m₁ = y`.
    simpa only [hfdef, AddMonoidHom.coe_comp, Function.comp_apply,
      AddEquiv.coe_toAddMonoidHom, LinearMap.toAddMonoidHom_coe] using hm₁eq

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑S.X₁] [Module.Finite ℤ ↑S.X₂]
  [Module.Finite ℤ ↑S.X₃] [Fact (Nat.Prime p)] in
/-- The seam boundary is the layer projection followed by the fixed-layer boundary
(both unfold to the same composite; unfolding point for `tateProfiniteδSeam`). -/
private theorem tateProfiniteδSeam_eq_π_comp_fixedLayer :
    tateProfiniteδSeam S hS U₀ h₁ h₂ h₃
      = tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀
        ≫ tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃ := by
  rw [tateProfiniteδSeam, tateProfiniteδPSeamFixedLayer]

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑S.X₁] [Module.Finite ℤ ↑S.X₂] in
/-- **`⊆` half of the profinite crux (deferred).** Every element of the image of
the `p`-only `p`-adic seam boundary is a simple tensor `1 ⊗ δSeam(w)` for some `w`
in the profinite `p`-Sylow of `Ĥ⁰(G,A'')`.

Route (`hp`-free; deferred to `dual-5-3-1-1-2-2-2-1-2-1-1`):
`tateProfiniteδPSeam = (⊗ℤ_p)(δSeam)` and `δSeam = π₃ ≫ δFL` with `π₃` surjective
onto the **finite** fixed layer `L = Ĥ⁰(G/U₀,A''^{U₀})`, so a range element is
`(⊗ℤ_p)(δFL)(u)` with `u ∈ ℤ_p ⊗ L`.  `L` finite/torsion gives the carrier bridge
`ℤ_p ⊗ L ≅ L(p)` (`torsionTensorPadicInv_surjective`): `u = 1 ⊗ l`, `l ∈ L(p)`,
hence the element is `1 ⊗ δFL(l)`.  Finally the finite-layer `p`-Sylow lift
`tateProfiniteπ_zero_pSylow_lift` writes `l = π₃ w`, `w` in the `p`-Sylow, and
`δFL(π₃ w) = δSeam(w)`.  The base-change identifications route through explicit
carrier equivalences (the `↑((⊗ℤ_p).obj L)` vs `ℤ_p ⊗ L` carrier mismatch is not
definitional — cf. `tateProfinitePadicOneCarrierEquiv`). -/
-- blueprint.tex profinite-cohom:tate-les (p-primary seam Ĥ⁰(G,A'')(p) → H¹(G,A')(p), i = 0)
-- Length (~50 lines): necessary.  Three steps, each already delegated to an extracted
-- lemma — the base-change factoring (`tateProfiniteδPSeam_eq_map_δSeam`,
-- `tateProfiniteδSeam_eq_π_comp_fixedLayer`), the torsion carrier bridge
-- (`extendScalarsPadicCarrierEquiv`, `torsionTensorPadicInv_surjective`) and the finite-layer
-- lift (`tateProfiniteπ_zero_pSylow_lift`); what remains is gluing them along the carrier
-- equivalences.  No construction is at fault and the route is not circular.
theorem tateProfiniteδPSeam_range_subset_oneTmul_pSylow :
    Set.range ⇑(tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p).hom
      ⊆ {z : ↥(tateProfinitePadic S.X₁ p 1) |
          ∃ w ∈ abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0),
            z = ((1 : ℤ_[p]) ⊗ₜ[ℤ] (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom w
                  : ↥(tateProfinitePadic S.X₁ p 1))} := by
  have hp : p.Prime := Fact.out
  -- The fixed finite layer `L = Ĥ⁰(G/U₀, A''^{U₀})` (a `ModuleCat ℤ`).
  set L : ModuleCat.{0} ℤ :=
    (_root_.tateCohomologyFunctor (0 : ℤ)).obj
      (Rep.quotientToInvariants S.X₃ (U₀ : Subgroup G)) with hL
  have hfin : Finite ↥L := finite_tateProfiniteLayer S.X₃ U₀ 0
  have hLtors : IsAddTorsion ↥L := isAddTorsion_of_finite
  rintro x ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq]
  -- STEP A (pointwise): `δPSeam = (⊗ℤ_p)(π₃) ≫ (⊗ℤ_p)(δFL)`, so the range element
  -- is `(⊗ℤ_p)(δFL) u` with `u = (⊗ℤ_p)(π₃) t ∈ ↥((⊗ℤ_p).obj L)`.  The factoring is
  -- proved at the **integral-side** carrier type (`ext.obj (tateProfinite S.X₃ 0)`),
  -- where `ModuleCat.comp_apply` fires cleanly, and then applied to `t` by defeq.
  have hfac : (tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p).hom t
        = ((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
              (tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃)).hom
            (((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
              (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀)).hom t) := by
    rw [tateProfiniteδPSeam_eq_map_δSeam]
    -- Restate the `.hom` at the integral-side carrier index `ext.obj (tateProfinite …)`
    -- (defeq to `tateProfinitePadic …`), where `Functor.map_comp` + `comp_apply` fire
    -- without the `tateProfinitePadic`-Hom instance-transparency wall.
    change ((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
            (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃)).hom t = _
    rw [tateProfiniteδSeam_eq_π_comp_fixedLayer, Functor.map_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply]
  rw [hfac]
  set u := ((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).map
      (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀)).hom t with hu
  -- Finite ⟹ torsion, so the carrier of `(⊗ℤ_p).obj L` is `L(p)` (every element a
  -- simple tensor `1 ⊗ y`, `y ∈ L(p)`): transport `u` through the carrier bridge and
  -- apply `torsionTensorPadicInv_surjective`.
  obtain ⟨y, hy⟩ := torsionTensorPadicInv_surjective hLtors p
    (extendScalarsPadicCarrierEquiv L p u)
  rw [torsionTensorPadicInv_apply] at hy
  have hueq : u = ((1 : ℤ_[p]) ⊗ₜ[ℤ] (y : ↥L)
      : ↥((ModuleCat.extendScalars (Int.castRingHom ℤ_[p])).obj L)) := by
    have h := congrArg (extendScalarsPadicCarrierEquiv L p).symm hy.symm
    rwa [AddEquiv.symm_apply_apply, extendScalarsPadicCarrierEquiv_symm_tmul] at h
  -- Lift `y ∈ L(p)` to `w` in the source `p`-Sylow (finite-layer `p`-Sylow lift).
  obtain ⟨w, hwmem, hweq⟩ := tateProfiniteπ_zero_pSylow_lift S U₀ p hp y
  refine ⟨w, hwmem, ?_⟩
  -- `(⊗ℤ_p)(δFL)(1 ⊗ y) = 1 ⊗ δFL(y) = 1 ⊗ δSeam(w)`.
  have hval : (tateProfiniteδPSeamFixedLayer S hS U₀ h₁ h₂ h₃).hom (y : ↥L)
      = (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom w := by
    have hys : (y : ↥L) = (tateProfiniteπ S.X₃ 0 (le_refl (0 : ℤ)) U₀).hom w := hweq.symm
    rw [hys, tateProfiniteδSeam_eq_π_comp_fixedLayer, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hueq]
  refine (ModuleCat.ExtendScalars.map_tmul _ _ _ _).trans ?_
  rw [hval]
  rfl

omit [TotallyDisconnectedSpace G] [Module.Finite ℤ ↑S.X₁] [Module.Finite ℤ ↑S.X₂] in
/-- **The profinite crux.** The image of the `p`-only `p`-adic seam boundary
equals the set of simple tensors `1 ⊗ δSeam(w)` for `w` ranging over the profinite
`p`-Sylow of `Ĥ⁰(G,A'')`.

Machine-checked reduction: the `⊇` inclusion (every `1 ⊗ δSeam(w)` is in the image,
via the preimage `1 ⊗ w` and `(⊗ℤ_p)(δSeam)(1 ⊗ w) = 1 ⊗ δSeam(w)` on the simple
tensor — `tateProfiniteδPSeam_eq_map_δSeam` + `ModuleCat.ExtendScalars.map_tmul`) is
discharged here; the `⊆` inclusion is
`tateProfiniteδPSeam_range_subset_oneTmul_pSylow` (deferred to
`dual-5-3-1-1-2-2-2-1-2-1-2`, the finite-layer localization + `p`-Sylow lift). -/
-- blueprint.tex profinite-cohom:tate-les (p-primary seam Ĥ⁰(G,A'')(p) → H¹(G,A')(p), i = 0)
theorem tateProfiniteδPSeam_range_eq_oneTmul_pSylow :
    Set.range ⇑(tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p).hom
      = {z : ↥(tateProfinitePadic S.X₁ p 1) |
          ∃ w ∈ abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0),
            z = ((1 : ℤ_[p]) ⊗ₜ[ℤ] (tateProfiniteδSeam S hS U₀ h₁ h₂ h₃).hom w
                  : ↥(tateProfinitePadic S.X₁ p 1))} := by
  refine Set.Subset.antisymm
    (tateProfiniteδPSeam_range_subset_oneTmul_pSylow S hS U₀ h₁ h₂ h₃ p) ?_
  -- `⊇`: `1 ⊗ δSeam(w)` is the image of the simple tensor `1 ⊗ w`.
  rintro z ⟨w, _hwmem, rfl⟩
  refine ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] w, ?_⟩
  rw [tateProfiniteδPSeam_eq_map_δSeam]
  exact ModuleCat.ExtendScalars.map_tmul _ _ _ _

omit [TotallyDisconnectedSpace G] in
/-- **Seam range identification** (`dual:abstract`(ii) Step 3, source image half at
`Ĥ¹(R)(p)`).  The image of the mixed profinite/discrete seam map equals the image
of the packaged `p`-only `p`-adic seam boundary `tateProfiniteδPSeam`, transported
through the target degree-`1` bridge `e₁ = tateProfinitePadicOnePrimary_addEquiv`.

Reduction (machine-checked here) to the profinite crux
`tateProfiniteδPSeam_range_eq_oneTmul_pSylow`: pull the deliverable back through
`e₁` (an `AddEquiv`); the seam map's value `δSeam(eTgt₃ y)` pulls back to the
simple tensor `1 ⊗ δSeam(eTgt₃ y)`, and `eTgt₃` bijects the `p`-Sylow comap source
with the `p`-Sylow of `Ĥ⁰(G,A'')`, so the pullback of `range(seam)` is exactly the
crux set. -/
-- blueprint.tex profinite-cohom:tate-les (p-primary seam Ĥ⁰(G,A'')(p) → H¹(G,A')(p), i = 0)
-- blueprint.tex dual:abstract (ii) Step 3 (pre-dual seam exactness at Ĥ¹(R)(p), source image half)
theorem seamPSylowComapCtsMap_range_eq :
    Set.range ⇑(seamPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgt₃ hTgtπ₃)
      = (tateProfinitePadicOnePrimary_addEquiv S.X₁ p) ''
          (Set.range ⇑(tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p).hom) := by
  -- Pull the RHS back through `e₁`: it suffices to prove that `range(δPSeam)`
  -- equals the `e₁.symm`-image of `range(seam)`.
  have hkey : Set.range ⇑(tateProfiniteδPSeam S hS U₀ h₁ h₂ h₃ p).hom
      = (tateProfinitePadicOnePrimary_addEquiv S.X₁ p).symm ''
          Set.range ⇑(seamPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgt₃ hTgtπ₃) := by
    rw [tateProfiniteδPSeam_range_eq_oneTmul_pSylow S hS U₀ h₁ h₂ h₃ p]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨w, hw, rfl⟩
      -- `w ∈ p`-Sylow, so `eTgt₃.symm w` lies in the comap source.
      have hmem : eTgt₃.symm w ∈
          (abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0)).comap eTgt₃.toAddMonoidHom := by
        rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
        exact hw
      refine ⟨seamPSylowComapCtsMap S hS U₀ h₁ h₂ h₃ p hp eTgt₃ hTgtπ₃ ⟨eTgt₃.symm w, hmem⟩,
        ⟨⟨eTgt₃.symm w, hmem⟩, rfl⟩, ?_⟩
      rw [tateProfinitePadicOnePrimary_addEquiv_symm_apply,
        seamPSylowComapCtsMap_apply_coe, AddEquiv.apply_symm_apply]
    · rintro ⟨t, ⟨y, rfl⟩, rfl⟩
      -- `eTgt₃ y` lies in the `p`-Sylow (membership of the comap source).
      have hw : eTgt₃ (y : _) ∈ abelianProfinitePSylow p ↥(tateProfinite S.X₃ 0) := by
        have := y.property
        rwa [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom] at this
      refine ⟨eTgt₃ (y : _), hw, ?_⟩
      rw [tateProfinitePadicOnePrimary_addEquiv_symm_apply, seamPSylowComapCtsMap_apply_coe]
  rw [hkey]
  -- `e₁ '' (e₁.symm '' s) = s`.
  rw [Set.image_image]
  simp only [AddEquiv.apply_symm_apply, Set.image_id']

end TateCohomology
