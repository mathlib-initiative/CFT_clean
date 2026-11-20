/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.LayerShortExact

public import CFT.RepresentationTheory.Homological.ContCohomology.CupColimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.HomStationaryLeg


/-!
# `W`-level biproduct iso `res_W Hom(F,C) ≅ ⨁ res_W C` for a free f.g. `F` trivial on `W`

For `F C : Rep ℤ G` with `F` finite free over `ℤ` (rank `r = finrank ℤ F`)
and an open subgroup `W ≤ G` acting **trivially** on `F`
(`ContinuousCohomology.IsFixedBy F W`), we build a `Rep ℤ ↥W` isomorphism

    Rep.res W.subtype ((Rep.ihom F).obj C) ≅ ⨁ (i : Fin r), Rep.res W.subtype C.

With the Mathlib conjugation action
`((Rep.ihom F).obj C).ρ g x = C.ρ g ∘ₗ x ∘ₗ F.ρ g⁻¹` (`ihom_obj_ρ_apply`,
`Mathlib/RepresentationTheory/Rep/Basic.lean`), when `F.ρ w = id` for all `w ∈ W`
the `F.ρ g⁻¹` factor disappears on `↥W`, so the conjugation action collapses to
the **diagonal** `C`-action on `Hom_ℤ(F,C) ≅ C^r` (identified via `b`).  This is
the honest *local* replacement for the FALSE global `Hom(F,C) ≅ C^r` in
`Rep ℤ G` (the global conjugation action does not collapse — refuted in
`dual-5-3-1-1-6-1-1-2-3-2-3`'s notes).

The iso is built directly on carriers via `b`:

* the projection `freeBiproductProj … i` evaluates `x ↦ x (b i)` (`↥W`-equivariant
  because `w⁻¹` fixes `b i`);
* the inclusion `freeBiproductIncl … i` sends `c ↦ (v ↦ b.coord i v • c)`
  (`↥W`-equivariant because `w⁻¹` fixes every `v`).

Their biproduct assembly is an inverse pair (`b`-reconstruction on one side,
`biproduct.ι_π` matrix identity on the other).

We also record that `(Rep.ihom F).obj C = Hom(F,C)` is **discrete** when `F`, `C`
are discrete and `F` is finite over `ℤ`: a `Hom`-element `x` is fixed by `g` once
`g` fixes the finitely many `x eᵢ` in `C` and the generators `eᵢ` in `F`, and a
finite intersection of open stabilisers is open.

## Route / reuse

* Adapts the carrier-level construction of `homFixedRepIso` (`FiniteLayerHomTN`)
  and `genuineHomFixedRepIso` (`GenuineHomFixedRepIso`); the `Rep.ihom` functor and
  `ihom_obj_ρ_apply` are reused from Mathlib (not rebuilt).
* `stabSubgroup` / `IsDiscrete` / `IsFixedBy` are reused from
  `ContinuousCohomology`.
* Biproducts are the Mathlib `⨁`/`biproduct` in the abelian category `Rep ℤ ↥W`.

Faithful to `blueprint.tex cf:tate-les-lc-surj` (free-part contribution).  No new
`sorry`/`axiom`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep
open ContinuousCohomology (IsFixedBy IsDiscrete stabSubgroup coe_stabSubgroup mem_stabSubgroup)

namespace ClassFieldTheory

universe u

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section BiproductIso

-- `Rep ℤ ↥W` has finite biproducts (derived from finite products); needed for the
-- `⨁`-decomposition target below.  One named local instance instead of `port-source`'s
-- file-level `attribute [local instance]` (port standard rule 1).
local instance instHasFiniteBiproductsRepIntDualFreeBiproductIso (H : Type) [Group H] :
    HasFiniteBiproducts (Rep ℤ H) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable (F C : Rep ℤ G) [Module.Finite ℤ F] [Module.Free ℤ F]
  (W : Subgroup G) (htriv : IsFixedBy F W)

/-- **`W`-level biproduct iso.**  For `F C : Rep ℤ G` with `F` finite free over
`ℤ` and `W` acting trivially on `F` (`htriv : IsFixedBy F W`), the conjugation
action on `Hom_ℤ(F,C)` collapses on `↥W` to the diagonal `C`-action, giving a
`Rep ℤ ↥W` isomorphism

    res_W Hom(F,C) ≅ ⨁ (i : Fin (rank F)), res_W C.

The restriction `res_W (Hom(F,C))` is (definitionally) the internal hom
`Hom(res_W F, res_W C)` in `Rep ℤ ↥W`, on which `res_W F` carries the *trivial*
`↥W`-action (that is exactly `IsFixedBy F W`); so this is an instance of the
trivial-free biproduct decomposition `ihomTrivialFreeBiprodIso`. -/
-- blueprint.tex cf:tate-les-lc-surj (free-part contribution: honest local `Hom(F,C) ≅ C^r`)
noncomputable def freeBiproductResIso :
    Rep.res W.subtype ((Rep.ihom F).obj C) ≅
      ⨁ fun _ : Fin (@Module.finrank ℤ ↑(Rep.res W.subtype F) _ _
          (Rep.res W.subtype F).hV2) =>
        Rep.res W.subtype C := by
  -- The representation's own `ℤ`-module structure `(res W F).hV2` is only propositionally
  -- equal to `AddCommGroup.toIntModule`; transport the `Finite`/`Free` witnesses onto it,
  -- exactly as `isZero_tateCohomology_ihom_trivialFree` (`HomStationaryLeg`) does.
  -- Since Mathlib #44219 the ambient witnesses are already over `F.hV2`, which `Rep.res` keeps.
  haveI hfin : @Module.Finite ℤ ↑(Rep.res W.subtype F) _ _ (Rep.res W.subtype F).hV2 := by
    convert (inferInstance : Module.Finite ℤ ↑F) using 2
  haveI hfree : @Module.Free ℤ ↑(Rep.res W.subtype F) _ _ (Rep.res W.subtype F).hV2 := by
    convert (inferInstance : Module.Free ℤ ↑F) using 2
  exact @ihomTrivialFreeBiprodIso ℤ _ _ ↥W _ (Rep.res W.subtype F) (Rep.res W.subtype C)
    hfin hfree (fun w a => htriv a (W.subtype w) w.property)

end BiproductIso

section Discrete

variable {F C : Rep ℤ G}

omit [IsTopologicalGroup G] in
/-- Auxiliary: for a discrete `A`, a finite set of vectors `t` admits a single open
subgroup contained in every stabiliser `stabSubgroup A a` (`a ∈ t`) — the finite
intersection of the open stabilisers. -/
theorem exists_open_le_stabSubgroup (A : Rep ℤ G) (hA : IsDiscrete A) (t : Finset A.V) :
    ∃ V : Subgroup G, IsOpen (V : Set G) ∧ ∀ a ∈ t, V ≤ stabSubgroup A a := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, by simp⟩
  | @insert a s _ ih =>
      obtain ⟨V, hVo, hVle⟩ := ih
      refine ⟨stabSubgroup A a ⊓ V, ?_, ?_⟩
      · rw [Subgroup.coe_inf, coe_stabSubgroup]
        exact (hA a).inter hVo
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact fun g hg => (Subgroup.mem_inf.mp hg).1
        · exact fun g hg => hVle x hxs (Subgroup.mem_inf.mp hg).2

-- blueprint.tex cf:tate-les-lc-surj (finite-layer / continuous-H¹ engine on `Hom(F,C)`)
/-- **`Hom(F,C)` is discrete.**  For `F`, `C` discrete `G`-modules with `F` finite
over `ℤ`, the internal hom `(Rep.ihom F).obj C = Hom_ℤ(F,C)` (carrying the
conjugation action) is discrete: a homomorphism `x` is fixed by `g` once `g` fixes
the finitely many generators `eᵢ` of `F` and the values `x eᵢ` in `C`, and a finite
intersection of open stabilisers is open. -/
theorem isDiscrete_ihom (hF : IsDiscrete F) (hC : IsDiscrete C) [Module.Finite ℤ F] :
    IsDiscrete ((Rep.ihom F).obj C) := by
  -- Length (46 lines, ~a third comments): necessary — finite generation of `F`, two
  -- stabiliser intersections (already extracted as `exists_open_le_stabSubgroup`) and a
  -- pointwise check on generators via `LinearMap.ext_on`. No further general lemma; the
  -- strategy is the textbook one, not circular.
  classical
  -- Finite generating set of `F` (obtained *before* pinning the module structure,
  -- so it uses the ambient `Module.Finite` hypothesis).
  obtain ⟨s, hs0⟩ := (inferInstance : Module.Finite ℤ F).fg_top
  -- Work throughout with the representations' *own* `ℤ`-module structures `F.hV2`,
  -- `C.hV2` (matching the internal-hom carrier and `Rep.ihom_obj_ρ_apply`), pinning
  -- them as the ambient instances so `ext_on` and the element coercion all land on
  -- the same side of the `AddCommGroup.toIntModule` vs `hV2` diamond.
  let : Module ℤ (↑F : Type _) := F.hV2
  let : Module ℤ (↑C : Type _) := C.hV2
  -- Transport the span equation onto `F.hV2`.
  -- already over `F.hV2` since Mathlib #44219
  have hs : @Submodule.span ℤ ↑F _ _ F.hV2 (↑s) = ⊤ := hs0
  intro x
  -- The carrier of `(Rep.ihom F).obj C` is definitionally `↑F →ₗ[ℤ] ↑C`, so `φ := x`
  -- is a plain `rfl`.
  let φ : ↑F →ₗ[ℤ] ↑C := x
  suffices h : ∃ V : Subgroup G, IsOpen (V : Set G) ∧
      V ≤ stabSubgroup ((Rep.ihom F).obj C) x by
    obtain ⟨V, hVo, hVle⟩ := h
    rw [← coe_stabSubgroup]
    exact Subgroup.isOpen_mono hVle hVo
  obtain ⟨V₁, hV₁o, hV₁⟩ := exists_open_le_stabSubgroup F hF s
  obtain ⟨V₂, hV₂o, hV₂⟩ :=
    exists_open_le_stabSubgroup C hC (s.image (fun e => φ e))
  refine ⟨V₁ ⊓ V₂, ?_, ?_⟩
  · rw [Subgroup.coe_inf]; exact hV₁o.inter hV₂o
  · intro g hg
    obtain ⟨hg₁, hg₂⟩ := Subgroup.mem_inf.mp hg
    -- goal: ((Rep.ihom F).obj C).ρ g x = x
    rw [mem_stabSubgroup]
    -- `erw`: `Rep.ihom_obj_ρ_apply` states its LHS with the coercion at
    -- `Representation k G (A →ₗ[k] B)`, the goal's `.ρ g` coerces at the `Rep` carrier
    -- (`rw` reports "did not find an occurrence"); `simp only` misses the same way.
    erw [Rep.ihom_obj_ρ_apply]
    refine LinearMap.ext_on hs fun e he => ?_
    have hFe : F.ρ g e = e := mem_stabSubgroup.mp (hV₁ e he hg₁)
    have hFe' : F.ρ g⁻¹ e = e := by
      have h2 := congrArg (F.ρ g⁻¹) hFe
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
        one_apply_eq_self] at h2
      exact h2.symm
    have hCe : C.ρ g (φ e) = φ e :=
      mem_stabSubgroup.mp (hV₂ (φ e) (Finset.mem_image_of_mem _ he) hg₂)
    change C.ρ g (φ (F.ρ g⁻¹ e)) = φ e
    rw [hFe', hCe]

end Discrete

end ClassFieldTheory
