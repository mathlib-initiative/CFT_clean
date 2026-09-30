/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.ProfinitePSylowRetraction

/-!
# Exactness of the profinite `p`-Sylow functor

This module proves the topological (degree-`≤ 0`) half of the passage-to-`p`-part
step of the level-compact Tate long exact sequence, blueprint
`\label{cf:tate-les-lc}`(iii) (blueprint.tex ~7548–7642): the `p`-Sylow functor
`X ↦ abelianProfinitePSylow p X` sends a `Function.Exact` pair of *continuous*
homomorphisms of profinite abelian groups to a `Function.Exact` pair on the
`p`-Sylow parts.

## Construction

The restriction of a continuous `f : X →+ Y` to `p`-Sylow parts is
`pSylowMap f p : X(p) →+ Y(p)`, the `AddMonoidHom.codRestrict` of `f` along
`map_mem_abelianProfinitePSylow`.

## Proof

Exactness `X(p) → Y(p) → Z(p)` is proved directly from `Function.Exact f g`:

* **range ⊆ ker.** `g (f x) = 0` for every `x`, by `Function.Exact.apply_apply_eq_zero`.
* **ker ⊆ range.** For `y ∈ Y(p)` with `g y = 0`, exactness of `f g` gives a
  preimage `x` with `f x = y`, but `x` need not lie in `X(p)`. We *correct* it
  with the canonical retraction of `ProfinitePSylowRetraction.lean`:
  `x' := pSylowRetraction p X x ∈ X(p)`, and then
  `f x' = f (ρ_X x) = ρ_Y (f x)`  [naturality `pSylowRetraction_naturality`]
        `= ρ_Y y = y`  [`y ∈ Y(p)`, `pSylowRetraction_of_mem`].

Continuity of `f` enters exactly through `pSylowRetraction_naturality`, which is
only available for continuous homomorphisms.
-/

namespace CFT.ClassFormations

universe u

variable {X Y Z : Type u}
  [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
  [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [CompactSpace Z] [T2Space Z] [TotallyDisconnectedSpace Z]

-- Transparent wrapper (`codRestrict` of `f.comp subtype`), tagged for `exact_pSylowMap`.
/-- **Restriction of an additive homomorphism to `p`-Sylow parts.** The
`AddMonoidHom.codRestrict` of `f` along `map_mem_abelianProfinitePSylow`,
`X(p) →+ Y(p)`. -/
-- blueprint.tex cf:tate-les-lc(iii): the profinite p-Sylow functor on morphisms
@[implicit_reducible]
def pSylowMap (f : X →+ Y) (p : ℕ) :
    abelianProfinitePSylow p X →+ abelianProfinitePSylow p Y :=
  (f.comp (abelianProfinitePSylow p X).subtype).codRestrict
    _ (fun x => map_mem_abelianProfinitePSylow f p x.2)

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y] in
@[simp]
theorem pSylowMap_coe (f : X →+ Y) (p : ℕ) (x : abelianProfinitePSylow p X) :
    (pSylowMap f p x : Y) = f (x : X) := rfl

omit [T2Space X] [T2Space Y] [TopologicalSpace Z] [IsTopologicalAddGroup Z] [CompactSpace Z]
  [T2Space Z] [TotallyDisconnectedSpace Z] in
/-- **Exactness of the profinite `p`-Sylow functor** (blueprint
`\label{cf:tate-les-lc}`(iii), blueprint.tex ~7548–7642). Given profinite abelian
groups `X Y Z` and *continuous* homomorphisms `f : X →+ Y`, `g : Y →+ Z` with
`Function.Exact f g`, the restrictions to `p`-Sylow parts
`pSylowMap f p : X(p) →+ Y(p)` and `pSylowMap g p : Y(p) →+ Z(p)` are again
`Function.Exact`.

This is the degree-`≤ 0` (topological) half of the passage-to-`p`-part step: it
uses the canonical, choice-free retraction `pSylowRetraction` and its naturality
to correct a preimage into the `p`-Sylow subgroup.  No new axioms. -/
-- blueprint.tex cf:tate-les-lc(iii): p-Sylow functor is exact on continuous exact pairs
theorem exact_pSylowMap {p : ℕ} (hp : p.Prime)
    (f : X →+ Y) (g : Y →+ Z) (hf : Continuous f)
    (hfg : Function.Exact f g) :
    Function.Exact (pSylowMap f p) (pSylowMap g p) := by
  intro b
  constructor
  · -- ker ⊆ range: correct a preimage into `X(p)` with the retraction.
    intro hb
    have hgy : g (b : Y) = 0 := by
      have h0 := congrArg Subtype.val hb
      rwa [pSylowMap_coe, ZeroMemClass.coe_zero] at h0
    obtain ⟨x, hx⟩ := (hfg (b : Y)).mp hgy
    set x' : X := pSylowRetraction X p hp x with hx'def
    have hx'mem : x' ∈ abelianProfinitePSylow p X := pSylowRetraction_mem X p hp x
    refine ⟨⟨x', hx'mem⟩, ?_⟩
    apply Subtype.ext
    rw [pSylowMap_coe]
    have hnat := DFunLike.congr_fun (pSylowRetraction_naturality X p hp f hf) x
    simp only [AddMonoidHom.comp_apply] at hnat
    -- hnat : pSylowRetraction Y p hp (f x) = f (pSylowRetraction X p hp x)
    calc f x' = pSylowRetraction Y p hp (f x) := hnat.symm
      _ = pSylowRetraction Y p hp (b : Y) := by rw [hx]
      _ = (b : Y) := pSylowRetraction_of_mem Y p hp b.2
  · -- range ⊆ ker.
    rintro ⟨a, rfl⟩
    exact Subtype.ext (hfg.apply_apply_eq_zero (a : X))

end CFT.ClassFormations
