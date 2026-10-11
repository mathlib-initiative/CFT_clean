/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateConnecting

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ProfinitePSylow

public import CFT.RepresentationTheory.Homological.TateCohomology.Annihilation


/-!
# Finite-layer `p`-primary seam exactness at `Ĥ⁰(A''^L)` (unconditional)

For a short exact sequence `S : 0 → A' → A → A'' → 0` of discrete `G`-modules
with finitely generated coefficients, trivialised by an open normal
`U₀ : OpenNormalSubgroup G`, and any deeper layer `L ≤ U₀`, this module proves
that the `p`-primary-restricted finite-layer Tate sequence

  `Ĥ⁰(G/L, A^L)(p) --g(p)--> Ĥ⁰(G/L, A''^L)(p) --δ(p)--> Ĥ¹(G/L, A'^L)(p)`

is exact (`Function.Exact` of the underlying additive maps), with **no
`p`-divisibility hypothesis on `G`** and no `AddEquiv` transport.

The route (blueprint.tex `profinite-cohom:tate-les`, seam `i = 0`, finite-Sylow):

1. **Finite-layer exactness (unconditional).** `seamLayerTate_exact₃` at layer `L`
   gives `ShortComplex.Exact` of the finite-group Tate sequence in `ModuleCat ℤ`.
2. **`ShortComplex.Exact → Function.Exact`** on the underlying `→+` via
   `ShortComplex.Exact.moduleCat_range_eq_ker` / `LinearMap.exact_iff` (the
   `bridge` helper of `CFT/ClassFormations/TateLESStatementPPart.lean`).
3. **`exact_primaryComponentMap`** (`CFT/ClassFormations/ProfinitePSylow.lean`,
   unconditional) with the source-group torsion supplied by finiteness of the
   finite-layer Tate group `Ĥ⁰(G/L, A''^L)` (`finite_tateCohomology`).

-- blueprint.tex profinite-cohom:tate-les (seam i = 0, p-primary exactness at Ĥ⁰(A''), finite-Sylow)
-/

@[expose] public section

universe u

namespace ContinuousCohomology

open CategoryTheory ClassFieldTheory TateCohomology

section SeamLayerPrimary

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Invariants of a finitely generated `ℤ`-module are finitely generated.**
`M^N = fixedRep M N` is a submodule of the (Noetherian, when f.g. over `ℤ`)
underlying module of `M`, so it is again a finite `ℤ`-module.  Copy of
`ClassFieldTheory.module_finite_fixedRep` (kept local to avoid importing the
heavy `ClassFormations` layer). -/
private lemma module_finite_fixedRep {Γ : Type} [Group Γ] (M : Rep ℤ Γ)
    [Module.Finite ℤ M] (N : Subgroup Γ) [N.Normal] :
    Module.Finite ℤ (Rep.quotientToInvariants M N) := by
  have hMnoeth : @IsNoetherian ℤ ↑M _ _ M.hV2 := by
    convert isNoetherian_of_isNoetherianRing_of_finite ℤ ↑M using 2
  have hFG := hMnoeth.noetherian
    (@Representation.invariants ℤ _ ↑M _ _ _ M.hV2 (M.ρ.comp (N : Subgroup Γ).subtype))
  convert (@Module.Finite.iff_fg ℤ ↑M _ _ M.hV2
    (@Representation.invariants ℤ _ ↑M _ _ _ M.hV2
      (M.ρ.comp (N : Subgroup Γ).subtype))).mpr hFG using 2
  try (first | rfl | exact Subsingleton.elim _ _)

/-- `ShortComplex.Exact` in `ModuleCat ℤ` gives `Function.Exact` of the
underlying additive maps.  Mirror of the `bridge` helper of
`CFT/ClassFormations/TateLESStatementPPart.lean`. -/
private theorem exact_toAddMonoidHom_of_shortComplexExact
    {SC : ShortComplex (ModuleCat.{u} ℤ)} (hE : SC.Exact) :
    Function.Exact (SC.f.hom.toAddMonoidHom) (SC.g.hom.toAddMonoidHom) :=
  (LinearMap.exact_iff).mpr (ShortComplex.Exact.moduleCat_range_eq_ker hE).symm

/-- `p`-primary-component exactness for an exact `ShortComplex` of `ℤ`-modules with
**finite** first term.  Abstracting over the `ShortComplex` keeps the final
application a cheap record-to-record unification (no `whnf` blow-up on the Tate
cohomology carriers). -/
private theorem shortComplex_primaryComponent_exact
    {SC : ShortComplex (ModuleCat.{u} ℤ)} (hE : SC.Exact) (hfin : Finite ↥SC.X₁)
    {p : ℕ} (hp : p.Prime) :
    Function.Exact (primaryComponentMap SC.f.hom.toAddMonoidHom p)
      (primaryComponentMap SC.g.hom.toAddMonoidHom p) :=
  letI := hfin
  exact_primaryComponentMap isAddTorsion_of_finite hp _ _
    (exact_toAddMonoidHom_of_shortComplexExact hE)

omit [TotallyDisconnectedSpace G] in
/-- **Finite-layer `p`-primary seam exactness at `Ĥ⁰(G/L, A''^L)`**
(blueprint.tex `profinite-cohom:tate-les`, seam `i = 0`, finite-Sylow regime).

For a short exact sequence `S` of finitely-generated discrete `G`-modules,
trivialised by `U₀`, and any layer `L ≤ U₀`, the `p`-primary-restricted
finite-layer Tate sequence
`Ĥ⁰(G/L, A^L)(p) --g(p)--> Ĥ⁰(G/L, A''^L)(p) --δ(p)--> Ĥ¹(G/L, A'^L)(p)`
is exact.  Unconditional: no `p`-divisibility hypothesis on `G`.

Here `SC` is the finite-layer Tate complex
`Ĥ⁰(G/L, A^L) --g--> Ĥ⁰(G/L, A''^L) --δ--> Ĥ¹(G/L, A'^L)`, and the maps are the
`AddCommGroup.primaryComponent` restrictions of its `g` and `δ`. -/
-- blueprint.tex profinite-cohom:tate-les (seam i = 0, p-primary exactness at Ĥ⁰(A''), finite-Sylow)
theorem seamLayerTate_primaryComponent_exact₃
    (S : ShortComplex (Rep ℤ G)) (hS : S.ShortExact)
    [Module.Finite ℤ S.X₁] [Module.Finite ℤ S.X₂] [Module.Finite ℤ S.X₃]
    (U₀ : OpenNormalSubgroup G)
    (h₁ : IsFixedBy S.X₁ (U₀ : Subgroup G)) (h₂ : IsFixedBy S.X₂ (U₀ : Subgroup G))
    (h₃ : IsFixedBy S.X₃ (U₀ : Subgroup G))
    (p : ℕ) [Fact p.Prime]
    (L : OpenNormalSubgroup G) (hL : (L : Subgroup G) ≤ (U₀ : Subgroup G)) :
    Function.Exact
      (primaryComponentMap
        (ShortComplex.mk _ _ (TateCohomology.map_δ
          (layerShortExact S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL) L le_rfl)
            0)).f.hom.toAddMonoidHom p)
      (primaryComponentMap
        (ShortComplex.mk _ _ (TateCohomology.map_δ
          (layerShortExact S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL) L le_rfl)
            0)).g.hom.toAddMonoidHom p) := by
  have : (L : Subgroup G).Normal := L.isNormal'
  -- Use the canonical `fintypeQuotient L` instance (as `seamLayerTate_exact₃`
  -- does) so that `hfinTate` and `hE` share the *same* `Fintype (G ⧸ L)`, avoiding
  -- an instance-diamond mismatch in the finite-layer Tate record.
  -- The layer coefficient module `A''^L` is finitely generated over `ℤ`: it is
  -- the invariants submodule of the finitely-generated `S.X₂` (`= fixedRep S.X₂ L`).
  -- `(S.map (quotientToInvariantsFunctor L)).X₂` is defeq to `fixedRep S.X₂ L`.
  have hfinLayer :
      Module.Finite ℤ ((S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (L : Subgroup G))).X₂) := by
    rw [ShortComplex.map_X₂]
    -- `module_finite_fixedRep` is over `AddCommGroup.toIntModule` on `fixedRep S.X₂ L`; the goal is
    -- over `hV2` on the (defeq) functor image. `convert` leaves heterogeneous instance goals: the
    -- `AddCommMonoid`s are defeq, the `Module ℤ`s agree by `Subsingleton`.
    convert module_finite_fixedRep S.X₂ (L : Subgroup G) using 2 <;>
      first | rfl | exact HEq.rfl | exact Subsingleton.elim _ _ | exact Subsingleton.helim rfl _ _
  -- Unconditional finite-group Tate exactness at layer `L`.
  have hE := seamLayerTate_exact₃ S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL)
  -- The finite-layer Tate group at the seam source is finite, hence torsion; feed
  -- the abstract `p`-primary exactness helper (cheap record-to-record unification).
  have hfinTate : Finite ↥(ShortComplex.mk _ _ (TateCohomology.map_δ
      (layerShortExact S hS L (h₁.mono hL) (h₂.mono hL) (h₃.mono hL) L le_rfl) 0)).X₁ :=
    TateCohomology.finite_tateCohomology _ 0
  exact shortComplex_primaryComponent_exact hE hfinTate Fact.out

end SeamLayerPrimary

end ContinuousCohomology
