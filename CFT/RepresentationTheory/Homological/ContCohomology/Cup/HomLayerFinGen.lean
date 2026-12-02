/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.HomRep

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms


/-!
# Part 8/10: commuting `Hom(M,-)` with the per-layer universal norms

This module formalises the **stronger half** of blueprint
`\label{rem:profinite-cup-fingen}` (blueprint.tex, lines ~6033–6073) — the
identity
\[
  \UN{U}{\Hom(M,C)} \;=\; \Hom(M,\UN{U}{C})
\]
commuting the internal-hom functor `Hom(M,-)` with the *norm submodule*
`\UN{U}{(-)} = varprojlim_V N_{U/V}(-)^V`, **for finitely generated `ℤ`-free
`M`** and on the cofinal system of open normal `U ⊴ G` that *fix* `M` (so
`M^U = M`).

Concretely, writing `N_U (-) = ClassFieldTheory.layerUniversalNorms (-) U`:

* the left-hand side is `layerUniversalNorms (homRep M C) U`, a submodule of
  `Hom(M,C)^U = Rep.quotientToInvariants (homRep M C) U`;
* the right-hand side `Hom(M, N_U C)` is the submodule of `U`-fixed homs whose
  every value lands in `N_U C ⊆ C^U` — rendered here via `ValuedInLayerNorms`
  ("`φ(m)` is the image of an element of `N_U C` under `C^U ↪ C`"), so that
  "`φ` is valued in `N_U C`" reads `∀ m, ValuedInLayerNorms C U (φ m)`.

The equality is stated as the membership characterisation
`mem_layerUniversalNorms_homRep_iff` (submodule equality by extensionality). Per
the blueprint remark this identity holds because, on the cofinal `U`-system, a
`ℤ`-basis of `M` identifies `Hom(M,-) ≅ (-)^{⊕ rk M}` as functors carrying the
(then coordinatewise) `U`-action to the diagonal one, so `Hom(M,-)` commutes with
the finite norms `N_{U/V}` coordinatewise and hence with their inverse limit
`\UN{U}{(-)}`. It **fails** for torsion `M` (e.g. `Hom(ℤ/n,-) = (-)[n]` does not
carry norms to norms), which is why the freeness hypothesis is load-bearing and
why the identity is used downstream *only* for the `ℤ`-free presentation terms of
`dual:abstract` (`prop:profinite-cup-compat-divisible-neg`).

## Reuse

* `Hom(M,C)` : `TateCohomology.homRep = (Rep.ihom M).obj C` (Mathlib internal hom).
* `N_U (-)` : `ClassFieldTheory.layerUniversalNorms` (`cf:universal-norms`).
* `C^U` : `Rep.quotientToInvariants`.

## Status

The identity is stated and **fully proved** here with faithful
freeness/finiteness/`U`-fixes-`M` hypotheses; the coordinatewise-basis argument
for the backward inclusion is `mem_layerUniversalNorms_homRep_iff_mpr`.
`#print axioms mem_layerUniversalNorms_homRep_iff` is clean.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology ClassFieldTheory
open TateCohomology

namespace ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- The `M.hV2`/`C.hV2`-pinned linear-map type underlying the internal-hom carrier
`↑(homRep M C)`.  Pinning the module instances (rather than the bare
`↑M →ₗ[ℤ] ↑C`, whose `Module ℤ` is resolved via `AddCommGroup.toIntModule`)
avoids the `Module ℤ` diamond, mirroring `TateCohomology.homRepLM`. -/
abbrev homLM (M C : Rep ℤ G) :=
  @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) ↑M ↑C _ _ M.hV2 C.hV2

-- Transparent wrapper (`DFunLike.coe` at the pinned type `homLM M C`): tagged so the
-- evaluation lemmas see through it at `.implicit` (port standard rule 2).
/-- Apply an element `f` of the internal-hom carrier `↑(homRep M C)` to `m : ↑M`,
viewing `f` as the pinned linear map `homLM M C` it definitionally is.  This is a
local copy of `TateCohomology.homRepApply`, which cannot be imported here without an
import cycle (it lives in `CFT/Duality/TopologicalPairing.lean`, above
`CFT/ProfiniteCup`). -/
@[implicit_reducible]
noncomputable def homApply (M C : Rep ℤ G) (f : ↑(homRep M C)) (m : ↑M) : ↑C :=
  DFunLike.coe (F := homLM M C) f m

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
@[simp] theorem homApply_add (M C : Rep ℤ G) (f f' : ↑(homRep M C)) (m : ↑M) :
    homApply M C (f + f') m = homApply M C f m + homApply M C f' m := by
  simp only [homApply]; rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
@[simp] theorem homApply_zero (M C : Rep ℤ G) (m : ↑M) :
    homApply M C (0 : ↑(homRep M C)) m = 0 := by
  simp only [homApply]; rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- The `ρ`-action of the internal hom expressed through `homApply`
(`Rep.ihom_obj_ρ_apply` at the element level): `(g · f)(m) = g · f(g⁻¹ · m)`. -/
@[simp] theorem homApply_rho (M C : Rep ℤ G) (g : G) (f : ↑(homRep M C)) (m : ↑M) :
    homApply M C (((Rep.ihom M).obj C).ρ g f) m
      = C.ρ g (homApply M C f (M.ρ g⁻¹ m)) := by
  simp only [homApply]; rfl

/-- Evaluation `f ↦ f(m)` on the internal-hom carrier `↑(homRep M C)`, packaged as
an additive homomorphism `↑(homRep M C) →+ ↑C` (via `homApply_add`/`homApply_zero`)
so that it commutes with finite sums (`map_sum`).  Used to push `homApply` through
the finite norm sum `N_{U/V} = ∑_{σ ∈ U/V} σ·(-)`. -/
noncomputable def homApplyAddHom (M C : Rep ℤ G) (m : ↑M) : ↑(homRep M C) →+ ↑C where
  toFun f := homApply M C f m
  map_zero' := homApply_zero M C m
  map_add' f f' := homApply_add M C f f' m

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
@[simp] theorem homApplyAddHom_apply (M C : Rep ℤ G) (m : ↑M) (f : ↑(homRep M C)) :
    homApplyAddHom M C m f = homApply M C f m := rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- **`homApply` sends the `V`-value `φ(m)` into the `W`-invariants when `φ` is
`W`-fixed and `W` fixes `M`.**  If `φ` is `W`-invariant in `Hom(M,C)` and every
`w ∈ W` fixes `M` (`M.ρ w = id`), then each value `φ(m)` is `W`-invariant in `C`.

This is the reason the cofinal `U`-fixing-`M` system is used: only then does the
contragredient action on `Hom(M,C)` restrict to the pointwise action on values. -/
-- blueprint.tex rem:profinite-cup-fingen (on the cofinal `U`-system, `Hom(M,-)^W = Hom(M,C^W)`)
theorem homApply_ρ_fixed (M C : Rep ℤ G) {W : Subgroup G} [W.Normal]
    (hWfix : ∀ (m : ↑M) (w : W), M.ρ w m = m)
    (φ : ↥(Rep.quotientToInvariants (homRep M C) W)) (m : ↑M) (w : G) (hw : w ∈ W) :
    C.ρ w (homApply M C φ.val m) = homApply M C φ.val m := by
  have hfix : (homRep M C).ρ w φ.val = φ.val := by
    -- `(ρ.comp W.subtype) ⟨w, hw⟩ φ = ρ w φ` is `rfl`; `simpa` no longer sees through the
    -- `Subgroup.subtype` coercion at `implicit` transparency, so hand it to `exact`
    exact (Representation.mem_invariants _ _).mp φ.property ⟨w, hw⟩
  have hkey := congrArg (fun f => homApply M C f m) hfix
  rw [homApply_rho] at hkey
  rw [hWfix m ⟨w⁻¹, W.inv_mem hw⟩] at hkey
  exact hkey

/-- **`Hom(M,-)` commutes with the finite norm transition `N_{U/V}` on the cofinal
`U`-fixing-`M` system.**  For `V ≤ U` with `U` fixing `M`, a `V`-fixed hom `ψ` and
any `c : C^V` with `c = ψ(m)`, applying the internal-hom norm to `ψ` and then
evaluating at `m` equals the norm of `c` in `C`:
\[ (N_{U/V}^{\Hom} \psi)(m) \;=\; N_{U/V}^{C}(\psi(m)). \]
Both sides expand as the coset sum `∑_{σ ∈ U/V} σ · ψ(m)`; the `U`-fixing-`M`
hypothesis makes `ψ(σ⁻¹·m) = ψ(m)`, so the contragredient action collapses to the
pointwise action. -/
-- blueprint.tex rem:profinite-cup-fingen (`N_{U/V} Hom(M,C) = Hom(M, N_{U/V} C)` on the U-system)
theorem homApply_layerNormTransition (M C : Rep ℤ G) {V U : OpenNormalSubgroup G}
    (hVU : V ≤ U) (hUfix : ∀ (m : ↑M) (g : (U.toSubgroup : Subgroup G)), M.ρ g m = m)
    (ψ : ↥(Rep.quotientToInvariants (homRep M C) V.toSubgroup)) (m : ↑M)
    (c : ↥(Rep.quotientToInvariants C V.toSubgroup)) (hc : (c : ↑C) = homApply M C ψ.val m) :
    homApply M C
        ((layerNormTransition (A := homRep M C) hVU ψ :
          Rep.quotientToInvariants (homRep M C) U.toSubgroup) : ↑(homRep M C)) m
      = ((layerNormTransition (A := C) hVU c :
          Rep.quotientToInvariants C U.toSubgroup) : ↑C) := by
  -- both norms expand as the coset sum `∑_{σ ∈ U/V} (out σ)·(-)`
  rw [layerNormTransition_coe_sum, layerNormTransition_coe_sum, ← homApplyAddHom_apply,
    map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [homApplyAddHom_apply, homApply_rho, hc]
  -- `(out s : U)⁻¹` still fixes `M`, so the contragredient action collapses
  have hfixm : M.ρ (((Quotient.out s : U.toSubgroup) : G))⁻¹ m = m := by
    have := hUfix m ((Quotient.out s : U.toSubgroup)⁻¹)
    simpa using this
  rw [hfixm]

/-- Predicate "`x : ↑C` is (the image of) an element of the per-layer universal
norms `N_U C = layerUniversalNorms C U`", i.e. `x` is `U`-invariant and lies in
`N_U C ⊆ C^U ⊆ C`.  Expressed on the underlying values `φ(m) : ↑C` via the
coercion `C^U ↪ C` (`Subtype.val`), so that "`φ` is valued in `N_U C`" reads
`∀ m, ValuedInLayerNorms C U (φ m)` without carrying each value's `U`-invariance
proof in the binder.  This coercion-based phrasing avoids the `Module ℤ` diamond
that `Submodule.map` of `N_U C` into `↑C` would trigger. -/
-- blueprint.tex cf:universal-norms (`N_U C ⊆ C^U ⊆ C`)
def ValuedInLayerNorms (C : Rep ℤ G) (U : OpenNormalSubgroup G) (x : ↑C) : Prop :=
  ∃ y : ↥(Rep.quotientToInvariants C U.toSubgroup),
    y ∈ layerUniversalNorms C U ∧ (y : ↑C) = x

/-- Unfolding lemma for `ValuedInLayerNorms`: the API consumers use instead of unfolding
the definition (port standard rule 2). -/
theorem valuedInLayerNorms_iff (C : Rep ℤ G) (U : OpenNormalSubgroup G) (x : ↑C) :
    ValuedInLayerNorms C U x ↔
      ∃ y : ↥(Rep.quotientToInvariants C U.toSubgroup),
        y ∈ layerUniversalNorms C U ∧ (y : ↑C) = x :=
  Iff.rfl

/-- **Backward inclusion `Hom(M, N_U C) ⊆ N_U Hom(M,C)`** of
`rem:profinite-cup-fingen` (the coordinatewise-basis half).  A `U`-fixed hom `φ`
whose every value `φ(m)` lies in `N_U C` is itself a universal norm of `Hom(M,C)`.

The construction is coordinatewise in a `ℤ`-basis `e₁,…,e_r` of the finitely
generated `ℤ`-free module `M`: for each `V ≤ U` and each basis vector `e_j`,
`φ(e_j) ∈ N_U C ⊆ N_{U/V}C^V`, so choose a preimage `c_j ∈ C^V` with
`N_{U/V} c_j = φ(e_j)`; the linear map `ψ` with `ψ(e_j) = c_j` is `V`-fixed (the
values are `V`-invariant and `V ≤ U` fixes `M`) and satisfies `N_{U/V} ψ = φ` by
`homApply_layerNormTransition` on the basis.  The freeness is load-bearing.

The coordinatewise hom `ψ` is built as `Finsupp.linearCombination ∘ b.repr` over the
`hV2`-pinned module structure (`Rep.hV2` has instance priority 1100), so it lands in
`homLM M C = ↑(homRep M C)` without racing the `AddCommGroup.toIntModule` diamond. -/
-- blueprint.tex rem:profinite-cup-fingen (`Hom(M, N_U C) ⊆ N_U Hom(M,C)`, ℤ-free M)
-- Length (~40 lines): necessary — choose preimages on a basis, build the hom, check it is
-- `V`-fixed, check its norm; the norm step is already extracted
-- (`homApply_layerNormTransition`), the rest is a single use of `Basis.ext`/`linearCombination`
-- with no general lemma to extract, and the strategy is the blueprint's (not circular).
theorem mem_layerUniversalNorms_homRep_iff_mpr
    (M C : Rep ℤ G) (U : OpenNormalSubgroup G)
    [Module.Finite ℤ M] [Module.Free ℤ M]
    (hUfix : ∀ (m : ↑M) (g : (U.toSubgroup : Subgroup G)), M.ρ g m = m)
    (φ : ↥(Rep.quotientToInvariants (homRep M C) U.toSubgroup))
    (hval : ∀ m : ↑M, ValuedInLayerNorms C U (homApply M C φ.val m)) :
    φ ∈ layerUniversalNorms (homRep M C) U := by
  -- A `ℤ`-basis of `↑M` over `M.hV2` (priority 1100); the hom built from it (below)
  -- lands in `homLM M C = ↑(homRep M C)`.
  let ι := Module.Free.ChooseBasisIndex ℤ ↑M
  let b : Module.Basis ι ℤ ↑M := Module.Free.chooseBasis ℤ ↑M
  -- extensionality for internal-hom elements over the basis `b`.
  have hext : ∀ f g : ↑(homRep M C),
      (∀ i, homApply M C f (b i) = homApply M C g (b i)) → f = g :=
    fun f g h => b.ext h
  rw [mem_layerUniversalNorms]
  rintro ⟨V, hVU⟩
  -- coordinatewise: choose a `V`-level preimage `c i ∈ C^V` of `φ(b i)`.
  have hchoose : ∀ i : ι, ∃ c : ↥(Rep.quotientToInvariants C V.toSubgroup),
      ((layerNormTransition (A := C) hVU c : Rep.quotientToInvariants C U.toSubgroup) : ↑C)
        = homApply M C φ.val (b i) := by
    intro i
    obtain ⟨y, hymem, hyeq⟩ := (valuedInLayerNorms_iff _ _ _).mp (hval (b i))
    obtain ⟨c, hc⟩ := (mem_layerUniversalNorms.mp hymem) ⟨V, hVU⟩
    exact ⟨c, by rw [hc, hyeq]⟩
  choose c hc using hchoose
  -- the coordinatewise-defined hom `ψ₀(b i) = c i` (over `M.hV2`), built via
  -- `Finsupp.linearCombination ∘ b.repr` (avoids the `SMulCommClass ℤ ℤ ↑C`
  -- obligation of `Basis.constr` on the `hV2`-pinned target).
  let ψ₀ : ↑(homRep M C) :=
    (Finsupp.linearCombination ℤ (fun i => (c i : ↑C))).comp b.repr.toLinearMap
  have hψ₀ : ∀ i, homApply M C ψ₀ (b i) = (c i : ↑C) := by
    intro i
    rw [homApply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, b.repr_self,
      Finsupp.linearCombination_single]
    exact @one_smul ℤ ↑C _ C.hV2.toMulAction _
  -- `ψ₀` is `V`-fixed: its values are `V`-invariant and `V` fixes `M`.
  have hψfix : ψ₀ ∈ Representation.invariants ((homRep M C).ρ.comp
      (V.toSubgroup : Subgroup G).subtype) := by
    rw [Representation.mem_invariants]
    rintro ⟨v, hv⟩
    refine hext _ _ (fun i => ?_)
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, homApply_rho,
      hUfix (b i) ⟨v⁻¹, hVU (V.toSubgroup.inv_mem hv)⟩, hψ₀ i]
    exact (Representation.mem_invariants _ _).mp (c i).property ⟨v, hv⟩
  refine ⟨⟨ψ₀, hψfix⟩, Subtype.ext (hext _ _ fun i => ?_)⟩
  rw [homApply_layerNormTransition M C hVU hUfix ⟨ψ₀, hψfix⟩ (b i) (c i) (hψ₀ i).symm,
    hc i]

/-- **Commuting `Hom(M,-)` with the per-layer universal norms**
(`rem:profinite-cup-fingen`, stronger half).  For a finitely generated `ℤ`-free
discrete `G`-module `M` and an open normal `U ⊴ G` that fixes `M`
(`hUfix : ∀ m g, M.ρ g m = m` — the cofinal system on which `M^U = M`), the
universal norms of `Hom(M,C)` are exactly the `U`-fixed homs valued in the
universal norms of `C`:
\[
  \UN{U}{\Hom(M,C)} \;=\; \Hom(M,\UN{U}{C}),
\]
i.e. `φ ∈ N_U Hom(M,C)  ↔  ∀ m, φ(m) ∈ N_U C`.  Stated as a membership
characterisation (submodule equality by extensionality).

The freeness hypothesis is load-bearing: for torsion `M` the identity fails
(`Hom(ℤ/n,-) = (-)[n]` does not carry norms to norms), so this is applied
downstream only to the `ℤ`-free presentation terms `M = A, A'` of
`prop:profinite-cup-compat-divisible-neg` / `dual:abstract`, never to the
possibly-torsion kernel-end term `A''`. -/
-- blueprint.tex rem:profinite-cup-fingen (`N_U Hom(M,C) = Hom(M, N_U C)`, ℤ-free M)
theorem mem_layerUniversalNorms_homRep_iff
    (M C : Rep ℤ G) (U : OpenNormalSubgroup G)
    [Module.Finite ℤ M] [Module.Free ℤ M]
    (hUfix : ∀ (m : ↑M) (g : (U.toSubgroup : Subgroup G)), M.ρ g m = m)
    (φ : ↥(Rep.quotientToInvariants (homRep M C) U.toSubgroup)) :
    φ ∈ layerUniversalNorms (homRep M C) U ↔
      ∀ m : ↑M, ValuedInLayerNorms C U (homApply M C φ.val m) := by
  constructor
  · -- (→) universal norms are valued in the universal norms of `C`.
    intro hφ m
    -- the candidate value `φ(m) ∈ C^U`
    refine (valuedInLayerNorms_iff _ _ _).mpr ⟨⟨homApply M C φ.val m, ?_⟩, ?_, rfl⟩
    · rw [Representation.mem_invariants]
      rintro ⟨u, hu⟩
      exact homApply_ρ_fixed M C hUfix φ m u hu
    · -- `φ(m)` is an `N_{U/V}`-norm for every `V ≤ U`
      rw [mem_layerUniversalNorms]
      rintro ⟨V, hVU⟩
      have hVfix : ∀ (m : ↑M) (g : (V.toSubgroup : Subgroup G)), M.ρ g m = m :=
        fun m g => hUfix m ⟨g, hVU g.property⟩
      obtain ⟨ψ, hψ⟩ := (mem_layerUniversalNorms.mp hφ) ⟨V, hVU⟩
      refine ⟨⟨homApply M C ψ.val m, ?_⟩, ?_⟩
      · rw [Representation.mem_invariants]
        rintro ⟨v, hv⟩
        exact homApply_ρ_fixed M C hVfix ψ m v hv
      · apply Subtype.ext
        have hkey := homApply_layerNormTransition M C hVU hUfix ψ m
          ⟨homApply M C ψ.val m, by
            rw [Representation.mem_invariants]; rintro ⟨v, hv⟩
            exact homApply_ρ_fixed M C hVfix ψ m v hv⟩ rfl
        -- `(N_{U/V} c : C) = homApply (N_{U/V} ψ) m = homApply φ m`
        rw [hkey.symm]
        rw [hψ]
  · -- (←) coordinatewise-basis construction: deferred.
    exact mem_layerUniversalNorms_homRep_iff_mpr M C U hUfix φ

end ContinuousCohomology
