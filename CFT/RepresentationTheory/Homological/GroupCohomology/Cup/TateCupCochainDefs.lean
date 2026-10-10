/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.Basic

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateComparison

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.CochainDescent

public import CFT.RepresentationTheory.Homological.TateCohomology.TateNegModel


/-!
# Upstream cup-cochain and cocycle-class definitions

This file collects a small set of definitions that were historically stated in
`CFT/Cup/TateExplicit.lean` but are needed *upstream* of it by the δ-free,
crux-free cup-cochain representative machinery (`CFT/Cup/TateCocycleICycles.lean`,
`CFT/Cup/TateNegCupCochainICycles.lean`).  Relocating them here breaks the import
inversion that previously prevented `tateCup_explicit_pNeg_q0` from consuming the
downstream `(3a)`/`(3b)` pieces.

Contents (all verbatim from the former `TateExplicit.lean` locations):

* `tateNegCupCochain` / `tateNegCupCochain_apply` — the explicit `p ≤ -2` cup
  cochain realising the diagonal component `φ_{-j, q+j}`.
* `tateCocycleClass` — the `Ĥᵍ(G,B)` (`q ≥ 1`) class of an inhomogeneous cocycle.
* `tateCocycleClassHomCochainCycleGen` — the general-degree second-slot
  `Hom_G(X_•, B)` chain representative of `tateCocycleClass`.

blueprint.tex cup:tate (Prop. 2.13), cup:tate-explicit (Prop. 2.14).
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/CochainDescent.lean` does.
noncomputable local instance fintypeOfFiniteTateCupCochainDefs : Fintype G := Fintype.ofFinite G

/-- The explicit cup cochain of the `p ≤ -2` branch of blueprint
`cup:tate-explicit` (blueprint.tex ~5808–5840), realising the diagonal-approximation
component `φ_{-j,\,q+j}` of `groupCohomology.Diagonal`.

Here `p = -j` with `j ≥ 2` (so `j = -i`, `i ≤ -2`).  The first factor `x` is a
**complete-resolution cochain** in negative degree `X_{-j}^{(G)}`, given by its
values `x(τ₁,…,τ_j) ∈ A` on the free `ℤ[G]`-basis tuples `(τ₁,…,τ_j)` — encoded
as a function `x : (Fin j → G) → A` (entry `i` is `τ_{i+1}`).  The second factor
`y` is a **homogeneous** cocycle representing `ȳ ∈ Hⁿ(G, B)` with `n = q + j`,
encoded as a function `y : (Fin (j + (q + 1)) → G) → B` on `(q + j + 1)`-tuples
(the homogeneous form used throughout the complete standard resolution).

On a basis tuple `(σ₀,…,σ_q)` of `X_q^{(G)}` (a `(q+1)`-tuple, encoded as
`σ : Fin (q + 1) → G`) the cup cochain is
```
(x ∪ y)(σ₀,…,σ_q)
  = Σ_{τ₁,…,τ_j ∈ G} φ.hom (x(τ₁,…,τ_j) ⊗ y(τ_j,…,τ₁,σ₀,…,σ_q)).
```
The index pattern `(τ_j,…,τ₁,σ₀,…,σ_q)` is dictated by the component
`φ_{-j,\,q+j}` of the diagonal approximation: the `τ`-block is **reversed**
(`fun i => τ i.rev`) and then concatenated (`Fin.append`) before the `σ`-block.
The sum ranges over all `τ : Fin j → G` (i.e. `τ₁,…,τ_j ∈ G`). -/
-- blueprint.tex cup:tate-explicit (Prop. 2.14, case p = -j ≤ -2, component φ_{-j,q+j})
noncomputable def tateNegCupCochain (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (j q : ℕ) (x : (Fin j → G) → A) (y : (Fin (j + (q + 1)) → G) → B) :
    (Fin (q + 1) → G) → C :=
  fun σ => ∑ τ : Fin j → G,
    φ.hom (x τ ⊗ₜ[k] y (Fin.append (fun i => τ i.rev) σ))

@[simp]
theorem tateNegCupCochain_apply (A B C : Rep k G) (φ : A ⊗ B ⟶ C)
    (j q : ℕ) (x : (Fin j → G) → A) (y : (Fin (j + (q + 1)) → G) → B)
    (σ : Fin (q + 1) → G) :
    tateNegCupCochain A B C φ j q x y σ =
      ∑ τ : Fin j → G,
        φ.hom (x τ ⊗ₜ[k] y (Fin.append (fun i => τ i.rev) σ)) := by
  -- Deliberately not `rfl`: a non-`rfl` proof makes `simp` rewrite with this lemma instead of
  -- applying it as a definitional cast, so consumers do not unfold `tateNegCupCochain`.
  rw [tateNegCupCochain]

/-- The `Ĥᵍ(G, B)` class (`q ≥ 1`) represented by an inhomogeneous `q`-cocycle
`y ∈ Zᵍ(G, B)`: `y ↦ ȳ` via `Zᵍ ↠ Hᵍ` (`groupCohomology.π ∘ cocyclesMk`)
followed by `Hᵍ ≅ Ĥᵍ` (`TateCohomology.tateCohomologyIsoGroupCohomology`). -/
-- blueprint.tex cup:tate-explicit (p = 0 branch)
@[implicit_reducible]
noncomputable def tateCocycleClass (B : Rep k G) (q : ℕ) [NeZero q]
    (y : (Fin q → G) → B) (hy : inhomogeneousCochains.d B q y = 0) :
    tateCohomology B (q : ℤ) :=
  (TateCohomology.tateCohomologyIsoGroupCohomology B q).inv.hom
    ((groupCohomology.π B q).hom (groupCohomology.cocyclesMk y hy))
/-- **General-degree second-slot chain representative of `tateCocycleClass B N y hy`
in the `Hom_G(X_•, B)` cochain complex.**  The `N ≥ 1` analogue of
`tateCocycleClassHomCochainCycle` (which is the `N = 1` case).  From the
inhomogeneous `N`-cocycle `y` (with `hy : ∂y = 0`) we build a degree-`N` cycle of
`homCochainComplex B` by:

* forming the inhomogeneous cocycle class `groupCohomology.cocyclesMk y hy` in
  `(inhomogeneousCochains B).cycles N`;
* transporting it to the Tate complex through the degree-`N` cycles seam iso
  `TateCohomology.tateCyclesIsoPos` (the Tate complex agrees with the cochains
  complex in degrees `≥ 0`);
* transporting the Tate cycle across the comparison chain iso
  `tateComplexIsoLinearYoneda` into `homCochainComplex B`.

This is the `Ĥᴺ(G,B)` chain-level input for the general cup representative
`groupCohomology.tateCup_homologyπ_tmul` at arbitrary degree `N`, uniform in `n` for
`N = n + 1`. -/
-- blueprint.tex cup:tate (first sentence); cup:tate-explicit (general-degree factor)
noncomputable def tateCocycleClassHomCochainCycleGen (B : Rep k G) (N : ℕ) [NeZero N]
    (y : (Fin N → G) → B) (hy : inhomogeneousCochains.d B N y = 0) :
    (homCochainComplex B).cycles (N : ℤ) :=
  (HomologicalComplex.cyclesMap (tateComplexIsoLinearYoneda B).hom (N : ℤ)).hom
    ((TateCohomology.tateCyclesIsoPos B N).inv.hom (groupCohomology.cocyclesMk y hy))
end groupCohomology
