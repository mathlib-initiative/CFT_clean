/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateComparison

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.CochainDescent

public import CFT.RepresentationTheory.Homological.TateCohomology.TateConnectingReprNegTwo

public import CFT.RepresentationTheory.Homological.TateCohomology.TateNegModel


/-!
# Chain-level representative of `tateNegClass A 1` in `homCochainComplex A`

This file delivers the source-column input to the general cup representative
`groupCohomology.tateCup_homologyπ_tmul` at the corner `(-2, 1)`: an explicit cycle of the
complete-resolution `Hom_G(X_•, A)` cochain complex `homCochainComplex A` in degree
`-2` that represents the negative-degree Tate class `tateNegClass A 1 x hx`
(`Ĥ⁻²(G, A)`) under the comparison bridge
`groupCohomology.tateCohomologyIsoLinearYonedaHomology A (-2)`.

## Main results

* `groupCohomology.tateNegTwoTateCycle` — the `tateComplex A` cycle at degree `-2` obtained
  from `reduceCycle A 1 x hx` via the source-column cycles iso
  `TateCohomology.negTwoCyclesIsoCycles₁`.
* `groupCohomology.tateNegTwoHomCycle` — its image under the cochain comparison
  `tateComplexIsoLinearYoneda`, a `homCochainComplex A` cycle at degree `-2`.
* `groupCohomology.tateCohomologyIsoLinearYonedaHomology_tateNegClass` — the comparison-bridge
  identity `bridge.hom (tateNegClass A 1 x hx) = homologyπ (tateNegTwoHomCycle …)`.

Snake-free: no dimension-shift SES is used; the class equality is obtained from the
`ConnectData` cycles-level compatibility
`TateCohomology.homologyπ_tateCohomologyIsoGroupHomology_negTwo` and `homologyπ`
naturality of the fixed chain comparison `tateComplexIsoLinearYoneda`.
-/

@[expose] public section

open CategoryTheory

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/CochainDescent.lean` does.
noncomputable local instance fintypeOfFiniteTateNegTwoChainRepr : Fintype G := Fintype.ofFinite G

/-- **Source-column `tateComplex` cycle at degree `-2`.**  Transports the
inhomogeneous `1`-cycle `reduceCycle A 1 x hx` (representing `H₁(G, A)`) into the
degree-`(-2)` native cycles object `(tateComplex A).cycles (-2)`, through the
low-degree cycles identification `groupHomology.isoCycles₁` and the `ConnectData`
source-column cycles iso `TateCohomology.negTwoCyclesIsoCycles₁`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11); cup:tate (Prop. 2.13)
noncomputable def tateNegTwoTateCycle (A : Rep k G)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A 1 x) :
    (tateComplex A).cycles (-2 : ℤ) :=
  (TateCohomology.negTwoCyclesIsoCycles₁ A).inv.hom
    ((groupHomology.isoCycles₁ A).hom.hom (TateCohomology.reduceCycle A 1 x hx))

/-- **Complete-resolution `Hom_G(X_•, A)` cycle at degree `-2`.**  The image of
`tateNegTwoTateCycle A x hx` under the cochain comparison
`tateComplexIsoLinearYoneda A`; it lives in `(homCochainComplex A).cycles (-2)` and
represents `tateNegClass A 1 x hx` under the comparison bridge (see
`tateCohomologyIsoLinearYonedaHomology_tateNegClass`). -/
-- blueprint.tex cup:tate (Prop. 2.13) — source-column chain representative at `(-2)`
noncomputable def tateNegTwoHomCycle (A : Rep k G)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A 1 x) :
    (homCochainComplex A).cycles (-2 : ℤ) :=
  HomologicalComplex.cyclesMap (tateComplexIsoLinearYoneda A).hom (-2)
    (tateNegTwoTateCycle A x hx)

/-- **Class of `tateNegTwoTateCycle` is `tateNegClass`.**  The homology class of the
`tateComplex A` cycle `tateNegTwoTateCycle A x hx` at degree `-2` is exactly the
negative-degree Tate class `tateNegClass A 1 x hx ∈ Ĥ⁻²(G, A)`.

Proof: apply the source-column cycles/homology compatibility
`homologyπ_tateCohomologyIsoGroupHomology_negTwo` (which reads the native homology
projection through `tateCohomologyIsoGroupHomology A (-2) 1` as `negTwoCyclesIsoCycles₁ ≫
H1π`), cancel the `negTwoCyclesIsoCycles₁`/`isoCycles₁` isos, and unfold the
definition of `tateNegClass`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — `tateNegClass` chain representative
theorem homologyπ_tateNegTwoTateCycle (A : Rep k G)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A 1 x) :
    ((tateComplex A).homologyπ (-2)).hom (tateNegTwoTateCycle A x hx)
      = TateCohomology.tateNegClass A 1 x hx := by
  have hcompat := TateCohomology.homologyπ_tateCohomologyIsoGroupHomology_negTwo A
  -- Element form of the compatibility square at `tateNegTwoTateCycle A x hx`, with the
  -- `negTwoCyclesIsoCycles₁` / `isoCycles₁` isomorphisms cancelled on the right:
  --   `isoGH.hom (homologyπ z) = π A 1 (reduceCycle …)`.
  have hel := congrArg (fun φ : (tateComplex A).cycles (-2) ⟶ _ =>
      φ.hom (tateNegTwoTateCycle A x hx)) hcompat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, groupHomology.H1π] at hel
  rw [tateNegTwoTateCycle] at hel ⊢
  rw [ModuleCat.hom_inv_apply, ModuleCat.inv_hom_apply] at hel
  -- `tateNegClass` is `isoGH.inv (π A 1 (reduceCycle …))`; cancel `isoGH` using `hel`.
  rw [TateCohomology.tateNegClass, ← hel]
  -- `erw` kept (tried `rw`, task port-cup-l09-2): the two isos are spelled at `Int.negSucc 1`
  -- and `-2`, and the composite `homologyπ ≫ (tateCohomologyIsoGroupHomology …).hom` is typed
  -- only up to Mathlib's `tateCohomology` unfolding, so `rw` finds no occurrence.
  erw [ModuleCat.inv_hom_apply]
  rfl

/-- **Comparison-bridge chain representative of `tateNegClass A 1` (`cup-13-5-…-1`).**
The forward comparison bridge `tateCohomologyIsoLinearYonedaHomology A (-2)` sends the
source Tate class `tateNegClass A 1 x hx ∈ Ĥ⁻²(G, A)` to the class of the explicit
`homCochainComplex A` cycle `tateNegTwoHomCycle A x hx` (degree `-2`).  This is the
`Ĥ⁻²(G, A)` factor input to the general cup representative
`groupCohomology.tateCup_homologyπ_tmul` at the corner `(-2, 1)`. -/
-- blueprint.tex cup:tate (Prop. 2.13) — source-column bridge representative at `(-2)`
theorem tateCohomologyIsoLinearYonedaHomology_tateNegClass (A : Rep k G)
    (x : Rep.EquivariantValueFun A (Fin 2 → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A 1 x) :
    (tateCohomologyIsoLinearYonedaHomology A (-2)).hom.hom
        (TateCohomology.tateNegClass A 1 x hx)
      = ((homCochainComplex A).homologyπ (-2)).hom (tateNegTwoHomCycle A x hx) := by
  have hnat := homologyπ_comp_tateCohomologyIsoLinearYonedaHomology_hom A (-2)
  -- Element form of the naturality square at `tateNegTwoTateCycle A x hx`.
  have hel := congrArg (fun φ : (tateComplex A).cycles (-2) ⟶ _ =>
      φ.hom (tateNegTwoTateCycle A x hx)) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hel
  -- The `eqToHom (tateCohomology_def …).symm` is (defeq) the identity, so the `homologyπ`
  -- class of `tateNegTwoTateCycle` is exactly `tateNegClass A 1 x hx`.
  have heq : (eqToHom (TateCohomology.tateCohomology_def A (-2)).symm).hom
        (((tateComplex A).homologyπ (-2)).hom (tateNegTwoTateCycle A x hx))
      = TateCohomology.tateNegClass A 1 x hx :=
    homologyπ_tateNegTwoTateCycle A x hx
  rw [tateNegTwoHomCycle, ← hel, heq]

end groupCohomology
