/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateComparison

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.CochainDescent

public import CFT.RepresentationTheory.Homological.TateCohomology.TateNegModel


/-!
# General negative-degree chain-level representative of `tateNegClass A n`

This file delivers, at **every** negative Tate degree `Int.negSucc n = -(n+1) ≤ -2`
(`[NeZero n]`), the source-column input to the general cup representative
`groupCohomology.tateCup_homologyπ_tmul`: an explicit cycle of the complete-resolution
`Hom_G(X_•, A)` cochain complex `homCochainComplex A` in degree `Int.negSucc n`
that represents the negative-degree Tate class `tateNegClass A n x hx` under the
comparison bridge `groupCohomology.tateCohomologyIsoLinearYonedaHomology A (Int.negSucc n)`.

It is the general-degree analogue of `groupCohomology.TateNegTwoChainRepr` (the `n = 1`,
degree `-2` case): the low-degree `negTwoCyclesIsoCycles₁` / `isoCycles₁` seam
identifications are replaced by the `ConnectData`-level general cycles iso
`negTateCyclesIso`, obtained from Mathlib's `restrictionCyclesIso` /
`restrictionLEIso` exactly as `TateCohomology.isoGroupHomology` (via
`CochainComplex.ConnectData.homologyIsoNeg`) is at the homology level.

## Main results

* `groupCohomology.negTateCyclesIso` — the cycles-level iso
  `(tateComplex A).cycles (Int.negSucc n) ≅ groupHomology.cycles A n`, the source
  analogue of `tateCohomologyIsoGroupHomology A (Int.negSucc n) n`.
* `groupCohomology.homologyπ_negTateCyclesIso` — its compatibility with
  `tateCohomologyIsoGroupHomology` and `groupHomology.π`.
* `groupCohomology.tateNegClassHomCochainCycle` — the `homCochainComplex A` cycle at degree
  `Int.negSucc n` representing `tateNegClass A n x hx`.
* `groupCohomology.tateCohomologyIsoLinearYonedaHomology_hom_tateNegClass` — the
  comparison-bridge identity (`hu` input of `tateCup_homologyπ_tmul`).

Snake-free / crux-free: no dimension-shift SES is used and the crux tower is not
touched; the class equality is obtained from the cycles-level compatibility
`homologyπ_negTateCyclesIso` and `homologyπ` naturality of the fixed chain
comparison `tateComplexIsoLinearYoneda`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G] [DecidableEq G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/CochainDescent.lean` does.
noncomputable local instance fintypeOfFiniteTateNegChainRepr : Fintype G := Fintype.ofFinite G

/-- **General negative-degree native cycles ↔ group-homology cycles identification.**

The degree `Int.negSucc n = -(n+1)` slot of `tateComplex A` is the degree-`n` slot of
the inhomogeneous *chains* of `A`; this iso carries the native cycles object
`(tateComplex A).cycles (Int.negSucc n)` onto `groupHomology.cycles A n =
(inhomogeneousChains A).cycles n`, threading Mathlib's `ConnectData` restriction data
exactly as `CochainComplex.ConnectData.homologyIsoNeg` does at the homology level.

Concretely it is `restrictionCyclesIso.symm` (identifying `Ĥ`-native cycles at
`Int.negSucc n` with the cycles of the restricted complex at index `n`), followed by
the cycles functor applied to `restrictionLEIso` (identifying the restricted complex
with `inhomogeneousChains A`).  It is the source-column cycles analogue of the homology
iso `tateCohomologyIsoGroupHomology A (Int.negSucc n) n`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥ⁻ⁿ⁻¹ ≅ Hₙ`, cycles level.
-- The next index is `k' := Int.negSucc n + 1`, the one `ConnectData.homologyIsoNeg` uses, so that
-- `homologyπ_restrictionHomologyIso_inv` matches this iso syntactically (plain `rw`).
noncomputable def negTateCyclesIso (A : Rep k G) (n : ℕ) [NeZero n] :
    (tateComplex A).cycles (Int.negSucc n) ≅ groupHomology.cycles A n :=
  ((tateComplexConnectData A).cochainComplex.restrictionCyclesIso
      (ComplexShape.embeddingUpIntLE (-1)) n (n - 1) (by cases n <;> simp)
      (j' := Int.negSucc n) (k' := Int.negSucc n + 1)
      (by have := Nat.pos_of_ne_zero (NeZero.ne n)
          simp only [ComplexShape.embeddingUpIntLE_f]; omega)
      (by have := Nat.pos_of_ne_zero (NeZero.ne n)
          simp only [ComplexShape.embeddingUpIntLE_f]; omega)
      ((ComplexShape.up ℤ).next_eq' rfl)).symm ≪≫
    HomologicalComplex.cyclesMapIso (tateComplexConnectData A).restrictionLEIso n

omit [DecidableEq G] in
/-- **Native-spelling form of `homologyπ_negTateCyclesIso`.**

The same compatibility, stated with Mathlib's `ConnectData.homologyIsoNeg` (the component of
`TateCohomology.isoGroupHomology`) and the homology projection of the inhomogeneous chains,
i.e. at the spellings `(tateComplex A).homology (Int.negSucc n)` and
`(inhomogeneousChains A).homology n` that Mathlib's restriction lemmas
(`homologyπ_restrictionHomologyIso_inv`, `homologyπ_naturality`) carry, so they apply by plain
`rw`; `homologyπ_negTateCyclesIso` is this statement read through the wrappers
`tateCohomologyIsoGroupHomology` and `groupHomology.π`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥ⁻ⁿ⁻¹ ≅ Hₙ` on cycles/homology.
theorem homologyπ_homologyIsoNeg_hom (A : Rep k G) (n : ℕ) [NeZero n] :
    (tateComplex A).homologyπ (Int.negSucc n) ≫
        ((tateComplexConnectData A).homologyIsoNeg n (Int.negSucc n) (by omega)).hom
      = (negTateCyclesIso A n).hom ≫ (groupHomology.inhomogeneousChains A).homologyπ n := by
  rw [negTateCyclesIso, CochainComplex.ConnectData.homologyIsoNeg]
  simp only [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.homologyMapIso_hom,
    HomologicalComplex.cyclesMapIso_hom]
  rw [HomologicalComplex.homologyπ_restrictionHomologyIso_inv_assoc,
    HomologicalComplex.homologyπ_naturality, Category.assoc]

omit [DecidableEq G] in
/-- **Source-column compatibility for the general negative seam.**

The native homology projection at Tate degree `Int.negSucc n`, read through the
source representative iso `tateCohomologyIsoGroupHomology A (Int.negSucc n) n`
(`Ĥ⁻ⁿ⁻¹(A) ≅ Hₙ(A)`, a wrapper over `TateCohomology.isoGroupHomology`, whose
component is `ConnectData.homologyIsoNeg`), is `groupHomology.π A n` composed with the
cycles identification `negTateCyclesIso`:

    homologyπ (Int.negSucc n) ≫ (tateCohomologyIsoGroupHomology A (Int.negSucc n) n _).hom
      = (negTateCyclesIso A n).hom ≫ groupHomology.π A n.

This is the general-degree analogue of
`homologyπ_tateCohomologyIsoGroupHomology_negTwo`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥ⁻ⁿ⁻¹ ≅ Hₙ` on cycles/homology.
theorem homologyπ_negTateCyclesIso (A : Rep k G) (n : ℕ) [NeZero n] :
    (tateComplex A).homologyπ (Int.negSucc n) ≫
        (TateCohomology.tateCohomologyIsoGroupHomology A (Int.negSucc n) n
          (by omega)).hom
      = (negTateCyclesIso A n).hom ≫ groupHomology.π A n :=
  homologyπ_homologyIsoNeg_hom A n

/-- **Source-column `tateComplex` cycle at degree `Int.negSucc n`.**  Transports the
inhomogeneous `n`-cycle `reduceCycle A n x hx` (representing `Hₙ(G, A)`) into the
degree-`Int.negSucc n` native cycles object `(tateComplex A).cycles (Int.negSucc n)`
through the general cycles iso `negTateCyclesIso`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11); cup:tate (Prop. 2.13)
noncomputable def tateNegTateCycle (A : Rep k G) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A n x) :
    (tateComplex A).cycles (Int.negSucc n) :=
  (negTateCyclesIso A n).inv.hom (TateCohomology.reduceCycle A n x hx)

/-- **Complete-resolution `Hom_G(X_•, A)` cycle at degree `Int.negSucc n`.**  The image
of `tateNegTateCycle A n x hx` under the cochain comparison `tateComplexIsoLinearYoneda
A`; it lives in `(homCochainComplex A).cycles (Int.negSucc n)` and represents
`tateNegClass A n x hx` under the comparison bridge (see
`tateCohomologyIsoLinearYonedaHomology_hom_tateNegClass`).

This is the negative-degree first-slot chain input (`hu` factor) to the general cup
representative `groupCohomology.tateCup_homologyπ_tmul`.  It is the general-degree analogue of
the second-slot builder `tateCocycleClassHomCochainCycle` and of the `n = 1` builder
`tateNegTwoHomCycle`. -/
-- blueprint.tex cup:tate (Prop. 2.13) — source-column chain representative at `Int.negSucc n`
noncomputable def tateNegClassHomCochainCycle (A : Rep k G) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A n x) :
    (homCochainComplex A).cycles (Int.negSucc n) :=
  (HomologicalComplex.cyclesMap (tateComplexIsoLinearYoneda A).hom (Int.negSucc n)).hom
    (tateNegTateCycle A n x hx)

omit [DecidableEq G] in
/-- **Native-spelling class of a transported cycle.**  For an inhomogeneous `n`-cycle `z`,
the native homology class of `(negTateCyclesIso A n).inv z` is the image of the class of `z`
under the inverse of Mathlib's `ConnectData.homologyIsoNeg`.  Element-wise form of
`homologyπ_homologyIsoNeg_hom`, stated (like it) at spellings that are well-typed at
`.implicit` transparency. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — `tateNegClass` chain representative
theorem homologyπ_negTateCyclesIso_inv_apply (A : Rep k G) (n : ℕ) [NeZero n]
    (z : (groupHomology.inhomogeneousChains A).cycles n) :
    ((tateComplex A).homologyπ (Int.negSucc n)).hom ((negTateCyclesIso A n).inv.hom z)
      = ((tateComplexConnectData A).homologyIsoNeg n (Int.negSucc n) (by omega)).inv.hom
          (((groupHomology.inhomogeneousChains A).homologyπ n).hom z) := by
  have h := congrArg (fun φ => φ.hom ((negTateCyclesIso A n).inv.hom z))
    (homologyπ_homologyIsoNeg_hom A n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_inv_apply] at h
  rw [← h, ModuleCat.inv_hom_apply]

/-- **Class of `tateNegTateCycle` is `tateNegClass`.**  The homology class of the
`tateComplex A` cycle `tateNegTateCycle A n x hx` at degree `Int.negSucc n` is exactly
the negative-degree Tate class `tateNegClass A n x hx ∈ Ĥ⁻ⁿ⁻¹(G, A)`.

Proof: `tateNegTateCycle` is `(negTateCyclesIso A n).inv (reduceCycle …)` and
`tateNegClass` is `isoGH.inv (π A n (reduceCycle …))`, so this is
`homologyπ_negTateCyclesIso_inv_apply` at `z = reduceCycle A n x hx`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — `tateNegClass` chain representative
theorem homologyπ_tateNegTateCycle (A : Rep k G) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A n x) :
    ((tateComplex A).homologyπ (Int.negSucc n)).hom (tateNegTateCycle A n x hx)
      = TateCohomology.tateNegClass A n x hx :=
  homologyπ_negTateCyclesIso_inv_apply A n (TateCohomology.reduceCycle A n x hx)

/-- **Comparison-bridge chain representative of `tateNegClass A n` (general degree).**
The forward comparison bridge `tateCohomologyIsoLinearYonedaHomology A (Int.negSucc n)`
sends the source Tate class `tateNegClass A n x hx ∈ Ĥ⁻ⁿ⁻¹(G, A)` to the class of the
explicit `homCochainComplex A` cycle `tateNegClassHomCochainCycle A n x hx`.  This is
the `hu` input of `groupCohomology.tateCup_homologyπ_tmul` at the first (negative-degree) slot.

Proof (snake-free): the `homologyπ`-naturality of the fixed cochain comparison
`tateComplexIsoLinearYoneda` (`homologyπ_comp_tateCohomologyIsoLinearYonedaHomology_hom`)
transports the cycle-level class identity `homologyπ_tateNegTateCycle`, the residual
`eqToHom (tateCohomology_def …)` being the identity. -/
-- blueprint.tex cup:tate (Prop. 2.13) — source-column bridge representative at `Int.negSucc n`
theorem tateCohomologyIsoLinearYonedaHomology_hom_tateNegClass (A : Rep k G) (n : ℕ)
    [NeZero n] (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A n x) :
    (tateCohomologyIsoLinearYonedaHomology A (Int.negSucc n)).hom.hom
        (TateCohomology.tateNegClass A n x hx)
      = ((homCochainComplex A).homologyπ (Int.negSucc n)).hom
          (tateNegClassHomCochainCycle A n x hx) := by
  have hnat := homologyπ_comp_tateCohomologyIsoLinearYonedaHomology_hom A (Int.negSucc n)
  have hel := congrArg (fun φ : (tateComplex A).cycles (Int.negSucc n) ⟶ _ =>
      φ.hom (tateNegTateCycle A n x hx)) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hel
  have heq : (eqToHom (TateCohomology.tateCohomology_def A (Int.negSucc n)).symm).hom
        (((tateComplex A).homologyπ (Int.negSucc n)).hom (tateNegTateCycle A n x hx))
      = TateCohomology.tateNegClass A n x hx :=
    homologyπ_tateNegTateCycle A n x hx
  rw [tateNegClassHomCochainCycle, ← hel, heq]

omit [DecidableEq G] in
set_option backward.isDefEq.respectTransparency false in
/-- **Cycles-level compatibility of `negTateCyclesIso` with the cycle inclusions.**
The inverse cycles iso `negTateCyclesIso A n` intertwines the inhomogeneous-chains
cycle inclusion `groupHomology.iCycles A n` with the native `tateComplex A`
cycle inclusion at degree `Int.negSucc n`:

    (negTateCyclesIso A n).inv ≫ (tateComplex A).iCycles (Int.negSucc n)
      = groupHomology.iCycles A n.

Both cycles ambients are the degree-`n` inhomogeneous chains `(Fin n → G) →₀ A`
(the `restrictionXIso`/`restrictionLEIso` shape crossings cancel), so no residual
identification remains.  This is the cycles-level analogue of
`homologyπ_negTateCyclesIso`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11): `Ĥ⁻ⁿ⁻¹ ≅ Hₙ` on cycles, underlying inclusions.
theorem negTateCyclesIso_inv_iCycles (A : Rep k G) (n : ℕ) [NeZero n] :
    (negTateCyclesIso A n).inv ≫ (tateComplex A).iCycles (Int.negSucc n)
      = groupHomology.iCycles A n := by
  rw [negTateCyclesIso]
  simp only [Iso.trans_inv, Iso.symm_inv, HomologicalComplex.cyclesMapIso_inv,
    Category.assoc, HomologicalComplex.restrictionCyclesIso_hom_iCycles,
    HomologicalComplex.cyclesMap_i_assoc,
    CochainComplex.ConnectData.restrictionLEIso_inv_f,
    HomologicalComplex.restrictionXIso, eqToIso.inv, eqToIso.hom, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

/-- **Underlying chain of `tateNegTateCycle` is `reduce x`.**  The native cycle
inclusion of `tateNegTateCycle A n x hx` at degree `Int.negSucc n` is exactly the
inhomogeneous chain `reduce A n x ∈ (Fin n → G) →₀ A`, obtained by transporting
`iCycles_reduceCycle` across the cycles compatibility
`negTateCyclesIso_inv_iCycles`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11) — underlying chain of the source cycle
theorem iCycles_tateNegTateCycle (A : Rep k G) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A n x) :
    ((tateComplex A).iCycles (Int.negSucc n)).hom (tateNegTateCycle A n x hx)
      = TateCohomology.reduce A n x := by
  rw [tateNegTateCycle]
  have h := congrArg
    (fun φ : groupHomology.cycles A n ⟶ _ => φ.hom (TateCohomology.reduceCycle A n x hx))
    (negTateCyclesIso_inv_iCycles A n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.trans (TateCohomology.iCycles_reduceCycle A n x hx)

/-- **Explicit underlying cochain of `tateNegClassHomCochainCycle` (F1 glue input).**
The cycle inclusion `iCycles` of the first-slot negative-degree representative
`tateNegClassHomCochainCycle A n x hx` is the explicit `Hom_G(X_{-(n+1)}, A)`
cochain obtained from `reduce A n x` through the negative-degree comparison
component `tateComplexIsoLinearYoneda.componentNegEquiv A n`:

    (homCochainComplex A).iCycles (Int.negSucc n) (tateNegClassHomCochainCycle A n x hx)
      = tateComplexIsoLinearYoneda.componentNegEquiv A n (reduce A n x).

Unfolded through `reduce_apply_single_sum`, `reduce A n x =
∑_{y : Fin n → G} single y (x (Fin.partialProd y))`, so the right-hand side is the
transpose (`Rep.diagonalHomEquiv`/self-duality) cochain built directly from the
permutation-basis values of `x`.  This is the morphism
`(X).X (Int.negSucc n) ⟶ A` that the piece-(3a) glue substitutes into
`cochainCup D φ (Int.negSucc n) N (·) (iCycles zb)`.

Proof: `cyclesMap_i` turns `iCycles ∘ cyclesMap (tateComplexIsoLinearYoneda A).hom`
into `(tateComplex A).iCycles` followed by the degree-`Int.negSucc n` comparison
component, which is `componentNeg = componentNegEquiv.toModuleIso`; then
`iCycles_tateNegTateCycle` computes the source underlying chain as `reduce A n x`. -/
-- blueprint.tex cup:tate (Prop. 2.13) — explicit source-slot cochain at `Int.negSucc n`
theorem iCycles_tateNegClassHomCochainCycle (A : Rep k G) (n : ℕ) [NeZero n]
    (x : Rep.EquivariantValueFun A (Fin (n + 1) → G))
    (hx : TateCohomology.IsCompleteResolutionCocycle A n x) :
    ((homCochainComplex A).iCycles (Int.negSucc n)).hom
        (tateNegClassHomCochainCycle A n x hx)
      = tateComplexIsoLinearYoneda.componentNegEquiv A n (TateCohomology.reduce A n x) := by
  rw [tateNegClassHomCochainCycle]
  have h := congrArg
    (fun φ : (tateComplex A).cycles (Int.negSucc n) ⟶ _ => φ.hom (tateNegTateCycle A n x hx))
    (HomologicalComplex.cyclesMap_i (tateComplexIsoLinearYoneda A).hom (Int.negSucc n))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [h, iCycles_tateNegTateCycle, tateComplexIsoLinearYoneda_hom_f_negSucc]
  simp only [tateComplexIsoLinearYoneda.componentNeg, LinearEquiv.toModuleIso_hom]
  rfl

end groupCohomology
