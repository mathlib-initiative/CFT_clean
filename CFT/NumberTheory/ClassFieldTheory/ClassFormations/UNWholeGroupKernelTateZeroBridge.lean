/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateProfiniteZeroIsoQuotNaturality

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNWholeGroupKernelSES

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESDefs


/-!
# Part 9: abstract↔profinite bridge for `Θ⁰(G, kernel j)` (terminal Tate snake)

Task `dual-abstract-htate-flexibility-reroute-1-1-2-1-1-2-2-3`.

This module supplies the **purely formal** identification connecting the ABSTRACT
membership form of the ι-mono half `kernelInvariants_norm_injective`
(`UNWholeGroupKernelTateZero.lean`), stated in terms of `invariants (kernel j).ρ`
/ `universalNorms A` / `universalNorms (kernel j)`, to the PROFINITE terminal Tate
LES map `ι = tateLESMapι (kernel j) A (kernel.ι j) 0`.

There is no divisibility, König, or `δ = 0` analysis here.  The whole content is
the naturality square of the degree-`0` identification `Θ⁰(G,C) ≅ C^G / N_G C`
(`tateProfiniteZeroIsoQuot` + `tateProfiniteZeroIsoQuot_naturality_zero`): under
the two quotient presentations for `C ∈ {kernel j, A}`, the profinite map
`tateProfiniteMap (kernel j) A (kernel.ι j) 0` is the quotient map induced by
`(kernel.ι j).hom` on the universal-norm quotients.  Hence injectivity of `ι`
(equivalently `δ = 0`) transports to the abstract membership conclusion.

The `δ = 0` analytic core that supplies `Function.Injective ι` is the assembly
task `dual-abstract-htate-flexibility-reroute-1-1-2-1-1-2-2-4`, which consumes the
bridge lemma below.

## Reuse

`tateProfiniteZeroIsoQuot`, `tateProfiniteZeroIsoQuot_naturality_zero`,
`coeffInvariantsMapG`, `coeffInvariantsMapG_coe`,
`coeffInvariantsMapG_universalNorms_comap_le`
(`TateProfiniteZeroIsoQuot.lean` / `…Naturality.lean`); `tateLESMapι`
(`TateLESDefs.lean`); `kernel`, `kernel.ι`, `kerLevelCompact`
(`UNWholeGroupKernelSES.lean`); `universalNorms`, `invariants`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

omit [TotallyDisconnectedSpace G] in
/-- **abstract↔profinite bridge for the terminal ι-mono half** (option (b) of task
`dual-abstract-htate-flexibility-reroute-1-1-2-1-1-2-2-3`).

GIVEN that the terminal Tate LES map
`ι = tateLESMapι (kernel j) A (kernel.ι j) 0 : Θ⁰(G, kernel j) → Θ⁰(G, A)` is
injective (equivalently the whole-group connecting map `δ` vanishes), the ABSTRACT
membership conclusion of `kernelInvariants_norm_injective` holds: any `G`-invariant
`c` of `A' = kernel j` whose image `(kernel.ι j).hom c` is a universal norm of `A`
is itself a universal norm of `A' = kernel j`.

The proof is the naturality square of `Θ⁰(G,C) ≅ C^G / N_G C`
(`tateProfiniteZeroIsoQuot_naturality_zero`): under the quotient presentations for
`C ∈ {kernel j, A}` the map `ι` is the quotient map induced by `(kernel.ι j).hom`
on the universal-norm quotients, so its injectivity is exactly the membership
implication.  No divisibility / König / `δ = 0` content lives here — that is the
consumer task `…-2-2-4`. -/
-- blueprint.tex cf:tate-les-lc(i) (Θ⁰ terminal snake, abstract↔profinite bridge)
theorem kernelInvariants_norm_injective_of_tateLESMapι_injective
    (A A'' : Rep.{u} k G) (j : A ⟶ A'')
    (hlcA : IsLevelCompact A) (hlcA'' : IsLevelCompact A'')
    (hj : IsContinuousFixedMap hlcA hlcA'' j)
    (hinj : Function.Injective (tateLESMapι (kernel j) A (kernel.ι j) 0).hom)
    (c : ↥(kernel j)) (hc : c ∈ invariants (kernel j).ρ)
    (hmem : (kernel.ι j).hom c ∈ universalNorms A) :
    c ∈ universalNorms (kernel j) := by
  have hA' : IsLevelCompact (kernel j) := kerLevelCompact hlcA hlcA'' hj
  -- Naturality square: `ι`, read through the universal-norm presentations, is the
  -- quotient map induced by `(kernel.ι j).hom` on `C^G / N_G C`.
  have hnat := tateProfiniteZeroIsoQuot_naturality_zero (kernel j) A (kernel.ι j) hA' hlcA
  -- `ι = tateProfiniteMap …` is mono, hence so is the conjugated composite.
  have hmonoι : Mono (tateProfiniteMap (kernel j) A (kernel.ι j) 0) :=
    (ModuleCat.mono_iff_injective _).2 hinj
  have hmonoRHS : Mono ((tateProfiniteZeroIsoQuot (kernel j) hA').inv
      ≫ tateProfiniteMap (kernel j) A (kernel.ι j) 0
      ≫ (tateProfiniteZeroIsoQuot A hlcA).hom) := inferInstance
  rw [hnat] at hmonoRHS
  -- ⇒ the induced quotient map `mapQ` is injective.
  have hmqinj := (ModuleCat.mono_iff_injective _).1 hmonoRHS
  simp only [ModuleCat.hom_ofHom] at hmqinj
  -- Element chase: `mapQ [c] = [ (kernel.ι j).hom c ] = 0`, so `[c] = 0`.
  have hc' : (⟨c, hc⟩ : invariants (kernel j).ρ)
      ∈ (universalNorms (kernel j)).comap (invariants (kernel j).ρ).subtype := by
    rw [← Submodule.Quotient.mk_eq_zero]
    apply hmqinj
    rw [map_zero, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.subtype_apply, coeffInvariantsMapG_coe]
    exact hmem
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hc'
  exact hc'

end ClassFieldTheory
