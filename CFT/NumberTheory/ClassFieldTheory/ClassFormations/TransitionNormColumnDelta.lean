/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TransitionNormColumnLimitMiddleExact


/-!
# Q1(c2) assembly: the crux read-off `[z] = 0 ↔ z ∈ N_{U/V}(A')^V`

Task `…-elbridge-2-1-1-2-3-1-1-1-1-1-steering-3-1-2-1-2-3-2` (Q1 piece (c),
assembly half).  This module supplies the **crux read-off** at the degree-`0`
end of the Tate LES for the residual deck group `Γ = U/V`:

    a class `[z] ∈ Ĥ⁰(Γ, (A')^V)` is `0`  ⟺  `z ∈ transitionNormImage A' h`
                                          ⟺  `∃ c : (A')^V, N_{U/V} c = z`.

Recall (`CFT/ClassFormations/TransitionNormColumn.lean`) the degree-`0` column

    `0 → N_{U/V}(A')^V → (A')^U → Ĥ⁰(Γ, (A')^V) → 0`

(`transitionColumnZero A' h` / `transitionColumnZero_shortExact`), whose middle
term is `(A')^U = Rep.quotientToInvariants A' U`, whose left term is the partial norm image
`N_{U/V}(A')^V = transitionNormImage A' h = range (layerNormTransition h)`, and
whose quotient is the finite-group degree-`0` Tate group
`Ĥ⁰(Γ, (A')^V) = (A')^U / N_{U/V}(A')^V`.  A class in this quotient is exactly a
class of `Submodule.Quotient.mk` for the submodule `transitionNormImage A' h`, so
"`[z] = 0`" unfolds (by `Submodule.Quotient.mk_eq_zero`) to "`z` lies in the
partial norm image", which by `mem_transitionNormImage` is precisely the
existence of a norm-transition preimage `c ∈ (A')^V`.

This is the read-off the crux `exists_fixedRep_A'_normTransition_eq`
(`CFT/ClassFormations/UNSurjectivityColumnElementBridge.lean`,
task `…-steering-3-1-2-1`) targets and against which the shared object Q2
(`…-steering-3-1-2-1-3`) proves δ-vanishing: once the connecting map `δ`
sends a class to `0` (equivalently the class lies in `ker(i∗) = image(δ)`), the
class `[z] ∈ Ĥ⁰(Γ, (A')^V)` is `0`, and this lemma converts that vanishing into
the concrete norm-transition preimage `∃ c, N_{U/V} c = z`.

## Scope note (assembly half — remaining work)

The two remaining halves of the Q1(c2) assembly — the **named connecting map**
`δ : Ĥ⁻¹(Γ, (A'')^V) → Ĥ⁰(Γ, (A')^V)` as a Lean declaration, and the **Tate LES
exactness read-off** `image(δ) = ker(i∗ : Ĥ⁰(Γ,(A')^V) → Ĥ⁰(Γ,A^V))` — are the
snake-lemma content built from the residual limit exactness of c1
(`resQuotNormLimit_middleExact`, this module's import) together with the
whole-group right-exactness `layerNormLimitMap_surjective` threading the
caller-carried `hUN`.  They are decomposed into the two follow-up children of
this task (see the task file), which consume this read-off at the `Ĥ⁰` end.

## Reuse / firewall

Imports only `TransitionNormColumnLimitMiddleExact` (which is transitively clean
of the seven forbidden negative-descent modules; see its header), hence
transitively imports the Q1 columns `TransitionNormColumn`.  No new norm
machinery is introduced: the read-off is `Submodule.Quotient.mk_eq_zero`
composed with the already-landed `mem_transitionNormImage`.

-- blueprint.tex cf:tate-les-lc(i) (degree-`0` read-off `[z] = 0 ↔ z ∈ N_{U/V}(A')^V`)
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- **Crux read-off at `Ĥ⁰(Γ, (A')^V)`.**  A class `[z]` of the layer element
`z : (A')^U = Rep.quotientToInvariants A' U` in the degree-`0` Tate quotient
`Ĥ⁰(Γ, (A')^V) = (A')^U / N_{U/V}(A')^V` is `0` **iff** `z` is a norm transition
`N_{U/V} c` from some `c : (A')^V`.

The `[z]` here is `Submodule.Quotient.mk z` for the partial norm image submodule
`transitionNormImage A' h`, which is exactly the underlying module of the
quotient term `(transitionColumnZero A' h).X₃` of the degree-`0` column
`transitionColumnZero_shortExact`.  The proof is `Submodule.Quotient.mk_eq_zero`
followed by the already-landed membership description `mem_transitionNormImage`.

This is the concrete realisation the connecting-map vanishing reads off: a
`δ`-image / `δ`-vanishing class `[z] ∈ Ĥ⁰(Γ,(A')^V)` (i.e. `[z] = 0`) is realised
as `z ∈ transitionNormImage A' h`, i.e. `∃ c : (A')^V, N_{U/V} c = z`. -/
-- blueprint.tex cf:tate-les-lc(i) (`[z] = 0 ↔ ∃ c, N_{U/V} c = z`)
theorem transitionNormQuot_mk_eq_zero_iff (A' : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (z : Rep.quotientToInvariants A' U.toSubgroup) :
    (Submodule.Quotient.mk z :
        Rep.quotientToInvariants A' U.toSubgroup ⧸ transitionNormImage A' h) = 0
      ↔ ∃ c : Rep.quotientToInvariants A' V.toSubgroup, layerNormTransition (A := A') h c = z := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact mem_transitionNormImage h

/-- **Crux read-off, membership form.**  The layer element `z : (A')^U` has
vanishing class in `Ĥ⁰(Γ, (A')^V)` **iff** it lies in the partial norm image
`transitionNormImage A' h = N_{U/V}(A')^V`.  This is the direct
`Submodule.Quotient.mk_eq_zero` form of `transitionNormQuot_mk_eq_zero_iff`,
recorded separately because the connecting-map exactness read-off
(`image(δ) = ker(i∗)`) is naturally phrased as membership in the norm image
before unfolding to the norm-transition preimage `∃ c`. -/
-- blueprint.tex cf:tate-les-lc(i) (`[z] = 0 ↔ z ∈ N_{U/V}(A')^V`)
theorem transitionNormQuot_mk_eq_zero_iff_mem (A' : Rep k G) {V U : OpenNormalSubgroup G}
    (h : V ≤ U) (z : Rep.quotientToInvariants A' U.toSubgroup) :
    (Submodule.Quotient.mk z :
        Rep.quotientToInvariants A' U.toSubgroup ⧸ transitionNormImage A' h) = 0
      ↔ z ∈ transitionNormImage A' h :=
  Submodule.Quotient.mk_eq_zero _

end ClassFieldTheory
