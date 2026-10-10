/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.EquivariantTorsionFreeSES

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeTNSyzygy

public import CFT.RepresentationTheory.Homological.GroupCohomology.Cup.TateAssocShiftRight

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerDualColumn


/-!
# Contravariant `Hom(-, C)` on the equivariant torsion/free SES is short exact

For a finitely generated `ℤ`-linear `G`-representation `A : Rep ℤ G`, the equivariant
torsion/free short exact sequence
$$ \mathrm{SFT}\,A : \quad 0 \to T \to A \to F \to 0 $$
of `ClassFieldTheory.EquivariantTorsionFreeSES` (`T = torsion ℤ A`, `F = A/T`
free) is `ℤ`-linearly split, because the quotient `F` is a free — hence projective
— `ℤ`-module.  Applying the contravariant internal-Hom functor `(Rep.ihom -).obj C`
(as packaged by `groupCohomology.dualSC`) therefore produces a short exact sequence
$$ 0 \to \mathrm{Hom}(F, C) \to \mathrm{Hom}(A, C) \to \mathrm{Hom}(T, C) \to 0 $$
in `Rep ℤ G`, i.e. `(groupCohomology.dualSC (SFT A) C).ShortExact`.

Right-exactness of `Hom(-, C)` here is exactly the vanishing of the connecting
`Ext¹_ℤ(F, C) = 0`, which holds because `F` is `ℤ`-free (⇒ projective); we realise
this vanishing concretely by the `ℤ`-linear splitting of `SFT A` fed into the
faithful-forgetful-functor argument of
`TateCohomology.ihomShortComplex_shortExact`.

This is the second prerequisite for the parent assembly
`cofinalH1Zero_dualHom_ofFormation`, faithful to
`blueprint.tex cf:tate-les-lc-surj` (the `Ext¹_ℤ = 0` clause).
-/

@[expose] public section

open CategoryTheory

namespace ClassFieldTheory

variable {G : Type} [Group G]

/-- **The equivariant torsion/free SES is `ℤ`-linearly split.**  Since the quotient
end `F = (SFT A).X₃ = freeQuotRep A` is a free — hence projective — `ℤ`-module, the
underlying `ℤ`-module SES `0 → T → A → F → 0` splits, so the torsion inclusion
`(SFT A).f` admits a `ℤ`-linear retraction `r` with
`r ∘ₗ (SFT A).f.hom.toLinearMap = LinearMap.id`.  Produced by the generic split-datum
lemma `exists_retraction_of_shortExact` from `SFT_shortExact` and the projectivity of
`F`. -/
-- blueprint.tex cf:tate-les-lc-surj (F free ⇒ SES ℤ-split ⇒ Ext¹_ℤ(F,C)=0)
theorem exists_SFT_retraction (A : Rep ℤ G) [Module.Finite ℤ A] :
    letI := (SFT A).X₁.hV2
    letI := (SFT A).X₂.hV2
    ∃ r : (SFT A).X₂.V →ₗ[ℤ] (SFT A).X₁.V,
      r ∘ₗ (SFT A).f.hom.toLinearMap = LinearMap.id := by
  refine exists_retraction_of_shortExact (SFT_shortExact A) ?_
  -- `(SFT A).X₃ = freeQuotRep A` is `ℤ`-free, hence projective; bridge the
  -- `Subsingleton`-equal `ℤ`-module structures on the coerced carrier.
  have hproj : Module.Projective ℤ (freeQuotRep A) := inferInstance
  convert hproj using 3 <;>
    first | rfl | exact Subsingleton.elim _ _

/-- **`Hom(-, C)` on the equivariant torsion/free SES is short exact.**  For a
finitely generated `A : Rep ℤ G` and any `C : Rep ℤ G`, the contravariant
internal-Hom dual of `SFT A` (as `groupCohomology.dualSC`),
$$ 0 \to \mathrm{Hom}(F, C) \to \mathrm{Hom}(A, C) \to \mathrm{Hom}(T, C) \to 0, $$
is short exact.  The precomposition maps `(MonoidalClosed.pre …).app C` are those of
`groupCohomology.dualSC (SFT A) C`; short-exactness follows from the `ℤ`-linear splitting
`exists_SFT_retraction` via `TateCohomology.ihomShortComplex_shortExact`
(transported along the bridge `groupCohomology.dualSC_eq_ihomShortComplex`). -/
-- blueprint.tex cf:tate-les-lc-surj (contravariant Hom(-,C) of the torsion/free SES, Ext¹_ℤ=0)
theorem dualSC_SFT_shortExact (A : Rep ℤ G) [Module.Finite ℤ A] (C : Rep ℤ G) :
    (groupCohomology.dualSC (SFT A) C).ShortExact := by
  obtain ⟨r, hr⟩ := exists_SFT_retraction A
  rw [groupCohomology.dualSC_eq_ihomShortComplex]
  exact TateCohomology.ihomShortComplex_shortExact (SFT_shortExact A) C r hr

end ClassFieldTheory
