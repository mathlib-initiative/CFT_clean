/-
Copyright (c) 2026 CFT contributors. All rights reserved.
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.NormSnake

public import CFT.RepresentationTheory.Homological.ContCohomology.Deflation


/-!
# Change-of-group naturality of the norm SES connecting map `normSESδ`

For a finite group `G`, a normal subgroup `P ⊴ G`, and a short exact sequence
`T` of `Rep k G`, the norm SES snake connecting map
`ContinuousCohomology.normSESδ`
(`kernel N_{T.X₃} ⟶ cokernel N_{T.X₁}`, defined in `NormSnake.lean`) is
compatible with the change-of-group deflation `kernel.map` / `cokernel.map`
induced by the tying middle square
`normCoinvariantsToInvariants_comp_invariantsInclToFixed`.  Concretely the square

    kernel N_{T.X₃}   --normSESδ hT-->   cokernel N_{T.X₁}
         │ kernel.map (tying square)          │ cokernel.map (tying square)
         ▼                                    ▼
    kernel N_{T'.X₃}  --normSESδ hT'-->  cokernel N_{T'.X₁}

commutes, where `T' = T.map (Rep.quotientToInvariantsFunctor P)` and the vertical
legs are the `kernel.map` / `cokernel.map` of the tying square — the same maps
that appear in `deflationTateNegOne_kernelMap` / `deflationTateZero_eq_cokernelMap`.

This is the naturality piece consumed by the assembly task
`profinite-cohom-5-2-1-1-1-1-3-1-2`.

The proof assembles a `ShortComplex.SnakeInput.Hom` from the deflation maps of the
coinvariants (`h0CoeffNorm`) and invariants (`invariantsInclToFixed`) rows, whose
kernel / cokernel legs are the `kernel.map` / `cokernel.map` of the tying square,
and invokes `ShortComplex.SnakeInput.naturality_δ`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace ContinuousCohomology

open TateCohomology

-- Route P (p15-finite-refactor-6-2): hypothesis binders [Fintype _] -> [Finite _];
-- enumerations are supplied locally via Fintype.ofFinite (Route-P idiom).
variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateNormSnakeMorphism.lean`).
noncomputable local instance instFintypeOfFiniteNormSnakeDefl (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

section NormSnakeDeflation

variable (A B : Rep k G) (U : Subgroup G) [U.Normal] [Finite U]

omit [Finite G] in
/-- The coefficient identity `φ^U : A^U → B^U` (`(quotientToInvariantsFunctor U).map φ`)
carries the coefficient norm `N_U : A → A^U` to `N_U : B → B^U`, i.e.
`φ^U (N_U x) = N_U (φ x)`; this is `φ ∘ N_U = N_U ∘ φ` on underlying vectors,
because `φ` commutes with the `U`-action (`Rep.hom_comm_apply`). -/
lemma quotToInv_map_normToInvariants {A B : Rep k G} (φ : A ⟶ B) (x : A.V) :
    ((Rep.quotientToInvariantsFunctor (k := k) U).map φ).hom (normToInvariants A U x)
      = normToInvariants B U (φ.hom x) := by
  apply Subtype.ext
  change φ.hom ((normToInvariants A U x : A.V)) = (normToInvariants B U (φ.hom x) : B.V)
  rw [normToInvariants_coe, normToInvariants_coe, normEndo_apply, normEndo_apply, map_sum]
  exact Finset.sum_congr rfl fun τ _ => Rep.hom_comm_apply φ (τ : G) x

omit [Finite G] in
/-- **Coefficient naturality of the H₀ coefficient norm** `h0CoeffNorm`
(`\label{profinite-cohom:deflation}`): for `φ : A ⟶ B` over `G`, the coinvariants
deflation `h0CoeffNorm A U : A_G ⟶ (A^U)_{G/U}` commutes with the induced maps on
coinvariants over `G` and over `G/U`.  On generators it is
`φ^U (N_U x) = N_U (φ x)` (`quotToInv_map_normToInvariants`). -/
lemma h0CoeffNorm_naturality {A B : Rep k G} (φ : A ⟶ B) :
    h0CoeffNorm A U
        ≫ (Rep.coinvariantsFunctor k (G ⧸ U)).map
            ((Rep.quotientToInvariantsFunctor (k := k) U).map φ)
      = (Rep.coinvariantsFunctor k G).map φ ≫ h0CoeffNorm B U := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  refine Representation.Coinvariants.induction_on z fun x => ?_
  change ((Rep.coinvariantsFunctor k (G ⧸ U)).map
        ((Rep.quotientToInvariantsFunctor (k := k) U).map φ)).hom
      ((h0CoeffNorm A U).hom (Representation.Coinvariants.mk A.ρ x))
    = (h0CoeffNorm B U).hom
        (((Rep.coinvariantsFunctor k G).map φ).hom (Representation.Coinvariants.mk A.ρ x))
  rw [h0CoeffNorm_apply_mk A U x]
  change Representation.Coinvariants.mk (Rep.quotientToInvariants B U).ρ
        (((Rep.quotientToInvariantsFunctor (k := k) U).map φ).hom (normToInvariants A U x))
    = (h0CoeffNorm B U).hom (Representation.Coinvariants.mk B.ρ (φ.hom x))
  rw [h0CoeffNorm_apply_mk B U (φ.hom x)]
  exact congrArg (Representation.Coinvariants.mk (Rep.quotientToInvariants B U).ρ)
    (quotToInv_map_normToInvariants U φ x)

omit [Finite G] [Finite ↥U] in
/-- **Coefficient naturality of the invariants inclusion** `invariantsInclToFixed`
(`\label{profinite-cohom:deflation}`): for `φ : A ⟶ B` over `G`, the identity
inclusion `A^G → (A^U)^{G/U}` commutes with the induced maps on invariants over
`G` and over `G/U`.  On underlying vectors both legs are `φ`. -/
lemma invariantsInclToFixed_naturality {A B : Rep k G} (φ : A ⟶ B) :
    ModuleCat.ofHom (invariantsInclToFixed A U)
        ≫ (Rep.invariantsFunctor k (G ⧸ U)).map
            ((Rep.quotientToInvariantsFunctor (k := k) U).map φ)
      = (Rep.invariantsFunctor k G).map φ
          ≫ ModuleCat.ofHom (invariantsInclToFixed B U) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  apply Subtype.ext
  apply Subtype.ext
  rfl

end NormSnakeDeflation

section Naturality

variable {T : ShortComplex (Rep k G)} (hT : T.ShortExact)
  (P : Subgroup G) [P.Normal] [Finite P]
  (hT' : (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).ShortExact)

/-- The deflation morphism of coinvariants rows `T_G ⟶ T'_{G/P}`, objectwise the
H₀ coefficient norm `h0CoeffNorm`, with commuting squares from
`h0CoeffNorm_naturality`. -/
@[implicit_reducible]
noncomputable def coinvDeflHom :
    (normSnakeInput hT).L₁ ⟶ (normSnakeInput hT').L₁ :=
  ShortComplex.homMk
    (h0CoeffNorm T.X₁ P) (h0CoeffNorm T.X₂ P) (h0CoeffNorm T.X₃ P)
    (h0CoeffNorm_naturality P T.f) (h0CoeffNorm_naturality P T.g)

/-- The deflation morphism of invariants rows `T^G ⟶ T'^{G/P}`, objectwise the
identity inclusion `invariantsInclToFixed`, with commuting squares from
`invariantsInclToFixed_naturality`. -/
@[implicit_reducible]
noncomputable def invDeflHom :
    (normSnakeInput hT).L₂ ⟶ (normSnakeInput hT').L₂ :=
  ShortComplex.homMk
    (ModuleCat.ofHom (invariantsInclToFixed T.X₁ P))
    (ModuleCat.ofHom (invariantsInclToFixed T.X₂ P))
    (ModuleCat.ofHom (invariantsInclToFixed T.X₃ P))
    (invariantsInclToFixed_naturality P T.f) (invariantsInclToFixed_naturality P T.g)

/-- The tying middle square as a morphism-of-short-complexes identity:
`coinvDeflHom ≫ normVert T' = normVert T ≫ invDeflHom`.  Objectwise this is
`normCoinvariantsToInvariants_comp_invariantsInclToFixed`. -/
lemma coinvDeflHom_comp_normVert :
    coinvDeflHom hT P hT' ≫ normVert (T.map (Rep.quotientToInvariantsFunctor (k := k) P))
      = normVert T ≫ invDeflHom hT P hT' := by
  apply ShortComplex.hom_ext
  · exact (normCoinvariantsToInvariants_comp_invariantsInclToFixed T.X₁ P).symm
  · exact (normCoinvariantsToInvariants_comp_invariantsInclToFixed T.X₂ P).symm
  · exact (normCoinvariantsToInvariants_comp_invariantsInclToFixed T.X₃ P).symm

/-- The morphism of norm snake inputs `normSnakeInput hT ⟶ normSnakeInput hT'`
induced by the change of group `G → G/P`: the middle legs are the deflation maps
`coinvDeflHom` / `invDeflHom`, and the outer legs are the `kernel.map` /
`cokernel.map` of the tying square `coinvDeflHom_comp_normVert`. -/
@[implicit_reducible]
noncomputable def normSnakeHom :
    normSnakeInput hT ⟶ normSnakeInput hT' where
  f₀ := kernel.map (normVert T)
          (normVert (T.map (Rep.quotientToInvariantsFunctor (k := k) P)))
          (coinvDeflHom hT P hT') (invDeflHom hT P hT')
          (coinvDeflHom_comp_normVert hT P hT').symm
  f₁ := coinvDeflHom hT P hT'
  f₂ := invDeflHom hT P hT'
  f₃ := cokernel.map (normVert T)
          (normVert (T.map (Rep.quotientToInvariantsFunctor (k := k) P)))
          (coinvDeflHom hT P hT') (invDeflHom hT P hT')
          (coinvDeflHom_comp_normVert hT P hT')
  comm₀₁ := by
    dsimp only [normSnakeInput]
    exact (kernel.lift_ι _ _ _)
  comm₁₂ := coinvDeflHom_comp_normVert hT P hT'
  comm₂₃ := by
    dsimp only [normSnakeInput]
    exact (cokernel.π_desc _ _ _).symm

-- Long proof (PORT_STANDARD rule 7, ~45 tactic lines).  Is the length necessary?  Yes, but
-- almost all of it is *restatement*: the `change` that puts the tying-square targets in their
-- `(T.map …).Xᵢ` spelling and the two `have`s that name the transported outer legs; the argument
-- proper is `hnat` (Mathlib's `SnakeInput.naturality_δ`) plus three rewrites.  Is there a lemma to
-- extract or a construction to fix?  The two transport steps are already general lemmas
-- (`preserves_cokernel_iso_comp_cokernel_map`, `kernel_map_comp_preserves_kernel_iso_inv`); what is
-- left is the explicit argument list of `kernel.map`/`cokernel.map` for the tying square, which
-- would only shrink behind a one-use abbreviation for those legs — not worth a definition, and the
-- objects themselves are fixed by the statement.  Is the strategy suboptimal or circular?  Neither:
-- it is the snake naturality of `normSnakeHom` read through the presentation isos, linear, and no
-- lemma it uses depends on this theorem.
set_option maxHeartbeats 500000 in
-- Measured (hygiene-heartbeats-18): elaborates at 500000 heartbeats, fails at
-- 450000.  Residual cost is the defeq-heavy `change` restatement of the tying
-- square target objects (`Rep.quotientToInvariants T.Xᵢ P` vs
-- `(T.map (quotientToInvariantsFunctor P)).Xᵢ`) plus the final `rw` chain's `isDefEq`
-- over the kernel/cokernel presentation isos; the transport API has no cover for this
-- snake-naturality object seam.  Reduced from the retired 1600000 over-ceiling override.
/-- **Change-of-group naturality of the norm SES connecting map** `normSESδ`.
For a finite group `G`, a normal subgroup `P ⊴ G`, and a short exact sequence `T`
of `Rep k G` (staying short exact after `P`-invariants, `hT'`), the snake
connecting map `normSESδ` commutes with the change-of-group deflation legs: the
`kernel.map` (source `T.X₃`) and `cokernel.map` (source `T.X₁`) of the tying
middle square `normCoinvariantsToInvariants_comp_invariantsInclToFixed`.

These are the same `kernel.map` / `cokernel.map` maps appearing in
`deflationTateNegOne_kernelMap` / `deflationTateZero_eq_cokernelMap`; this is the
naturality piece consumed by the assembly task
`profinite-cohom-5-2-1-1-1-1-3-1-2`.  Proved by assembling the deflation maps of
the coinvariants / invariants rows into a `ShortComplex.SnakeInput.Hom`
(`normSnakeHom`) and invoking `ShortComplex.SnakeInput.naturality_δ`, transporting
the outer legs across the kernel/cokernel presentation isos with the
`PreservesKernel.iso` / `PreservesCokernel.iso` naturality lemmas. -/
-- blueprint.tex profinite-cohom:tate-les (norm SES δ ↔ deflation kernel.map/cokernel.map)
theorem normSESδ_deflation_naturality :
    normSESδ hT ≫ cokernel.map (normCoinvariantsToInvariants.{u, u} T.X₁)
        (normCoinvariantsToInvariants.{u, u} (Rep.quotientToInvariants T.X₁ P))
        (h0CoeffNorm T.X₁ P)
        (ModuleCat.ofHom (invariantsInclToFixed T.X₁ P))
        (normCoinvariantsToInvariants_comp_invariantsInclToFixed T.X₁ P).symm
      = kernel.map (normCoinvariantsToInvariants.{u, u} T.X₃)
          (normCoinvariantsToInvariants.{u, u} (Rep.quotientToInvariants T.X₃ P))
          (h0CoeffNorm T.X₃ P)
          (ModuleCat.ofHom (invariantsInclToFixed T.X₃ P))
          (normCoinvariantsToInvariants_comp_invariantsInclToFixed T.X₃ P)
        ≫ normSESδ hT' := by
  -- Restate the tying-square target objects `Rep.quotientToInvariants T.Xᵢ P` in their
  -- `(T.map (quotientToInvariantsFunctor P)).Xᵢ` form (definitionally equal), so
  -- they match the norm cokernel/kernel presentation isos `normSnakeL₃X₁Iso hT'`
  -- / `normSnakeL₀X₃Iso hT'` syntactically.
  change normSESδ hT ≫ cokernel.map (normCoinvariantsToInvariants.{u, u} T.X₁)
        (normCoinvariantsToInvariants.{u, u}
          (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).X₁)
        (h0CoeffNorm T.X₁ P) (ModuleCat.ofHom (invariantsInclToFixed T.X₁ P))
        (normCoinvariantsToInvariants_comp_invariantsInclToFixed T.X₁ P).symm
      = kernel.map (normCoinvariantsToInvariants.{u, u} T.X₃)
          (normCoinvariantsToInvariants.{u, u}
            (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).X₃)
          (h0CoeffNorm T.X₃ P) (ModuleCat.ofHom (invariantsInclToFixed T.X₃ P))
          (normCoinvariantsToInvariants_comp_invariantsInclToFixed T.X₃ P)
        ≫ normSESδ hT'
  have hnat := ShortComplex.SnakeInput.naturality_δ (normSnakeHom hT P hT')
  have hcok := preserves_cokernel_iso_comp_cokernel_map (G := ShortComplex.π₁)
      (f := normVert T)
      (normVert (T.map (Rep.quotientToInvariantsFunctor (k := k) P)))
      (coinvDeflHom hT P hT') (invDeflHom hT P hT')
      (coinvDeflHom_comp_normVert hT P hT')
  have hker := kernel_map_comp_preserves_kernel_iso_inv (G := ShortComplex.π₃)
      (f := normVert T)
      (normVert (T.map (Rep.quotientToInvariantsFunctor (k := k) P)))
      (coinvDeflHom hT P hT') (invDeflHom hT P hT')
      (coinvDeflHom_comp_normVert hT P hT').symm
  -- The two outer legs of the snake morphism, transported to the honest
  -- kernel/cokernel presentations `normSnakeL₀X₃Iso` / `normSnakeL₃X₁Iso`.
  have e_cok : (normSnakeHom hT P hT').f₃.τ₁ ≫ (normSnakeL₃X₁Iso hT').hom
      = (normSnakeL₃X₁Iso hT).hom ≫
          cokernel.map (normCoinvariantsToInvariants.{u, u} T.X₁)
            (normCoinvariantsToInvariants.{u, u}
              (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).X₁) (h0CoeffNorm T.X₁ P)
            (ModuleCat.ofHom (invariantsInclToFixed T.X₁ P))
            (normCoinvariantsToInvariants_comp_invariantsInclToFixed T.X₁ P).symm := hcok.symm
  have e_ker : kernel.map (normCoinvariantsToInvariants.{u, u} T.X₃)
          (normCoinvariantsToInvariants.{u, u}
            (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).X₃) (h0CoeffNorm T.X₃ P)
          (ModuleCat.ofHom (invariantsInclToFixed T.X₃ P))
          (normCoinvariantsToInvariants_comp_invariantsInclToFixed T.X₃ P)
        ≫ (normSnakeL₀X₃Iso hT').inv
      = (normSnakeL₀X₃Iso hT).inv ≫ (normSnakeHom hT P hT').f₀.τ₃ := hker
  unfold normSESδ normSnakeδ
  simp only [Category.assoc]
  rw [← e_cok, ← Category.assoc ((normSnakeInput hT).δ), hnat, Category.assoc,
    ← Category.assoc _ (normSnakeL₀X₃Iso hT').inv, e_ker, Category.assoc]

end Naturality

end ContinuousCohomology
