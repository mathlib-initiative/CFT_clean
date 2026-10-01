/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.TateLESBoundaryZeroSnakeMixed



/-!
# Part 9(c): the snake-input morphism `N ⟶ M` and the target-comparison `<targetPres>`

This module is part (c) of the corrected route for the zero-branch bridge
(`profinite-cup-8-6-1-1-2-4-1`, blueprint `\label{cf:tate-les-lc}`(i)).  Building on
the mixed snake input `M = unMixedSnakeInput` and the norm factorization
`unLayerNorm/unResidualNorm = π ; N_{G⧸V} ; incl` (part (a),
`TateLESBoundaryZeroSnakeMixed.lean`), it supplies:

* `unMixedSnakeHomN` — the `ShortComplex.SnakeInput.Hom` from the source snake
  `N = normSnakeInput (unSurjColumn_shortExact A A'' j V hV)` (the norm snake of the
  `\UN`-surjectivity column over `G ⧸ V`) into the mixed snake input `M`.  Its top
  leg `f₁` is the identity on the shared coinvariants row over `G ⧸ V`; its middle
  leg `f₂` is the inclusion `unInvariantsInclVert : (·)^{G⧸V} ↪ (·)^G`; and the
  outer legs `f₀ = kernel.map`, `f₃ = cokernel.map` are induced accordingly.  The
  three commuting squares are structural: `M.v₁₂ = N.v₁₂ ≫ f₂` *by definition* of
  `unMixedVert`, and the outer squares are the defining `kernel.lift_ι` /
  `cokernel.π_desc` identities.

* `unMixedSnakeδ_naturality` — the raw `naturality_δ` square
  `N.δ ≫ f₃.τ₁ = f₀.τ₃ ≫ M.δ`.

* `unSnakeTargetPres` — the concrete `<targetPres>` comparison
  `cokernel N_{X₁} ⟶ unSnakeTarget`, defined as the `cokernel.desc` induced by the
  left-leg inclusion `incl = unResidualInvariantsIncl`, together with its
  characterisation lemma `cokernel.π ≫ unSnakeTargetPres = incl ≫ cokernel.π
  unResidualNorm`.  This is the object consumed by the glue child (`-4-1-4`) and the
  reconciliation sibling (`-4-1-2-4-2`).

## Reuse

We reuse `unMixedSnakeInput`, `unMixedVert`, `unInvariantsInclVert`,
`unResidualInvariantsIncl`, `unResidualNorm_factor` (part (a)); `unSurjColumn`,
`unSurjColumn_shortExact`, `unSurjColumn_X₁` (`UNSurjectivityColumn.lean`);
`unResidualNorm`, `unSnakeTarget` (`TateLESBoundaryZeroSnakeLayer.lean`);
`normSnakeInput`, `normVert`, `normSESδ`, `normSnakeL₀X₃Iso`, `normSnakeL₃X₁Iso`
(`ProfiniteCohomology/NormSnake.lean`); and Mathlib's `kernel.map`, `cokernel.map`,
`cokernel.desc`, `ShortComplex.SnakeInput.naturality_δ`.
-/

open CategoryTheory Limits Representation CFT.ProfiniteCohomology

namespace CFT.ClassFormations

open CFT.Foundations

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G)
  [Finite (G ⧸ V.toSubgroup)]

/-! ## The snake-input morphism `N ⟶ M` -/

set_option maxHeartbeats 400000 in -- SnakeInput.Hom assembly (kernel/cokernel objects
-- + preservation instances) elaborates above the default budget, as `unMixedSnakeInput`
-- BUMP (A.1, translation 5): the snake-input legs are typed through `(unMixedSnakeInput …).L₁/L₂`
-- and `unResidualNorm` (on `↥(unResidualA' …)`) is applied to `↑(unResidualRep …)`; the goals are
-- type-correct only at `default`, so `rw` needs the `.types` knob off.
set_option backward.isDefEq.respectTransparency.types false in
/-- **The snake-input morphism `N ⟶ M`.**  From the source norm snake
`N = normSnakeInput (unSurjColumn_shortExact A A'' j V hV)` (the tying-norm snake of
the `\UN`-surjectivity column over `G ⧸ V`) into the mixed snake input
`M = unMixedSnakeInput …`.  Top leg `f₁ = 𝟙` on the shared coinvariants row over
`G ⧸ V`; middle leg `f₂ = unInvariantsInclVert` (the inclusion
`(·)^{G⧸V} ↪ (·)^G`); outer legs `f₀ = kernel.map`, `f₃ = cokernel.map` induced by
the vertical square `M.v₁₂ = N.v₁₂ ≫ f₂` (which is `unMixedVert`'s definition). -/
-- blueprint.tex cf:tate-les-lc(i) (snake-input morphism `N ⟶ M`)
noncomputable def unMixedSnakeHomN (hV : UNNormImageSurjAt A A'' j V) :
    (normSnakeInput (unSurjColumn_shortExact A A'' j V hV)).Hom
      (unMixedSnakeInput A' A A'' i j hij hexact hmono V hV) where
  f₀ := kernel.map (normVert (unSurjColumn A A'' j V))
    (unMixedVert A' A A'' i j hij hexact hmono V)
    (𝟙 _) (unInvariantsInclVert A' A A'' i j hij hexact hmono V)
    (Category.id_comp _).symm
  f₁ := 𝟙 _
  f₂ := unInvariantsInclVert A' A A'' i j hij hexact hmono V
  f₃ := cokernel.map (normVert (unSurjColumn A A'' j V))
    (unMixedVert A' A A'' i j hij hexact hmono V)
    (𝟙 _) (unInvariantsInclVert A' A A'' i j hij hexact hmono V)
    (Category.id_comp _).symm
  comm₀₁ := by
    change kernel.map _ _ _ _ _ ≫ kernel.ι _ = kernel.ι _ ≫ 𝟙 _
    rw [Category.comp_id, kernel.lift_ι]
    exact Category.comp_id _
  comm₁₂ := by
    change 𝟙 _ ≫ _ = normVert (unSurjColumn A A'' j V)
      ≫ unInvariantsInclVert A' A A'' i j hij hexact hmono V
    rw [Category.id_comp]; rfl
  comm₂₃ := by
    change unInvariantsInclVert A' A A'' i j hij hexact hmono V ≫ cokernel.π _
      = cokernel.π _ ≫ cokernel.map _ _ _ _ _
    rw [cokernel.π_desc]

/-! ## The raw `naturality_δ` square `N.δ ≫ f₃.τ₁ = f₀.τ₃ ≫ M.δ` -/

/-- **The raw δ-naturality square of `unMixedSnakeHomN`.**  `ShortComplex.SnakeInput.naturality_δ`
applied to the snake-input morphism `N ⟶ M`: the source snake connecting map
`N.δ = (normSnakeInput (unSurjColumn_shortExact …)).δ` followed by the cokernel-side
leg `f₃.τ₁` equals the kernel-side leg `f₀.τ₃` followed by the mixed snake connecting
map `M.δ`.  This is the raw snake-input-level identity; its conjugation to the honest
kernel/cokernel presentations (`normSESδ`, `unSnakeTargetPres`) is the deliverable of
the glue child.  The equation type is left INFERRED (mirroring
`restrictedNormSnakeδ_naturalityQ`) so the `Fintype`/short-exactness instances match
the ones `naturality_δ` resolves internally. -/
-- blueprint.tex cf:tate-les-lc(i) (δ-naturality square, N ⟶ M)
noncomputable def unMixedSnakeδ_naturality (hV : UNNormImageSurjAt A A'' j V) :=
  ShortComplex.SnakeInput.naturality_δ (unMixedSnakeHomN A' A A'' i j hij hexact hmono V hV)

/-! ## The target comparison `<targetPres>` : `cokernel N_{X₁} ⟶ unSnakeTarget` -/

-- The descent proof threads a faithful element-level identity through three nested
-- subrepresentation coercions (`unResidualRep ⊆ unLayerRep ⊆ fixedRep`) plus the
-- `normCoinvariantsToInvariants`/`Coinvariants.lift` seam; this genuinely needs slightly
-- more than the default budget for the final defeq (not covered by the transport API,
-- which does not span the residual-norm coercion tower).  It is heavy, not divergent.
set_option maxHeartbeats 400000 in -- heavy residual-norm coercion-tower defeq (not divergent)
set_option backward.isDefEq.respectTransparency.types false in
/-- **The descent condition for `<targetPres>`.**  The residual tying norm
`N_{G⧸V} = normCoinvariantsToInvariants (unResidualRep A A'' j V)` followed by the
left-leg inclusion `incl` and the cokernel projection of `unResidualNorm` vanishes.
Mathematically this is the factorization `unResidualNorm = incl ∘ N_{G⧸V} ∘ Coinvariants.mk`
(`unResidualNorm_factor`): precomposing with the epi `Coinvariants.mk` turns the
composite into `unResidualNorm ≫ cokernel.π unResidualNorm = 0` (`cokernel.condition`).
Stated over `unResidualRep` (rather than `(unSurjColumn …).X₁`, to which it is defeq via
`unSurjColumn_X₁`) so all `invariants`/coinvariants coercions resolve through a single
instance path and the `rw`/`reassoc_of%` steps do not hit the `.X₁` transparency seam. -/
-- blueprint.tex cf:tate-les-lc(i) (`<targetPres>` well-definedness / descent condition)
theorem unResidualNorm_descZero :
    normCoinvariantsToInvariants.{u, u} (unResidualRep A A'' j V)
        ≫ ModuleCat.ofHom (unResidualInvariantsIncl A' A A'' i j hexact hmono V)
          ≫ cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono V))
      = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  -- Present the coinvariant class as `Coinvariants.mk ρ x` via surjectivity of `mk`; this
  -- keeps the coinvariants projection in its plain `Coinvariants.mk` form and avoids the
  -- whnf-divergent `((coinvariantsMk …).app _).hom = Coinvariants.mk _` unfolding.
  obtain ⟨x, rfl⟩ :=
    Representation.Coinvariants.mk_surjective (unResidualRep A A'' j V).ρ c
  -- The factorization `unResidualNorm = incl ∘ N_{G⧸V} ∘ mk` (part (a)) in *applied* form.
  -- We reprove it applied (rather than consuming `unResidualNorm_factor` via `congr_fun`,
  -- whose composite `(incl ∘ₗ N.hom ∘ₗ mk) x` does not reduce to `incl (N.hom (mk x))`
  -- across the poisoned `normCoinvariantsToInvariants` codomain coercion), by the `hmono`
  -- descent used for `unResidualNorm_factor` itself: after `i.hom`, both sides collapse to
  -- `Representation.norm (Rep.quotientToInvariants A V).ρ` of the underlying value via the two nested
  -- subrepresentations `unResidualRep ⊆ unLayerRep ⊆ fixedRep`.
  have hval :
      unResidualNorm A' A A'' i j hij hexact hmono V x
        = (unResidualInvariantsIncl A' A A'' i j hexact hmono V)
            ((normCoinvariantsToInvariants (unResidualRep A A'' j V)).hom
              (Representation.Coinvariants.mk (unResidualRep A A'' j V).ρ x)) := by
    apply Subtype.ext
    refine hmono ?_
    change i.hom ((unResidualNorm A' A A'' i j hij hexact hmono V x : invariants A'.ρ) : A')
      = i.hom ((unResidualInvariantsIncl A' A A'' i j hexact hmono V
          ((normCoinvariantsToInvariants (unResidualRep A A'' j V)).hom
            (Representation.Coinvariants.mk (unResidualRep A A'' j V).ρ x)) : invariants A'.ρ) : A')
    rw [unResidualNorm_ihom_coe, unResidualInvariantsIncl_coe, unResidualPreimage_spec,
      unResidualToA_apply, unLayerNorm_coe, layerNorm]
    -- Reduce `N_{G⧸V}.hom (mk x)` to `norm (unResidualRep).ρ x` (defeq: `Coinvariants.lift_mk`
    -- + `LinearMap.codRestrict` coe), matching the `norm`-image side of `e1`.
    have hNmk : (((normCoinvariantsToInvariants (unResidualRep A A'' j V)).hom
          (Representation.Coinvariants.mk (unResidualRep A A'' j V).ρ x)) : unResidualRep A A'' j V)
        = (unResidualRep A A'' j V).ρ.norm x := by
      erw [ModuleCat.hom_ofHom, Representation.Coinvariants.lift_mk]
      rfl
    rw [hNmk]
    have e1 := congrArg
      (fun w : (layerUniversalNorms A V) => ((w : Rep.quotientToInvariants A V.toSubgroup) : A))
      (norm_subrepresentation_coe (unLayerRep A V) (unResidualA' A A'' j V)
        (unResidualA'_le_comap A A'' j V) x)
    have e2 := congrArg (fun w : Rep.quotientToInvariants A V.toSubgroup => (w : A))
      (norm_subrepresentation_coe (Rep.quotientToInvariants A V.toSubgroup) (layerUniversalNorms A V)
        (layerUniversalNorms_le_comap A V) x.1)
    -- under the uniform `Fintype.ofFinite` migration both `norm`s resolve their
    -- `Fintype (G ⧸ V)` through the same instance, so no bridge is needed
    exact e2.symm.trans e1.symm
  -- `unResidualNorm ≫ cokernel.π unResidualNorm = 0`, read on the element `x`.
  have hc := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    (cokernel.condition (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono V)))) x
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at hc ⊢
  rw [← hval]
  exact hc

-- Elaborating the `cokernel.desc` re-checks the (heavy, non-divergent) descent obligation
-- `unResidualNorm_descZero` against `f ≫ g = 0`, replaying the same residual-norm coercion
-- defeq; it needs the same slightly-raised budget as `unResidualNorm_descZero` itself
-- (not covered by the transport API).

/-- **The target-comparison map `<targetPres>`.**  The comparison
`cokernel N_{X₁} ⟶ unSnakeTarget A' A A'' i j hij hexact hmono V`, where
`N_{X₁} = normCoinvariantsToInvariants.{u, u} (unSurjColumn A A'' j V).X₁`
(`= normCoinvariantsToInvariants (unResidualRep A A'' j V)`, the residual tying norm
over `G⁄V`) and `unSnakeTarget = cokernel (unResidualNorm …)` (the full-`G`
`(A')^G / N_{G/V}A'(V)` object).  It is the `cokernel.desc` induced by the left-leg
inclusion `incl = unResidualInvariantsIncl` on the numerators: on a class
`cokernel.π N_{X₁} c` it returns `cokernel.π unResidualNorm (incl c)`.

Well-definedness (the descent condition `N_{X₁} ≫ incl ≫ cokernel.π unResidualNorm = 0`)
is the norm factorization `unResidualNorm = incl ∘ N_{G⁄V} ∘ Coinvariants.mk` of part (a)
(`unResidualNorm_factor`): since `Coinvariants.mk` is epi, `N_{X₁} ≫ incl` factors as
the `Coinvariants.mk`-image of `unResidualNorm`, which `cokernel.π unResidualNorm`
annihilates.  This is the object consumed by the glue child (`-4-1-4`) and the
reconciliation sibling (`-4-1-2-4-2`). -/
-- blueprint.tex cf:tate-les-lc(i) (target comparison `<targetPres>`, cokernel.map incl)
noncomputable def unSnakeTargetPres (hV : UNNormImageSurjAt A A'' j V) :
    cokernel (normCoinvariantsToInvariants.{u, u} (unResidualRep A A'' j V))
      ⟶ unSnakeTarget A' A A'' i j hij hexact hmono V :=
  -- The cokernel object is phrased over `unResidualRep A A'' j V`, which is *definitionally*
  -- `(unSurjColumn A A'' j V).X₁` (`unSurjColumn_X₁`, an rfl `@[simp]` lemma), so this is the
  -- same cokernel `N_{X₁}` of the snake column.  We phrase it over `unResidualRep` rather
  -- than `.X₁` because `.X₁` appears in instance positions where the projection defeq
  -- `(unSurjColumn …).X₁ → unResidualRep` triggers a whnf blow-up; a consumer needing the
  -- `.X₁` spelling bridges with a single `simp only [unSurjColumn_X₁]`.
  cokernel.desc (normCoinvariantsToInvariants.{u, u} (unResidualRep A A'' j V))
    (ModuleCat.ofHom (unResidualInvariantsIncl A' A A'' i j hexact hmono V)
      ≫ cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono V)))
    (unResidualNorm_descZero A' A A'' i j hij hexact hmono V)

/-- **Characterisation of `<targetPres>`** (the `cokernel.π_desc` form).  Precomposing
`unSnakeTargetPres` with the cokernel projection `cokernel.π N_{X₁}` recovers the
left-leg inclusion `incl` followed by the cokernel projection of `unResidualNorm`.
This is the public handle both the glue child and the reconciliation sibling rewrite
with. -/
-- blueprint.tex cf:tate-les-lc(i) (`<targetPres>` characterisation via `cokernel.π_desc`)
theorem cokernelπ_unSnakeTargetPres (hV : UNNormImageSurjAt A A'' j V) :
    cokernel.π (normCoinvariantsToInvariants.{u, u} (unResidualRep A A'' j V))
        ≫ unSnakeTargetPres A' A A'' i j hij hexact hmono V hV
      = ModuleCat.ofHom (unResidualInvariantsIncl A' A A'' i j hexact hmono V)
        ≫ cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono V)) :=
  cokernel.π_desc _ _ _

/-! ## The source (kernel) presentation iso `M.L₀.X₃ ≅ kernel N_{X₃}` -/

/-- **The layer-invariants inclusion `incl₃` is a monomorphism.**  The right-column
inclusion `unLayerInvariantsIncl A'' V : (\UN_V A'')^{G⧸V} ↪ (A'')^G` is injective
(it is a chain of `Submodule.subtype`s under a `codRestrict`, so it never changes the
underlying `A''`-value), hence a `Mono` in `ModuleCat`.  This is the fact that makes
`ker(normVert ; incl) = ker(normVert)` on the `τ₃` component. -/
-- blueprint.tex cf:tate-les-lc(i) (`incl₃` mono ⇒ ker unchanged on τ₃)
instance unLayerInvariantsIncl_mono (A'' : Rep k G) (V : OpenNormalSubgroup G) :
    Mono (ModuleCat.ofHom (unLayerInvariantsIncl A'' V)) := by
  rw [ModuleCat.mono_iff_injective]
  intro a b hab
  have h2 := congrArg (fun z : invariants A''.ρ => (z : A'')) hab
  simp only [ModuleCat.hom_ofHom, unLayerInvariantsIncl_coe] at h2
  exact Subtype.ext (Subtype.ext (Subtype.ext h2))


/-- **The source (kernel) presentation iso** `M.L₀.X₃ ≅ kernel N_{X₃}`.  The kernel
row object `M.L₀.X₃ = (kernel (unMixedVert …)).X₃` is transported by the
kernel-preserving projection `ShortComplex.π₃` to the objectwise kernel
`kernel (unMixedVert.τ₃)`, and since `unMixedVert.τ₃ = N_{X₃} ; incl₃` with
`incl₃ = unLayerInvariantsIncl A'' V` MONO (`unLayerInvariantsIncl_mono`), Mathlib's
`kernelCompMono` identifies `kernel (N_{X₃} ; incl₃) ≅ kernel N_{X₃}`, where
`N_{X₃} = normCoinvariantsToInvariants (unSurjColumn A A'' j V).X₃`.  This is the
source-side presentation iso the conjugated naturality (b) uses; the Hom leg
`(unMixedSnakeHomN …).f₀.τ₃` is coherent with it via `unMixedSnakeKerLeg`. -/
-- blueprint.tex cf:tate-les-lc(i) (source/kernel presentation iso `M.L₀.X₃ ≅ kernel N_{X₃}`)
noncomputable def unMixedSnakeL₀X₃Iso (hV : UNNormImageSurjAt A A'' j V) :
    (unMixedSnakeInput A' A A'' i j hij hexact hmono V hV).L₀.X₃
      ≅ kernel (normCoinvariantsToInvariants.{u, u} (unSurjColumn A A'' j V).X₃) :=
  haveI : Mono ((unInvariantsInclVert A' A A'' i j hij hexact hmono V).τ₃) := by
    rw [unInvariantsInclVert_τ₃]; exact unLayerInvariantsIncl_mono A'' V
  PreservesKernel.iso ShortComplex.π₃ (unMixedVert A' A A'' i j hij hexact hmono V)
    ≪≫ kernelCompMono (normVert (unSurjColumn A A'' j V)).τ₃
        (unInvariantsInclVert A' A A'' i j hij hexact hmono V).τ₃

/-! ## The kernel-leg coherence lemma -/

set_option maxHeartbeats 400000 in -- kernel-comparison/preservation seam, as `unMixedSnakeL₀X₃Iso`
set_option backward.isDefEq.respectTransparency false in
/-- **The kernel-leg coherence lemma.**  Transposed analogue of the model's
`restrictedNormSnakeKerLeg_subrepU'`: the source Hom leg
`(unMixedSnakeHomN …).f₀.τ₃ : N.L₀.X₃ ⟶ M.L₀.X₃` followed by the source presentation
iso `(unMixedSnakeL₀X₃Iso …).hom` recovers the honest source presentation iso
`(normSnakeL₀X₃Iso (unSurjColumn_shortExact …)).hom`.  Both sides are maps into
`kernel N_{X₃}`, so equality is checked after the mono `kernel.ι`; the `f₀`-leg is a
`kernel.map` with left leg `𝟙`, so `f₀ ; kernel.ι (unMixedVert) = kernel.ι (normVert)`
(`kernel.lift_ι`), while both presentation isos are `kernelComparison`s
(`PreservesKernel.iso_hom`) whose `; kernel.ι` collapse to `π₃.map (kernel.ι …)`
(`kernelComparison_comp_ι`).  Equivalently `(unMixedSnakeL₀X₃Iso).inv =
(normSnakeL₀X₃Iso N).inv ; f₀.τ₃`, the form the glue child (-3-4) rewrites with in
`rw [← hcok, reassoc_of% hQ]; simp only [Iso.hom_inv_id_assoc]`. -/
-- blueprint.tex cf:tate-les-lc(i) (kernel-leg coherence `f₀.τ₃ ; L₀X₃Iso.hom`)
theorem unMixedSnakeKerLeg (hV : UNNormImageSurjAt A A'' j V) :
    (unMixedSnakeHomN A' A A'' i j hij hexact hmono V hV).f₀.τ₃
        ≫ (unMixedSnakeL₀X₃Iso A' A A'' i j hij hexact hmono V hV).hom
      = (normSnakeL₀X₃Iso (unSurjColumn_shortExact A A'' j V hV)).hom := by
  rw [← cancel_mono (kernel.ι
    (normCoinvariantsToInvariants.{u, u} (unSurjColumn A A'' j V).X₃))]
  -- Both presentation isos are `kernelComparison`s; `; kernel.ι` collapses them to the
  -- snake-input kernel legs `.v₀₁.τ₃` (`PreservesKernel.iso_hom`, `kernelComparison_comp_ι`),
  -- expressed in the snake input's own vocabulary to avoid the `unMixedSnakeInput.L₀ =
  -- kernel unMixedVert` / `unMixedVert = normVert ; incl` semireducible seams.
  have hR : (normSnakeL₀X₃Iso (unSurjColumn_shortExact A A'' j V hV)).hom
        ≫ kernel.ι (normCoinvariantsToInvariants.{u, u} (unSurjColumn A A'' j V).X₃)
      = (normSnakeInput (unSurjColumn_shortExact A A'' j V hV)).v₀₁.τ₃ := by
    simp only [normSnakeL₀X₃Iso, PreservesKernel.iso_hom]
    exact kernelComparison_comp_ι (normVert (unSurjColumn A A'' j V)) ShortComplex.π₃
  have hL : (unMixedSnakeL₀X₃Iso A' A A'' i j hij hexact hmono V hV).hom
        ≫ kernel.ι (normCoinvariantsToInvariants.{u, u} (unSurjColumn A A'' j V).X₃)
      = (unMixedSnakeInput A' A A'' i j hij hexact hmono V hV).v₀₁.τ₃ := by
    simp only [unMixedSnakeL₀X₃Iso, Iso.trans_hom, Category.assoc, kernelCompMono_hom,
      normVert_τ₃, PreservesKernel.iso_hom]
    rw [kernel.lift_ι]
    exact kernelComparison_comp_ι (unMixedVert A' A A'' i j hij hexact hmono V) ShortComplex.π₃
  rw [Category.assoc, hL, hR]
  -- The snake-input `Hom` commuting square `comm₀₁ : f₀ ; M.v₀₁ = N.v₀₁ ; f₁` with `f₁ = 𝟙`,
  -- transported to `τ₃` by the (kernel-preserving) projection `π₃`.
  have hc := congrArg ShortComplex.π₃.map
    (unMixedSnakeHomN A' A A'' i j hij hexact hmono V hV).comm₀₁
  -- `hc : f₀.τ₃ ; M.v₀₁.τ₃ = N.v₀₁.τ₃ ; f₁.τ₃`; the top leg `f₁ = 𝟙`.
  simp only [Functor.map_comp, unMixedSnakeHomN] at hc
  exact hc

/-! ## The target (cokernel) comparison `M.L₃.X₁ ⟶ unSnakeTarget` -/

-- The `cokernel.desc` re-checks the descent obligation
-- `unMixedVert.τ₁ ≫ cokernel.π unResidualNorm = 0`, which replays the (heavy,
-- non-divergent) residual-norm coercion defeq of `unResidualNorm_descZero`; it needs
-- the same slightly-raised budget.  `respectTransparency false` is required for the
-- `(unSurjColumn …).X₁ → unResidualRep` bridge (as in the kernel-leg lemma).
set_option maxHeartbeats 400000 in -- replays descZero obligation defeq (heavy, not divergent)
set_option backward.isDefEq.respectTransparency false in
/-- **The target (cokernel) comparison** `M.L₃.X₁ ⟶ unSnakeTarget`.  Here
`M.L₃.X₁ = (cokernel (unMixedVert …)).X₁`, transported by the cokernel-preserving
projection `ShortComplex.π₁` to the objectwise cokernel `cokernel (unMixedVert.τ₁)`,
and `unMixedVert.τ₁ = N_{X₁} ≫ incl` with `N_{X₁} = normCoinvariantsToInvariants
(unSurjColumn …).X₁` and `incl = unResidualInvariantsIncl`.  Since
`unSnakeTarget = cokernel (unResidualNorm)` and
`unResidualNorm = incl ∘ N_{G⧸V} ∘ Coinvariants.mk` (`unResidualNorm_factor`), the
cokernel projection `cokernel.π unResidualNorm` descends along `unMixedVert.τ₁`
(the descent condition being `unResidualNorm_descZero` bridged through
`unSurjColumn_X₁`), giving the `cokernel.desc` comparison.  Its cokernel-leg
coherence with the honest source presentation is `unMixedSnakeCokerLeg`. -/
-- blueprint.tex cf:tate-les-lc(i) (target comparison `M.L₃.X₁ ⟶ unSnakeTarget`)
noncomputable def unMixedSnakeTargetComparison (hV : UNNormImageSurjAt A A'' j V) :
    (unMixedSnakeInput A' A A'' i j hij hexact hmono V hV).L₃.X₁
      ⟶ unSnakeTarget A' A A'' i j hij hexact hmono V :=
  (PreservesCokernel.iso ShortComplex.π₁
      (unMixedVert A' A A'' i j hij hexact hmono V)).hom
    ≫ cokernel.desc (unMixedVert A' A A'' i j hij hexact hmono V).τ₁
        (cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono V)))
        (by
          have hτ : (unMixedVert A' A A'' i j hij hexact hmono V).τ₁
              = normCoinvariantsToInvariants.{u, u} ((unSurjColumn A A'' j V).X₁)
                ≫ ModuleCat.ofHom (unResidualInvariantsIncl A' A A'' i j hexact hmono V) := by
            simp only [unMixedVert, ShortComplex.comp_τ₁, normVert_τ₁, unInvariantsInclVert_τ₁]
          rw [hτ, Category.assoc]
          simp only [unSurjColumn_X₁]
          exact unResidualNorm_descZero A' A A'' i j hij hexact hmono V)

/-! ## The cokernel-leg coherence lemma -/

set_option maxHeartbeats 400000 in -- cokernel-comparison/preservation seam, as `unMixedSnakeTargetComparison`
set_option backward.isDefEq.respectTransparency false in
/-- **The cokernel-leg coherence lemma.**  Transposed analogue of the model's
`restrictedNormSnakeCokerLeg_subrepU'`: the target Hom leg
`(unMixedSnakeHomN …).f₃.τ₁ : N.L₃.X₁ ⟶ M.L₃.X₁` followed by the target comparison
`unMixedSnakeTargetComparison` recovers the honest source presentation iso
`(normSnakeL₃X₁Iso (unSurjColumn_shortExact …)).hom` followed by the exported target
presentation `unSnakeTargetPres`.  Both sides are maps `N.L₃.X₁ ⟶ unSnakeTarget`, so
equality is checked after the epi `N.v₂₃.τ₁` (`= cokernel.π (normVert …)` on the
first position, epi since `normSnakeL₃X₁Iso_τ_π` factors it as `cokernel.π ≫ iso`);
both sides then collapse to `incl ≫ cokernel.π unResidualNorm`, the LHS via the
snake-input `Hom` square `comm₂₃` + `PreservesCokernel.π_iso_hom` + `cokernel.π_desc`,
the RHS via `normSnakeL₃X₁Iso_τ_π` + `cokernelπ_unSnakeTargetPres`.  Stated exactly in
the form the glue child (`-3-4`) rewrites with (`rw [← hcok]` slot of the model glue
block). -/
-- blueprint.tex cf:tate-les-lc(i) (cokernel-leg coherence `f₃.τ₁ ; targetComparison`)
theorem unMixedSnakeCokerLeg (hV : UNNormImageSurjAt A A'' j V) :
    (unMixedSnakeHomN A' A A'' i j hij hexact hmono V hV).f₃.τ₁
        ≫ unMixedSnakeTargetComparison A' A A'' i j hij hexact hmono V hV
      = (normSnakeL₃X₁Iso (unSurjColumn_shortExact A A'' j V hV)).hom
          ≫ unSnakeTargetPres A' A A'' i j hij hexact hmono V hV := by
  -- `N.v₂₃.τ₁` is epi: `normSnakeL₃X₁Iso_τ_π` factors it as `cokernel.π ≫ iso.inv⁻¹`.
  haveI : Epi ((normSnakeInput (unSurjColumn_shortExact A A'' j V hV)).v₂₃.τ₁) := by
    have hfac : (normSnakeInput (unSurjColumn_shortExact A A'' j V hV)).v₂₃.τ₁
        = cokernel.π (normCoinvariantsToInvariants.{u, u} (unSurjColumn A A'' j V).X₁)
          ≫ (normSnakeL₃X₁Iso (unSurjColumn_shortExact A A'' j V hV)).inv := by
      rw [← normSnakeL₃X₁Iso_τ_π, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hfac]; infer_instance
  -- The target comparison is characterised on the objectwise cokernel projection.
  have hcomp : (unMixedSnakeInput A' A A'' i j hij hexact hmono V hV).v₂₃.τ₁
        ≫ unMixedSnakeTargetComparison A' A A'' i j hij hexact hmono V hV
      = cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono V)) := by
    have key : (unMixedSnakeInput A' A A'' i j hij hexact hmono V hV).v₂₃.τ₁
          ≫ (PreservesCokernel.iso ShortComplex.π₁
              (unMixedVert A' A A'' i j hij hexact hmono V)).hom
        = cokernel.π ((unMixedVert A' A A'' i j hij hexact hmono V).τ₁) :=
      PreservesCokernel.π_iso_hom ShortComplex.π₁ (unMixedVert A' A A'' i j hij hexact hmono V)
    rw [unMixedSnakeTargetComparison, ← Category.assoc, key, cokernel.π_desc]
  -- RHS collapse.
  have hRHS : (normSnakeInput (unSurjColumn_shortExact A A'' j V hV)).v₂₃.τ₁
        ≫ ((normSnakeL₃X₁Iso (unSurjColumn_shortExact A A'' j V hV)).hom
            ≫ unSnakeTargetPres A' A A'' i j hij hexact hmono V hV)
      = ModuleCat.ofHom (unResidualInvariantsIncl A' A A'' i j hexact hmono V)
        ≫ cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono V)) := by
    rw [← Category.assoc, normSnakeL₃X₁Iso_τ_π]
    simp only [unSurjColumn_X₁]
    exact cokernelπ_unSnakeTargetPres A' A A'' i j hij hexact hmono V hV
  -- LHS collapse via the snake `Hom` square `comm₂₃`.
  have hLHS : (normSnakeInput (unSurjColumn_shortExact A A'' j V hV)).v₂₃.τ₁
        ≫ ((unMixedSnakeHomN A' A A'' i j hij hexact hmono V hV).f₃.τ₁
            ≫ unMixedSnakeTargetComparison A' A A'' i j hij hexact hmono V hV)
      = ModuleCat.ofHom (unResidualInvariantsIncl A' A A'' i j hexact hmono V)
        ≫ cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono V)) := by
    rw [← Category.assoc, ← ShortComplex.comp_τ₁,
      ← (unMixedSnakeHomN A' A A'' i j hij hexact hmono V hV).comm₂₃,
      ShortComplex.comp_τ₁, Category.assoc, hcomp]
    rfl
  rw [← cancel_epi ((normSnakeInput (unSurjColumn_shortExact A A'' j V hV)).v₂₃.τ₁),
    hLHS, hRHS]

/-! ## The conjugated δ-naturality identity (glue for DELIVERABLE 3 form (b)) -/


-- Heartbeat bump + `respectTransparency false`: the `rw [← hcok, reassoc_of% hQ]`
-- unification and the `normSESδ`/`unSnakeTargetPres` cokernel-object seam
-- (`(unSurjColumn …).X₁` ≡ `unResidualRep …`) sit above the default budget and are
-- not covered by the transport API (ELABORATION.md meta-rule / technique 10), exactly
-- as the in-tree model `restrictedNormSnakeδ_naturality_QLegTransport'` manages them.

/-- **The conjugated δ-naturality identity `N ⟶ M`** (glue for DELIVERABLE 3 form (b)).
Assembled from the raw δ-naturality square `unMixedSnakeδ_naturality`
(`N.δ ≫ f₃.τ₁ = f₀.τ₃ ≫ M.δ`) and the two outer-leg coherence lemmas
`unMixedSnakeKerLeg` (kernel side, `f₀.τ₃ ≫ unMixedSnakeL₀X₃Iso.hom =
normSnakeL₀X₃Iso.hom`) and `unMixedSnakeCokerLeg` (cokernel side, `f₃.τ₁ ≫
unMixedSnakeTargetComparison = normSnakeL₃X₁Iso.hom ≫ unSnakeTargetPres`).

The mixed-snake connecting map `M.δ = (unMixedSnakeInput …).δ`, conjugated on the
source by the kernel presentation iso `(unMixedSnakeL₀X₃Iso …).inv` and on the target
by the cokernel comparison `unMixedSnakeTargetComparison`, coincides with the honest
norm-SES connecting map `normSESδ (unSurjColumn_shortExact …)` followed by the honest
target presentation `unSnakeTargetPres`.  This is the transposed analogue of the model
`restrictedNormSnakeδ_naturality_QLegTransport'`: here the honest connecting map lives
on the *source* norm snake `N`, so it appears on the RHS while `M.δ` is conjugated on
the LHS.  The identity is stated in the `M.δ (conjugated) = normSESδ ≫ <targetPres>`
shape consumed by the glue sibling `-4-1-4`. -/
-- blueprint.tex cf:tate-les-lc(i) (conjugated δ-naturality identity N ⟶ M, form (b))
theorem unMixedSnakeδ_conjugated (hV : UNNormImageSurjAt A A'' j V) :
    (unMixedSnakeL₀X₃Iso A' A A'' i j hij hexact hmono V hV).inv
        ≫ (unMixedSnakeInput A' A A'' i j hij hexact hmono V hV).δ
        ≫ unMixedSnakeTargetComparison A' A A'' i j hij hexact hmono V hV
      = normSESδ (unSurjColumn_shortExact A A'' j V hV)
          ≫ unSnakeTargetPres A' A A'' i j hij hexact hmono V hV := by
  have hcok := unMixedSnakeCokerLeg A' A A'' i j hij hexact hmono V hV
  have hQ := unMixedSnakeδ_naturality A' A A'' i j hij hexact hmono V hV
  have hker := unMixedSnakeKerLeg A' A A'' i j hij hexact hmono V hV
  -- Rearrange the kernel-leg coherence into the `iso.inv`-form the glue block needs:
  -- `normSnakeL₀X₃Iso.inv ≫ f₀.τ₃ = unMixedSnakeL₀X₃Iso.inv`.
  have hkerinv : (normSnakeL₀X₃Iso (unSurjColumn_shortExact A A'' j V hV)).inv
        ≫ (unMixedSnakeHomN A' A A'' i j hij hexact hmono V hV).f₀.τ₃
      = (unMixedSnakeL₀X₃Iso A' A A'' i j hij hexact hmono V hV).inv := by
    rw [Iso.inv_comp_eq]
    exact (Iso.eq_comp_inv _).mpr hker
  -- Unfold the honest `normSESδ` on the RHS into its raw `normSnakeInput.δ` conjugated
  -- by the presentation isos, then rewrite the cokernel leg back (`← hcok`), apply the
  -- raw naturality square (`reassoc_of% hQ`), and cancel the kernel leg (`hkerinv`).
  unfold normSESδ normSnakeδ
  simp only [Category.assoc]
  rw [← hcok, reassoc_of% hQ, reassoc_of% hkerinv]

end CFT.ClassFormations
