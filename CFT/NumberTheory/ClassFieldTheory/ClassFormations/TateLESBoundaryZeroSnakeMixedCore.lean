/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeMixedU

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnakeMixedHom

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.TateLESBoundaryZeroSnake


/-!
# Part 9(d): the standalone snake-vs-snake δ core (`profinite-cup-8-6-1-1-2-4-1-4`)

This module is part (d) — the *glue* — of the corrected route for the zero-branch
finite-layer `tateδ` bridge (`profinite-cup-8-6-1-1-2-4-1`, blueprint
`\label{cf:tate-les-lc}`(i)).  It assembles the two `naturality_δ` identities built
by the sibling children into the standalone **`-4-1` core** lemma

    unSnakeδFactored_U_eq_normSESδ :
      unSnakeδFactored_U A' A A'' i j hij hexact hmono V hV
        = (kernelBridgeNegOne (unSurjColumn A A'' j V).X₃).hom
            ≫ normSESδ (unSurjColumn_shortExact A A'' j V hV)
            ≫ unSnakeTargetPres A' A A'' i j hij hexact hmono V hV

with the concrete source bracket `kernelBridgeNegOne` (deg-`(-1)` kernel-of-norm
presentation) and the concrete target bracket `unSnakeTargetPres`
(`cokernel.map incl` comparison), exported for the parent bridge `-4` and the
sibling `-4-2`.

## Route (machine-checked reduction)

The honest terminal connecting map `δ̄_U = unSnakeδFactored_U` factors as
`unSnakeQ ≫ δ̄_U = unSnakeδ_U` (`unSnakeδFactored_q_comp`) through the epi source
quotient `q_U = unSnakeQ`.  Cancelling that epi, the goal becomes an identity on
`unSnakeδ_U`, which we obtain by chaining:

* `unMixedSnakeδ_conjugated` (child `-4-1-3`, the `N ⟶ M` naturality):
  `normSESδ ≫ unSnakeTargetPres = unMixedSnakeL₀X₃Iso.inv ≫ M.δ
     ≫ unMixedSnakeTargetComparison`;
* the **source-frame reconciliation** `unMixedSnakeSrcReconcile`
  (`unSnakeQ ≫ kernelBridgeNegOne.hom ≫ unMixedSnakeL₀X₃Iso.inv
     = unSnakeL₀X₃Iso.inv ≫ (unMixedSnakeHomU …).f₀.τ₃`) matching the two kernel
  presentations of `M.L₀.X₃` (the `U`-frame vs the `N`-frame);
* `unMixedSnakeδ_transportU` (child `-4-1-2`, the `U ⟶ M` naturality):
  `unSnakeδ_U ≫ unSnakeL₃X₁Iso.inv ≫ f₃ᵁ.τ₁
     = unSnakeL₀X₃Iso.inv ≫ f₀ᵁ.τ₃ ≫ M.δ`;
* the **target-frame reconciliation** `unMixedSnakeTgtReconcile`
  (`unSnakeL₃X₁Iso.inv ≫ (unMixedSnakeHomU …).f₃.τ₁
     ≫ unMixedSnakeTargetComparison = 𝟙 (unSnakeTarget …)`), the `U`-side cokernel
  leg (`f₂ = 𝟙` on the shared full-`G` invariants row) composed with the target
  comparison being the identity on the shared honest cokernel `unSnakeTarget`.

The glue below performs the entire chaining and is verified by `lake build`; the two
frame-reconciliation lemmas `unMixedSnakeSrcReconcile` / `unMixedSnakeTgtReconcile`
are the remaining strictly-smaller obligations (single-row leg-coherence identities,
the `U`-side analogues of the already-proven `N`-side `unMixedSnakeKerLeg` /
`unMixedSnakeCokerLeg`), deferred to the follow-up children `-4-1-4-1` / `-4-1-4-2`.
-/

@[expose] public section

open CategoryTheory Limits Representation ContinuousCohomology

namespace ClassFieldTheory

open TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

variable (A' A A'' : Rep k G) (i : A' ⟶ A) (j : A ⟶ A'')
  (hij : i ≫ j = 0)
  (hexact : Function.Exact i.hom.toLinearMap j.hom.toLinearMap)
  (hmono : Function.Injective i.hom.toLinearMap) (V : OpenNormalSubgroup G)

/-! ## The two frame-reconciliation lemmas -/

omit [TotallyDisconnectedSpace G] in
-- `respectTransparency false`: the `unSnakeQ ≫ kernelBridgeNegOne` composition crosses the
-- `(univNormFamily A'').residualRep V ≡ (unSurjColumn A A'' j V).X₃` (`= unLayerRep A'' V`)
-- presentation seam (defeq only up to the `Rep.subrepresentation` proof argument); the two
-- degree-`(-1)` kernel-of-norm presentation isos `tateCohomologyNegOneIsoKerNorm` cancel only
-- across it.  Our side of that seam is transparent (`univNormFamily`, `unSurjColumn`,
-- `unSnakeSourceIsoKer` are `@[implicit_reducible]`; the other constructions are opened by API
-- lemmas), so what must unfold is Mathlib's (`Rep.subrepresentation`, `ShortComplex.map`/`π₃`,
-- `kernelCompMono`): the proof re-elaborates with every plain `CFT` definition of its constant
-- closure `attribute [local irreducible]` (port-classformations-l42-3).
set_option backward.isDefEq.respectTransparency false in
/-- **Source-frame reconciliation** (`-4-1-4-1`).  The two kernel presentations of the
mixed-input source object `M.L₀.X₃` agree: the `U`-frame route
`unSnakeL₀X₃Iso.inv ≫ (unMixedSnakeHomU …).f₀.τ₃` (through the bare `\UN`-snake source
`unSnakeSource A'' V` and the coinvariants-projection kernel leg `f₀ᵁ.τ₃`) coincides
with the `N`-frame route `unSnakeQ ≫ kernelBridgeNegOne.hom ≫ unMixedSnakeL₀X₃Iso.inv`
(through the honest factored source `Θ⁻¹(G⧸V, \UN_V(A''))`, the deg-`(-1)` kernel-of-norm
presentation `kernelBridgeNegOne`, and the `N`-side kernel presentation
`unMixedSnakeL₀X₃Iso`).  Both are maps `unSnakeSource A'' V ⟶ M.L₀.X₃`.  This is the
`U`-side analogue of the already-proven `N`-side kernel-leg coherence
`unMixedSnakeKerLeg`, precomposed with the `q_U`/`kernelBridgeNegOne` source bracket. -/
-- blueprint.tex cf:tate-les-lc(i) (source-frame reconciliation, U-frame = N-frame on M.L₀.X₃)
-- Proof length (~75 lines, about half comments; PORT_STANDARD rule 6). Necessary: the two
-- routes cross four presentation isos (`unMixedSnakeL₀X₃Iso`, `unSnakeL₀X₃Iso`,
-- `kernelBridgeNegOne`, `tateCohomologyNegOneIsoKerNorm`) and the snake square `comm₀₁`, each
-- needing its own collapse (`hMι`, `hUι`, `hc`, `hQ`, `hKB`, `hQt`). General lemma: `hMι` repeats
-- `hL` of `unMixedSnakeKerLeg` and is the natural `unMixedSnakeL₀X₃Iso_hom_ι`; extracting it into
-- `TateLESBoundaryZeroSnakeMixedHom` was tried (port-classformations-l42-3) and needs the same
-- `respectTransparency` marker (`rw [kernel.lift_ι]` finds no occurrence without it), i.e. a new
-- declared seam for two consumers, so it stays inline. Strategy direct, not circular.
theorem unMixedSnakeSrcReconcile (hV : UNNormImageSurjAt A A'' j V) :
    unSnakeQ A'' V
        ≫ (kernelBridgeNegOne (unSurjColumn A A'' j V).X₃).hom
        ≫ (unMixedSnakeL₀X₃Iso A' A A'' i j hij hexact hmono V hV).inv
      = (unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono V hV).inv
          ≫ (unMixedSnakeHomU A' A A'' i j hij hexact hmono V hV).f₀.τ₃ := by
  -- Cancel the mono `unMixedSnakeL₀X₃Iso.hom ≫ kernel.ι N_{X₃}` into `kernel N_{X₃}`.
  rw [← cancel_mono ((unMixedSnakeL₀X₃Iso A' A A'' i j hij hexact hmono V hV).hom
        ≫ kernel.ι (normCoinvariantsToInvariants.{u, u} (unSurjColumn A A'' j V).X₃))]
  -- `hMι`: the `N`-side source presentation iso collapses to the snake-input kernel leg `M.v₀₁.τ₃`
  --   (`kernelComparison_comp_ι` through `kernelCompMono`; copied from `unMixedSnakeKerLeg`).
  have hMι : (unMixedSnakeL₀X₃Iso A' A A'' i j hij hexact hmono V hV).hom
        ≫ kernel.ι (normCoinvariantsToInvariants.{u, u} (unSurjColumn A A'' j V).X₃)
      = (unMixedSnakeInput A' A A'' i j hij hexact hmono V hV).v₀₁.τ₃ := by
    simp only [unMixedSnakeL₀X₃Iso, Iso.trans_hom, Category.assoc, kernelCompMono_hom,
      normVert_τ₃, PreservesKernel.iso_hom]
    rw [kernel.lift_ι]
    exact kernelComparison_comp_ι (unMixedVert A' A A'' i j hij hexact hmono V) ShortComplex.π₃
  -- `hUι`: the `U`-side source presentation iso collapses to the bare snake-input kernel leg.
  have hUι : (unSnakeL₀X₃Iso A' A A'' i j hij hexact hmono V hV).hom
        ≫ kernel.ι ((normVertUN A' A A'' i j hij hexact hmono V).τ₃)
      = (normSnakeInputUN A' A A'' i j hij hexact hmono V hV).v₀₁.τ₃ := by
    rw [unSnakeL₀X₃Iso]
    simp only [PreservesKernel.iso_hom]
    exact kernelComparison_comp_ι (normVertUN A' A A'' i j hij hexact hmono V) ShortComplex.π₃
  -- `hc`: the snake-input `Hom` square `comm₀₁` at position `τ₃` (`f₀ ≫ M.v₀₁ = N.v₀₁ ≫ f₁`).
  have hc : (unMixedSnakeHomU A' A A'' i j hij hexact hmono V hV).f₀.τ₃
        ≫ (unMixedSnakeInput A' A A'' i j hij hexact hmono V hV).v₀₁.τ₃
      = (normSnakeInputUN A' A A'' i j hij hexact hmono V hV).v₀₁.τ₃
        ≫ (unMixedSnakeHomU A' A A'' i j hij hexact hmono V hV).f₁.τ₃ := by
    have h := (unMixedSnakeHomU A' A A'' i j hij hexact hmono V hV).comm₀₁
    rw [← ShortComplex.comp_τ₃, h, ShortComplex.comp_τ₃]
  -- `hQ`: presentation-iso collapse of the honest source quotient epi `q_U` (`unSnakeQ_eq`).
  have hQ : unSnakeQ A'' V
      = (unSnakeSourceIsoKer A'' V).hom
          ≫ ModuleCat.ofHom (kerUnLayerNormToTate A'' V)
          ≫ (TateCohomology.tateCohomologyNegOneIsoKerNorm
                ((univNormFamily A'').residualRep V)).inv := by
    rw [unSnakeQ, cokernelπ_comp_unSnakePresIso_inv]
  -- `hKB`: the deg-`(-1)` kernel bridge, postcomposed with `kernel.ι`, is the concrete
  --   kernel-of-norm presentation `tateCohomologyNegOneIsoKerNorm ≫ subtype`.  The RHS is stated
  --   over the (defeq) `residualRep V` frame so that the later composite with `q_U` (also framed
  --   at `residualRep V`) never builds a `residualRep/X₃`-seam-crossing composite.
  have hKB : (kernelBridgeNegOne (unSurjColumn A A'' j V).X₃).hom
        ≫ kernel.ι (normCoinvariantsToInvariants.{u, u} (unSurjColumn A A'' j V).X₃)
      = (TateCohomology.tateCohomologyNegOneIsoKerNorm (unSurjColumn A A'' j V).X₃).hom
          ≫ ModuleCat.ofHom (LinearMap.ker
              (normCoinvariantsToInvariants.{u, u} (unSurjColumn A A'' j V).X₃).hom).subtype := by
    rw [kernelBridgeNegOne, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      ModuleCat.kernelIsoKer_inv_kernel_ι]
  -- `hQt`: the honest source quotient epi composed with the deg-`(-1)` kernel-of-norm presentation
  --   iso is the plain coinvariants-class map `isoKer.hom ≫ ofHom kUNTT`; the two
  --   `tateCohomologyNegOneIsoKerNorm` presentations cancel across the residualRep/X₃ seam.  With
  --   nothing following the `tate.inv ≫ tate.hom` pair, `Iso.inv_hom_id` fires cleanly under
  --   `respectTransparency false` (the fully collapsed form is produced only inside this `have`).
  --   Proved in the `residualRep V` frame (where `tate.inv ≫ tate.hom` is a syntactically identical
  --   iso pair, so `Iso.inv_hom_id` cancels seam-free), then re-stated in the defeq `X₃` frame so
  --   the main `rw [hQt]` below abstracts the whole `q_U ≫ tate.hom` as one seam-free unit.
  have hQtRes : unSnakeQ A'' V
        ≫ (TateCohomology.tateCohomologyNegOneIsoKerNorm
            ((univNormFamily A'').residualRep V)).hom
      = (unSnakeSourceIsoKer A'' V).hom ≫ ModuleCat.ofHom (kerUnLayerNormToTate A'' V) := by
    rw [hQ, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hQt : unSnakeQ A'' V
        ≫ (TateCohomology.tateCohomologyNegOneIsoKerNorm (unSurjColumn A A'' j V).X₃).hom
      = (unSnakeSourceIsoKer A'' V).hom ≫ ModuleCat.ofHom (kerUnLayerNormToTate A'' V) := hQtRes
  -- Right-associate everything.
  simp only [Category.assoc]
  -- Reduce the RHS `U`-frame back to `kernel.ι (normVertUN.τ₃) ≫ f₁.τ₃` FIRST: cancel `Minv ≫ Mhom`
  --   (M-seam), push through the snake square `comm₀₁` (`hc`), cancel `Uinv ≫ Uhom`.  The LHS is
  --   still the seam-free `q_U ≫ KB ≫ kernel.ι`, so these value-position rewrites all apply.
  rw [Iso.inv_hom_id_assoc, hMι, hc, ← hUι]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- Collapse the LHS as the LAST rewrites: kernel bridge (`hKB`), then the tate cancellation `hQt`
  --   (which absorbs the residualRep/X₃ seam internally).  No `rw` follows, so the resulting
  --   `kUNTT ≫ subtype` seam is never re-entered by a motive.
  rw [hKB, ← Category.assoc (unSnakeQ A'' V), hQt]
  -- Goal: `(isoKer.hom ≫ ofHom kUNTT) ≫ ofHom subtype = kernel.ι (normVertUN.τ₃) ≫ f₁.τ₃`.
  -- Both send the honest source element `z` to its coinvariants class `⟦z⟧`.  Our three
  -- constructions are opened through their API lemmas (`unMixedSnakeHomU_f₁`,
  -- `unMixedCoinvProj_τ₃`, `kerUnLayerNormToTate_apply_coe`, `unSnakeSourceIsoKer_hom_apply_coe`);
  -- the closing `rfl` is the Mathlib-level residualRep/X₃ (`Rep.subrepresentation`) and
  -- `normVertUN.τ₃ ≡ ofHom unLayerNorm` (`ShortComplex.map`) presentation seam only.
  apply ModuleCat.hom_ext
  ext z
  rw [unMixedSnakeHomU_f₁, unMixedCoinvProj_τ₃]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, Submodule.subtype_apply]
  refine (kerUnLayerNormToTate_apply_coe A'' V _).trans ?_
  rw [Rep.coinvariantsMk_app_hom, unSnakeSourceIsoKer_hom_apply_coe]
  rfl

omit [TotallyDisconnectedSpace G] in
-- `respectTransparency false`: the cokernel-comparison / `PreservesCokernel` presentation
-- seam (`normVertUN.τ₁ ≡ ofHom unResidualNorm`, `unSnakeTarget ≡ cokernel …`); as the
-- `N`-side model `unMixedSnakeCokerLeg`, not covered by the transport API.  What must unfold
-- is Mathlib's only (`ShortComplex.π₁`: `π₁.obj X ≡ X.X₁`, `π₁.map f ≡ f.τ₁`; and the `τ₁`
-- projection of `normVertUN`'s `ShortComplex.homMk`): the proof elaborates with every plain
-- `CFT` definition of its constant closure `attribute [local irreducible]`.  Without the
-- marker, `← Category.assoc` in `hcomp` (through the body of `unMixedSnakeTargetComparison`)
-- finds no occurrence (port-debt-classformations-tatelesboundaryzerosnakemixedcore-1).
set_option backward.isDefEq.respectTransparency false in
/-- **Target-frame reconciliation** (`-4-1-4-2`).  The `U`-side cokernel conjugation
`unSnakeL₃X₁Iso.inv ≫ (unMixedSnakeHomU …).f₃.τ₁ ≫ unMixedSnakeTargetComparison` is the
identity on the honest terminal target `unSnakeTarget A' A A'' i j hij hexact hmono V`.
Since the bottom leg `f₂ = 𝟙` of the `U ⟶ M` snake morphism is the identity on the
shared full-`G` invariants row, the induced `cokernel.map` `f₃ᵁ.τ₁` composed with the
target comparison `unMixedSnakeTargetComparison` back through the `U`-frame cokernel
presentation `unSnakeL₃X₁Iso` collapses to the identity on the shared honest cokernel
`unSnakeTarget = cokernel (unResidualNorm …)`.  This is the `U`-side analogue of the
already-proven `N`-side cokernel-leg coherence `unMixedSnakeCokerLeg`. -/
-- blueprint.tex cf:tate-les-lc(i) (target-frame reconciliation, U cokernel leg = id)
-- Proof length (~40 lines after sharing `hRHS` with the epi argument, which had re-proved it;
-- PORT_STANDARD rule 6). Necessary: the epi to cancel is `normSnakeInputUN.v₂₃.τ₁`, epi by its
-- `PreservesCokernel.π_iso_hom` factorisation, then both sides go through the `f₂ = 𝟙` leg.
-- General lemma: `hRHS` is `cokernelπ_τ₁_comp_unSnakeL₃X₁Iso_hom`, which lives downstream (in
-- `TateProfiniteZeroSnakeTargetProjection`), so it stays inline here. Not circular.
theorem unMixedSnakeTgtReconcile (hV : UNNormImageSurjAt A A'' j V) :
    (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono V hV).inv
        ≫ (unMixedSnakeHomU A' A A'' i j hij hexact hmono V hV).f₃.τ₁
        ≫ unMixedSnakeTargetComparison A' A A'' i j hij hexact hmono V hV
      = 𝟙 (unSnakeTarget A' A A'' i j hij hexact hmono V) := by
  -- Reduce to `f₃ᵁ.τ₁ ≫ tgtComp = unSnakeL₃X₁Iso.hom` (maps `normSnakeInputUN.L₃.X₁ ⟶ target`).
  rw [Iso.inv_comp_eq, Category.comp_id]
  -- RHS: `v₂₃.τ₁ ≫ unSnakeL₃X₁Iso.hom = cokernel.π unResidualNorm` (`PreservesCokernel.π_iso_hom`).
  have hRHS : (normSnakeInputUN A' A A'' i j hij hexact hmono V hV).v₂₃.τ₁
        ≫ (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono V hV).hom
      = cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono V)) := by
    rw [unSnakeL₃X₁Iso]
    exact PreservesCokernel.π_iso_hom ShortComplex.π₁
      (normVertUN A' A A'' i j hij hexact hmono V)
  -- `normSnakeInputUN.v₂₃.τ₁` is epi: `hRHS` factors it as `cokernel.π ≫ iso.inv`.
  have : Epi ((normSnakeInputUN A' A A'' i j hij hexact hmono V hV).v₂₃.τ₁) := by
    have hfac : (normSnakeInputUN A' A A'' i j hij hexact hmono V hV).v₂₃.τ₁
        = cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono V))
          ≫ (unSnakeL₃X₁Iso A' A A'' i j hij hexact hmono V hV).inv := by
      rw [← hRHS, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hfac]; infer_instance
  rw [← cancel_epi ((normSnakeInputUN A' A A'' i j hij hexact hmono V hV).v₂₃.τ₁)]
  -- LHS: push `v₂₃.τ₁` through the snake `Hom` square `comm₂₃` (`f₂ = 𝟙`), then the target
  -- comparison's cokernel characterisation `M.v₂₃.τ₁ ≫ tgtComp = cokernel.π unResidualNorm`.
  have hcomp : (unMixedSnakeInput A' A A'' i j hij hexact hmono V hV).v₂₃.τ₁
        ≫ unMixedSnakeTargetComparison A' A A'' i j hij hexact hmono V hV
      = cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono V)) := by
    have key : (unMixedSnakeInput A' A A'' i j hij hexact hmono V hV).v₂₃.τ₁
          ≫ (PreservesCokernel.iso ShortComplex.π₁
              (unMixedVert A' A A'' i j hij hexact hmono V)).hom
        = cokernel.π ((unMixedVert A' A A'' i j hij hexact hmono V).τ₁) :=
      PreservesCokernel.π_iso_hom ShortComplex.π₁ (unMixedVert A' A A'' i j hij hexact hmono V)
    rw [unMixedSnakeTargetComparison, ← Category.assoc, key, cokernel.π_desc]
  have hLHS : (normSnakeInputUN A' A A'' i j hij hexact hmono V hV).v₂₃.τ₁
        ≫ ((unMixedSnakeHomU A' A A'' i j hij hexact hmono V hV).f₃.τ₁
            ≫ unMixedSnakeTargetComparison A' A A'' i j hij hexact hmono V hV)
      = cokernel.π (ModuleCat.ofHom (unResidualNorm A' A A'' i j hij hexact hmono V)) := by
    rw [← Category.assoc, ← ShortComplex.comp_τ₁,
      ← (unMixedSnakeHomU A' A A'' i j hij hexact hmono V hV).comm₂₃,
      ShortComplex.comp_τ₁, Category.assoc]
    rw [unMixedSnakeHomU_f₂, ShortComplex.id_τ₁, Category.id_comp]
    exact hcomp
  rw [hLHS, hRHS]

/-! ## The standalone `-4-1` core lemma -/

omit [TotallyDisconnectedSpace G] in
/-- **The standalone snake-vs-snake δ core** (the `-4-1` core, `cf:tate-les-lc`(i)).
The genuine factored terminal connecting map `δ̄_U = unSnakeδFactored_U` equals the
concrete composite of the deg-`(-1)` kernel-of-norm source bracket
`kernelBridgeNegOne`, the honest norm-SES connecting map
`normSESδ (unSurjColumn_shortExact …)`, and the concrete `cokernel.map incl` target
bracket `unSnakeTargetPres`.  Assembled by chaining the two `naturality_δ` identities
`unMixedSnakeδ_transportU` (`U ⟶ M`) and `unMixedSnakeδ_conjugated` (`N ⟶ M`) through
the mixed input `M`, after reconciling the two conjugation frames on `M.δ` via
`unMixedSnakeSrcReconcile` (source) and `unMixedSnakeTgtReconcile` (target), and
cancelling the source quotient epi `q_U = unSnakeQ` (`unSnakeδFactored_q_comp`).

Exported for the parent bridge `unSnakeδFactored_zero_bridge_eq_tateδ` (`-4`) and the
sibling coefficient reconciliation `-4-2`. -/
-- blueprint.tex cf:tate-les-lc(i) (snake-vs-snake δ core)
theorem unSnakeδFactored_U_eq_normSESδ (hV : UNNormImageSurjAt A A'' j V) :
    unSnakeδFactored_U A' A A'' i j hij hexact hmono V hV
      = (kernelBridgeNegOne (unSurjColumn A A'' j V).X₃).hom
          ≫ normSESδ (unSurjColumn_shortExact A A'' j V hV)
          ≫ unSnakeTargetPres A' A A'' i j hij hexact hmono V hV := by
  -- Cancel the source quotient epi `q_U = unSnakeQ`, using `unSnakeQ ≫ δ̄_U = unSnakeδ_U`.
  rw [← cancel_epi (unSnakeQ A'' V), unSnakeδFactored_q_comp]
  -- Replace `normSESδ ≫ unSnakeTargetPres` by the conjugated `N ⟶ M` frame (child -4-1-3).
  rw [← unMixedSnakeδ_conjugated A' A A'' i j hij hexact hmono V hV]
  -- The RHS is now fully right-associated; reconcile the source frame (removing the
  -- `unSnakeQ ≫ kernelBridgeNegOne` presentation seam), apply the `U ⟶ M` transport
  -- (child -4-1-2), reconcile the target frame; each rewrite is one machine-checked step.
  rw [reassoc_of% unMixedSnakeSrcReconcile A' A A'' i j hij hexact hmono V hV,
    ← reassoc_of% unMixedSnakeδ_transportU A' A A'' i j hij hexact hmono V hV,
    unMixedSnakeTgtReconcile A' A A'' i j hij hexact hmono V hV,
    Category.comp_id]

end ClassFieldTheory
