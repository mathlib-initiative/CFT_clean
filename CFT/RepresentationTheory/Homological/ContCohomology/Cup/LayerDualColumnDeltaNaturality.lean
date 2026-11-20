/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.LayerDualColumn

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.HomLayerFinGenRep

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.UNSurjectivityColumnFiniteLayerBridge


/-!
# The layer-level dual-column `tateδ` naturality crux (`profinite-cup-10-5-3-3-3-1-1`)

The "novel crux" of the cupHat/term1 torsion-side bridge
(`profinite-cup-10-5-3-3-3-1`).  It is a layer-level `TateCohomology.tateδ`
naturality square relating the two dual-column Tate connecting maps that appear on
the two sides of the term1 bridge, **without any freeness hypothesis on the
torsion kernel-end `A'' = SA.X₃`** (freeness enters only on the free legs
`A = SA.X₂` and `A' = SA.X₁`, where the carrier iso `layerHomFixedRepIso` exists).

* LEFT column (`cruxLeft`): the universal-norm layer column of the **dual-over-`C`**
  sequence, `unSurjColumn (dualSC SA C).X₂ (dualSC SA C).X₃ (dualSC SA C).g V`,
  which is `0 → (Hom(A'',C))(V) → UN_V(Hom(A,C)) → UN_V(Hom(A',C)) → 0`; short
  exact by `unSurjColumn_shortExact` from the `\UN`-level surjectivity `hV`.
* RIGHT column (`cruxRight`): block-10-5-2's dual-over-`N_V C` layer column
  `groupCohomology.dualSC SA_V (N_V C)`, short exact by
  `groupCohomology.dualSC_layerUniversalNorms_shortExact` from divisibility of `N_V C`
  (`hdiv`) — **not** from freeness.

The morphism of short complexes `cruxHom : cruxLeft ⟶ cruxRight` has:
* `τ₂ = (layerHomFixedRepIso A C V).inv` and `τ₃ = (layerHomFixedRepIso A' C V).inv`
  — the free-leg carrier bridges (isos, freeness of `A`, `A'`);
* `τ₁` the unique lift of `cruxLeft.f ≫ τ₂` through the mono `cruxRight.f`
  (short-exactness of the right column, `hdiv`), requiring **no** freeness on
  the torsion end.

The load-bearing content is the single **right square**
`cruxRightSquare` (`τ₂ ≫ cruxRight.g = cruxLeft.g ≫ τ₃`), the naturality of
`layerHomFixedRepIso.inv` in the module variable along the `SA`-induced maps; it
is deferred to `profinite-cup-10-5-3-3-3-1-1-1` (a plain `Rep ℤ (G ⧸ V)` morphism
square, strictly smaller than this cohomology-level crux).  Everything else
(`τ₁` lift, left square, and the `tateδ_naturality` glue) is structural and
discharged here.

blueprint.tex prop:profinite-cup-compat-divisible-neg
blueprint.tex cup:delta-both-tate (b)
blueprint.tex cf:tate-les-lc (i)
blueprint.tex rem:profinite-cup-fingen (freeness on `A`, `A'`, never on `A''`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed

open TateCohomology (homRep)
open ContinuousCohomology (fixedRepMap)
open ClassFieldTheory

namespace ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
variable (SA : ShortComplex (Rep ℤ G)) (C : Rep ℤ G) (V : OpenNormalSubgroup G)

/-- The LEFT column of the crux: the universal-norm layer column of the
dual-over-`C` sequence, `0 → (Hom(A'',C))(V) → UN_V(Hom(A,C)) → UN_V(Hom(A',C)) → 0`. -/
@[implicit_reducible]
noncomputable def cruxLeft : ShortComplex (Rep ℤ (G ⧸ V.toSubgroup)) :=
  unSurjColumn (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
    (groupCohomology.dualSC SA C).g V

/-- The RIGHT column of the crux: block-10-5-2's dual-over-`N_V C` layer column
`groupCohomology.dualSC SA_V (N_V C)`, with `SA_V` the fixed-point layer of `SA`. -/
@[implicit_reducible]
noncomputable def cruxRight : ShortComplex (Rep ℤ (G ⧸ V.toSubgroup)) :=
  groupCohomology.dualSC (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V.toSubgroup : Subgroup G)))
    (layerUniversalNormsRep C V)

/-- **Value of `MonoidalClosed.pre f` on an internal-hom carrier** (via `homApply`).
For `f : B ⟶ A` in `Rep ℤ H`, precomposition `(pre f).app X` acts on `g : Hom(A,X)`
by precomposition with `f` on underlying elements: `(pre f g)(b) = g(f b)`.  A local
value-formula copy of `ClassFieldTheory.pre_app_hom_apply`, stated through the pinned
`homApply` carrier coercion so it plugs into `layerHomFwd_apply`/`layerHomApplyMV`.
blueprint.tex cf:universal-norms-lc (precomposition on the internal hom, value level) -/
private theorem pre_app_homApply {H : Type} [Group H] {A B X : Rep ℤ H} (f : B ⟶ A)
    (g : ↑(homRep A X)) (b : ↑B) :
    homApply B X (((MonoidalClosed.pre f).app X).hom g) b = homApply A X g (f.hom b) := by
  have key := MonoidalClosed.id_tensor_pre_app_comp_ev f X
  have h2 := ConcreteCategory.congr_hom key
    (b ⊗ₜ[ℤ] (show ((Rep.ihom A).obj X).V from g))
  simp only [Rep.hom_comp, Rep.hom_whiskerLeft, Rep.hom_whiskerRight] at h2
  exact h2

variable {SA C V}
  (hVfix1 : ∀ (m : ↑SA.X₁) (g : (V.toSubgroup : Subgroup G)), SA.X₁.ρ g m = m)
  (hVfix2 : ∀ (m : ↑SA.X₂) (g : (V.toSubgroup : Subgroup G)), SA.X₂.ρ g m = m)
  [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁]
  [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂]

/-- The `τ₂` leg of the crux morphism: the free-leg carrier bridge on `A = SA.X₂`
(an iso by freeness), inverted so as to go from the universal-norm carrier
`UN_V(Hom(A,C))` to the internal-hom carrier `Hom(A^V, N_V C)`. -/
@[implicit_reducible]
noncomputable def cruxτ₂ :
    (cruxLeft SA C V).X₂ ⟶ (cruxRight SA C V).X₂ :=
  (layerHomFixedRepIso SA.X₂ C V hVfix2).inv

/-- The `τ₃` leg of the crux morphism: the free-leg carrier bridge on `A' = SA.X₁`
(an iso by freeness), inverted. This is the title's `jHom_{X₁}` carrier bridge. -/
@[implicit_reducible]
noncomputable def cruxτ₃ :
    (cruxLeft SA C V).X₃ ⟶ (cruxRight SA C V).X₃ :=
  (layerHomFixedRepIso SA.X₁ C V hVfix1).inv

omit [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁] in
/-- Underlying value of `cruxτ₂`: the preimage hom `layerHomInv` on `A = SA.X₂`
(the unfolding point of `cruxτ₂`). -/
theorem cruxτ₂_hom_apply (Ψ : ↑(cruxLeft SA C V).X₂) :
    (cruxτ₂ hVfix2).hom Ψ = layerHomInv SA.X₂ C V hVfix2 Ψ := rfl

omit [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂] in
/-- Underlying value of `cruxτ₃`: the preimage hom `layerHomInv` on `A' = SA.X₁`
(the unfolding point of `cruxτ₃`). -/
theorem cruxτ₃_hom_apply (Ψ : ↑(cruxLeft SA C V).X₃) :
    (cruxτ₃ hVfix1).hom Ψ = layerHomInv SA.X₁ C V hVfix1 Ψ := rfl

omit hVfix1 hVfix2 [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁] [Module.Finite ℤ SA.X₂]
  [Module.Free ℤ SA.X₂] in
/-- Underlying value of `cruxLeft.g` (the restriction of `pre SA.f` to the universal
norms): the unfolding point of `cruxLeft` used by `cruxRightSquare`. -/
theorem cruxLeft_g_hom_apply_underlying (Ψ : ↑(cruxLeft SA C V).X₂) :
    layerHomInvUnderlying SA.X₁ C V ((cruxLeft SA C V).g.hom Ψ)
      = ((MonoidalClosed.pre SA.f).app C).hom (layerHomInvUnderlying SA.X₂ C V Ψ) := rfl

-- Length (~58 lines): necessary as a value chase, not as written mathematics.  The
-- argument is two value computations (`hL`, `hR`) meeting at
-- `homApply (Ψ.1.1) (SA.f x)`; most lines restate the long `SA.map (quotientToInvariantsFunctor)`
-- spelling so `pre_app_homApply` rewrites at the `layerHomApplyMV` carrier.  General lemmas
-- extracted: the unfolding points `cruxτ₂_hom_apply`, `cruxτ₃_hom_apply` and
-- `cruxLeft_g_hom_apply_underlying` (they replaced three default-transparency `change`/`show`
-- steps through `layerHomLinearEquiv` and `unNormImageRepHom`).  No construction is wrong and
-- the strategy is direct (pointwise ext, no circularity).
/-- **The load-bearing right square** (`profinite-cup-10-5-3-3-3-1-1-1`): naturality
of the inverted carrier bridge `layerHomFixedRepIso.inv` in the module variable
along the `SA`-induced dual-column maps. This is a plain `Rep ℤ (G ⧸ V)` morphism
identity provable from `layerHomFixedRepIso_compat_apply` + the value formulas of
`unNormImageMap` / `layerHomFwd`; it requires **no** freeness on the torsion end
`A'' = SA.X₃`.
blueprint.tex rem:profinite-cup-fingen (naturality of the carrier bridge in `M`) -/
theorem cruxRightSquare :
    cruxτ₂ hVfix2 ≫ (cruxRight SA C V).g
      = (cruxLeft SA C V).g ≫ cruxτ₃ hVfix1 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply LinearMap.ext
  intro Ψ
  -- Break the two composites into `g.hom (f.hom Ψ)` form.
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  -- Both sides live in `Hom(SA.X₁^V, N_V C)`; compare values at each `x : SA.X₁^V`.
  refine DFunLike.ext
    (F := homLM (Rep.quotientToInvariants SA.X₁ V.toSubgroup) (layerUniversalNormsRep C V)) _ _
    (fun x => ?_)
  apply Subtype.ext
  apply Subtype.ext
  -- LHS underlying value: `cruxRight.g` (a `pre SA_V.f`) applied to `iso₂.inv Ψ`.
  have hL :
      ((layerHomApplyMV SA.X₁ C V
          ((cruxRight SA C V).g.hom ((cruxτ₂ hVfix2).hom Ψ)) x).val.val : ↑C)
        = homApply SA.X₂ C (layerHomInvUnderlying SA.X₂ C V Ψ) (SA.f.hom (x : ↑SA.X₁)) := by
    rw [cruxτ₂_hom_apply]
    change ((layerHomApplyMV SA.X₁ C V
        (((MonoidalClosed.pre (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
          (V.toSubgroup : Subgroup G))).f).app (layerUniversalNormsRep C V)).hom
            (layerHomInv SA.X₂ C V hVfix2 Ψ)) x).val.val : ↑C) = _
    -- Move `pre SA_V.f` through the value pairing (`b ↦ SA_V.f b`).
    rw [show layerHomApplyMV SA.X₁ C V
          (((MonoidalClosed.pre (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
            (V.toSubgroup : Subgroup G))).f).app (layerUniversalNormsRep C V)).hom
              (layerHomInv SA.X₂ C V hVfix2 Ψ)) x
        = layerHomApplyMV SA.X₂ C V (layerHomInv SA.X₂ C V hVfix2 Ψ)
            ((SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
              (V.toSubgroup : Subgroup G))).f.hom x)
        from pre_app_homApply (X := layerUniversalNormsRep C V)
          (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ) (V.toSubgroup : Subgroup G))).f
          (layerHomInv SA.X₂ C V hVfix2 Ψ) x]
    rw [layerHomInv_apply_coe SA.X₂ C V hVfix2 Ψ
      ((SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
        (V.toSubgroup : Subgroup G))).f.hom x)]
    -- The remaining argument identity `↑(SA_V.f x) = SA.f ↑x` is `fixedRepMap_val`.
    exact congrArg (homApply SA.X₂ C (layerHomInvUnderlying SA.X₂ C V Ψ))
      (fixedRepMap_val SA.X₁ SA.X₂ SA.f V x)
  -- RHS underlying value: `iso₁.inv` applied to `cruxLeft.g` (a `pre SA.f`) of `Ψ`.
  have hR :
      ((layerHomApplyMV SA.X₁ C V
          ((cruxτ₃ hVfix1).hom ((cruxLeft SA C V).g.hom Ψ)) x).val.val : ↑C)
        = homApply SA.X₂ C (layerHomInvUnderlying SA.X₂ C V Ψ) (SA.f.hom (x : ↑SA.X₁)) := by
    rw [cruxτ₃_hom_apply, layerHomInv_apply_coe SA.X₁ C V hVfix1 ((cruxLeft SA C V).g.hom Ψ) x]
    -- `layerHomInvUnderlying _ ((cruxLeft.g) Ψ) = ((pre SA.f).app C).hom Ψ.1.1`.
    rw [cruxLeft_g_hom_apply_underlying,
      pre_app_homApply SA.f (layerHomInvUnderlying SA.X₂ C V Ψ) (x : ↑SA.X₁)]
  -- Bridge the goal's raw internal-hom coercion `⇑Φ x` to `layerHomApplyMV Φ x`
  -- (definitional; the annotation pins the shared `homLM` carrier).
  change ((layerHomApplyMV SA.X₁ C V
        ((cruxRight SA C V).g.hom ((cruxτ₂ hVfix2).hom Ψ)) x).val.val : ↑C)
      = ((layerHomApplyMV SA.X₁ C V
        ((cruxτ₃ hVfix1).hom ((cruxLeft SA C V).g.hom Ψ)) x).val.val : ↑C)
  rw [hL, hR]

omit [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁] [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂] in
/-- Short-exactness of the LEFT column, from the `\UN`-level surjectivity `hV`
(`cf:tate-les-lc` (i)). -/
theorem cruxLeft_shortExact (hV : UNNormImageSurjAt (groupCohomology.dualSC SA C).X₂
      (groupCohomology.dualSC SA C).X₃ (groupCohomology.dualSC SA C).g V) :
      (cruxLeft SA C V).ShortExact :=
  unSurjColumn_shortExact (groupCohomology.dualSC SA C).X₂ (groupCohomology.dualSC SA C).X₃
    (groupCohomology.dualSC SA C).g V hV

omit [Module.Finite ℤ SA.X₁] [Module.Free ℤ SA.X₁] [Module.Finite ℤ SA.X₂] [Module.Free ℤ SA.X₂] in
/-- Short-exactness of the RIGHT column, from divisibility of `N_V C` (`hdiv`),
**not** from freeness (`prop:profinite-cup-compat-divisible-neg`). -/
theorem cruxRight_shortExact
    (hSA_V : (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V.toSubgroup : Subgroup G))).ShortExact)
    (hdiv : LayerUniversalNormsDivisible C) : (cruxRight SA C V).ShortExact :=
  groupCohomology.dualSC_layerUniversalNorms_shortExact V hSA_V C hdiv

/-- **The crux morphism of short complexes** `cruxLeft ⟶ cruxRight`.  Its free
legs `τ₂`, `τ₃` are the inverted carrier bridges; its torsion leg `τ₁` is the
unique lift of `cruxLeft.f ≫ τ₂` through the mono `cruxRight.f` (short-exactness
of the right column), requiring no freeness on `A'' = SA.X₃`. -/
@[implicit_reducible]
noncomputable def cruxHom
    (hSA_V : (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V.toSubgroup : Subgroup G))).ShortExact)
    (hdiv : LayerUniversalNormsDivisible C) :
    cruxLeft SA C V ⟶ cruxRight SA C V :=
  letI hX2 := cruxRight_shortExact hSA_V hdiv
  haveI : Mono (cruxRight SA C V).f := hX2.mono_f
  { τ₁ := hX2.exact.lift ((cruxLeft SA C V).f ≫ cruxτ₂ hVfix2) (by
        rw [Category.assoc, cruxRightSquare hVfix1 hVfix2, ← Category.assoc,
          (cruxLeft SA C V).zero, zero_comp])
    τ₂ := cruxτ₂ hVfix2
    τ₃ := cruxτ₃ hVfix1
    comm₁₂ := hX2.exact.lift_f _ _
    comm₂₃ := cruxRightSquare hVfix1 hVfix2 }

/-- **The layer-level dual-column `tateδ` naturality crux**
(`profinite-cup-10-5-3-3-3-1-1`).  The Tate connecting map of the universal-norm
layer column of the dual-over-`C` sequence, post-composed with the free-leg
carrier bridge `τ₁`, equals the free-leg carrier bridge `τ₃` (= `jHom_{X₁}`)
followed by block-10-5-2's Tate connecting map of the dual-over-`N_V C` layer
column.  A direct application of `TateCohomology.tateδ_naturality` to `cruxHom`;
no freeness on the torsion end `A'' = SA.X₃`. -/
-- blueprint.tex prop:profinite-cup-compat-divisible-neg
-- blueprint.tex cup:delta-both-tate (b)
-- blueprint.tex cf:tate-les-lc (i)
theorem crux_tateδ_naturality
    (hV : UNNormImageSurjAt (groupCohomology.dualSC SA C).X₂
      (groupCohomology.dualSC SA C).X₃ (groupCohomology.dualSC SA C).g V)
    (hSA_V : (SA.map (Rep.quotientToInvariantsFunctor (k := ℤ)
      (V.toSubgroup : Subgroup G))).ShortExact)
    (hdiv : LayerUniversalNormsDivisible C) (p : ℤ) :
    TateCohomology.δ (cruxLeft_shortExact hV) p
        ≫ (tateCohomologyFunctor (p + 1)).map
            (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₁
      = (tateCohomologyFunctor p).map (cruxHom hVfix1 hVfix2 hSA_V hdiv).τ₃
        ≫ TateCohomology.δ (cruxRight_shortExact hSA_V hdiv) p :=
  TateCohomology.δ_naturality (cruxLeft_shortExact hV) (cruxRight_shortExact hSA_V hdiv)
    (cruxHom hVfix1 hVfix2 hSA_V hdiv) p

end ContinuousCohomology
