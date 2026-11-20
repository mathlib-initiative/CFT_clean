/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.ResidualNormImageHomologyCompact


/-!
# Residual König compact-fibre lift over a class

This module discharges the residual analogue of `exists_limit_lift_over_class`
(`GeneralDegreeHomologyDescent.lean`): the **residual fibre-limit lift over the
class `x`** (`\label{cf:flexibility}`, König compact-fibre step, `i ≤ -2`;
`\label{cf:universal-norms-lc}`).

The proof mirrors `exists_limit_lift_over_class`, built on the residual
norm-image sub-carrier topology infrastructure of
`ResidualNormImageHomologyCompact.lean`
(`residualNormImageHomologyCarrierTopology` and its
compact/Hausdorff/continuity lemmas) together with the residual base carrier
`residualHomologyCarrierTopology` (`ResidualHomologyCompact.lean`) and the
cofiltered diagram `residualNormImageHomologyDiagram`
(`FlexibilityResidualNormImageFibreSystem.lean`).

## Home of this declaration

The statement was originally scaffolded (as a `sorry`) in
`FlexibilityResidualNormImageFibreSystem.lean`.  It cannot be proved there: the
residual sub-carrier topology it consumes lives in
`ResidualNormImageHomologyCompact.lean`, which *imports* the fibre-system module
(it needs `residualNormImageRep`/`residualNormImageSubtype`/
`residualNormImageTowerIncl`).  Discharging the proof therefore requires a module
downstream of `ResidualNormImageHomologyCompact.lean`; that is this file.

## Hypotheses

The residual compact-Hausdorff carrier topology requires the closedness premise
`hcl : ∀ W, IsClosed (A(W))` of the flexible family — the same premise threaded
through every residual-compact lemma in this development
(`residualNormImageHomologyCarrierTopology_compactSpace`/`_t2Space`,
`residualHomologyCarrierTopology_t2Space`).  Unlike the coefficient-filtration
side (where closedness is derived from `IsLevelCompact` via
`layerNormImage_isClosed`), the flexible-family submodules `A(W)` carry their
closedness only as this hypothesis, so it is genuine (not a strengthening beyond
the blueprint, whose flexibility setting assumes `A(W)` are closed submodules).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation ContinuousCohomology TateCohomology

namespace ClassFieldTheory

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {A : Rep k G}

omit [TotallyDisconnectedSpace G] in
/-- **Residual fibre-limit lift over the class `x`** (`\label{cf:flexibility}`,
König compact-fibre step, `i ≤ -2`; `\label{cf:universal-norms-lc}`).  Residual
analogue of `exists_limit_lift_over_class`.  Under level-compactness (and the
flexible-family closedness premise `hcl`), a class `x : Hₙ(G⧸U, A(U))` lying, for
every `V ≤ U`, in the range of `Hₙ.map (residualNormImageSubtype F hVU)` lifts to
an element `ℓ` of the categorical limit `lim_V Hₙ(G⧸U, N_{U/V} A(V))` each of whose
legs `π_V ℓ` maps to `x` under `Hₙ.map (residualNormImageSubtype F V.2)`.

The fibre inverse system over the cofiltered `{V ≤ U}` has, over `V`, the
compact-Hausdorff preimage of `{x}` under `Hₙ.map (residualNormImageSubtype F V.2)`
inside the residual norm-image carrier `Hₙ(G⧸U, N_{U/V} A(V))`; nonempty by `hx`,
closed as a preimage of the closed singleton `{x}` in the Hausdorff residual base
carrier, transitions continuous by
`residualNormImageTowerIncl_homology_continuous`.
The general Kőnig lift `exists_limMap_eq_of_compact_fibres` (built on
`nonempty_sections_of_compact_t2_cofiltered_system`), applied to the natural
transformation `V ↦ Hₙ.map (residualNormImageSubtype F V.2)` into the constant
diagram at `Hₙ(G⧸U, A(U))` over its constant point `x`, then yields `ℓ`. -/
-- blueprint.tex cf:flexibility (residual König compact-fibre section over x, i ≤ -2)
-- blueprint.tex cf:universal-norms-lc
-- Long proof (≈50 tactic lines), PORT_STANDARD rule 7.
-- * Is the length necessary? Less than at `port-source` (≈120 lines): the source re-derived the
--   whole Kőnig step inline (fibre functor, its compact/T2/continuity, the section-to-limit
--   repackaging). The port routes it through the general `exists_limMap_eq_of_compact_fibres`
--   (`CompactTateLimitExact.lean`), applied to the natural transformation from the residual
--   diagram to the constant diagram at `Hₙ(G⧸U, A(U))`.
-- * A general lemma to extract, or a construction to fix? What remains is residual-specific:
--   the naturality square of `Hₙ.map incl_V`, the constant limit point over `x`, and the closed
--   fibre in the compact carrier. A "lift over a constant point" corollary of
--   `exists_limMap_eq_of_compact_fibres` would only pay off with a second caller
--   (`exists_limit_lift_over_class` is the obvious one when it is ported).
-- * Suboptimal or circular strategy? No: it is the blueprint's König compact-fibre step.
theorem exists_residual_limit_lift_over_class (F : FlexibleFamily A)
    (hlc : IsLevelCompact A)
    (hcl : ∀ W : OpenNormalSubgroup G,
      @IsClosed _ (hlc.topology W.toOpenSubgroup) (SetLike.coe (F.sub W)))
    (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (x : groupHomology (F.residualRep U) n)
    (hx : ∀ (V : OpenNormalSubgroup G) (hVU : (V : Subgroup G) ≤ (U : Subgroup G)),
        x ∈ LinearMap.range
          ((groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
              (residualNormImageSubtype F hVU) n :
              groupHomology (residualNormImageRep F hVU) n ⟶
              groupHomology (F.residualRep U) n)).hom) :
    ∃ ℓ : (Limits.limit (residualNormImageHomologyDiagram F U n) : ModuleCat.{u} k),
      ∀ V : normImageHomIndex U,
        (groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
            (residualNormImageSubtype F V.property) n).hom
          ((Limits.limit.π (residualNormImageHomologyDiagram F U n) V).hom ℓ) = x := by
  -- The proof is the general Kőnig lift `exists_limMap_eq_of_compact_fibres` applied to the
  -- natural transformation `φ` from the residual diagram to the constant diagram at
  -- `Hₙ(G⧸U, A(U))` whose `V`-component is `Hₙ.map incl_V`, over the constant point `x`.
  let M := groupHomology (F.residualRep U) n
  let Q := (Functor.const (normImageHomIndex U)).obj M
  let φ : residualNormImageHomologyDiagram F U n ⟶ Q :=
    { app := fun V => groupHomology.map (MonoidHom.id (G ⧸ U.toSubgroup))
        (residualNormImageSubtype F V.property) n
      naturality := fun V W f => by
        -- `map towerIncl ≫ map incl_W = map incl_V`.
        have hcompRep :
            residualNormImageTowerIncl F (leOfHom f) W.property ≫ residualNormImageSubtype F
                W.property
              = residualNormImageSubtype F V.property :=
          Rep.hom_ext (by ext z; rfl)
        rw [residualNormImageHomologyDiagram_map, ← groupHomology.map_id_comp, hcompRep]
        exact (Category.comp_id _).symm }
  -- The constant point `x` of the limit of the constant diagram.
  let c : Cone Q := { pt := M, π := 𝟙 _ }
  let x' := limit.lift Q c x
  have hx' : ∀ V, limit.π Q V x' = x := fun V => by
    simp only [x', limit.lift_π_apply]
    rfl
  -- The residual norm-image compact-Hausdorff carrier topologies.
  let top : ∀ V : normImageHomIndex U,
      TopologicalSpace ((residualNormImageHomologyDiagram F U n).obj V) := fun V =>
    residualNormImageHomologyCarrierTopology hlc F V.property n
  -- Each fibre is compact: the preimage of the closed point `{x}` of the Hausdorff residual
  -- base carrier under the continuous inclusion map, inside the compact carrier.
  have hcompact : ∀ V : normImageHomIndex U,
      @IsCompact _ (top V) {y | φ.app V y = limit.π Q V x'} := by
    intro V
    have hsingleton : @IsClosed _ (residualHomologyCarrierTopology hlc F U n) {x} := by
      have : @T2Space _ (residualHomologyCarrierTopology hlc F U n) :=
        residualHomologyCarrierTopology_t2Space hlc F U n hcl
      let : TopologicalSpace M := residualHomologyCarrierTopology hlc F U n
      exact isClosed_singleton
    have : @CompactSpace _ (top V) :=
      residualNormImageHomologyCarrierTopology_compactSpace hlc F V.property n hcl
    have hpre : {y | φ.app V y = limit.π Q V x'} = (φ.app V).hom ⁻¹' {x} :=
      Set.ext fun z => by rw [Set.mem_ofPred_eq, hx']; rfl
    rw [hpre]
    exact (@IsClosed.preimage _ _ (top V) (residualHomologyCarrierTopology hlc F U n) _
      (residualNormImageSubtype_homology_continuous hlc F V.property n) {x} hsingleton).isCompact
  obtain ⟨ℓ, hℓ⟩ := exists_limMap_eq_of_compact_fibres φ top
    (fun V => residualNormImageHomologyCarrierTopology_t2Space hlc F V.property n hcl)
    (fun {V W} f => residualNormImageTowerIncl_homology_continuous hlc F (leOfHom f) W.property n)
    x' hcompact (fun V => by obtain ⟨z, hz⟩ := hx V.val V.property; exact ⟨z, hz.trans (hx'
        V).symm⟩)
  refine ⟨ℓ, fun V => ?_⟩
  have h := congrArg (limit.π Q V) hℓ
  rw [limMap_π_apply, hx'] at h
  exact h

end ClassFieldTheory
