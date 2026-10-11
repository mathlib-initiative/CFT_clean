/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosLayerModelBridge


/-!
# Route-(1) final assembly — stage 2b: the positive connecting factor (the crux)

blueprint.tex `prop:profinite-cup-compat` (v'-β) proof body / `profinite-cup:cts-delta`.

This module carries out the **crux glue** of stage 2
(`dual-5-2-2-4-3-compat-lc-3-3-1-4-2-2`): it identifies the layer-`W` positive
connecting homology class `POS` produced by stage 2a with the layer-`W`
coprojection (`tateProfiniteι`) of the whole-group UD-free discrete positive
connecting class `(tateProfiniteδPosDisc S …).hom ahat`.

The statement is written in the **well-typed direction** flagged in the stage-2b
notes (Finding 1): the sketch `POS = tateProfiniteι (tateProfiniteδPosDisc … ahat)`
is ill-typed because `tateProfiniteι` maps *layer → whole group*.  Concretely, the
layer class `POS` (a `tateCohomology`-model class of the descended cochain) is
transported to the `groupCohomology` model via `tateCohomologyIsoGroupCohomology`
and then coprojected by `tateProfiniteι` to the whole-group `tateProfinite`
object, and *that* equals `(tateProfiniteδPosDisc S …).hom ahat`.

## Proof route (a machine-checked assembly of two citable inputs)

* **Child A** `tateProfiniteδPosDisc_contClass` (`CtsDeltaWholeGroup.lean`): using
  the stage-1 bundle identity `ahat = tateProfiniteContCohomologyIso.inv
  (contClass z'')`, `(tateProfiniteδPosDisc S …).hom ahat` is the whole-group
  continuous class `tateProfiniteContCohomologyIso.inv (contClass x)` of the
  connecting cochain `x`.  Uses only discreteness — **no layer SES for `S`**.
* **Model bridge** `tateProfiniteι_deflLayerClass_descendContCochain`
  (`CompatPosLayerModelBridge.lean`): the layer coprojection of the layer class of
  `descendContCochainMorphism S.X₁ W (m+1).toNat x` equals that same whole-group
  continuous class `tateProfiniteContCohomologyIso.inv (contClass x)`.

Composing the two by transitivity gives the identity.  The only bookkeeping is the
`(m+1)` ↔ `↑((m+1).toNat)` degree spelling, dissolved by reducing `m` to a native
`↑p` (`obtain ⟨p, rfl⟩`), after which `↑p + 1` and `↑((↑p+1).toNat)` are defeq.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep
open TateCohomology ContinuousCohomology groupCohomology

namespace ContinuousCohomology

-- Profinite ambient group (universe 0), matching the B-repr `variable {G : Type}`.
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Stage 2b — positive connecting factor identification (the crux).**
For a short exact sequence `S` of discrete `G`-modules and degree `1 ≤ m`, the
layer-`W` positive connecting homology class `POS`, namely
`deflLayerClass (Rep.quotientToInvariants S.X₁ W) ((m+1).toNat) (descendContCochainMorphism … x)`
of the descended connecting cochain of the stage-1 continuous cochain `x`,
transported to the `groupCohomology` model and coprojected by `tateProfiniteι`,
equals `(tateProfiniteδPosDisc S …).hom ahat`, using the stage-1 bundle identity
`ahat = tateProfiniteContCohomologyIso.inv (contClass z'')`.

Established with **no `U`-invariant short exact sequence for `S`** — only
discreteness (child A) and the reusable contCochain↔completeStandardComplex
class-level model bridge. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
theorem tateProfiniteι_deflLayerClass_eq_tateProfiniteδPosDisc
    (S : ShortComplex (Rep ℤ G)) (hSE : S.ShortExact)
    (hd₁ : ContinuousCohomology.IsDiscrete S.X₁)
    (hd₂ : ContinuousCohomology.IsDiscrete S.X₂)
    (hd₃ : ContinuousCohomology.IsDiscrete S.X₃)
    (m : ℤ) (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    [NeZero (m + 1).toNat] (hpos : ¬ ((m + 1 : ℤ) ≤ 0))
    (W : OpenNormalSubgroup G)
    (z'' : contCochainSubmodule S.X₃ m.toNat)
    (hz'' : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex S.X₃).d m.toNat (m + 1).toNat) z'' = 0)
    (z : contCochainSubmodule S.X₂ m.toNat)
    (hlift : ∀ g, S.g.hom (z.val g) = z''.val g)
    (x : contCochainSubmodule S.X₁ (m + 1).toNat)
    (hconst : ∀ (σ u : Fin (m + 1).toNat → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ)
    (hfix : ∀ (σ : Fin (m + 1).toNat → G) (g : G), g ∈ W → S.X₁.ρ g (x.val σ) = x.val σ)
    (hx : ∀ g, S.f.hom (x.val g) =
      (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val g)
    (hxv : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex S.X₁).d (m + 1).toNat ((m + 1).toNat + 1)) x = 0)
    (hca : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₁ (W : Subgroup G))).d
          ((m + 1).toNat : ℤ) (((m + 1).toNat : ℤ) + 1))
        (descendContCochainMorphism S.X₁ W (m + 1).toNat x hconst hfix) = 0)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (hahat : ahat = (tateProfiniteContCohomologyIso S.X₃ hd₃ m hm).inv.hom
        (contClass S.X₃ m.toNat (m + 1).toNat hmn z'' hz'')) :
    (tateProfiniteι S.X₁ (m + 1) hpos W).hom
        ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₁ (W : Subgroup G))
            (m + 1).toNat).hom.hom
          (deflLayerClass (Rep.quotientToInvariants S.X₁ (W : Subgroup G)) ((m + 1).toNat : ℤ)
            (descendContCochainMorphism S.X₁ W (m + 1).toNat x hconst hfix) hca))
      = (tateProfiniteδPosDisc S hSE hd₁ hd₂ hd₃ m hm).hom ahat := by
  -- Reduce `m` to a native `↑p`, so that `↑p + 1` and `↑((↑p+1).toNat)` are defeq
  -- and the `(m+1)` ↔ `↑((m+1).toNat)` spellings of the two citable inputs agree.
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, m = (p : ℤ) :=
    ⟨m.toNat, (Int.toNat_of_nonneg (le_trans zero_le_one hm)).symm⟩
  -- Child A: `(tateProfiniteδPosDisc S …).hom ahat` is the whole-group continuous
  -- class of `x` (using the stage-1 bundle identity `hahat`).
  rw [hahat, tateProfiniteδPosDisc_contClass S hSE hd₁ hd₂ hd₃ (p : ℤ) hm hmn
    z'' hz'' z hlift x hx hxv]
  -- Model bridge: the layer coprojection of the layer class of the descended
  -- cochain equals that same whole-group continuous class.
  exact tateProfiniteι_deflLayerClass_descendContCochain S.X₁ hd₁ ((p : ℤ) + 1).toNat
    (by omega) W x hconst hfix hxv hca

end ContinuousCohomology
