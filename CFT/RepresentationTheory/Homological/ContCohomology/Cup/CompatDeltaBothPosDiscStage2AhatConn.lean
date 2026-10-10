/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatDeltaBothPosDiscStage2bFactor


/-!
# Route-(1) final assembly — stage 2d-ii: the deflated positive restriction factor

blueprint.tex `prop:profinite-cup-compat` (v'-β) proof body / `profinite-cup:cts-delta`.

This module supplies the **missing `S.X₃`/`a''` analogue** of the stage-2b positive
connecting-factor identification (task `dual-5-2-2-4-3-compat-lc-3-3-1-4-2-4-2`).
The stage-2a two-term class identity carries the deflated positive factor as

    AHAT_W = deflLayerClass (Rep.quotientToInvariants S.X₃ W) m a'' haa

(the `S.X₃` factor, degree `m`, cochain `a''`).  Stage 2d must identify this factor
as the **layer-`W` restriction of `ahat`** — its `tateProfiniteι` coprojection equals
`ahat` — but no delivered dependency proves it: stage 2b covers only the
`S.X₁`/`a_conn` factor, and stage 2c covers only the negative factors.

## Proof route (a machine-checked assembly of the delivered inputs)

* Rewrite the stage-1 relations `hga : a_lift ≫ g^W = a''` and
  `hLid : a_lift = eqToHom (…) ≫ descendContCochainMorphism S.X₂ W m.toNat z`, giving
  `a'' = eqToHom (…) ≫ (descendContCochainMorphism S.X₂ W m.toNat z ≫ g^W)`.
* `descendContCochainMorphism_naturality` (`CompatPosLayerDatumBridge.lean`):
  `descendContCochainMorphism S.X₂ W m.toNat z ≫ fixedRepMap S.g
     = descendContCochainMorphism S.X₃ W m.toNat (contCochainPost S.g m.toNat z)`.
* Reconcile `contCochainPost S.g m.toNat z = z''` as elements of
  `contCochainSubmodule S.X₃ m.toNat` (`Subtype.ext` + `funext`, values equal by
  `hlift`), so `a'' = eqToHom (…) ≫ descendContCochainMorphism S.X₃ W m.toNat z''`.
* Apply the S.X₃ model bridge
  `tateProfiniteι_deflLayerClass_descendContCochain`
  (`CompatPosLayerModelBridge.lean`, at `A := S.X₃`, `x := z''`), giving the
  whole-group continuous class `tateProfiniteContCohomologyIso.inv (contClass z'')`,
  which is `ahat` by the stage-1 bundle identity `hahat`.

Reducing `m` to a native `↑p` (`obtain ⟨p, rfl⟩`) collapses the degree bookkeeping:
`↑p` and `↑((↑p).toNat)` are definitionally equal, so all degree-`eqToHom`s are the
identity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep
open TateCohomology ContinuousCohomology groupCohomology

namespace ContinuousCohomology

-- Profinite ambient group (universe 0), matching the B-repr `variable {G : Type}`.
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Stage 2d-ii — deflated positive restriction factor identification.**
For a short exact sequence `S` of discrete `G`-modules and degree `1 ≤ m`, the
layer-`W` deflated positive class
`AHAT_W = deflLayerClass (Rep.quotientToInvariants S.X₃ W) m a'' haa`
(the `S.X₃` factor, degree `m`, cochain `a''`), transported to the
`groupCohomology` model and coprojected by `tateProfiniteι`, equals `ahat`, using
the stage-1 relations `hga`, `hLid`, `hlift` and the bundle identity `hahat`.

Established with **no `U`-invariant short exact sequence for `S`** — only
discreteness (via the reusable model bridge) and the stage-1 descent relations. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
theorem tateProfiniteι_deflLayerClass_a''_eq_ahat
    (S : ShortComplex (Rep ℤ G)) (_hSE : S.ShortExact)
    (_hd₁ : ContinuousCohomology.IsDiscrete S.X₁)
    (_hd₂ : ContinuousCohomology.IsDiscrete S.X₂)
    (hd₃ : ContinuousCohomology.IsDiscrete S.X₃)
    (m : ℤ) (hm : 1 ≤ m) (hmn : m.toNat + 1 = (m + 1).toNat)
    [NeZero m.toNat] (hpos : ¬ ((m : ℤ) ≤ 0))
    (W : OpenNormalSubgroup G)
    (z'' : contCochainSubmodule S.X₃ m.toNat)
    (hz'' : (forget₂ (ModuleCat ℤ) AddCommGrpCat).map
        ((contCochainComplex S.X₃).d m.toNat (m + 1).toNat) z'' = 0)
    (z : contCochainSubmodule S.X₂ m.toNat)
    (hcz : (∀ (σ u : Fin m.toNat → G), (∀ i, u i ∈ W) → z.val (σ * u) = z.val σ) ∧
        ∀ (σ : Fin m.toNat → G) (g : G), g ∈ W → S.X₂.ρ g (z.val σ) = z.val σ)
    (hlift : ∀ g, S.g.hom (z.val g) = z''.val g)
    (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₂ (W : Subgroup G))
    (a'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₃ (W : Subgroup G))
    (hga : a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G) = a'')
    (hLid : a_lift = eqToHom (congrArg (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
          (Int.toNat_of_nonneg (le_trans zero_le_one hm)).symm)
        ≫ descendContCochainMorphism S.X₂ W m.toNat z hcz.1 hcz.2)
    (haa : (forget₂ (ModuleCat ℤ) Ab).map
        ((groupCohomology.homCochainComplex (Rep.quotientToInvariants S.X₃ (W : Subgroup G))).d
            m (m + 1))
        a'' = 0)
    (ahat : (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (tateProfinite S.X₃ m))
    (hahat : ahat = (tateProfiniteContCohomologyIso S.X₃ hd₃ m hm).inv.hom
        (contClass S.X₃ m.toNat (m + 1).toNat hmn z'' hz'')) :
    (tateProfiniteι S.X₃ m hpos W).hom
        ((tateCohomologyIsoGroupCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G))
            m.toNat).hom.hom
          ((eqToHom (congrArg (tateCohomology (Rep.quotientToInvariants S.X₃ (W : Subgroup G)))
              (Int.toNat_of_nonneg (le_trans zero_le_one hm)).symm)).hom
            (deflLayerClass (Rep.quotientToInvariants S.X₃ (W : Subgroup G)) m a'' haa)))
      = ahat := by
  -- Length (≈ 45 lines): necessary — the two continuity witnesses of the postcomposed cochain
  -- and the two substitutions (`z''`, `a''`) are what the model bridge
  -- `tateProfiniteι_deflLayerClass_descendContCochain` consumes; each is a 3–6 line step. No
  -- general lemma to extract (the witnesses are `contCochainPost`-specific one-liners), no
  -- construction at fault, not circular: only the stage-1 relations and the bridge are used.
  -- Reduce `m` to a native `↑p`, dissolving the `m` ↔ `↑m.toNat` degree spellings.
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, m = (p : ℤ) :=
    ⟨m.toNat, (Int.toNat_of_nonneg (le_trans zero_le_one hm)).symm⟩
  -- Continuity witnesses for the postcomposed cochain `contCochainPost S.g (↑p).toNat z`,
  -- inherited from `z` (coset-constant + `W`-fixed) via `S.g`-equivariance.
  have hconst' : ∀ (σ u : Fin ((p : ℤ)).toNat → G), (∀ i, u i ∈ W) →
      (contCochainPost S.g ((p : ℤ)).toNat z).val (σ * u)
        = (contCochainPost S.g ((p : ℤ)).toNat z).val σ := by
    intro σ u hu
    rw [contCochainPost_val, Function.comp_apply, Function.comp_apply, hcz.1 σ u hu]
  have hfix' : ∀ (σ : Fin ((p : ℤ)).toNat → G) (g : G), g ∈ W →
      S.X₃.ρ g ((contCochainPost S.g ((p : ℤ)).toNat z).val σ)
        = (contCochainPost S.g ((p : ℤ)).toNat z).val σ := by
    intro σ g hg
    rw [contCochainPost_val, Function.comp_apply, ← Rep.hom_comm_apply S.g g (z.val σ),
      hcz.2 σ g hg]
  -- Reconciliation: the postcomposed cochain is `z''` (values equal by `hlift`).
  have heqz : contCochainPost S.g ((p : ℤ)).toNat z = z'' := by
    apply Subtype.ext
    funext σ
    rw [contCochainPost_val, Function.comp_apply]
    exact hlift σ
  -- Eliminate `z''` in favour of `contCochainPost S.g (↑p).toNat z`.
  subst heqz
  -- Morphism identity for `a''`: keep the (definitionally identity) degree-`eqToHom`
  -- carried by `hLid`, and rewrite the descend leg via naturality (`congr 1`
  -- isolates the descend composition, sidestepping the domain coercion).
  have heqa : a'' = eqToHom (congrArg (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
        (Int.toNat_of_nonneg (le_trans zero_le_one hm)).symm)
      ≫ descendContCochainMorphism S.X₃ W ((p : ℤ)).toNat
          (contCochainPost S.g ((p : ℤ)).toNat z) hconst' hfix' := by
    rw [← hga, hLid, Category.assoc]
    congr 1
    exact descendContCochainMorphism_naturality S.X₂ S.X₃ S.g W ((p : ℤ)).toNat z
      hcz.1 hcz.2 hconst' hfix'
  -- Eliminate `a''` in favour of the (eqToHom-cast) descended cochain.
  subst heqa
  -- The S.X₃ model bridge at `x := contCochainPost S.g (↑p).toNat z`.
  have hbridge := tateProfiniteι_deflLayerClass_descendContCochain S.X₃ hd₃ ((p : ℤ)).toNat
    hpos W (contCochainPost S.g ((p : ℤ)).toNat z) hconst' hfix'
    (by rw [hmn]; exact hz'') haa
  rw [hahat]
  -- The degree-`eqToHom` on the class and `↑p ↔ ↑(↑p).toNat` are all definitional.
  exact hbridge

end ContinuousCohomology
