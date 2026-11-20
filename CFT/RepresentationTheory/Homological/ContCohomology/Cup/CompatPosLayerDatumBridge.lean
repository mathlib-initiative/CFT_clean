/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatCommonLayer

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.CompatPosDiscBothHeart

public import CFT.RepresentationTheory.Homological.TateCohomology.Shapiro


/-!
# Datum-model bridge: continuous-cochain positive datum → complete-standard morphisms
(task `dual-5-2-2-4-3-compat-lc-3-3-1-4-1-1`)

Route-(1) final assembly of blueprint `prop:profinite-cup-compat` (v'-β),
continuous-cochain route (`profinite-cup:cts-delta`).

`exists_Brepr_commonLayer` (`CompatCommonLayer.lean`) hands the positive factor
in **continuous-cochain** form at a single open normal layer `W`:
* `z : contCochainSubmodule S.X₂ m.toNat` with `hlift : ∀ g, S.g.hom (z.val g) = z''.val g`,
* `x : contCochainSubmodule S.X₁ (m+1).toNat` with
  `hx : ∀ g, S.f.hom (x.val g) = (∂z).val g`,
* and, for `z`, `∂z`, `x`, the `W`-continuity witnesses (`W`-coset-constant in
  the argument AND `W`-fixed in the value).

But `deflLayer_chainLeibniz_both` (`CompatPosDiscBothHeart.lean`) requires the
positive datum as **complete-standard-resolution morphisms over the finite
quotient** `H = G ⧸ W`:
* `a_lift : (completeStandardComplex ℤ H).X m ⟶ Rep.quotientToInvariants S.X₂ W`,
* `a_conn : (completeStandardComplex ℤ H).X (m+1) ⟶ Rep.quotientToInvariants S.X₁ W`,
* `a''    : (completeStandardComplex ℤ H).X m ⟶ Rep.quotientToInvariants S.X₃ W`,
* `hga : a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g W = a''`,
* `hfa : a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f W
          = (completeStandardComplex ℤ H).d (m+1) m ≫ a_lift`.

`exists_posLayerDatum_bridge` below bridges the two forms.  The statement is
pinned here; the construction (descent of the `W`-continuous cochains along
`(Fin n → G) ↠ (Fin n → G ⧸ W)` into the `W`-invariants `Rep.quotientToInvariants`, packaged as
`standardComplex` morphisms via `Rep.freeLiftLEquiv`, and the two connecting
squares) is discharged by the follow-up children of this task.

Faithful to blueprint `prop:profinite-cup-compat` (v'-β) / `profinite-cup:cts-delta`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Rep
open TateCohomology groupCohomology ContinuousCohomology

namespace ContinuousCohomology

-- Profinite ambient group (universe 0, matching the B-repr `variable {G : Type}`
-- GOTCHA).  The finite-group instances on `H = G ⧸ W` come from
-- `W : OpenNormalSubgroup G` over compact totally-disconnected `G`.
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ## Descent API (`dual-5-2-2-4-3-compat-lc-3-3-1-4-1-1-1`)

The reusable descent primitive consumed by the assembly (`…-4-1-1-2`): a
`W`-continuous cochain of `A : Rep ℤ G` at native degree `n`, whose
`W`-coset-constancy (`hconst`) makes it factor through `(Fin n → G) ↠
(Fin n → G ⧸ W)` and whose `W`-value-fixedness (`hfix`) lands its values in the
`W`-invariants `Rep.quotientToInvariants A W = A^W`, descends to a
`standardComplex` morphism over `H = G ⧸ W`. -/

section Descent


/-- The **descended value function** of a `W`-value-fixed cochain: on a coset
tuple `c` it takes the coordinatewise `Quotient.out` lift and evaluates `h`; the
result lies in the `W`-invariants `Rep.quotientToInvariants A W = A^W` by `hfix`.
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta -/
noncomputable def descendContCochainValueFn (A : Rep ℤ G) (W : OpenNormalSubgroup G) (n : ℕ)
    (h : contCochainSubmodule A n)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (h.val σ) = h.val σ) :
    (Fin n → G ⧸ (W : Subgroup G)) → Rep.quotientToInvariants A (W : Subgroup G) :=
  fun c => ⟨h.val (fun i => Quotient.out (c i)),
    fun g => hfix (fun i => Quotient.out (c i)) (g : G) g.property⟩

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Values of `descendContCochainValueFn`: the cochain evaluated at the coordinatewise
`Quotient.out` lift (the API consumers rewrite with instead of unfolding the definition,
PORT_STANDARD rule 3). -/
theorem descendContCochainValueFn_val (A : Rep ℤ G) (W : OpenNormalSubgroup G) (n : ℕ)
    (h : contCochainSubmodule A n)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (h.val σ) = h.val σ)
    (c : Fin n → G ⧸ (W : Subgroup G)) :
    (descendContCochainValueFn A W n h hfix c).val = h.val (fun i => Quotient.out (c i)) :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Value-function characterization**: on the image of a genuine tuple `σ` the
descended value function returns `h.val σ`.  This is the well-definedness
statement — the `Quotient.out` lift may differ from `σ`, but coset-constancy
`hconst` forces the same value. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
theorem descendContCochainValueFn_mk (A : Rep ℤ G) (W : OpenNormalSubgroup G) (n : ℕ)
    (h : contCochainSubmodule A n)
    (hconst : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → h.val (σ * u) = h.val σ)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (h.val σ) = h.val σ)
    (σ : Fin n → G) :
    (descendContCochainValueFn A W n h hfix (fun i => (QuotientGroup.mk (σ i)))).val
      = h.val σ := by
  rw [descendContCochainValueFn_val]
  set w : Fin n → G := fun i => Quotient.out (QuotientGroup.mk (σ i)) with hw
  have hmk : ∀ i, (QuotientGroup.mk (w i) : G ⧸ (W : Subgroup G)) = QuotientGroup.mk (σ i) := by
    intro i; simp [hw]
  set u : Fin n → G := fun i => (w i)⁻¹ * σ i with hu
  have hmem : ∀ i, u i ∈ (W : Subgroup G) := by
    intro i; exact (QuotientGroup.eq).1 (hmk i)
  have hwu : w * u = σ := by
    funext i; simp only [Pi.mul_apply, hu, mul_inv_cancel_left]
  have hc := hconst w u hmem
  rw [hwu] at hc
  exact hc.symm

/-- **Descent primitive** (`prop:profinite-cup-compat` (v'-β) /
`profinite-cup:cts-delta`).  A `W`-continuous cochain `h` of `A` at native degree
`n` descends to a morphism `(standardComplex ℤ H).X n ⟶ Rep.quotientToInvariants A W` over the
finite quotient `H = G ⧸ W`: the free-module lift of the descended value
function transported from `(barComplex ℤ H).X n = free ℤ H (Fin n → H)` to the
standard object via `barComplex.isoStandardComplex`.
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta -/
noncomputable def descendContCochainMorphism (A : Rep ℤ G) (W : OpenNormalSubgroup G) (n : ℕ)
    (h : contCochainSubmodule A n)
    (_hconst : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → h.val (σ * u) = h.val σ)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (h.val σ) = h.val σ) :
    (Rep.standardComplex ℤ (G ⧸ (W : Subgroup G))).X n ⟶
      Rep.quotientToInvariants A (W : Subgroup G) :=
  (Rep.barComplex.isoStandardComplex ℤ (G ⧸ (W : Subgroup G))).inv.f n ≫
    (Rep.freeLiftLEquiv ℤ (G ⧸ (W : Subgroup G)) (Fin n → G ⧸ (W : Subgroup G))
      (Rep.quotientToInvariants A (W : Subgroup G))).symm (descendContCochainValueFn A W n h hfix)

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Unfolding of the descent primitive as the bar↔standard transport of the
free-module lift of the descended value function. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
theorem descendContCochainMorphism_eq (A : Rep ℤ G) (W : OpenNormalSubgroup G) (n : ℕ)
    (h : contCochainSubmodule A n)
    (hconst : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → h.val (σ * u) = h.val σ)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (h.val σ) = h.val σ) :
    descendContCochainMorphism A W n h hconst hfix
      = (Rep.barComplex.isoStandardComplex ℤ (G ⧸ (W : Subgroup G))).inv.f n ≫
        (Rep.freeLiftLEquiv ℤ (G ⧸ (W : Subgroup G)) (Fin n → G ⧸ (W : Subgroup G))
          (Rep.quotientToInvariants A (W : Subgroup G))).symm
          (descendContCochainValueFn A W n h hfix) :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Coefficient naturality** of the descent primitive: for `ψ : A ⟶ B` of
discrete `G`-modules, descending `h` and postcomposing with the layer
coefficient map `fixedRepMap ψ W` equals descending the postcomposed cochain
`ψ ∘ h = contCochainPost ψ n h`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
theorem descendContCochainMorphism_naturality (A B : Rep ℤ G) (ψ : A ⟶ B)
    (W : OpenNormalSubgroup G) (n : ℕ)
    (h : contCochainSubmodule A n)
    (hconst : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → h.val (σ * u) = h.val σ)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (h.val σ) = h.val σ)
    (hconst' : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) →
        (contCochainPost ψ n h).val (σ * u) = (contCochainPost ψ n h).val σ)
    (hfix' : ∀ (σ : Fin n → G) (g : G), g ∈ W →
        B.ρ g ((contCochainPost ψ n h).val σ) = (contCochainPost ψ n h).val σ) :
    descendContCochainMorphism A W n h hconst hfix ≫ fixedRepMap A B ψ (W : Subgroup G)
      = descendContCochainMorphism B W n (contCochainPost ψ n h) hconst' hfix' := by
  have hval : (fun c => (fixedRepMap A B ψ (W : Subgroup G)).hom
        (descendContCochainValueFn A W n h hfix c))
      = descendContCochainValueFn B W n (contCochainPost ψ n h) hfix' := by
    funext c
    apply Subtype.ext
    -- `fixedRepMap` acts on values by `ψ` (Mathlib has no value lemma for
    -- `Rep.quotientToInvariantsFunctor.map`; `ClassFieldTheory.fixedRepMap_val` is not
    -- imported here).
    change ψ.hom (descendContCochainValueFn A W n h hfix c).val = _
    rw [descendContCochainValueFn_val, descendContCochainValueFn_val, contCochainPost_val,
      Function.comp_apply]
  rw [descendContCochainMorphism_eq, descendContCochainMorphism_eq, Category.assoc,
    ← TateCohomology.freeLiftLEquiv_symm_naturality (fixedRepMap A B ψ (W : Subgroup G))
      (descendContCochainValueFn A W n h hfix), hval]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- Evaluation of the canonical inflation leg (`contCochainInflation`) on a value
function: the underlying continuous cochain at `σ` reads the value function at the
coset tuple `⟦σ⟧`. -/
-- blueprint.tex profinite-cohom:colim (pullback of a finite-layer cochain)
theorem contCochainInflation_f_val_apply (A : Rep ℤ G) (W : OpenNormalSubgroup G) (n : ℕ)
    (c : (Fin n → G ⧸ (W : Subgroup G)) → Rep.quotientToInvariants A (W : Subgroup G))
    (σ : Fin n → G) :
    (((ContinuousCohomology.contCochainInflation (M := A) W).f n).hom c).val σ
      = (c (fun i => QuotientGroup.mk (σ i))).val := rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The canonical inflation leg is injective in each degree (a coset tuple is the
image of any set-theoretic lift under `⟦·⟧`, and the `M^W ↪ M` coefficient map is
injective). -/
-- blueprint.tex profinite-cohom:colim (pullback of a finite-layer cochain)
theorem contCochainInflation_f_ext (A : Rep ℤ G) (W : OpenNormalSubgroup G) (n : ℕ)
    (c c' : (Fin n → G ⧸ (W : Subgroup G)) → Rep.quotientToInvariants A (W : Subgroup G))
    (hcc : ((ContinuousCohomology.contCochainInflation (M := A) W).f n).hom c
        = ((ContinuousCohomology.contCochainInflation (M := A) W).f n).hom c') :
    c = c' := by
  funext d
  apply Subtype.ext
  have hout : (fun i => QuotientGroup.mk ((d i).out) : Fin n → G ⧸ (W : Subgroup G)) = d := by
    funext i; exact Quotient.out_eq (d i)
  have hval : (((ContinuousCohomology.contCochainInflation (M := A) W).f n).hom c).val
        (fun i => (d i).out)
      = (((ContinuousCohomology.contCochainInflation (M := A) W).f n).hom c').val
        (fun i => (d i).out) := by rw [hcc]
  rw [contCochainInflation_f_val_apply, contCochainInflation_f_val_apply, hout] at hval
  exact hval

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The canonical inflation leg sends the descent of a `W`-continuous cochain back
to that cochain (well-definedness via `descendContCochainValueFn_mk`). -/
-- blueprint.tex profinite-cohom:colim (leg ∘ descent = id)
theorem contCochainInflation_f_descend (A : Rep ℤ G) (W : OpenNormalSubgroup G) (n : ℕ)
    (h : contCochainSubmodule A n)
    (hconst : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → h.val (σ * u) = h.val σ)
    (hfix : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (h.val σ) = h.val σ) :
    ((ContinuousCohomology.contCochainInflation (M := A) W).f n).hom
        (descendContCochainValueFn A W n h hfix) = h := by
  apply Subtype.ext
  funext σ
  rw [contCochainInflation_f_val_apply]
  exact descendContCochainValueFn_mk A W n h hconst hfix σ

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Descent commutes with the coboundary.**  The group-cohomology inhomogeneous
coboundary (over `H = G ⧸ W`) of the descent of a `W`-continuous cochain `z`
equals the descent of the continuous coboundary `∂z` (given as any cochain `dz`
with `dz.val = ∂z.val`).  Proved by injectivity of the inflation leg and its
chain-map compatibility (`comm`) with `contCoboundary`. -/
-- blueprint.tex profinite-cup:cts-delta (descent ↔ coboundary at native degree)
theorem descendContCochainValueFn_coboundary (A : Rep ℤ G) (W : OpenNormalSubgroup G) (n : ℕ)
    (z : contCochainSubmodule A n)
    (hcz1 : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → z.val (σ * u) = z.val σ)
    (hcz2 : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (z.val σ) = z.val σ)
    (dz : contCochainSubmodule A (n + 1))
    (hcd1 : ∀ (σ u : Fin (n + 1) → G), (∀ i, u i ∈ W) → dz.val (σ * u) = dz.val σ)
    (hcd2 : ∀ (σ : Fin (n + 1) → G) (g : G), g ∈ W → A.ρ g (dz.val σ) = dz.val σ)
    (hdz : dz.val = (((contCochainComplex A).d n (n + 1)).hom z).val) :
    ((groupCohomology.inhomogeneousCochains
        (Rep.quotientToInvariants A (W : Subgroup G))).d n (n + 1)).hom
        (descendContCochainValueFn A W n z hcz2)
      = descendContCochainValueFn A W (n + 1) dz hcd2 := by
  apply contCochainInflation_f_ext A W (n + 1)
  rw [contCochainInflation_f_descend A W (n + 1) dz hcd1 hcd2]
  have hc := congrArg (fun φ => φ.hom (descendContCochainValueFn A W n z hcz2))
    ((ContinuousCohomology.contCochainInflation (M := A) W).comm n (n + 1))
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hc
  rw [← hc, contCochainInflation_f_descend A W n z hcz1 hcz2]
  apply Subtype.ext
  exact hdz.symm

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Descent commutes with the standard-resolution differential.**  Composing the
positive `standardComplex` differential with the descent of `z` equals the descent
of the continuous coboundary `∂z` (as `dz`, `dz.val = ∂z.val`).  This is the
differential-commutation of `inhomogeneousCochainsStandardHomIso` plus
`descendContCochainValueFn_coboundary`. -/
-- blueprint.tex profinite-cup:cts-delta (standard-differential ↔ contCoboundary at native degree)
theorem descendContCochainMorphism_comp_d (A : Rep ℤ G) (W : OpenNormalSubgroup G) (n : ℕ)
    (z : contCochainSubmodule A n)
    (hcz1 : ∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → z.val (σ * u) = z.val σ)
    (hcz2 : ∀ (σ : Fin n → G) (g : G), g ∈ W → A.ρ g (z.val σ) = z.val σ)
    (dz : contCochainSubmodule A (n + 1))
    (hcd1 : ∀ (σ u : Fin (n + 1) → G), (∀ i, u i ∈ W) → dz.val (σ * u) = dz.val σ)
    (hcd2 : ∀ (σ : Fin (n + 1) → G) (g : G), g ∈ W → A.ρ g (dz.val σ) = dz.val σ)
    (hdz : dz.val = (((contCochainComplex A).d n (n + 1)).hom z).val) :
    (Rep.standardComplex ℤ (G ⧸ (W : Subgroup G))).d (n + 1) n
        ≫ descendContCochainMorphism A W n z hcz1 hcz2
      = descendContCochainMorphism A W (n + 1) dz hcd1 hcd2 := by
  rw [descendContCochainMorphism_eq, descendContCochainMorphism_eq,
    ← TateCohomology.inhomogeneousCochainsStandardHomIso_hom_f,
    ← TateCohomology.inhomogeneousCochainsStandardHomIso_hom_f,
    ← descendContCochainValueFn_coboundary A W n z hcz1 hcz2 dz hcd1 hcd2 hdz]
  have hc := congrArg
    (fun φ => φ.hom (descendContCochainValueFn A W n z hcz2))
    ((TateCohomology.inhomogeneousCochainsStandardHomIso
        (Rep.quotientToInvariants A (W : Subgroup G))).hom.comm n (n + 1))
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ChainComplex.linearYonedaObj_d] at hc
  exact hc

end Descent

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Datum-model bridge** (`prop:profinite-cup-compat` (v'-β) /
`profinite-cup:cts-delta`).

Given the positive-factor continuous-cochain bundle produced by
`exists_Brepr_commonLayer` at a single open normal layer `W`, there exist the
complete-standard-resolution morphisms `a_lift`, `a_conn`, `a''` over `H = G ⧸ W`
together with the two connecting squares `hga`, `hfa` consumed by
`deflLayer_chainLeibniz_both`.

Proof.  For `0 ≤ m` (write `m = ↑n`) the degrees are native
(`completeStandardComplex.X_ofNat`/`d_ofNat` are `rfl`), so we take
`a_lift := descendContCochainMorphism S.X₂ W n z`,
`a_conn := descendContCochainMorphism S.X₁ W (n+1) x`, and
`a'' := a_lift ≫ fixedRepMap S.g W` (making `hga` definitional).  For `hfa`,
coefficient naturality (`descendContCochainMorphism_naturality`) rewrites the
left square to the descent of `contCochainPost S.f x`, while
`descendContCochainMorphism_comp_d` rewrites the right square to the descent of
`∂z`; by `hx` these are the same cochain of `S.X₂`.  For `m < 0` the positive
datum is empty and the zero morphisms satisfy both squares. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta (datum-model bridge)
theorem exists_posLayerDatum_bridge_nat
    (S : ShortComplex (Rep ℤ G)) (n : ℕ) (W : OpenNormalSubgroup G)
    (z : contCochainSubmodule S.X₂ n)
    (x : contCochainSubmodule S.X₁ (n + 1))
    (hx : ∀ g, S.f.hom (x.val g) =
      (((contCochainComplex S.X₂).d n (n + 1)).hom z).val g)
    (hcz : (∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → z.val (σ * u) = z.val σ) ∧
        ∀ (σ : Fin n → G) (g : G), g ∈ W → S.X₂.ρ g (z.val σ) = z.val σ)
    (hcdz : (∀ (σ u : Fin (n + 1) → G), (∀ i, u i ∈ W) →
          (((contCochainComplex S.X₂).d n (n + 1)).hom z).val (σ * u)
            = (((contCochainComplex S.X₂).d n (n + 1)).hom z).val σ) ∧
        ∀ (σ : Fin (n + 1) → G) (g : G), g ∈ W →
          S.X₂.ρ g ((((contCochainComplex S.X₂).d n (n + 1)).hom z).val σ)
            = (((contCochainComplex S.X₂).d n (n + 1)).hom z).val σ)
    (hcx : (∀ (σ u : Fin (n + 1) → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ) ∧
        ∀ (σ : Fin (n + 1) → G) (g : G), g ∈ W → S.X₁.ρ g (x.val σ) = x.val σ) :
    ∃ (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (n : ℤ) ⟶
          Rep.quotientToInvariants S.X₂ (W : Subgroup G))
      (a_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X ((n : ℤ) + 1) ⟶
          Rep.quotientToInvariants S.X₁ (W : Subgroup G))
      (a'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (n : ℤ) ⟶
          Rep.quotientToInvariants S.X₃ (W : Subgroup G)),
      a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G) = a'' ∧
      a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d ((n : ℤ) + 1) (n : ℤ) ≫ a_lift := by
  -- `hcdz` is part of `port-source`'s statement but not needed by the proof.
  have _ := hcdz
  refine ⟨descendContCochainMorphism S.X₂ W n z hcz.1 hcz.2,
    descendContCochainMorphism S.X₁ W (n + 1) x hcx.1 hcx.2,
    descendContCochainMorphism S.X₂ W n z hcz.1 hcz.2
      ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G), rfl, ?_⟩
  have hval : ∀ g, (contCochainPost S.f (n + 1) x).val g
      = (((contCochainComplex S.X₂).d n (n + 1)).hom z).val g := fun g => hx g
  -- `contCochainPost S.f x` reads `σ ↦ S.f (x σ)` at the value level.
  have hval2 : ∀ σ, (contCochainPost S.f (n + 1) x).val σ = S.f.hom (x.val σ) := fun _ => rfl
  have hc' : ∀ (σ u : Fin (n + 1) → G), (∀ i, u i ∈ W) →
      (contCochainPost S.f (n + 1) x).val (σ * u) = (contCochainPost S.f (n + 1) x).val σ := by
    intro σ u hu; rw [hval2, hval2, hcx.1 σ u hu]
  have hf' : ∀ (σ : Fin (n + 1) → G) (g : G), g ∈ W →
      S.X₂.ρ g ((contCochainPost S.f (n + 1) x).val σ) = (contCochainPost S.f (n + 1) x).val σ := by
    intro σ g hg
    calc S.X₂.ρ g ((contCochainPost S.f (n + 1) x).val σ)
        = S.X₂.ρ g (S.f.hom (x.val σ)) := by rw [hval2]
      _ = S.f.hom (S.X₁.ρ g (x.val σ)) := (Rep.hom_comm_apply S.f g (x.val σ)).symm
      _ = S.f.hom (x.val σ) := by rw [hcx.2 σ g hg]
      _ = (contCochainPost S.f (n + 1) x).val σ := (hval2 σ).symm
  have hdz : (contCochainPost S.f (n + 1) x).val
      = (((contCochainComplex S.X₂).d n (n + 1)).hom z).val := funext hval
  change descendContCochainMorphism S.X₁ W (n + 1) x hcx.1 hcx.2
        ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
      = (Rep.standardComplex ℤ (G ⧸ (W : Subgroup G))).d (n + 1) n
        ≫ descendContCochainMorphism S.X₂ W n z hcz.1 hcz.2
  rw [descendContCochainMorphism_naturality S.X₁ S.X₂ S.f W (n + 1) x hcx.1 hcx.2 hc' hf',
    descendContCochainMorphism_comp_d S.X₂ W n z hcz.1 hcz.2
      (contCochainPost S.f (n + 1) x) hc' hf' hdz]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta (datum-model bridge)
theorem exists_posLayerDatum_bridge
    (S : ShortComplex (Rep ℤ G)) (m : ℤ)
    (W : OpenNormalSubgroup G)
    (z'' : contCochainSubmodule S.X₃ m.toNat)
    (z : contCochainSubmodule S.X₂ m.toNat)
    (_hlift : ∀ g, S.g.hom (z.val g) = z''.val g)
    (x : contCochainSubmodule S.X₁ (m + 1).toNat)
    (_hx : ∀ g, S.f.hom (x.val g) =
      (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val g)
    (_hcz : (∀ (σ u : Fin m.toNat → G), (∀ i, u i ∈ W) → z.val (σ * u) = z.val σ) ∧
        ∀ (σ : Fin m.toNat → G) (g : G), g ∈ W → S.X₂.ρ g (z.val σ) = z.val σ)
    (_hcdz : (∀ (σ u : Fin (m + 1).toNat → G), (∀ i, u i ∈ W) →
          (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val (σ * u)
            = (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val σ) ∧
        ∀ (σ : Fin (m + 1).toNat → G) (g : G), g ∈ W →
          S.X₂.ρ g ((((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val σ)
            = (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val σ)
    (_hcx : (∀ (σ u : Fin (m + 1).toNat → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ) ∧
        ∀ (σ : Fin (m + 1).toNat → G) (g : G), g ∈ W → S.X₁.ρ g (x.val σ) = x.val σ) :
    ∃ (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m ⟶
          Rep.quotientToInvariants S.X₂ (W : Subgroup G))
      (a_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (m + 1) ⟶
          Rep.quotientToInvariants S.X₁ (W : Subgroup G))
      (a'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m ⟶
          Rep.quotientToInvariants S.X₃ (W : Subgroup G)),
      a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G) = a'' ∧
      a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (m + 1) m ≫ a_lift := by
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n : ℤ) := ⟨m.toNat, (Int.toNat_of_nonneg hm).symm⟩
    exact exists_posLayerDatum_bridge_nat S n W z x _hx _hcz _hcdz _hcx
  · exact ⟨0, 0, 0, by simp, by simp⟩

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **Datum-model bridge, descend-explicit `ℕ`-degree form.**
Same as `exists_posLayerDatum_bridge_nat`, but additionally returns the two
*descend identities* exposing the exact witnesses used in the construction
(both are `rfl`).  Stage 2b needs `a_conn` to be the descend of the specific
continuous cochain `x`, which the plain existential packaging discards. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta (descend-explicit)
theorem exists_posLayerDatum_bridge_nat_descend
    (S : ShortComplex (Rep ℤ G)) (n : ℕ) (W : OpenNormalSubgroup G)
    (z : contCochainSubmodule S.X₂ n)
    (x : contCochainSubmodule S.X₁ (n + 1))
    (hx : ∀ g, S.f.hom (x.val g) =
      (((contCochainComplex S.X₂).d n (n + 1)).hom z).val g)
    (hcz : (∀ (σ u : Fin n → G), (∀ i, u i ∈ W) → z.val (σ * u) = z.val σ) ∧
        ∀ (σ : Fin n → G) (g : G), g ∈ W → S.X₂.ρ g (z.val σ) = z.val σ)
    (hcdz : (∀ (σ u : Fin (n + 1) → G), (∀ i, u i ∈ W) →
          (((contCochainComplex S.X₂).d n (n + 1)).hom z).val (σ * u)
            = (((contCochainComplex S.X₂).d n (n + 1)).hom z).val σ) ∧
        ∀ (σ : Fin (n + 1) → G) (g : G), g ∈ W →
          S.X₂.ρ g ((((contCochainComplex S.X₂).d n (n + 1)).hom z).val σ)
            = (((contCochainComplex S.X₂).d n (n + 1)).hom z).val σ)
    (hcx : (∀ (σ u : Fin (n + 1) → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ) ∧
        ∀ (σ : Fin (n + 1) → G) (g : G), g ∈ W → S.X₁.ρ g (x.val σ) = x.val σ) :
    ∃ (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (n : ℤ) ⟶
          Rep.quotientToInvariants S.X₂ (W : Subgroup G))
      (a_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X ((n : ℤ) + 1) ⟶
          Rep.quotientToInvariants S.X₁ (W : Subgroup G))
      (a'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (n : ℤ) ⟶
          Rep.quotientToInvariants S.X₃ (W : Subgroup G)),
      a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G) = a'' ∧
      a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d ((n : ℤ) + 1) (n : ℤ) ≫ a_lift ∧
      a_lift = descendContCochainMorphism S.X₂ W n z hcz.1 hcz.2 ∧
      a_conn = descendContCochainMorphism S.X₁ W (n + 1) x hcx.1 hcx.2 := by
  -- `hcdz` is part of `port-source`'s statement but not needed by the proof.
  have _ := hcdz
  refine ⟨descendContCochainMorphism S.X₂ W n z hcz.1 hcz.2,
    descendContCochainMorphism S.X₁ W (n + 1) x hcx.1 hcx.2,
    descendContCochainMorphism S.X₂ W n z hcz.1 hcz.2
      ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G), rfl, ?_, rfl, rfl⟩
  have hval : ∀ g, (contCochainPost S.f (n + 1) x).val g
      = (((contCochainComplex S.X₂).d n (n + 1)).hom z).val g := fun g => hx g
  have hval2 : ∀ σ, (contCochainPost S.f (n + 1) x).val σ = S.f.hom (x.val σ) := fun _ => rfl
  have hc' : ∀ (σ u : Fin (n + 1) → G), (∀ i, u i ∈ W) →
      (contCochainPost S.f (n + 1) x).val (σ * u) = (contCochainPost S.f (n + 1) x).val σ := by
    intro σ u hu; rw [hval2, hval2, hcx.1 σ u hu]
  have hf' : ∀ (σ : Fin (n + 1) → G) (g : G), g ∈ W →
      S.X₂.ρ g ((contCochainPost S.f (n + 1) x).val σ) = (contCochainPost S.f (n + 1) x).val σ := by
    intro σ g hg
    calc S.X₂.ρ g ((contCochainPost S.f (n + 1) x).val σ)
        = S.X₂.ρ g (S.f.hom (x.val σ)) := by rw [hval2]
      _ = S.f.hom (S.X₁.ρ g (x.val σ)) := (Rep.hom_comm_apply S.f g (x.val σ)).symm
      _ = S.f.hom (x.val σ) := by rw [hcx.2 σ g hg]
      _ = (contCochainPost S.f (n + 1) x).val σ := (hval2 σ).symm
  have hdz : (contCochainPost S.f (n + 1) x).val
      = (((contCochainComplex S.X₂).d n (n + 1)).hom z).val := funext hval
  change descendContCochainMorphism S.X₁ W (n + 1) x hcx.1 hcx.2
        ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
      = (Rep.standardComplex ℤ (G ⧸ (W : Subgroup G))).d (n + 1) n
        ≫ descendContCochainMorphism S.X₂ W n z hcz.1 hcz.2
  rw [descendContCochainMorphism_naturality S.X₁ S.X₂ S.f W (n + 1) x hcx.1 hcx.2 hc' hf',
    descendContCochainMorphism_comp_d S.X₂ W n z hcz.1 hcz.2
      (contCochainPost S.f (n + 1) x) hc' hf' hdz]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
open scoped Classical in
/-- **Datum-model bridge, descend-explicit `ℤ`-degree form.**
For `0 ≤ m`, the same conclusion as `exists_posLayerDatum_bridge`, strengthened
with the two descend identities threaded through the
`completeStandardComplex.X_ofNat` degree bridge (`(m.toNat : ℤ) = m`,
`((m+1).toNat : ℤ) = m + 1`).  Downstream (stage 2b) rewrites `a_conn` to the
descend of the continuous cochain `x`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta (descend-explicit ℤ)
theorem exists_posLayerDatum_bridge_descend
    (S : ShortComplex (Rep ℤ G)) (m : ℤ) (hm : 0 ≤ m)
    (W : OpenNormalSubgroup G)
    (z : contCochainSubmodule S.X₂ m.toNat)
    (x : contCochainSubmodule S.X₁ (m + 1).toNat)
    (hx : ∀ g, S.f.hom (x.val g) =
      (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val g)
    (hcz : (∀ (σ u : Fin m.toNat → G), (∀ i, u i ∈ W) → z.val (σ * u) = z.val σ) ∧
        ∀ (σ : Fin m.toNat → G) (g : G), g ∈ W → S.X₂.ρ g (z.val σ) = z.val σ)
    (hcdz : (∀ (σ u : Fin (m + 1).toNat → G), (∀ i, u i ∈ W) →
          (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val (σ * u)
            = (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val σ) ∧
        ∀ (σ : Fin (m + 1).toNat → G) (g : G), g ∈ W →
          S.X₂.ρ g ((((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val σ)
            = (((contCochainComplex S.X₂).d m.toNat (m + 1).toNat).hom z).val σ)
    (hcx : (∀ (σ u : Fin (m + 1).toNat → G), (∀ i, u i ∈ W) → x.val (σ * u) = x.val σ) ∧
        ∀ (σ : Fin (m + 1).toNat → G) (g : G), g ∈ W → S.X₁.ρ g (x.val σ) = x.val σ) :
    ∃ (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m ⟶
          Rep.quotientToInvariants S.X₂ (W : Subgroup G))
      (a_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (m + 1) ⟶
          Rep.quotientToInvariants S.X₁ (W : Subgroup G))
      (a'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m ⟶
          Rep.quotientToInvariants S.X₃ (W : Subgroup G)),
      a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G) = a'' ∧
      a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (m + 1) m ≫ a_lift ∧
      a_lift = eqToHom (congrArg (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
            (Int.toNat_of_nonneg hm).symm)
          ≫ descendContCochainMorphism S.X₂ W m.toNat z hcz.1 hcz.2 ∧
      a_conn = eqToHom (congrArg (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X
            (Int.toNat_of_nonneg (by linarith : (0 : ℤ) ≤ m + 1)).symm)
          ≫ descendContCochainMorphism S.X₁ W (m + 1).toNat x hcx.1 hcx.2 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = (n : ℤ) := ⟨m.toNat, (Int.toNat_of_nonneg hm).symm⟩
  obtain ⟨a_lift, a_conn, a'', hga, hfa, hL, hC⟩ :=
    exists_posLayerDatum_bridge_nat_descend S n W z x hx hcz hcdz hcx
  refine ⟨a_lift, a_conn, a'', hga, hfa, ?_, ?_⟩
  · rw [hL]; simp
  · rw [hC]; simp

end ContinuousCohomology
