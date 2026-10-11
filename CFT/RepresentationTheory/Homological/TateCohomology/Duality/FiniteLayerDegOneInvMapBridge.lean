/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.Inflation

public import CFT.NumberTheory.ClassFieldTheory.FiniteReciprocity.InvTopGroupIso

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.InvMap


/-!
# Invariant-map bridge `invLayer ↔ invTop` at `G ⧸ U₀` (`dual-4-3-2-2-1-3`)

This module is the **third route bridge** of `dual-4-3-2-2-1` (the invariant-map
identification).  Blueprint `cf:inv-map` (i) / `tn:cup-delta-gamma` (b): both the
profinite finite-layer invariant map `invLayer` and the finite Tate–Nakayama
invariant map `invTop` are the class-formation invariant isomorphism
`Ĥ²(G/U₀, C₀) ≅ (1/[G:U₀])ℤ/ℤ ⊆ ℚ/ℤ` at the finite quotient.

## Codomain identification (self-contained, `sorry`-free)

The two invariant maps land in different codomain *presentations*:

* `invLayer C fm U₀ : H²(G/U₀, C₀) ≃+ cyclicTarget [G:U₀]`, included into
  `QModZ = ℚ ⧸ zmultiples 1` by the subtype inclusion `(· : cyclicTarget _ → QModZ)`
  (this is the `finiteLayerDualityPairing₁` codomain, `TopologicalPairing.lean`);
* `invTop C₀ c hC hγ : Ĥ²(G/U₀, C₀) ≃+ ZMod #(G/U₀)`, read as a `ℚ/ℤ`-value by
  `zmodQZ : ZMod #(G/U₀) → ℚ ⧸ span ℤ {1}` (the `CharacterModule` codomain,
  `NakayamaMap.lean`).

The two `ℚ/ℤ` presentations `ℚ ⧸ zmultiples 1 = QModZ` and `ℚ ⧸ span ℤ {1}` are
reconciled by the canonical `spanToZmultiples` (`Inflation.lean`).  The two
`#G'`-torsion identifications `cyclicTargetAddEquivZMod` and `zmodQZTorsionEquiv`
send the generator `1/#G'` to `1` in `ZMod #G'`, so — after `spanToZmultiples` —
the cyclic-target inclusion of `a` coincides with `zmodQZ (cyclicTargetAddEquivZMod a)`.
This is exactly the coefficient bookkeeping already used in
`zmodToQModZ_charEval` (`Inflation.lean`); we isolate the two building blocks and
combine them into `cyclicTarget_coe_eq_spanToZmultiples_zmodQZ`.

## The remaining invariant-value core

The whole bridge reduces (via the codomain lemma) to the `ZMod`-value equality
`cyclicTargetAddEquivZMod (invLayer C fm U₀ w) = invTop C₀ c hC hγ (Ĥ²≅H² of w)`
(modulo the `[G:U₀] = #(G/U₀)` reindex).  That equality is the genuine
mathematical content — it is `invLayer_eq_tateNakayamaInv` (`InvMap.lean`) read
through `invTop_apply` (which unfolds `invTop` to the residue cast of `inv … ⊤` at
the `⊤`-restricted class via `resTopIso`/`tateCohomologyResTopIso`).  It is proved
here as `cyclicTargetAddEquivZMod_invLayer_eq_invTop` (`dual-4-3-2-2-1-3-1`).

The `hc` hypothesis (`(H2π C₀).hom c = fundamentalClassLayer fmC U₀`) is
load-bearing: `invTop C₀ c` pins `[c]` to `1`, while `invLayer` pins the
fundamental-class layer to `1`, so without `hc` the two maps can differ by a unit
(e.g. `#(G/U₀) = 3`, `[c] = 2·γ_U₀`).  Both
`cyclicTargetAddEquivZMod_invLayer_eq_invTop` and the assembled
`finiteLayerInvMapBridge` carry it (as `invLayer_eq_tateNakayamaInv` does).

**Transitive `sorry` note (now clear).**  `invLayer_eq_tateNakayamaInv`
(`InvMap.lean`) was previously `sorry -- proof: class-formations-7` (an orphaned
obligation); it has since been discharged under `dual-4-3-2-2-1-3-2`, so the
invariant-map content consumed here is genuinely proved and this bridge is now
transitively `sorry`-free.

Source anchors: `blueprint.tex cf:inv-map` (i), `tn:cup-delta-gamma` (b),
`cf:axioms` ((1/n)ℤ/ℤ ↪ ℚ/ℤ), `thm:finrec-nakayama-map`.
-/

@[expose] public section

open CategoryTheory Rep groupCohomology
open ClassFieldTheory ClassFieldTheory
open TateCohomology (tateCohomologyIsoGroupCohomology)
open TateCohomology (IsClassModule IsFundamentalClass tateClassOfCocycle)

namespace TateCohomology

/-! ## Codomain identification: `cyclicTarget ↪ QModZ` vs `spanToZmultiples ∘ zmodQZ` -/

/-- **`zmodToQModZ` splits off `cyclicTargetAddEquivZMod`.**  Since
`zmodToQModZ hn = (cyclicTarget n).subtype ∘ (cyclicTargetAddEquivZMod hn).symm`,
feeding it `cyclicTargetAddEquivZMod hn a` returns the plain inclusion of `a`. -/
-- blueprint.tex cf:axioms ((1/n)ℤ/ℤ ↪ ℚ/ℤ)
theorem zmodToQModZ_cyclicTargetAddEquivZMod {n : ℕ} (hn : n ≠ 0)
    (a : cyclicTarget n) :
    zmodToQModZ hn (cyclicTargetAddEquivZMod hn a) = (a : QModZ) := by
  simp only [zmodToQModZ, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, AddSubgroup.coe_subtype, AddEquiv.symm_apply_apply]

set_option linter.unusedDecidableInType false in
/-- **`zmodToQModZ` factors as `spanToZmultiples ∘ zmodQZ`.**  Both the
`cyclicTargetAddEquivZMod`-based `zmodToQModZ` and the `zmodQZ` embedding send the
`ZMod #G'` generator to `1/#G'`, so they agree after the canonical `ℚ/ℤ` bridge
`spanToZmultiples`.  This is the standalone form of the `key` step in
`zmodToQModZ_charEval` (`Inflation.lean`). -/
-- blueprint.tex prop:finrec-inflation (charEval value = underlying ℚ/ℤ value)
theorem zmodToQModZ_eq_spanToZmultiples_zmodQZ
    {G' : Type} [Group G'] [Finite G'] [DecidableEq G']
    (hn : Nat.card G' ≠ 0) (a : ZMod (Nat.card G')) :
    zmodToQModZ hn a = spanToZmultiples (zmodQZ (G := G') a) := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  -- The `#G'`-torsion generator `1/#G' ∈ (1/#G')ℤ/ℤ`.
  have hsymm : (cyclicTargetAddEquivZMod hn).symm ((k : ZMod (Nat.card G')))
      = (k : ℤ) • (⟨cyclicGen (Nat.card G'), AddSubgroup.mem_zmultiples _⟩ :
            cyclicTarget (Nat.card G')) := by
    rw [cyclicTargetAddEquivZMod, AddEquiv.symm_symm,
      zmodAddEquivOfGenerator_apply_intCast]
  -- LHS value: `k • (1/#G')`.
  have hL : zmodToQModZ hn ((k : ZMod (Nat.card G')))
      = (k : ℤ) • cyclicGen (Nat.card G') := by
    simp only [zmodToQModZ, AddMonoidHom.coe_comp, Function.comp_apply,
      AddEquiv.coe_toAddMonoidHom]
    rw [hsymm, map_zsmul]
    rfl
  -- RHS value: `spanToZmultiples (mk (k/#G')) = qmod (k/#G') = k • (1/#G')`.
  have hmk : ∀ q : ℚ, spanToZmultiples (Submodule.Quotient.mk q) = qmodHom q :=
    fun _ => rfl
  have hR : spanToZmultiples (zmodQZ (G := G') ((k : ZMod (Nat.card G'))))
      = (k : ℤ) • cyclicGen (Nat.card G') := by
    rw [zmodQZ_intCast, hmk, cyclicGen, qmod, ← map_zsmul]
    congr 1
    rw [zsmul_eq_mul]; ring
  rw [hL, hR]

set_option linter.unusedDecidableInType false in
/-- **Codomain bridge.**  For `a : cyclicTarget #G'`, its inclusion into `QModZ`
equals `spanToZmultiples` of `zmodQZ` of its `ZMod #G'` coordinate.  This is the
codomain half of the `invLayer ↔ invTop` bridge: it converts the
`cyclicTarget ↪ QModZ` side (used by `finiteLayerDualityPairing₁`) into the
`zmodQZ ∘ (ZMod-value)` side (used by the `CharacterModule` invariant). -/
-- blueprint.tex cf:inv-map (i) — codomain identification for the inv-map bridge
theorem cyclicTarget_coe_eq_spanToZmultiples_zmodQZ
    {G' : Type} [Group G'] [Finite G'] [DecidableEq G']
    (hn : Nat.card G' ≠ 0) (a : cyclicTarget (Nat.card G')) :
    (a : QModZ) = spanToZmultiples (zmodQZ (G := G') (cyclicTargetAddEquivZMod hn a)) := by
  rw [← zmodToQModZ_eq_spanToZmultiples_zmodQZ hn,
    zmodToQModZ_cyclicTargetAddEquivZMod hn]

/-! ## The invariant-value core and the assembled bridge -/

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Transport of an integer residue across a `ZMod`-index equality: `h ▸ (k : ZMod p)`
is the residue `(k : ZMod q)`.  Local cast helper for the invariant-value core. -/
private theorem zmod_eqRec_intCast {p q : ℕ} (h : p = q) (k : ℤ) :
    (h ▸ (k : ZMod p) : ZMod q) = (k : ZMod q) := by
  subst h; rfl

/-- **Invariant-value core (`ZMod #(G/U₀)` coordinate).**  At the finite quotient
`G ⧸ U₀`, the `ZMod`-coordinate of the profinite finite-layer invariant map
`invLayer C fmC U₀` on a class `w ∈ H²(G/U₀, C₀)` coincides with the finite
Tate–Nakayama whole-group invariant map `invTop` on the corresponding Tate class
`(Ĥ² ≅ H²).inv w`.  Both are `inv_{G/U₀}` at the finite quotient
(`cf:inv-map` (i) / `tn:cup-delta-gamma` (b)).

This is the genuine mathematical content of the `invLayer ↔ invTop` bridge: it is
`invLayer_eq_tateNakayamaInv` (`InvMap.lean`) read through the definition of
`invTop` (the `resTopIso`/`tateCohomologyResTopIso` restriction to `⊤` and the
`#⊤ = #(G/U₀)` reindex, both handled by `invTop_apply`).

**Hypothesis `hc` is load-bearing.**  Both maps are *normalisations of the same
invariant iso at a chosen generator*, but at DIFFERENT generators unless pinned:
`invTop C₀ c` sends the class `tateClassOfCocycle C₀ c` to `1` (`invTop_tateClass`),
while `cyclicTargetAddEquivZMod ∘ invLayer` sends the fundamental-class layer
`fundamentalClassLayer fmC U₀` to `1`.  A bare `hγ` (`[c]` is *a* generator) is not
enough: e.g. for `#(G/U₀) = 3` and `[c] = 2·γ_U₀` (also a generator), the two maps
differ by the unit `2`.  So `c` must actually represent the fundamental-class layer,
which is exactly the hypothesis `hc : (H2π C₀).hom c = fundamentalClassLayer fmC U₀`
carried by `invLayer_eq_tateNakayamaInv`. -/
-- blueprint.tex cf:inv-map (i) / tn:cup-delta-gamma (b) — invariant-value core
theorem cyclicTargetAddEquivZMod_invLayer_eq_invTop
    {C : Rep ℤ G} (fmC : FormationModule C) (U₀ : OpenSubgroup G)
    [(U₀ : Subgroup G).Normal] [Finite (G ⧸ (U₀ : Subgroup G))]
    [DecidableEq (G ⧸ (U₀ : Subgroup G))]
    (hn : (U₀ : Subgroup G).index ≠ 0)
    (c : cocycles₂ (Rep.quotientToInvariants C (U₀ : Subgroup G)))
    (hc : (H2π (Rep.quotientToInvariants C (U₀ : Subgroup G))).hom c = fundamentalClassLayer fmC U₀)
    (hC : IsClassModule (Rep.quotientToInvariants C (U₀ : Subgroup G)))
    (hγ : IsFundamentalClass (Rep.quotientToInvariants C (U₀ : Subgroup G))
        (tateClassOfCocycle (Rep.quotientToInvariants C (U₀ : Subgroup G)) c))
    (w : groupCohomology (Rep.quotientToInvariants C (U₀ : Subgroup G)) 2) :
    cyclicTargetAddEquivZMod hn (invLayer C fmC U₀ w)
      = invTop (Rep.quotientToInvariants C (U₀ : Subgroup G)) c hC hγ
          ((tateCohomologyIsoGroupCohomology
            (Rep.quotientToInvariants C (U₀ : Subgroup G)) 2).inv.hom w) := by
  classical
  let : Fintype ↥(⊤ : Subgroup (G ⧸ (U₀ : Subgroup G))) := Fintype.ofFinite _
  set a := invLayer C fmC U₀ w with ha
  -- Unfold `invTop` to the residue cast of `inv … ⊤` at the `⊤`-restricted class,
  -- then feed in `invLayer_eq_tateNakayamaInv` (the genuine invariant-map content).
  rw [invTop_apply, invLayer_eq_tateNakayamaInv fmC U₀ c hc hC hγ w]
  -- Both sides are now the residue `k`; the composite index cast (`(U₀).index =
  -- #⊤ = #(G/U₀)`) is the identity, so they coincide.
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (cyclicTargetAddEquivZMod hn a)
  rw [← hk, zmod_eqRec_intCast, zmodCastCard_intCast]
  rfl

/-- **The invariant-map bridge `invLayer ↔ invTop` at `G ⧸ U₀`** (`dual-4-3-2-2-1-3`).
For `w ∈ H²(G/U₀, C₀)`, the `QModZ`-value of the profinite finite-layer invariant
map used by `finiteLayerDualityPairing₁`,
`((invLayer C fmC U₀ w : cyclicTarget _) : QModZ)`, equals the `CharacterModule`-side
invariant value obtained through `invTop`/`zmodQZ` (read into `QModZ` by the
canonical `spanToZmultiples`) at the same finite quotient.  Both are `inv_{G/U₀}`.

Proof: the codomain identification `cyclicTarget_coe_eq_spanToZmultiples_zmodQZ`
converts the `cyclicTarget ↪ QModZ` side into `spanToZmultiples ∘ zmodQZ` of the
`ZMod`-coordinate, and the invariant-value core
`cyclicTargetAddEquivZMod_invLayer_eq_invTop` identifies that coordinate with
`invTop`. -/
-- blueprint.tex cf:inv-map (i) / tn:cup-delta-gamma (b) — invLayer ↔ invTop bridge
theorem finiteLayerInvMapBridge
    {C : Rep ℤ G} (fmC : FormationModule C) (U₀ : OpenSubgroup G)
    [(U₀ : Subgroup G).Normal] [Finite (G ⧸ (U₀ : Subgroup G))]
    [DecidableEq (G ⧸ (U₀ : Subgroup G))]
    (hn : (U₀ : Subgroup G).index ≠ 0)
    (c : cocycles₂ (Rep.quotientToInvariants C (U₀ : Subgroup G)))
    (hc : (H2π (Rep.quotientToInvariants C (U₀ : Subgroup G))).hom c = fundamentalClassLayer fmC U₀)
    (hC : IsClassModule (Rep.quotientToInvariants C (U₀ : Subgroup G)))
    (hγ : IsFundamentalClass (Rep.quotientToInvariants C (U₀ : Subgroup G))
        (tateClassOfCocycle (Rep.quotientToInvariants C (U₀ : Subgroup G)) c))
    (w : groupCohomology (Rep.quotientToInvariants C (U₀ : Subgroup G)) 2) :
    ((invLayer C fmC U₀ w : cyclicTarget _) : QModZ)
      = spanToZmultiples (zmodQZ (G := G ⧸ (U₀ : Subgroup G))
          (invTop (Rep.quotientToInvariants C (U₀ : Subgroup G)) c hC hγ
            ((tateCohomologyIsoGroupCohomology
                (Rep.quotientToInvariants C (U₀ : Subgroup G)) 2).inv.hom w))) := by
  rw [cyclicTarget_coe_eq_spanToZmultiples_zmodQZ (G' := G ⧸ (U₀ : Subgroup G)) hn
        (invLayer C fmC U₀ w)]
  refine congrArg
    (fun z => spanToZmultiples (zmodQZ (G := G ⧸ (U₀ : Subgroup G)) z)) ?_
  exact cyclicTargetAddEquivZMod_invLayer_eq_invTop fmC U₀ hn c hc hC hγ w

/-- The two presentations of the canonical map `ℚ ⧸ span ℤ {1} → ℚ/ℤ` agree:
`spanToZmultiples` (into `QModZ`) and `qModAddCircleEquiv` (into `AddCircle (1 : ℚ)`,
which is `QModZ` by definition).  The propositional interface between the two codomain
readings (consumers rewrite with it instead of unfolding `qModAddCircleEquiv`/`qmodHom`;
moved here from `FiniteLayerDegOneCharCoord`, where it was private). -/
theorem spanToZmultiples_eq_qModAddCircleEquiv (q : ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) :
    spanToZmultiples q = (TateCohomology.qModAddCircleEquiv q : QModZ) := by
  induction q using Submodule.Quotient.induction_on with
  | _ q =>
    rw [spanToZmultiples, Submodule.liftQ_apply, TateCohomology.qModAddCircleEquiv,
      LinearEquiv.coe_ofLinearMap, Submodule.liftQ_apply, AddMonoidHom.coe_toIntLinearMap,
      AddMonoidHom.coe_toIntLinearMap, ClassFieldTheory.qmodHom]

end TateCohomology
