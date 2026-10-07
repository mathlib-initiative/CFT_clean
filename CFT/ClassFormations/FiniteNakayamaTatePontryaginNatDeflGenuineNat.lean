/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuine
import CFT.ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuineRecon
import CFT.ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuineCup

/-!
# Genuine-fine-module change-of-quotient deflation naturality of the finite heart

This module supplies the **naturality theorem** requested by task
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-5`: the finite two-group
Nakayama–Tate Pontryagin naturality that deflates the **genuine fine class module**
`D` directly, `nakayamaTatePontryaginEquiv_deflationGenuine_naturality`.

**Why the genuine version (recap).**  Every landed nonpos deflation tool
(`nakayamaTatePontryaginEquiv_deflation_naturality`,
`nakayamaTatePontryaginEquiv_deflMor_naturality`,
`FiniteNakayamaTatePontryaginNatDefl.lean` / `DeflationForwardMorphismNTNat.lean`)
deflates the coefficient `Rep.res π ((Rep.ihom A).obj C)` — the COARSE module `C`
pulled back to `Γ'`, whose input lives in the strict subobject
`ihom(res π A, res q̄ C^W) ⊊ ihom(res π A, C^V)` (the `image(ψ)` cap that
machine-refuted the transposed chain, task `-3-3-4-2`, `Q8`).  The primitive here
instead deflates the genuine fine module `D` — its input is all of
`ihom(res π A, D)`, no cap — matching the native profinite transition the parent
glue `-3-3` conjugates (parent Finding B: the assembled square is TRUE off
`image(ψ)`).

## The machine-checked reduction landed here

The glue reduction of `nakayamaTatePontryaginEquiv_deflation_naturality`
(`FiniteNakayamaTatePontryaginNatDefl.lean`) is **generic and copyable** — it moves
`PontryaginDual.map` across `characterModulePontryaginDualEquiv` and unfolds both NT
Pontryagin equivalences through the definitional factorisation
`characterModulePontryaginDualEquiv ∘ (ofAdd ∘ nakayamaTateDualIso)`, then reduces to
a `CharacterModule`-level content lemma and finally to a `zmodQZ`/cup content lemma
by `nakayamaTateDualIso_toAddEquiv_apply` on both sides.  This module runs that exact
reduction with the `Γ'`-side heart at the **genuine** `D` (input `x` DIRECTLY, no
`φ_*` wrap — contrast `DeflationForwardMorphismNTNat.lean`) and the genuine Hom-side
deflation `finiteHeartHomDeflationGenuineMul`.

The reduction is verified by `lake build`; the single remaining obligation is the
finite `zmodQZ`/cup–`invTop` content
`nakayamaTateDualIso_deflationGenuine_zmodQZ_content`, deferred to
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-5-2`, which itself reduces to the
genuine-fine-module deflation cup projection
`nakayamaPairing_deflGenuine_eq`
(`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-5-1`) composed with the
fundamental-class corestriction relation for `D ↝ C` in degree `2`.

**The `hgamma` degree-2 relation is an EXPLICIT hypothesis (mandatory).**  Exactly as
`DeflationForwardMorphismNTNat.lean`, `invTop_inf_eq`, and `invTop_infMor_eq` do, every
theorem in this chain carries the degree-2 fundamental-class inflation relation
`inf(transport ψ γ_C) = #ker π · γ_D` as an explicit hypothesis `hgamma`.  This is
**not** optional: the relation is provably FALSE as a `∀`-statement over the genuine
fundamental cocycle `cD` (refutation `class-formations-…-3-3-5-3`, verified on the
concrete model `ℤ/8 ↠ ℤ/4`, `C = D = ℤ`, `a = 3`: `2·γ_D^can ≠ 6·γ_D^can` in `ℤ/8`,
i.e. invariant `1/4 ≠ 3/4`).  The reason is that uniqueness of the fundamental class
(`hδ`) pins `γ_D` only up to a UNIT, never the inflation multiplicity, so it is NOT
derivable from `hγ`, `hδ`, `ψ` alone.  The true, canonical source of the relation is
the reciprocity/formation-module layer (`tateSurjInflation_fixedIncl_inflGammaRel`,
`ReciprocitySurjInflGamma.lean`), which a downstream consumer supplies from concrete
class-formation data.  Carrying the relation openly in the signature — never hidden as
a `sorry`-backed "derivation" — keeps every statement in the chain honest.

Source anchors: `blueprint.tex cf:nakayama-tate-profinite` (dual form),
`cf:inv-map` (ii), `foundations:inf-res` (Prop. 1.29), `tn:nakayama-tate` (dual form).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open CFT.Foundations CFT.TateNakayama CFT.FiniteReciprocity CFT.ProfiniteCohomology

namespace CFT.ClassFormations

universe u

-- FACT-1 (finite-refactor): canonical enumeration file-wide; binders generalized.
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
private noncomputable local instance instFintypeOfFiniteNatDeflGenuineNat
    (α : Type*) [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

variable (C : Rep ℤ Γ) (c : cocycles₂ C)

/-! ## The genuine-fine `invTop` inflation compatibility (strictly-smaller obligation) -/

set_option linter.unusedDecidableInType false in
omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Genuine-fine degree-`2` fundamental-class inflation relation** (`cf:inv-map`
(ii), the crux of `invTopGenuine_deflInfl_eq`).  For a surjection `π : Γ' ↠ Γ`, a
class module `C` on `Γ` with fundamental class `γ_C = tateClassOfCocycle C c`, a
genuine class module `D` on `Γ'` with fundamental class `γ_D = tateClassOfCocycle D
cD`, and the C-level identification `ψ : Rep.res (kerQuotEquiv π hπ) C ≅ Rep.quotientToInvariants D
π.ker`, the composite `inf ∘ transport ψ` carries `γ_C` to `#ker π • γ_D`:

  `inf(transport ψ γ_C) = #ker π • γ_D`   (in `Ĥ²(Γ', D)`).

This is the genuine-descent form of the fundamental-class inflation relation
`eq:finrec-infl-gamma` (`inf(γ) = [K:U]·γ` = `#ker • γ`), whose concrete reciprocity
model is `tateSurjInflation_fixedIncl_inflGammaRel` (`ReciprocitySurjInflGamma.lean`).

**Carried as the explicit hypothesis `hgamma` — NOT derivable.**  The relation is
carried here (and threaded through the whole chain) as an explicit hypothesis
`hgamma`, mirroring the non-genuine siblings `invTop_inf_eq` / `invTop_infMor_eq`
verbatim; the proof is `exact hgamma`.  It is *provably false* to attempt deriving it
from `hγ`, `hδ`, `ψ` alone: the LHS `inf(transport ψ γ_C)` never mentions `cD`, while
the RHS `#ker π • γ_D` does, and `hδ` pins `γ_D` only up to a UNIT, not the inflation
multiplicity (refutation `class-formations-…-3-3-5-3`: on `ℤ/8 ↠ ℤ/4`, `C = D = ℤ`,
`a = 3`, one gets `2·γ_D^can ≠ 6·γ_D^can` in `ℤ/8`, i.e. invariant `1/4 ≠ 3/4`).  A
downstream consumer supplies `hgamma` from the concrete class-formation reciprocity
layer (`tateSurjInflation_fixedIncl_inflGammaRel`), the true canonical source of
`inf(γ_C) = #ker · γ_D` for the CANONICAL (inflation-compatible) fundamental class.

**Isolated by machine-checked reduction.**  `invTopGenuine_deflInfl_eq`'s cyclicity
reduction, the `invTop_tateClass` normalisation, the integer/nat-cast rewriting and
the `#Γ' = #Γ · #ker π` cancellation are all discharged (verified by `lake build`)
against this relation, exactly as `invTop_inf_eq`/`invTop_infMor_eq` are discharged
against their explicit `hgamma` hypotheses. -/
-- blueprint.tex cf:inv-map (ii) / eq:finrec-infl-gamma — genuine-fine fundamental-class relation
theorem tateInflation_transport_gammaRel (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (D : Rep ℤ Γ') (cD : cocycles₂ D)
    (hD : IsClassModule D)
    (hδ : IsFundamentalClass D (tateClassOfCocycle D cD))
    (ψ : Rep.res (kerQuotEquiv π hπ).toMonoidHom C ≅ Rep.quotientToInvariants D π.ker)
    (hgamma : (RelativeInflation.tateInflation π.ker D 2).hom
        ((Foundations.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) ψ 2).hom
          (tateClassOfCocycle C c))
      = (Nat.card ↥π.ker) • tateClassOfCocycle D cD) :
    (RelativeInflation.tateInflation π.ker D 2).hom
        ((Foundations.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) ψ 2).hom
          (tateClassOfCocycle C c))
      = (Nat.card ↥π.ker) • tateClassOfCocycle D cD := by
  -- `hC`, `hγ`, `hD`, `hδ` are kept for `port-source`'s signature (rule 5); the relation is
  -- `hgamma`.
  have _ := hC
  have _ := hγ
  have _ := hD
  have _ := hδ
  exact hgamma

/-- **Genuine-fine invariant-map inflation compatibility at degree `2`**
(`cf:inv-map` (ii) / `eq:finrec-infl-gamma`, genuine descent form; the genuine-`D`
analogue of `invTop_inf_eq` / `invTop_infMor_eq`).  For a surjection `π : Γ' ↠ Γ`, a
class module `C` on `Γ` (cocycle `c`), a genuine class module `D` on `Γ'` (cocycle
`cD`), and the C-level identification
`ψ : Rep.res (kerQuotEquiv π hπ) C ≅ Rep.quotientToInvariants D
π.ker`, the composite degree-`2` transfer

  `Ĥ²(Γ, C) --transport ψ--> Ĥ²(Γ'⧸π.ker, D^π.ker) --inf--> Ĥ²(Γ', D)`

intertwines the two whole-group invariant maps `invTop`, read as `ℚ/ℤ`-valued
invariants via `zmodQZ`:

  `zmodQZ_{Γ'}(invTop_D(inf(transport ψ x))) = zmodQZ_{Γ}(invTop_C x)`.

`invTop` is applied ONLY at the genuine class modules `C` and `D` — never at the
non-class middle.  Exactly as `invTop_inf_eq`/`invTop_infMor_eq`, the degree-`2`
fundamental-class relation `inf(transport ψ γ_C) = #ker π • γ_D` is carried as the
EXPLICIT hypothesis `hgamma` (via `tateInflation_transport_gammaRel`).  It is *not*
derivable from `hγ`, `hδ`, `ψ` — `hδ` pins `γ_D` only up to a unit, so the
∀-statement over `cD` is false (refutation `class-formations-…-3-3-5-3`).  The
canonical source of the relation is the reciprocity model
`tateSurjInflation_fixedIncl_inflGammaRel` (`ReciprocitySurjInflGamma.lean`).  The
`#ker π` then cancels against the `zmodQZ` normalisation change `#Γ' = #Γ · #ker π`
exactly as in `invTop_inf_eq`.

**Discharged by machine-checked reduction.**  The cyclicity reduction, the
`invTop_tateClass` normalisation, the integer/nat-cast rewriting, and the
`#Γ' = #Γ · #ker π` cancellation are all completed here and verified by `lake build`,
consuming the explicit relation hypothesis `hgamma`. -/
-- blueprint.tex cf:inv-map (ii) / eq:finrec-infl-gamma — genuine-fine invTop inflation compat
theorem invTopGenuine_deflInfl_eq (π : Γ' →* Γ) (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (D : Rep ℤ Γ') (cD : cocycles₂ D)
    (hD : IsClassModule D)
    (hδ : IsFundamentalClass D (tateClassOfCocycle D cD))
    (ψ : Rep.res (kerQuotEquiv π hπ).toMonoidHom C ≅ Rep.quotientToInvariants D π.ker)
    (hgamma : (RelativeInflation.tateInflation π.ker D 2).hom
        ((Foundations.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) ψ 2).hom
          (tateClassOfCocycle C c))
      = (Nat.card ↥π.ker) • tateClassOfCocycle D cD)
    (x : ↥(tateCohomology C 2)) :
    zmodQZ (G := Γ')
        (invTop D cD hD hδ
          ((RelativeInflation.tateInflation π.ker D 2).hom
            ((Foundations.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) ψ 2).hom
              x)))
      = zmodQZ (G := Γ) (invTop C c hC hγ x) := by
  classical
  -- **Cyclicity reduction.**  `γ_C = tateClassOfCocycle C c` generates `Ĥ²(Γ,C)`
  -- (`hγ`), so `x = m • γ_C`; every map below is additive, so both sides reduce
  -- to the base case `x = γ_C`.
  have hx : x ∈ AddSubgroup.zmultiples (tateClassOfCocycle C c) := by
    rw [hγ]; exact AddSubgroup.mem_top x
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  rw [← hm]
  -- LHS: `inf(transport(m•γ_C)) = m • inf(transport γ_C) = m • (#ker • γ_D)`
  -- (`tateInflation_transport_gammaRel`), then `invTop_D(γ_D) = 1`.
  -- RHS: `invTop_C(γ_C) = 1`.
  rw [map_zsmul (Foundations.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) ψ 2).hom.hom,
    map_zsmul (RelativeInflation.tateInflation π.ker D 2).hom,
    tateInflation_transport_gammaRel C c π hπ hC hγ D cD hD hδ ψ hgamma,
    map_zsmul (invTop D cD hD hδ), map_nsmul (invTop D cD hD hδ),
    invTop_tateClass D cD hD hδ,
    map_zsmul (invTop C c hC hγ), invTop_tateClass C c hC hγ]
  -- Both invariants are now integer/nat multiples of `1`; rewrite as integer casts.
  have eL : (m • ((Nat.card ↥π.ker) • (1 : ZMod (Nat.card Γ'))))
      = (((m * (Nat.card ↥π.ker : ℤ)) : ℤ) : ZMod (Nat.card Γ')) := by
    rw [zsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have eR : (m • (1 : ZMod (Nat.card Γ))) = ((m : ℤ) : ZMod (Nat.card Γ)) := by
    rw [zsmul_eq_mul, mul_one]
  rw [eL, eR, zmodQZ_intCast, zmodQZ_intCast]
  -- Reduce to the rational identity `(m·#ker)/#Γ' = m/#Γ`, using `#Γ' = #Γ · #ker`.
  congr 1
  have hker : (Nat.card ↥π.ker : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ↥π.ker)).ne'
  have hΓ : (Nat.card Γ : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Γ)).ne'
  have hcard : (Nat.card Γ' : ℚ) = (Nat.card Γ : ℚ) * (Nat.card ↥π.ker : ℚ) := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    rw [Nat.card_congr (kerQuotEquiv π hπ).toEquiv] at h
    exact_mod_cast h
  rw [hcard]
  push_cast
  field_simp

/-! ## The `zmodQZ`/cup–`invTop` content of the genuine deflation naturality (deferred) -/

/-- **`zmodQZ`-level cup/invariant-map content of the genuine-fine deflation
naturality** (strictly-smaller obligation isolated by the machine-checked reduction
of `nakayamaTateDualIso_deflationGenuine_naturality`).  After the character-value
unfolding `nakayamaTateDualIso_toAddEquiv_apply` on both sides and stripping the
injective `qModAddCircleEquiv` bookkeeping, the naturality square reduces to this pure
statement about the Nakayama cup pairing and the invariant map `invTop`, read as
`ℚ/ℤ`-valued invariants via `zmodQZ`:

  `zmodQZ_{Γ}(invTop_{Γ,C}(defl_genuine α ∪_{Γ} y))`
    `= zmodQZ_{Γ'}(invTop_{Γ',D}(α ∪_{Γ'} inflation y))`,

where `defl_genuine α = Multiplicative.toAdd (finiteHeartHomDeflationGenuineMul π hπ A
D C φ i hi x)` is the honest genuine-fine deflation of `α = toAdd x` (input all of
`ihom(res π A, D)`, no `image(ψ)` cap) and `inflation y = finiteHeartAInflation π A i
hi (y)`.  All reference to `nakayamaTatePontryaginEquiv`, `CharacterModule`, and the
codomain identifications has been discharged by the reduction below; the remaining
content is exactly (a) the genuine-fine-module deflation cup projection
`nakayamaPairing_deflGenuine_eq` (task `…-3-3-5-1`) and (b) the degree-`2`
fundamental-class relation between the CANONICAL fundamental classes of `C` and `D`,
carried as the EXPLICIT hypothesis `hgamma` (`inf(transport ψ γ_C) = #ker π • γ_D`),
exactly as `invTop_inf_eq` / `invTop_infMor_eq` do — it is *not* derivable from `hγ`,
`hδ`, `ψ` (refutation `class-formations-…-3-3-5-3`), its canonical source being the
reciprocity model `tateSurjInflation_fixedIncl_inflGammaRel`.

Machine-checked here as glue from `nakayamaPairing_deflGenuine_eq` and
`invTopGenuine_deflInfl_eq` (the latter consuming `hgamma`). -/
-- blueprint.tex cf:nakayama-tate-profinite (dual form) + cf:inv-map (ii) — cup/invTop content
theorem nakayamaTateDualIso_deflationGenuine_zmodQZ_content (π : Γ' →* Γ)
    (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (D : Rep ℤ Γ') (cD : cocycles₂ D)
    (hD : IsClassModule D)
    (hδ : IsFundamentalClass D (tateClassOfCocycle D cD))
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (φ : Rep.res (kerQuotEquiv π hπ).toMonoidHom ((Rep.ihom A).obj C)
        ≅ Rep.quotientToInvariants ((Rep.ihom (Rep.res π A)).obj D) π.ker)
    (ψ : Rep.res (kerQuotEquiv π hπ).toMonoidHom C ≅ Rep.quotientToInvariants D π.ker)
    (hφψ : φ = genuinePhiOfPsi π hπ A D C ψ)
    (hgamma : (RelativeInflation.tateInflation π.ker D 2).hom
        ((Foundations.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) ψ 2).hom
          (tateClassOfCocycle C c))
      = (Nat.card ↥π.ker) • tateClassOfCocycle D cD)
    (i : ℤ) (hi : i ≤ 0)
    (x : Multiplicative ↥(tateCohomology
        ((Rep.ihom (Rep.res π A)).obj D) i))
    (y : ↥(tateCohomology A (2 - i))) :
    zmodQZ (G := Γ) (invTop C c hC hγ
        ((eqToHom (show tateCohomology C (i + (2 - i)) =
            tateCohomology C 2 from by norm_num)).hom
          ((nakayamaPairing C A i).hom
            (Multiplicative.toAdd (finiteHeartHomDeflationGenuineMul π hπ A D C φ i hi x)
              ⊗ₜ[ℤ] y))))
      = zmodQZ (G := Γ') (invTop D cD hD hδ
        ((eqToHom (show tateCohomology D (i + (2 - i)) =
            tateCohomology D 2 from by norm_num)).hom
          ((nakayamaPairing D (Rep.res π A) i).hom
            (Multiplicative.toAdd x ⊗ₜ[ℤ]
              (finiteHeartAInflation π A i hi).hom.toAddMonoidHom y)))) := by
  classical
  -- **Machine-checked reduction.**  (1) The genuine-fine deflation cup projection
  -- `nakayamaPairing_deflGenuine_eq` moves the genuine deflation outside the pairing:
  -- it identifies the RHS inner class `nakayamaPairing D (res π A) i (x ⊗ inf y)` with
  -- `inf (transport ψ (nakayamaPairing C A i (defl x ⊗ y)))`.  This discharges the
  -- cup/tensor content, leaving a pure invariant-map obligation general in the class.
  -- (2) The genuine invTop inflation compatibility `invTopGenuine_deflInfl_eq` closes
  -- that residual — it consumes the explicit degree-2 fundamental-class relation `hgamma`.
  -- We compose in term mode (`Eq.trans`/`congrArg`) to avoid a heavy `rw` unification.
  set PC :=
    (eqToHom (show tateCohomology C (i + (2 - i)) =
        tateCohomology C 2 from by norm_num)).hom
      ((nakayamaPairing C A i).hom
        (Multiplicative.toAdd (finiteHeartHomDeflationGenuineMul π hπ A D C φ i hi x)
          ⊗ₜ[ℤ] y)) with hPC
  have hcup := nakayamaPairing_deflGenuine_eq π hπ A D C ψ φ hφψ i hi x y
  rw [← hPC] at hcup
  have hinv := invTopGenuine_deflInfl_eq C c π hπ hC hγ D cD hD hδ ψ hgamma PC
  exact hinv.symm.trans
    (congrArg (fun z => zmodQZ (G := Γ') (invTop D cD hD hδ z)) hcup)

/-! ## The `CharacterModule`-level content lemma (proven via reduction) -/

set_option backward.isDefEq.respectTransparency.types false in
/-- **CharacterModule-level genuine-fine deflation naturality of `nakayamaTateDualIso`**
(mathematical content of the deliverable, stripped of all Pontryagin-dual
bookkeeping).  The `CharacterModule`-form NT duality iso for `(C, c)` over `Γ`
precomposed with the genuine Hom-side deflation `finiteHeartHomDeflationGenuineMul`
equals the one for `(D, cD)` over `Γ'` (applied to `x` DIRECTLY — no forward
morphism) composed with the A-side inflation `finiteHeartAInflation`:

  `D_{Γ,C} (defl_genuine α) = (D_{Γ',D} α).comp (inflation)`.

Machine-checked via the character-value lemma `nakayamaTateDualIso_toAddEquiv_apply`
on both sides plus the injective-`qModAddCircleEquiv` strip of the residual
`zmodQZ`/cup content `nakayamaTateDualIso_deflationGenuine_zmodQZ_content`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual form) + cf:inv-map (ii) — genuine content lemma
theorem nakayamaTateDualIso_deflationGenuine_naturality (π : Γ' →* Γ)
    (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (D : Rep ℤ Γ') (cD : cocycles₂ D)
    (hD : IsClassModule D)
    (hδ : IsFundamentalClass D (tateClassOfCocycle D cD))
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (φ : Rep.res (kerQuotEquiv π hπ).toMonoidHom ((Rep.ihom A).obj C)
        ≅ Rep.quotientToInvariants ((Rep.ihom (Rep.res π A)).obj D) π.ker)
    (ψ : Rep.res (kerQuotEquiv π hπ).toMonoidHom C ≅ Rep.quotientToInvariants D π.ker)
    (hφψ : φ = genuinePhiOfPsi π hπ A D C ψ)
    (hgamma : (RelativeInflation.tateInflation π.ker D 2).hom
        ((Foundations.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) ψ 2).hom
          (tateClassOfCocycle C c))
      = (Nat.card ↥π.ker) • tateClassOfCocycle D cD)
    (i : ℤ) (hi : i ≤ 0)
    (x : Multiplicative ↥(tateCohomology
        ((Rep.ihom (Rep.res π A)).obj D) i)) :
    (nakayamaTateDualIso C c hC hγ A i).toLinearEquiv.toAddEquiv
        (Multiplicative.toAdd (finiteHeartHomDeflationGenuineMul π hπ A D C φ i hi x))
      = ((nakayamaTateDualIso D cD hD hδ (Rep.res π A) i).toLinearEquiv.toAddEquiv
          (Multiplicative.toAdd x)).comp
          (finiteHeartAInflation π A i hi).hom.toAddMonoidHom := by
  classical
  refine AddMonoidHom.ext fun y => ?_
  rw [AddMonoidHom.comp_apply]
  have hL := nakayamaTateDualIso_toAddEquiv_apply C c hC hγ A i
    (Multiplicative.toAdd (finiteHeartHomDeflationGenuineMul π hπ A D C φ i hi x)) y
  have hR := nakayamaTateDualIso_toAddEquiv_apply D cD hD hδ (Rep.res π A) i
    (Multiplicative.toAdd x)
    ((finiteHeartAInflation π A i hi).hom.toAddMonoidHom y)
  exact hL.trans ((congrArg qModAddCircleEquiv
    (nakayamaTateDualIso_deflationGenuine_zmodQZ_content C c π hπ hC hγ D cD hD hδ A φ
      ψ hφψ hgamma i hi x y)).trans hR.symm)

/-! ## The main deliverable (proven via reduction) -/

/-- **Genuine-fine-module change-of-quotient deflation naturality of the finite
heart** (`tn:nakayama-tate` dual form, `i ≤ 0`; the honest primitive that escapes the
`image(ψ)` cap).  For a surjection `π : Γ' ↠ Γ`, `i ≤ 0`, a class module `C` on `Γ`
(with fundamental cocycle `c`), a **genuine** class module `D` on `Γ'` (with
fundamental cocycle `cD`), a `ℤ`-free f.g. `A` on `Γ` (inflated to `Rep.res π A`), and
the class-formation coefficient descent
`φ : Rep.res (kerQuotEquiv π hπ) (ihom(A, C)) ≅ Rep.quotientToInvariants (ihom(res π A, D)) π.ker`,
the
finite Nakayama–Tate Pontryagin heart equivalences intertwine

  `nakayamaTatePontryaginEquiv_{Γ,C} ∘ finiteHeartHomDeflationGenuineMul`
    `= PontryaginDual.map (finiteHeartAInflationCMH) ∘ nakayamaTatePontryaginEquiv_{Γ',D}`.

The `Γ'`-side heart equiv is applied at the GENUINE `D` with input `x` DIRECTLY (no
forward morphism `res π C → D`, which does not exist for a genuine class module), so
the input ranges over ALL of `ihom(res π A, D)` — this is precisely the primitive that
escapes the `image(ψ)` cap (parent `-3-3` Finding B).  Proven as glue from
`nakayamaTateDualIso_deflationGenuine_naturality`. -/
-- blueprint.tex cf:nakayama-tate-profinite (dual form) + cf:inv-map (ii) + foundations:inf-res
theorem nakayamaTatePontryaginEquiv_deflationGenuine_naturality (π : Γ' →* Γ)
    (hπ : Function.Surjective π)
    (hC : IsClassModule C)
    (hγ : IsFundamentalClass C (tateClassOfCocycle C c))
    (D : Rep ℤ Γ') (cD : cocycles₂ D)
    (hD : IsClassModule D)
    (hδ : IsFundamentalClass D (tateClassOfCocycle D cD))
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (φ : Rep.res (kerQuotEquiv π hπ).toMonoidHom ((Rep.ihom A).obj C)
        ≅ Rep.quotientToInvariants ((Rep.ihom (Rep.res π A)).obj D) π.ker)
    (ψ : Rep.res (kerQuotEquiv π hπ).toMonoidHom C ≅ Rep.quotientToInvariants D π.ker)
    (hφψ : φ = genuinePhiOfPsi π hπ A D C ψ)
    (hgamma : (RelativeInflation.tateInflation π.ker D 2).hom
        ((Foundations.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) ψ 2).hom
          (tateClassOfCocycle C c))
      = (Nat.card ↥π.ker) • tateClassOfCocycle D cD)
    (i : ℤ) (hi : i ≤ 0)
    (x : Multiplicative ↥(tateCohomology
        ((Rep.ihom (Rep.res π A)).obj D) i)) :
    nakayamaTatePontryaginEquiv C c hC hγ A i
        (finiteHeartHomDeflationGenuineMul π hπ A D C φ i hi x)
      = PontryaginDual.map (finiteHeartAInflationCMH π A i hi)
          (nakayamaTatePontryaginEquiv D cD hD hδ (Rep.res π A) i x) := by
  classical
  have hfin : Finite ↥(tateCohomology A (2 - i)) :=
    (tn_nakayama_tate_finite C c hC hγ A i).2
  have hfin' : Finite ↥(tateCohomology (Rep.res π A) (2 - i)) :=
    (tn_nakayama_tate_finite D cD hD hδ (Rep.res π A) i).2
  set g : ↥(tateCohomology A (2 - i)) →+
      ↥(tateCohomology (Rep.res π A) (2 - i)) :=
    (finiteHeartAInflation π A i hi).hom.toAddMonoidHom with hg
  rw [show nakayamaTatePontryaginEquiv C c hC hγ A i
        (finiteHeartHomDeflationGenuineMul π hπ A D C φ i hi x)
      = characterModulePontryaginDualEquiv _
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso C c hC hγ A i).toLinearEquiv.toAddEquiv
              (Multiplicative.toAdd
                (finiteHeartHomDeflationGenuineMul π hπ A D C φ i hi x)))) from rfl,
    show nakayamaTatePontryaginEquiv D cD hD hδ (Rep.res π A) i x
      = characterModulePontryaginDualEquiv _
          (Multiplicative.ofAdd
            ((nakayamaTateDualIso D cD hD hδ (Rep.res π A) i).toLinearEquiv.toAddEquiv
              (Multiplicative.toAdd x))) from rfl]
  rw [show finiteHeartAInflationCMH π A i hi = multiplicativeCtsHom g by
    apply ContinuousMonoidHom.ext; intro _; rfl]
  rw [← characterModulePontryaginDualEquiv_naturality g
    ((nakayamaTateDualIso D cD hD hδ (Rep.res π A) i).toLinearEquiv.toAddEquiv
      (Multiplicative.toAdd x))]
  exact congrArg (characterModulePontryaginDualEquiv _)
    (congrArg Multiplicative.ofAdd
      (nakayamaTateDualIso_deflationGenuine_naturality C c π hπ hC hγ D cD hD hδ A φ
        ψ hφψ hgamma i hi x))

end CFT.ClassFormations
