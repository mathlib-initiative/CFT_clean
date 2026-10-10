/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.FiniteNakayamaTatePontryaginNatDeflGenuineRecon

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.RelativeInflation

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DeflationCupProjectionGenuineDecoupledRange


/-!
# Genuine-fine-module deflation cup-projection formula (finite Tate cup projection)

This module states the **genuine-fine-module analogue of `nakayamaPairing_defl_eq`**
(`CFT/ClassFormations/FiniteNakayamaTatePontryaginNatDefl.lean`), requested by task
`class-formations-8-1-1-1-2-1-3-1-2-2-1-1-3-3-5-1` and its statements child `-1-2`.

Fix a surjection `π : Γ' ↠ Γ` of finite groups, a `ℤ`-free f.g. `A` on `Γ`
(inflated to `Rep.res π A`), a **genuine** fine class module `D` on `Γ'`, and a
class module `C` on `Γ`.  The genuine Hom-side deflation
`finiteHeartHomDeflationGenuineMul π hπ A D C φ i hi`
(`FiniteNakayamaTatePontryaginNatDeflGenuine.lean`) deflates `D` **directly** (input
all of `ihom(res π A, D)`, no `image(ψ)` cap), transported back to `Γ` along the
compatible pair `(kerQuotEquiv π hπ, φ)`.

Unlike the `res π C` model — where the deflated coefficient is `res π C` (the *same*
coefficient pulled back), so the left-hand inflation into `Ĥ²(Γ', res π C)` is a
single `tateSurjInflation π C 2` — here `C` and `D` are **different** coefficients.
The statement therefore carries BOTH:

* the ihom-level descent `φ` (the free parameter of `finiteHeartHomDeflationGenuineMul`),
  and
* the **C-level identification** `ψ : Rep.res (kerQuotEquiv π hπ) C ≅
  Rep.quotientToInvariants D π.ker`,

together with the **compatibility hypothesis** `hφψ : φ = genuinePhiOfPsi π hπ A D C ψ`
(the `φ_of_ψ` from child `-1-1`).  Without `hφψ` the identity is FALSE: `ψ` is separate
data from `φ` and for an *arbitrary* `φ` the LHS varies while the RHS is fixed (see the
`-3-3-5-1` notes CRUX).  The identity holds exactly when `φ` is the ihom-lift of `ψ`.

The left-hand transfer to `Ĥ²(Γ', D)` factors as: the C-side → `D^π.ker`-side
transport `tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) ψ 2` followed by the
genuine-fine inflation `RelativeInflation.tateInflation π.ker D 2 : Ĥ²(Γ'⧸π.ker, D^π.ker)
⟶ Ĥ²(Γ', D)` (whose source coefficient `RelativeInflation.fixedRep π.ker D =
D.quotientToInvariants π.ker` is DEFEQ to `Rep.quotientToInvariants D π.ker`).

This is the transpose of the blueprint deflation–cup identity `eq:finrec-infl-cup`
(`ClassFieldTheory.infl_cup`) at the genuine coefficient — a PURE finite two-group
Tate cup projection, NO cofinal/profinite content.  The proof is deferred to child
`-1-3` (which must consume the generalized `infl_cup` at the Hom bidegree `(i, 2 - i)`).

## Main statements

* `nakayamaPairing_deflGenuine_eq` — the faithful genuine-fine-module deflation
  cup-projection formula (proof deferred to child `-1-3`).

## Note for the consumer (`-3-3-5-2`)

The `zmodQZ` content lemma `nakayamaTateDualIso_deflationGenuine_zmodQZ_content`
(`FiniteNakayamaTatePontryaginNatDeflGenuineNat.lean`) currently carries ONLY `φ`.
When it consumes THIS lemma it must ALSO supply `ψ` and discharge `hφψ` from its
class-formation datum (both `φ` and `ψ` descend from the single iso
`Rep.quotientToInvariants D π.ker ≅ C`).

Source anchors: `blueprint.tex tn:nakayama-tate` (dual form), `eq:finrec-infl-cup`,
`foundations:inf-res` (Prop. 1.29), `cf:inv-map` (ii).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology
open TateCohomology TateCohomology ClassFieldTheory ContinuousCohomology

namespace ClassFieldTheory

-- FACT-1 (finite-refactor): canonical enumeration file-wide; binders generalized.
-- A named private local instance replaces port-source's file-level
-- `attribute [local instance] Fintype.ofFinite` (PORT_STANDARD rule 1).
noncomputable local instance instFintypeOfFiniteFNTPNatDeflGenuineCup (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

variable {Γ' Γ : Type} [Group Γ'] [Group Γ] [Finite Γ'] [Finite Γ]
  [DecidableEq Γ'] [DecidableEq Γ]

/-! ## Genuine-fine deflation cup-pairing projection formula -/

omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Degree-cast bridge** for the genuine deflation–cup leaf identity.  The
decoupled genuine engine (via the coupled bridge `deflCupGenuineAt'_coupled`)
delivers the identity with the output degree written as the *natural-number*
`(i + (2 - i)).toNat` (baked into `RelativeInflation.tateInflation`,
`tateCohomologyIsoOfCompatiblePair`, and the two `eqToHom` degree relabels),
whereas the finite-heart consumer `nakayamaPairing_deflGenuine_eq` states the
target degree as the literal `2`.  The two are equal (`i + (2 - i) = 2`), but the
degree occurs under `eqToHom` proof terms, so the rewrite cannot be performed by
`simp`/`rw` (motive not type correct).  Instead we quantify the degree as a
*free* natural number `n`, take the degree relabels `h1`, `h2` as hypotheses, and
discharge the cast by `subst`ing `n = 2` — after which both sides coincide
definitionally (`((2 : ℕ) : ℤ) = (2 : ℤ)`). -/
private theorem nakayamaPairing_deflGenuine_eq_degcast
    (π : Γ' →* Γ) (hπ : Function.Surjective π) [Finite (Γ' ⧸ π.ker)]
    (D : Rep ℤ Γ') (C : Rep ℤ Γ)
    (ψ : Rep.res (kerQuotEquiv π hπ).toMonoidHom C ≅ Rep.quotientToInvariants D π.ker)
    (i : ℤ) (n : ℕ) [NeZero n] (hn : n = 2)
    (h1 : tateCohomology C (i + (2 - i))
        = tateCohomology C (n : ℤ))
    (h2 : tateCohomology D (i + (2 - i))
        = tateCohomology D (n : ℤ))
    (u : ↥(tateCohomology C (i + (2 - i))))
    (v : ↥(tateCohomology D (i + (2 - i))))
    (hcup :
      (RelativeInflation.tateInflation π.ker D n).hom
          ((TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) ψ
              (n : ℤ)).hom ((eqToHom h1).hom u))
        = (eqToHom h2).hom v) :
    (RelativeInflation.tateInflation π.ker D 2).hom
        ((TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) ψ 2).hom
          ((eqToHom (show tateCohomology C (i + (2 - i)) =
              tateCohomology C 2 from by norm_num)).hom u))
      = (eqToHom (show tateCohomology D (i + (2 - i)) =
            tateCohomology D 2 from by norm_num)).hom v := by
  subst hn
  exact hcup

omit [DecidableEq Γ'] [DecidableEq Γ] in
/-- **Genuine-fine-module deflation cup-pairing projection formula**
(`tn:nakayama-tate` dual form; the genuine-fine analogue of `nakayamaPairing_defl_eq`,
`FiniteNakayamaTatePontryaginNatDefl.lean`).

For a surjection `π : Γ' ↠ Γ` of finite groups, a `ℤ`-free f.g. `A` on `Γ`, a genuine
fine class module `D` on `Γ'`, a class module `C` on `Γ`, the C-level identification
`ψ : Rep.res (kerQuotEquiv π hπ) C ≅ Rep.quotientToInvariants D π.ker`, the ihom-level
descent `φ`, and the compatibility `hφψ : φ = genuinePhiOfPsi π hπ A D C ψ` (which makes the
identity TRUE — for an arbitrary `φ` the LHS varies while the RHS is fixed): pairing the genuine
Hom-side deflation `defl α = toAdd (finiteHeartHomDeflationGenuineMul π hπ A D C φ i hi
x)` against `y ∈ Ĥ²⁻ⁱ(Γ, A)` over `Γ`, transferring the degree-`2` result to `Γ'` via
the C-side → `D^π.ker`-side transport `tateCohomologyIsoOfCompatiblePair (kerQuotEquiv
π hπ) ψ 2` followed by the genuine-fine inflation `RelativeInflation.tateInflation
π.ker D 2 : Ĥ²(Γ'⧸π.ker, D^π.ker) ⟶ Ĥ²(Γ', D)`, equals the `Γ'`-side pairing of
`α = toAdd x` against the A-side *inflation* `finiteHeartAInflation π A i hi y`, read
through the degree bookkeeping `i + (2 - i) = 2`.

Proof deferred to child `-1-3` (consumes the generalized `ClassFieldTheory.infl_cup`
at Hom bidegree `(i, 2 - i)`; see `-3-3-5-1` Finding A). -/
-- blueprint.tex tn:nakayama-tate (dual form) — genuine-fine deflation cup projection;
-- eq:finrec-infl-cup transpose
theorem nakayamaPairing_deflGenuine_eq (π : Γ' →* Γ) (hπ : Function.Surjective π)
    [Finite (Γ' ⧸ π.ker)]
    (A : Rep ℤ Γ) [Module.Free ℤ A] [Module.Finite ℤ A]
    (D : Rep ℤ Γ') (C : Rep ℤ Γ)
    (ψ : Rep.res (kerQuotEquiv π hπ).toMonoidHom C ≅ Rep.quotientToInvariants D π.ker)
    (φ : Rep.res (kerQuotEquiv π hπ).toMonoidHom ((Rep.ihom A).obj C)
        ≅ Rep.quotientToInvariants ((Rep.ihom (Rep.res π A)).obj D) π.ker)
    (hφψ : φ = genuinePhiOfPsi π hπ A D C ψ)
    (i : ℤ) (hi : i ≤ 0)
    (x : Multiplicative ↥(tateCohomology
        ((Rep.ihom (Rep.res π A)).obj D) i))
    (y : ↥(tateCohomology A (2 - i))) :
    (RelativeInflation.tateInflation π.ker D 2).hom
        ((TateCohomology.tateCohomologyIsoOfCompatiblePair (kerQuotEquiv π hπ) ψ 2).hom
          ((eqToHom (show tateCohomology C (i + (2 - i)) =
              tateCohomology C 2 from by norm_num)).hom
            ((nakayamaPairing C A i).hom
              (Multiplicative.toAdd
                  (finiteHeartHomDeflationGenuineMul π hπ A D C φ i hi x) ⊗ₜ[ℤ] y))))
      = (eqToHom (show tateCohomology D (i + (2 - i)) =
            tateCohomology D 2 from by norm_num)).hom
          ((nakayamaPairing D (Rep.res π A) i).hom
            (Multiplicative.toAdd x ⊗ₜ[ℤ]
              (finiteHeartAInflation π A i hi).hom.toAddMonoidHom y)) := by
  classical
  subst hφψ
  -- Instantiate the DIRECTLY-proved full-range decoupled genuine deflation–cup
  -- identity `deflCupGenuine'_at` at the leaf bidegree `(i, 2 - i)`, `i ≤ 0`,
  -- pushed through the coupled-instance bridge `deflCupGenuineAt'_coupled` at the
  -- coupled evaluation datum `B := ihom(res π A) D`, `Bbar := ihom A C`,
  -- `χ := genuinePhiOfPsi ψ`, `Dbar := C`, `chiD := ψ`, `phibar := evalPairing A C`,
  -- `φ' := evalPairing (res π A) D`.
  have hpred := deflCupGenuineAt'_coupled π hπ i (2 - i) hi (by omega) (by omega)
      (deflCupGenuine'_at π hπ i (2 - i) hi (by omega) (by omega))
      A C D ψ (Multiplicative.toAdd x) y
  -- The predicate delivers the identity with output degree `(i + (2 - i)).toNat`;
  -- the consumer states it at the literal `2`.  Everything else — the Nakayama
  -- pairings vs their defining Tate cups (`nakayamaPairing = tateCup … evalPairing`),
  -- the genuine deflation `Mul` layer vs the underlying `hom`, and
  -- `finiteHeartAInflation = tateSurjInflation π A (2 - i)` — is definitionally
  -- equal, so `hpred` fits the degree-`(i + (2 - i)).toNat` hypothesis of the
  -- cast bridge directly.
  have : NeZero (i + (2 - i)).toNat := ⟨by omega⟩
  exact nakayamaPairing_deflGenuine_eq_degcast π hπ D C ψ i (i + (2 - i)).toNat
    (by omega) _ _ _ _ hpred

end ClassFieldTheory
