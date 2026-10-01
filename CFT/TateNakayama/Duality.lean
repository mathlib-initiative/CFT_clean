/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.Tate
import CFT.Foundations.Tate
import CFT.Foundations.DimensionShift
import CFT.Foundations.TateConnectingReprNegSeam
import CFT.Cyclic.Periodicity


/-!
# Part 5: the two Tate–Nakayama duality pairings (`tn:duality-QZ`, `tn:duality-Z`)

For a **finite** group `G` this module *states* — statements-first, with proofs
deferred — the two duality propositions opening the Tate–Nakayama section of the
blueprint (`\cref{sec:tate-nakayama}`):

* `tn:duality-QZ` — `ℚ/ℤ`-coefficient duality;
* `tn:duality-Z` — `ℤ`-coefficient duality for a `ℤ`-free module.

## Modelling choices

* All modules are `G`-modules, i.e. `Rep ℤ G` (the blueprint's `ℤ[G]`-modules),
  matching `CFT.TateNakayama.ClassModule`.
* `ℚ/ℤ` is `CFT.Foundations.QZMod`, the trivial `G`-module
  `Rep.trivial ℤ G (ℚ ⧸ Submodule.span ℤ {(1:ℚ)})`, and `ℤ` is `Rep.trivial ℤ G ℤ`.
  We deliberately reuse `QZMod` — the ℚ/ℤ model on which the dimension-shift API
  (`foundations:dim-shift`, `CFT.Foundations.tateShiftDualIso`, stated on
  `(Rep.ihom A).obj QZMod`) is phrased — rather than Part 7's `qmodzRep`/`charDual`
  (which use `AddCircle (1:ℚ)`), so the deferred proofs `tate-nakayama-1-1/1-2`
  compose directly with dim-shift without threading the `ℤ`-linear bridge
  `CFT.Foundations.qModAddCircleEquiv : (ℚ ⧸ span ℤ {1}) ≃ₗ[ℤ] AddCircle (1:ℚ)`.
* `Hom(A, B)` is the internal hom `(Rep.ihom A).obj B` of the monoidal-closed
  category `Rep ℤ G` (conjugation action `ρ g f = B.ρ g ∘ f ∘ A.ρ g⁻¹`), exactly
  the `G`-module structure on homomorphisms (`Rep.ihom A = ihom A` for the
  `MonoidalClosed (Rep ℤ G)` instance). The evaluation pairing
  `Hom(A,B) × A → B` is `evalPairing`, obtained from the closed-category counit
  `ihom.ev` after a braiding to put `Hom(A,B)` on the left (blueprint
  `sec:tate-nakayama` intro).
* The cup-product pairing on Tate cohomology is the Tate cup product `tateCup`
  of Part 2 (`cup:tate`), specialised to `evalPairing`. Because the two degrees
  sum to `-1` (resp. `0`) the pairing lands in `Ĥ⁻¹(G, ℚ/ℤ)` (resp.
  `Ĥ⁰(G, ℤ)`), as in the blueprint displays.
* "Induces the adjoint isomorphism" is formalised by taking the categorical
  **adjoint** of the pairing — `MonoidalClosed.curry` of the (braided) pairing
  in `ModuleCat ℤ` — landing in the internal hom
  `Hom(Ĥ⁻ⁱ⁻¹(G,A), Ĥ⁻¹(G,ℚ/ℤ))` (resp. `Hom(Ĥ⁻ⁱ(G,A), Ĥ⁰(G,ℤ))`), and
  asserting it is an isomorphism (`IsIso`). This is the faithful reading of the
  blueprint's `Ĥⁱ(G,Aᵛ) ≅ (Ĥ⁻ⁱ⁻¹(G,A))ᵛ`: the dual `(-)ᵛ` is `Hom(-, ℚ/ℤ)`, and
  the pairing lands in the subgroup `(1/#G)ℤ/ℤ = Ĥ⁻¹(G,ℚ/ℤ) ⊆ ℚ/ℤ`.

## Main declarations

* `CFT.TateNakayama.Zrep` — the trivial module `ℤ` (`ℚ/ℤ` is `Foundations.QZMod`).
* `CFT.TateNakayama.evalPairing` — the evaluation pairing `Hom(A,B) ⊗ A ⟶ B`.
* `CFT.TateNakayama.dualityPairingQZ` / `dualityAdjointQZ` — the degree-`i`
  `ℚ/ℤ` cup pairing and its adjoint.
* `CFT.TateNakayama.tn_duality_QZ` — `tn:duality-QZ` (`sorry -- proof: tate-nakayama-1-1-2`).
* `CFT.TateNakayama.dualityPairingZ` / `dualityAdjointZ` — the `ℤ` cup pairing and
  its adjoint.
* `CFT.TateNakayama.tn_duality_Z` — `tn:duality-Z` (`sorry -- proof: tate-nakayama-1-2-3`).

## Reuse

Consumes the Tate cup product `CFT.Cup.tateCup` (`cup:tate`), the Tate-cohomology
API `tateCohomology` (`foundations:tate-def`), the `ℚ/ℤ` model
`CFT.Foundations.QZMod` (`foundations:dim-shift`), the internal-hom `Rep.ihom`,
and the monoidal-closed structure of `Rep ℤ G` from Mathlib. Nothing here is
redefined; in particular `ℚ/ℤ` and `Aᵛ = Hom(A, ℚ/ℤ)` reuse existing objects.
The proofs use dimension shifting (`foundations:dim-shift`) and the two-sided
`δ`-compatibility of the cup (`cup:delta-both-tate`); they are deferred to the
per-proposition follow-up tasks.
-/

open CategoryTheory MonoidalCategory MonoidalClosed

namespace CFT.TateNakayama

universe u

-- Enumerations obtained from `[Finite _]` via the proof-irrelevant `Fintype.ofFinite` local
-- instance (Route-P idiom). The source carried a file-level `attribute [local instance]
-- Fintype.ofFinite`, which the port standard (rule 1) forbids; a named `local instance` is
-- `instanceReducible`, so the statements below stay defeq-interchangeable with the
-- `Fintype.ofFinite _` spelling (TechDebt.md §21; idiom of `CFT/Triviality/FreeResolution.lean`).
noncomputable local instance instFintypeOfFiniteDuality (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

variable {G : Type} [Group G] [Finite G]

/-! ## The coefficient modules and the evaluation pairing -/

open CFT.Foundations (QZMod)

/-- `ℤ` as a trivial `G`-module. -/
-- blueprint.tex sec:tate-nakayama intro: `Ĥ⁰(G,ℤ) = ℤ/#Gℤ`
noncomputable abbrev Zrep : Rep ℤ G := Rep.trivial ℤ G ℤ

/-- The **evaluation pairing** `Hom(A,B) × A → B`, `(f, a) ↦ f(a)`, as a `G`-module
pairing `Hom(A,B) ⊗ A ⟶ B` in `Rep ℤ G`: the monoidal-closed counit `ihom.ev`
composed with the braiding that puts `Hom(A,B) = (Rep.ihom A).obj B` on the left. -/
-- blueprint.tex sec:tate-nakayama intro (evaluation pairing)
@[implicit_reducible]
noncomputable def evalPairing (A B : Rep ℤ G) : (Rep.ihom A).obj B ⊗ A ⟶ B :=
  (β_ ((Rep.ihom A).obj B) A).hom ≫ (ihom.ev A).app B

set_option backward.isDefEq.respectTransparency.types false in
omit [Finite G] in
/-- **Naturality of the evaluation pairing in the coefficient.** For `g : X ⟶ Y`
in `Rep ℤ G`, applying `Hom(A,-)` and pairing with `A` commutes with `g`:
`((Rep.ihom A).map g ⊗ 𝟙 A) ≫ evalPairing A Y = evalPairing A X ≫ g`. This is
braiding naturality followed by the naturality of the closed-category counit
`ihom.ev A`. It supplies the two compatibility squares for the middle pairing in
`IsTateCup.delta_left` applied to the `homSES`/`qSES` sequences. -/
-- blueprint.tex tn:duality-Z (~L3655): `evalPairing` naturality in the coefficient
theorem evalPairing_map {X Y : Rep ℤ G} (A : Rep ℤ G) (g : X ⟶ Y) :
    MonoidalCategory.tensorHom ((Rep.ihom A).map g) (𝟙 A) ≫ evalPairing A Y
      = evalPairing A X ≫ g := by
  simp only [evalPairing]
  rw [← Category.assoc, BraidedCategory.braiding_naturality]
  simp only [Category.assoc, MonoidalCategory.id_tensorHom]
  congr 1
  exact (ihom.ev A).naturality g

/-! ## The `Hom(A,-)` short exact sequence (support for `tn:duality-Z`) -/

/-- Applying the internal hom `Hom(A,-) = Rep.ihom A` to the trivial-coefficient
short exact sequence `CFT.Foundations.qSES : 0 → ℤ → ℚ → ℚ/ℤ → 0`
(`CFT/Foundations/HMinusTwo.lean`) gives the short complex
`0 → Hom(A,ℤ) → Hom(A,ℚ) → Aᵛ → 0`, whose terms are `Hom(A,ℤ)`, `Hom(A,ℚ)` and
`Aᵛ = (Rep.ihom A).obj QZMod`. -/
-- blueprint.tex tn:duality-Z (~L3655): apply `Hom(A,-)` to `0 → ℤ → ℚ → ℚ/ℤ → 0`
-- `Rep.ihom A` is the right adjoint in `tensorLeft A ⊣ Rep.ihom A` (`ihom.adjunction A`)
-- with additive left adjoint, hence additive (`PreservesZeroMorphisms`).
@[implicit_reducible]
noncomputable def homSES (A : Rep ℤ G) : ShortComplex (Rep ℤ G) :=
  letI : (Rep.ihom A).Additive := (ihom.adjunction A).right_adjoint_additive
  (Rep.ihom A).mapShortComplex.obj (CFT.Foundations.qSES G)

omit [Finite G] in
/-- **`Hom(A,-)`-image short exactness** (support for `tn:duality-Z`, ~L3655): for a
`ℤ`-free (hence `ℤ`-projective) `G`-module `A`, the image sequence
`0 → Hom(A,ℤ) → Hom(A,ℚ) → Aᵛ → 0` obtained by applying `Hom(A,-)` to
`0 → ℤ → ℚ → ℚ/ℤ → 0` is short exact.

Underlying `ℤ`-modules the three maps are post-compositions by `Algebra.linearMap ℤ ℚ`
and `Submodule.mkQ (span ℤ {1})`. `Hom(A,-)` is a right adjoint, so it always
preserves the mono `ℤ ↪ ℚ` and left-exactness; the epi `ℚ ↠ ℚ/ℤ` is preserved
precisely because `A` is `ℤ`-projective (`Module.projective_lifting_property`). -/
-- blueprint.tex tn:duality-Z (~L3655): `Hom(A,-)` of a projective preserves the SES
-- The underlying `ℤ`-modules the three maps of `homSES A` are post-compositions by
-- `Algebra.linearMap ℤ ℚ` (mono, always) and `Submodule.mkQ (span ℤ {1})` (epi, needs
-- `A` projective, via `Module.projective_lifting_property`); the middle exactness is
-- left-exactness of `Hom(A,-)`, reflected from the underlying `ModuleCat ℤ` sequence.
lemma homSES_shortExact (A : Rep ℤ G) [Module.Free ℤ A] :
    (homSES A).ShortExact := by
  -- Length (rule 6): necessary? yes — exactness of `Hom(A,-)` on `0→ℤ→ℚ→ℚ/ℤ→0` for free `A`:
  -- mono/epi/exact are three separate linear-algebra arguments through `Rep.ihom`; no shared
  -- lemma beyond the Mathlib ones used, strategy direct.
  have : (Rep.ihom A).Additive := (ihom.adjunction A).right_adjoint_additive
  have : Limits.PreservesLimitsOfSize.{0, 0} (Rep.ihom A) :=
    (ihom.adjunction A).rightAdjoint_preservesLimits
  -- Pin the canonical `ℤ`-module on `↑A` (`A.hV2`) so that post-composition maps built
  -- below do not silently pick up the `AddCommGroup.toIntModule ↑A` diamond.
  have hProjA : Module.Projective ℤ A := Module.Projective.of_free
  let : Module ℤ (↑A : Type) := A.hV2
  -- Transport projectivity to the pinned instance (`Module ℤ` is a subsingleton).
  have : Module.Projective ℤ (↑A : Type) := by
    convert hProjA using 2
  have hse := CFT.Foundations.qSES_shortExact G
  -- The underlying `ℤ`-linear maps: `i = ℤ ↪ ℚ` and `q = ℚ ↠ ℚ/ℤ`.
  set i : (ℤ : Type) →ₗ[ℤ] ℚ := Algebra.linearMap ℤ ℚ with hi
  set q : (ℚ : Type) →ₗ[ℤ] (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) :=
    Submodule.mkQ (Submodule.span ℤ {(1 : ℚ)}) with hq
  have hq_surj : Function.Surjective q := Submodule.mkQ_surjective _
  have hinj : Function.Injective i := by
    intro a b h; exact Int.cast_injective (α := ℚ) (by simpa [hi, Algebra.linearMap_apply] using h)
  -- `range i = ker q` on `ℚ` (module-level exactness of `0 → ℤ → ℚ → ℚ/ℤ → 0`).
  have hrk : LinearMap.range i = LinearMap.ker q :=
    CFT.Foundations.qSESModule_shortExact.exact.moduleCat_range_eq_ker
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · -- middle exactness: `Hom(A,-)` is left exact (post-composition detects `ker = im`).
    apply CFT.Cyclic.rep_exact_of_range_eq_ker
    -- `(homSES A).f` / `.g` are post-composition by `i` / `q`; `change` to the genuine
    -- hom-module types (defeq to the opaque internal-hom carriers `↑X₁, ↑X₂, ↑X₃`).
    change LinearMap.range (LinearMap.llcomp ℤ (↑A) ℤ ℚ i)
      = LinearMap.ker (LinearMap.llcomp ℤ (↑A) ℚ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) q)
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      ext a
      simp only [LinearMap.llcomp_apply]
      have : i (y a) ∈ LinearMap.ker q := hrk ▸ LinearMap.mem_range_self _ _
      simpa [LinearMap.mem_ker] using this
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      -- each value `x a` lies in `ker q = range i`; lift `x` through the injection `i`.
      have hmem : ∀ a, x a ∈ LinearMap.range i := by
        intro a
        rw [hrk, LinearMap.mem_ker]
        have := LinearMap.congr_fun hx a
        simpa using this
      let e := LinearEquiv.ofInjective i hinj
      -- `i (e.symm w) = (w : ℚ)` for `w ∈ range i`, since `e t = ⟨i t, _⟩`.
      have key : ∀ w : LinearMap.range i, i (e.symm w) = (w : ℚ) := by
        intro w
        conv_rhs => rw [← LinearEquiv.apply_symm_apply e w]
        rfl
      refine ⟨e.symm.toLinearMap.comp (x.codRestrict (LinearMap.range i) hmem), ?_⟩
      ext a
      simp only [LinearMap.llcomp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [key (x.codRestrict (LinearMap.range i) hmem a)]
      rfl
  · -- `mono_f`: right adjoint preserves the mono `ℤ ↪ ℚ`.
    have := hse.mono_f
    have : Mono ((Rep.ihom A).map (CFT.Foundations.qSES G).f) := inferInstance
    exact this
  · -- `epi_g`: post-composition by the surjection `q` is surjective since `A` is projective.
    apply CFT.Cyclic.rep_epi_of_surjective
    change Function.Surjective
      (⇑(LinearMap.llcomp ℤ (↑A) ℚ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) q))
    intro h
    obtain ⟨g, hg⟩ := Module.projective_lifting_property q h hq_surj
    exact ⟨g, hg⟩

open CFT.Foundations (shiftDownShortComplex shiftDownShortComplex_shortExact
  isZero_tateCohomology_ind_full)

/-- **Bidegree-`(0,-1)` evaluation cup via a single dimension shift** (`tn:duality-QZ`,
"Case i = 0", ~L3494–3533). The abstract half of
`tateCup_evalPairing_zero_negOne`: instantiate the generic Cup-side corollary
`CFT.Cup.tateCup_zero_negOne_of_acyclic_middle`
(`tate-nakayama-1-1-1-1-1-1`) at the evaluation pairing `evalPairing A QZMod`
(second slot `φ'' = evalPairing A QZMod`), with the two concrete dimension-shift
sequences

* `SB = shiftDownShortComplex A` : `0 → A₋₁ → Ind_G(A) → A → 0` (so `SB.X₃ = A`,
  the second cup factor), and
* `SC = shiftDownShortComplex QZMod` : `0 → (ℚ/ℤ)₋₁ → Ind_G(ℚ/ℤ) → ℚ/ℤ → 0`
  (so `SC.X₃ = ℚ/ℤ`, the target), whose middle `Ind_G(ℚ/ℤ)` is Tate-acyclic in
  every degree (`isZero_tateCohomology_ind_full`), making `TateCohomology.δ hSC (-1)` the
  dimension-shift isomorphism `Ĥ⁻¹(ℚ/ℤ) ≅ Ĥ⁰((ℚ/ℤ)₋₁)`.

The first-slot induced pairing `φ' : Aᵛ ⊗ A₋₁ ⟶ (ℚ/ℤ)₋₁` is left as a parameter
(the generic corollary holds for any `φ'`; the compatible choice descending
`evalPairing` is fixed downstream when transporting to the norm quotients).

This is a fully-proved intermediate identity; the remaining work of
`tate-nakayama-1-1-1-1-1-2` — transporting through
`CFT.Foundations.tateCohomologyIsoNormQuotient`,
`tateCohomologyNegOneIso`, and the `Ĥ⁻¹(ℚ/ℤ)` description onto the evaluation
formula `f ⌣ ā ↦ f(a)` — sits on top of this. -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0 (~L3494–3533)
theorem tateCup_evalPairing_zero_negOne_shift (A : Rep ℤ G)
    (φ : (Rep.ihom A).obj (QZMod (G := G)) ⊗ (shiftDownShortComplex A).X₂ ⟶
      (shiftDownShortComplex (QZMod (G := G))).X₂)
    (φ' : (Rep.ihom A).obj (QZMod (G := G)) ⊗ (shiftDownShortComplex A).X₁ ⟶
      (shiftDownShortComplex (QZMod (G := G))).X₁)
    (hφ' : MonoidalCategory.tensorHom (𝟙 ((Rep.ihom A).obj (QZMod (G := G))))
        (shiftDownShortComplex A).f ≫ φ
      = φ' ≫ (shiftDownShortComplex (QZMod (G := G))).f)
    (hφ'' : φ ≫ (shiftDownShortComplex (QZMod (G := G))).g
      = MonoidalCategory.tensorHom (𝟙 ((Rep.ihom A).obj (QZMod (G := G))))
        (shiftDownShortComplex A).g ≫ evalPairing A QZMod) :
    CFT.Cup.tateCup ((Rep.ihom A).obj QZMod) A QZMod (evalPairing A QZMod) 0 (-1) =
      (MonoidalCategory.tensorHom
          (𝟙 (tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) 0))
          (TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1)) ≫
        CFT.Cup.tateCup ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
          (shiftDownShortComplex (QZMod (G := G))).X₁ φ' 0 (-1 + 1)) ≫
        ((CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact (QZMod (G := G)))
              (fun n => isZero_tateCohomology_ind_full (G := G) _ n) (0 + -1)).trans
          (eqToIso (show tateCohomology
                (shiftDownShortComplex (QZMod (G := G))).X₁ ((0 + -1) + 1)
              = tateCohomology (shiftDownShortComplex (QZMod (G := G))).X₁
                (0 + (-1 + 1)) by congr 1))).inv :=
  CFT.Cup.tateCup_zero_negOne_of_acyclic_middle ((Rep.ihom A).obj QZMod)
    (shiftDownShortComplex_shortExact A)
    (shiftDownShortComplex_shortExact (QZMod (G := G)))
    (fun n => isZero_tateCohomology_ind_full (G := G) _ n) φ φ' (evalPairing A QZMod)
    hφ' hφ''

/-! ### The explicit degree-0 quotient map `Φ₀` (`tn:duality-QZ`, Case i = 0) -/

section Phi0

open CategoryTheory.Limits
open CFT.Foundations
  (normCoinvariantsToInvariants tateH0Norm tateCohomologyNegOneIso
    tateCohomologyNegOneIsoKerNorm tateCohomologyIsoNormQuotient)

variable {k : Type} [CommRing k] {G : Type} [Group G] [Finite G]

set_option backward.isDefEq.respectTransparency.types false in
/-- **Norm–evaluation adjunction on `Aᵛ = Hom(A, Q)`** (`tn:duality-QZ`, Case i = 0,
~L3494–3533, the "Well-defined" computation `f = N_G h ⇒ f(a) = h(N_G a)`).
For a trivial coefficient module `Q`, `φ : A → Q` and `a : A`, evaluating the norm
`N_G φ` of `φ` in `Aᵛ` at `a` equals `φ` at the norm `N_G a`: `(N_G φ)(a) = φ(N_G a)`.

Stated polymorphically in `k` (and in the trivial module `Q`) to avoid the `k = ℤ`
module diamond on carriers; specialised at `k = ℤ`, `Q = QZMod` for `Φ₀`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533): `(N_G φ)(a) = φ(N_G a)`
lemma ihom_norm_eq (A Q : Rep k G) [Q.ρ.IsTrivial]
    (φ : A.V →ₗ[k] Q.V) :
    (((Rep.ihom A).obj Q).ρ.norm φ : A.V →ₗ[k] Q.V) = φ ∘ₗ A.ρ.norm := by
  -- rewrite the contragredient norm as an explicit sum of `LinearMap`s
  have key : (((Rep.ihom A).obj Q).ρ.norm φ : A.V →ₗ[k] Q.V)
      = ∑ g : G, ((Q.ρ g ∘ₗ φ ∘ₗ A.ρ g⁻¹) : A.V →ₗ[k] Q.V) := by
    rw [Representation.norm, LinearMap.sum_apply]; rfl
  rw [key]
  refine LinearMap.ext fun a => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.sum_apply, Representation.isTrivial_apply, Representation.norm, map_sum]
  exact Equiv.sum_comp (Equiv.inv G) (fun g => φ (A.ρ g a))

set_option backward.isDefEq.respectTransparency.types false in
/-- **Descent of the evaluation pairing to the coinvariants** (`tn:duality-QZ`, Case i = 0).
An invariant `f ∈ (Aᵛ)ᴳ` is a `G`-hom `A ⟶ Q` (`Representation.linHom.mem_invariants_iff_comm`),
so `f.val : A → Q` kills the augmentation submodule and descends to `A_G = A/I_G A`.
`phi0Descend A Q f` is that descended map, `k`-linear in `f`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0): `(Aᵛ)ᴳ = Hom(A_G, ℚ/ℤ)`
noncomputable def phi0Descend (A Q : Rep k G) [Q.ρ.IsTrivial] :
    ↥(((Rep.ihom A).obj Q).ρ.invariants) →ₗ[k]
      (A.ρ.Coinvariants →ₗ[k] Q.V) where
  toFun f := Representation.Coinvariants.lift A.ρ f.val (fun x => by
    have h := (Representation.linHom.mem_invariants_iff_comm f.val x).1 (f.2 x)
    rw [h, Representation.isTrivial_def Q.ρ x, LinearMap.id_comp])
  map_add' f g := by
    apply Representation.Coinvariants.hom_ext
    rw [LinearMap.add_comp]
    simp only [Representation.Coinvariants.lift_comp_mk]
    rfl
  map_smul' c f := by
    apply Representation.Coinvariants.hom_ext
    rw [LinearMap.smul_comp]
    simp only [Representation.Coinvariants.lift_comp_mk]
    rfl

omit [Finite G] in
/-- `phi0Descend A Q f` precomposed with the coinvariant projection is `f` itself
(the defining property of the descent; the API consumers use instead of unfolding). -/
lemma phi0Descend_comp_mk (A Q : Rep k G) [Q.ρ.IsTrivial]
    (f : ↥(((Rep.ihom A).obj Q).ρ.invariants)) :
    phi0Descend A Q f ∘ₗ Representation.Coinvariants.mk A.ρ = (f.val : A.V →ₗ[k] Q.V) := rfl

omit [Finite G] in
/-- `phi0Descend A Q f` on a coinvariant class `[a]` is `f a`. -/
lemma phi0Descend_apply_mk (A Q : Rep k G) [Q.ρ.IsTrivial]
    (f : ↥(((Rep.ihom A).obj Q).ρ.invariants)) (a : A.V) :
    phi0Descend A Q f (Representation.Coinvariants.mk A.ρ a) =
      DFunLike.coe (F := A.V →ₗ[k] Q.V) f.val a :=
  rfl

/-- **Kernel comparison** (`tn:duality-QZ`, Case i = 0): identify the categorical
kernel `ₙA/I_G A ≅ ker(tateH0Norm A)` with the submodule
`LinearMap.ker (normCoinvariantsToInvariants A).hom ⊆ A_G` cut out by `N_G : A_G → Aᴳ`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0): `Ĥ⁻¹(G,A) = ₙA/I_G A = ker(N_G : A_G → Aᴳ)`
@[implicit_reducible]
noncomputable def phi0KerCompare (A : Rep k G) :
    kernel (tateH0Norm A) ⟶
      ModuleCat.of k (LinearMap.ker (normCoinvariantsToInvariants A).hom) :=
  (tateCohomologyNegOneIso A).inv ≫ (tateCohomologyNegOneIsoKerNorm A).hom

/-- **The evaluation pairing on the Tate-quotient descriptions** (`tn:duality-QZ`,
Case i = 0): given an invariant `f ∈ (Aᵛ)ᴳ`, restrict its descended map
`phi0Descend A Q f : A_G → Q` along `ₙA/I_G A ↪ A_G` to a map `ₙA/I_G A → Q`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0): the pairing `(f, ā) ↦ f(a)`
@[implicit_reducible]
noncomputable def phi0Pairing (A Q : Rep k G) [Q.ρ.IsTrivial] :
    ↥(((Rep.ihom A).obj Q).ρ.invariants) →ₗ[k]
      (↥(kernel (tateH0Norm A)) →ₗ[k] Q.V) :=
  LinearMap.lcomp k Q.V
      (((LinearMap.ker (normCoinvariantsToInvariants A).hom).subtype ∘ₗ
          (phi0KerCompare A).hom :
        ↥(kernel (tateH0Norm A)) →ₗ[k] A.ρ.Coinvariants)) ∘ₗ
    phi0Descend A Q

set_option backward.isDefEq.respectTransparency.types false in
/-- **The pairing kills the norm submodule `N_G Aᵛ`** (`tn:duality-QZ`, Case i = 0,
"Well-defined"): the composite of `N_G : (Aᵛ)_G → (Aᵛ)ᴳ` with `phi0Pairing A Q`
is zero, so the pairing descends modulo `N_G Aᵛ` (which makes `Φ₀` well defined). -/
-- blueprint.tex tn:duality-QZ (Case i = 0, "Well-defined"): `N_G Aᵛ ↦ 0`
lemma phi0Pairing_comp_norm (A Q : Rep k G) [Q.ρ.IsTrivial] :
    normCoinvariantsToInvariants ((Rep.ihom A).obj Q) ≫
        ModuleCat.ofHom (phi0Pairing A Q) = 0 := by
  apply Rep.coinvariantsFunctor_hom_ext
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun φ => ?_
  refine LinearMap.ext fun y => ?_
  -- unfold the pairing so the kernel element appears explicitly in the goal
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply, phi0Pairing, LinearMap.lcomp_apply]
  -- name the kernel element (now literally present in the goal), then present it as `mk a`
  -- normalise the argument to a fixed spelling so it can be presented as `mk a`
  change (phi0Descend A Q ((normCoinvariantsToInvariants ((Rep.ihom A).obj Q)).hom
      ((Rep.coinvariantsMk k G).app _ φ)))
      ((LinearMap.ker (normCoinvariantsToInvariants A).hom).subtype
        ((phi0KerCompare A).hom y)) = 0
  obtain ⟨a, ha⟩ := Representation.Coinvariants.mk_surjective A.ρ
    ((LinearMap.ker (normCoinvariantsToInvariants A).hom).subtype ((phi0KerCompare A).hom y))
  have hnorm : A.ρ.norm a = 0 := by
    have hz : (normCoinvariantsToInvariants A).hom (Representation.Coinvariants.mk A.ρ a) = 0 := by
      rw [ha]
      have h2 := ((phi0KerCompare A).hom y).2
      rwa [LinearMap.mem_ker] at h2
    have h3 := congrArg Subtype.val hz
    simp only [normCoinvariantsToInvariants, ModuleCat.hom_ofHom,
      ZeroMemClass.coe_zero] at h3
    exact h3
  -- reduce via `ihom_norm_eq` and `N_G a = 0`
  -- `phi0Descend F (mk a) = F.val a = (N_G φ) a` holds definitionally, and
  -- `(N_G φ) a = φ (N_G a) = φ 0 = 0` by `ihom_norm_eq` and `hnorm`.
  rw [← ha, phi0Descend_apply_mk]
  have hfin := LinearMap.congr_fun (ihom_norm_eq A Q φ) a
  simp only [LinearMap.coe_comp, Function.comp_apply, hnorm, map_zero] at hfin
  exact hfin

/-- **Elementwise value of the evaluation pairing on the Tate-quotient descriptions**
(`tate-nakayama-1-1-1-1-1-2-3-3-2`; blueprint.tex `tn:duality-QZ`, Case i = 0,
~L3494–3533, the `(f, ā) ↦ f(a)` formula). Reading `phi0Pairing A Q f` on a
norm-kernel class `y ∈ ↥(kernel (tateH0Norm A)) = ₙA/I_G A`: if `a ∈ A` is any lift
of the underlying coinvariant element `((phi0KerCompare A).hom y).1 ∈ A_G`, then
`phi0Pairing A Q f y = f.val a`. This is the evaluation-side counterpart of
`invariantsBilin_evalPairingShiftDown_iota` (the cup side): both compute `f(a)`,
here packaged as `phi0Descend A Q f` evaluated on the coinvariant class `[a]` of
any lift `a`. Proved by unfolding `phi0Pairing`. Fully proved. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma phi0Pairing_apply (A Q : Rep k G) [Q.ρ.IsTrivial]
    (f : ↥(((Rep.ihom A).obj Q).ρ.invariants))
    (y : ↥(kernel (tateH0Norm A))) (a : A.V)
    (ha : Representation.Coinvariants.mk A.ρ a = ((phi0KerCompare A).hom y).1) :
    phi0Pairing A Q f y = phi0Descend A Q f (Representation.Coinvariants.mk A.ρ a) := by
  simp only [phi0Pairing, LinearMap.coe_comp, Function.comp_apply, LinearMap.lcomp_apply]
  rw [ha]
  rfl

/-- **`phi0Pairing = 0` forces the dual `f` to kill the norm-kernel of `A`.**
The injective step's input: an invariant dual `f` with vanishing evaluation pairing
annihilates every `a` with `N_G a = 0`. Obtained by inverting the iso `phi0KerCompare`
on the class `[a] ∈ ker(N_G : A_G → Aᴳ)` and reading `phi0Pairing_apply`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, "Injective", ~L3494–3533)
lemma phi0Pairing_eq_zero_kills_kerNorm (A Q : Rep k G) [Q.ρ.IsTrivial]
    (f : ↥(((Rep.ihom A).obj Q).ρ.invariants))
    (hf : phi0Pairing A Q f = 0) (a : A.V) (ha : A.ρ.norm a = 0) :
    phi0Descend A Q f (Representation.Coinvariants.mk A.ρ a) = 0 := by
  have hz0 : (normCoinvariantsToInvariants A).hom (Representation.Coinvariants.mk A.ρ a) = 0 := by
    apply Subtype.ext
    simp only [normCoinvariantsToInvariants, ModuleCat.hom_ofHom,
      ZeroMemClass.coe_zero]
    exact ha
  have hmem := LinearMap.mem_ker.mpr hz0
  set y := (tateCohomologyNegOneIso A).hom
      ((tateCohomologyNegOneIsoKerNorm A).inv ⟨_, hmem⟩) with hy
  have hcompare : ((phi0KerCompare A).hom y).1 = Representation.Coinvariants.mk A.ρ a := by
    unfold phi0KerCompare
    rw [ModuleCat.comp_apply, hy, ModuleCat.inv_hom_apply, ModuleCat.hom_inv_apply]
  have hval := phi0Pairing_apply A Q f y a hcompare.symm
  have h0 := LinearMap.congr_fun hf y
  rw [LinearMap.zero_apply] at h0
  rw [hval] at h0
  exact h0

set_option backward.isDefEq.respectTransparency.types false in
/-- **Norm-lift by injectivity of the coefficient module** (`tate-nakayama-1-1-1-2-1`;
blueprint.tex `tn:duality-QZ`, "Case i = 0", "Injective", ~L3494–3533). If `Q.V` is an
injective (Baer) `k`-module and the invariant dual `f ∈ (Aᵛ)ᴳ` kills the norm-kernel of `A`
(as recorded through `phi0Descend`), then `f` is a norm: there is `g ∈ Aᵛ` with `N_G g = f`.
This is the blueprint's factorization `f = g' ∘ N_G` (well defined since `f` kills
`ker N_G = ₙA`) followed by extension of `g'` along `N_G A ↪ A` using injectivity of `Q.V`.
Stated polymorphically in `k` to sidestep the `k = ℤ` carrier module diamond; specialised at
`k = ℤ`, `Q = QZMod` in `Φ₀_injective`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, "Injective", ~L3494–3533)
lemma exists_norm_preimage_of_kills_kerNorm (A Q : Rep k G) [Q.ρ.IsTrivial]
    (hbaer : Module.Baer k Q.V)
    (f : ↥(((Rep.ihom A).obj Q).ρ.invariants))
    (hf : ∀ a : A.V, A.ρ.norm a = 0 →
        phi0Descend A Q f (Representation.Coinvariants.mk A.ρ a) = 0) :
    ∃ g : ((Rep.ihom A).obj Q).V, ((Rep.ihom A).obj Q).ρ.norm g = f.1 := by
  let φ : A.V →ₗ[k] Q.V := f.1
  have hle : LinearMap.ker A.ρ.norm ≤ LinearMap.ker φ := fun a ha =>
    LinearMap.mem_ker.2 ((phi0Descend_apply_mk A Q f a).symm.trans
      (hf a (LinearMap.mem_ker.1 ha)))
  let fbar : (A.V ⧸ LinearMap.ker A.ρ.norm) →ₗ[k] Q.V := Submodule.liftQ _ φ hle
  let frange : ↥(LinearMap.range A.ρ.norm) →ₗ[k] Q.V :=
    fbar ∘ₗ (A.ρ.norm.quotKerEquivRange).symm.toLinearMap
  obtain ⟨g, hg⟩ := hbaer.extension_property
    (LinearMap.range A.ρ.norm).subtype (Submodule.injective_subtype _) frange
  have hgnorm : ∀ a : A.V, g (A.ρ.norm a) = φ a := by
    intro a
    have h1 := LinearMap.congr_fun hg ⟨A.ρ.norm a, ⟨a, rfl⟩⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply] at h1
    rw [h1]
    change fbar ((A.ρ.norm.quotKerEquivRange).symm ⟨A.ρ.norm a, ⟨a, rfl⟩⟩) = φ a
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    exact LinearMap.congr_fun (Submodule.liftQ_mkQ (LinearMap.ker A.ρ.norm) φ hle) a
  refine ⟨g, ?_⟩
  have hnorm : ((Rep.ihom A).obj Q).ρ.norm g = g ∘ₗ A.ρ.norm := ihom_norm_eq A Q g
  rw [hnorm]
  exact LinearMap.ext hgnorm

/-- **`phi0Pairing` lands in the norm-kernel of `Q`** (`tate-nakayama-1-1-1-1-1-2-3-4-1`;
blueprint.tex `tn:duality-QZ`, Case i = 0, ~L3494–3533). For any invariant
`f ∈ (Aᵛ)ᴳ` and any norm-kernel class `y ∈ ↥(kernel (tateH0Norm A)) = ₙA/I_G A`,
the scalar `phi0Pairing A Q f y = f(a)` (with `[a]` the underlying coinvariant of `y`)
lies in the norm-kernel `ₙQ = ker(N_G : Q → Q)`: `N_G(f(a)) = f(N_G a) = f(0) = 0`,
since `y` being in `kernel (tateH0Norm A)` forces `N_G a = 0` and `f` is a `G`-map.

This is the corestriction fact that promotes the `Q.V`-valued output of the uncurried
`phi0General`/`phi0Pairing` into the norm-kernel `ₙQ ≅ Ĥ⁻¹(G, Q)` (`tateCohomologyNegOneIso`),
resolving the type tension in the morphism-level identification `invariantsCup(φ') = Φ₀`:
the naive `lift : Q.V → Ĥ⁻¹(G,Q)` is not a total linear map, but `phi0Pairing` always
lands in the sub `ₙQ` on which the class map is defined. Fully proved. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma phi0Pairing_norm_eq_zero (A Q : Rep k G) [Q.ρ.IsTrivial]
    (f : ↥(((Rep.ihom A).obj Q).ρ.invariants))
    (y : ↥(kernel (tateH0Norm A))) :
    Q.ρ.norm (phi0Pairing A Q f y) = 0 := by
  obtain ⟨a, ha⟩ := Representation.Coinvariants.mk_surjective A.ρ
    ((phi0KerCompare A).hom y).1
  have hnorm : A.ρ.norm a = 0 := by
    have hz : (normCoinvariantsToInvariants A).hom (Representation.Coinvariants.mk A.ρ a) = 0 := by
      rw [ha]
      have h2 := ((phi0KerCompare A).hom y).2
      rwa [LinearMap.mem_ker] at h2
    have h3 := congrArg Subtype.val hz
    simp only [normCoinvariantsToInvariants, ModuleCat.hom_ofHom,
      ZeroMemClass.coe_zero] at h3
    exact h3
  rw [phi0Pairing_apply A Q f y a ha]
  let φ : A.V →ₗ[k] Q.V := f.1
  rw [phi0Descend_apply_mk]
  have key : Q.ρ.norm (φ a) = φ (A.ρ.norm a) := by
    simp only [Representation.norm, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have h := (Representation.linHom.mem_invariants_iff_comm φ g).1 (f.2 g)
    exact (LinearMap.congr_fun h a).symm
  rw [key, hnorm, map_zero]

/-- **`phi0KerCompare` is the concrete norm-kernel peeling map `kernelTateToKerNorm`**
(`tate-nakayama-1-1-1-1-1-2-3-3-2-1`; blueprint.tex `tn:duality-QZ`, Case i = 0,
~L3494–3533). By definition `phi0KerCompare A = (tateCohomologyNegOneIso A).inv ≫
(tateCohomologyNegOneIsoKerNorm A).hom`, and
`tateCohomologyNegOneIsoKerNorm A = tateCohomologyNegOneIso A ≪≫ kernelTateToKerNorm A`
(`tateCohomologyNegOneIso_trans_kernelTateToKerNorm`,
`CFT/Foundations/TateConnectingReprNeg.lean:338`),
so the source iso cancels and `phi0KerCompare A = (kernelTateToKerNorm A).hom`, the
map peeling `Ĥ⁻¹(G,A) = ker(tateH0Norm A)` onto the concrete norm kernel
`ker(N_G : A_G → Aᴳ)`. This exposes `phi0KerCompare` as the very map whose action on
an explicit norm-kernel cycle is computed by
`tateCohomologyNegOneIsoKerNorm_moduleCatHomologyClass`
(`CFT/Foundations/TateConnectingReprNeg.lean:372`), which is the ingredient the
final assembly (`-3-3-2-3`) combines with the down-shift seam chase to match the
phi0 lift `a` against the cup's `ā`-family. Fully proved. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma phi0KerCompare_eq_kernelTateToKerNorm (A : Rep k G) :
    phi0KerCompare A = (CFT.Foundations.kernelTateToKerNorm A).hom := by
  unfold phi0KerCompare
  rw [← CFT.Foundations.tateCohomologyNegOneIso_trans_kernelTateToKerNorm,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency.types false in
/-- **Second-slot transport: `phi0KerCompare` on the explicit norm-kernel class**
(`tate-nakayama-1-1-1-1-1-2-3-3-2-1`; blueprint.tex `tn:duality-QZ`, Case i = 0,
~L3494–3533). For `a : A.V` with `A.ρ.norm a = 0`, the norm-kernel class `y ∈
ker(tateH0Norm A) = Ĥ⁻¹(G,A)` obtained by pushing the explicit degree-`(-1)`
homology class of `a` through `tateCohomologyNegOneIso A` has
`((phi0KerCompare A).hom y).1 = Representation.Coinvariants.mk A.ρ a`, the coinvariant
class `[a] ∈ A_G` of `a`. This is the phi0-side identification the final assembly
(`-3-3-2-3`) matches, via the down-shift seam chase, to the cup side's `ā`-family
`(kernel.ι (normHom A)).hom ā.1` read as `σ ↦ f(aσ)`. Proved by rewriting
`phi0KerCompare` as `kernelTateToKerNorm` (`phi0KerCompare_eq_kernelTateToKerNorm`),
cancelling the `tateCohomologyNegOneIso` inverse/hom pair on `y`, and applying
`tateCohomologyNegOneIsoKerNorm_moduleCatHomologyClass`. Fully proved. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma phi0KerCompare_hom_negOneClass (A : Rep k G) (a : A.V)
    (ha : Representation.norm A.ρ a = 0) :
    ((phi0KerCompare A).hom
        ((CFT.Foundations.tateCohomologyNegOneIso A).hom.hom
          (((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).inv.hom
            (((tateComplex A).sc' (-2) (-1) 0).moduleCatHomologyIso.inv.hom
              (Submodule.Quotient.mk
                ⟨(groupHomology.chainsIso₀ A).inv.hom a, by
                  have h : (Rep.tateNorm A).hom ((groupHomology.chainsIso₀ A).inv.hom a) = 0 := by
                    rw [CFT.Foundations.tateNorm_eq', ModuleCat.hom_comp, ModuleCat.hom_comp,
                      ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.comp_apply,
                      ModuleCat.hom_inv_apply, ha, map_zero]
                  exact LinearMap.mem_ker.mpr h⟩))))).1
      = Representation.Coinvariants.mk A.ρ a := by
  rw [phi0KerCompare_eq_kernelTateToKerNorm]
  rw [← ModuleCat.comp_apply ((CFT.Foundations.tateCohomologyNegOneIso A).hom)
      ((CFT.Foundations.kernelTateToKerNorm A).hom)]
  rw [CFT.Foundations.tateCohomologyNegOneIsoKerNorm_moduleCatHomologyClass A a ha]
  rfl

/-- **Closed-form phi0 value on the explicit norm-kernel class**
(`tate-nakayama-1-1-1-1-1-2-3-3-2-3`;
blueprint.tex `tn:duality-QZ`, Case i = 0, ~L3494–3533, the `(f, ā) ↦ f(a)` value).
For `a : A.V` with `N_G a = 0`, the phi0 evaluation pairing `phi0Pairing A Q f`
applied to the norm-kernel class `y = (tateCohomologyNegOneIso A).hom (tateNegOneClass A a ha)`
obtained by pushing the explicit degree-`(-1)` Tate class of `a` through the source
representative iso is exactly the scalar `f.val a`. This is the phi0-evaluation half
of the final assembly: it combines the phi0 value formula `phi0Pairing_apply` with the
second-slot identification `phi0KerCompare_hom_negOneClass` (`((phi0KerCompare A).hom y).1
= [a]`) and the definitional `phi0Descend A Q f [a] = f.val a` (`Coinvariants.lift_mk`).
The matching cup-side collapse to the same scalar is
`evalPairingShiftDown_QZMod_codomain_collapse`. Fully proved — no `sorry`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma phi0Pairing_seam_value (A Q : Rep k G) [Q.ρ.IsTrivial]
    (f : ↥(((Rep.ihom A).obj Q).ρ.invariants))
    (a : A.V) (ha : Representation.norm A.ρ a = 0) :
    phi0Pairing A Q f
        ((CFT.Foundations.tateCohomologyNegOneIso A).hom.hom
          (CFT.Foundations.tateNegOneClass A a ha))
      = phi0Descend A Q f (Representation.Coinvariants.mk A.ρ a) := by
  rw [CFT.Foundations.tateNegOneClass_eq]
  exact phi0Pairing_apply A Q f _ a (phi0KerCompare_hom_negOneClass A a ha).symm

/-- **Second-slot transport assembly** (`tate-nakayama-1-1-1-1-1-2-3-3-2-1-2`;
blueprint.tex `tn:duality-QZ`, Case i = 0, ~L3494–3533). This is the fully-proved
`-3-3-2-1` deliverable, combining the two landed halves of the second-slot
transport:
* the seam-inversion `CFT.Foundations.shiftDown_tateδ_negOne_seam_inversion`
  (`TateConnectingReprNegSeam.lean`, child `-1-1`): for any target class
  `ā ∈ Ĥ⁰(G, A₋₁) = tateCohomology (shiftDownShortComplex A).X₁ 0` there is an
  `a : A.V` with `N_G a = 0` whose explicit degree-`(-1)` Tate class
  `tateNegOneClass A a ha` is sent by the down-shift connecting map
  `TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1)` exactly to `ā`;
* the phi0-side value `phi0KerCompare_hom_negOneClass` (`Duality.lean:~438`, child
  `-1`): for that same `a`, the norm-kernel class obtained by pushing
  `tateNegOneClass A a ha` through `tateCohomologyNegOneIso A` satisfies
  `((phi0KerCompare A).hom …).1 = Representation.Coinvariants.mk A.ρ a`.

Together: for the `A₋₁` H0 representative `ā`, the norm-kernel class
`y = (tateCohomologyNegOneIso A).hom (CFT.Foundations.tateNegOneClass A a ha)` produced from `ā`
via the down-shift seam has underlying `A_G` element
`((phi0KerCompare A).hom y).1 = [a] ∈ A_G`, where `a` is the seam lift tied to
`ā`'s family. This is the ingredient the final assembly `-3-3-2-3` consumes to
make the phi0 lift `a` agree with the cup side's `ā`-family read by
`invariantsCup_evalPairingShiftDown_H0Iso_iota` (`Duality.lean:~779`) as
`σ ↦ f(aσ)`. Fully proved — no `sorry`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
theorem phi0KerCompare_hom_seam_negOneClass (A : Rep k G)
    (ā : tateCohomology (shiftDownShortComplex A).X₁ 0) :
    ∃ (a : A.V) (ha : Representation.norm A.ρ a = 0),
      (TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1)).hom
          (CFT.Foundations.tateNegOneClass A a ha) = ā ∧
      ((phi0KerCompare A).hom
          ((CFT.Foundations.tateCohomologyNegOneIso A).hom.hom
            (CFT.Foundations.tateNegOneClass A a ha))).1
        = Representation.Coinvariants.mk A.ρ a := by
  obtain ⟨a, ha, hseam⟩ := CFT.Foundations.shiftDown_tateδ_negOne_seam_inversion A ā
  exact ⟨a, ha, hseam, phi0KerCompare_hom_negOneClass A a ha⟩

omit [Finite G] in
/-- **`phi0Descend` is surjective** (`tate-nakayama-1-1-1-2-2`; blueprint.tex
`tn:duality-QZ`, "Case i = 0", ~L3494–3533). Every `k`-linear map `h : A_G → Q`
out of the coinvariants arises as the descent of the invariant dual `h ∘ mk ∈ (Aᵛ)ᴳ`
(invariant because `Q` is trivial and `mk` kills the augmentation submodule). This
is the "any `A_G → ℚ/ℤ` is realised" half of the surjectivity argument. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma phi0Descend_surjective (A Q : Rep k G) [Q.ρ.IsTrivial] :
    Function.Surjective (phi0Descend A Q) := by
  intro h
  have hcomm : ∀ x : G,
      (h ∘ₗ Representation.Coinvariants.mk A.ρ).comp (A.ρ x)
        = (Q.ρ x).comp (h ∘ₗ Representation.Coinvariants.mk A.ρ) := by
    intro x
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, Representation.Coinvariants.mk_self_apply,
      Representation.isTrivial_apply]
  refine ⟨⟨h ∘ₗ Representation.Coinvariants.mk A.ρ,
    fun x => (Representation.linHom.mem_invariants_iff_comm _ x).2 (hcomm x)⟩, ?_⟩
  exact Representation.Coinvariants.hom_ext (phi0Descend_comp_mk A Q _)

/-- **The invariant-side pairing `phi0Pairing` is surjective when `Q` is an
injective `k`-module** (`tate-nakayama-1-1-1-2-2`; blueprint.tex `tn:duality-QZ`,
"Case i = 0", "Surjective", ~L3494–3533). Any `g : ₙA/I_G A → Q` extends, along the
injection `↥(kernel (tateH0Norm A)) ↪ A_G` (`(ker N_G).subtype ∘ phi0KerCompare`,
injective as a subtype composed with the iso `phi0KerCompare`), to a map
`Ḡ : A_G → Q` by the injectivity of `Q`; `Ḡ = phi0Descend f` for the invariant dual
`f` (`phi0Descend_surjective`), and then `phi0Pairing A Q f = g` by construction.
Stated polymorphically in `k`; specialised at `k = ℤ`, `Q = QZMod` for `Φ₀`
(via `CFT.Foundations.qzmod_injective_module`), which avoids the `k = ℤ` carrier
module diamond that reconstructing the kernel-subtype at `ℤ` would trigger. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, "Surjective", ~L3494–3533)
lemma phi0Pairing_surjective (A Q : Rep k G) [Q.ρ.IsTrivial]
    (hQinj : Module.Injective k Q.V) :
    Function.Surjective (phi0Pairing A Q) := by
  intro g
  have hkerinj : Function.Injective (phi0KerCompare A).hom := by
    have : IsIso (phi0KerCompare A) := by unfold phi0KerCompare; infer_instance
    exact (ModuleCat.mono_iff_injective (phi0KerCompare A)).mp inferInstance
  obtain ⟨Gbar, hGbar⟩ := hQinj.out
    ((LinearMap.ker (normCoinvariantsToInvariants A).hom).subtype ∘ₗ (phi0KerCompare A).hom)
    ((Submodule.injective_subtype _).comp hkerinj) g
  obtain ⟨f, hf⟩ := phi0Descend_surjective A Q Gbar
  refine ⟨f, ?_⟩
  refine LinearMap.ext fun y => ?_
  change phi0Descend A Q f
      ((LinearMap.ker (normCoinvariantsToInvariants A).hom).subtype ((phi0KerCompare A).hom y))
    = g y
  rw [hf]
  exact hGbar y

/-- **The explicit blueprint map `Φ₀`** (`tn:duality-QZ`, Case i = 0, ~L3494–3533):
`Φ₀ : (Aᵛ)ᴳ / N_G Aᵛ ⟶ Hom(ₙA/I_G A, ℚ/ℤ)`, the transport of the evaluation
pairing `(f, ā) ↦ f(a)` to the Tate-quotient descriptions of `Ĥ⁰(G, Aᵛ)` and
`Ĥ⁻¹(G, A)`. The source is `cokernel (tateH0Norm Aᵛ) = (Aᵛ)ᴳ / N_G Aᵛ`
(`tateCohomologyIsoNormQuotient`); the target is linear maps out of
`↥(kernel (tateH0Norm A)) = ₙA/I_G A` (`tateCohomologyNegOneIso`) into `Q`.

Defined as `cokernel.desc` of the invariant-side pairing `phi0Pairing A Q`
(pulled back along `groupCohomology.H0Iso Aᵛ`); the vanishing on `N_G Aᵛ` is
`phi0Pairing_comp_norm`. Bijectivity (`tate-nakayama-1-1-1-2`) and the
factorization square (`tate-nakayama-1-1-1-1-2-2`) are NOT proved here.

Stated polymorphically for a trivial coefficient module `Q`; the deliverable
`CFT.TateNakayama.Φ₀` below specialises to `Q = QZMod`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
noncomputable def phi0General (A Q : Rep k G) [Q.ρ.IsTrivial] :
    cokernel (tateH0Norm ((Rep.ihom A).obj Q)) ⟶
      ModuleCat.of k (↥(kernel (tateH0Norm A)) →ₗ[k] Q.V) :=
  cokernel.desc _ ((groupCohomology.H0Iso ((Rep.ihom A).obj Q)).hom ≫
      ModuleCat.ofHom (phi0Pairing A Q)) (by
    have hdec : tateH0Norm ((Rep.ihom A).obj Q)
        = (groupHomology.H0Iso _).hom ≫ normCoinvariantsToInvariants _ ≫
            (groupCohomology.H0Iso _).inv := rfl
    rw [hdec]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [phi0Pairing_comp_norm, comp_zero])

/-- The defining property of `phi0General`: precomposed with the cokernel projection it is
the invariant-side pairing (pulled back along `H0Iso`). The API consumers use instead of
unfolding `phi0General`. -/
lemma phi0General_π (A Q : Rep k G) [Q.ρ.IsTrivial] :
    cokernel.π (tateH0Norm ((Rep.ihom A).obj Q)) ≫ phi0General A Q =
      (groupCohomology.H0Iso ((Rep.ihom A).obj Q)).hom ≫ ModuleCat.ofHom (phi0Pairing A Q) :=
  cokernel.π_desc _ _ _

/-- **Degree-reindexing `eqToHom` on `tateCohomology` acts as the identity on elements**
(auxiliary for the seam second-slot identity). For a degree equality `a = b`, the
cohomology-object cast `eqToHom h : tateCohomology X a = tateCohomology X b` applied to an
element is that element (through the defeq of the endpoints). Any proof `h` works by
proof-irrelevance of the object equation. -/
private lemma eqToHom_tateCohomology_deg_apply {X : Rep k G} {a b : ℤ} (hab : a = b)
    (h : tateCohomology X a = tateCohomology X b)
    (w : tateCohomology X a) :
    HEq ((eqToHom h).hom w) w := by
  subst hab
  rw [Subsingleton.elim h rfl, eqToHom_refl]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Seam second-slot transport identity** (`tate-nakayama-1-1-1-1-1-2-3-4-1-2-1`;
blueprint.tex `tn:duality-QZ`, "Case i = 0", ~L3494-3533). This is helper (3) for the
parent glue `invariantsCup_evalPairingShiftDown_eq_phi0General`: it collapses the `s2`
second-slot transport of `phi0GeneralTransported` (Duality.lean:~619) on a norm-kernel
invariant representative.

Given the seam lift `(a, ha, hδ)` supplied by
`invariantsCup_evalPairingShiftDown_eq_phi0Pairing`
(via `phi0KerCompare_seam_cup_bridge`) -- where
`hδ : TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1) (tateNegOneClass A a ha)`
`= tateH0ToTateZero (A₋₁) ((H0Iso (A₋₁)).inv ā)` -- the exact `s2` composite applied to
`(H0Iso (A₋₁)).inv ā` equals `(tateCohomologyNegOneIso A).hom (tateNegOneClass A a ha)`.

Proof: expand the composite pointwise; peel the outer `tateCohomologyNegOneIso A`
via `congr`; unfold `tateδIsoOfAcyclicMiddle` (`asIso_hom`) so its `.hom` is
`TateCohomology.δ (…) (-1)`; rewrite the transported argument to `(tateδIso).hom (tateNegOneClass)`
using `hδ` (through the defeq `0 = -1+1` `eqToHom`, handled by
`eqToHom_tateCohomology_deg_apply`), then cancel `.inv ∘ .hom` via `Iso.hom_inv_id`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494-3533)
theorem s2_evalPairingShiftDown_negOneClass (A : Rep ℤ G)
    (ā : @Representation.invariants ℤ G (shiftDownShortComplex A).X₁.V _ _ _
        (shiftDownShortComplex A).X₁.hV2 (shiftDownShortComplex A).X₁.ρ)
    (a : A.V) (ha : @Representation.norm ℤ G A.V _ _ _ _ A.hV2 A.ρ a = 0)
    (hδ : (TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1)).hom
          (CFT.Foundations.tateNegOneClass A a ha)
        = (CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁).hom
            ((groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv.hom ā)) :
    (CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁ ≫
      eqToHom (show tateCohomology (shiftDownShortComplex A).X₁ 0
          = tateCohomology (shiftDownShortComplex A).X₁ (-1 + 1) by
        rw [show ((-1 : ℤ) + 1) = 0 from by norm_num]) ≫
      (CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact A)
        (fun n => isZero_tateCohomology_ind_full _ n) (-1)).inv ≫
      (tateCohomologyNegOneIso A).hom).hom
        ((groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv.hom ā)
      = (tateCohomologyNegOneIso A).hom.hom
          (CFT.Foundations.tateNegOneClass A a ha) := by
  simp only [ModuleCat.comp_apply]
  -- peel the outer `tateCohomologyNegOneIso A`
  congr 1
  -- reduce to: `(tateδIso).inv ((eqToHom ⋯) (tateH0ToTateZero ⋯)) = tateNegOneClass A a ha`
  rw [show (eqToHom (show tateCohomology (shiftDownShortComplex A).X₁ 0
            = tateCohomology (shiftDownShortComplex A).X₁ (-1 + 1) by
          rw [show ((-1 : ℤ) + 1) = 0 from by norm_num])).hom
        ((CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁).hom
          ((groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv.hom ā))
      = (CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact A)
          (fun n => isZero_tateCohomology_ind_full _ n) (-1)).hom.hom
          (CFT.Foundations.tateNegOneClass A a ha) from ?_]
  · rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  · rw [CFT.Cup.tateδIsoOfAcyclicMiddle, asIso_hom, hδ]
    exact eq_of_heq (eqToHom_tateCohomology_deg_apply (X := (shiftDownShortComplex A).X₁)
      (show ((0 : ℤ)) = -1 + 1 by norm_num) _ _)

/-- **The uncurried/transported RHS morphism `invariantsCup(φ') = Φ₀`, general
trivial coefficients** (`tate-nakayama-1-1-1-1-1-2-3-4-1-1`; blueprint.tex
`tn:duality-QZ`, "Case i = 0", ~L3494–3533). Packages the explicit blueprint
pairing `phi0Pairing`/`Φ₀` as a morphism
`Ĥ⁰(Aᵛ) ⊗ Ĥ⁰(A₋₁) ⟶ Ĥ⁻¹(Q) = tateCohomology Q (0 + -1)`, the same (co)domain as
the RHS of `tateCup_evalPairing_zero_negOne_invariantsCup` (specialised to
`Q = QZMod`).

Assembled as `TensorProduct.lift` of the bilinear
`(x, y) ↦ ⟪phi0Pairing A Q (H0Iso x) (s2 y)⟫`, where:
* the first slot reads `x ∈ Ĥ⁰(Aᵛ)` as an invariant via `groupCohomology.H0Iso`
  (exactly as `invariantsCup`/`phi0General` do);
* `s2 : Ĥ⁰(A₋₁) ⟶ ker(tateH0Norm A) = Ĥ⁻¹(G,A)` is the choice-free transport
  `tateH0ToTateZero A₋₁ ≫ eqToHom ≫ (tateδIsoOfAcyclicMiddle …).inv ≫
  (tateCohomologyNegOneIso A).hom`, matching the LHS second-slot factor of
  `tateCup_evalPairing_zero_negOne_invariantsCup`;
* the `Q`-valued output `phi0Pairing A Q f y` lands in the norm-kernel
  `ₙQ = ker(N_G)` by the landed corestriction `phi0Pairing_norm_eq_zero`, so it is
  corestricted into `LinearMap.ker Q.ρ.norm`, mapped to its coinvariant class `[c]`
  in `ker(N_G : Q_G → Qᴳ)`, and transported to `Ĥ⁻¹(Q)` through the concrete
  representative iso `tateCohomologyNegOneIsoKerNorm Q`, followed by the degree
  `eqToHom : Ĥ⁻¹(Q) = tateCohomology Q (0 + -1)`.

No `sorry`: this is a definition. The sibling proof task
`tate-nakayama-1-1-1-1-1-2-3-4-1-2` proves the RHS of
`tateCup_evalPairing_zero_negOne_invariantsCup` equals this by `ext`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
noncomputable def phi0GeneralTransported (A Q : Rep k G) [Q.ρ.IsTrivial] :
    groupCohomology.H0 ((Rep.ihom A).obj Q) ⊗
        groupCohomology.H0 (shiftDownShortComplex A).X₁ ⟶
      tateCohomology Q (0 + -1) :=
  -- second-slot transport `s2 : Ĥ⁰(A₋₁) ⟶ ker(tateH0Norm A)`
  let s2 : groupCohomology.H0 (shiftDownShortComplex A).X₁ ⟶
      kernel (tateH0Norm A) :=
    CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁ ≫
      eqToHom (show tateCohomology (shiftDownShortComplex A).X₁ 0
          = tateCohomology (shiftDownShortComplex A).X₁ (-1 + 1) by
        rw [show ((-1 : ℤ) + 1) = 0 from by norm_num]) ≫
      (CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact A)
        (fun n => isZero_tateCohomology_ind_full _ n) (-1)).inv ≫
      (tateCohomologyNegOneIso A).hom
  -- linear class map `ₙQ = ker N_G ↪ Q_G ↦ Ĥ⁻¹(Q) ↦ tateCohomology Q (0+-1)`
  let classDeg : ↥(LinearMap.ker Q.ρ.norm) →ₗ[k]
      tateCohomology Q (0 + -1) :=
    (eqToHom (show tateCohomology Q (-1)
          = tateCohomology Q (0 + -1) by norm_num)).hom ∘ₗ
      (tateCohomologyNegOneIsoKerNorm Q).inv.hom ∘ₗ
        (Representation.Coinvariants.mk Q.ρ ∘ₗ
            (LinearMap.ker Q.ρ.norm).subtype).codRestrict
          (LinearMap.ker (normCoinvariantsToInvariants Q).hom)
          (fun c => by
            have hc : Q.ρ.norm (c : Q.V) = 0 := LinearMap.mem_ker.1 c.2
            exact LinearMap.mem_ker.2 (Subtype.ext hc))
  -- corestricted evaluation pairing `phi0Pairing`, bilinear into `ker N_G`
  let P : ↥(((Rep.ihom A).obj Q).ρ.invariants) →ₗ[k]
      ↥(kernel (tateH0Norm A)) →ₗ[k] ↥(LinearMap.ker Q.ρ.norm) :=
    LinearMap.mk₂ k
      (fun f y => ⟨phi0Pairing A Q f y,
        LinearMap.mem_ker.mpr (phi0Pairing_norm_eq_zero A Q f y)⟩)
      (fun f g y => by
        apply Subtype.ext
        simp only [map_add, LinearMap.add_apply,
          Submodule.coe_add])
      (fun r f y => by
        apply Subtype.ext
        simp only [map_smul, LinearMap.smul_apply, SetLike.val_smul])
      (fun f y z => by
        apply Subtype.ext
        simp only [map_add,
          Submodule.coe_add])
      (fun r f y => by
        apply Subtype.ext
        simp only [map_smul, SetLike.val_smul])
  let bil2 : groupCohomology.H0 ((Rep.ihom A).obj Q) →ₗ[k]
      groupCohomology.H0 (shiftDownShortComplex A).X₁ →ₗ[k]
        tateCohomology Q (0 + -1) :=
    ((LinearMap.compr₂ P classDeg).comp
        (groupCohomology.H0Iso ((Rep.ihom A).obj Q)).hom.hom).compl₂ s2.hom
  ModuleCat.ofHom (TensorProduct.lift bil2)

variable (A : Rep ℤ G)

/-- **The transported RHS morphism `invariantsCup(φ') = Φ₀`, `ℚ/ℤ` coefficients**
(`tate-nakayama-1-1-1-1-1-2-3-4-1-1`; blueprint.tex `tn:duality-QZ`, Case i = 0),
the specialisation of `phi0GeneralTransported` to `Q = QZMod = ℚ/ℤ`. This is the
deliverable RHS morphism with the same (co)domain as the RHS of
`tateCup_evalPairing_zero_negOne_invariantsCup` (Duality.lean). -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
@[implicit_reducible]
noncomputable def phi0GeneralTransportedQZ :
    groupCohomology.H0 ((Rep.ihom A).obj (QZMod (G := G))) ⊗
        groupCohomology.H0 (shiftDownShortComplex A).X₁ ⟶
      tateCohomology (QZMod (G := G)) (0 + -1) :=
  phi0GeneralTransported A (QZMod (G := G))

/-- **The explicit blueprint map `Φ₀`** (`tn:duality-QZ`, Case i = 0), specialised to
`Q = QZMod = ℚ/ℤ`: the deliverable of `tate-nakayama-1-1-1-1-2-1`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
@[implicit_reducible]
noncomputable def Φ₀ :
    cokernel (tateH0Norm ((Rep.ihom A).obj (QZMod (G := G)))) ⟶
      ModuleCat.of ℤ (↥(kernel (tateH0Norm A)) →ₗ[ℤ] (QZMod (G := G)).V) :=
  phi0General A (QZMod (G := G))

/-- ASCII alias for `Φ₀`. -/
noncomputable abbrev Phi0 :
    cokernel (tateH0Norm ((Rep.ihom A).obj (QZMod (G := G)))) ⟶
      ModuleCat.of ℤ (↥(kernel (tateH0Norm A)) →ₗ[ℤ] (QZMod (G := G)).V) :=
  Φ₀ A

end Phi0

/-- **`#G` annihilates `Ĥ⁻¹(G, A) = ₙA/I_G A`** (`tate-nakayama-1-1-1-1-2-2-1-2`;
blueprint.tex `tn:duality-QZ`, Case i = 0, ~L3494–3533). Every element of the
norm-kernel `↥(kernel (tateH0Norm A))`, which `tateCohomologyNegOneIso` identifies
with `Ĥ⁻¹(G, A)`, is killed by `#G`. This transports the general Tate-cohomology
annihilation `CFT.Foundations.card_smul_tateCohomology` (`foundations:annihilation`,
Prop. 1.15) through the `ℤ`-linear iso `tateCohomologyNegOneIso A`. Stated with
`Nat.card G` to match `CFT.FiniteReciprocity.torsionArrowEquiv`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533); foundations:annihilation (Prop. 1.15)
theorem kernelTateH0Norm_card_smul (A : Rep ℤ G)
    (x : ↥(CategoryTheory.Limits.kernel (CFT.Foundations.tateH0Norm A))) :
    (Nat.card G : ℤ) • x = 0 := by
  set e := CFT.Foundations.tateCohomologyNegOneIso A with he
  have hx : e.hom.hom (e.inv.hom x) = x := by
    rw [← ModuleCat.comp_apply, e.inv_hom_id, ModuleCat.id_apply]
  have hcard := CFT.Foundations.card_smul_tateCohomology A (-1) (e.inv.hom x)
  have h2 : (Nat.card G : ℤ) • e.inv.hom x = 0 := by
    rw [Nat.card_eq_fintype_card, natCast_zsmul, hcard]
  have h3 := congrArg (fun t => e.hom.hom t) h2
  simpa only [map_zsmul, map_zero, hx] using h3

/-! ## `tn:duality-QZ`, Case `i = 0`: the concrete `Ĥ⁻¹(G, ℚ/ℤ)` identification

The internal-hom target of `dualityAdjointQZ A 0` is `Ĥ⁻¹(G, ℚ/ℤ) =
tateCohomology QZMod (0 + (-0 - 1))`. Here we identify it concretely with the
norm-kernel `ker(QZMod.ρ.norm)` of the *trivial* module `ℚ/ℤ` itself. For a
trivial module the coinvariant quotient `Coinvariants.mk` is a linear iso
carrying `QZMod.ρ.norm` (on `ℚ/ℤ`) to `normCoinvariantsToInvariants QZMod` (on
the coinvariants), so the two norm-kernels coincide; composing with
`tateCohomologyNegOneIsoKerNorm QZMod` and the degree bookkeeping
`-1 = 0 + (-0-1)` gives the desired iso `qzNegOneKerIso`. -/

omit [Finite G] in
/-- For the trivial module `ℚ/ℤ` the augmentation submodule `I_G(ℚ/ℤ) =
`Coinvariants.ker` is trivial: it is spanned by `ρ g x - x = x - x = 0`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma qzCoinvariantsKer_eq_bot :
    Representation.Coinvariants.ker (QZMod (G := G)).ρ = ⊥ := by
  rw [Representation.Coinvariants.ker, Submodule.span_eq_bot]
  rintro _ ⟨⟨g, v⟩, rfl⟩
  simp

/-- The coinvariant quotient map `Coinvariants.mk` for the trivial module `ℚ/ℤ`,
packaged as a linear isomorphism `(ℚ/ℤ) ≃ₗ (ℚ/ℤ)_G` (injective because
`Coinvariants.ker = ⊥` by `qzCoinvariantsKer_eq_bot`; surjective as any
quotient map). -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
noncomputable def qzCoinvEquiv :
    (QZMod (G := G)).V ≃ₗ[ℤ] Representation.Coinvariants (QZMod (G := G)).ρ :=
  LinearEquiv.ofBijective (Representation.Coinvariants.mk (QZMod (G := G)).ρ)
    ⟨fun x y h => by
        have hh := (Representation.Coinvariants.mk_eq_iff
          (ρ := (QZMod (G := G)).ρ)).1 h
        rw [qzCoinvariantsKer_eq_bot, Submodule.mem_bot, sub_eq_zero] at hh
        exact hh,
      Representation.Coinvariants.mk_surjective _⟩

omit [Finite G] in
@[simp] lemma qzCoinvEquiv_apply (x : (QZMod (G := G)).V) :
    qzCoinvEquiv x = Representation.Coinvariants.mk (QZMod (G := G)).ρ x := rfl

/-- The trivial-module identification of the two norm-kernels: the coinvariant
iso `qzCoinvEquiv` carries `ker(QZMod.ρ.norm)` (the norm-kernel on `ℚ/ℤ` itself)
to `ker(normCoinvariantsToInvariants QZMod).hom` (the norm-kernel on the
coinvariants `(ℚ/ℤ)_G`). Both norms are `∑_g ρ g = #G • id`; concretely
`((normCoinvariantsToInvariants QZMod).hom (mk x)).1 = QZMod.ρ.norm x`, so
`mk x ∈ ker N_G ↔ QZMod.ρ.norm x = 0`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
noncomputable def qzKerNormEquiv :
    LinearMap.ker ((QZMod (G := G)).ρ.norm) ≃ₗ[ℤ]
      LinearMap.ker (CFT.Foundations.normCoinvariantsToInvariants (QZMod (G := G))).hom where
  toFun x := ⟨Representation.Coinvariants.mk (QZMod (G := G)).ρ x.1, by
    refine Subtype.ext ?_
    change (QZMod (G := G)).ρ.norm x.1 = (0 : (QZMod (G := G)).ρ.invariants).1
    rw [LinearMap.mem_ker.1 x.2]; rfl⟩
  map_add' x y := Subtype.ext (map_add (Representation.Coinvariants.mk _) _ _)
  map_smul' c x := Subtype.ext (map_smul (Representation.Coinvariants.mk _) _ _)
  invFun c := ⟨qzCoinvEquiv.symm c.1, by
    refine LinearMap.mem_ker.2 ?_
    have hmk : Representation.Coinvariants.mk (QZMod (G := G)).ρ
        (qzCoinvEquiv.symm c.1) = c.1 := qzCoinvEquiv.apply_symm_apply c.1
    change (QZMod (G := G)).ρ.norm (qzCoinvEquiv.symm c.1) = 0
    have hval : (QZMod (G := G)).ρ.norm (qzCoinvEquiv.symm c.1)
        = ((CFT.Foundations.normCoinvariantsToInvariants (QZMod (G := G))).hom
            (Representation.Coinvariants.mk (QZMod (G := G)).ρ
              (qzCoinvEquiv.symm c.1))).1 := rfl
    rw [hval, hmk, LinearMap.mem_ker.1 c.2]; rfl⟩
  left_inv x := Subtype.ext (qzCoinvEquiv.symm_apply_apply x.1)
  right_inv c := Subtype.ext (qzCoinvEquiv.apply_symm_apply c.1)

@[simp] lemma qzKerNormEquiv_apply_coe
    (x : LinearMap.ker ((QZMod (G := G)).ρ.norm)) :
    (qzKerNormEquiv x).1
      = Representation.Coinvariants.mk (QZMod (G := G)).ρ x.1 := rfl

/-- **`Ĥ⁻¹(G, ℚ/ℤ)` as the norm-kernel of the trivial module `ℚ/ℤ`**
(`tate-nakayama-1-1-1-1-2-2-1-1`; blueprint.tex `tn:duality-QZ`, Case i = 0,
~L3494–3533). The isomorphism
`ModuleCat.of ℤ ↥(ker QZMod.ρ.norm) ≅ tateCohomology QZMod (0 + (-0 - 1))`
identifying the norm-kernel of `ℚ/ℤ = QZMod.V` with `Ĥ⁻¹(G, ℚ/ℤ)`, the
internal-hom target of `dualityAdjointQZ A 0`. Built from the trivial-module
norm-kernel identification `qzKerNormEquiv`, the source representative iso
`tateCohomologyNegOneIsoKerNorm QZMod` (inverted), and the degree bookkeeping
`-1 = 0 + (-0 - 1)`. Definition-only, no `sorry`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
noncomputable def qzNegOneKerIso :
    ModuleCat.of ℤ (↥(LinearMap.ker ((QZMod (G := G)).ρ.norm)))
      ≅ tateCohomology (QZMod (G := G)) (0 + (-0 - 1)) :=
  (qzKerNormEquiv (G := G)).toModuleIso ≪≫
    (CFT.Foundations.tateCohomologyNegOneIsoKerNorm (QZMod (G := G))).symm ≪≫
    eqToIso (congrArg (tateCohomology (QZMod (G := G)))
      (by norm_num))

/-! ## `tn:duality-QZ`, Case `i = 0`: assembling the Hom-side iso `homSideIsoQZ`

The Hom side of the degree-0 factorization square identifies
`Hom(ₙA/I_G A, ℚ/ℤ) = Hom(kernel (tateH0Norm A), ℚ/ℤ)` with the internal-hom
target of `dualityAdjointQZ A 0`, namely `(ihom Ĥ⁻¹(G,A)).obj Ĥ⁻¹(G,ℚ/ℤ)`. Since
`K := kernel (tateH0Norm A) = Ĥ⁻¹(G,A)` is `#G`-torsion
(`kernelTateH0Norm_card_smul`), every `φ : K →ₗ ℚ/ℤ` factors through the
`#G`-torsion subgroup `(ℚ/ℤ)[#G] = ker(QZMod.ρ.norm)` of `ℚ/ℤ`; that is the
content of the torsion post-composition equivalence `qzTorsionArrowEquiv`. We
then reindex the domain `K ≃ Ĥ⁻¹(G,A) = tateCohomology A (0-1)`
(`homSideDomEquiv`) and the torsion codomain
`(ℚ/ℤ)[#G] ≃ Ĥ⁻¹(G,ℚ/ℤ) = tateCohomology QZMod (0+(-0-1))` (`homSideCodEquiv`,
via `qzNegOneKerIso`), and finish with the `ModuleCat ℤ` monoidal-closed bridge
`ModuleCat.homLinearEquiv`. -/

/-- The trivial-module norm `QZMod.ρ.norm = ∑_g ρ g = #G • id` on `ℚ/ℤ`.
For a trivial representation `ρ g = id`, so the norm is scalar multiplication by
`#G`. Stated over `(Nat.card G : ℤ)` to line up with `Submodule.torsionBy`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma qzNorm_apply (x : (QZMod (G := G)).V) :
    (QZMod (G := G)).ρ.norm x = (Nat.card G : ℤ) • x := by
  rw [Representation.norm, LinearMap.sum_apply]
  simp only [Representation.trivial_apply]
  rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, natCast_zsmul]

/-- The norm-kernel of the trivial module `ℚ/ℤ` is exactly its `#G`-torsion
subgroup: `ker(QZMod.ρ.norm) = torsionBy ℤ (ℚ/ℤ) #G`, both equal `{x | #G • x = 0}`
by `qzNorm_apply`. This is the submodule identity used to match the codomain of
`qzTorsionArrowEquiv` (`(ℚ/ℤ)[#G]`) with the domain of `qzNegOneKerIso`
(`ker QZMod.ρ.norm`). -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma qzTorsionBy_eq_kerNorm :
    Submodule.torsionBy ℤ (QZMod (G := G)).V (Nat.card G : ℤ)
      = LinearMap.ker ((QZMod (G := G)).ρ.norm) := by
  ext x
  rw [Submodule.mem_torsionBy_iff, LinearMap.mem_ker, qzNorm_apply]

/-- **Torsion post-composition equivalence for `ℚ/ℤ`** (`tn:duality-QZ`, Case
i = 0). For a `#G`-torsion `ℤ`-module `X`, post-composition with the inclusion
`(ℚ/ℤ)[#G] ↪ ℚ/ℤ` is a linear equivalence `(X →ₗ (ℚ/ℤ)[#G]) ≃ₗ (X →ₗ ℚ/ℤ)`:
every `ℤ`-linear map from a `#G`-torsion `X` into `ℚ/ℤ` lands in the `#G`-torsion
subgroup (`#G • f x = f (#G • x) = 0`).

This is the same construction as `CFT.FiniteReciprocity.torsionArrowEquiv`, but
reproduced here rather than imported: `CFT/FiniteReciprocity/NakayamaMap.lean`
transitively imports `CFT.TateNakayama` (hence this file), so importing it back
would create a module cycle. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533);
--   cf. CFT.FiniteReciprocity.torsionArrowEquiv (thm:finrec-nakayama-map torsion argument)
noncomputable def qzTorsionArrowEquiv (X : Type) [AddCommGroup X] [Module ℤ X]
    (hX : ∀ x : X, (Nat.card G : ℤ) • x = 0) :
    (X →ₗ[ℤ] ↥(Submodule.torsionBy ℤ (QZMod (G := G)).V (Nat.card G : ℤ)))
      ≃ₗ[ℤ] (X →ₗ[ℤ] (QZMod (G := G)).V) :=
  LinearEquiv.ofLinearMap
    { toFun := fun f =>
        (Submodule.subtype (Submodule.torsionBy ℤ (QZMod (G := G)).V (Nat.card G : ℤ))) ∘ₗ f
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c f => by ext x; rfl }
    { toFun := fun h =>
        LinearMap.codRestrict (Submodule.torsionBy ℤ (QZMod (G := G)).V (Nat.card G : ℤ)) h
          (fun x => (Submodule.mem_torsionBy_iff _ _).mpr (by
            rw [← map_zsmul, hX x, map_zero]))
      map_add' := fun h₁ h₂ => by ext x; simp
      map_smul' := fun c h => by ext x; rfl }
    (by ext h x; simp)
    (by ext f x; simp)

/-- **Domain reindexing** for the Hom-side iso: `Ĥ⁻¹(G,A) = kernel (tateH0Norm A)`
identified with `tateCohomology A (0-1)` via `tateCohomologyNegOneIso` (inverted)
and the degree bookkeeping `-1 = 0-1`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
noncomputable def homSideDomEquiv (A : Rep ℤ G) :
    ↥(CategoryTheory.Limits.kernel (CFT.Foundations.tateH0Norm A))
      ≃ₗ[ℤ] tateCohomology A (0 - 1) :=
  ((CFT.Foundations.tateCohomologyNegOneIso A).symm ≪≫
    eqToIso (congrArg (tateCohomology A)
      (by norm_num : (-1 : ℤ) = 0 - 1))).toLinearEquiv

/-- **Codomain object iso** for the Hom-side iso: the *nice* `#G`-torsion module
`(ℚ/ℤ)[#G] = torsionBy ℤ (ℚ/ℤ) #G` (as a `ModuleCat ℤ` object) identified with
`Ĥ⁻¹(G,ℚ/ℤ) = tateCohomology QZMod (0+(-0-1))`, using `qzTorsionBy_eq_kerNorm`
to rewrite it as `ker(QZMod.ρ.norm)` and then `qzNegOneKerIso`.

Kept as a `ModuleCat` iso (not fused into the linear-map space) so that the
monoidal-closed bridge `ModuleCat.homLinearEquiv` is only ever applied at the
nice torsion codomain `(ℚ/ℤ)[#G]` — whose canonical submodule `Module ℤ` structure
synthesises `SMulCommClass ℤ ℤ` without the `ℤ`-linear diamond that the
`ModuleCat.isModule` structure on `tateCohomology QZMod` would trigger (cf. the
corresponding step in `CFT.FiniteReciprocity.tnZeroDual`). The change of the
internal-hom codomain object to `Ĥ⁻¹(G,ℚ/ℤ)` is then performed with `ihom.mapIso`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
noncomputable def qzTorsionIso :
    ModuleCat.of ℤ (↥(Submodule.torsionBy ℤ (QZMod (G := G)).V (Nat.card G : ℤ)))
      ≅ tateCohomology (QZMod (G := G)) (0 + (-0 - 1)) :=
  (LinearEquiv.ofEq _ _ (qzTorsionBy_eq_kerNorm (G := G))).toModuleIso ≪≫
    qzNegOneKerIso (G := G)

/-- **Codomain reindexing** for the Hom-side iso (linear-equiv form of
`qzTorsionIso`): the `#G`-torsion subgroup `(ℚ/ℤ)[#G]` identified with
`Ĥ⁻¹(G,ℚ/ℤ) = tateCohomology QZMod (0+(-0-1))`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
noncomputable def homSideCodEquiv :
    ↥(Submodule.torsionBy ℤ (QZMod (G := G)).V (Nat.card G : ℤ))
      ≃ₗ[ℤ] tateCohomology (QZMod (G := G)) (0 + (-0 - 1)) :=
  (qzTorsionIso (G := G)).toLinearEquiv

/-- **The Hom-side internal-hom linear equivalence** underlying `homSideIsoQZ`,
over the *nice* torsion codomain `T = (ℚ/ℤ)[#G]`
(`tate-nakayama-1-1-1-1-2-2-1-3`):
`(ihom Ĥ⁻¹(G,A)).obj T ≃ₗ (K →ₗ ℚ/ℤ)`, with `K = kernel (tateH0Norm A)`. Chains
the monoidal-closed bridge `ModuleCat.homLinearEquiv` (applied at the nice `T`,
avoiding the `ℤ`-linear diamond), the domain reindexing `homSideDomEquiv`
through `LinearEquiv.arrowCongr`, and the torsion factoring `qzTorsionArrowEquiv`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
noncomputable def homSideHomEquiv (A : Rep ℤ G) :
    ↥((ihom (tateCohomology A (0 - 1))).obj
        (ModuleCat.of ℤ (↥(Submodule.torsionBy ℤ (QZMod (G := G)).V (Nat.card G : ℤ)))))
      ≃ₗ[ℤ] (↥(CategoryTheory.Limits.kernel (CFT.Foundations.tateH0Norm A))
          →ₗ[ℤ] (QZMod (G := G)).V) :=
  ModuleCat.homLinearEquiv.trans
    ((LinearEquiv.arrowCongr (homSideDomEquiv A)
        (LinearEquiv.refl ℤ
          ↥(Submodule.torsionBy ℤ (QZMod (G := G)).V (Nat.card G : ℤ)))).symm.trans
      (qzTorsionArrowEquiv
        (↥(CategoryTheory.Limits.kernel (CFT.Foundations.tateH0Norm A)))
        (kernelTateH0Norm_card_smul A)))

/-- **The Hom-side iso** `homSideIsoQZ` (`tate-nakayama-1-1-1-1-2-2-1-3`;
blueprint.tex `tn:duality-QZ`, Case i = 0, ~L3494–3533):

    homSideIsoQZ A :
      ModuleCat.of ℤ (↥(kernel (tateH0Norm A)) →ₗ[ℤ] (QZMod).V)
        ≅ (ihom Ĥ⁻¹(G,A)).obj Ĥ⁻¹(G,ℚ/ℤ)

identifying the Hom side `Hom(ₙA/I_G A, ℚ/ℤ)` of the degree-0 factorization
square with the internal-hom target of `dualityAdjointQZ A 0`. Built by
identifying the linear-map space with the internal hom over the nice torsion
codomain `T` (`homSideHomEquiv`), then changing the internal-hom codomain from
`T` to `Ĥ⁻¹(G,ℚ/ℤ)` via `ihom.mapIso qzTorsionIso`. Definition-only (the
factorization square is proved in `tate-nakayama-1-1-1-1-2-2-2`). -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
noncomputable def homSideIsoQZ (A : Rep ℤ G) :
    ModuleCat.of ℤ (↥(CategoryTheory.Limits.kernel (CFT.Foundations.tateH0Norm A))
        →ₗ[ℤ] (QZMod (G := G)).V)
      ≅ (ihom (tateCohomology A (0 - 1))).obj
          (tateCohomology (QZMod (G := G)) (0 + (-0 - 1))) :=
  (homSideHomEquiv A).toModuleIso.symm ≪≫
    (ihom (tateCohomology A (0 - 1))).mapIso (qzTorsionIso (G := G))

/-- **Element-level (transposed-evaluation) description of `homSideIsoQZ`**
(`tate-nakayama-1-1-1-1-2-2-1-3`). For a linear map `φ : K →ₗ ℚ/ℤ` (with
`K = kernel (tateH0Norm A)`), the internal-hom element `(homSideIsoQZ A).hom φ`,
as a morphism `Ĥ⁻¹(G,A) ⟶ Ĥ⁻¹(G,ℚ/ℤ)` in `ModuleCat ℤ`, has underlying linear map
sending `x` to the transposed value:
reindex `x` back to `K` (`homSideDomEquiv.symm`), apply `φ` landing in the
`#G`-torsion subgroup (`qzTorsionArrowEquiv.symm φ`), then reindex the value into
`Ĥ⁻¹(G,ℚ/ℤ)` (`homSideCodEquiv`). This is the concrete form the factorization
square proof `tate-nakayama-1-1-1-1-2-2-2` consumes. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma homSideIsoQZ_hom_apply (A : Rep ℤ G)
    (φ : ↥(CategoryTheory.Limits.kernel (CFT.Foundations.tateH0Norm A))
        →ₗ[ℤ] (QZMod (G := G)).V)
    (x : tateCohomology A (0 - 1)) :
    ((homSideIsoQZ A).hom.hom φ).hom x
      = homSideCodEquiv (G := G)
          ((qzTorsionArrowEquiv
              (↥(CategoryTheory.Limits.kernel (CFT.Foundations.tateH0Norm A)))
              (kernelTateH0Norm_card_smul A)).symm φ ((homSideDomEquiv A).symm x)) := by
  rfl

/-! ## The concrete compatible first-slot induced pairing `φ'` (`tn:duality-QZ`, Case i=0)

The intermediate lemma `tateCup_evalPairing_zero_negOne_shift` holds for *any*
first-slot pairing `φ'`. Here we pin down the canonical compatible choice, the
map `φ' : Aᵛ ⊗ A₋₁ ⟶ (ℚ/ℤ)₋₁` obtained by descending `evalPairing A QZMod` along
the paired down-shift short exact sequences `SB = shiftDownShortComplex A` (second
slot) and `SC = shiftDownShortComplex QZMod` (target). It is built from the
middle-level pairing `evalPairingIndMid : Aᵛ ⊗ Ind_G(A) ⟶ Ind_G(ℚ/ℤ)` by lifting
to the kernels `A₋₁ = ker ν_A`, `(ℚ/ℤ)₋₁ = ker ν_{ℚ/ℤ}`, using the pairing-square
compatibility of `evalPairingIndMid` with the norm maps. -/

open CFT.Foundations (ind indMap normHom indTensorRightIso)

/-- **Middle-level induced evaluation pairing** `Aᵛ ⊗ Ind_G(A) ⟶ Ind_G(ℚ/ℤ)`
(`tn:duality-QZ`, Case i=0), the pairing on the induced middles of the two
down-shift sequences. Built categorically (avoiding element construction) as the
braiding to put `Ind_G(A)` on the left, the projection-formula strength iso
`Ind_G(A) ⊗ Aᵛ ≅ Ind_G(A ⊗ Aᵛ)`, and `Ind_G(-)` of the (braided) evaluation
pairing `A ⊗ Aᵛ ⟶ ℚ/ℤ`. -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0 (~L3494–3533)
noncomputable def evalPairingIndMid (A : Rep ℤ G) :
    (Rep.ihom A).obj (QZMod (G := G)) ⊗ ind A ⟶ ind (QZMod (G := G)) :=
  (β_ ((Rep.ihom A).obj QZMod) (ind A)).hom ≫
    (indTensorRightIso A ((Rep.ihom A).obj QZMod)).hom ≫
      indMap ((β_ A ((Rep.ihom A).obj QZMod)).hom ≫ evalPairing A QZMod)

/-- **Pairing-square compatibility with the norm maps** (`hφ''`): the middle
pairing descends `evalPairing A QZMod` along the norm maps of `SB`/`SC`, i.e.
`evalPairingIndMid A ≫ ν_{ℚ/ℤ} = (𝟙 ⊗ ν_A) ≫ evalPairing A QZMod`. Both sides send
`f ⊗ x` to `∑_σ f(x σ)`; proved categorically from norm naturality, the
strength/norm square, and braiding naturality (`ℚ/ℤ` trivial so no twist). -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0 (~L3494–3533)
lemma evalPairingIndMid_norm_comm (A : Rep ℤ G) :
    evalPairingIndMid A ≫ normHom (QZMod (G := G))
      = (𝟙 ((Rep.ihom A).obj (QZMod (G := G))) ⊗ₘ normHom A) ≫ evalPairing A QZMod := by
  rw [MonoidalCategory.id_tensorHom, evalPairingIndMid]
  slice_lhs 3 4 => rw [Foundations.indMap_comp_normHom]
  slice_lhs 2 3 => rw [Foundations.indTensorRightIso_hom_comp_normHom]
  slice_lhs 2 3 => rw [BraidedCategory.braiding_naturality_left]
  slice_lhs 1 2 => rw [SymmetricCategory.symmetry]
  rw [Category.id_comp]

/-- **The concrete compatible first-slot induced pairing** `φ'`
(`tate-nakayama-1-1-1-1-1-2-1`): the map `Aᵛ ⊗ A₋₁ ⟶ (ℚ/ℤ)₋₁` descending
`evalPairing A QZMod` along the paired down-shift short exact sequences
`SB = shiftDownShortComplex A` and `SC = shiftDownShortComplex QZMod`. It is the
kernel lift of the composite `(𝟙 ⊗ (A₋₁ ↪ Ind_G A)) ≫ evalPairingIndMid A`, which
lands in `ker ν_{ℚ/ℤ} = (ℚ/ℤ)₋₁` by `evalPairingIndMid_norm_comm` and
`kernel.condition`. This is the canonical `φ'` for `tateCup_evalPairing_zero_negOne_shift`. -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0 (~L3494–3533)
noncomputable def evalPairingShiftDown (A : Rep ℤ G) :
    (Rep.ihom A).obj (QZMod (G := G)) ⊗ Limits.kernel (normHom A) ⟶
      Limits.kernel (normHom (QZMod (G := G))) :=
  Limits.kernel.lift (normHom (QZMod (G := G)))
    ((𝟙 ((Rep.ihom A).obj (QZMod (G := G))) ⊗ₘ Limits.kernel.ι (normHom A)) ≫
      evalPairingIndMid A)
    (by
      have hk : Limits.kernel.ι (normHom A) ≫ normHom A = 0 := Limits.kernel.condition _
      rw [Category.assoc, evalPairingIndMid_norm_comm, ← Category.assoc,
        MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hk,
        MonoidalCategory.id_tensorHom, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp])

/-- **Pairing-square compatibility of `φ'` with the sub-object inclusions** (`hφ'`):
`evalPairingShiftDown A` is the map descending `evalPairingIndMid A` to the kernels,
i.e. `φ' ≫ ((ℚ/ℤ)₋₁ ↪ Ind_G(ℚ/ℤ)) = (𝟙 ⊗ (A₋₁ ↪ Ind_G A)) ≫ evalPairingIndMid A`.
Together with `evalPairingIndMid_norm_comm` this is the pairing square witnessing
that `evalPairingShiftDown A` descends `evalPairing A QZMod` along `(SB, SC)`. -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0 (~L3494–3533)
lemma evalPairingShiftDown_comm (A : Rep ℤ G) :
    evalPairingShiftDown A ≫ Limits.kernel.ι (normHom (QZMod (G := G)))
      = (𝟙 ((Rep.ihom A).obj (QZMod (G := G))) ⊗ₘ Limits.kernel.ι (normHom A)) ≫
          evalPairingIndMid A :=
  Limits.kernel.lift_ι _ _ _

-- The pure-tensor evaluation formula `evalPairing_hom_tmul` (`(evalPairing A B).hom
-- (f ⊗ₜ a) = f a`) lives at its single source of truth `CFT.Cup.evalPairing_hom_tmul`
-- (`CFT/Cup/TateAssocShiftRight.lean`, next to the `evalPairing` definition); it is
-- consumed here and by `NakayamaPairingGroupIso` / `ProfiniteCup.LayerEvalPairingBridge`.

set_option backward.isDefEq.respectTransparency.types false in
/-- **Module-level (`k = ℤ`) evaluation formula for the concrete first-slot pairing** `φ'`
(`tate-nakayama-1-1-1-1-1-2-3-3-1`; blueprint.tex `tn:duality-QZ`, "Case i = 0", ~L3494–3533).
Composing the concrete first-slot pairing `φ' = evalPairingShiftDown A` with the kernel
inclusion `(ℚ/ℤ)₋₁ ↪ Ind_G(ℚ/ℤ)` and evaluating on a pure tensor `f ⊗ₜ ā` gives the
induced function `σ ↦ f (a σ)`, where `a = (A₋₁ ↪ Ind_G A).hom ā : G → A` is `ā`'s
underlying family. This is the elementwise `(f, ā) ↦ f(a)` content of the `i = 0` case.

The proof pushes the outer kernel inclusion through the pairing square
(`evalPairingShiftDown_comm`), unfolds `evalPairingIndMid` (braiding, `indTensorRightIso`,
`indMap`), and telescopes the braided evaluation `β_{A,Aᵛ} ≫ evalPairing A QZMod` to the
monoidal-closed counit `ihom.ev A` by symmetry — the last step sidesteps the
`ModuleCat ℤ`-linear diamond on `A ⊗ Aᵛ` that a direct rewrite of the inner braiding
would trigger.

The first slot `f` is typed as the internal-hom carrier `↑((Rep.ihom A).obj QZMod)`,
spelled with the explicit `hV2` module instances on `A.V`, `QZMod.V` (the LinearMap
form `↑A →ₗ[ℤ] ↑QZMod` that TC would otherwise elaborate uses `AddCommGroup.toIntModule`,
not the `ModuleCat.isModule`/`hV2` instance the tensor object was built with); likewise
the pure tensor uses the explicit `@TensorProduct.tmul … hV2 hV2`. These are exactly the
`ModuleCat ℤ` diamonds documented on `evalPairing_hom_tmul`, forced to the correct branch
so that the standalone `k = ℤ` statement elaborates. -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0 (~L3494–3533)
lemma evalPairingShiftDown_iota_hom_tmul (A : Rep ℤ G)
    (f : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) A.V (QZMod (G := G)).V
        A.hV1.toAddCommMonoid (QZMod (G := G)).hV1.toAddCommMonoid A.hV2 (QZMod (G := G)).hV2)
    (ā : (Limits.kernel (normHom A)).V) :
    (Limits.kernel.ι (normHom (QZMod (G := G)))).hom
        ((evalPairingShiftDown A).hom
          (@TensorProduct.tmul ℤ _
            (((Rep.ihom A).obj (QZMod (G := G))).V)
            ((Limits.kernel (normHom A)).V)
            _ _
            ((Rep.ihom A).obj (QZMod (G := G))).hV2
            (Limits.kernel (normHom A)).hV2
            f ā))
      = fun σ => f ((Limits.kernel.ι (normHom A)).hom ā σ) := by
  -- Push the outer kernel inclusion through the pairing square `hφ'`
  -- (`evalPairingShiftDown_comm`): `φ' ≫ ι = (𝟙 ⊗ ι_A) ≫ evalPairingIndMid A`.
  -- Stated `∀ Y` so the diamond-sensitive pure tensor never has to be re-typed here.
  have key : ∀ Y : (((Rep.ihom A).obj (QZMod (G := G))) ⊗ Limits.kernel (normHom A)).V,
      (Limits.kernel.ι (normHom (QZMod (G := G)))).hom ((evalPairingShiftDown A).hom Y)
        = (evalPairingIndMid A).hom
            ((𝟙 ((Rep.ihom A).obj (QZMod (G := G))) ⊗ₘ Limits.kernel.ι (normHom A)).hom Y) := by
    intro Y
    rw [show (Limits.kernel.ι (normHom (QZMod (G := G)))).hom ((evalPairingShiftDown A).hom Y)
        = (evalPairingShiftDown A ≫ Limits.kernel.ι (normHom (QZMod (G := G)))).hom Y from rfl,
      evalPairingShiftDown_comm A]
    rfl
  rw [key]
  -- The braided evaluation `β_{A,Aᵛ} ≫ evalPairing A QZMod` telescopes (symmetry) to the
  -- monoidal-closed counit `ihom.ev A`, sidestepping the `ℤ`-module diamond on `A ⊗ Aᵛ`
  -- that a direct rewrite of the inner braiding would trigger.
  have hg : (β_ A ((Rep.ihom A).obj (QZMod (G := G)))).hom ≫ evalPairing A (QZMod (G := G))
      = (ihom.ev A).app (QZMod (G := G)) := by
    rw [evalPairing, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  -- Unfold `evalPairingIndMid` and compute pointwise at `σ`; the pure tensor is now
  -- attacked in place by the tensor/braiding/induced apply-lemmas (no re-typing).
  funext σ
  rw [evalPairingIndMid, hg]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.hom_tensorHom,
    Rep.hom_id,
    Rep.hom_braiding,
    Representation.Equiv.coe_toIntertwiningMap,
    Foundations.indMap_hom_apply]
  -- Remaining goal: `((ihom.ev A).app QZMod).hom (xσ ⊗ₜ f) = f (xσ)` (counit `a ⊗ φ ↦ φ a`).
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- **The cup family `σ ↦ f(a σ)` is constant** (`tate-nakayama-1-1-1-1-1-2-3-3-2-2`;
blueprint.tex `tn:duality-QZ`, "Case i = 0", ~L3494–3533, the `(f, ā) ↦ f(a)` value
and its well-definedness). This is the codomain-collapse step: the induced family
`x = fun σ => f((kernel.ι (normHom A)).hom ā.1 σ)` produced by the `i = 0` cup lands in
`(ℚ/ℤ)₋₁ = ker(normHom QZMod) ⊆ Ind_G(ℚ/ℤ)`, but under the coefficient identification
`Ĥ⁻¹(G, ℚ/ℤ) ≅ ℚ/ℤ` (for the *trivial* module `QZMod`) it collapses to the single
scalar `f((kernel.ι (normHom A)).hom ā.1 1) = f(a)` that `phi0Pairing` produces.

The collapse holds *pointwise, before any cohomology transport*: with
`y := (kernel.ι (normHom A)).hom ā.1 ∈ Ind_G(A) = (G → A)`, invariance of `ā` in
`(shiftDownShortComplex A).X₁ = ker(normHom A)` transports (equivariance of the kernel
inclusion, `Rep.hom_comm_apply`) to `(ind A).ρ σ y = y`, whence the induced-action
formula `ind_ρ_apply` gives `y σ = A.ρ σ (y 1)`; and invariance of `f` in the ihom of
the *trivial* `QZMod` (`ihom_obj_ρ_apply` with `QZMod.ρ σ = id`) gives
`f (A.ρ σ v) = f v`. Combining, `f (y σ) = f (A.ρ σ (y 1)) = f (y 1)`. Fully proved. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma evalPairingShiftDown_family_const (A : Rep ℤ G)
    (f : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) A.V (QZMod (G := G)).V
        A.hV1.toAddCommMonoid (QZMod (G := G)).hV1.toAddCommMonoid A.hV2 (QZMod (G := G)).hV2)
    (hf : f ∈ (((Rep.ihom A).obj (QZMod (G := G))).ρ).invariants)
    (ā : @Representation.invariants ℤ G (shiftDownShortComplex A).X₁.V _ _ _
        (shiftDownShortComplex A).X₁.hV2 (shiftDownShortComplex A).X₁.ρ) :
    (fun σ => f ((Limits.kernel.ι (normHom A)).hom ā.1 σ))
      = fun _ => f ((Limits.kernel.ι (normHom A)).hom ā.1 1) := by
  -- The underlying induced family `y = (kernel.ι (normHom A)).hom ā.1 : G → A`.
  set y := (Limits.kernel.ι (normHom A)).hom ā.1 with hy
  -- `y` is `(ind A).ρ`-invariant: the kernel inclusion is equivariant and `ā` is invariant.
  have hyinv : ∀ σ : G, (Foundations.ind A).ρ σ y = y := by
    intro σ
    have h1 := Rep.hom_comm_apply (shiftDownShortComplex A).f σ ā.1
    rw [ā.2 σ] at h1
    exact h1.symm
  -- Induced-action formula: `y σ = A.ρ σ (y 1)`.
  have hyeval : ∀ σ : G, y σ = A.ρ σ (y 1) := by
    intro σ
    have hev := congrFun (hyinv σ) σ
    rw [CFT.Foundations.ind_ρ_apply, inv_mul_cancel] at hev
    exact hev.symm
  -- `f` invariance for the trivial module `QZMod`: `f (A.ρ σ v) = f v`.
  have hfinv : ∀ (σ : G) (v : A.V), f (A.ρ σ v) = f v := by
    intro σ v
    have h0 : (@Representation.linHom ℤ G A.V (QZMod (G := G)).V _ _
        A.hV1.toAddCommMonoid A.hV2 (QZMod (G := G)).hV1.toAddCommMonoid (QZMod (G := G)).hV2
        A.ρ (QZMod (G := G)).ρ) σ⁻¹ f = f := hf σ⁻¹
    have hev := DFunLike.congr_fun h0 v
    simp only [Representation.linHom_apply, LinearMap.comp_apply, inv_inv] at hev
    simpa using hev
  funext σ
  rw [hyeval σ, hfinv σ (y 1)]

/-- **Norm of a coordinate-`1` induced element of `Ind_G(ℚ/ℤ)` is the constant family**
(`tn:duality-QZ`, Case i = 0, ~L3494–3533, codomain seam step). For the *trivial*
module `QZMod`, the group norm `N_G` of the induced element `Pi.single 1 c` (value `c`
at the identity coordinate, `0` elsewhere) is the constant family `fun _ => c`. This is
the QZMod-side seam computation the negative dimension-shift connecting map needs: the
norm-lift `negSeamNorm` of the section-lift `Pi.single 1 c` of a norm-kernel class `c`
is the constant family `c`. Proved via the coordinatewise norm formula on `Ind_G`
(`CFT.Foundations.norm_ind_apply`), where only the `g = τ` summand survives
(`Pi.single` vanishes off the identity coordinate) and the trivial action collapses
`QZMod.ρ τ c = c`. Fully proved. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma norm_ind_single_QZMod [DecidableEq G] (c : (QZMod (G := G)).V) :
    Representation.norm (ind (QZMod (G := G))).ρ (Pi.single 1 c) = fun _ => c := by
  funext τ
  rw [CFT.Foundations.norm_ind_apply]
  rw [Finset.sum_eq_single τ]
  · rw [inv_mul_cancel, Pi.single_eq_same, Representation.isTrivial_apply]
  · intro g _ hg
    rw [Pi.single_eq_of_ne, map_zero]
    intro he
    exact hg (inv_mul_eq_one.1 he)
  · intro h
    exact absurd (Finset.mem_univ τ) h

omit [Finite G] in
/-- **Coinvariants of a trivial module have no augmentation** (`tn:duality-QZ`,
Case i = 0, ~L3494–3533, codomain step). For a *trivial* representation `ρ` the
augmentation submodule `I_G V = Coinvariants.ker ρ` is `⊥`: it is generated by the
elements `ρ g x - x`, all of which vanish since `ρ g x = x`. Hence
`Coinvariants.mk ρ : V → V_G` is injective (its kernel is `⊥`), so the coinvariants
`V_G` collapse back to the scalar module `V` — the concrete fact behind the
`Ĥ⁻¹(G, ℚ/ℤ) ≅ ℚ/ℤ` codomain identification for the *trivial* module `QZMod`
(where `I_G(ℚ/ℤ) = 0`, so the coinvariant class `[f(a)]` is just the scalar
`f(a)`). Fully proved. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533): I_G(ℚ/ℤ) = 0 for trivial ℚ/ℤ
lemma coinvariantsKer_eq_bot_of_isTrivial {V : Type*} [AddCommGroup V] [Module ℤ V]
    (ρ : Representation ℤ G V) [ρ.IsTrivial] :
    Representation.Coinvariants.ker ρ = ⊥ := by
  rw [Representation.Coinvariants.ker, Submodule.span_eq_bot]
  rintro x ⟨⟨g, v⟩, rfl⟩
  simp [Representation.isTrivial_apply]

omit [Finite G] in
/-- **`Coinvariants.mk` is injective for a trivial module** (`tn:duality-QZ`, Case i = 0).
Immediate from `coinvariantsKer_eq_bot_of_isTrivial`: the quotient map by `⊥` is
injective. This is the map collapsing the value-at-identity coinvariant class of the
cup family back to the scalar `f(a)` on the trivial-module codomain `QZMod`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma coinvariantsMk_injective_of_isTrivial {V : Type*} [AddCommGroup V] [Module ℤ V]
    (ρ : Representation ℤ G V) [ρ.IsTrivial] :
    Function.Injective (Representation.Coinvariants.mk ρ) := by
  intro x y hxy
  have h := (Representation.Coinvariants.mk_eq_iff ρ).1 hxy
  rw [coinvariantsKer_eq_bot_of_isTrivial ρ, Submodule.mem_bot, sub_eq_zero] at h
  exact h

/-- **Value side of the QZMod codomain seam transport** (`tn:duality-QZ`, Case i = 0,
~L3494–3533). Reading the explicit degree-`(-1)` Tate class `tateNegOneClass QZMod c hc`
of a norm-kernel scalar `c` (i.e. `N_G c = |G|•c = 0` for the trivial `QZMod`) through the
source representative iso `tateCohomologyNegOneIsoKerNorm QZMod` returns the
value-at-identity coinvariant class `[c] = Coinvariants.mk QZMod.ρ c ∈ (ℚ/ℤ)_G`.

This is the fully-proved *value half* of the codomain seam transport: it composes the
reference value lemma `tateCohomologyNegOneIsoKerNorm_moduleCatHomologyClass QZMod`
through `tateCohomologyNegOneIso_trans_kernelTateToKerNorm` (which identifies
`tateCohomologyNegOneIsoKerNorm A = tateCohomologyNegOneIso A ≪≫ kernelTateToKerNorm A`).
The remaining *seam half* — that the down-shift connecting map `TateCohomology.δ (-1)` carries
`tateNegOneClass QZMod c hc` to the class of the constant family `fun _ => c` in
`Ĥ⁰((ℚ/ℤ)₋₁)` — is `tateNakayama_QZMod_seam_const_family` below (deferred). -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma tateCohomologyNegOneIsoKerNorm_tateNegOneClass_QZMod (c : (QZMod (G := G)).V)
    (hc : Representation.norm (QZMod (G := G)).ρ c = 0) :
    ((CFT.Foundations.tateCohomologyNegOneIsoKerNorm (QZMod (G := G))).hom.hom
        (CFT.Foundations.tateNegOneClass (QZMod (G := G)) c hc)).1
      = Representation.Coinvariants.mk (QZMod (G := G)).ρ c := by
  have h := CFT.Foundations.tateCohomologyNegOneIsoKerNorm_moduleCatHomologyClass
    (QZMod (G := G)) c hc
  rw [CFT.Foundations.tateCohomologyNegOneIso_trans_kernelTateToKerNorm] at h
  exact congrArg Subtype.val h

set_option linter.unusedDecidableInType false in
/-- **QZMod-side seam identity: `TateCohomology.δ (-1)` carries `tateNegOneClass QZMod c hc` to the
constant norm-kernel family** (`tate-nakayama-1-1-1-1-1-2-3-3-2-2-1`; blueprint.tex
`tn:duality-QZ`, "Case i = 0", ~L3494-3533, the codomain identification).

For the *trivial* module `QZMod` and a norm-kernel scalar `c` (`N_G c = 0`), the
down-shift Tate connecting map `TateCohomology.δ (shiftDownShortComplex_shortExact QZMod) (-1)`
sends the explicit degree-`(-1)` class `tateNegOneClass QZMod c hc` to the norm-quotient
class (through `tateCohomologyIsoNormQuotient (QZMod)_-1`) of any invariant norm-kernel
element `y₁` whose induced family is the constant family `fun _ => c`. Proof via the
general seam square `tateCohomologyNegOneIso_comp_tateNegSeamBottom`, the source value
lemma, `norm_ind_single_QZMod`/`normHom_hom_single`, and the well-definedness chase
`negSeam_pullback_diff_mem_norm_range`/`negSeam_cokernel_pi_norm_range`. Fully proved. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494-3533)
theorem tateNakayama_QZMod_seam_const_family [DecidableEq G] (c : (QZMod (G := G)).V)
    (hc : Representation.norm (QZMod (G := G)).ρ c = 0)
    (y₁ : (shiftDownShortComplex (QZMod (G := G))).X₁.V)
    (hy₁inv : y₁ ∈ @Representation.invariants ℤ G
        (shiftDownShortComplex (QZMod (G := G))).X₁.V _ _ _
        (shiftDownShortComplex (QZMod (G := G))).X₁.hV2
        (shiftDownShortComplex (QZMod (G := G))).X₁.ρ)
    (hy₁ : (Limits.kernel.ι (normHom (QZMod (G := G)))).hom y₁ = fun _ => c) :
    (CFT.Foundations.tateCohomologyIsoNormQuotient
          (shiftDownShortComplex (QZMod (G := G))).X₁).hom.hom
        ((TateCohomology.δ (shiftDownShortComplex_shortExact (QZMod (G := G))) (-1)).hom
          (CFT.Foundations.tateNegOneClass (shiftDownShortComplex (QZMod (G := G))).X₃ c hc))
      = (Limits.cokernel.π
            (CFT.Foundations.tateH0Norm (shiftDownShortComplex (QZMod (G := G))).X₁)).hom
          ((groupCohomology.H0Iso (shiftDownShortComplex (QZMod (G := G))).X₁).inv.hom
            ⟨y₁, hy₁inv⟩) := by
  -- Length (rule 6): necessary? yes — an explicit cocycle chase through the negative seam
  -- (`negSeamBottom` …); each step is a distinct identification, the seam API of
  -- TateConnectingReprNegSeam is already used, no circularity.
  set hSE := shiftDownShortComplex_shortExact (QZMod (G := G)) with hSEdef
  set κ : LinearMap.ker (CFT.Foundations.normCoinvariantsToInvariants
      (shiftDownShortComplex (QZMod (G := G))).X₃).hom :=
    (CFT.Foundations.kernelTateToKerNorm (shiftDownShortComplex (QZMod (G := G))).X₃).hom.hom
      ((CFT.Foundations.tateCohomologyNegOneIso
          (shiftDownShortComplex (QZMod (G := G))).X₃).hom.hom
        (CFT.Foundations.tateNegOneClass (shiftDownShortComplex (QZMod (G := G))).X₃ c hc))
    with hκ
  have hval1 : κ.1 = Representation.Coinvariants.mk
      (shiftDownShortComplex (QZMod (G := G))).X₃.ρ c := by
    have h := CFT.Foundations.tateCohomologyNegOneIsoKerNorm_moduleCatHomologyClass
      (shiftDownShortComplex (QZMod (G := G))).X₃ c hc
    have hκ2 : κ = ((CFT.Foundations.tateCohomologyNegOneIso
          (shiftDownShortComplex (QZMod (G := G))).X₃).hom
        ≫ (CFT.Foundations.kernelTateToKerNorm
          (shiftDownShortComplex (QZMod (G := G))).X₃).hom).hom
        (CFT.Foundations.tateNegOneClass (shiftDownShortComplex (QZMod (G := G))).X₃ c hc) := by
      rw [hκ, ModuleCat.comp_apply]
    rw [hκ2]
    exact congrArg Subtype.val h
  have hsq := CFT.Foundations.tateCohomologyNegOneIso_comp_tateNegSeamBottom hSE
  have happ := congrArg
    (fun m => m.hom (CFT.Foundations.tateNegOneClass
      (shiftDownShortComplex (QZMod (G := G))).X₃ c hc)) hsq
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  refine happ.symm.trans ?_
  simp only [CFT.Foundations.tateNegSeamBottom, ModuleCat.comp_apply]
  rw [← hκ]
  change (Limits.cokernel.π (CFT.Foundations.tateH0Norm
        (shiftDownShortComplex (QZMod (G := G))).X₁)).hom
        (CFT.Foundations.negSeamPullbackH0 hSE κ)
      = (Limits.cokernel.π (CFT.Foundations.tateH0Norm
          (shiftDownShortComplex (QZMod (G := G))).X₁)).hom
          ((groupCohomology.H0Iso (shiftDownShortComplex (QZMod (G := G))).X₁).inv.hom
            ⟨y₁, hy₁inv⟩)
  set s : (shiftDownShortComplex (QZMod (G := G))).X₂.V := Pi.single (1 : G) c with hs
  have hf : (shiftDownShortComplex (QZMod (G := G))).f.hom
        (CFT.Foundations.negSeamPullback hSE κ - y₁)
      = Representation.norm (shiftDownShortComplex (QZMod (G := G))).X₂.ρ
          (CFT.Foundations.negSeamLift hSE κ.1 - s) := by
    rw [map_sub, CFT.Foundations.negSeamPullback_spec, map_sub]
    refine congrArg₂ _ rfl ?_
    change (Limits.kernel.ι (normHom (QZMod (G := G)))).hom y₁
        = Representation.norm (shiftDownShortComplex (QZMod (G := G))).X₂.ρ s
    rw [hy₁, hs]
    exact (norm_ind_single_QZMod c).symm
  have hg : Representation.Coinvariants.mk (shiftDownShortComplex (QZMod (G := G))).X₃.ρ
        ((shiftDownShortComplex (QZMod (G := G))).g.hom
          (CFT.Foundations.negSeamLift hSE κ.1 - s)) = 0 := by
    rw [map_sub, map_sub, CFT.Foundations.negSeamLift_g_mk hSE κ.1]
    have hgs : (shiftDownShortComplex (QZMod (G := G))).g.hom s = c := by
      rw [hs]
      change (normHom (QZMod (G := G))).hom (Pi.single (1 : G) c) = c
      rw [CFT.Foundations.normHom_hom_apply]
      simp
    rw [hgs, hval1]
    exact sub_self _
  obtain ⟨w, hw⟩ := CFT.Foundations.negSeam_pullback_diff_mem_norm_range hSE
    (d₁ := CFT.Foundations.negSeamPullback hSE κ - y₁)
    (c := CFT.Foundations.negSeamLift hSE κ.1 - s) hf hg
  have hmem : (CFT.Foundations.negSeamPullback hSE κ - y₁)
      ∈ @Representation.invariants ℤ G
        (shiftDownShortComplex (QZMod (G := G))).X₁.V _ _ _
        (shiftDownShortComplex (QZMod (G := G))).X₁.hV2
        (shiftDownShortComplex (QZMod (G := G))).X₁.ρ :=
    sub_mem (CFT.Foundations.negSeamPullback_mem_invariants hSE κ) hy₁inv
  have hkey := CFT.Foundations.negSeam_cokernel_pi_norm_range _ hmem hw
  have hlin :
      (Limits.cokernel.π (CFT.Foundations.tateH0Norm
          (shiftDownShortComplex (QZMod (G := G))).X₁)).hom
          (CFT.Foundations.negSeamPullbackH0 hSE κ)
        - (Limits.cokernel.π (CFT.Foundations.tateH0Norm
            (shiftDownShortComplex (QZMod (G := G))).X₁)).hom
            ((groupCohomology.H0Iso (shiftDownShortComplex (QZMod (G := G))).X₁).inv.hom
              ⟨y₁, hy₁inv⟩)
      = (Limits.cokernel.π (CFT.Foundations.tateH0Norm
            (shiftDownShortComplex (QZMod (G := G))).X₁)).hom
          ((groupCohomology.H0Iso (shiftDownShortComplex (QZMod (G := G))).X₁).inv.hom
            ⟨_, hmem⟩) := by
    rw [← map_sub]
    congr 1
    rw [CFT.Foundations.negSeamPullbackH0, ← map_sub]
    congr 1
  rw [hkey, sub_eq_zero] at hlin
  exact hlin

set_option linter.unusedDecidableInType false in
/-- **QZMod-side seam transport: constant norm-kernel family ↦ value-at-identity
coinvariant class** (`tate-nakayama-1-1-1-1-1-2-3-3-2-2-1`; blueprint.tex `tn:duality-QZ`,
"Case i = 0", ~L3494-3533). The full codomain seam transport: reading the norm-quotient
class `ζ` of the constant family `fun _ => c` in `Ĥ⁰((ℚ/ℤ)₋₁)` back through the down-shift
Tate connecting map and the source representative iso `tateCohomologyNegOneIsoKerNorm QZMod`
yields the value-at-identity coinvariant class `[c] = Coinvariants.mk QZMod.ρ c ∈ (ℚ/ℤ)_G`.

Stated existentially: there is a degree-`(-1)` class `z` (namely `tateNegOneClass QZMod c hc`)
whose down-shift connecting image is `ζ` and whose norm-kernel representative value is `[c]`.
Since the middle `Ind_G(ℚ/ℤ)` is Tate-acyclic the connecting map is an isomorphism, so this
`z` is the unique seam-preimage of `ζ`. Combines the seam identity
`tateNakayama_QZMod_seam_const_family` with the value lemma
`tateCohomologyNegOneIsoKerNorm_tateNegOneClass_QZMod`. Fully proved. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494-3533)
theorem tateNakayama_QZMod_seam_transport [DecidableEq G] (c : (QZMod (G := G)).V)
    (hc : Representation.norm (QZMod (G := G)).ρ c = 0)
    (y₁ : (shiftDownShortComplex (QZMod (G := G))).X₁.V)
    (hy₁inv : y₁ ∈ @Representation.invariants ℤ G
        (shiftDownShortComplex (QZMod (G := G))).X₁.V _ _ _
        (shiftDownShortComplex (QZMod (G := G))).X₁.hV2
        (shiftDownShortComplex (QZMod (G := G))).X₁.ρ)
    (hy₁ : (Limits.kernel.ι (normHom (QZMod (G := G)))).hom y₁ = fun _ => c) :
    ∃ z : tateCohomology (shiftDownShortComplex (QZMod (G := G))).X₃ (-1),
      (TateCohomology.δ (shiftDownShortComplex_shortExact (QZMod (G := G))) (-1)).hom z
          = (CFT.Foundations.tateCohomologyIsoNormQuotient
              (shiftDownShortComplex (QZMod (G := G))).X₁).inv.hom
              ((Limits.cokernel.π (CFT.Foundations.tateH0Norm
                  (shiftDownShortComplex (QZMod (G := G))).X₁)).hom
                ((groupCohomology.H0Iso (shiftDownShortComplex (QZMod (G := G))).X₁).inv.hom
                  ⟨y₁, hy₁inv⟩))
        ∧ ((CFT.Foundations.tateCohomologyNegOneIsoKerNorm (QZMod (G := G))).hom.hom z).1
          = Representation.Coinvariants.mk (QZMod (G := G)).ρ c := by
  refine ⟨CFT.Foundations.tateNegOneClass (shiftDownShortComplex (QZMod (G := G))).X₃ c hc,
    ?_, ?_⟩
  · rw [← tateNakayama_QZMod_seam_const_family c hc y₁ hy₁inv hy₁,
      ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  · exact tateCohomologyNegOneIsoKerNorm_tateNegOneClass_QZMod c hc

set_option linter.unusedDecidableInType false in
/-- **Final codomain-collapse assembly** (`tate-nakayama-1-1-1-1-1-2-3-3-2-2-2`;
blueprint.tex `tn:duality-QZ`, "Case i = 0", ~L3494–3533). The fully-proved
codomain identification the final assembly (`-3-3-2-3`) consumes: the `i = 0` cup
value `x = fun σ => f((kernel.ι (normHom A)).hom ā.1 σ)`, living in
`(ℚ/ℤ)₋₁ = ker(normHom QZMod) ⊆ Ind_G(ℚ/ℤ)` and represented by a norm-kernel
invariant `y₁`, collapses through the codomain identification `Ĥ⁻¹(G,ℚ/ℤ) ≅ ℚ/ℤ`
to the single scalar `f((kernel.ι (normHom A)).hom ā.1 1) = f(a)` produced by
`phi0Pairing` (with lift `a := a₁ = (kernel.ι (normHom A)).hom ā.1 1`).

Combines the three building blocks:
* `evalPairingShiftDown_family_const` — the cup family is CONSTANT with value
  `c := f((kernel.ι (normHom A)).hom ā.1 1)`, so `y₁`'s underlying family is
  `fun _ => c`;
* `tateNakayama_QZMod_seam_transport` (`-2-2-1`) — the constant norm-kernel family
  transports through the QZMod dimension-shift seam and
  `tateCohomologyNegOneIsoKerNorm QZMod` to the value-at-identity coinvariant class
  `[c] = Coinvariants.mk QZMod.ρ c`;
* `coinvariantsMk_injective_of_isTrivial QZMod.ρ` — since `I_G(ℚ/ℤ) = 0` for the
  trivial module `QZMod`, `Coinvariants.mk QZMod.ρ` is injective, so the coinvariant
  class `[c]` determines the scalar `c` uniquely (last conjunct): any scalar `c'`
  whose coinvariant class equals the transported value must be `c = f(a)`.

Stated existentially: there is a degree-`(-1)` class `z` whose down-shift connecting
image is the cup class `ζ` (the norm-quotient class of `y₁`), whose
`tateCohomologyNegOneIsoKerNorm QZMod` value is `[c]`, and whose scalar (via the
injectivity collapse) is exactly `c = f(a)`. Fully proved — no `sorry`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
theorem evalPairingShiftDown_QZMod_codomain_collapse [DecidableEq G] (A : Rep ℤ G)
    (f : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) A.V (QZMod (G := G)).V
        A.hV1.toAddCommMonoid (QZMod (G := G)).hV1.toAddCommMonoid A.hV2 (QZMod (G := G)).hV2)
    (hf : f ∈ (((Rep.ihom A).obj (QZMod (G := G))).ρ).invariants)
    (ā : @Representation.invariants ℤ G (shiftDownShortComplex A).X₁.V _ _ _
        (shiftDownShortComplex A).X₁.hV2 (shiftDownShortComplex A).X₁.ρ)
    (hc : Representation.norm (QZMod (G := G)).ρ
        (f ((Limits.kernel.ι (normHom A)).hom ā.1 1)) = 0)
    (y₁ : (shiftDownShortComplex (QZMod (G := G))).X₁.V)
    (hy₁inv : y₁ ∈ @Representation.invariants ℤ G
        (shiftDownShortComplex (QZMod (G := G))).X₁.V _ _ _
        (shiftDownShortComplex (QZMod (G := G))).X₁.hV2
        (shiftDownShortComplex (QZMod (G := G))).X₁.ρ)
    (hy₁ : (Limits.kernel.ι (normHom (QZMod (G := G)))).hom y₁
        = fun σ => f ((Limits.kernel.ι (normHom A)).hom ā.1 σ)) :
    ∃ z : tateCohomology (shiftDownShortComplex (QZMod (G := G))).X₃ (-1),
      (TateCohomology.δ (shiftDownShortComplex_shortExact (QZMod (G := G))) (-1)).hom z
          = (CFT.Foundations.tateCohomologyIsoNormQuotient
              (shiftDownShortComplex (QZMod (G := G))).X₁).inv.hom
              ((Limits.cokernel.π (CFT.Foundations.tateH0Norm
                  (shiftDownShortComplex (QZMod (G := G))).X₁)).hom
                ((groupCohomology.H0Iso (shiftDownShortComplex (QZMod (G := G))).X₁).inv.hom
                  ⟨y₁, hy₁inv⟩))
        ∧ ((CFT.Foundations.tateCohomologyNegOneIsoKerNorm (QZMod (G := G))).hom.hom z).1
            = Representation.Coinvariants.mk (QZMod (G := G)).ρ
              (f ((Limits.kernel.ι (normHom A)).hom ā.1 1))
        ∧ ∀ c' : (QZMod (G := G)).V,
            Representation.Coinvariants.mk (QZMod (G := G)).ρ c'
                = ((CFT.Foundations.tateCohomologyNegOneIsoKerNorm (QZMod (G := G))).hom.hom z).1
            → c' = f ((Limits.kernel.ι (normHom A)).hom ā.1 1) := by
  -- The cup family is constant with value `c = f(a₁)`.
  rw [evalPairingShiftDown_family_const A f hf ā] at hy₁
  -- Feed the constant family into the QZMod-side seam transport.
  obtain ⟨z, hseam, hval⟩ :=
    tateNakayama_QZMod_seam_transport (f ((Limits.kernel.ι (normHom A)).hom ā.1 1)) hc y₁ hy₁inv hy₁
  refine ⟨z, hseam, hval, ?_⟩
  -- Scalar collapse: `Coinvariants.mk QZMod.ρ` is injective (trivial module).
  intro c' hc'
  exact coinvariantsMk_injective_of_isTrivial (QZMod (G := G)).ρ (hc'.trans hval)

set_option backward.isDefEq.respectTransparency.types false in
/-- **Value of `invariantsBilin (evalPairingShiftDown A)` on invariant representatives**
(`tate-nakayama-1-1-1-1-1-2-3-3-2`; blueprint.tex `tn:duality-QZ`, Case i = 0,
~L3494–3533). Reading the invariants-bilinear pairing of the concrete first-slot
pairing `φ' = evalPairingShiftDown A` on an invariant `f ∈ (Aᵛ)ᴳ` and a
norm-kernel invariant `ā ∈ (A₋₁)ᴳ` through the kernel inclusion
`ι : (ℚ/ℤ)₋₁ = ker(normHom ℚ/ℤ) ↪ Ind_G(ℚ/ℤ)` gives the pointwise evaluation
`σ ↦ f(a σ)` (the blueprint `(f, ā) ↦ f(a)` content). Consumes
`evalPairingShiftDown_iota_hom_tmul` (the module-level formula) via
`CFT.Cup.invariantsBilin_coe`. Fully proved. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma invariantsBilin_evalPairingShiftDown_iota (A : Rep ℤ G)
    (f : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) A.V (QZMod (G := G)).V
        A.hV1.toAddCommMonoid (QZMod (G := G)).hV1.toAddCommMonoid A.hV2 (QZMod (G := G)).hV2)
    (hf : f ∈ (((Rep.ihom A).obj (QZMod (G := G))).ρ).invariants)
    (ā : @Representation.invariants ℤ G (shiftDownShortComplex A).X₁.V _ _ _
        (shiftDownShortComplex A).X₁.hV2 (shiftDownShortComplex A).X₁.ρ) :
    (Limits.kernel.ι (normHom (QZMod (G := G)))).hom
        ((CFT.Cup.invariantsBilin ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
          (shiftDownShortComplex (QZMod (G := G))).X₁ (evalPairingShiftDown A) ⟨f, hf⟩ ā :
            @Representation.invariants ℤ G (shiftDownShortComplex (QZMod (G := G))).X₁.V _ _ _
              (shiftDownShortComplex (QZMod (G := G))).X₁.hV2
              (shiftDownShortComplex (QZMod (G := G))).X₁.ρ).1)
      = fun σ => f ((Limits.kernel.ι (normHom A)).hom ā.1 σ) := by
  rw [CFT.Cup.invariantsBilin_coe]
  exact evalPairingShiftDown_iota_hom_tmul A f ā.1

set_option backward.isDefEq.respectTransparency.types false in
/-- **`invariantsCup(φ')` as `invariantsBilin` on `H0Iso` representatives**
(`tate-nakayama-1-1-1-1-1-2-3-3-2`; blueprint.tex `tn:duality-QZ`, "Case i = 0",
~L3494–3533). Lifting from `invariantsBilin` to `CFT.Cup.invariantsCup` via
`CFT.Cup.invariantsCup_apply` and the `H0Iso` cancellation: the degree-0 invariants
cup of `φ' = evalPairingShiftDown A` on classes `x ∈ Ĥ⁰(Aᵛ)`, `y ∈ Ĥ⁰(A₋₁)`, read
through `H0Iso`, equals the invariants-bilinear pairing on their `H0Iso` invariant
representatives. Combined with `invariantsBilin_evalPairingShiftDown_iota` (the
pointwise `(f, ā) ↦ f(a)` formula) this exposes the elementwise evaluation on the
cohomology-level cup. Fully proved. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma invariantsCup_evalPairingShiftDown_H0Iso (A : Rep ℤ G)
    (x : groupCohomology.H0 ((Rep.ihom A).obj (QZMod (G := G))))
    (y : groupCohomology.H0 (shiftDownShortComplex A).X₁) :
    (groupCohomology.H0Iso (shiftDownShortComplex (QZMod (G := G))).X₁).hom
        (CFT.Cup.invariantsCup ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
          (shiftDownShortComplex (QZMod (G := G))).X₁ (evalPairingShiftDown A)
          (x ⊗ₜ[ℤ] y))
      = CFT.Cup.invariantsBilin ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
          (shiftDownShortComplex (QZMod (G := G))).X₁ (evalPairingShiftDown A)
          ((groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).hom x)
          ((groupCohomology.H0Iso (shiftDownShortComplex A).X₁).hom y) := by
  rw [CFT.Cup.invariantsCup_apply, Iso.inv_hom_id_apply]

/-- **Pointwise value of the `invariantsCup(φ')` on `H0Iso` representatives**
(`tate-nakayama-1-1-1-1-1-2-3-3-2`; blueprint.tex `tn:duality-QZ`, "Case i = 0",
~L3494–3533). Combining the lift `invariantsCup_evalPairingShiftDown_H0Iso` with the
elementwise formula `invariantsBilin_evalPairingShiftDown_iota`: for the degree-0
classes obtained from the explicit invariant representatives `⟨f, hf⟩ ∈ (Aᵛ)ᴳ` and
`ā ∈ (A₋₁)ᴳ` via `(H0Iso _).inv`, the `H0Iso`-image of the invariants cup of
`φ' = evalPairingShiftDown A`, read through the kernel inclusion
`ι : (ℚ/ℤ)₋₁ ↪ Ind_G(ℚ/ℤ)`, is the pointwise evaluation `σ ↦ f(a σ)`.

This is the pointwise reading of the invariants cup that could not be stated
directly on a generic class (the ihom-carrier coercion diamond); here the
representatives carry the forced module instances, so the statement elaborates.
Fully proved. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma invariantsCup_evalPairingShiftDown_H0Iso_iota (A : Rep ℤ G)
    (f : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) A.V (QZMod (G := G)).V
        A.hV1.toAddCommMonoid (QZMod (G := G)).hV1.toAddCommMonoid A.hV2 (QZMod (G := G)).hV2)
    (hf : f ∈ (((Rep.ihom A).obj (QZMod (G := G))).ρ).invariants)
    (ā : @Representation.invariants ℤ G (shiftDownShortComplex A).X₁.V _ _ _
        (shiftDownShortComplex A).X₁.hV2 (shiftDownShortComplex A).X₁.ρ) :
    (Limits.kernel.ι (normHom (QZMod (G := G)))).hom
        (((groupCohomology.H0Iso (shiftDownShortComplex (QZMod (G := G))).X₁).hom
          (CFT.Cup.invariantsCup ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
            (shiftDownShortComplex (QZMod (G := G))).X₁ (evalPairingShiftDown A)
            ((groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).inv ⟨f, hf⟩
              ⊗ₜ[ℤ]
              (groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv ā)) :
            @Representation.invariants ℤ G (shiftDownShortComplex (QZMod (G := G))).X₁.V _ _ _
              (shiftDownShortComplex (QZMod (G := G))).X₁.hV2
              (shiftDownShortComplex (QZMod (G := G))).X₁.ρ).1)
      = fun σ => f ((Limits.kernel.ι (normHom A)).hom ā.1 σ) := by
  rw [invariantsCup_evalPairingShiftDown_H0Iso, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  exact invariantsBilin_evalPairingShiftDown_iota A f hf ā

/-- **Shifted `(0,0)` cup on `φ'` as `invariantsCup`** (`tate-nakayama-1-1-1-1-1-2-2`;
blueprint.tex `tn:duality-QZ`, "Case i = 0", ~L3494–3533). Combining the abstract
`(0,-1)` identity `tateCup_evalPairing_zero_negOne_shift` with property (ii) of the
Tate cup product, this rewrites the shifted bidegree-`(0,0)` cup on the concrete
first-slot pairing `φ' = evalPairingShiftDown A` as the invariants cup
`CFT.Cup.invariantsCup … φ'`, transported through the norm-quotient surjections
`CFT.Foundations.tateH0ToTateZero` on the three factors. It is exactly
`CFT.Cup.IsTateCup.degree_zero` (obtained from `CFT.Cup.tateCup_isTateCup`)
instantiated at `Aᵛ`, `A₋₁ = (shiftDownShortComplex A).X₁`,
`(ℚ/ℤ)₋₁ = (shiftDownShortComplex QZMod).X₁` and `φ'`. This is the piece the
norm-quotient/norm-kernel transport (`tate-nakayama-1-1-1-1-1-2-3`) sits on top of. -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0 (~L3494–3533)
lemma tateCup_evalPairingShiftDown_degree_zero (A : Rep ℤ G) :
    MonoidalCategory.tensorHom
        (CFT.Foundations.tateH0ToTateZero ((Rep.ihom A).obj (QZMod (G := G))))
        (CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁) ≫
      CFT.Cup.tateCup ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
        (shiftDownShortComplex (QZMod (G := G))).X₁ (evalPairingShiftDown A) 0 0 =
      CFT.Cup.invariantsCup ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
          (shiftDownShortComplex (QZMod (G := G))).X₁ (evalPairingShiftDown A) ≫
        CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex (QZMod (G := G))).X₁ :=
  (CFT.Cup.tateCup_isTateCup (k := ℤ) (G := G)).degree_zero _ _ _ (evalPairingShiftDown A)

/-- **`tateH0ToTateZero` versus the raw cokernel projection.** By definition
`tateH0ToTateZero A = cokernel.π (tateH0Norm A) ≫ (tateCohomologyIsoNormQuotient A).inv`,
so postcomposing with the `hom` direction of the norm-quotient iso recovers the raw
cokernel projection `cokernel.π (tateH0Norm A)` (the identity noted at
CFT/Foundations/TateConnectingRepr.lean:60). This is the factorization the
norm-quotient-input `degree_zero` variant below sits on. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
lemma tateH0ToTateZero_comp_normQuotient_hom (A : Rep ℤ G) :
    CFT.Foundations.tateH0ToTateZero A ≫
        (CFT.Foundations.tateCohomologyIsoNormQuotient A).hom
      = CategoryTheory.Limits.cokernel.π (CFT.Foundations.tateH0Norm A) := by
  simp only [CFT.Foundations.tateH0ToTateZero, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- **Norm of a `Pi.single 1 c` in the induced module** (general coefficients;
`tate-nakayama-1-1-1-1-1-2-3-3-2-3-1`). The A-level analog of `norm_ind_single_QZMod`:
`ν_G(single₁ c)(τ) = A.ρ τ c`, since only the `g = τ` summand of the coordinatewise
norm formula `norm_ind_apply` survives (the `Pi.single` vanishes off `τ`). For the
trivial module `QZMod` this collapses to the constant family `c`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma norm_ind_single {k : Type} [CommRing k] (A : Rep k G) [DecidableEq G] (c : A.V) :
    Representation.norm (ind A).ρ (Pi.single 1 c) = fun τ => A.ρ τ c := by
  funext τ
  rw [CFT.Foundations.norm_ind_apply, Finset.sum_eq_single τ]
  · rw [inv_mul_cancel, Pi.single_eq_same]
  · intro g _ hg
    rw [Pi.single_eq_of_ne, map_zero]
    intro he
    exact hg (inv_mul_eq_one.1 he)
  · intro h
    exact absurd (Finset.mem_univ τ) h

set_option backward.isDefEq.respectTransparency.types false in
/-- **An invariant norm-kernel family is determined by its value at `1`**
(`tate-nakayama-1-1-1-1-1-2-3-3-2-3-1`). For an invariant `ā ∈ (A₋₁)ᴳ` (invariant
in `X₁ = ker(ν) ⊆ Ind_G A`), the underlying family `y = ι(ā) : G → A` satisfies
`y τ = A.ρ τ (y 1)`. Reason: the kernel inclusion is `G`-equivariant, so `y` is
invariant under `(ind A).ρ`; evaluating the invariance `(ind A).ρ τ y = y` at the
coordinate `τ` gives exactly `y τ = A.ρ τ (y (τ⁻¹τ)) = A.ρ τ (y 1)` (the coinduced
invariants `≅ A` identification). -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma invariant_ind_family {k : Type} [CommRing k] (A : Rep k G)
    (ā : @Representation.invariants k G (shiftDownShortComplex A).X₁.V _ _ _
        (shiftDownShortComplex A).X₁.hV2 (shiftDownShortComplex A).X₁.ρ) :
    (Limits.kernel.ι (normHom A)).hom ā.1
      = fun τ => A.ρ τ ((Limits.kernel.ι (normHom A)).hom ā.1 1) := by
  funext τ
  have hinv : (ind A).ρ τ ((shiftDownShortComplex A).f.hom ā.1)
      = (shiftDownShortComplex A).f.hom ā.1 := by
    have hcomm := Rep.hom_comm_apply (shiftDownShortComplex A).f τ ā.1
    rw [ā.2 τ] at hcomm
    exact hcomm.symm
  have h2 := congrFun hinv τ
  rw [CFT.Foundations.ind_ρ_apply, inv_mul_cancel] at h2
  exact h2.symm

set_option linter.unusedDecidableInType false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **A-level down-shift seam identity for an invariant family**
(`tate-nakayama-1-1-1-1-1-2-3-3-2-3-1`; blueprint.tex `tn:duality-QZ`, Case i = 0,
~L3494–3533). The general-coefficient analog of `tateNakayama_QZMod_seam_const_family`:
for `c : A.V` with `N_G c = 0` and a norm-kernel invariant `y₁ ∈ (A₋₁)ᴳ` whose
underlying family is `σ ↦ A.ρ σ c` (the invariant family with value `c` at `1`), the
down-shift Tate connecting map `TateCohomology.δ (-1)` sends the explicit degree-`(-1)` class
`tateNegOneClass A c hc` to the norm-quotient class of `y₁`. Proof mirrors the
QZMod case verbatim through the general seam square
`tateCohomologyNegOneIso_comp_tateNegSeamBottom`, using `norm_ind_single` (in place
of `norm_ind_single_QZMod`) to identify `ν_G(single₁ c) = (σ ↦ A.ρ σ c)`. Fully
proved. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
theorem tateNakayama_A_seam_family {k : Type} [CommRing k] [DecidableEq G]
    (A : Rep k G) (c : A.V)
    (hc : Representation.norm A.ρ c = 0)
    (y₁ : (shiftDownShortComplex A).X₁.V)
    (hy₁inv : y₁ ∈ @Representation.invariants k G
        (shiftDownShortComplex A).X₁.V _ _ _
        (shiftDownShortComplex A).X₁.hV2
        (shiftDownShortComplex A).X₁.ρ)
    (hy₁ : (Limits.kernel.ι (normHom A)).hom y₁ = fun τ => A.ρ τ c) :
    (CFT.Foundations.tateCohomologyIsoNormQuotient
          (shiftDownShortComplex A).X₁).hom.hom
        ((TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1)).hom
          (CFT.Foundations.tateNegOneClass A c hc))
      = (Limits.cokernel.π
            (CFT.Foundations.tateH0Norm (shiftDownShortComplex A).X₁)).hom
          ((groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv.hom
            ⟨y₁, hy₁inv⟩) := by
  -- Length (rule 6): necessary? yes — general-`k` twin of the ℚ/ℤ seam family; the two share the
  -- seam chase but differ in the coefficient computation, extraction of the common part was
  -- judged not worth a second statement.
  set hSE := shiftDownShortComplex_shortExact A with hSEdef
  set κ : LinearMap.ker (CFT.Foundations.normCoinvariantsToInvariants
      (shiftDownShortComplex A).X₃).hom :=
    (CFT.Foundations.kernelTateToKerNorm (shiftDownShortComplex A).X₃).hom.hom
      ((CFT.Foundations.tateCohomologyNegOneIso
          (shiftDownShortComplex A).X₃).hom.hom
        (CFT.Foundations.tateNegOneClass A c hc))
    with hκ
  have hval1 : κ.1 = Representation.Coinvariants.mk
      (shiftDownShortComplex A).X₃.ρ c := by
    have h := CFT.Foundations.tateCohomologyNegOneIsoKerNorm_moduleCatHomologyClass
      (shiftDownShortComplex A).X₃ c hc
    have hκ2 : κ = ((CFT.Foundations.tateCohomologyNegOneIso
          (shiftDownShortComplex A).X₃).hom
        ≫ (CFT.Foundations.kernelTateToKerNorm
          (shiftDownShortComplex A).X₃).hom).hom
        (CFT.Foundations.tateNegOneClass A c hc) := by
      rw [hκ, ModuleCat.comp_apply]
    rw [hκ2]
    exact congrArg Subtype.val h
  have hsq := CFT.Foundations.tateCohomologyNegOneIso_comp_tateNegSeamBottom hSE
  have happ := congrArg
    (fun m => m.hom (CFT.Foundations.tateNegOneClass A c hc)) hsq
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at happ
  refine happ.symm.trans ?_
  simp only [CFT.Foundations.tateNegSeamBottom, ModuleCat.comp_apply]
  rw [← hκ]
  change (Limits.cokernel.π (CFT.Foundations.tateH0Norm
        (shiftDownShortComplex A).X₁)).hom
        (CFT.Foundations.negSeamPullbackH0 hSE κ)
      = (Limits.cokernel.π (CFT.Foundations.tateH0Norm
          (shiftDownShortComplex A).X₁)).hom
          ((groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv.hom
            ⟨y₁, hy₁inv⟩)
  set s : (shiftDownShortComplex A).X₂.V := Pi.single (1 : G) c with hs
  have hf : (shiftDownShortComplex A).f.hom
        (CFT.Foundations.negSeamPullback hSE κ - y₁)
      = Representation.norm (shiftDownShortComplex A).X₂.ρ
          (CFT.Foundations.negSeamLift hSE κ.1 - s) := by
    rw [map_sub, CFT.Foundations.negSeamPullback_spec, map_sub]
    refine congrArg₂ _ rfl ?_
    change (Limits.kernel.ι (normHom A)).hom y₁
        = Representation.norm (shiftDownShortComplex A).X₂.ρ s
    rw [hy₁, hs]
    exact (norm_ind_single A c).symm
  have hg : Representation.Coinvariants.mk (shiftDownShortComplex A).X₃.ρ
        ((shiftDownShortComplex A).g.hom
          (CFT.Foundations.negSeamLift hSE κ.1 - s)) = 0 := by
    rw [map_sub, map_sub, CFT.Foundations.negSeamLift_g_mk hSE κ.1]
    have hgs : (shiftDownShortComplex A).g.hom s = c := by
      rw [hs]
      change (normHom A).hom (Pi.single (1 : G) c) = c
      rw [CFT.Foundations.normHom_hom_apply]
      simp
    rw [hgs, hval1]
    exact sub_self _
  obtain ⟨w, hw⟩ := CFT.Foundations.negSeam_pullback_diff_mem_norm_range hSE
    (d₁ := CFT.Foundations.negSeamPullback hSE κ - y₁)
    (c := CFT.Foundations.negSeamLift hSE κ.1 - s) hf hg
  have hmem : (CFT.Foundations.negSeamPullback hSE κ - y₁)
      ∈ @Representation.invariants k G
        (shiftDownShortComplex A).X₁.V _ _ _
        (shiftDownShortComplex A).X₁.hV2
        (shiftDownShortComplex A).X₁.ρ :=
    sub_mem (CFT.Foundations.negSeamPullback_mem_invariants hSE κ) hy₁inv
  have hkey := CFT.Foundations.negSeam_cokernel_pi_norm_range _ hmem hw
  have hlin :
      (Limits.cokernel.π (CFT.Foundations.tateH0Norm
          (shiftDownShortComplex A).X₁)).hom
          (CFT.Foundations.negSeamPullbackH0 hSE κ)
        - (Limits.cokernel.π (CFT.Foundations.tateH0Norm
            (shiftDownShortComplex A).X₁)).hom
            ((groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv.hom
              ⟨y₁, hy₁inv⟩)
      = (Limits.cokernel.π (CFT.Foundations.tateH0Norm
            (shiftDownShortComplex A).X₁)).hom
          ((groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv.hom
            ⟨_, hmem⟩) := by
    rw [← map_sub]
    congr 1
    rw [CFT.Foundations.negSeamPullbackH0, ← map_sub]
    congr 1
  rw [hkey, sub_eq_zero] at hlin
  exact hlin

/-- **`tateH0ToTateZero` versus the raw cokernel projection** (general coefficients).
The general-`k` form of `tateH0ToTateZero_comp_normQuotient_hom`, needed by the
general-`k` bridge below. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
lemma tateH0ToTateZero_comp_normQuotient_hom_gen {k : Type} [CommRing k] (A : Rep k G) :
    CFT.Foundations.tateH0ToTateZero A ≫
        (CFT.Foundations.tateCohomologyIsoNormQuotient A).hom
      = CategoryTheory.Limits.cokernel.π (CFT.Foundations.tateH0Norm A) := by
  simp only [CFT.Foundations.tateH0ToTateZero, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

set_option linter.unusedDecidableInType false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Bridge: the phi0-seam lift and the cup value-at-identity have equal
coinvariant classes** (`tate-nakayama-1-1-1-1-1-2-3-3-2-3-1`; blueprint.tex
`tn:duality-QZ`, Case i = 0, ~L3494–3533). For an `A₋₁` H0 representative
`ā ∈ (A₋₁)ᴳ`, there is a degree-`(-1)` seam lift `a : A.V` (`N_G a = 0`) whose
explicit Tate class `tateNegOneClass A a ha` is carried by the down-shift Tate
connecting map exactly to `ā_tate = tateH0ToTateZero(A₋₁)((H0Iso A₋₁)⁻¹ ā)`, AND
whose coinvariant class `[a] ∈ A_G` equals that of the cup value-at-identity
`a₁ = ι(ā)(1)`. We take `a := a₁` directly: `N_G a₁ = ∑_σ ι(ā)(σ) = ν(ι(ā)) = 0`
(since `ι(ā) ∈ ker ν`), and the seam property is the A-level seam identity
`tateNakayama_A_seam_family` transported through the injective norm-quotient iso.
This is the glue the final assembly (`-3-3-2-3`) consumes to make the phi0 lift
agree with the cup's `ā`-family `σ ↦ f(aσ)`. Fully proved — no `sorry`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
theorem phi0KerCompare_seam_cup_bridge {k : Type} [CommRing k] [DecidableEq G]
    (A : Rep k G)
    (ā : @Representation.invariants k G (shiftDownShortComplex A).X₁.V _ _ _
        (shiftDownShortComplex A).X₁.hV2 (shiftDownShortComplex A).X₁.ρ) :
    ∃ (a : A.V) (ha : Representation.norm A.ρ a = 0),
      (TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1)).hom
          (CFT.Foundations.tateNegOneClass A a ha)
        = (CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁).hom
            ((groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv.hom ā) ∧
      Representation.Coinvariants.mk A.ρ a
        = Representation.Coinvariants.mk A.ρ
            ((Limits.kernel.ι (normHom A)).hom ā.1 1) := by
  have hfam := invariant_ind_family A ā
  -- `N_G a₁ = 0`, since the family `ι(ā)` lies in `ker ν` and `a₁ = ι(ā)(1)`.
  have ha : Representation.norm A.ρ ((Limits.kernel.ι (normHom A)).hom ā.1 1) = 0 := by
    have hcond : (normHom A).hom ((Limits.kernel.ι (normHom A)).hom ā.1) = 0 := by
      have h := Limits.kernel.condition (normHom A)
      have h2 : ((Limits.kernel.ι (normHom A)) ≫ normHom A).hom ā.1 = 0 := by
        rw [h]; rfl
      rw [Rep.hom_comp] at h2
      exact h2
    rw [CFT.Foundations.normHom_hom_apply] at hcond
    rw [Representation.norm, LinearMap.sum_apply, ← hcond]
    exact Finset.sum_congr rfl (fun σ _ => (congrFun hfam σ).symm)
  refine ⟨(Limits.kernel.ι (normHom A)).hom ā.1 1, ha, ?_, rfl⟩
  -- The A-level seam identity gives `δ(-1)(tateNegOneClass a₁) = ā_tate` after the
  -- injective norm-quotient iso; `tateH0ToTateZero = cokernel.π ≫ normQuotientIso⁻¹`.
  have hseam := tateNakayama_A_seam_family A
    ((Limits.kernel.ι (normHom A)).hom ā.1 1) ha ā.1 ā.2 hfam
  have hinj : Function.Injective
      (CFT.Foundations.tateCohomologyIsoNormQuotient (shiftDownShortComplex A).X₁).hom.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hinj
  rw [hseam, ← ModuleCat.comp_apply
      (CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁)
      (CFT.Foundations.tateCohomologyIsoNormQuotient (shiftDownShortComplex A).X₁).hom,
    tateH0ToTateZero_comp_normQuotient_hom_gen]

set_option linter.unusedDecidableInType false in
/-- **Final identification: `invariantsCup(φ')` = `phi0Pairing` / `Φ₀`**
(`tate-nakayama-1-1-1-1-1-2-3-3-2-3`; blueprint.tex `tn:duality-QZ`, "Case i = 0",
~L3494–3533, the `(f, ā) ↦ f(a)` identification). For invariant representatives
`f ∈ (Aᵛ)ᴳ` and `ā ∈ (A₋₁)ᴳ`, the evaluation pairing packaged by `phi0Pairing`
and the invariants cup `invariantsCup (evalPairingShiftDown A)` compute the SAME
scalar `f(a)`, `a = ι(ā)(1)`.

Concretely: there is a degree-`(-1)` seam lift `a : A.V` (`N_G a = 0`) whose
explicit Tate class is carried by the down-shift connecting map exactly onto the
H0-form `ā_tate = tateH0ToTateZero(A₋₁)((H0Iso A₋₁)⁻¹ ā)`, and for that lift the
value of `phi0Pairing A QZMod ⟨f,hf⟩` on the corresponding norm-kernel class equals
the value at `σ = 1` of the cup's `ā`-family
`σ ↦ f(ι(ā)(σ))` read off `invariantsCup (evalPairingShiftDown A)` through the
codomain kernel inclusion `ι : (ℚ/ℤ)₋₁ ↪ Ind_G(ℚ/ℤ)`.

Proof: the bridge `phi0KerCompare_seam_cup_bridge` supplies the seam lift `a` with
`[a] = [ι(ā)(1)] ∈ A_G`; `phi0Pairing_seam_value` reduces the phi0 side to
`phi0Descend ⟨f,hf⟩ [a] = f(a) = f(ι(ā)(1))` (`Coinvariants.lift_mk`); the cup side
is read pointwise by `invariantsCup_evalPairingShiftDown_H0Iso_iota` and evaluated
at `1`. Both equal `f(ι(ā)(1))`. Fully proved — no `sorry`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
theorem invariantsCup_evalPairingShiftDown_eq_phi0Pairing [DecidableEq G] (A : Rep ℤ G)
    (F : ↥(((Rep.ihom A).obj (QZMod (G := G))).ρ.invariants))
    (ā : @Representation.invariants ℤ G (shiftDownShortComplex A).X₁.V _ _ _
        (shiftDownShortComplex A).X₁.hV2 (shiftDownShortComplex A).X₁.ρ) :
    ∃ (a : A.V) (ha : @Representation.norm ℤ G A.V _ _ _ _ A.hV2 A.ρ a = 0),
      (TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1)).hom
          (CFT.Foundations.tateNegOneClass A a ha)
        = (CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁).hom
            ((groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv.hom ā) ∧
      phi0Pairing A (QZMod (G := G)) F
          ((CFT.Foundations.tateCohomologyNegOneIso A).hom.hom
            (CFT.Foundations.tateNegOneClass A a ha))
        = (Limits.kernel.ι (normHom (QZMod (G := G)))).hom
            (((groupCohomology.H0Iso (shiftDownShortComplex (QZMod (G := G))).X₁).hom
              (CFT.Cup.invariantsCup ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
                (shiftDownShortComplex (QZMod (G := G))).X₁ (evalPairingShiftDown A)
                ((groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).inv ⟨F.1, F.2⟩
                  ⊗ₜ[ℤ]
                  (groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv ā)) :
                @Representation.invariants ℤ G (shiftDownShortComplex (QZMod (G := G))).X₁.V _ _ _
                  (shiftDownShortComplex (QZMod (G := G))).X₁.hV2
                  (shiftDownShortComplex (QZMod (G := G))).X₁.ρ).1) 1 := by
  obtain ⟨a, ha, hδ, hmk⟩ := phi0KerCompare_seam_cup_bridge A ā
  refine ⟨a, ha, hδ, ?_⟩
  rw [phi0Pairing_seam_value A (QZMod (G := G)) F a ha, hmk]
  have hcup := congrFun (invariantsCup_evalPairingShiftDown_H0Iso_iota A F.1 F.2 ā) 1
  rw [hcup]
  rfl

/-- **Norm-quotient-input `degree_zero` for the shifted `(0,0)` cup**
(`tate-nakayama-1-1-1-1-1-2-3-2-1`; blueprint.tex `tn:duality-QZ`, "Case i = 0",
~L3494–3533). The cokernel/norm-quotient analogue of
`tateCup_evalPairingShiftDown_degree_zero`: it reads the shifted bidegree-`(0,0)`
cup with its SECOND slot fed through the norm-quotient iso inverse
`(tateCohomologyIsoNormQuotient (shiftDownShortComplex A).X₁).inv` on
`cokernel (tateH0Norm A₋₁)` — the shape delivered by the seam form
`tateCup_evalPairing_zero_negOne_seam` — rather than through the full surjection
`tateH0ToTateZero A₋₁`.

The second-slot operator
`tensorHom (𝟙 Ĥ⁰(Aᵛ)) ((tateCohomologyIsoNormQuotient A₋₁).inv) ≫ tateCup φ' 0 0`
is exactly the piece `tate-nakayama-1-1-1-1-1-2-3-2-2` needs; precomposing it with
the epimorphism
`tensorHom (tateH0ToTateZero Aᵛ) (cokernel.π (tateH0Norm A₋₁))` collapses the
second slot to `tateH0ToTateZero A₋₁ = cokernel.π ≫ (…).inv` and hence equals
`invariantsCup φ' ≫ tateH0ToTateZero (QZ₋₁)` by the landed
`tateCup_evalPairingShiftDown_degree_zero`. Since that prefix is an epimorphism,
the sibling can cancel it to expose `invariantsCup (evalPairingShiftDown A)` on the
norm-quotient descriptions. Fully proved (no `sorry`). -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0 (~L3494–3533)
lemma tateCup_evalPairingShiftDown_degree_zero_normQuotient (A : Rep ℤ G) :
    MonoidalCategory.tensorHom
        (CFT.Foundations.tateH0ToTateZero ((Rep.ihom A).obj (QZMod (G := G))))
        (CategoryTheory.Limits.cokernel.π
          (CFT.Foundations.tateH0Norm (shiftDownShortComplex A).X₁)) ≫
      (MonoidalCategory.tensorHom
          (𝟙 (tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) 0))
          ((CFT.Foundations.tateCohomologyIsoNormQuotient
            (shiftDownShortComplex A).X₁).inv) ≫
        CFT.Cup.tateCup ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
          (shiftDownShortComplex (QZMod (G := G))).X₁ (evalPairingShiftDown A) 0 0) =
      CFT.Cup.invariantsCup ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
          (shiftDownShortComplex (QZMod (G := G))).X₁ (evalPairingShiftDown A) ≫
        CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex (QZMod (G := G))).X₁ := by
  -- Fold the cokernel projection and the norm-quotient iso inverse on the second slot
  -- back into `tateH0ToTateZero A₋₁`, reducing to the landed `degree_zero` instance.
  have hfold :
      CategoryTheory.Limits.cokernel.π
            (CFT.Foundations.tateH0Norm (shiftDownShortComplex A).X₁) ≫
          (CFT.Foundations.tateCohomologyIsoNormQuotient
            (shiftDownShortComplex A).X₁).inv
        = CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁ := rfl
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
    hfold, tateCup_evalPairingShiftDown_degree_zero]

-- (maxHeartbeats override retired 2026-07: builds green at the 200000 default;
-- hygiene-heartbeats-27-5.)
set_option backward.isDefEq.respectTransparency.types false in
/-- **Seam-transported `(0,-1)` evaluation-cup identity** (`tate-nakayama-1-1-1-1-1-2-3-2`;
blueprint.tex `tn:duality-QZ`, "Case i = 0", ~L3494–3533). Specialising the abstract
shift identity `tateCup_evalPairing_zero_negOne_shift` at the concrete compatible
first-slot pairing `φ' = evalPairingShiftDown A` (with `hφ' = evalPairingShiftDown_comm`
and `hφ'' = evalPairingIndMid_norm_comm`), and using the now-available negative-seam
transport `CFT.Foundations.tateNegOneIso_tateδ_shiftDown A` to rewrite the second-slot
dimension-shift connecting map
`TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1) : Ĥ⁻¹(G,A) ≅ Ĥ⁰(G,A₋₁)` as the concrete
norm-kernel → norm-quotient bottom map
`tateNegSeamBottom (shiftDownShortComplex_shortExact A)` conjugated by
`tateCohomologyNegOneIso A` (source) and `tateCohomologyIsoNormQuotient (A₋₁)` (target).

This reads the `(0,-1)` evaluation cup on the norm-kernel/norm-quotient descriptions of
the second cup factor, isolating `tateCup (evalPairingShiftDown A) 0 (-1+1)` at
bidegree `(0,0)` — the shape on which `tateCup_evalPairingShiftDown_degree_zero`
exposes `CFT.Cup.invariantsCup (evalPairingShiftDown A)`, completed in the sibling
tasks. Fully proved (no `sorry`). -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0 (~L3494–3533)
lemma tateCup_evalPairing_zero_negOne_seam (A : Rep ℤ G) :
    CFT.Cup.tateCup ((Rep.ihom A).obj QZMod) A QZMod (evalPairing A QZMod) 0 (-1) =
      (MonoidalCategory.tensorHom
          (𝟙 (tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) 0))
          ((CFT.Foundations.tateCohomologyNegOneIso (shiftDownShortComplex A).X₃).hom ≫
            CFT.Foundations.tateNegSeamBottom (shiftDownShortComplex_shortExact A) ≫
            (CFT.Foundations.tateCohomologyIsoNormQuotient
              (shiftDownShortComplex A).X₁).inv ≫
            eqToHom (show tateCohomology (shiftDownShortComplex A).X₁ 0
                = tateCohomology (shiftDownShortComplex A).X₁ (-1 + 1) by
              rw [show ((-1 : ℤ) + 1) = 0 from by norm_num])) ≫
        CFT.Cup.tateCup ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
          (shiftDownShortComplex (QZMod (G := G))).X₁ (evalPairingShiftDown A) 0 (-1 + 1)) ≫
        ((CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact (QZMod (G := G)))
              (fun n => isZero_tateCohomology_ind_full (G := G) _ n) (0 + -1)).trans
          (eqToIso (show tateCohomology
                (shiftDownShortComplex (QZMod (G := G))).X₁ ((0 + -1) + 1)
              = tateCohomology (shiftDownShortComplex (QZMod (G := G))).X₁
                (0 + (-1 + 1)) by congr 1))).inv := by
  -- Degree bookkeeping: `Ĥ⁰(A₋₁)` is the same group whether indexed by `0` or `-1 + 1`.
  have hdeg : tateCohomology (shiftDownShortComplex A).X₁ 0
      = tateCohomology (shiftDownShortComplex A).X₁ (-1 + 1) := by
    rw [show ((-1 : ℤ) + 1) = 0 from by norm_num]
  -- Solve the seam transport for the abstract connecting map `TateCohomology.δ (…) (-1)`,
  -- matching the codomain degree `(-1 + 1)` of `TateCohomology.δ` via `eqToHom hdeg`.
  have htate : TateCohomology.δ (shiftDownShortComplex_shortExact A) (-1)
      = (CFT.Foundations.tateCohomologyNegOneIso (shiftDownShortComplex A).X₃).hom ≫
          CFT.Foundations.tateNegSeamBottom (shiftDownShortComplex_shortExact A) ≫
          (CFT.Foundations.tateCohomologyIsoNormQuotient
            (shiftDownShortComplex A).X₁).inv ≫ eqToHom hdeg := by
    have h := CFT.Foundations.tateNegOneIso_tateδ_shiftDown A
    rw [← h]
    simp
  -- Instantiate the abstract shift identity at `φ = evalPairingIndMid`,
  -- `φ' = evalPairingShiftDown`, then substitute the seam description of the
  -- second-slot connecting map.
  rw [tateCup_evalPairing_zero_negOne_shift A (evalPairingIndMid A) (evalPairingShiftDown A)
    (evalPairingShiftDown_comm A).symm (evalPairingIndMid_norm_comm A), htate]

/-- Degree transport for the Tate cup in its second slot: propositionally-equal
second degrees are bridged by `eqToHom` on the second tensor factor and the
target. -/
private lemma tateCup_congr_q {X A C : Rep ℤ G} (φ : X ⊗ A ⟶ C) (p : ℤ) {q q' : ℤ}
    (h : q = q') :
    CFT.Cup.tateCup X A C φ p q =
      MonoidalCategory.tensorHom (𝟙 (tateCohomology X p))
          (eqToHom (by rw [h])) ≫
        CFT.Cup.tateCup X A C φ p q' ≫ eqToHom (by rw [h]) := by
  subst h; simp

set_option backward.isDefEq.respectTransparency false in
/-- **Final `invariantsCup` exposure of the `(0,-1)` evaluation cup**
(`tate-nakayama-1-1-1-1-1-2-3-2-2`; blueprint.tex `tn:duality-QZ`, "Case i = 0",
~L3494–3533). Combines the seam form `tateCup_evalPairing_zero_negOne_seam` with the
bidegree-`(0,0)` reading `tateCup_evalPairingShiftDown_degree_zero`. The middle factor
`tateCup (evalPairingShiftDown A) 0 (-1+1)` of the seam form is replaced by
`CFT.Cup.invariantsCup (evalPairingShiftDown A)`, transported through the
norm-kernel / norm-quotient descriptions of the second cup factor.

Concretely, precomposing the `(0,-1)` evaluation cup on its first slot with the
norm-quotient surjection `tateH0ToTateZero Aᵛ` and on its second slot with
`tateH0ToTateZero A₋₁` followed by the *inverse* dimension-shift iso
`(tateδIsoOfAcyclicMiddle …).inv : Ĥ⁰(A₋₁) ≅ Ĥ⁻¹(A)` (whose `.hom` is exactly the
seam second-slot connecting map, since `Ind_G(A)` is Tate-acyclic), the second slot
collapses to `tateH0ToTateZero A₋₁` and the shifted `(0,0)` cup becomes
`invariantsCup (evalPairingShiftDown A)`. Fully proved (no `sorry`). -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0 (~L3494–3533)
lemma tateCup_evalPairing_zero_negOne_invariantsCup (A : Rep ℤ G) :
    MonoidalCategory.tensorHom
        (CFT.Foundations.tateH0ToTateZero ((Rep.ihom A).obj (QZMod (G := G))))
        (CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁ ≫
          eqToHom (show tateCohomology (shiftDownShortComplex A).X₁ 0
              = tateCohomology (shiftDownShortComplex A).X₁ (-1 + 1) by
            rw [show ((-1 : ℤ) + 1) = 0 from by norm_num]) ≫
          (CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact A)
            (fun n => isZero_tateCohomology_ind_full (G := G) _ n) (-1)).inv) ≫
      CFT.Cup.tateCup ((Rep.ihom A).obj QZMod) A QZMod (evalPairing A QZMod) 0 (-1) =
    CFT.Cup.invariantsCup ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
        (shiftDownShortComplex (QZMod (G := G))).X₁ (evalPairingShiftDown A) ≫
      CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex (QZMod (G := G))).X₁ ≫
      eqToHom (show tateCohomology
            (shiftDownShortComplex (QZMod (G := G))).X₁ (0 + 0)
          = tateCohomology
            (shiftDownShortComplex (QZMod (G := G))).X₁ (0 + (-1 + 1)) by norm_num) ≫
      ((CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact (QZMod (G := G)))
            (fun n => isZero_tateCohomology_ind_full (G := G) _ n) (0 + -1)).trans
        (eqToIso (show tateCohomology
              (shiftDownShortComplex (QZMod (G := G))).X₁ ((0 + -1) + 1)
            = tateCohomology (shiftDownShortComplex (QZMod (G := G))).X₁
              (0 + (-1 + 1)) by congr 1))).inv := by
  -- Length (rule 6): necessary? yes — glue of the degree-(0,-1) cup with `invariantsCup` through
  -- the H0/H-1 isos; every line is a transport step, construction is right.
  have hdeg : tateCohomology (shiftDownShortComplex A).X₁ 0
      = tateCohomology (shiftDownShortComplex A).X₁ (-1 + 1) := by
    rw [show ((-1 : ℤ) + 1) = 0 from by norm_num]
  -- The seam second-slot factor is exactly the dimension-shift iso `δAiso.hom`.
  have hhom : (CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact A)
        (fun n => isZero_tateCohomology_ind_full (G := G) _ n) (-1)).hom
      = (CFT.Foundations.tateCohomologyNegOneIso (shiftDownShortComplex A).X₃).hom ≫
          CFT.Foundations.tateNegSeamBottom (shiftDownShortComplex_shortExact A) ≫
          (CFT.Foundations.tateCohomologyIsoNormQuotient
            (shiftDownShortComplex A).X₁).inv ≫ eqToHom hdeg := by
    rw [CFT.Cup.tateδIsoOfAcyclicMiddle, asIso_hom]
    have h := CFT.Foundations.tateNegOneIso_tateδ_shiftDown A
    rw [← h]; simp
  -- Reduce the second slot: `S ≫ (seam factor) = tateH0ToTateZero A₋₁ ≫ eqToHom hdeg`,
  -- with `S ≫ (seam factor)` parenthesized exactly as `tensorHom_comp_tensorHom` produces it.
  have hslot :
      CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁ ≫
          eqToHom hdeg ≫
          (CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact A)
            (fun n => isZero_tateCohomology_ind_full (G := G) _ n) (-1)).inv ≫
          (CFT.Foundations.tateCohomologyNegOneIso (shiftDownShortComplex A).X₃).hom ≫
          CFT.Foundations.tateNegSeamBottom (shiftDownShortComplex_shortExact A) ≫
          (CFT.Foundations.tateCohomologyIsoNormQuotient
            (shiftDownShortComplex A).X₁).inv ≫ eqToHom hdeg
      = CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁ ≫ eqToHom hdeg := by
    rw [← hhom, Iso.inv_hom_id, Category.comp_id]
  rw [tateCup_evalPairing_zero_negOne_seam A]
  simp only [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.assoc, hslot]
  rw [tateCup_congr_q (X := (Rep.ihom A).obj (QZMod (G := G)))
    (A := (shiftDownShortComplex A).X₁) (C := (shiftDownShortComplex (QZMod (G := G))).X₁)
    (evalPairingShiftDown A) 0 (show (-1 + 1 : ℤ) = 0 by omega)]
  simp only [MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.assoc, eqToHom_refl]
  rw [← Category.assoc, tateCup_evalPairingShiftDown_degree_zero]
  simp only [Category.assoc, Category.id_comp]

set_option linter.unusedDecidableInType false in
set_option backward.isDefEq.respectTransparency false in
/-- **Helper (5): LHS codomain packaging for the `i = 0` `ℚ/ℤ` cup identity**
(`tate-nakayama-1-1-1-1-1-2-3-4-1-2-2`; blueprint.tex `tn:duality-QZ`, "Case i = 0",
~L3494–3533). Identifies the trailing QZ transport of
`tateCup_evalPairing_zero_negOne_invariantsCup` applied to the invariants-cup output
on pure tensors with the `classDeg ⟨mk QZMod.ρ c, _⟩` closed form produced by
`phi0GeneralTransportedQZ`. Here `c = f(a₁)` is the seam scalar with
`a₁ = (kernel.ι (normHom A)).hom ā.1 1`, and `hc : N_G c = 0` is the norm-kernel
membership (supplied by the glue via `phi0Pairing_norm_eq_zero`). Feeds
`evalPairingShiftDown_QZMod_codomain_collapse`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494–3533)
lemma evalPairingShiftDown_QZ_trailing_transport_value [DecidableEq G] (A : Rep ℤ G)
    (f : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) A.V (QZMod (G := G)).V
        A.hV1.toAddCommMonoid (QZMod (G := G)).hV1.toAddCommMonoid A.hV2 (QZMod (G := G)).hV2)
    (hf : f ∈ (((Rep.ihom A).obj (QZMod (G := G))).ρ).invariants)
    (ā : @Representation.invariants ℤ G (shiftDownShortComplex A).X₁.V _ _ _
        (shiftDownShortComplex A).X₁.hV2 (shiftDownShortComplex A).X₁.ρ)
    (hc : Representation.norm (QZMod (G := G)).ρ
        (f ((Limits.kernel.ι (normHom A)).hom ā.1 1)) = 0) :
    (CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex (QZMod (G := G))).X₁ ≫
        eqToHom (show tateCohomology
              (shiftDownShortComplex (QZMod (G := G))).X₁ (0 + 0)
            = tateCohomology
              (shiftDownShortComplex (QZMod (G := G))).X₁ (0 + (-1 + 1)) by norm_num) ≫
        ((CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact (QZMod (G := G)))
              (fun n => isZero_tateCohomology_ind_full (G := G) _ n) (0 + -1)).trans
          (eqToIso (show tateCohomology
                (shiftDownShortComplex (QZMod (G := G))).X₁ ((0 + -1) + 1)
              = tateCohomology (shiftDownShortComplex (QZMod (G := G))).X₁
                (0 + (-1 + 1)) by congr 1))).inv).hom
        (CFT.Cup.invariantsCup ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
          (shiftDownShortComplex (QZMod (G := G))).X₁ (evalPairingShiftDown A)
          ((groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).inv ⟨f, hf⟩
            ⊗ₜ[ℤ]
            (groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv ā))
      = (eqToHom (show tateCohomology (QZMod (G := G)) (-1)
            = tateCohomology (QZMod (G := G)) (0 + -1) by norm_num)).hom
          ((CFT.Foundations.tateCohomologyNegOneIsoKerNorm (QZMod (G := G))).inv.hom
            ⟨Representation.Coinvariants.mk (QZMod (G := G)).ρ
                (f ((Limits.kernel.ι (normHom A)).hom ā.1 1)),
              LinearMap.mem_ker.2 (Subtype.ext (by
                simp only [CFT.Foundations.normCoinvariantsToInvariants, ModuleCat.hom_ofHom,
                  ZeroMemClass.coe_zero]
                exact hc))⟩) := by
  -- Length (rule 6): necessary? yes — pointwise evaluation of the trailing transport composite;
  -- length is the number of isos in the composite.
  -- Abbreviate the invariants-cup output.
  set w := CFT.Cup.invariantsCup ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
      (shiftDownShortComplex (QZMod (G := G))).X₁ (evalPairingShiftDown A)
      ((groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).inv ⟨f, hf⟩
        ⊗ₜ[ℤ]
        (groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv ā) with hw
  -- Pointwise reading of the invariant representative of `w`.
  have hy₁ := invariantsCup_evalPairingShiftDown_H0Iso_iota A f hf ā
  rw [← hw] at hy₁
  -- Feed the invariant representative into the codomain-collapse seam transport.
  obtain ⟨z, hseam, hval2, -⟩ := evalPairingShiftDown_QZMod_codomain_collapse A f hf ā hc
    ((groupCohomology.H0Iso (shiftDownShortComplex (QZMod (G := G))).X₁).hom w).1
    ((groupCohomology.H0Iso (shiftDownShortComplex (QZMod (G := G))).X₁).hom w).2 hy₁
  -- `(H0Iso)⁻¹` cancels the representative `⟨(H0Iso w).1, (H0Iso w).2⟩ = w`.
  have hww : (groupCohomology.H0Iso (shiftDownShortComplex (QZMod (G := G))).X₁).inv.hom
        ⟨((groupCohomology.H0Iso (shiftDownShortComplex (QZMod (G := G))).X₁).hom w).1,
         ((groupCohomology.H0Iso (shiftDownShortComplex (QZMod (G := G))).X₁).hom w).2⟩ = w :=
    Iso.hom_inv_id_apply _ w
  -- `tateH0ToTateZero (QZ₋₁)` on `w` is `TateCohomology.δ (-1) z` (definition + seam).
  have hT : (CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex (QZMod (G := G))).X₁).hom w
      = (TateCohomology.δ (shiftDownShortComplex_shortExact (QZMod (G := G))) (-1)).hom z := by
    rw [hseam, hww]
    simp only [CFT.Foundations.tateH0ToTateZero, ModuleCat.comp_apply]
  -- `z` is the norm-kernel iso applied to `⟨mk c, _⟩`.
  have hzeq : (CFT.Foundations.tateCohomologyNegOneIsoKerNorm (QZMod (G := G))).inv.hom
        ⟨Representation.Coinvariants.mk (QZMod (G := G)).ρ
            (f ((Limits.kernel.ι (normHom A)).hom ā.1 1)),
          LinearMap.mem_ker.2 (Subtype.ext (by
            simp only [CFT.Foundations.normCoinvariantsToInvariants, ModuleCat.hom_ofHom,
              ZeroMemClass.coe_zero]
            exact hc))⟩ = z := by
    have hsub : (⟨Representation.Coinvariants.mk (QZMod (G := G)).ρ
            (f ((Limits.kernel.ι (normHom A)).hom ā.1 1)),
          LinearMap.mem_ker.2 (Subtype.ext (by
            simp only [CFT.Foundations.normCoinvariantsToInvariants, ModuleCat.hom_ofHom,
              ZeroMemClass.coe_zero]
            exact hc))⟩ : _)
        = (CFT.Foundations.tateCohomologyNegOneIsoKerNorm (QZMod (G := G))).hom.hom z :=
      Subtype.ext hval2.symm
    rw [hsub, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  -- The trailing degree casts on `TateCohomology.δ (-1) z` are identities (degrees defeq
  -- to values).
  have hE2 : (eqToHom (show tateCohomology (QZMod (G := G)) (-1)
        = tateCohomology (QZMod (G := G)) (0 + -1) by norm_num)).hom z = z :=
    eq_of_heq (eqToHom_tateCohomology_deg_apply (show (-1 : ℤ) = 0 + -1 by omega) _ z)
  have hE1 : (eqToHom (show tateCohomology (shiftDownShortComplex (QZMod (G := G))).X₁
          (0 + 0)
        = tateCohomology (shiftDownShortComplex (QZMod (G := G))).X₁
          (0 + (-1 + 1)) by norm_num))
        ((TateCohomology.δ (shiftDownShortComplex_shortExact (QZMod (G := G))) (-1)).hom z)
      = (TateCohomology.δ (shiftDownShortComplex_shortExact (QZMod (G := G))) (-1)).hom z :=
    eq_of_heq (eqToHom_tateCohomology_deg_apply (show ((0 : ℤ) + 0) = 0 + (-1 + 1) by omega) _ _)
  have hHS : (eqToHom (show tateCohomology (shiftDownShortComplex (QZMod (G := G))).X₁
          (0 + (-1 + 1))
        = tateCohomology (shiftDownShortComplex (QZMod (G := G))).X₁
          ((0 + -1) + 1) by norm_num))
        ((TateCohomology.δ (shiftDownShortComplex_shortExact (QZMod (G := G))) (-1)).hom z)
      = (TateCohomology.δ (shiftDownShortComplex_shortExact (QZMod (G := G))) (-1)).hom z :=
    eq_of_heq (eqToHom_tateCohomology_deg_apply
      (show ((0 : ℤ) + (-1 + 1)) = (0 + -1) + 1 by omega) _ _)
  -- Assemble.
  rw [hzeq]
  simp only [ModuleCat.comp_apply, Iso.trans_inv, eqToIso.inv, hT, hE2]
  exact Iso.hom_inv_id_apply _ z

set_option linter.unusedDecidableInType false in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 10000 in
/-- **RHS pure-tensor value of `phi0GeneralTransportedQZ`**
(`tate-nakayama-1-1-1-1-1-2-3-4-1-2-3`; blueprint.tex `tn:duality-QZ`, "Case i = 0",
~L3494-3533). Computes the transported explicit blueprint morphism
`phi0GeneralTransportedQZ A` on a pure tensor of `H0Iso` representatives
`(H0Iso Aᵛ)⁻¹ ⟨f,hf⟩ ⊗ (H0Iso A₋₁)⁻¹ ā`, reducing it to the `classDeg ⟨mk c, _⟩`
closed form with seam scalar `c = f(ι(ā)(1))` (matching the RHS of the landed helper
`evalPairingShiftDown_QZ_trailing_transport_value`). The `def`-unfold of
`phi0GeneralTransported` (TensorProduct.lift of the `s2`/`classDeg`/`P` bilinear) is
entangled with the `(-1)` vs `(0 + -1)` degree `eqToHom` cast diamond and the
ModuleCat monoidal tensor `ℤ`-module instance diamond; the `s2` second slot is
collapsed by `s2_evalPairingShiftDown_negOneClass` and the scalar identified by the
elementwise heart `invariantsCup_evalPairingShiftDown_eq_phi0Pairing`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494-3533)
lemma phi0GeneralTransportedQZ_apply_tmul_eq [DecidableEq G] (A : Rep ℤ G)
    (f : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) A.V (QZMod (G := G)).V
        A.hV1.toAddCommMonoid (QZMod (G := G)).hV1.toAddCommMonoid A.hV2 (QZMod (G := G)).hV2)
    (hf : f ∈ (((Rep.ihom A).obj (QZMod (G := G))).ρ).invariants)
    (ā : @Representation.invariants ℤ G (shiftDownShortComplex A).X₁.V _ _ _
        (shiftDownShortComplex A).X₁.hV2 (shiftDownShortComplex A).X₁.ρ)
    (hc : Representation.norm (QZMod (G := G)).ρ
        (f ((Limits.kernel.ι (normHom A)).hom ā.1 1)) = 0) :
    (phi0GeneralTransportedQZ A).hom
        ((groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).inv ⟨f, hf⟩ ⊗ₜ[ℤ]
          (groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv ā)
      = (eqToHom (show tateCohomology (QZMod (G := G)) (-1)
            = tateCohomology (QZMod (G := G)) (0 + -1) by norm_num)).hom
          ((CFT.Foundations.tateCohomologyNegOneIsoKerNorm (QZMod (G := G))).inv.hom
            ⟨Representation.Coinvariants.mk (QZMod (G := G)).ρ
                (f ((Limits.kernel.ι (normHom A)).hom ā.1 1)),
              LinearMap.mem_ker.2 (Subtype.ext (by
                simp only [CFT.Foundations.normCoinvariantsToInvariants, ModuleCat.hom_ofHom,
                  ZeroMemClass.coe_zero]
                exact hc))⟩) := by
  -- Length (rule 6): necessary? yes — pointwise value of the transported Φ₀ on a pure tensor;
  -- length is the transport composite, each step an existing value lemma.
  obtain ⟨a, ha, hδ, hval⟩ := invariantsCup_evalPairingShiftDown_eq_phi0Pairing A ⟨f, hf⟩ ā
  have hpair := hval.trans (congrFun (invariantsCup_evalPairingShiftDown_H0Iso_iota A f hf ā) 1)
  rw [phi0GeneralTransportedQZ, phi0GeneralTransported]
  dsimp only [ModuleCat.hom_ofHom]
  erw [TensorProduct.lift.tmul]
  refine (?_ : (ModuleCat.Hom.hom (eqToHom (show tateCohomology (QZMod (G := G)) (-1)
        = tateCohomology (QZMod (G := G)) (0 + -1) by norm_num)))
      ((ModuleCat.Hom.hom (CFT.Foundations.tateCohomologyNegOneIsoKerNorm (QZMod (G := G))).inv)
        ⟨Representation.Coinvariants.mk (QZMod (G := G)).ρ
          (phi0Pairing A (QZMod (G := G))
            ((groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).hom.hom
              ((groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).inv ⟨f, hf⟩))
            ((CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁ ≫
                eqToHom (show tateCohomology (shiftDownShortComplex A).X₁ 0
                    = tateCohomology (shiftDownShortComplex A).X₁ (-1 + 1) by
                  rw [show ((-1 : ℤ) + 1) = 0 from by norm_num]) ≫
                (CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact A)
                  (fun n => isZero_tateCohomology_ind_full _ n) (-1)).inv ≫
                (CFT.Foundations.tateCohomologyNegOneIso A).hom).hom
              ((groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv.hom ā))),
          LinearMap.mem_ker.2 (Subtype.ext (by
            simp only [CFT.Foundations.normCoinvariantsToInvariants, ModuleCat.hom_ofHom,
              ZeroMemClass.coe_zero]
            exact phi0Pairing_norm_eq_zero A (QZMod (G := G)) _ _))⟩)
    = _)
  have hsc : phi0Pairing A (QZMod (G := G))
        ((groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).hom.hom
          ((groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).inv ⟨f, hf⟩))
        ((CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁ ≫
            eqToHom (show tateCohomology (shiftDownShortComplex A).X₁ 0
                = tateCohomology (shiftDownShortComplex A).X₁ (-1 + 1) by
              rw [show ((-1 : ℤ) + 1) = 0 from by norm_num]) ≫
            (CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact A)
              (fun n => isZero_tateCohomology_ind_full _ n) (-1)).inv ≫
            (CFT.Foundations.tateCohomologyNegOneIso A).hom).hom
          ((groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv.hom ā))
      = f ((Limits.kernel.ι (normHom A)).hom ā.1 1) := by
    rw [Iso.inv_hom_id_apply]
    erw [s2_evalPairingShiftDown_negOneClass A ā a ha hδ]
    exact hpair
  exact congrArg (ModuleCat.Hom.hom (eqToHom (show tateCohomology (QZMod (G := G)) (-1)
        = tateCohomology (QZMod (G := G)) (0 + -1) by norm_num)))
    (congrArg
      (ModuleCat.Hom.hom (CFT.Foundations.tateCohomologyNegOneIsoKerNorm (QZMod (G := G))).inv)
      (Subtype.ext (congrArg (Representation.Coinvariants.mk (QZMod (G := G)).ρ) hsc)))

set_option linter.unusedDecidableInType false in
set_option backward.isDefEq.respectTransparency false in
/-- **Morphism-level identity `invariantsCup(φ') = Φ₀` (transported), `ℚ/ℤ`
coefficients** (`tate-nakayama-1-1-1-1-1-2-3-4-1-2`; blueprint.tex `tn:duality-QZ`,
"Case i = 0", ~L3494-3533). Equates the RHS morphism of
`tateCup_evalPairing_zero_negOne_invariantsCup` (the invariants cup of `φ'` followed
by the QZ trailing transport) with the transported explicit blueprint pairing
`phi0GeneralTransportedQZ A`. Both sides send
`Ĥ⁰(Aᵛ) ⊗ Ĥ⁰(A₋₁) ⟶ Ĥ⁻¹(ℚ/ℤ) = tateCohomology (ℚ/ℤ) (0 + -1)`.

Proof: `ext` to pure tensors `x ⊗ y`, write `x = (H0Iso Aᵛ)⁻¹ ⟨f,hf⟩`,
`y = (H0Iso A₋₁)⁻¹ ā`. The LHS pure-tensor value is the landed helper
`evalPairingShiftDown_QZ_trailing_transport_value` (identity (5)); the RHS unfolds
to `classDeg ⟨mk (phi0Pairing …), _⟩`, whose `s2` second slot collapses by the
landed helper `s2_evalPairingShiftDown_negOneClass` (identity (3)), and whose scalar
equals the cup scalar `f(ι(ā)(1))` by the elementwise heart
`invariantsCup_evalPairingShiftDown_eq_phi0Pairing` combined with
`invariantsCup_evalPairingShiftDown_H0Iso_iota` at `σ = 1`. Fully proved — no
`sorry`. -/
-- blueprint.tex tn:duality-QZ (Case i = 0, ~L3494-3533)
lemma invariantsCup_evalPairingShiftDown_eq_phi0General [DecidableEq G] (A : Rep ℤ G) :
    CFT.Cup.invariantsCup ((Rep.ihom A).obj QZMod) (shiftDownShortComplex A).X₁
        (shiftDownShortComplex (QZMod (G := G))).X₁ (evalPairingShiftDown A) ≫
      CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex (QZMod (G := G))).X₁ ≫
      eqToHom (show tateCohomology
            (shiftDownShortComplex (QZMod (G := G))).X₁ (0 + 0)
          = tateCohomology
            (shiftDownShortComplex (QZMod (G := G))).X₁ (0 + (-1 + 1)) by norm_num) ≫
      ((CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact (QZMod (G := G)))
            (fun n => isZero_tateCohomology_ind_full (G := G) _ n) (0 + -1)).trans
        (eqToIso (show tateCohomology
              (shiftDownShortComplex (QZMod (G := G))).X₁ ((0 + -1) + 1)
            = tateCohomology (shiftDownShortComplex (QZMod (G := G))).X₁
              (0 + (-1 + 1)) by congr 1))).inv
      = phi0GeneralTransportedQZ A := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
  obtain ⟨F, rfl⟩ : ∃ F, (groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).inv F = x :=
    ⟨_, Iso.hom_inv_id_apply _ x⟩
  obtain ⟨ā, rfl⟩ : ∃ ā, (groupCohomology.H0Iso (shiftDownShortComplex A).X₁).inv ā = y :=
    ⟨_, Iso.hom_inv_id_apply _ y⟩
  obtain ⟨f, hf⟩ := F
  obtain ⟨a, ha, hδ, hval⟩ := invariantsCup_evalPairingShiftDown_eq_phi0Pairing A ⟨f, hf⟩ ā
  have hcup := congrFun (invariantsCup_evalPairingShiftDown_H0Iso_iota A f hf ā) 1
  have hpair := hval.trans hcup
  have hc := hpair ▸ phi0Pairing_norm_eq_zero A (QZMod (G := G)) ⟨f, hf⟩
    ((CFT.Foundations.tateCohomologyNegOneIso A).hom.hom
      (CFT.Foundations.tateNegOneClass A a ha))
  -- LHS pure-tensor value via the landed helper (5); RHS value via the deferred
  -- helper `phi0GeneralTransportedQZ_apply_tmul_eq` (proof:
  -- tate-nakayama-1-1-1-1-1-2-3-4-1-2-3). Both reduce to the same `classDeg` closed form.
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [evalPairingShiftDown_QZ_trailing_transport_value A f hf ā hc]
  exact (phi0GeneralTransportedQZ_apply_tmul_eq A f hf ā hc).symm

set_option linter.unusedDecidableInType false in
/-- **The `i = 0` `ℚ/ℤ` duality cup as the explicit evaluation map `Φ₀`**
(`tate-nakayama-1-1-1-1-1-2-3-4`; blueprint.tex `tn:duality-QZ`, "Case i = 0",
~L3494–3533). The named deliverable: transporting the bidegree-`(0,-1)` evaluation
cup `tateCup (evalPairing A QZMod) 0 (-1)` through the explicit Tate quotient
descriptions of its two factors — the norm-quotient surjection
`tateH0ToTateZero Aᵛ` on the first slot and the `tateH0ToTateZero A₋₁` /
inverse dimension-shift iso `(tateδIsoOfAcyclicMiddle …).inv : Ĥ⁰(A₋₁) ≅ Ĥ⁻¹(A)`
on the second — yields exactly the transported explicit blueprint pairing
`phi0GeneralTransportedQZ A` (= `Φ₀ A` uncurried and transported), i.e. the map
induced by evaluation `f ⌣ ā ↦ f(a)`.

Proof: chain the seam→`invariantsCup` exposure
`tateCup_evalPairing_zero_negOne_invariantsCup` with the morphism-level
identification `invariantsCup_evalPairingShiftDown_eq_phi0General`; the RHS of the
former is definitionally the LHS of the latter. Fully proved — no `sorry`. -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0 (~L3494–3533)
theorem tateCup_evalPairing_zero_negOne [DecidableEq G] (A : Rep ℤ G) :
    MonoidalCategory.tensorHom
        (CFT.Foundations.tateH0ToTateZero ((Rep.ihom A).obj (QZMod (G := G))))
        (CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁ ≫
          eqToHom (show tateCohomology (shiftDownShortComplex A).X₁ 0
              = tateCohomology (shiftDownShortComplex A).X₁ (-1 + 1) by
            rw [show ((-1 : ℤ) + 1) = 0 from by norm_num]) ≫
          (CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact A)
            (fun n => isZero_tateCohomology_ind_full (G := G) _ n) (-1)).inv) ≫
      CFT.Cup.tateCup ((Rep.ihom A).obj QZMod) A QZMod (evalPairing A QZMod) 0 (-1) =
    phi0GeneralTransportedQZ A :=
  (tateCup_evalPairing_zero_negOne_invariantsCup A).trans
    (invariantsCup_evalPairingShiftDown_eq_phi0General A)

/-! ## `ℚ/ℤ`-coefficient duality (`tn:duality-QZ`) -/

/-- The degree-`i` cup-product pairing
`Ĥⁱ(G, Aᵛ) ⊗ Ĥ⁻ⁱ⁻¹(G, A) ⟶ Ĥ⁻¹(G, ℚ/ℤ)`, where `Aᵛ = Hom(A, ℚ/ℤ)`, obtained by
specialising the Tate cup product `cup:tate` to the evaluation pairing. The two
degrees `i` and `-i-1` sum to `-1`, so the pairing lands in `Ĥ⁻¹(G, ℚ/ℤ)`. -/
-- blueprint.tex tn:duality-QZ (Prop. 5, ℚ/ℤ duality)
@[implicit_reducible]
noncomputable def dualityPairingQZ (A : Rep ℤ G) (i : ℤ) :
    tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) i ⊗
        tateCohomology A (-i - 1) ⟶
      tateCohomology (QZMod (G := G)) (i + (-i - 1)) :=
  CFT.Cup.tateCup ((Rep.ihom A).obj QZMod) A QZMod (evalPairing A QZMod) i (-i - 1)

/-- The **adjoint** of `dualityPairingQZ`: the induced map
`Ĥⁱ(G, Aᵛ) ⟶ Hom(Ĥ⁻ⁱ⁻¹(G, A), Ĥ⁻¹(G, ℚ/ℤ))`, i.e.
`α̂ ↦ (β ↦ α̂ ⌣ β)`, obtained by `MonoidalClosed.curry` of the braided pairing. -/
-- blueprint.tex tn:duality-QZ (adjoint `Φᵢ`)
@[implicit_reducible]
noncomputable def dualityAdjointQZ (A : Rep ℤ G) (i : ℤ) :
    tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) i ⟶
      (ihom (tateCohomology A (-i - 1))).obj
        (tateCohomology (QZMod (G := G)) (i + (-i - 1))) :=
  MonoidalClosed.curry
    ((β_ (tateCohomology A (-i - 1))
          (tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) i)).hom ≫
      dualityPairingQZ A i)

/-- `MonoidalClosed.curry` is `ℤ`-linear (commutes with scalar multiplication of
morphisms). Proof: uncurry both sides (`uncurry_injective`); `uncurry` is a whisker
`A ◁ -` followed by evaluation. Since `ModuleCat ℤ`'s `ℤ`-linear structure is the
ambient preadditive one (`Linear.preadditiveIntLinear`) rather than the diamond-clashing
`ModuleCat.linear`, we use additivity of the whiskering functor `tensorLeft A`
(`Functor.map_zsmul`) — `MonoidalLinear ℤ (ModuleCat ℤ)` does not synthesize because of
the `ℤ`-linear diamond — together with `Linear.smul_comp`. -/
private lemma curry_smul {A Y X : ModuleCat ℤ} (r : ℤ) (f : A ⊗ Y ⟶ X) :
    MonoidalClosed.curry (r • f) = r • MonoidalClosed.curry f := by
  apply MonoidalClosed.uncurry_injective
  have hw : A ◁ (r • MonoidalClosed.curry f) = r • (A ◁ MonoidalClosed.curry f) :=
    Functor.map_zsmul (tensorLeft A)
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq, hw, Linear.smul_comp,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

/-- **Shared curry/braiding transport engine for `dualityAdjointQZ`**
(`tn:duality-QZ`, "General i"). Both coupled dimension-shift steps
(`dualityAdjointQZ_shift_step`, down, and `dualityAdjointQZ_shift_step_up`, up)
reduce, once their shift-iso ↔ `TateCohomology.δ` bridges are in hand, to the SAME pure
category-theory transport: pushing a *pairing-level* coupled δ-step identity
through `MonoidalClosed.curry`, the braiding `β_`, and `MonoidalClosed.pre`. This
lemma performs that transport once, direction-agnostically.

Given modules `A A'`, degrees `i j` (with `j+(-j-1) = -1 = i+(-i-1)`), a dual-factor
iso `domIso : Ĥⁱ(Aᵛ) ≅ Ĥʲ((A')ᵛ)`, a plain-factor iso
`plainIso : Ĥ^{-j-1}(A') ≅ Ĥ^{-i-1}(A)`, a scalar `ε`, and the coupled
pairing-level identity

    dualityPairingQZ A i
      = ε • ((domIso.hom ⊗ₘ plainIso.inv) ≫ dualityPairingQZ A' j ≫ eqToHom …),

it concludes the curried commuting square

    dualityAdjointQZ A i
      = ε • (domIso.hom ≫ dualityAdjointQZ A' j
            ≫ (MonoidalClosed.pre plainIso.inv).app _ ≫ (ihom _).map (eqToHom …)).

Proof: unfold both adjoints to `curry`; move the `domIso.hom` factor, the
`MonoidalClosed.pre plainIso.inv` postcomposition and the `(ihom _).map (eqToHom)`
into a single `curry` (`curry_natural_left`, `curry_pre_app`, `curry_natural_right`)
and pull the scalar inside (`curry_smul`); then `curry_injective` reduces to a
pairing-level equation which the braiding naturality (`braiding_naturality`,
`tensorHom_def'`) turns into exactly the hypothesis `hpair`.

The lemma is direction-agnostic: `dualityAdjointQZ_shift_step` instantiates it with
`A' = shiftDown A`, `j = i-1`, `ε = (-1)^{i.natAbs}`; `dualityAdjointQZ_shift_step_up`
with `A' = shiftUp A`, `j = i+1`, `ε = (-1)^{(i+1).natAbs}`. -/
-- blueprint.tex tn:duality-QZ ("General i", ~L3535-3661): curry/braiding transport
theorem dualityAdjointQZ_of_pairing_step (A A' : Rep ℤ G) (i j : ℤ)
    (domIso : tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) i ≅
        tateCohomology ((Rep.ihom A').obj (QZMod (G := G))) j)
    (plainIso : tateCohomology A' (-j - 1) ≅
        tateCohomology A (-i - 1))
    (ε : ℤ)
    (hpair : dualityPairingQZ A i =
      ε • ((domIso.hom ⊗ₘ plainIso.inv) ≫ dualityPairingQZ A' j ≫
        eqToHom (show tateCohomology (QZMod (G := G)) (j + (-j - 1))
            = tateCohomology (QZMod (G := G)) (i + (-i - 1)) by
          congr 1; ring))) :
    dualityAdjointQZ A i =
      ε • (domIso.hom ≫ dualityAdjointQZ A' j ≫
        (MonoidalClosed.pre plainIso.inv).app
          (tateCohomology (QZMod (G := G)) (j + (-j - 1))) ≫
        (ihom (tateCohomology A (-i - 1))).map
          (eqToHom (show tateCohomology (QZMod (G := G)) (j + (-j - 1))
              = tateCohomology (QZMod (G := G)) (i + (-i - 1)) by
            congr 1; ring))) := by
  unfold dualityAdjointQZ
  rw [MonoidalClosed.curry_pre_app_assoc, ← MonoidalClosed.curry_natural_right,
    ← MonoidalClosed.curry_natural_left, ← curry_smul]
  congr 1
  rw [hpair, Linear.comp_smul]
  congr 1
  simp only [Category.assoc]
  rw [← tensorHom_def'_assoc, BraidedCategory.braiding_naturality_assoc]

-- The two `rfl` steps discharge large definitional identities (the transported
-- explicit pairing `phi0GeneralTransportedQZ` and the Hom-side `classDeg` closed
-- form), which require the raised recursion budget (`maxRecDepth`) shared with the
-- neighbouring `-2-3-4-*` lemmas in this file; the transport API does not shortcut
-- the `TensorProduct.lift`/`compl₂` unfolding here. (The former `maxHeartbeats`
-- override was retired: measured usage is <50000, well under the default 200000.)
set_option linter.unusedDecidableInType false in
set_option maxRecDepth 10000 in
/-- **Pairing-level identity behind the degree-0 factorization square**
(`tate-nakayama-1-1-1-1-2-2-2-1`; blueprint.tex `tn:duality-QZ`, "Case i = 0",
~L3494–3533). This is the element-level residual of
`dualityAdjointQZ_zero_factorization` after stripping the currying, braiding and
uncurry-adjunction category theory: for all `α ∈ Ĥ⁰(Aᵛ)` and `x ∈ Ĥ⁻¹(A)`,
the `ℚ/ℤ`-duality cup value `(dualityPairingQZ A 0)(α ⊗ₜ x)` equals the
uncurried value of the explicit factorization `(iNQ).hom ≫ Φ₀ A ≫ (homSideIsoQZ A).hom`
on `x ⊗ₜ α`. Proved via the route recorded in `tate-nakayama-1-1-1-1-2-2-2-1`. -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0 (~L3494–3533)
theorem dualityAdjointQZ_zero_factorization_pairing [DecidableEq G] (A : Rep ℤ G)
    (α : tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) 0)
    (x : tateCohomology A (-0 - 1)) :
    (dualityPairingQZ A 0).hom (α ⊗ₜ[ℤ] x)
      = (MonoidalClosed.uncurry
          ((CFT.Foundations.tateCohomologyIsoNormQuotient
              ((Rep.ihom A).obj (QZMod (G := G)))).hom ≫ Φ₀ A ≫ (homSideIsoQZ A).hom)).hom
          (x ⊗ₜ[ℤ] α) := by
  -- Length (rule 6): necessary? yes — pairing-level factorization square at i = 0, assembled
  -- from the landed value lemmas; strategy direct, no reusable lemma left.
  -- Step 1: reduce the RHS through the monoidal-closed uncurry and the concrete
  -- transposed-evaluation form of the Hom-side iso.
  rw [ModuleCat.monoidalClosed_uncurry]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [homSideIsoQZ_hom_apply]
  -- Step 2: pick preimages of `α` and `x` under the surjective (epi) quotient maps.
  have e1 : Epi (CFT.Foundations.tateH0ToTateZero ((Rep.ihom A).obj (QZMod (G := G)))) :=
    (CFT.Foundations.tateTyingExactRight _).2
  have e2 : Epi (CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁) :=
    (CFT.Foundations.tateTyingExactRight _).2
  have ef2 : Epi (CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁ ≫
      eqToHom (show tateCohomology (shiftDownShortComplex A).X₁ 0
          = tateCohomology (shiftDownShortComplex A).X₁ (-1 + 1) by
        rw [show ((-1 : ℤ) + 1) = 0 from by norm_num]) ≫
      (CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact A)
        (fun n => isZero_tateCohomology_ind_full (G := G) _ n) (-1)).inv) := by
    infer_instance
  obtain ⟨F, hF⟩ := (ModuleCat.epi_iff_surjective _).mp e1 α
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).mp ef2 x
  rw [← hF, ← hy]
  -- Step 3: LHS reduction: the bidegree-(0,-1) cup on the images of `F`, `y`
  -- equals the transported explicit pairing `phi0GeneralTransportedQZ`.
  have hkey : (dualityPairingQZ A 0).hom
        ((CFT.Foundations.tateH0ToTateZero ((Rep.ihom A).obj (QZMod (G := G)))).hom F ⊗ₜ[ℤ]
          (CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁ ≫
            eqToHom (show tateCohomology (shiftDownShortComplex A).X₁ 0
                = tateCohomology (shiftDownShortComplex A).X₁ (-1 + 1) by
              rw [show ((-1 : ℤ) + 1) = 0 from by norm_num]) ≫
            (CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact A)
              (fun n => isZero_tateCohomology_ind_full (G := G) _ n) (-1)).inv).hom y)
      = (phi0GeneralTransportedQZ A).hom (F ⊗ₜ[ℤ] y) := by
    rw [← tateCup_evalPairing_zero_negOne A]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul]
    rfl
  rw [hkey]
  -- Step 4: identify the RHS pairing scalar `Φ₀(iNQ(tateH0ToTateZero F))` with `phi0Pairing`.
  have hΦ : CFT.Foundations.tateH0ToTateZero ((Rep.ihom A).obj (QZMod (G := G))) ≫
        (CFT.Foundations.tateCohomologyIsoNormQuotient
          ((Rep.ihom A).obj (QZMod (G := G)))).hom ≫ Φ₀ A
      = (groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).hom ≫
          ModuleCat.ofHom (phi0Pairing A (QZMod (G := G))) := by
    rw [← Category.assoc, tateH0ToTateZero_comp_normQuotient_hom]
    exact CategoryTheory.Limits.cokernel.π_desc _ _ _
  have hφmap : (Φ₀ A).hom ((CFT.Foundations.tateCohomologyIsoNormQuotient
          ((Rep.ihom A).obj (QZMod (G := G)))).hom.hom
        ((CFT.Foundations.tateH0ToTateZero ((Rep.ihom A).obj (QZMod (G := G)))).hom F))
      = phi0Pairing A (QZMod (G := G))
          ((groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).hom.hom F) := by
    have h : (CFT.Foundations.tateH0ToTateZero ((Rep.ihom A).obj (QZMod (G := G))) ≫
          (CFT.Foundations.tateCohomologyIsoNormQuotient
            ((Rep.ihom A).obj (QZMod (G := G)))).hom ≫ Φ₀ A).hom F
        = ((groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).hom ≫
            ModuleCat.ofHom (phi0Pairing A (QZMod (G := G)))).hom F := by rw [hΦ]
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] using h
  -- domain reindexing collapses to the `s2` transport
  have hsym : (homSideDomEquiv A).symm
        ((CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁ ≫
            eqToHom (show tateCohomology (shiftDownShortComplex A).X₁ 0
                = tateCohomology (shiftDownShortComplex A).X₁ (-1 + 1) by
              rw [show ((-1 : ℤ) + 1) = 0 from by norm_num]) ≫
            (CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact A)
              (fun n => isZero_tateCohomology_ind_full (G := G) _ n) (-1)).inv).hom y)
      = (CFT.Foundations.tateH0ToTateZero (shiftDownShortComplex A).X₁ ≫
            eqToHom (show tateCohomology (shiftDownShortComplex A).X₁ 0
                = tateCohomology (shiftDownShortComplex A).X₁ (-1 + 1) by
              rw [show ((-1 : ℤ) + 1) = 0 from by norm_num]) ≫
            (CFT.Cup.tateδIsoOfAcyclicMiddle (shiftDownShortComplex_shortExact A)
              (fun n => isZero_tateCohomology_ind_full (G := G) _ n) (-1)).inv ≫
            (CFT.Foundations.tateCohomologyNegOneIso A).hom).hom y := rfl
  rw [hsym, hφmap]
  -- Step 5: both sides are now the same `classDeg` closed form.
  rfl

set_option linter.unusedDecidableInType false in
/-- **The degree-0 factorization square** (`tate-nakayama-1-1-1-1-2-2-2`;
blueprint.tex `tn:duality-QZ`, "Case i = 0", ~L3494–3533). The `ℚ/ℤ`-duality
adjoint at `i = 0` factors through the explicit blueprint map `Φ₀`:

    dualityAdjointQZ A 0
      = (tateCohomologyIsoNormQuotient Aᵛ).hom ≫ Φ₀ A ≫ (homSideIsoQZ A).hom.

Since the two outer factors are isomorphisms, `IsIso (dualityAdjointQZ A 0)`
reduces to `IsIso (Φ₀ A)` (consumed by `tate-nakayama-1-1-1-2`).

Proof: apply `MonoidalClosed.uncurry_injective`; `uncurry_curry` collapses the
LHS to `β_ ≫ dualityPairingQZ A 0`, and `TensorProduct.ext'` reduces to
generators `x ⊗ₜ α`, on which the braiding gives `(dualityPairingQZ A 0)(α ⊗ₜ x)`.
The remaining element-level pairing identity (LHS versus the uncurried explicit
factorization) is `dualityAdjointQZ_zero_factorization_pairing`
(`tate-nakayama-1-1-1-1-2-2-2-1`). -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0 (~L3494–3533)
theorem dualityAdjointQZ_zero_factorization [DecidableEq G] (A : Rep ℤ G) :
    dualityAdjointQZ A 0
      = (CFT.Foundations.tateCohomologyIsoNormQuotient
            ((Rep.ihom A).obj (QZMod (G := G)))).hom
          ≫ Φ₀ A ≫ (homSideIsoQZ A).hom := by
  apply MonoidalClosed.uncurry_injective
  unfold dualityAdjointQZ
  rw [MonoidalClosed.uncurry_curry]
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x α => ?_)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply]
  exact dualityAdjointQZ_zero_factorization_pairing A α x

/-! ### Bijectivity of `Φ₀` and assembly of `tn_duality_QZ_zero` (`tn:duality-QZ`, Case i = 0) -/

/-- **`Φ₀` is injective** (`tate-nakayama-1-1-1-2-1`; blueprint.tex `tn:duality-QZ`,
"Case i = 0", "Injective", ~L3494–3533). An invariant `f ∈ (Aᵛ)ᴳ` whose descended
evaluation `Φ₀`-class kills every norm-kernel class `ₙA/I_G A` factors through the
norm `N_G A` and lifts, by injectivity/divisibility of `ℚ/ℤ = CFT.Foundations.QZMod`,
to some `g ∈ Aᵛ` with `f = N_G g ∈ N_G Aᵛ`; hence `f` is zero in
`(Aᵛ)ᴳ/N_G Aᵛ = cokernel (tateH0Norm Aᵛ)`. Deferred to the proof task. -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0, "Injective" (~L3494–3533)
theorem Φ₀_injective (A : Rep ℤ G) : Function.Injective (Φ₀ A) := by
  -- Length (rule 6): necessary? yes — injectivity via norm-lift by ℚ/ℤ-divisibility; the general
  -- step is already extracted (`exists_norm_preimage_of_kills_kerNorm`), what remains is the
  -- cokernel transport.
  rw [injective_iff_map_eq_zero]
  intro x hx
  -- represent `x = cokernel.π w` (the projection is epi ⇒ surjective)
  obtain ⟨w, rfl⟩ :=
    (ModuleCat.epi_iff_surjective
      (Limits.cokernel.π
        (CFT.Foundations.tateH0Norm ((Rep.ihom A).obj (QZMod (G := G)))))).1 inferInstance x
  -- unfold `Φ₀` through `cokernel.π_desc` to the evaluation pairing
  have hπ : Limits.cokernel.π
        (CFT.Foundations.tateH0Norm ((Rep.ihom A).obj (QZMod (G := G)))) ≫ Φ₀ A
      = (groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).hom
          ≫ ModuleCat.ofHom (phi0Pairing A (QZMod (G := G))) :=
    phi0General_π A (QZMod (G := G))
  rw [← ModuleCat.comp_apply, hπ, ModuleCat.comp_apply, ModuleCat.ofHom_apply] at hx
  -- `f := [w] ∈ (Aᵛ)ᴳ`; `hx` becomes `phi0Pairing A ℚ/ℤ f = 0`
  set f : ↥(((Rep.ihom A).obj (QZMod (G := G))).ρ.invariants) :=
    (groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).hom w with hf_def
  -- `f` kills the norm-kernel of `A`, so by ℚ/ℤ-injectivity it is a norm `N_G g`
  obtain ⟨g, hgf⟩ := exists_norm_preimage_of_kills_kerNorm A (QZMod (G := G))
    (Module.Baer.of_divisible (QZMod (G := G)).V) f
    (fun a ha => phi0Pairing_eq_zero_kills_kerNorm A (QZMod (G := G)) f hx a ha)
  -- so `f = N_G [g] ∈ N_G Aᵛ`
  have hnormf : (CFT.Foundations.normCoinvariantsToInvariants
        ((Rep.ihom A).obj (QZMod (G := G)))).hom
      (Representation.Coinvariants.mk ((Rep.ihom A).obj (QZMod (G := G))).ρ g) = f := by
    apply Subtype.ext
    simp only [CFT.Foundations.normCoinvariantsToInvariants, ModuleCat.hom_ofHom]
    exact hgf
  -- transport back: `w = N_G [g]`, so `cokernel.π w = 0`
  set z := (groupHomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).inv
      (Representation.Coinvariants.mk ((Rep.ihom A).obj (QZMod (G := G))).ρ g) with hz
  have hinj : Function.Injective
      ⇑(groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hwz : w = CFT.Foundations.tateH0Norm ((Rep.ihom A).obj (QZMod (G := G))) z := by
    apply hinj
    have hcomp : CFT.Foundations.tateH0Norm ((Rep.ihom A).obj (QZMod (G := G)))
          ≫ (groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).hom
        = (groupHomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).hom
          ≫ CFT.Foundations.normCoinvariantsToInvariants
              ((Rep.ihom A).obj (QZMod (G := G))) := by
      simp only [CFT.Foundations.tateH0Norm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← ModuleCat.comp_apply (CFT.Foundations.tateH0Norm _)
        (groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).hom, hcomp,
      ModuleCat.comp_apply, hz, ModuleCat.hom_inv_apply, hnormf]
  rw [hwz, ← ModuleCat.comp_apply, Limits.cokernel.condition]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]

/-- **`Φ₀` is surjective** (`tate-nakayama-1-1-1-2-2`; blueprint.tex `tn:duality-QZ`,
"Case i = 0", "Surjective", ~L3494–3533). Any `g : ₙA/I_G A → ℚ/ℤ` factors through a
subgroup of the coinvariants `A_G` and extends to `A_G → ℚ/ℤ` by the injectivity
(divisibility) of `ℚ/ℤ = CFT.Foundations.QZMod`; the extension is an invariant
dual `f ∈ (Aᵛ)ᴳ` whose `Φ₀`-class hits `g`. Deferred to the proof task. -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0, "Surjective" (~L3494–3533)
theorem Φ₀_surjective (A : Rep ℤ G) : Function.Surjective (Φ₀ A) := by
  classical
  intro g
  -- `ℚ/ℤ` is an injective `ℤ`-module (divisible ⇒ Baer ⇒ injective), so the
  -- invariant-side pairing `phi0Pairing A QZMod` is surjective (`phi0Pairing_surjective`).
  obtain ⟨f, hf⟩ :=
    phi0Pairing_surjective A (QZMod (G := G)) CFT.Foundations.qzmod_injective_module g
  -- transport the witness back through the `H0`-iso and the cokernel quotient defining `Φ₀`.
  refine ⟨CategoryTheory.Limits.cokernel.π
      (CFT.Foundations.tateH0Norm ((Rep.ihom A).obj (QZMod (G := G))))
    ((groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).inv f), ?_⟩
  have hπ : CategoryTheory.Limits.cokernel.π
        (CFT.Foundations.tateH0Norm ((Rep.ihom A).obj (QZMod (G := G)))) ≫ Φ₀ A
      = (groupCohomology.H0Iso ((Rep.ihom A).obj (QZMod (G := G)))).hom
          ≫ ModuleCat.ofHom (phi0Pairing A (QZMod (G := G))) :=
    phi0General_π A (QZMod (G := G))
  rw [← ModuleCat.comp_apply, hπ, ModuleCat.comp_apply, ModuleCat.hom_inv_apply,
    ModuleCat.ofHom_apply, hf]

/-- **`Φ₀` is an isomorphism** (`tate-nakayama-1-1-1-2`; blueprint.tex
`tn:duality-QZ`, "Case i = 0", ~L3494–3533). Assembled from injectivity
(`Φ₀_injective`) and surjectivity (`Φ₀_surjective`) via mono + epi ⇒ iso in the
balanced (abelian) category `ModuleCat ℤ`. -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0 (~L3494–3533)
theorem isIso_Φ₀ (A : Rep ℤ G) : IsIso (Φ₀ A) := by
  have : Mono (Φ₀ A) := (ModuleCat.mono_iff_injective _).mpr (Φ₀_injective A)
  have : Epi (Φ₀ A) := (ModuleCat.epi_iff_surjective _).mpr (Φ₀_surjective A)
  exact isIso_of_mono_of_epi _

/-- **`ℚ/ℤ`-coefficient duality, base case `i = 0`** (`tn:duality-QZ`, "Case i = 0"):
the degree-`0` adjoint
`Ĥ⁰(G, Aᵛ) ⟶ Hom(Ĥ⁻¹(G, A), Ĥ⁻¹(G, ℚ/ℤ))` is an isomorphism.

Blueprint proof (blueprint.tex `tn:duality-QZ`, ~L3494–3533): the degree-0
factorization square `dualityAdjointQZ_zero_factorization` writes `dualityAdjointQZ A 0`
as `(tateCohomologyIsoNormQuotient Aᵛ).hom ≫ Φ₀ A ≫ (homSideIsoQZ A).hom` with the two
outer factors isomorphisms, so `IsIso (dualityAdjointQZ A 0)` reduces to
`IsIso (Φ₀ A)`, which is `isIso_Φ₀` (bijectivity of the explicit blueprint map via
divisibility/injectivity of `ℚ/ℤ = CFT.Foundations.QZMod`). -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality), Case i = 0
theorem tn_duality_QZ_zero (A : Rep ℤ G) : IsIso (dualityAdjointQZ A 0) := by
  classical
  rw [dualityAdjointQZ_zero_factorization A]
  exact IsIso.comp_isIso' inferInstance
    (IsIso.comp_isIso' (isIso_Φ₀ A) inferInstance)

/-! ### The single coupled dimension-shift step (`tn:duality-QZ`, "General i") -/

open CFT.Foundations (shiftDown shiftUp shiftDownIter shiftUpIter
  tateShiftUpStepIso' tateShiftDownStepIso' shiftUpIter_ihom_iso shiftDownIter_ihom_iso)

/-- **Dual-factor one-step shift iso** for `tn:duality-QZ` ("General i").
One positive Tate shift of the dual factor `Aᵛ = Hom(A, ℚ/ℤ)` combined with the
dual-clause identification `shiftUp(Aᵛ) ≅ (A₋₁)ᵛ` (`shiftUpIter_ihom_iso`,
foundations-6-4-4) gives
`Ĥⁱ(G, Aᵛ) ≅ Ĥⁱ⁻¹(G, (A₋₁)ᵛ)`, i.e. the domain of `dualityAdjointQZ A i` is
identified with the domain of `dualityAdjointQZ (shiftDown A) (i-1)`. -/
-- blueprint.tex tn:duality-QZ ("General i", ~L3535-3661): dual-side coupled shift
@[implicit_reducible]
noncomputable def dualityShiftDomIso (A : Rep ℤ G) (i : ℤ) :
    tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) i ≅
      tateCohomology ((Rep.ihom (shiftDown A)).obj (QZMod (G := G))) (i - 1) :=
  (tateShiftUpStepIso' ((Rep.ihom A).obj (QZMod (G := G))) i).trans
    ((tateCohomologyFunctor (i - 1)).mapIso (shiftUpIter_ihom_iso A QZMod 1))

/-- **Plain-factor one-step shift iso** for `tn:duality-QZ` ("General i").
One negative Tate shift of the plain factor, read backwards:
`Ĥ⁻ⁱ(G, A₋₁) ≅ Ĥ⁻ⁱ⁻¹(G, A)` (case `n = -i-1` of `tateShiftDownStepIso'`,
`foundations:dim-shift`). Its `i`-th and `(i-1)`-th plain factors agree:
`-(i-1)-1 = -i`, `-i-1` on the two sides. -/
-- blueprint.tex tn:duality-QZ ("General i", ~L3535-3661): plain-side coupled shift
noncomputable def dualityShiftPlainIso (A : Rep ℤ G) (i : ℤ) :
    tateCohomology (shiftDown A) (-(i - 1) - 1) ≅
      tateCohomology A (-i - 1) :=
  (eqToIso (show tateCohomology (shiftDown A) (-(i - 1) - 1)
      = tateCohomology (shiftDown A) (-i - 1 + 1) by congr 1; ring)).trans
    (tateShiftDownStepIso' A (-i - 1)).symm

/-- **Plain-factor `δ` / shift-iso compatibility** (`tn:duality-QZ`, "General i").
The inverse of the plain-factor shift iso `dualityShiftPlainIso A i` is, up to the
explicit `eqToHom` degree matching `-i-1+1 = -(i-1)-1`, exactly the Tate
connecting isomorphism `TateCohomology.δ` of the defining down-shift short exact sequence
`0 → A₋₁ → Ind_G(A) → A → 0` (`Foundations.shiftDownShortComplex A`) at degree
`-i-1`. This is the plain-factor connecting map that
`CFT.Cup.tateCup_delta_both_eval_step`, applied to
`SA := Foundations.shiftDownShortComplex A`, provides as its second-factor `δ`,
so inside the cup step the shift iso may be replaced by that connecting map.

The identity is definitional: `tateShiftDownStepIso' A n` is, by construction,
`asIso (TateCohomology.δ (shiftDownShortComplex_shortExact A) n)`, whose `.hom` is that
connecting map; `dualityShiftPlainIso A i` is that iso (at `n = -i-1`) read
backwards after an `eqToIso` degree rewrite, so its `.inv` is the connecting map
followed by the transported `eqToHom`. -/
-- blueprint.tex tn:duality-QZ ("General i", ~L3535-3661); foundations:dim-shift
theorem dualityShiftPlainIso_inv (A : Rep ℤ G) (i : ℤ) :
    (dualityShiftPlainIso A i).inv =
      TateCohomology.δ (Foundations.shiftDownShortComplex_shortExact A) (-i - 1) ≫
        eqToHom (show tateCohomology (shiftDown A) (-i - 1 + 1)
          = tateCohomology (shiftDown A) (-(i - 1) - 1) by
            congr 1; ring) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Dual-factor δ / shift-iso compatibility** (`tn:duality-QZ`, "General i").
The dual-side coupled-shift isomorphism `dualityShiftDomIso A i` is, up to the
degree bookkeeping `i = (i-1)+1`, the *inverse* of the dual-factor Tate connecting
map `TateCohomology.δ (dualSC (shiftDownShortComplex A) QZMod) (i-1)` of the internal-hom
dual of the down-shift sequence `0 → A₋₁ → Ind A → A → 0`.

Both sides express the identification `Ĥⁱ(G, Aᵛ) ≅ Ĥⁱ⁻¹(G, (A₋₁)ᵛ)`, but
`dualityShiftDomIso` builds it out of the *up-shift* SES of `Aᵛ = Hom(A,ℚ/ℤ)`
(`tateShiftUpStepIso'`) glued through the dual-clause iso `shiftUpIter_ihom_iso
A 1`, whereas the coupled cup step `CFT.Cup.tateCup_delta_both_eval_step` provides
it as `TateCohomology.δ` of `dualSC (shiftDownShortComplex A) QZMod`. This lemma is the
δ-compatibility bridge letting the latter replace the former inside the cup step.

Here `(dualSC (shiftDownShortComplex A) QZMod).X₁ = (Rep.ihom A).obj QZMod` and
`.X₃ = (Rep.ihom (shiftDown A)).obj QZMod`, so the connecting map at degree `i-1`
goes `Ĥⁱ⁻¹((A₋₁)ᵛ) → Ĥⁱ((A)ᵛ)`; its inverse matches `dualityShiftDomIso A i`.
The dual sequence's exactness `hSD` is carried as a hypothesis, exactly as in
`tateCup_delta_both_eval_step`. -/
-- blueprint.tex tn:duality-QZ ("General i", ~L3535-3661); dual-clause shiftUpIter_ihom_iso
theorem dualityShiftDomIso_hom_eq_tateδ_dualSC (A : Rep ℤ G) (i : ℤ)
    (hSD : (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
        (QZMod (G := G))).ShortExact) :
    TateCohomology.δ hSD (i - 1) =
      (dualityShiftDomIso A i).inv ≫
        eqToHom (show
          tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) i
            = tateCohomology
                (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
                  (QZMod (G := G))).X₁ ((i - 1) + 1) by
          congr 1; ring) := by
  -- Length (rule 6): necessary? yes — δ-naturality along `dualShiftBridgeIso` plus degree
  -- `eqToHom` bookkeeping, written as terms because motives over `dualSC … .X₁` fail; necessary.
  -- The short-complex iso `F : dualSC (shiftDownSC A) QZ ≅ shiftUpShortComplex (D A)`
  -- (`CFT.Cup.dualShiftBridgeIso`) has `F.hom.τ₁ = 𝟙` and
  -- `F.hom.τ₃ = (shiftUpIter_ihom_iso A 1).inv`. δ-naturality of `F` at degree
  -- `i-1` therefore identifies `TateCohomology.δ hSD (i-1)` with
  -- `(tateCohomologyFunctor (i-1)).map F.hom.τ₃ ≫ TateCohomology.δ hX2 (i-1)`, which is
  -- exactly `(dualityShiftDomIso A i).inv` (up to the degree `eqToHom`), since
  -- the latter is `mapIso (shiftUpIter_ihom_iso A 1) ≪≫ tateShiftUpStepIso' (D A) i`
  -- read backwards and `tateShiftUpStepIso'` unfolds to (an `eqToHom` composed
  -- with) that very `TateCohomology.δ`. blueprint.tex tn:duality-QZ (General i).
  have hX2 : (Foundations.shiftUpShortComplex
      ((Rep.ihom A).obj (QZMod (G := G)))).ShortExact :=
    Foundations.shiftUpShortComplex_shortExact _
  have hnat := TateCohomology.δ_naturality hSD hX2 (CFT.Cup.dualShiftBridgeIso A).hom (i - 1)
  -- `F.hom.τ₁` is the (defeq) identity `X₁ = X₁`; write it as `eqToHom` so that the
  -- functor image collapses to an `eqToHom` (avoids `map (𝟙 _)` transparency
  -- issues between `MonoidalClosed.ihom` and `Rep.ihom`). `F.hom.τ₃` is the dual
  -- dimension-shift iso inverse `(shiftUpIter_ihom_iso A 1).inv`.
  have hτ₁' : (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
          (QZMod (G := G))).X₁
        = (Foundations.shiftUpShortComplex
            ((Rep.ihom A).obj (QZMod (G := G)))).X₁ := rfl
  have hpeq : (tateCohomologyFunctor (i - 1 + 1)).obj
        (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A) (QZMod (G := G))).X₁
      = (tateCohomologyFunctor (i - 1 + 1)).obj
          (Foundations.shiftUpShortComplex ((Rep.ihom A).obj (QZMod (G := G)))).X₁ := by
    rw [hτ₁']
  have hmap : (tateCohomologyFunctor (i - 1 + 1)).map
        (CFT.Cup.dualShiftBridgeIso A).hom.τ₁ = eqToHom hpeq := by
    rw [show (CFT.Cup.dualShiftBridgeIso A).hom.τ₁ = eqToHom hτ₁' from rfl,
      CategoryTheory.eqToHom_map]
  rw [hmap, CategoryTheory.comp_eqToHom_iff] at hnat
  -- `dualityShiftDomIso.inv = map τ₃ ≫ (tateShiftUpStepIso' (D A) i).inv`, using that
  -- `F.hom.τ₃` is definitionally `(shiftUpIter_ihom_iso A 1).inv` (only the object
  -- annotations of the short-complex terms differ).
  have hDom : (dualityShiftDomIso A i).inv
      = (tateCohomologyFunctor (i - 1)).map
            (CFT.Cup.dualShiftBridgeIso A).hom.τ₃
          ≫ (tateShiftUpStepIso' ((Rep.ihom A).obj (QZMod (G := G))) i).inv := by
    rw [dualityShiftDomIso, Iso.trans_inv]
    rfl
  -- The `map τ₃`-free core identity: the dual-shift connecting map after the
  -- degree `eqToHom`s coincides with the shift-iso inverse. Proved as a *term*
  -- (no `rw`/`simp`) because the `(dualSC …).X₁` object (built from
  -- `MonoidalClosed.ihom`, only defeq to `Rep.ihom`) makes any tactic that
  -- abstracts a subterm fail its motive typecheck at `instances` transparency.
  have hE2 : tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) (i - 1 + 1)
      = tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) i := by
    congr 1; ring
  have hgoalexpr :
      tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) i
        = tateCohomology
            (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
              (QZMod (G := G))).X₁ ((i - 1) + 1) := by
    congr 1; ring
  have hstepinv : (tateShiftUpStepIso' ((Rep.ihom A).obj (QZMod (G := G))) i).inv
      = TateCohomology.δ hX2 (i - 1) ≫ eqToHom hE2 :=
    CFT.Foundations.tateShiftUpStepIso'_inv _ i
  have hcore : TateCohomology.δ hX2 (i - 1) ≫ eqToHom hpeq.symm
      = (tateShiftUpStepIso' ((Rep.ihom A).obj (QZMod (G := G))) i).inv
          ≫ eqToHom hgoalexpr :=
    ((Category.assoc (TateCohomology.δ hX2 (i - 1)) (eqToHom hE2) (eqToHom hgoalexpr)).trans
      (CategoryTheory.whisker_eq _ (eqToHom_trans hE2 hgoalexpr))).symm.trans
      (congrArg (· ≫ eqToHom hgoalexpr) hstepinv.symm)
  -- Whisker `map τ₃` back on (as terms, avoiding `rw` under `map τ₃`).
  rw [hnat, hDom]
  exact (Category.assoc _ _ _).trans
    ((CategoryTheory.whisker_eq _ hcore).trans (Category.assoc _ _ _).symm)
/-- Degree congruence for the second factor of a Tate cup product: rewriting the
second degree `q` to a propositionally-equal `q'` is conjugation by the evident
`eqToHom`s (on the second tensor factor of the source and on the target). -/
private lemma tateCup_deg_congr_right {X A' C : Rep ℤ G} (φ : X ⊗ A' ⟶ C)
    {p q q' : ℤ} (hq : q = q') :
    CFT.Cup.tateCup X A' C φ p q
      = MonoidalCategory.tensorHom (𝟙 (tateCohomology X p))
          (eqToHom (by rw [hq])) ≫ CFT.Cup.tateCup X A' C φ p q'
          ≫ eqToHom (by rw [hq]) := by
  subst hq; simp

/-- Degree congruence for the first factor of a Tate cup product: rewriting the
first degree `p` to a propositionally-equal `p'` is conjugation by the evident
`eqToHom`s (on the first tensor factor of the source and on the target). -/
private lemma tateCup_deg_congr_left {X A' C : Rep ℤ G} (φ : X ⊗ A' ⟶ C)
    {p p' q : ℤ} (hp : p = p') :
    CFT.Cup.tateCup X A' C φ p q
      = MonoidalCategory.tensorHom (eqToHom (by rw [hp]))
          (𝟙 (tateCohomology A' q)) ≫ CFT.Cup.tateCup X A' C φ p' q
          ≫ eqToHom (by rw [hp]) := by
  subst hp; simp

/-- Degree congruence for the Tate connecting map: rewriting the degree `a` to a
propositionally-equal `b` is conjugation by the evident `eqToHom`s. -/
private lemma tateδ_deg_congr {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact)
    {a b : ℤ} (hab : a = b) :
    TateCohomology.δ hS a
      = eqToHom (by rw [hab]) ≫ TateCohomology.δ hS b ≫ eqToHom (by rw [hab]) := by
  subst hab; simp

set_option maxHeartbeats 400000 in
-- Measured (hygiene-heartbeats-27-5, 2026-07): the coupled positive/negative
-- dimension-shift conjugation drives an `isDefEq` at line ~3275 that times out at
-- 200000 and 300000 but passes at 400000. The seam is the simultaneous
-- `dualityShiftDomIso`/`dualityShiftPlainIso` (`tateShiftUp`/`tateShiftDown`)
-- transport with the fixed `ℚ/ℤ` target -- a two-sided shift pair that
-- tasks/sources/TRANSPORT-API.md covers only per-single-shift, so the composed
-- defeq is not reducible through the documented one-shift helpers.
-- Length (rule 6): necessary? yes — > 100 lines, justified: coupled δ-step in the down
-- direction — reduce to the pairing identity `hpair` through
-- `dualityAdjointQZ_of_pairing_step` (extracted), then `tateCup_delta_both_eval_step` with the
-- two δ-bridges; the remaining length is `eqToHom` degree collars and tensor-interchange
-- helpers (`heleft`/`heright`) whose types mention this step's specific degrees, so an
-- extracted lemma would restate the same collars. The UP twin below mirrors it; a generic
-- 'collared tensor interchange' lemma is the extraction candidate if a third consumer appears.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Single coupled dimension-shift commuting square for `dualityAdjointQZ`**
(`tn:duality-QZ`, "General i", ~L3535-3661): the technical heart of the general-`i`
reduction. One simultaneous dimension shift — positive on the dual factor
(`dualityShiftDomIso`, via `tateShiftUpStepIso'` + `shiftUpIter_ihom_iso`) and
negative on the plain factor (`dualityShiftPlainIso`, via `tateShiftDownStepIso'`),
with the target `ℚ/ℤ` held fixed — expresses `dualityAdjointQZ A i` as the
isomorphism-conjugate, up to the invertible sign `ε = (-1)^{i.natAbs}` coming from
the per-step two-sided evaluation δ-identity
`CFT.Cup.tateCup_delta_both_eval_step` (`cup:delta-both-tate`(b), cup-14, sign
`(-1)^{(p+1)}` at first-factor degree `p = i-1`), of `dualityAdjointQZ (shiftDown A)
(i-1)`:

  `Φᵢ = ε · (domIso ≫ Φ_{i-1}(A₋₁) ≫ preᵛ(plainIso) ≫ (ℚ/ℤ degree matching))`.

The target map post-composes: contravariant functoriality of the internal hom in
its first argument (`MonoidalClosed.pre` applied to `plainIso.inv`) transports the
`Hom(Ĥ⁻ⁱ(G,A₋₁), -)` codomain to `Hom(Ĥ⁻ⁱ⁻¹(G,A), -)`, and the covariant
internal-hom action of an `eqToHom` reconciles the two `ℚ/ℤ`-degree spellings
(`(i-1)+(-(i-1)-1) = -1 = i+(-i-1)`). Both duality pairings land in `Ĥ⁻¹(G, ℚ/ℤ)`.

The exact normalization of the sign `ε` (a power of `-1`, hence an isomorphism) is
pinned in the proof from `tateCup_delta_both_eval_step`; the proof is deferred. -/
-- blueprint.tex tn:duality-QZ ("General i", ~L3535-3661)
theorem dualityAdjointQZ_shift_step (A : Rep ℤ G) (i : ℤ) :
    dualityAdjointQZ A i =
      ((-1 : ℤ) ^ i.natAbs) •
        ((dualityShiftDomIso A i).hom ≫
          dualityAdjointQZ (shiftDown A) (i - 1) ≫
            (MonoidalClosed.pre (dualityShiftPlainIso A i).inv).app
                (tateCohomology (QZMod (G := G))
                  ((i - 1) + (-(i - 1) - 1))) ≫
              (ihom (tateCohomology A (-i - 1))).map
                (eqToHom (show tateCohomology (QZMod (G := G))
                      ((i - 1) + (-(i - 1) - 1))
                    = tateCohomology (QZMod (G := G)) (i + (-i - 1)) by
                  congr 1; ring))) := by
  -- Mirror of `dualityAdjointQZ_shift_step_up`: reduce, via the curry/braiding
  -- transport engine `dualityAdjointQZ_of_pairing_step`, to the pairing-level
  -- coupled δ-identity `hpair`, assembled from
  -- `CFT.Cup.tateCup_delta_both_eval_step` at `SA := shiftDownShortComplex A`,
  -- `C := QZMod`, `p = i-1`, `q = -i-1`, together with the landed shift-iso ↔
  -- `TateCohomology.δ` bridges `dualityShiftDomIso_hom_eq_tateδ_dualSC` (dual factor,
  -- inverted here) and `dualityShiftPlainIso_inv` (plain factor, direct).
  refine dualityAdjointQZ_of_pairing_step A (shiftDown A) i (i - 1)
    (dualityShiftDomIso A i) (dualityShiftPlainIso A i)
    ((-1 : ℤ) ^ i.natAbs) ?_
  -- === Pairing-level coupled δ-identity `hpair`. ===
  have hSA := Foundations.shiftDownShortComplex_shortExact A
  have hSD : (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
      (QZMod (G := G))).ShortExact :=
    ShortComplex.shortExact_of_iso (CFT.Cup.dualShiftBridgeIso A).symm
      (Foundations.shiftUpShortComplex_shortExact ((Rep.ihom A).obj (QZMod (G := G))))
  -- Dual-factor δ-bridge: `TateCohomology.δ hSD (i-1) = domIso.inv ≫ eqToHom`.
  have hδd := dualityShiftDomIso_hom_eq_tateδ_dualSC A i hSD
  -- Package the dual δ as an iso whose `.hom` is `TateCohomology.δ hSD (i-1)` (typed via
  -- `dualSC` so `.inv`'s (co)domains match the `cup1`/`cup2` spellings syntactically).
  set δdIso : tateCohomology (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
        (QZMod (G := G))).X₃ (i - 1)
      ≅ tateCohomology (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
          (QZMod (G := G))).X₁ ((i - 1) + 1) :=
    (dualityShiftDomIso A i).symm ≪≫
      eqToIso (show tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) i
        = tateCohomology (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
            (QZMod (G := G))).X₁ ((i - 1) + 1) by congr 1; ring) with hδdiso
  have hδdh : TateCohomology.δ hSD (i - 1) = δdIso.hom := by
    rw [hδdiso, hδd]; rfl
  have hdominv : (dualityShiftDomIso A i).hom
      = eqToHom (show tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) i
          = tateCohomology (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
              (QZMod (G := G))).X₁ ((i - 1) + 1) by congr 1; ring) ≫ δdIso.inv := by
    rw [hδdiso]; simp
  have hih : δdIso.inv ≫ TateCohomology.δ hSD (i - 1) = 𝟙 _ := by
    rw [hδdh]; exact δdIso.inv_hom_id
  -- The per-step two-sided evaluation δ-identity.
  have hstep := CFT.Cup.tateCup_delta_both_eval_step hSA (QZMod (G := G)) hSD (i - 1) (-i - 1)
  clear_value δdIso
  set cup1 := CFT.Cup.tateCup (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
      (QZMod (G := G))).X₁ (Foundations.shiftDownShortComplex A).X₃ (QZMod (G := G))
      (CFT.Cup.evalPairing (Foundations.shiftDownShortComplex A).X₃ (QZMod (G := G)))
      ((i - 1) + 1) (-i - 1) with hcup1def
  set cup2 := CFT.Cup.tateCup (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
      (QZMod (G := G))).X₃ (Foundations.shiftDownShortComplex A).X₁ (QZMod (G := G))
      (CFT.Cup.evalPairing (Foundations.shiftDownShortComplex A).X₁ (QZMod (G := G)))
      (i - 1) ((-i - 1) + 1) with hcup2def
  have hP1cup : CFT.Cup.tateCup ((Rep.ihom A).obj (QZMod (G := G))) A (QZMod (G := G))
      (evalPairing A (QZMod (G := G))) ((i - 1) + 1) (-i - 1) = cup1 := rfl
  have hbridge2 : CFT.Cup.tateCup ((Rep.ihom (shiftDown A)).obj (QZMod (G := G)))
      (shiftDown A) (QZMod (G := G)) (evalPairing (shiftDown A) (QZMod (G := G)))
      (i - 1) ((-i - 1) + 1) = cup2 := rfl
  -- Rewrite both file-spelled pairings onto the `cup1`/`cup2` spellings.
  rw [show dualityPairingQZ A i
        = CFT.Cup.tateCup ((Rep.ihom A).obj (QZMod (G := G))) A (QZMod (G := G))
            (evalPairing A (QZMod (G := G))) i (-i - 1) from rfl,
      tateCup_deg_congr_left (evalPairing A (QZMod (G := G)))
        (show (i : ℤ) = (i - 1) + 1 by ring),
      hP1cup,
      show dualityPairingQZ (shiftDown A) (i - 1)
        = CFT.Cup.tateCup ((Rep.ihom (shiftDown A)).obj (QZMod (G := G))) (shiftDown A)
            (QZMod (G := G)) (evalPairing (shiftDown A) (QZMod (G := G)))
            (i - 1) (-(i - 1) - 1) from rfl,
      tateCup_deg_congr_right (evalPairing (shiftDown A) (QZMod (G := G)))
        (show (-(i - 1) - 1 : ℤ) = (-i - 1) + 1 by ring),
      hbridge2]
  -- Expand `(domIso.hom ⊗ plainIso.inv)` into a δd/δa core with `eqToHom` collars.
  have hfull : ((dualityShiftDomIso A i).hom ⊗ₘ (dualityShiftPlainIso A i).inv)
      = (eqToHom (show tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) i
            = tateCohomology (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
                (QZMod (G := G))).X₁ ((i - 1) + 1) by congr 1; ring)
          ⊗ₘ 𝟙 (tateCohomology A (-i - 1)))
        ≫ (δdIso.inv ⊗ₘ TateCohomology.δ hSA (-i - 1))
        ≫ (𝟙 (tateCohomology (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
              (QZMod (G := G))).X₃ (i - 1))
            ⊗ₘ eqToHom (show tateCohomology (shiftDown A) (-i - 1 + 1)
              = tateCohomology (shiftDown A) (-(i - 1) - 1) by congr 1; ring)) := by
    rw [hdominv, dualityShiftPlainIso_inv]
    simp only [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    rfl
  rw [hfull]
  -- The step lemma's target `eqToHom` and its reverse.
  have heqA : tateCohomology (QZMod (G := G)) (((i - 1) + 1) + (-i - 1))
      = tateCohomology (QZMod (G := G)) ((i - 1) + ((-i - 1) + 1)) := by
    congr 1; ring
  have hrev : tateCohomology (QZMod (G := G)) ((i - 1) + ((-i - 1) + 1))
      = tateCohomology (QZMod (G := G)) (((i - 1) + 1) + (-i - 1)) := heqA.symm
  -- Tensor-interchange helpers.
  have heleft : (δdIso.inv ⊗ₘ TateCohomology.δ hSA (-i - 1))
      = (δdIso.inv ⊗ₘ 𝟙 (tateCohomology
            (Foundations.shiftDownShortComplex A).X₃ (-i - 1)))
        ≫ (𝟙 (tateCohomology (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
            (QZMod (G := G))).X₃ (i - 1)) ⊗ₘ TateCohomology.δ hSA (-i - 1)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  have heright : (δdIso.inv ⊗ₘ 𝟙 (tateCohomology
          (Foundations.shiftDownShortComplex A).X₃ (-i - 1)))
        ≫ (TateCohomology.δ hSD (i - 1) ⊗ₘ 𝟙 (tateCohomology
            (Foundations.shiftDownShortComplex A).X₃ (-i - 1)))
      = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hih, Category.comp_id,
      MonoidalCategory.id_tensorHom_id]
  rcases Int.even_or_odd i with hpar | hpar
  · have hε : ((-1 : ℤ) ^ i.natAbs) = 1 := Even.neg_one_pow (Int.natAbs_even.mpr hpar)
    have hε' : ((-1 : ℤ) ^ ((i - 1) + 1).natAbs) = 1 := by
      rw [show ((i - 1) + 1 : ℤ) = i by ring]; exact hε
    rw [hε, one_smul]
    rw [hε'] at hstep
    replace hstep :
        (TateCohomology.δ hSD (i - 1) ⊗ₘ 𝟙 (tateCohomology
              (Foundations.shiftDownShortComplex A).X₃ (-i - 1))) ≫ cup1 ≫ eqToHom heqA
          = (𝟙 (tateCohomology (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
              (QZMod (G := G))).X₃ (i - 1)) ⊗ₘ TateCohomology.δ hSA (-i - 1)) ≫ cup2 := by
      rw [hstep]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      simp only [ModuleCat.hom_smul, LinearMap.smul_apply]; module
    have hcup1 : cup1 ≫ eqToHom heqA
        = (δdIso.inv ⊗ₘ TateCohomology.δ hSA (-i - 1)) ≫ cup2 := by
      calc cup1 ≫ eqToHom heqA
          = ((δdIso.inv ⊗ₘ 𝟙 _) ≫ (TateCohomology.δ hSD (i - 1) ⊗ₘ 𝟙 _))
                ≫ cup1 ≫ eqToHom heqA := by rw [heright, Category.id_comp]
        _ = (δdIso.inv ⊗ₘ 𝟙 _)
                ≫ ((TateCohomology.δ hSD (i - 1) ⊗ₘ 𝟙 _) ≫ cup1 ≫ eqToHom heqA) := by
              rw [Category.assoc]
        _ = (δdIso.inv ⊗ₘ 𝟙 _)
                ≫ ((𝟙 _ ⊗ₘ TateCohomology.δ hSA (-i - 1)) ≫ cup2) := by rw [hstep]
        _ = (δdIso.inv ⊗ₘ TateCohomology.δ hSA (-i - 1)) ≫ cup2 := by
              rw [← Category.assoc, ← heleft]
    have hB : cup1
        = (δdIso.inv ⊗ₘ TateCohomology.δ hSA (-i - 1)) ≫ cup2 ≫ eqToHom hrev := by
      have h2 := congrArg (· ≫ eqToHom hrev) hcup1
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
      rw [← h2]
    rw [hB]
    -- Residual pure categorical-coherence identity: both sides are
    -- `(e ⊗ₘ 𝟙) ≫ (δdIso.inv ⊗ₘ TateCohomology.δ hSA) ≫ cup2 ≫ (eqToHom)`, differing only by a
    -- collapsing `eqToHom` collar `(𝟙 ⊗ₘ e_pl) ≫ (𝟙 ⊗ₘ e_R) = 𝟙` on the plain factor
    -- and by defeq-but-non-syntactic `dualSC.X₃` vs `Rep.ihom` object spellings.
    -- `whiskerLeft`/`whiskerRight` turn the tensor collar into `eqToHom`s;
    -- `erw`'s up-to-defeq matching bridges the object-spelling wall so that
    -- associativity, `eqToHom_trans(_assoc)` and `eqToHom_refl` collapse the collar
    -- to `𝟙`, leaving both sides definitionally equal.
    simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
      MonoidalCategory.whiskerLeft_eqToHom, MonoidalCategory.eqToHom_whiskerRight,
      Cup.dualSC_X₃, Cup.dualSC_X₁]
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc]
    simp only [eqToHom_trans]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  · have hε : ((-1 : ℤ) ^ i.natAbs) = -1 := Odd.neg_one_pow (Int.natAbs_odd.mpr hpar)
    have hε' : ((-1 : ℤ) ^ ((i - 1) + 1).natAbs) = -1 := by
      rw [show ((i - 1) + 1 : ℤ) = i by ring]; exact hε
    rw [hε, neg_one_smul]
    rw [hε'] at hstep
    replace hstep :
        (TateCohomology.δ hSD (i - 1) ⊗ₘ 𝟙 (tateCohomology
              (Foundations.shiftDownShortComplex A).X₃ (-i - 1))) ≫ cup1 ≫ eqToHom heqA
          = -((𝟙 (tateCohomology (CFT.Cup.dualSC (Foundations.shiftDownShortComplex A)
              (QZMod (G := G))).X₃ (i - 1)) ⊗ₘ TateCohomology.δ hSA (-i - 1)) ≫ cup2) := by
      rw [hstep]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_neg,
        LinearMap.neg_apply]; module
    have hcup1 : cup1 ≫ eqToHom heqA
        = -((δdIso.inv ⊗ₘ TateCohomology.δ hSA (-i - 1)) ≫ cup2) := by
      calc cup1 ≫ eqToHom heqA
          = ((δdIso.inv ⊗ₘ 𝟙 _) ≫ (TateCohomology.δ hSD (i - 1) ⊗ₘ 𝟙 _))
                ≫ cup1 ≫ eqToHom heqA := by rw [heright, Category.id_comp]
        _ = (δdIso.inv ⊗ₘ 𝟙 _)
                ≫ ((TateCohomology.δ hSD (i - 1) ⊗ₘ 𝟙 _) ≫ cup1 ≫ eqToHom heqA) := by
              rw [Category.assoc]
        _ = (δdIso.inv ⊗ₘ 𝟙 _)
                ≫ (-((𝟙 _ ⊗ₘ TateCohomology.δ hSA (-i - 1)) ≫ cup2)) := by rw [hstep]
        _ = -((δdIso.inv ⊗ₘ 𝟙 _)
                ≫ ((𝟙 _ ⊗ₘ TateCohomology.δ hSA (-i - 1)) ≫ cup2)) := by
              rw [Preadditive.comp_neg]
        _ = -((δdIso.inv ⊗ₘ TateCohomology.δ hSA (-i - 1)) ≫ cup2) := by
              rw [← Category.assoc, ← heleft]
    have hB : cup1
        = -((δdIso.inv ⊗ₘ TateCohomology.δ hSA (-i - 1)) ≫ cup2 ≫ eqToHom hrev) := by
      have h2 := congrArg (· ≫ eqToHom hrev) hcup1
      simp only [Preadditive.neg_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id] at h2
      rw [← h2]
    rw [hB]
    -- Same residual coherence identity as the even case, modulo an overall sign
    -- which we normalise out with `neg_comp`/`comp_neg` and `neg_inj`.
    erw [Preadditive.neg_comp]
    rw [Preadditive.comp_neg]
    congr 1
    simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
      MonoidalCategory.whiskerLeft_eqToHom, MonoidalCategory.eqToHom_whiskerRight,
      Cup.dualSC_X₃, Cup.dualSC_X₁]
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc]
    simp only [eqToHom_trans]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

/-! ### The coupled dimension-shift step, UP direction (`tn:duality-QZ`, "General i") -/

/-- **Dual-factor one-step shift iso, UP direction** for `tn:duality-QZ`
("General i"). Mirror of `dualityShiftDomIso`: one *negative* Tate shift of the
dual factor `Aᵛ = Hom(A, ℚ/ℤ)` (via `tateShiftDownStepIso'`), combined with the
dual-clause identification in the down direction `shiftDown(Aᵛ) ≅ (shiftUp A)ᵛ`
(`shiftDownIter_ihom_iso A 1`, foundations-6-4-4-4; note `shiftDownIter X 1 =
shiftDown X` and `shiftUpIter A 1 = shiftUp A` definitionally), gives
`Ĥⁱ(G, Aᵛ) ≅ Ĥⁱ⁺¹(G, (shiftUp A)ᵛ)`, i.e. the domain of `dualityAdjointQZ A i`
is identified with the domain of `dualityAdjointQZ (shiftUp A) (i+1)`. -/
-- blueprint.tex tn:duality-QZ ("General i", ~L3535-3661): dual-side coupled shift, UP
@[implicit_reducible]
noncomputable def dualityShiftDomIsoUp (A : Rep ℤ G) (i : ℤ) :
    tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) i ≅
      tateCohomology ((Rep.ihom (shiftUp A)).obj (QZMod (G := G))) (i + 1) :=
  (tateShiftDownStepIso' ((Rep.ihom A).obj (QZMod (G := G))) i).trans
    ((tateCohomologyFunctor (i + 1)).mapIso (shiftDownIter_ihom_iso A QZMod 1))

/-- **Plain-factor one-step shift iso, UP direction** for `tn:duality-QZ`
("General i"). Mirror of `dualityShiftPlainIso`: one *positive* Tate shift of the
plain factor, read backwards, `Ĥ⁻⁽ⁱ⁺¹⁾⁻¹(G, shiftUp A) ≅ Ĥ⁻ⁱ⁻¹(G, A)` (case
`n = -i-1` of `tateShiftUpStepIso'`, `foundations:dim-shift`). Degree bookkeeping:
`-(i+1)-1 = -i-2 = (-i-1)-1`. -/
-- blueprint.tex tn:duality-QZ ("General i", ~L3535-3661): plain-side coupled shift, UP
noncomputable def dualityShiftPlainIsoUp (A : Rep ℤ G) (i : ℤ) :
    tateCohomology (shiftUp A) (-(i + 1) - 1) ≅
      tateCohomology A (-i - 1) :=
  (eqToIso (show tateCohomology (shiftUp A) (-(i + 1) - 1)
      = tateCohomology (shiftUp A) (-i - 1 - 1) by congr 1; ring)).trans
    (tateShiftUpStepIso' A (-i - 1)).symm

/-- **Plain-factor `δ` / shift-iso compatibility, UP direction** (`tn:duality-QZ`,
"General i"). Mirror of `dualityShiftPlainIso_inv` for the up-shift step. The
`.hom` of the plain-factor shift iso `dualityShiftPlainIsoUp A i` is, up to the
explicit `eqToHom` degree matchings (`-(i+1)-1 = -i-1-1` on the source and
`-i-1-1+1 = -i-1` on the target), exactly the Tate connecting isomorphism `TateCohomology.δ`
of the defining up-shift short exact sequence `0 → A → Ind_G(A) → A₁ → 0`
(`Foundations.shiftUpShortComplex A`) at degree `-i-1-1`. This is the plain-factor
connecting map that `CFT.Cup.tateCup_delta_both_eval_step`, applied to
`SA := Foundations.shiftUpShortComplex A`, provides as its second-factor `δ`
(`TateCohomology.δ SA : Ĥᵍ(shiftUp A) → Ĥ^{g+1}(A)`), so inside the cup step the shift iso
may be replaced by that connecting map.

The identity is definitional: `tateShiftUpStepIso' A n` is, by construction,
`(eqToIso _).trans (asIso (TateCohomology.δ (shiftUpShortComplex_shortExact A) (n-1))).symm`
(see `CFT/Foundations/DimensionShift.lean`), so `(tateShiftUpStepIso' A (-i-1)).inv`
is `TateCohomology.δ (…) (-i-1-1)` followed by an `eqToHom`, and `dualityShiftPlainIsoUp A i`
reads that iso backwards after an `eqToIso` degree rewrite — hence its `.hom` is the
connecting map bracketed by the transported `eqToHom`s. -/
-- blueprint.tex tn:duality-QZ ("General i", ~L3535-3661); foundations:dim-shift
theorem dualityShiftPlainIsoUp_hom (A : Rep ℤ G) (i : ℤ) :
    (dualityShiftPlainIsoUp A i).hom =
      eqToHom (show tateCohomology (shiftUp A) (-(i + 1) - 1)
          = tateCohomology (shiftUp A) (-i - 1 - 1) by congr 1; ring) ≫
        TateCohomology.δ (Foundations.shiftUpShortComplex_shortExact A) (-i - 1 - 1) ≫
          eqToHom (show tateCohomology A (-i - 1 - 1 + 1)
            = tateCohomology A (-i - 1) by congr 1; ring) :=
  rfl

-- Length (rule 6): necessary? yes — > 100 lines, justified: mirror of
-- `dualityAdjointQZ_shift_step` in the up direction; same structure (pairing engine extracted,
-- δ-bridges `dualityShiftDomIsoUp_hom_eq_tateδ_dualSC` / `dualityShiftPlainIsoUp_hom`
-- extracted), length is degree collars specific to this step.
set_option backward.isDefEq.respectTransparency.types false in
/-- **Single coupled dimension-shift commuting square for `dualityAdjointQZ`,
UP direction** (`tn:duality-QZ`, "General i", ~L3535-3661): the mirror of
`dualityAdjointQZ_shift_step` that INCREASES `i`, needed to drive the `i ≤ 0`
induction upward to the base case `i = 0`. One simultaneous dimension shift —
negative on the dual factor (`dualityShiftDomIsoUp`, via `tateShiftDownStepIso'` +
`shiftDownIter_ihom_iso`) and positive on the plain factor
(`dualityShiftPlainIsoUp`, via `tateShiftUpStepIso'`), with the target `ℚ/ℤ` held
fixed at degree `-1` — expresses `dualityAdjointQZ A i` as the
isomorphism-conjugate, up to the invertible sign `ε' = (-1)^{(i+1).natAbs}`
coming from the per-step two-sided evaluation δ-identity
`CFT.Cup.tateCup_delta_both_eval_step` (`cup:delta-both-tate`(b), cup-14) applied
in this shift direction, of `dualityAdjointQZ (shiftUp A) (i+1)`:

  `Φᵢ = ε' · (domIsoUp ≫ Φ_{i+1}(shiftUp A) ≫ preᵛ(plainIsoUp) ≫ (ℚ/ℤ degree matching))`.

The covariant internal-hom action of an `eqToHom` reconciles the two `ℚ/ℤ`-degree
spellings (`(i+1)+(-(i+1)-1) = -1 = i+(-i-1)`). The exact normalization of the
sign `ε'` (a power of `-1`, hence an isomorphism) is pinned in the proof from
`tateCup_delta_both_eval_step`; the proof is deferred. -/
-- blueprint.tex tn:duality-QZ ("General i", ~L3535-3661)
theorem dualityAdjointQZ_shift_step_up (A : Rep ℤ G) (i : ℤ) :
    dualityAdjointQZ A i =
      ((-1 : ℤ) ^ (i + 1).natAbs) •
        ((dualityShiftDomIsoUp A i).hom ≫
          dualityAdjointQZ (shiftUp A) (i + 1) ≫
            (MonoidalClosed.pre (dualityShiftPlainIsoUp A i).inv).app
                (tateCohomology (QZMod (G := G))
                  ((i + 1) + (-(i + 1) - 1))) ≫
              (ihom (tateCohomology A (-i - 1))).map
                (eqToHom (show tateCohomology (QZMod (G := G))
                      ((i + 1) + (-(i + 1) - 1))
                    = tateCohomology (QZMod (G := G)) (i + (-i - 1)) by
                  congr 1; omega))) := by
  -- Reduce, via the proven curry/braiding transport engine
  -- (`dualityAdjointQZ_of_pairing_step`), to the *pairing-level* coupled
  -- δ-identity `hpair`.  The engine discharges all of the `curry`/braiding/`pre`
  -- transport; the residual `hpair` is assembled from
  -- `CFT.Cup.tateCup_delta_both_eval_step` (at `SA := shiftUpShortComplex A`,
  -- `C := QZMod`, `p = i`, `q = -(i+1)-1`) together with the landed shift-iso ↔
  -- `TateCohomology.δ` bridges `dualityShiftDomIsoUp_hom_eq_tateδ_dualSC` and
  -- `dualityShiftPlainIsoUp_hom`.  It is the deferred child task
  -- `tate-nakayama-1-1-2-2-1-1-4`; see the task notes for the full recipe
  -- (including the `ℤ`-linear `smul`-instance parity workaround).
  refine dualityAdjointQZ_of_pairing_step A (shiftUp A) i (i + 1)
    (dualityShiftDomIsoUp A i) (dualityShiftPlainIsoUp A i)
    ((-1 : ℤ) ^ (i + 1).natAbs) ?_
  -- === Pairing-level coupled δ-identity `hpair`. ===
  have hSA := Foundations.shiftUpShortComplex_shortExact A
  have hSD : (CFT.Cup.dualSC (Foundations.shiftUpShortComplex A)
      (QZMod (G := G))).ShortExact :=
    ShortComplex.shortExact_of_iso (CFT.Cup.dualShiftBridgeIsoUp A).symm
      (Foundations.shiftDownShortComplex_shortExact ((Rep.ihom A).obj (QZMod (G := G))))
  -- Dual-factor δ-bridge (inline of `dualityShiftDomIsoUp_hom_eq_tateδ_dualSC`,
  -- declared later in the file).
  have hδd : TateCohomology.δ hSD i = (dualityShiftDomIsoUp A i).hom := by
    have hX2 := Foundations.shiftDownShortComplex_shortExact ((Rep.ihom A).obj (QZMod (G := G)))
    set M := (tateCohomologyFunctor (i + 1)).mapIso
      (shiftDownIter_ihom_iso A QZMod 1) with hM
    have key : TateCohomology.δ hSD i ≫ M.inv = TateCohomology.δ hX2 i := by
      have h := TateCohomology.δ_naturality hSD hX2 (CFT.Cup.dualShiftBridgeIsoUp A).hom i
      have e3 : (tateCohomologyFunctor i).map
            (CFT.Cup.dualShiftBridgeIsoUp A).hom.τ₃
          = 𝟙 (tateCohomology
              (Foundations.shiftDownShortComplex ((Rep.ihom A).obj (QZMod (G := G)))).X₃ i) := by
        rw [CFT.Cup.dualShiftBridgeIsoUp_hom_τ₃]
        exact (tateCohomologyFunctor i).map_id _
      rw [e3] at h
      exact h.trans (Category.id_comp _)
    have hgoal := (Iso.comp_inv_eq M).mp key
    rw [dualityShiftDomIsoUp, Iso.trans_hom]
    exact hgoal
  -- Package the plain δ as an isomorphism (Tate-acyclic induced middle term).
  set δpIso : tateCohomology (Foundations.shiftUpShortComplex A).X₃ (-(i + 1) - 1)
      ≅ tateCohomology A ((-(i + 1) - 1) + 1) :=
    CFT.Cup.tateδIsoOfAcyclicMiddle hSA
      (fun n => Foundations.isZero_tateCohomology_ind_full A n) (-(i + 1) - 1) with hδpiso
  have hδph : TateCohomology.δ hSA (-(i + 1) - 1) = δpIso.hom := by rw [hδpiso]; rfl
  -- Plain-factor δ / shift-iso compatibility: `plainIsoUp.hom ≫ es = TateCohomology.δ hSA q`.
  have hpl :
      (dualityShiftPlainIsoUp A i).hom ≫
          eqToHom (show tateCohomology A (-i - 1)
            = tateCohomology A ((-(i + 1) - 1) + 1) by congr 1; omega)
        = TateCohomology.δ hSA (-(i + 1) - 1) := by
    have hdc : TateCohomology.δ hSA (-i - 1 - 1)
        = eqToHom (show tateCohomology (shiftUp A) (-i - 1 - 1)
            = tateCohomology (shiftUp A) (-(i + 1) - 1) by congr 1; omega) ≫
          TateCohomology.δ hSA (-(i + 1) - 1) ≫
          eqToHom (show tateCohomology A (-(i + 1) - 1 + 1)
            = tateCohomology A (-i - 1 - 1 + 1) by congr 1; omega) := by
      exact tateδ_deg_congr hSA (show (-i - 1 - 1 : ℤ) = -(i + 1) - 1 by omega)
    rw [dualityShiftPlainIsoUp_hom, hdc]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  -- `plainIsoUp.inv = es ≫ δpIso.inv`.
  have hpinv :
      (dualityShiftPlainIsoUp A i).inv
        = eqToHom (show tateCohomology A (-i - 1)
            = tateCohomology A ((-(i + 1) - 1) + 1) by congr 1; omega) ≫ δpIso.inv := by
    have h2 := congrArg (· ≫ δpIso.inv) hpl
    rw [Category.assoc, hδph] at h2
    have h3 := h2.trans δpIso.hom_inv_id
    exact ((CategoryTheory.Iso.hom_comp_eq_id (dualityShiftPlainIsoUp A i)).mp h3).symm
  -- The per-step two-sided evaluation δ-identity (raw `CFT.Cup` form): the
  -- remaining work is to transport `hstep` (whose `X₁/X₃` and `evalPairing` are
  -- `CFT.Cup`-spelled, and whose `ε •` uses the `CFT.Cup` `SMul` instance) onto
  -- the goal's file-spelled, file-`SMul` pairing identity, using `hδd`, `hpinv`,
  -- `hδph`, the degree-congruences, and the `smul`-diamond bridge described in
  -- the task notes.
  have hstep := CFT.Cup.tateCup_delta_both_eval_step hSA (QZMod (G := G)) hSD i (-(i + 1) - 1)
  clear_value δpIso
  have hih : δpIso.inv ≫ TateCohomology.δ hSA (-(i + 1) - 1) = 𝟙 _ := by
    rw [hδph]; exact δpIso.inv_hom_id
  set cup1 := CFT.Cup.tateCup (CFT.Cup.dualSC (Foundations.shiftUpShortComplex A)
      (QZMod (G := G))).X₁ (Foundations.shiftUpShortComplex A).X₃ (QZMod (G := G))
      (CFT.Cup.evalPairing (Foundations.shiftUpShortComplex A).X₃ (QZMod (G := G)))
      (i + 1) (-(i + 1) - 1) with hcup1def
  set cup2 := CFT.Cup.tateCup (CFT.Cup.dualSC (Foundations.shiftUpShortComplex A)
      (QZMod (G := G))).X₃ (Foundations.shiftUpShortComplex A).X₁ (QZMod (G := G))
      (CFT.Cup.evalPairing (Foundations.shiftUpShortComplex A).X₁ (QZMod (G := G)))
      i (-(i + 1) - 1 + 1) with hcup2def
  have hP1 : dualityPairingQZ (shiftUp A) (i + 1) = cup1 := rfl
  have hbridge : CFT.Cup.tateCup ((Rep.ihom A).obj (QZMod (G := G))) A (QZMod (G := G))
      (evalPairing A (QZMod (G := G))) i (-(i + 1) - 1 + 1) = cup2 := rfl
  rw [show dualityPairingQZ A i
        = CFT.Cup.tateCup ((Rep.ihom A).obj (QZMod (G := G))) A (QZMod (G := G))
            (evalPairing A (QZMod (G := G))) i (-i - 1) from rfl,
      tateCup_deg_congr_right (evalPairing A (QZMod (G := G)))
        (show (-i - 1 : ℤ) = -(i + 1) - 1 + 1 by omega),
      hbridge]
  have hfull : ((dualityShiftDomIsoUp A i).hom ⊗ₘ (dualityShiftPlainIsoUp A i).inv)
      = (𝟙 (tateCohomology (CFT.Cup.dualSC (Foundations.shiftUpShortComplex A)
            (QZMod (G := G))).X₃ i)
          ⊗ₘ eqToHom (show tateCohomology A (-i - 1)
            = tateCohomology A ((-(i + 1) - 1) + 1) by congr 1; omega))
          ≫ (TateCohomology.δ hSD i ⊗ₘ δpIso.inv) := by
    rw [← hδd, hpinv, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
    rfl
  rw [hfull, hP1]
  have heleft : (TateCohomology.δ hSD i ⊗ₘ δpIso.inv)
      = (𝟙 (tateCohomology (CFT.Cup.dualSC (Foundations.shiftUpShortComplex A)
            (QZMod (G := G))).X₃ i) ⊗ₘ δpIso.inv)
        ≫ (TateCohomology.δ hSD i ⊗ₘ 𝟙 (tateCohomology
            (Foundations.shiftUpShortComplex A).X₃ (-(i + 1) - 1))) := by
    exact (MonoidalCategory.id_tensor_comp_tensor_id δpIso.inv (TateCohomology.δ hSD i)).symm
  have heright : (𝟙 (tateCohomology (CFT.Cup.dualSC (Foundations.shiftUpShortComplex A)
            (QZMod (G := G))).X₃ i) ⊗ₘ δpIso.inv)
        ≫ (𝟙 (tateCohomology (CFT.Cup.dualSC (Foundations.shiftUpShortComplex A)
            (QZMod (G := G))).X₃ i) ⊗ₘ TateCohomology.δ hSA (-(i + 1) - 1))
      = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hih]
    exact MonoidalCategory.id_tensorHom_id _ _
  rcases Int.even_or_odd (i + 1) with hpar | hpar
  · have hε : ((-1 : ℤ) ^ (i + 1).natAbs) = 1 := Even.neg_one_pow (Int.natAbs_even.mpr hpar)
    rw [hε, one_smul]
    rw [hε] at hstep
    replace hstep :
        (TateCohomology.δ hSD i ⊗ₘ 𝟙 (tateCohomology
              (Foundations.shiftUpShortComplex A).X₃ (-(i + 1) - 1)))
            ≫ cup1 ≫ eqToHom (show tateCohomology (QZMod (G := G))
                ((i + 1) + (-(i + 1) - 1))
                = tateCohomology (QZMod (G := G)) (i + ((-(i + 1) - 1) + 1)) by
              congr 1; omega)
          = (𝟙 (tateCohomology (CFT.Cup.dualSC (Foundations.shiftUpShortComplex A)
              (QZMod (G := G))).X₃ i) ⊗ₘ TateCohomology.δ hSA (-(i + 1) - 1)) ≫ cup2 := by
      rw [hstep]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      simp only [ModuleCat.hom_smul, LinearMap.smul_apply]; module
    have hB : cup2 = (TateCohomology.δ hSD i ⊗ₘ δpIso.inv) ≫ cup1
        ≫ eqToHom (show tateCohomology (QZMod (G := G)) ((i + 1) + (-(i + 1) - 1))
            = tateCohomology (QZMod (G := G)) (i + ((-(i + 1) - 1) + 1)) by
          congr 1; omega) := by
      rw [heleft, Category.assoc, hstep, ← Category.assoc, heright]
      exact (Category.id_comp cup2).symm
    rw [hB]
    erw [Category.assoc, Category.assoc, Category.assoc, eqToHom_trans]
    rfl
  · have hε : ((-1 : ℤ) ^ (i + 1).natAbs) = -1 := Odd.neg_one_pow (Int.natAbs_odd.mpr hpar)
    rw [hε, neg_one_smul]
    rw [hε] at hstep
    replace hstep :
        (TateCohomology.δ hSD i ⊗ₘ 𝟙 (tateCohomology
              (Foundations.shiftUpShortComplex A).X₃ (-(i + 1) - 1)))
            ≫ cup1 ≫ eqToHom (show tateCohomology (QZMod (G := G))
                ((i + 1) + (-(i + 1) - 1))
                = tateCohomology (QZMod (G := G)) (i + ((-(i + 1) - 1) + 1)) by
              congr 1; omega)
          = -((𝟙 (tateCohomology (CFT.Cup.dualSC (Foundations.shiftUpShortComplex A)
              (QZMod (G := G))).X₃ i) ⊗ₘ TateCohomology.δ hSA (-(i + 1) - 1)) ≫ cup2) := by
      rw [hstep]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_neg,
        LinearMap.neg_apply]; module
    have hB : cup2 = -((TateCohomology.δ hSD i ⊗ₘ δpIso.inv) ≫ cup1
        ≫ eqToHom (show tateCohomology (QZMod (G := G)) ((i + 1) + (-(i + 1) - 1))
            = tateCohomology (QZMod (G := G)) (i + ((-(i + 1) - 1) + 1)) by
          congr 1; omega)) := by
      rw [heleft, Category.assoc, hstep, Preadditive.comp_neg, neg_neg,
        ← Category.assoc, heright]
      exact (Category.id_comp cup2).symm
    rw [hB]
    erw [Preadditive.neg_comp, Preadditive.comp_neg]
    congr 1
    erw [Category.assoc, Category.assoc, Category.assoc, eqToHom_trans]
    rfl

/-! ### General-`i` assembly of `tn:duality-QZ` (this task, tate-nakayama-1-1-2-2) -/

/-- `IsIso` is preserved by scaling a morphism in a `ℤ`-linear category by the unit
`(-1)^k`: the inverse is obtained by scaling the inverse by the same unit, since
`(-1)^k * (-1)^k = 1`. -/
private lemma isIso_neg_one_pow_smul {X Y : ModuleCat ℤ} (k : ℕ) (f : X ⟶ Y)
    [IsIso f] : IsIso (((-1 : ℤ) ^ k) • f) := by
  have hu : ((-1 : ℤ) ^ k) * ((-1 : ℤ) ^ k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  refine ⟨((-1 : ℤ) ^ k) • inv f, ?_, ?_⟩
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, IsIso.hom_inv_id, hu, one_smul]
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, IsIso.inv_hom_id, hu, one_smul]

/-- `MonoidalClosed.pre` of an isomorphism is, componentwise, an isomorphism: the
inverse component is `pre (inv g)`, using `pre_map`/`pre_id`. -/
private lemma isIso_pre_app {X Y : ModuleCat ℤ} (g : X ⟶ Y) [IsIso g]
    (Z : ModuleCat ℤ) : IsIso ((MonoidalClosed.pre g).app Z) := by
  refine ⟨(MonoidalClosed.pre (inv g)).app Z, ?_, ?_⟩
  · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id,
      MonoidalClosed.pre_id, NatTrans.id_app]
  · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id,
      MonoidalClosed.pre_id, NatTrans.id_app]

/-- **`ℚ/ℤ`-coefficient duality** (`tn:duality-QZ`): for a finite group `G` and any
`G`-module `A`, the degree-`i` cup pairing
`Ĥⁱ(G, Aᵛ) × Ĥ⁻ⁱ⁻¹(G, A) → Ĥ⁻¹(G, ℚ/ℤ) = (1/#G)ℤ/ℤ` induces the adjoint
isomorphism `Ĥⁱ(G, Aᵛ) ≅ (Ĥ⁻ⁱ⁻¹(G, A))ᵛ`, where `Aᵛ = Hom(A, ℚ/ℤ)`.

Scope (`tn:duality-QZ-scope`): the adjoint is an isomorphism for every `A`; both
sides are annihilated by `#G` (`foundations:annihilation`), and are finite abelian
groups with a perfect pairing when `A` is finitely generated over `ℤ`. No claim is
made about the opposite adjoint.

Proof (blueprint.tex `tn:duality-QZ`, "General i", ~L3535-3661): induct in both
directions from the base case `tn_duality_QZ_zero` using the coupled
dimension-shift steps. For `i ≥ 0` iterate `dualityAdjointQZ_shift_step`
(decreasing `i` towards `0`, applied to `shiftDown A`); for `i ≤ 0` iterate
`dualityAdjointQZ_shift_step_up` (increasing `i` towards `0`, applied to
`shiftUp A`). Each step exhibits `dualityAdjointQZ A i` as `(-1)^k` times a
composite of isomorphisms with the (inductively iso) shifted adjoint, and
`IsIso` is closed under composition of isos and scaling by the unit `(-1)^k`
(`isIso_neg_one_pow_smul`, `isIso_pre_app`). -/
-- blueprint.tex tn:duality-QZ (Prop., ℚ/ℤ duality) + tn:duality-QZ-scope
theorem tn_duality_QZ (A : Rep ℤ G) (i : ℤ) : IsIso (dualityAdjointQZ A i) := by
  -- Upward direction: `IsIso (dualityAdjointQZ A n)` for all `n : ℕ`, all `A`.
  have hpos : ∀ (n : ℕ) (A : Rep ℤ G), IsIso (dualityAdjointQZ A (n : ℤ)) := by
    intro n
    induction n with
    | zero => intro A; rw [Nat.cast_zero]; exact tn_duality_QZ_zero A
    | succ m ih =>
      intro A
      rw [dualityAdjointQZ_shift_step A ((m + 1 : ℕ) : ℤ)]
      have key : IsIso (dualityAdjointQZ (shiftDown A) (((m + 1 : ℕ) : ℤ) - 1)) := by
        have h : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
        rw [h]; exact ih (shiftDown A)
      have := key
      have := isIso_pre_app (dualityShiftPlainIso A ((m + 1 : ℕ) : ℤ)).inv
        (tateCohomology (QZMod (G := G))
          ((((m + 1 : ℕ) : ℤ) - 1) + (-(((m + 1 : ℕ) : ℤ) - 1) - 1)))
      exact isIso_neg_one_pow_smul _ _
  -- Downward direction: `IsIso (dualityAdjointQZ A (-n))` for all `n : ℕ`, all `A`.
  have hneg : ∀ (n : ℕ) (A : Rep ℤ G), IsIso (dualityAdjointQZ A (-(n : ℤ))) := by
    intro n
    induction n with
    | zero => intro A; rw [Nat.cast_zero, neg_zero]; exact tn_duality_QZ_zero A
    | succ m ih =>
      intro A
      rw [dualityAdjointQZ_shift_step_up A (-((m + 1 : ℕ) : ℤ))]
      have key : IsIso (dualityAdjointQZ (shiftUp A) ((-((m + 1 : ℕ) : ℤ)) + 1)) := by
        have h : ((-((m + 1 : ℕ) : ℤ)) + 1) = -(m : ℤ) := by push_cast; ring
        rw [h]; exact ih (shiftUp A)
      have := key
      have := isIso_pre_app (dualityShiftPlainIsoUp A (-((m + 1 : ℕ) : ℤ))).inv
        (tateCohomology (QZMod (G := G))
          ((-((m + 1 : ℕ) : ℤ) + 1) + (-(-((m + 1 : ℕ) : ℤ) + 1) - 1)))
      exact isIso_neg_one_pow_smul _ _
  -- Split `i : ℤ` into the nonnegative and nonpositive cases.
  rcases le_total 0 i with h | h
  · have hi : i = (i.toNat : ℤ) := (Int.toNat_of_nonneg h).symm
    rw [hi]; exact hpos i.toNat A
  · have hi : i = -(((-i).toNat : ℤ)) := by
      rw [Int.toNat_of_nonneg (by linarith)]; ring
    rw [hi]; exact hneg (-i).toNat A

set_option backward.isDefEq.respectTransparency false in
/-- **Dual-factor δ / shift-iso compatibility, UP direction** (`tn:duality-QZ`,
"General i"). Mirror of `dualityShiftDomIso_hom_eq_tateδ_dualSC` for the up-shift
step. The dual-side coupled-shift isomorphism `dualityShiftDomIsoUp A i` is
exactly the dual-factor Tate connecting map
`TateCohomology.δ (dualSC (shiftUpShortComplex A) QZMod) i` of the internal-hom dual of the
up-shift sequence `0 → A → Ind A → A₁ → 0`.

Both sides express the identification `Ĥⁱ(G, Aᵛ) ≅ Ĥⁱ⁺¹(G, (A₁)ᵛ)`, but
`dualityShiftDomIsoUp` builds it out of the *down-shift* SES of
`Aᵛ = Hom(A,ℚ/ℤ)` (`tateShiftDownStepIso'`) glued through the dual-clause iso
`shiftDownIter_ihom_iso A 1` (foundations-6-4-4-4), whereas the coupled cup step
`CFT.Cup.tateCup_delta_both_eval_step` provides it as `TateCohomology.δ` of
`dualSC (shiftUpShortComplex A) QZMod`. This lemma is the δ-compatibility bridge
letting the latter replace the former inside the UP-direction cup step.

Here `(dualSC (shiftUpShortComplex A) QZMod).X₃ = (Rep.ihom A).obj QZMod` and
`.X₁ = (Rep.ihom (shiftUp A)).obj QZMod`, so the connecting map at degree `i`
goes `Ĥⁱ((A)ᵛ) → Ĥⁱ⁺¹((A₁)ᵛ)`; it matches `(dualityShiftDomIsoUp A i).hom`
directly (degrees `i` and `i+1` agree on both sides — no degree `eqToHom` is
needed, unlike the down direction). The dual sequence's exactness `hSD` is
carried as a hypothesis, exactly as in `tateCup_delta_both_eval_step`.

Proof route (mirror of `tate-nakayama-1-1-2-1-1-1-1`): apply
`TateCohomology.δ_naturality` to the short-complex iso
`F : dualSC (shiftUpShortComplex A) QZMod ≅ shiftDownShortComplex
((Rep.ihom A).obj QZMod)` (with `F.hom.τ₃ = 𝟙` and `F.hom.τ₁ =
(shiftDownIter_ihom_iso A QZMod 1).inv`, middle identification the Hom-out-of-induced
self-duality `Foundations.isInduced_ihom_ind_left`), then unfold
`dualityShiftDomIsoUp` = `tateShiftDownStepIso' ((Rep.ihom A).obj QZMod) i ≫
(tateCohomologyFunctor (i+1)).mapIso (shiftDownIter_ihom_iso A QZMod 1)`. -/
-- blueprint.tex tn:duality-QZ ("General i", ~L3535-3661); dual-clause shiftDownIter_ihom_iso
theorem dualityShiftDomIsoUp_hom_eq_tateδ_dualSC (A : Rep ℤ G) (i : ℤ)
    (hSD : (CFT.Cup.dualSC (Foundations.shiftUpShortComplex A)
        (QZMod (G := G))).ShortExact) :
    TateCohomology.δ hSD i = (dualityShiftDomIsoUp A i).hom := by
  -- The down-shift SES of the dual factor `B = Aᵛ`.
  set B := (Rep.ihom A).obj (QZMod (G := G)) with hB
  have hX2 := Foundations.shiftDownShortComplex_shortExact B
  -- The dual-clause cohomology iso appearing as the second factor of `dualityShiftDomIsoUp`.
  set M := (tateCohomologyFunctor (i + 1)).mapIso (shiftDownIter_ihom_iso A QZMod 1)
    with hM
  -- Naturality of `TateCohomology.δ` along the UP-direction dual short-complex iso `F`
  -- (`CFT.Cup.dualShiftBridgeIsoUp`), whose `τ₃ = 𝟙` and
  -- `τ₁ = (shiftDownIter_ihom_iso A QZMod 1).inv`. Since `τ₃ = 𝟙`, naturality identifies
  -- `TateCohomology.δ hSD i ≫ M.inv` with `TateCohomology.δ hX2 i`.
  have key : TateCohomology.δ hSD i ≫ M.inv = TateCohomology.δ hX2 i := by
    have h := TateCohomology.δ_naturality hSD hX2 (CFT.Cup.dualShiftBridgeIsoUp A).hom i
    -- `τ₃ = 𝟙`, so the trailing functor factor is the identity; `M.inv` is
    -- definitionally `map τ₁` (via `dualShiftBridgeIsoUp_hom_τ₁`).
    have e3 : (tateCohomologyFunctor i).map (CFT.Cup.dualShiftBridgeIsoUp A).hom.τ₃
        = 𝟙 (tateCohomology (shiftDownShortComplex B).X₃ i) := by
      rw [CFT.Cup.dualShiftBridgeIsoUp_hom_τ₃]; exact (tateCohomologyFunctor i).map_id _
    rw [e3] at h
    exact h.trans (Category.id_comp _)
  -- Cancel `M`: `TateCohomology.δ hSD i = TateCohomology.δ hX2 i ≫ M.hom`.
  have hgoal := (Iso.comp_inv_eq M).mp key
  -- The leading factor of `dualityShiftDomIsoUp A i` is `TateCohomology.δ hX2 i` and its
  -- trailing factor is `M.hom`, both definitionally; conclude via `hgoal`.
  rw [dualityShiftDomIsoUp, Iso.trans_hom, CFT.Foundations.tateShiftDownStepIso'_hom]
  exact hgoal

/-! ## Vanishing of `Ĥ*(G, Hom(A,ℚ))` (`tn:duality-Z` support) -/

/-- If multiplication by `p : ℕ` is bijective on the underlying module of a
`G`-module `B`, then `p • 𝟙 B` is an isomorphism in `Rep k G`. Stated over a
general commutative ring `k` to avoid the `ℤ`-module diamond at `k = ℤ` (the
`.hom`/coe computation of `p • 𝟙 B` is carried out here, once and polymorphically). -/
private lemma isIso_nsmul_of_bijective {k : Type} [CommRing k] {G : Type} [Group G]
    (B : Rep k G) (p : ℕ) (h : Function.Bijective (fun b : B => p • b)) :
    IsIso (p • 𝟙 B : B ⟶ B) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hfun : (⇑(p • 𝟙 B : B ⟶ B) : B → B) = fun b => p • b := by
    funext b; change (p • 𝟙 B : B ⟶ B).hom b = p • b
    rw [Rep.nsmul_hom, Rep.hom_id, Representation.IntertwiningMap.coe_nsmul, Pi.smul_apply]; simp
  rw [hfun]; exact h

/-- Converse packaging of `isIso_nsmul_of_bijective`: if `p • 𝟙 M` is an
isomorphism in `Rep k G` then multiplication by `p` is bijective on the
underlying module of `M`. Again polymorphic in `k` to sidestep the `ℤ`-diamond. -/
private lemma bijective_nsmul_of_isIso {k : Type} [CommRing k] {G : Type} [Group G]
    (M : Rep k G) (p : ℕ) [IsIso (p • 𝟙 M : M ⟶ M)] :
    Function.Bijective (fun a : M => p • a) := by
  have hb : Function.Bijective (⇑(p • 𝟙 M : M ⟶ M) : M → M) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hfun : (⇑(p • 𝟙 M : M ⟶ M) : M → M) = fun a => p • a := by
    funext a; change (p • 𝟙 M : M ⟶ M).hom a = p • a
    rw [Rep.nsmul_hom, Rep.hom_id, Representation.IntertwiningMap.coe_nsmul, Pi.smul_apply]; simp
  rwa [hfun] at hb

/-- **Vanishing of all Tate cohomology of `Hom(A, ℚ)`** (`tn:duality-Z` support).
For a finite group `G` and any `G`-module `A`, every Tate cohomology group of the
internal hom `Hom(A, ℚ) = (Rep.ihom A).obj (Rep.trivial ℤ G ℚ)` vanishes.

Blueprint (`tn:duality-Z`, ~L3655): `Hom(A, ℚ)` is a `ℚ`-vector space, so
multiplication by every prime `p` is bijective on it; hence all Tate cohomology
vanishes by `foundations:prime-to-order-vanish`. Here bijectivity of `p • (·)` on
`Hom(A, ℚ)` is obtained by transporting the (evident) bijectivity of `p • (·)` on
the coefficient `ℚ` through the additive functor `Rep.ihom A`. -/
-- blueprint.tex tn:duality-Z (Prop., ℤ duality): `Ĥ*(G, Hom(A,ℚ)) = 0`
theorem isZero_tateCohomology_homRat (A : Rep ℤ G) (n : ℤ) :
    Limits.IsZero (tateCohomology ((Rep.ihom A).obj (Rep.trivial ℤ G ℚ)) n) := by
  refine Foundations.isZero_tateCohomology_of_primeToOrder_bijective _ (fun p hp _ => ?_) n
  have hp0 : p ≠ 0 := hp.ne_zero
  -- Multiplication by the prime `p` is bijective on the coefficient module `ℚ`.
  have hbB : Function.Bijective (fun b : (Rep.trivial ℤ G ℚ) => p • b) := by
    refine ⟨fun a b h => nsmul_right_injective hp0 h, fun r => ⟨(p : ℚ)⁻¹ * r, ?_⟩⟩
    change p • ((p : ℚ)⁻¹ * r) = r
    rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hp0), one_mul]
  have : IsIso (p • 𝟙 (Rep.trivial ℤ G ℚ) : _ ⟶ _) := isIso_nsmul_of_bijective _ p hbB
  -- The internal hom functor `Rep.ihom A` is additive, so it sends `p • 𝟙` to `p • 𝟙`.
  have : (Rep.ihom A).Additive := by
    refine ⟨fun {X Y f g} => ?_⟩
    ext
    simp only [Rep.ihom_map, Rep.add_hom]
    rfl
  have : IsIso ((Rep.ihom A).map (p • 𝟙 (Rep.trivial ℤ G ℚ))) := inferInstance
  have hmap : (Rep.ihom A).map (p • 𝟙 (Rep.trivial ℤ G ℚ))
      = p • 𝟙 ((Rep.ihom A).obj (Rep.trivial ℤ G ℚ)) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rw [hmap] at this
  exact bijective_nsmul_of_isIso _ p

/-- **The `Hom(A,-)`-image connecting map is an isomorphism** (`tn:duality-Z`
support). For a `ℤ`-free `A`, every Tate connecting map of
`homSES A : 0 → Hom(A,ℤ) → Hom(A,ℚ) → Aᵛ → 0` is an isomorphism, since the middle
term `Hom(A,ℚ)` is Tate-acyclic (`isZero_tateCohomology_homRat`). This gives
`δ : Ĥⁿ(G, Aᵛ) ≅ Ĥⁿ⁺¹(G, Hom(A,ℤ))`. -/
-- blueprint.tex tn:duality-Z (~L3655): vanishing of the middle forces δ to be an iso
theorem isIso_tateδ_homSES (A : Rep ℤ G) [Module.Free ℤ A] (n : ℤ) :
    IsIso (TateCohomology.δ (homSES_shortExact A) n) :=
  CFT.Cup.isIso_tateδ_of_acyclic_middle (homSES_shortExact A)
    (fun m => isZero_tateCohomology_homRat A m) n

/-- **The coefficient connecting map `δ : Ĥⁿ(G, ℚ/ℤ) ≅ Ĥⁿ⁺¹(G, ℤ)` is an
isomorphism** (`tn:duality-Z` support). Every Tate connecting map of
`qSES : 0 → ℤ → ℚ → ℚ/ℤ → 0` is an isomorphism, since the middle term `ℚ` is
Tate-acyclic (`isZero_tateCohomology_of_primeToOrder_bijective`). -/
-- blueprint.tex tn:duality-Z (~L3655): `Ĥ*(G,ℚ)=0` forces δ of `qSES` to be an iso
theorem isIso_tateδ_qSES (n : ℤ) :
    IsIso (TateCohomology.δ (CFT.Foundations.qSES_shortExact G) n) := by
  refine CFT.Cup.isIso_tateδ_of_acyclic_middle (CFT.Foundations.qSES_shortExact G)
    (fun m => ?_) n
  refine Foundations.isZero_tateCohomology_of_primeToOrder_bijective
    (Rep.trivial ℤ G ℚ) (fun p hp _ => ?_) m
  have hp0 : p ≠ 0 := hp.ne_zero
  refine ⟨fun a b h => nsmul_right_injective hp0 h, fun r => ⟨(p : ℚ)⁻¹ * r, ?_⟩⟩
  change p • ((p : ℚ)⁻¹ * r) = r
  rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hp0), one_mul]

/-! ## `ℤ`-coefficient duality (`tn:duality-Z`) -/

/-- The degree-`i` cup-product pairing
`Ĥⁱ(G, Hom(A,ℤ)) ⊗ Ĥ⁻ⁱ(G, A) ⟶ Ĥ⁰(G, ℤ)`, obtained by specialising `cup:tate` to
the evaluation pairing `Hom(A,ℤ) × A → ℤ`. The two degrees `i` and `-i` sum to
`0`, so the pairing lands in `Ĥ⁰(G, ℤ) = ℤ/#Gℤ`. -/
-- blueprint.tex tn:duality-Z (Prop., ℤ duality)
noncomputable def dualityPairingZ (A : Rep ℤ G) (i : ℤ) :
    tateCohomology ((Rep.ihom A).obj (Zrep (G := G))) i ⊗
        tateCohomology A (-i) ⟶
      tateCohomology (Zrep (G := G)) (i + -i) :=
  CFT.Cup.tateCup ((Rep.ihom A).obj Zrep) A Zrep (evalPairing A Zrep) i (-i)

/-- The **adjoint** of `dualityPairingZ`: the induced map
`Ĥⁱ(G, Hom(A,ℤ)) ⟶ Hom(Ĥ⁻ⁱ(G, A), Ĥ⁰(G, ℤ))`. -/
-- blueprint.tex tn:duality-Z (adjoint)
noncomputable def dualityAdjointZ (A : Rep ℤ G) (i : ℤ) :
    tateCohomology ((Rep.ihom A).obj (Zrep (G := G))) i ⟶
      (ihom (tateCohomology A (-i))).obj
        (tateCohomology (Zrep (G := G)) (i + -i)) :=
  MonoidalClosed.curry
    ((β_ (tateCohomology A (-i))
          (tateCohomology ((Rep.ihom A).obj (Zrep (G := G))) i)).hom ≫
      dualityPairingZ A i)

/-- **Domain δ-iso** for the `tn:duality-Z` reindex: the inverse of the
`homSES`-connecting isomorphism `Ĥⁱ(G, Aᵛ) ≅ Ĥⁱ⁺¹(G, Hom(A,ℤ))`
(`isIso_tateδ_homSES`), identifying the domain of `dualityAdjointZ A (i+1)` with
that of `dualityAdjointQZ A i`. -/
-- blueprint.tex tn:duality-Z (~L3655): δ-reindex on the dual factor
noncomputable def dualityZDomIso (A : Rep ℤ G) [Module.Free ℤ A] (i : ℤ) :
    tateCohomology ((Rep.ihom A).obj (Zrep (G := G))) (i + 1) ≅
      tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) i :=
  haveI := isIso_tateδ_homSES A i
  (asIso (TateCohomology.δ (homSES_shortExact A) i)).symm

/-- `dualityZDomIso` is the inverse of the `homSES`-connecting map (the API consumers use
instead of unfolding the definition). -/
lemma dualityZDomIso_hom (A : Rep ℤ G) [Module.Free ℤ A] (i : ℤ) :
    haveI := isIso_tateδ_homSES A i
    (dualityZDomIso A i).hom = inv (TateCohomology.δ (homSES_shortExact A) i) :=
  rfl

/-- **Plain-factor degree-matching iso** for the `tn:duality-Z` reindex:
`Ĥ⁻⁽ⁱ⁺¹⁾(G, A) ≅ Ĥ⁻ⁱ⁻¹(G, A)`, the `eqToIso` reconciling the two spellings
`-(i+1) = -i-1` of the (unchanged) plain factor. -/
-- blueprint.tex tn:duality-Z (~L3655): plain factor degree bookkeeping
noncomputable def dualityZPlainIso (A : Rep ℤ G) (i : ℤ) :
    tateCohomology A (-(i + 1)) ≅
      tateCohomology A (-i - 1) :=
  eqToIso (by congr 1; ring)

/-- `dualityZPlainIso` is the degree `eqToHom` (the API consumers use instead of unfolding). -/
lemma dualityZPlainIso_hom (A : Rep ℤ G) (i : ℤ) :
    (dualityZPlainIso A i).hom = eqToHom (by congr 1; ring) :=
  rfl

/-- **Target δ-iso** for the `tn:duality-Z` reindex: the coefficient connecting
isomorphism `Ĥ⁻¹(G, ℚ/ℤ) ≅ Ĥ⁰(G, ℤ)` (`isIso_tateδ_qSES`), up to the degree
bookkeeping `i + (-i-1) = -1` and `(i+1) + (-(i+1)) = 0`, sending the `ℚ/ℤ`-valued
pairing target of `dualityAdjointQZ A i` to the `ℤ`-valued target of
`dualityAdjointZ A (i+1)`. -/
-- blueprint.tex tn:duality-Z (~L3655): δ on the coefficient SES `0→ℤ→ℚ→ℚ/ℤ→0`
noncomputable def dualityZTgtIso (A : Rep ℤ G) (i : ℤ) :
    tateCohomology (QZMod (G := G)) (i + (-i - 1)) ≅
      tateCohomology (Zrep (G := G)) ((i + 1) + (-(i + 1))) :=
  haveI := isIso_tateδ_qSES (G := G) (-1)
  eqToIso (show tateCohomology (QZMod (G := G)) (i + (-i - 1))
      = tateCohomology ((CFT.Foundations.qSES G).X₃) (-1) by
        -- `A` only fixes the source's signature (`dualityZTgtIso A i`); it is not used.
        have _ := A
        congr 1; ring) ≪≫
    asIso (TateCohomology.δ (CFT.Foundations.qSES_shortExact G) (-1)) ≪≫
    eqToIso (show tateCohomology ((CFT.Foundations.qSES G).X₁) ((-1) + 1)
        = tateCohomology (Zrep (G := G)) ((i + 1) + (-(i + 1))) by
        congr 1; ring)

/-- Degree transport for the Tate connecting map `TateCohomology.δ`: at propositionally-equal
degrees the maps agree up to the `eqToHom` degree bridges. -/
private lemma tateδ_congr_deg {S : ShortComplex (Rep ℤ G)} (hS : S.ShortExact)
    {p p' : ℤ} (h : p = p') :
    eqToHom (by rw [h]) ≫ TateCohomology.δ hS p' ≫ eqToHom (by rw [h]) =
      TateCohomology.δ hS p := by
  subst h; simp

set_option backward.isDefEq.respectTransparency.types false in
private lemma dualityPairingZ_shift_step_aux (A : Rep ℤ G) [Module.Free ℤ A] (i : ℤ) :
    dualityPairingZ A (i + 1) =
      MonoidalCategory.tensorHom (dualityZDomIso A i).hom (dualityZPlainIso A i).hom ≫
        dualityPairingQZ A i ≫ (dualityZTgtIso A i).hom := by
  -- Length (rule 6): necessary? yes — specialisation of `delta_left` plus the three iso API
  -- lemmas and degree collars; strategy direct.
  have := isIso_tateδ_homSES A i
  have := isIso_tateδ_qSES (G := G) (-1)
  set δA : tateCohomology ((Rep.ihom A).obj (QZMod (G := G))) i ⟶
      tateCohomology ((Rep.ihom A).obj (Zrep (G := G))) (i + 1) :=
    TateCohomology.δ (homSES_shortExact A) i with hδA
  have : IsIso δA := isIso_tateδ_homSES A i
  have hq : (-(i + 1) : ℤ) = -i - 1 := by ring
  have hdeg : (i + (-i - 1) : ℤ) = -1 := by ring
  -- `delta_left`, spelled in the `(Rep.ihom A).obj Zrep / Zrep / QZMod` form (defeq to
  -- the `homSES`/`qSES` term-projections).
  have hdl :
      MonoidalCategory.tensorHom δA (𝟙 (tateCohomology A (-i - 1))) ≫
          CFT.Cup.tateCup ((Rep.ihom A).obj Zrep) A Zrep (evalPairing A Zrep) (i + 1)
            (-i - 1) =
        dualityPairingQZ A i ≫
          TateCohomology.δ (CFT.Foundations.qSES_shortExact G) (i + (-i - 1)) ≫
            eqToHom (by
              rw [show ((i + (-i - 1)) + 1 : ℤ) = (i + 1) + (-i - 1) from by ring,
                CFT.Foundations.qSES_X₁]) :=
    (CFT.Cup.tateCup_isTateCup (k := ℤ) (G := G)).delta_left
      (homSES_shortExact A) (CFT.Foundations.qSES_shortExact G) A
      (evalPairing A ((CFT.Foundations.qSES G).X₂))
      (evalPairing A Zrep) (evalPairing A QZMod)
      (evalPairing_map A ((CFT.Foundations.qSES G).f))
      (evalPairing_map A ((CFT.Foundations.qSES G).g)).symm i (-i - 1)
  have hdom : (dualityZDomIso A i).hom = inv δA := dualityZDomIso_hom A i
  have hplain : (dualityZPlainIso A i).hom
      = eqToHom (show tateCohomology A (-(i + 1))
          = tateCohomology A (-i - 1) by
            rw [show (-(i + 1) : ℤ) = -i - 1 from by ring]) := dualityZPlainIso_hom A i
  -- Target δ identity: `tgtIso.hom = δ_C ≫ (degree matchings)`.
  have htgt :
      TateCohomology.δ (CFT.Foundations.qSES_shortExact G) (i + (-i - 1)) ≫
          eqToHom (by
              rw [show ((i + (-i - 1)) + 1 : ℤ) = (i + 1) + (-i - 1) from by ring,
                CFT.Foundations.qSES_X₁]) ≫
            eqToHom (show tateCohomology (Zrep (G := G)) ((i + 1) + (-i - 1))
                = tateCohomology (Zrep (G := G)) ((i + 1) + (-(i + 1))) by
              congr 1; ring)
        = (dualityZTgtIso A i).hom := by
    rw [dualityZTgtIso]
    simp only [Iso.trans_hom, eqToIso.hom, asIso_hom]
    rw [← tateδ_congr_deg (CFT.Foundations.qSES_shortExact G) hdeg]
    simp [eqToHom_trans]
  -- Left-associated `delta_left`, to expose `(P_QZ ≫ δ_C) ≫ eDL` for a plain `rw`.
  have hdlL := hdl
  rw [← Category.assoc] at hdlL
  -- Combine `P_QZ ≫ tgtIso` with `delta_left` into a `Cup_Z'`-form.
  have hfull :
      dualityPairingQZ A i ≫ (dualityZTgtIso A i).hom
        = MonoidalCategory.tensorHom δA (𝟙 (tateCohomology A (-i - 1))) ≫
            (CFT.Cup.tateCup ((Rep.ihom A).obj Zrep) A Zrep (evalPairing A Zrep) (i + 1)
                (-i - 1) ≫
              eqToHom (show tateCohomology (Zrep (G := G)) ((i + 1) + (-i - 1))
                  = tateCohomology (Zrep (G := G)) ((i + 1) + (-(i + 1))) by
                congr 1; ring)) := by
    rw [← htgt]
    simp only [← Category.assoc]
    rw [hdlL]
  rw [hdom, hplain, dualityPairingZ, tateCup_congr_q (evalPairing A Zrep) (i + 1) hq, hfull]
  conv_rhs => rw [← Category.assoc, tensorHom_comp_tensorHom, IsIso.inv_hom_id, Category.comp_id]

/-- **Coupled δ-reindex step for `dualityAdjointZ`** (`tn:duality-Z`, ~L3655): the
degree-`(i+1)` `ℤ`-adjoint is obtained from the degree-`i` `ℚ/ℤ`-adjoint of
`tn:duality-QZ` by the first-slot / target δ-compatibility of the Tate cup
(`CFT.Cup.IsTateCup.delta_left`, clause (iii)) applied to the pairing morphism
`homSES A → qSES` induced by evaluation.  Concretely `dualityAdjointZ A (i+1)`
equals `dualityAdjointQZ A i` conjugated by:
* the domain δ-iso `dualityZDomIso A i` (`Ĥⁱ⁺¹(Hom(A,ℤ)) ≅ Ĥⁱ(Aᵛ)`);
* the internal-hom precomposition `pre` by the plain-factor degree iso
  `dualityZPlainIso A i`;
* the covariant internal-hom action of the target δ-iso `dualityZTgtIso A i`
  (`Ĥ⁻¹(ℚ/ℤ) ≅ Ĥ⁰(ℤ)`).
There is **no sign**: clause (iii) `delta_left` is sign-free (unlike the
second-slot `delta_right`). The proof is the specialization of `delta_left` to
`SA := homSES A`, `SC := qSES`, `B := A`, `φ' := evalPairing A ℤ`,
`φ'' := evalPairing A (ℚ/ℤ)`, transported through `MonoidalClosed.curry`. -/
-- blueprint.tex tn:duality-Z (~L3655): cup:tate(iii) δ-compatibility reindex
theorem dualityAdjointZ_shift_step (A : Rep ℤ G) [Module.Free ℤ A] (i : ℤ) :
    dualityAdjointZ A (i + 1) =
      (dualityZDomIso A i).hom ≫
        dualityAdjointQZ A i ≫
          (MonoidalClosed.pre (dualityZPlainIso A i).hom).app
              (tateCohomology (QZMod (G := G)) (i + (-i - 1))) ≫
            (ihom (tateCohomology A (-(i + 1)))).map
              (dualityZTgtIso A i).hom := by
  rw [dualityAdjointZ, dualityAdjointQZ, MonoidalClosed.curry_pre_app_assoc,
    ← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left]
  congr 1
  -- Bilinear identity: braiding-transported `dualityPairingZ_shift_step_aux`.
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id]
  slice_rhs 1 2 => rw [tensorHom_comp_tensorHom]
  simp only [Category.id_comp, Category.comp_id]
  slice_rhs 1 2 => rw [BraidedCategory.braiding_naturality]
  simp only [Category.assoc]
  rw [← dualityPairingZ_shift_step_aux]

/-- **`ℤ`-coefficient duality** (`tn:duality-Z`): for a finite group `G` and a
**`ℤ`-free** `G`-module `A`, the degree-`i` cup pairing
`Ĥⁱ(G, Hom(A,ℤ)) × Ĥ⁻ⁱ(G, A) → Ĥ⁰(G, ℤ) = ℤ/#Gℤ` induces the adjoint isomorphism
`Ĥⁱ(G, Hom(A,ℤ)) ≅ (Ĥ⁻ⁱ(G, A))ᵛ`.

The `ℤ`-freeness hypothesis `[Module.Free ℤ A]` is load-bearing: it is exactly
what makes `0 → Hom(A,ℤ) → Hom(A,ℚ) → Aᵛ → 0` short exact, whence the `δ`-reindex
from `tn:duality-QZ` in the blueprint proof. -/
-- blueprint.tex tn:duality-Z (Prop., ℤ duality)
theorem tn_duality_Z (A : Rep ℤ G) [Module.Free ℤ A] (i : ℤ) :
    IsIso (dualityAdjointZ A i) := by
  -- Write `i = j + 1` and reduce, via the coupled δ-reindex step, to `tn_duality_QZ`.
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
  rw [dualityAdjointZ_shift_step A j]
  have := tn_duality_QZ A j
  have := isIso_pre_app (dualityZPlainIso (G := G) A j).hom
    (tateCohomology (QZMod (G := G)) (j + (-j - 1)))
  have : IsIso ((ihom (tateCohomology A (-(j + 1)))).map
      (dualityZTgtIso (G := G) A j).hom) := inferInstance
  infer_instance

end CFT.TateNakayama
