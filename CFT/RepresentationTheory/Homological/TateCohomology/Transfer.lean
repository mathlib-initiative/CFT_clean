/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Corestriction

public import CFT.RepresentationTheory.Homological.TateCohomology.HMinusTwo

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Foundations: transfer via the corestriction dual (`foundations:transfer`)

This module formalises blueprint `\label{foundations:transfer}` (blueprint.tex
line 1439, Prop. "Transfer via the corestriction dual").

For a finite group `G` and a subgroup `H ⊆ G` (the concrete case of the
blueprint's open subgroup, where "open" = finite index), the Pontryagin dual

  `cor^∨ : (H²(G, ℤ))^∨ → (H²(H, ℤ))^∨`

of corestriction (`TateCohomology.cor`, `foundations:cor`) is, transported along
the isomorphisms `(H²(·, ℤ))^∨ ≅ (·)ᵃᵇ` of `foundations:H-2-ab`
(`hTwoZDualIsoAbelianization`, `foundations-14`), the **transfer**
(Verlagerung)

  `Ver : Gᵃᵇ → Hᵃᵇ`,  `σ[G,G] ↦ ∏_{c ∈ H\G} c̄ σ (c̄σ)⁻¹ [H,H]`.

We reuse Mathlib's `MonoidHom.transfer` (which is exactly this Verlagerung, built
over a chosen transversal) to define `Ver` faithfully — no chapter-local
reconstruction of the coset formula is needed.

If `H ◁ G`, the composite `Hᵃᵇ → Gᵃᵇ → Hᵃᵇ` (inclusion followed by `Ver`) is the
norm `N_{G/H}`, the finite product over `G/H` of the conjugation automorphisms of
`Hᵃᵇ` (dual to `res ∘ cor = N_{G/H}` of `foundations:cor-res`,
`res_comp_cor`/`quotNorm`, `foundations-9-3`).

## Main declarations

* `Ver` — the transfer `Gᵃᵇ →* Hᵃᵇ` (via `MonoidHom.transfer`).
* `verLinear` — `Ver` as a `ℤ`-linear map `Additive Gᵃᵇ →ₗ[ℤ] Additive Hᵃᵇ`.
* `corDual` — the Pontryagin dual `cor^∨` of corestriction in degree `2`.
* `cor_dual_eq_transfer` — the identification `cor^∨ = Ver` under
  `foundations:H-2-ab` (assembled from helpers (a),(b),(c),
  `foundations-9-4-1-5`).
* `abNorm` — the norm `N_{G/H}` on `Hᵃᵇ` (finite product of conjugations).
* `transfer_comp_inclusion_eq_norm` — the normal-case composite
  `Hᵃᵇ → Gᵃᵇ → Hᵃᵇ` equals `N_{G/H}` (proved).
-/

@[expose] public section

open CategoryTheory

namespace TateCohomology

universe u

-- Route P (p15-finite-refactor-1): hypothesis-binder [Finite _]->[Finite _];
-- any enumeration required by a Mathlib API is supplied locally via
-- Fintype.ofFinite (proof-irrelevance defeq).

variable (G : Type) [Group G] [Finite G]

section Transfer

variable (H : Subgroup G)

/-- **The transfer (Verlagerung) `Ver : Gᵃᵇ →* Hᵃᵇ`** (blueprint
`foundations:transfer`).  This is Mathlib's `MonoidHom.transfer` for the
canonical map `H → Hᵃᵇ`, factored through `Gᵃᵇ` via `Group.Abelianization.lift`
(legitimate since `Hᵃᵇ` is commutative and `Ver` kills `[G, G]`).  Concretely
`Ver (σ[G,G]) = ∏_{c ∈ H\G} c̄ σ (c̄σ)⁻¹ · [H, H]`, matching the blueprint
formula (Mathlib's `transfer` builds this product over a fixed transversal). -/
-- blueprint.tex foundations:transfer (Prop.)
noncomputable def Ver [H.FiniteIndex] [Finite (G ⧸ H)] :
    Group.Abelianization G →* Group.Abelianization H :=
  Group.Abelianization.lift
    (MonoidHom.transfer (Group.Abelianization.of : H →* Group.Abelianization H))

/-- `Ver` as a `ℤ`-linear map `Additive Gᵃᵇ →ₗ[ℤ] Additive Hᵃᵇ`, the form in
which it is compared against the corestriction dual. -/
-- blueprint.tex foundations:transfer (Prop.)
noncomputable def verLinear [H.FiniteIndex] [Finite (G ⧸ H)] :
    Additive (Group.Abelianization G) →ₗ[ℤ] Additive (Group.Abelianization H) :=
  (MonoidHom.toAdditive (Ver G H)).toIntLinearMap

omit [Finite G] in
/-- `verLinear` on a generator: `Ver` read through the `Additive` tag. -/
theorem verLinear_ofMul [H.FiniteIndex] [Finite (G ⧸ H)] (a : Group.Abelianization G) :
    verLinear G H (Additive.ofMul a) = Additive.ofMul (Ver G H a) := rfl

attribute [local instance] Fintype.ofFinite in
/-- The **Pontryagin dual of corestriction** in degree `2`,
`cor^∨ : (H²(G, ℤ))^∨ → (H²(H, ℤ))^∨`, where `(-)^∨ = CharacterModule -` and
`cor : H²(H, ℤ) → H²(G, ℤ)` is `TateCohomology.cor` (`foundations:cor`).  The
codomain `H²(H, ℤ)` is the cohomology of the restricted trivial representation
`Rep.res H.subtype (Rep.trivial ℤ G ℤ)`. -/
-- blueprint.tex foundations:transfer (Prop.), foundations:cor
noncomputable def corDual [Finite (G ⧸ H)] :
    CharacterModule (groupCohomology (Rep.trivial ℤ G ℤ) 2) →ₗ[ℤ]
      CharacterModule (groupCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) 2) :=
  CharacterModule.dual (cor (Rep.trivial ℤ G ℤ) H 2).hom

omit [Finite G] in
attribute [local instance] Fintype.ofFinite in
/-- `corDual` is the character dual of degree-2 corestriction (its defining equation). -/
theorem corDual_def [Finite (G ⧸ H)] :
    corDual G H = CharacterModule.dual (cor (Rep.trivial ℤ G ℤ) H 2).hom := rfl

attribute [local instance] Fintype.ofFinite in
/-- The H¹(·, ℚ/ℤ)-level **corestriction dual** `cor^∨ : (H¹(G, ℚ/ℤ))^∨ →
(H¹(H, ℚ/ℤ))^∨`, the Pontryagin dual of degree-1 corestriction on the trivial
module `ℚ/ℤ` (`QZMod`).  Note `Rep.res H.subtype (QZMod (G := G))` is
definitionally the trivial `H`-module `QZMod (G := H)`. -/
-- blueprint.tex foundations:transfer (Prop.), foundations:cor, foundations:H1
noncomputable def corDualHOne (H : Subgroup G) [Finite (G ⧸ H)] :
    CharacterModule (groupCohomology (QZMod (G := G)) 1) →ₗ[ℤ]
      CharacterModule (groupCohomology (Rep.res H.subtype (QZMod (G := G))) 1) :=
  CharacterModule.dual (cor (QZMod (G := G)) H 1).hom

/-- The transport `(Gᵃᵇ →ₗ[ℤ] ℚ/ℤ) ≃ₗ CharacterModule Gᵃᵇ` identifying an
ℤ-linear map into `ℚ/ℤ = ℚ ⧸ (ℤ·1)` with a character of `Gᵃᵇ` (into
`AddCircle (1 : ℚ)`), by transporting the codomain along `qModAddCircleEquiv` and
identifying `→ₗ[ℤ]` with `→+`.  This is the `toChar` step of
`hTwoZDualIsoAbelianization` (`foundations:H-2-ab`), exposed as a named
declaration for the transfer computation. -/
-- blueprint.tex foundations:H-2-ab (Prop. 1.20), ℚ/ℤ character bookkeeping
noncomputable def homToChar :
    (Additive (Group.Abelianization G) →ₗ[ℤ] (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})) ≃ₗ[ℤ]
      CharacterModule (Additive (Group.Abelianization G)) :=
  (LinearEquiv.congrRight qModAddCircleEquiv).trans (addMonoidHomLequivInt ℤ).symm

attribute [local instance] Fintype.ofFinite in
/-- **`foundations:transfer` helper (a), cohomology core.**  The degree-2
corestriction on the trivial module `ℤ` is, after transporting along the
connecting isomorphisms `δ : H²(·, ℤ) ≅ H¹(·, ℚ/ℤ)` (`hTwoZIsoHOneQModZ`), the
degree-1 corestriction on `ℚ/ℤ`.  This is `cor_δ` (corestriction commutes with the
connecting map of the SES `0 → ℤ → ℚ → ℚ/ℤ → 0`) rearranged through the fact
that `δ` is an isomorphism here.  Proof deferred to `foundations-9-4-1-2-1`. -/
-- blueprint.tex foundations:transfer (Prop., main clause), foundations:change-compat (cor_δ)
theorem cor_hTwo_eq_conj_hOne (H : Subgroup G) [Finite H] [Finite (G ⧸ H)] :
    (cor (Rep.trivial ℤ G ℤ) H 2).hom
      = ((hTwoZIsoHOneQModZ G).toLinearEquiv.symm.toLinearMap ∘ₗ
            (cor (QZMod (G := G)) H 1).hom) ∘ₗ
          (hTwoZIsoHOneQModZ H).toLinearEquiv.toLinearMap := by
  -- Work at the level of `ModuleCat` morphisms and take `.hom` at the end.
  -- Target ModuleCat equation:
  --   cor ℤ = (δ_H)⁻¹ ≫ cor (ℚ/ℤ) ≫ δ_G,
  -- with `(hTwoZIsoHOneQModZ H).hom = (δ_H)⁻¹` and `(hTwoZIsoHOneQModZ G).inv = δ_G`
  -- (both `hTwoZIsoHOneQModZ` are `(asIso δ).symm`, so `.inv` is defeq to `δ`).
  have hmc : cor (Rep.trivial ℤ G ℤ) H 2
      = (hTwoZIsoHOneQModZ H).hom ≫ cor (QZMod (G := G)) H 1 ≫ (hTwoZIsoHOneQModZ G).inv := by
    -- The pivotal cancellation, stated with `(hTwoZIsoHOneQModZ ·).inv` in place of `δ`:
    --   δ_H ≫ cor ℤ = cor (ℚ/ℤ) ≫ δ_G.
    have key : (hTwoZIsoHOneQModZ H).inv ≫ cor (Rep.trivial ℤ G ℤ) H 2
        = cor (QZMod (G := G)) H 1 ≫ (hTwoZIsoHOneQModZ G).inv :=
      -- `(hTwoZIsoHOneQModZ ·).inv` is defeq to `groupCohomology.δ (qSES_shortExact ·) 1 2 rfl`.
      -- `cor_δ` for `X = qSES G`, `i = 1`, `j = 2` is exactly this, once the H-side δ
      -- (over the *restricted* SES `(Rep.shortExact_res H.subtype).2 (qSES_shortExact G)`)
      -- is identified with the δ over `qSES H`.  The two `ShortComplex (Rep ℤ H)`
      -- involved — `(qSES G).map (Rep.resFunctor H.subtype)` and `qSES H` — are defeq
      -- (restriction of a trivial rep is the trivial rep), and `ShortComplex.ShortExact`
      -- is `Prop`-valued, so the two δ's are defeq by proof irrelevance.
      by rw [hTwoZIsoHOneQModZ_inv, hTwoZIsoHOneQModZ_inv]
         exact cor_δ (qSES_shortExact G) H 1 2 rfl
    -- `A = i.hom ≫ B ↔ i.inv ≫ A = B`.
    exact (Iso.inv_comp_eq _).mp key
  -- Take `.hom` and unfold the `toLinearEquiv` bookkeeping.
  rw [hmc]
  simp only [CategoryTheory.Iso.toLinearEquiv_symm,
    CategoryTheory.Iso.toLinearMap_toLinearEquiv]
  rfl

attribute [local instance] Fintype.ofFinite in
/-- **`foundations:transfer` helper (a): δ-descent of the corestriction dual.**
The degree-2 corestriction dual `corDual` is intertwined, via the character-module
`congr` of the connecting isomorphisms `δ : H²(·, ℤ) ≅ H¹(·, ℚ/ℤ)`
(`hTwoZIsoHOneQModZ`, from the SES `0 → ℤ → ℚ → ℚ/ℤ → 0`), with the
H¹(·, ℚ/ℤ)-level corestriction dual `corDualHOne`.  This is the Pontryagin dual
of the fact that corestriction commutes with `δ` (`cor_δ`, `ChangeCompat.lean`),
together with `CharacterModule.dual_comp`.

Note: the LHS is `corDual G H` up to the `Subsingleton` `Module ℤ` instance on
`CharacterModule` (`AddCommGroup.toIntModule` vs `CharacterModule.instModule`);
we write it as `CharacterModule.dual (cor …).hom` so every `CharacterModule` in
the statement carries the single `CharacterModule.instModule` structure and the
`∘ₗ` compositions typecheck without an instance-diamond cast. -/
-- blueprint.tex foundations:transfer (Prop., main clause), foundations:change-compat (cor_δ)
--
-- The connecting isos are inserted here as `CharacterModule.dual` of the
-- corresponding linear maps rather than as `CharacterModule.congr`; the two agree
-- (`CharacterModule.congr e = .ofLinear (dual e.symm) (dual e)`, so
-- `(congr e).symm.toLinearMap = dual e` and `(congr e).toLinearMap = dual e.symm`),
-- but stating them via `dual` keeps every `CharacterModule` carrying the single
-- `CharacterModule.instModule` structure, avoiding the `AddCommGroup.toIntModule`
-- vs `CharacterModule.instModule` instance diamond that `∘ₗ` otherwise triggers.
theorem cor_dual_delta_descent (H : Subgroup G) [Finite H] [Finite (G ⧸ H)] :
    CharacterModule.dual (cor (Rep.trivial ℤ G ℤ) H 2).hom
      = CharacterModule.dual (hTwoZIsoHOneQModZ H).toLinearEquiv.toLinearMap ∘ₗ
          CharacterModule.dual (cor (QZMod (G := G)) H 1).hom ∘ₗ
            CharacterModule.dual (hTwoZIsoHOneQModZ G).toLinearEquiv.symm.toLinearMap :=
  (congrArg CharacterModule.dual (cor_hTwo_eq_conj_hOne G H)).trans
    ((CharacterModule.dual_comp _ _).trans (congrArg (_ ∘ₗ ·) (CharacterModule.dual_comp _ _)))

/-
**`foundations:transfer` helper lemmas (deferred).**  The identification
`cor^∨ = Ver` factors through three helper lemmas mirroring the three layers of
`hTwoZDualIsoAbelianization` (`foundations:H-2-ab`):

* (a) δ-descent: `corDual` is intertwined, via `CharacterModule.congr` of the
  connecting isos `hTwoZIsoHOneQModZ`, with the H¹-level dual `corDualHOne`
  (dual of `cor_δ`, `ChangeCompat.lean`).  — `foundations-9-4-1-2`.
* (b) H¹-level corestriction becomes precomposition by `Ver` under
  `hOneQModZIsoHom` (via `corCochain_one_apply`, `MonoidHom.transfer_def`).
  — `foundations-9-4-1-3`.
* (c) the character dual of precomposition-by-`Ver`, transported through
  `homToChar` and `characterModuleReflexive`, equals `verLinear`.
  — `foundations-9-4-1-4`.

Stating each of these faithfully requires resolving the `Module ℤ`
instance diamond on `CharacterModule X` (`AddCommGroup.toIntModule` vs
`CharacterModule.instModule`, `Subsingleton`-equal but not defeq — the same
diamond `hTwoZDualIsoAbelianization` bridges with `eqToIso`/`Subsingleton.elim`),
and supplying `Finite (Additive (Group.Abelianization _))` for reflexivity.  These are
filed as `foundations-9-4-1-2/3/4`; the assembly into `cor_dual_eq_transfer`
below is `foundations-9-4-1-5`.  The helper defs `corDualHOne` and `homToChar`
above are the shared vocabulary those tasks build on.
-/

open groupCohomology in
omit [Finite G] in
attribute [local instance] Fintype.ofFinite in
/-- **`foundations:transfer` helper (b), crux degree-1 bridge**
(`foundations-9-4-1-3-1`).  The concrete value of degree-1 corestriction on the
trivial module `ℚ/ℤ` (`QZMod`) after transport through the low-degree
presentation `H¹(G, ℚ/ℤ) ≅ Hom(G, ℚ/ℤ)` (`groupCohomology.H1IsoOfIsTrivial`).

For a 1-cocycle `f` of the restricted trivial `H`-module (`cocycles₁
(Rep.res H.subtype (QZMod G))`), the character of `G` obtained by applying
corestriction `cor` to the class `H1π f` and reading it off through
`groupCohomology.H1IsoOfIsTrivial` is the coset sum
`x ↦ Σ_{c ∈ H\G} f(c̄ · x · (c̄x)⁻¹)`, the running-coset formula defining the
transfer.

Proof route (mirrors the degree-0 template `cor_zero`, `Corestriction.lean`):
`cor = homologyMap (corCochainMap _ H) 1`, and `homologyπ`-naturality plus the
cocycle isomorphism `isoCocycles₁` identify `cor (H1π f)` with `H1π g` for the
cochain-level image `g`.  Reading both sides off through
`H1IsoOfIsTrivial_H1π_apply_apply` reduces the value to the degree-1 cochain
formula `corCochain_one_apply`; on the trivial module `A.ρ (corRep c)⁻¹` is the
identity, collapsing the value to the coset sum. -/
-- blueprint.tex foundations:transfer (Prop., main clause), foundations:cor, foundations:H1
theorem cor_apply_H1IsoOfIsTrivial (H : Subgroup G) [Finite H] [Finite (G ⧸ H)]
    (f : cocycles₁ (Rep.res H.subtype (QZMod (G := G)))) (x : G) :
    (groupCohomology.H1IsoOfIsTrivial (QZMod (G := G))).hom
        (cor (QZMod (G := G)) H 1 (H1π (Rep.res H.subtype (QZMod (G := G))) f))
        (Additive.ofMul x)
      = ∑ q : Quotient (QuotientGroup.rightRel H),
          f ⟨corRep H q * x * (corRep H (Quotient.mk _ (corRep H q * x)))⁻¹,
              corRep_mul_mem H q x⟩ := by
  -- The cochain-level image cocycle `g : cocycles₁ (QZMod G)`.
  set c : cocycles (QZMod (G := G)) 1 :=
    HomologicalComplex.cyclesMap (corCochainMap (QZMod (G := G)) H) 1
      ((isoCocycles₁ (Rep.res H.subtype (QZMod (G := G)))).inv f) with hc
  set g : cocycles₁ (QZMod (G := G)) := (isoCocycles₁ (QZMod (G := G))).hom c with hg
  -- `H1π g = π c` (the `isoCocycles₁` cancels).
  have hg' : H1π (QZMod (G := G)) g = groupCohomology.π (QZMod (G := G)) 1 c := by
    rw [hg]
    change (groupCohomology.π (QZMod (G := G)) 1)
        ((isoCocycles₁ (QZMod (G := G))).inv ((isoCocycles₁ (QZMod (G := G))).hom c)) = _
    rw [Iso.hom_inv_id_apply]
  -- `cor (H1π f) = H1π g`, from `homologyπ`-naturality.
  have hcor : cor (QZMod (G := G)) H 1
        (H1π (Rep.res H.subtype (QZMod (G := G))) f) = H1π (QZMod (G := G)) g := by
    have hnat := HomologicalComplex.homologyπ_naturality
      (corCochainMap (QZMod (G := G)) H) 1
    have h2 := congrArg (fun m => m
      ((isoCocycles₁ (Rep.res H.subtype (QZMod (G := G)))).inv f)) hnat
    simp only [ModuleCat.comp_apply] at h2
    rw [hg', hc]
    exact h2
  rw [hcor, H1IsoOfIsTrivial_H1π_apply_apply]
  -- Now compute `g x` as the coset sum.
  change (g : G → (QZMod (G := G)).V) x = _
  -- `g x = (iCocycles AG 1 c) (fun _ => x)`.
  have hgx : (g : G → (QZMod (G := G)).V) x
      = (iCocycles (QZMod (G := G)) 1 c) (fun _ => x) := by
    have hval := isoCocycles₁_hom_comp_i_apply (QZMod (G := G)) c
    have h3 := congrFun (congrArg (fun z : G → (QZMod (G := G)).V => z) hval) x
    rw [hg]
    simp only [cochainsIso₁, Iso.symm_hom, LinearEquiv.toModuleIso_inv,
      LinearEquiv.funCongrLeft_symm] at h3 ⊢
    exact h3
  rw [hg, hgx]
  -- `iCocycles AG 1 (cyclesMap φ 1 c₀) = φ.f 1 (iCocycles AH 1 c₀)`.
  have hci := HomologicalComplex.cyclesMap_i (corCochainMap (QZMod (G := G)) H) 1
  have hci' := congrArg (fun m => m
    ((isoCocycles₁ (Rep.res H.subtype (QZMod (G := G)))).inv f)) hci
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hci'
  rw [hc, hci']
  -- `iCocycles AH 1 ((isoCocycles₁ AH).inv f)` is the cochain `σ ↦ f (σ 0)`.
  have hinv := isoCocycles₁_inv_comp_iCocycles_apply
    (Rep.res H.subtype (QZMod (G := G))) f
  change (corCochain (QZMod (G := G)) H 1).hom
      (iCocycles (Rep.res H.subtype (QZMod (G := G))) 1
        ((isoCocycles₁ (Rep.res H.subtype (QZMod (G := G)))).inv f)) (fun _ => x) = _
  rw [hinv, corCochain_one_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  -- On the trivial module `AG.ρ (corRep q)⁻¹` is the identity.
  rw [Representation.isTrivial_apply]
  -- The cochain `(cochainsIso₁ AH).inv (i f)` evaluated at a constant tuple is `f`.
  simp only [cochainsIso₁, Iso.symm_inv, LinearEquiv.toModuleIso_hom]
  rfl

omit [Finite G] in
attribute [local instance] Fintype.ofFinite in
/-- **`foundations:transfer` crux matchup (`foundations-9-4-1-3-2`).**  For a
character `φ : Hᵃᵇ →* M` into a commutative group `M` and `x : G`, the
corestriction coset sum over the right transversal `corRep` of `H \ G` equals
`φ (Ver (of x))`.  Each summand element lies in `H` (`corRep_mul_mem`) and `φ` is
a homomorphism into a commutative group, so the product of the images is the
image of the Verlagerung product; matching the `corRep` right-coset reps against
Mathlib's `MonoidHom.transfer` (built over a left transversal) uses the
right↔left coset bijection `quotientRightRelEquivQuotientLeftRel` (`q ↦ q⁻¹`). -/
-- blueprint.tex foundations:transfer (Prop., main clause)
theorem corCosetSum_eq_comp_ver {M : Type*} [CommGroup M] (H : Subgroup G)
    [H.FiniteIndex] [Finite (G ⧸ H)] (φ : Group.Abelianization H →* M) (x : G) :
    (∏ c : Quotient (QuotientGroup.rightRel H),
        φ (Group.Abelianization.of ⟨corRep H c * x *
            (corRep H (Quotient.mk _ (corRep H c * x)))⁻¹, corRep_mul_mem H c x⟩))
      = φ (Ver G H (Group.Abelianization.of x)) := by
  classical
  -- Route P (p15-finite-refactor-1): pin every `Fintype (G ⧸ H)` search in the
  -- proof body to the ambient `Fintype.ofFinite (G ⧸ H)` (matching the instance
  -- baked into the statement), so `Fintype.prod_equiv` and the transfer product
  -- share one enumeration rather than diverging onto `QuotientGroup.fintype`.
  let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  set e := QuotientGroup.quotientRightRelEquivQuotientLeftRel H with he
  -- The right↔left coset bijection sends `[g]_R ↦ mk g⁻¹` (and inversely).
  have he_mk : ∀ g : G, e (Quotient.mk _ g) = (QuotientGroup.mk g⁻¹ : G ⧸ H) := fun g => rfl
  have he_symm_mk : ∀ g : G,
      e.symm (QuotientGroup.mk g : G ⧸ H) = Quotient.mk _ g⁻¹ := fun g => rfl
  -- The inverted `corRep` reps form a left transversal of `H` in `G`.
  have hf : ∀ q : G ⧸ H,
      ((QuotientGroup.mk ((corRep H (e.symm q))⁻¹)) : G ⧸ H) = q := by
    intro q
    have h1 : e (Quotient.mk _ (corRep H (e.symm q))) = q := by
      rw [corRep_spec, Equiv.apply_symm_apply]
    rw [he_mk] at h1
    exact h1
  set T : (H).LeftTransversal := ⟨Set.range (fun q => (corRep H (e.symm q))⁻¹),
    Subgroup.isComplement_range_left hf⟩ with hT
  have hTval : T.property = Subgroup.isComplement_range_left hf := rfl
  rw [Ver, Group.Abelianization.lift_apply_of, MonoidHom.transfer_def Group.Abelianization.of T]
  unfold Subgroup.leftTransversals.diff
  simp only []
  rw [map_prod]
  -- Reindex the transfer product (over `G ⧸ H`) by the coset bijection `e`.
  refine Fintype.prod_equiv e _ _ fun c => ?_
  -- The key coset identity behind the matchup.
  have hkey : e.symm (x⁻¹ • e c) = Quotient.mk _ (corRep H c * x) := by
    have hec : e c = (QuotientGroup.mk ((corRep H c)⁻¹) : G ⧸ H) := by
      conv_lhs => rw [← corRep_spec H c, he_mk]
    rw [hec, MulAction.Quotient.smul_coe, smul_eq_mul, ← mul_inv_rev, he_symm_mk, inv_inv]
  have hα : (T.property.leftQuotientEquiv (e c) : G) = (corRep H c)⁻¹ := by
    rw [hTval, Subgroup.IsComplement.leftQuotientEquiv_apply hf (e c)]
    simp only [Equiv.symm_apply_apply]
  have hβ : ((x • T).property.leftQuotientEquiv (e c) : G)
      = x * (corRep H (Quotient.mk _ (corRep H c * x)))⁻¹ := by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, hTval,
      Subgroup.IsComplement.leftQuotientEquiv_apply hf (x⁻¹ • e c), smul_eq_mul]
    exact congrArg (fun z => x * (corRep H z)⁻¹) hkey
  refine congrArg φ (congrArg Group.Abelianization.of (Subtype.ext ?_))
  simp only [hα, hβ]
  group

omit [Finite G] in
/-- Extensionality for additive homs out of `Additive (Group.Abelianization G)`: two
such homs agree once they agree on the generators `Additive.ofMul (of x)`
(`Group.Abelianization.hom_ext` transported across the multiplicative type tag). -/
theorem additive_abelianization_hom_ext {M : Type*} [AddCommGroup M]
    (φ ψ : Additive (Group.Abelianization G) →+ M)
    (h : ∀ x : G, φ (Additive.ofMul (Group.Abelianization.of x))
          = ψ (Additive.ofMul (Group.Abelianization.of x))) :
    φ = ψ := by
  have hm : φ.toMultiplicativeRight = ψ.toMultiplicativeRight := by
    apply Group.Abelianization.hom_ext
    refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.comp_apply]
    rw [AddMonoidHom.toMultiplicativeRight_apply_apply,
      AddMonoidHom.toMultiplicativeRight_apply_apply]
    exact congrArg Multiplicative.ofAdd (h x)
  exact AddMonoidHom.toMultiplicativeRight.injective hm

omit [Finite G] in
/-- The inverse of `homAbelianizationAddEquiv` is precomposition with
`Group.Abelianization.of` (definitional). -/
private theorem homAbelianizationAddEquiv_symm_apply {M : Type} [AddCommGroup M]
    (ψ : Additive (Group.Abelianization G) →+ M) :
    (homAbelianizationAddEquiv G M).symm ψ
      = ψ.comp (Group.Abelianization.of (G := G)).toAdditive := rfl

omit [Finite G] in
/-- `homAbelianizationAddEquiv` cancels precomposition with `Group.Abelianization.of`:
the lifted character restricted along `of` is the original character. -/
private theorem homAbelianizationAddEquiv_comp_of {M : Type} [AddCommGroup M]
    (φ : Additive G →+ M) :
    (homAbelianizationAddEquiv G M φ).comp (Group.Abelianization.of (G := G)).toAdditive = φ := by
  have h := (homAbelianizationAddEquiv G M).symm_apply_apply φ
  rwa [homAbelianizationAddEquiv_symm_apply] at h

omit [Finite G] in
/-- Pointwise form of `homAbelianizationAddEquiv_comp_of` on a generator. -/
theorem homAbelianizationAddEquiv_apply_of {M : Type} [AddCommGroup M]
    (φ : Additive G →+ M) (x : G) :
    homAbelianizationAddEquiv G M φ (Additive.ofMul (Group.Abelianization.of x))
      = φ (Additive.ofMul x) := by
  have h := DFunLike.congr_fun (homAbelianizationAddEquiv_comp_of G φ) (Additive.ofMul x)
  simpa using h

omit [Finite G] in
/-- Value of the presentation `hOneQModZIsoHom` on a cohomology class, unfolded
to the abelianization character. -/
theorem hOneQModZIsoHom_apply
    (w : groupCohomology (QZMod (G := G)) 1)
    (a : Additive (Group.Abelianization G)) :
    (hOneQModZIsoHom G).toLinearEquiv.toLinearMap w a
      = homAbelianizationAddEquiv G (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)})
          ((groupCohomology.H1IsoOfIsTrivial (QZMod (G := G))).hom w) a := rfl

set_option backward.isDefEq.respectTransparency false in
open groupCohomology in
omit [Finite G] in
attribute [local instance] Fintype.ofFinite in
/-- **`foundations:transfer` helper (b) (`foundations-9-4-1-3`).**  Under the
presentation `H¹(·, ℚ/ℤ) ≅ Hom(·ᵃᵇ, ℚ/ℤ)` (`hOneQModZIsoHom`,
`foundations:H1`/`foundations:H-2-ab`), degree-1 corestriction
`cor : H¹(H, ℚ/ℤ) → H¹(G, ℚ/ℤ)` becomes precomposition by the transfer
`Ver : Gᵃᵇ → Hᵃᵇ` (`verLinear`), i.e. `φ ↦ φ ∘ Ver` on characters of the
abelianizations.  (`Rep.res H.subtype (QZMod (G := G))` is defeq `QZMod (G := H)`.) -/
-- blueprint.tex foundations:transfer (Prop., main clause), foundations:H1
theorem cor_hOne_eq_precomp_ver (H : Subgroup G) [H.FiniteIndex] [Finite H]
    [Finite (G ⧸ H)] :
    (hOneQModZIsoHom G).toLinearEquiv.toLinearMap ∘ₗ (cor (QZMod (G := G)) H 1).hom
      = LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (verLinear G H) ∘ₗ
          (hOneQModZIsoHom H).toLinearEquiv.toLinearMap := by
  -- Length (56 lines): necessary — two crux lemmas (`cor_apply_H1IsoOfIsTrivial`,
  -- `corCosetSum_eq_comp_ver`) are already extracted; what remains is generator-level
  -- bookkeeping of `hOneQModZIsoHom`/`toMultiplicativeRight`. No construction is wrong (the
  -- `verLinear` step goes through the API lemma `verLinear_ofMul`); not circular.
  -- Assembly of the two crux sub-lemmas: the degree-1 `homologyMap`/`H1π`/
  -- `isoCocycles₁` bridge (`cor_apply_H1IsoOfIsTrivial`, `foundations-9-4-1-3-1`)
  -- and the transfer/coset-sum matchup (`corCosetSum_eq_comp_ver`,
  -- `foundations-9-4-1-3-2`), plus `hOneQModZIsoHom`/`verLinear` bookkeeping.
  refine LinearMap.ext fun z => ?_
  -- A cocycle representative `f` of the class `z` (`H1π` is epi, hence onto).
  obtain ⟨f, rfl⟩ :=
    (ModuleCat.epi_iff_surjective (H1π (Rep.res H.subtype (QZMod (G := G))))).1 inferInstance z
  simp only [LinearMap.comp_apply]
  -- Both sides are characters of `Gᵃᵇ`; compare them on generators `of x`.
  refine LinearMap.toAddMonoidHom_injective
    (additive_abelianization_hom_ext G _ _ fun x => ?_)
  change (hOneQModZIsoHom G).toLinearEquiv.toLinearMap
        ((cor (QZMod (G := G)) H 1).hom (H1π (Rep.res H.subtype (QZMod (G := G))) f))
        (Additive.ofMul (Group.Abelianization.of x))
      = ((hOneQModZIsoHom H).toLinearEquiv.toLinearMap
            (H1π (Rep.res H.subtype (QZMod (G := G))) f)) (verLinear G H
            (Additive.ofMul (Group.Abelianization.of x)))
  -- LHS: unfold the presentation and apply the degree-1 bridge lemma.
  rw [hOneQModZIsoHom_apply, homAbelianizationAddEquiv_apply_of,
    cor_apply_H1IsoOfIsTrivial]
  -- RHS: `verLinear (of x) = of (Ver (of x))`, then unfold the presentation.
  rw [verLinear_ofMul, hOneQModZIsoHom_apply]
  -- The degree-1 character of `H` behind the H-side presentation.
  set χ : Additive H →+ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) :=
    (groupCohomology.H1IsoOfIsTrivial (QZMod (G := H))).hom
      (H1π (Rep.res H.subtype (QZMod (G := G))) f) with hχ
  -- Coset-sum matchup, read multiplicatively through `ψ = (homAb χ).toMultiplicativeRight`.
  have h1 := congrArg Multiplicative.toAdd
    (corCosetSum_eq_comp_ver G H
      (homAbelianizationAddEquiv H (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) χ).toMultiplicativeRight x)
  rw [toAdd_prod] at h1
  -- Fold `toAdd ∘ ψ = homAb χ ∘ ofMul` on the `Ver (of x)` value, then use `h1`.
  rw [show homAbelianizationAddEquiv H (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) χ
        (Additive.ofMul (Ver G H (Group.Abelianization.of x)))
      = Multiplicative.toAdd
          ((homAbelianizationAddEquiv H (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) χ).toMultiplicativeRight
            (Ver G H (Group.Abelianization.of x))) from rfl, ← h1]
  -- Match the two coset sums term by term.
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show Multiplicative.toAdd
        ((homAbelianizationAddEquiv H (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) χ).toMultiplicativeRight
          (Group.Abelianization.of
            ⟨corRep H c * x * (corRep H (Quotient.mk _ (corRep H c * x)))⁻¹,
              corRep_mul_mem H c x⟩))
      = homAbelianizationAddEquiv H (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) χ
          (Additive.ofMul (Group.Abelianization.of
            ⟨corRep H c * x * (corRep H (Quotient.mk _ (corRep H c * x)))⁻¹,
              corRep_mul_mem H c x⟩)) from rfl,
    homAbelianizationAddEquiv_apply_of, hχ]
  -- `χ (ofMul elt) = f elt` by the trivial-module H¹ presentation (rep `res = QZMod H`).
  exact (H1IsoOfIsTrivial_H1π_apply_apply (A := QZMod (G := H)) f
    (Additive.ofMul ⟨corRep H c * x * (corRep H (Quotient.mk _ (corRep H c * x)))⁻¹,
      corRep_mul_mem H c x⟩)).symm

instance instFiniteAbelianization {K : Type*} [Group K] [Finite K] :
    Finite (Group.Abelianization K) := Quotient.finite _

omit [Finite G] in
/-- Pointwise description of `homToChar`: it transports a `ℤ`-linear map
`φ : Gᵃᵇ →ₗ ℚ/ℤ` to the character `a ↦ qModAddCircleEquiv (φ a)`. -/
private theorem homToChar_apply
    (φ : Additive (Group.Abelianization G) →ₗ[ℤ] (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}))
    (a : Additive (Group.Abelianization G)) :
    homToChar G φ a = qModAddCircleEquiv (φ a) := rfl

omit [Finite G] in
/-- Pointwise description of `homToChar`'s inverse. -/
private theorem homToChar_symm_apply
    (χ : CharacterModule (Additive (Group.Abelianization G)))
    (a : Additive (Group.Abelianization G)) :
    (homToChar G).symm χ a = qModAddCircleEquiv.symm (χ a) := rfl

/-- Pontryagin reflexivity `A ≃ₗ A**` as a plain `ℤ`-linear map whose codomain
carries the *default* `AddCommGroup.toIntModule` structure on the double dual
(rather than the `CharacterModule.instModule` structure baked into
`characterModuleReflexive`'s type).  Routing through
`AddMonoidHom.toIntLinearMap` re-synthesises the codomain module, so this leg
composes (`∘ₗ`) with the `CharacterModule.dual` legs — which also present the
double dual with the default instance — without hitting the
`AddCommGroup.toIntModule` vs `CharacterModule.instModule` diamond. -/
noncomputable def reflAb (X : Type) [AddCommGroup X] [Finite X] :
    X →ₗ[ℤ] CharacterModule (CharacterModule X) :=
  (AddMonoidHom.eval : X →+ CharacterModule (CharacterModule X)).toIntLinearMap

@[simp] private theorem reflAb_apply (X : Type) [AddCommGroup X] [Finite X] (b : X)
    (c : CharacterModule X) : reflAb X b c = c b := rfl

theorem reflAb_bijective (X : Type) [AddCommGroup X] [Finite X] :
    Function.Bijective (reflAb X) := by
  have h : ⇑(reflAb X) = ⇑(characterModuleReflexive X) := by
    ext b c; rw [reflAb_apply, characterModuleReflexive_apply]
  rw [h]; exact (characterModuleReflexive X).bijective

/-- `reflAb` promoted to a `ℤ`-linear equivalence carrying the default
(`AddCommGroup.toIntModule`) double-dual module. -/
noncomputable def reflAbEquiv (X : Type) [AddCommGroup X] [Finite X] :
    X ≃ₗ[ℤ] CharacterModule (CharacterModule X) :=
  LinearEquiv.ofBijective (reflAb X) (reflAb_bijective X)

/-- Inverse of `reflAb`, presented with the default double-dual module. -/
noncomputable def reflAbInv (X : Type) [AddCommGroup X] [Finite X] :
    CharacterModule (CharacterModule X) →ₗ[ℤ] X :=
  (reflAbEquiv X).symm.toLinearMap

@[simp] private theorem reflAbInv_reflAb (X : Type) [AddCommGroup X] [Finite X]
    (b : X) : reflAbInv X (reflAb X b) = b :=
  (reflAbEquiv X).symm_apply_apply b

omit [Finite G] in
/-- The single-character-level content of helper (c): under the presentations
`homToChar`, precomposition-by-`Ver` on `ℚ/ℤ`-valued homs becomes the character
dual `Ver^∨` of the transfer. -/
-- blueprint.tex foundations:transfer (Prop., main clause), foundations:H1
private theorem homToChar_lcomp_ver
    (H : Subgroup G) [H.FiniteIndex] [Finite H] [Finite (G ⧸ H)] :
    ((homToChar G).toLinearMap ∘ₗ
        LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (verLinear G H)) ∘ₗ
          (homToChar H).symm.toLinearMap
      = CharacterModule.dual (verLinear G H) := by
  apply LinearMap.ext
  intro χ
  apply CharacterModule.ext
  intro a
  dsimp only [LinearMap.comp_apply, CharacterModule.dual_apply, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, LinearMap.lcomp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, homToChar_apply, homToChar_symm_apply]
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- **`foundations:transfer` helper (c) (`foundations-9-4-1-4`).**  The character
dual of precomposition-by-`Ver` (`φ ↦ φ ∘ Ver`), transported through the
character identification `homToChar` and Pontryagin reflexivity
`characterModuleReflexive`, is the transfer `verLinear` itself.

The `CharacterModule`-`congr` legs of the intended signature are written here as
`CharacterModule.dual` of the corresponding linear maps — the two agree
(`(congr e).toLinearMap = dual e.symm.toLinearMap`,
`(congr e).symm.toLinearMap = dual e.toLinearMap`, since
`congr e = .ofLinear (dual e.symm) (dual e)`).  The reflexivity equivalence is
cleared to the right-hand side (`… = refl_H ∘ Ver ∘ refl_G.symm`, equivalent to
the intended `refl_H.symm ∘ … ∘ refl_G = Ver` by composing with the `refl`
legs), routed through `reflAb`/`reflAbInv`, which carry the *default*
`AddCommGroup.toIntModule` structure on the double dual, so every
`CharacterModule (CharacterModule _)` boundary is diamond-free.  The proof
collapses the three `dual` legs (`CharacterModule.dual_comp`) onto
`homToChar_lcomp_ver`, exhibiting the left side as `Ver^{∨∨}`, then closes with
the finite Pontryagin reflexivity naturality square. -/
-- blueprint.tex foundations:transfer (Prop., main clause), foundations:H-2-ab
theorem dual_precomp_ver_eq_ver (H : Subgroup G) [H.FiniteIndex] [Finite H]
    [Finite (G ⧸ H)] :
    CharacterModule.dual (homToChar H).symm.toLinearMap ∘ₗ
        CharacterModule.dual
            (LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (verLinear G H)) ∘ₗ
          CharacterModule.dual (homToChar G).toLinearMap
      = reflAb (Additive (Group.Abelianization H)) ∘ₗ
          verLinear G H ∘ₗ reflAbInv (Additive (Group.Abelianization G)) := by
  rw [← CharacterModule.dual_comp, ← CharacterModule.dual_comp, homToChar_lcomp_ver]
  -- goal: `dual (dual Ver) = reflAb H ∘ₗ Ver ∘ₗ reflAbInv G` (reflexivity naturality)
  apply LinearMap.ext
  intro ξ
  obtain ⟨b, rfl⟩ := (reflAb_bijective (Additive (Group.Abelianization G))).surjective ξ
  apply CharacterModule.ext
  intro χ
  dsimp only [LinearMap.comp_apply, CharacterModule.dual_apply, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, reflAb_apply]
  rw [reflAbInv_reflAb]
  rfl

/-- Evaluating the inverse of an `eqToIso` between two `ModuleCat.of ℤ A`
objects that differ only in their `Module ℤ` instance (`Subsingleton`-equal)
is the identity on the shared carrier `A`. -/
private theorem hom_eqToIso_inv_apply {A : Type} [AddCommGroup A]
    {m1 m2 : Module ℤ A}
    (h : @ModuleCat.of ℤ _ A _ m1 = @ModuleCat.of ℤ _ A _ m2) (y : A) :
    (ConcreteCategory.hom (eqToIso h).inv) y = y := by
  have hm : m2 = m1 := Subsingleton.elim _ _
  subst hm
  rfl

/-- Companion of `hom_eqToIso_inv_apply` for the forward `eqToIso` map. -/
private theorem hom_eqToIso_hom_apply {A : Type} [AddCommGroup A]
    {m1 m2 : Module ℤ A}
    (h : @ModuleCat.of ℤ _ A _ m1 = @ModuleCat.of ℤ _ A _ m2) (y : A) :
    (ConcreteCategory.hom (eqToIso h).hom) y = y := by
  have hm : m2 = m1 := Subsingleton.elim _ _
  subst hm
  rfl

omit [Finite G] in
/-- `(hTwoZDualIsoAbelianization G).symm` evaluated: Pontryagin reflexivity followed by
the character dual of the presentation `H²(G, ℤ) ≃ (Gᵃᵇ →ₗ ℚ/ℤ) ≃ CharacterModule Gᵃᵇ`.
Shared by `cor_dual_eq_transfer` and `res_dual_eq_pi`. -/
theorem hTwoZDualIsoAbelianization_symm_apply_eq [Finite G]
    (x : Additive (Group.Abelianization G)) :
    (hTwoZDualIsoAbelianization G).toLinearEquiv.symm x
      = CharacterModule.dual
          ((hTwoZIsoHOneQModZ G ≪≫ hOneQModZIsoHom G).toLinearEquiv.trans (homToChar G)).toLinearMap
          (characterModuleReflexive (Additive (Group.Abelianization G)) x) := by
  rw [CategoryTheory.Iso.toLinearEquiv_symm, CategoryTheory.Iso.toLinearEquiv_apply,
    hTwoZDualIsoAbelianization]
  simp only [CategoryTheory.Iso.trans_symm, CategoryTheory.Iso.trans_hom,
    CategoryTheory.Iso.symm_hom, LinearEquiv.toModuleIso]
  rw [ModuleCat.comp_apply, hom_eqToIso_inv_apply, ConcreteCategory.hom_ofHom,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    CharacterModule.congr, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    homToChar]

omit [Finite G] in
/-- `hTwoZDualIsoAbelianization G` evaluated: the character dual of the inverse
presentation followed by inverse Pontryagin reflexivity.  Shared by
`cor_dual_eq_transfer` and `res_dual_eq_pi`. -/
theorem hTwoZDualIsoAbelianization_apply_eq [Finite G]
    (y : CharacterModule (groupCohomology (Rep.trivial ℤ G ℤ) 2)) :
    (hTwoZDualIsoAbelianization G).toLinearEquiv y
      = (characterModuleReflexive (Additive (Group.Abelianization G))).symm
          (CharacterModule.dual
            ((hTwoZIsoHOneQModZ G ≪≫ hOneQModZIsoHom G).toLinearEquiv.trans
                (homToChar G)).symm.toLinearMap y) := by
  rw [CategoryTheory.Iso.toLinearEquiv_apply, hTwoZDualIsoAbelianization]
  simp only [CategoryTheory.Iso.trans_hom, LinearEquiv.toModuleIso]
  rw [ModuleCat.comp_apply, hom_eqToIso_hom_apply, ConcreteCategory.hom_ofHom,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, CharacterModule.congr,
    LinearEquiv.coe_ofLinearMap, homToChar]

attribute [local instance] Fintype.ofFinite in
set_option backward.isDefEq.respectTransparency false in
/-- **`foundations:transfer` (main clause).**  Under the isomorphisms
`(H²(·, ℤ))^∨ ≅ (·)ᵃᵇ` of `foundations:H-2-ab` (`hTwoZDualIsoAbelianization`), the
corestriction dual `cor^∨` becomes the transfer `Ver : Gᵃᵇ → Hᵃᵇ`.

The left-hand side transports `cor^∨` along `H²(G,ℤ)^∨ ≅ Gᵃᵇ` on the source and
`H²(H,ℤ)^∨ ≅ Hᵃᵇ` on the target (the latter iso is
`hTwoZDualIsoAbelianization H` after identifying `H²(H, ℤ)` with the cohomology
of the restricted trivial representation `Rep.res H.subtype (Rep.trivial ℤ G ℤ)`,
which is definitionally the trivial `H`-representation). -/
-- blueprint.tex foundations:transfer (Prop., main clause)
theorem cor_dual_eq_transfer (H : Subgroup G) [H.FiniteIndex] [Finite H]
    [Finite (G ⧸ H)] :
    (((hTwoZDualIsoAbelianization H).toLinearEquiv).toLinearMap ∘ₗ
        corDual G H ∘ₗ
          ((hTwoZDualIsoAbelianization G).toLinearEquiv).symm.toLinearMap)
      = verLinear G H := by
  -- Length (58 lines): necessary — an assembly of helpers (a)-(c); the two
  -- `hTwoZDualIsoAbelianization` evaluations are extracted (`…_symm_apply_eq`, `…_apply_eq`,
  -- shared with `res_dual_eq_pi`). The remaining length is the `Module ℤ` diamond on
  -- `CharacterModule` (Mathlib), not a CFT construction; not circular.
  -- Assembly of helpers (a) `cor_dual_delta_descent`, (b) `cor_hOne_eq_precomp_ver`,
  -- (c) `dual_precomp_ver_eq_ver` against the factorization of
  -- `hTwoZDualIsoAbelianization`.
  have : Finite (Group.Abelianization G) := Quotient.finite _
  have : Finite (Group.Abelianization ↑H) := Quotient.finite _
  have : Finite (Additive (Group.Abelianization G)) := ‹Finite (Group.Abelianization G)›
  have : Finite (Additive (Group.Abelianization ↑H)) := ‹Finite (Group.Abelianization ↑H)›
  -- Helper (b) rearranged: degree-1 corestriction on `ℚ/ℤ` is `O_G⁻¹ ∘ (·∘Ver) ∘ O_H`.
  have hb : (cor (QZMod (G := G)) H 1).hom
      = (hOneQModZIsoHom G).toLinearEquiv.symm.toLinearMap ∘ₗ
          LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (verLinear G H) ∘ₗ
            (hOneQModZIsoHom H).toLinearEquiv.toLinearMap := by
    have key := cor_hOne_eq_precomp_ver G H
    rw [← key]
    change (cor (QZMod (G := G)) H 1).hom
        = ((hOneQModZIsoHom G).toLinearEquiv.symm.toLinearMap ∘ₗ
            (hOneQModZIsoHom G).toLinearEquiv.toLinearMap) ∘ₗ (cor (QZMod (G := G)) H 1).hom
    rw [LinearEquiv.symm_comp, LinearMap.id_comp]
  -- Corestriction dual in normal form (all pure `CharacterModule.dual` legs).
  have hcorN : CharacterModule.dual (cor (Rep.trivial ℤ G ℤ) H 2).hom
      = CharacterModule.dual (hTwoZIsoHOneQModZ H).toLinearEquiv.toLinearMap ∘ₗ
          CharacterModule.dual (hOneQModZIsoHom H).toLinearEquiv.toLinearMap ∘ₗ
            CharacterModule.dual
                (LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (verLinear G H)) ∘ₗ
              CharacterModule.dual (hOneQModZIsoHom G).toLinearEquiv.symm.toLinearMap ∘ₗ
                CharacterModule.dual (hTwoZIsoHOneQModZ G).toLinearEquiv.symm.toLinearMap := by
    rw [cor_dual_delta_descent G H, hb]
    simp only [CharacterModule.dual_comp, LinearMap.comp_assoc]
  rw [corDual_def]
  rw [hcorN]
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply]
  erw [hTwoZDualIsoAbelianization_symm_apply_eq G x, hTwoZDualIsoAbelianization_apply_eq H]
  rw [LinearEquiv.symm_apply_eq]
  apply CharacterModule.ext
  intro χ
  rw [← CharacterModule.dual_comp, ← CharacterModule.dual_comp, ← CharacterModule.dual_comp,
      ← CharacterModule.dual_comp]
  have htriso : ∀ {X Y Z : ModuleCat.{0} ℤ} (A : X ≅ Y) (B : Y ≅ Z) (w : X),
      (A ≪≫ B).toLinearEquiv w = B.toLinearEquiv (A.toLinearEquiv w) := by
    intro X Y Z A B w
    simp only [CategoryTheory.Iso.toLinearEquiv_apply, CategoryTheory.Iso.trans_hom,
      ModuleCat.comp_apply]
  have htriso_symm : ∀ {X Y Z : ModuleCat.{0} ℤ} (A : X ≅ Y) (B : Y ≅ Z) (w : Z),
      (A ≪≫ B).toLinearEquiv.symm w = A.toLinearEquiv.symm (B.toLinearEquiv.symm w) := by
    intro X Y Z A B w
    apply (A ≪≫ B).toLinearEquiv.injective
    rw [LinearEquiv.apply_symm_apply, htriso, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  rw [CharacterModule.dual_apply, CharacterModule.dual_apply]; erw [CharacterModule.dual_apply]
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, htriso, htriso_symm,
    characterModuleReflexive_apply, LinearEquiv.apply_symm_apply]
  rw [characterModuleReflexive_apply, homToChar_apply, LinearMap.lcomp_apply,
    homToChar_symm_apply, LinearEquiv.apply_symm_apply]

/-! ## Restriction side (`finrec-4-5-2-1`)

The mirror of `cor_dual_eq_transfer` for restriction: the Pontryagin dual of
degree-2 restriction `res : H²(G, ℤ) → H²(H, ℤ)`, transported through
`hTwoZDualIsoAbelianization`, is the inclusion-induced map `π : Hᵃᵇ → Gᵃᵇ`
(`Group.Abelianization.map H.subtype`).  This is the restriction analog needed by
`CFT/FiniteReciprocity/` (`verticalPi`).

The route mirrors the corestriction computation above, with three changes:
(a) δ-descent uses `res_comm_δ` in place of `cor_δ`; (b) on `H¹(·, ℚ/ℤ)`
restriction of characters is plain precomposition with the inclusion `H ↪ G`
(no coset-sum bookkeeping); (c) dualizing precomposition-with-`π` gives
`Group.Abelianization.map H.subtype`. -/

/-- **`π : Hᵃᵇ → Gᵃᵇ` induced by the inclusion `H ↪ G`** as a `ℤ`-linear map on
the `Additive`-abelianizations, i.e. `Group.Abelianization.map H.subtype`.  This is
exactly `verticalPi H` of `CFT/FiniteReciprocity/Naturality.lean`; it is the
restriction-side analog of `verLinear` (the transfer). -/
-- blueprint.tex foundations:H-2-ab, prop:finrec-naturality (π induced by H ↪ G)
noncomputable def piLinear (H : Subgroup G) :
    Additive (Group.Abelianization ↥H) →ₗ[ℤ] Additive (Group.Abelianization G) :=
  (MonoidHom.toAdditive (Group.Abelianization.map H.subtype)).toIntLinearMap

omit [Finite G] in
/-- `piLinear` on a generator: `Group.Abelianization.map H.subtype` read through the
`Additive` tag. -/
theorem piLinear_ofMul (H : Subgroup G) (a : Group.Abelianization ↥H) :
    piLinear G H (Additive.ofMul a) = Additive.ofMul (Group.Abelianization.map H.subtype a) := rfl

/-- The **Pontryagin dual of restriction** in degree `2`,
`res^∨ : (H²(H, ℤ))^∨ → (H²(G, ℤ))^∨`, where `res : H²(G, ℤ) → H²(H, ℤ)` is
`TateCohomology.res` (`foundations:res`), a thin wrapper over
`groupCohomology.map H.subtype (𝟙 _)`. -/
-- blueprint.tex foundations:res (Def. 1.14), foundations:H-2-ab
noncomputable def resDual (H : Subgroup G) :
    CharacterModule (groupCohomology (Rep.res H.subtype (Rep.trivial ℤ G ℤ)) 2) →ₗ[ℤ]
      CharacterModule (groupCohomology (Rep.trivial ℤ G ℤ) 2) :=
  CharacterModule.dual (res (Rep.trivial ℤ G ℤ) H 2).hom

omit [Finite G] in
/-- `resDual` is the character dual of degree-2 restriction (its defining equation). -/
theorem resDual_def (H : Subgroup G) :
    resDual G H = CharacterModule.dual (res (Rep.trivial ℤ G ℤ) H 2).hom := rfl

/-- The H¹(·, ℚ/ℤ)-level **restriction dual** `res^∨ : (H¹(H, ℚ/ℤ))^∨ →
(H¹(G, ℚ/ℤ))^∨`, the Pontryagin dual of degree-1 restriction on the trivial
module `ℚ/ℤ` (`QZMod`). -/
-- blueprint.tex foundations:res (Def. 1.14), foundations:H1
noncomputable def resDualHOne (H : Subgroup G) :
    CharacterModule (groupCohomology (Rep.res H.subtype (QZMod (G := G))) 1) →ₗ[ℤ]
      CharacterModule (groupCohomology (QZMod (G := G)) 1) :=
  CharacterModule.dual (res (QZMod (G := G)) H 1).hom

/-- **`res^∨ = π` helper (a), cohomology core.**  Degree-2 restriction on the
trivial module `ℤ`, after transport along the connecting isomorphisms
`δ : H²(·, ℤ) ≅ H¹(·, ℚ/ℤ)` (`hTwoZIsoHOneQModZ`), is degree-1 restriction on
`ℚ/ℤ`.  Mirror of `cor_hTwo_eq_conj_hOne`, using `res_comm_δ` (restriction
commutes with the connecting map of `0 → ℤ → ℚ → ℚ/ℤ → 0`). -/
-- blueprint.tex foundations:res (Def. 1.14), foundations:change-compat (res_comm_δ)
theorem res_hTwo_eq_conj_hOne (H : Subgroup G) [Finite H] [Finite (G ⧸ H)] :
    (res (Rep.trivial ℤ G ℤ) H 2).hom
      = ((hTwoZIsoHOneQModZ H).toLinearEquiv.symm.toLinearMap ∘ₗ
            (res (QZMod (G := G)) H 1).hom) ∘ₗ
          (hTwoZIsoHOneQModZ G).toLinearEquiv.toLinearMap := by
  have hmc : res (Rep.trivial ℤ G ℤ) H 2
      = (hTwoZIsoHOneQModZ G).hom ≫ res (QZMod (G := G)) H 1 ≫ (hTwoZIsoHOneQModZ H).inv := by
    have key : (hTwoZIsoHOneQModZ G).inv ≫ res (Rep.trivial ℤ G ℤ) H 2
        = res (QZMod (G := G)) H 1 ≫ (hTwoZIsoHOneQModZ H).inv :=
      by rw [hTwoZIsoHOneQModZ_inv, hTwoZIsoHOneQModZ_inv]
         exact (res_comm_δ (qSES_shortExact G) H 1 2 rfl).symm
    exact (Iso.inv_comp_eq _).mp key
  rw [hmc]
  simp only [CategoryTheory.Iso.toLinearEquiv_symm,
    CategoryTheory.Iso.toLinearMap_toLinearEquiv]
  rfl

/-- **`res^∨ = π` helper (a): δ-descent of the restriction dual.**  Mirror of
`cor_dual_delta_descent`: `res^∨` in degree 2 is intertwined, via the character
duals of the connecting isomorphisms `hTwoZIsoHOneQModZ`, with the H¹-level
restriction dual. -/
-- blueprint.tex foundations:res (Def. 1.14), foundations:change-compat (res_comm_δ)
theorem res_dual_delta_descent (H : Subgroup G) [Finite H] [Finite (G ⧸ H)] :
    CharacterModule.dual (res (Rep.trivial ℤ G ℤ) H 2).hom
      = CharacterModule.dual (hTwoZIsoHOneQModZ G).toLinearEquiv.toLinearMap ∘ₗ
          CharacterModule.dual (res (QZMod (G := G)) H 1).hom ∘ₗ
            CharacterModule.dual (hTwoZIsoHOneQModZ H).toLinearEquiv.symm.toLinearMap :=
  (congrArg CharacterModule.dual (res_hTwo_eq_conj_hOne G H)).trans
    ((CharacterModule.dual_comp _ _).trans (congrArg (_ ∘ₗ ·) (CharacterModule.dual_comp _ _)))

open groupCohomology in
omit [Finite G] in
/-- **`res^∨ = π` helper (b), degree-1 bridge.**  Mirror of
`cor_apply_H1IsoOfIsTrivial`, but for restriction along `H ↪ G`.  Restriction
`res = groupCohomology.map H.subtype (𝟙 _)`; its degree-1 action on a 1-cocycle
`f` of the trivial `G`-module `ℚ/ℤ` (`QZMod`), read off through
`groupCohomology.H1IsoOfIsTrivial`, is the precomposition `s ↦ f (H.subtype s)` — no coset-sum
bookkeeping (contrast the transfer).  The proof is the Mathlib `H1π`/`map`
naturality square `H1π_comp_map_apply` together with `coe_mapCocycles₁`
(the degree-1 induced map is precomposition with `H.subtype` on tuples). -/
-- blueprint.tex foundations:res (Def. 1.14), foundations:H1
theorem res_apply_H1IsoOfIsTrivial (H : Subgroup G) [Finite H] [Finite (G ⧸ H)]
    (f : cocycles₁ (QZMod (G := G))) (s : ↥H) :
    (groupCohomology.H1IsoOfIsTrivial (QZMod (G := H))).hom
        (res (QZMod (G := G)) H 1 (H1π (QZMod (G := G)) f))
        (Additive.ofMul s)
      = (f : G → (QZMod (G := G)).V) (H.subtype s) := by
  change (groupCohomology.H1IsoOfIsTrivial (QZMod (G := H))).hom
      (groupCohomology.map H.subtype (𝟙 _) 1 (H1π (QZMod (G := G)) f))
      (Additive.ofMul s) = _
  rw [H1π_comp_map_apply]
  exact H1IsoOfIsTrivial_H1π_apply_apply (A := QZMod (G := H))
    (mapCocycles₁ H.subtype (𝟙 _) f) (Additive.ofMul s)

set_option backward.isDefEq.respectTransparency false in
open groupCohomology in
omit [Finite G] in
/-- **`res^∨ = π` helper (b) (`finrec-4-5-2-1-1`).**  Under the presentation
`H¹(·, ℚ/ℤ) ≅ Hom(·ᵃᵇ, ℚ/ℤ)` (`hOneQModZIsoHom`), degree-1 restriction
`res : H¹(G, ℚ/ℤ) → H¹(H, ℚ/ℤ)` becomes precomposition with the inclusion
`π : Hᵃᵇ → Gᵃᵇ` (`piLinear`), i.e. `φ ↦ φ ∘ π` on characters.  This is the
restriction analog of `cor_hOne_eq_precomp_ver` — simpler, since the coset-sum
of the transfer is replaced by plain precomposition with `H ↪ G`.  Proof route:
the degree-1 `homologyMap`/`H1π`/`isoCocycles₁` bridge for
`cochainsMap H.subtype (𝟙 _)`, whose 1-cochain action is precomposition
`f ↦ f ∘ (H.subtype on tuples)`; on the trivial module this reads off through
`groupCohomology.H1IsoOfIsTrivial` as `φ ↦ φ ∘ (H ↪ G)`.  Deferred to `finrec-4-5-2-1-1`. -/
-- blueprint.tex foundations:res (Def. 1.14), foundations:H1
theorem res_hOne_eq_precomp_incl (H : Subgroup G) [Finite H] [Finite (G ⧸ H)] :
    (hOneQModZIsoHom H).toLinearEquiv.toLinearMap ∘ₗ (res (QZMod (G := G)) H 1).hom
      = LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (piLinear G H) ∘ₗ
          (hOneQModZIsoHom G).toLinearEquiv.toLinearMap := by
  -- Assembly of the degree-1 bridge `res_apply_H1IsoOfIsTrivial` with the
  -- presentation bookkeeping (`hOneQModZIsoHom`/`piLinear`).
  refine LinearMap.ext fun z => ?_
  -- A cocycle representative `f` of the class `z` (`H1π` is epi, hence onto).
  obtain ⟨f, rfl⟩ :=
    (ModuleCat.epi_iff_surjective (H1π (QZMod (G := G)))).1 inferInstance z
  simp only [LinearMap.comp_apply]
  -- Both sides are characters of `Hᵃᵇ`; compare them on generators `of s`.
  refine LinearMap.toAddMonoidHom_injective
    (additive_abelianization_hom_ext H _ _ fun s => ?_)
  change (hOneQModZIsoHom H).toLinearEquiv.toLinearMap
        ((res (QZMod (G := G)) H 1).hom (H1π (QZMod (G := G)) f))
        (Additive.ofMul (Group.Abelianization.of s))
      = (LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (piLinear G H)
            ((hOneQModZIsoHom G).toLinearEquiv.toLinearMap (H1π (QZMod (G := G)) f)))
            (Additive.ofMul (Group.Abelianization.of s))
  -- LHS: unfold the H-side presentation and apply the degree-1 bridge lemma.
  rw [hOneQModZIsoHom_apply, homAbelianizationAddEquiv_apply_of,
    res_apply_H1IsoOfIsTrivial]
  -- RHS: `piLinear (of s) = of (H.subtype s)`, then unfold the G-side presentation.
  rw [LinearMap.lcomp_apply, piLinear_ofMul, Group.Abelianization.map_of, hOneQModZIsoHom_apply,
    homAbelianizationAddEquiv_apply_of, H1IsoOfIsTrivial_H1π_apply_apply]
  rfl

omit [Finite G] in
/-- The single-character-level content of helper (c) (restriction side): under
the presentation `homToChar`, precomposition-by-`π` on `ℚ/ℤ`-valued homs becomes
the character dual `π^∨`.  Mirror of `homToChar_lcomp_ver`. -/
private theorem homToChar_lcomp_pi (H : Subgroup G) :
    ((homToChar H).toLinearMap ∘ₗ
        LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (piLinear G H)) ∘ₗ
          (homToChar G).symm.toLinearMap
      = CharacterModule.dual (piLinear G H) := by
  apply LinearMap.ext
  intro χ
  apply CharacterModule.ext
  intro a
  dsimp only [LinearMap.comp_apply, CharacterModule.dual_apply, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, LinearMap.lcomp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, homToChar_apply, homToChar_symm_apply]
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- **`res^∨ = π` helper (c).**  The character dual of precomposition-by-`π`,
transported through `homToChar` and Pontryagin reflexivity, is `piLinear`
itself.  Mirror of `dual_precomp_ver_eq_ver`. -/
-- blueprint.tex foundations:res (Def. 1.14), foundations:H-2-ab
theorem dual_precomp_incl_eq_pi (H : Subgroup G) [Finite H] [Finite (G ⧸ H)] :
    CharacterModule.dual (homToChar G).symm.toLinearMap ∘ₗ
        CharacterModule.dual
            (LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (piLinear G H)) ∘ₗ
          CharacterModule.dual (homToChar H).toLinearMap
      = reflAb (Additive (Group.Abelianization G)) ∘ₗ
          piLinear G H ∘ₗ reflAbInv (Additive (Group.Abelianization ↥H)) := by
  rw [← CharacterModule.dual_comp, ← CharacterModule.dual_comp, homToChar_lcomp_pi]
  apply LinearMap.ext
  intro ξ
  obtain ⟨b, rfl⟩ := (reflAb_bijective (Additive (Group.Abelianization ↥H))).surjective ξ
  apply CharacterModule.ext
  intro χ
  dsimp only [LinearMap.comp_apply, CharacterModule.dual_apply, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe, reflAb_apply]
  rw [reflAbInv_reflAb]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **restriction-dual = `π` (main clause, `finrec-4-5-2-1`).**  Under the
isomorphisms `(H²(·, ℤ))^∨ ≅ (·)ᵃᵇ` of `foundations:H-2-ab`
(`hTwoZDualIsoAbelianization`), the restriction dual `res^∨` becomes the
inclusion-induced map `π : Hᵃᵇ → Gᵃᵇ` (`piLinear`).

Note on orientation: `res : H²(G,ℤ) → H²(H,ℤ)`, so `resDual` runs
`(H²(H,ℤ))^∨ → (H²(G,ℤ))^∨`; the type-correct transport therefore uses
`hTwoZDualIsoAbelianization H` on the *source* (via `.symm`) and
`hTwoZDualIsoAbelianization G` on the *target*, yielding `Hᵃᵇ → Gᵃᵇ = piLinear`.
(The task text's `H`/`G` placement in the composite is transposed relative to
this type-correct form; the mathematical content — `res^∨ = π` — is identical.) -/
-- blueprint.tex foundations:res (Def. 1.14), foundations:H-2-ab, prop:finrec-naturality (2)
theorem res_dual_eq_pi (H : Subgroup G) [H.FiniteIndex] [Finite H]
    [Finite (G ⧸ H)] :
    (((hTwoZDualIsoAbelianization G).toLinearEquiv).toLinearMap ∘ₗ
        resDual G H ∘ₗ
          ((hTwoZDualIsoAbelianization H).toLinearEquiv).symm.toLinearMap)
      = piLinear G H := by
  -- Length (99 lines): necessary — mirror of `cor_dual_eq_transfer` with the extra
  -- `change` that respells the defeq-tainted composite; the `hTwoZDualIsoAbelianization`
  -- evaluations are extracted (shared lemmas above). A further split would only cut the
  -- diamond-bound evaluation chain in two (Mathlib `Module ℤ` diamond); not circular.
  -- Assembly of helpers (a) `res_dual_delta_descent`, (b) `res_hOne_eq_precomp_incl`,
  -- (c) `dual_precomp_incl_eq_pi` against the factorization of
  -- `hTwoZDualIsoAbelianization`, exactly mirroring `cor_dual_eq_transfer` with
  -- the source/target transports swapped (H→source via `.symm`, G→target) and
  -- `Ver`→`π`.
  have : Finite (Group.Abelianization G) := Quotient.finite _
  have : Finite (Group.Abelianization ↑H) := Quotient.finite _
  have : Finite (Additive (Group.Abelianization G)) := ‹Finite (Group.Abelianization G)›
  have : Finite (Additive (Group.Abelianization ↑H)) := ‹Finite (Group.Abelianization ↑H)›
  -- Helper (b) rearranged: degree-1 restriction on `ℚ/ℤ` is `O_H⁻¹ ∘ (·∘π) ∘ O_G`.
  have hb : (res (QZMod (G := G)) H 1).hom
      = (hOneQModZIsoHom H).toLinearEquiv.symm.toLinearMap ∘ₗ
          LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (piLinear G H) ∘ₗ
            (hOneQModZIsoHom G).toLinearEquiv.toLinearMap := by
    have key := res_hOne_eq_precomp_incl G H
    rw [← key]
    change (res (QZMod (G := G)) H 1).hom
        = ((hOneQModZIsoHom H).toLinearEquiv.symm.toLinearMap ∘ₗ
            (hOneQModZIsoHom H).toLinearEquiv.toLinearMap) ∘ₗ (res (QZMod (G := G)) H 1).hom
    rw [LinearEquiv.symm_comp, LinearMap.id_comp]
  -- Restriction dual in normal form (all pure `CharacterModule.dual` legs).
  -- The degree-2 restriction as one big well-typed composite (no `dual` wrapper,
  -- so the `groupCohomology (Rep.res …)` vs `groupCohomology (Rep.trivial …)` defeq is
  -- absorbed at the statement `=` exactly as in `res_hTwo_eq_conj_hOne`).
  have hcomp : (res (Rep.trivial ℤ G ℤ) H 2).hom
      = (hTwoZIsoHOneQModZ H).toLinearEquiv.symm.toLinearMap ∘ₗ
          (hOneQModZIsoHom H).toLinearEquiv.symm.toLinearMap ∘ₗ
            LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (piLinear G H) ∘ₗ
              (hOneQModZIsoHom G).toLinearEquiv.toLinearMap ∘ₗ
                (hTwoZIsoHOneQModZ G).toLinearEquiv.toLinearMap := by
    rw [res_hTwo_eq_conj_hOne G H, hb]
    simp only [LinearMap.comp_assoc]
  -- Split the dual of the big composite into its five legs.  Stated on `BIG`
  -- directly (fresh `groupCohomology`-typed elaboration), so `dual_comp` fires;
  -- transported onto `resᵛ` via `hcomp`.
  have hsplit : CharacterModule.dual
        ((hTwoZIsoHOneQModZ ↑H).toLinearEquiv.symm.toLinearMap ∘ₗ
          (hOneQModZIsoHom ↑H).toLinearEquiv.symm.toLinearMap ∘ₗ
            LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (piLinear G H) ∘ₗ
              (hOneQModZIsoHom G).toLinearEquiv.toLinearMap ∘ₗ
                (hTwoZIsoHOneQModZ G).toLinearEquiv.toLinearMap)
      = CharacterModule.dual (hTwoZIsoHOneQModZ G).toLinearEquiv.toLinearMap ∘ₗ
          CharacterModule.dual (hOneQModZIsoHom G).toLinearEquiv.toLinearMap ∘ₗ
            CharacterModule.dual
                (LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (piLinear G H)) ∘ₗ
              CharacterModule.dual (hOneQModZIsoHom H).toLinearEquiv.symm.toLinearMap ∘ₗ
                CharacterModule.dual (hTwoZIsoHOneQModZ H).toLinearEquiv.symm.toLinearMap := by
    simp only [CharacterModule.dual_comp, LinearMap.comp_assoc]
  have hresN : CharacterModule.dual (res (Rep.trivial ℤ G ℤ) H 2).hom
      = CharacterModule.dual (hTwoZIsoHOneQModZ G).toLinearEquiv.toLinearMap ∘ₗ
          CharacterModule.dual (hOneQModZIsoHom G).toLinearEquiv.toLinearMap ∘ₗ
            CharacterModule.dual
                (LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (piLinear G H)) ∘ₗ
              CharacterModule.dual (hOneQModZIsoHom H).toLinearEquiv.symm.toLinearMap ∘ₗ
                CharacterModule.dual (hTwoZIsoHOneQModZ H).toLinearEquiv.symm.toLinearMap := by
    rw [hcomp]; exact hsplit
  rw [resDual_def]
  rw [hresN]
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply]
  erw [hTwoZDualIsoAbelianization_symm_apply_eq H x, hTwoZDualIsoAbelianization_apply_eq G]
  rw [LinearEquiv.symm_apply_eq]
  apply CharacterModule.ext
  intro χ
  rw [← CharacterModule.dual_comp, ← CharacterModule.dual_comp, ← CharacterModule.dual_comp,
      ← CharacterModule.dual_comp]
  have htriso : ∀ {X Y Z : ModuleCat.{0} ℤ} (A : X ≅ Y) (B : Y ≅ Z) (w : X),
      (A ≪≫ B).toLinearEquiv w = B.toLinearEquiv (A.toLinearEquiv w) := by
    intro X Y Z A B w
    simp only [CategoryTheory.Iso.toLinearEquiv_apply, CategoryTheory.Iso.trans_hom,
      ModuleCat.comp_apply]
  have htriso_symm : ∀ {X Y Z : ModuleCat.{0} ℤ} (A : X ≅ Y) (B : Y ≅ Z) (w : Z),
      (A ≪≫ B).toLinearEquiv.symm w = A.toLinearEquiv.symm (B.toLinearEquiv.symm w) := by
    intro X Y Z A B w
    apply (A ≪≫ B).toLinearEquiv.injective
    rw [LinearEquiv.apply_symm_apply, htriso, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  rw [CharacterModule.dual_apply, CharacterModule.dual_apply]; erw [CharacterModule.dual_apply]
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  simp only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_trans_apply, htriso_symm, characterModuleReflexive_apply]
  rw [characterModuleReflexive_apply, LinearEquiv.trans_apply, homToChar_apply]
  -- Restate the tainted (defeq) composite with a fresh, `groupCohomology`-typed
  -- copy so the `∘ₗ`/`apply_symm_apply` simp lemmas can fire.
  change qModAddCircleEquiv
      (((hTwoZIsoHOneQModZ ↑H ≪≫ hOneQModZIsoHom ↑H).toLinearEquiv
          ((hTwoZIsoHOneQModZ ↑H).toLinearEquiv.symm
            ((hOneQModZIsoHom ↑H).toLinearEquiv.symm
              (LinearMap.lcomp ℤ (ℚ ⧸ Submodule.span ℤ {(1 : ℚ)}) (piLinear G H)
                ((hOneQModZIsoHom G).toLinearEquiv
                  ((hTwoZIsoHOneQModZ G).toLinearEquiv
                    ((hTwoZIsoHOneQModZ G).toLinearEquiv.symm
                      ((hOneQModZIsoHom G).toLinearEquiv.symm ((homToChar G).symm χ)))))))))
        x) = χ (piLinear G H x)
  rw [htriso]
  simp only [LinearEquiv.apply_symm_apply, LinearMap.lcomp_apply]
  rw [homToChar_symm_apply, LinearEquiv.apply_symm_apply]

end Transfer

section Norm

variable (H : Subgroup G) [H.Normal] [Finite (G ⧸ H)]

/-- The conjugation automorphism of `Hᵃᵇ` induced by `σ : G` (for `H ◁ G`),
`x[H,H] ↦ σ x σ⁻¹ [H,H]`.  On `Hᵃᵇ` this depends only on the coset `σ H`
(conjugation by an element of `H` is inner, hence trivial on the abelianization),
so it descends to an action of `G/H` used to form the norm. -/
-- blueprint.tex foundations:transfer (normal case), foundations:cor-res
noncomputable def abConj (σ : G) : Group.Abelianization H →* Group.Abelianization H :=
  Group.Abelianization.map (MulAut.conjNormal σ : H ≃* H).toMonoidHom

attribute [local instance] Fintype.ofFinite in
/-- **The norm `N_{G/H}` on `Hᵃᵇ`** (blueprint `foundations:transfer`, normal
case): the finite product over `G/H` of the conjugation automorphisms `σ_*`
(`abConj`), taking one representative `σ = q.out` per coset.  This is the
abelianization-level shadow of `quotNorm` (`foundations:cor-res`,
`foundations-9-3`); it is dual to `res ∘ cor = N_{G/H}`. -/
-- blueprint.tex foundations:transfer (normal case), foundations:cor-res (Cor. 1.21)
noncomputable def abNorm : Group.Abelianization H →* Group.Abelianization H :=
  ∏ q : G ⧸ H, abConj G H q.out

omit [Finite G] [H.Normal] [Finite (G ⧸ H)] in
/-- Conjugation is trivial on the abelianization: `of (a * b * a⁻¹) = of b`. -/
private theorem of_conj_eq (a b : H) :
    Group.Abelianization.of (a * b * a⁻¹) = Group.Abelianization.of b := by
  rw [map_mul, map_mul, map_inv, mul_comm (Group.Abelianization.of a), mul_assoc,
    mul_inv_cancel, mul_one]

omit [Finite G] [Finite (G ⧸ H)] in
/-- `abConj σ` on a generator: `abConj σ (of x) = of (σ x σ⁻¹)`. -/
private theorem abConj_of (σ : G) (x : H) :
    abConj G H σ (Group.Abelianization.of x) = Group.Abelianization.of (MulAut.conjNormal σ x) :=
  rfl

omit [Finite G] [Finite (G ⧸ H)] in
/-- `abConj σ` on generators depends only on the coset `σ H` (conjugation by an
element of `H` is inner, hence trivial on `Hᵃᵇ`). -/
private theorem abConj_of_coset {σ σ' : G} (hσ : (σ : G ⧸ H) = σ') (x : H) :
    abConj G H σ (Group.Abelianization.of x) = abConj G H σ' (Group.Abelianization.of x) := by
  have hmem : σ⁻¹ * σ' ∈ H := QuotientGroup.eq.mp hσ
  have hσ' : σ' = σ * ((⟨σ⁻¹ * σ', hmem⟩ : H) : G) := by
    group
  rw [abConj_of, abConj_of, hσ', map_mul, MulAut.mul_apply, ← abConj_of, ← abConj_of]
  congr 1
  rw [MulAut.conjNormal_val, MulAut.conj_apply, of_conj_eq]

omit [Finite G] [Finite (G ⧸ H)] in
/-- Left multiplication by an element of the normal subgroup `H` fixes every
coset in `G ⧸ H`. -/
private theorem smul_quotient_of_mem (h₀ : H) (q : G ⧸ H) : (↑h₀ : G) • q = q := by
  induction q using QuotientGroup.induction_on with
  | _ x =>
    rw [MulAction.Quotient.smul_coe]
    refine QuotientGroup.eq.mpr ?_
    have hconj := ‹H.Normal›.conj_mem ((↑h₀ : G)⁻¹) (H.inv_mem h₀.property) x⁻¹
    simpa [mul_inv_rev, mul_assoc] using hconj

omit [Finite G] in
attribute [local instance] Fintype.ofFinite in
/-- **`foundations:transfer` (normal case).**  For `H ◁ G` the composite
`Hᵃᵇ → Gᵃᵇ → Hᵃᵇ` — inclusion `Group.Abelianization.map H.subtype` followed by the
transfer `Ver` — is the norm `N_{G/H}` (`abNorm`).  This is dual to
`res ∘ cor = N_{G/H}` (`res_comp_cor`, `foundations:cor-res`).

Proof: choose the default left transversal `T`.  By `MonoidHom.transfer_def`,
`Ver (of ↑h) = transfer of ↑h = ∏_{q} of (c_q⁻¹ · h · c_q)` where `c_q` is the
representative of `q`; each factor is `abConj c_q⁻¹ (of h)`.  Since `h ∈ H` is
normal it fixes every coset, so the transfer permutation is trivial.  Reindexing
by `q ↦ q⁻¹` (coset inversion) and using that `abConj` depends only on the coset
identifies the product with `∏_q abConj q.out (of h) = abNorm (of h)`. -/
-- blueprint.tex foundations:transfer (normal case)
theorem transfer_comp_inclusion_eq_norm [H.FiniteIndex] :
    (Ver G H).comp (Group.Abelianization.map H.subtype) = abNorm G H := by
  apply Group.Abelianization.hom_ext
  ext h
  simp only [MonoidHom.comp_apply]
  set T : (H : Subgroup G).LeftTransversal := default with hT
  rw [Group.Abelianization.map_of, Subgroup.subtype_apply, Ver, Group.Abelianization.lift_apply_of,
      MonoidHom.transfer_def Group.Abelianization.of T,
      abNorm, MonoidHom.finsetProd_apply]
  unfold Subgroup.leftTransversals.diff
  simp only []
  -- Compute the shifted transversal representative for an element of `H`.
  have hβ : ∀ q : G ⧸ H,
      (((↑h : G) • T).property.leftQuotientEquiv q : G)
        = (↑h : G) * (T.property.leftQuotientEquiv q : G) := by
    intro q
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, ← Subgroup.coe_inv,
        smul_quotient_of_mem, smul_eq_mul]
  -- Rewrite each transfer factor as `abConj c_q⁻¹ (of h)`.
  trans (∏ q : G ⧸ H, abConj G H ((T.property.leftQuotientEquiv q : G)⁻¹) (Group.Abelianization.of
      h))
  · refine Finset.prod_congr (by ext a; simp) fun q _ => ?_
    rw [abConj_of]
    congr 1
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, Subgroup.coe_mk, hβ q, inv_inv]
    group
  -- Reindex by coset inversion and match with the norm.
  rw [← Equiv.prod_comp (Equiv.inv (G ⧸ H))
        (fun q => abConj G H q.out (Group.Abelianization.of h))]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp only [Equiv.inv_apply]
  refine abConj_of_coset G H ?_ h
  have hcoe : ((T.property.leftQuotientEquiv q : G) : G ⧸ H) = q :=
    T.property.quotientGroupMk_leftQuotientEquiv q
  rw [QuotientGroup.mk_inv, hcoe]
  exact (QuotientGroup.out_eq' q⁻¹).symm

end Norm

end TateCohomology
