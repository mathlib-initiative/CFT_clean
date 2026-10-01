/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ClassFormations.RestrictedDeflationNeg
import CFT.ClassFormations.RestrictedDeflationZero
import CFT.ClassFormations.RestrictedNormSnake
import CFT.ProfiniteCohomology.NormSnakeDeflation
import CFT.Foundations.NormKernelChangeOfGroup

/-!
# Restricted objectwise norm tying square (V → U), coinvariants coefficient-norm leg

This module builds the restricted-layer analogue of the whole-layer norm tying
square of `CFT/ProfiniteCohomology/NormSnakeDeflation.lean` (objectwise
`CFT.ProfiniteCohomology.normCoinvariantsToInvariants_comp_invariantsInclToFixed`),
for the change of group `G/V → (G/V)/Q` with `Q := quotOfQuot V U = U/V`.

## Corrected shape of the deliverable (reconciliation — READ THIS)

The parent phrasing ("couple `restrictedNormTransition` with
`restrictedInvariantsTransition` across V→U") and the first correction
("identify `fixedRep subrep_V Q` with `subrepUD`") are **both unfaithful**, for
the *same* reason, documented already in the header of
`RestrictedDeflationNeg.lean`:

> the coefficient norm here is `coeffNorm B Q : (B)_Q ⟶ B^Q`, *not* the plain
> norm transition. It must be corestricted to land in the pulled-back submodule
> `S_U_down ⊆ (B^Q).V` … *rather than in* `fixedRep(subrep_V, Q)` (all
> `Q`-invariants of `S_V`).

Concretely `fixedRep subrep_V Q` (the `Q`-invariants of `S_V`) and `subrepUD`
(the residual cut out by `S_U_down = S_U.comap …`) are **not isomorphic** in
general: `S_V` and `S_U` are independent submodules tied only by the
norm-transition compatibility `S_V.map (layerNormTransition h) ≤ S_U`.  So the
faithful restricted tying square is *not* the profinite lemma instantiated at
`(subrep_V, Q)` (whose intermediate rep is `fixedRep subrep_V Q`), and it is
*not* a re-export via a bogus coefficient iso.  Its interior/left-vertical leg is
the genuine coefficient **norm** `restrictedCoeffNormLE` (into `subrepUD`), and
its right leg is the invariants-level corestriction of the same norm into
`(subrepUD)^{(G/V)/Q}`.

The commuting square is therefore, objectwise:

    (subrep_V)_{G/V}   --N_{G/V}-->   (subrep_V)^{G/V}
        │ restrictedH0CoeffNorm            │ (right leg into subrepUD^{(G/V)/Q})
        ▼                                  ▼
    (subrepUD)_{(G/V)/Q} --N_{(G/V)/Q}--> (subrepUD)^{(G/V)/Q}

where the horizontals are the tying norms
`CFT.ProfiniteCohomology.normCoinvariantsToInvariants`, the left vertical is
`restrictedH0CoeffNorm` (below, the coinvariants image of the restricted
coefficient norm `restrictedCoeffNormLE`), and the right vertical is the
invariants-level corestriction of the coefficient norm into `subrepUD`.

## Why the categorical `cokernel.map`/`kernel.map` total-right-leg route is impossible (the `|Q|`
obstruction — DO NOT RE-ATTEMPT)

The whole-layer naturality `CFT.ProfiniteCohomology.normSESδ_deflation_naturality`
is assembled from the objectwise tying square
`normCoinvariantsToInvariants_comp_invariantsInclToFixed`, whose *right* vertical
leg is the plain identity inclusion `invariantsInclToFixed : A^G → (A^U)^{G/U}`
(the norm is carried entirely by the *left* leg `h0CoeffNorm`), and the square
commutes because `N_G = N_{G/U} ∘ N_U` on underlying vectors.  The two outer legs
of `normSESδ` naturality are then literally the `kernel.map` / `cokernel.map` of
that single square.

The naive restricted analogue would take the same shape:

    (subrep_V)_{G/V}   --N_{G/V}-->   (subrep_V)^{G/V}
        │ restrictedH0CoeffNorm            │ RIGHT LEG (?)
        ▼                                  ▼
    (subrepUD)_{(G/V)/Q} --N_{(G/V)/Q}--> (subrepUD)^{(G/V)/Q}

and try to run a single `SnakeInput.Hom` with the outer legs the categorical
`kernel.map` / `cokernel.map` of this square.  **This route is impossible over a
general `CommRing`, for two independent reasons; both must be respected.**

1. **Identity right leg does not type / is not well defined.**  The whole-layer
   right leg is the identity inclusion `A^G ↪ (A^U)^{G/U}`, well defined because
   `A^G ⊆ A^U`.  Its restricted analogue would send a `(G/V)`-invariant
   `t ∈ S_V` to the *same* `A^V`-vector `t`, now required to lie in
   `S_U_down = S_U.comap (infTransCoeffLinearEquiv …)`.  But `S_V` and `S_U` are
   **independent** submodules, tied only by the one-directional norm-transition
   compatibility `hcompat : S_V.map (layerNormTransition h) ≤ S_U`.  A generic
   `(G/V)`-invariant `t ∈ S_V` need not lie in `S_U_down`, so the identity
   inclusion `(subrep_V)^{G/V} → (subrepUD)^{(G/V)/Q}` is *not* a well-defined
   map.  (This is the same `fixedRep subrep_V Q ≇ subrepUD` failure recorded in
   the reconciliation section above, now at the invariants level.)

2. **The coefficient-norm right leg is off by `|Q| = [U:V]`.**  The only
   canonical well-defined map `(subrep_V)^{G/V} → (subrepUD)^{(G/V)/Q}` is the
   invariants-level corestriction of the coefficient norm `N_Q` (`= N_{U/V}`,
   `restrictedCoeffNormLE` at the invariants level): it lands in `S_U_down` by
   `restrictedCoeffNormPre_mem_SUdown` + `hcompat`.  With this right leg the
   objectwise square is **false**.  On a generator `⟦x⟧`:
     * RHS `= N_{(G/V)/Q}(restrictedH0CoeffNorm ⟦x⟧) = N_{(G/V)/Q}(⟦N_Q x⟧)`,
       whose underlying `A`-vector is `N_{(G/V)/Q}(N_Q x) = N_{G/V} x` — with **no**
       `|Q|` factor, because `layerNorm`/`normTransition`/`Representation.norm`
       here are *transversal / quotient-group* sums (one term per coset), and
       `N_{G/U} ∘ N_{U/V} = N_{G/V}` holds exactly (`layerNorm_comp_normTransition`,
       `normEndo_quotOfQuot_coe`).
     * LHS `= (right leg)(N_{G/V} ⟦x⟧)`, i.e. `N_Q` applied to the underlying
       vector `N_{G/V} x`.  But `N_{G/V} x` is `(G/V)`-invariant, hence in
       particular `Q`-invariant, so `N_Q (N_{G/V} x) = ∑_{s ∈ Q} s·(N_{G/V} x)
       = |Q| · N_{G/V} x`.
   Thus LHS `= |Q| · N_{G/V} x` while RHS `= N_{G/V} x`: the square is off by the
   index `|Q| = [U:V]`, which is a genuine non-invertible scalar over a general
   `CommRing` (the blueprint does **not** assume `|Q|` invertible here — checked).

Because of 1–2, there is **no single objectwise tying square whose
`kernel.map`/`cokernel.map` are the two deflation legs**.  The faithful
deflation legs must instead be built via the submodule kernel/cokernel
*presentations* — exactly as they already are:

* **cokernel/Ĥ⁰ leg:** `restrictedTateZeroSubTransition` (RestrictedDeflationZero.lean),
  the `Submodule.mapQ` of `restrictedInvariantsTransition` along
  `restrictedNormSubmodule_le_comap`.  Note this uses `restrictedInvariantsTransition`
  (which lands in `subrep_U^{G/U}`, the *honest* layer object), **not** a
  coefficient-norm corestriction into `subrepUD`.
* **kernel/Ĥ⁻¹ leg:** `restrictedH0CoeffNormNormKer` (this file), the `LinearMap.restrict`
  of the coinvariants coefficient-norm leg `restrictedH0CoeffNorm` to the norm
  kernels, well-defined by `restrictedH0CoeffNorm_mapsTo_normKer`.

The coherence tying these two presentation-level legs — the restricted analogue
of the `kernel.map`/`cokernel.map` compatibility packaged in
`normSESδ_deflation_naturality` — therefore cannot be re-exported from the
general `normSESδ_deflation_naturality` (which presupposes the objectwise square)
and must be established directly against the presentations.  See the task-graph
notes for the current status of that coherence.

## Contents

* `restrictedH0CoeffNorm` — the left/interior vertical leg of the square: the
  restricted-layer analogue of `CFT.ProfiniteCohomology.h0CoeffNorm`, i.e. the
  coinvariants image of the restricted coefficient norm `restrictedCoeffNormLE`,
  composed with the coinvariants-of-coinvariants identification `coinvDoubleIso`.
  Sends `⟦x⟧ ∈ (subrep_V)_{G/V}` to the class of `N_Q x ∈ S_U_down` in
  `(subrepUD)_{(G/V)/Q}`.

The right vertical leg into `(subrepUD)^{(G/V)/Q}` and a single commuting
objectwise square are **not** available in the naive form: as documented in the
`|Q|` obstruction section above, the identity right leg is not well defined and
the coefficient-norm right leg makes the square off by `|Q| = [U:V]`.  The
faithful Ĥ⁰/Ĥ⁻¹ deflation legs are therefore the submodule presentations
`restrictedTateZeroSubTransition` (cokernel) and `restrictedH0CoeffNormNormKer`
(kernel), and the coherence tying them is stated against those presentations
(status tracked in the task graph).
-/

universe u

open CategoryTheory Representation CFT.ProfiniteCohomology CFT.Foundations

namespace CFT.ClassFormations

/-- `Fintype` from `Finite`, as the file-level `Fintype.ofFinite` of the source did: the
finite-group norms (`Representation.norm`) in the statements below need it. -/
private noncomputable local instance instFintypeOfFiniteRestrictedNormSnakeDeflation (α : Type*)
    [Finite α] : Fintype α :=
  Fintype.ofFinite α

/-- Inverse form of `coinvariantsResEquiv_mk`: the change-of-group coinvariants relabel sends
the class of `x` back to the class of `x`. -/
private lemma coinvariantsResEquiv_symm_mk {k : Type u} [CommRing k] {H₁ H₂ : Type u} [Group H₁]
    [Group H₂] [Finite H₁] [Finite H₂] (e : H₂ ≃* H₁) (B : Rep k H₁) (x : B.V) :
    (coinvariantsResEquiv e B).symm (Representation.Coinvariants.mk B.ρ x)
      = Representation.Coinvariants.mk (Rep.res e.toMonoidHom B).ρ x :=
  (LinearEquiv.symm_apply_eq _).2 (coinvariantsResEquiv_mk e B x).symm

section RestrictedNormSnake

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)]
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup)) (SU : Submodule k
      (Rep.quotientToInvariants A U.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)

include hcompat in
/-- **The interior/left-vertical leg of the restricted tying square**
(`\label{profinite-cohom:deflation}`, restricted analogue of
`CFT.ProfiniteCohomology.h0CoeffNorm`): the restricted-layer coefficient-norm
deflation `(subrep_V)_{G/V} ⟶ (subrepUD)_{(G/V)/Q}`.  It is the coinvariants
image of the restricted coefficient norm `restrictedCoeffNormLE`
(`(subrep_V)_Q ⟶ subrepUD`), precomposed with the coinvariants-of-coinvariants
identification `coinvDoubleIso` (`(subrep_V)_{G/V} ≅ ((subrep_V)_Q)_{(G/V)/Q}`).
Unlike the whole-layer `h0CoeffNorm`, the coefficient norm lands in `subrepUD`
(the residual cut out by `S_U_down`), not in `fixedRep subrep_V Q`. -/
noncomputable def restrictedH0CoeffNorm :
    (Rep.coinvariantsFunctor k (G ⧸ V.toSubgroup)).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV) ⟶
      (Rep.coinvariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).obj
        (subrepUD h SU hU) :=
  (coinvDoubleIso (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
      (quotOfQuot V.toSubgroup U.toSubgroup)).hom
    ≫ (Rep.coinvariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (restrictedCoeffNormLE h SV SU hV hU hcompat)

attribute [implicit_reducible] restrictedH0CoeffNorm

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Value of `restrictedH0CoeffNorm` on a coinvariants generator.**  Restricted
analogue of `CFT.ProfiniteCohomology.h0CoeffNorm_apply_mk`: on the class of
`x : (subrep_V).V` it is the class of the restricted coefficient norm
`restrictedCoeffNormLE` evaluated at the `Q`-coinvariants class of `x`. -/
-- blueprint.tex profinite-cohom:deflation (H₀ coefficient-norm map, restricted layer)
lemma restrictedH0CoeffNorm_apply_mk
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    (restrictedH0CoeffNorm h SV SU hV hU hcompat).hom
        (Representation.Coinvariants.mk
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ x)
      = Representation.Coinvariants.mk (subrepUD h SU hU).ρ
          ((restrictedCoeffNormLE h SV SU hV hU hcompat).hom
            (Representation.Coinvariants.mk
              ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ.comp
                (quotOfQuot V.toSubgroup U.toSubgroup).subtype) x)) := by
  change (Representation.Coinvariants.map _ _ (restrictedCoeffNormLE h SV SU hV hU hcompat).hom)
      ((coinvDoubleIso (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
        (quotOfQuot V.toSubgroup U.toSubgroup)).hom
        (Representation.Coinvariants.mk
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ x)) = _
  rw [coinvDoubleIso_hom_apply_mk, Representation.Coinvariants.map_mk]

/-- **Norm transitivity through a single quotient on underlying vectors.**  For a
finite group `H`, a finite-index normal subgroup `P ≤ H` and `x : A'.V`, the
composite `N_{H/P} ∘ N_P` (outer layer norm of the coefficient norm) equals the
full-group norm `N_H` on underlying `A'`-vectors, i.e.
`N_{H/P}(normToInvariants A' P x) = N_H x`.  This is the equation form (valid for
all `x`, no kernel hypothesis) of the factorisation underlying
`CFT.ProfiniteCohomology.normToInvariants_mem_normKer`. -/
-- blueprint.tex profinite-cohom:deflation (N_{H/P} ∘ N_P = N_H on underlying vectors)
private lemma norm_normToInvariants_coe {H : Type u} [Group H] [Finite H]
    (A' : Rep k H) (P : Subgroup H) [P.Normal] [Finite ↥P] [Finite (H ⧸ P)] (x : A'.V) :
    ((Representation.norm (Rep.quotientToInvariants A' P).ρ (normToInvariants A' P x)
        : (Rep.quotientToInvariants A' P).V) : A'.V)
      = Representation.norm A'.ρ x := by
  classical
  rw [Representation.norm, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum,
    Representation.norm, LinearMap.sum_apply]
  rw [← Fintype.sum_fiberwise (QuotientGroup.mk : H → H ⧸ P) (fun g => A'.ρ g x)]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
  rw [fixedRep_rho_coe, normToInvariants_coe, normEndo_apply, map_sum]
  refine Fintype.sum_bijective
    (fun τ : P => (⟨g₀ * (τ : H), by
      show ((g₀ * (τ : H) : H) : H ⧸ P) = (g₀ : H ⧸ P)
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 τ.2, mul_one]⟩ :
        {h : H // (QuotientGroup.mk h : H ⧸ P) = QuotientGroup.mk g₀}))
    ?_ (fun τ => A'.ρ g₀ (A'.ρ (τ : H) x))
    (fun h => A'.ρ (h : H) x) (fun τ => ?_)
  · constructor
    · intro τ σ hτσ
      have : g₀ * (τ : H) = g₀ * (σ : H) := congrArg Subtype.val hτσ
      exact Subtype.ext (mul_left_cancel this)
    · rintro ⟨hh, hhh⟩
      refine ⟨⟨g₀⁻¹ * hh, ?_⟩, ?_⟩
      · exact QuotientGroup.eq.1 hhh.symm
      · exact Subtype.ext (by simp)
  · simp only [← Module.End.mul_apply, ← map_mul]

omit [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] [Finite (G ⧸ V.toSubgroup)] in
/-- Underlying-vector value of the `subrepUD`-norm (specialisation of
`norm_subrepresentation_coe`). -/
lemma subrepUD_norm_coe (y : (subrepUD h SU hU).V) :
    ((Representation.norm (subrepUD h SU hU).ρ y).1
        : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)).V)
      = Representation.norm (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup)).ρ y.1 :=
  norm_subrepresentation_coe (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup)) (SUdown h SU) (SUdown_invariant h SU hU) y

include hcompat in
/-- **Well-definedness of the restricted norm-kernel (Ĥ⁻¹) deflation** (the crux,
faithful — no `|Q|`-invertibility hypothesis).  The interior/left leg
`restrictedH0CoeffNorm` carries the norm kernel
`ker(N_{G/V} : (subrep_V)_{G/V} → (subrep_V)^{G/V})` into the norm kernel
`ker(N_{(G/V)/Q} : (subrepUD)_{(G/V)/Q} → (subrepUD)^{(G/V)/Q})`.

On a class `⟦x⟧` the underlying `A`-vector of
`N_{(G/V)/Q}(restrictedH0CoeffNorm ⟦x⟧)` is `N_{(G/V)/Q}(N_Q x) = N_{G/V} x`
(via `restrictedCoeffNormLE_coe` = `N_Q x` on underlying vectors, then
`layerNorm_comp_normTransition` + `normEndo_quotOfQuot_coe`), which is exactly the
underlying `A`-vector of `N_{G/V} ⟦x⟧`; hence if the latter vanishes so does the
former.  Mirror, on the kernel side, of `restrictedNormSubmodule_le_comap`
(the cokernel side). -/
-- blueprint.tex cf:tate-les-lc (degree-(-1) modified deflation, norm-kernel side)
-- blueprint.tex profinite-cohom:deflation (clause (iii): deg -1 kernel side)
-- Length (≈ 45 lines): necessary — the content is two lines (`N_{(G/V)/Q} ∘ N_Q = N_{G/V}`,
-- `norm_normToInvariants_coe`, and the source kernel hypothesis); the rest peels the coercion
-- chain `invariants → subrepUD.V → (B^Q).V → B.V`, one `Subtype.ext` per layer. That chain is
-- the construction (`subrepUD` is a subrepresentation of a quotient-invariants rep), not the
-- strategy; no general lemma beyond `norm_subrepresentation_coe` (already used) applies.
theorem restrictedH0CoeffNorm_mapsTo_normKer :
    ∀ z ∈ LinearMap.ker (normCoinvariantsToInvariants
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom,
      (restrictedH0CoeffNorm h SV SU hV hU hcompat).hom z
        ∈ LinearMap.ker (normCoinvariantsToInvariants (subrepUD h SU hU : Rep k ((G ⧸ V.toSubgroup)
            ⧸ quotOfQuot V.toSubgroup U.toSubgroup))).hom := by
  intro z
  induction z using Representation.Coinvariants.induction_on with
  | h x =>
    intro hz
    rw [LinearMap.mem_ker] at hz ⊢
    rw [restrictedH0CoeffNorm_apply_mk]
    -- The underlying `(Rep.quotientToInvariants A V)`-vector of the *source* norm on `⟦x⟧` is
    -- `N_{G/V} x = Representation.norm (Rep.quotientToInvariants A V).ρ x`, and it vanishes because
    -- `z = ⟦x⟧` lies in the source norm kernel (`hz`).
    have hsrc : Representation.norm (Rep.quotientToInvariants A V.toSubgroup).ρ
        (x.1 : (Rep.quotientToInvariants A V.toSubgroup).V) = 0 := by
      have h2 : Representation.norm (Rep.subrepresentation (Rep.quotientToInvariants A
          V.toSubgroup) SV hV).ρ x
          = 0 := congrArg Subtype.val hz
      have h3 := norm_subrepresentation_coe (Rep.quotientToInvariants A V.toSubgroup) SV hV x
      rw [h2] at h3
      simpa only [ZeroMemClass.coe_zero] using h3.symm
    -- Identify the underlying `B^Q`-vector `y = restrictedCoeffNormLE ⟦x⟧` with the
    -- honest coefficient norm `normToInvariants B Q x` (both are `normEndo B Q x`).
    have hyeq : (((restrictedCoeffNormLE h SV SU hV hU hcompat).hom
            (Representation.Coinvariants.mk _ x)).1
          : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
              (quotOfQuot V.toSubgroup U.toSubgroup)).V)
        = normToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup) (x.1 : (Rep.quotientToInvariants A
                V.toSubgroup).V) := by
      apply Subtype.ext
      rw [normToInvariants_coe, restrictedCoeffNormLE_coe]
    -- Show the target norm value on `⟦x⟧` is zero by injectivity of the coercion
    -- chain `invariants → subrepUD.V → (B^Q).V → B.V`.
    apply Subtype.ext
    change Representation.norm (Rep.subrepresentation (Rep.quotientToInvariants
        (Rep.quotientToInvariants A V.toSubgroup)
        (quotOfQuot V.toSubgroup U.toSubgroup)) (SUdown h SU) (SUdown_invariant h SU hU)).ρ
        ((restrictedCoeffNormLE h SV SU hV hU hcompat).hom
          (Representation.Coinvariants.mk _ x)) = 0
    apply Subtype.ext
    rw [norm_subrepresentation_coe]
    simp only [ZeroMemClass.coe_zero]
    rw [hyeq]
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero]
    exact (norm_normToInvariants_coe (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup) (x.1 : (Rep.quotientToInvariants A
          V.toSubgroup).V)).trans hsrc

include hcompat in
/-- **The restricted Ĥ⁻¹ / norm-kernel deflation map**
`ker(N_{G/V} on (subrep_V)_{G/V}) ⟶ ker(N_{(G/V)/Q} on (subrepUD)_{(G/V)/Q})`:
the restriction of `restrictedH0CoeffNorm` to the norm kernels, well-defined by
`restrictedH0CoeffNorm_mapsTo_normKer`.  Kernel-side dual of the cokernel-side
`restrictedTateZeroSubTransition` (which is the `mapQ` of
`restrictedInvariantsTransition`); here we take the `restrict` of the coinvariants
coefficient-norm leg `restrictedH0CoeffNorm`. -/
-- blueprint.tex cf:tate-les-lc (degree-(-1) modified deflation, norm-kernel side)
noncomputable def restrictedH0CoeffNormNormKer :
    ModuleCat.of k (LinearMap.ker (normCoinvariantsToInvariants
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom) ⟶
      ModuleCat.of k (LinearMap.ker (normCoinvariantsToInvariants (subrepUD h SU hU : Rep k ((G ⧸
          V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))).hom) :=
  ModuleCat.ofHom <| LinearMap.restrict
    (restrictedH0CoeffNorm h SV SU hV hU hcompat).hom
    (restrictedH0CoeffNorm_mapsTo_normKer h SV SU hV hU hcompat)

attribute [implicit_reducible] restrictedH0CoeffNormNormKer

/-- The underlying coinvariants class of the norm-kernel leg `restrictedH0CoeffNormNormKer`
is the coinvariants coefficient-norm leg `restrictedH0CoeffNorm` (the map is a
`LinearMap.restrict`). -/
lemma restrictedH0CoeffNormNormKer_hom_apply_coe
    (w : LinearMap.ker (normCoinvariantsToInvariants
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom) :
    (((restrictedH0CoeffNormNormKer h SV SU hV hU hcompat).hom w :
        LinearMap.ker (normCoinvariantsToInvariants (subrepUD h SU hU : Rep k ((G ⧸
          V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))).hom) : _)
      = (restrictedH0CoeffNorm h SV SU hV hU hcompat).hom w :=
  rfl

/-!
### Kernel-level change-of-group conjugation iso `ker N_{subrepUD} ≅ ker N_{subrep_U}`

The norm-kernel leg `restrictedH0CoeffNormNormKer` lands in `subrepUD` (the
`(G/V)/Q` residual picture), not in the honest layer object
`subrep_U := Rep.subrepresentation (Rep.quotientToInvariants A U) S_U`.  To state faithful self /
composition laws for the kernel leg (see the dedicated sibling
`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-1-1-1-2`) one must first
identify these two norm kernels.  This is a *change-of-group* identification: the
underlying reps live over the isomorphic finite groups `(G/V)/Q` and `G/U`, the
iso being `QuotientGroup.quotientQuotientEquivQuotient V U h`.

We assemble it in two steps:

1. the general, reusable change-of-group norm-kernel equiv
   `CFT.Foundations.normKerResEquiv`, instantiated at `B := subrepUD h SU hU` and
   `e := (QuotientGroup.quotientQuotientEquivQuotient V U h).symm : (G/U) ≃* (G/V)/Q`, gives
   `ker N_{Rep.res e.toMonoidHom subrepUD} ≃ ker N_{subrepUD}` — whose `.symm`
   sends `ker N_{subrepUD}` to the norm kernel of the *relabelled* rep
   `Rep.res e.toMonoidHom subrepUD` (a `Rep k (G/U)`);
2. the same-group norm-kernel iso `CFT.Foundations.normKerIsoEquiv` induced by the
   coefficient rep iso `restrictedInfTransCoeffIso h SU hU :
   Rep.res e.toMonoidHom subrepUD ≅ subrep_U`, giving
   `ker N_{Rep.res e.toMonoidHom subrepUD} ≃ ker N_{subrep_U}`.

Composing yields `ker N_{subrepUD} ≃ ker N_{subrep_U}`. -/

-- the finite layer `G/U` (open normal `U` in compact `G`), needed for the
-- change-of-group norm-kernel equiv `normKerResEquiv` over `H₂ = G/U`.
noncomputable instance instFintypeQuotU : Fintype (G ⧸ U.toSubgroup) :=
  Fintype.ofFinite _

/-- **The kernel-level change-of-group conjugation iso**
`ker(N_{(G/V)/Q} on (subrepUD)_{(G/V)/Q}) ≅ ker(N_{G/U} on (subrep_U)_{G/U})`,
obtained by composing the general change-of-group norm-kernel equiv
`normKerResEquiv` (at `B := subrepUD`, `e := (QuotientGroup.quotientQuotientEquivQuotient V U
h).symm`) with the
same-group norm-kernel iso induced by the coefficient rep iso
`restrictedInfTransCoeffIso` (`Rep.res e.toMonoidHom subrepUD ≅ subrep_U`).  This
is the identification the kernel-leg self/composition laws conjugate by. -/
-- blueprint.tex profinite-cohom:deflation (i) (kernel-leg change-of-group conjugation into
-- subrep_U)
noncomputable def restrictedH0CoeffNormNormKer_changeOfGroupIso :
    LinearMap.ker (normCoinvariantsToInvariants
        (subrepUD h SU hU : Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup
            U.toSubgroup))).hom ≃ₗ[k]
      LinearMap.ker (normCoinvariantsToInvariants
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom :=
  (normKerResEquiv (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
      (toSubgroup_le h)).symm
      (subrepUD h SU hU)).symm.trans
    (normKerIsoEquiv (restrictedInfTransCoeffIso h SU hU))

omit [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] [Finite (G ⧸ V.toSubgroup)] in
/-- **Coherence square (underlying coinvariants vectors) for the kernel-level
change-of-group iso.**  The commuting square that the kernel-leg self/composition
laws rewrite with: the underlying coinvariants class of
`restrictedH0CoeffNormNormKer_changeOfGroupIso h SU hU z` is obtained from the
underlying class of `z` by first relabelling the group
(`coinvariantsResEquiv … .symm`, identity on representatives) and then applying
the coefficient iso on coinvariants (`coinvariantsIsoEquiv (restrictedInfTransCoeffIso …)`,
sending `⟦x⟧ ↦ ⟦restrictedInfTransCoeffLinearEquiv h SU x⟧`).  This is exactly the
intertwining of the two tying norms `normCoinvariantsToInvariants` through the
iso, restricted to the kernels. -/
-- blueprint.tex profinite-cohom:deflation (i) (kernel-leg conjugation coherence square)
lemma restrictedH0CoeffNormNormKer_changeOfGroupIso_val
    (z : LinearMap.ker (normCoinvariantsToInvariants
        (subrepUD h SU hU :
          Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))).hom) :
    ((restrictedH0CoeffNormNormKer_changeOfGroupIso h SU hU z : LinearMap.ker
        (normCoinvariantsToInvariants
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom) : _)
      = coinvariantsIsoEquiv (restrictedInfTransCoeffIso h SU hU)
          ((coinvariantsResEquiv
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup (toSubgroup_le
                  h)).symm
              (subrepUD h SU hU)).symm (z : _)) :=
  rfl

include hcompat in
/-- **Underlying value of the spliced leg `iso ∘ leg` on an arbitrary norm cycle.**
For any `e ∈ ker N_{subrep_V}`, the underlying `(G/U)`-coinvariants class of
`restrictedH0CoeffNormNormKer_changeOfGroupIso (restrictedH0CoeffNormNormKer e)`
is the change-of-group image (`coinvariantsResEquiv.symm` then
`coinvariantsIsoEquiv (restrictedInfTransCoeffIso …)`) of the coinvariants leg
`restrictedH0CoeffNorm` applied to `e`'s underlying class.  Combines the coherence
square `restrictedH0CoeffNormNormKer_changeOfGroupIso_val` with the restrict-value
of `restrictedH0CoeffNormNormKer`. -/
-- blueprint.tex profinite-cohom:deflation (i) (spliced kernel-leg underlying value)
lemma restrictedH0CoeffNormNormKer_changeOfGroupIso_leg_val
    (e : LinearMap.ker (normCoinvariantsToInvariants
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)).hom) :
    ((restrictedH0CoeffNormNormKer_changeOfGroupIso h SU hU
        ((restrictedH0CoeffNormNormKer h SV SU hV hU hcompat).hom e) :
        LinearMap.ker (normCoinvariantsToInvariants
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom) : _)
      = coinvariantsIsoEquiv (restrictedInfTransCoeffIso h SU hU)
          ((coinvariantsResEquiv
              (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup (toSubgroup_le
                  h)).symm
              (subrepUD h SU hU)).symm
            ((restrictedH0CoeffNorm h SV SU hV hU hcompat).hom (e : _))) :=
  rfl

include hcompat in
omit [Finite (G ⧸ V.toSubgroup)] in
/-- **Push of the spliced leg to `mk`-representatives (coinvariants level).**  The
change-of-group image (`coinvariantsResEquiv.symm` then `coinvariantsIsoEquiv`)
of `restrictedH0CoeffNorm ⟦y⟧` is the `(G/U)`-coinvariants class of the
change-of-group coefficient identification `restrictedInfTransCoeffIso.hom` applied
to the restricted coefficient norm `restrictedCoeffNormLE ⟦y⟧_Q`.  Combines
`restrictedH0CoeffNorm_apply_mk`, `coinvariantsResEquiv_mk`,
`coinvariantsIsoEquiv_mk`. -/
-- blueprint.tex profinite-cohom:deflation (i) (spliced kernel-leg on a generator)
lemma restrictedH0CoeffNorm_legPush
    (y : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    coinvariantsIsoEquiv (restrictedInfTransCoeffIso h SU hU)
        ((coinvariantsResEquiv
            (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup (toSubgroup_le
                h)).symm
            (subrepUD h SU hU)).symm
          ((restrictedH0CoeffNorm h SV SU hV hU hcompat).hom
            (Representation.Coinvariants.mk
              (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ y)))
      = Representation.Coinvariants.mk
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).ρ
          ((restrictedInfTransCoeffIso h SU hU).hom.hom
            ((restrictedCoeffNormLE h SV SU hV hU hcompat).hom
              (Representation.Coinvariants.mk _ y))) := by
  rw [restrictedH0CoeffNorm_apply_mk,
    (LinearEquiv.symm_apply_eq _).2 (coinvariantsResEquiv_mk _ _ _).symm,
    coinvariantsIsoEquiv_mk]

include hcompat in
omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Underlying `A`-vector of the change-of-group-conjugated coefficient-norm leg.**
The underlying `A`-vector of
`restrictedInfTransCoeffIso.hom (restrictedCoeffNormLE ⟦x⟧_Q)` is the single layer
norm `N_{U/V} = layerNormTransition h`.  Combines `restrictedInfTransCoeffLinearEquiv_coe`
(the third-iso coefficient identification is the identity on `A`-vectors),
`restrictedCoeffNormLE_coe` and `normEndo_quotOfQuot_coe`. -/
-- blueprint.tex profinite-cohom:deflation (i) (conjugated coefficient-norm leg = N_{U/V})
lemma restrictedH0CoeffNorm_conjLeg_coe
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    ((((restrictedInfTransCoeffIso h SU hU).hom.hom
          ((restrictedCoeffNormLE h SV SU hV hU hcompat).hom
            (Representation.Coinvariants.mk _ x)) : ↥SU)
        : (Rep.quotientToInvariants A U.toSubgroup).V) : A)
      = ((layerNormTransition (A := A) h x.1 : (Rep.quotientToInvariants A U.toSubgroup).V) :
          A) := by
  rw [restrictedInfTransCoeffIso_hom_hom_apply, restrictedInfTransCoeffLinearEquiv_coe]
  exact (congrArg Subtype.val (restrictedCoeffNormLE_coe h SV SU hV hU hcompat x)).trans
    (normEndo_quotOfQuot_coe (A := A) h x.1)

/-!
### Presentation-level Ĥ⁻¹/Ĥ⁰ deflation leg compatibility (kernel-leg ↔ interior norm)

The restricted analogue of the `kernel.map`/`cokernel.map` compatibility that
`CFT.ProfiniteCohomology.normSESδ_deflation_naturality` consumes cannot — as
documented at length in the module header (the `|Q|` obstruction) — be phrased as
a single objectwise tying square whose outer legs are the two deflation maps.
The *honest* content available at the presentation level is the underlying-vector
norm identity `N_{(G/V)/Q}(N_Q x) = N_{G/V} x`, packaged so that the kernel/Ĥ⁻¹
leg `restrictedH0CoeffNorm` followed by the tying norm
`normCoinvariantsToInvariants` lands, on the presentations, at the layer norm
`N_{G/V}` — and, once conjugated by the change-of-group coefficient
identification `restrictedInfTransCoeffIso` (`subrepUD ≅ subrep_U`,
`RestrictedDeflationNeg.lean`), at the honest `subrep_U^{G/U}` picture consumed by
the cokernel-side `restrictedInvariantsTransition` / `restrictedTateZeroSubTransition`.

**Faithfulness note (why we do NOT tie to `restrictedInvariantsTransition`
directly at the same degree).**  The cokernel/Ĥ⁰ right leg
`restrictedInvariantsTransition` is the coefficient norm `N_Q = layerNormTransition`
corestricted to invariants; applied to the `(G/V)`-invariant `N_{G/V} x` it yields
`N_Q(N_{G/V} x) = |Q| · N_{G/V} x` (a `Q`-invariant summed over `Q`), i.e. it is
off by the index `|Q| = [U:V]`, which the blueprint does **not** assume invertible
(the `|Q|` obstruction, point 2).  Hence a same-degree commuting square with
`restrictedInvariantsTransition` as the right leg is **false**, and stating it
would be unfaithful.  The genuine tie between the two presentation legs is the
change-of-group naturality of the *connecting map* `δ` — i.e. the restricted
analogue of `normSESδ_deflation_naturality` — which relates the kernel-side δ of
one short exact sequence to the cokernel-side δ of another, not two legs of a
single square.  That full naturality **awaits the restricted `normSESδ` object**,
which does not yet exist in the library; see the `notes:` of task
`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-1-1-2`.  What we state here
is therefore only the faithful presentation-level *leg* compatibility (the
interior-norm identity + its `restrictedInfTransCoeffIso` conjugation into the
honest `subrep_U` picture), with proofs deferred to the proof child
`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-1-1-2-2`.
-/

section LegCompatibility

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)]
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup)) (SU : Submodule k
      (Rep.quotientToInvariants A U.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hcompat : SV.map (layerNormTransition (A := A) h) ≤ SU)

-- `omit` cannot name these binders: `section RestrictedNormSnake` (opened above) stays open
-- around this nested section, whose own `variable` line shadows `G`/`V`/`U` (they print as
-- `G✝`), so the unused outer instances are only reachable by scoping the linter off.
set_option linter.unusedSectionVars false in
include hcompat in
/-- **Presentation-level Ĥ⁻¹ leg / interior-norm coherence (underlying vectors).**
The restricted kernel/Ĥ⁻¹ leg `restrictedH0CoeffNorm` followed by the tying norm
`normCoinvariantsToInvariants (subrepUD)` computes, on the underlying
`fixedRep A V`-vector, the layer norm `N_{G/V} = layerNorm A V`.  Concretely, on a
generator `⟦x⟧` the underlying `A^V`-vector of
`N_{(G/V)/Q}(restrictedH0CoeffNorm ⟦x⟧)` is `N_{(G/V)/Q}(N_Q x) = N_{G/V} x`, via
`restrictedCoeffNormLE_coe` (`= N_Q x`), `norm_normToInvariants_coe`
(`N_{(G/V)/Q} ∘ N_Q = N_{G/V}` on underlying vectors), `layerNorm_comp_normTransition`
and `normEndo_quotOfQuot_coe`.  This is the faithful presentation-level replacement
for the objectwise tying square (impossible here — see the `|Q|` obstruction). -/
-- blueprint.tex profinite-cohom:deflation (kernel/cokernel-leg compatibility, restricted layer)
-- blueprint.tex cf:tate-les-lc (degree-(-1) modified deflation, interior-norm coherence)
theorem restrictedH0CoeffNorm_normCoinvariantsToInvariants_coe
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    (((normCoinvariantsToInvariants (subrepUD h SU hU : Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot
        V.toSubgroup U.toSubgroup))).hom
                ((restrictedH0CoeffNorm h SV SU hV hU hcompat).hom
                  (Representation.Coinvariants.mk
                    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV
                        hV).ρ x))).val.val.val
          : (Rep.quotientToInvariants A V.toSubgroup))
        = (layerNorm A V x.1 : (Rep.quotientToInvariants A V.toSubgroup)) := by
  classical
  rw [restrictedH0CoeffNorm_apply_mk]
  -- underlying `B^Q`-vector `y = restrictedCoeffNormLE ⟦x⟧` is `normToInvariants B Q x`
  have hyeq : (((restrictedCoeffNormLE h SV SU hV hU hcompat).hom
          (Representation.Coinvariants.mk _ x)).1
        : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)).V)
      = normToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup) (x.1 : (Rep.quotientToInvariants A
              V.toSubgroup).V) := by
    apply Subtype.ext
    rw [normToInvariants_coe, restrictedCoeffNormLE_coe]
  -- `normCoinvariantsToInvariants (mk B.ρ y) = ⟨norm B.ρ y, _⟩` definitionally
  change ((Representation.norm (subrepUD h SU hU).ρ
      ((restrictedCoeffNormLE h SV SU hV hU hcompat).hom
        (Representation.Coinvariants.mk _ x))).val.val
      : (Rep.quotientToInvariants A V.toSubgroup)) = _
  rw [subrepUD_norm_coe, hyeq]
  -- `N_{(G/V)/Q}(N_Q x) = N_{G/V} x` on underlying vectors
  -- force the lemma to use the ambient Fintype instance for `G ⧸ V` (= layerNorm's)
  refine (@norm_normToInvariants_coe k _ (G ⧸ V.toSubgroup) _
    _ (Rep.quotientToInvariants A V.toSubgroup)
    (quotOfQuot V.toSubgroup U.toSubgroup) _ _ _
    (x.1 : (Rep.quotientToInvariants A V.toSubgroup).V)).trans ?_
  rw [layerNorm]

include hcompat in
-- `omit` cannot name these binders: `section RestrictedNormSnake` (opened above) stays open
-- around this nested section, whose own `variable` line shadows `G`/`V`/`U` (they print as
-- `G✝`), so the unused outer instances are only reachable by scoping the linter off.
set_option linter.unusedSectionVars false in
/-- **Presentation-level Ĥ⁻¹ leg compatibility, conjugated into the honest
`subrep_U` picture.**  Transporting the tying-norm image of the kernel/Ĥ⁻¹ leg
through the change-of-group coefficient identification
`restrictedInfTransCoeffLinearEquiv` (`SUdown ≃ₗ SU`, the underlying equivalence of
`restrictedInfTransCoeffIso`, identity on `A`-vectors) lands in `S_U ⊆ A^U`, and
its underlying `A`-vector is `N_{G/V} x` — the same `G`-invariant vector as the
source layer norm.  This is the faithful reconciliation of the two legs' target
objects (`subrepUD^{(G/V)/Q}` vs `subrep_U^{G/U}`) demanded by the design
constraint, WITHOUT introducing the spurious `|Q|` factor that a same-degree
`restrictedInvariantsTransition` square would (see the faithfulness note above). -/
-- blueprint.tex profinite-cohom:deflation (i)+(kernel-leg conjugation into subrep_U)
theorem restrictedH0CoeffNorm_normCoinvariantsToInvariants_conj_coe
    (x : (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).V) :
    (((restrictedInfTransCoeffLinearEquiv h SU
            ((normCoinvariantsToInvariants (subrepUD h SU hU : Rep k ((G ⧸ V.toSubgroup) ⧸
                quotOfQuot V.toSubgroup U.toSubgroup))).hom
                ((restrictedH0CoeffNorm h SV SU hV hU hcompat).hom
                  (Representation.Coinvariants.mk
                    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV
                        hV).ρ x))).val
            : ↥SU)
          : (Rep.quotientToInvariants A U.toSubgroup)) : A)
        = ((layerNorm A V x.1 : (Rep.quotientToInvariants A V.toSubgroup)) : A) := by
  -- `restrictedInfTransCoeffLinearEquiv` is the identity on underlying `A`-vectors
  -- (`restrictedInfTransCoeffLinearEquiv_coe` + `infTransCoeffLinearEquiv`'s
  -- underlying map `x ↦ x.1.1`), so the conjugated leg has the same `A`-vector as
  -- the interior-norm identity `restrictedH0CoeffNorm_normCoinvariantsToInvariants_coe`.
  classical
  rw [restrictedH0CoeffNorm_apply_mk]
  -- underlying `B^Q`-vector `y = restrictedCoeffNormLE ⟦x⟧` is `normToInvariants B Q x`
  have hyeq : (((restrictedCoeffNormLE h SV SU hV hU hcompat).hom
          (Representation.Coinvariants.mk _ x)).1
        : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)).V)
      = normToInvariants (Rep.quotientToInvariants A V.toSubgroup)
          (quotOfQuot V.toSubgroup U.toSubgroup) (x.1 : (Rep.quotientToInvariants A
              V.toSubgroup).V) := by
    apply Subtype.ext
    rw [normToInvariants_coe, restrictedCoeffNormLE_coe]
  -- the interior-norm `fixedRep A V`-vector identity (as in the previous lemma)
  have hkey : ((Representation.norm (subrepUD h SU hU).ρ
        ((restrictedCoeffNormLE h SV SU hV hU hcompat).hom
          (Representation.Coinvariants.mk _ x))).val.val
        : (Rep.quotientToInvariants A V.toSubgroup))
      = layerNorm A V x.1 := by
    rw [subrepUD_norm_coe, hyeq]
    refine (@norm_normToInvariants_coe k _ (G ⧸ V.toSubgroup) _
      _ (Rep.quotientToInvariants A V.toSubgroup)
      (quotOfQuot V.toSubgroup U.toSubgroup) _ _ _
      (x.1 : (Rep.quotientToInvariants A V.toSubgroup).V)).trans ?_
    rw [layerNorm]
  -- `restrictedInfTransCoeffLinearEquiv` / `infTransCoeffLinearEquiv` are identity on
  -- `A`-vectors, so the conjugated leg's `A`-vector is `Subtype.val` of `hkey`.
  rw [restrictedInfTransCoeffLinearEquiv_coe]
  exact congrArg Subtype.val hkey

end LegCompatibility

/-!
### Self / composition laws (deferred)

Unlike the cokernel-side `restrictedTateZeroSubTransition` (whose
`restrictedInvariantsTransition` maps `subrep_V^{G/V} ⟶ subrep_U^{G/U}` directly,
so that self and composition laws are typed as endomorphisms/composites of maps
between the *actual* `subrep`-layer objects), the norm-kernel leg
`restrictedH0CoeffNorm` lands in `subrepUD` (the `(G/V)/Q` residual picture),
**not** in `subrep_U`.  Hence `restrictedH0CoeffNormNormKer (le_refl U)` goes
`ker N_{subrep_U} ⟶ ker N_{subrepUD(le_refl U)}` with *distinct* endpoints, so its
identity law is **not** a well-typed `= 𝟙 _`, and two consecutive kernel maps do
**not** compose on the nose (`subrepUD_{V→U}` ≠ `subrep_U`).  A faithful self /
composition statement must first conjugate by the change-of-group identification
`restrictedInfTransCoeffIso` (`subrepUD ≅ subrep_U`).  This is exactly the
coherence carried by the sibling `…-1-2`; the self/comp laws are therefore split
into the dedicated child
`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-1-1-1-2`.
-/

section RestrictedNormKerSelf

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {U : OpenNormalSubgroup G}
  [Finite ↥(quotOfQuot U.toSubgroup U.toSubgroup)]
  [Finite ((G ⧸ U.toSubgroup) ⧸ quotOfQuot U.toSubgroup U.toSubgroup)]
  (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hcompat : SU.map (layerNormTransition (A := A) (le_refl U)) ≤ SU)

include hcompat in
-- `omit` cannot name these binders: `section RestrictedNormSnake` (opened above) stays open
-- around this nested section, whose own `variable` line shadows `G`/`V`/`U` (they print as
-- `G✝`), so the unused outer instances are only reachable by scoping the linter off.
set_option linter.unusedSectionVars false in
/-- **Identity (self) law for the norm-kernel / Ĥ⁻¹ deflation leg.**  Because
`restrictedH0CoeffNormNormKer (le_refl U)` goes
`ker N_{subrep_U} ⟶ ker N_{subrepUD (le_refl U)}` between *distinct* endpoints
(the residual `(G/U)/(U/U)` picture), the identity law is not a well-typed
`= 𝟙 _`; it must be conjugated by the kernel-level change-of-group iso
`restrictedH0CoeffNormNormKer_changeOfGroupIso` (`subrepUD ≅ subrep_U`) back onto
`ker N_{subrep_U}`.  Post-composing the two then IS the identity: on the
underlying `A`-vectors both the coefficient norm `restrictedCoeffNormLE`
(`= N_{U/U}` over the trivial deck group `quotOfQuot U U`) and the change-of-group
identification act by the identity (`restrictedCoeffNormLE_coe`,
`normEndo_quotOfQuot_coe`, `layerNormTransition_self`,
`restrictedInfTransCoeffLinearEquiv_coe`), so the composite fixes every
coinvariants class.  Kernel/Ĥ⁻¹ analogue of
`restrictedTateZeroSubTransition_self` (with the extra conjugation demanded by the
change of group). -/
-- blueprint.tex profinite-cohom:deflation (i) / cf:tate-les-lc (degree-(-1) self law)
-- Length (≈ 45 lines): necessary — the proof walks one coinvariants class through four named
-- maps (kernel restriction, coefficient norm, `coinvariantsResEquiv`, `coinvariantsIsoEquiv`)
-- and each step is one API lemma; the reusable relabel step is extracted
-- (`coinvariantsResEquiv_symm_mk`). The strategy is direct (no circularity); what remains is
-- the subtype-coercion bookkeeping of the three nested carriers.
theorem restrictedH0CoeffNormNormKer_self :
    (restrictedH0CoeffNormNormKer_changeOfGroupIso (le_refl U) SU hU).toLinearMap
        ∘ₗ (restrictedH0CoeffNormNormKer (le_refl U) SU SU hU hU hcompat).hom
      = LinearMap.id := by
  classical
  refine LinearMap.ext fun w => ?_
  obtain ⟨c, hcmem⟩ := w
  rw [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
  apply Subtype.ext
  rw [restrictedH0CoeffNormNormKer_changeOfGroupIso_val]
  -- The underlying coinvariants class of the kernel leg on `⟨c, _⟩` is
  -- `restrictedH0CoeffNorm.hom c` (the map is a `LinearMap.restrict`).
  rw [restrictedH0CoeffNormNormKer_hom_apply_coe, Subtype.coe_mk]
  clear hcmem
  induction c using Representation.Coinvariants.induction_on with
  | h x =>
    -- value of the coinvariants coefficient-norm leg on the class of `x`
    rw [restrictedH0CoeffNorm_apply_mk]
    set y := (restrictedCoeffNormLE (le_refl U) SU SU hU hU hcompat).hom
      (Representation.Coinvariants.mk
        (((Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU).ρ).comp
          (quotOfQuot U.toSubgroup U.toSubgroup).subtype) x) with hy
    -- relabel back through the change-of-group coinvariants equiv (identity on reps)
    rw [coinvariantsResEquiv_symm_mk, coinvariantsIsoEquiv_mk]
    -- the coefficient iso sends `y = restrictedCoeffNormLE ⟦x⟧` back to `x`
    congr 1
    -- `(restrictedInfTransCoeffIso).hom.hom y = x` on underlying vectors
    apply Subtype.ext
    rw [restrictedInfTransCoeffIso_hom_hom_apply]
    have hstep : ((restrictedInfTransCoeffLinearEquiv (le_refl U) SU y : ↥SU)
          : (Rep.quotientToInvariants A U.toSubgroup).V)
        = layerNormTransition (A := A) (le_refl U) (x : (Rep.quotientToInvariants A
            U.toSubgroup).V) := by
      apply Subtype.ext
      rw [hy, restrictedInfTransCoeffLinearEquiv_coe, ← normEndo_quotOfQuot_coe (le_refl U),
        ← restrictedCoeffNormLE_coe (le_refl U) SU SU hU hU hcompat x]
      rfl
    rw [hstep, layerNormTransition_self]

end RestrictedNormKerSelf

section CompLaw

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U W : OpenNormalSubgroup G} (hVU : V ≤ U) (hUW : U ≤ W)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite ↥(quotOfQuot U.toSubgroup W.toSubgroup)]
  [Finite ↥(quotOfQuot V.toSubgroup W.toSubgroup)]
  [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite ((G ⧸ U.toSubgroup) ⧸ quotOfQuot U.toSubgroup W.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup W.toSubgroup)]
  (SV : Submodule k (Rep.quotientToInvariants A V.toSubgroup))
  (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (SW : Submodule k (Rep.quotientToInvariants A W.toSubgroup))
  (hV : ∀ g, SV ≤ SV.comap ((Rep.quotientToInvariants A V.toSubgroup).ρ g))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))
  (hW : ∀ g, SW ≤ SW.comap ((Rep.quotientToInvariants A W.toSubgroup).ρ g))
  (hcompatVU : SV.map (layerNormTransition (A := A) hVU) ≤ SU)
  (hcompatUW : SU.map (layerNormTransition (A := A) hUW) ≤ SW)
  (hcompatVW : SV.map (layerNormTransition (A := A) (hVU.trans hUW)) ≤ SW)

include hVU hUW hcompatVU hcompatUW hcompatVW in
/-- **Composition law for the norm-kernel (Ĥ⁻¹) deflation leg**
`restrictedH0CoeffNormNormKer`, for `V ≤ U ≤ W`.  Because each kernel leg lands in
the residual `subrepUD` picture rather than in the honest `subrep`-layer object,
the two consecutive legs do not compose on the nose; the faithful statement
splices each leg through the kernel-level change-of-group conjugation iso
`restrictedH0CoeffNormNormKer_changeOfGroupIso` (`ker N_{subrepUD} ≅ ker N_{subrep}`)
and asserts that the resulting composite `ker N_{subrep_V} ⟶ ker N_{subrep_W}`
equals the single `V→W` leg conjugated by the `subrepUD_{V→W} ≅ subrep_W` iso.
Kernel-side mirror of the cokernel-side `restrictedTateZeroSubTransition_comp`,
with the two change-of-group conjugations inserted. -/
-- blueprint.tex profinite-cohom:deflation (i) (kernel-leg composition law, restricted layer)
-- blueprint.tex cf:tate-les-lc (degree-(-1) modified deflation, composition law)
theorem restrictedH0CoeffNormNormKer_comp :
    restrictedH0CoeffNormNormKer hVU SV SU hV hU hcompatVU
        ≫ ModuleCat.ofHom
            (restrictedH0CoeffNormNormKer_changeOfGroupIso hVU SU hU).toLinearMap
        ≫ restrictedH0CoeffNormNormKer hUW SU SW hU hW hcompatUW
        ≫ ModuleCat.ofHom
            (restrictedH0CoeffNormNormKer_changeOfGroupIso hUW SW hW).toLinearMap
      = restrictedH0CoeffNormNormKer (hVU.trans hUW) SV SW hV hW hcompatVW
        ≫ ModuleCat.ofHom
            (restrictedH0CoeffNormNormKer_changeOfGroupIso (hVU.trans hUW) SW hW).toLinearMap := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨z, hz⟩ := z
  refine Subtype.ext ?_
  revert hz
  induction z using Representation.Coinvariants.induction_on with
  | h x =>
    intro hz
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearEquiv.coe_coe]
    -- Compute the LHS's underlying `(G/W)`-class by splicing the two legs.
    rw [restrictedH0CoeffNormNormKer_changeOfGroupIso_leg_val hUW SU SW hU hW hcompatUW,
      restrictedH0CoeffNormNormKer_changeOfGroupIso_leg_val hVU SV SU hV hU hcompatVU,
      restrictedH0CoeffNorm_legPush hVU SV SU hV hU hcompatVU,
      restrictedH0CoeffNorm_legPush hUW SU SW hU hW hcompatUW]
    -- Compute the RHS's underlying `(G/W)`-class likewise.
    rw [restrictedH0CoeffNormNormKer_changeOfGroupIso_leg_val (hVU.trans hUW) SV SW hV hW hcompatVW,
      restrictedH0CoeffNorm_legPush (hVU.trans hUW) SV SW hV hW hcompatVW]
    -- Both sides are `mk (subrep_W).ρ (…)`; reduce to equality of the representatives
  -- (the core is the norm transitivity `N_{W/U} ∘ N_{U/V} = N_{W/V}`).
    refine congrArg (Representation.Coinvariants.mk _) ?_
    -- Equality of the two `subrep_W`-representatives, via their underlying `A`-vectors.
    refine Subtype.ext (Subtype.ext ?_)
    -- `a1`-vector of the inner spliced leg is `N_{U/V} x`.
    have ha1 : (((restrictedInfTransCoeffIso hVU SU hU).hom.hom
          ((restrictedCoeffNormLE hVU SV SU hV hU hcompatVU).hom
            (Representation.Coinvariants.mk _
                x)) : ↥SU) : (Rep.quotientToInvariants A U.toSubgroup).V)
        = layerNormTransition (A := A) hVU x.1 :=
      Subtype.ext (restrictedH0CoeffNorm_conjLeg_coe hVU SV SU hV hU hcompatVU x)
    -- LHS `A`-vector: `N_{W/U} (N_{U/V} x) = N_{W/V} x`.
    rw [restrictedH0CoeffNorm_conjLeg_coe hUW SU SW hU hW hcompatUW, ha1,
      layerNormTransition_comp hVU hUW x.1]
    -- RHS `A`-vector: `N_{W/V} x`.
    rw [restrictedH0CoeffNorm_conjLeg_coe (hVU.trans hUW) SV SW hV hW hcompatVW]

end CompLaw

section RestrictedInvCoeffNorm

/-! ### The invariants-domain restricted coefficient-norm morphism `restrictedInvCoeffNormLE`

The invariants-domain mirror of the coinvariants-domain `restrictedCoeffNormLE`
(`RestrictedDeflationNeg.lean`).  Its domain is `(subrep_V)^Q` (the `Q`-invariants
of `S_V`, `quotientToInvariants Q`) rather than `(subrep_V)_Q`; it is obtained by
precomposing `restrictedCoeffNormLE` with the canonical `(G/V)/Q`-equivariant
map `restrictedInvToCoinv` that includes a `Q`-invariant into `subrep_V` and
projects to the `Q`-coinvariants.  On a `Q`-invariant `t` it therefore computes
`restrictedCoeffNormLE.hom (Coinvariants.mk _ t.1)`, whose underlying
`fixedRep A V`-vector is the genuine coefficient norm `N_Q t.1 = normEndo … t.1`
(NOT the ill-defined identity inclusion — see the module header `|Q|`
obstruction).  Well-definedness (landing in `S_U_down`) is inherited from
`restrictedCoeffNormPre_mem_SUdown` through `restrictedCoeffNormLE`. -/

/-- **The canonical invariants→coinvariants `(G/V)/Q`-morphism**
`(subrep_V)^Q ⟶ (subrep_V)_Q`: include a `Q`-invariant into `subrep_V`, then
project to the `Q`-coinvariants.  Sends `t` to `Coinvariants.mk _ t.1`. -/
-- blueprint.tex profinite-cohom:deflation (i) (invariants→coinvariants over (G/V)/Q)
noncomputable def restrictedInvToCoinv :
    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).quotientToInvariants
        (quotOfQuot V.toSubgroup U.toSubgroup) ⟶
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).quotientToCoinvariants
        (quotOfQuot V.toSubgroup U.toSubgroup) :=
  Rep.ofHom
    { toLinearMap :=
        (Representation.Coinvariants.mk
            ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ.comp
              (quotOfQuot V.toSubgroup U.toSubgroup).subtype)) ∘ₗ
          (Submodule.subtype _)
      isIntertwining' := fun g => by
        refine QuotientGroup.induction_on g fun g => ?_
        refine LinearMap.ext fun t => ?_
        rfl }

attribute [implicit_reducible] restrictedInvToCoinv

omit [IsTopologicalGroup G] [CompactSpace G] [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
@[simp]
lemma restrictedInvToCoinv_hom_apply
    (t : ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV
        hV).quotientToInvariants
        (quotOfQuot V.toSubgroup U.toSubgroup)).V) :
    (restrictedInvToCoinv SV hV).hom t
      = Representation.Coinvariants.mk
          ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).ρ.comp
            (quotOfQuot V.toSubgroup U.toSubgroup).subtype) t.1 :=
  rfl

include hcompat in
/-- **The invariants-domain restricted layer coefficient norm**
`(subrep_V)^Q ⟶ subrepUD`: `restrictedInvToCoinv` followed by the coinvariants-
domain restricted coefficient norm `restrictedCoeffNormLE`.  On a `Q`-invariant
`t` its underlying `fixedRep A V`-vector is the genuine coefficient norm
`N_Q t.1 = normEndo (Rep.quotientToInvariants A V) Q t.1` (`restrictedInvCoeffNormLE_coe`).
Invariants-domain mirror of `restrictedCoeffNormLE`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (restricted layer coefficient norm, invariants domain)
noncomputable def restrictedInvCoeffNormLE :
    (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV).quotientToInvariants
        (quotOfQuot V.toSubgroup U.toSubgroup) ⟶ subrepUD h SU hU :=
  restrictedInvToCoinv SV hV ≫ restrictedCoeffNormLE h SV SU hV hU hcompat

attribute [implicit_reducible] restrictedInvCoeffNormLE

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
include hcompat in
@[simp]
lemma restrictedInvCoeffNormLE_coe
    (t : ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV
        hV).quotientToInvariants
        (quotOfQuot V.toSubgroup U.toSubgroup)).V) :
    ((((restrictedInvCoeffNormLE h SV SU hV hU hcompat).hom t).val
        : (Rep.quotientToInvariants (Rep.quotientToInvariants A V.toSubgroup)
            (quotOfQuot V.toSubgroup U.toSubgroup)).V) : Rep.quotientToInvariants A V.toSubgroup)
      = normEndo (Rep.quotientToInvariants A V.toSubgroup) (quotOfQuot V.toSubgroup U.toSubgroup)
          (t.1 : Rep.quotientToInvariants A V.toSubgroup) :=
  restrictedCoeffNormLE_coe h SV SU hV hU hcompat t.1

include hcompat in
/-- **The objectwise invariants deflation leg** `restrictedInvCoeffNorm`
(deliverable 2, objectwise): the map
`(subrep_V)^{G/V} ⟶ (subrepUD)^{(G/V)/Q}` of `ModuleCat k` obtained by composing
the WELL-DEFINED identity inclusion `invariantsInclToFixed` (internal to
`subrep_V`: a `G/V`-invariant is `Q`-invariant, giving `(subrep_V)^{G/V} →
((subrep_V)^Q)^{(G/V)/Q}`) with the `(G/V)/Q`-invariants image of the honest
coefficient norm `restrictedInvCoeffNormLE`.  On `t` the composite computes
`N_Q t ∈ subrepUD` — the faithful leg, NOT the ill-defined identity into
`subrepUD` (see module header `|Q|` obstruction). -/
-- blueprint.tex profinite-cohom:deflation (ii) (restricted invariants deflation leg, layer V→U)
noncomputable def restrictedInvCoeffNorm :
    (Rep.invariantsFunctor k (G ⧸ V.toSubgroup)).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
      ⟶ (Rep.invariantsFunctor k
            ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).obj
          (subrepUD h SU hU) :=
  (ModuleCat.ofHom
      (invariantsInclToFixed (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
        (quotOfQuot V.toSubgroup U.toSubgroup)) :
      (Rep.invariantsFunctor k (G ⧸ V.toSubgroup)).obj
          (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV hV)
        ⟶ (Rep.invariantsFunctor k
            ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).obj
          ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) SV
              hV).quotientToInvariants
            (quotOfQuot V.toSubgroup U.toSubgroup)))
    ≫ (Rep.invariantsFunctor k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (restrictedInvCoeffNormLE h SV SU hV hU hcompat)

end RestrictedInvCoeffNorm

/-!
### Deliverable 1: the restricted coinvariants deflation row `restrictedCoinvDeflHom`

The restricted-layer analogue of the whole-layer coinvariants deflation row
`CFT.ProfiniteCohomology.coinvDeflHom` (`NormSnakeDeflation.lean`): the morphism
of short complexes `(restrictedNormSnakeInputV D).L₁ ⟶ (restrictedNormSnakeInputUD D).L₁`
between the coinvariants rows of the two restricted norm snake inputs, objectwise
the restricted coefficient-norm deflation `restrictedH0CoeffNorm` at each of the
three positions.  The commuting squares are the naturality of
`restrictedH0CoeffNorm` w.r.t. `D.fV`/`D.subrepUDf` and `D.gV`/`D.subrepUDg`,
which reduce (on coinvariants generators) to the coefficient naturality
`CompatibleRestrictedSES.coeff_naturality_f`/`coeff_naturality_g`.

Unlike the whole-layer `coinvDeflHom` (whose right leg is the plain identity
inclusion `invariantsInclToFixed`), the restricted invariants row (deliverable 2)
and the compatibility-with-`normVert` piece (deliverable 3) are **not** available
in the naive objectwise form: as documented at length in the module header, the
identity right leg `(subrep_V)^{G/V} → (subrepUD)^{(G/V)/Q}` is not well defined,
and the coefficient-norm right leg makes the objectwise tying square off by
`|Q| = [U:V]` (a non-invertible scalar over a general `CommRing`).  The faithful
content replacing them is the presentation-level leg coherence
`restrictedH0CoeffNorm_normCoinvariantsToInvariants_conj_coe` above; see this
task's `notes:` for the corrected framing.
-/

section RestrictedDeflRows

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)]
  (D : CompatibleRestrictedSES (A := A) h)

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Naturality of `restrictedH0CoeffNorm` on positions 1→2** (the `comm₁₂`
square of the coinvariants deflation row).  On a coinvariants generator `⟦x⟧` both
sides reduce, via `restrictedH0CoeffNorm_apply_mk` and `Coinvariants.map_mk`, to
the coefficient naturality identity
`subrepUDf (restrictedCoeffNormLE₁ ⟦x⟧_Q) = restrictedCoeffNormLE₂ ⟦fV x⟧_Q`
(`CompatibleRestrictedSES.coeff_naturality_f`). -/
-- blueprint.tex profinite-cohom:deflation (coinv deflation row naturality, restricted, f)
lemma restrictedH0CoeffNorm_naturality_f :
    restrictedH0CoeffNorm h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁
        ≫ (Rep.coinvariantsFunctor k
            ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map D.subrepUDf
      = (Rep.coinvariantsFunctor k (G ⧸ V.toSubgroup)).map D.fV
        ≫ restrictedH0CoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂ := by
  have key : ∀ x, (restrictedCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂).hom
        (Representation.Coinvariants.mk _ (D.fV.hom x))
      = D.subrepUDf.hom ((restrictedCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁).hom
        (Representation.Coinvariants.mk _ x)) :=
    fun x => congrArg
      (fun φ : Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁ ⟶
          Rep.res (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
            (subrepUD h D.SU₂ D.hU₂) => φ.hom x) D.coeff_naturality_f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using Representation.Coinvariants.induction_on with
  | h x =>
    change Representation.Coinvariants.map _ _ D.subrepUDf.hom
        ((restrictedH0CoeffNorm h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁).hom
          (Representation.Coinvariants.mk _ x))
      = (restrictedH0CoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂).hom
          (Representation.Coinvariants.map _ _ D.fV.hom
            (Representation.Coinvariants.mk _ x))
    rw [restrictedH0CoeffNorm_apply_mk, Representation.Coinvariants.map_mk,
      Representation.Coinvariants.map_mk, restrictedH0CoeffNorm_apply_mk]
    exact congrArg (Representation.Coinvariants.mk _) (key x).symm

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Naturality of `restrictedH0CoeffNorm` on positions 2→3** (the `comm₂₃`
square of the coinvariants deflation row), mirror of
`restrictedH0CoeffNorm_naturality_f`, reducing to
`CompatibleRestrictedSES.coeff_naturality_g`. -/
-- blueprint.tex profinite-cohom:deflation (coinv deflation row naturality, restricted, g)
lemma restrictedH0CoeffNorm_naturality_g :
    restrictedH0CoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂
        ≫ (Rep.coinvariantsFunctor k
            ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map D.subrepUDg
      = (Rep.coinvariantsFunctor k (G ⧸ V.toSubgroup)).map D.gV
        ≫ restrictedH0CoeffNorm h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ := by
  have key : ∀ x, (restrictedCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃).hom
        (Representation.Coinvariants.mk _ (D.gV.hom x))
      = D.subrepUDg.hom ((restrictedCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂).hom
        (Representation.Coinvariants.mk _ x)) :=
    fun x => congrArg
      (fun φ : Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₂ D.hV₂ ⟶
          Rep.res (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
            (subrepUD h D.SU₃ D.hU₃) => φ.hom x) D.coeff_naturality_g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using Representation.Coinvariants.induction_on with
  | h x =>
    change Representation.Coinvariants.map _ _ D.subrepUDg.hom
        ((restrictedH0CoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂).hom
          (Representation.Coinvariants.mk _ x))
      = (restrictedH0CoeffNorm h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃).hom
          (Representation.Coinvariants.map _ _ D.gV.hom
            (Representation.Coinvariants.mk _ x))
    rw [restrictedH0CoeffNorm_apply_mk, Representation.Coinvariants.map_mk,
      Representation.Coinvariants.map_mk, restrictedH0CoeffNorm_apply_mk]
    exact congrArg (Representation.Coinvariants.mk _) (key x).symm

/-- **The restricted coinvariants deflation row** `restrictedCoinvDeflHom`
(deliverable 1; restricted-layer analogue of `CFT.ProfiniteCohomology.coinvDeflHom`):
the morphism of short complexes `(restrictedNormSnakeInputV D).L₁ ⟶
(restrictedNormSnakeInputUD D).L₁`, objectwise the restricted coefficient-norm
deflation `restrictedH0CoeffNorm` at the three positions, with commuting squares
`restrictedH0CoeffNorm_naturality_f`/`_g`. -/
-- blueprint.tex profinite-cohom:deflation (coinvariants deflation row, restricted layer V→U)
noncomputable def restrictedCoinvDeflHom :
    (restrictedNormSnakeInputV D).L₁ ⟶ (restrictedNormSnakeInputUD D).L₁ :=
  ShortComplex.homMk
    (restrictedH0CoeffNorm h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁)
    (restrictedH0CoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂)
    (restrictedH0CoeffNorm h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃)
    (restrictedH0CoeffNorm_naturality_f D) (restrictedH0CoeffNorm_naturality_g D)

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Coefficient naturality of `restrictedInvCoeffNormLE` on positions 1→2**
(the invariants-domain mirror of `restrictedH0CoeffNorm_naturality_f`).  The
square `restrictedInvCoeffNormLE₁ ≫ subrepUDf = qtiF.map D.fV ≫
restrictedInvCoeffNormLE₂` in `Rep k ((G/V)/Q)`.  On a `Q`-invariant generator
`t` both sides reduce, via `restrictedInvCoeffNormLE = restrictedInvToCoinv ≫
restrictedCoeffNormLE`, to the coinvariants coefficient naturality identity
`CompatibleRestrictedSES.coeff_naturality_f` applied to `t.1`. -/
-- blueprint.tex profinite-cohom:deflation (invariants deflation-row naturality, restricted, f)
lemma restrictedInvCoeffNormLE_naturality_f :
    restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ ≫ D.subrepUDf
      = (Rep.quotientToInvariantsFunctor (k := k)
            (quotOfQuot V.toSubgroup U.toSubgroup)).map D.fV
        ≫ restrictedInvCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂ := by
  have key : ∀ x, (restrictedCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂).hom
        (Representation.Coinvariants.mk _ (D.fV.hom x))
      = D.subrepUDf.hom ((restrictedCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁).hom
        (Representation.Coinvariants.mk _ x)) :=
    fun x => congrArg
      (fun φ : Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁ ⟶
          Rep.res (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
            (subrepUD h D.SU₂ D.hU₂) => φ.hom x) D.coeff_naturality_f
  refine Rep.hom_ext ?_
  ext t
  exact (key t.1).symm

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Coefficient naturality of `restrictedInvCoeffNormLE` on positions 2→3**
(mirror of `restrictedInvCoeffNormLE_naturality_f`), reducing to
`CompatibleRestrictedSES.coeff_naturality_g`. -/
-- blueprint.tex profinite-cohom:deflation (invariants deflation-row naturality, restricted, g)
lemma restrictedInvCoeffNormLE_naturality_g :
    restrictedInvCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂ ≫ D.subrepUDg
      = (Rep.quotientToInvariantsFunctor (k := k)
            (quotOfQuot V.toSubgroup U.toSubgroup)).map D.gV
        ≫ restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ := by
  have key : ∀ x, (restrictedCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃).hom
        (Representation.Coinvariants.mk _ (D.gV.hom x))
      = D.subrepUDg.hom ((restrictedCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂).hom
        (Representation.Coinvariants.mk _ x)) :=
    fun x => congrArg
      (fun φ : Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₂ D.hV₂ ⟶
          Rep.res (QuotientGroup.mk' (quotOfQuot V.toSubgroup U.toSubgroup))
            (subrepUD h D.SU₃ D.hU₃) => φ.hom x) D.coeff_naturality_g
  refine Rep.hom_ext ?_
  ext t
  exact (key t.1).symm

/-- **The invariants identity-inclusion row** `restrictedInvInclRow`: the
morphism of short complexes `(mk D.fV D.gV D.zeroV).map (·^{G/V})
  ⟶ ((mk D.fV D.gV D.zeroV).map (·^Q)).map (·^{(G/V)/Q})` objectwise the
WELL-DEFINED identity inclusion `invariantsInclToFixed`, with squares the reused
`invariantsInclToFixed_naturality`.  This is the `L₂` component of the whole-layer
`CFT.ProfiniteCohomology.invDeflHom` at the finite group `G/V`, subgroup `Q`,
built directly without the snake short-exactness so it applies to `D`. -/
-- blueprint.tex profinite-cohom:deflation (ii) (invariants identity-inclusion row, layer G/V, Q)
noncomputable def restrictedInvInclRow :
    (ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.invariantsFunctor k (G ⧸ V.toSubgroup))
      ⟶ ((ShortComplex.mk D.fV D.gV D.zeroV).map
            (Rep.quotientToInvariantsFunctor (k := k)
              (quotOfQuot V.toSubgroup U.toSubgroup))).map
          (Rep.invariantsFunctor k
            ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)) :=
  ShortComplex.homMk
    (ModuleCat.ofHom (invariantsInclToFixed
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁)
      (quotOfQuot V.toSubgroup U.toSubgroup)))
    (ModuleCat.ofHom (invariantsInclToFixed
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₂ D.hV₂)
      (quotOfQuot V.toSubgroup U.toSubgroup)))
    (ModuleCat.ofHom (invariantsInclToFixed
      (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃)
      (quotOfQuot V.toSubgroup U.toSubgroup)))
    (invariantsInclToFixed_naturality (quotOfQuot V.toSubgroup U.toSubgroup) D.fV)
    (invariantsInclToFixed_naturality (quotOfQuot V.toSubgroup U.toSubgroup) D.gV)

/-- **The invariants-domain coefficient-norm row** `restrictedInvCoeffNormRow`:
the morphism of short complexes `(mk D.fV D.gV D.zeroV).map (·^Q)
  ⟶ D.subrepUDShortComplex` in `Rep k ((G/V)/Q)`, objectwise the honest
invariants-domain coefficient norm `restrictedInvCoeffNormLE`, with squares the
coefficient naturality `restrictedInvCoeffNormLE_naturality_f`/`_g` from
grandchild `…-2-2-1`. -/
-- blueprint.tex profinite-cohom:deflation (invariants-domain coefficient-norm row, restricted V→U)
noncomputable def restrictedInvCoeffNormRow :
    (ShortComplex.mk D.fV D.gV D.zeroV).map
        (Rep.quotientToInvariantsFunctor (k := k) (quotOfQuot V.toSubgroup U.toSubgroup))
      ⟶ D.subrepUDShortComplex :=
  ShortComplex.homMk
    (restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁)
    (restrictedInvCoeffNormLE h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂)
    (restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃)
    (restrictedInvCoeffNormLE_naturality_f D) (restrictedInvCoeffNormLE_naturality_g D)

/-- **The restricted invariants deflation row** `restrictedInvDeflHom`
(deliverable 2; restricted-layer analogue of `CFT.ProfiniteCohomology.invDeflHom`):
the morphism of short complexes `(restrictedNormSnakeInputV D).L₂ ⟶
(restrictedNormSnakeInputUD D).L₂`, obtained by pasting the identity-inclusion
row `restrictedInvInclRow` with the `(G/V)/Q`-invariants image of the
coefficient-norm row `restrictedInvCoeffNormRow`.  Objectwise its legs are the
restricted invariants deflation legs `restrictedInvCoeffNorm` (a
`G/V`-invariant `t` maps to `N_Q t ∈ subrepUD`).  The endpoints are the
`invariantsFunctor`-images of `ShortComplex.mk D.fV D.gV D.zeroV` and
`D.subrepUDShortComplex` (see `restrictedNormSnakeInputV_L₂` /
`restrictedNormSnakeInputUD_L₂`). -/
-- blueprint.tex profinite-cohom:deflation (invariants deflation row, restricted layer V→U)
noncomputable def restrictedInvDeflHom :
    (restrictedNormSnakeInputV D).L₂ ⟶ (restrictedNormSnakeInputUD D).L₂ :=
  restrictedInvInclRow D
    ≫ (Rep.invariantsFunctor k
        ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).mapShortComplex.map
      (restrictedInvCoeffNormRow D)

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- The objectwise position-`1` leg of `restrictedInvDeflHom` is the restricted
invariants deflation leg `restrictedInvCoeffNorm`. -/
lemma restrictedInvDeflHom_τ₁ :
    (restrictedInvDeflHom D).τ₁
      = restrictedInvCoeffNorm h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁ :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- The objectwise position-`2` leg of `restrictedInvDeflHom`. -/
lemma restrictedInvDeflHom_τ₂ :
    (restrictedInvDeflHom D).τ₂
      = restrictedInvCoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂ :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- The objectwise position-`3` leg of `restrictedInvDeflHom`. -/
lemma restrictedInvDeflHom_τ₃ :
    (restrictedInvDeflHom D).τ₃
      = restrictedInvCoeffNorm h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- The `f` map of the source row `(restrictedNormSnakeInputV D).L₂` is
`(·^{G/V})`-applied to `D.fV`. -/
lemma restrictedNormSnakeInputV_L₂_f :
    (restrictedNormSnakeInputV D).L₂.f
      = (Rep.invariantsFunctor k (G ⧸ V.toSubgroup)).map D.fV :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- The `g` map of the source row `(restrictedNormSnakeInputV D).L₂`. -/
lemma restrictedNormSnakeInputV_L₂_g :
    (restrictedNormSnakeInputV D).L₂.g
      = (Rep.invariantsFunctor k (G ⧸ V.toSubgroup)).map D.gV :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- The `f` map of the target row `(restrictedNormSnakeInputUD D).L₂`. -/
lemma restrictedNormSnakeInputUD_L₂_f :
    (restrictedNormSnakeInputUD D).L₂.f
      = (Rep.invariantsFunctor k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map D.subrepUDf :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- The `g` map of the target row `(restrictedNormSnakeInputUD D).L₂`. -/
lemma restrictedNormSnakeInputUD_L₂_g :
    (restrictedNormSnakeInputUD D).L₂.g
      = (Rep.invariantsFunctor k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map D.subrepUDg :=
  rfl

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Naturality of `restrictedInvCoeffNorm` on positions 1→2** (the `comm₁₂`
square of the invariants deflation row), realised as the `comm₁₂` of
`restrictedInvDeflHom`.  It is the pasting of `invariantsInclToFixed_naturality`
with the `(G/V)/Q`-invariants image of `restrictedInvCoeffNormLE_naturality_f`. -/
-- blueprint.tex profinite-cohom:deflation (invariants deflation-row naturality, restricted, f)
lemma restrictedInvCoeffNorm_naturality_f :
    restrictedInvCoeffNorm h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁
        ≫ (Rep.invariantsFunctor k
            ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map D.subrepUDf
      = (Rep.invariantsFunctor k (G ⧸ V.toSubgroup)).map D.fV
        ≫ restrictedInvCoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂ :=
  (restrictedInvInclRow D
    ≫ (Rep.invariantsFunctor k
        ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).mapShortComplex.map
      (restrictedInvCoeffNormRow D)).comm₁₂

omit [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **Naturality of `restrictedInvCoeffNorm` on positions 2→3** (the `comm₂₃`
square of the invariants deflation row), realised as the `comm₂₃` of
`restrictedInvDeflHom`. -/
-- blueprint.tex profinite-cohom:deflation (invariants deflation-row naturality, restricted, g)
lemma restrictedInvCoeffNorm_naturality_g :
    restrictedInvCoeffNorm h D.SV₂ D.SU₂ D.hV₂ D.hU₂ D.hcompat₂
        ≫ (Rep.invariantsFunctor k
            ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map D.subrepUDg
      = (Rep.invariantsFunctor k (G ⧸ V.toSubgroup)).map D.gV
        ≫ restrictedInvCoeffNorm h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃ :=
  (restrictedInvInclRow D
    ≫ (Rep.invariantsFunctor k
        ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).mapShortComplex.map
      (restrictedInvCoeffNormRow D)).comm₂₃

end RestrictedDeflRows

/-! ### Restricted kernel / cokernel presentation isos (shared leg-transport substrate)

The two leg-transport proof children
(`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-1-2` and `…-1-3`) lift
the raw δ-naturality square `restrictedNormSnakeδ_naturalityQ`
(`RestrictedNormSnake.lean`, the `naturality_δ` of `restrictedNormSnakeHomQ'`) from
the abstract snake-input projections `.L₀.X₃` / `.L₃.X₁` to the honest
kernel/cokernel presentations `kernel N_{X₃}` / `cokernel N_{X₁}`, exactly as the
whole-layer template `CFT.ProfiniteCohomology.normSESδ_deflation_naturality`
(`NormSnakeDeflation.lean:189`) transports its outer legs across
`normSnakeL₀X₃Iso` / `normSnakeL₃X₁Iso` (`NormSnake.lean:123,130`).

**Honest target.**  The `SnakeInput.Hom` `restrictedNormSnakeHomQ' D` is a morphism
`restrictedNormSnakeInputV D ⟶ normSnakeInput (restrictedShortExactQ D)` into the
`Q`-invariants picture (target coefficient rep the `Q`-invariants of the `subrep_V`
layers), NOT the `subrepUD` picture — see the reconciliation header of this file
for why `fixedRep subrep_V Q` and `subrepUD` are not isomorphic in general.  So the
presentation isos its legs land against are `normSnakeL₀X₃Iso` /
`normSnakeL₃X₁Iso` instantiated at `restrictedShortExactQ D` (`= D.shortExactVQ`),
NOT at `D.subrepUDShortComplex_shortExact`.  The change-of-group reconciliation
into the `subrep_U` / `G/U` picture is a separate conjugation step (see the note
block after these defs).

These are PURE REUSE wrappers over the whole-layer presentation isos; no new iso is
fabricated. -/
section RestrictedNormSnakePresentationIso

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite (G ⧸ V.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)]

/-- **Restricted `Ĥ⁻¹`/kernel-side presentation iso in the `Q`-invariants picture.**
The whole-layer `CFT.ProfiniteCohomology.normSnakeL₀X₃Iso` (`NormSnake.lean:123`,
`PreservesKernel.iso ShortComplex.π₃ (normVert ·)`) instantiated at the concrete
`Q`-invariants short-exactness `restrictedShortExactQ D` (`= D.shortExactVQ`).  It
identifies `(normSnakeInput (restrictedShortExactQ D)).L₀.X₃` — the abstract
position-3 snake projection that `restrictedNormSnakeHomQ' D`'s kernel-side outer
leg `f₀.τ₃` targets — with the honest tying-norm kernel
`kernel N_{(subrep_V₃)^Q}`.

Type left INFERRED (as with `restrictedNormSnakeHomQ`) so the `[Finite ↥Q]`
instance agrees with the one `normSnakeInput`/`normSnakeHom` resolve internally,
avoiding a Fintype-instance mismatch. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les (kernel presentation iso, Q-invariants
-- picture)
noncomputable def restrictedNormSnakeQL₀X₃Iso (D : CompatibleRestrictedSES (A := A) h) :=
  normSnakeL₀X₃Iso (restrictedShortExactQ D)

attribute [implicit_reducible] restrictedNormSnakeQL₀X₃Iso

/-- **Restricted `Ĥ⁰`/cokernel-side presentation iso in the `Q`-invariants
picture.**  The whole-layer `CFT.ProfiniteCohomology.normSnakeL₃X₁Iso`
(`NormSnake.lean:130`, `PreservesCokernel.iso ShortComplex.π₁ (normVert ·)`)
instantiated at `restrictedShortExactQ D`.  It identifies
`(normSnakeInput (restrictedShortExactQ D)).L₃.X₁` — the abstract position-1 snake
projection that `restrictedNormSnakeHomQ' D`'s cokernel-side outer leg `f₃.τ₁`
targets — with the honest tying-norm cokernel `cokernel N_{(subrep_V₁)^Q}`.

Type left INFERRED, for the same Fintype-instance reason as
`restrictedNormSnakeQL₀X₃Iso`. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les (cokernel presentation iso, Q-invariants
-- picture)
noncomputable def restrictedNormSnakeQL₃X₁Iso (D : CompatibleRestrictedSES (A := A) h) :=
  normSnakeL₃X₁Iso (restrictedShortExactQ D)

attribute [implicit_reducible] restrictedNormSnakeQL₃X₁Iso

end RestrictedNormSnakePresentationIso

/-! ### Change-of-group conjugation at the categorical kernel level (`subrepUD → subrep_U`)

The grandparent consumer needs the outer legs to land in the `subrep_U` / `G/U`
picture.  At the `Ĥ⁻¹`/kernel side this is the categorical kernel iso
`kernel N_{subrepUD} ≅ kernel N_{subrep_U}` conjugating by the change-of-group
coefficient iso `restrictedInfTransCoeffIso` (`RestrictedDeflationNeg.lean:255`).

This is PURE REUSE of the already-built `LinearEquiv`-level conjugation
`restrictedH0CoeffNormNormKer_changeOfGroupIso`
(`ker N_{subrepUD} ≃ₗ ker N_{subrep_U}`, built from `normKerResEquiv` +
`normKerIsoEquiv (restrictedInfTransCoeffIso …)`), transported to the categorical
kernel objects via `ModuleCat.kernelIsoKer`.  No new iso is fabricated: the
underlying-vector coherence is `restrictedH0CoeffNormNormKer_changeOfGroupIso_val`
(identity relabelling then `restrictedInfTransCoeffLinearEquiv_coe`, itself the
identity on `A`-vectors, `RestrictedDeflationNeg.lean:233`). -/
section RestrictedNormKerConj

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)]
  (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))

/-- **Change-of-group conjugation iso at the categorical kernel level.**
`kernel N_{(G/V)/Q on (subrepUD)_{(G/V)/Q}} ≅ kernel N_{G/U on (subrep_U)_{G/U}}`,
obtained by transporting the `LinearEquiv`-level conjugation
`restrictedH0CoeffNormNormKer_changeOfGroupIso h SU hU` across the categorical
kernel identifications `ModuleCat.kernelIsoKer`.  Post-composing the
`Ĥ⁻¹`/kernel-side presentation iso `restrictedNormSnakeQL₀X₃Iso` with (a version
of) this lets the kernel-side outer leg `f₀.τ₃` land in the `subrep_U` picture the
grandparent consumes. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i) (kernel-level change-of-group
-- conjugation)
-- UNIVERSE HYGIENE (mirror of `restrictedNormCokerConjIso`): the module-carrier
-- universe `u₂` of the `Rep` morphisms is pinned to the base universe `u` (via the
-- `.{u, u}` annotations) so that this iso, the kernel BRIDGE `restrictedNormKerBridge_a`
-- and the kernel leg transport all live at the SAME universe as the presentation iso
-- `restrictedNormSnakeQL₀X₃Iso.{u}` (whose codomain is
-- `kernel (normCoinvariantsToInvariants.{u, u} …)`).  Without this pin Lean's universe
-- inference collapses `u₂` to `0`, so composing the `.{u, u}` funcimg kernel bridge
-- with this (at `u₂ = 0`) iso diverges at `isDefEq`/`whnf` (machine-confirmed:
-- 4M heartbeats / 285s still times out at the `≫ …ConjIso.hom` junction).
noncomputable def restrictedNormKerConjIso :
    Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (subrepUD.{u, u} h SU hU :
          Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))) ≅
      Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)) :=
  ModuleCat.kernelIsoKer _ ≪≫
    (restrictedH0CoeffNormNormKer_changeOfGroupIso.{u, u} h SU hU).toModuleIso ≪≫
    (ModuleCat.kernelIsoKer _).symm

end RestrictedNormKerConj

/-! ### Change-of-group conjugation at the categorical cokernel level (`subrepUD → subrep_U`)

The `Ĥ⁰`/cokernel-side companion of the previous section.  The grandparent
consumer needs the cokernel-side outer leg `f₃.τ₁` to land in the `subrep_U` /
`G/U` picture, so we build the categorical cokernel iso
`cokernel N_{subrepUD} ≅ cokernel N_{subrep_U}` conjugating by the change-of-group
coefficient iso `restrictedInfTransCoeffIso` (`RestrictedDeflationNeg.lean:255`).

This mirrors the kernel side exactly, one layer up: the `LinearEquiv`-level
conjugation `restrictedH0CoeffNormNormCoker_changeOfGroupIso`
(`coker N_{subrepUD} ≃ₗ coker N_{subrep_U}`) is assembled from the new Foundations
cokernel transports `normCokerResEquiv` + `normCokerIsoEquiv (restrictedInfTransCoeffIso …)`
(the cokernel companions of `normKerResEquiv`/`normKerIsoEquiv`), then transported
to the categorical cokernel objects via `ModuleCat.cokernelIsoRangeQuotient`
(`Mathlib .../ModuleCat/Kernels.lean:122`).  No new iso is fabricated. -/
section RestrictedNormCokerConj

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↑(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)]
  (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))

noncomputable instance instFintypeQuotU' : Fintype (G ⧸ U.toSubgroup) :=
  Fintype.ofFinite _

/-- **The cokernel-level change-of-group conjugation iso** (`LinearEquiv` form)
`coker(N_{(G/V)/Q} on (subrepUD)) ≃ₗ coker(N_{G/U} on (subrep_U))`, the
cokernel companion of `restrictedH0CoeffNormNormKer_changeOfGroupIso`: compose the
general change-of-group norm-cokernel equiv `normCokerResEquiv` (at
`B := subrepUD`, `e := (QuotientGroup.quotientQuotientEquivQuotient V U h).symm`) with the
same-group
norm-cokernel iso `normCokerIsoEquiv` induced by the coefficient rep iso
`restrictedInfTransCoeffIso` (`Rep.res e.toMonoidHom subrepUD ≅ subrep_U`). -/
-- blueprint.tex profinite-cohom:deflation (i) (cokernel-leg change-of-group conjugation into
-- subrep_U)
noncomputable def restrictedH0CoeffNormNormCoker_changeOfGroupIso :
    (↑(ModuleCat.of k (subrepUD h SU hU :
          Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).ρ.invariants) ⧸
        LinearMap.range (normCoinvariantsToInvariants
          (subrepUD h SU hU :
            Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))).hom) ≃ₗ[k]
      (↑(ModuleCat.of k (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU
          hU).ρ.invariants) ⧸
        LinearMap.range (normCoinvariantsToInvariants
          (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom) :=
  (normCokerResEquiv (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
      (toSubgroup_le h)).symm
      (subrepUD h SU hU)).symm.trans
    (normCokerIsoEquiv (restrictedInfTransCoeffIso h SU hU))

omit [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- `restrictedH0CoeffNormNormCoker_changeOfGroupIso` on a class: the class of the image of the
representative under the two invariants relabellings (`invariantsResEquiv`, then
`invariantsIsoEquiv` of `restrictedInfTransCoeffIso`). The elementwise API consumers use instead
of unfolding the definition. -/
theorem restrictedH0CoeffNormNormCoker_changeOfGroupIso_mk
    (x : (subrepUD h SU hU :
      Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).ρ.invariants) :
    restrictedH0CoeffNormNormCoker_changeOfGroupIso h SU hU (Submodule.Quotient.mk x)
      = Submodule.Quotient.mk (invariantsIsoEquiv (restrictedInfTransCoeffIso h SU hU)
          ((invariantsResEquiv (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup
            U.toSubgroup (toSubgroup_le h)).symm (subrepUD h SU hU)).symm x)) := rfl

/-- **Change-of-group conjugation iso at the categorical cokernel level.**
`cokernel N_{(G/V)/Q on (subrepUD)} ≅ cokernel N_{G/U on (subrep_U)}`, obtained by
transporting the `LinearEquiv`-level cokernel conjugation
`restrictedH0CoeffNormNormCoker_changeOfGroupIso h SU hU` across the categorical
cokernel identifications `ModuleCat.cokernelIsoRangeQuotient`.  Post-composing the
`Ĥ⁰`/cokernel-side presentation iso `restrictedNormSnakeQL₃X₁Iso` with (a version
of) this lets the cokernel-side outer leg `f₃.τ₁` land in the `subrep_U` picture the
grandparent consumes. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i) (cokernel-level change-of-group
-- conjugation)
-- UNIVERSE HYGIENE (blueprint.tex profinite-cohom:deflation (i)): the module-carrier
-- universe `u₂` of the `Rep` morphisms is pinned to the base universe `u` (via the
-- `.{u, u}` annotations) so that this iso, the BRIDGE and the leg transport all live
-- at the SAME universe as the presentation iso `normSnakeL₃X₁Iso.{u}` (whose codomain
-- is `cokernel (normCoinvariantsToInvariants.{u, u} …)`).  Without this pin Lean's
-- universe inference collapses `u₂` to `0`, so `restrictedNormSnakeQL₃X₁Iso D`
-- (at `u₂ = u`) and this iso (at `u₂ = 0`) sit at different `Limits.cokernel`
-- universes; composing them then diverges at `isDefEq`/`whnf` (the obstruction
-- documented in task …-3-3-1-2-2 / …-2-3).
noncomputable def restrictedNormCokerConjIso :
    Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (subrepUD.{u, u} h SU hU :
          Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))) ≅
      Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)) :=
  ModuleCat.cokernelIsoRangeQuotient _ ≪≫
    (restrictedH0CoeffNormNormCoker_changeOfGroupIso.{u, u} h SU hU).toModuleIso ≪≫
    (ModuleCat.cokernelIsoRangeQuotient _).symm

end RestrictedNormCokerConj

/-! ### Change-of-group conjugation at the coinvariants level (`subrepUD → subrep_U`) and its
`N`-naturality

The coinvariants companion of the invariants-side
`restrictedH0CoeffNormNormCoker_changeOfGroupIso` / kernel-side
`restrictedH0CoeffNormNormKer_changeOfGroupIso`.  Sibling tasks that transport the
coinvariants leg `restrictedH0CoeffNorm` into the honest `subrep_U`/`G/U` picture
(the `φ` of the `cokernel.map` transport) consume the coinvariants identification
`(subrepUD)_{(G/V)/Q} ≃ (subrep_U)_{G/U}`, and — to tie `φ` to the invariants leg
through the tying norm — the **`N`-naturality square**: the coinvariants and
invariants change-of-group identifications intertwine
`normCoinvariantsToInvariants (subrepUD)` with
`normCoinvariantsToInvariants (subrep_U)`.

Both identifications are assembled exactly as the kernel/cokernel ones, one layer
down from the norm kernels/ranges: the change-of-group relabel equivs
`coinvariantsResEquiv`/`invariantsResEquiv` (at `B := subrepUD`,
`e := (QuotientGroup.quotientQuotientEquivQuotient V U h).symm`) composed with the same-group
rep-iso equivs
`coinvariantsIsoEquiv`/`invariantsIsoEquiv` induced by
`restrictedInfTransCoeffIso` (`Rep.res e.toMonoidHom subrepUD ≅ subrep_U`).  The
`N`-naturality square is then just the composite of the two Foundations coherence
squares `normCoinvariantsToInvariants_res_comm` and
`normCoinvariantsToInvariants_iso_comm`.

NOTE (faithfulness — see the module header `|Q|` obstruction).  This
`N`-naturality square (change-of-group intertwining of the *same* tying norm
`normCoinvariantsToInvariants` on `subrepUD` and `subrep_U`) is the honest,
well-typed compatibility that the `φ`/`ψ`/`hφψ` cokernel-transport consumes.  It
is NOT the `subrepUD`-level tie `restrictedH0CoeffNorm ≫ N_subrepUD = N_subrep_V ≫
restrictedInvCoeffNorm`: that naive square is both ill-typed (its right leg needs
the identity inclusion `(subrep_V)^{G/V} → (subrep_V)^Q`, which the invariants
coefficient-norm leg does not supply) and *false* — off by the index `|Q| = [U:V]`
(applying `N_Q` to the already-`Q`-invariant `N_{G/V} x` multiplies by `|Q|`),
exactly as documented in the module header.  The tie the transport really needs
is this change-of-group `N`-naturality, supplied below. -/
section RestrictedNormCoinvConj

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} (h : V ≤ U)
  [Finite ↑(quotOfQuot V.toSubgroup U.toSubgroup)]
  [Finite ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)]
  (SU : Submodule k (Rep.quotientToInvariants A U.toSubgroup))
  (hU : ∀ g, SU ≤ SU.comap ((Rep.quotientToInvariants A U.toSubgroup).ρ g))

noncomputable instance instFintypeQuotU''' : Fintype (G ⧸ U.toSubgroup) :=
  Fintype.ofFinite _

/-- **The coinvariants-level change-of-group conjugation iso** (`LinearEquiv` form)
`(subrepUD)_{(G/V)/Q} ≃ₗ (subrep_U)_{G/U}`, the coinvariants companion of
`restrictedH0CoeffNormNormCoker_changeOfGroupIso`: compose the change-of-group
coinvariants relabel equiv `coinvariantsResEquiv` (at `B := subrepUD`,
`e := (QuotientGroup.quotientQuotientEquivQuotient V U h).symm`) with the same-group coinvariants
iso
`coinvariantsIsoEquiv` induced by the coefficient rep iso
`restrictedInfTransCoeffIso` (`Rep.res e.toMonoidHom subrepUD ≅ subrep_U`). -/
-- blueprint.tex profinite-cohom:deflation (i) (coinvariants-leg change-of-group conjugation into
-- subrep_U)
noncomputable def restrictedH0CoeffNormCoinvariants_changeOfGroupIso :
    ↑((Rep.coinvariantsFunctor k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).obj
        (subrepUD h SU hU)) ≃ₗ[k]
      ↑((Rep.coinvariantsFunctor k (G ⧸ U.toSubgroup)).obj
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)) :=
  (coinvariantsResEquiv (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
      (toSubgroup_le h)).symm
      (subrepUD h SU hU)).symm.trans
    (coinvariantsIsoEquiv (restrictedInfTransCoeffIso h SU hU))

attribute [implicit_reducible] restrictedH0CoeffNormCoinvariants_changeOfGroupIso

/-- **The invariants-level change-of-group conjugation iso** (`LinearEquiv` form)
`(subrepUD)^{(G/V)/Q} ≃ₗ (subrep_U)^{G/U}`, the invariants companion of the
preceding coinvariants iso (this is the same `LinearEquiv` that
`restrictedH0CoeffNormNormKer_changeOfGroupIso` restricts to the norm kernels and
`restrictedH0CoeffNormNormCoker_changeOfGroupIso` descends to the norm cokernels):
`invariantsResEquiv` composed with `invariantsIsoEquiv (restrictedInfTransCoeffIso …)`. -/
-- blueprint.tex profinite-cohom:deflation (i) (invariants-leg change-of-group conjugation into
-- subrep_U)
noncomputable def restrictedH0CoeffNormInvariants_changeOfGroupIso :
    ↑(ModuleCat.of k (subrepUD h SU hU :
          Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).ρ.invariants) ≃ₗ[k]
      ↑(ModuleCat.of k (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU
          hU).ρ.invariants) :=
  (invariantsResEquiv (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
      (toSubgroup_le h)).symm
      (subrepUD h SU hU)).symm.trans
    (invariantsIsoEquiv (restrictedInfTransCoeffIso h SU hU))

attribute [implicit_reducible] restrictedH0CoeffNormInvariants_changeOfGroupIso

omit [Finite ↥(quotOfQuot V.toSubgroup U.toSubgroup)] in
/-- **`N`-naturality of the change-of-group conjugation** (`subrepUD → subrep_U`):
the coinvariants and invariants change-of-group identifications intertwine the
tying norm `normCoinvariantsToInvariants (subrepUD)` with
`normCoinvariantsToInvariants (subrep_U)`.  This is the honest compatibility that
lets the transported coinvariants leg `φ` tie to the invariants leg `ψ` through
the tying norm (the `hφψ` of the `cokernel.map` transport).  Assembled from the
Foundations change-of-group coherence square `normCoinvariantsToInvariants_res_comm`
and the same-group coherence square `normCoinvariantsToInvariants_iso_comm`. -/
-- blueprint.tex profinite-cohom:deflation (i) (change-of-group N-naturality square, coinv↔inv)
lemma restrictedH0CoeffNormCoinvariants_changeOfGroupIso_norm_comm
    (z : ↑((Rep.coinvariantsFunctor k
        ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).obj
        (subrepUD h SU hU))) :
    restrictedH0CoeffNormInvariants_changeOfGroupIso h SU hU
        ((normCoinvariantsToInvariants (subrepUD h SU hU :
            Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))).hom z)
      = (normCoinvariantsToInvariants
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom
          (restrictedH0CoeffNormCoinvariants_changeOfGroupIso h SU hU z) := by
  change invariantsIsoEquiv (restrictedInfTransCoeffIso h SU hU)
        ((invariantsResEquiv (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
            (toSubgroup_le h)).symm
            (subrepUD h SU hU)).symm
          ((normCoinvariantsToInvariants (subrepUD h SU hU :
              Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup))).hom z))
      = (normCoinvariantsToInvariants
            (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) SU hU)).hom
          (coinvariantsIsoEquiv (restrictedInfTransCoeffIso h SU hU)
            ((coinvariantsResEquiv
                (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
                    (toSubgroup_le h)).symm
                (subrepUD h SU hU)).symm z))
  rw [← normCoinvariantsToInvariants_iso_comm (restrictedInfTransCoeffIso h SU hU)]
  congr 1
  -- the change-of-group (relabel) coherence square, transported across `.symm`
  have hc := normCoinvariantsToInvariants_res_comm
      (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup (toSubgroup_le
          h)).symm (subrepUD h SU hU)
      ((coinvariantsResEquiv (QuotientGroup.quotientQuotientEquivQuotient V.toSubgroup U.toSubgroup
          (toSubgroup_le h)).symm
          (subrepUD h SU hU)).symm z)
  rw [LinearEquiv.apply_symm_apply] at hc
  exact (LinearEquiv.symm_apply_eq _).2 hc.symm

end RestrictedNormCoinvConj

/-! ### The cokernel-side (`Ĥ⁰`, `f₃.τ₁`) outer-leg transport equality (`Q`-invariants picture)

The restricted analogue of the `e_cok` step inside the whole-layer
`CFT.ProfiniteCohomology.normSESδ_deflation_naturality`
(`NormSnakeDeflation.lean:227-240`).  Because
`restrictedNormSnakeHomQ' D = normSnakeHom D.shortExactV Q (restrictedShortExactQ D)`
is LITERALLY the whole-layer `normSnakeHom` at the finite group `G ⧸ V`, subgroup
`Q := quotOfQuot V U`, this outer-leg transport is PURE REUSE of the whole-layer
cokernel-preservation naturality `preserves_cokernel_iso_comp_cokernel_map`
(`Mathlib .../Preserves/Shapes/Kernels.lean:283`), exactly as the whole-layer
proof discharges its `e_cok`.  No new content is fabricated: the term below is the
same `(preserves_cokernel_iso_comp_cokernel_map …).symm` the whole-layer `have
e_cok` uses, instantiated at `hT := D.shortExactV`, `P := Q`,
`hT' := restrictedShortExactQ D`.

The equation TYPE is left INFERRED (as with `restrictedNormSnakeδ_naturalityQ`)
so the internally derived `[Finite ↥Q]` instance of `normSnakeHom`/`normVert`
agrees, avoiding a Fintype-instance mismatch.  Its statement is the `e_cok`
square
  `(restrictedNormSnakeHomQ' D).f₃.τ₁ ≫ (restrictedNormSnakeQL₃X₁Iso D).hom
     = (normSnakeL₃X₁Iso D.shortExactV).hom ≫ cokernel.map N_{subrep_V₁} N_{(subrep_V₁)^Q}
         (h0CoeffNorm subrep_V₁ Q) (invariantsInclToFixed subrep_V₁ Q) _`
in the honest `Q`-invariants presentation (target coker `N_{Rep.quotientToInvariants subrep_V₁ Q}`).
The further change-of-group transport of this coker into the `subrep_U` / `G/U`
picture (via `restrictedNormCokerConjIso` and the objectwise conj coherence
`restrictedH0CoeffNorm_normCoinvariantsToInvariants_conj_coe`) is the remaining
crux of task `…-1-2`; see the `notes` there. -/
section RestrictedNormSnakeCokerLeg

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite (G ⧸ V.toSubgroup)]

-- Kept suppression (TechDebt.md Part I §12): `linter.defProp` asks for `theorem`, which changes
-- the `port-source` signature the textual sigdiff compares; the proof-valued `def` is kept.
set_option linter.defProp false in
/-- **Restricted cokernel-side (`Ĥ⁰`, `f₃.τ₁`) outer-leg transport, `Q`-invariants
picture.**  The `e_cok` analogue for `restrictedNormSnakeHomQ'`: PURE REUSE of the
whole-layer `preserves_cokernel_iso_comp_cokernel_map` at `G ⧸ V`, subgroup
`Q := quotOfQuot V U`.  Type left INFERRED for the Fintype-instance reason noted
above; the statement is the cokernel-side leg square in the honest `Q`-invariants
presentation. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les (cokernel-leg transport, Q-invariants
-- picture)
noncomputable def restrictedNormSnakeQ_e_cok (D : CompatibleRestrictedSES (A := A) h) :=
  (Limits.preserves_cokernel_iso_comp_cokernel_map (G := ShortComplex.π₁)
      (f := normVert (ShortComplex.mk D.fV D.gV D.zeroV))
      (normVert ((ShortComplex.mk D.fV D.gV D.zeroV).map
        (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))))
      (coinvDeflHom D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
        (restrictedShortExactQ D))
      (invDeflHom D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
        (restrictedShortExactQ D))
      (coinvDeflHom_comp_normVert D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
        (restrictedShortExactQ D)).symm).symm

end RestrictedNormSnakeCokerLeg

/-! ### The kernel-side (`Ĥ⁻¹`, `f₀.τ₁`) outer-leg transport equality (`Q`-invariants picture)

The restricted analogue of the `e_ker` step inside the whole-layer
`CFT.ProfiniteCohomology.normSESδ_deflation_naturality`
(`NormSnakeDeflation.lean:227-240`).  Because
`restrictedNormSnakeHomQ' D = normSnakeHom D.shortExactV Q (restrictedShortExactQ D)`
is LITERALLY the whole-layer `normSnakeHom` at the finite group `G ⧸ V`, subgroup
`Q := quotOfQuot V U`, this outer-leg transport is PURE REUSE of the whole-layer
kernel-preservation naturality `kernel_map_comp_preserves_kernel_iso_inv`
(`Mathlib .../Preserves/Shapes/Kernels.lean`), exactly as the whole-layer proof
discharges its `e_ker`.  The term below is the same
`kernel_map_comp_preserves_kernel_iso_inv …` the whole-layer `have e_ker` uses
(NOT `.symm`, unlike the cokernel leg), instantiated at `hT := D.shortExactV`,
`P := Q`, `hT' := restrictedShortExactQ D`.

The equation TYPE is left INFERRED (as with `restrictedNormSnakeδ_naturalityQ`
and `restrictedNormSnakeQ_e_cok`) so the internally derived `[Finite ↥Q]`
instance of `normSnakeHom`/`normVert` agrees, avoiding a Fintype-instance
mismatch.  Its statement is the `e_ker` square
  `kernel.map N_{subrep_V₃} N_{(subrep_V₃)^Q} (h0CoeffNorm subrep_V₃ Q)
     (invariantsInclToFixed subrep_V₃ Q) _ ≫ (restrictedNormSnakeQL₀X₃Iso D).inv
     = (normSnakeL₀X₃Iso D.shortExactV).inv ≫ (restrictedNormSnakeHomQ' D).f₀.τ₃`
in the honest `Q`-invariants presentation (source kernel `N_{Rep.quotientToInvariants subrep_V₃
Q}`).
The further change-of-group transport of this kernel into the `subrep_U` / `G/U`
picture (via `restrictedNormKerConjIso` and the objectwise conj coherence
`restrictedH0CoeffNorm_normCoinvariantsToInvariants_conj_coe`) is the remaining
crux of task `…-1-3`; see the `notes` there. -/
section RestrictedNormSnakeKerLeg

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite (G ⧸ V.toSubgroup)]

-- Kept suppression (TechDebt.md Part I §12): `linter.defProp` asks for `theorem`, which changes
-- the `port-source` signature the textual sigdiff compares; the proof-valued `def` is kept.
set_option linter.defProp false in
/-- **Restricted kernel-side (`Ĥ⁻¹`, `f₀.τ₃`) outer-leg transport, `Q`-invariants
picture.**  The `e_ker` analogue for `restrictedNormSnakeHomQ'`: PURE REUSE of the
whole-layer `kernel_map_comp_preserves_kernel_iso_inv` at `G ⧸ V`, subgroup
`Q := quotOfQuot V U`.  Type left INFERRED for the Fintype-instance reason noted
above; the statement is the kernel-side leg square in the honest `Q`-invariants
presentation. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les (kernel-leg transport, Q-invariants
-- picture)
noncomputable def restrictedNormSnakeQ_e_ker (D : CompatibleRestrictedSES (A := A) h) :=
  Limits.kernel_map_comp_preserves_kernel_iso_inv (G := ShortComplex.π₃)
      (f := normVert (ShortComplex.mk D.fV D.gV D.zeroV))
      (normVert ((ShortComplex.mk D.fV D.gV D.zeroV).map
        (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))))
      (coinvDeflHom D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
        (restrictedShortExactQ D))
      (invDeflHom D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
        (restrictedShortExactQ D))
      (coinvDeflHom_comp_normVert D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
        (restrictedShortExactQ D)).symm

end RestrictedNormSnakeKerLeg

/-! ### The BRIDGE cokernel morphism `cokernel N_{(subrep_V₁)^Q} ⟶ cokernel N_{subrep_U₁}`

Item 2 of the cokernel-leg construction crux (task
`…-3-3-1-2-1-3`).  The cokernel-side outer leg `restrictedNormSnakeQ_e_cok`
lands its target at `cokernel N_{(subrep_V₁)^Q}`, the cokernel of the tying norm
`normCoinvariantsToInvariants` on the honest `Q`-invariants presentation
`(subrep_V₁)^Q = Rep.quotientToInvariants subrep_V₁ Q`.  To transport that cokernel into the
`subrep_U₁ = Rep.subrepresentation (Rep.quotientToInvariants A U) D.SU₁ D.hU₁` picture the
grandparent (`…-1-2`) consumes, we go through `subrepUD` in two honest steps:

1. A genuine `cokernel.map` `cokernel N_{(subrep_V₁)^Q} ⟶ cokernel N_{subrepUD}`,
   induced by the invariants-domain coefficient-norm leg `restrictedInvCoeffNormLE`
   `(subrep_V₁)^Q ⟶ subrepUD`.  The tying square is the **naturality of the norm**
   `normCoinvariantsToInvariants_naturality` at this `(G/V)/Q`-morphism (its
   coinvariants image `p` and invariants image `q` intertwine the two tying
   norms) — the honest, well-typed compatibility recorded in `…-2-1-1`, NOT the
   FALSE `subrepUD`-level `|Q|`-off tie the task author originally posited.
2. Compose with `restrictedNormCokerConjIso h D.SU₁ D.hU₁`
   (`cokernel N_{subrepUD} ≅ cokernel N_{subrep_U₁}`).

Faithfulness: the two source cokernels `cokernel N_{(subrep_V₁)^Q}` and
`cokernel N_{subrepUD}` genuinely differ (`(subrep_V₁)^Q ≠ subrepUD`
categorically, per the module header `|Q|` obstruction), so `BRIDGE` is NOT
`restrictedNormCokerConjIso.hom`; the honest `cokernel.map` of step 1 is the
difference. -/
section RestrictedNormSnakeBridge

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite (G ⧸ V.toSubgroup)]

/-- **The BRIDGE cokernel morphism** `cokernel N_{(subrep_V₁)^Q} ⟶ cokernel
N_{subrep_U₁}` (item 2 of the cokernel-leg construction crux).  Built as the
honest `cokernel.map` induced by the invariants-domain coefficient-norm leg
`restrictedInvCoeffNormLE : (subrep_V₁)^Q ⟶ subrepUD` (tied by the naturality of
the tying norm `normCoinvariantsToInvariants_naturality`), post-composed with the
change-of-group cokernel conjugation `restrictedNormCokerConjIso` (`cokernel
N_{subrepUD} ≅ cokernel N_{subrep_U₁}`).  The two source cokernels differ; see the
section docstring and the module header `|Q|` obstruction. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (BRIDGE cokernel morphism, Q-invariants → G/U picture)
noncomputable def restrictedNormCokerBridge (D : CompatibleRestrictedSES (A := A) h) :
    Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁
            D.hV₁).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup))) ⟶
      Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) D.SU₁ D.hU₁)) :=
  Limits.cokernel.map
      (normCoinvariantsToInvariants.{u, u}
        ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁
            D.hV₁).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup)))
      (normCoinvariantsToInvariants.{u, u}
        (subrepUD.{u, u} h D.SU₁ D.hU₁ :
          Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)))
      ((Rep.coinvariantsFunctor k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁))
      ((Rep.invariantsFunctor k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁))
      (normCoinvariantsToInvariants_naturality
        (restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁)).symm
    ≫ (restrictedNormCokerConjIso h D.SU₁ D.hU₁).hom

/-- **The functor-image-domain BRIDGE cokernel morphism** (task …-3-3-1-2-3).
The SAME morphism as `restrictedNormCokerBridge D`, but with its DOMAIN cokernel
spelled in the *functor-image* form
`cokernel N_(((mk D.fV D.gV D.zeroV).map (quotientToInvariantsFunctor Q)).X₁)`
that the cokernel-side presentation iso `restrictedNormSnakeQL₃X₁Iso D`
(`= normSnakeL₃X₁Iso (restrictedShortExactQ D)`) lands its codomain in, so that
`(restrictedNormSnakeQL₃X₁Iso D).hom ≫ restrictedNormCokerBridge_a D` composes
SYNTACTICALLY (no divergent `isDefEq` at the funcimg↔unfolded object seam).
The funcimg↔unfolded Rep seam is crossed EXACTLY ONCE here, at definition time,
by the cheap Rep-level `eqToHom (rfl : funcimg = unfolded)` inserted before
`restrictedInvCoeffNormLE` (so `Rep.coinvariantsFunctor.map` / `invariantsFunctor.map`
produce legs whose domain is *syntactically* the functor-image coinvariants /
invariants object, matching the funcimg source norm of the `cokernel.map`).
Combined with the universe pin `.{u, u}` on all `normCoinvariantsToInvariants`
(so this and the presentation iso share the module-carrier universe `u`), the
whole composition elaborates cheaply. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (BRIDGE cokernel morphism, functor-image domain, matching the presentation iso)
noncomputable def restrictedNormCokerBridge_a (D : CompatibleRestrictedSES (A := A) h) :
    Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₁)) ⟶
      Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) D.SU₁ D.hU₁)) :=
  Limits.cokernel.map
      (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₁))
      (normCoinvariantsToInvariants.{u, u}
        (subrepUD.{u, u} h D.SU₁ D.hU₁ :
          Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)))
      ((Rep.coinvariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (eqToHom (rfl : ((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor
            (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₁
            = (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁
                D.hV₁).quotientToInvariants
                (quotOfQuot V.toSubgroup U.toSubgroup))
          ≫ restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁))
      ((Rep.invariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (eqToHom (rfl : ((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor
            (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₁
            = (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁
                D.hV₁).quotientToInvariants
                (quotOfQuot V.toSubgroup U.toSubgroup))
          ≫ restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁))
      (normCoinvariantsToInvariants_naturality
        (eqToHom (rfl : ((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor
            (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₁
            = (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁
                D.hV₁).quotientToInvariants
                (quotOfQuot V.toSubgroup U.toSubgroup))
          ≫ restrictedInvCoeffNormLE h D.SV₁ D.SU₁ D.hV₁ D.hU₁ D.hcompat₁)).symm
    ≫ (restrictedNormCokerConjIso h D.SU₁ D.hU₁).hom

/-- **The BRIDGE kernel morphism** `kernel N_{(subrep_V₃)^Q} ⟶ kernel
N_{subrep_U₃}` (item 2 of the kernel-leg construction crux, position 3).  Exact
kernel-side mirror of `restrictedNormCokerBridge`: the `Ĥ⁻¹`/kernel-side outer
leg lands its source at `kernel N_{(subrep_V₃)^Q}`, the kernel of the tying norm
`normCoinvariantsToInvariants` on the honest `Q`-invariants presentation
`(subrep_V₃)^Q = (subrep_V₃).quotientToInvariants Q`.  To transport that kernel
into the `subrep_U₃ = Rep.subrepresentation (Rep.quotientToInvariants A U) D.SU₃ D.hU₃` picture
the grandparent (`…-1-3`) consumes we go through `subrepUD` in two honest steps:

1. A genuine `kernel.map` `kernel N_{(subrep_V₃)^Q} ⟶ kernel N_{subrepUD}`,
   induced by the invariants-domain coefficient-norm leg `restrictedInvCoeffNormLE`
   `(subrep_V₃)^Q ⟶ subrepUD`.  The tying square is the **naturality of the norm**
   `normCoinvariantsToInvariants_naturality` at this `(G/V)/Q`-morphism (its
   coinvariants image `p` and invariants image `q` intertwine the two tying
   norms) — the honest, well-typed compatibility recorded in `…-1-3-1-1`, NOT the
   FALSE `subrepUD`-level `|Q|`-off tie the task author originally posited.
2. Compose with `restrictedNormKerConjIso h D.SU₃ D.hU₃`
   (`kernel N_{subrepUD} ≅ kernel N_{subrep_U₃}`).

Faithfulness: the two source kernels `kernel N_{(subrep_V₃)^Q}` and
`kernel N_{subrepUD}` genuinely differ (`(subrep_V₃)^Q ≠ subrepUD` categorically,
per the module header `|Q|` obstruction), so `BRIDGE` is NOT
`restrictedNormKerConjIso.hom`; the honest `kernel.map` of step 1 is the
difference. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (BRIDGE kernel morphism, Q-invariants → G/U picture)
noncomputable def restrictedNormKerBridge (D : CompatibleRestrictedSES (A := A) h) :
    Limits.kernel (normCoinvariantsToInvariants.{u, u}
        ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃
            D.hV₃).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup))) ⟶
      Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) D.SU₃ D.hU₃)) :=
  Limits.kernel.map
      (normCoinvariantsToInvariants.{u, u}
        ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃
            D.hV₃).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup)))
      (normCoinvariantsToInvariants.{u, u}
        (subrepUD.{u, u} h D.SU₃ D.hU₃ :
          Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)))
      ((Rep.coinvariantsFunctor k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃))
      ((Rep.invariantsFunctor k
          ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃))
      (normCoinvariantsToInvariants_naturality
        (restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃)).symm
    ≫ (restrictedNormKerConjIso h D.SU₃ D.hU₃).hom

/-- **The functor-image-domain BRIDGE kernel morphism** (kernel mirror of
`restrictedNormCokerBridge_a`, position 3).  The SAME morphism as
`restrictedNormKerBridge D`, but with its DOMAIN kernel spelled in the
*functor-image* form
`kernel N_(((mk D.fV D.gV D.zeroV).map (quotientToInvariantsFunctor Q)).X₃)`
(= `(restrictedShortExactQ D).X.X₃`) that the kernel-side presentation iso
`restrictedNormSnakeQL₀X₃Iso D` (`= normSnakeL₀X₃Iso (restrictedShortExactQ D)`)
lands its `.hom` codomain in, so that
`(restrictedNormSnakeQL₀X₃Iso D).hom ≫ restrictedNormKerBridge_a D` composes
SYNTACTICALLY (no divergent `isDefEq` at the funcimg↔unfolded object seam).
The funcimg↔unfolded Rep seam is crossed EXACTLY ONCE here, at definition time,
by the cheap Rep-level `eqToHom (rfl : funcimg = unfolded)` inserted before
`restrictedInvCoeffNormLE` (so `Rep.coinvariantsFunctor.map` / `invariantsFunctor.map`
produce legs whose domain is *syntactically* the functor-image coinvariants /
invariants object, matching the funcimg source norm of the `kernel.map`).
Combined with the universe pin `.{u, u}` on all `normCoinvariantsToInvariants`
(and on `restrictedNormKerConjIso`) so this and the presentation iso share the
module-carrier universe `u`, the whole composition elaborates cheaply. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (BRIDGE kernel morphism, functor-image domain, matching the presentation iso)
noncomputable def restrictedNormKerBridge_a (D : CompatibleRestrictedSES (A := A) h) :
    Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₃)) ⟶
      Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) D.SU₃ D.hU₃)) :=
  Limits.kernel.map
      (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₃))
      (normCoinvariantsToInvariants.{u, u}
        (subrepUD.{u, u} h D.SU₃ D.hU₃ :
          Rep k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)))
      ((Rep.coinvariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (eqToHom (rfl : ((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor
            (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₃
            = (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃
                D.hV₃).quotientToInvariants
                (quotOfQuot V.toSubgroup U.toSubgroup))
          ≫ restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃))
      ((Rep.invariantsFunctor k ((G ⧸ V.toSubgroup) ⧸ quotOfQuot V.toSubgroup U.toSubgroup)).map
        (eqToHom (rfl : ((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor
            (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₃
            = (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃
                D.hV₃).quotientToInvariants
                (quotOfQuot V.toSubgroup U.toSubgroup))
          ≫ restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃))
      (normCoinvariantsToInvariants_naturality
        (eqToHom (rfl : ((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor
            (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₃
            = (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃
                D.hV₃).quotientToInvariants
                (quotOfQuot V.toSubgroup U.toSubgroup))
          ≫ restrictedInvCoeffNormLE h D.SV₃ D.SU₃ D.hV₃ D.hU₃ D.hcompat₃)).symm
    ≫ (restrictedNormKerConjIso h D.SU₃ D.hU₃).hom

end RestrictedNormSnakeBridge

/-! ### The transported cokernel leg `cokernel N_{subrep_V₁} ⟶ cokernel N_{subrep_U₁}`

Item 1 of the cokernel-leg construction crux (task
`…-3-3-1-2-1-2`).  This is the genuine (non-iso) transported cokernel morphism
the grandparent (`…-1-2`) consumes.  As recorded in that task's `notes`, the
LITERAL single-`cokernel.map` recipe (φ = coinvariants leg, ψ = invariants-domain
leg, hφψ a subrepUD-level tie) is UNFAITHFUL / IMPOSSIBLE — it is exactly the
module-header `|Q|` obstruction (the subrepUD tie is off by `|Q| = [U:V]`, which
the blueprint does not assume invertible over a general `CommRing`).  The honest
construction is a COMPOSITE of two honest steps:

* **step A** — the WHOLE-LAYER honest cokernel leg
    `cokernel.map N_{subrep_V₁} N_{(subrep_V₁)^Q} (h0CoeffNorm subrep_V₁ Q)
       (invariantsInclToFixed subrep_V₁ Q) _`,
  whose right leg is the plain identity inclusion `invariantsInclToFixed`
  (the norm is carried by the left leg `h0CoeffNorm`), so its tie
  `normCoinvariantsToInvariants_comp_invariantsInclToFixed` is honest
  (`N_{(G/V)/Q}∘N_Q = N_{G/V}`, NO `|Q|`).  This is the same `cokernel.map` the
  `Q`-invariants outer-leg transport `restrictedNormSnakeQ_e_cok` uses; here it is
  extracted directly (rather than through that equation) to keep the `Fintype`
  instances clean.  Its target coker is `cokernel N_{(subrep_V₁)^Q}` with
  `(subrep_V₁)^Q = Rep.quotientToInvariants subrep_V₁ Q = subrep_V₁.quotientToInvariants Q`.
* **step B** — `restrictedNormCokerBridge D`
  (`cokernel N_{(subrep_V₁)^Q} ⟶ cokernel N_{subrep_U₁}`, the BRIDGE of
  `…-2-1-3`).

Faithfulness: `subrep_V₁ ≠ subrep_U₁` and the composite is genuinely non-iso; no
fabricated isos are introduced. -/
section RestrictedNormCokerLegTransport

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite (G ⧸ V.toSubgroup)]

/-- **The transported cokernel leg** `cokernel N_{subrep_V₁} ⟶ cokernel
N_{subrep_U₁}` (item 1 of the cokernel-leg construction crux).  Built as the
honest step-A `cokernel.map` (left leg the coinvariants coefficient-norm
`h0CoeffNorm subrep_V₁ Q`, right leg the identity inclusion
`invariantsInclToFixed subrep_V₁ Q`, tied by the honest
`normCoinvariantsToInvariants_comp_invariantsInclToFixed`) followed by the BRIDGE
`restrictedNormCokerBridge`.  This is NOT a single `cokernel.map` with a
subrepUD-level tie (that recipe is off by `|Q|`; see the section docstring, the
grandparent `…-1-2` notes, and the module header `|Q|` obstruction). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (transported cokernel leg N_{subrep_V₁} → N_{subrep_U₁}, honest composite)
noncomputable def restrictedNormCokerLegTransport (D : CompatibleRestrictedSES (A := A) h) :
    Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁)) ⟶
      Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) D.SU₁ D.hU₁)) :=
  Limits.cokernel.map
      (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁))
      (normCoinvariantsToInvariants.{u, u}
        ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁
            D.hV₁).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup)))
      (h0CoeffNorm (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁)
        (quotOfQuot V.toSubgroup U.toSubgroup))
      (ModuleCat.ofHom (invariantsInclToFixed
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁)
        (quotOfQuot V.toSubgroup U.toSubgroup)))
      (normCoinvariantsToInvariants_comp_invariantsInclToFixed
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁)
        (quotOfQuot V.toSubgroup U.toSubgroup))
    ≫ restrictedNormCokerBridge D

/-- **The functor-image-form transported cokernel leg** (task …-3-3-1-2-3).
The SAME morphism as `restrictedNormCokerLegTransport D`, routed through the
*functor-image* intermediate cokernel: the whole-layer honest step-A
`cokernel.map N_{subrep_V₁} N_{funcimg X₁}` (right leg the identity inclusion
`invariantsInclToFixed`, tied by `normCoinvariantsToInvariants_comp_invariantsInclToFixed`)
followed by the functor-image BRIDGE `restrictedNormCokerBridge_a`.  Because its
intermediate cokernel is spelled in the functor-image form that the presentation
iso `restrictedNormSnakeQL₃X₁Iso` produces, it composes syntactically with the
`normSnakeCokerLeg_e_cok` cokernel-leg square; and it is DEFINITIONALLY equal to
`restrictedNormCokerLegTransport D` (see `restrictedNormCokerLegTransport_a_eq`).
This lets the deliverable `restrictedNormSnakeCokerLeg_subrepU`
(task …-3-3-1-2-2) conclude without a residual funcimg↔unfolded seam. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (transported cokernel leg, functor-image form, matching the presentation iso)
noncomputable def restrictedNormCokerLegTransport_a (D : CompatibleRestrictedSES (A := A) h) :
    Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁)) ⟶
      Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) D.SU₁ D.hU₁)) :=
  Limits.cokernel.map
      (normCoinvariantsToInvariants.{u, u} (Rep.subrepresentation (Rep.quotientToInvariants A
          V.toSubgroup) D.SV₁ D.hV₁))
      (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₁))
      (h0CoeffNorm (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁)
          (quotOfQuot V.toSubgroup U.toSubgroup))
      (ModuleCat.ofHom (invariantsInclToFixed (Rep.subrepresentation (Rep.quotientToInvariants A
          V.toSubgroup) D.SV₁ D.hV₁)
        (quotOfQuot V.toSubgroup U.toSubgroup)))
      (normCoinvariantsToInvariants_comp_invariantsInclToFixed (Rep.subrepresentation
          (Rep.quotientToInvariants A V.toSubgroup) D.SV₁ D.hV₁)
        (quotOfQuot V.toSubgroup U.toSubgroup))
    ≫ restrictedNormCokerBridge_a D

/-- The functor-image-form leg `restrictedNormCokerLegTransport_a` is the SAME
morphism as the unfolded-form `restrictedNormCokerLegTransport` (they differ only
in the syntactic spelling of the intermediate `Q`-invariants cokernel, which are
definitionally equal via `((…).map (quotientToInvariantsFunctor Q)).X₁
= subrep_V₁.quotientToInvariants Q`).  With the universe pin in place this holds by
`rfl`.  Task …-3-3-1-2-2 uses this to rewrite the deliverable's RHS. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i) (funcimg-form leg = unfolded leg)
theorem restrictedNormCokerLegTransport_a_eq (D : CompatibleRestrictedSES (A := A) h) :
    restrictedNormCokerLegTransport_a D = restrictedNormCokerLegTransport D :=
  rfl

-- `respectTransparency false` (technique 10, as `quotientToInvariantsFunctor` /
-- `normSESdelta` themselves use): the `normCoinvariantsToInvariants` object seam
-- `(quotientToInvariantsFunctor Q).obj subrep_V₁` ≡ `subrep_V₁.quotientToInvariants Q`
-- otherwise sends `isDefEq` into a divergent whnf loop (4M heartbeats / 273s all
-- fail identically — classified per ELABORATION.md meta-rule).
/-- **Abstract cokernel-leg `e_cok` square** (extracted from the whole-layer
`normSESdelta_deflation_naturality`, `NormSnakeDeflation.lean:227`).  Stated over a
general finite group `H` so that the divergent *concrete* `isDefEq` never runs:
the whole-layer proof discharges this square by pure reuse of
`preserves_cokernel_iso_comp_cokernel_map`, and instantiating this abstract lemma
at the finite subquotient `G ⧸ V` substitutes rather than re-checks the defeq
(technique 1/6, ELABORATION.md). -/
-- blueprint.tex profinite-cohom:tate-les (e_cok cokernel-leg square, abstract finite group)
theorem normSnakeCokerLeg_e_cok {H : Type u} [Group H] [Finite H]
    {T : ShortComplex (Rep k H)} (hT : T.ShortExact) (P : Subgroup H) [P.Normal] [Finite P]
    (hT' : (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).ShortExact) :
    (normSnakeHom hT P hT').f₃.τ₁ ≫ (normSnakeL₃X₁Iso hT').hom
      = (normSnakeL₃X₁Iso hT).hom ≫
          Limits.cokernel.map (normCoinvariantsToInvariants.{u, u} T.X₁)
            (normCoinvariantsToInvariants.{u, u}
              (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).X₁) (h0CoeffNorm T.X₁ P)
            (ModuleCat.ofHom (invariantsInclToFixed T.X₁ P))
            (normCoinvariantsToInvariants_comp_invariantsInclToFixed T.X₁ P) :=
  (Limits.preserves_cokernel_iso_comp_cokernel_map (G := ShortComplex.π₁)
      (f := normVert T)
      (normVert (T.map (Rep.quotientToInvariantsFunctor (k := k) P)))
      (coinvDeflHom hT P hT') (invDeflHom hT P hT')
      (coinvDeflHom_comp_normVert hT P hT').symm).symm

/-- **Object bridge for the cokernel-side leg** (technique 1/3, ELABORATION.md).
The honest-`Q` presentation cokernel appears in two definitionally-equal but
syntactically-distinct forms: the *functor-image* form
`((…).map (quotientToInvariantsFunctor Q)).X₁` (universe-annotated `.{u,u}`)
produced by `restrictedNormSnakeQL₃X₁Iso`, and the *unfolded* form
`subrep_V₁.quotientToInvariants Q` (universe-inferred) used by
`restrictedNormCokerBridge`.  The two ends carry deliberately DIFFERENT universe
annotations so that composing `iso.hom ≫ eqToHom this ≫ BRIDGE` matches BOTH
neighbours syntactically — otherwise `isDefEq` unifies through `Rep.ρ` and diverges
(4M heartbeats / 273s, ELABORATION.md meta-rule).  The proof rewrites the cheap
object-level `rfl` and closes on the universe-only residue. -/
theorem restrictedNormSnakeQ_cokObjEq (D : CompatibleRestrictedSES (A := A) h) :
    Limits.cokernel (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₁))
      = Limits.cokernel (normCoinvariantsToInvariants
        ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₁
            D.hV₁).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup))) :=
  rfl

-- NOTE (deliverable `restrictedNormSnakeCokerLeg_subrepU`, task `…-3-3-1-2-2`).
-- The final cokernel-side outer-leg transport equality
--   `(restrictedNormSnakeHomQ' D).f₃.τ₁ ≫ (restrictedNormSnakeQL₃X₁Iso D).hom
--        ≫ restrictedNormCokerBridge_a D
--      = (normSnakeL₃X₁Iso D.shortExactV).hom ≫ restrictedNormCokerLegTransport D`
-- is now reachable, via three committed, compiling ingredients:
--   * `normSnakeCokerLeg_e_cok` — the abstract (general finite group) `e_cok`
--     square, so the honest-`Q` half instantiates by substitution;
--   * `restrictedNormCokerBridge_a` — the functor-image-DOMAIN BRIDGE, matching the
--     presentation iso's codomain form, so `iso.hom ≫ restrictedNormCokerBridge_a D`
--     composes syntactically;
--   * `restrictedNormCokerLegTransport_a_eq : …_a D = restrictedNormCokerLegTransport D`.
-- RESOLVED (task `…-3-3-1-2-3`): the earlier divergence at the `iso ↦ bridge`
-- junction was a UNIVERSE collapse — the presentation iso lives at Rep
-- module-carrier universe `u₂ = u` (`Limits.cokernel.{u, u+1}`) while
-- `restrictedNormCokerConjIso`/`…Bridge` had left `u₂` unconstrained, so Lean
-- defaulted it to `0` (`Limits.cokernel.{0, …}`); composing the two different
-- `Limits.cokernel` universe instantiations forced the divergent `isDefEq`/`whnf`.
-- Pinning `u₂ = u` with the `.{u, u}` annotations above (and the funcimg-domain
-- `restrictedNormCokerBridge_a`) makes the whole composition — and the `rfl`
-- proof of `restrictedNormCokerLegTransport_a_eq` — elaborate cheaply.

/-- **Restricted cokernel-side (`Ĥ⁰`, `f₃.τ₁`) outer-leg transport equality into
the `subrep_U` / `G/U` picture** (deliverable of task `…-3-3-1-2-2`, the crux ★).
The cokernel-side outer leg `f₃.τ₁` of the change-of-group snake morphism
`restrictedNormSnakeHomQ' D`, composed with the honest-`Q` presentation iso
`restrictedNormSnakeQL₃X₁Iso D` and the functor-image BRIDGE
`restrictedNormCokerBridge_a D`, equals the whole-layer presentation iso
`normSnakeL₃X₁Iso D.shortExactV` followed by the honest transported cokernel leg
`restrictedNormCokerLegTransport D`.

Proof route (per the task/prerequisite `…-3-3-1-2-3` notes): the first two LHS
factors are exactly the abstract cokernel-leg `e_cok` square
`normSnakeCokerLeg_e_cok` (a pure-reuse instance of
`preserves_cokernel_iso_comp_cokernel_map`) at the finite subquotient
`H := G ⧸ V`, `P := Q := quotOfQuot V U`, `hT' := restrictedShortExactQ D`;
rewriting by it and reassociating turns the LHS into the whole-layer iso followed
by `step-A cokernel.map ≫ restrictedNormCokerBridge_a D`, which is definitionally
`restrictedNormCokerLegTransport_a D = restrictedNormCokerLegTransport D`.  The
functor-image spellings of `restrictedNormCokerBridge_a` /
`restrictedNormCokerLegTransport_a` (matching the presentation iso's codomain
form, universe-pinned `.{u, u}`) make the whole composition — hence the closing
`rfl` — elaborate under budget, avoiding the funcimg↔unfolded seam divergence. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les
--   (cokernel-side outer-leg transport, Q-invariants → subrep_U/G⧸U picture)
theorem restrictedNormSnakeCokerLeg_subrepU (D : CompatibleRestrictedSES (A := A) h) :
    (restrictedNormSnakeHomQ' D).f₃.τ₁ ≫ (restrictedNormSnakeQL₃X₁Iso D).hom
        ≫ restrictedNormCokerBridge_a D
      = (normSnakeL₃X₁Iso D.shortExactV).hom ≫ restrictedNormCokerLegTransport D := by
  rw [← Category.assoc,
      show (restrictedNormSnakeHomQ' D).f₃.τ₁ ≫ (restrictedNormSnakeQL₃X₁Iso D).hom = _ from
        normSnakeCokerLeg_e_cok D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
          (restrictedShortExactQ D),
      Category.assoc, ← restrictedNormCokerLegTransport_a_eq]
  rfl

end RestrictedNormCokerLegTransport

/-! ### The transported kernel leg `kernel N_{subrep_V₃} ⟶ kernel N_{subrep_U₃}`

Item 1 of the kernel-leg construction crux (task `…-3-3-1-3-1-2`).  Exact
kernel-side mirror of `restrictedNormCokerLegTransport`, at position 3.  As
recorded in the grandparent (`…-1-3`) and this task's `notes`, the LITERAL
single-`kernel.map` recipe (φ = coinvariants leg `restrictedH0CoeffNorm`, ψ =
invariants-domain leg `restrictedInvCoeffNormLE`, hφψ a subrepUD-level tie) is
UNFAITHFUL / IMPOSSIBLE — it is exactly the module-header `|Q|` obstruction (the
subrepUD tie is off by `|Q| = [U:V]`, and its right leg is not even well-typed).
The honest construction is a COMPOSITE of two honest steps:

* **step A** — the WHOLE-LAYER honest kernel leg
    `kernel.map N_{subrep_V₃} N_{(subrep_V₃)^Q} (h0CoeffNorm subrep_V₃ Q)
       (invariantsInclToFixed subrep_V₃ Q) _`,
  whose right leg is the plain identity inclusion `invariantsInclToFixed`
  (the norm is carried by the left leg `h0CoeffNorm`), so its tie
  `normCoinvariantsToInvariants_comp_invariantsInclToFixed` is honest
  (`N_{(G/V)/Q}∘N_Q = N_{G/V}`, NO `|Q|`).  Its target kernel is
  `kernel N_{(subrep_V₃)^Q}` with
  `(subrep_V₃)^Q = Rep.quotientToInvariants subrep_V₃ Q = subrep_V₃.quotientToInvariants Q`.
* **step B** — `restrictedNormKerBridge D`
  (`kernel N_{(subrep_V₃)^Q} ⟶ kernel N_{subrep_U₃}`, the BRIDGE of `…-3-1-3`).

Faithfulness: `subrep_V₃ ≠ subrep_U₃` and the composite is genuinely non-iso; no
fabricated isos are introduced. -/
section RestrictedNormKerLegTransport

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite (G ⧸ V.toSubgroup)]

/-- **The transported kernel leg** `kernel N_{subrep_V₃} ⟶ kernel
N_{subrep_U₃}` (item 1 of the kernel-leg construction crux, position 3).  Built
as the honest step-A `kernel.map` (left leg the coinvariants coefficient-norm
`h0CoeffNorm subrep_V₃ Q`, right leg the identity inclusion
`invariantsInclToFixed subrep_V₃ Q`, tied by the honest
`normCoinvariantsToInvariants_comp_invariantsInclToFixed`) followed by the BRIDGE
`restrictedNormKerBridge`.  This is NOT a single `kernel.map` with a
subrepUD-level tie (that recipe is off by `|Q|` and ill-typed; see the section
docstring, the grandparent `…-1-3` notes, and the module header `|Q|`
obstruction). -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (transported kernel leg N_{subrep_V₃} → N_{subrep_U₃}, honest composite)
noncomputable def restrictedNormKerLegTransport (D : CompatibleRestrictedSES (A := A) h) :
    Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃)) ⟶
      Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) D.SU₃ D.hU₃)) :=
  Limits.kernel.map
      (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃))
      (normCoinvariantsToInvariants.{u, u}
        ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃
            D.hV₃).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup)))
      (h0CoeffNorm (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃)
        (quotOfQuot V.toSubgroup U.toSubgroup))
      (ModuleCat.ofHom (invariantsInclToFixed
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃)
        (quotOfQuot V.toSubgroup U.toSubgroup)))
      (normCoinvariantsToInvariants_comp_invariantsInclToFixed
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃)
        (quotOfQuot V.toSubgroup U.toSubgroup))
    ≫ restrictedNormKerBridge D

/-- **The functor-image-form transported kernel leg** (kernel mirror of
`restrictedNormCokerLegTransport_a`, position 3).  The SAME morphism as
`restrictedNormKerLegTransport D`, routed through the *functor-image*
intermediate kernel: the whole-layer honest step-A
`kernel.map N_{subrep_V₃} N_{funcimg X₃}` (right leg the identity inclusion
`invariantsInclToFixed`, tied by `normCoinvariantsToInvariants_comp_invariantsInclToFixed`)
followed by the functor-image BRIDGE `restrictedNormKerBridge_a`.  Because its
intermediate kernel is spelled in the functor-image form that the presentation
iso `restrictedNormSnakeQL₀X₃Iso` produces, it composes syntactically with the
kernel-leg square; and it is DEFINITIONALLY equal to `restrictedNormKerLegTransport D`
(see `restrictedNormKerLegTransport_a_eq`).  This lets the deliverable
`restrictedNormSnakeKerLeg_subrepU` (task …-1-3-2) conclude without a residual
funcimg↔unfolded seam. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i)
--   (transported kernel leg, functor-image form, matching the presentation iso)
noncomputable def restrictedNormKerLegTransport_a (D : CompatibleRestrictedSES (A := A) h) :
    Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃)) ⟶
      Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (Rep.subrepresentation (Rep.quotientToInvariants A U.toSubgroup) D.SU₃ D.hU₃)) :=
  Limits.kernel.map
      (normCoinvariantsToInvariants.{u, u} (Rep.subrepresentation (Rep.quotientToInvariants A
          V.toSubgroup) D.SV₃ D.hV₃))
      (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₃))
      (h0CoeffNorm (Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃)
          (quotOfQuot V.toSubgroup U.toSubgroup))
      (ModuleCat.ofHom (invariantsInclToFixed (Rep.subrepresentation (Rep.quotientToInvariants A
          V.toSubgroup) D.SV₃ D.hV₃)
        (quotOfQuot V.toSubgroup U.toSubgroup)))
      (normCoinvariantsToInvariants_comp_invariantsInclToFixed (Rep.subrepresentation
          (Rep.quotientToInvariants A V.toSubgroup) D.SV₃ D.hV₃)
        (quotOfQuot V.toSubgroup U.toSubgroup))
    ≫ restrictedNormKerBridge_a D

attribute [implicit_reducible] restrictedNormKerLegTransport_a

/-- The functor-image-form leg `restrictedNormKerLegTransport_a` is the SAME
morphism as the unfolded-form `restrictedNormKerLegTransport` (they differ only
in the syntactic spelling of the intermediate `Q`-invariants kernel, which are
definitionally equal via `((…).map (quotientToInvariantsFunctor Q)).X₃
= subrep_V₃.quotientToInvariants Q`).  With the universe pin in place this holds by
`rfl`.  Task …-1-3-2 uses this to rewrite the deliverable's RHS. -/
-- blueprint.tex cf:flexibility / profinite-cohom:deflation (i) (funcimg-form leg = unfolded leg)
theorem restrictedNormKerLegTransport_a_eq (D : CompatibleRestrictedSES (A := A) h) :
    restrictedNormKerLegTransport_a D = restrictedNormKerLegTransport D :=
  rfl

/-- **Object bridge for the kernel-side leg** (technique 1/3, ELABORATION.md).
Exact position-3 / kernel mirror of `restrictedNormSnakeQ_cokObjEq`.  The honest-`Q`
presentation kernel appears in two definitionally-equal but syntactically-distinct
forms: the *functor-image* form `((…).map (quotientToInvariantsFunctor Q)).X₃`
(universe-annotated `.{u,u}`, = `(restrictedShortExactQ D).X.X₃`) produced by
`restrictedNormSnakeQL₀X₃Iso`'s `.hom` codomain / `restrictedNormSnakeQ_e_ker`,
and the *unfolded* form `subrep_V₃.quotientToInvariants Q` (universe-inferred) used
as the source of `restrictedNormKerBridge`.  Composing
`(restrictedNormSnakeQL₀X₃Iso D).hom ≫ restrictedNormKerBridge D` directly forces
`isDefEq` to unify these two kernels, which unfolds `Rep.ρ` elementwise over the
concrete `((G⧸V)⧸Q)` and DIVERGES (4M heartbeats / ~267s, ELABORATION.md meta-rule
⇒ divergent; anti-pattern C / technique 12).  Splicing `eqToHom this` between the
two neighbours makes the composite typecheck syntactically — the underlying rep
object identity is a CHEAP `rfl` (technique 3: prove the object identity by the
cheap `.X₃`-level `rfl`, NOT by unifying the kernels), so no diamond is reduced
and the parent's statement elaborates at ≤400k heartbeats. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les
--   (kernel-leg object bridge, Q-invariants → unfolded)
theorem restrictedNormSnakeQ_kerObjEq (D : CompatibleRestrictedSES (A := A) h) :
    Limits.kernel (normCoinvariantsToInvariants.{u, u}
        (((ShortComplex.mk D.fV D.gV D.zeroV).map (Rep.quotientToInvariantsFunctor (k := k)
          (quotOfQuot V.toSubgroup U.toSubgroup))).X₃))
      = Limits.kernel (normCoinvariantsToInvariants
        ((Rep.subrepresentation (Rep.quotientToInvariants A V.toSubgroup) D.SV₃
            D.hV₃).quotientToInvariants
          (quotOfQuot V.toSubgroup U.toSubgroup))) :=
  rfl

-- NOTE (prerequisite `class-formations-2-flexfamily-hyp-…-1-3-2-1-2-1`, kernel seam).
-- `restrictedNormSnakeQ_kerObjEq` is the position-3 / kernel mirror of
-- `restrictedNormSnakeQ_cokObjEq`: it OWNS the CHEAP object-level `rfl`
-- `((mk).map QIF).X₃ = subrep_V₃.quotientToInvariants Q` (technique 1), so the
-- LHS junction `(restrictedNormSnakeQL₀X₃Iso D).hom ≫ eqToHom (…)` (functor-image
-- ↔ functor-image) typechecks cheaply.
-- RESOLVED (form B done at the source — kernel mirror of the cokernel `_a`
-- route).  The eqToHom RIGHT junction `eqToHom (kerObjEq) ≫ restrictedNormKerBridge D`
-- is no longer needed: `restrictedNormKerBridge_a` (above) restates the BRIDGE
-- SOURCE natively in the functor-image `((mk).map QIF).X₃` spelling that the
-- presentation iso `restrictedNormSnakeQL₀X₃Iso D`'s `.hom` codomain produces, so
-- `(restrictedNormSnakeQL₀X₃Iso D).hom ≫ restrictedNormKerBridge_a D` composes two
-- SYNTACTICALLY identical objects and no divergent defeq runs.  The funcimg↔unfolded
-- Rep seam is crossed exactly ONCE, at definition time, by the cheap Rep-level
-- `eqToHom (rfl : ((mk).map QIF).X₃ = subrep_V₃.quotientToInvariants Q)` inserted
-- before `restrictedInvCoeffNormLE`.  The MISSING mirror step (why session 1's
-- form-B `.{u,u}` pin diverged) was the universe pin on `restrictedNormKerConjIso`:
-- pinning it `.{u,u}` (as `restrictedNormCokerConjIso` already was) aligns the
-- conj-iso composition universe with the pinned funcimg kernel bridge; without it
-- the `≫ …KerConjIso.hom` junction diverged (4M heartbeats / 285s, confirmed loop).
-- `restrictedNormKerLegTransport_a` / `restrictedNormKerLegTransport_a_eq` (the
-- rfl tie back to the unfolded transport) mirror the cokernel side, so the parent
-- `restrictedNormSnakeKerLeg_subrepU` (task …-1-3-2) can conclude via a
-- `normSnakeKerLeg_e_ker`-driven rewrite exactly as `restrictedNormSnakeCokerLeg_subrepU`
-- does — with no residual funcimg↔unfolded seam.

-- `respectTransparency false` reason is dual to the cokernel twin
-- `normSnakeCokerLeg_e_cok`: the `normCoinvariantsToInvariants` object seam
-- `(quotientToInvariantsFunctor Q).obj subrep_V₃` ≡ `subrep_V₃.quotientToInvariants Q`
-- otherwise sends `isDefEq` into a divergent whnf loop.  Stated abstractly over a
-- general finite group `H` so the divergent *concrete* `isDefEq` never runs.
/-- **Abstract kernel-leg `e_ker` square** (extracted from the whole-layer
`normSESδ_deflation_naturality`, `NormSnakeDeflation.lean:234`).  Position-3 /
kernel mirror of `normSnakeCokerLeg_e_cok`.  Stated over a general finite group
`H` so that the divergent *concrete* `isDefEq` never runs: the whole-layer proof
discharges this square by pure reuse of `kernel_map_comp_preserves_kernel_iso_inv`,
and instantiating this abstract lemma at the finite subquotient `G ⧸ V` substitutes
rather than re-checks the defeq (technique 1/6, ELABORATION.md). -/
-- blueprint.tex profinite-cohom:tate-les (e_ker kernel-leg square, abstract finite group)
theorem normSnakeKerLeg_e_ker {H : Type u} [Group H] [Finite H]
    {T : ShortComplex (Rep k H)} (hT : T.ShortExact) (P : Subgroup H) [P.Normal] [Finite P]
    (hT' : (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).ShortExact) :
    Limits.kernel.map (normCoinvariantsToInvariants.{u, u} T.X₃)
          (normCoinvariantsToInvariants.{u, u}
            (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).X₃) (h0CoeffNorm T.X₃ P)
          (ModuleCat.ofHom (invariantsInclToFixed T.X₃ P))
          (normCoinvariantsToInvariants_comp_invariantsInclToFixed T.X₃ P)
        ≫ (normSnakeL₀X₃Iso hT').inv
      = (normSnakeL₀X₃Iso hT).inv ≫ (normSnakeHom hT P hT').f₀.τ₃ :=
  Limits.kernel_map_comp_preserves_kernel_iso_inv (G := ShortComplex.π₃)
      (f := normVert T)
      (normVert (T.map (Rep.quotientToInvariantsFunctor (k := k) P)))
      (coinvDeflHom hT P hT') (invDeflHom hT P hT')
      (coinvDeflHom_comp_normVert hT P hT').symm

/-- **Abstract kernel-leg `e_ker` square, `hom`-form** (position-3 / kernel mirror
of `normSnakeCokerLeg_e_cok`, which is natively `hom`-oriented).  Mathlib only
provides the `inv`-oriented `kernel_map_comp_preserves_kernel_iso_inv`; this is its
`hom` transpose, obtained by cancelling the presentation-iso `hom ≫ inv` pairs on
the *leg* side (target/source `L₀.X₃` objects, cheap defeq).  This orientation is
what the deliverable `restrictedNormSnakeKerLeg_subrepU` consumes: keeping the
downstream presentation iso `hom` ATTACHED to the leg (rather than cancelling it
against the transport's `inv`) is what avoids the divergent bare `K ≫ BRIDGE`
compose that the `inv`-form route hit at `Iso.inv_hom_id_assoc`. -/
-- blueprint.tex profinite-cohom:tate-les (e_ker kernel-leg square, hom-form, abstract finite group)
theorem normSnakeKerLeg_e_ker_hom {H : Type u} [Group H] [Finite H]
    {T : ShortComplex (Rep k H)} (hT : T.ShortExact) (P : Subgroup H) [P.Normal] [Finite P]
    (hT' : (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).ShortExact) :
    (normSnakeHom hT P hT').f₀.τ₃ ≫ (normSnakeL₀X₃Iso hT').hom
      = (normSnakeL₀X₃Iso hT).hom ≫
          Limits.kernel.map (normCoinvariantsToInvariants.{u, u} T.X₃)
            (normCoinvariantsToInvariants.{u, u}
              (T.map (Rep.quotientToInvariantsFunctor (k := k) P)).X₃) (h0CoeffNorm T.X₃ P)
            (ModuleCat.ofHom (invariantsInclToFixed T.X₃ P))
            (normCoinvariantsToInvariants_comp_invariantsInclToFixed T.X₃ P) := by
  rw [← cancel_mono (normSnakeL₀X₃Iso hT').inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Category.assoc, normSnakeKerLeg_e_ker hT P hT', Iso.hom_inv_id_assoc]

/-- **Restricted kernel-side (`Ĥ⁻¹`, `f₀.τ₃`) outer-leg transport equality into
the `subrep_U` / `G/U` picture** (deliverable of task `…-1-3-2`, the crux ★).
Exact position-3 / kernel mirror of `restrictedNormSnakeCokerLeg_subrepU`.  The
kernel-side outer leg `f₀.τ₃` of the change-of-group snake morphism
`restrictedNormSnakeHomQ' D`, composed with the honest-`Q` presentation iso
`restrictedNormSnakeQL₀X₃Iso D` and the functor-image BRIDGE
`restrictedNormKerBridge_a D`, equals the whole-layer presentation iso
`normSnakeL₀X₃Iso D.shortExactV` followed by the honest transported kernel leg
`restrictedNormKerLegTransport D`.

Proof route (exact mirror of the cokernel deliverable / prerequisite `…-1-3-2-1`
notes): the first two LHS factors `f₀.τ₃ ≫ (restrictedNormSnakeQL₀X₃Iso D).hom` are
exactly the LHS of the abstract kernel-leg `e_ker` square (hom-form)
`normSnakeKerLeg_e_ker_hom` (a pure-reuse transpose of
`kernel_map_comp_preserves_kernel_iso_inv`) at the finite subquotient
`H := G ⧸ V`, `P := Q := quotOfQuot V U`, `hT' := restrictedShortExactQ D`;
rewriting by it and reassociating turns the LHS into the whole-layer iso followed
by `step-A kernel.map ≫ restrictedNormKerBridge_a D`, which is definitionally
`restrictedNormKerLegTransport_a D = restrictedNormKerLegTransport D`.  The
functor-image spellings of `restrictedNormKerBridge_a` /
`restrictedNormKerLegTransport_a` (matching the presentation iso's codomain form,
universe-pinned `.{u, u}`) make the whole composition — hence the closing `rfl` —
elaborate under budget, avoiding the funcimg↔unfolded seam divergence. -/
-- blueprint.tex cf:flexibility / profinite-cohom:tate-les
--   (kernel-side outer-leg transport, Q-invariants → subrep_U/G⧸U picture)
theorem restrictedNormSnakeKerLeg_subrepU (D : CompatibleRestrictedSES (A := A) h) :
    (restrictedNormSnakeHomQ' D).f₀.τ₃ ≫ (restrictedNormSnakeQL₀X₃Iso D).hom
        ≫ restrictedNormKerBridge_a D
      = (normSnakeL₀X₃Iso D.shortExactV).hom ≫ restrictedNormKerLegTransport D := by
  -- `rewrite` (not `rw`): none of the closing is done by `rw`'s reducible auto-`rfl`,
  -- which on this composite compares the full `kernel.map` terms and stalls (~300k
  -- heartbeats).  We reassociate to `iso.hom ≫ (step-A kernel.map ≫ BRIDGE_a)`.
  rewrite [← Category.assoc,
      show (restrictedNormSnakeHomQ' D).f₀.τ₃ ≫ (restrictedNormSnakeQL₀X₃Iso D).hom = _ from
        normSnakeKerLeg_e_ker_hom D.shortExactV (quotOfQuot V.toSubgroup U.toSubgroup)
          (restrictedShortExactQ D),
      Category.assoc]
  -- Peel the shared `normSnakeL₀X₃Iso.hom` prefix and route the tail through the
  -- funcimg-form leg identity `restrictedNormKerLegTransport_a_eq`, leaving the goal
  -- `step-A kernel.map ≫ BRIDGE_a = restrictedNormKerLegTransport_a D`.
  refine congrArg (fun m => (normSnakeL₀X₃Iso D.shortExactV).hom ≫ m)
    (Eq.trans ?_ (restrictedNormKerLegTransport_a_eq D))
  -- The `e_ker_hom` step-A `kernel.map` carries its left object as the short-complex
  -- projection `(ShortComplex.mk …).X₃`; `restrictedNormKerLegTransport_a`'s step-A
  -- spells it as `subrep_V₃` directly.  They agree by the structure projection (iota),
  -- which `dsimp` performs *structurally* after unfolding `restrictedNormKerLegTransport_a`
  -- — without the divergent full-transparency `normCoinvariantsToInvariants`/`Rep.ρ`
  -- unfolding a bare `rfl` would trigger.
  dsimp only [restrictedNormKerLegTransport_a]

end RestrictedNormKerLegTransport

/-! ### Transported δ-naturality in the `subrep_U`/`G-U` picture (Q-leg-transport form)

Assembly of the second (final) covering child
`class-formations-2-flexfamily-hyp-3-3-4-2-1-2-1-2-1-1-3-3-2`.  This lemma
assembles the two landed ingredients of sibling `…-3-3-1` (the transported
cokernel/kernel leg equalities `restrictedNormSnakeCokerLeg_subrepU` /
`restrictedNormSnakeKerLeg_subrepU`) with the raw `Q`-invariants δ-naturality
square `restrictedNormSnakeδ_naturalityQ` (bullet 1 of the parent) into the
transported δ-naturality identity in the `subrep_U` presentation.

Concretely it moves the whole-layer template shape of
`CFT.ProfiniteCohomology.normSESδ_deflation_naturality` down to the restricted
setting: the `G/V`-layer norm-SES connecting map `normSESδ D.shortExactV`
post-composed with the transported cokernel leg
`restrictedNormCokerLegTransport D` equals the kernel change-of-group map into
the honest `Q`-invariants presentation, followed by the `Q`-invariants-layer
norm-SES connecting map `normSESδ (restrictedShortExactQ D)` and the cokernel
change-of-group BRIDGE `restrictedNormCokerBridge_a D`.

This is the snake-transport half of the parent deliverable, machine-checked and
`sorry`-free.  The *remaining* half — reconciling the `Q`-invariants target
`normSESδ (restrictedShortExactQ D)` (living over `(G/V)/Q = subrepUD`) with the
`G/U`-layer `tateδ` via the deflation-Tate identifications and the Tate-level
change-of-group transport `restrictedInfTransTateIso_δ_naturality` — is the
separate follow-up child `…-3-3-2-1` (see this task's notes). -/
section RestrictedNormSnakeδSubrepU

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}
  {V U : OpenNormalSubgroup G} {h : V ≤ U}
  [Finite (G ⧸ V.toSubgroup)]

-- blueprint.tex cf:flexibility / profinite-cohom:tate-les
--   (transported δ-naturality, subrep_U presentation, Q-leg-transport form)
-- Heartbeat bump + `respectTransparency false`: the `rw [← hcok, reassoc_of% hQ]`
-- unification navigates the heavy `normCoinvariantsToInvariants` cokernel/kernel
-- presentation object seam (`(quotientToInvariantsFunctor Q).obj subrep_V₁` ≡
-- `subrep_V₁.quotientToInvariants Q`) that the transport API does not cover
-- (ELABORATION.md meta-rule / technique 10), exactly as the module's
-- `normSESδ`/`normSnakeδ`/leg-transport defs manage it.
set_option maxHeartbeats 600000 in
-- MEASURED budget (hygiene-heartbeats-27-1): times out at `whnf` at 400000, passes at 600000
-- (lowered from 800000). Residual cost is the funcimg↔subrep_U↔G/U norm-spelling `isDefEq` seam
-- (respectTransparency-false toggle below); TRANSPORT-API.md does not cover this junction.
set_option backward.isDefEq.respectTransparency false in
/-- **Transported δ-naturality in the `subrep_U` presentation** (Q-leg-transport
form).  Restricted analogue of the whole-layer
`CFT.ProfiniteCohomology.normSESδ_deflation_naturality`, assembled from
`restrictedNormSnakeδ_naturalityQ` and the two outer-leg presentation-coherence
equalities `restrictedNormSnakeCokerLeg_subrepU` /
`restrictedNormSnakeKerLeg_subrepU`.  The right-hand side keeps the target in the
honest `Q`-invariants presentation (`normSESδ (restrictedShortExactQ D)`), the
picture where the identity holds; the further transport to the `G/U`-layer
`tateδ` (the last mile of the parent deliverable) is the follow-up child
`…-3-3-2-1`. -/
theorem restrictedNormSnakeδ_naturality_QLegTransport
    (D : CompatibleRestrictedSES (A := A) h) :
    normSESδ D.shortExactV ≫ restrictedNormCokerLegTransport D
      = ((normSnakeL₀X₃Iso D.shortExactV).inv
            ≫ (restrictedNormSnakeHomQ' D).f₀.τ₃ ≫ (restrictedNormSnakeQL₀X₃Iso D).hom)
          ≫ normSESδ (restrictedShortExactQ D) ≫ restrictedNormCokerBridge_a D := by
  have hcok := restrictedNormSnakeCokerLeg_subrepU D
  have hQ := restrictedNormSnakeδ_naturalityQ D
  -- Align the `Q`-presentation isos of `hcok`/goal with the `normSnakeL…Iso …`
  -- primitives that `unfold normSESδ` produces on the `Q`-invariants target.
  simp only [restrictedNormSnakeQL₀X₃Iso, restrictedNormSnakeQL₃X₁Iso] at hcok ⊢
  unfold normSESδ normSnakeδ
  simp only [Category.assoc]
  -- `← hcok`: rewrite the source cokernel leg `iV3.hom ≫ CLT` back to
  -- `f₃.τ₁ ≫ (L₃X₁Q).hom ≫ CB`; `reassoc_of% hQ`: apply the `Q`-square to move
  -- `(normSnakeInput V).δ ≫ f₃.τ₁` to `f₀.τ₃ ≫ (normSnakeInput Q).δ`.
  rw [← hcok, reassoc_of% hQ]
  -- cancel the `(L₀X₃Q).hom ≫ (L₀X₃Q).inv` inserted between the kernel leg and the
  -- `Q`-invariants connecting map.
  simp only [Iso.hom_inv_id_assoc]

end RestrictedNormSnakeδSubrepU

end RestrictedNormSnake

end CFT.ClassFormations
