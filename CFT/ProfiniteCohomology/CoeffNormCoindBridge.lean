/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TateCorInvariants
import CFT.ProfiniteCohomology.TateCorCoinvariants
import CFT.ProfiniteCohomology.HomologyCoindIsoCoinf
import CFT.ProfiniteCohomology.Deflation

/-!
# The coefficient norm intertwines the two coinduction bridges (route A)

For a **finite** group `Q`, a subgroup `K : Subgroup Q`, a normal subgroup
`N : Subgroup Q` with `N ≤ K`, and coefficients `B : Rep k Q`, this file proves
the pure `Rep`-level compatibility that the coefficient norm `coeffNorm`
(`N_N : A_N → A^N`, `Deflation.lean`) intertwines the coinvariants-side
coinduction bridge `coindCoinvIso` (`TateCorCoinvariants.lean`) with the
invariants-side coinduction bridge `coindFixedIso` (`TateCorInvariants.lean`).

This is the coefficient half ("route A") of the negative-degree
Shapiro/deflation square: applying the norm `N_N` and then the invariants coind
bridge equals applying the coinvariants coind bridge and then the layer norm
coinduced up to `Q ⧸ N`.

## Main declarations

* `CFT.ProfiniteCohomology.normEndo_coind_apply` — the coefficient identity
  `(N_N w)(g) = N_N(w(g))` on the underlying `B.V`-valued coinduced functions,
  matched termwise through the `N`-normal conjugation reindexing.
* `CFT.ProfiniteCohomology.coindCoinvIso_hom_apply` — the element-level readoff of
  the (opaque, `Ind`-route) bridge `coindCoinvIso` (deferred; proof task).
* `CFT.ProfiniteCohomology.coeffNorm_coindCoinvIso_coindFixedIso_compat` — the main
  route-A morphism identity.

-- blueprint.tex profinite-cohom:functor-limit (c) (coefficient norm intertwines the coind bridges)
-/

open CategoryTheory Rep Representation CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

-- Route P (p15-finite-refactor-6-4): hypothesis binder [Fintype Q] -> [Finite Q];
-- enumerations are supplied by the proof-internal Fintype.ofFinite local instances below.
variable {k Q : Type u} [CommRing k] [Group Q] [Finite Q]
  (B : Rep k Q) (K N : Subgroup Q) [N.Normal]

noncomputable local instance instFintypeNCoeffNormBridge : Fintype ↥N := Fintype.ofFinite _
noncomputable local instance instFintypeQuotNCoeffNormBridge : Fintype (Q ⧸ N) :=
  Fintype.ofFinite _
noncomputable local instance instFintypeCorLayerCoeffNormBridge :
    Fintype ↥(corLayerSubgroup K N) := Fintype.ofFinite _

open CoindFixed

/-- **Coefficient-norm identity on the coinduced module.**  For `w` in the coinduced
module `Wmod = Coind_K^Q(Res_K B)`, the underlying `B.V`-value at `g : Q` of the
`N`-norm `N_N w` (computed in `Wmod`) equals the `N`-norm of the value `w(g)`
(computed in `B`).  The two are matched termwise by the conjugation reindexing
`n ↦ g n g⁻¹` of `N` (normal in `Q`), using the coinduction (`K`-equivariance)
property of `w` with `N ≤ K`. -/
-- blueprint.tex profinite-cohom:functor-limit (c) (coefficient norm on coinduced module)
theorem normEndo_coind_apply (hNK : N ≤ K) (w : (Wmod B K).V) (g : Q) :
    (normEndo (Wmod B K) N w).1 g = normEndo B N (w.1 g) := by
  classical
  -- Expand both norms as `N`-indexed finite sums, evaluated on the underlying vectors.
  have hL : (normEndo (Wmod B K) N w).1 g = ∑ τ : N, w.1 (g * (τ : Q)) := by
    rw [normEndo_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rfl
  have hR : normEndo B N (w.1 g) = ∑ τ : N, B.ρ (τ : Q) (w.1 g) := by
    rw [normEndo_apply]
  rw [hL, hR]
  -- Reindex the left sum by conjugation `τ ↦ g τ g⁻¹` (a bijection of `N`).
  refine Fintype.sum_bijective
    (fun τ : N => (⟨g * (τ : Q) * g⁻¹, by simpa using ‹N.Normal›.conj_mem τ τ.2 g⟩ : N))
    ?_ _ _ fun τ => ?_
  · refine (Equiv.mk _
      (fun σ : N => (⟨g⁻¹ * (σ : Q) * g, by simpa using ‹N.Normal›.conj_mem σ σ.2 g⁻¹⟩ : N))
      ?_ ?_).bijective
    · intro τ; ext; simp [mul_assoc]
    · intro σ; ext; simp [mul_assoc]
  · -- `w.1 (g * τ) = B.ρ (g τ g⁻¹) (w.1 g)` from the coinduction property of `w`.
    have hmem : g * (τ : Q) * g⁻¹ ∈ K := hNK (by simpa using ‹N.Normal›.conj_mem τ τ.2 g)
    have hcoind := (Representation.mem_coindV K.subtype (Rep.res K.subtype B).ρ w.1).1 w.2
      ⟨g * (τ : Q) * g⁻¹, hmem⟩ g
    simp only [Subgroup.coe_subtype] at hcoind
    rw [show g * (τ : Q) * g⁻¹ * g = g * (τ : Q) by group] at hcoind
    exact hcoind

/-- **`quotientToCoinvariantsFunctor.map` on a coinvariant generator** (general `rfl`
bridge, mirrors the private helper in `HomologyMackeyCoinvariantsBaseChar`).  Stated
with variable `X Y` so the specialised coind/ind carriers are never `whnf`'d. -/
private lemma quotientToCoinvariantsFunctor_map_mk_gen
    {H : Type u} [Group H] (S : Subgroup H) [S.Normal] {X Y : Rep k H} (ψ : X ⟶ Y) (v : X) :
    ((Rep.quotientToCoinvariantsFunctor (k := k) S).map ψ).hom
        (Representation.Coinvariants.mk (X.ρ.comp S.subtype) v)
      = Representation.Coinvariants.mk (Y.ρ.comp S.subtype) (ψ.hom v) := rfl

/-- **Value of `indToCoind` on an induction generator.**  `indToCoind D ⟦g ⊗ a⟧`
is the coinduced function `indToCoindAux D g a`. -/
private lemma indToCoind_val_indVMk
    {H : Type u} [Group H] {S : Subgroup H}
    [DecidableRel (QuotientGroup.rightRel S)] (D : Rep.{u} k S) (g h : H) (a : D.V) :
    ((Rep.indToCoind D) (Representation.IndV.mk S.subtype D.ρ g a)).1 h
      = Rep.indToCoindAux D g a h := by
  simp only [Rep.indToCoind, Representation.IndV.mk, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.mk_apply, Representation.Coinvariants.lift_mk, TensorProduct.lift.tmul,
    LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, one_smul]
  rfl

/-- **Value of `(indCoindIso D).hom` on an induction generator at a point.** -/
private lemma indCoindIso_hom_val_indVMk
    {H : Type u} [Group H] {S : Subgroup H}
    [DecidableRel (QuotientGroup.rightRel S)] [S.FiniteIndex] (D : Rep.{u} k S)
    (g h : H) (a : D.V) :
    ((Rep.indCoindIso D).hom.hom (Representation.IndV.mk S.subtype D.ρ g a)).1 h
      = Rep.indToCoindAux D g a h := by
  rw [show ((Rep.indCoindIso D).hom.hom (Representation.IndV.mk S.subtype D.ρ g a))
        = Rep.indToCoind D (Representation.IndV.mk S.subtype D.ρ g a) from
      LinearMap.congr_fun (Rep.indCoindIso_hom_hom_toLinearMap D) _]
  exact indToCoind_val_indVMk D g h a

omit B [Finite Q] in
/-- **Membership in the finite-layer subgroup** (uses `N ≤ K`): `mk_N x ∈ K/N ↔ x ∈ K`. -/
private lemma mk'_mem_corLayer (hNK : N ≤ K) (x : Q) :
    QuotientGroup.mk' N x ∈ corLayerSubgroup K N ↔ x ∈ K := by
  rw [corLayerSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨z, hz, hzeq⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hzeq
    have hx' : x = z * (z⁻¹ * x) := by group
    rw [hx']; exact K.mul_mem hz (hNK hzeq)
  · intro hx; exact ⟨x, hx, rfl⟩

-- blueprint.tex profinite-cohom:functor-limit (c) (coinvariants coind bridge readoff)
-- `maxRecDepth` bump: folding the four-factor `Ind`-route composite to its explicit
-- nested application (`hcomp`, closed by `rfl`) traverses the deep coefficient-object
-- structure of the coind/coinvariants seam.
set_option maxRecDepth 4000 in
/-- **Element-level readoff of the coinvariants coind bridge.**  Under `coindCoinvIso`,
the class of `w : Wmod` maps to the coinduced function `Q ⧸ N → B_N` whose value at
`g` is the `N`-coinvariant class of the underlying value `w(g)`.  This is the
coinvariants analogue of the invariants readoff `coindFixedIso_hom … = ⟨x g, _⟩`
(a definitional identity there; here it must be computed through the `Ind`-route
composite defining `coindCoinvIso`, cf. `coindCoinvIso_hom`). -/
theorem coindCoinvIso_hom_apply (hNK : N ≤ K) (w : (Wmod B K).V) (g : Q) :
    ((coindCoinvIso B K N hNK).hom.hom.toLinearMap
        (Coinvariants.mk ((Wmod B K).ρ.comp N.subtype) w)).1 (QuotientGroup.mk g)
      = Coinvariants.mk (B.ρ.comp N.subtype) (w.1 g) := by
  -- Length (≈64 lines, rule 6 > 40): necessary — the four-factor Ind-route composite
  -- defining `coindCoinvIso` is folded to a nested application and read off on a coset
  -- sum, where only the coset of `g` survives.  A general lemma would be an element
  -- formula for `coindCoinvIso` itself, which is exactly this theorem.  Not circular.
  classical
  have : (corLayerSubgroup K N).FiniteIndex := Subgroup.finiteIndex_of_finite
  have : K.FiniteIndex := Subgroup.finiteIndex_of_finite
  -- Normalise the evaluation point to `mk' N g`.
  rw [show (QuotientGroup.mk g : Q ⧸ N) = QuotientGroup.mk' N g from rfl]
  -- Unfold the coind bridge into its four `Rep`-level factors as a nested application.
  -- (Rewriting *inside* the raw `F1 ≫ F2 ≫ F3 ≫ F4` composite fails: after
  -- `coindCoinvIso_hom` the composite is only type-correct at default transparency
  -- because of the `(quotientToCoinvariantsFunctor).obj` vs `.quotientToCoinvariants`
  -- seam, so `simp`/`rw` at `instances` transparency cannot descend into it.  Instead we
  -- fold the whole composite to the explicit nested application once, by `rfl`.)
  have hcomp :
      (coindCoinvIso B K N hNK).hom.hom.toLinearMap
          (Coinvariants.mk ((Wmod B K).ρ.comp N.subtype) w)
        = ((coindFunctor k (corLayerSubgroup K N).subtype).map
                (corLayerCoinvCoeffIso hNK).hom).hom
            ((Rep.indCoindIso (corLayerCoinvCoeff B N K)).hom.hom
              ((quotientToCoinvariantsIndCorLayerIso B N K).hom.hom
                (((quotientToCoinvariantsFunctor k N).map
                      (Rep.indCoindIso (Rep.res K.subtype B)).inv).hom
                  (Coinvariants.mk ((Wmod B K).ρ.comp N.subtype) w)))) := by
    rw [coindCoinvIso_hom B K N hNK]; rfl
  rw [hcomp]
  -- Factor 1: `quotientToCoinvariantsFunctor.map (indCoindIso _).inv` = coinv of `coindToInd`.
  rw [quotientToCoinvariantsFunctor_map_mk_gen N (Rep.indCoindIso (Rep.res K.subtype B)).inv w,
    show ((Rep.indCoindIso (Rep.res K.subtype B)).inv.hom) w
        = Rep.coindToInd (Rep.res K.subtype B) w from
      LinearMap.congr_fun (Rep.indCoindIso_inv_hom_toLinearMap _) w,
    Rep.coindToInd_apply]
  -- Factor 4: read off the coind value at `mk' N g` through the coefficient iso.
  rw [show (Rep.Hom.hom ((coindFunctor k (corLayerSubgroup K N).subtype).map
        (corLayerCoinvCoeffIso (B := B) (K := K) (N := N) hNK).hom))
        = Representation.coindMap (corLayerSubgroup K N).subtype
            (corLayerCoinvCoeffIso (B := B) (K := K) (N := N) hNK).hom.hom from rfl]
  -- Read off the coind value at `mk' N g` through the coefficient iso, then distribute the
  -- coinvariants-`mk` and factors 2, 3 over the coset sum.
  rw [Representation.coindMap_coe_apply_apply]
  rw [map_sum, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, map_sum]
  -- Only the coset of `g` survives.
  rw [Finset.sum_eq_single (Quotient.mk (QuotientGroup.rightRel K) g)]
  · -- Main term: the diagonal `indToCoindAux` self value, then the coefficient readoff.
    simp only [Quotient.liftOn_mk]
    rw [quotientToCoinvariantsIndCorLayerIso_hom_mk B N K g (w.1 g)]
    rw [indCoindIso_hom_val_indVMk (corLayerCoinvCoeff B N K) (QuotientGroup.mk' N g)
        (QuotientGroup.mk' N g) _]
    rw [Rep.indToCoindAux_self, corLayerCoinvCoeffIso_hom_hom_apply]
    exact corLayerCoinvForward_mk hNK (w.1 g)
  · -- Off-diagonal cosets vanish.
    intro q _ hne
    induction q using Quotient.inductionOn with
    | _ b0 =>
      simp only [Quotient.liftOn_mk]
      rw [quotientToCoinvariantsIndCorLayerIso_hom_mk B N K b0 (w.1 b0)]
      have hnr : ¬ (QuotientGroup.rightRel (corLayerSubgroup K N)).r
          (QuotientGroup.mk' N g) (QuotientGroup.mk' N b0) := by
        rw [QuotientGroup.rightRel_apply, ← map_inv, ← map_mul, mk'_mem_corLayer K N hNK]
        intro hmem
        refine hne (Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_))
        rw [show g * b0⁻¹ = (b0 * g⁻¹)⁻¹ from by group]
        exact Subgroup.inv_mem _ hmem
      rw [indCoindIso_hom_val_indVMk (corLayerCoinvCoeff B N K) (QuotientGroup.mk' N b0)
          (QuotientGroup.mk' N g) _]
      rw [Rep.indToCoindAux_of_not_rel _ _ _ hnr, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

-- blueprint.tex profinite-cohom:functor-limit (c) (coefficient norm intertwines the coind bridges)
-- `maxRecDepth` bump: the `change` that folds both coind maps to their definitional
-- readoffs traverses the deep coefficient-object structure of the coind/coinvariants seam.
set_option maxRecDepth 4000 in
/-- **Route A: the coefficient norm intertwines the two coinduction bridges.**
Applying the coefficient norm `N_N` and then the invariants coind bridge
`coindFixedIso` equals applying the coinvariants coind bridge `coindCoinvIso` and
then the layer norm `N_N` (restricted to `corLayerSubgroup K N` and coinduced up
to `Q ⧸ N`).  Pure `Rep k (Q ⧸ N)` identity — no `groupHomology`, no Shapiro. -/
theorem coeffNorm_coindCoinvIso_coindFixedIso_compat (hNK : N ≤ K) :
    (coeffNorm (Rep.coind K.subtype (Rep.res K.subtype B)) N)
        ≫ (coindFixedIso B K N hNK).hom
      = (coindCoinvIso B K N hNK).hom
        ≫ (coindFunctor k (corLayerSubgroup K N).subtype).map
            ((Rep.resFunctor (corLayerSubgroup K N).subtype).map (coeffNorm B N)) := by
  classical
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun z => ?_))
  refine Coinvariants.induction_on z fun w => ?_
  -- Both sides are coinduced functions `Q ⧸ N → (B.quotientToInvariants N).V`; compare pointwise.
  refine Subtype.ext (funext fun xb => ?_)
  refine QuotientGroup.induction_on xb fun g => ?_
  -- Compare in `(B.quotientToInvariants N).V`, then in `B.V`.
  refine Subtype.ext ?_
  -- Reduce the whole goal to a `B.V` identity, using the definitional readoffs of both
  -- coind maps: the invariants side `coindFixedIso.hom ∘ coeffNorm` evaluates (definitionally)
  -- to `(N_N w)(g)`, and the coinvariants side is `coeffNorm B N` post-composed with the
  -- coind coefficient evaluation.  This `change` avoids `rw`-splitting the `coindFunctor.map`
  -- composite (whose `coindFunctor.obj`/`Rep.coind` seam is only defeq, not syntactic, and
  -- breaks the `rw` motive re-check at `instances` transparency).
  change ((normEndo (Wmod B K) N w).1 g : B.V)
      = (((coeffNorm B N).hom.toLinearMap
          (((coindCoinvIso B K N hNK).hom.hom.toLinearMap
            (Coinvariants.mk ((Wmod B K).ρ.comp N.subtype) w)).1 (QuotientGroup.mk g)))
        : (B.quotientToInvariants N).V).1
  rw [coindCoinvIso_hom_apply B K N hNK w g, coeffNorm_hom_apply_mk]
  exact normEndo_coind_apply B K N hNK w g

end CFT.ProfiniteCohomology
