/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.CompleteResolutionTateBridgeCoind

public import CFT.RepresentationTheory.Homological.TateCohomology.FreeTensorHomDualityNaturality

public import CFT.RepresentationTheory.Homological.TateCohomology.RestrictedFree

public import Mathlib.RepresentationTheory.FiniteIndex

/-!
# Foundations: the coind Hom-duality vs. the ind/tensor-coinvariants Shapiro transport on a
# finite free `G`-module

blueprint.tex `foundations:shapiro` (Prop. 1.13), `foundations:restr-complete` (Lemma 1.19).

Let `K ≤ G` be a subgroup of a finite group, `C : Rep k K`, and `α` a finite type.  There are two
ways to pass from `Hom_G((free_G α)^∨, Coind C)` to `Hom_K(res (free_G α)^∨, C)`:

* the **coind Hom-duality** `resCoindYonedaIso C` (the `Res ⊣ Coind` hom-adjunction,
  `Rep.resCoindHomEquiv.symm`), degreewise;
* the **ind/tensor-coinvariants Shapiro transport**: invert the tensor–Hom self-duality
  `freeTensorHomDualityIso (Coind C) α`, read off `(Coind C ⊗ free_G α)_G ≃ α →₀ Coind C`
  (`Rep.coinvariantsTensorFreeLEquiv`), apply `indCoindIso.inv : Coind C ≅ Ind C` pointwise, go
  back to `(Ind C ⊗ free_G α)_G`, apply Mathlib's `Rep.coinvariantsTensorIndHom` to land in
  `(C ⊗ res free_G α)_K`, reindex the restricted free module along `resFreeIso` to
  `free_K (α × K\G)`,
  apply the `K`-side tensor–Hom self-duality, and pull back along `(resFreeIso.inv)^∨`.

`coindHomDuality_eq_tensorIndTransport` proves that these agree (a generator computation:
both send `⟦c ⊗ e_{(i,g)}⟧` to `e_{(j,g')}^* ↦ δ_{ij} c(g' g⁻¹)`).  It is the generic,
standard-complex-free core of the degree-`n` chains leaf of
`completeStandardHomComplexIsoGroupHomology_intertwines_resCoindYoneda_residual`
(`CompleteStandardHomIntertwiner.lean`, task `p15-degree-one-anchor-1-4-1-4-1`, route step
(3b)(iii)): with `α := Fin n → G` it is exactly what remains after the `K`-side generator check
`dualHomChainsXIso_hom_eq_freeTensorHomDuality` (`DualHomChainsFreeDuality.lean`) and the
naturality of `resCoindYonedaIso` in the `G`-module are applied.
-/

@[expose] public section

open CategoryTheory Opposite Finsupp

universe u

namespace TateCohomology

open Rep

variable {k G : Type u} [CommRing k] [Group G]

section ResFreeInv

variable (H : Subgroup G)
  (rep : Quotient (QuotientGroup.rightRel H) → G)
  (hrep : ∀ q, Quotient.mk _ (rep q) = q)
variable (k) (α : Type u)
include hrep

/-- The right coset of `s * rep q` is `q` for `s ∈ H`. -/
lemma mk_coe_mul_rep (q : Quotient (QuotientGroup.rightRel H)) (s : H) :
    Quotient.mk (QuotientGroup.rightRel H) ((s : G) * rep q) = q := by
  have h : Quotient.mk (QuotientGroup.rightRel H) ((s : G) * rep q)
      = Quotient.mk (QuotientGroup.rightRel H) (rep q) := by
    refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    exact H.inv_mem s.property
  rw [h, hrep q]

/-- `resFreeIso.inv` on a `k[H]`-basis element: `e_{(a,q),s} ↦ e_{(a, s · rep q)}`. -/
lemma resFreeIso_inv_single (a : α) (q : Quotient (QuotientGroup.rightRel H)) (s : H) :
    (resFreeIso k H rep hrep α).inv.hom (single (a, q) (MonoidAlgebra.single s 1))
      = single a (MonoidAlgebra.single ((s : G) * rep q) 1) := by
  have h1 : (single (a, q) (MonoidAlgebra.single s 1) :
        α × Quotient (QuotientGroup.rightRel H) →₀ MonoidAlgebra k H)
      = (Rep.free k H (α × Quotient (QuotientGroup.rightRel H))).ρ s
          ((resFreeIso k H rep hrep α).hom.hom (single a (MonoidAlgebra.single (rep q) 1))) := by
    rw [resFreeIso_hom_single]
    change _ = Representation.free k H _ s (single (a, q) (MonoidAlgebra.single 1 1))
    rw [Representation.free_single_single, mul_one]
  rw [h1, ← Rep.hom_comm_apply]
  have h2 := congrArg (fun f => f.hom ((Rep.res H.subtype (Rep.free k G α)).ρ s
    (single a (MonoidAlgebra.single (rep q) 1)))) (Iso.hom_inv_id (resFreeIso k H rep hrep α))
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.hom_id,
    Representation.IntertwiningMap.id_apply] at h2
  rw [h2, res_free_rho_single]

open scoped Classical in
/-- The dual-basis functional `e_{(j,g')}^*` of `free k G α`, precomposed with `resFreeIso.inv`,
is the dual-basis functional `e_{((j,⟦g'⟧), g' · rep⟦g'⟧⁻¹)}^*` of `free k H (α × H\G)`. -/
lemma toDual_comp_resFreeIso_inv [Finite α] [DecidableEq α] [DecidableEq G] [DecidableEq H]
    [Finite G] (j : α) (g' : G) :
    (freeBasis (k := k) (G := G) α).toDual (freeBasis α (j, g')) ∘ₗ
        (resFreeIso k H rep hrep α).inv.hom.toLinearMap
      = (freeBasis (k := k) (G := H) (α × Quotient (QuotientGroup.rightRel H))).toDual
          (freeBasis _ ((j, Quotient.mk _ g'),
            ⟨g' * (rep (Quotient.mk _ g'))⁻¹, resFree_mem H rep hrep g'⟩)) := by
  refine Finsupp.lhom_ext' fun a => MonoidAlgebra.lhom_ext' fun s => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  rw [resFreeIso_inv_single, freeBasis_apply, freeBasis_apply, toDual_freeBasis_single,
    toDual_freeBasis_single]
  obtain ⟨a, q⟩ := a
  simp only [Prod.mk.injEq]
  congr 1
  apply propext
  constructor
  · rintro ⟨rfl, rfl⟩
    have hq : Quotient.mk (QuotientGroup.rightRel H) ((s : G) * rep q) = q :=
      mk_coe_mul_rep H rep hrep q s
    refine ⟨⟨rfl, hq⟩, Subtype.ext ?_⟩
    simp only [hq, mul_inv_cancel_right]
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩
    refine ⟨rfl, ?_⟩
    simp only [inv_mul_cancel_right]

end ResFreeInv

section Main

-- The coinduced/induced comparison needs `Fintype`; as everywhere in this stack, the canonical
-- `Fintype.ofFinite` instance is used (proof-irrelevance defeq).  PORT_STANDARD.md rule 1 forbids
-- the source's file-level `attribute [local instance] Fintype.ofFinite`, and the only instance it
-- supplied here is the `Fintype` of the right-coset space `K\G` (needed by the coset sums in the
-- statements below), so that one instance is declared directly, with the same value.

variable [Finite G] [DecidableEq G]
variable (K : Subgroup G) [DecidableEq ↥K] (C : Rep.{u} k ↥K)
variable (α : Type u) [Finite α] [DecidableEq α]

noncomputable local instance : Fintype (Quotient (QuotientGroup.rightRel K)) := Fintype.ofFinite _

open scoped Classical in
/-- **Ind/tensor-coinvariants Shapiro transport on a finite free `G`-module**, from the coind
Hom side `Hom_G((free_G α)^∨, Coind C)` to the `K`-Hom side `Hom_K(res (free_G α)^∨, C)`:
`T_G⁻¹ ≫ cTFLE(Coind C) ≫ mapRange(indCoindIso⁻¹) ≫ cTFLE(Ind C)⁻¹ ≫ coinvariantsTensorIndHom
≫ (C ⊗ resFreeIso)_K ≫ T_K ≫ Hom_K((resFreeIso⁻¹)^∨, C)`. -/
noncomputable def tensorIndTransport :
    ((linearYoneda k (Rep k G)).obj (Rep.coind K.subtype C)).obj
        (op ((kLinearDualFunctor k G).obj (op (Rep.free k G α)))) ⟶
      ((linearYoneda k (Rep k ↥K)).obj C).obj
        (op ((Rep.resFunctor K.subtype).obj
          ((kLinearDualFunctor k G).obj (op (Rep.free k G α))))) :=
  (freeTensorHomDualityIso (Rep.coind K.subtype C) α).inv
    ≫ ((Rep.coind K.subtype C).coinvariantsTensorFreeLEquiv α).toModuleIso.hom
    ≫ ModuleCat.ofHom (Finsupp.mapRange.linearMap C.indCoindIso.inv.hom.toLinearMap)
    ≫ ((Rep.ind K.subtype C).coinvariantsTensorFreeLEquiv α).toModuleIso.inv
    ≫ Rep.coinvariantsTensorIndHom K.subtype C (Rep.free k G α)
    ≫ ((coinvariantsTensor k ↥K).obj C).map
        (resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) α).hom
    ≫ (freeTensorHomDualityIso C (α × Quotient (QuotientGroup.rightRel K))).hom
    ≫ ((linearYoneda k (Rep k ↥K)).obj C).map
        ((kLinearDualFunctor k ↥K).map
          (resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) α).inv.op).op

open scoped Classical in
/-- `Rep.coinvariantsTensorFreeLEquiv` on a generator (equivalence-applied form of
`Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single`). -/
lemma coinvariantsTensorFreeLEquiv_mk_tmul_single {H : Type u} [Group H] (A : Rep k H)
    {β : Type u} (x : A) (i : β) (h : H) (r : k) :
    (A.coinvariantsTensorFreeLEquiv β)
        (Representation.Coinvariants.mk _ (x ⊗ₜ single i (MonoidAlgebra.single h r)))
      = single i (r • A.ρ h⁻¹ x) :=
  coinvariantsTensorFreeToFinsupp_mk_tmul_single (A := A) x i h r

open scoped Classical in
/-- `Rep.coinvariantsTensorFreeLEquiv.symm` on `single i x` (equivalence-applied form of
`Rep.finsuppToCoinvariantsTensorFree_single`). -/
lemma coinvariantsTensorFreeLEquiv_symm_single {H : Type u} [Group H] (A : Rep k H)
    {β : Type u} (i : β) (x : A) :
    (A.coinvariantsTensorFreeLEquiv β).symm (single i x)
      = Representation.Coinvariants.mk _ (x ⊗ₜ single i (MonoidAlgebra.single (1 : H) (1 : k))) :=
  finsuppToCoinvariantsTensorFree_single i x

/-- `Quotient.liftOn` evaluated via the canonical representative `Quotient.out`. -/
lemma quotient_liftOn_eq_out {A : Sort*} {β : Sort*} {s : Setoid A} (q : Quotient s) (f : A → β)
    (h : ∀ a b, a ≈ b → f a = f b) : Quotient.liftOn q f h = f (Quotient.out q) := by
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

open MonoidalCategory in
/-- `Rep.coinvariantsTensorIndHom` on a generator, stated at the `(Ind A ⊗ B).ρ`/`Coinvariants.mk`
spelling the goals below carry (Mathlib's `coinvariantsTensorIndHom_mk_tmul_indVMk` is stated
through the bundled `coinvariantsTensorMk` and the `curriedTensor` carrier), so that it rewrites
with plain `rw`. -/
lemma coinvariantsTensorIndHom_mk_tmul_indVMk_apply {H L : Type u} [Group H] [Group L] (φ : H →* L)
    (A : Rep k H) (B : Rep k L) (h : L) (x : A) (y : B) :
    (coinvariantsTensorIndHom φ A B).hom
        (Representation.Coinvariants.mk (Rep.ind φ A ⊗ B).ρ
          (Representation.IndV.mk φ A.ρ h x ⊗ₜ y))
      = Representation.Coinvariants.mk (A ⊗ Rep.res φ B).ρ (x ⊗ₜ B.ρ h y) :=
  coinvariantsTensorIndHom_mk_tmul_indVMk φ h x y

omit [DecidableEq α] in
open scoped Classical in
omit [DecidableEq G] [DecidableEq ↥K] [Finite α] in
open scoped Classical in
/-- The ind/tensor-coinvariants chain `cTFLE(Coind C) ≫ mapRange(indCoindIso⁻¹) ≫ cTFLE(Ind C)⁻¹
≫ coinvariantsTensorIndHom ≫ (C ⊗ resFreeIso)_K` on a generator `⟦c ⊗ e_{(i,g)}⟧`: a sum over the
right cosets `q ∈ K\G`, `∑_q ⟦c(rep q · g⁻¹) ⊗ e_{(i,q),1}⟧` (the coset sum of `coindToInd`). -/
lemma tensorIndChain_mk_tmul_single (c : coind K.subtype C) (i : α) (g : G) :
    (((coinvariantsTensor k ↥K).obj C).map
        (resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) α).hom).hom
      ((coinvariantsTensorIndHom K.subtype C (free k G α)).hom
        (((Rep.ind K.subtype C).coinvariantsTensorFreeLEquiv α).symm
          (Finsupp.mapRange.linearMap C.indCoindIso.inv.hom.toLinearMap
            (((coind K.subtype C).coinvariantsTensorFreeLEquiv α)
              (Representation.Coinvariants.mk _ (c ⊗ₜ single i (MonoidAlgebra.single g 1)))))))
    = ∑ q : Quotient (QuotientGroup.rightRel K),
        Representation.Coinvariants.mk _
          (c.val (Quotient.out q * g⁻¹) ⊗ₜ
            single (i, q) (MonoidAlgebra.single (1 : ↥K) (1 : k))) := by
  rw [coinvariantsTensorFreeLEquiv_mk_tmul_single, one_smul,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  rw [show (C.indCoindIso.inv.hom.toLinearMap) ((coind K.subtype C).ρ g⁻¹ c)
      = C.coindToInd ((coind K.subtype C).ρ g⁻¹ c) from rfl]
  rw [coindToInd_apply, Finsupp.single_finsetSum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun q _ => ?_
  rw [quotient_liftOn_eq_out, coinvariantsTensorFreeLEquiv_symm_single]
  rw [coinvariantsTensorIndHom_mk_tmul_indVMk_apply, coinvariantsTensor_map_mk_tmul]
  simp only [Representation.free_single_single, mul_one]
  rw [resFreeIso_hom_single]
  rfl


open MonoidalCategory in
/-- `LinearMap.compr₂_apply` for a map out of the tensor coinvariants, stated with the generator
at the `Coinvariants.mk (A ⊗ B).ρ (a ⊗ₜ b)` spelling: `simp` with `LinearMap.compr₂_apply` would
also unfold the reducible `coinvariantsTensorMk` itself, leaving the generator at the
`TensorProduct.mk`/`Representation.tprod` carrier that the lemmas below do not mention. -/
lemma coinvariantsTensorMk_compr₂_apply {H : Type u} [Group H] {A B : Rep k H} {P : Type*}
    [AddCommMonoid P] [Module k P] (f : ((coinvariantsTensor k H).obj A).obj B →ₗ[k] P) (a : A)
    (b : B) :
    (coinvariantsTensorMk A B).compr₂ f a b
      = f (Representation.Coinvariants.mk (A ⊗ B).ρ (a ⊗ₜ b)) := rfl

open scoped Classical in
/-- **The coind Hom-duality agrees with the ind/tensor-coinvariants Shapiro transport** on a
finite free `G`-module (route step (3b)(iii)).  Both sides send `⟦c ⊗ e_{(i,g)}⟧` to the `K`-map
`e_{(j,g')}^* ↦ δ_{ij} c(g' g⁻¹)`: on the left by `resCoindHomEquiv.symm` (evaluate the coinduced
function at `1`); on the right the coset sum of `tensorIndChain_mk_tmul_single` collapses at
`q = ⟦g'⟧` after the dual-basis identity `toDual_comp_resFreeIso_inv`, and the coinduction
property `c (s * t) = ρ_C(s) (c t)` (`s = g' · rep⟦g'⟧⁻¹ ∈ K`) reassembles `c(g' g⁻¹)`. -/
-- Long proof (~85 lines), the three questions (PORT_STANDARD.md rule 7):
-- * Is the length necessary?  Yes, given the statement: `tensorIndTransport` is an eight-factor
--   composite and the left side is only characterised by the `Res ⊣ Coind` adjunction, so the
--   only available strategy is to evaluate both transports on the coinvariants generators
--   `⟦c ⊗ e_{(i,g)}⟧` and compare them on the dual basis `e_{(j,g')}^*`.  Each factor of the
--   composite costs one step, and the coset sum must be collapsed with a `j = i` case split.
-- * A general lemma to extract, or a construction to fix?  Every reusable step is already a
--   named lemma: `tensorIndChain_mk_tmul_single` (the five middle factors, the coset sum),
--   `toDual_comp_resFreeIso_inv` and `resFreeIso_inv_single` (the reindexing along `resFreeIso`),
--   `quotient_liftOn_eq_out`, and `freeTensorHomDualityEquiv_mk_tmul_single_apply_toDual`
--   (`FreeTensorHomDualityNaturality.lean`).  What is left are the two `have`s `hL`/`hR`, which
--   only *evaluate* the two sides at one dual-basis vector: they are statements about this
--   composite, not general facts, so extracting them would only move lines.  The construction
--   is not at fault — `tensorIndTransport` is the transport the blueprint prescribes.
-- * Suboptimal or circular strategy?  Not circular: all the lemmas used are proved above
--   independently of this theorem.  Not obviously suboptimal either: the alternative (comparing
--   the two transports factor by factor as natural transformations) needs naturality statements
--   for each of the eight factors, which is strictly more material than the generator check.
theorem coindHomDuality_eq_tensorIndTransport :
    (resCoindYonedaIso C).inv.app (op ((kLinearDualFunctor k G).obj (op (Rep.free k G α))))
      = tensorIndTransport K C α := by
  rw [← cancel_epi (freeTensorHomDualityIso (coind K.subtype C) α).hom, tensorIndTransport,
    Iso.hom_inv_id_assoc]
  refine coinvariantsTensor_hom_ext ?_
  refine LinearMap.ext fun c => Finsupp.lhom_ext' fun i => MonoidAlgebra.lhom_ext' fun g =>
    LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply]
  rw [coinvariantsTensorMk_compr₂_apply, coinvariantsTensorMk_compr₂_apply]
  simp only [LinearMap.comp_apply, ModuleCat.hom_comp, freeTensorHomDualityIso,
    LinearEquiv.toModuleIso_hom, LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap]
  rw [tensorIndChain_mk_tmul_single K C α c i g]
  simp only [map_sum]
  change (resCoindHomEquiv.{u,u,u,u} K.subtype ((ihom (free k G α)).obj (Rep.trivial k G k)) C).symm
      (freeTensorHomDualityEquiv (coind K.subtype C) α
        (Representation.Coinvariants.mk _ (c ⊗ₜ single i (MonoidAlgebra.single g 1))))
    = ∑ q : Quotient (QuotientGroup.rightRel K),
        (kLinearDualFunctor k ↥K).map
            (resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) α).inv.op
          ≫ freeTensorHomDualityEquiv C _
            (Representation.Coinvariants.mk _
              (c.val (Quotient.out q * g⁻¹) ⊗ₜ single (i, q) (MonoidAlgebra.single (1 : ↥K) (1 :
                  k))))
  refine Rep.hom_ext ?_
  -- From here on the goal is not type-correct at `.implicit`: the `change` above composes
  -- elements of Mathlib's `linearYoneda` carrier with `≫`, and the dual-basis `ext` feeds
  -- `Module.Dual` functionals to maps out of Mathlib's `Rep.ihom` carrier.  Every rewrite below
  -- that is not plain `rw` was re-tested as `rw` (split lemma by lemma, task
  -- port-debt-foundations-coindhomtensorindduality-1) and fails with Lean's "not type-correct
  -- under the `implicit` transparency level" note; see dashboard/annotations.json (upstream).
  erw [Rep.sum_hom]
  refine Representation.IntertwiningMap.ext
    ((freeBasis (k := k) (G := G) α).dualBasis.ext fun j => ?_)
  rw [Module.Basis.dualBasis, Module.Basis.map_apply, Module.Basis.toDualEquiv_apply]
  erw [Representation.IntertwiningMap.sum_apply]
  obtain ⟨j, g'⟩ := j
  have hL : (Hom.hom ((resCoindHomEquiv.{u, u, u, u} K.subtype
        ((ihom (free k G α)).obj (Rep.trivial k G k)) C).symm
        ((freeTensorHomDualityEquiv (coind K.subtype C) α)
          (Representation.Coinvariants.mk _
            (c ⊗ₜ single i (MonoidAlgebra.single g 1)))))).toLinearMap
      ((freeBasis (k := k) (G := G) α).toDual (freeBasis α (j, g')))
      = (((freeTensorHomDualityEquiv (coind K.subtype C) α)
          (Representation.Coinvariants.mk _ (c ⊗ₜ single i (MonoidAlgebra.single g 1)))).hom
            ((freeBasis (k := k) (G := G) α).toDual (freeBasis α (j, g')))).val 1 := rfl
  erw [hL]
  rw [freeTensorHomDualityEquiv_mk_tmul_single_apply_toDual]
  have hR : ∀ q : Quotient (QuotientGroup.rightRel K),
      (Hom.hom ((kLinearDualFunctor k ↥K).map
            (resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) α).inv.op ≫
            (freeTensorHomDualityEquiv C (α × Quotient (QuotientGroup.rightRel K)))
              (Representation.Coinvariants.mk _
                (c.val (Quotient.out q * g⁻¹) ⊗ₜ
                  single (i, q) (MonoidAlgebra.single (1 : ↥K) (1 : k))))))
        ((freeBasis (k := k) (G := G) α).toDual (freeBasis α (j, g')))
      = ((freeTensorHomDualityEquiv C (α × Quotient (QuotientGroup.rightRel K)))
              (Representation.Coinvariants.mk _
                (c.val (Quotient.out q * g⁻¹) ⊗ₜ
                  single (i, q) (MonoidAlgebra.single (1 : ↥K) (1 : k))))).hom
          ((freeBasis (k := k) (G := ↥K) (α × Quotient (QuotientGroup.rightRel K))).toDual
            (freeBasis _ ((j, Quotient.mk _ g'),
              ⟨g' * (Quotient.out (Quotient.mk _ g'))⁻¹,
                resFree_mem K Quotient.out (fun q => Quotient.out_eq q) g'⟩))) := by
    intro q
    erw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    congr 1
    have e : ((kLinearDualFunctor k ↥K).map
          (resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) α).inv.op).hom.toLinearMap
          ((freeBasis (k := k) (G := G) α).toDual (freeBasis α (j, g')))
        = (freeBasis (k := k) (G := G) α).toDual (freeBasis α (j, g'))
            ∘ₗ (resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) α).inv.hom.toLinearMap :=
      ihomPrecomp_hom (resFreeIso k K Quotient.out (fun q => Quotient.out_eq q) α).inv
        (Rep.trivial k ↥K k) _
    exact e.trans (toDual_comp_resFreeIso_inv k K Quotient.out (fun q => Quotient.out_eq q) α j g')
  erw [Finset.sum_congr rfl (fun q _ => hR q)]
  have hT := fun q : Quotient (QuotientGroup.rightRel K) =>
    freeTensorHomDualityEquiv_mk_tmul_single_apply_toDual C
      (α × Quotient (QuotientGroup.rightRel K))
      (c.val (Quotient.out q * g⁻¹)) (i, q)
      (1 : ↥K) (1 : k) ((j, Quotient.mk _ g'),
        ⟨g' * (Quotient.out (Quotient.mk _ g'))⁻¹,
          resFree_mem K Quotient.out (fun q => Quotient.out_eq q) g'⟩)
  rw [Finset.sum_congr rfl (fun q _ => hT q)]
  simp only [one_smul, inv_one, map_one, one_apply_eq_self, Prod.mk.injEq]
  by_cases hj : j = i
  · subst hj
    simp only [true_and, ite_true, Finset.sum_ite_eq, Finset.mem_univ]
    change c.val (1 * g' * g⁻¹) = _
    rw [← c.property ⟨g' * (Quotient.out (Quotient.mk _ g'))⁻¹, _⟩, one_mul]
    simp only [Subgroup.coe_subtype, mul_assoc, inv_mul_cancel_left]
  · rw [ite_eq_right hj, Finset.sum_eq_zero fun q _ => ite_eq_right fun h => hj h.1]
    rfl

end Main

end TateCohomology
