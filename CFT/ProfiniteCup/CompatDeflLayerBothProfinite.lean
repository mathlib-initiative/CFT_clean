/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCup.CompatDeflLayerBotRelabel
import CFT.ProfiniteCup.CompatPosDiscBothHeart

/-!
# Profinite-ambient reconciliation of the level-`W` two-sided chain δ-Leibniz heart

blueprint.tex `prop:profinite-cup-compat` (v'-β) / `profinite-cup:cts-delta`.

Route-(1) final-assembly wrapper of `deflLayer_chainLeibniz_both`
(`CompatPosDiscBothHeart.lean`).  That theorem is stated over a **finite discrete**
ambient group with `[Finite G] [DecidableEq G] [Finite ↥W]`, so it cannot be
applied at the profinite ambient `G` directly.  Its intended profinite
instantiation takes the finite quotient `H := G ⧸ W` (`W : OpenNormalSubgroup G`)
as ambient and its subgroup `⊥`; the complete standard resolution then lives over
`H ⧸ ⊥ = (G ⧸ W) ⧸ ⊥`, which is *not* definitionally `G ⧸ W`.

`deflLayer_chainLeibniz_both_profinite` packages this: it consumes the profinite
`S T C`, an `OpenNormalSubgroup W`, the bridge-model positive datum over
`completeStandardComplex ℤ (G ⧸ W)`, and the deflation-thread negative datum
`(N, y, hy)`, and produces the level-`W` signed two-term `= coboundary` chain
identity **in the `G ⧸ W`-ambient model** — with the negative cochain reconciled
to `botRelabelNegCochain` (`CompatDeflLayerBotRelabel.lean`).

## Construction

1. Instantiate `deflLayer_chainLeibniz_both` at ambient `H := G ⧸ W`, subgroup
   `⊥`, layer short complexes `S.map (quotientToInvariantsFunctor W)` etc. (objects
   `Rep.quotientToInvariants S.Xᵢ W`), feeding it the bundle's `(N, y, hy)` and the
   forward-transported (`botFwdCoeff`) positive datum.
2. Reconcile the resulting `(G ⧸ W) ⧸ ⊥`-model datum/identity back to the
   `G ⧸ W`-model via the group-relabel transport primitives
   (`completeStandardComplexRelabelIso quotientBot`, `botLayerSourceCoeffIso`,
   `cochainCup_relabel`) of `CompatDeflLayerBotRelabel.lean`.

## Reuse

* `deflLayer_chainLeibniz_both` (`CompatPosDiscBothHeart.lean`) — the finite-ambient
  chain heart.
* the ⊥-layer / group-relabel transport primitives of
  `CompatDeflLayerBotRelabel.lean` (`botFwdCoeff`, `botRelabelNegCochain`,
  `cochainCup_relabel`, `DiagonalApprox.botRelabel`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CFT.ProfiniteCup

-- `Fintype` out of `[Finite]`: `port-source` carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` supplies the same `Fintype.ofFinite` datum (idiom of
-- `CFT/ProfiniteCup/DeflationTateNegOne.lean`).
private noncomputable local instance instFintypeOfFiniteCDLBP (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

open CFT.Foundations CFT.ProfiniteCohomology CFT.Cup

/-! ## Backward ⊥-layer transport (`G ⧸ W`-model reconciliation primitives)

The forward transport `botFwdCoeff` (`CompatDeflLayerBotRelabel.lean`) carries a
level-`H` coefficient representative into the `H ⧸ ⊥`-model consumed by
`deflLayer_chainLeibniz_both`.  To reconcile the *conclusion* of
`deflLayer_chainLeibniz_both` back to the `H`-model we need the inverse-direction
transport `botBwdCoeff` (built from the *reverse* relabel iso
`completeStandardComplexRelabelIso quotientBot.symm` and the source coefficient
iso `botLayerSourceCoeffIso`, exactly as `botRelabelNegCochain`), together with
the additivity / `ℤ`-linearity / `eqToHom`-commutation of `botFwdCoeff`, the
cup-transport, and the negative-cochain transport.  The hard transport facts are
reduced out as strictly-smaller follow-up children. -/

section DualReindexCancel

open CFT.Foundations

variable {k : Type u} [CommRing k] {G₁ G₂ : Type u} [Group G₁] [Group G₂]
  [Finite G₁] [DecidableEq G₁] [Finite G₂] [DecidableEq G₂]

/-- `.inv` of the negative-half relabel iso `resDualDiagCongr`, expanded into its
three composite factors (the `.inv` counterpart of `resDualDiagCongr_hom`).  The
two `dualStandardComplex_xIso` conjugations expose the underlying positive-half
reindexing `resDiagCongr e (m+1)`. -/
-- blueprint.tex foundations:tate-def (Def. 1.11)
private lemma resDualDiagCongr_inv_eq (e : G₁ ≃* G₂) (m : ℕ) :
    (resDualDiagCongr e m).inv
      = (dualStandardComplex_xIso k G₁ m).hom ≫ (resDiagCongr e (m + 1)).inv
          ≫ (Rep.resFunctor e.toMonoidHom).map (dualStandardComplex_xIso k G₂ m).inv := by
  refine Iso.inv_ext ?_
  rw [resDualDiagCongr_hom]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]

/-- Action of `(resDualDiagCongr e m).inv` on a `dualStandardComplex_xIso`-transported
permutation generator: it reindexes the generator along `(relabelPi e (m+1)).symm`
(componentwise `e`) and lands in the `G₂`-side permutation module.  The two
`dualStandardComplex_xIso` factors cancel via `Iso.inv_hom_id`, exposing the
positive-half reindexing `resDiagCongr_inv_single`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
private lemma resDualDiagCongr_inv_dsc_single (e : G₁ ≃* G₂) (m : ℕ)
    (c : Fin (m + 1) → G₁) :
    (resDualDiagCongr e m).inv
        ((dualStandardComplex_xIso k G₁ m).inv (MonoidAlgebra.single c (1 : k)))
      = (dualStandardComplex_xIso k G₂ m).inv
          (MonoidAlgebra.single ((relabelPi e (m + 1)).symm c) (1 : k)) := by
  rw [resDualDiagCongr_inv_eq]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rw [resDiagCongr_inv_single]
  rfl

/-- **Double round-trip cancellation** of the negative-half relabel isos for `e`
and `e.symm`, on a permutation-module generator transported by
`dualStandardComplex_xIso`.  The two `dualStandardComplex_xIso` conjugations
cancel via `Iso.inv_hom_id` and the underlying `resDiagCongr` cores cancel by
`relabelPi` composition (`e.symm ∘ e = id`), exactly as in the `ofNat` branch. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
private lemma resDualDiagCongr_roundtrip_single (e : G₁ ≃* G₂) (m : ℕ)
    (c : Fin (m + 1) → G₁) :
    (resDualDiagCongr e.symm m).inv
        ((resDualDiagCongr e m).inv
          ((dualStandardComplex_xIso k G₁ m).inv (MonoidAlgebra.single c (1 : k))))
      = (dualStandardComplex_xIso k G₁ m).inv (MonoidAlgebra.single c (1 : k)) := by
  rw [resDualDiagCongr_inv_dsc_single, resDualDiagCongr_inv_dsc_single]
  rw [show (relabelPi e.symm (m + 1)).symm ((relabelPi e (m + 1)).symm c) = c from by
    funext i; rw [relabelPi_symm_apply, relabelPi_symm_apply, MulEquiv.symm_apply_apply]]

/-- The mirror of `resDualDiagCongr_roundtrip_single` with the two relabel isos
applied in the opposite order (`e.symm` inner, `e` outer). -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
private lemma resDualDiagCongr_roundtrip_single' (e : G₁ ≃* G₂) (m : ℕ)
    (c : Fin (m + 1) → G₂) :
    (resDualDiagCongr e m).inv
        ((resDualDiagCongr e.symm m).inv
          ((dualStandardComplex_xIso k G₂ m).inv (MonoidAlgebra.single c (1 : k))))
      = (dualStandardComplex_xIso k G₂ m).inv (MonoidAlgebra.single c (1 : k)) := by
  rw [resDualDiagCongr_inv_dsc_single, resDualDiagCongr_inv_dsc_single]
  rw [show (relabelPi e (m + 1)).symm ((relabelPi e.symm (m + 1)).symm c) = c from by
    funext i; rw [relabelPi_symm_apply, relabelPi_symm_apply, MulEquiv.apply_symm_apply]]

end DualReindexCancel

section BotBwd

open CFT.Cup

variable {k : Type u} [CommRing k] {H : Type u} [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
  [Finite H] [DecidableEq H]

/-- **Backward ⊥-layer transport of a coefficient morphism.** Inverse direction of
`botFwdCoeff`: carries a representative in the `H ⧸ ⊥`-model
`(completeStandardComplex k (H ⧸ ⊥)).X n ⟶ A^⊥` back to the level-`H` model
`(completeStandardComplex k H).X n ⟶ A`, by conjugating with the *reverse*
group-relabel chain iso `completeStandardComplexRelabelIso quotientBot.symm`
(resolution side) and the source coefficient iso `botLayerSourceCoeffIso`
(`res quotientBot.symm A^⊥ ≅ A`).  Same shape as `botRelabelNegCochain`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
@[implicit_reducible]
noncomputable def botBwdCoeff {A : Rep k H} {n : ℤ}
    (x : (completeStandardComplex k (H ⧸ (⊥ : Subgroup H))).X n ⟶ Rep.quotientToInvariants A
        (⊥ : Subgroup H)) :
    (completeStandardComplex k H).X n ⟶ A :=
  (completeStandardComplexRelabelIso (botQuotientEquiv (H := H)).symm).hom.f n ≫
    (Rep.resFunctor (botQuotientEquiv (H := H)).symm.toMonoidHom).map x ≫
      (botLayerSourceCoeffIso A).hom

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
/-- **Forward∘backward round-trip.** `botFwdCoeff` is split by `botBwdCoeff`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
-- Length (~42 lines): necessary as written. Two degree cases (`ofNat` through `resDiagCongr`,
-- `negSucc` through `resDualDiagCongr`), each the same peel/`change`/cancel pattern; the
-- general lemma would be a componentwise round-trip `(completeStandardComplexRelabelIso e.symm)
-- ∘ (completeStandardComplexRelabelIso e) = id` in
-- `CFT/Foundations/CompleteStandardComplexRelabelIso`, with one consumer pair (this lemma and
-- `botBwdCoeff_botFwdCoeff`) — not worth a Foundations
-- change here. Not circular.
lemma botFwdCoeff_botBwdCoeff {A : Rep k H} {n : ℤ}
    (x : (completeStandardComplex k (H ⧸ (⊥ : Subgroup H))).X n ⟶ Rep.quotientToInvariants A
        (⊥ : Subgroup H)) :
    botFwdCoeff (botBwdCoeff x) = x := by
  rcases n with m | m
  · -- Nonnegative degree: the two relabel components are `resDiagCongr` reindexings
    -- for `quotientBot` / `quotientBot.symm`, which cancel on generators via
    -- `relabelPi`; the coefficient isos are the identity on carriers.
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
    -- Peel the two definitional composites (`resFunctor.map`/`≫` are defeq on
    -- underlying vectors) into the fully-applied element form.
    change (botLayerCoeffFwdIso A).hom ((botLayerSourceCoeffIso A).hom
        (x ((completeStandardComplexRelabelIso botQuotientEquiv.symm).hom.f (Int.ofNat m)
          ((completeStandardComplexRelabelIso botQuotientEquiv).hom.f (Int.ofNat m)
            (MonoidAlgebra.single c 1))))) = x (MonoidAlgebra.single c 1)
    simp only [Int.ofNat_eq_natCast, completeStandardComplexRelabelIso_hom_f_ofNat]
    -- `erw`: `rw` finds no occurrence (the goal's `resFunctor.map` carrier is only
    -- default-defeq to the lemma's `resDiagCongr` source).
    erw [resDiagCongr_inv_single botQuotientEquiv (m + 1) c 1,
      resDiagCongr_inv_single botQuotientEquiv.symm (m + 1) _ 1]
    rw [show (relabelPi botQuotientEquiv.symm (m + 1)).symm
          ((relabelPi botQuotientEquiv (m + 1)).symm c) = c from by
      funext i; exact MulEquiv.symm_apply_apply botQuotientEquiv (c i)]
    apply Subtype.ext
    rw [botLayerCoeffFwdIso_hom_hom_apply]
    rfl
  · -- Strictly-negative degree: the domain `(completeStandardComplex).X (negSucc m)`
    -- is the dual-complex carrier; precompose with the epi `dualStandardComplex_xIso.inv`
    -- to expose a `Finsupp` generator, then reduce exactly as `ofNat` — the two relabel
    -- components are now `(resDualDiagCongr · m).inv`, which cancel via
    -- `resDualDiagCongr_roundtrip_single`; the coefficient isos are the identity on carriers.
    refine (cancel_epi (dualStandardComplex_xIso k (H ⧸ (⊥ : Subgroup H)) m).inv).mp ?_
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
    change (botLayerCoeffFwdIso A).hom ((botLayerSourceCoeffIso A).hom
        (x ((completeStandardComplexRelabelIso botQuotientEquiv.symm).hom.f (Int.negSucc m)
          ((completeStandardComplexRelabelIso botQuotientEquiv).hom.f (Int.negSucc m)
            ((dualStandardComplex_xIso k (H ⧸ (⊥ : Subgroup H)) m).inv
                (MonoidAlgebra.single c 1))))))
      = x ((dualStandardComplex_xIso k (H ⧸ (⊥ : Subgroup H)) m).inv (MonoidAlgebra.single c 1))
    simp only [completeStandardComplexRelabelIso_hom_f_negSucc]
    rw [resDualDiagCongr_roundtrip_single]
    apply Subtype.ext
    rw [botLayerCoeffFwdIso_hom_hom_apply]
    rfl

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
/-- **Backward∘forward round-trip.** Dual of `botFwdCoeff_botBwdCoeff`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
lemma botBwdCoeff_botFwdCoeff {A : Rep k H} {n : ℤ}
    (a : (completeStandardComplex k H).X n ⟶ A) :
    botBwdCoeff (botFwdCoeff a) = a := by
  rcases n with m | m
  · -- Symmetric to `botFwdCoeff_botBwdCoeff`: `e` and `e.symm` swapped.
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
    change (botLayerSourceCoeffIso A).hom ((botLayerCoeffFwdIso A).hom
        (a ((completeStandardComplexRelabelIso botQuotientEquiv).hom.f (Int.ofNat m)
          ((completeStandardComplexRelabelIso botQuotientEquiv.symm).hom.f (Int.ofNat m)
            (MonoidAlgebra.single c 1))))) = a (MonoidAlgebra.single c 1)
    simp only [Int.ofNat_eq_natCast, completeStandardComplexRelabelIso_hom_f_ofNat]
    -- `erw`: `rw` finds no occurrence (the goal's `resFunctor.map` carrier is only
    -- default-defeq to the lemma's `resDiagCongr` source).
    erw [resDiagCongr_inv_single botQuotientEquiv.symm (m + 1) c 1,
      resDiagCongr_inv_single botQuotientEquiv (m + 1) _ 1]
    rw [show (relabelPi botQuotientEquiv (m + 1)).symm
          ((relabelPi botQuotientEquiv.symm (m + 1)).symm c) = c from by
      funext i; exact MulEquiv.apply_symm_apply botQuotientEquiv (c i)]
    exact botLayerCoeffFwdIso_hom_hom_apply A _
  · -- Strictly-negative degree: symmetric to `botFwdCoeff_botBwdCoeff` (`e`/`e.symm`
    -- swapped), reduced to `Finsupp` generators via the epi `dualStandardComplex_xIso.inv`
    -- and the reindex cancellation `resDualDiagCongr_roundtrip_single'`.
    refine (cancel_epi (dualStandardComplex_xIso k H m).inv).mp ?_
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.toLinearMap_injective
    refine MonoidAlgebra.lhom_ext' fun c => LinearMap.ext_ring ?_
    change (botLayerSourceCoeffIso A).hom ((botLayerCoeffFwdIso A).hom
        (a ((completeStandardComplexRelabelIso botQuotientEquiv).hom.f (Int.negSucc m)
          ((completeStandardComplexRelabelIso botQuotientEquiv.symm).hom.f (Int.negSucc m)
            ((dualStandardComplex_xIso k H m).inv (MonoidAlgebra.single c 1))))))
      = a ((dualStandardComplex_xIso k H m).inv (MonoidAlgebra.single c 1))
    simp only [completeStandardComplexRelabelIso_hom_f_negSucc]
    rw [resDualDiagCongr_roundtrip_single']
    exact botLayerCoeffFwdIso_hom_hom_apply A _

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
/-- **`botFwdCoeff` is injective on coefficient morphisms** (split by `botBwdCoeff`). -/
lemma botFwdCoeff_injective {A : Rep k H} {n : ℤ}
    {a₁ a₂ : (completeStandardComplex k H).X n ⟶ A}
    (h : botFwdCoeff a₁ = botFwdCoeff a₂) : a₁ = a₂ := by
  have := congrArg (botBwdCoeff (A := A) (n := n)) h
  rwa [botBwdCoeff_botFwdCoeff, botBwdCoeff_botFwdCoeff] at this

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
/-- **Additivity of `botFwdCoeff`.** -/
lemma botFwdCoeff_add {A : Rep k H} {n : ℤ}
    (f g : (completeStandardComplex k H).X n ⟶ A) :
    botFwdCoeff (f + g) = botFwdCoeff f + botFwdCoeff g := by
  simp only [botFwdCoeff]
  rw [← Preadditive.comp_add, ← Preadditive.add_comp]
  congr 2

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
/-- **`ℤ`-linearity of `botFwdCoeff`.** -/
lemma botFwdCoeff_zsmul {A : Rep k H} {n : ℤ} (c : ℤ)
    (f : (completeStandardComplex k H).X n ⟶ A) :
    botFwdCoeff (c • f) = c • botFwdCoeff f := by
  simp only [botFwdCoeff]
  rw [← Preadditive.comp_zsmul, ← Preadditive.zsmul_comp]
  congr 2

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
/-- **`eqToHom`-commutation of `botFwdCoeff`.** -/
lemma botFwdCoeff_eqToHom_comp {A : Rep k H} {i j : ℤ} (h : i = j)
    (f : (completeStandardComplex k H).X j ⟶ A) :
    botFwdCoeff (eqToHom (congrArg (completeStandardComplex k H).X h) ≫ f)
      = eqToHom (congrArg (completeStandardComplex k (H ⧸ (⊥ : Subgroup H))).X h)
          ≫ botFwdCoeff f := by
  subst h; simp

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] [Finite H] [DecidableEq H] in
/-- **⊥-layer coefficient reconciliation of a tensor pairing** (step (3) of the
⊥-layer cup transport).  The restriction of `pairing` post-composed with the
target ⊥-layer coefficient iso `botLayerCoeffFwdIso C` equals the tensored source
coefficient isos post-composed with `fixedTensorPairing A B C pairing ⊥`.  Both
sides act as `pairing.hom` on underlying pure tensors (every comparison map is the
identity on carriers), so this is `Rep.hom_ext` + a tensor induction reducing to
`Subtype.ext` and `rfl`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
lemma resMap_pairing_comp_botLayerCoeffFwdIso {A B C : Rep k H} (pairing : A ⊗ B ⟶ C) :
    (Rep.resFunctor (botQuotientEquiv (H := H)).toMonoidHom).map pairing
        ≫ (botLayerCoeffFwdIso C).hom
      = MonoidalCategory.tensorHom (botLayerCoeffFwdIso A).hom (botLayerCoeffFwdIso B).hom
          ≫ fixedTensorPairing A B C pairing (⊥ : Subgroup H) := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  apply Subtype.ext
  rfl

omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Cup-transport of `botFwdCoeff`.** Group-relabel side (`cochainCup_relabel`)
composed with the coefficient reconciliation (`cochainCup_comp_*`). -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
lemma botFwdCoeff_cochainCup {A B C : Rep k H} (D : DiagonalApprox k H)
    (pairing : A ⊗ B ⟶ C) (p q : ℤ)
    (a : (completeStandardComplex k H).X p ⟶ A)
    (b : (completeStandardComplex k H).X q ⟶ B) :
    botFwdCoeff (cochainCup D pairing p q a b)
      = cochainCup D.botRelabel (fixedTensorPairing A B C pairing (⊥ : Subgroup H))
          p q (botFwdCoeff a) (botFwdCoeff b) := by
  -- Step (1): the group-relabel side of the transport (`cochainCup_relabel`).
  have hrel := cochainCup_relabel (botQuotientEquiv (H := H)) D pairing p q a b
  -- Step (3): the coefficient reconciliation identity.
  have hbridge := resMap_pairing_comp_botLayerCoeffFwdIso (H := H) (A := A) (B := B) (C := C)
      pairing
  -- LHS: unfold `botFwdCoeff` of the cup and splice in the relabel identity.
  rw [show botFwdCoeff (cochainCup D pairing p q a b)
        = ((completeStandardComplexRelabelIso (botQuotientEquiv (H := H))).hom.f (p + q)
            ≫ (Rep.resFunctor (botQuotientEquiv (H := H)).toMonoidHom).map
                (cochainCup D pairing p q a b))
          ≫ (botLayerCoeffFwdIso C).hom from by
        rw [botFwdCoeff]; rw [Category.assoc]]
  rw [← hrel]
  -- Absorb the target coefficient iso into the pairing (step (2), target slot).
  rw [← cochainCup_comp_target]
  rw [show (botFwdCoeff a) =
      ((completeStandardComplexRelabelIso (botQuotientEquiv (H := H))).hom.f p
            ≫ (Rep.resFunctor (botQuotientEquiv (H := H)).toMonoidHom).map a)
          ≫ (botLayerCoeffFwdIso A).hom from by rw [botFwdCoeff]; rw [Category.assoc],
      show (botFwdCoeff b) =
      ((completeStandardComplexRelabelIso (botQuotientEquiv (H := H))).hom.f q
            ≫ (Rep.resFunctor (botQuotientEquiv (H := H)).toMonoidHom).map b)
          ≫ (botLayerCoeffFwdIso B).hom from by rw [botFwdCoeff]; rw [Category.assoc]]
  -- On the RHS only: pull the two source coefficient isos out of the cup factors
  -- (step (2), source slots) and reconcile the resulting bridged pairing (step (3)).
  conv_rhs =>
    rw [cochainCup_comp_left, cochainCup_comp_right, ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      ← hbridge]
  -- `D.botRelabel` is by definition `D.relabel botQuotientEquiv`, so the two cups agree.
  rw [DiagonalApprox.botRelabel]
  rfl

open CFT.Foundations in
omit [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] in
/-- **Negative-cochain transport of `botFwdCoeff`.** The forward transport of the
reconciled `G ⧸ W`-model deflation cochain `botRelabelNegCochain A N y` is the
`H ⧸ ⊥`-model deflation cochain `deflNegCochain A ⊥ N y` (up to the trivial
`eqToHom rfl` that `deflLayer_chainLeibniz_both` carries).  Both `botFwdCoeff`
(via `quotientBot`) and `botRelabelNegCochain` (via `quotientBot.symm`) are
conjugations by mutually-inverse relabel/coefficient isos, so their composite
collapses to `deflNegCochain`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
lemma botFwdCoeff_botRelabelNegCochain (A : Rep k H) (N : ℕ) [NeZero N]
    (y : Rep.EquivariantValueFun A (Fin (N + 1) → H)) :
    botFwdCoeff (botRelabelNegCochain A N y)
      = deflNegCochain A (⊥ : Subgroup H) N y ≫ eqToHom rfl := by
  -- `botRelabelNegCochain A N y` is *definitionally* `botBwdCoeff` applied to the
  -- `H ⧸ ⊥`-model deflation cochain `deflNegCochain A ⊥ N y`: both are the same
  -- conjugation `R_symm.f n ≫ F_symm.map (·) ≫ (botLayerSourceCoeffIso A).hom`
  -- by the reverse relabel/source-coefficient isos (`CompatDeflLayerBotRelabel`).
  have hbwd : botRelabelNegCochain A N y
      = botBwdCoeff (deflNegCochain A (⊥ : Subgroup H) N y) := by
    rw [botRelabelNegCochain, botBwdCoeff]
  -- so the forward transport is split by the forward∘backward round-trip.
  rw [hbwd, botFwdCoeff_botBwdCoeff, eqToHom_refl, Category.comp_id]

end BotBwd

section Profinite

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

-- INSTANCE CANONICALIZATION (task dual-5-2-2-4-3-compat-lc-3-3-1-4-1-3).
-- The `Fintype (G ⧸ W)` instance is the canonical global
-- `CFT.ProfiniteCohomology.instFintypeQuotientOpenNormal` (`Tate.lean`).
-- A local `instFintypeQuotientONS := Fintype.ofFinite _` used to be declared here;
-- it *shadowed* the canonical instance so the bundle/bridge objects (which carry
-- `instFintypeQuotientOpenNormal`) and this wrapper's signature disagreed on the
-- `Fintype (G ⧸ W)` term, forcing the argument-vs-hypothesis `isDefEq` at every
-- application of `deflLayer_chainLeibniz_both_profinite` to `whnf` the two distinct
-- `Fintype.ofFinite` proofs — enumerating `Finset.univ` over `G ⧸ W` and diverging.
-- It is removed so every producer and this wrapper share the *same* instance term.
-- Likewise no local `DecidableEq (G ⧸ W)` instance is declared: none of the seam
-- objects in this wrapper's *signature* (`completeStandardComplex`, `cochainCup`,
-- `IsCompleteResolutionCocycle`, `botRelabelNegCochain`, `fixedTensorPairing`) need
-- `DecidableEq (G ⧸ W)`, so keeping it out of scope keeps it out of the boundary
-- `isDefEq`; the proofs below synthesise it locally with `classical` where the
-- finite-ambient `deflLayer_chainLeibniz_both` requires it.

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- **`⊥`-layer short-exactness.** The `⊥`-invariants functor `quotientToInvariantsFunctor ⊥`
is (naturally) the identity, so it preserves the level-`W` short-exactness of the
layer complex `T.map (quotientToInvariantsFunctor W)`.  This is exactly the
`hTW` datum `deflLayer_chainLeibniz_both` requires at ambient `H := G ⧸ W`,
subgroup `⊥`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β)
lemma botLayer_shortExact (T : ShortComplex (Rep ℤ G)) (W : OpenNormalSubgroup G)
    (hTW : (T.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).ShortExact) :
    ((T.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).map
        (Rep.quotientToInvariantsFunctor (k := ℤ)
          (⊥ : Subgroup (G ⧸ (W : Subgroup G))))).ShortExact := by
  classical
  -- Ambient finite quotient `H := G ⧸ W` and its `⊥`-invariants functor.
  set H := G ⧸ (W : Subgroup G) with hH
  -- The `⊥`-invariants functor is naturally isomorphic to restriction along the
  -- collapse `botQuotientEquiv : (H ⧸ ⊥) ≃* H` (both are the identity on
  -- underlying vectors: `Rep.quotientToInvariants A ⊥ ≅ A`, cf. `botLayerCoeffFwdIso`).
  -- `Rep.resFunctor` is exact (preserves finite limits & colimits) and this
  -- transports across the natural iso, so `quotientToInvariantsFunctor ⊥` is
  -- exact too and hence preserves the level-`W` short-exactness `hTW`.
  let e : Rep.resFunctor (botQuotientEquiv (H := H)).toMonoidHom ≅
      Rep.quotientToInvariantsFunctor (k := ℤ) (⊥ : Subgroup H) :=
    NatIso.ofComponents (fun A => botLayerCoeffFwdIso A)
      (fun f => botLayerCoeffFwdIso_hom_naturality f)
  have : (Rep.quotientToInvariantsFunctor (k := ℤ)
      (⊥ : Subgroup H)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_iso e
  have : Limits.PreservesFiniteLimits
      (Rep.quotientToInvariantsFunctor (k := ℤ) (⊥ : Subgroup H)) :=
    Limits.preservesFiniteLimits_of_natIso e
  have : Limits.PreservesFiniteColimits
      (Rep.quotientToInvariantsFunctor (k := ℤ) (⊥ : Subgroup H)) :=
    Limits.preservesFiniteColimits_of_natIso e
  exact hTW.map_of_exact (Rep.quotientToInvariantsFunctor (k := ℤ) (⊥ : Subgroup H))

set_option backward.isDefEq.respectTransparency.types false in
open CFT.Cup in
omit [TotallyDisconnectedSpace G] in
-- Finite refactor (FACT-1): the migrated (uniform `Fintype.ofFinite`) Tate
-- coefficients deepen the `botFwdCoeff`/`eqToHom` `rw`-chain term below past the
-- default recursion depth; this is term depth, not an instance loop.
set_option maxRecDepth 4000 in
/-- **Profinite-ambient reconciliation of the level-`W` two-sided chain δ-Leibniz
heart** (route-(1) final-assembly wrapper of `deflLayer_chainLeibniz_both`).

Given profinite `S T C`, an open normal subgroup `W`, the ambient evaluation
pairings `φ`/`φ_left`/`φ_right` with squares `hleft`/`hright`, the level-`W`
short-exactness `hTW`, a diagonal approximation `D : DiagonalApprox ℤ (G ⧸ W)`,
the deflation-thread negative datum `(N, y, hy)` for `Rep.quotientToInvariants T.X₃ W`, and the
bridge-model positive datum `(a_lift, a_conn, a'', hga, hfa)` over
`completeStandardComplex ℤ (G ⧸ W)`, there exist the negative connecting
representatives `b_lift`/`b_conn` of the reconciled deflation cochain
`botRelabelNegCochain (Rep.quotientToInvariants T.X₃ W) N y` and the level-`W` signed two-term
`= coboundary` chain identity, **all in the `G ⧸ W`-ambient model**.

This is the profinite instantiation of `deflLayer_chainLeibniz_both` at ambient
`H := G ⧸ W`, subgroup `⊥`, reconciled back to the `G ⧸ W`-model via the ⊥-layer /
group-relabel transport primitives of `CompatDeflLayerBotRelabel.lean`. -/
-- blueprint.tex prop:profinite-cup-compat (v'-β) / profinite-cup:cts-delta
-- Length (~44 lines): necessary. One instantiation of `deflLayer_chainLeibniz_both` (18 lines of
-- arguments) and three one-line transports through the injective `botFwdCoeff`; every step is a
-- named lemma of this file or `CompatDeflLayerBotRelabel`. Nothing to extract; not circular.
theorem deflLayer_chainLeibniz_both_profinite
    (S T : ShortComplex (Rep ℤ G)) (C : Rep ℤ G) (W : OpenNormalSubgroup G)
    -- `DecidableEq (G ⧸ W)` is taken as an instance *parameter* (not a fixed local
    -- term) so that at every application it unifies with whatever `DecidableEq`
    -- instance the caller has in scope (typically a `classical`
    -- `Classical.decEq`), with no `whnf` of `Finset.univ`/`Fintype.elems` over the
    -- finite quotient.  `Fintype (G ⧸ W)` resolves to the canonical global
    -- `instFintypeQuotientOpenNormal` (`Tate.lean`), the same term the bundle/bridge
    -- objects and `exists_diagonalApprox` carry — so the argument-vs-hypothesis
    -- `isDefEq` at the application boundary is syntactic.
    [DecidableEq (G ⧸ (W : Subgroup G))]
    (hTW : (T.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G))).ShortExact)
    (φ : S.X₂ ⊗ T.X₂ ⟶ C) (φ_left : S.X₃ ⊗ T.X₁ ⟶ C) (φ_right : S.X₁ ⊗ T.X₃ ⟶ C)
    (hleft : MonoidalCategory.tensorHom (𝟙 S.X₂) T.f ≫ φ
        = MonoidalCategory.tensorHom S.g (𝟙 T.X₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom S.f (𝟙 T.X₂) ≫ φ
        = MonoidalCategory.tensorHom (𝟙 S.X₁) T.g ≫ φ_right)
    (D : CFT.Cup.DiagonalApprox ℤ (G ⧸ (W : Subgroup G))) (N : ℕ) [NeZero N]
    (y : Rep.EquivariantValueFun (Rep.quotientToInvariants T.X₃ (W : Subgroup G))
        (Fin (N + 1) → G ⧸ (W : Subgroup G)))
    (hy : CFT.Foundations.IsCompleteResolutionCocycle
        (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y)
    (m : ℤ)
    (a_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₂ (W : Subgroup G))
    (a_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (m + 1)
        ⟶ Rep.quotientToInvariants S.X₁ (W : Subgroup G))
    (a'' : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X m
        ⟶ Rep.quotientToInvariants S.X₃ (W : Subgroup G))
    (hga : a_lift ≫ fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G) = a'')
    (hfa : a_conn ≫ fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d (m + 1) m ≫ a_lift) :
    ∃ (b_lift : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc N)
          ⟶ Rep.quotientToInvariants T.X₂ (W : Subgroup G))
      (b_conn : (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).X (Int.negSucc N + 1)
          ⟶ Rep.quotientToInvariants T.X₁ (W : Subgroup G)),
      b_lift ≫ fixedRepMap T.X₂ T.X₃ T.g (W : Subgroup G)
          = botRelabelNegCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y ∧
      b_conn ≫ fixedRepMap T.X₁ T.X₂ T.f (W : Subgroup G)
          = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d
              (Int.negSucc N + 1) (Int.negSucc N) ≫ b_lift ∧
      (eqToHom (by rw [show (m + Int.negSucc N + 1 : ℤ) = (m + 1) + Int.negSucc N by ring]) ≫
          CFT.Cup.cochainCup D
            (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G))
            (m + 1) (Int.negSucc N) a_conn
            (botRelabelNegCochain (Rep.quotientToInvariants T.X₃ (W : Subgroup G)) N y))
        + (Int.negOnePow m : ℤ) •
          (eqToHom (by rw [show (m + Int.negSucc N + 1 : ℤ) = m + (Int.negSucc N + 1) by ring]) ≫
            CFT.Cup.cochainCup D
              (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G))
              m (Int.negSucc N + 1) a'' b_conn)
        = (completeStandardComplex ℤ (G ⧸ (W : Subgroup G))).d
              (m + Int.negSucc N + 1) (m + Int.negSucc N) ≫
            CFT.Cup.cochainCup D
              (fixedTensorPairing S.X₂ T.X₂ C φ (W : Subgroup G))
              m (Int.negSucc N) a_lift b_lift := by
  -- Instantiate `deflLayer_chainLeibniz_both` at the finite ambient `H := G ⧸ W`,
  -- subgroup `⊥`, layer short complexes `S.map (quotientToInvariantsFunctor W)` etc.
  -- (`SH.Xᵢ` is defeq `Rep.quotientToInvariants S.Xᵢ W`, `SH.f`/`SH.g` are defeq the
  -- `fixedRepMap`s),
  -- feeding the bundle's `(N, y, hy)` and the forward-transported (`botFwdCoeff`)
  -- positive datum.  The two connecting squares are `botFwdCoeff_sq_hga/hfa`.
  have hbuild := deflLayer_chainLeibniz_both
    (S.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G)))
    (T.map (Rep.quotientToInvariantsFunctor (k := ℤ) (W : Subgroup G)))
    (Rep.quotientToInvariants C (W : Subgroup G)) (⊥ : Subgroup (G ⧸ (W : Subgroup G)))
    (botLayer_shortExact T W hTW)
    (fixedTensorPairing S.X₂ T.X₂ C φ (W : Subgroup G))
    (fixedTensorPairing S.X₃ T.X₁ C φ_left (W : Subgroup G))
    (fixedTensorPairing S.X₁ T.X₃ C φ_right (W : Subgroup G))
    (fixedTensorPairing_sq_both_left S T C φ φ_left hleft (W : Subgroup G))
    (fixedTensorPairing_sq_both_right S T C φ φ_right hright (W : Subgroup G))
    D.botRelabel N y hy m
    (botFwdCoeff a_lift) (botFwdCoeff a_conn) (botFwdCoeff a'')
    (botFwdCoeff_sq_hga (fixedRepMap S.X₂ S.X₃ S.g (W : Subgroup G)) a_lift a'' hga)
    (botFwdCoeff_sq_hfa (fixedRepMap S.X₁ S.X₂ S.f (W : Subgroup G)) a_conn a_lift hfa)
  -- `hbuild` is the machine-checked forward (collapsed `(G ⧸ W) ⧸ ⊥`) datum/identity.
  -- BACKWARD reconciliation: name the `G ⧸ W`-model witnesses via `botBwdCoeff`, then
  -- transport each obligation through the injective `botFwdCoeff` back onto `hbuild`.
  obtain ⟨bH_lift, bH_conn, hgbH, hfbH, hEH⟩ := hbuild
  refine ⟨botBwdCoeff bH_lift, botBwdCoeff bH_conn, ?_, ?_, ?_⟩
  · -- (hgb) `b_lift` lifts the reconciled deflation cochain `botRelabelNegCochain`.
    apply botFwdCoeff_injective
    rw [botFwdCoeff_comp, botFwdCoeff_botBwdCoeff, botFwdCoeff_botRelabelNegCochain]
    exact hgbH
  · -- (hfb) `b_conn` is the negative connecting representative.
    apply botFwdCoeff_injective
    rw [botFwdCoeff_comp, botFwdCoeff_botBwdCoeff, botFwdCoeff_d_comp,
      botFwdCoeff_botBwdCoeff]
    exact hfbH
  · -- (E) the level-`W` signed two-term `= coboundary` identity.
    apply botFwdCoeff_injective
    rw [botFwdCoeff_add, botFwdCoeff_zsmul, botFwdCoeff_d_comp,
      botFwdCoeff_eqToHom_comp (i := m + Int.negSucc N + 1) (j := (m + 1) + Int.negSucc N)
        (by ring),
      botFwdCoeff_eqToHom_comp (i := m + Int.negSucc N + 1) (j := m + (Int.negSucc N + 1))
        (by ring),
      botFwdCoeff_cochainCup, botFwdCoeff_cochainCup, botFwdCoeff_cochainCup,
      botFwdCoeff_botRelabelNegCochain, botFwdCoeff_botBwdCoeff, botFwdCoeff_botBwdCoeff]
    exact hEH

end Profinite

end CFT.ProfiniteCup
