/-
Cochain interface for the Tate connecting map in the positive range.
-/
import CFT.Foundations.Tate
import CFT.Foundations.RestrictionHomologySequenceDelta
import Mathlib.Algebra.Homology.HomologySequenceLemmas

attribute [local instance] Fintype.ofFinite

/-!
# Comparison of the Tate connecting map with `groupCohomology.δ`

For `n ≥ 1` the positive-degree comparison isomorphism
`CFT.Foundations.tateCohomologyIsoGroupCohomology`
(`TateCohomology.isoGroupCohomology`) identifies Tate cohomology `Ĥⁿ` with
ordinary group cohomology `Hⁿ`.  This file records that this identification is
*compatible with connecting maps*: the Tate connecting homomorphism
`CFT.Foundations.tateδ` (`TateCohomology.δ`) attached to a short exact sequence
`S` of `Rep k G` agrees, through the comparison isomorphism, with Mathlib's
`groupCohomology.δ` in degrees `n ≥ 1`.

This is the interface that lets the `δ₂ : Ĥ¹ → Ĥ²` factor of the iterated
connecting map `δ²` be computed on cochain representatives via
`groupCohomology.δ_apply` / `groupCohomology.δ_apply_one`.

Both `TateCohomology.δ` and `groupCohomology.δ` are the snake connecting map
(`HomologicalComplex.HomologySequence.δ`) of the respective functor-mapped short
exact sequences of complexes:

* `groupCohomology.δ` uses `S.map (cochainsFunctor k G)` (a `ℕ`-indexed complex);
* `TateCohomology.δ` uses `S.map (tateComplexFunctor k G)` (a `ℤ`-indexed complex,
  built from `tateComplexConnectData` by gluing chains and cochains along the norm).

For degrees `≥ 0` the Tate complex restricts, via
`CochainComplex.ConnectData.restrictionGEIso`, naturally to the cochain complex,
and `tateCohomologyIsoGroupCohomology` is exactly
`restrictionHomologyIso ≫ homologyMap restrictionGEIso` packaged as
`CochainComplex.ConnectData.homologyIsoPos`.  The comparison below therefore
follows from:

1. compatibility of the snake connecting map with `restrictionHomologyIso`
   (a general homological-algebra fact about `HomologicalComplex.restriction`),
   plus
2. naturality of the snake connecting map (`δ_naturality`) against the
   isomorphism of short exact sequences of `ℕ`-complexes induced by the natural
   isomorphism `restrictionGEIso`.

The proof of the underlying general restriction/`δ` compatibility lemma is
deferred to `tate-nakayama-4-1-2-2-1-1-1`.
-/

open CategoryTheory CategoryTheory.Limits groupCohomology

namespace CFT.Foundations

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- Two `restrictionXIso`s at the same objects (differing only by the proof `e.f i = i'`)
compose to the identity: proof-agnostic form of `Iso.inv_hom_id`, usable as a `simp` lemma
that rewrites by congruence rather than by motive re-elaboration. -/
@[simp]
lemma restrictionXIso_inv_hom {C ι ι' : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c') [e.IsRelIff]
    (K : HomologicalComplex C c') {i : ι} {i' : ι'} (p q : e.f i = i') :
    (K.restrictionXIso e p).inv ≫ (K.restrictionXIso e q).hom = 𝟙 _ := by
  rw [Subsingleton.elim p q, Iso.inv_hom_id]

/-- Naturality of `CochainComplex.ConnectData.restrictionGEIso` with respect to
`CochainComplex.ConnectData.map`: the restriction to degrees `≥ 0` of the connecting chain map
`h.map h' fK fL` is identified, through `restrictionGEIso`, with the cochain map `fL`. -/
lemma connectData_restrictionMap_map_comp_restrictionGEIso
    {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {K K' : ChainComplex C ℕ} {L L' : CochainComplex C ℕ}
    (h : CochainComplex.ConnectData K L) (h' : CochainComplex.ConnectData K' L')
    (fK : K ⟶ K') (fL : L ⟶ L') (f_comm : fK.f 0 ≫ h'.d₀ = h.d₀ ≫ fL.f 0) :
    HomologicalComplex.restrictionMap (h.map h' fK fL f_comm)
        (ComplexShape.embeddingUpIntGE 0) ≫ h'.restrictionGEIso.hom =
      h.restrictionGEIso.hom ≫ fL := by
  rw [← Iso.eq_comp_inv]
  ext n : 1
  have hf : (ComplexShape.embeddingUpIntGE 0).f n = (n : ℤ) := by
    simp [ComplexShape.embeddingUpIntGE]
  rw [HomologicalComplex.restrictionMap_f' _ _ hf]
  simp only [HomologicalComplex.comp_f, CochainComplex.ConnectData.restrictionGEIso,
    CochainComplex.ConnectData.map, HomologicalComplex.Hom.isoOfComponents_hom_f,
    HomologicalComplex.Hom.isoOfComponents_inv_f, HomologicalComplex.restrictionXIso,
    eqToIso.hom, eqToIso.inv, Category.assoc]
  rfl

/-- Naturality of `CochainComplex.ConnectData.restrictionGEIso` for the Tate complex:
the restriction (to degrees `≥ 0`) of the Tate chain map `tateComplex.map φ` is identified,
through `restrictionGEIso`, with the cochain map `cochainsMap` on inhomogeneous cochains.

This is the degreewise input for the isomorphism of short exact sequences of `ℕ`-complexes
used in `tateδ_comp_isoGroupCohomology`. -/
lemma restrictionMap_tateComplexMap_comp_restrictionGEIso {X Y : Rep k G} (φ : X ⟶ Y) :
    HomologicalComplex.restrictionMap (tateComplex.map φ) (ComplexShape.embeddingUpIntGE 0) ≫
        (tateComplexConnectData Y).restrictionGEIso.hom =
      (tateComplexConnectData X).restrictionGEIso.hom ≫ cochainsMap (MonoidHom.id G) φ :=
  connectData_restrictionMap_map_comp_restrictionGEIso _ _ _ _ _

/-- `restrictionHomologyIso` depends, as an *isomorphism*, only on the central degree `j` and
its image `j'`: two choices of predecessor/successor indices give equal isomorphisms.  This lets
us reconcile the `restrictionHomologyIso` baked into `CochainComplex.ConnectData.homologyIsoPos`
(predecessor `↑n - 1`, successor `↑n + 1`) with the one produced by
`restrictionShortExact_δ_restrictionHomologyIso` (predecessor `↑(n-1)`, successor `↑(n+1)`),
which differ only by these auxiliary indices. -/
lemma restrictionHomologyIso_congr
    {C ι ι' : Type*} [Category C] [Abelian C]
    {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c') [e.IsRelIff]
    (K : HomologicalComplex C c') (j : ι)
    {i₁ k₁ : ι} (hi₁ : c.prev j = i₁) (hk₁ : c.next j = k₁)
    {i₁' j' k₁' : ι'} (hi₁' : e.f i₁ = i₁') (hj' : e.f j = j') (hk₁' : e.f k₁ = k₁')
    (hi₁'' : c'.prev j' = i₁') (hk₁'' : c'.next j' = k₁')
    {i₂ k₂ : ι} (hi₂ : c.prev j = i₂) (hk₂ : c.next j = k₂)
    {i₂' k₂' : ι'} (hi₂' : e.f i₂ = i₂') (hk₂' : e.f k₂ = k₂')
    (hi₂'' : c'.prev j' = i₂') (hk₂'' : c'.next j' = k₂')
    [K.HasHomology j'] [(K.restriction e).HasHomology j] :
    K.restrictionHomologyIso e i₁ j k₁ hi₁ hk₁ hi₁' hj' hk₁' hi₁'' hk₁'' =
      K.restrictionHomologyIso e i₂ j k₂ hi₂ hk₂ hi₂' hj' hk₂' hi₂'' hk₂'' := by
  apply Iso.ext
  rw [← cancel_epi ((K.restriction e).homologyπ j),
    HomologicalComplex.homologyπ_restrictionHomologyIso_hom,
    HomologicalComplex.homologyπ_restrictionHomologyIso_hom]
  refine congrArg (· ≫ K.homologyπ j') ?_
  rw [← cancel_mono (K.iCycles j'), HomologicalComplex.restrictionCyclesIso_hom_iCycles,
    HomologicalComplex.restrictionCyclesIso_hom_iCycles]

/-- **Cochain interface for `tateδ` in the positive range** (`Ĥⁿ → Ĥⁿ⁺¹`, `n ≥ 1`).

The Tate connecting homomorphism `tateδ hS n` agrees, through the positive-degree
comparison isomorphism `tateCohomologyIsoGroupCohomology`, with Mathlib's
ordinary group-cohomology connecting homomorphism `groupCohomology.δ`, for a short
exact sequence `S` of `Rep k G` and a degree `n ≥ 1`.

Equivalently, the square

```
Ĥⁿ(S.X₃) --tateδ--> Ĥⁿ⁺¹(S.X₁)
   |                    |
 ≅ |                    | ≅
   v                    v
Hⁿ(S.X₃) --δ------> Hⁿ⁺¹(S.X₁)
```

commutes.  This is what allows `δ₂ : Ĥ¹ → Ĥ²` to be computed on inhomogeneous
cochain representatives via `groupCohomology.δ_apply_one`.
-- blueprint.tex foundations:tate-les (Thm. 1.12): `Ĥⁿ = Hⁿ` for `n ≥ 1`
--   intertwines the Tate and ordinary connecting maps. -/
theorem tateδ_comp_isoGroupCohomology {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (n : ℕ) [NeZero n] :
    (tateCohomologyIsoGroupCohomology S.X₃ n).hom ≫ groupCohomology.δ hS n (n + 1) rfl =
      tateδ hS (n : ℤ) ≫
        eqToHom (congrArg (tateCohomology S.X₁) (by push_cast; ring :
          (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ))) ≫
        (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).hom := by
  have h1n : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  set e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ) :=
    ComplexShape.embeddingUpIntGE 0 with he
  have hmono := (TateCohomology.map_tateComplexFunctor_shortExact hS).mono_f
  have hepi := (TateCohomology.map_tateComplexFunctor_shortExact hS).epi_g
  have hR : ((S.map (tateComplexFunctor k G)).map
      (e.restrictionFunctor (ModuleCat k))).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _
      (fun i => by
        have := hmono; have := hepi
        exact (TateCohomology.map_tateComplexFunctor_shortExact hS).map
          (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) (e.f i)))
  let Φ : (S.map (tateComplexFunctor k G)).map (e.restrictionFunctor (ModuleCat k)) ⟶
      S.map (cochainsFunctor k G) :=
    { τ₁ := (tateComplexConnectData S.X₁).restrictionGEIso.hom
      τ₂ := (tateComplexConnectData S.X₂).restrictionGEIso.hom
      τ₃ := (tateComplexConnectData S.X₃).restrictionGEIso.hom
      comm₁₂ := (restrictionMap_tateComplexMap_comp_restrictionGEIso S.f).symm
      comm₂₃ := (restrictionMap_tateComplexMap_comp_restrictionGEIso S.g).symm }
  have hn' : (ComplexShape.up ℤ).Rel (n : ℤ) ((n + 1 : ℕ) : ℤ) := by
    simp only [ComplexShape.up_Rel]; push_cast; ring
  have step := restrictionShortExact_δ_restrictionHomologyIso
    (hS := TateCohomology.map_tateComplexFunctor_shortExact hS) (e := e)
    (n₀ := n) (n₁ := n + 1) (hn := rfl) (p₀ := n - 1) (s₁ := n + 2)
    (n₀' := (n : ℤ)) (n₁' := ((n + 1 : ℕ) : ℤ))
    (p₀' := ((n - 1 : ℕ) : ℤ)) (s₁' := ((n + 2 : ℕ) : ℤ))
    (hp₀ := by cases n <;> simp) (hs₁ := by simp)
    (h₀ := by simp [he]) (h₁ := by simp [he]) (hp₀' := by simp [he]) (hs₁' := by simp [he])
    (hn' := hn') (hp₀'' := by simp [he]; omega) (hs₁'' := by simp [he]; push_cast; ring)
  have nat := HomologicalComplex.HomologySequence.δ_naturality Φ
    hR (groupCohomology.map_cochainsFunctor_shortExact hS) n (n + 1) rfl
  -- naturality in the clean form (`Φ.τ` unfolds to `restrictionGEIso.hom` definitionally)
  have nat' : hR.δ n (n + 1) rfl ≫ HomologicalComplex.homologyMap
        (tateComplexConnectData S.X₁).restrictionGEIso.hom (n + 1) =
      HomologicalComplex.homologyMap (tateComplexConnectData S.X₃).restrictionGEIso.hom n ≫
        (groupCohomology.map_cochainsFunctor_shortExact hS).δ n (n + 1) rfl := nat
  -- the two restriction-homology isomorphisms produced by Step 1
  let R3 := ((S.map (tateComplexFunctor k G)).X₃).restrictionHomologyIso e (n - 1) n (n + 1)
      (by cases n <;> simp) (by simp) (i' := ((n - 1 : ℕ) : ℤ)) (j' := (n : ℤ))
      (k' := ((n + 1 : ℕ) : ℤ))
      (by simp [he]) (by simp [he]) (by simp [he]) (by simp [he] <;> omega) (by simp [he] <;> omega)
  let R1 := ((S.map (tateComplexFunctor k G)).X₁).restrictionHomologyIso e n (n + 1) (n + 2)
      (by simp) (by simp) (i' := (n : ℤ)) (j' := ((n + 1 : ℕ) : ℤ)) (k' := ((n + 2 : ℕ) : ℤ))
      (by simp [he]) (by simp [he]) (by simp [he]) (by simp [he] <;> omega) (by simp [he] <;> omega)
  -- Step 1, transported to our witness `hR` and the isos `R3`, `R1` (all defeq)
  have hstep : hR.δ n (n + 1) rfl ≫ R1.hom =
      R3.hom ≫ (TateCohomology.map_tateComplexFunctor_shortExact hS).δ (↑n) (↑(n + 1)) hn' := step
  -- identify `tateCohomologyIsoGroupCohomology` with `R.inv ≫ homologyMap restrictionGEIso`
  have tc3 : (tateCohomologyIsoGroupCohomology S.X₃ n).hom
      = R3.inv ≫ HomologicalComplex.homologyMap
          (tateComplexConnectData S.X₃).restrictionGEIso.hom n := by
    simp only [tateCohomologyIsoGroupCohomology, TateCohomology.isoGroupCohomology,
      NatIso.ofComponents_hom_app, CochainComplex.ConnectData.homologyIsoPos, Iso.trans_hom,
      Iso.symm_hom, HomologicalComplex.homologyMapIso_hom]
    refine congrArg (· ≫ _) (congrArg Iso.inv ?_)
    exact restrictionHomologyIso_congr e (tateComplex S.X₃) n
      (by cases n <;> simp) (by simp) (by simp [he] <;> omega) (by simp [he]) (by simp [he] <;> omega)
      (by simp) (by simp)
      (by cases n <;> simp) (by simp) (by simp [he]) (by simp [he]) (by simp [he] <;> omega)
      (by simp [he] <;> omega)
  have tc1 : (tateCohomologyIsoGroupCohomology S.X₁ (n + 1)).hom
      = R1.inv ≫ HomologicalComplex.homologyMap
          (tateComplexConnectData S.X₁).restrictionGEIso.hom (n + 1) := by
    simp only [tateCohomologyIsoGroupCohomology, TateCohomology.isoGroupCohomology,
      NatIso.ofComponents_hom_app, CochainComplex.ConnectData.homologyIsoPos, Iso.trans_hom,
      Iso.symm_hom, HomologicalComplex.homologyMapIso_hom]
    refine congrArg (· ≫ _) (congrArg Iso.inv ?_)
    exact restrictionHomologyIso_congr e (tateComplex S.X₁) (n + 1)
      (by simp) (by simp) (by simp [he] <;> omega) (by simp [he]) (by simp [he] <;> omega)
      (by simp) (by simp)
      (by simp) (by simp) (by simp [he]) (by simp [he] <;> omega) (by simp [he])
      (by simp [he] <;> omega)
  have hcast : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  -- `↑n + 1 = ↑(n+1)` is definitional, so this codomain `eqToHom` is the identity
  have hEq : eqToHom (congrArg (tateCohomology S.X₁) hcast)
      = 𝟙 (tateCohomology S.X₁ ((n : ℤ) + 1)) := rfl
  -- `hR.δ = (R3.hom ≫ tateδ) ≫ R1.inv`, from Step 1 via `Iso.eq_comp_inv`
  have hRδ : hR.δ n (n + 1) rfl
      = (R3.hom ≫ (TateCohomology.map_tateComplexFunctor_shortExact hS).δ (↑n) (↑(n + 1)) hn')
        ≫ R1.inv := (Iso.eq_comp_inv R1).mpr hstep
  -- `R3.inv ≫ hR.δ = tateδ ≫ R1.inv`, obtained by cancelling the two isos
  have hR3δ : R3.inv ≫ hR.δ n (n + 1) rfl
      = (TateCohomology.map_tateComplexFunctor_shortExact hS).δ (↑n) (↑(n + 1)) hn' ≫ R1.inv :=
    (congrArg (R3.inv ≫ ·) hRδ).trans <|
      (congrArg (R3.inv ≫ ·) (Category.assoc _ _ _)).trans (Iso.inv_hom_id_assoc R3 _)
  -- reindexing the Tate connecting map along the definitional `↑n + 1 = ↑(n+1)`
  have hdt : (TateCohomology.map_tateComplexFunctor_shortExact hS).δ (↑n) (↑(n + 1)) hn'
      = (TateCohomology.map_tateComplexFunctor_shortExact hS).δ (↑n) ((n : ℤ) + 1) rfl
        ≫ eqToHom (congrArg (tateCohomology S.X₁) hcast) :=
    (rfl : (TateCohomology.map_tateComplexFunctor_shortExact hS).δ (↑n) (↑(n + 1)) hn'
        = (TateCohomology.map_tateComplexFunctor_shortExact hS).δ (↑n) ((n : ℤ) + 1) rfl).trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hEq.symm))
  -- the core equality, assembled purely from `Category.assoc` and `congrArg`
  have key : (R3.inv ≫ HomologicalComplex.homologyMap
        (tateComplexConnectData S.X₃).restrictionGEIso.hom n)
        ≫ (groupCohomology.map_cochainsFunctor_shortExact hS).δ n (n + 1) rfl
      = (TateCohomology.map_tateComplexFunctor_shortExact hS).δ (↑n) ((n : ℤ) + 1) rfl
        ≫ eqToHom (congrArg (tateCohomology S.X₁) hcast)
        ≫ (R1.inv ≫ HomologicalComplex.homologyMap
          (tateComplexConnectData S.X₁).restrictionGEIso.hom (n + 1)) :=
    (Category.assoc _ _ _).trans <| (congrArg (R3.inv ≫ ·) nat'.symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ HomologicalComplex.homologyMap
        (tateComplexConnectData S.X₁).restrictionGEIso.hom (n + 1)) hR3δ).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (· ≫ (R1.inv ≫ HomologicalComplex.homologyMap
        (tateComplexConnectData S.X₁).restrictionGEIso.hom (n + 1))) hdt).trans <|
    (Category.assoc _ _ _)
  simp only [tc3, tc1, tateδ, TateCohomology.δ, groupCohomology.δ]
  exact key

end CFT.Foundations
