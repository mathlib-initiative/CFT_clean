/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
/-
Chain interface for the Tate connecting map in the negative range.
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Tate

public import CFT.RepresentationTheory.Homological.TateCohomology.RestrictionHomologySequenceDelta

public import CFT.RepresentationTheory.Homological.TateCohomology.TateGroupCohomologyDelta

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence

/-!
# Comparison of the Tate connecting map with `groupHomology.δ`

For `n ≥ 1` the negative-degree comparison isomorphism
`TateCohomology.tateCohomologyIsoGroupHomology`
(`TateCohomology.isoGroupHomology`) identifies negative-degree Tate cohomology
`Ĥ^{-(n+1)}` with ordinary group homology `Hₙ`.  This file records that this
identification is *compatible with connecting maps*: the Tate connecting
homomorphism `TateCohomology.δ` attached to a short exact sequence `S` of
`Rep k G` agrees, through the comparison isomorphism, with Mathlib's
`groupHomology.δ`.

This is the strictly-negative-range mirror of
`TateCohomology.tateδ_comp_isoGroupCohomology`
(`CFT/Foundations/TateGroupCohomologyDelta.lean`).  In the negative range the Tate
complex restricts, via `CochainComplex.ConnectData.restrictionLEIso`, naturally to
the inhomogeneous *chain* complex (embedding `ComplexShape.embeddingUpIntLE (-1)`,
`n ↦ -(n+1)`), and `tateCohomologyIsoGroupHomology` is exactly
`restrictionHomologyIso ≫ homologyMap restrictionLEIso` packaged as
`CochainComplex.ConnectData.homologyIsoNeg`.  The comparison therefore follows
from the general restriction/`δ` compatibility
`TateCohomology.restrictionShortExact_δ_restrictionHomologyIso` together with
naturality of the snake connecting map (`δ_naturality`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits groupHomology

namespace TateCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

/-- Naturality of `CochainComplex.ConnectData.restrictionLEIso` with respect to
`CochainComplex.ConnectData.map`: the restriction to degrees `≤ -1` of the connecting chain map
`h.map h' fK fL` is identified, through `restrictionLEIso`, with the chain map `fK`. -/
lemma connectData_restrictionMap_map_comp_restrictionLEIso
    {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {K K' : ChainComplex C ℕ} {L L' : CochainComplex C ℕ}
    (h : CochainComplex.ConnectData K L) (h' : CochainComplex.ConnectData K' L')
    (fK : K ⟶ K') (fL : L ⟶ L') (f_comm : fK.f 0 ≫ h'.d₀ = h.d₀ ≫ fL.f 0) :
    HomologicalComplex.restrictionMap (h.map h' fK fL f_comm)
        (ComplexShape.embeddingUpIntLE (-1)) ≫ h'.restrictionLEIso.hom =
      h.restrictionLEIso.hom ≫ fK := by
  rw [← Iso.eq_comp_inv]
  ext n : 1
  have hf : (ComplexShape.embeddingUpIntLE (-1)).f n = Int.negSucc n := by
    simp only [ComplexShape.embeddingUpIntLE_f]; omega
  rw [HomologicalComplex.restrictionMap_f' _ _ hf]
  simp only [HomologicalComplex.comp_f, CochainComplex.ConnectData.restrictionLEIso_hom_f,
    CochainComplex.ConnectData.restrictionLEIso_inv_f, CochainComplex.ConnectData.map_f]
  exact (Category.assoc _ _ _).symm

attribute [local instance] Fintype.ofFinite in
/-- Naturality of `CochainComplex.ConnectData.restrictionLEIso` for the Tate complex:
the restriction (to degrees `≤ -1`) of the Tate chain map `tateComplex.map φ` is identified,
through `restrictionLEIso`, with the chain map `chainsMap` on inhomogeneous chains. -/
lemma restrictionMap_tateComplexMap_comp_restrictionLEIso {X Y : Rep k G} (φ : X ⟶ Y) :
    HomologicalComplex.restrictionMap (tateComplex.map φ) (ComplexShape.embeddingUpIntLE (-1)) ≫
        (tateComplexConnectData Y).restrictionLEIso.hom =
      (tateComplexConnectData X).restrictionLEIso.hom ≫ chainsMap (MonoidHom.id G) φ :=
  connectData_restrictionMap_map_comp_restrictionLEIso _ _ _ _ _

attribute [local instance] Fintype.ofFinite in
/-- **Chain interface for `TateCohomology.δ` in the negative range** (`Ĥ^{-(n+2)} → Ĥ^{-(n+1)}`,
  `n ≥ 0`).

The Tate connecting homomorphism `TateCohomology.δ hS (-(n+2))` agrees, through the negative-degree
comparison isomorphism `tateCohomologyIsoGroupHomology`, with Mathlib's ordinary
group-homology connecting homomorphism `groupHomology.δ` (which lowers degree from `n+1` to `n`),
for a short exact sequence `S` of `Rep k G` and a target degree `n` with `[NeZero n]`.

Equivalently, the square

```
Ĥ^{-(n+2)}(S.X₃) --TateCohomology.δ--> Ĥ^{-(n+1)}(S.X₁)
   |                              |
 ≅ |                              | ≅
   v                              v
H_{n+1}(S.X₃) ----δ--------> Hₙ(S.X₁)
```

commutes.
-- blueprint.tex foundations:tate-les (Thm. 1.12): `Ĥ^{-(n+1)} = Hₙ` intertwines
--   the Tate and ordinary connecting maps. -/
theorem tateδ_comp_isoGroupHomology {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (n : ℕ) [NeZero n] (i : ℤ) (hi : i = -((n : ℤ) + 2)) :
    (tateCohomologyIsoGroupHomology S.X₃ i (n + 1) (by rw [hi]; push_cast; ring)).hom
        ≫ groupHomology.δ hS (n + 1) n rfl =
      TateCohomology.δ hS i ≫
        (tateCohomologyIsoGroupHomology S.X₁ (i + 1) n (by rw [hi]; ring)).hom := by
  subst hi
  have h1n : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  set e : (ComplexShape.down ℕ).Embedding (ComplexShape.up ℤ) :=
    ComplexShape.embeddingUpIntLE (-1) with he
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
      S.map (chainsFunctor k G) :=
    { τ₁ := (tateComplexConnectData S.X₁).restrictionLEIso.hom
      τ₂ := (tateComplexConnectData S.X₂).restrictionLEIso.hom
      τ₃ := (tateComplexConnectData S.X₃).restrictionLEIso.hom
      comm₁₂ := (restrictionMap_tateComplexMap_comp_restrictionLEIso S.f).symm
      comm₂₃ := (restrictionMap_tateComplexMap_comp_restrictionLEIso S.g).symm }
  have step := restrictionShortExact_δ_restrictionHomologyIso
    (hS := TateCohomology.map_tateComplexFunctor_shortExact hS) (e := e)
    (n₀ := n + 1) (n₁ := n) (hn := rfl) (p₀ := n + 2) (s₁ := n - 1)
    (n₀' := -((n : ℤ) + 2)) (n₁' := -((n : ℤ) + 2) + 1)
    (p₀' := -((n : ℤ) + 3)) (s₁' := -(n : ℤ))
    (hp₀ := by simp) (hs₁ := by cases n <;> simp)
    (h₀ := by simp only [he, ComplexShape.embeddingUpIntLE_f]; push_cast; ring)
    (h₁ := by simp only [he, ComplexShape.embeddingUpIntLE_f]; ring)
    (hp₀' := by simp only [he, ComplexShape.embeddingUpIntLE_f]; push_cast; ring)
    (hs₁' := by simp only [he, ComplexShape.embeddingUpIntLE_f]; omega)
    (hn' := rfl) (hp₀'' := by simp; ring) (hs₁'' := by simp; ring)
  have nat := HomologicalComplex.HomologySequence.δ_naturality Φ
    hR (groupHomology.map_chainsFunctor_shortExact hS) (n + 1) n rfl
  have nat' : hR.δ (n + 1) n rfl ≫ HomologicalComplex.homologyMap
        (tateComplexConnectData S.X₁).restrictionLEIso.hom n =
      HomologicalComplex.homologyMap (tateComplexConnectData S.X₃).restrictionLEIso.hom (n + 1) ≫
        (groupHomology.map_chainsFunctor_shortExact hS).δ (n + 1) n rfl := nat
  let R3 := ((S.map (tateComplexFunctor k G)).X₃).restrictionHomologyIso e (n + 2) (n + 1) n
      (by simp) (by simp) (i' := -((n : ℤ) + 3)) (j' := -((n : ℤ) + 2))
      (k' := -((n : ℤ) + 2) + 1)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; push_cast; ring)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; push_cast; ring)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; ring)
      (by simp; ring) (by simp)
  let R1 := ((S.map (tateComplexFunctor k G)).X₁).restrictionHomologyIso e (n + 1) n (n - 1)
      (by simp) (by cases n <;> simp) (i' := -((n : ℤ) + 2)) (j' := -((n : ℤ) + 2) + 1)
      (k' := -(n : ℤ))
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; push_cast; ring)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; ring)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; omega)
      (by simp) (by simp; ring)
  have hstep : hR.δ (n + 1) n rfl ≫ R1.hom =
      R3.hom ≫ (TateCohomology.map_tateComplexFunctor_shortExact hS).δ
        (-((n : ℤ) + 2)) (-((n : ℤ) + 2) + 1) rfl := step
  have tc3 : (tateCohomologyIsoGroupHomology S.X₃ (-((n : ℤ) + 2)) (n + 1)
        (by push_cast; ring)).hom
      = R3.inv ≫ HomologicalComplex.homologyMap
          (tateComplexConnectData S.X₃).restrictionLEIso.hom (n + 1) := by
    simp only [tateCohomologyIsoGroupHomology, TateCohomology.isoGroupHomology,
      CochainComplex.ConnectData.homologyIsoNeg]
    refine congrArg (· ≫ _) (congrArg Iso.inv ?_)
    exact restrictionHomologyIso_congr e (tateComplex S.X₃) (n + 1)
      (by simp) (by simp)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; push_cast; ring)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; push_cast; ring)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; push_cast; ring)
      (by simp) (by simp)
      (by simp) (by simp)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; push_cast; ring)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; ring)
      (by simp; ring) (by simp)
  have tc1 : (tateCohomologyIsoGroupHomology S.X₁ (-((n : ℤ) + 2) + 1) n
        (by ring)).hom
      = R1.inv ≫ HomologicalComplex.homologyMap
          (tateComplexConnectData S.X₁).restrictionLEIso.hom n := by
    simp only [tateCohomologyIsoGroupHomology, TateCohomology.isoGroupHomology,
      CochainComplex.ConnectData.homologyIsoNeg]
    refine congrArg (· ≫ _) (congrArg Iso.inv ?_)
    exact restrictionHomologyIso_congr e (tateComplex S.X₁) n
      (by simp) (by cases n <;> simp)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; push_cast; ring)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; ring)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; omega)
      (by simp) (by simp)
      (by simp) (by cases n <;> simp)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; push_cast; ring)
      (by simp only [he, ComplexShape.embeddingUpIntLE_f]; omega)
      (by simp) (by simp; ring)
  have hRδ : hR.δ (n + 1) n rfl
      = R3.hom ≫ (TateCohomology.map_tateComplexFunctor_shortExact hS).δ
          (-((n : ℤ) + 2)) (-((n : ℤ) + 2) + 1) rfl ≫ R1.inv :=
    (Iso.eq_comp_inv R1).mpr hstep
  have hR3δ : R3.inv ≫ hR.δ (n + 1) n rfl
      = (TateCohomology.map_tateComplexFunctor_shortExact hS).δ
          (-((n : ℤ) + 2)) (-((n : ℤ) + 2) + 1) rfl ≫ R1.inv :=
    (congrArg (R3.inv ≫ ·) hRδ).trans (Iso.inv_hom_id_assoc R3 _)
  have key : (R3.inv ≫ HomologicalComplex.homologyMap
        (tateComplexConnectData S.X₃).restrictionLEIso.hom (n + 1))
        ≫ (groupHomology.map_chainsFunctor_shortExact hS).δ (n + 1) n rfl
      = (TateCohomology.map_tateComplexFunctor_shortExact hS).δ
          (-((n : ℤ) + 2)) (-((n : ℤ) + 2) + 1) rfl
        ≫ (R1.inv ≫ HomologicalComplex.homologyMap
          (tateComplexConnectData S.X₁).restrictionLEIso.hom n) :=
    (Category.assoc _ _ _).trans <| (congrArg (R3.inv ≫ ·) nat'.symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ HomologicalComplex.homologyMap
        (tateComplexConnectData S.X₁).restrictionLEIso.hom n) hR3δ).trans <|
    (Category.assoc _ _ _)
  simp only [tc3, tc1, TateCohomology.δ, groupHomology.δ]
  exact key

attribute [local instance] Fintype.ofFinite in
/-- The natural inclusion of `Ĥ⁻¹(A) = ker(tate₋₁→tate₀)/im(tate₋₂→tate₋₁)` into the
homology at position `0` of the `≤ -1` restricted Tate complex
(`= coker(tate₋₂→tate₋₁)`), which drops the norm-seam differential `tate₋₁ → tate₀`.

Concretely, writing `K = tateComplex A` and `e = embeddingUpIntLE (-1)` (position `0 ↦`
tate-degree `-1`), position `0` is the top of the embedding so the outgoing differential
of `K.restriction e` at `0` is zero and `homologyι` there is an isomorphism.  The map is
`K.homologyι (-1)` transported through `restrictionOpcyclesIso` and this boundary iso.
This is the object the boundary-factorisation deliverable calls
`Ĥ⁻¹ ↪ restricted-homology-0`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12), n = 0 boundary seam
noncomputable def tateNegOneRestrictionIncl (A : Rep k G) :
    tateCohomology A (-1) ⟶
      (((tateComplexFunctor k G).obj A).restriction
        (ComplexShape.embeddingUpIntLE (-1))).homology 0 :=
  let K := (tateComplexFunctor k G).obj A
  let e : (ComplexShape.down ℕ).Embedding (ComplexShape.up ℤ) :=
    ComplexShape.embeddingUpIntLE (-1)
  let iso1 : (K.restriction e).opcycles 0 ≅ K.opcycles (-1) :=
    K.restrictionOpcyclesIso e 1 0 (by simp) (i' := -2)
      (by simp [e, ComplexShape.embeddingUpIntLE_f])
      (by simp [e, ComplexShape.embeddingUpIntLE_f]) (by simp)
  let iso2 : (K.restriction e).homology 0 ≅ (K.restriction e).opcycles 0 :=
    (K.restriction e).isoHomologyι 0 _ rfl
      ((K.restriction e).shape 0 _ (by simp [ComplexShape.next, ComplexShape.down_Rel]))
  K.homologyι (-1) ≫ iso1.inv ≫ iso2.inv

attribute [implicit_reducible] tateNegOneRestrictionIncl

attribute [local instance] Fintype.ofFinite in
/-- The defining property of `tateNegOneRestrictionIncl`: post-composed with the (iso)
`homologyι` at position `0` of the restricted complex, the inclusion is exactly the
canonical map `homologyι (-1)` of the full Tate complex transported through
`restrictionOpcyclesIso`.  This is the boundary analogue, at the top of the embedding, of
`HomologicalComplex.restrictionHomologyIso_hom_homologyι`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12), n = 0 boundary seam
@[reassoc]
lemma tateNegOneRestrictionIncl_comp_homologyι (A : Rep k G) :
    tateNegOneRestrictionIncl A ≫
        (((tateComplexFunctor k G).obj A).restriction
          (ComplexShape.embeddingUpIntLE (-1))).homologyι 0 =
      ((tateComplexFunctor k G).obj A).homologyι (-1) ≫
        (((tateComplexFunctor k G).obj A).restrictionOpcyclesIso
          (ComplexShape.embeddingUpIntLE (-1)) 1 0 (by simp) (i' := -2)
          (by simp [ComplexShape.embeddingUpIntLE_f])
          (by simp [ComplexShape.embeddingUpIntLE_f]) (by simp)).inv := by
  rw [tateNegOneRestrictionIncl]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (by
    simp only [Category.assoc, HomologicalComplex.isoHomologyι_inv_hom_id, Category.comp_id]))

attribute [local instance] Fintype.ofFinite in
/-- **Naturality of `tateNegOneRestrictionIncl` against `homologyMap`** (the boundary
target-column morphism `f₃` of the `n = 0` restricted Tate snake).

For a map `φ : A ⟶ B` of `Rep k G`, the boundary inclusion `tateNegOneRestrictionIncl`
commutes with `homologyMap` of the mapped Tate complex map at Tate-degree `-1` and of its
restriction at chain-degree `0`.  Applied with `φ = S.f` / `φ = S.g` this supplies the two
naturality squares `comm₁₂` / `comm₂₃` of the target column `f₃` used in the final snake
assembly (child `cup-13-5-2-1-1-2-1-3`), where at the top chain-degree `0` of
`embeddingUpIntLE (-1)` the general `restrictionHomologyIso` is unavailable (no outgoing
differential) and is replaced by this boundary comparison.

This is the boundary analogue, at the top of the embedding, of
`TateCohomology.restrictionHomologyIso_hom_homologyMap`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12), n = 0 boundary seam
lemma tateNegOneRestrictionIncl_naturality {A B : Rep k G} (φ : A ⟶ B) :
    HomologicalComplex.homologyMap ((tateComplexFunctor k G).map φ) (-1) ≫
        tateNegOneRestrictionIncl B =
      tateNegOneRestrictionIncl A ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex.restrictionMap ((tateComplexFunctor k G).map φ)
            (ComplexShape.embeddingUpIntLE (-1))) 0 := by
  -- Term mode throughout (no tactic `rw`/`simp`): the statement composes `homologyMap … (-1)`
  -- (into `K.homology (-1)`) with `tateNegOneRestrictionIncl` (out of `tateCohomology A (-1)`),
  -- an ill-typed motive at `instances` transparency (Mathlib's plain `tateCohomologyFunctor`).
  set e : (ComplexShape.down ℕ).Embedding (ComplexShape.up ℤ) :=
    ComplexShape.embeddingUpIntLE (-1) with he
  set φ' := (tateComplexFunctor k G).map φ
  let iso1 : ∀ X : Rep k G,
      (((tateComplexFunctor k G).obj X).restriction e).opcycles 0 ≅
        ((tateComplexFunctor k G).obj X).opcycles (-1) :=
    fun X => ((tateComplexFunctor k G).obj X).restrictionOpcyclesIso e 1 0 (by simp) (i' := -2)
      (by simp [he, ComplexShape.embeddingUpIntLE_f])
      (by simp [he, ComplexShape.embeddingUpIntLE_f]) (by simp)
  have key : HomologicalComplex.opcyclesMap φ' (-1) ≫ (iso1 B).inv =
      (iso1 A).inv ≫
        HomologicalComplex.opcyclesMap (HomologicalComplex.restrictionMap φ' e) 0 :=
    restrictionOpcyclesIso_inv_opcyclesMap e φ' 1 0 (by simp) (i' := -2) (j' := -1)
      (by simp [he, ComplexShape.embeddingUpIntLE_f])
      (by simp [he, ComplexShape.embeddingUpIntLE_f]) (by simp)
  refine (cancel_mono ((((tateComplexFunctor k G).obj B).restriction e).homologyι 0)).mp ?_
  -- `Eq.trans` chain rather than `calc`: the steps' `Eq` types agree only up to
  -- `tateCohomologyFunctor`, which `calc`'s `Trans` synthesis cannot see through.
  exact (Category.assoc _ _ _).trans <|
    (congrArg (HomologicalComplex.homologyMap φ' (-1) ≫ ·)
      (tateNegOneRestrictionIncl_comp_homologyι B)).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ (iso1 B).inv)
      (HomologicalComplex.homologyι_naturality (φ := φ') (i := (-1 : ℤ)))).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (((tateComplexFunctor k G).obj A).homologyι (-1) ≫ ·) key).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ HomologicalComplex.opcyclesMap (HomologicalComplex.restrictionMap φ' e) 0)
      (tateNegOneRestrictionIncl_comp_homologyι A).symm).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (tateNegOneRestrictionIncl A ≫ ·)
      (HomologicalComplex.homologyι_naturality
        (φ := HomologicalComplex.restrictionMap φ' e) (i := 0)).symm).trans <|
    (Category.assoc _ _ _).symm

attribute [local instance] Fintype.ofFinite in
/-- **Boundary cycles-column comparison at the `-1` seam** (`n = 0`).

At the top chain-degree `0` of `embeddingUpIntLE (-1)` (tate-degree `-1`) the restricted
complex `K.restriction e` has no outgoing differential, so its cycles at `0` are all of
`(K.restriction e).X 0 ≅ K.X (-1)`.  The genuine Tate cycles `K.cycles (-1)` (the kernel of
the norm-seam differential `tate₋₁ → tate₀`) therefore include into the restricted cycles at
`0` via `K.iCycles (-1)` transported through `restrictionXIso`.  This is the boundary
target-column cycles morphism `f₂` of the `n = 0` restricted Tate snake diagram; unlike the
interior case it is *not* an isomorphism (`restrictionCyclesIso` is unavailable, as the
successor `tate₀` is outside the range of `embeddingUpIntLE (-1)`). -/
-- blueprint.tex foundations:tate-les (Thm. 1.12), n = 0 boundary seam cycles column
noncomputable def tateNegOneRestrictionCyclesMap (A : Rep k G) :
    ((tateComplexFunctor k G).obj A).cycles (-1) ⟶
      (((tateComplexFunctor k G).obj A).restriction
        (ComplexShape.embeddingUpIntLE (-1))).cycles 0 :=
  let K := (tateComplexFunctor k G).obj A
  let e : (ComplexShape.down ℕ).Embedding (ComplexShape.up ℤ) :=
    ComplexShape.embeddingUpIntLE (-1)
  (K.restriction e).liftCycles
    (K.iCycles (-1) ≫ (K.restrictionXIso e (i := 0) (i' := (-1 : ℤ))
      (by simp [e, ComplexShape.embeddingUpIntLE_f])).inv) _ rfl (by
        rw [(K.restriction e).shape 0 _
          (by simp [ComplexShape.next, ComplexShape.down_Rel]), comp_zero])

attribute [implicit_reducible] tateNegOneRestrictionCyclesMap

attribute [local instance] Fintype.ofFinite in
/-- **Naturality of the boundary seam cycles comparison `tateNegOneRestrictionCyclesMap`.**

For `φ : A ⟶ B` in `Rep k G`, the seam cycles comparison at the top chain-degree `0` of
`embeddingUpIntLE (-1)` is natural with respect to `cyclesMap` (full complex, tate-degree
`-1`) and `cyclesMap` of the restricted map (chain-degree `0`).  Applied per object it
supplies the internal `comm₁₂`/`comm₂₃` squares of the cycles column `f₂` of the
snake-input morphism assembled in `cup-13-5-2-1-1-2-1-3`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12), n = 0 boundary seam cycles naturality
@[reassoc]
lemma tateNegOneRestrictionCyclesMap_naturality {A B : Rep k G} (φ : A ⟶ B) :
    tateNegOneRestrictionCyclesMap A ≫
        HomologicalComplex.cyclesMap (HomologicalComplex.restrictionMap
          ((tateComplexFunctor k G).map φ) (ComplexShape.embeddingUpIntLE (-1))) 0 =
      HomologicalComplex.cyclesMap ((tateComplexFunctor k G).map φ) (-1) ≫
        tateNegOneRestrictionCyclesMap B := by
  have he0 : (ComplexShape.embeddingUpIntLE (-1)).f 0 = (-1 : ℤ) := by
    simp [ComplexShape.embeddingUpIntLE_f]
  refine (cancel_mono ((((tateComplexFunctor k G).obj B).restriction
    (ComplexShape.embeddingUpIntLE (-1))).iCycles 0)).mp ?_
  simp only [tateNegOneRestrictionCyclesMap, Category.assoc,
    HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i_assoc,
    HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i_assoc,
    HomologicalComplex.restrictionMap_f' _ (ComplexShape.embeddingUpIntLE (-1)) he0]
  simp [Iso.inv_hom_id_assoc]

attribute [local instance] Fintype.ofFinite in
/-- **Boundary inter-row square `comm₂₃` (`homologyπ`) at position `0`.** The seam cycles
comparison `tateNegOneRestrictionCyclesMap` followed by the restricted `homologyπ` at `0`
equals the full-complex `homologyπ (-1)` followed by the boundary inclusion
`tateNegOneRestrictionIncl`.  This is the boundary analogue, at the top of the embedding, of
`HomologicalComplex.homologyπ_restrictionHomologyIso_hom` (with the target
`restrictionHomologyIso 0` replaced by the boundary comparison packaged in
`tateNegOneRestrictionIncl`).  Applied per object `X₁/X₂/X₃` it supplies the `comm₂₃`
inter-row square of the snake-input morphism assembled in `cup-13-5-2-1-1-2-1-3`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12), n = 0 boundary seam comm₂₃
@[reassoc]
lemma tateNegOneRestrictionCyclesMap_comp_homologyπ (A : Rep k G) :
    tateNegOneRestrictionCyclesMap A ≫
        (((tateComplexFunctor k G).obj A).restriction
          (ComplexShape.embeddingUpIntLE (-1))).homologyπ 0 =
      ((tateComplexFunctor k G).obj A).homologyπ (-1) ≫ tateNegOneRestrictionIncl A := by
  refine (cancel_mono ((((tateComplexFunctor k G).obj A).restriction
    (ComplexShape.embeddingUpIntLE (-1))).homologyι 0)).mp ?_
  -- Peel the boundary inclusion off the (statement-level ill-typed at `.implicit`) right-hand
  -- side first; the remaining goal lives entirely in the restricted complex.
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (((tateComplexFunctor k G).obj A).homologyπ (-1) ≫ ·)
      (tateNegOneRestrictionIncl_comp_homologyι A))).symm
  simp only [tateNegOneRestrictionCyclesMap, Category.assoc,
    HomologicalComplex.homology_π_ι, HomologicalComplex.homology_π_ι_assoc,
    HomologicalComplex.liftCycles_i_assoc,
    HomologicalComplex.pOpcycles_restrictionOpcyclesIso_inv]

attribute [local instance] Fintype.ofFinite in
/-- **Boundary inter-row square `comm₁₂` (`opcyclesToCycles`) at position `0`.** The
interior opcycles column (`restrictionOpcyclesIso` at chain-degree `1` / tate-degree `-2`,
which is genuine) is compatible with the seam cycles comparison
`tateNegOneRestrictionCyclesMap` through the `opcyclesToCycles` maps.  This is the boundary
analogue of `restrictionOpcyclesIso_hom_opcyclesToCycles`; applied per object it supplies
the `comm₁₂` inter-row square of the snake-input morphism assembled in
`cup-13-5-2-1-1-2-1-3`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12), n = 0 boundary seam comm₁₂
@[reassoc]
lemma restrictionOpcyclesIso_inv_comp_opcyclesToCycles (A : Rep k G) :
    (((tateComplexFunctor k G).obj A).restrictionOpcyclesIso
        (ComplexShape.embeddingUpIntLE (-1)) 2 1 (by simp) (i' := (-3 : ℤ)) (j' := (-2 : ℤ))
        (by simp [ComplexShape.embeddingUpIntLE_f])
        (by simp [ComplexShape.embeddingUpIntLE_f]) (by simp)).inv ≫
        (((tateComplexFunctor k G).obj A).restriction
          (ComplexShape.embeddingUpIntLE (-1))).opcyclesToCycles 1 0 =
      ((tateComplexFunctor k G).obj A).opcyclesToCycles (-2) (-1) ≫
        tateNegOneRestrictionCyclesMap A := by
  refine (cancel_mono ((((tateComplexFunctor k G).obj A).restriction
    (ComplexShape.embeddingUpIntLE (-1))).iCycles 0)).mp ?_
  rw [Category.assoc, Category.assoc, HomologicalComplex.opcyclesToCycles_iCycles]
  simp only [tateNegOneRestrictionCyclesMap, HomologicalComplex.liftCycles_i,
    HomologicalComplex.opcyclesToCycles_iCycles_assoc]
  refine (cancel_epi (((tateComplexFunctor k G).obj A).pOpcycles (-2))).mp ?_
  rw [HomologicalComplex.pOpcycles_restrictionOpcyclesIso_inv_assoc,
    HomologicalComplex.p_fromOpcycles, HomologicalComplex.p_fromOpcycles_assoc,
    ((tateComplexFunctor k G).obj A).restriction_d_eq
      (e := ComplexShape.embeddingUpIntLE (-1)) (i := 1) (j := 0) (i' := (-2 : ℤ)) (j' := (-1 : ℤ))
      (by simp [ComplexShape.embeddingUpIntLE_f]) (by simp [ComplexShape.embeddingUpIntLE_f]),
    Iso.inv_hom_id_assoc]

attribute [local instance] Fintype.ofFinite in
/-- **Boundary factorisation of the Tate connecting map at the `-1` seam** (`n = 0`).

For a short exact sequence `S` of `Rep k G`, the connecting map `hR.δ 1 0` of the `≤ -1`
restricted Tate short exact sequence factors, through the source restriction isomorphism
`R3` (interior chain-degree `1`, tate-degree `-2`, where the homology iso is genuine) and
the boundary inclusion `tateNegOneRestrictionIncl`, as `R3.hom ≫ TateCohomology.δ hS (-2) ≫ incl`.

This is the boundary-specific analogue of `restrictionShortExact_δ_restrictionHomologyIso`:
at the target chain-degree `0` (the top of `embeddingUpIntLE (-1)`) the restricted homology
drops the outgoing norm-seam differential `tate₋₁ → tate₀` and equals `coker(tate₋₂ → tate₋₁)`,
so the general `restrictionHomologyIso` at position `0` is replaced by
`tateNegOneRestrictionIncl`, the sub-into-coker inclusion of `Ĥ⁻¹`. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12), n = 0 boundary seam
theorem tateδ_boundary_factor {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (((tateComplexFunctor k G).obj S.X₃).restrictionHomologyIso
        (ComplexShape.embeddingUpIntLE (-1)) 2 1 0 (by simp) (by simp)
        (i' := (-3 : ℤ)) (j' := (-2 : ℤ)) (k' := (-1 : ℤ))
        (by simp [ComplexShape.embeddingUpIntLE_f])
        (by simp [ComplexShape.embeddingUpIntLE_f])
        (by simp [ComplexShape.embeddingUpIntLE_f])
        (by simp) (by simp)).hom ≫
      TateCohomology.δ hS (-2) ≫ tateNegOneRestrictionIncl S.X₁ =
    (HomologicalComplex.shortExact_of_degreewise_shortExact
        ((S.map (tateComplexFunctor k G)).map
          ((ComplexShape.embeddingUpIntLE (-1)).restrictionFunctor (ModuleCat k)))
        (fun i => by
          have := (TateCohomology.map_tateComplexFunctor_shortExact hS).mono_f
          have := (TateCohomology.map_tateComplexFunctor_shortExact hS).epi_g
          exact (TateCohomology.map_tateComplexFunctor_shortExact hS).map
            (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ)
              ((ComplexShape.embeddingUpIntLE (-1)).f i)))).δ 1 0 rfl := by
  -- The proof assembles a `ShortComplex.SnakeInput` morphism `f` from the ORIGINAL Tate
  -- snake diagram (tate-degrees `-2 → -1`) to the RESTRICTED one (chain-degrees `1 → 0`)
  -- and invokes `ShortComplex.SnakeInput.naturality_δ`, exactly as in
  -- `restrictionShortExact_δ_restrictionHomologyIso`, but with the source columns given by
  -- the *inverse* restriction isos, the cycles column by the boundary seam inclusion
  -- `tateNegOneRestrictionCyclesMap`, and the target homology column by
  -- `tateNegOneRestrictionIncl` (there is no `restrictionHomologyIso` at chain-degree `0`).
  have hmono := (TateCohomology.map_tateComplexFunctor_shortExact hS).mono_f
  have hepi := (TateCohomology.map_tateComplexFunctor_shortExact hS).epi_g
  have hR : ((S.map (tateComplexFunctor k G)).map
      ((ComplexShape.embeddingUpIntLE (-1)).restrictionFunctor (ModuleCat k))).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _
      (fun i => by
        have := hmono; have := hepi
        exact (TateCohomology.map_tateComplexFunctor_shortExact hS).map
          (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ)
            ((ComplexShape.embeddingUpIntLE (-1)).f i)))
  set hR' := TateCohomology.map_tateComplexFunctor_shortExact hS with hR'_def
  -- Source homology column (chain-degree 1 / tate-degree -2), a genuine iso per object.
  let R : ∀ X : Rep k G,
      (((tateComplexFunctor k G).obj X).restriction
        (ComplexShape.embeddingUpIntLE (-1))).homology 1 ≅
        ((tateComplexFunctor k G).obj X).homology (-2) :=
    fun X => ((tateComplexFunctor k G).obj X).restrictionHomologyIso
      (ComplexShape.embeddingUpIntLE (-1)) 2 1 0 (by simp) (by simp)
      (i' := (-3 : ℤ)) (j' := (-2 : ℤ)) (k' := (-1 : ℤ))
      (by simp [ComplexShape.embeddingUpIntLE_f])
      (by simp [ComplexShape.embeddingUpIntLE_f])
      (by simp [ComplexShape.embeddingUpIntLE_f])
      (by simp) (by simp)
  -- Opcycles column (chain-degree 1 / tate-degree -2), a genuine iso per object.
  let O : ∀ X : Rep k G,
      (((tateComplexFunctor k G).obj X).restriction
        (ComplexShape.embeddingUpIntLE (-1))).opcycles 1 ≅
        ((tateComplexFunctor k G).obj X).opcycles (-2) :=
    fun X => ((tateComplexFunctor k G).obj X).restrictionOpcyclesIso
      (ComplexShape.embeddingUpIntLE (-1)) 2 1 (by simp) (i' := (-3 : ℤ)) (j' := (-2 : ℤ))
      (by simp [ComplexShape.embeddingUpIntLE_f])
      (by simp [ComplexShape.embeddingUpIntLE_f]) (by simp)
  let f : HomologicalComplex.HomologySequence.snakeInput hR' (-2) (-1) (by decide) ⟶
      HomologicalComplex.HomologySequence.snakeInput hR 1 0 rfl :=
    { f₀ :=
        { τ₁ := (R S.X₁).inv
          τ₂ := (R S.X₂).inv
          τ₃ := (R S.X₃).inv
          comm₁₂ := (restrictionHomologyIso_inv_homologyMap
            (ComplexShape.embeddingUpIntLE (-1)) ((tateComplexFunctor k G).map S.f)
            2 1 0 (by simp) (by simp)
            (by simp [ComplexShape.embeddingUpIntLE_f])
            (by simp [ComplexShape.embeddingUpIntLE_f])
            (by simp [ComplexShape.embeddingUpIntLE_f])
            (by simp) (by simp)).symm
          comm₂₃ := (restrictionHomologyIso_inv_homologyMap
            (ComplexShape.embeddingUpIntLE (-1)) ((tateComplexFunctor k G).map S.g)
            2 1 0 (by simp) (by simp)
            (by simp [ComplexShape.embeddingUpIntLE_f])
            (by simp [ComplexShape.embeddingUpIntLE_f])
            (by simp [ComplexShape.embeddingUpIntLE_f])
            (by simp) (by simp)).symm }
      f₁ :=
        { τ₁ := (O S.X₁).inv
          τ₂ := (O S.X₂).inv
          τ₃ := (O S.X₃).inv
          comm₁₂ := (restrictionOpcyclesIso_inv_opcyclesMap
            (ComplexShape.embeddingUpIntLE (-1)) ((tateComplexFunctor k G).map S.f)
            2 1 (by simp) (i' := (-3 : ℤ)) (j' := (-2 : ℤ))
            (by simp [ComplexShape.embeddingUpIntLE_f])
            (by simp [ComplexShape.embeddingUpIntLE_f]) (by simp)).symm
          comm₂₃ := (restrictionOpcyclesIso_inv_opcyclesMap
            (ComplexShape.embeddingUpIntLE (-1)) ((tateComplexFunctor k G).map S.g)
            2 1 (by simp) (i' := (-3 : ℤ)) (j' := (-2 : ℤ))
            (by simp [ComplexShape.embeddingUpIntLE_f])
            (by simp [ComplexShape.embeddingUpIntLE_f]) (by simp)).symm }
      f₂ :=
        { τ₁ := tateNegOneRestrictionCyclesMap S.X₁
          τ₂ := tateNegOneRestrictionCyclesMap S.X₂
          τ₃ := tateNegOneRestrictionCyclesMap S.X₃
          comm₁₂ := tateNegOneRestrictionCyclesMap_naturality S.f
          comm₂₃ := tateNegOneRestrictionCyclesMap_naturality S.g }
      f₃ :=
        { τ₁ := tateNegOneRestrictionIncl S.X₁
          τ₂ := tateNegOneRestrictionIncl S.X₂
          τ₃ := tateNegOneRestrictionIncl S.X₃
          comm₁₂ := (tateNegOneRestrictionIncl_naturality S.f).symm
          comm₂₃ := (tateNegOneRestrictionIncl_naturality S.g).symm }
      comm₀₁ := by
        refine ShortComplex.hom_ext _ _ ?_ ?_ ?_ <;>
          apply HomologicalComplex.restrictionHomologyIso_inv_homologyι
      comm₁₂ := by
        refine ShortComplex.hom_ext _ _ ?_ ?_ ?_ <;>
          exact restrictionOpcyclesIso_inv_comp_opcyclesToCycles _
      comm₂₃ := by
        refine ShortComplex.hom_ext _ _ ?_ ?_ ?_ <;>
          exact tateNegOneRestrictionCyclesMap_comp_homologyπ _ }
  have hnat : TateCohomology.δ hS (-2) ≫ tateNegOneRestrictionIncl S.X₁ =
      (R S.X₃).inv ≫ hR.δ 1 0 rfl :=
    ShortComplex.SnakeInput.naturality_δ f
  exact (congrArg ((R S.X₃).hom ≫ ·) hnat).trans (Iso.hom_inv_id_assoc _ _)

attribute [local instance] Fintype.ofFinite in
/-- **Opcycles-column identity at the `-1` seam.** The inverse of the interior opcycles
restriction iso `restrictionOpcyclesIso … 1 0` (chain-degree `0` / tate-degree `-1`) followed by
`opcyclesMap restrictionLEIso 0` is the Tate degree-`(-1)` opcycles seam iso
`tateOpcyclesIsoNegOne` followed by `opcyclesIso₀⁻¹`: both send the degree-`(-1)` representative
to its coinvariants class.  Stated at the `tateComplex A` spelling (the domain of
`restrictionLEIso`), so it typechecks at `.implicit` transparency; this is the bridge that
`tateNegOneRestrictionIncl_comp_restrictionLEIso` rewrites with. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12), n = 0 boundary seam target column
@[reassoc]
lemma tateNegOneRestrictionOpcyclesIso_inv_comp_opcyclesMap (A : Rep k G) :
    ((tateComplex A).restrictionOpcyclesIso
        (ComplexShape.embeddingUpIntLE (-1)) 1 0 (by simp) (i' := -2)
        (by simp [ComplexShape.embeddingUpIntLE_f])
        (by simp [ComplexShape.embeddingUpIntLE_f]) (by simp)).inv ≫
      HomologicalComplex.opcyclesMap (tateComplexConnectData A).restrictionLEIso.hom 0 =
    (tateOpcyclesIsoNegOne A).hom ≫ (groupHomology.opcyclesIso₀ A).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← cancel_epi ((tateComplex A).pOpcycles (-1)),
    pOpcycles_tateOpcyclesIsoNegOne_coinvariants,
    HomologicalComplex.pOpcycles_restrictionOpcyclesIso_inv_assoc,
    HomologicalComplex.p_opcyclesMap_assoc, groupHomology.pOpcycles_comp_opcyclesIso_hom,
    CochainComplex.ConnectData.restrictionLEIso_hom_f]
  -- `restrictionXIso.inv ≫ restrictionXIso.hom` across Mathlib's `ConnectData.X` spelling of
  -- `(tateComplex A).X (-1) = (inhomogeneousChains A).X 0` (Mathlib's own `restrictionLEIso_hom_f`
  -- is stated across it), so the cancellation is closed in term mode.
  exact Iso.inv_hom_id_assoc _ _

attribute [local instance] Fintype.ofFinite in
/-- **Target-column identification at the `-1` seam.** The boundary inclusion
`tateNegOneRestrictionIncl A : Ĥ⁻¹(A) ↪ restricted-homology-0(A)` composed with the
restriction/chains comparison `homologyMap restrictionLEIso 0` (which identifies
`restricted-homology-0 ≅ H₀ = A_G`) is exactly the explicit ker-norm inclusion
`tateNegOneToH0 A : Ĥ⁻¹(A) ↪ H₀(A)`.

This is the boundary analogue of the interior identity
`tateCohomologyIsoGroupHomology = restrictionHomologyIso.inv ≫ homologyMap restrictionLEIso`;
at the top position `0` of the embedding it identifies the abstract chain-restriction
inclusion with the concrete `tateCohomologyNegOneIso ≫ kernel.ι (tateH0Norm)` presentation. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12), n = 0 boundary seam target column
lemma tateNegOneRestrictionIncl_comp_restrictionLEIso (A : Rep k G) :
    tateNegOneRestrictionIncl A ≫
        HomologicalComplex.homologyMap (tateComplexConnectData A).restrictionLEIso.hom 0 =
      tateNegOneToH0 A := by
  -- `homologyι 0 = H0Iso.hom ≫ opcyclesIso₀.inv` (`H0Iso = isoHomologyι₀ ≪≫ opcyclesIso₀`).
  have hι : (inhomogeneousChains A).homologyι 0
      = (groupHomology.H0Iso A).hom ≫ (groupHomology.opcyclesIso₀ A).inv :=
    ((Category.assoc _ _ _).trans
      ((congrArg ((ChainComplex.isoHomologyι₀ (inhomogeneousChains A)).hom ≫ ·)
        (groupHomology.opcyclesIso₀ A).hom_inv_id).trans (Category.comp_id _))).symm
  -- RHS: `tateNegOneToH0 ≫ homologyι 0`
  --   `= homologyι (-1) ≫ tateOpcyclesIsoNegOne.hom ≫ opcyclesIso₀.inv`.
  have hRHS : tateNegOneToH0 A ≫ (inhomogeneousChains A).homologyι 0
      = (tateComplex A).homologyι (-1) ≫
          (tateOpcyclesIsoNegOne A).hom ≫ (groupHomology.opcyclesIso₀ A).inv := by
    rw [hι, ← Category.assoc, tateNegOneToH0_H0Iso_hom]
    exact Category.assoc _ _ _
  -- Both sides land in `(inhomogeneousChains A).homology 0`, where `homologyι 0` is an iso (top
  -- of a chain complex), so we cancel it.  The statement composes `tateNegOneRestrictionIncl`
  -- (into the `tateComplexFunctor`-spelled restriction) with `homologyMap restrictionLEIso`
  -- (out of the `tateComplex`-spelled one), so the LHS is assembled by term-mode `Eq.trans`:
  -- naturality of `homologyι`, the boundary inclusion's defining property, and the
  -- opcycles-column bridge `tateNegOneRestrictionOpcyclesIso_inv_comp_opcyclesMap`.
  refine (cancel_mono ((inhomogeneousChains A).homologyι 0)).mp (Eq.trans ?_ hRHS.symm)
  exact (Category.assoc _ _ _).trans <|
    (congrArg (tateNegOneRestrictionIncl A ≫ ·)
      (HomologicalComplex.homologyι_naturality
        (φ := (tateComplexConnectData A).restrictionLEIso.hom) (i := 0))).trans <|
    (tateNegOneRestrictionIncl_comp_homologyι_assoc A _).trans <|
    congrArg ((tateComplex A).homologyι (-1) ≫ ·)
      (tateNegOneRestrictionOpcyclesIso_inv_comp_opcyclesMap A)

attribute [local instance] Fintype.ofFinite in
/-- **Boundary seam square at the `-2 → -1` seam** (`n = 0` replacement for
`tateδ_comp_isoGroupHomology`, which requires `[NeZero n]`).

The Tate connecting map `TateCohomology.δ hS (-2) : Ĥ⁻²(S.X₃) → Ĥ⁻¹(S.X₁)`, transported on the
source by the comparison `tateCohomologyIsoGroupHomology S.X₃ (-2) 1` (`H₁`, where
`[NeZero 1]` holds) and on the target by the ker-norm inclusion `tateNegOneToH0`
(`Ĥ⁻¹ ↪ H₀`), intertwines with Mathlib's `groupHomology.δ hS 1 0`.

Proof: the source column reuses the interior computation `tc3` at chain-degree `1`
(`R3.inv ≫ homologyMap restrictionLEIso 1`); `δ_naturality` of `restrictionLEIso`
relates the restricted-complex connecting map `hR.δ 1 0` to `groupHomology.δ hS 1 0`;
the boundary factorisation `tateδ_boundary_factor` rewrites `hR.δ 1 0` as
`R3.hom ≫ TateCohomology.δ hS (-2) ≫ tateNegOneRestrictionIncl`; and the target-column
identification `tateNegOneRestrictionIncl_comp_restrictionLEIso` closes the seam. -/
-- blueprint.tex foundations:tate-les (Thm. 1.12), n = 0 boundary seam
theorem tateδ_comp_tateNegOneToH0 {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (tateCohomologyIsoGroupHomology S.X₃ (-2) 1 (by norm_num)).hom
        ≫ groupHomology.δ hS 1 0 rfl =
      TateCohomology.δ hS (-2) ≫ tateNegOneToH0 S.X₁ := by
  set e : (ComplexShape.down ℕ).Embedding (ComplexShape.up ℤ) :=
    ComplexShape.embeddingUpIntLE (-1) with he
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
      S.map (chainsFunctor k G) :=
    { τ₁ := (tateComplexConnectData S.X₁).restrictionLEIso.hom
      τ₂ := (tateComplexConnectData S.X₂).restrictionLEIso.hom
      τ₃ := (tateComplexConnectData S.X₃).restrictionLEIso.hom
      comm₁₂ := (restrictionMap_tateComplexMap_comp_restrictionLEIso S.f).symm
      comm₂₃ := (restrictionMap_tateComplexMap_comp_restrictionLEIso S.g).symm }
  let R3 := ((S.map (tateComplexFunctor k G)).X₃).restrictionHomologyIso e 2 1 0
      (by simp) (by simp) (i' := (-3 : ℤ)) (j' := (-2 : ℤ)) (k' := (-1 : ℤ))
      (by simp [he, ComplexShape.embeddingUpIntLE_f])
      (by simp [he, ComplexShape.embeddingUpIntLE_f])
      (by simp [he, ComplexShape.embeddingUpIntLE_f])
      (by simp) (by simp)
  have tc3 : (tateCohomologyIsoGroupHomology S.X₃ (-2) 1 (by norm_num)).hom
      = R3.inv ≫ HomologicalComplex.homologyMap
          (tateComplexConnectData S.X₃).restrictionLEIso.hom 1 := by
    simp only [tateCohomologyIsoGroupHomology, TateCohomology.isoGroupHomology,
      CochainComplex.ConnectData.homologyIsoNeg]
    refine congrArg (· ≫ _) (congrArg Iso.inv ?_)
    exact restrictionHomologyIso_congr e (tateComplex S.X₃) 1
      (by simp) (by simp)
      (by simp [he, ComplexShape.embeddingUpIntLE_f])
      (by simp [he, ComplexShape.embeddingUpIntLE_f])
      (by simp [he, ComplexShape.embeddingUpIntLE_f])
      (by simp) (by simp)
      (by simp) (by simp)
      (by simp [he, ComplexShape.embeddingUpIntLE_f])
      (by simp [he, ComplexShape.embeddingUpIntLE_f])
      (by simp) (by simp)
  have nat' : hR.δ 1 0 rfl ≫ HomologicalComplex.homologyMap
        (tateComplexConnectData S.X₁).restrictionLEIso.hom 0 =
      HomologicalComplex.homologyMap (tateComplexConnectData S.X₃).restrictionLEIso.hom 1 ≫
        (groupHomology.map_chainsFunctor_shortExact hS).δ 1 0 rfl :=
    HomologicalComplex.HomologySequence.δ_naturality Φ hR
      (groupHomology.map_chainsFunctor_shortExact hS) 1 0 rfl
  have tgt := tateNegOneRestrictionIncl_comp_restrictionLEIso (k := k) (G := G) S.X₁
  -- pre-cancel `R3` in term mode (a `rw`/`conv` that leaves `R3` in the motive
  -- re-checks its numeral side proofs at `instances` transparency and fails).
  have hRδ : hR.δ 1 0 rfl
      = R3.hom ≫ TateCohomology.δ hS (-2) ≫ tateNegOneRestrictionIncl S.X₁ :=
    (tateδ_boundary_factor hS).symm
  have hR3δ : R3.inv ≫ hR.δ 1 0 rfl
      = TateCohomology.δ hS (-2) ≫ tateNegOneRestrictionIncl S.X₁ :=
    (congrArg (R3.inv ≫ ·) hRδ).trans (Iso.inv_hom_id_assoc R3 _)
  simp only [groupHomology.δ]
  rw [tc3]
  -- assemble by term-mode combinators to avoid the R3 transparency trap
  exact (Category.assoc _ _ _).trans <|
    (congrArg (R3.inv ≫ ·) nat'.symm).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ HomologicalComplex.homologyMap
      (tateComplexConnectData S.X₁).restrictionLEIso.hom 0) hR3δ).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (TateCohomology.δ hS (-2) ≫ ·) tgt)

end TateCohomology
