/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.CochainDescent
import CFT.Cup.HomComplexConnecting
import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# Tate connecting map at chain level on `Hom_G(X_•, -)` (`cup:tate` (iii),(iv))

blueprint.tex `\label{cup:tate}` proof (iii),(iv) and `\label{cup:delta-both-tate}`(a).

This module provides the analogue of `CFT.Foundations.exists_δ_cochain_repr`
(stated for the inhomogeneous cochains) for the `Hom_G(X_•, -)` cochain complex
`homCochainComplex` (`CFT/Cup/CochainDescent.lean`) of the complete standard
resolution, pinned compatible with the Tate connecting map `TateCohomology.δ`
through the comparison bridge `tateCohomologyIsoLinearYonedaHomology`
(`CFT/Cup/TateComparison.lean`).

## Construction

`homCochainComplex` is covariant in the coefficient module `A : Rep k G`: a
morphism `φ : A ⟶ B` induces a cochain map `homCochainMap φ` by post-composition
(`CategoryTheory.Linear.rightComp`).  Applying this to a short exact sequence
`SA : 0 → A′ →i A → A″ → 0` gives a short complex `homCochainShortComplex SA` of
cochain complexes, whose degreewise components are `0 → (X_p ⟶ A′) → (X_p ⟶ A) →
(X_p ⟶ A″) → 0`.  Because each `X_p` is a projective `k[G]`-module, this row is
short exact (this projective-lifting fact is the substantive homological input,
deferred to a child task).

Mathlib's snake-lemma chain-level representative
`CategoryTheory.ShortComplex.ShortExact.δ_apply` computes the connecting map of
such a short exact sequence of complexes on the class of an explicit cocycle: lift
the cocycle `a''` through the degreewise epimorphism to a cochain `a`, invert the
degreewise monomorphism on `∂ a` to a cocycle `a'`, and then the connecting map
sends `⟦a''⟧` to `⟦a'⟧`.  This is exactly the structure of
`exists_δ_cochain_repr`.  It remains to identify this Hom-complex connecting map
with `TateCohomology.δ` through the comparison bridge, which is the compatibility clause of
the main statement.

## Main declarations

* `CFT.Cup.homCochainMap` — the cochain map `homCochainComplex A ⟶ homCochainComplex B`
  induced by a morphism `φ : A ⟶ B`, post-composition with `φ`.
* `CFT.Cup.homCochainShortComplex` — the short complex of Hom-cochain complexes
  induced by a short complex of `Rep k G`.
* `CFT.Cup.homCochainShortComplex_shortExact` — its short-exactness (from
  projectivity of the resolution terms).
* `CFT.Cup.exists_tateδ_cochain_repr` — the analogue of `exists_δ_cochain_repr`
  on `Hom_G(X_•, -)`, compatible with `TateCohomology.δ` via the comparison bridge.

## Reuse

`cup:tate` is a `build` node.  We reuse `CategoryTheory.Linear.rightComp`,
Mathlib's `ShortComplex.ShortExact.δ_apply` (the concrete-category snake-lemma
representative), the homology `cyclesMk`/`homologyπ` API, and the comparison
bridge `tateCohomologyIsoLinearYonedaHomology`; nothing is redefined here.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace CFT.Cup

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteTateConnectingCochain : Fintype G := Fintype.ofFinite G

open CFT.Foundations

/-- The cochain map `Hom_G(X_•, A) ⟶ Hom_G(X_•, B)` induced by a morphism
`φ : A ⟶ B` of `G`-modules: in each degree it is post-composition with `φ`
(`CategoryTheory.Linear.rightComp`), a `k`-linear map on the Hom-modules.  This is
the covariant functoriality of `homCochainComplex` in its coefficient module. -/
-- blueprint.tex cup:tate (proof) — covariant functoriality of `Hom_G(X_•, -)`
noncomputable def homCochainMap {A B : Rep k G} (φ : A ⟶ B) :
    homCochainComplex A ⟶ homCochainComplex B where
  f i := ModuleCat.ofHom (Linear.rightComp k _ φ)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    simp only [homCochainComplex, ChainComplex.linearYonedaObj_d, Linear.rightComp, Linear.leftComp]
    exact (Category.assoc _ f φ).symm

@[simp]
lemma homCochainMap_f_apply {A B : Rep k G} (φ : A ⟶ B) (i : ℤ)
    (f : (completeStandardResolution k G).complex.X i ⟶ A) :
    ((homCochainMap φ).f i).hom f = f ≫ φ := rfl

/-- Degreewise action of `homCochainMap φ` on the `homCochainComplex` carrier:
post-composition with `φ`. -/
lemma homCochainMap_f_hom_apply {A B : Rep k G} (φ : A ⟶ B) (i : ℤ)
    (f : (homCochainComplex A).X i) :
    ((homCochainMap φ).f i).hom f = f ≫ φ := rfl

/-- `homCochainMap φ` is the image of `φ` under the `Hom_G(X_•, -)` functor
`homComplexFunctor` (both are post-composition with `φ`). -/
lemma homCochainMap_eq_homComplexFunctor_map {A B : Rep k G} (φ : A ⟶ B) :
    homCochainMap φ = homComplexFunctor.map φ := by
  rw [homComplexFunctor_map_eq]
  ext i g
  rw [homCochainMap_f_hom_apply, homCochainComplexMap_f_hom_apply]

-- The coefficient-naturality of the comparison bridge is provided on `main` as
-- `CFT.Cup.tateComplexIsoLinearYoneda_naturality` (CFT/Cup/CochainDescent.lean),
-- stated with `homCochainComplexMap` (post-composition `Linear.rightComp`), which is
-- definitionally the local `homCochainMap`.  We reuse that lemma rather than
-- re-declaring it here.

/-- The short complex `Hom_G(X_•, A′) → Hom_G(X_•, A) → Hom_G(X_•, A″)` of
Hom-cochain complexes induced by a short complex `SA` of `G`-modules, via the
covariant functoriality `homCochainMap`. -/
-- blueprint.tex cup:tate (proof) — row of Hom-complexes attached to a short exact SA
@[implicit_reducible]
noncomputable def homCochainShortComplex (SA : ShortComplex (Rep k G)) :
    ShortComplex (HomologicalComplex (ModuleCat k) (ComplexShape.up ℤ)) :=
  ShortComplex.mk (homCochainMap SA.f) (homCochainMap SA.g) (by
    rw [homCochainMap_eq_homComplexFunctor_map, homCochainMap_eq_homComplexFunctor_map,
      ← Functor.map_comp, SA.zero, Functor.map_zero])

/-- **Short-exactness of the row of Hom-complexes.** For a short exact sequence
`SA` of `G`-modules, applying the covariant `Hom_G(X_•, -)` to it yields a short
exact sequence of cochain complexes.  Degreewise this is the exactness of
`0 → (X_p ⟶ A′) → (X_p ⟶ A) → (X_p ⟶ A″) → 0`, which holds because each term
`X_p` of the complete standard resolution is a projective `k[G]`-module, so
`Hom_G(X_p, -)` is exact.  This projective-lifting input is the substantive
homological step, deferred to `cup-14-1-1-1-2-2`. -/
-- blueprint.tex cup:tate (proof) — `Hom_G(X_p, -)` exact since `X_p` projective
theorem homCochainShortComplex_shortExact {SA : ShortComplex (Rep k G)}
    (hSA : SA.ShortExact) : (homCochainShortComplex SA).ShortExact := by
  -- The row is the image of `SA` under the `Hom_G(X_•, -)` functor, whose short-exactness
  -- (degreewise: each `X_p` is projective) is `map_homComplexFunctor_shortExact`.
  have h : homCochainShortComplex SA = SA.map homComplexFunctor := by
    rw [homCochainShortComplex]
    simp only [homCochainMap_eq_homComplexFunctor_map]
    rfl
  rw [h]
  exact map_homComplexFunctor_shortExact hSA

/-- **Tate connecting map at chain level on `Hom_G(X_•, -)`** (`cup:tate` (iii),(iv),
`cup:delta-both-tate`(a)); the analogue of `CFT.Foundations.exists_δ_cochain_repr`
for the `Hom_G(X_•, -)` complex of the complete standard resolution.

For a short exact sequence `SA : 0 → A′ →i A → A″ → 0` of `G`-modules and a
cocycle `a''` at degree `p` of `homCochainComplex SA.X₃` representing a class
`α ∈ Ĥᵖ(A″)` — i.e. `α` maps to `⟦a''⟧` under the comparison bridge — there exist:

* a cochain `a` at degree `p` of `homCochainComplex SA.X₂` lifting `a''` along the
  degreewise epimorphism `g∘- : (X_p ⟶ A) → (X_p ⟶ A″)`;
* a cochain `a'` at degree `p + 1` of `homCochainComplex SA.X₁` with
  `i∘a' = ∂ a` (obtained by inverting the degreewise monomorphism on the range),
  which is automatically a cocycle;

such that the class `⟦a'⟧` transports to `TateCohomology.δ hSA α` through the
comparison bridge `tateCohomologyIsoLinearYonedaHomology`.

The elements and their images are phrased through the additive forgetful functor
`forget₂ (ModuleCat k) Ab`, matching Mathlib's snake-lemma chain-level
representative `ShortComplex.ShortExact.δ_apply`, from which the proof is
assembled together with the naturality of the comparison bridge in `A`.  The proof
is deferred to `cup-14-1-1-1-2-1`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii),(iv); cup:delta-both-tate(a)
-- Rule 7 (45 lines): necessary — it is the snake-lemma chase (lift through the degreewise epi,
-- invert the degreewise mono, `δ_apply`) plus the bridge-compatibility transport; no general
-- lemma to extract beyond `ShortComplex.ShortExact.δ_apply`, which it already uses. Not circular.
theorem exists_tateδ_cochain_repr {SA : ShortComplex (Rep k G)} (hSA : SA.ShortExact)
    {p : ℤ}
    (a'' : (forget₂ (ModuleCat k) Ab).obj ((homCochainComplex SA.X₃).X p))
    (ha'' : (forget₂ (ModuleCat k) Ab).map ((homCochainComplex SA.X₃).d p (p + 1)) a'' = 0)
    (α : (forget₂ (ModuleCat k) Ab).obj (tateCohomology SA.X₃ p))
    (hα : (forget₂ (ModuleCat k) Ab).map (tateCohomologyIsoLinearYonedaHomology SA.X₃ p).hom α
        = (forget₂ (ModuleCat k) Ab).map ((homCochainComplex SA.X₃).homologyπ p)
            ((homCochainComplex SA.X₃).cyclesMk a'' (p + 1) (by simp) ha'')) :
    ∃ (a : (forget₂ (ModuleCat k) Ab).obj ((homCochainComplex SA.X₂).X p))
      (a' : (forget₂ (ModuleCat k) Ab).obj ((homCochainComplex SA.X₁).X (p + 1)))
      (_hg : (forget₂ (ModuleCat k) Ab).map ((homCochainMap SA.g).f p) a = a'')
      (_hf : (forget₂ (ModuleCat k) Ab).map ((homCochainMap SA.f).f (p + 1)) a'
          = (forget₂ (ModuleCat k) Ab).map ((homCochainComplex SA.X₂).d p (p + 1)) a)
      (ha' : (forget₂ (ModuleCat k) Ab).map ((homCochainComplex SA.X₁).d (p + 1) (p + 1 + 1)) a'
          = 0),
      (forget₂ (ModuleCat k) Ab).map (tateCohomologyIsoLinearYonedaHomology SA.X₁ (p + 1)).hom
          ((forget₂ (ModuleCat k) Ab).map (TateCohomology.δ hSA p) α)
        = (forget₂ (ModuleCat k) Ab).map ((homCochainComplex SA.X₁).homologyπ (p + 1))
            ((homCochainComplex SA.X₁).cyclesMk a' (p + 1 + 1) (by simp) ha') := by
  classical
  simp only [homCochainMap_eq_homComplexFunctor_map]
  -- Work with the short exact sequence of `Hom_G(X_•, -)` complexes; its snake
  -- connecting map is `homComplexδ`, definitionally `hS.δ p (p+1) rfl`.
  set SC := SA.map homComplexFunctor with hSC
  set hS := map_homComplexFunctor_shortExact hSA with hS_def
  have hSdeg := (HomologicalComplex.shortExact_iff_degreewise_shortExact SC).1 hS
  -- Lift the degree-`p` cocycle `a''` through the degreewise epimorphism `g`.
  have hg_surj : Function.Surjective (SC.g.f p) := (hSdeg p).moduleCat_surjective_g
  obtain ⟨a, ha⟩ := hg_surj a''
  -- `d a` lies in the kernel of `g` in degree `p+1`.
  set dY := (SC.X₂.d p (p + 1)) a with hdY
  have hg_dY : (SC.g.f (p + 1)) dY = 0 := by
    rw [hdY]
    have hcomm := congr(($(SC.g.comm p (p + 1))) a)
    simp only [ModuleCat.comp_apply] at hcomm
    rw [← hcomm, ha]
    exact ha''
  -- Invert the degreewise monomorphism `f` on `d a` to obtain the cocycle `a'`.
  have hex : ∀ x₂ : SC.X₂.X (p + 1), SC.g.f (p + 1) x₂ = 0 →
      ∃ x₁ : SC.X₁.X (p + 1), SC.f.f (p + 1) x₁ = x₂ :=
    (ShortComplex.moduleCat_exact_iff _).1 (hSdeg (p + 1)).exact
  obtain ⟨a', ha'⟩ := hex dY hg_dY
  -- Repackage the witnesses in the `forget₂ _ Ab` form used by `δ_apply`.
  have hx₂_ab : (forget₂ (ModuleCat k) Ab).map (SC.g.f p) a = a'' := ha
  have hx₁_ab : (forget₂ (ModuleCat k) Ab).map (SC.f.f (p + 1)) a'
      = (forget₂ (ModuleCat k) Ab).map (SC.X₂.d p (p + 1)) a := ha'
  have hx₃_ab : (forget₂ (ModuleCat k) Ab).map (SC.X₃.d p (p + 1)) a'' = 0 := ha''
  -- Chain-level representative of the `Hom`-complex connecting map (snake lemma).
  have hδ := hS.δ_apply p (p + 1) rfl a'' hx₃_ab a hx₂_ab a' hx₁_ab (p + 1 + 1) (by simp)
  -- Bridge compatibility of `TateCohomology.δ` with `homComplexδ`, evaluated at `α`.
  have hc :
      (forget₂ (ModuleCat k) Ab).map (tateCohomologyIsoLinearYonedaHomology SA.X₁ (p + 1)).hom
          ((forget₂ (ModuleCat k) Ab).map (TateCohomology.δ hSA p) α)
        = (forget₂ (ModuleCat k) Ab).map (homComplexδ hSA p)
            ((forget₂ (ModuleCat k) Ab).map
              (tateCohomologyIsoLinearYonedaHomology SA.X₃ p).hom α) := by
    have h := congr(((forget₂ (ModuleCat k) Ab).map $(tateδ_bridge_compat hSA p)) α)
    simpa only [Functor.map_comp, ConcreteCategory.comp_apply] using h
  refine ⟨a, a', hx₂_ab, hx₁_ab,
    hS.d_eq_zero_of_f_eq_d_apply p (p + 1) a a' hx₁_ab (p + 1 + 1), ?_⟩
  rw [hc, hα]
  exact hδ

/-! ## Per-slot descent-reduction helpers for `cup:delta-both`(a)

blueprint.tex `\label{cup:delta-both}`(a), descent step.  These two mirror lemmas
perform the chain-level descent for ONE
`tensorHom (TateCohomology.δ …) (𝟙 …) ≫ tateCupOfDiagonal …` summand each (a left-slot and a
right-slot version).  They package the connecting-cochain data produced by
`exists_tateδ_cochain_repr` (the lift `a_lift`, the connecting cocycle `za`, and
the pure `Rep k G`-morphism identities `iCycles za ≫ SA.f = ∂ ≫ a_lift`,
`a_lift ≫ SA.g = a''`) together with the reduction of the descended composite to
the bridge-inverse of a `homCochainComplex C`-homology class of `cochainCup`
(through `cyclesCup`) on those connecting cochains.

These are the bridge that the final assembly `tateCupOfDiagonal_delta_both`
(cup-14-1-1-2-2) consumes in its step 4: `obtain` the data of both mirrors and
feed the `Rep`-morphism identities to the chain-level HEART
`cochainCup_delta_both_heart`, reading the class = `0` off the coboundary RHS.

Note on placement: the deliverable text names `CFT/Cup/CochainDescent.lean`, but
`exists_tateδ_cochain_repr` (a required ingredient) lives here in
`TateConnectingCochain`, which *imports* `CochainDescent`; placing these helpers
in `CochainDescent` would create an import cycle.  They are therefore stated here,
the same relocation applied to `tateCupOfDiagonal_delta_left/right`. -/

local notation3 "X" => completeStandardComplex k G

/-- Applying `forget₂ (ModuleCat k) Ab` to a `ModuleCat k` morphism and evaluating
at an element agrees with evaluating the underlying linear map; `forget₂_map` is
`rfl`. -/
private lemma forget₂Ab_apply {M N : ModuleCat k} (f : M ⟶ N) (x : M) :
    (forget₂ (ModuleCat k) Ab).map f x = f.hom x := rfl

/-- The differential of the `Hom`-cochain complex is precomposition with the
resolution differential: `∂ f = (X).d (i+1) i ≫ f`. -/
private lemma homCochainComplex_d_hom {A : Rep k G} (i : ℤ)
    (f : (homCochainComplex A).X i) :
    ((homCochainComplex A).d i (i + 1)).hom f
      = (completeStandardComplex k G).d (i + 1) i ≫ f := by
  simp only [homCochainComplex, ChainComplex.linearYonedaObj_d]
  rfl

private lemma homCochainComplex_d_hom' {A : Rep k G} (i j : ℤ)
    (f : (homCochainComplex A).X i) :
    ((homCochainComplex A).d i j).hom f
      = (completeStandardComplex k G).d j i ≫ f := by
  simp only [homCochainComplex, ChainComplex.linearYonedaObj_d]
  rfl

/-- **Per-slot descent reduction, left slot** (`cup:delta-both`(a), steps 1–3).

For a short exact sequence `SA`, a target `C`, a pairing `ψ : SA.X₁ ⊗ B ⟶ C`, a
Tate class `α ∈ Ĥᵖ(SA.X₃)` with cocycle representative `a''` (bridge image `⟦a''⟧`,
via `hα` — exactly the `a''`, `ha''`, `α`, `hα` inputs of
`exists_tateδ_cochain_repr`) and a Tate class `β ∈ Ĥᵍ(B)` with cocycle
representative `b''` (`hβ`), there exist the lift `a_lift` and the connecting
cocycle `za` produced by `exists_tateδ_cochain_repr` satisfying the pure
`Rep`-morphism identities `iCycles za ≫ SA.f = ∂ ≫ a_lift`, `a_lift ≫ SA.g = a''`
and the `TateCohomology.δ`-compatibility `⟦za⟧` bridges to `TateCohomology.δ hSA p α`, such that the
descended composite `(tensorHom (TateCohomology.δ) (𝟙) ≫ tateCupOfDiagonal) (α ⊗ β)` equals
the bridge-inverse of the `homCochainComplex C`-homology class of
`cochainCup D ψ (p+1) q a_conn b''` (through `cyclesCup`). -/
-- blueprint.tex cup:delta-both (Prop. 2.20)(a) — left-slot per-summand descent
theorem tateδ_cup_left_descent (D : DiagonalApprox k G)
    {SA : ShortComplex (Rep k G)} (hSA : SA.ShortExact) {B C : Rep k G}
    (ψ : SA.X₁ ⊗ B ⟶ C) {p q : ℤ}
    (a'' : (forget₂ (ModuleCat k) Ab).obj ((homCochainComplex SA.X₃).X p))
    (ha'' : (forget₂ (ModuleCat k) Ab).map ((homCochainComplex SA.X₃).d p (p + 1)) a'' = 0)
    (α : (forget₂ (ModuleCat k) Ab).obj (tateCohomology SA.X₃ p))
    (hα : (forget₂ (ModuleCat k) Ab).map (tateCohomologyIsoLinearYonedaHomology SA.X₃ p).hom α
        = (forget₂ (ModuleCat k) Ab).map ((homCochainComplex SA.X₃).homologyπ p)
            ((homCochainComplex SA.X₃).cyclesMk a'' (p + 1) (by simp) ha''))
    (β : tateCohomology B q)
    (b'' : (forget₂ (ModuleCat k) Ab).obj ((homCochainComplex B).X q))
    (hb'' : (forget₂ (ModuleCat k) Ab).map ((homCochainComplex B).d q (q + 1)) b'' = 0)
    (hβ : (forget₂ (ModuleCat k) Ab).map (tateCohomologyIsoLinearYonedaHomology B q).hom β
        = (forget₂ (ModuleCat k) Ab).map ((homCochainComplex B).homologyπ q)
            ((homCochainComplex B).cyclesMk b'' (q + 1) (by simp) hb'')) :
    ∃ (a_lift : (X).X p ⟶ SA.X₂) (za : (homCochainComplex SA.X₁).cycles (p + 1)),
      (((homCochainComplex SA.X₁).iCycles (p + 1)).hom za ≫ SA.f
          = (X).d (p + 1) p ≫ a_lift) ∧
      (a_lift ≫ SA.g = a'') ∧
      (((homCochainComplex SA.X₁).homologyπ (p + 1)).hom za
          = (tateCohomologyIsoLinearYonedaHomology SA.X₁ (p + 1)).hom.hom
              ((TateCohomology.δ hSA p).hom α)) ∧
      (MonoidalCategory.tensorHom (TateCohomology.δ hSA p)
              (𝟙 (tateCohomology B q)) ≫
            tateCupOfDiagonal D SA.X₁ B C ψ (p + 1) q).hom (α ⊗ₜ[k] β)
        = (tateCohomologyIsoLinearYonedaHomology C ((p + 1) + q)).inv.hom
            (((homCochainComplex C).homologyπ ((p + 1) + q)).hom
              ((cyclesCup D ψ (p + 1) q).hom
                (za ⊗ₜ[k] (homCochainComplex B).cyclesMk b'' (q + 1) (by simp) hb''))) := by
  obtain ⟨a, a', hg, hf, ha', hcompat⟩ := exists_tateδ_cochain_repr hSA a'' ha'' α hα
  set za := (homCochainComplex SA.X₁).cyclesMk a' (p + 1 + 1) (by simp) ha' with hza_def
  set zb := (homCochainComplex B).cyclesMk b'' (q + 1) (by simp) hb'' with hzb_def
  -- underlying cochain of the connecting cocycle `za` is `a'`.
  have hi : ((homCochainComplex SA.X₁).iCycles (p + 1)).hom za = a' := by
    have h := (homCochainComplex SA.X₁).i_cyclesMk a' (p + 1 + 1) (by simp) ha'
    simpa only [forget₂Ab_apply, hza_def] using h
  -- translate the `forget₂ … Ab` identities into pure `Rep`-morphism identities.
  simp only [forget₂Ab_apply, homCochainComplex_d_hom] at hg hf
  refine ⟨a, za, ?_, hg, ?_, ?_⟩
  · rw [hi]; exact hf
  · -- `TateCohomology.δ`-compatibility of `⟦za⟧`.
    have h := hcompat
    simp only [forget₂Ab_apply] at h
    exact h.symm
  · -- the descent computation.
    have hbridgeA : (tateCohomologyIsoLinearYonedaHomology SA.X₁ (p + 1)).hom.hom
          ((TateCohomology.δ hSA p).hom α)
        = ((homCochainComplex SA.X₁).homologyπ (p + 1)).hom za := by
      have h := hcompat
      simp only [forget₂Ab_apply] at h
      exact h
    have hbridgeB : (tateCohomologyIsoLinearYonedaHomology B q).hom.hom β
        = ((homCochainComplex B).homologyπ q).hom zb := by
      have h := hβ
      simp only [forget₂Ab_apply] at h
      exact h
    change (tateCohomologyIsoLinearYonedaHomology C ((p + 1) + q)).inv.hom
        ((linearYonedaCupHomology D ψ (p + 1) q).hom
          ((tateCohomologyIsoLinearYonedaHomology SA.X₁ (p + 1)).hom.hom
              ((TateCohomology.δ hSA p).hom α)
            ⊗ₜ[k] (tateCohomologyIsoLinearYonedaHomology B q).hom.hom β)) = _
    rw [hbridgeA, hbridgeB, linearYonedaCupHomology_homologyπ_tmul]

/-- **Per-slot descent reduction, right slot** (`cup:delta-both`(a), steps 1–3).

Right-slot mirror of `tateδ_cup_left_descent`: the connecting map acts in the
second slot.  For a short exact sequence `SB`, a target `C`, a pairing
`ψ : A ⊗ SB.X₁ ⟶ C`, a Tate class `α ∈ Ĥᵖ(A)` with cocycle representative `a''`
(`hα`) and a Tate class `β ∈ Ĥᵍ(SB.X₃)` with cocycle representative `b''` (bridge
image `⟦b''⟧`, via `hβ` — exactly the `b''`, `hb''`, `β`, `hβ` inputs of
`exists_tateδ_cochain_repr`), there exist the lift `b_lift` and the connecting
cocycle `zb` produced by `exists_tateδ_cochain_repr` satisfying the pure
`Rep`-morphism identities and the `TateCohomology.δ`-compatibility, such that the descended
composite `(tensorHom (𝟙) (TateCohomology.δ) ≫ tateCupOfDiagonal) (α ⊗ β)` equals the
bridge-inverse of the `homCochainComplex C`-homology class of
`cochainCup D ψ p (q+1) a'' b_conn` (through `cyclesCup`). -/
-- blueprint.tex cup:delta-both (Prop. 2.20)(a) — right-slot per-summand descent
theorem tateδ_cup_right_descent (D : DiagonalApprox k G)
    {SB : ShortComplex (Rep k G)} (hSB : SB.ShortExact) {A C : Rep k G}
    (ψ : A ⊗ SB.X₁ ⟶ C) {p q : ℤ}
    (α : tateCohomology A p)
    (a'' : (forget₂ (ModuleCat k) Ab).obj ((homCochainComplex A).X p))
    (ha'' : (forget₂ (ModuleCat k) Ab).map ((homCochainComplex A).d p (p + 1)) a'' = 0)
    (hα : (forget₂ (ModuleCat k) Ab).map (tateCohomologyIsoLinearYonedaHomology A p).hom α
        = (forget₂ (ModuleCat k) Ab).map ((homCochainComplex A).homologyπ p)
            ((homCochainComplex A).cyclesMk a'' (p + 1) (by simp) ha''))
    (β : (forget₂ (ModuleCat k) Ab).obj (tateCohomology SB.X₃ q))
    (b'' : (forget₂ (ModuleCat k) Ab).obj ((homCochainComplex SB.X₃).X q))
    (hb'' : (forget₂ (ModuleCat k) Ab).map ((homCochainComplex SB.X₃).d q (q + 1)) b'' = 0)
    (hβ : (forget₂ (ModuleCat k) Ab).map (tateCohomologyIsoLinearYonedaHomology SB.X₃ q).hom β
        = (forget₂ (ModuleCat k) Ab).map ((homCochainComplex SB.X₃).homologyπ q)
            ((homCochainComplex SB.X₃).cyclesMk b'' (q + 1) (by simp) hb'')) :
    ∃ (b_lift : (X).X q ⟶ SB.X₂) (zb : (homCochainComplex SB.X₁).cycles (q + 1)),
      (((homCochainComplex SB.X₁).iCycles (q + 1)).hom zb ≫ SB.f
          = (X).d (q + 1) q ≫ b_lift) ∧
      (b_lift ≫ SB.g = b'') ∧
      (((homCochainComplex SB.X₁).homologyπ (q + 1)).hom zb
          = (tateCohomologyIsoLinearYonedaHomology SB.X₁ (q + 1)).hom.hom
              ((TateCohomology.δ hSB q).hom β)) ∧
      (MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
              (TateCohomology.δ hSB q) ≫
            tateCupOfDiagonal D A SB.X₁ C ψ p (q + 1)).hom (α ⊗ₜ[k] β)
        = (tateCohomologyIsoLinearYonedaHomology C (p + (q + 1))).inv.hom
            (((homCochainComplex C).homologyπ (p + (q + 1))).hom
              ((cyclesCup D ψ p (q + 1)).hom
                ((homCochainComplex A).cyclesMk a'' (p + 1) (by simp) ha'' ⊗ₜ[k] zb))) := by
  obtain ⟨b, b', hg, hf, hb', hcompat⟩ := exists_tateδ_cochain_repr hSB b'' hb'' β hβ
  set zb := (homCochainComplex SB.X₁).cyclesMk b' (q + 1 + 1) (by simp) hb' with hzb_def
  set za := (homCochainComplex A).cyclesMk a'' (p + 1) (by simp) ha'' with hza_def
  have hi : ((homCochainComplex SB.X₁).iCycles (q + 1)).hom zb = b' := by
    have h := (homCochainComplex SB.X₁).i_cyclesMk b' (q + 1 + 1) (by simp) hb'
    simpa only [forget₂Ab_apply, hzb_def] using h
  simp only [forget₂Ab_apply, homCochainComplex_d_hom] at hg hf
  refine ⟨b, zb, ?_, hg, ?_, ?_⟩
  · rw [hi]; exact hf
  · have h := hcompat
    simp only [forget₂Ab_apply] at h
    exact h.symm
  · have hbridgeA : (tateCohomologyIsoLinearYonedaHomology A p).hom.hom α
        = ((homCochainComplex A).homologyπ p).hom za := by
      have h := hα
      simp only [forget₂Ab_apply] at h
      exact h
    have hbridgeB : (tateCohomologyIsoLinearYonedaHomology SB.X₁ (q + 1)).hom.hom
          ((TateCohomology.δ hSB q).hom β)
        = ((homCochainComplex SB.X₁).homologyπ (q + 1)).hom zb := by
      have h := hcompat
      simp only [forget₂Ab_apply] at h
      exact h
    change (tateCohomologyIsoLinearYonedaHomology C (p + (q + 1))).inv.hom
        ((linearYonedaCupHomology D ψ p (q + 1)).hom
          ((tateCohomologyIsoLinearYonedaHomology A p).hom.hom α
            ⊗ₜ[k] (tateCohomologyIsoLinearYonedaHomology SB.X₁ (q + 1)).hom.hom
                ((TateCohomology.δ hSB q).hom β))) = _
    rw [hbridgeA, hbridgeB, linearYonedaCupHomology_homologyπ_tmul]

/-- **Cocycle representative of a Tate class** (`cup:delta-both`(a), step 1).
Every Tate class `α ∈ Ĥᵖ(M)` (transported through the comparison bridge to a
`homCochainComplex M`-homology class) is `⟦a''⟧` for a genuine cocycle `a''` of
`homCochainComplex M` at degree `p`.  This packages the surjectivity of
`homologyπ` together with the `iCycles`/`cyclesMk` round-trip in exactly the
`a''`, `ha''`, `hα` shape consumed by `tateδ_cup_left_descent` /
`tateδ_cup_right_descent`. -/
-- blueprint.tex cup:delta-both (Prop. 2.20)(a) — cocycle representative extraction
theorem exists_tateCohomology_cocycle_repr (M : Rep k G) (p : ℤ)
    (α : (forget₂ (ModuleCat k) Ab).obj (tateCohomology M p)) :
    ∃ (a'' : (forget₂ (ModuleCat k) Ab).obj ((homCochainComplex M).X p))
      (ha'' : (forget₂ (ModuleCat k) Ab).map ((homCochainComplex M).d p (p + 1)) a'' = 0),
      (forget₂ (ModuleCat k) Ab).map (tateCohomologyIsoLinearYonedaHomology M p).hom α
        = (forget₂ (ModuleCat k) Ab).map ((homCochainComplex M).homologyπ p)
            ((homCochainComplex M).cyclesMk a'' (p + 1) (by simp) ha'') := by
  have hsurj : Function.Surjective ((homCochainComplex M).homologyπ p).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨z, hz⟩ := hsurj ((tateCohomologyIsoLinearYonedaHomology M p).hom.hom α)
  set a'' := ((homCochainComplex M).iCycles p).hom z with ha''def
  have ha'' : (forget₂ (ModuleCat k) Ab).map ((homCochainComplex M).d p (p + 1)) a'' = 0 := by
    rw [forget₂Ab_apply]
    have h := congr($((homCochainComplex M).iCycles_d p (p + 1)) z)
    simpa only [a'', ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using h
  refine ⟨a'', ha'', ?_⟩
  have hzmk : (homCochainComplex M).cyclesMk a'' (p + 1) (by simp) ha'' = z := by
    apply (ModuleCat.mono_iff_injective ((homCochainComplex M).iCycles p)).mp inferInstance
    have h := (homCochainComplex M).i_cyclesMk a'' (p + 1) (by simp) ha''
    simpa only [forget₂Ab_apply, a''] using h
  rw [forget₂Ab_apply, forget₂Ab_apply, hzmk]
  exact hz.symm

/-- Degree-reindexing `eqToHom` on homology commutes with `homologyπ` (element
form).  Local copy of the `private` helper in `HomComplexConnecting`. -/
private lemma homologyπ_comp_eqToHom_apply' {K : CochainComplex (ModuleCat k) ℤ} {a b : ℤ}
    (h : a = b) (z : K.cycles a) :
    (eqToHom (congrArg (fun n => K.homology n) h)).hom ((K.homologyπ a).hom z)
      = (K.homologyπ b).hom ((eqToHom (congrArg (fun n => K.cycles n) h)).hom z) := by
  subst h; simp

/-- Degree-reindexing `eqToHom` on cycles commutes with `iCycles` (element form). -/
private lemma iCycles_comp_eqToHom_apply' {K : CochainComplex (ModuleCat k) ℤ} {a b : ℤ}
    (h : a = b) (z : K.cycles a) :
    (K.iCycles b).hom ((eqToHom (congrArg (fun n => K.cycles n) h)).hom z)
      = (eqToHom (congrArg (fun n => K.X n) h)).hom ((K.iCycles a).hom z) := by
  subst h; simp

set_option backward.isDefEq.respectTransparency.types false in
/-- The degree-reindexing `eqToHom` on the `Hom`-cochain object, applied to a
cochain `u : X_a ⟶ M`, is precomposition of `u` by the resolution's
degree-`eqToHom`.  Local copy. -/
private lemma homCochainComplex_X_eqToHom_apply' {M : Rep k G} {a b : ℤ} (h : a = b)
    (u : (homCochainComplex M).X a) :
    (eqToHom (congrArg (fun n => (homCochainComplex M).X n) h)).hom u
      = eqToHom (congrArg (fun n => (completeStandardComplex k G).X n) h.symm) ≫ u := by
  subst h; simp

/-- The inverse of the comparison bridge commutes with the degree `eqToHom`
bookkeeping (element form).  Local copy. -/
private lemma bridge_inv_eqToHom_apply' (S1 : Rep k G) {a b : ℤ} (h : a = b)
    (x : (homCochainComplex S1).homology a) :
    (eqToHom (congrArg (tateCohomology S1) h)).hom
        ((tateCohomologyIsoLinearYonedaHomology S1 a).inv.hom x)
      = (tateCohomologyIsoLinearYonedaHomology S1 b).inv.hom
          ((eqToHom (congrArg (fun n => (homCochainComplex S1).homology n) h)).hom x) := by
  subst h; simp

/-- `iCycles` of a cocycle cup is the chain-level cup on the underlying cochains.
Local copy of the `private` `iCycles_cyclesCup` in `HomComplexConnecting`. -/
private lemma iCycles_cyclesCup' {A B C : Rep k G} (D : DiagonalApprox k G)
    (φ : A ⊗ B ⟶ C) (p q : ℤ)
    (za : (homCochainComplex A).cycles p) (zb : (homCochainComplex B).cycles q) :
    ((homCochainComplex C).iCycles (p + q)).hom ((cyclesCup D φ p q).hom (za ⊗ₜ[k] zb))
      = cochainCup D φ p q (((homCochainComplex A).iCycles p).hom za)
          (((homCochainComplex B).iCycles q).hom zb) := by
  rw [← ModuleCat.comp_apply]
  simp only [cyclesCup, HomologicalComplex.liftCycles_i, cochainCupMap, cochainCupBilin]
  rfl

/-- `iCycles` (in `.hom` form) of a `cyclesMk` element recovers the underlying
cochain. -/
private lemma iCycles_cyclesMk' {M : Rep k G} (i j : ℤ)
    (hj : (ComplexShape.up ℤ).next i = j)
    (x : (forget₂ (ModuleCat k) Ab).obj ((homCochainComplex M).X i))
    (hx : ((forget₂ (ModuleCat k) Ab).map ((homCochainComplex M).d i j)) x = 0) :
    ((homCochainComplex M).iCycles i).hom ((homCochainComplex M).cyclesMk x j hj hx) = x := by
  have h := (homCochainComplex M).i_cyclesMk x j hj hx
  simpa only [forget₂Ab_apply] using h

set_option backward.isDefEq.respectTransparency.types false in
/-- **Annihilating two-sided `δ`-compatibility of `tateCupOfDiagonal`**
(`cup:delta-both-tate`(a), chain-level core).  For short exact sequences `SA`,
`SB`, a target `C`, and a pairing `φ : SA.X₂ ⊗ SB.X₂ ⟶ C` annihilating
`SA.X₁ ⊗ SB.X₁` (`hann`) with induced pairings `φ_left`, `φ_right`
(`hleft`, `hright`), for every `p q : ℤ`,
`(δα) ∪ β + (-1)ᵖ α ∪ (δβ) = 0` in `Ĥ^{p+q+1}(G, C)`, the target held fixed on
both summands, with `δ = TateCohomology.δ`.

Relocated here from `CFT.Cup.CochainDescent` (where the statement originally sat
next to `tateCupOfDiagonal`): the proof consumes `exists_tateδ_cochain_repr` and
the per-slot descent helpers `tateδ_cup_left_descent` / `tateδ_cup_right_descent`,
which live in this file and cannot be referenced from `CochainDescent` without an
import cycle.  Consumed by `CFT.Cup.Tate` (`tateCup_delta_both`). -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a), chain-level core for tateCupOfDiagonal
-- Rule 7 (~56 lines): the length is the assembly of four already-extracted pieces (the two
-- per-slot descents, the injectivity of the bridge inverse, the chain-level HEART); what remains
-- is the `(-1)^p` sign reconciliation `hsgn` and the degree-cast bookkeeping of `hbd`. The sign
-- step is the same as `neg_one_pow_natAbs_zsmul_negOnePow` (HomComplexConnecting, private there);
-- no construction is wrong. Not circular: the HEART is proved independently in CochainDescent.
theorem tateCupOfDiagonal_delta_both (D : DiagonalApprox k G)
    {SA SB : ShortComplex (Rep k G)} (hSA : SA.ShortExact) (hSB : SB.ShortExact)
    (C : Rep k G)
    (φ : SA.X₂ ⊗ SB.X₂ ⟶ C)
    (φ_left : SA.X₃ ⊗ SB.X₁ ⟶ C)
    (φ_right : SA.X₁ ⊗ SB.X₃ ⟶ C)
    (_hann : MonoidalCategory.tensorHom SA.f SB.f ≫ φ = 0)
    (_hleft : MonoidalCategory.tensorHom (𝟙 SA.X₂) SB.f ≫ φ =
      MonoidalCategory.tensorHom SA.g (𝟙 SB.X₁) ≫ φ_left)
    (_hright : MonoidalCategory.tensorHom SA.f (𝟙 SB.X₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 SA.X₁) SB.g ≫ φ_right)
    (p q : ℤ) :
    MonoidalCategory.tensorHom (TateCohomology.δ hSA p)
          (𝟙 (tateCohomology SB.X₃ q)) ≫
        tateCupOfDiagonal D SA.X₁ SB.X₃ C φ_right (p + 1) q ≫
          eqToHom (by rw [show ((p + 1) + q : ℤ) = p + (q + 1) by ring])
      + ((-1 : k) ^ p.natAbs) •
          (MonoidalCategory.tensorHom (𝟙 (tateCohomology SA.X₃ p))
              (TateCohomology.δ hSB q) ≫
            tateCupOfDiagonal D SA.X₃ SB.X₁ C φ_left p (q + 1))
      = 0 := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun α β => ?_)
  obtain ⟨a'', ha'', hα⟩ := exists_tateCohomology_cocycle_repr SA.X₃ p α
  obtain ⟨b'', hb'', hβ⟩ := exists_tateCohomology_cocycle_repr SB.X₃ q β
  obtain ⟨a_lift, za, hconnA, hgA, _hbrA, hdescL⟩ :=
    tateδ_cup_left_descent D hSA φ_right a'' ha'' α hα β b'' hb'' hβ
  obtain ⟨b_lift, zb, hconnB, hgB, _hbrB, hdescR⟩ :=
    tateδ_cup_right_descent D hSB φ_left α a'' ha'' hα β b'' hb'' hβ
  have hL := hdescL
  rw [ModuleCat.comp_apply] at hL
  rw [ModuleCat.hom_add, ModuleCat.hom_smul, LinearMap.add_apply, LinearMap.smul_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    hL, hdescR]
  have hinj : Function.Injective
      (ModuleCat.Hom.hom (tateCohomologyIsoLinearYonedaHomology C (p + (q + 1))).inv) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [bridge_inv_eqToHom_apply' C (show (p + 1 + q : ℤ) = p + (q + 1) by ring),
    ← map_smul, ← map_add,
    ← map_zero (ModuleCat.Hom.hom (tateCohomologyIsoLinearYonedaHomology C (p + (q + 1))).inv),
    hinj.eq_iff]
  rw [homologyπ_comp_eqToHom_apply' (show (p + 1 + q : ℤ) = p + (q + 1) by ring),
      ← map_smul, ← map_add]
  have hheart := cochainCup_delta_both_heart D SA.f SA.g SB.f SB.g φ φ_left φ_right
    _hleft _hright p q a_lift (((homCochainComplex SA.X₁).iCycles (p + 1)).hom za) a''
    b_lift (((homCochainComplex SB.X₁).iCycles (q + 1)).hom zb) b''
    hgA hconnA hgB hconnB
  have hsgn : ((-1 : k) ^ p.natAbs) = ((Int.negOnePow p : ℤ) : k) := by
    rcases Int.even_or_odd p with hp | hp
    · rw [(Int.natAbs_even.mpr hp).neg_one_pow, Int.negOnePow_even p hp]; simp
    · rw [(Int.natAbs_odd.mpr hp).neg_one_pow, Int.negOnePow_odd p hp]; simp
  have hbd : (eqToHom (congrArg (fun n => (homCochainComplex C).cycles n)
        (show ((p + 1) + q : ℤ) = p + (q + 1) by ring))).hom
          ((cyclesCup D φ_right (p + 1) q).hom
            (za ⊗ₜ[k] (homCochainComplex SB.X₃).cyclesMk b'' (q + 1) (by simp) hb''))
      + ((-1 : k) ^ p.natAbs) • (cyclesCup D φ_left p (q + 1)).hom
          ((homCochainComplex SA.X₃).cyclesMk a'' (p + 1) (by simp) ha'' ⊗ₜ[k] zb)
      = ((homCochainComplex C).toCycles (p + q) (p + (q + 1))).hom
          (cochainCup D φ p q a_lift b_lift) := by
    apply (ModuleCat.mono_iff_injective ((homCochainComplex C).iCycles (p + (q + 1)))).mp
      inferInstance
    rw [map_add, map_smul,
      iCycles_comp_eqToHom_apply' (show (p + 1 + q : ℤ) = p + (q + 1) by ring),
      iCycles_cyclesCup', iCycles_cyclesCup', iCycles_cyclesMk', iCycles_cyclesMk',
      homCochainComplex_X_eqToHom_apply' (show (p + 1 + q : ℤ) = p + (q + 1) by ring),
      ← ModuleCat.comp_apply,
      HomologicalComplex.toCycles_i, homCochainComplex_d_hom']
    have he : (p + (q + 1) : ℤ) = p + q + 1 := by ring
    rw [hsgn, Int.cast_smul_eq_zsmul,
      ← HomologicalComplex.XIsoOfEq_hom_comp_d (completeStandardComplex k G) he (p + q),
      Category.assoc, ← hheart, Preadditive.comp_add, Linear.comp_smul]
    simp only [HomologicalComplex.XIsoOfEq, eqToIso.hom, ← Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp]
    rfl
  rw [hbd, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
  simp

set_option backward.isDefEq.respectTransparency.types false in
/-- **SES-free class-level two-sided cup δ-Leibniz engine** (`cup:delta-both-tate`(a),
SES-free half).  This is the de-SES-ified version of `tateCupOfDiagonal_delta_both`:
instead of taking short exact sequences `SA`/`SB` and the Tate connecting maps
`TateCohomology.δ hSA`/`TateCohomology.δ hSB` to *produce* the connecting-representative
cochains, it takes that connecting-representative cochain data explicitly, over
`X_• = completeStandardComplex k G` (`G` finite), together with the four Tate
classes of those cocycles (pinned through the comparison bridge
`tateCohomologyIsoLinearYonedaHomology`).

Concretely, given coefficient maps `fA`/`gA`/`fB`/`gB`, pairings
`φ`/`φ_left`/`φ_right` satisfying the two compatibility squares `hleft`/`hright`
(the `hann` annihilation square is NOT needed), explicit cochains
`a_lift`/`a_conn`/`a''` and `b_lift`/`b_conn`/`b''` satisfying the heart
hypotheses `hga`/`hfa`/`hgb`/`hfb`, cocycle witnesses for the four
connecting representatives, and the four Tate classes `clA_conn`/`clB''`/`clA''`/
`clB_conn` bridged to the corresponding `homologyπ` classes, the signed sum of the
two class-level connecting cups vanishes in `Ĥ^{p+q+1}(G, C)`.

Everything after the descent identifications copies
`tateCupOfDiagonal_delta_both` verbatim (that part is already SES-free): it applies
`cochainCup_delta_both_heart` to the explicit cochains and pushes the coboundary
RHS to `0` in homology.  This is a strict generalisation of
`tateCupOfDiagonal_delta_both` (it removes the SES hypotheses), so it introduces no
strengthened premise. -/
-- blueprint.tex cup:delta-both-tate (Prop. 2.20)(a), SES-free class-level core
-- Rule 7 (~72 lines): the SES-free twin of `tateCupOfDiagonal_delta_both`; the shared tail
-- (bridge-inverse injectivity + `hbd`) is stated on different data (explicit connecting cochains
-- instead of `obtain`ed ones), so an extraction would take the same eleven hypotheses as the
-- theorem itself. Length is necessary; strategy is the direct one; not circular.
theorem tateCupOfDiagonal_delta_both_heart_class (D : DiagonalApprox k G)
    {A₁ A₂ A₃ B₁ B₂ B₃ C : Rep k G}
    (fA : A₁ ⟶ A₂) (gA : A₂ ⟶ A₃) (fB : B₁ ⟶ B₂) (gB : B₂ ⟶ B₃)
    (φ : A₂ ⊗ B₂ ⟶ C) (φ_left : A₃ ⊗ B₁ ⟶ C) (φ_right : A₁ ⊗ B₃ ⟶ C)
    (hleft : MonoidalCategory.tensorHom (𝟙 A₂) fB ≫ φ =
      MonoidalCategory.tensorHom gA (𝟙 B₁) ≫ φ_left)
    (hright : MonoidalCategory.tensorHom fA (𝟙 B₂) ≫ φ =
      MonoidalCategory.tensorHom (𝟙 A₁) gB ≫ φ_right)
    (p q : ℤ)
    (a_lift : (X).X p ⟶ A₂) (a_conn : (X).X (p + 1) ⟶ A₁) (a'' : (X).X p ⟶ A₃)
    (b_lift : (X).X q ⟶ B₂) (b_conn : (X).X (q + 1) ⟶ B₁) (b'' : (X).X q ⟶ B₃)
    (hga : a_lift ≫ gA = a'') (hfa : a_conn ≫ fA = (X).d (p + 1) p ≫ a_lift)
    (hgb : b_lift ≫ gB = b'') (hfb : b_conn ≫ fB = (X).d (q + 1) q ≫ b_lift)
    (ha_conn : (forget₂ (ModuleCat k) Ab).map
        ((homCochainComplex A₁).d (p + 1) (p + 1 + 1)) a_conn = 0)
    (hb'' : (forget₂ (ModuleCat k) Ab).map ((homCochainComplex B₃).d q (q + 1)) b'' = 0)
    (ha'' : (forget₂ (ModuleCat k) Ab).map ((homCochainComplex A₃).d p (p + 1)) a'' = 0)
    (hb_conn : (forget₂ (ModuleCat k) Ab).map
        ((homCochainComplex B₁).d (q + 1) (q + 1 + 1)) b_conn = 0)
    (clA_conn : tateCohomology A₁ (p + 1))
    (clB'' : tateCohomology B₃ q)
    (clA'' : tateCohomology A₃ p)
    (clB_conn : tateCohomology B₁ (q + 1))
    (hclA_conn : (tateCohomologyIsoLinearYonedaHomology A₁ (p + 1)).hom.hom clA_conn
        = ((homCochainComplex A₁).homologyπ (p + 1)).hom
            ((homCochainComplex A₁).cyclesMk a_conn (p + 1 + 1) (by simp) ha_conn))
    (hclB'' : (tateCohomologyIsoLinearYonedaHomology B₃ q).hom.hom clB''
        = ((homCochainComplex B₃).homologyπ q).hom
            ((homCochainComplex B₃).cyclesMk b'' (q + 1) (by simp) hb''))
    (hclA'' : (tateCohomologyIsoLinearYonedaHomology A₃ p).hom.hom clA''
        = ((homCochainComplex A₃).homologyπ p).hom
            ((homCochainComplex A₃).cyclesMk a'' (p + 1) (by simp) ha''))
    (hclB_conn : (tateCohomologyIsoLinearYonedaHomology B₁ (q + 1)).hom.hom clB_conn
        = ((homCochainComplex B₁).homologyπ (q + 1)).hom
            ((homCochainComplex B₁).cyclesMk b_conn (q + 1 + 1) (by simp) hb_conn)) :
    (eqToHom (congrArg (tateCohomology C)
          (show ((p + 1) + q : ℤ) = p + (q + 1) by ring))).hom
        ((tateCupOfDiagonal D A₁ B₃ C φ_right (p + 1) q).hom (clA_conn ⊗ₜ[k] clB''))
      + ((-1 : k) ^ p.natAbs) •
          (tateCupOfDiagonal D A₃ B₁ C φ_left p (q + 1)).hom (clA'' ⊗ₜ[k] clB_conn)
      = 0 := by
  -- Descent identifications: rewrite the two class-level cups as the bridge-inverse
  -- of the `homCochainComplex C`-homology class of the chain-level cocycle cup.
  have hcupL : (tateCupOfDiagonal D A₁ B₃ C φ_right (p + 1) q).hom (clA_conn ⊗ₜ[k] clB'')
      = (tateCohomologyIsoLinearYonedaHomology C ((p + 1) + q)).inv.hom
          (((homCochainComplex C).homologyπ ((p + 1) + q)).hom
            ((cyclesCup D φ_right (p + 1) q).hom
              ((homCochainComplex A₁).cyclesMk a_conn (p + 1 + 1) (by simp) ha_conn
                ⊗ₜ[k] (homCochainComplex B₃).cyclesMk b'' (q + 1) (by simp) hb''))) := by
    change (tateCohomologyIsoLinearYonedaHomology C ((p + 1) + q)).inv.hom
        ((linearYonedaCupHomology D φ_right (p + 1) q).hom
          ((tateCohomologyIsoLinearYonedaHomology A₁ (p + 1)).hom.hom clA_conn
            ⊗ₜ[k] (tateCohomologyIsoLinearYonedaHomology B₃ q).hom.hom clB'')) = _
    rw [hclA_conn, hclB'', linearYonedaCupHomology_homologyπ_tmul]
  have hcupR : (tateCupOfDiagonal D A₃ B₁ C φ_left p (q + 1)).hom (clA'' ⊗ₜ[k] clB_conn)
      = (tateCohomologyIsoLinearYonedaHomology C (p + (q + 1))).inv.hom
          (((homCochainComplex C).homologyπ (p + (q + 1))).hom
            ((cyclesCup D φ_left p (q + 1)).hom
              ((homCochainComplex A₃).cyclesMk a'' (p + 1) (by simp) ha''
                ⊗ₜ[k] (homCochainComplex B₁).cyclesMk b_conn (q + 1 + 1) (by simp) hb_conn))) := by
    change (tateCohomologyIsoLinearYonedaHomology C (p + (q + 1))).inv.hom
        ((linearYonedaCupHomology D φ_left p (q + 1)).hom
          ((tateCohomologyIsoLinearYonedaHomology A₃ p).hom.hom clA''
            ⊗ₜ[k] (tateCohomologyIsoLinearYonedaHomology B₁ (q + 1)).hom.hom clB_conn)) = _
    rw [hclA'', hclB_conn, linearYonedaCupHomology_homologyπ_tmul]
  rw [hcupL, hcupR]
  -- From here on the argument is SES-free and copies `tateCupOfDiagonal_delta_both`.
  have hinj : Function.Injective
      (ModuleCat.Hom.hom (tateCohomologyIsoLinearYonedaHomology C (p + (q + 1))).inv) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [bridge_inv_eqToHom_apply' C (show (p + 1 + q : ℤ) = p + (q + 1) by ring),
    ← map_smul, ← map_add,
    ← map_zero (ModuleCat.Hom.hom (tateCohomologyIsoLinearYonedaHomology C (p + (q + 1))).inv),
    hinj.eq_iff]
  rw [homologyπ_comp_eqToHom_apply' (show (p + 1 + q : ℤ) = p + (q + 1) by ring),
      ← map_smul, ← map_add]
  have hheart := cochainCup_delta_both_heart D fA gA fB gB φ φ_left φ_right
    hleft hright p q a_lift a_conn a'' b_lift b_conn b''
    hga hfa hgb hfb
  have hsgn : ((-1 : k) ^ p.natAbs) = ((Int.negOnePow p : ℤ) : k) := by
    rcases Int.even_or_odd p with hp | hp
    · rw [(Int.natAbs_even.mpr hp).neg_one_pow, Int.negOnePow_even p hp]; simp
    · rw [(Int.natAbs_odd.mpr hp).neg_one_pow, Int.negOnePow_odd p hp]; simp
  have hbd : (eqToHom (congrArg (fun n => (homCochainComplex C).cycles n)
        (show ((p + 1) + q : ℤ) = p + (q + 1) by ring))).hom
          ((cyclesCup D φ_right (p + 1) q).hom
            ((homCochainComplex A₁).cyclesMk a_conn (p + 1 + 1) (by simp) ha_conn
              ⊗ₜ[k] (homCochainComplex B₃).cyclesMk b'' (q + 1) (by simp) hb''))
      + ((-1 : k) ^ p.natAbs) • (cyclesCup D φ_left p (q + 1)).hom
          ((homCochainComplex A₃).cyclesMk a'' (p + 1) (by simp) ha''
            ⊗ₜ[k] (homCochainComplex B₁).cyclesMk b_conn (q + 1 + 1) (by simp) hb_conn)
      = ((homCochainComplex C).toCycles (p + q) (p + (q + 1))).hom
          (cochainCup D φ p q a_lift b_lift) := by
    apply (ModuleCat.mono_iff_injective ((homCochainComplex C).iCycles (p + (q + 1)))).mp
      inferInstance
    rw [map_add, map_smul,
      iCycles_comp_eqToHom_apply' (show (p + 1 + q : ℤ) = p + (q + 1) by ring),
      iCycles_cyclesCup', iCycles_cyclesCup',
      iCycles_cyclesMk', iCycles_cyclesMk', iCycles_cyclesMk', iCycles_cyclesMk',
      homCochainComplex_X_eqToHom_apply' (show (p + 1 + q : ℤ) = p + (q + 1) by ring),
      ← ModuleCat.comp_apply,
      HomologicalComplex.toCycles_i, homCochainComplex_d_hom']
    have he : (p + (q + 1) : ℤ) = p + q + 1 := by ring
    rw [hsgn, Int.cast_smul_eq_zsmul,
      ← HomologicalComplex.XIsoOfEq_hom_comp_d (completeStandardComplex k G) he (p + q),
      Category.assoc, ← hheart, Preadditive.comp_add, Linear.comp_smul]
    simp only [HomologicalComplex.XIsoOfEq, eqToIso.hom, ← Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp]
    rfl
  rw [hbd, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
  simp

end CFT.Cup
