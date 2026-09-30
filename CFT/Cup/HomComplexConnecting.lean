/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.Cup.CochainDescent

/-!
# The `Hom_G(X_•, -)`-complex short exact sequence and its connecting map (`cup:tate`)

blueprint.tex `\label{cup:tate}` proof, first sentence ("tensoring the
identifications `Hom_G(X_•, A)`"), together with `\label{foundations:tate-les}`.

This module provides the *shared infrastructure* needed to prove the two
connecting-map compatibilities `tateCupOfDiagonal_delta_left` (`cup-12-2-5-1`)
and `tateCupOfDiagonal_delta_right` (`cup-12-2-5-2`): a resolution-independence
statement identifying the Tate connecting map `TateCohomology.δ` with the
homology connecting map of the `Hom_G(X_•, -)` cochain complexes, transported
along the comparison bridge `tateCohomologyIsoLinearYonedaHomology`
(`cup-12-2-1`).

## Main declarations

* `CFT.Cup.homComplexFunctor` — the functor `A ↦ Hom_G(X_•, A)` sending a
  representation to the `Hom`-cochain complex `homCochainComplex A` of the
  complete standard resolution `X_• = completeStandardComplex k G`.  It is
  Mathlib's `ChainComplex.linearYonedaObj` made functorial in the second
  argument via `HomologicalComplex.unopFunctor` and `linearYoneda`.
* `CFT.Cup.map_homComplexFunctor_shortExact` — for a short exact sequence
  `S : ShortComplex (Rep k G)`, applying `homComplexFunctor` degreewise
  preserves short exactness, because each `X_i` is `k[G]`-free hence projective,
  so `Hom_G(X_i, -)` is exact.  This packages the snake-lemma connecting map
  `ShortComplex.ShortExact.δ` for the `Hom`-complex sequence.
* `CFT.Cup.homComplexδ` — the homology connecting map of that sequence.
* `CFT.Cup.tateδ_bridge_compat` — the bridge-compatibility identity: transported
  along `tateCohomologyIsoLinearYonedaHomology` on both factors, the Tate
  connecting map `TateCohomology.δ hS n` equals `homComplexδ hS n`.

## Reuse

`cup:tate` is a `build` node.  We consume Mathlib's `ChainComplex.linearYonedaObj`
(`CategoryTheory.Abelian.Ext`), `HomologicalComplex.unopFunctor`
(`Algebra.Homology.Opposite`), the homology-sequence connecting map
`ShortComplex.ShortExact.δ` (`Algebra.Homology.HomologySequence`), the complete
standard resolution `CFT.Foundations.completeStandardResolution`, and the
comparison bridge of `CFT.Cup.TateComparison`; nothing is redefined here.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CFT.Cup

universe u

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

-- PORT (PORT_STANDARD.md rule 1): the source supplied this enumeration with a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard forbids.  It is declared
-- here as a named `local instance` instead — the same `Fintype.ofFinite` datum, `local` so it does
-- not leak downstream — exactly as the already-ported `CFT/Cup/Diagonal.lean` does.
noncomputable local instance fintypeOfFiniteHomComplexConnecting : Fintype G := Fintype.ofFinite G

open CFT.Foundations

local notation3 "X" => completeStandardComplex k G

/-- **The `Hom_G(X_•, -)` functor.** The functor sending a representation `A` to
the `Hom`-cochain complex `homCochainComplex A = Hom_G(X_•, A)` of the complete
standard resolution, and a `G`-map `f : A ⟶ B` to post-composition with `f`.

Concretely this makes Mathlib's `ChainComplex.linearYonedaObj` functorial in its
second (contravariant Yoneda) argument, via `linearYoneda`, `NatTrans.rightOp`,
`NatTrans.mapHomologicalComplex`, and `HomologicalComplex.unopFunctor`. -/
-- blueprint.tex cup:tate (proof, "the identifications `Hom_G(X_•, A)`")
@[implicit_reducible]
noncomputable def homComplexFunctor : Rep k G ⥤ CochainComplex (ModuleCat k) ℤ where
  obj A := (CFT.Foundations.completeStandardResolution k G).complex.linearYonedaObj k A
  map {A B} f :=
    CategoryTheory.Functor.map
      (HomologicalComplex.unopFunctor (ModuleCat k) (ComplexShape.down ℤ))
      (((NatTrans.mapHomologicalComplex
          (NatTrans.rightOp ((linearYoneda k (Rep k G)).map f)) _).app
          ((CFT.Foundations.completeStandardResolution k G).complex)).op)
  map_id A := by rfl
  map_comp {A B C} f g := by
    simp only [Functor.map_comp, NatTrans.rightOp_comp, NatTrans.mapHomologicalComplex_comp,
      NatTrans.comp_app, op_comp, Functor.map_comp]
    rfl

instance homComplexFunctor_preservesZeroMorphisms :
    (homComplexFunctor (k := k) (G := G)).PreservesZeroMorphisms where
  map_zero A B := by
    ext i : 1
    simp only [homComplexFunctor, HomologicalComplex.unopFunctor_map_f,
      NatTrans.mapHomologicalComplex_app_f, Quiver.Hom.unop_op, HomologicalComplex.zero_f]
    rfl

@[simp]
lemma homComplexFunctor_obj (A : Rep k G) :
    homComplexFunctor.obj A = homCochainComplex A := rfl

omit [Finite G] in
/-- **`Hom_G(W, -)` preserves short exactness for projective `W`.** For a
projective object `W : Rep k G` and a short exact sequence `S`, applying the
covariant linear-hom functor `A ↦ (W ⟶ A)` (Mathlib's `linearYoneda`, flipped)
degreewise preserves short exactness: `Hom(W, -)` is left exact (it preserves
monos and kernels), and projectivity of `W` supplies the missing surjectivity
`Hom(W, B) ↠ Hom(W, C)`. -/
-- blueprint.tex cup:tate (proof, first sentence): exactness of `Hom_G(X_i, -)`
lemma linearYonedaFlip_map_shortExact {W : Rep k G} [Projective W]
    {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (S.map ((linearYoneda k (Rep k G)).flip.obj (Opposite.op W))).ShortExact := by
  have hmono := hS.mono_f
  have hepi := hS.epi_g
  refine { mono_f := ?mono, epi_g := ?epi, exact := ?ex }
  case mono =>
    -- post-composition by the mono `S.f` is injective
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    exact (cancel_mono S.f).1 hab
  case epi =>
    -- projectivity of `W` lifts any `ψ : W ⟶ C` through the epi `S.g`
    rw [ModuleCat.epi_iff_surjective]
    intro ψ
    exact ⟨Projective.factorThru ψ S.g, Projective.factorThru_comp ψ S.g⟩
  case ex =>
    -- exactness in the middle: `φ ≫ S.g = 0` factors through the kernel `S.f`
    -- using projectivity of `W` (`Exact.liftFromProjective`)
    rw [ShortComplex.moduleCat_exact_iff]
    intro φ hφ
    exact ⟨hS.exact.liftFromProjective φ hφ, hS.exact.liftFromProjective_comp φ hφ⟩

/-- **Each term of the complete standard resolution is projective (`cup:tate`).**
The term `X_i = (completeStandardComplex k G).X i` is finitely generated free over
`k[G]` (`CompleteResolution.free`), hence a projective object of `Rep k G`
(freeness transports to projectivity across `Rep.equivalenceModuleMonoidAlgebra`
and `ModuleCat.projective_of_free`). -/
-- blueprint.tex foundations:tate-def (Def. 1.11): `X_i` is `k[G]`-free
instance completeStandardComplex_X_projective (i : ℤ) :
    Projective ((completeStandardComplex k G).X i) := by
  have := ((completeStandardResolution k G).free i).1
  exact Rep.equivalenceModuleMonoidAlgebra.toAdjunction.projective_of_map_projective _
    (ModuleCat.projective_of_free
      (Module.Free.chooseBasis (MonoidAlgebra k G)
        ((completeStandardResolution k G).complex.X i).ρ.asModule))

/-- **`Hom_G(X_•, -)` preserves short exactness degreewise (`cup:tate`).** For a
short exact sequence `S : 0 → A → B → C → 0` of `G`-modules, the induced sequence
of `Hom`-cochain complexes
`Hom_G(X_•, A) → Hom_G(X_•, B) → Hom_G(X_•, C)` is short exact.  This holds
because each term `X_i = completeStandardComplex k G` is a free `k[G]`-module,
hence projective, so the covariant functor `Hom_G(X_i, -)` is exact and preserves
the short exact sequence `0 → A → B → C → 0` in every degree; short exactness of
a sequence of homological complexes is degreewise short exactness. -/
-- blueprint.tex cup:tate (proof, first sentence) + foundations:tate-les (Thm. 1.12)
theorem map_homComplexFunctor_shortExact {S : ShortComplex (Rep k G)} (hS : S.ShortExact) :
    (S.map homComplexFunctor).ShortExact := by
  -- short exactness of a sequence of complexes is degreewise short exactness
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro i
  rw [← ShortComplex.map_comp]
  -- the degree-`i` functor `A ↦ Hom_G(X_i, A)` is definitionally the flipped
  -- linear Yoneda functor on the projective object `X_i`
  exact linearYonedaFlip_map_shortExact (W := (completeStandardComplex k G).X i) hS

/-- **The `Hom`-complex homology connecting map (`cup:tate`).** The snake-lemma
connecting homomorphism
`Hⁿ(Hom_G(X_•, C)) ⟶ Hⁿ⁺¹(Hom_G(X_•, A))`
of the short exact sequence of `Hom`-cochain complexes from
`map_homComplexFunctor_shortExact`.  This is the resolution-side avatar of the
Tate connecting map. -/
-- blueprint.tex cup:tate (proof, first sentence) + foundations:tate-les (Thm. 1.12)
noncomputable abbrev homComplexδ {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (n : ℤ) :
    (homCochainComplex S.X₃).homology n ⟶ (homCochainComplex S.X₁).homology (n + 1) :=
  (map_homComplexFunctor_shortExact hS).δ n (n + 1) rfl

/-- **`homComplexFunctor` on morphisms equals `homCochainComplexMap`.** The
coefficient action of the `Hom_G(X_•, -)` functor packaged here agrees with the
explicit postcomposition chain map `CFT.Cup.homCochainComplexMap` used in
`tateComplexIsoLinearYoneda_naturality`. -/
-- blueprint.tex cup:tate (proof) — identifying the two forms of coefficient functoriality
lemma homComplexFunctor_map_eq {A A' : Rep k G} (f : A ⟶ A') :
    homComplexFunctor.map f = homCochainComplexMap f := by
  apply HomologicalComplex.hom_ext
  intro i
  ext g
  rfl

/-- **Representative computation of `homComplexδ` (`cup:tate`).** The snake-lemma
connecting map `homComplexδ hS n` of the `Hom_G(X_•, -)` short exact sequence is
computed on cocycle representatives exactly as the abstract snake boundary: given
a degree-`n` cocycle `z` of `Hom_G(X_•, S.X₃)` (a map `A ⟶ (homCochainComplex
S.X₃).X n` with `z ≫ d = 0`), a *lift* `y` of `z` along the degreewise-surjective
projection `homComplexFunctor.map S.g` (surjectivity from
`map_homComplexFunctor_shortExact`, i.e. projectivity of each `X_i`), and a
*pullback* `w` along the injection `homComplexFunctor.map S.f` of the differential
`y ≫ d`, the class `homologyπ (liftCycles z)` maps under `homComplexδ hS n` to the
class `homologyπ (liftCycles w)` of the connecting representative `w`.

This is Mathlib's `ShortComplex.ShortExact.δ_eq` ("lift along the surjection,
apply the differential, pull back along the injection") specialized to the short
exact sequence `S.map homComplexFunctor` and the degrees `n ⇝ n + 1`; it is the
reusable representative-level computation consumed by the first-slot δ-Leibniz
descent `linearYonedaCupHomology_delta_left` (`cup-12-2-5-1-2-2`) and reusable by
the second-slot argument (`cup-12-2-5-2`). -/
-- blueprint.tex cup:tate (proof) + foundations:tate-les (Thm. 1.12); via ShortExact.δ_eq
theorem homComplexδ_liftCycles {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (n : ℤ)
    {A : ModuleCat k}
    (z : A ⟶ (homCochainComplex S.X₃).X n)
    (hz : z ≫ (homCochainComplex S.X₃).d n (n + 1) = 0)
    (y : A ⟶ (homCochainComplex S.X₂).X n)
    (hy : y ≫ (homCochainComplexMap S.g).f n = z)
    (w : A ⟶ (homCochainComplex S.X₁).X (n + 1))
    (hw : w ≫ (homCochainComplexMap S.f).f (n + 1) =
        y ≫ (homCochainComplex S.X₂).d n (n + 1)) :
    (homCochainComplex S.X₃).liftCycles z (n + 1) (by simp) hz ≫
        (homCochainComplex S.X₃).homologyπ n ≫ homComplexδ hS n =
      (homCochainComplex S.X₁).liftCycles w (n + 2) (by simp; ring)
        (by
          have hm : Mono (homCochainComplexMap S.f) := by
            rw [← homComplexFunctor_map_eq]
            exact (map_homComplexFunctor_shortExact hS).mono_f
          have hcomm :
              (homCochainComplex S.X₁).d (n + 1) (n + 2) ≫
                  (homCochainComplexMap S.f).f (n + 2) =
                (homCochainComplexMap S.f).f (n + 1) ≫
                  (homCochainComplex S.X₂).d (n + 1) (n + 2) :=
            ((homCochainComplexMap S.f).comm (n + 1) (n + 2)).symm
          have key :
              (w ≫ (homCochainComplex S.X₁).d (n + 1) (n + 2)) ≫
                  (homCochainComplexMap S.f).f (n + 2) = 0 := by
            rw [Category.assoc, hcomm]
            simp only [reassoc_of% hw, HomologicalComplex.d_comp_d, comp_zero]
          exact (cancel_mono ((homCochainComplexMap S.f).f (n + 2))).1
            (key.trans zero_comp.symm)) ≫
        (homCochainComplex S.X₁).homologyπ (n + 1) :=
  (map_homComplexFunctor_shortExact hS).δ_eq n (n + 1) rfl z hz y
    (by change y ≫ (homComplexFunctor.map S.g).f n = z
        rw [homComplexFunctor_map_eq]; exact hy) w
    (by change w ≫ (homComplexFunctor.map S.f).f (n + 1) =
            y ≫ (homCochainComplex S.X₂).d n (n + 1)
        rw [homComplexFunctor_map_eq]; exact hw) (n + 2) (by simp; ring)

/-- Applying `forget₂ (ModuleCat k) Ab` to a morphism and evaluating at an element
agrees with evaluating the underlying linear map; `forget₂_map` is `rfl`. -/
private lemma forget₂Ab_apply {M N : ModuleCat k} (f : M ⟶ N) (x : M) :
    (forget₂ (ModuleCat k) Ab).map f x = f.hom x := rfl

-- BUMP: A.1 — `↑((homCochainComplex M).X a)` vs `X.X a ⟶ M` (`linearYonedaObj` carrier) seam
set_option backward.isDefEq.respectTransparency.types false in
/-- **Element-level connecting-map representative (`cup:tate` (iii)).** The
element-level snake representative of `homComplexδ` on the class of a
`cycles`-object element, bridging the morphism-level `homComplexδ_liftCycles`
(`cup-12-2-5-1-2-1`) to `homologyπ` applied to a `cycles`-object element.

Given a degree-`n` cycles element `za` of `Hom_G(X_•, S.X₃)`, a *lift* `y` of its
underlying cochain `iCycles za` along the surjection `Hom_G(X_•, S.g)`, and a
*pullback* `w` along the injection `Hom_G(X_•, S.f)` of the differential `d y`,
the connecting map `homComplexδ hS n` sends the class `homologyπ za` to the class
`homologyπ (cyclesMk w)` of the connecting representative `w`.

This is Mathlib's concrete snake representative
`CategoryTheory.ShortComplex.ShortExact.δ_apply` specialized to the row
`S.map homComplexFunctor`; it is the reusable element-level computation consumed
by the first- and second-slot δ-Leibniz descents. -/
-- blueprint.tex cup:tate (iii) + cup:delta; via ShortComplex.ShortExact.δ_apply
theorem homComplexδ_homologyπ {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (n : ℤ)
    (za : (homCochainComplex S.X₃).cycles n)
    (y : (homCochainComplex S.X₂).X n)
    (hy : ((homCochainComplexMap S.g).f n).hom y
        = ((homCochainComplex S.X₃).iCycles n).hom za)
    (w : (homCochainComplex S.X₁).X (n + 1))
    (hwf : ((homCochainComplexMap S.f).f (n + 1)).hom w
        = ((homCochainComplex S.X₂).d n (n + 1)).hom y)
    (hw0 : ((homCochainComplex S.X₁).d (n + 1) (n + 2)).hom w = 0) :
    (homComplexδ hS n).hom (((homCochainComplex S.X₃).homologyπ n).hom za)
      = ((homCochainComplex S.X₁).homologyπ (n + 1)).hom
          ((homCochainComplex S.X₁).cyclesMk w (n + 2) (by simp; ring) hw0) := by
  -- The underlying cochain `x₃ := iCycles za` of the cycles element `za`.
  set x₃ : (homCochainComplex S.X₃).X n :=
    ((homCochainComplex S.X₃).iCycles n).hom za with hx₃def
  -- `x₃` is a cocycle: `∂ (iCycles za) = 0`.
  have hx₃M : ((homCochainComplex S.X₃).d n (n + 1)).hom x₃ = 0 := by
    have h := congr($((homCochainComplex S.X₃).iCycles_d n (n + 1)) za)
    simpa only [x₃, ModuleCat.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using h
  have hx₃ : (forget₂ (ModuleCat k) Ab).map ((homCochainComplex S.X₃).d n (n + 1)) x₃ = 0 := by
    rw [forget₂Ab_apply]; exact hx₃M
  -- `za = cyclesMk x₃` (both have underlying cochain `x₃`, and `iCycles` is mono).
  have hza : (homCochainComplex S.X₃).cyclesMk x₃ (n + 1) (by simp) hx₃ = za := by
    apply (ModuleCat.mono_iff_injective ((homCochainComplex S.X₃).iCycles n)).mp inferInstance
    have h := (homCochainComplex S.X₃).i_cyclesMk x₃ (n + 1) (by simp) hx₃
    simpa only [forget₂Ab_apply, x₃] using h
  -- Apply Mathlib's concrete snake representative to the row `S.map homComplexFunctor`.
  have hδ := (map_homComplexFunctor_shortExact hS).δ_apply n (n + 1) rfl x₃ hx₃ y
    (by
      change (forget₂ (ModuleCat k) Ab).map ((homComplexFunctor.map S.g).f n) y = x₃
      rw [forget₂Ab_apply, homComplexFunctor_map_eq]; exact hy)
    w
    (by
      change (forget₂ (ModuleCat k) Ab).map ((homComplexFunctor.map S.f).f (n + 1)) w
            = (forget₂ (ModuleCat k) Ab).map ((homCochainComplex S.X₂).d n (n + 1)) y
      rw [forget₂Ab_apply, forget₂Ab_apply, homComplexFunctor_map_eq]; exact hwf)
    (n + 2) (by simp; ring)
  -- Convert `forget₂ _ Ab` applications back to `ModuleCat` `.hom` applications and
  -- fold `cyclesMk x₃` back to `za`.
  simp only [forget₂Ab_apply] at hδ
  rw [← hza]
  exact hδ

/-- **The comparison natural transformation `tateComplexFunctor ⟶ homComplexFunctor`
(`cup:tate`).** The chain-level comparison isomorphisms
`tateComplexIsoLinearYoneda A` assemble into a natural transformation from the
Tate complex functor to the `Hom_G(X_•, -)` functor; naturality is
`tateComplexIsoLinearYoneda_naturality`. -/
-- blueprint.tex cup:tate (proof, first sentence) — naturality of the comparison of complexes
@[implicit_reducible]
noncomputable def tateToHomComplexNatTrans :
    tateComplexFunctor k G ⟶ homComplexFunctor where
  app A := (tateComplexIsoLinearYoneda A).hom
  naturality {A A'} f := by
    rw [homComplexFunctor_map_eq]
    exact tateComplexIsoLinearYoneda_naturality f

/-- **Alias `homologyδ_Hom` (`cup:tate`).** The `Hom`-complex homology connecting
map `Hⁿ(Hom_G(X_•, C)) ⟶ Hⁿ⁺¹(Hom_G(X_•, A))`, named as requested by the
downstream intertwining task (`cup-12-2-5-2-1-3`); definitionally `homComplexδ`. -/
-- blueprint.tex cup:tate (proof, first sentence) + foundations:tate-les (Thm. 1.12)
noncomputable abbrev homologyδ_Hom {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (n : ℤ) :
    (homCochainComplex S.X₃).homology n ⟶ (homCochainComplex S.X₁).homology (n + 1) :=
  homComplexδ hS n

/-- **The comparison bridge as a morphism of short exact sequences of complexes
(`cup:tate`).** For `S : ShortComplex (Rep k G)`, the comparison natural
transformation `tateToHomComplexNatTrans` (whose components are the chain-level
isos `tateComplexIsoLinearYoneda`) induces, via `ShortComplex.mapNatTrans`, a
morphism of short complexes of cochain complexes
`S.map tateComplexFunctor ⟶ S.map homComplexFunctor`. Reuses the existing
natural transformation rather than re-assembling the components by hand. -/
-- blueprint.tex cup:tate (proof, first sentence): comparison is natural in the coefficient
@[implicit_reducible]
noncomputable def bridgeShortComplexHom (S : ShortComplex (Rep k G)) :
    S.map (tateComplexFunctor k G) ⟶ S.map homComplexFunctor :=
  S.mapNatTrans tateToHomComplexNatTrans

/-- **The bridge intertwines `tateδ` with the `Hom`-complex connecting map
(`cup:tate`).** This is the target lemma of the parent task `cup-12-2-5-2-1`:
transported along the comparison bridge `tateCohomologyIsoLinearYonedaHomology`,
the Tate connecting map `TateCohomology.δ hS n` corresponds to the
`Hom`-complex homology connecting map `homologyδ_Hom hS n`.

Proof: both connecting maps are snake boundaries — `tateδ` of
`map_tateComplexFunctor_shortExact hS`, `homologyδ_Hom` of
`map_homComplexFunctor_shortExact hS` — and `bridgeShortComplexHom` is a morphism
between these two short exact sequences of cochain complexes whose components are
the bridge.  `HomologicalComplex.HomologySequence.δ_naturality` then intertwines
the two boundaries, and `tateCohomologyIsoLinearYonedaHomology_hom` rewrites the
induced `homologyMap` of the bridge back into the bridge iso `.hom`. -/
-- blueprint.tex cup:tate (proof, first sentence): `tateδ` is the snake boundary of `Hom_G(X_•,-)`
theorem tateCohomologyIsoLinearYonedaHomology_homologyδ_Hom
    {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (n : ℤ) :
    (tateCohomologyIsoLinearYonedaHomology S.X₃ n).hom ≫ homologyδ_Hom hS n =
      TateCohomology.δ hS n ≫ (tateCohomologyIsoLinearYonedaHomology S.X₁ (n + 1)).hom := by
  -- snake-δ naturality applied to the bridge morphism of short exact sequences
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (bridgeShortComplexHom S) (TateCohomology.map_tateComplexFunctor_shortExact hS)
    (map_homComplexFunctor_shortExact hS) n (n + 1) rfl
  -- `tateδ` and `homologyδ_Hom` are exactly these two snake boundaries
  have htate : TateCohomology.δ hS n =
      (TateCohomology.map_tateComplexFunctor_shortExact hS).δ n (n + 1) rfl := rfl
  have hhom : homologyδ_Hom hS n =
      (map_homComplexFunctor_shortExact hS).δ n (n + 1) rfl := rfl
  -- the induced `homologyMap`s of the bridge components are the bridge `.hom`
  rw [tateCohomologyIsoLinearYonedaHomology_hom, tateCohomologyIsoLinearYonedaHomology_hom]
  have hEq₁ : eqToHom (CFT.Foundations.tateCohomology_def S.X₁ (n + 1)) =
      𝟙 ((tateComplex S.X₁).homology (n + 1)) := rfl
  have hEq₃ : eqToHom (CFT.Foundations.tateCohomology_def S.X₃ n) =
      𝟙 ((tateComplex S.X₃).homology n) := rfl
  rw [hEq₁, hEq₃]
  erw [Category.id_comp, Category.id_comp]
  rw [htate, hhom]
  exact hnat.symm

/-- **Bridge-compatibility of `tateδ` with the `Hom`-complex connecting map
(`cup:tate`).** Transported along the comparison bridge
`tateCohomologyIsoLinearYonedaHomology` (`cup-12-2-1`) on both factors, the Tate
connecting map `TateCohomology.δ hS n` equals the homology connecting map
`homComplexδ hS n` of the `Hom_G(X_•, -)` short exact sequence.

This is resolution-independence of the connecting map: `tateδ` is
`TateCohomology.δ`, the snake boundary of the Tate cochain complexes
`tateComplex`; the bridge identifies `tateComplex A` homology with
`homCochainComplex A` homology; and connecting maps are natural for that
comparison.  It is the shared infrastructure consumed by
`tateCupOfDiagonal_delta_left`/`_right`. -/
-- blueprint.tex cup:tate (proof, first sentence) + foundations:tate-les (Thm. 1.12)
theorem tateδ_bridge_compat {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (n : ℤ) :
    TateCohomology.δ hS n ≫ (tateCohomologyIsoLinearYonedaHomology S.X₁ (n + 1)).hom =
      (tateCohomologyIsoLinearYonedaHomology S.X₃ n).hom ≫ homComplexδ hS n :=
  (tateCohomologyIsoLinearYonedaHomology_homologyδ_Hom hS n).symm

/-- Degree-reindexing `eqToHom` on homology commutes with `homologyπ` (through the
corresponding `eqToHom` on cycles).  Proved by `subst` on the fresh degree
variables. -/
private lemma homologyπ_comp_eqToHom_apply {K : CochainComplex (ModuleCat k) ℤ} {a b : ℤ}
    (h : a = b) (z : K.cycles a) :
    (eqToHom (congrArg (fun n => K.homology n) h)).hom ((K.homologyπ a).hom z)
      = (K.homologyπ b).hom ((eqToHom (congrArg (fun n => K.cycles n) h)).hom z) := by
  subst h; simp

/-- Degree-reindexing `eqToHom` on cycles commutes with `iCycles` (through the
corresponding `eqToHom` on the underlying degree object). -/
private lemma iCycles_comp_eqToHom_apply {K : CochainComplex (ModuleCat k) ℤ} {a b : ℤ}
    (h : a = b) (z : K.cycles a) :
    (K.iCycles b).hom ((eqToHom (congrArg (fun n => K.cycles n) h)).hom z)
      = (eqToHom (congrArg (fun n => K.X n) h)).hom ((K.iCycles a).hom z) := by
  subst h; simp

set_option backward.isDefEq.respectTransparency.types false in
/-- The degree-reindexing `eqToHom` on the `Hom`-cochain object, applied to a cochain
`u : X_a ⟶ M`, is precomposition of `u` by the resolution's degree-`eqToHom`. -/
private lemma homCochainComplex_X_eqToHom_apply {M : Rep k G} {a b : ℤ} (h : a = b)
    (u : (homCochainComplex M).X a) :
    (eqToHom (congrArg (fun n => (homCochainComplex M).X n) h)).hom u
      = eqToHom (congrArg (fun n => (completeStandardComplex k G).X n) h.symm) ≫ u := by
  subst h; simp

set_option backward.isDefEq.respectTransparency.types false in
/-- **First-slot chain-level `δ`-Leibniz descent (`cup:tate` (iii)).** At the level
of `Hom_G(X_•, -)` homology — i.e. *before* transport through the comparison
bridge `tateCohomologyIsoLinearYonedaHomology` — the descended cup
`linearYonedaCupHomology` is compatible in its first slot with the `Hom`-complex
connecting map `homComplexδ`:

  `δ(α″ ∪ β) = (δα″) ∪ β`,

for a first-slot short exact sequence `SA` mapping to `SC` under pairings
`φ, φ', φ''` compatible with the sequences (`hφ'`, `hφ''`).  The degree bookkeeping
`(p + q) + 1 = (p + 1) + q` is carried by `eqToHom`.

This is the first-slot half of the `cup:delta` argument, transposed to the
resolution side.  Proof route: the connecting map `homComplexδ` is computed on
cocycle representatives by lifting along the (degreewise-surjective, by
projectivity of each `X_i`) map `Hom_G(X_•, SA.X₂) → Hom_G(X_•, SA.X₃)`,
applying the differential, and pulling back along the injection (Mathlib's
`HomologicalComplex.HomologySequence.δ_eq`); the chain-level Leibniz rule
`cochainCup_leibniz` (`cup-12-2-2`) says `∂(f ∪ g) = (∂f) ∪ g ± f ∪ (∂g)`, and
with `g` a cocycle the second term drops, so cupping the lift and taking `∂`
matches cupping the connecting representative; `linearYonedaCupHomology_homologyπ_tmul`
descends this equality of cocycles to the homology classes. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii) clause; via cochainCup_leibniz (cup:delta)
theorem linearYonedaCupHomology_delta_left (D : DiagonalApprox k G)
    {SA SC : ShortComplex (Rep k G)} (hSA : SA.ShortExact) (hSC : SC.ShortExact)
    (B : Rep k G)
    (φ : SA.X₂ ⊗ B ⟶ SC.X₂) (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (_hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ = φ' ≫ SC.f)
    (_hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'') (p q : ℤ) :
    MonoidalCategory.tensorHom (homComplexδ hSA p)
          (𝟙 ((homCochainComplex B).homology q)) ≫
        linearYonedaCupHomology D φ' (p + 1) q =
      linearYonedaCupHomology D φ'' p q ≫ homComplexδ hSC (p + q) ≫
        eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]) := by
  -- Degree bookkeeping and the differential representative of the `Hom`-complex `d`.
  have hdeg : ((p + q) + 1 : ℤ) = (p + 1) + q := by ring
  have hd : ∀ {M : Rep k G} (a : ℤ) (u : (completeStandardComplex k G).X a ⟶ M),
      ((homCochainComplex M).d a (a + 1)).hom u
        = (completeStandardComplex k G).d (a + 1) a ≫ u := by
    intro M a u
    rfl
  -- `iCycles` of a cocycle cup is the chain-level cup on the underlying cochains.
  have hcupI : ∀ {A' B' C' : Rep k G} (ψ : A' ⊗ B' ⟶ C') (r s : ℤ)
      (u : (homCochainComplex A').cycles r) (v : (homCochainComplex B').cycles s),
      ((homCochainComplex C').iCycles (r + s)).hom ((cyclesCup D ψ r s).hom (u ⊗ₜ[k] v))
        = cochainCup D ψ r s (((homCochainComplex A').iCycles r).hom u)
            (((homCochainComplex B').iCycles s).hom v) := by
    intro A' B' C' ψ r s u v
    have hLi : cyclesCup D ψ r s ≫ (homCochainComplex C').iCycles (r + s)
        = MonoidalCategory.tensorHom ((homCochainComplex A').iCycles r)
            ((homCochainComplex B').iCycles s) ≫ cochainCupMap D ψ r s := by
      simp only [cyclesCup, HomologicalComplex.liftCycles_i]
    have hL := congr($hLi (u ⊗ₜ[k] v))
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hL
    rw [hL, ModuleCat.MonoidalCategory.tensorHom_tmul]
    rfl
  -- Reduce to pure tensors of homology classes.
  have hπA : Function.Surjective ((homCochainComplex SA.X₃).homologyπ p).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hπB : Function.Surjective ((homCochainComplex B).homologyπ q).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  refine ModuleCat.hom_ext (TensorProduct.ext' fun ha hb => ?_)
  obtain ⟨za, rfl⟩ := hπA ha
  obtain ⟨zb, rfl⟩ := hπB hb
  -- ===== SA-side connecting representative of `za`. =====
  have : Epi SA.g := hSA.epi_g
  have : Mono SA.f := hSA.mono_f
  set x3 : (completeStandardComplex k G).X p ⟶ SA.X₃ :=
    ((homCochainComplex SA.X₃).iCycles p).hom za with hx3def
  have hx3cocy : (completeStandardComplex k G).d (p + 1) p ≫ x3 = 0 := by
    have h := congr($((homCochainComplex SA.X₃).iCycles_d p (p + 1)) za)
    simp only [homCochainComplex, ChainComplex.linearYonedaObj_d, ModuleCat.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] at h
    exact h
  set y : (completeStandardComplex k G).X p ⟶ SA.X₂ := Projective.factorThru x3 SA.g with hydef
  have hy : y ≫ SA.g = x3 := Projective.factorThru_comp x3 SA.g
  set dy : (completeStandardComplex k G).X (p + 1) ⟶ SA.X₂ :=
    (completeStandardComplex k G).d (p + 1) p ≫ y with hdydef
  have hdyg : dy ≫ SA.g = 0 := by rw [hdydef, Category.assoc, hy]; exact hx3cocy
  set w : (completeStandardComplex k G).X (p + 1) ⟶ SA.X₁ :=
    hSA.exact.liftFromProjective dy hdyg with hwdef
  have hwf : w ≫ SA.f = dy := hSA.exact.liftFromProjective_comp dy hdyg
  have hw0SA : ((homCochainComplex SA.X₁).d (p + 1) (p + 2)).hom w = 0 := by
    have hchain : ((completeStandardComplex k G).d (p + 2) (p + 1) ≫ w) ≫ SA.f = 0 := by
      rw [Category.assoc, hwf, hdydef, ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp]
    exact (cancel_mono SA.f).1 (hchain.trans zero_comp.symm)
  have hδSA := homComplexδ_homologyπ hSA p za y
    (by exact hy) w
    (by exact (hwf.trans hdydef).trans (hd p y).symm) hw0SA
  set cwSA : (homCochainComplex SA.X₁).cycles (p + 1) :=
    (homCochainComplex SA.X₁).cyclesMk w (p + 2) (by simp; ring) hw0SA with hcwSAdef
  have hicwSA : ((homCochainComplex SA.X₁).iCycles (p + 1)).hom cwSA = w := by
    have := (homCochainComplex SA.X₁).i_cyclesMk w (p + 2) (by simp; ring) hw0SA
    simpa only [forget₂Ab_apply, hcwSAdef] using this
  -- ===== SC-side connecting representative of the cup `zC`. =====
  have : Mono SC.f := hSC.mono_f
  set g : (completeStandardComplex k G).X q ⟶ B :=
    ((homCochainComplex B).iCycles q).hom zb with hgdef
  have hgcocy : (completeStandardComplex k G).d (q + 1) q ≫ g = 0 := by
    have h := congr($((homCochainComplex B).iCycles_d q (q + 1)) zb)
    simp only [homCochainComplex, ChainComplex.linearYonedaObj_d, ModuleCat.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] at h
    exact h
  set Y : (completeStandardComplex k G).X (p + q) ⟶ SC.X₂ := cochainCup D φ p q y g with hYdef
  have hY : Y ≫ SC.g
      = ((homCochainComplex SC.X₃).iCycles (p + q)).hom
          ((cyclesCup D φ'' p q).hom (za ⊗ₜ[k] zb)) := by
    rw [hcupI φ'' p q za zb, hYdef,
      show cochainCup D φ p q y g ≫ SC.g = cochainCup D (φ ≫ SC.g) p q y g by
        simp only [cochainCup_def, Category.assoc],
      _hφ'', ← cochainCup_comp_left, hy, ← hx3def]
  set hXobj : (completeStandardComplex k G).X (p + q + 1)
      = (completeStandardComplex k G).X ((p + 1) + q) :=
    congrArg (fun n => (completeStandardComplex k G).X n) hdeg with hXobjdef
  set W : (completeStandardComplex k G).X (p + q + 1) ⟶ SC.X₁ :=
    eqToHom hXobj ≫ cochainCup D φ' (p + 1) q w g with hWdef
  have hWfm : W ≫ SC.f = (completeStandardComplex k G).d (p + q + 1) (p + q) ≫ Y := by
    rw [hWdef, hYdef, Category.assoc,
      show cochainCup D φ' (p + 1) q w g ≫ SC.f = cochainCup D (φ' ≫ SC.f) (p + 1) q w g by
        simp only [cochainCup_def, Category.assoc],
      ← _hφ', ← cochainCup_comp_left, hwf, hdydef]
    have hleib := cochainCup_leibniz D φ p q y g
    rw [hgcocy, cochainCup_zero_right, comp_zero, smul_zero, add_zero] at hleib
    rw [hleib]
  have hWf : ((homCochainComplexMap SC.f).f (p + q + 1)).hom W
      = ((homCochainComplex SC.X₂).d (p + q) (p + q + 1)).hom Y := by
    exact hWfm.trans (hd (p + q) Y).symm
  have hW0 : ((homCochainComplex SC.X₁).d (p + q + 1) (p + q + 2)).hom W = 0 := by
    have hchain : ((completeStandardComplex k G).d (p + q + 2) (p + q + 1) ≫ W) ≫ SC.f = 0 := by
      rw [Category.assoc, hWfm, ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp]
    exact (cancel_mono SC.f).1 (hchain.trans zero_comp.symm)
  have hδSC := homComplexδ_homologyπ hSC (p + q)
    ((cyclesCup D φ'' p q).hom (za ⊗ₜ[k] zb)) Y
    (by exact hY) W hWf hW0
  set cwW : (homCochainComplex SC.X₁).cycles (p + q + 1) :=
    (homCochainComplex SC.X₁).cyclesMk W (p + q + 2) (by simp; ring) hW0 with hcwWdef
  have hicW : ((homCochainComplex SC.X₁).iCycles (p + q + 1)).hom cwW = W := by
    have := (homCochainComplex SC.X₁).i_cyclesMk W (p + q + 2) (by simp; ring) hW0
    simpa only [forget₂Ab_apply, hcwWdef] using this
  -- ===== Descend both sides to homology classes and compare. =====
  change (linearYonedaCupHomology D φ' (p + 1) q).hom
      ((homComplexδ hSA p).hom (((homCochainComplex SA.X₃).homologyπ p).hom za)
        ⊗ₜ[k] ((homCochainComplex B).homologyπ q).hom zb)
    = (eqToHom (congrArg (fun n => (homCochainComplex SC.X₁).homology n) hdeg)).hom
        ((homComplexδ hSC (p + q)).hom
          ((linearYonedaCupHomology D φ'' p q).hom
            ((((homCochainComplex SA.X₃).homologyπ p).hom za)
              ⊗ₜ[k] ((homCochainComplex B).homologyπ q).hom zb)))
  rw [hδSA]
  simp only [linearYonedaCupHomology_homologyπ_tmul]
  rw [hδSC, homologyπ_comp_eqToHom_apply hdeg]
  congr 1
  apply (ModuleCat.mono_iff_injective ((homCochainComplex SC.X₁).iCycles ((p + 1) + q))).mp
    inferInstance
  rw [hcupI φ' (p + 1) q cwSA zb, hicwSA, ← hgdef,
    iCycles_comp_eqToHom_apply hdeg, hicW, homCochainComplex_X_eqToHom_apply hdeg, hWdef,
    ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- Degreewise differential of `homCochainComplex A` is precomposition with the
resolution differential: `∂ f = (X).d m n ≫ f`. -/
private lemma homCochainComplex_d_apply {A : Rep k G} (n m : ℤ)
    (f : (homCochainComplex A).X n) :
    ((homCochainComplex A).d n m).hom f = (X).d m n ≫ f := by
  simp only [homCochainComplex, ChainComplex.linearYonedaObj_d]
  rfl

/-- Underlying cochain of the cocycle-level cup `cyclesCup` is the cochain-level
cup of the underlying cocycles. -/
private lemma iCycles_cyclesCup {A B C : Rep k G} (D : DiagonalApprox k G)
    (φ : A ⊗ B ⟶ C) (p q : ℤ)
    (za : (homCochainComplex A).cycles p) (zb : (homCochainComplex B).cycles q) :
    ((homCochainComplex C).iCycles (p + q)).hom ((cyclesCup D φ p q).hom (za ⊗ₜ[k] zb))
      = cochainCup D φ p q (((homCochainComplex A).iCycles p).hom za)
          (((homCochainComplex B).iCycles q).hom zb) := by
  rw [← ModuleCat.comp_apply]
  simp only [cyclesCup, HomologicalComplex.liftCycles_i, cochainCupMap, cochainCupBilin]
  rfl

/-- `iCycles` of a `cyclesMk` element recovers the underlying cochain. -/
private lemma iCycles_cyclesMk {M : Rep k G} (i j : ℤ)
    (hj : (ComplexShape.up ℤ).next i = j) (x : (homCochainComplex M).X i)
    (hx : ((homCochainComplex M).d i j).hom x = 0) :
    ((homCochainComplex M).iCycles i).hom ((homCochainComplex M).cyclesMk x j hj hx) = x :=
  (homCochainComplex M).i_cyclesMk x j hj hx

/-- The homology class of a `ℤ`-scaled `cyclesMk` cocycle scales accordingly. -/
private lemma homologyπ_cyclesMk_zsmul {M : Rep k G} (c : ℤ) (i j : ℤ)
    (hj : (ComplexShape.up ℤ).next i = j) (U : (homCochainComplex M).X i)
    (hU : ((homCochainComplex M).d i j).hom U = 0)
    (hcU : ((homCochainComplex M).d i j).hom (c • U) = 0) :
    ((homCochainComplex M).homologyπ i).hom
        ((homCochainComplex M).cyclesMk (c • U) j hj hcU)
      = c • ((homCochainComplex M).homologyπ i).hom
          ((homCochainComplex M).cyclesMk U j hj hU) := by
  have hcyc : (homCochainComplex M).cyclesMk (c • U) j hj hcU
      = c • (homCochainComplex M).cyclesMk U j hj hU := by
    apply (ModuleCat.mono_iff_injective ((homCochainComplex M).iCycles i)).mp inferInstance
    rw [map_zsmul, iCycles_cyclesMk, iCycles_cyclesMk]
  rw [hcyc, map_zsmul]

set_option backward.isDefEq.respectTransparency.types false in
/-- Homology-level degree reindexing: for `h : i = j`, transporting a `cyclesMk`
class along the homology `eqToHom` equals the `cyclesMk` class of the cochain
reindexed by `eqToHom`. -/
private lemma homologyπ_cyclesMk_reindex {M : Rep k G} {i j : ℤ} (h : i = j)
    (i1 j1 : ℤ) (hi1 : (ComplexShape.up ℤ).next i = i1)
    (hj1 : (ComplexShape.up ℤ).next j = j1)
    (V : (homCochainComplex M).X j)
    (hV : ((homCochainComplex M).d j j1).hom V = 0)
    (W : (homCochainComplex M).X i)
    (hWV : W = eqToHom (congrArg (fun n => (X).X n) h) ≫ V)
    (hW : ((homCochainComplex M).d i i1).hom W = 0) :
    (eqToHom (congrArg (fun n => (homCochainComplex M).homology n) h)).hom
        (((homCochainComplex M).homologyπ i).hom
          ((homCochainComplex M).cyclesMk W i1 hi1 hW))
      = ((homCochainComplex M).homologyπ j).hom
          ((homCochainComplex M).cyclesMk V j1 hj1 hV) := by
  subst h
  obtain rfl : i1 = j1 := by rw [← hi1, ← hj1]
  have hWV' : W = V := by rw [hWV]; simp
  subst hWV'
  simp

/-- Sign reconciliation: the `Linear k` scalar `(-1 : k)^p.natAbs` cancels the
`Int.negOnePow p` chain-level sign produced by `cochainCup_leibniz`. -/
private lemma neg_one_pow_natAbs_zsmul_negOnePow {M : ModuleCat k} (p : ℤ) (x : M) :
    ((-1 : k) ^ p.natAbs) • ((Int.negOnePow p : ℤ) • x) = x := by
  have hsgn : ((-1 : k) ^ p.natAbs) = ((Int.negOnePow p : ℤ) : k) := by
    rcases Int.even_or_odd p with hp | hp
    · rw [(Int.natAbs_even.mpr hp).neg_one_pow, Int.negOnePow_even p hp]; simp
    · rw [(Int.natAbs_odd.mpr hp).neg_one_pow, Int.negOnePow_odd p hp]; simp
  rw [← Int.cast_smul_eq_zsmul k (Int.negOnePow p : ℤ) x, hsgn, smul_smul,
    ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]

set_option backward.isDefEq.respectTransparency.types false in
/-- **Second-slot `δ`-compatibility of the descended cup `linearYonedaCupHomology`
at the `Hom`-complex homology level (`cup:tate` (iv), pre-bridge).** For a
second-slot pair of short exact sequences `hSB`, `hSC` with compatible pairings
`φ`, `φ'`, `φ''`, the descended cup intertwines the `Hom`-complex homology
connecting map `homComplexδ` in the second slot, up to the sign `(-1)ᵖ`
(the `Linear k` scalar `(-1 : k) ^ p.natAbs`, matching `Int.negOnePow p`) and the
standard `eqToHom` degree bookkeeping `(p + q) + 1 = p + (q + 1)`.

This is the resolution-side (pre-bridge) avatar of `tateCupOfDiagonal_delta_right`
(`cup-12-2-5-2`): transporting it along the comparison bridge
`tateCohomologyIsoLinearYonedaHomology` on all three factors, using
`tateδ_bridge_compat` to convert `homComplexδ` into `TateCohomology.δ`, yields
the Tate-level identity.  It is proved by descending the chain-level Leibniz rule
`cochainCup_leibniz` (`cup-12-2-2`) on cocycle representatives via
`linearYonedaCupHomology_homologyπ_tmul`: the `(∂f)·g` term drops on cocycles and
the `(-1)ᵖ f·(∂g)` term reproduces the second-slot connecting map, the coboundary
terms being killed by `homologyπ_cyclesCup_boundary_left/right`. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv) (delta_right), Hom-complex homology level
theorem linearYonedaCupHomology_homComplexδ_right (D : DiagonalApprox k G)
    (A : Rep k G) {SB SC : ShortComplex (Rep k G)} (hSB : SB.ShortExact)
    (hSC : SC.ShortExact)
    (φ : A ⊗ SB.X₂ ⟶ SC.X₂)
    (φ' : A ⊗ SB.X₁ ⟶ SC.X₁) (φ'' : A ⊗ SB.X₃ ⟶ SC.X₃)
    (_hφ' : MonoidalCategory.tensorHom (𝟙 A) SB.f ≫ φ = φ' ≫ SC.f)
    (_hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom (𝟙 A) SB.g ≫ φ'') (p q : ℤ) :
    ((-1 : k) ^ p.natAbs) •
        (linearYonedaCupHomology D φ'' p q ≫ homComplexδ hSC (p + q) ≫
          eqToHom (by rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring])) =
      MonoidalCategory.tensorHom (𝟙 ((homCochainComplex A).homology p))
          (homComplexδ hSB q) ≫
        linearYonedaCupHomology D φ' p (q + 1) := by
  have hdeg : ((p + q) + 1 : ℤ) = p + (q + 1) := by ring
  have hd : ∀ {M : Rep k G} (a : ℤ) (u : (completeStandardComplex k G).X a ⟶ M),
      ((homCochainComplex M).d a (a + 1)).hom u
        = (completeStandardComplex k G).d (a + 1) a ≫ u := by
    intro M a u
    rfl
  have hcupI : ∀ {A' B' C' : Rep k G} (ψ : A' ⊗ B' ⟶ C') (r s : ℤ)
      (u : (homCochainComplex A').cycles r) (v : (homCochainComplex B').cycles s),
      ((homCochainComplex C').iCycles (r + s)).hom ((cyclesCup D ψ r s).hom (u ⊗ₜ[k] v))
        = cochainCup D ψ r s (((homCochainComplex A').iCycles r).hom u)
            (((homCochainComplex B').iCycles s).hom v) := by
    intro A' B' C' ψ r s u v
    have hLi : cyclesCup D ψ r s ≫ (homCochainComplex C').iCycles (r + s)
        = MonoidalCategory.tensorHom ((homCochainComplex A').iCycles r)
            ((homCochainComplex B').iCycles s) ≫ cochainCupMap D ψ r s := by
      simp only [cyclesCup, HomologicalComplex.liftCycles_i]
    have hL := congr($hLi (u ⊗ₜ[k] v))
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hL
    rw [hL, ModuleCat.MonoidalCategory.tensorHom_tmul]
    rfl
  have hπA : Function.Surjective ((homCochainComplex A).homologyπ p).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hπB : Function.Surjective ((homCochainComplex SB.X₃).homologyπ q).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  refine ModuleCat.hom_ext (TensorProduct.ext' fun ha hb => ?_)
  obtain ⟨za, rfl⟩ := hπA ha
  obtain ⟨zb, rfl⟩ := hπB hb
  -- ===== SB-side connecting representative of `zb` (the second slot). =====
  have : Epi SB.g := hSB.epi_g
  have : Mono SB.f := hSB.mono_f
  set x3 : (completeStandardComplex k G).X q ⟶ SB.X₃ :=
    ((homCochainComplex SB.X₃).iCycles q).hom zb with hx3def
  have hx3cocy : (completeStandardComplex k G).d (q + 1) q ≫ x3 = 0 := by
    have h := congr($((homCochainComplex SB.X₃).iCycles_d q (q + 1)) zb)
    simp only [homCochainComplex, ChainComplex.linearYonedaObj_d, ModuleCat.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] at h
    exact h
  set y : (completeStandardComplex k G).X q ⟶ SB.X₂ := Projective.factorThru x3 SB.g with hydef
  have hy : y ≫ SB.g = x3 := Projective.factorThru_comp x3 SB.g
  set dy : (completeStandardComplex k G).X (q + 1) ⟶ SB.X₂ :=
    (completeStandardComplex k G).d (q + 1) q ≫ y with hdydef
  have hdyg : dy ≫ SB.g = 0 := by rw [hdydef, Category.assoc, hy]; exact hx3cocy
  set w : (completeStandardComplex k G).X (q + 1) ⟶ SB.X₁ :=
    hSB.exact.liftFromProjective dy hdyg with hwdef
  have hwf : w ≫ SB.f = dy := hSB.exact.liftFromProjective_comp dy hdyg
  have hw0SB : ((homCochainComplex SB.X₁).d (q + 1) (q + 2)).hom w = 0 := by
    have hchain : ((completeStandardComplex k G).d (q + 2) (q + 1) ≫ w) ≫ SB.f = 0 := by
      rw [Category.assoc, hwf, hdydef, ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp]
    exact (cancel_mono SB.f).1 (hchain.trans zero_comp.symm)
  have hδSB := homComplexδ_homologyπ hSB q zb y
    (by exact hy) w
    (by exact (hwf.trans hdydef).trans (hd q y).symm) hw0SB
  set cwSB : (homCochainComplex SB.X₁).cycles (q + 1) :=
    (homCochainComplex SB.X₁).cyclesMk w (q + 2) (by simp; ring) hw0SB with hcwSBdef
  have hicwSB : ((homCochainComplex SB.X₁).iCycles (q + 1)).hom cwSB = w := by
    have := (homCochainComplex SB.X₁).i_cyclesMk w (q + 2) (by simp; ring) hw0SB
    simpa only [forget₂Ab_apply, hcwSBdef] using this
  -- ===== `za` is a cocycle in the fixed first slot `A`. =====
  set fA : (completeStandardComplex k G).X p ⟶ A :=
    ((homCochainComplex A).iCycles p).hom za with hfAdef
  have hfAcocy : (completeStandardComplex k G).d (p + 1) p ≫ fA = 0 := by
    have h := congr($((homCochainComplex A).iCycles_d p (p + 1)) za)
    simp only [homCochainComplex, ChainComplex.linearYonedaObj_d, ModuleCat.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] at h
    exact h
  -- ===== SC-side connecting representative of the cup `za ∢ zb`. =====
  have : Mono SC.f := hSC.mono_f
  set Y : (completeStandardComplex k G).X (p + q) ⟶ SC.X₂ := cochainCup D φ p q fA y with hYdef
  have hY : Y ≫ SC.g
      = ((homCochainComplex SC.X₃).iCycles (p + q)).hom
          ((cyclesCup D φ'' p q).hom (za ⊗ₜ[k] zb)) := by
    rw [hcupI φ'' p q za zb, hYdef,
      show cochainCup D φ p q fA y ≫ SC.g = cochainCup D (φ ≫ SC.g) p q fA y by
        simp only [cochainCup_def, Category.assoc],
      _hφ'', ← cochainCup_comp_right, hy]
  set V : (completeStandardComplex k G).X (p + (q + 1)) ⟶ SC.X₁ :=
    cochainCup D φ' p (q + 1) fA w with hVdef
  set hXobj : (completeStandardComplex k G).X (p + q + 1)
      = (completeStandardComplex k G).X (p + (q + 1)) :=
    congrArg (fun n => (completeStandardComplex k G).X n) hdeg with hXobjdef
  set W : (completeStandardComplex k G).X (p + q + 1) ⟶ SC.X₁ :=
    (Int.negOnePow p : ℤ) • (eqToHom hXobj ≫ V) with hWdef
  have hWfm : W ≫ SC.f = (completeStandardComplex k G).d (p + q + 1) (p + q) ≫ Y := by
    rw [hWdef, hYdef, Preadditive.zsmul_comp, Category.assoc, hVdef,
      show cochainCup D φ' p (q + 1) fA w ≫ SC.f = cochainCup D (φ' ≫ SC.f) p (q + 1) fA w by
        simp only [cochainCup_def, Category.assoc],
      ← _hφ', ← cochainCup_comp_right, hwf, hdydef]
    have hleib := cochainCup_leibniz D φ p q fA y
    rw [hfAcocy, cochainCup_zero_left, comp_zero, zero_add] at hleib
    rw [hleib]
  have hWf : ((homCochainComplexMap SC.f).f (p + q + 1)).hom W
      = ((homCochainComplex SC.X₂).d (p + q) (p + q + 1)).hom Y := by
    exact hWfm.trans (hd (p + q) Y).symm
  have hW0 : ((homCochainComplex SC.X₁).d (p + q + 1) (p + q + 2)).hom W = 0 := by
    have hchain : ((completeStandardComplex k G).d (p + q + 2) (p + q + 1) ≫ W) ≫ SC.f = 0 := by
      rw [Category.assoc, hWfm, ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp]
    exact (cancel_mono SC.f).1 (hchain.trans zero_comp.symm)
  have hδSC := homComplexδ_homologyπ hSC (p + q)
    ((cyclesCup D φ'' p q).hom (za ⊗ₜ[k] zb)) Y
    (by exact hY) W hWf hW0
  set cwW : (homCochainComplex SC.X₁).cycles (p + q + 1) :=
    (homCochainComplex SC.X₁).cyclesMk W (p + q + 2) (by simp; ring) hW0 with hcwWdef
  have hicW : ((homCochainComplex SC.X₁).iCycles (p + q + 1)).hom cwW = W := by
    have := (homCochainComplex SC.X₁).i_cyclesMk W (p + q + 2) (by simp; ring) hW0
    simpa only [forget₂Ab_apply, hcwWdef] using this
  -- ===== Descend both sides to homology classes and compare. =====
  change ((-1 : k) ^ p.natAbs) •
      (eqToHom (congrArg (fun n => (homCochainComplex SC.X₁).homology n) hdeg)).hom
        ((homComplexδ hSC (p + q)).hom
          ((linearYonedaCupHomology D φ'' p q).hom
            ((((homCochainComplex A).homologyπ p).hom za)
              ⊗ₜ[k] ((homCochainComplex SB.X₃).homologyπ q).hom zb)))
    = (linearYonedaCupHomology D φ' p (q + 1)).hom
        ((((homCochainComplex A).homologyπ p).hom za)
          ⊗ₜ[k] (homComplexδ hSB q).hom
            (((homCochainComplex SB.X₃).homologyπ q).hom zb))
  rw [hδSB, linearYonedaCupHomology_homologyπ_tmul,
    linearYonedaCupHomology_homologyπ_tmul, hδSC, homologyπ_comp_eqToHom_apply hdeg]
  have hcyc : (eqToHom (congrArg (fun n => (homCochainComplex SC.X₁).cycles n) hdeg)).hom cwW
      = (Int.negOnePow p : ℤ) • (cyclesCup D φ' p (q + 1)).hom (za ⊗ₜ[k] cwSB) := by
    apply (ModuleCat.mono_iff_injective
      ((homCochainComplex SC.X₁).iCycles (p + (q + 1)))).mp inferInstance
    rw [map_zsmul, hcupI φ' p (q + 1) za cwSB, hicwSB, ← hfAdef,
      iCycles_comp_eqToHom_apply hdeg, hicW, homCochainComplex_X_eqToHom_apply hdeg, hWdef,
      Preadditive.comp_zsmul, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      hVdef]
    rfl
  rw [hcyc, map_zsmul]
  exact neg_one_pow_natAbs_zsmul_negOnePow p _

/-- The inverse of the comparison bridge commutes with the degree `eqToHom`
bookkeeping: for `h : a = b`, the bridge inverse at `a` postcomposed with the
degree-`eqToHom` on Tate cohomology equals the degree-`eqToHom` on the
`Hom`-complex homology precomposed with the bridge inverse at `b`.  Immediate by
`subst h`. -/
private lemma bridge_inv_eqToHom (S1 : Rep k G) {a b : ℤ} (h : a = b) :
    (tateCohomologyIsoLinearYonedaHomology S1 a).inv ≫
        eqToHom (congrArg (tateCohomology S1) h) =
      eqToHom (congrArg (fun n => (homCochainComplex S1).homology n) h) ≫
        (tateCohomologyIsoLinearYonedaHomology S1 b).inv := by
  subst h; simp

/-- **Second-slot `δ`-compatibility of `tateCupOfDiagonal`** (`cup:tate` (iv),
`delta_right`): `(-1)ᵖ δ(α ∪ β″) = α ∪ (δβ″)` for a second-slot short exact
sequence, with the sign `(-1 : k)^p.natAbs` and degree bookkeeping
`(p + q) + 1 = p + (q + 1)` absorbed by `eqToHom`.  This is exactly the clause
`IsTateCup.delta_right` for the family `tateCupOfDiagonal D`.

The family `tateCupOfDiagonal D` is `linearYonedaCupHomology D` conjugated by the
comparison bridge `tateCohomologyIsoLinearYonedaHomology` on all three factors.
The proof combines the bridge/`δ` compatibility `tateδ_bridge_compat`
(`cup-12-2-5-2-1`), which intertwines `TateCohomology.δ` with the
`Hom`-complex homology connecting map `homComplexδ`, with the homology-level
second-slot Leibniz/`δ` identity `linearYonedaCupHomology_homComplexδ_right`
(`cup-12-2-5-2-2`): rewrite the `tateCupOfDiagonal` occurrences by definition,
cancel the bridge iso `.inv ≫ .hom` on the shared factors, and substitute the two
lemmas together with the `eqToHom` degree bookkeeping.

Declared here (downstream of `homComplexδ` in `CFT.Cup.HomComplexConnecting`)
rather than in `CFT.Cup.CochainDescent`, where the statement originally lived,
because the two ingredient lemmas both live in this module; `CFT.Cup.Tate`
imports this file to consume it. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iv) (delta_right); assembled from cup-12-2-5-2-1/2
theorem tateCupOfDiagonal_delta_right (D : DiagonalApprox k G) (A : Rep k G)
    {SB SC : ShortComplex (Rep k G)} (hSB : SB.ShortExact)
    (hSC : SC.ShortExact)
    (φ : A ⊗ SB.X₂ ⟶ SC.X₂)
    (φ' : A ⊗ SB.X₁ ⟶ SC.X₁) (φ'' : A ⊗ SB.X₃ ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom (𝟙 A) SB.f ≫ φ = φ' ≫ SC.f)
    (hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom (𝟙 A) SB.g ≫ φ'') (p q : ℤ) :
    ((-1 : k) ^ p.natAbs) •
        (tateCupOfDiagonal D A SB.X₃ SC.X₃ φ'' p q ≫ TateCohomology.δ hSC (p + q) ≫
          eqToHom (by rw [show ((p + q) + 1 : ℤ) = p + (q + 1) by ring])) =
      MonoidalCategory.tensorHom (𝟙 (tateCohomology A p))
          (TateCohomology.δ hSB q) ≫
        tateCupOfDiagonal D A SB.X₁ SC.X₁ φ' p (q + 1) := by
  -- `bridge.inv ≫ tateδ = homComplexδ ≫ bridge.inv` on the third factor of `SC`.
  have hδC :
      (tateCohomologyIsoLinearYonedaHomology SC.X₃ (p + q)).inv ≫
          TateCohomology.δ hSC (p + q) =
        homComplexδ hSC (p + q) ≫
          (tateCohomologyIsoLinearYonedaHomology SC.X₁ ((p + q) + 1)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← tateδ_bridge_compat hSC (p + q),
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- `tateδ ≫ bridge.hom = bridge.hom ≫ homComplexδ` on the second slot `SB`.
  have hδB := tateδ_bridge_compat hSB q
  -- the homology-level second-slot Leibniz/δ identity.
  have hpre := linearYonedaCupHomology_homComplexδ_right D A hSB hSC φ φ' φ'' hφ' hφ'' p q
  simp only [tateCupOfDiagonal, Category.assoc]
  -- LHS: cancel `bridge.inv ≫ tateδ` and move `eqToHom` across the bridge inverse.
  rw [reassoc_of% hδC,
    bridge_inv_eqToHom SC.X₁ (show ((p + q) + 1 : ℤ) = p + (q + 1) by ring)]
  -- RHS: fuse the two tensor products and rewrite `tateδ ≫ bridge.hom`.
  rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, hδB]
  -- RHS: split the second-slot composite back into `(bA ⊗ bB) ≫ (𝟙 ⊗ δB)`.
  rw [show (tateCohomologyIsoLinearYonedaHomology A p).hom ⊗ₘ
        ((tateCohomologyIsoLinearYonedaHomology SB.X₃ q).hom ≫ homComplexδ hSB q) =
      ((tateCohomologyIsoLinearYonedaHomology A p).hom ⊗ₘ
          (tateCohomologyIsoLinearYonedaHomology SB.X₃ q).hom) ≫
        (𝟙 ((homCochainComplex A).homology p) ⊗ₘ homComplexδ hSB q) from by
      rw [tensorHom_comp_tensorHom, Category.comp_id]]
  -- both sides now begin with `(bA ⊗ bB) ≫ …`; strip it and apply `hpre`.
  rw [← Linear.comp_smul, Category.assoc]
  congr 1
  rw [show (linearYonedaCupHomology D φ'' p q ≫ homComplexδ hSC (p + q) ≫
        eqToHom (congrArg (fun n => (homCochainComplex SC.X₁).homology n)
          (show ((p + q) + 1 : ℤ) = p + (q + 1) by ring)) ≫
          (tateCohomologyIsoLinearYonedaHomology SC.X₁ (p + (q + 1))).inv) =
      (linearYonedaCupHomology D φ'' p q ≫ homComplexδ hSC (p + q) ≫
        eqToHom (congrArg (fun n => (homCochainComplex SC.X₁).homology n)
          (show ((p + q) + 1 : ℤ) = p + (q + 1) by ring))) ≫
        (tateCohomologyIsoLinearYonedaHomology SC.X₁ (p + (q + 1))).inv from by
      simp only [Category.assoc]]
  rw [← Linear.smul_comp, hpre, Category.assoc]

/-- **First-slot `δ`-compatibility of `tateCupOfDiagonal`** (`cup:tate` (iii),
`delta_left`): `δ(α″ ∪ β) = (δα″) ∪ β` for a first-slot short exact sequence, with
the degree bookkeeping `(p + q) + 1 = (p + 1) + q` absorbed by `eqToHom`.  This is
exactly the clause `IsTateCup.delta_left` for the family `tateCupOfDiagonal D`.

The family `tateCupOfDiagonal D` is `linearYonedaCupHomology D` conjugated by the
comparison bridge `tateCohomologyIsoLinearYonedaHomology` on all three factors.
The proof combines the bridge/`δ` compatibility `tateδ_bridge_compat`
(`cup-12-2-5-1-1`), which intertwines `TateCohomology.δ` with the
`Hom`-complex homology connecting map `homComplexδ`, with the homology-level
first-slot Leibniz/`δ` identity `linearYonedaCupHomology_delta_left`
(`cup-12-2-5-1-2`): rewrite the `tateCupOfDiagonal` occurrences by definition,
cancel the bridge iso `.inv ≫ .hom` on the shared factors, and substitute the two
lemmas together with the `eqToHom` degree bookkeeping.  It is the first-slot
analogue of `tateCupOfDiagonal_delta_right`, without the sign.

Declared here (downstream of `homComplexδ` in `CFT.Cup.HomComplexConnecting`)
rather than in `CFT.Cup.CochainDescent`, where the statement originally lived,
because the two ingredient lemmas both live in this module; `CFT.Cup.Tate`
imports this file to consume it. -/
-- blueprint.tex cup:tate (Prop. 2.13)(iii) (delta_left); assembled from cup-12-2-5-1-1/2
theorem tateCupOfDiagonal_delta_left (D : DiagonalApprox k G)
    {SA SC : ShortComplex (Rep k G)} (hSA : SA.ShortExact)
    (hSC : SC.ShortExact) (B : Rep k G)
    (φ : SA.X₂ ⊗ B ⟶ SC.X₂)
    (φ' : SA.X₁ ⊗ B ⟶ SC.X₁) (φ'' : SA.X₃ ⊗ B ⟶ SC.X₃)
    (hφ' : MonoidalCategory.tensorHom SA.f (𝟙 B) ≫ φ = φ' ≫ SC.f)
    (hφ'' : φ ≫ SC.g = MonoidalCategory.tensorHom SA.g (𝟙 B) ≫ φ'') (p q : ℤ) :
    MonoidalCategory.tensorHom (TateCohomology.δ hSA p)
          (𝟙 (tateCohomology B q)) ≫
        tateCupOfDiagonal D SA.X₁ B SC.X₁ φ' (p + 1) q =
      tateCupOfDiagonal D SA.X₃ B SC.X₃ φ'' p q ≫ TateCohomology.δ hSC (p + q) ≫
        eqToHom (by rw [show ((p + q) + 1 : ℤ) = (p + 1) + q by ring]) := by
  -- `bridge.inv ≫ tateδ = homComplexδ ≫ bridge.inv` on the third factor of `SC`.
  have hδC :
      (tateCohomologyIsoLinearYonedaHomology SC.X₃ (p + q)).inv ≫
          TateCohomology.δ hSC (p + q) =
        homComplexδ hSC (p + q) ≫
          (tateCohomologyIsoLinearYonedaHomology SC.X₁ ((p + q) + 1)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← tateδ_bridge_compat hSC (p + q),
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- `tateδ ≫ bridge.hom = bridge.hom ≫ homComplexδ` on the first slot `SA`.
  have hδA := tateδ_bridge_compat hSA p
  -- the homology-level first-slot Leibniz/δ identity.
  have hpre := linearYonedaCupHomology_delta_left D hSA hSC B φ φ' φ'' hφ' hφ'' p q
  simp only [tateCupOfDiagonal, Category.assoc]
  -- RHS: rewrite `bridge.inv ≫ tateδ` and move `eqToHom` across the bridge inverse.
  rw [reassoc_of% hδC,
    bridge_inv_eqToHom SC.X₁ (show ((p + q) + 1 : ℤ) = (p + 1) + q by ring)]
  -- LHS: fuse the two tensor products and rewrite `tateδ ≫ bridge.hom`.
  rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, hδA]
  -- LHS: split the first-slot composite back into `(bA ⊗ bB) ≫ (δA ⊗ 𝟙)`.
  rw [show ((tateCohomologyIsoLinearYonedaHomology SA.X₃ p).hom ≫ homComplexδ hSA p) ⊗ₘ
        (tateCohomologyIsoLinearYonedaHomology B q).hom =
      ((tateCohomologyIsoLinearYonedaHomology SA.X₃ p).hom ⊗ₘ
          (tateCohomologyIsoLinearYonedaHomology B q).hom) ≫
        (homComplexδ hSA p ⊗ₘ 𝟙 ((homCochainComplex B).homology q)) from by
      rw [tensorHom_comp_tensorHom, Category.comp_id]]
  -- both sides now begin with `(bA ⊗ bB) ≫ …`; strip it and apply `hpre`.
  rw [Category.assoc]
  congr 1
  rw [← Category.assoc, hpre]
  simp only [Category.assoc]

end CFT.Cup
