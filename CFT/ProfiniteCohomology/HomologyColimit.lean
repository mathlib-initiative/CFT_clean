/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-!
# Part 7: filtered colimits commute with homology in `ModuleCat k`

This module supplies the homological-algebra input needed by the chain-level
proof of the colimit description of continuous cohomology
(`\label{profinite-cohom:colim}`): for a *filtered* diagram of cochain complexes
of `k`-modules, the homology of the colimit is the colimit of the homologies.

The mathematical content is that filtered colimits are **exact** in `ModuleCat k`
(Grothendieck's axiom `AB5`, `Mathlib.Algebra.Category.ModuleCat.AB`), and an
exact functor commutes with homology
(`CategoryTheory.Functor.PreservesHomology`). Concretely, for filtered `J` the
colimit functor `colim : (J ⥤ ModuleCat k) ⥤ ModuleCat k`

* preserves finite limits (`AB5`, i.e. `HasExactColimitsOfShape J`), and
* preserves all colimits (it is a left adjoint),

hence preserves homology.

The passage from that fact about `colim` to the statement that the `n`-th homology
functor on cochain complexes preserves colimits of shape `J` is organised through
Mathlib's identification `HomologicalComplex.homologyFunctor C c n` with
`shortComplexFunctor C c n ⋙ ShortComplex.homologyFunctor C`
(`HomologicalComplex.homologyFunctorIso`, which is `Iso.refl`). It therefore
suffices that

* `shortComplexFunctor` preserves colimits of shape `J` (its three projections are
  the evaluation functors `HomologicalComplex.eval`, which preserve colimits since
  colimits of complexes are computed degreewise), and
* `ShortComplex.homologyFunctor (ModuleCat k)` preserves colimits of shape `J`
  (the AB5 core).

## Main statement

* `CFT.ProfiniteCohomology.homologyFunctor_preservesFilteredColimits` — for every
  filtered `J` and degree `n`, the `n`-th homology functor on cochain complexes of
  `k`-modules preserves colimits of shape `J`. Equivalently, the canonical map
  `colim_J (Hⁿ ∘ D) → Hⁿ (colim_J D)` is an isomorphism.

This is consumed by the profinite-cohomology colimit assembly (17-3-2-*) to identify
`Hⁿ(C^•(G,M)) ≅ colim_U Hⁿ(G/U, M^U)` at the chain level.

## Reuse

Filtered-colimit exactness is `AB5 (ModuleCat k)` from Mathlib; we do not reprove
it. Homology is Mathlib's `HomologicalComplex.homologyFunctor` /
`ShortComplex.homologyFunctor`.
-/

open CategoryTheory CategoryTheory.Limits

namespace CFT.ProfiniteCohomology

universe u

variable {k : Type u} [CommRing k]

section

variable (J : Type u) [SmallCategory J] [IsFiltered J]

/-- `colim` on a *filtered* diagram of `k`-modules preserves homology.

It preserves finite limits by `AB5` (`HasExactColimitsOfShape J (ModuleCat k)`,
whose `preservesFiniteLimits` field is an instance) and it preserves all colimits
as a left adjoint (`colim_preservesColimits`), hence in particular finite
colimits; a functor between abelian categories that preserves finite limits and
finite colimits preserves homology (`Functor.preservesHomologyOfExact`). -/
-- blueprint.tex profinite-cohom:colim (AB5: filtered colimits are exact)
noncomputable instance colim_preservesHomology :
    (colim (J := J) (C := ModuleCat.{u} k)).PreservesHomology :=
  inferInstance

/-- The `HomologicalComplex.shortComplexFunctor` preserves colimits of shape `J`.

Its three `ShortComplex`-projections `π₁, π₂, π₃` compose with it to give the
evaluation functors `HomologicalComplex.eval`, which preserve colimits of shape
`J` (colimits of complexes are computed degreewise,
`HomologicalComplex.instPreservesColimitsOfShapeEval`); a cocone in
`ShortComplex C` is colimit as soon as its three projections are
(`ShortComplex.isColimitOfIsColimitπ`). -/
-- blueprint.tex profinite-cohom:colim (degreewise colimits of complexes)
noncomputable instance shortComplexFunctor_preservesColimitsOfShape (n : ℕ) :
    PreservesColimitsOfShape J
      (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) n) := by
  constructor
  intro F
  apply preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
  refine ShortComplex.isColimitOfIsColimitπ _ ?_ ?_ ?_
  · exact isColimitOfPreserves
      (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) ((ComplexShape.up ℕ).prev n))
      (colimit.isColimit F)
  · exact isColimitOfPreserves
      (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) n)
      (colimit.isColimit F)
  · exact isColimitOfPreserves
      (HomologicalComplex.eval (ModuleCat.{u} k) (ComplexShape.up ℕ) ((ComplexShape.up ℕ).next n))
      (colimit.isColimit F)

-- blueprint.tex profinite-cohom:colim (homology in `J ⥤ ModuleCat k` is pointwise)
set_option backward.isDefEq.respectTransparency false in
/-- **Pointwise homology in the functor category `J ⥤ ModuleCat k`.**

The homology of a short complex of `J`-diagrams is computed pointwise: under the
equivalence `ShortComplex.functorEquivalence J (ModuleCat k)`, the homology functor
`ShortComplex (J ⥤ ModuleCat k) ⥤ (J ⥤ ModuleCat k)` agrees with taking, at each
`j`, the homology of the evaluated short complex. Concretely this is the natural
isomorphism
`E.functor ⋙ (whiskeringRight …).obj (homologyFunctor (ModuleCat k)) ≅
  homologyFunctor (J ⥤ ModuleCat k)`,
whose component at `S` and `j` is `S.mapHomologyIso ((evaluation J _).obj j)` (each
evaluation functor preserves finite (co)limits, hence homology).

This is the `δ` step of the AB5-core proof (`profinite-cohom:colim`); it supplies
the identification of homology in `J ⥤ ModuleCat k` with the pointwise homology
needed to transport `colim_preservesHomology` across the equivalence. -/
noncomputable def homologyPointwiseIso :
    ShortComplex.FunctorEquivalence.functor J (ModuleCat.{u} k) ⋙
        (Functor.whiskeringRight J (ShortComplex (ModuleCat.{u} k)) (ModuleCat.{u} k)).obj
          (ShortComplex.homologyFunctor (ModuleCat.{u} k)) ≅
      ShortComplex.homologyFunctor (J ⥤ ModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun S => NatIso.ofComponents
      (fun j => S.mapHomologyIso ((evaluation J (ModuleCat.{u} k)).obj j))
      (by
        intro j j' f
        have hmap : ((ShortComplex.FunctorEquivalence.functor J (ModuleCat.{u} k) ⋙
            (Functor.whiskeringRight J (ShortComplex (ModuleCat.{u} k)) (ModuleCat.{u} k)).obj
              (ShortComplex.homologyFunctor (ModuleCat.{u} k))).obj S).map f =
            ShortComplex.homologyMap (S.mapNatTrans ((evaluation J (ModuleCat.{u} k)).map f)) := rfl
        rw [hmap, ShortComplex.homologyMap_mapNatTrans, Category.assoc,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl))
    (by
      intro S S' φ
      apply NatTrans.ext
      funext j
      have hmap : ((ShortComplex.FunctorEquivalence.functor J (ModuleCat.{u} k) ⋙
          (Functor.whiskeringRight J (ShortComplex (ModuleCat.{u} k)) (ModuleCat.{u} k)).obj
            (ShortComplex.homologyFunctor (ModuleCat.{u} k))).map φ).app j =
          ShortComplex.homologyMap
            (((evaluation J (ModuleCat.{u} k)).obj j).mapShortComplex.map φ) := rfl
      simp only [NatTrans.comp_app, NatIso.ofComponents_hom_app]
      rw [hmap]
      exact ShortComplex.mapHomologyIso_hom_naturality φ ((evaluation J (ModuleCat.{u} k)).obj j))

-- blueprint.tex profinite-cohom:colim (colimits in `ShortComplex` are componentwise)
set_option backward.isDefEq.respectTransparency false in
/-- **Componentwise colimits in `ShortComplex (ModuleCat k)`** (the `β` step).

Under the equivalence `E := ShortComplex.functorEquivalence J (ModuleCat k)`, the
colimit functor `colim` on `J ⥤ ShortComplex (ModuleCat k)` corresponds to
`colim.mapShortComplex` on `ShortComplex (J ⥤ ModuleCat k)`: colimits in
`ShortComplex C` are computed componentwise. The component at `S` is the canonical
iso between `colimit (E.functor.obj S)` and the componentwise colimit cocone
`ShortComplex.colimitCocone`, whose point is definitionally `colim.mapShortComplex.obj S`.
This is the `β` step of the AB5-core proof (`profinite-cohom:colim`). -/
noncomputable def colimitMapShortComplexIso :
    ShortComplex.FunctorEquivalence.functor J (ModuleCat.{u} k) ⋙
        colim (J := J) (C := ShortComplex (ModuleCat.{u} k)) ≅
      (colim (J := J) (C := ModuleCat.{u} k)).mapShortComplex :=
  NatIso.ofComponents
    (fun S =>
      IsColimit.coconePointUniqueUpToIso
        (colimit.isColimit (ShortComplex.FunctorEquivalence.functor J _ |>.obj S))
        (ShortComplex.isColimitColimitCocone
          (ShortComplex.FunctorEquivalence.functor J _ |>.obj S)))
    (by
      intro S S' φ
      apply colimit.hom_ext
      intro j
      apply ShortComplex.hom_ext <;>
        · simp [ShortComplex.colimitCocone, ShortComplex.π₁, ShortComplex.π₂, ShortComplex.π₃]
          rfl)

-- blueprint.tex profinite-cohom:colim (assembly of the AB5-core natural iso)
/-- **Assembly of the AB5-core natural isomorphism** (the `θ` step).

Combining `colimitMapShortComplexIso` (`β`), `ShortComplex.homologyFunctorIso colim`
(homology-preservation of `colim`, from `colim_preservesHomology`) and
`homologyPointwiseIso` (`δ`), and transporting off `E.functor` with the
equivalence `E := ShortComplex.functorEquivalence J (ModuleCat k)`, we obtain the
natural isomorphism
`colim ⋙ homologyFunctor ≅ (whiskeringRight …).obj homologyFunctor ⋙ colim`
between functors `(J ⥤ ShortComplex (ModuleCat k)) ⥤ ModuleCat k`. Evaluated at
`F`, this is `Hⁿ(colim F) ≅ colim (F ⋙ Hⁿ)`; its compatibility with the colimit
comparison `colimit.post` is what yields the AB5 core. -/
noncomputable def homologyColimitIso :
    colim (J := J) (C := ShortComplex (ModuleCat.{u} k)) ⋙
        ShortComplex.homologyFunctor (ModuleCat.{u} k) ≅
      (Functor.whiskeringRight J (ShortComplex (ModuleCat.{u} k)) (ModuleCat.{u} k)).obj
          (ShortComplex.homologyFunctor (ModuleCat.{u} k)) ⋙
        colim (J := J) (C := ModuleCat.{u} k) :=
  let E := ShortComplex.functorEquivalence J (ModuleCat.{u} k)
  let θ'' :
      E.functor ⋙ (colim (J := J) (C := ShortComplex (ModuleCat.{u} k)) ⋙
          ShortComplex.homologyFunctor (ModuleCat.{u} k)) ≅
        E.functor ⋙ ((Functor.whiskeringRight J (ShortComplex (ModuleCat.{u} k))
              (ModuleCat.{u} k)).obj
            (ShortComplex.homologyFunctor (ModuleCat.{u} k)) ⋙
              colim (J := J) (C := ModuleCat.{u} k)) :=
    Functor.isoWhiskerRight (colimitMapShortComplexIso J)
        (ShortComplex.homologyFunctor (ModuleCat.{u} k)) ≪≫
      ShortComplex.homologyFunctorIso (colim (J := J) (C := ModuleCat.{u} k)) ≪≫
      (Functor.isoWhiskerRight (homologyPointwiseIso J)
        (colim (J := J) (C := ModuleCat.{u} k))).symm
  (E.invFunIdAssoc _).symm ≪≫ Functor.isoWhiskerLeft E.inverse θ'' ≪≫ E.invFunIdAssoc _

-- blueprint.tex profinite-cohom:colim (object-level AB5 core, before transport)
-- The `β`/`δ` transport elaborates heavy `ShortComplex`/functor-category defeqs.
set_option backward.isDefEq.respectTransparency false in
/-- **Object-level AB5 core.** For a short complex `S` of `J`-diagrams, the
colimit comparison map `colimit (E.functor.obj S ⋙ H) ⟶ H (colimit (E.functor.obj S))`
is an isomorphism (`E := ShortComplex.functorEquivalence J (ModuleCat k)`,
`H := ShortComplex.homologyFunctor (ModuleCat k)`).

This is where `colim_preservesHomology` (via `S.mapHomologyIso colim`), the
componentwise colimit iso `colimitMapShortComplexIso` (`β`) and the pointwise
homology iso `homologyPointwiseIso` (`δ`) are assembled: the composite iso
`gIso : H (colimit (E.functor.obj S)) ≅ colimit (E.functor.obj S ⋙ H)` is shown to
be a right inverse of `colimit.post`, using `colim.ι` (the natural transformation
`evaluation j ⟶ colim`) to track the colimit inclusions.  The passage to an
arbitrary `F : J ⥤ ShortComplex (ModuleCat k)` is by transport along the counit of
`E` in `shortComplex_homologyFunctor_preservesFilteredColimits`. -/
lemma post_functorObj_isIso (S : ShortComplex (J ⥤ ModuleCat.{u} k)) :
    IsIso (colimit.post
      ((ShortComplex.FunctorEquivalence.functor J (ModuleCat.{u} k)).obj S)
      (ShortComplex.homologyFunctor (ModuleCat.{u} k))) := by
  let F₀ := (ShortComplex.FunctorEquivalence.functor J (ModuleCat.{u} k)).obj S
  -- The comparison map `colimit.post F₀ H` is the inverse of this composite iso.
  let gIso :
      (ShortComplex.homologyFunctor (ModuleCat.{u} k)).obj (colimit F₀) ≅
        colimit (F₀ ⋙ ShortComplex.homologyFunctor (ModuleCat.{u} k)) :=
    (ShortComplex.homologyFunctor (ModuleCat.{u} k)).mapIso
        ((colimitMapShortComplexIso J).app S) ≪≫
      S.mapHomologyIso (colim (J := J) (C := ModuleCat.{u} k)) ≪≫
      (colim (J := J) (C := ModuleCat.{u} k)).mapIso ((homologyPointwiseIso J).symm.app S)
  have hpost : colimit.post F₀ (ShortComplex.homologyFunctor (ModuleCat.{u} k)) ≫ gIso.hom
      = 𝟙 _ := by
    apply colimit.hom_ext
    intro j
    rw [Category.comp_id, ← Category.assoc, colimit.ι_post]
    -- `colimit.ι F₀ j` composed with the `β`-component is the componentwise cocone
    -- leg, which is `S.mapNatTrans (colim.ι j)`.
    have hβ : colimit.ι F₀ j ≫ (colimitMapShortComplexIso J).hom.app S
        = S.mapNatTrans (colim.ι (C := ModuleCat.{u} k) j) := by
      simp only [colimitMapShortComplexIso, NatIso.ofComponents_hom_app]
      exact IsColimit.comp_coconePointUniqueUpToIso_hom _ _ j
    -- The `δ`-component at `j` is the inverse of `S.mapHomologyIso (evaluation j)`.
    have hφ : ((homologyPointwiseIso J).inv.app S).app j
        = (S.mapHomologyIso ((evaluation J (ModuleCat.{u} k)).obj j)).inv := by
      simp only [homologyPointwiseIso, NatIso.ofComponents_inv_app]
    change (ShortComplex.homologyFunctor (ModuleCat.{u} k)).map (colimit.ι F₀ j) ≫
        ((ShortComplex.homologyFunctor (ModuleCat.{u} k)).map
            ((colimitMapShortComplexIso J).hom.app S) ≫
          (S.mapHomologyIso (colim (J := J) (C := ModuleCat.{u} k))).hom ≫
            (colim (J := J) (C := ModuleCat.{u} k)).map
              ((homologyPointwiseIso J).inv.app S)) = _
    rw [← Category.assoc, ← Functor.map_comp, hβ]
    rw [show (ShortComplex.homologyFunctor (ModuleCat.{u} k)).map
            (S.mapNatTrans (colim.ι (C := ModuleCat.{u} k) j))
          = ShortComplex.homologyMap (S.mapNatTrans (colim.ι (C := ModuleCat.{u} k) j)) from rfl,
      ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, colim.ι_app, colimit.ι_map, hφ, Iso.hom_inv_id_assoc]
    rfl
  haveI : IsIso (colimit.post F₀ (ShortComplex.homologyFunctor (ModuleCat.{u} k)) ≫ gIso.hom) := by
    rw [hpost]; infer_instance
  exact IsIso.of_isIso_comp_right
    (colimit.post F₀ (ShortComplex.homologyFunctor (ModuleCat.{u} k))) gIso.hom

/-- **AB5 core.** Filtered colimits commute with homology of short complexes of
`k`-modules: the homology functor `ShortComplex (ModuleCat k) ⥤ ModuleCat k`
preserves colimits of the filtered shape `J`.

This is the exactness input `blueprint.tex profinite-cohom:colim`. It follows from
`colim_preservesHomology` transported across the equivalence
`ShortComplex.functorEquivalence J (ModuleCat k)`: `post_functorObj_isIso` gives
the object-level statement for `F = E.functor.obj (E.inverse.obj F)`, which
transports to an arbitrary `F` along the counit of `E`
(`preservesColimit_of_iso_diagram`). -/
-- blueprint.tex profinite-cohom:colim (AB5: filtered colimits commute with homology)
noncomputable instance shortComplex_homologyFunctor_preservesFilteredColimits :
    PreservesColimitsOfShape J (ShortComplex.homologyFunctor (ModuleCat.{u} k)) := by
  constructor
  intro F
  haveI : IsIso (colimit.post
      ((ShortComplex.FunctorEquivalence.inverse J (ModuleCat.{u} k) ⋙
        ShortComplex.FunctorEquivalence.functor J (ModuleCat.{u} k)).obj F)
      (ShortComplex.homologyFunctor (ModuleCat.{u} k))) :=
    post_functorObj_isIso J _
  haveI : PreservesColimit
      ((ShortComplex.FunctorEquivalence.inverse J (ModuleCat.{u} k) ⋙
        ShortComplex.FunctorEquivalence.functor J (ModuleCat.{u} k)).obj F)
      (ShortComplex.homologyFunctor (ModuleCat.{u} k)) :=
    preservesColimit_of_isIso_post (ShortComplex.homologyFunctor (ModuleCat.{u} k)) _
  exact preservesColimit_of_iso_diagram (ShortComplex.homologyFunctor (ModuleCat.{u} k))
    ((ShortComplex.FunctorEquivalence.counitIso J (ModuleCat.{u} k)).app F)

end

/-- Filtered colimits commute with homology in `ModuleCat k`.

For a filtered diagram `D : J ⥤ CochainComplex (ModuleCat k) ℕ`, the `n`-th
homology functor sends the colimit cocone of `D` to a colimit cocone; equivalently
the canonical comparison `colim_J (Hⁿ ∘ D) → Hⁿ (colim_J D)` is an isomorphism.

This is the chain-level exactness input of the colimit description of continuous
cohomology (`blueprint.tex profinite-cohom:colim`): filtered colimits are exact
in `ModuleCat k` (`AB5`), and an exact functor preserves homology.

The proof uses Mathlib's identification
`HomologicalComplex.homologyFunctor C c n = shortComplexFunctor C c n ⋙
ShortComplex.homologyFunctor C` (the iso `HomologicalComplex.homologyFunctorIso`
is `Iso.refl`), together with the two preservation facts above. -/
-- blueprint.tex profinite-cohom:colim (Prop; filtered colimits commute with cohomology)
noncomputable instance homologyFunctor_preservesFilteredColimits
    (J : Type u) [SmallCategory J] [IsFiltered J] (n : ℕ) :
    PreservesColimitsOfShape J
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℕ) n) :=
  preservesColimitsOfShape_of_natIso
    (HomologicalComplex.homologyFunctorIso (ModuleCat.{u} k) (ComplexShape.up ℕ) n).symm

end CFT.ProfiniteCohomology
