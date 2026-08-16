/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Shared homological-algebra helper: naturality of `homologyIsoSc'`

This low-level module records the *naturality* of the Mathlib homology
identification `HomologicalComplex.homologyIsoSc'` with respect to a chain map.
It is completely generic (no group theory, phrased for a `CategoryWithHomology`)
and is the single source of truth consumed by both
`CFT.ProfiniteCohomology.HomologyDualityChainIso` and
`CFT.Foundations.Tate` (which each previously carried a private copy).
-/

open CategoryTheory Limits

namespace CFT.HomologicalAlgebra

variable {C : Type*} [Category C] [HasZeroMorphisms C] [CategoryWithHomology C]
  {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c}

/-- **Naturality of `homologyIsoSc'`** with respect to a chain map `f`: the map
induced on homology in degree `j`, conjugated by the choice-of-neighbours iso
`homologyIsoSc'`, is the short-complex homology map of the induced short-complex
map `(shortComplexFunctor' i j k).map f`. -/
@[reassoc]
lemma homologyMap_comp_homologyIsoSc'_hom (f : K ⟶ L)
    (i j l : ι) (hi : c.prev j = i) (hl : c.next j = l) :
    HomologicalComplex.homologyMap f j ≫ (L.homologyIsoSc' i j l hi hl).hom
      = (K.homologyIsoSc' i j l hi hl).hom
        ≫ ShortComplex.homologyMap
            ((HomologicalComplex.shortComplexFunctor' C c i j l).map f) := by
  have happ : ∀ M : HomologicalComplex C c,
      (M.homologyIsoSc' i j l hi hl).hom
        = (HomologicalComplex.homologyFunctorIso' C c i j l hi hl).hom.app M := by
    intro M
    dsimp only [HomologicalComplex.homologyIsoSc', HomologicalComplex.isoSc',
      HomologicalComplex.homologyFunctorIso']
    simp only [ShortComplex.homologyMapIso_hom, Iso.app_hom, Iso.trans_hom, NatTrans.comp_app,
      HomologicalComplex.homologyFunctorIso, Iso.refl_hom, NatTrans.id_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, ShortComplex.homologyFunctor_map]
    exact (Category.id_comp _).symm
  have hnat := (HomologicalComplex.homologyFunctorIso' C c i j l hi hl).hom.naturality f
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map,
    ShortComplex.homologyFunctor_map] at hnat
  rw [happ K, happ L]
  exact hnat

/-- The inverse form of `homologyMap_comp_homologyIsoSc'_hom`. -/
@[reassoc]
lemma homologyIsoSc'_inv_comp_homologyMap (f : K ⟶ L)
    (i j l : ι) (hi : c.prev j = i) (hl : c.next j = l) :
    (K.homologyIsoSc' i j l hi hl).inv ≫ HomologicalComplex.homologyMap f j
      = ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor' C c i j l).map f)
        ≫ (L.homologyIsoSc' i j l hi hl).inv := by
  rw [← cancel_mono (L.homologyIsoSc' i j l hi hl).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [homologyMap_comp_homologyIsoSc'_hom f i j l hi hl, Iso.inv_hom_id_assoc]

end CFT.HomologicalAlgebra
