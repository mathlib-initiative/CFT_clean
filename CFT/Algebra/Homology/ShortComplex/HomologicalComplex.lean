/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# For Mathlib: naturality of `HomologicalComplex.homologyIsoSc'`

Staged for a Mathlib PR (not yet opened).  Target:
`Mathlib/Algebra/Homology/ShortComplex/HomologicalComplex.lean`, next to `homologyIsoSc'`.

Mathlib states the naturality of `K.homology j ≅ (K.sc' i j k).homology` only at the level of
functors (`homologyFunctorIso'`, which needs `CategoryWithHomology`).  This file gives the
object-level square for a single chain map (`homologyIsoSc'_hom_naturality`,
`homologyIsoSc'_inv_naturality`, under the `HasHomology` instances only), the same square pasted
with the `homologyMapIso` squares of two short-complex presentations `K.sc' i j k ≅ S`,
`L.sc' i j k ≅ T` (`homologyMap_comp_homologyIsoSc'_hom_comp_homologyMapIso_hom`), and its
consequence for presentations: if the degree-`j` short complex of `K` is presented by
`e : K.sc' i j k ≅ S`, then transporting `homologyMap φ.hom j` along a chain isomorphism
`φ : K ≅ L` gives the presentation of `L` by the transported short complex iso
(`homologyMapIso_inv_homologyIsoSc'_inv_homologyMap`).  This is the reusable step
of every "module presentation of a homology-level bridge" computation (in CFT: the degree `0`
and degree `-1` presentations of the standard Hom-complex bridge).

**Delete this file when the bump containing the PR lands.**
-/

@[expose] public section

namespace HomologicalComplex

open CategoryTheory Limits

variable {C : Type*} [Category C] [HasZeroMorphisms C] {ι : Type*}
  {c : ComplexShape ι} {K L : HomologicalComplex C c} (i j k : ι) (hi : c.prev j = i)
  (hk : c.next j = k)
  [K.HasHomology j] [L.HasHomology j] [(K.sc' i j k).HasHomology] [(L.sc' i j k).HasHomology]

-- `(K.sc' i j k).X₂` and `K.X j` agree only after unfolding the plain `@[simps] def`
-- `shortComplexFunctor'` (its `.obj`/`.map` projections are the sole reducibility gate). Instead
-- of the global `respectTransparency false` override (upstream Mathlib still uses it for this API),
-- grant that one def implicit transparency, decl-locally — the honest, scoped rung.
attribute [local implicit_reducible] HomologicalComplex.shortComplexFunctor' in
/-- Naturality of `homologyIsoSc'`, for a single chain map. -/
@[reassoc]
lemma homologyIsoSc'_hom_naturality (φ : K ⟶ L) :
    homologyMap φ j ≫ (L.homologyIsoSc' i j k hi hk).hom =
      (K.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap ((shortComplexFunctor' C c i j k).map φ) := by
  rw [← cancel_epi (K.homologyπ j), homologyπ_naturality_assoc, π_homologyIsoSc'_hom,
    π_homologyIsoSc'_hom_assoc, ShortComplex.homologyπ_naturality, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [← cancel_mono (L.sc' i j k).iCycles]
  simp [cyclesMap_i]

/-- Naturality of `homologyIsoSc'`, for a single chain map (inverse form). -/
@[reassoc]
lemma homologyIsoSc'_inv_naturality (φ : K ⟶ L) :
    (K.homologyIsoSc' i j k hi hk).inv ≫ homologyMap φ j =
      ShortComplex.homologyMap ((shortComplexFunctor' C c i j k).map φ) ≫
        (L.homologyIsoSc' i j k hi hk).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← homologyIsoSc'_hom_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Naturality of a short-complex presentation `homologyIsoSc' ≪≫ homologyMapIso e` of the
degree-`j` homology, for a single chain map: presenting `K.sc' i j k` by `eK` and
`L.sc' i j k` by `eL`, the map `homologyMap φ j` becomes the homology map of the transported
short-complex map `eK.inv ≫ sc'(φ) ≫ eL.hom`.  This is the `homologyIsoSc'` square
(`homologyIsoSc'_hom_naturality`) pasted with the `homologyMapIso` square. -/
@[reassoc]
lemma homologyMap_comp_homologyIsoSc'_hom_comp_homologyMapIso_hom (φ : K ⟶ L)
    {S T : ShortComplex C} [S.HasHomology] [T.HasHomology] (eK : K.sc' i j k ≅ S)
    (eL : L.sc' i j k ≅ T) :
    homologyMap φ j ≫ (L.homologyIsoSc' i j k hi hk).hom ≫
        (ShortComplex.homologyMapIso eL).hom =
      (K.homologyIsoSc' i j k hi hk).hom ≫ (ShortComplex.homologyMapIso eK).hom ≫
        ShortComplex.homologyMap (eK.inv ≫ (shortComplexFunctor' C c i j k).map φ ≫ eL.hom) := by
  rw [homologyIsoSc'_hom_naturality_assoc]
  congr 1
  simp only [ShortComplex.homologyMapIso_hom, ← ShortComplex.homologyMap_comp,
    Iso.hom_inv_id_assoc]

/-- Transport of a short-complex presentation of `K.homology j` along a chain isomorphism
`φ : K ≅ L`: presenting `(K.sc' i j k)` by `e` and following `homologyMap φ.hom j` is the same
as presenting `(L.sc' i j k)` by the transported iso `(sc' φ)⁻¹ ≪≫ e`. -/
lemma homologyMapIso_inv_homologyIsoSc'_inv_homologyMap (φ : K ≅ L) {S : ShortComplex C}
    [S.HasHomology] (e : K.sc' i j k ≅ S) :
    (ShortComplex.homologyMapIso e).inv ≫ (K.homologyIsoSc' i j k hi hk).inv ≫
        homologyMap φ.hom j =
      (ShortComplex.homologyMapIso
          (((shortComplexFunctor' C c i j k).mapIso φ).symm ≪≫ e)).inv ≫
        (L.homologyIsoSc' i j k hi hk).inv := by
  rw [homologyIsoSc'_inv_naturality, ← Category.assoc]
  congr 1
  simp only [ShortComplex.homologyMapIso_inv, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom,
    ShortComplex.homologyMap_comp]

end HomologicalComplex
