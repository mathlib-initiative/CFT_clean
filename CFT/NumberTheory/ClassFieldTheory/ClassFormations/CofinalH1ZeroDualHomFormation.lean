/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.CofinalH1ZeroResFormation

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.DualFreeBiproductIso

public import CFT.RepresentationTheory.Homological.ContCohomology.DiscreteFinTrivialize

public import CFT.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyBiproductZero


/-!
# Free-summand case: cofinal continuous `H¹(W, res Hom(F,C)) = 0`

`\label{cf:tate-les-lc-surj}` — the **free-part** contribution to the dual
`Hom(A'',C)`-cohomology vanishing of the class-formation Tate LES surjectivity.

For a discrete formation module `C` and a discrete, finite, **free** `ℤ`-module
`F` (both `Rep ℤ G` over a profinite `G`), the continuous degree-1 cohomology of
the restricted internal hom `Rep.res W.subtype ((Rep.ihom F).obj C) = Hom(F,C)`
vanishes on a cofinal family of open normal subgroups `W ≤ W₀`.

## Why the honest *local* route (not a global `Hom(F,C) ≅ C^r`)

With the Mathlib conjugation action
`((Rep.ihom F).obj C).ρ g x = C.ρ g ∘ₗ x ∘ₗ F.ρ g⁻¹` (`ihom_obj_ρ_apply`), the
internal hom `Hom(F,C)` does **not** split as `⨁ C` in `Rep ℤ G` (the global
conjugation action mixes the `F`- and `C`-actions — refuted in this task's
`notes`, e.g. `F = ℤ` with the sign action).  Instead we *trivialise* `F` on a
small open normal subgroup:

* `IsDiscrete F` + `Module.Finite ℤ F` ⇒ an open normal `N ◁ G` acting trivially
  on `F` (`exists_openNormal_isFixedBy_forall_le`), and every open normal
  `W ≤ N` acts trivially too.
* On such a `W`, the conjugation action's `F.ρ w⁻¹` factor is the identity, so
  the action collapses to the **diagonal** `C`-action, giving a `Rep ℤ ↥W`
  biproduct iso `res_W Hom(F,C) ≅ ⨁ (Fin r) (res_W C)` (`freeBiproductResIso`,
  child `-3-2-3-2`).
* Continuous `H¹` is additive over finite biproducts and preserves `IsZero`
  (`isZero_continuousCohomology_discreteModel_biproduct`, child `-3-2-3-3`); each
  copy vanishes by `isZero_continuousCohomology_res_ofFormation` (child `-3-1`,
  holds at every `W`).
* Pick `W = W₀ ⊓ N`, so `W ≤ W₀` and `F` is trivial on `W`.

`Hom(F,C)` is itself discrete (`isDiscrete_ihom`), so the continuous / finite-layer
engine applies to it — but that discreteness is not needed for *this* assembly,
which transports the already-proven biproduct vanishing across the iso.

-- blueprint.tex cf:tate-les-lc-surj (free-part contribution to Hom(A'',C) H¹-vanishing)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Representation
open ContinuousCohomology
open scoped ContinuousCohomology

namespace ClassFieldTheory

universe u

variable {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- `Rep ℤ H` has finite biproducts (derived from finite products; Mathlib keeps
`HasFiniteBiproducts.of_hasFiniteProducts` a non-instance), needed for the `⨁`-decomposition
target and the additivity transport below. One named local instance instead of a file-level
`attribute [local instance]`. -/
local instance instHasFiniteBiproductsRepIntLocal_NumberTheory_ClassFieldTheory_ClassFormations_CofinalH1ZeroDualHomFormation {H : Type} [Group H] :
    HasFiniteBiproducts (Rep.{0} ℤ H) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- **Free-summand cofinal continuous `H¹(W, res Hom(F,C)) = 0`.**  For a discrete
formation module `C` and a discrete, finite, free `ℤ`-module `F` (both `Rep ℤ G`),
the continuous `H¹` of `Rep.res W.subtype ((Rep.ihom F).obj C)` vanishes for a
cofinal family of open normal `W ≤ W₀`.

Route (honest *local* trivialisation — the global `Hom(F,C) ≅ C^r` in `Rep ℤ G` is
false, see `notes`): pick `W = W₀ ⊓ N` where `N ◁ G` acts trivially on `F`; on `↥W`
the conjugation action collapses to the diagonal `C`-action, so
`res_W Hom(F,C) ≅ ⨁ (Fin r) (res_W C)` (`freeBiproductResIso`); continuous `H¹` is
additive over this finite biproduct (`isZero_continuousCohomology_discreteModel_biproduct`)
and each copy vanishes by `isZero_continuousCohomology_res_ofFormation`. -/
-- blueprint.tex cf:tate-les-lc-surj (free-part contribution to Hom(A'',C) H¹-vanishing)
theorem cofinalH1Zero_dualHomFree_ofFormation
    (F C : Rep.{0, 0, 0} ℤ G) (fmC : FormationModule C)
    (hCd : IsDiscrete C) (hFd : IsDiscrete F)
    [Module.Finite ℤ F] [Module.Free ℤ F]
    (W₀ : OpenNormalSubgroup G) :
    ∃ W : OpenNormalSubgroup G, (W : Subgroup G) ≤ (W₀ : Subgroup G) ∧
      IsZero (continuousCohomology 1
        (discreteModel (Rep.res (W : Subgroup G).subtype ((Rep.ihom F).obj C)))) := by
  classical
  -- An open normal `N ◁ G` trivialising `F`, together with the monotone consequence.
  obtain ⟨N, _hNfix, hforall⟩ :=
    exists_openNormal_isFixedBy_forall_le F hFd (inferInstance : Module.Finite ℤ F.V)
  -- Choose `W = W₀ ⊓ N`: it lies below `W₀` and (being below `N`) trivialises `F`.
  refine ⟨W₀ ⊓ N, ?_, ?_⟩
  · exact_mod_cast (inf_le_left : (W₀ ⊓ N : OpenNormalSubgroup G) ≤ W₀)
  · have htriv : IsFixedBy F ((W₀ ⊓ N : OpenNormalSubgroup G) : Subgroup G) :=
      hforall (W₀ ⊓ N) (by exact_mod_cast (inf_le_right : (W₀ ⊓ N : OpenNormalSubgroup G) ≤ N))
    -- Additivity of continuous `H¹` over the finite biproduct, each copy vanishing by
    -- `isZero_continuousCohomology_res_ofFormation` (child `-3-1`), then transport the
    -- resulting `IsZero` across the biproduct iso `freeBiproductResIso`.
    have e := (discreteModelFunctor (k := ℤ)
        (H := ↥((W₀ ⊓ N : OpenNormalSubgroup G) : Subgroup G))
        ⋙ ContinuousCohomology.functor ℤ ↥((W₀ ⊓ N : OpenNormalSubgroup G) : Subgroup G) 1).mapIso
      (freeBiproductResIso F C ((W₀ ⊓ N : OpenNormalSubgroup G) : Subgroup G) htriv)
    exact (isZero_continuousCohomology_discreteModel_biproduct _
        (fun _ => isZero_continuousCohomology_res_ofFormation C fmC hCd (W₀ ⊓ N))).of_iso e

/-- **Direct (non-existential) free-summand vanishing at a trivialising `W`.**  If
`W` acts trivially on the finite free `ℤ`-module `F` (`htriv : IsFixedBy F W`),
then the continuous `H¹` of `Rep.res W.subtype ((Rep.ihom F).obj C)` vanishes.
This is the inner content of `cofinalH1Zero_dualHomFree_ofFormation` exposed at a
*specified* `W` (not merely an existential witness), so the parent assembly
`cofinalH1Zero_dualHom_ofFormation` can evaluate the free summand at the *common*
`W` produced by the torsion-summand cofinality. -/
-- blueprint.tex cf:tate-les-lc-surj (free-part vanishing at a trivialising `W`)
theorem isZero_dualHomFree_res_of_isFixedBy
    (F C : Rep.{0, 0, 0} ℤ G) (fmC : FormationModule C) (hCd : IsDiscrete C)
    [Module.Finite ℤ F] [Module.Free ℤ F]
    (W : OpenNormalSubgroup G) (htriv : IsFixedBy F (W : Subgroup G)) :
    IsZero (continuousCohomology 1
      (discreteModel (Rep.res (W : Subgroup G).subtype ((Rep.ihom F).obj C)))) := by
  have e := (discreteModelFunctor (k := ℤ) (H := ↥(W : Subgroup G))
      ⋙ ContinuousCohomology.functor ℤ ↥(W : Subgroup G) 1).mapIso
    (freeBiproductResIso F C (W : Subgroup G) htriv)
  exact (isZero_continuousCohomology_discreteModel_biproduct _
      (fun _ => isZero_continuousCohomology_res_ofFormation C fmC hCd W)).of_iso e

end ClassFieldTheory
