/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.Cup.HomLayerFinGen


/-!
# Value formula for the contravariant `Hom(-,C)` map `(pre h).app C`

Blueprint `\label{dual:topological-pairing}`.  For `h : X ⟶ Y` in `Rep ℤ G`, the
precomposition map `(MonoidalClosed.pre h).app C : Hom(Y,C) ⟶ Hom(X,C)` acts on
the internal-hom carrier by precomposition with `h`: on underlying elements,
`((pre h).app C).hom g` evaluated at `x` is `g` evaluated at `h x`.

Public copy of the `private pre_app_homApply` of
`ContinuousCohomology.LayerDualColumnDeltaNaturality` (proof route identical).  At `port-source`
this module pinned `Rep.hV2` and `Submodule.module` by file-level `local instance` priorities; on
this
toolchain the proof elaborates without them (`Rep.hV2` is a global instance at priority 1100,
`TechDebt.md` §C17), so the statement is the plain one and downstream continuity proofs simply
apply it.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed
open TateCohomology

namespace TateCohomology


variable {G : Type} [Group G]

/-- **Precomposition on the internal hom, at the value level** (`dual:topological-pairing`).
For `h : X ⟶ Y`, evaluating `((pre h).app C).hom g` at `x : X` gives `g` evaluated
at `h x`.  Public copy of `ContinuousCohomology.LayerDualColumnDeltaNaturality`'s
`private pre_app_homApply`; proof route `MonoidalClosed.id_tensor_pre_app_comp_ev`. -/
-- blueprint.tex dual:topological-pairing (`pre h` is precomposition on `Hom(-,C)`)
theorem pre_app_homApply {X Y : Rep ℤ G} (C : Rep ℤ G) (h : X ⟶ Y)
    (g : ↑(homRep Y C)) (x : ↑X) :
    ContinuousCohomology.homApply X C (((MonoidalClosed.pre h).app C).hom g) x
      = ContinuousCohomology.homApply Y C g (h.hom x) := by
  have key := MonoidalClosed.id_tensor_pre_app_comp_ev h C
  have h2 := ConcreteCategory.congr_hom key
    (x ⊗ₜ[ℤ] (show ((Rep.ihom Y).obj C).V from g))
  simp only [Rep.hom_comp, Rep.hom_whiskerLeft, Rep.hom_whiskerRight] at h2
  exact h2

end TateCohomology
