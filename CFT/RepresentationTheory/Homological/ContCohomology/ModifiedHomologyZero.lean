/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
-- Route-P-justified [Fintype] residual (task p15-finite-refactor-6-1; operator STANDING
-- generalization commit 2343add70): this file is in the irreducible Tate-norm defeq cone
-- anchored by the kept-[Fintype] Foundations bridges CompleteResolutionTateBridge{Zero,NegOne};
-- migrating it to [Finite]+ofFinite breaks those defeq consumers in-session (machine-checked
-- 2026, TateCohomologyZero->CompleteResolutionTateBridgeZero:93,185). Collected by -6-4/-10 sweep.
module

public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import Mathlib.RepresentationTheory.Coinvariants
public import CFT.Algebra.Homology.ShortComplex.ModuleCat
public import CFT.RepresentationTheory.Homological.ContCohomology.Homology


/-!
# Part 7: Degree-0 modified homology `Ĥ₀(G, A) = {}_{N_G}A / I_G A`

This module records the degree-`0` clause of the modified-homology definition
`profinite-cohom:homology` of the blueprint, together with its identification
with the degree-`(-1)` Tate cohomology `Θ⁻¹(G, A)`
(`profinite-cohom:homology-rk`). Throughout `G` is finite.

## Nodes

* `ContinuousCohomology.modifiedHomologyZero` — the degree-`0` modified
  homology `Ĥ₀(G, A) = {}_{N_G}A / I_G A`, where `{}_{N_G}A = ker(N_G)` is the
  norm kernel and `I_G A = ⟨σ·a - a⟩` is the augmentation submodule (Mathlib
  `Representation.Coinvariants.ker`). Since `N_G(σ·a - a) = 0`, the augmentation
  submodule sits inside the norm kernel, so the quotient makes sense.
  -- blueprint.tex profinite-cohom:homology (Ĥ₀ = {}_{N_G}A / I_G A)

* `ContinuousCohomology.modifiedHomologyZeroIsoTateNegOne` — the natural
  isomorphism `Ĥ₀(G, A) ≅ Θ⁻¹(G, A)` with degree-`(-1)` Tate cohomology
  (`foundations:tate-def`, Mathlib `tateCohomologyFunctor (-1)`). Together with
  `tateNegIsoHomology` (`Θ^{-n-1} ≅ Hₙ`, `n ≥ 1`) this gives the full
  `Ĥₙ ≅ Θ^{-n-1}` for `n ≥ 0`.
  -- blueprint.tex profinite-cohom:homology-rk (Ĥ₀ ≅ Θ⁻¹)

## Reuse

The norm map is `Representation.norm` (`Mathlib/RepresentationTheory/Basic.lean`)
and the augmentation submodule `I_G A` is `Representation.Coinvariants.ker`
(`Mathlib/RepresentationTheory/Coinvariants.lean`) — the *same* `I_G A` used for
the coinvariants `A_G = A / I_G A`. The Tate complex in degree `(-1)` is built
from exactly this norm map (`Rep.tateNorm`, `tateComplex_d_neg_one`), so `Θ⁻¹`
is `ker(tateNorm)/im(d₁₀)` which matches `{}_{N_G}A / I_G A`.
-/

@[expose] public section

open CategoryTheory groupHomology groupCohomology

namespace ContinuousCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- The norm kernel `{}_{N_G}A = {a ∈ A | N_G a = 0}` of a `G`-representation
`A`, i.e. the kernel of `Representation.norm A.ρ`. -/
-- blueprint.tex profinite-cohom:homology ({}_{N_G}A = ker N_G)
@[implicit_reducible]
noncomputable def normKer (A : Rep k G) : Submodule k A.V :=
  LinearMap.ker (Representation.norm A.ρ)

/-- The augmentation submodule `I_G A = ⟨σ·a - a⟩` is contained in the norm
kernel `{}_{N_G}A`: indeed `N_G(σ·a - a) = N_G(σ·a) - N_G a = N_G a - N_G a = 0`
by `Representation.norm_self_apply`. -/
-- blueprint.tex profinite-cohom:homology (I_G A ⊆ {}_{N_G}A)
theorem coinvariantsKer_le_normKer (A : Rep k G) :
    Representation.Coinvariants.ker A.ρ ≤ normKer A := by
  rw [normKer, Representation.Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨g, a⟩, rfl⟩
  simp [LinearMap.mem_ker, map_sub]

/-- The degree-`0` modified homology `Ĥ₀(G, A) = {}_{N_G}A / I_G A`: the norm
kernel modulo the augmentation submodule (viewed inside the norm kernel via
`coinvariantsKer_le_normKer`). -/
-- blueprint.tex profinite-cohom:homology (Ĥ₀ = {}_{N_G}A / I_G A)
@[implicit_reducible]
noncomputable def modifiedHomologyZero (A : Rep k G) : ModuleCat k :=
  ModuleCat.of k
    (↥(normKer A) ⧸ (Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype)

/-- The short complex `(G →₀ A) --d₁₀--> A --N_G--> A` whose homology is
`{}_{N_G}A / I_G A`: the outgoing map is the norm `N_G` (`Rep.norm`) and the
incoming map is the chain boundary `d₁₀`; the composite vanishes by
`Rep.comp_eq_zero`. This is the degree-`(-1)` slice of the Tate complex
transported along `chainsIso₀`/`cochainsIso₀` (see `tateComplexScNegOneIso`). -/
-- blueprint.tex profinite-cohom:homology-rk (Θ⁻¹ slice)
@[implicit_reducible]
noncomputable def normShortComplex (A : Rep k G) : ShortComplex (ModuleCat k) :=
  ShortComplex.mk (d₁₀ A) A.norm.asHom.toModuleCatHom (Rep.comp_eq_zero A)

/-- The degree-`(-1)` short complex of the Tate complex,
`(tateComplex A).sc' (-2) (-1) 0`, is isomorphic to `normShortComplex A` via
`chainsIso₁`, `chainsIso₀`, `cochainsIso₀`: the incoming square is `comp_d₁₀_eq`
and the outgoing square unfolds `Rep.tateNorm`. -/
@[implicit_reducible]
noncomputable def tateComplexScNegOneIso (A : Rep k G) :
    (tateComplex A).sc' (-2) (-1) 0 ≅ normShortComplex A :=
  ShortComplex.isoMk (chainsIso₁ A) (chainsIso₀ A) (cochainsIso₀ A)
    (comp_d₁₀_eq A)
    (by
      change (chainsIso₀ A).hom ≫ A.norm.asHom.toModuleCatHom
        = Rep.tateNorm A ≫ (cochainsIso₀ A).hom
      simp [Rep.tateNorm])

/-- `Ĥ₀(G, A) = {}_{N_G}A / I_G A` is the module-level homology of
`normShortComplex A`: the augmentation submodule `I_G A = range d₁₀ =
Representation.Coinvariants.ker` (`range_d₁₀_eq_coinvariantsKer`) sitting inside
the norm kernel `ker N_G` coincides with the boundaries
`range (moduleCatToCycles)`. -/
@[implicit_reducible]
noncomputable def modifiedHomologyZeroIsoNormShortComplexH (A : Rep k G) :
    modifiedHomologyZero A ≅ (normShortComplex A).moduleCatLeftHomologyData.H :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [← range_d₁₀_eq_coinvariantsKer]
    exact (LinearMap.range_codRestrict _ _ _).symm)).toModuleIso

-- The marker is load-bearing and Mathlib-grade, as for the degree-`0` sibling
-- `homologyMap_normShortComplexZero_comp_presentation`: the proof composes
-- `moduleCatHomologyIso` (target `moduleCatLeftHomologyData.H`) with a map out of
-- `LinearMap.ker _ ⧸ LinearMap.range _`, which agree only after unfolding Mathlib's
-- `ShortComplex.moduleCatLeftHomologyData` (annotation
-- `…::homologyMap_normShortComplex_comp_presentation`, `cause: upstream`).
set_option backward.isDefEq.respectTransparency false in
/-- **Presentation of a map of degree-`(-1)` norm short complexes.**  A map
`ψ : normShortComplex A ⟶ normShortComplex B` whose middle component restricts to the
norm-kernel map `f : {}_{N_G}A → {}_{N_{G'}}B` (`hψ`) induces, on the presentations
`{}_{N_G}A / I_G A` and `{}_{N_{G'}}B / I_{G'} B` of the two homologies (`moduleCatHomologyIso`
followed by `(modifiedHomologyZeroIsoNormShortComplexH _).inv`, the first two factors of
`(modifiedHomologyZeroIsoTateNegOne _).inv`), the map `Submodule.mapQ … f`.

The degree-`(-1)` mirror of `homologyMap_normShortComplexZero_comp_presentation`: the general
module-presentation square `ShortComplex.homologyMap_comp_moduleCatHomologyIso_hom`
(upstream), followed by the identification of `ShortComplex.moduleCatHomologyMap ψ` with
`mapQ … f` across `modifiedHomologyZeroIsoNormShortComplexH`. -/
theorem homologyMap_normShortComplex_comp_presentation {G' : Type u} [Group G'] [Fintype G']
    {A : Rep k G} {B : Rep k G'} (ψ : normShortComplex A ⟶ normShortComplex B)
    (f : normKer A →ₗ[k] normKer B)
    (hf : (Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype ≤
      Submodule.comap f ((Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype))
    (hψ : ∀ x : normKer A, ψ.τ₂.hom x.val = (f x).val) :
    ShortComplex.homologyMap ψ ≫ (normShortComplex B).moduleCatHomologyIso.hom ≫
        (modifiedHomologyZeroIsoNormShortComplexH B).inv =
      (normShortComplex A).moduleCatHomologyIso.hom ≫
        (modifiedHomologyZeroIsoNormShortComplexH A).inv ≫
        ModuleCat.ofHom (Submodule.mapQ _ _ f hf) := by
  rw [← Category.assoc, ShortComplex.homologyMap_comp_moduleCatHomologyIso_hom, Category.assoc]
  congr 1
  apply ModuleCat.hom_ext
  apply Submodule.linearMap_qext
  ext x
  exact (congrArg (modifiedHomologyZeroIsoNormShortComplexH B).inv.hom
      (ShortComplex.moduleCatHomologyMap_mk ψ x)).trans
    (congrArg
      (Submodule.Quotient.mk (p := (Representation.Coinvariants.ker B.ρ).comap (normKer B).subtype))
      (Subtype.ext ((ShortComplex.moduleCatCyclesMap_apply_coe ψ x).trans (hψ x))))

/-- The degree-`(-1)` clause of `profinite-cohom:homology-rk`: the natural
isomorphism `Ĥ₀(G, A) ≅ Θ⁻¹(G, A)` of the degree-`0` modified homology with the
degree-`(-1)` Tate cohomology of `foundations:tate-def`. Together with
`tateNegIsoHomology` this yields the full `Ĥₙ ≅ Θ^{-n-1}` for `n ≥ 0`.

`Θ⁻¹(G, A) = H^{-1}(tateComplex A)`, whose differential `d(-1) 0` is the Tate
norm (`tateComplex_d_neg_one`) and whose incoming differential `d(-2) (-1)` is
the chain boundary `d₁₀`; hence `Θ⁻¹ = ker(N_G)/im(d₁₀) = {}_{N_G}A / I_G A`. -/
-- blueprint.tex profinite-cohom:homology-rk (Ĥ₀ ≅ Θ⁻¹)
@[implicit_reducible]
noncomputable def modifiedHomologyZeroIsoTateNegOne (A : Rep k G) :
    modifiedHomologyZero A ≅ (tateCohomologyFunctor (-1)).obj A :=
  modifiedHomologyZeroIsoNormShortComplexH A ≪≫
    (normShortComplex A).moduleCatHomologyIso.symm ≪≫
      (ShortComplex.homologyMapIso (tateComplexScNegOneIso A)).symm ≪≫
        ((tateComplex A).homologyIsoSc' (-2) (-1) 0 (by simp) (by simp)).symm

/-- **Degree-`0` boundary of `profinite-cohom:homology-duality`.**

The general homology–duality correspondence `Ĥₙ(G, A) ≅ Θ^{-n-1}(G, A)`
(`profinite-cohom:homology-duality`) reads, in the boundary degree `n = 0`,
`Ĥ₀(G, A) ≅ Θ⁻¹(G, A)`.  Per `foundations:tate-def` (see also
`profinite-cohom:homology-rk`) this instance is *not* a consequence of the
truncated Hom-complex `truncHomComplex` — the truncation `τ_{≤-2}` deliberately
discards the boundary differential `X(1) → X(0)`, so
`(truncHomComplex A).homology 0` is `X(1)/im(d 1)`, **not** `groupHomology A 1`
(hence `truncHomHomologyToHomology` in `HomologyDualityChainIso.lean` is stated
only for homology degrees `≥ 1`).  Instead the `n = 0` correspondence is the
*definition* of degree-`(-1)` Tate cohomology as modified/Tate homology in
degree `0`, realised here through the norm short complex `{}_{N_G}A / I_G A`.

This definition is a thin alias of `modifiedHomologyZeroIsoTateNegOne` that
names the degree-`0` instance of the duality explicitly; the positive-degree
instances are `tateNegIsoHomology` (`Homology.lean`, `n ≥ 1`). -/
-- blueprint.tex profinite-cohom:homology-duality (n = 0 boundary: Ĥ₀ ≅ Θ⁻¹),
-- which by foundations:tate-def is the definition of Tate cohomology in degree -1,
-- NOT the truncHomComplex shift (that is honest only for homology degrees ≥ 1).
noncomputable def homologyDualityDegreeZero (A : Rep k G) :
    modifiedHomologyZero A ≅ (tateCohomologyFunctor (-1)).obj A :=
  modifiedHomologyZeroIsoTateNegOne A

end ContinuousCohomology
