/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.TateCoindNegOneNaturality

public import CFT.RepresentationTheory.Homological.ContCohomology.TateNegOneCorestriction


/-!
# Degree-`(-1)` presentation bridge for the finite Tate restriction `tateRes`

This module supplies the degree-`(-1)` (`H₀`) presentation of the **finite Tate
restriction** `TateCohomology.tateRes A H (-1)`
(`CFT/Foundations/TateChangeOfGroup.lean`) against the modified-homology
presentation `modifiedHomologyZeroIsoTateNegOne : Ĥ₀(-, -) ≅ {}_{N}(-)/I(-)`
of `ModifiedHomologyZero.lean`.

It is the *restriction* analogue of the degree-`(-1)` corestriction bridge
`tateNegOne_cor_conj` (`TateNegOneCorestriction.lean`) and reuses the same two
factor bridges — this time in the *opposite* order, since `tateRes` applies the
coefficient (adjunction-unit) factor first and the resolution-independence iso
second.

Recall the definitional structure of `tateRes` in degree `(-1)`:
`tateRes A H (-1)
  = HomologicalComplex.homologyMap (restrictedRes A H) (-1)
      ≫ (restrictedTateComplexHomologyIso A H (-1)).hom`,
with `restrictedRes A H = tateComplex.map (η_A)` for the adjunction unit
`η_A : A ⟶ Coind^{↥H}_G (Res^G_H A)` of `Rep.resCoindAdjunction`, and
`restrictedTateComplex A H = tateComplex (coind H.subtype (Rep.res H.subtype A))`,
so its degree-`(-1)` homology map is `(_root_.tateCohomologyFunctor (-1)).map η_A`,
and `restrictedTateComplexHomologyIso A H (-1)
  = tateCohomologyCoindIso (Rep.res H.subtype A) (-1)`.

The bridge therefore factors as the composite of the two proven bridges:
* the coefficient bridge `tateNegOne_coeffMap_conj η_A` presents the
  adjunction-unit factor as `Submodule.mapQ` induced by `coeffMapNormKer η_A`;
* the degree-`(-1)` Tate–Shapiro/coind bridge `tateCohomologyCoindIso_negOne_conj`
  presents the forward resolution-independence iso as `Submodule.mapQ` induced by
  the coset-sum norm-kernel map `cosetSumNormKer (Rep.res H.subtype A)`.

Inserting the identity `M(Coind (res A)).inv ≫ M(Coind (res A)).hom` between the
two factors and folding the `Submodule.mapQ` composition gives the restriction
presentation.

## Nodes

* `resNormKerMap A H` — the `k`-linear "restriction on norm kernels"
  `normKer A →ₗ[k] normKer (Rep.res H.subtype A)`, the composite of the
  adjunction-unit norm-kernel map `coeffMapNormKer η_A` and the coset-sum trace
  concentration `cosetSumNormKer (Rep.res H.subtype A)`.
* `resNormKerMap_augmentation_le` — its `Submodule.mapQ` well-definedness side
  condition, obtained by composing the two augmentation compatibilities.
* `tateRes_negOne_conj` — the degree-`(-1)` restriction bridge lemma.
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology groupHomology
open TateCohomology

namespace ContinuousCohomology

universe u

variable {k : Type u} {G : Type u} [CommRing k] [Group G] [Finite G]
variable {H : Subgroup G} [Finite ↥H]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateNegOneCorestriction.lean`).
noncomputable local instance instFintypeOfFiniteTateNegOneRes (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

/-- **Restriction on norm kernels** `{}_{N_G}A → {}_{N_H}(A↓H)`.

The faithful degree-`0` (`Ĥ⁻¹`) restriction on modified homology: it is the
composite of the adjunction-unit norm-kernel map `coeffMapNormKer η_A`
(`{}_{N_G}A → {}_{N_G}(Coind^{↥H}_G (A↓H))`) with the finite-index coset-sum
concentration `cosetSumNormKer (Rep.res H.subtype A)`
(`{}_{N_G}(Coind (A↓H)) → {}_{N_H}(A↓H)`).  It is exactly the cycle-level action
of `tateRes A H (-1)` on the norm-kernel presentation. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-(-1) restriction on norm kernels
-- Transparent wrapper: the composite `cosetSumNormKer _ ∘ₗ coeffMapNormKer η_A`.
-- Declared `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def resNormKerMap (A : Rep k G) (H : Subgroup G) [Finite ↥H] :
    normKer A →ₗ[k] normKer (Rep.res H.subtype A) :=
  cosetSumNormKer (Rep.res H.subtype A) ∘ₗ
    coeffMapNormKer ((Rep.resCoindAdjunction k H.subtype).unit.app A)

-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — explicit coset-sum value
open scoped Classical in
/-- **Underlying-vector value of `resNormKerMap`.**  On the underlying module of
`Rep.res H.subtype A` (which is `A.V`), the norm-kernel restriction map is the
coset sum over the fixed transversal `{q.out}` of `H\G`:
`resNormKerMap A H x = ∑_{q ∈ H\G} A.ρ (q.out) x`.  This unfolds the composite
`cosetSumNormKer ∘ coeffMapNormKer η` via the coind adjunction-unit evaluation
`(η_A x)(i) = A.ρ i x` (`resCoindToHom_hom_apply_coe`). -/
lemma resNormKerMap_coe (A : Rep k G) (H : Subgroup G) [Finite ↥H] (x : normKer A) :
    ((resNormKerMap A H x : (Rep.res H.subtype A).V) : A.V)
      = ∑ q : ContinuousCohomology.rightCosets H,
          A.ρ (Quotient.out q) (x : A.V) := by
  rw [resNormKerMap, LinearMap.comp_apply]
  rw [ContinuousCohomology.cosetSumNormKer_coe, coeffMapNormKer_coe,
    ContinuousCohomology.cosetSumCoeff_apply]
  rfl

/-- **`Submodule.mapQ` well-definedness for the degree-`(-1)` restriction bridge.**

`resNormKerMap A H` carries the augmentation part `(I_G A).comap {}_{N_G}A` into
`(I_H (A↓H)).comap {}_{N_H}(A↓H)`, so it descends via `Submodule.mapQ` to the
modified-homology quotients `{}_{N_G}A / I_G A → {}_{N_H}(A↓H) / I_H (A↓H)`.
This is the composition of the coefficient augmentation compatibility
(`coeffMapNormKer_augmentation_le`) with the coset-sum one
(`cosetSumNormKer_augmentation_le`). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — mapQ well-definedness
lemma resNormKerMap_augmentation_le (A : Rep k G) (H : Subgroup G) [Finite ↥H] :
    (Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype ≤
      Submodule.comap (resNormKerMap A H)
        ((Representation.Coinvariants.ker (Rep.res H.subtype A).ρ).comap
          (normKer (Rep.res H.subtype A)).subtype) := by
  intro x hx
  have h1 := coeffMapNormKer_augmentation_le
    ((Rep.resCoindAdjunction k H.subtype).unit.app A) hx
  rw [Submodule.mem_comap] at h1
  have h2 := cosetSumNormKer_augmentation_le (Rep.res H.subtype A) h1
  rw [Submodule.mem_comap] at h2 ⊢
  exact h2

-- Performance: measured proof cost ~4.5k heartbeats (`hygiene-heartbeats-20`);
-- the former `maxHeartbeats 1600000` override was retired (default budget suffices).
/-- **Degree-`(-1)` restriction bridge lemma (conjugated `mapQ` form).**

The finite Tate restriction `TateCohomology.tateRes A H (-1)`, conjugated
through the modified-homology presentation `modifiedHomologyZeroIsoTateNegOne`,
is the `Submodule.mapQ` on the norm-kernel / augmentation quotients induced by
the restriction-on-norm-kernels map `resNormKerMap A H`.

Composition direction (type-correct, matching `tateNegOne_coeffMap_conj`):
`M(A).hom : Ĥ₀(G, A) → Θ⁻¹(G, A)`, then
`tateRes A H (-1) : Θ⁻¹(G, A) → Θ⁻¹(H, A↓H)`, then
`M(A↓H).inv : Θ⁻¹(H, A↓H) → Ĥ₀(H, A↓H)`, so the composite is
`Ĥ₀(G, A) → Ĥ₀(H, A↓H)`, matching the `mapQ` induced by `resNormKerMap A H`.

The proof inserts the identity `M(Coind (A↓H)).inv ≫ M(Coind (A↓H)).hom` between
the adjunction-unit coefficient factor and the resolution-independence iso of
`tateRes`, then rewrites the first block with the coefficient bridge
`tateNegOne_coeffMap_conj η_A` and the second with the Tate–Shapiro/coind bridge
`tateCohomologyCoindIso_negOne_conj (Rep.res H.subtype A)`, and folds the two
`Submodule.mapQ` maps via `Submodule.mapQ_comp`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20); foundations:restr-complete (Lemma 1.19)
-- Length (> 40 lines, rule 6): necessary — it inserts `M.inv ≫ M.hom` for the coinduced
-- module and rewrites with the two factor bridges (`tateNegOne_coeffMap_conj`,
-- `tateCohomologyCoindIso_negOne_conj`), then folds the `mapQ`s; each step is one rewrite of a
-- landed lemma. No further general lemma; same shape as `tateNegOne_cor_conj`. Not circular.
theorem tateRes_negOne_conj (A : Rep k G) (H : Subgroup G) [Finite ↥H] :
    (modifiedHomologyZeroIsoTateNegOne A).hom ≫
        tateRes A H (-1) ≫
        (modifiedHomologyZeroIsoTateNegOne (Rep.res H.subtype A)).inv =
      ModuleCat.ofHom (Submodule.mapQ
        ((Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype)
        ((Representation.Coinvariants.ker (Rep.res H.subtype A).ρ).comap
          (normKer (Rep.res H.subtype A)).subtype)
        (resNormKerMap A H) (resNormKerMap_augmentation_le A H)) := by
  -- The adjunction unit `η_A`, ascribed the clean type `A ⟶ Coind (res A)` (its
  -- native domain is `(𝟭).obj A`, defeq to `A`).
  set η : A ⟶ (Rep.coind H.subtype (Rep.res H.subtype A) : Rep.{u, u, u} k G) :=
    (Rep.resCoindAdjunction k H.subtype).unit.app A with hη
  -- `homologyMap (restrictedRes A H) (-1)` is `(tateCohomologyFunctor (-1)).map η_A`
  -- (`restrictedRes = tateComplex.map η_A`), by the equations of both definitions.
  have hres : HomologicalComplex.homologyMap (restrictedRes A H) (-1)
      = (_root_.tateCohomologyFunctor (-1)).map η := by
    rw [hη, restrictedRes]
    -- No Mathlib API states `(tateCohomologyFunctor n).map f = homologyMap (tateComplex.map f) n`;
    -- `rw [tateCohomologyFunctor, Functor.comp_map, homologyFunctor_map]` fails (the objects stay
    -- `(tateComplexFunctor k G).obj _`, a plain Mathlib `def`), so this is a Mathlib-only `rfl`.
    rfl
  rw [tateRes, hres]
  -- Restate the goal wall-free: `tateRes` unfolded with its resolution-independence
  -- iso in `tateCohomologyCoindIso` form (a cheap one-step definitional unfold), so
  -- the whole composite lives in one type world.
  change (modifiedHomologyZeroIsoTateNegOne A).hom ≫
      ((_root_.tateCohomologyFunctor (-1)).map η ≫
        (tateCohomologyCoindIso (Rep.res H.subtype A) (-1)).hom) ≫
      (modifiedHomologyZeroIsoTateNegOne (Rep.res H.subtype A)).inv = _
  -- The coefficient bridge for the adjunction unit `η_A`.
  have e1 := tateNegOne_coeffMap_conj η
  -- The Tate–Shapiro/coind bridge (forward `.hom` direction).
  have e2 := tateCohomologyCoindIso_negOne_conj (H := H) (Rep.res H.subtype A)
  -- Insert the identity `M(Coind (A↓H)).inv ≫ M(Coind (A↓H)).hom` immediately before
  -- the resolution-independence iso, splitting the composite into the coefficient
  -- block and the Shapiro block.
  rw [← Iso.inv_hom_id_assoc
    (modifiedHomologyZeroIsoTateNegOne
      (Rep.coind H.subtype (Rep.res H.subtype A) : Rep.{u, u, u} k G))
    ((tateCohomologyCoindIso (Rep.res H.subtype A) (-1)).hom)]
  simp only [Category.assoc]
  -- Fold the leading block into the coefficient bridge and the trailing block into
  -- the Shapiro bridge, then combine the two `Submodule.mapQ` maps.
  rw [reassoc_of% e1, e2]
  -- `ofHom (mapQ coeff) ≫ ofHom (mapQ cosetSum) = ofHom (mapQ (cosetSum ∘ coeff))`
  -- (`= ofHom (mapQ resNormKerMap)`), checked on quotient representatives; the
  -- underlying map identity `resNormKerMap = cosetSumNormKer ∘ₗ coeffMapNormKer η_A`
  -- is definitional.
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

end ContinuousCohomology
