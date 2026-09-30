/-
Copyright (c) 2024 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
import CFT.ProfiniteCohomology.TateNegOneShapiro
import CFT.ProfiniteCohomology.TateNegOneShapiroConj
import CFT.ProfiniteCohomology.TateNegOneCoeffNaturality

/-!
# Degree-`(-1)` presentation bridge for the finite Tate corestriction `tateCor`

This module supplies the degree-`(-1)` (`H₀`) presentation of the **finite Tate
corestriction** `CFT.Foundations.tateCor A H (-1)`
(`CFT/Foundations/TateChangeOfGroup.lean`) against the modified-homology
presentation `modifiedHomologyZeroIsoTateNegOne : Ĥ₀(-, -) ≅ {}_{N}(-)/I(-)`
of `ModifiedHomologyZero.lean`.

It is the corestriction analogue of the two existing degree-`(-1)` bridges:
* `tateNegOne_coeffMap_conj` (`TateNegOneCoeffNaturality.lean`) — for a
  coefficient map `f : A ⟶ B`;
* `tateCohomologyIsoOfCompatiblePair_negOne_conj` (`TateNegOneNaturality.lean`)
  — for a compatible-pair group *isomorphism* `(e, φ)`.

Recall the definitional structure of `tateCor` in degree `(-1)`:
`tateCor A H (-1)
  = (restrictedTateComplexHomologyIso A H (-1)).inv
      ≫ HomologicalComplex.homologyMap (restrictedCor A H) (-1)`,
with `restrictedCor A H = tateComplex.map (coindResTrace A H)` and
`restrictedTateComplex A H = tateComplex (coind H.subtype (Rep.res H.subtype A))`,
so its degree-`(-1)` homology map is
`(_root_.tateCohomologyFunctor (-1)).map (coindResTrace A H)`, and
`restrictedTateComplexHomologyIso A H (-1)
  = tateCohomologyCoindIso (Rep.res H.subtype A) (-1)`.

The bridge therefore factors as the composite of the two proven bridges:
* the degree-`(-1)` Tate–Shapiro bridge `shapiroNegOne_conj` presents the
  inverse resolution-independence iso as
  `Submodule.mapQ` induced by `shapiroNegOneNormKer (Rep.res H.subtype A)`;
* the coefficient bridge `tateNegOne_coeffMap_conj (coindResTrace A H)` presents
  the coset-sum trace factor as `Submodule.mapQ` induced by
  `coeffMapNormKer (coindResTrace A H)`.

Inserting the identity `M(Coind (res A)).inv ≫ M(Coind (res A)).hom` between the
two factors and folding the `Submodule.mapQ` composition gives the corestriction
presentation.

## Nodes

* `corNormKerMap A H` — the `k`-linear "corestriction on norm kernels"
  `normKer (Rep.res H.subtype A) →ₗ[k] normKer A`, the composite of the
  Shapiro concentration `shapiroNegOneNormKer` and the coset-sum trace
  `coeffMapNormKer (coindResTrace A H) = N_{G/H}`.
* `corNormKerMap_augmentation_le` — its `Submodule.mapQ` well-definedness side
  condition, obtained by composing the two augmentation compatibilities.
* `tateNegOne_cor_conj` — the degree-`(-1)` corestriction bridge lemma.
-/

open CategoryTheory Rep Representation groupCohomology groupHomology
open CFT.Foundations

namespace CFT.ProfiniteCohomology

universe u

variable {k : Type u} {G : Type u} [CommRing k] [Group G] [Finite G]

-- `Fintype` out of `[Finite]`: the source carried a file-level
-- `attribute [local instance] Fintype.ofFinite`, which the port standard (rule 1) forbids.
-- A named `local instance` is `instanceReducible`, so it unfolds at `.implicit` transparency and
-- the statements below stay defeq-interchangeable with the `Fintype.ofFinite _` spelling used by
-- the neighbouring modules (same idiom as `CFT/ProfiniteCohomology/TateNegOneShapiroConj.lean`).
private noncomputable local instance instFintypeOfFiniteTateNegOneCor (α : Type*) [Finite α] :
    Fintype α :=
  Fintype.ofFinite α

/-- **Corestriction on norm kernels** `{}_{N_H}(A↓H) → {}_{N_G}A`.

The faithful degree-`0` (`Ĥ⁻¹`) corestriction/transfer on modified homology: it
is the composite of the inverse Tate–Shapiro concentration map
`shapiroNegOneNormKer (Rep.res H.subtype A)`
(`{}_{N_H}(A↓H) → {}_{N_G}(Coind^{↥H}_G (A↓H))`) with the finite-index coset-sum
trace `coeffMapNormKer (coindResTrace A H) = N_{G/H}`
(`{}_{N_G}(Coind (A↓H)) → {}_{N_G}A`).  It is exactly the cycle-level action of
`tateCor A H (-1)` on the norm-kernel presentation. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — degree-(-1) corestriction on norm kernels
noncomputable def corNormKerMap (A : Rep k G) (H : Subgroup G) [Finite ↥H] :
    normKer (Rep.res H.subtype A) →ₗ[k] normKer A :=
  coeffMapNormKer (coindResTrace A H) ∘ₗ shapiroNegOneNormKer (Rep.res H.subtype A)

/-- **`Submodule.mapQ` well-definedness for the degree-`(-1)` corestriction bridge.**

`corNormKerMap A H` carries the augmentation part
`(I_H (A↓H)).comap {}_{N_H}(A↓H)` into `(I_G A).comap {}_{N_G}A`, so it descends
via `Submodule.mapQ` to the modified-homology quotients
`{}_{N_H}(A↓H) / I_H (A↓H) → {}_{N_G}A / I_G A`.  This is the composition of the
Shapiro augmentation compatibility (`shapiroNegOneNormKer_augmentation_le`) with
the coefficient one (`coeffMapNormKer_augmentation_le`). -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20) — mapQ well-definedness
lemma corNormKerMap_augmentation_le (A : Rep k G) (H : Subgroup G) [Finite ↥H] :
    (Representation.Coinvariants.ker (Rep.res H.subtype A).ρ).comap
        (normKer (Rep.res H.subtype A)).subtype ≤
      Submodule.comap (corNormKerMap A H)
        ((Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype) := by
  intro x hx
  have h1 := shapiroNegOneNormKer_augmentation_le (Rep.res H.subtype A) hx
  rw [Submodule.mem_comap] at h1
  have h2 := coeffMapNormKer_augmentation_le (coindResTrace A H) h1
  rw [Submodule.mem_comap] at h2 ⊢
  exact h2

-- blueprint.tex foundations:tate-cor-res (Prop. 1.20); foundations:shapiro-neg-one
set_option maxHeartbeats 400000 in
-- PERFORMANCE (hygiene-heartbeats-20-1): this lemma isolates the single
-- `restrictedTateComplex`-vs-`tateComplex (Coind ...)` object-frame defeq
-- crossing on the whole `≪≫` homology composite.  That crossing forces
-- `isDefEq`/`whnf` on the homology objects and genuinely exceeds the default
-- budget (a full-composite crossing measured >800000); isolating it here lets
-- the downstream bridge `tateNegOne_cor_conj` run override-free.  Measured to
-- pass at 400000 (the ideal ceiling); `tasks/sources/TRANSPORT-API.md` has no
-- object-frame-seam bridge for `restrictedTateComplex`.
/-- **Shapiro bridge in the coinduction frame (degree `-1`).**

The Shapiro concentration bridge `shapiroNegOne_conj`, restated with its middle
iso in the `tateCohomologyCoindIso` (coinduction) frame rather than the native
`restrictedTateComplexHomologyIso` (resolution-independence) frame.  These two
isos are definitionally equal on `.inv` (`restrictedTateComplexHomologyIso A H n`
is by construction `tateCohomologyCoindIso (Rep.res H.subtype A) n`), so the
statement is closed directly by `shapiroNegOne_conj A H`.

PERFORMANCE (hygiene-heartbeats-20-1): this defeq crosses the
`restrictedTateComplex`-vs-`tateComplex (Coind …)` *object-frame seam* on the
whole `≫`-composite, which `isDefEq` can only discharge by `whnf`'ing the
homology objects.  That crossing is genuinely costly (it does not fit the
default budget) but is isolated *here* in a single, self-contained lemma with a
bounded `maxHeartbeats 400000` override (measured to pass at 400000; the
transport API of `tasks/sources/TRANSPORT-API.md` has no object-frame-seam
bridge for `restrictedTateComplex`).  Consuming this lemma downstream is then a
cheap *syntactic* rewrite in the clean coinduction frame — in particular the main
bridge `tateNegOne_cor_conj` no longer needs any override. -/
theorem shapiroNegOne_conj_coind (A : Rep k G) (H : Subgroup G) [Finite ↥H] :
      (modifiedHomologyZeroIsoTateNegOne (Rep.res H.subtype A)).hom ≫
          (tateCohomologyCoindIso (Rep.res H.subtype A) (-1)).inv ≫
          (modifiedHomologyZeroIsoTateNegOne
            (Rep.coind H.subtype (Rep.res H.subtype A))).inv
        = ModuleCat.ofHom (Submodule.mapQ
            ((Representation.Coinvariants.ker (Rep.res H.subtype A).ρ).comap
              (normKer (Rep.res H.subtype A)).subtype)
            ((Representation.Coinvariants.ker
              (Rep.coind H.subtype (Rep.res H.subtype A)).ρ).comap
              (normKer (Rep.coind H.subtype (Rep.res H.subtype A))).subtype)
            (shapiroNegOneNormKer (Rep.res H.subtype A))
            (shapiroNegOneNormKer_augmentation_le (Rep.res H.subtype A))) :=
    shapiroNegOne_conj A H

/-- **Degree-`(-1)` corestriction bridge lemma (conjugated `mapQ` form).**

The finite Tate corestriction `CFT.Foundations.tateCor A H (-1)`, conjugated
through the modified-homology presentation `modifiedHomologyZeroIsoTateNegOne`,
is the `Submodule.mapQ` on the norm-kernel / augmentation quotients induced by
the corestriction-on-norm-kernels map `corNormKerMap A H`.

Composition direction (type-correct, matching `tateNegOne_coeffMap_conj`):
`M(A↓H).hom : Ĥ₀(H, A↓H) → Θ⁻¹(H, A↓H)`, then
`tateCor A H (-1) : Θ⁻¹(H, A↓H) → Θ⁻¹(G, A)`, then
`M(A).inv : Θ⁻¹(G, A) → Ĥ₀(G, A)`, so the composite is `Ĥ₀(H, A↓H) → Ĥ₀(G, A)`,
matching the `mapQ` induced by `corNormKerMap A H`.

The proof inserts the identity `M(Coind (A↓H)).inv ≫ M(Coind (A↓H)).hom` between
the resolution-independence iso and the coset-sum trace factor of `tateCor`, then
rewrites the first block with the Tate–Shapiro bridge `shapiroNegOne_conj` and
the second with the coefficient bridge `tateNegOne_coeffMap_conj (coindResTrace A H)`,
and folds the two `Submodule.mapQ` maps via `Submodule.mapQ_comp`. -/
-- blueprint.tex foundations:tate-cor-res (Prop. 1.20); foundations:restr-complete (Lemma 1.19)
theorem tateNegOne_cor_conj (A : Rep k G) (H : Subgroup G) [Finite ↥H] :
    (modifiedHomologyZeroIsoTateNegOne (Rep.res H.subtype A)).hom ≫
        tateCor A H (-1) ≫ (modifiedHomologyZeroIsoTateNegOne A).inv =
      ModuleCat.ofHom (Submodule.mapQ
        ((Representation.Coinvariants.ker (Rep.res H.subtype A).ρ).comap
          (normKer (Rep.res H.subtype A)).subtype)
        ((Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype)
        (corNormKerMap A H) (corNormKerMap_augmentation_le A H)) := by
  -- PERFORMANCE (hygiene-heartbeats-20-1): the former `maxHeartbeats 1600000`
  -- override was retired by a pure structural refactor (no statement/hypothesis
  -- change).  The old proof restated *both* the Shapiro bridge and the goal into
  -- the coinduction frame (`tateCohomologyCoindIso`/`tateComplex (Coind …)`) with
  -- `show ... = _`; each such restatement forces `isDefEq` to `whnf` the *whole*
  -- big `≪≫` homology-iso composite to cross the `restrictedTateComplex`-vs-
  -- `tateComplex (Coind …)` object-frame seam (MEASURED: a single full-composite
  -- crossing already exceeds 800000 heartbeats; two of them force the 1600000
  -- override).
  --
  -- The single expensive object-frame crossing on the Shapiro bridge is now
  -- isolated in `shapiroNegOne_conj_coind` (a self-contained lemma bounded at
  -- `maxHeartbeats 400000`).  Everything below runs at the *default* budget:
  --   * `key` assembles the identity entirely in the clean coinduction/functor
  --     frame, consuming `shapiroNegOne_conj_coind` and the coefficient bridge
  --     `tateNegOne_coeffMap_conj` by ordinary syntactic `reassoc`/`rw` (no seam
  --     is crossed: all objects are already `tateCohomologyCoindIso`-frame);
  --   * the final transport `rw [tateCor, hmap, hiso]; exact key` reshapes the
  --     goal's *morphisms* into `key`'s shape by cheap syntactic rewrites
  --     (`tateCor`/`restrictedCor` unfolds and the `.inv`-only `hiso` `rfl`),
  --     leaving only the `≫` *object* arguments defeq-but-stale; `exact` then
  --     discharges those by local per-object defeqs (the same cheap check that
  --     lets `hiso` be `rfl`), NOT a whole-composite `whnf`.
  --
  -- The resolution-independence iso is defeq (on `.inv`) to `tateCohomologyCoindIso`.
  have hiso : (restrictedTateComplexHomologyIso A H (-1)).inv
      = (tateCohomologyCoindIso (Rep.res H.subtype A) (-1)).inv := rfl
  -- The chain-level cor's homology map is defeq to the Tate-cohomology functor on
  -- the trace (`restrictedCor = tateComplex.map (coindResTrace)`).
  have hmap : HomologicalComplex.homologyMap (restrictedCor A H) (-1)
      = (_root_.tateCohomologyFunctor (-1)).map (coindResTrace A H) := by
    simp only [restrictedCor,
      _root_.tateCohomologyFunctor, Functor.comp_map,
      HomologicalComplex.homologyFunctor_map, tateComplexFunctor_map]
    rfl
  -- The coefficient bridge for the coset-sum trace `coindResTrace A H`.
  have e2 := tateNegOne_coeffMap_conj (coindResTrace A H)
  -- Assemble the identity in the clean coinduction/functor frame (all objects are
  -- `tateCohomologyCoindIso`-frame, so every rewrite below is purely syntactic).
  have key :
      (modifiedHomologyZeroIsoTateNegOne (Rep.res H.subtype A)).hom ≫
          ((tateCohomologyCoindIso (Rep.res H.subtype A) (-1)).inv ≫
            (_root_.tateCohomologyFunctor (-1)).map (coindResTrace A H)) ≫
          (modifiedHomologyZeroIsoTateNegOne A).inv
        = ModuleCat.ofHom (Submodule.mapQ
            ((Representation.Coinvariants.ker (Rep.res H.subtype A).ρ).comap
              (normKer (Rep.res H.subtype A)).subtype)
            ((Representation.Coinvariants.ker A.ρ).comap (normKer A).subtype)
            (corNormKerMap A H) (corNormKerMap_augmentation_le A H)) := by
    -- Insert `M(Coind).inv ≫ M(Coind).hom` before the trace map, splitting into the
    -- Shapiro block and the coefficient block; every junction here is clean.
    rw [← Iso.inv_hom_id_assoc
      (modifiedHomologyZeroIsoTateNegOne (Rep.coind H.subtype (Rep.res H.subtype A)))
      ((_root_.tateCohomologyFunctor (-1)).map (coindResTrace A H))]
    simp only [Category.assoc]
    rw [reassoc_of% shapiroNegOne_conj_coind, e2]
    -- Fold the two `Submodule.mapQ` maps: the residual goal is now a pure
    -- quotient-map identity (no homology iso / no object-frame seam), so the
    -- element-level closure `rfl` on a representative is cheap.  `corNormKerMap`
    -- is *definitionally* `coeffMapNormKer ∘ₗ shapiroNegOneNormKer`.
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rfl
  -- Transport the native `restrictedTateComplex`-frame goal onto `key` by cheap
  -- syntactic rewrites; `exact` closes the residual object-frame defeq locally.
  rw [tateCor, hmap, hiso]
  exact key

end CFT.ProfiniteCohomology
