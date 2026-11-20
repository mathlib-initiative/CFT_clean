/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NormImageCyclesLimit

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.NormImageHomologyFibreSystem


/-!
# Part 9: the short complex of norm-image diagrams `Cₙ₊₁ → Zₙ → Hₙ`

Building on the chain-term and cycle limit identifications
(`NormImageChainsTermLimit.lean`, `NormImageCyclesLimit.lean`) and the homology
diagram `normImageHomologyDiagram` (`NormImageHomologyFibreSystem.lean`), this
module assembles — over the cofiltered poset `J := normImageHomIndex U` — the
`ModuleCat k`-valued short complex of cofiltered diagrams

  `F₁ := chainsTermDiagram U (n+1)`     (the chain term `Cₙ₊₁`),
  `F₂ := cyclesDiagram U n`             (the cycle term `Zₙ = ker dₙ`),
  `F₃ := normImageHomologyDiagram U n`  (the homology term `Hₙ`),

via two natural transformations

  `α : F₁ ⟶ F₂` — differential-into-cycles `toCycles (n+1) n`,
  `β : F₂ ⟶ F₃` — homology projection `homologyπ n = groupHomology.π`,

with `α ≫ β = 0` and per-layer middle exactness of `Cₙ₊₁ → Zₙ → Hₙ` at `Zₙ`.

The point (blueprint `cf:universal-norms-lc`, `cf:flexibility`, `i ≤ -2`): the
tautological short complex `Cₙ₊₁ → Zₙ → Hₙ` of a homological complex is exact at
`Zₙ` (`Hₙ = coker (toCycles)`, `HomologicalComplex.homologyIsCokernel`).  These
per-layer facts, together with the chain-term / cycle limit identifications, feed
the parent glue `layerUniversalNormsToLimit_injective`.

We also record the **alignment** of the universal-norms cones with these diagrams:
the apex-level maps `toCycles`/`homologyπ` of `layerUniversalNormsRep A U` form cone
morphisms compatible with `chainsTermCone`/`cyclesCone`/`layerUniversalNormsCone`,
i.e. the two commuting squares that the parent glue rewrites through.

## Reuse

`chainsTermDiagram`/`chainsTermCone` (`NormImageChainsTermLimit.lean`);
`cyclesDiagram`/`cyclesCone` (`NormImageCyclesLimit.lean`); `normImageHomologyDiagram`
/`layerUniversalNormsCone` (`NormImageHomologyFibreSystem.lean`);
`HomologicalComplex.toCycles`, `iCycles`, `cyclesMap`, `homologyπ`,
`toCycles_i`, `cyclesMap_i`, `Hom.comm`, `toCycles_comp_homologyπ`,
`homologyIsCokernel`; `groupHomology.π`, `groupHomology.cyclesMap`,
`groupHomology.map`, `groupHomology.π_map`.
-/

@[expose] public section

open CategoryTheory Representation ContinuousCohomology
open scoped Finsupp

namespace ClassFieldTheory

universe u

/-! ## A generic chain-map compatibility for `toCycles` -/

/-- For any chain map `ψ : K ⟶ L` between homological complexes, the differential-into-cycles
map `toCycles i j` is natural: `ψ.f i ≫ L.toCycles i j = K.toCycles i j ≫ cyclesMap ψ j`.
Derived by cancelling the mono `iCycles j` (`toCycles_i`, `cyclesMap_i`, `Hom.comm`). -/
theorem Hom_f_comp_toCycles {C ι : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {c : ComplexShape ι} {K L : HomologicalComplex C c} (ψ : K ⟶ L) (i j : ι)
    [K.HasHomology j] [L.HasHomology j] :
    ψ.f i ≫ L.toCycles i j = K.toCycles i j ≫ HomologicalComplex.cyclesMap ψ j := by
  rw [← cancel_mono (L.iCycles j)]
  simp only [Category.assoc, HomologicalComplex.toCycles_i, HomologicalComplex.cyclesMap_i]
  rw [← Category.assoc, HomologicalComplex.toCycles_i, ψ.comm]

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {A : Rep k G}

/-! ## The two natural transformations `α : Cₙ₊₁ ⟶ Zₙ` and `β : Zₙ ⟶ Hₙ` -/

/-- The **differential-into-cycles** natural transformation `α : F₁ ⟶ F₂`, with
`F₁ = chainsTermDiagram U (n+1)` and `F₂ = cyclesDiagram U n`.  The leg at `V` is
`(inhomogeneousChains (N_{U/V} A^V)).toCycles (n+1) n : Cₙ₊₁ ⟶ Zₙ`; naturality is
the chain-map compatibility `Hom_f_comp_toCycles` for the tower transition
`chainsMap (𝟙) (layerNormImageTowerIncl …)`. -/
-- blueprint.tex cf:universal-norms-lc (differential C_{n+1} → Z_n)
-- Transparent wrapper (natural transformation with known legs `toCycles (n + 1) n`):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def normImageToCyclesTrans (U : OpenNormalSubgroup G) (n : ℕ) :
    chainsTermDiagram (A := A) U (n + 1) ⟶ cyclesDiagram (A := A) U n where
  app V := (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).toCycles (n +
      1) n
  naturality {V W} f := by
    have hψ := Hom_f_comp_toCycles
      (K := groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property))
      (L := groupHomology.inhomogeneousChains (layerNormImageRep (A := A) W.property))
      (groupHomology.chainsMap (MonoidHom.id (G ⧸ U.toSubgroup))
        (layerNormImageTowerIncl (A := A) (leOfHom f) W.property)) (n + 1) n
    exact Eq.trans
      (congrArg (· ≫ (groupHomology.inhomogeneousChains
        (layerNormImageRep (A := A) W.property)).toCycles (n + 1) n)
        (chainsTermDiagram_map (A := A) U (n + 1) f))
      (Eq.trans hψ
        (congrArg ((groupHomology.inhomogeneousChains
          (layerNormImageRep (A := A) V.property)).toCycles (n + 1) n ≫ ·)
          (cyclesDiagram_map (A := A) U n f).symm))

/-- The **homology projection** natural transformation `β : F₂ ⟶ F₃`, with
`F₂ = cyclesDiagram U n` and `F₃ = normImageHomologyDiagram U n`.  The leg at `V`
is `groupHomology.π (N_{U/V} A^V) n = (inhomogeneousChains …).homologyπ n :
Zₙ ↠ Hₙ`; naturality is `groupHomology.π_map` (`homologyπ` vs `cyclesMap`
compatibility). -/
-- blueprint.tex cf:universal-norms-lc (homology projection Z_n ↠ H_n)
-- Transparent wrapper (natural transformation with known legs `groupHomology.π`):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def normImageHomologyπTrans (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    cyclesDiagram (A := A) U n ⟶ normImageHomologyDiagram (A := A) U n where
  app V := groupHomology.π (layerNormImageRep (A := A) V.property) n
  naturality {V W} f := by
    have hπ := (groupHomology.π_map (A := layerNormImageRep (A := A) V.property)
      (B := layerNormImageRep (A := A) W.property) (MonoidHom.id (G ⧸ U.toSubgroup))
      (layerNormImageTowerIncl (A := A) (leOfHom f) W.property) n).symm
    exact Eq.trans
      (congrArg (· ≫ groupHomology.π (layerNormImageRep (A := A) W.property) n)
        (cyclesDiagram_map (A := A) U n f))
      (Eq.trans hπ
        (congrArg (groupHomology.π (layerNormImageRep (A := A) V.property) n ≫ ·)
          (normImageHomologyDiagram_map (A := A) U n f).symm))

/-- Definitional unfolding of the `α` leg (a `rfl`-lemma). -/
-- blueprint.tex cf:universal-norms-lc
theorem normImageToCyclesTrans_app (U : OpenNormalSubgroup G) (n : ℕ)
    (V : normImageHomIndex U) :
    (normImageToCyclesTrans (A := A) U n).app V
      = (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)).toCycles (n + 1)
          n :=
  rfl

/-- Definitional unfolding of the `β` leg (a `rfl`-lemma). -/
-- blueprint.tex cf:universal-norms-lc
theorem normImageHomologyπTrans_app (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (V : normImageHomIndex U) :
    (normImageHomologyπTrans (A := A) U n).app V
      = groupHomology.π (layerNormImageRep (A := A) V.property) n :=
  rfl

/-! ## The short complex `Cₙ₊₁ → Zₙ → Hₙ` of diagrams and `α ≫ β = 0` -/

/-- `α ≫ β = 0` as natural transformations: per leg it is
`toCycles (n+1) n ≫ homologyπ n = 0` (`HomologicalComplex.toCycles_comp_homologyπ`). -/
-- blueprint.tex cf:universal-norms-lc (toCycles ≫ homologyπ = 0)
theorem normImageToCyclesTrans_comp_homologyπTrans (U : OpenNormalSubgroup G) (n : ℕ)
    [NeZero n] :
    normImageToCyclesTrans (A := A) U n ≫ normImageHomologyπTrans (A := A) U n = 0 := by
  refine NatTrans.ext (funext fun V => ?_)
  exact HomologicalComplex.toCycles_comp_homologyπ
    (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)) (n + 1) n

/-- The **short complex of cofiltered diagrams** `Cₙ₊₁ → Zₙ → Hₙ` over
`J = normImageHomIndex U`, as a `ShortComplex (J ⥤ ModuleCat k)`. -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
noncomputable def normImageShortComplexDiagram (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n] :
    ShortComplex (normImageHomIndex U ⥤ ModuleCat.{u} k) :=
  ShortComplex.mk (normImageToCyclesTrans (A := A) U n) (normImageHomologyπTrans (A := A) U n)
    (normImageToCyclesTrans_comp_homologyπTrans (A := A) U n)

/-! ## Per-layer middle exactness at `Zₙ` -/

/-- The per-layer short complex at `V`: `Cₙ₊₁(N_{U/V} A^V) → Zₙ → Hₙ`, i.e.
`ShortComplex.mk (α.app V) (β.app V) …` with `α.app V = toCycles (n+1) n` and
`β.app V = homologyπ n`. -/
-- blueprint.tex cf:universal-norms-lc
-- Transparent wrapper (`ShortComplex.mk` of two known maps):
-- `implicit_reducible` (PORT_STANDARD.md §3 rule 3; verdict in `dashboard/definitions/`).
@[implicit_reducible]
noncomputable def normImageLayerShortComplex (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (V : normImageHomIndex U) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk ((normImageToCyclesTrans (A := A) U n).app V)
    ((normImageHomologyπTrans (A := A) U n).app V)
    (HomologicalComplex.toCycles_comp_homologyπ
      (groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property)) (n + 1) n)

/-- **Per-layer middle exactness** (`\label{cf:universal-norms-lc}`,
`\label{cf:flexibility}`, `i ≤ -2`).  For every `V : J`, the short complex
`Cₙ₊₁ → Zₙ → Hₙ` is exact at `Zₙ`.  This is the tautological exactness of a
homological complex: `Hₙ = coker (toCycles (n+1) n)`
(`HomologicalComplex.homologyIsCokernel`, using
`(ComplexShape.down ℕ).prev n = n+1`). -/
-- blueprint.tex cf:universal-norms-lc
-- blueprint.tex cf:flexibility (varprojlim exactness on compact groups, i ≤ -2)
theorem normImageLayerShortComplex_exact (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (V : normImageHomIndex U) :
    (normImageLayerShortComplex (A := A) U n V).Exact := by
  apply ShortComplex.exact_of_g_is_cokernel
  exact (groupHomology.inhomogeneousChains (layerNormImageRep (A := A)
      V.property)).homologyIsCokernel
    (n + 1) n
    ((ComplexShape.down ℕ).prev_eq' (by simp : (ComplexShape.down ℕ).Rel (n + 1) n))

/-! ## Alignment of the universal-norms cones with the diagrams -/

/-- **`α`-alignment / cone-morphism square** (`\label{cf:universal-norms-lc}`).
The apex map `toCycles (n+1) n` of `UN_U A` is compatible with the universal-norms
cones on `F₁ = chainsTermDiagram` and `F₂ = cyclesDiagram`: for every `V`,

  `toCycles(UN) ≫ (cyclesCone U n).π.app V = (chainsTermCone U (n+1)).π.app V ≫ α.app V`.

This is `Hom_f_comp_toCycles` for the direct inclusion
`chainsMap (𝟙) (layerUniversalNormsToNormImage V.2)`; it is the commuting square the
parent glue rewrites through (under the limit isos `chainsTermConeIsLimit U (n+1)` and
`cyclesConeIsLimit U n`, `limMap α` is conjugate to `toCycles` of `UN_U A`). -/
-- blueprint.tex cf:universal-norms-lc
theorem toCycles_cyclesCone_comm (U : OpenNormalSubgroup G) (n : ℕ) (V : normImageHomIndex U) :
    (groupHomology.inhomogeneousChains (layerUniversalNormsRep A U)).toCycles (n + 1) n
        ≫ (cyclesCone (A := A) U n).π.app V
      = (chainsTermCone (A := A) U (n + 1)).π.app V
          ≫ (normImageToCyclesTrans (A := A) U n).app V := by
  rw [cyclesCone_app, normImageToCyclesTrans_app]
  exact (Hom_f_comp_toCycles
    (K := groupHomology.inhomogeneousChains (layerUniversalNormsRep A U))
    (L := groupHomology.inhomogeneousChains (layerNormImageRep (A := A) V.property))
    (groupHomology.chainsMap (MonoidHom.id (G ⧸ U.toSubgroup))
      (layerUniversalNormsToNormImage (A := A) V.property)) (n + 1) n).symm

/-- **`β`-alignment / cone-morphism square** (`\label{cf:universal-norms-lc}`).
The apex map `homologyπ n` of `UN_U A` is compatible with the universal-norms cones
on `F₂ = cyclesDiagram` and `F₃ = normImageHomologyDiagram`: for every `V`,

  `homologyπ(UN) ≫ (layerUniversalNormsCone U n).π.app V = (cyclesCone U n).π.app V ≫ β.app V`.

This is `groupHomology.π_map` for the direct inclusion `layerUniversalNormsToNormImage V.2`;
it is the commuting square the parent glue rewrites through (under `cyclesConeIsLimit U n`,
`limMap β` is conjugate to `homologyπ` of `UN_U A`). -/
-- blueprint.tex cf:universal-norms-lc
theorem homologyπ_layerUniversalNormsCone_comm (U : OpenNormalSubgroup G) (n : ℕ) [NeZero n]
    (V : normImageHomIndex U) :
    groupHomology.π (layerUniversalNormsRep A U) n
        ≫ (layerUniversalNormsCone (A := A) U n).π.app V
      = (cyclesCone (A := A) U n).π.app V ≫ (normImageHomologyπTrans (A := A) U n).app V := by
  rw [cyclesCone_app, normImageHomologyπTrans_app]
  exact groupHomology.π_map (A := layerUniversalNormsRep A U)
    (B := layerNormImageRep (A := A) V.property) (MonoidHom.id (G ⧸ U.toSubgroup))
    (layerUniversalNormsToNormImage (A := A) V.property) n

end ClassFieldTheory
