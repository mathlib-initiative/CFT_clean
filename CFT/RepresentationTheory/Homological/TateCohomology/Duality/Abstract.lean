/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalDual

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponent

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.TopologicalIsoPackaging

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentPackaging

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.PrimaryComponentOneIso

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.GeneralBijectivityNonpos

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreeBijectivityNonpos

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreeBijectivityOne

public import CFT.RepresentationTheory.Homological.TateCohomology.Duality.FreeBijectivityPos

public import CFT.NumberTheory.ClassFieldTheory.ClassFormations.LayerUniversalNorms

public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Part 10: the abstract duality theorem `dual:abstract` — parts (i) and (ii)

This module scaffolds **part (i)** and the **`p`-primary refinement part (ii)** of
the abstract duality theorem, blueprint `\label{dual:abstract}` (with the
bookkeeping remark `\label{dual:abstract-hypotheses}` and the content remark
`\label{dual:ii-content}`), skeleton "Part 10".

## The statement (part (i))

> Let `G` be a profinite group and let `C` be a level-compact formation module for
> `G` such that the universal-norm subgroup `N_U C` is divisible for every open
> normal subgroup `U ⊴ G`. Let `A` be a discrete `G`-module that is finitely
> generated as a `ℤ`-module. Consider the duality pairing
> `Ĥⁱ(G,Hom(A,C)) × Ĥ²⁻ⁱ(G,A) → Ĥ²(G,C) → (1/#G)ℤ/ℤ`.
>
> **(i)** For every `i ≤ 0` the induced map
> `θᵢ : Ĥⁱ(G,Hom(A,C)) → Ĥ²⁻ⁱ(G,A)^∨` is a topological isomorphism. If `A` is
> `ℤ`-free, this holds for all `i ∈ ℤ`.

Here `X^∨ = Hom_cts(X, ℚ/ℤ)` is the topological (Pontryagin) dual of `dual-1-3`
(`X →ₜ+ QModZd`), and `θᵢ` is the continuous adjoint pairing map of `dual-1-3`
(`thetaLeZeroCts` / `thetaOneCts` / `thetaGeTwoCts`).  "Topological isomorphism"
is captured faithfully by a **`ContinuousAddEquiv`** (`≃ₜ+`, from
`Mathlib.Topology.Algebra.ContinuousMonoidHom`) whose underlying function is the
adjoint map `θᵢ` — this keeps continuity of both the map and its inverse, so
neither is silently dropped to a bare `Function.Bijective`.

Each Tate group is handled through the topological **incarnations** of `dual-1`:

* `i ≤ 0`: the source `Ĥⁱ(G,Hom(A,C))` is profinite (`homRepProfiniteGrp`,
  transported by the incarnation equivalence `eSrc`) and the `A`-target
  `Ĥ²⁻ⁱ(G,A)` (`2-i ≥ 2`) is discrete (`TateDisc`), so its dual is profinite:
  regime **compact → compact**;
* `i = 1`: both sides discrete, dual profinite: regime **discrete → profinite**;
* `i ≥ 2`: the source is discrete (`TateDisc`) and the `A`-target
  `Ĥ²⁻ⁱ(G,A)` (`2-i ≤ 0`) is profinite (`tateProfiniteProfiniteGrp`, transported
  by `eTgt`), so its dual is discrete: regime **discrete → discrete**.

## Two families of statements

* **General `i ≤ 0`** (`thetaLeZero_topological_iso`): carries the load-bearing
  hypothesis `LayerUniversalNormsDivisible C` (blueprint
  `dual:abstract-hypotheses`, the object `layerUniversalNorms` / predicate from
  `dual-2-1`).  This is the case that genuinely uses divisibility of the
  per-layer universal norms `N_U C`, via the level-compact Tate sequence
  `cf:tate-les-lc` in the proof (Step 1–2).

* **`ℤ`-free, all `i ∈ ℤ`** (`thetaLeZero_topological_iso_free`,
  `thetaOne_topological_iso_free`, `thetaGeTwo_topological_iso_free`): under
  `[Module.Free ℤ A]` the map `θᵢ` is a topological isomorphism for *all* `i`,
  furnished directly by profinite Tate–Nakayama
  (`cf:nakayama-tate-profinite`), and — crucially — **without** the divisibility
  hypothesis on `N_U C`.  The blueprint proof: "If `A` is `ℤ`-free then for all
  `i ∈ ℤ` the map `θᵢ` is the topological isomorphism furnished by profinite
  Tate–Nakayama; this proves (i) in the `ℤ`-free case and serves as the base
  input for the general case."  These three theorems cover the three degree
  regimes and together give the "all `i ∈ ℤ`" claim.

## Deferred proofs

**Part (i) is discharged (`dual-4`).**  The four part-(i) theorems below are now
assembled (`dual-4-5`) from: additivity (`dual-4-1`), the topological-iso
packaging lemmas (`dual-4-2`, `TateCohomology.TopologicalIsoPackaging`), forward
continuity (`dual-1-3-1`, `thetaLeZero_continuous` / `thetaOne_continuous`), and
bijectivity of the underlying adjoint map (`dual-4-3` ℤ-free branch via
`cf:nakayama-tate-profinite`; `dual-4-4` general `i ≤ 0` via the five-lemma on the
level-compact Tate LES).  No `sorry -- proof: dual-4-5` remains.

Axiom status of the four part-(i) theorems:
* `thetaOne_topological_iso_free` (`i = 1`) and `thetaGeTwo_topological_iso_free`
  (`i ≥ 2`) are **fully `sorryAx`-free** (`propext` / `Classical.choice` /
  `Quot.sound` only).
* `thetaLeZero_topological_iso` (general `i ≤ 0`) and
  `thetaLeZero_topological_iso_free` (`ℤ`-free `i ≤ 0`) inherit `sorryAx` from
  their bijectivity inputs `thetaLeZeroCts_bijective` / `thetaLeZeroCts_bijective_free`
  — the assembly introduces **no** new `sorry`.  That residual `sorryAx` is the
  same one already recorded for `dual-4-4`: it traces through the profinite
  cohomology / level-compact transport substrate to policy-allowed `cited:` and
  `OPERATOR-ACCEPTED` obligations, not to any open `dual-4-*` step.

**Part (ii)** theorem bodies, one proof task per degree regime:
`thetaLeZeroPrimary_topological_iso` (`i ≤ 0`, `dual-5-1`) is **relocated
downstream** to `CFT/Duality/GeneralBijectivityNonposPrimaryAssembly.lean`
(same ladder-import cycle as the `i ≥ 2` relocation below; proof discharged
there).  `thetaOnePrimary_algebraic_iso` (`i = 1`) is **relocated downstream** to
`CFT/Duality/GeneralBijectivityOnePrimaryAssembly.lean` (`dual-5-3`): its
pairing-compatibility input `thetaOnePrimary_pairing_algEquiv` (`dual-5-3-1`)
consumes the seam `p`-primary five-lemma substrate
(`GeneralBijectivityOnePrimary*.lean`), which `import TateCohomology.Abstract`, so
assembling it here would be a ladder-import cycle (same architecture as the
`i ≤ 0`/`i ≥ 2` relocations).  It splits into the algebraic iso + pairing
compatibility (`thetaOnePrimary_pairing_algEquiv`, `dual-5-3-1`) and the finiteness
criterion, whose *reverse* direction (`thetaOnePrimary_topological_of_finite`) is
fully proved and whose *forward* direction is `dual-5-3-2` — both in
`TateCohomology.PrimaryComponentOneIso`.
`thetaGeTwoPrimary_topological_iso` (`i ≥ 2`, `dual-5-2`) and its algebraic core
`thetaGeTwoPrimaryMap_bijective` are **relocated downstream** to
`CFT/Duality/GeneralBijectivityPos.lean` (`dual-5-2-2-4`), to avoid the
ladder-import cycle (the pos ladder pieces `import TateCohomology.Abstract`).  Only
the upstream utilities remain here: `thetaGeTwoPrimaryMap`,
`thetaGeTwoPrimaryMap_apply_apply`, and `compactSpace_tateProfinitePSylowComap`
(`dual-5-2-1`, target `p`-Sylow comap subgroup compact).

### Statement-defect corrections applied here (faithfulness restorations)

* All part-(i) statements carry `hA : IsDiscrete A` (blueprint.tex:8339 requires
  a discrete `G`-module; both bijectivity inputs demand it; not derivable from
  `Module.Finite ℤ A`).  See `DUAL-FRONTIER-STEERING.md` §4a.
* The two `i ≤ 0` statements additionally carry `hC : IsLevelCompact C` (the
  blueprint's "level-compact formation module" hypothesis, required by both the
  continuity and bijectivity inputs — `IsLevelCompact` bundles the compact-layer
  topology data and is not derivable from `FormationModule` + `IsDiscrete`) and
  the layer-topology coherence `hlctop` tying the abstract level-compact
  structure `hlc` on `homRep A C` to the canonical evaluation topology
  `homRepLayerTopology` (matching the established hypothesis shape of
  `thetaLeZero_continuous`).

## Reuse (do not redefine)

* topological dual `X^∨ = X →ₜ+ QModZd`, incarnations `TateDisc`, and the
  continuous adjoint maps `thetaLeZeroCts` / `thetaOneCts` / `thetaGeTwoCts` :
  `TateCohomology.TopologicalDual` (`dual-1-3`).
* profinite source/target incarnations `homRepProfiniteGrp`,
  `tateProfiniteProfiniteGrp` (`dual-1` / `profinite-cohom:topology`).
* divisibility hypothesis `LayerUniversalNormsDivisible` and the object
  `layerUniversalNorms = N_U C` : `ClassFieldTheory.LayerUniversalNorms`
  (`dual-2-1`, `cf:universal-norms`).
* `ContinuousAddEquiv` (`≃ₜ+`) : Mathlib.

## Consumed blueprint nodes

`dual:topological-pairing`, `cf:tate-les-lc`, `cf:nakayama-tate-profinite`,
`cf:universal-norms`, `profinite-cohom:tate-les`, `profinite-cup:compat`.
-/

@[expose] public section

open ClassFieldTheory ContinuousCohomology
open CategoryTheory CategoryTheory.Limits

namespace TateCohomology

variable {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-! ### Part (i), general case: `i ≤ 0`

`θᵢ : Ĥⁱ(G,Hom(A,C)) → Ĥ²⁻ⁱ(G,A)^∨` is a topological isomorphism for every
`i ≤ 0`, using the divisibility of the per-layer universal norms `N_U C`. -/

/-- **Abstract duality theorem, part (i), `i ≤ 0` (general `A`)**
(`dual:abstract`(i)).  For a discrete finitely generated `A` and a level-compact
formation module `C` whose per-layer universal norms `N_U C` are divisible for
every open normal `U` (`LayerUniversalNormsDivisible C`,
`dual:abstract-hypotheses`), the continuous adjoint pairing map
`θᵢ = thetaLeZeroCts` underlies a **topological isomorphism**
`Ĥⁱ(G,Hom(A,C)) ≃ₜ+ Ĥ²⁻ⁱ(G,A)^∨` (regime compact → compact).  Expressed through
the `dual-1` profinite incarnation `eSrc` of the source and the topological dual
`TateDisc A (2-i) →ₜ+ QModZd` of the discrete `A`-target.

Proof: blueprint Steps 1–2 (the `Hom(-,C)` sequence has surjective norms by
divisibility of `N_U C`, so the level-compact Tate sequence `cf:tate-les-lc`
applies; Pontryagin-dualising the `A`-side long exact sequence and the five
lemma give the iso). Assembled in `dual-4` (`dual-4-5`). -/
-- blueprint.tex dual:abstract (i) (θᵢ topological iso, i ≤ 0, N_U C divisible)
theorem thetaLeZero_topological_iso (A C : Rep ℤ G) [Module.Finite ℤ A]
    (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hC : IsLevelCompact C) (hdiv : LayerUniversalNormsDivisible C)
    (i : ℤ) (hi : i ≤ 0) (hlc : IsLevelCompact (homRep A C))
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hC U)
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    -- `eSrc` must be the canonical projection-compatible incarnation equiv (dual-1-3-2):
    -- the topological iso only holds for the continuous incarnation, not a bare `≃+`.
    (hSrcπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlc i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eSrc (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlc i hi) U a) :
    ∃ e : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃ₜ+ (TateDisc A (2 - i) →ₜ+ QModZd),
      ⇑e = thetaLeZeroCts A C fmC hCd i hi hlc eSrc :=
  -- Assembly (dual-4-5): forward continuity (dual-1-3-1) + bijectivity (dual-4-4)
  -- fed into the compact→compact packaging lemma (dual-4-2).
  thetaLeZero_iso_of_continuous_bijective A C fmC hCd i hi hlc eSrc
    (thetaLeZero_continuous A C fmC hCd hA hC i hi hlc hlctop eSrc hSrcπ)
    (thetaLeZeroCts_bijective A C hA fmC hCd hC hdiv i hi hlc eSrc hSrcπ)

/-! ### Part (i), `ℤ`-free case: all `i ∈ ℤ`

Under `[Module.Free ℤ A]` the map `θᵢ` is a topological isomorphism for every
`i ∈ ℤ`, directly from profinite Tate–Nakayama (`cf:nakayama-tate-profinite`),
with **no** divisibility hypothesis on `N_U C`.  The three theorems below cover
the three degree regimes (`i ≤ 0`, `i = 1`, `i ≥ 2`), together giving all `i`. -/

/-- **Abstract duality theorem, part (i), `ℤ`-free, `i ≤ 0`** (`dual:abstract`(i),
`ℤ`-free branch).  For `A` finitely generated and `ℤ`-free, `θᵢ = thetaLeZeroCts`
underlies a topological isomorphism `Ĥⁱ(G,Hom(A,C)) ≃ₜ+ Ĥ²⁻ⁱ(G,A)^∨` for every
`i ≤ 0`, furnished by profinite Tate–Nakayama (`cf:nakayama-tate-profinite`) —
here **without** the `N_U C` divisibility hypothesis, which the `ℤ`-free base case
does not need.  Assembled in `dual-4` (`dual-4-5`). -/
-- blueprint.tex dual:abstract (i) (θᵢ topological iso, i ≤ 0, A ℤ-free; cf:nakayama-tate-profinite)
theorem thetaLeZero_topological_iso_free (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (hC : IsLevelCompact C)
    (i : ℤ) (hi : i ≤ 0) (hlc : IsLevelCompact (homRep A C))
    (hlctop : ∀ U : OpenSubgroup G, hlc.topology U = homRepLayerTopology A C hA hC U)
    (eSrc : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃+ ↥(tateProfinite (homRep A C) i))
    (hSrcπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(homRepProfiniteGrp A C hlc i hi)),
        (tateProfiniteπ (homRep A C) i hi U) (eSrc (Additive.ofMul a))
          = limit.π (homRepProfiniteGrpDiagram A C hlc i hi) U a) :
    ∃ e : Additive ↥(homRepProfiniteGrp A C hlc i hi) ≃ₜ+ (TateDisc A (2 - i) →ₜ+ QModZd),
      ⇑e = thetaLeZeroCts A C fmC hCd i hi hlc eSrc :=
  -- Assembly (dual-4-5): forward continuity (dual-1-3-1) + ℤ-free bijectivity
  -- (dual-4-3, via cf:nakayama-tate-profinite) into the compact→compact
  -- packaging (dual-4-2).  No `N_U C` divisibility hypothesis is needed here.
  thetaLeZero_iso_of_continuous_bijective A C fmC hCd i hi hlc eSrc
    (thetaLeZero_continuous A C fmC hCd hA hC i hi hlc hlctop eSrc hSrcπ)
    (thetaLeZeroCts_bijective_free A C hA fmC hCd i hi hlc eSrc hSrcπ)

/-- **Abstract duality theorem, part (i), `ℤ`-free, `i = 1`** (`dual:abstract`(i),
`ℤ`-free branch).  For `A` finitely generated and `ℤ`-free, `θ₁ = thetaOneCts`
underlies a topological isomorphism `Ĥ¹(G,Hom(A,C)) ≃ₜ+ Ĥ¹(G,A)^∨` (regime
discrete → profinite), furnished by profinite Tate–Nakayama
(`cf:nakayama-tate-profinite`).  This is the degree the general case cannot reach
(θ₁ needs `A` `ℤ`-free).  Assembled in `dual-4` (`dual-4-5`). -/
-- blueprint.tex dual:abstract (i) (θ₁ topological iso, i = 1, A ℤ-free; cf:nakayama-tate-profinite)
theorem thetaOne_topological_iso_free (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C) :
    ∃ e : TateDisc (homRep A C) 1 ≃ₜ+ (TateDisc A 1 →ₜ+ QModZd),
      ⇑e = thetaOneCts A C fmC hCd := by
  -- Assembly (dual-4-5), discrete → profinite regime.  The `A`-side degree-1 Tate
  -- group is a *finite* discrete group (`finite_tateProfiniteOne`), hence compact,
  -- so its continuous ℚ/ℤ-dual `TateDisc A 1 →ₜ+ QModZd` is discrete
  -- (`discreteTopology_continuousAddMonoidHom_qmodzd`).  Thus the inverse continuity
  -- `hinv` demanded by the packaging lemma (dual-4-2) is automatic.
  have : Finite (TateDisc A 1) := finite_tateProfiniteOne A hA
  have : CompactSpace (TateDisc A 1) := Finite.compactSpace
  have : DiscreteTopology (TateDisc A 1 →ₜ+ QModZd) :=
    discreteTopology_continuousAddMonoidHom_qmodzd
  exact thetaOne_iso_of_bijective_continuous_inv A C fmC hCd
    (thetaOneCts_bijective A C hA fmC hCd) continuous_of_discreteTopology

/-- **Abstract duality theorem, part (i), `ℤ`-free, `i ≥ 2`** (`dual:abstract`(i),
`ℤ`-free branch).  For `A` finitely generated and `ℤ`-free, `θᵢ = thetaGeTwoCts`
underlies a topological isomorphism `Ĥⁱ(G,Hom(A,C)) ≃ₜ+ Ĥ²⁻ⁱ(G,A)^∨` (regime
discrete → discrete) for every `i ≥ 2`, furnished by profinite Tate–Nakayama
(`cf:nakayama-tate-profinite`).  Expressed through the `A`-side profinite
incarnation `eTgt` of `Ĥ²⁻ⁱ(G,A)` (`2-i ≤ 0`).  Assembled in `dual-4` (`dual-4-5`). -/
-- blueprint.tex dual:abstract (i) (θᵢ topological iso, i ≥ 2, A ℤ-free; cf:nakayama-tate-profinite)
theorem thetaGeTwo_topological_iso_free (A C : Rep ℤ G) [Module.Finite ℤ A]
    [Module.Free ℤ A] (hA : IsDiscrete A) (fmC : FormationModule C) (hCd : IsDiscrete C)
    (i : ℤ) (hi : 2 ≤ i) (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    ∃ e : TateDisc (homRep A C) i ≃ₜ+
        (Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) →ₜ+ QModZd),
      ⇑e = thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ := by
  -- Assembly (dual-4-5), discrete → discrete regime.  The `A`-side target
  -- `Ĥ²⁻ⁱ(G,A)` (`2-i ≤ 0`) is profinite (compact), so its continuous ℚ/ℤ-dual
  -- `Additive ↥(tateProfiniteProfiniteGrp …) →ₜ+ QModZd` is discrete
  -- (`discreteTopology_continuousAddMonoidHom_qmodzd`).  Hence the inverse
  -- continuity `hinv` demanded by the packaging lemma (dual-4-2) is automatic.
  have : CompactSpace (Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj)) :=
    inferInstance
  have : DiscreteTopology
      (Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) →ₜ+ QModZd) :=
    discreteTopology_continuousAddMonoidHom_qmodzd
  exact thetaGeTwo_iso_of_bijective_continuous_inv A C fmC hCd i hi hj eTgt hTgtπ
    (thetaGeTwoCts_bijective_free A C hA fmC hCd i hi hj eTgt hTgtπ)
    continuous_of_discreteTopology

/-! ### Part (ii): the `p`-primary refinement `θᵢ(p)`

blueprint `\label{dual:abstract}`(ii) / `\label{dual:ii-content}`.  Let `i ∈ ℤ`,
let `p` be a prime with `p^∞ ∣ #G`, and assume `C` is **`p`-divisible** (`C = pC`).
Then the pairing induces
`θᵢ(p) : Ĥⁱ(G,Hom(A,C))(p) ≅ Ĥ²⁻ⁱ(G,A)(p)^∨`, the restriction of `θᵢ` to the
`p`-primary components (`X(p)` from `dual-2-2`).  It is a **topological**
isomorphism for `i ≠ 1`; for `i = 1` it is an **algebraic** isomorphism from a
discrete group onto a profinite group, and a topological isomorphism **iff**
`Ĥ¹(G,A)(p)` is finite.  The base hypotheses of part (i) are carried unchanged
(including `LayerUniversalNormsDivisible C`, `dual:abstract-hypotheses`). -/

-- The part-(ii) hypotheses `PInftyDvdCard` (`p^∞ ∣ #G`) and `IsPDivisible`
-- (`C = pC`) are defined in `TateCohomology.PrimaryComponentOneIso` (imported above),
-- so the `i = 1` reduction helpers and this assembly share the same predicates.

/-! **Abstract duality theorem, part (ii), `i ≤ 0`** (`dual:abstract`(ii),
`dual:ii-content`), theorem `thetaLeZeroPrimary_topological_iso`, is **relocated
downstream to `CFT/Duality/GeneralBijectivityNonposPrimaryAssembly.lean`**
(task `dual-5-1`), exactly mirroring the `i ≥ 2` refinement
`thetaGeTwoPrimary_topological_iso` (relocated to
`CFT/Duality/GeneralBijectivityPos.lean`, `dual-5-2-2-4`).

## Why relocated and not proved here

The `dual-5-1` glue feeds the `p`-primary five-lemma bijectivity
`thetaLeZeroPrimaryMap_bijective` (`dual-5-1-3-5`) into the packaging lemma
`thetaLeZeroPrimary_iso_of_bijective` (`dual-5-1-1`).  The bijectivity's proof
consumes the nonpos `p`-primary ladder pieces of
`GeneralBijectivityNonposPrimaryRows`, which `import
TateCohomology.GeneralBijectivityPosPrimaryRows → … → TateCohomology.Abstract`.
Proving the theorem in `Abstract` would therefore be a cyclic import (the same
ladder-import cycle that forced the `i ≥ 2` relocation above).  Only the
upstream statement objects (`thetaLeZeroCts`, `tateHomRepPSylow`,
`thetaLeZeroPrimaryMap`) live here; the topological-iso consumer lives with its
bijectivity input.

(blueprint.tex dual:abstract (ii) / dual:ii-content, θᵢ(p) topological iso, i ≤ 0:
see `thetaLeZeroPrimary_topological_iso` in GeneralBijectivityNonposPrimaryAssembly.lean.) -/

/-! ### Part (ii), `i ≥ 2`: the underlying restricted map and its assembly

The `i ≥ 2` refinement `θᵢ(p)` (regime discrete → discrete) is assembled in
`CFT/Duality/GeneralBijectivityPos.lean` from the upstream utilities defined here
plus the relocated bijectivity theorem.  The utilities are:

* the **restricted algebraic map** `thetaGeTwoPrimaryMap` — the character-valued
  map `x ↦ (y ↦ θᵢ(↑x)(↑y))` from the `p`-primary component of the discrete
  source to the continuous `ℚ/ℤ`-dual of the target `p`-Sylow closed subgroup —
  is *constructed in full* here (additivity via `thetaGeTwoCts_map_add`, continuity
  of the value characters inherited from `thetaGeTwoCts`, restricted to the
  subgroup by precomposition with the continuous subtype inclusion);
* the **discrete → discrete topology packaging**
  (`exists_continuousAddEquiv_of_bijective_discrete`, `dual-4-2`) turns an additive
  *bijection* between the two discrete groups into a `≃ₜ+`;
* the **compatibility conjunct** `(e x) y = θᵢ(↑x)(↑y)` is then definitional.

Two genuinely smaller obligations are deferred to children of this task:

* `dual-5-2-1` — `compactSpace_tateProfinitePSylowComap`: the target `p`-Sylow
  comap subgroup is compact (a closed subgroup of the compact `ProfiniteGrp`
  incarnation, using that the projection-compatible `eTgt` pulls the closed
  `abelianProfinitePSylow` back to a closed subgroup); this feeds
  `discreteTopology_continuousAddMonoidHom_qmodzd` to make the target dual
  discrete;
* `dual-5-2-2` — `thetaGeTwoPrimaryMap_bijective`: the **algebraic** bijectivity
  of `thetaGeTwoPrimaryMap`, the five-lemma / swapped-pairing heart of blueprint
  Step 3 (`cor:profinite-cup-pairing-swapped` transporting the `i ≤ 0` `p`-primary
  iso across the graded-commutativity sign, `prop:profinite-cup-compat` (v'-α)/(v'-β)
  under `N_U C` divisible and `C` `p`-divisible). -/

/-- **The underlying restricted algebraic map of `θᵢ(p)`, `i ≥ 2`**
(`dual:abstract`(ii) / `dual:ii-content`).  Sends a `p`-primary source class
`x : Ĥⁱ(G,Hom(A,C))(p)` to the continuous `ℚ/ℤ`-character `y ↦ θᵢ(↑x)(↑y)` on the
target `p`-Sylow closed subgroup, i.e. the restriction of the adjoint character
`θᵢ(↑x) = thetaGeTwoCts A C … (↑x)` (already continuous on the full profinite
incarnation) to the subgroup `(abelianProfinitePSylow p …).comap eTgt.toAddMonoidHom`
by precomposition with the continuous subtype inclusion.  Additivity is inherited
from `thetaGeTwoCts_map_zero`/`thetaGeTwoCts_map_add`.  This is the map whose
bijectivity is the mathematical content of `dual-5-2-2`. -/
-- blueprint.tex dual:abstract (ii) / dual:ii-content (underlying algebraic θᵢ(p), i ≥ 2)
noncomputable def thetaGeTwoPrimaryMap (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (p : ℕ) (i : ℤ) (hi : 2 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) i) p) →+
      (↥((abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap eTgt.toAddMonoidHom)
        →ₜ+ QModZd) where
  toFun x :=
    (thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ (x : TateDisc (homRep A C) i)).comp
      ⟨((abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap
          eTgt.toAddMonoidHom).subtype, continuous_subtype_val⟩
  map_zero' := by
    ext y
    simp only [AddSubgroup.coe_zero, thetaGeTwoCts_map_zero,
      ContinuousAddMonoidHom.coe_comp, Function.comp_apply,
      ContinuousAddMonoidHom.coe_zero, Pi.zero_apply]
  map_add' x₁ x₂ := by
    ext y
    simp only [AddSubgroup.coe_add, thetaGeTwoCts_map_add,
      ContinuousAddMonoidHom.coe_comp, Function.comp_apply,
      ContinuousAddMonoidHom.add_apply]

/-- **Value of the restricted map `thetaGeTwoPrimaryMap`.**  Applied to a
`p`-primary source class `x` and a target `p`-Sylow element `y`, it is the adjoint
pairing value `θᵢ(↑x)(↑y)`.  Definitional (the restriction is precomposition with
the subtype inclusion). -/
theorem thetaGeTwoPrimaryMap_apply_apply (A C : Rep ℤ G) [Module.Finite ℤ A]
    (fmC : FormationModule C) (hCd : IsDiscrete C) (p : ℕ) (i : ℤ) (hi : 2 ≤ i)
    (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a)
    (x : ↥(AddCommGroup.primaryComponent (TateDisc (homRep A C) i) p))
    (y : ↥((abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap eTgt.toAddMonoidHom)) :
    thetaGeTwoPrimaryMap A C fmC hCd p i hi hj eTgt hTgtπ x y
      = thetaGeTwoCts A C fmC hCd i hi hj eTgt hTgtπ (↑x) (↑y) := rfl

omit [TotallyDisconnectedSpace G] in
/-- **The target `p`-Sylow comap subgroup is compact** (`dual-5-2-1`).  The target
`p`-part `(abelianProfinitePSylow p Ĥ²⁻ⁱ(G,A)).comap eTgt.toAddMonoidHom` is a closed
subgroup of the compact `ProfiniteGrp` incarnation
`Additive ↥(tateProfiniteProfiniteGrp A (2-i) hj)`, hence compact: the projection
compatibility `hTgtπ` makes the algebraic incarnation equiv `eTgt` continuous, so
the closed `abelianProfinitePSylow` (an intersection of images of the compact group
under the continuous `m •`) pulls back to a closed subgroup.  Feeds
`discreteTopology_continuousAddMonoidHom_qmodzd` so the target dual is discrete. -/
-- blueprint.tex dual:abstract (ii) (compactness of the target p-Sylow comap subgroup, i ≥ 2)
theorem compactSpace_tateProfinitePSylowComap (A : Rep ℤ G) [Module.Finite ℤ A]
    (p : ℕ) (i : ℤ) (hj : (2 - i : ℤ) ≤ 0)
    (eTgt : Additive ↥(tateProfiniteProfiniteGrp A (2 - i) hj) ≃+ ↥(tateProfinite A (2 - i)))
    (hTgtπ : ∀ (U : OpenNormalSubgroup G) (a : ↥(tateProfiniteProfiniteGrp A (2 - i) hj)),
        (tateProfiniteπ A (2 - i) hj U) (eTgt (Additive.ofMul a))
          = limit.π
              (tateProfiniteFiniteDiagram A (2 - i) hj ⋙ forget₂ FiniteGrp ProfiniteGrp) U a) :
    CompactSpace
      ↥((abelianProfinitePSylow p ↥(tateProfinite A (2 - i))).comap eTgt.toAddMonoidHom) := by
  -- Equip the target `Ĥ²⁻ⁱ(G,A)` (`2-i ≤ 0`) with its profinite `aSideTopology`, on which
  -- it is a *compact Hausdorff* abelian topological group.
  let := aSideTopology A (2 - i)
  have htop : aSideTopology A (2 - i) = aSideTopologyNonpos A (2 - i) hj := dite_eq_left hj
  have hTAG : @IsTopologicalAddGroup ↥(tateProfinite A (2 - i)) (aSideTopology A (2 - i)) _ :=
    isTopologicalAddGroup_aSideTopology A (2 - i)
  have hT2 : @T2Space ↥(tateProfinite A (2 - i)) (aSideTopology A (2 - i)) := by
    rw [htop]; exact t2Space_aSide A (2 - i) hj
  have hCS : @CompactSpace ↥(tateProfinite A (2 - i)) (aSideTopology A (2 - i)) := by
    rw [htop]; exact compactSpace_aSide A (2 - i) hj
  -- `hTgtπ` makes the incarnation equiv `eTgt` continuous into `aSideTopology`.
  have hf : Continuous (⇑eTgt) := continuous_eTgt_into_aSide A i hj eTgt hTgtπ
  -- The `p`-Sylow `Ĥ²⁻ⁱ(G,A)(p) = ⋂_{p∤m} range (m • ·)` is closed on the compact target;
  -- its comap under the continuous `eTgt` is therefore a closed subgroup of the compact
  -- `ProfiniteGrp` incarnation, hence a compact subspace.
  have hclosed := isClosed_comap_abelianProfinitePSylow eTgt.toAddMonoidHom hf p
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

end TateCohomology
