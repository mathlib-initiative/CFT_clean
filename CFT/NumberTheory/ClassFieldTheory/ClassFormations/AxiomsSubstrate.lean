/-
Copyright (c) 2026 CFT contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CFT contributors
-/
module

public import CFT.RepresentationTheory.Homological.ContCohomology.FiniteLayers

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeOfGroup

public import CFT.RepresentationTheory.Homological.TateCohomology.Corestriction

public import CFT.RepresentationTheory.Homological.TateCohomology.ChangeCompat

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Part 9: open-subgroup-layer substrate for the class-formation axioms

Greenfield cohomological substrate needed before the class-formation axioms
(`\label{cf:axioms}`) can even be *stated*. Everything is indexed by a pair
`V ◁ U` of **open subgroups** of a (profinite) group `G`: `U V : OpenSubgroup G`
with `V ≤ U` and `(V.subgroupOf U).Normal`, so `U ⧸ (V.subgroupOf U)` is a finite
group and `C^V` is a discrete module over it.

This is the layer machinery over the **open subgroup `U`** — i.e. over the
representation `Rep.res U.subtype A : Rep k ↥U` — *not* the `G`-tower helpers in
`CFT/ProfiniteCohomology/FiniteLayers.lean` (which fix `U ◁ G`). We reuse those
`FiniteLayers` constructions where they specialise: `inflationMap` is stated for
an arbitrary `Group`, so it applies verbatim to `↥U`.

## Main definitions

* `ClassFieldTheory.layerCohH2 A U V hVU`, `layerCohH1 A U V hVU` — the groups
  `Ĥ²(U/V, C^V)`, `Ĥ¹(U/V, C^V)` (ordinary, positive-degree range).
  Blueprint `foundations:H1`, `foundations:H2`.
* `ClassFieldTheory.layerInf` — inflation `Ĥ²(U/V,C^V) → Ĥ²(U/W,C^W)` for a
  chain `W ⊆ V ⊆ U` of open subgroups normal in `U`. Reuse of
  `ContinuousCohomology.inflationMap` over `↥U`. Blueprint `foundations:inf-res`.
* `ClassFieldTheory.QModZ`, `cyclicTarget n`, `cyclicTarget_dvd_le`,
  `cyclicIncl`, `cyclicMul` — the cyclic `ℚ/ℤ` targets `(1/n)ℤ/ℤ ⊆ ℚ/ℤ`, the
  inclusion `(1/m)ℤ/ℤ ↪ (1/n)ℤ/ℤ` for `m ∣ n`, and multiplication
  `·a : (1/(a·q))ℤ/ℤ → (1/q)ℤ/ℤ`. These are the codomains and horizontal maps of
  the two axiom-(II) squares. Blueprint `cf:axioms`.

The **restriction** `res : Ĥ²(U/W,C^W) → Ĥ²(V/W,C^W)` (along `V/W ↪ U/W`) and
**corestriction** `cor : Ĥ²(V/W,C^W) → Ĥ²(U/W,C^W)` (`cf:axioms-cor`, via
`foundations:cor`) between *different* base groups are genuine change-of-group
maps over the finite quotients and are built in the follow-up task
`class-formations-3-1-1`; they are intentionally **not** stubbed here (a fake
map is worse than an honest gap).
-/

@[expose] public section

open CategoryTheory Rep Representation groupCohomology
open ContinuousCohomology (inflationMap)

namespace ClassFieldTheory

universe u

section Layers

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]

/-- The layer coefficient module `C^V` over the finite quotient `U ⧸ (V.subgroupOf U)`,
i.e. the `V`-invariants of the `U`-restricted representation `A|_U = Rep.res U.subtype A`,
regarded as a representation of `↥U ⧸ (V.subgroupOf U) = U/V`. -/
-- blueprint.tex cf:axioms (the coefficient modules `C^V` over `U/V`)
noncomputable abbrev layerCoeff (A : Rep k G) (U V : OpenSubgroup G)
    [((V : Subgroup G).subgroupOf (U : Subgroup G)).Normal] :
    Rep k (↥(U : Subgroup G) ⧸ (V : Subgroup G).subgroupOf (U : Subgroup G)) :=
  Rep.quotientToInvariants (Rep.res (U : Subgroup G).subtype A)
    ((V : Subgroup G).subgroupOf (U : Subgroup G))

/-- `Ĥ²(U/V, C^V)` in the ordinary (positive-degree) range: the degree-2 group
cohomology of the finite group `U/V` with coefficients in `C^V`. -/
-- blueprint.tex foundations:H2 / cf:axioms (the group `Ĥ²(U/V, C^V)`)
noncomputable def layerCohH2 (A : Rep k G) (U V : OpenSubgroup G) (_hVU : V ≤ U)
    [((V : Subgroup G).subgroupOf (U : Subgroup G)).Normal] : ModuleCat k :=
  groupCohomology (layerCoeff A U V) 2

-- Transparent wrapper (`groupCohomology` of `layerCoeff` in degree 2):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] layerCohH2

/-- `Ĥ¹(U/V, C^V)` in the ordinary (positive-degree) range: the degree-1 group
cohomology of the finite group `U/V` with coefficients in `C^V`. -/
-- blueprint.tex foundations:H1 / cf:axioms (the group `Ĥ¹(U/V, C^V)`)
noncomputable def layerCohH1 (A : Rep k G) (U V : OpenSubgroup G) (_hVU : V ≤ U)
    [((V : Subgroup G).subgroupOf (U : Subgroup G)).Normal] : ModuleCat k :=
  groupCohomology (layerCoeff A U V) 1

-- Transparent wrapper (`groupCohomology` of `layerCoeff` in degree 1), the twin of
-- `layerCohH2`: tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] layerCohH1

/-- The finite-layer **inflation** `Ĥ²(U/V, C^V) → Ĥ²(U/W, C^W)` for a chain
`W ⊆ V ⊆ U` of open subgroups all normal in `U`. This is
`ContinuousCohomology.inflationMap` for the ambient group `↥U`, applied to the pair
of normal subgroups `W.subgroupOf U ≤ V.subgroupOf U` (the finer subgroup `W`
gives the finer quotient `U/W`, so inflation runs `U/V → U/W`). -/
-- blueprint.tex foundations:inf-res / cf:axioms (inflation `Ĥ²(U/V) → Ĥ²(U/W)`)
noncomputable def layerInf (A : Rep k G) (U V W : OpenSubgroup G)
    (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (U : Subgroup G)).Normal] :
    layerCohH2 A U V hVU ⟶ layerCohH2 A U W (hWV.trans hVU) :=
  inflationMap (A := Rep.res (U : Subgroup G).subtype A)
    (V := (W : Subgroup G).subgroupOf (U : Subgroup G))
    (U := (V : Subgroup G).subgroupOf (U : Subgroup G))
    (Subgroup.subgroupOf_mono (U : Subgroup G) (show (W : Subgroup G) ≤ V from hWV)) 2

-- Transparent wrapper (`inflationMap` at the layer subgroups), the twin of `layerRes`:
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] layerInf

/-! ### Restriction between different base groups (`foundations:res`)

The **restriction** `res : Ĥ²(U/W, C^W) → Ĥ²(V/W, C^W)` runs along the
injection of finite quotients `V/W ↪ U/W` induced by `V ↪ U`. Unlike inflation
(which stays over a single ambient group `↥U`) this is a genuine change-of-group
map between the two *different* finite groups `↥U ⧸ (W.subgroupOf U)` and
`↥V ⧸ (W.subgroupOf V)`, so we build both the induced group homomorphism and the
coefficient identification `C^W|_{V/W} ≅ C^W` by hand, then feed the pair through
`groupCohomology.map` (cf. `TateCohomology.res`). -/

/-- The group homomorphism `V/W ↪ U/W`, i.e.
`↥V ⧸ (W.subgroupOf V) →* ↥U ⧸ (W.subgroupOf U)`, induced by the subgroup
inclusion `V ↪ U` (for a chain `W ⊆ V ⊆ U`). Reuse of `QuotientGroup.map`; the
compatibility `W.subgroupOf V ≤ (W.subgroupOf U).comap (V ↪ U)` holds because both
sides describe the elements of `W` inside `V`. -/
-- blueprint.tex foundations:inf-res (Def. 1.14) — the injection `V/W ↪ U/W`
noncomputable def layerResHom (U V W : OpenSubgroup G) (hVU : V ≤ U)
    [((W : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (V : Subgroup G)).Normal] :
    (↥(V : Subgroup G) ⧸ (W : Subgroup G).subgroupOf (V : Subgroup G)) →*
      (↥(U : Subgroup G) ⧸ (W : Subgroup G).subgroupOf (U : Subgroup G)) :=
  QuotientGroup.map ((W : Subgroup G).subgroupOf (V : Subgroup G))
    ((W : Subgroup G).subgroupOf (U : Subgroup G))
    (Subgroup.inclusion (show (V : Subgroup G) ≤ (U : Subgroup G) from fun x hx => hVU hx))
    (by
      intro x hx
      rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
      rw [Subgroup.mem_subgroupOf] at hx
      simpa using hx)

-- Transparent wrapper (`QuotientGroup.map` along `Subgroup.inclusion`):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] layerResHom

/-- Membership transfer for the layer coefficients: a vector of `A` fixed by `W`
viewed inside `↥U` is fixed by `W` viewed inside `↥V`, for `W ⊆ V ⊆ U`. Both
invariants submodules live inside the common underlying module of `A`, so this is
the inclusion `C^W (over U/W) ⊆ C^W (over V/W)` that identifies the coefficients. -/
-- blueprint.tex foundations:inf-res (Def. 1.14) — coefficient identification `C^W ≅ C^W`
theorem layerCoeff_invariants_le (A : Rep k G) (U V W : OpenSubgroup G) (hVU : V ≤ U) :
    Representation.invariants
        ((Rep.res (U : Subgroup G).subtype A).ρ.comp
          ((W : Subgroup G).subgroupOf (U : Subgroup G)).subtype) ≤
      Representation.invariants
        ((Rep.res (V : Subgroup G).subtype A).ρ.comp
          ((W : Subgroup G).subgroupOf (V : Subgroup G)).subtype) := by
  intro a ha w
  have hwW : ((w : (V : Subgroup G)) : G) ∈ (W : Subgroup G) := by
    have := w.property; rwa [Subgroup.mem_subgroupOf] at this
  have hwU : ((w : (V : Subgroup G)) : G) ∈ (U : Subgroup G) := hVU (w : (V : Subgroup G)).property
  exact ha ⟨⟨((w : (V : Subgroup G)) : G), hwU⟩, by rwa [Subgroup.mem_subgroupOf]⟩

/-- The coefficient morphism `C^W|_{V/W} ≅ C^W` underlying restriction: the
`V/W`-equivariant identity-on-vectors inclusion
`Rep.res (layerResHom …) (C^W over U/W) ⟶ (C^W over V/W)`. Its underlying linear
map is `Submodule.inclusion (layerCoeff_invariants_le …)`. -/
-- blueprint.tex foundations:inf-res (Def. 1.14) — coefficient morphism for restriction
noncomputable def layerResCoeff (A : Rep k G) (U V W : OpenSubgroup G) (hVU : V ≤ U)
    [((W : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (V : Subgroup G)).Normal] :
    Rep.res (layerResHom U V W hVU) (layerCoeff A U W) ⟶ layerCoeff A V W :=
  Rep.ofHom ⟨Submodule.inclusion (layerCoeff_invariants_le A U V W hVU),
    fun g => QuotientGroup.induction_on g fun _ => rfl⟩

-- Transparent wrapper (`Rep.ofHom` of the identity-on-vectors `Submodule.inclusion`, exactly the
-- shape of `layerCorCoeff` below): tagged so proofs need no defeq marker to see through it
-- (port standard rule 2).
attribute [implicit_reducible] layerResCoeff

/-- The finite-layer **restriction** `Ĥ²(U/W, C^W) → Ĥ²(V/W, C^W)` for a chain
`W ⊆ V ⊆ U` of open subgroups normal in `U`, along the injection `V/W ↪ U/W`
(`layerResHom`) paired with the coefficient identification `C^W ≅ C^W`
(`layerResCoeff`). Thin wrapper over `groupCohomology.map` (cf.
`TateCohomology.res`). -/
-- blueprint.tex foundations:inf-res (Def. 1.14) — restriction `Ĥ²(U/W) → Ĥ²(V/W)`
noncomputable def layerRes (A : Rep k G) (U V W : OpenSubgroup G)
    (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (V : Subgroup G)).Normal] :
    layerCohH2 A U W (hWV.trans hVU) ⟶ layerCohH2 A V W hWV :=
  groupCohomology.map (layerResHom U V W hVU) (layerResCoeff A U V W hVU) 2

-- Transparent wrapper (`groupCohomology.map` of `layerResHom`/`layerResCoeff`):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] layerRes

/-! ### Corestriction `cor : Ĥ²(V/W, C^W) → Ĥ²(U/W, C^W)` (`cf:axioms-cor`)

Unlike restriction and inflation, corestriction is **not** a `groupCohomology.map`
(it transfers cohomology in the "wrong" direction, by summing over cosets). We
build the finite-layer corestriction `cor : Ĥ²(V/W, C^W) → Ĥ²(U/W, C^W)` by
identifying `V/W` with its image `H = range(V/W ↪ U/W)` inside `U/W`, and then
applying the ordinary corestriction `TateCohomology.cor` for the (finite-index)
subgroup `H ⊆ U/W` with coefficients `C^W`. The identification
`Ĥ²(V/W, C^W) ≅ Ĥ²(H, C^W|_H)` is a change-of-group map (`groupCohomology.map`)
along the group isomorphism `V/W ≅ H` (`layerResEquiv`), reusing the *same*
coefficient identification `C^W ≅ C^W` as `layerRes` (here in the reverse
direction `layerCoeff_invariants_ge`). -/

/-- The injection `V/W ↪ U/W` (`layerResHom`) is injective: `W ⊆ V ⊆ U` means a
class in `V/W` that dies in `U/W` already dies in `V/W`. -/
-- blueprint.tex foundations:cor — injectivity of `V/W ↪ U/W`
theorem layerResHom_injective (U V W : OpenSubgroup G) (hVU : V ≤ U)
    [((W : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (V : Subgroup G)).Normal] :
    Function.Injective (layerResHom U V W hVU) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  induction x using QuotientGroup.induction_on with | H x =>
  simp only [MonoidHom.mem_ker, layerResHom, QuotientGroup.map_mk] at hx
  rw [QuotientGroup.eq_one_iff] at hx
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  rw [Subgroup.mem_subgroupOf] at hx
  simpa using hx

-- `hVU` is part of the ported statement (it records the chain `W ⊆ V ⊆ U`) but the proof
-- only needs `hWV`; the binder is kept verbatim (port standard rule 5).
set_option linter.unusedVariables false in
/-- Reverse coefficient identification `C^W (over V/W) ⊆ C^W (over U/W)`: a vector
of `A` fixed by `W` viewed inside `↥V` is fixed by `W` viewed inside `↥U`, for
`W ⊆ V ⊆ U`. This is the reverse of `layerCoeff_invariants_le`; together they show
the two invariants submodules coincide. Used as the coefficient morphism feeding
the change-of-group identification `Ĥ²(V/W) ≅ Ĥ²(H)` underlying corestriction. -/
-- blueprint.tex foundations:cor — coefficient identification `C^W ≅ C^W` (reverse)
theorem layerCoeff_invariants_ge (A : Rep k G) (U V W : OpenSubgroup G)
    (hWV : W ≤ V) (hVU : V ≤ U) :
    Representation.invariants
        ((Rep.res (V : Subgroup G).subtype A).ρ.comp
          ((W : Subgroup G).subgroupOf (V : Subgroup G)).subtype) ≤
      Representation.invariants
        ((Rep.res (U : Subgroup G).subtype A).ρ.comp
          ((W : Subgroup G).subgroupOf (U : Subgroup G)).subtype) := by
  intro a ha w
  have hwW : ((w : (U : Subgroup G)) : G) ∈ (W : Subgroup G) := by
    have := w.property; rwa [Subgroup.mem_subgroupOf] at this
  have hwV : ((w : (U : Subgroup G)) : G) ∈ (V : Subgroup G) := hWV hwW
  exact ha ⟨⟨((w : (U : Subgroup G)) : G), hwV⟩, by rwa [Subgroup.mem_subgroupOf]⟩

/-- The group isomorphism `V/W ≅ H`, where `H = range(V/W ↪ U/W) ≤ U/W`, induced
by the injection `layerResHom`. Reuse of `MulEquiv.ofInjective`. -/
-- blueprint.tex foundations:cor — `V/W ≅ H = image of V/W in U/W`
noncomputable def layerResEquiv (U V W : OpenSubgroup G) (hVU : V ≤ U)
    [((W : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (V : Subgroup G)).Normal] :
    (↥(V : Subgroup G) ⧸ (W : Subgroup G).subgroupOf (V : Subgroup G)) ≃*
      (layerResHom U V W hVU).range :=
  MonoidHom.ofInjective (layerResHom_injective U V W hVU)

-- Transparent wrapper (`MonoidHom.ofInjective` of `layerResHom`):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] layerResEquiv

/-- The coefficient morphism `C^W (over V/W) ≅ C^W|_H` underlying corestriction:
the `H`-equivariant identity-on-vectors inclusion, transporting the
`V/W`-representation `C^W` to the subgroup `H = range(V/W ↪ U/W)` via the
isomorphism `layerResEquiv`. Its underlying linear map is
`Submodule.inclusion (layerCoeff_invariants_ge …)`. -/
-- blueprint.tex foundations:cor — coefficient morphism for the `V/W ≅ H` identification
noncomputable def layerCorCoeff (A : Rep k G) (U V W : OpenSubgroup G)
    (hWV : W ≤ V) (hVU : V ≤ U)
    [((W : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (V : Subgroup G)).Normal] :
    Rep.res (layerResEquiv U V W hVU).symm.toMonoidHom (layerCoeff A V W) ⟶
      Rep.res (layerResHom U V W hVU).range.subtype (layerCoeff A U W) :=
  Rep.ofHom ⟨Submodule.inclusion (layerCoeff_invariants_ge A U V W hWV hVU), by
    intro g
    obtain ⟨v, rfl⟩ := (layerResEquiv U V W hVU).surjective g
    induction v using QuotientGroup.induction_on with | H v =>
    ext x
    simp only [layerResEquiv, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      MonoidHom.comp_apply, MulEquiv.symm_apply_apply]
    rfl⟩

-- Transparent wrapper (`Rep.ofHom` of `Submodule.inclusion`, identity on vectors):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] layerCorCoeff

/-- The finite-layer **corestriction** `Ĥ²(V/W, C^W) → Ĥ²(U/W, C^W)` for a chain
`W ⊆ V ⊆ U` of open subgroups normal in `U` (blueprint `foundations:cor`,
`cf:axioms-cor`). Identify `V/W` with its image `H ≤ U/W`
(`layerResEquiv`/`layerCorCoeff`) and apply the ordinary corestriction
`TateCohomology.cor` for the finite-index subgroup `H ⊆ U/W`. The `Fintype`
hypothesis is exactly the finite-index condition `[U/W : H] = [U : V] < ∞` that
ordinary corestriction requires. -/
-- blueprint.tex foundations:cor / cf:axioms-cor — corestriction `Ĥ²(V/W) → Ĥ²(U/W)`
noncomputable def layerCor (A : Rep k G) (U V W : OpenSubgroup G)
    (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (V : Subgroup G)).Normal]
    [Finite ((↥(U : Subgroup G) ⧸ (W : Subgroup G).subgroupOf (U : Subgroup G)) ⧸
      (layerResHom U V W hVU).range)] :
    layerCohH2 A V W hWV ⟶ layerCohH2 A U W (hWV.trans hVU) :=
  -- Route P: the `Fintype (U/W ⧸ H)` enumeration `TateCohomology.cor` asks for is supplied
  -- here from the `[Finite …]` binder, declaration-locally (no file-level instance).
  letI : Fintype ((↥(U : Subgroup G) ⧸ (W : Subgroup G).subgroupOf (U : Subgroup G)) ⧸
      (layerResHom U V W hVU).range) := Fintype.ofFinite _
  groupCohomology.map (layerResEquiv U V W hVU).symm.toMonoidHom
      (layerCorCoeff A U V W hWV hVU) 2 ≫
    TateCohomology.cor (layerCoeff A U W) (layerResHom U V W hVU).range 2

-- Transparent wrapper (`groupCohomology.map` composed with `TateCohomology.cor`):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] layerCor

/-- The range of `layerResHom` (the image `H = V/W ↪ U/W`) is exactly the image
of `V.subgroupOf U` under the projection `U ↠ U/W`. This lets its index in `U/W`
be computed by the quotient index-correspondence (`Subgroup.index_map_eq`). -/
-- blueprint.tex foundations:cor-res / cf:axioms-cor — `H = V/W` as image of `V` in `U/W`
theorem layerResHom_range_eq (U V W : OpenSubgroup G) (_hWV : W ≤ V) (hVU : V ≤ U)
    [((W : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (V : Subgroup G)).Normal] :
    (layerResHom U V W hVU).range =
      ((V : Subgroup G).subgroupOf (U : Subgroup G)).map
        (QuotientGroup.mk' ((W : Subgroup G).subgroupOf (U : Subgroup G))) := by
  ext x
  induction x using QuotientGroup.induction_on with | H x =>
  simp only [MonoidHom.mem_range, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy⟩
    induction y using QuotientGroup.induction_on with | H y =>
    refine ⟨Subgroup.inclusion (show (V : Subgroup G) ≤ (U : Subgroup G) from
        fun z hz => hVU hz) y, ?_, ?_⟩
    · rw [Subgroup.mem_subgroupOf]; exact y.property
    · rw [← hy]; rfl
  · rintro ⟨u, hu, hux⟩
    refine ⟨QuotientGroup.mk' _ ⟨(u : G), Subgroup.mem_subgroupOf.mp hu⟩, ?_⟩
    rw [← hux]; rfl

/-- The index of the image `H = V/W` inside `U/W` equals the relative index
`[U : V] = layerIndex U V`. Pure group theory: `H` is the image of
`V.subgroupOf U` under `U ↠ U/W`, and the projection's kernel `W.subgroupOf U`
sits inside `V.subgroupOf U`, so the index is unchanged (`Subgroup.index_map_eq`).
No finiteness is needed. -/
-- blueprint.tex cf:axioms-cor — `[U/W : H] = [U : V]`
theorem layerResHom_range_index (U V W : OpenSubgroup G) (hWV : W ≤ V) (hVU : V ≤ U)
    [((W : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (V : Subgroup G)).Normal] :
    (layerResHom U V W hVU).range.index =
      (V : Subgroup G).relIndex (U : Subgroup G) := by
  rw [layerResHom_range_eq U V W hWV hVU]
  have hsurj : Function.Surjective
      (QuotientGroup.mk' ((W : Subgroup G).subgroupOf (U : Subgroup G))) :=
    QuotientGroup.mk'_surjective _
  have hker : (QuotientGroup.mk' ((W : Subgroup G).subgroupOf (U : Subgroup G))).ker ≤
      (V : Subgroup G).subgroupOf (U : Subgroup G) := by
    rw [QuotientGroup.ker_mk']
    intro z hz
    rw [Subgroup.mem_subgroupOf] at hz ⊢
    exact hWV hz
  rw [Subgroup.index_map_eq _ hsurj hker]
  rfl

/-- **Layer-level `cor ∘ res = [U:V]`** (blueprint `foundations:cor-res`,
`cf:axioms-cor`). For a chain `W ⊆ V ⊆ U` of open subgroups (normal in `U`),
the composite `layerRes` then `layerCor` on `Ĥ²(U/W, C^W)` is multiplication by
the index `[U : V] = layerIndex U V` (written here as the relative index
`(V.subgroupOf U).index`, which is `layerIndex U V` by definition).

Proof: `layerRes` is `groupCohomology.map` along `layerResHom = ι ∘ e`
(`e : V/W ≅ H`, `ι : H ↪ U/W`) and `layerCor` is `map e.symm ≫ cor^H_{U/W}`; the
`e`/`e.symm` change-of-group maps cancel (functoriality of `groupCohomology.map`
via `map_comp`, with the two coefficient inclusions `C^W ⊆ C^W` composing to the
identity), so the composite is the ordinary `cor^H_{U/W} ∘ res^{U/W}_H`, which is
`[U/W : H] • id = [U:V] • id` by `TateCohomology.cor_comp_res`. -/
-- blueprint.tex foundations:cor-res (Cor. 1.21) / cf:axioms-cor — layer form of cor∘res=[U:V]
theorem layerCor_comp_layerRes (A : Rep k G) (U V W : OpenSubgroup G)
    (hWV : W ≤ V) (hVU : V ≤ U)
    [((V : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (U : Subgroup G)).Normal]
    [((W : Subgroup G).subgroupOf (V : Subgroup G)).Normal]
    [Finite ((↥(U : Subgroup G) ⧸ (W : Subgroup G).subgroupOf (U : Subgroup G)) ⧸
      (layerResHom U V W hVU).range)] :
    layerRes A U V W hWV hVU ≫ layerCor A U V W hWV hVU
      = ((V : Subgroup G).relIndex (U : Subgroup G)) •
          𝟙 (layerCohH2 A U W (hWV.trans hVU)) := by
  -- Route P: same declaration-local `Fintype` enumeration as in `layerCor`'s body.
  let : Fintype ((↥(U : Subgroup G) ⧸ (W : Subgroup G).subgroupOf (U : Subgroup G)) ⧸
      (layerResHom U V W hVU).range) := Fintype.ofFinite _
  -- Reduce `layerRes ≫ (change-of-group along e.symm)` to the ordinary restriction
  -- `res^{U/W}_H` (the `e`/`e.symm` maps cancel via `map_comp`).
  have hstep : groupCohomology.map (layerResHom U V W hVU) (layerResCoeff A U V W hVU) 2 ≫
      groupCohomology.map (layerResEquiv U V W hVU).symm.toMonoidHom
        (layerCorCoeff A U V W hWV hVU) 2
      = TateCohomology.res (layerCoeff A U W) (layerResHom U V W hVU).range 2 := by
    rw [← groupCohomology.map_comp]
    refine groupCohomology.map_congr ?_ ?_ 2
    · -- `layerResHom ∘ e.symm = H.subtype`
      ext h
      change layerResHom U V W hVU ((layerResEquiv U V W hVU).symm h) = (h : _)
      conv_rhs => rw [← (layerResEquiv U V W hVU).apply_symm_apply h]
      rfl
    · -- the two coefficient inclusions compose to the identity
      rfl
  change groupCohomology.map (layerResHom U V W hVU) (layerResCoeff A U V W hVU) 2 ≫
      (groupCohomology.map (layerResEquiv U V W hVU).symm.toMonoidHom
          (layerCorCoeff A U V W hWV hVU) 2 ≫
        TateCohomology.cor (layerCoeff A U W) (layerResHom U V W hVU).range 2)
      = ((V : Subgroup G).relIndex (U : Subgroup G)) •
          𝟙 (groupCohomology (layerCoeff A U W) 2)
  rw [← Category.assoc, hstep, TateCohomology.cor_comp_res,
    layerResHom_range_index U V W hWV hVU]

end Layers

section CyclicTargets

/-- `ℚ/ℤ`, presented as the quotient of `ℚ` by the integers `ℤ·1 = zmultiples 1`
(deliberately avoiding the `AddCircle` topology, per the blueprint's `cf:axioms`
target `(1/n)ℤ/ℤ ⊆ ℚ/ℤ`). -/
-- blueprint.tex cf:axioms (the target `ℚ/ℤ`)
abbrev QModZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- The canonical projection `ℚ ↠ ℚ/ℤ` as an `AddMonoidHom`. -/
def qmodHom : ℚ →+ QModZ := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))

/-- The class of a rational number in `ℚ/ℤ`. -/
def qmod (q : ℚ) : QModZ := qmodHom q

-- Transparent wrapper (application of `qmodHom`):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] qmod

/-- The generator `1/n mod ℤ` of the `n`-torsion cyclic subgroup of `ℚ/ℤ`. -/
def cyclicGen (n : ℕ) : QModZ := qmod (1 / (n : ℚ))

-- Transparent wrapper (`qmod (1/n)`):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] cyclicGen

/-- The cyclic target `(1/n)ℤ/ℤ ⊆ ℚ/ℤ`: the subgroup generated by `1/n mod ℤ`,
cyclic of order `n`. This is the codomain of the invariant isomorphism
`inv_{U/V}` for `n = [U:V]`. -/
-- blueprint.tex cf:axioms (the target `(1/[U:V])ℤ/ℤ ⊆ ℚ/ℤ`)
def cyclicTarget (n : ℕ) : AddSubgroup QModZ := AddSubgroup.zmultiples (cyclicGen n)

-- Transparent wrapper (`AddSubgroup.zmultiples (cyclicGen n)`):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] cyclicTarget

/-- Key rational identity in `ℚ/ℤ`: scaling the generator of `(1/(a·q))ℤ/ℤ` by `a`
gives the generator of `(1/q)ℤ/ℤ`. -/
theorem nsmul_cyclicGen_mul {a q : ℕ} (ha : a ≠ 0) (hq : q ≠ 0) :
    a • cyclicGen (a * q) = cyclicGen q := by
  have hcast : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hqcast : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  unfold cyclicGen qmod
  rw [← map_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  push_cast
  field_simp

/-- The generator `1/m mod ℤ` of `(1/m)ℤ/ℤ` lies in `(1/n)ℤ/ℤ` when `m ∣ n`
(and `n ≠ 0`): writing `n = m·c`, we have `1/m = c·(1/n)`. -/
theorem cyclicGen_mem_of_dvd {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) :
    cyclicGen m ∈ cyclicTarget n := by
  obtain ⟨c, rfl⟩ := h
  have hm : m ≠ 0 := by rintro rfl; simp at hn
  have hc : c ≠ 0 := by rintro rfl; simp at hn
  -- `cyclicGen m = c • cyclicGen (m * c)`
  have hgen : cyclicGen m = c • cyclicGen (m * c) := by
    rw [mul_comm]; exact (nsmul_cyclicGen_mul (a := c) (q := m) hc hm).symm
  rw [cyclicTarget, hgen]
  exact nsmul_mem (AddSubgroup.mem_zmultiples _) c

/-- Monotonicity of the cyclic targets: `(1/m)ℤ/ℤ ⊆ (1/n)ℤ/ℤ` when `m ∣ n`
(and `n ≠ 0`). -/
-- blueprint.tex cf:axioms (the inclusion `(1/[U:V])ℤ/ℤ ↪ (1/[U:W])ℤ/ℤ`)
theorem cyclicTarget_dvd_le {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) :
    cyclicTarget m ≤ cyclicTarget n := by
  rw [cyclicTarget, AddSubgroup.zmultiples_le]
  exact cyclicGen_mem_of_dvd h hn

/-- The **inclusion** `(1/m)ℤ/ℤ ↪ (1/n)ℤ/ℤ` for `m ∣ n` (the horizontal map of the
inflation square of `cf:axioms` axiom (II), for `m = [U:V]`, `n = [U:W]`). -/
-- blueprint.tex cf:axioms (inflation-square inclusion `(1/[U:V])ℤ/ℤ ↪ (1/[U:W])ℤ/ℤ`)
def cyclicIncl {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : cyclicTarget m →+ cyclicTarget n :=
  AddSubgroup.inclusion (cyclicTarget_dvd_le h hn)

-- Transparent wrapper (`AddSubgroup.inclusion` of the subgroup inequality):
-- tagged so proofs need no defeq marker to see through it (port standard rule 2).
attribute [implicit_reducible] cyclicIncl

/-- Scaling by `a` maps `(1/(a·q))ℤ/ℤ` into `(1/q)ℤ/ℤ`. -/
theorem nsmul_mem_cyclicTarget {a q : ℕ} (ha : a ≠ 0) (hq : q ≠ 0)
    {x : QModZ} (hx : x ∈ cyclicTarget (a * q)) : a • x ∈ cyclicTarget q := by
  rw [cyclicTarget, AddSubgroup.mem_zmultiples_iff] at hx
  obtain ⟨z, rfl⟩ := hx
  rw [cyclicTarget, AddSubgroup.mem_zmultiples_iff]
  refine ⟨z, ?_⟩
  rw [smul_comm, ← nsmul_cyclicGen_mul ha hq]

/-- **Multiplication `·a`** `(1/(a·q))ℤ/ℤ → (1/q)ℤ/ℤ`, `x ↦ a·x` (the horizontal
map of the restriction square of `cf:axioms` axiom (II): `·[U:V]` with
`a = [U:V]`, `q = [V:W]`, `a·q = [U:W]`). -/
-- blueprint.tex cf:axioms (restriction-square map `·[U:V] : (1/[U:W])ℤ/ℤ → (1/[V:W])ℤ/ℤ`)
def cyclicMul (a q : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    cyclicTarget (a * q) →+ cyclicTarget q where
  toFun x := ⟨a • (x : QModZ), nsmul_mem_cyclicTarget ha hq x.property⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [smul_add]

-- Transparent wrapper (the bundled `AddMonoidHom` of `x ↦ a • x` on the cyclic targets;
-- `coe_cyclicMul` is its API lemma): tagged so proofs need no defeq marker to see through
-- it (port standard rule 2).
attribute [implicit_reducible] cyclicMul

/-- Underlying `ℚ/ℤ`-value of `cyclicMul`: `cyclicMul a q _ _ x = a • (x : ℚ/ℤ)`. -/
theorem coe_cyclicMul (a q : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) (x : cyclicTarget (a * q)) :
    ((cyclicMul a q ha hq x : cyclicTarget q) : QModZ) = a • (x : QModZ) := rfl

/-- `cyclicMul a q` is surjective: it sends the generator of `(1/(a·q))ℤ/ℤ` to the
generator of `(1/q)ℤ/ℤ` (`nsmul_cyclicGen_mul`), hence hits every multiple. -/
theorem cyclicMul_surjective (a q : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    Function.Surjective (cyclicMul a q ha hq) := by
  intro s
  obtain ⟨z, hz⟩ := (AddSubgroup.mem_zmultiples_iff).mp s.property
  refine ⟨z • ⟨cyclicGen (a * q), AddSubgroup.mem_zmultiples _⟩, ?_⟩
  apply Subtype.ext
  rw [coe_cyclicMul]
  change a • (z • cyclicGen (a * q)) = (s : QModZ)
  rw [smul_comm, nsmul_cyclicGen_mul ha hq, hz]

/-- Transporting a cyclic-target element along an index equality `m = n` does not
change its underlying `ℚ/ℤ`-value. -/
theorem coe_cyclicTarget_cast {m n : ℕ} (h : m = n) (t : cyclicTarget m) :
    ((h ▸ t : cyclicTarget n) : QModZ) = (t : QModZ) := by cases h; rfl

/-- Casting forward then back (or back then forward) along an index equality is the
identity. -/
theorem cyclicTarget_cast_cast {m n : ℕ} (h : m = n) (t : cyclicTarget n) :
    (h ▸ (h.symm ▸ t : cyclicTarget m) : cyclicTarget n) = t := by cases h; rfl

end CyclicTargets

end ClassFieldTheory
